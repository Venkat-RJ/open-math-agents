#!/usr/bin/env python3
"""Compile unchanged reviewed sources and reject unexpected transitive axioms.

This is an independent three-paper replay, not the full OMA submission checker.
The declaration/axiom checks do not establish novelty or external hardness.
"""
from __future__ import annotations

import argparse
import hashlib
import json
import os
from pathlib import Path
import re
import shutil
import subprocess
import sys
import time
import zipfile

ROOT = Path(__file__).resolve().parent
ALLOWED_AXIOMS = {"propext", "Classical.choice", "Quot.sound"}


def sha256(path: Path) -> str:
    return hashlib.sha256(path.read_bytes()).hexdigest()


def lean_code(text: str) -> str:
    """Mask nested comments and quoted strings; retain line positions."""
    out = list(text)
    i = 0
    depth = 0
    string = False
    while i < len(text):
        if depth:
            if text.startswith("/-", i):
                out[i:i+2] = "  "; depth += 1; i += 2; continue
            if text.startswith("-/", i):
                out[i:i+2] = "  "; depth -= 1; i += 2; continue
            if text[i] != "\n": out[i] = " "
            i += 1; continue
        if string:
            if text[i] == "\\" and i + 1 < len(text):
                out[i:i+2] = "  "; i += 2; continue
            if text[i] == '"': string = False
            if text[i] != "\n": out[i] = " "
            i += 1; continue
        if text.startswith("/-", i):
            out[i:i+2] = "  "; depth = 1; i += 2; continue
        if text.startswith("--", i):
            j = text.find("\n", i)
            if j < 0: j = len(text)
            out[i:j] = " " * (j-i); i = j; continue
        if text[i] == '"':
            string = True; out[i] = " "
        i += 1
    if depth or string:
        raise RuntimeError("Unterminated comment/string in source scan")
    return "".join(out)


def check_inputs(base: Path, inputs: list[dict]) -> list[dict]:
    checks = []
    for item in inputs:
        path = base / item["path"]
        actual = sha256(path)
        if actual != item["sha256"] or path.stat().st_size != item["bytes"]:
            raise RuntimeError(f"Input bytes differ: {item['path']}")
        row = {"path": item["path"], "sha256": actual, "bytes": path.stat().st_size}
        if path.suffix == ".lean":
            code = lean_code(path.read_text())
            suspicious = []
            for token in ["sorry", "admit", "axiom", "unsafe", "native_decide", "implemented_by", "extern", "elab", "macro", "run_tac", "run_elab"]:
                matches = list(re.finditer(r"(?<![\w'])"+re.escape(token)+r"(?![\w'])", code))
                if matches:
                    suspicious.append({"token": token, "lines": [code.count("\n", 0, m.start())+1 for m in matches]})
            if item.get("role") == "challenge_statement":
                if len(suspicious) != 1 or suspicious[0]["token"] != "sorry" or len(suspicious[0]["lines"]) != 1:
                    raise RuntimeError(f"Unexpected statement placeholders/metaprogramming: {item['path']}: {suspicious}")
            elif suspicious:
                raise RuntimeError(f"Unexpected proof placeholders/metaprogramming: {item['path']}: {suspicious}")
            row["source_scan"] = suspicious
        checks.append(row)
    return checks


def parse_axioms(output: str, declarations: list[str]) -> dict:
    result = {}
    for name in declarations:
        # Lean's built-in #print axioms has these two standard output forms.
        n = re.escape(name)
        found = re.findall(r"['`]?" + n + r"['`]?\s+depends on axioms:\s*\[([^\]]*)\]", output)
        empty = re.findall(r"['`]?" + n + r"['`]?\s+does not depend on any axioms", output)
        if len(found) + len(empty) != 1:
            raise RuntimeError(f"Missing/ambiguous axiom output for {name}")
        axioms = [s.strip() for s in found[0].split(",") if s.strip()] if found else []
        unexpected = set(axioms) - ALLOWED_AXIOMS
        if unexpected:
            raise RuntimeError(f"Unapproved transitive axioms for {name}: {sorted(unexpected)}")
        result[name] = axioms
    return result


def main() -> int:
    ap = argparse.ArgumentParser()
    ap.add_argument("--preflight-only", action="store_true")
    ap.add_argument("--work-dir", type=Path)
    args = ap.parse_args()
    manifest = json.loads((ROOT / "manifest.json").read_text())
    checks = check_inputs(ROOT, manifest["inputs"])
    print("SOURCE_PREFLIGHT=" + json.dumps({"status": "pass", "inputs": checks}, sort_keys=True), flush=True)
    if args.preflight_only:
        return 0
    if not args.work_dir:
        ap.error("--work-dir is required for compilation")
    work = args.work_dir.resolve()
    if work.exists():
        raise RuntimeError("Fresh work directory already exists; refusing to reuse proof .olean files")
    work.mkdir(parents=True)
    logs = work / "logs"
    logs.mkdir()
    report = {
        "schema": 1, "status": "running", "fresh_kernel_run": False,
        "source_manifest_sha256": sha256(ROOT / "manifest.json"),
        "github_repository": os.environ.get("GITHUB_REPOSITORY"),
        "github_commit": os.environ.get("GITHUB_SHA"),
        "github_run_id": os.environ.get("GITHUB_RUN_ID"),
        "github_run_attempt": os.environ.get("GITHUB_RUN_ATTEMPT"),
        "validation_target": manifest["validation_target"],
        "commands": [], "papers": [],
        "scope": "Fresh source compilation and transitive-axiom/type checks only; no novelty or external complexity certification.",
    }
    started = time.monotonic()

    def command(label: str, argv: list[str], timeout: int = 240, concise: bool = False) -> str:
        print("COMMAND " + json.dumps({"label": label, "cwd": str(work), "argv": argv}), flush=True)
        begin = time.monotonic()
        remaining = max(1, int(780-(begin-started)))
        path = logs / (label + ".log")
        try:
            p = subprocess.run(argv, cwd=work, text=True, stdout=subprocess.PIPE, stderr=subprocess.STDOUT,
                               timeout=min(timeout, remaining), check=False)
            output, rc = p.stdout, p.returncode
        except subprocess.TimeoutExpired as e:
            output = e.stdout or b""
            if isinstance(output, bytes): output = output.decode(errors="replace")
            output += "\nTIMEOUT: command did not finish inside the declared limit.\n"
            rc = 124
        path.write_text(output)
        row = {"label": label, "argv": argv, "cwd": str(work), "returncode": rc,
               "elapsed_seconds": round(time.monotonic()-begin, 3), "log_sha256": sha256(path)}
        report["commands"].append(row)
        if concise and rc == 0:
            print("\n".join(output.splitlines()[-12:]), flush=True)
        else:
            print(output, flush=True)
        print("COMMAND_RESULT="+json.dumps(row, sort_keys=True), flush=True)
        if rc:
            raise RuntimeError(f"{label} exited with status {rc}")
        return output

    try:
        if not shutil.which("lean") or not shutil.which("lake"):
            raise RuntimeError("Lean/lake unavailable; no fresh kernel run occurred")
        version = command("lean-version", ["lean", "--version"])
        if not re.search(r"\bversion 4\.33\.1\b", version):
            raise RuntimeError("Lean version differs from declared 4.33.1 target")
        report["lean_version_output"] = version.strip()
        report["lean_binary_sha256"] = sha256(Path(shutil.which("lean")))
        report["lake_binary_sha256"] = sha256(Path(shutil.which("lake")))
        command("lake-version", ["lake", "--version"])
        for name in ["lean-toolchain", "lake-manifest.json", "lakefile.toml"]:
            shutil.copyfile(ROOT / "environment" / name, work / name)
        with (work / "lakefile.toml").open("a") as f:
            f.write('\n[[lean_lib]]\nname = "OMAStatements"\nglobs = ["OMAStatements.+"]\nleanOptions = { autoImplicit = true, relaxedAutoImplicit = true }\n')
        shutil.copytree(ROOT / "Audits", work / "Audits")
        for dirname in ["OMAStatements", "Verification", "released-archives", "source-notices"]:
            (work / dirname).mkdir()
        report["released_archives"] = []
        for paper in manifest["papers"]:
            archive = paper["released_archive"]
            target = work / "released-archives" / archive["filename"]
            command(paper["package_slug"]+"-download", ["curl", "--fail", "--location", "--silent",
                    "--show-error", "--retry", "2", "--connect-timeout", "20", "--max-time", "90",
                    archive["url"], "-o", str(target)], timeout=100)
            data = target.read_bytes()
            digest = hashlib.sha256(data).hexdigest()
            md5 = hashlib.md5(data).hexdigest()
            if len(data) != archive["bytes"] or digest != archive["sha256"] or md5 != archive["md5"]:
                raise RuntimeError("Released archive bytes differ: "+paper["package_slug"])
            report["released_archives"].append({"package_slug": paper["package_slug"],
                "url": archive["url"], "bytes": len(data), "sha256": digest, "md5": md5})
            with zipfile.ZipFile(target) as z:
                for item in paper["released_inputs"]:
                    content = z.read(item["archive_member"])
                    if len(content) != item["bytes"] or hashlib.sha256(content).hexdigest() != item["sha256"]:
                        raise RuntimeError("Released source member bytes differ: "+item["archive_member"])
                    dest = work / item["path"]
                    dest.parent.mkdir(parents=True, exist_ok=True)
                    dest.write_bytes(content)
            paper["checked_source_members"] = check_inputs(work, paper["released_inputs"])
            print("RELEASED_SOURCE_PREFLIGHT="+json.dumps({"package_slug": paper["package_slug"],
                  "inputs": paper["checked_source_members"]}, sort_keys=True), flush=True)
        report["derived_lakefile_sha256"] = sha256(work / "lakefile.toml")
        command("mathlib-cache", ["lake", "exe", "cache", "get"], timeout=360, concise=True)
        expected_manifest = ROOT / "environment/lake-manifest.json"
        if sha256(work / "lake-manifest.json") != sha256(expected_manifest):
            raise RuntimeError("Lake changed the pinned dependency manifest")
        dep = json.loads(expected_manifest.read_text())
        report["dependency_revisions"] = {}
        for package in dep["packages"]:
            repo = work / dep["packagesDir"] / package["name"]
            actual = command("pin-"+package["name"], ["git", "-C", str(repo), "rev-parse", "HEAD"]).strip()
            if actual != package["rev"]:
                raise RuntimeError(f"Dependency revision differs: {package['name']}")
            report["dependency_revisions"][package["name"]] = actual
        for paper in manifest["papers"]:
            row = {"package_slug": paper["package_slug"], "status": "running",
                   "scope": paper["scope"], "proof_sha256": paper["proof_sha256"],
                   "checked_source_members": paper["checked_source_members"]}
            report["papers"].append(row)
            statement = paper["statement_module"]
            command(paper["package_slug"]+"-statement", ["lake", "build", statement])
            module = paper["proof_module"]
            source = module.replace(".", "/") + ".lean"
            target = work / ".lake/build/lib/lean" / (module.replace(".", "/") + ".olean")
            target.parent.mkdir(parents=True, exist_ok=True)
            command(paper["package_slug"]+"-proof", ["lake", "env", "lean", "-DautoImplicit=true",
                    "-DrelaxedAutoImplicit=true", "-DmaxHeartbeats=4000000", "-o", str(target), source])
            row["fresh_olean_sha256"] = sha256(target)
            output = command(paper["package_slug"]+"-axioms-types", ["lake", "env", "lean",
                             "-DmaxHeartbeats=4000000", paper["audit_path"]])
            row["axioms"] = parse_axioms(output, paper["audit_declarations"])
            row["status"] = "pass"
            print("PAPER_RESULT="+json.dumps(row, sort_keys=True), flush=True)
        report["status"] = "pass"
        report["fresh_kernel_run"] = True
        return 0
    except Exception as e:
        report["status"] = "failed_or_blocked"
        report["error"] = str(e)
        print("VERIFICATION_ERROR=" + str(e), flush=True)
        return 1
    finally:
        report["elapsed_seconds"] = round(time.monotonic()-started, 3)
        (work / "result.json").write_text(json.dumps(report, indent=2, sort_keys=True)+"\n")
        print("FINAL_VERIFICATION_JSON="+json.dumps(report, sort_keys=True), flush=True)


if __name__ == "__main__":
    raise SystemExit(main())
