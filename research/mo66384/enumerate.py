"""Enumerate bounded-degree graphs at increasing size until a witness exists."""
import subprocess
import sys

geng, checker = sys.argv[1:3]
for n in map(int, sys.argv[3:]):
    # A vertex of degree d reaches at most 1 + 4*d vertices in two steps.
    minimum_degree = (n-1+3)//4
    lower = max(n-1, (n*minimum_degree+1)//2)
    for edges in range(lower, 2*n + 1):
        with subprocess.Popen([geng, "-q", "-c", "-d"+str(minimum_degree),
                               "-D4", str(n), f"{edges}:{edges}"],
                              stdout=subprocess.PIPE) as generator:
            result = subprocess.run([checker, str(n), str(edges), "4"], stdin=generator.stdout,
                                    capture_output=True, text=True, check=True)
            generator.stdout.close()
            if generator.wait() != 0:
                raise RuntimeError("geng failed")
        print(result.stdout.strip(), flush=True)
        if int(result.stdout.split()[3]):
            break
