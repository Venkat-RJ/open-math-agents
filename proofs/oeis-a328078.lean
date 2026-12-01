import OMAStatements.S_oeis_a328078
import Mathlib.RingTheory.MvPowerSeries.Expand

section

namespace ConantCompact

abbrev State := Fin 614

private def packedField (word width index : ℕ) : ℕ :=
  (word >>> (width * index)) % (2 ^ width)

def signedField (word width index : ℕ) : ℤ :=
  let code := packedField word width index
  if code % 2 = 0 then Int.ofNat (code / 2) else -Int.ofNat (code / 2)

def successors (i : State) : State × State × State × State :=
  let block : ℕ := if i.val / 16 < 19 then
      if i.val / 16 < 9 then
        if i.val / 16 < 4 then
          if i.val / 16 < 2 then
            if i.val / 16 < 1 then
              0xe0280dc360d4340cc320c4300bc2e0b42c0ac2a0a42809c260941b09023088210801f0781d0701b068190601705815050130401200404044100140103c0e0340c02c0a0240801c060140400c0200400
            else
              0x194640800918c621846002c1b17c231785d0f85c0940a0700816c5a1645815c561545414c521441f1404f1384d1304b12849120471184511043108411003f0f83d0f00e0ec0c03c3a034390681506013
          else
            if i.val / 16 < 3 then
              0x3c8c0342e22c8a2248821c862148403c3420c32208812007f1f80e0ac0c02c281f47c0a40b1ec7a0c4790bc391e0771d8750d4741cc721c4701bc6e1b41d0241b16c191646c1ac6a1a46819c660241f
            else
              0x68472c4452c0af0705c2b8150f8132b4ac2acaa2a4a829ca6294a428ca2284a027c9e03c280349d0c49c0bc0c26c9a264980947425c960d40e2540c1c4941bc932482c0342a0e00e0dc912408f2388d
        else
          if i.val / 16 < 6 then
            if i.val / 16 < 5 then
              0x2cd217cd5350d3138d2344d0138170584b33cce3244b334cc32cca32480320c71d8c6314c430cc21201530413300842fcbe2f43f0603d2cc252f0242ecba2e4b82dcb6050412d4b42cc4118cb218494
            else
              0x3ec9a3e8983e4f83dcf6058473d4453d0f30f81c0685a060f23c4f03bcee14ced14413238ec3acea15cdf3a4e815c1939ce6394e438ce2384e0220df16c15164de374dc26cdb068da0601f364d835cd6
          else
            if i.val / 16 < 7 then
              0x49d26495240452348921480dc47cdb4791d44c932ed1c2e51b46919461174591545113449114410f16cda1650e2b428434260a43a09d0c42c6a428684250841d064150401d0340901400ff21cfe3f4fc
            else
              if i.val / 16 < 8 then
                0x52d4a0ac801f8d2525480c5470bc9d518211081f08945080175107750c75504b24551d509414591e5013f4f93d4f13b4e9394e1374d9350d4254d1334c9314c0e24bc2c0ec2a4b92d4b12b4a9292fd28
              else
                0x561015bd6e470ba4e4e34255e5b56c2cc8c5ad6a3c4195a56859d665956458d622202e585602242e57d5e5755c56c8656959561575590f36555319543ed533e8ea4a95254550058c453d4e5354c0ac7f
      else
        if i.val / 16 < 14 then
          if i.val / 16 < 11 then
            if i.val / 16 < 10 then
              0x60ce027cdf6098127c39601473249d18d043e503470d94e4c65fd7e5f5245f1732655b5ed7a4b1794c9784c1775d85d0505c5d574254df2e95538d545cd1d56c935c8dc5c46a3f4702fc6e2415b5c15a
            else
              0xf074664722b8df661970f0ac659952ccac2f1942d41e2cc1c4f1934e8e3324c5335921acd96459063d8e0eca632d8d324a6294d2630d52943a62d8a62588319871b4d3024d22e8f8619853c0df610e8
          else
            if i.val / 16 < 12 then
              0x6adaa5f5a95695956cbe4808f47d662d4d42cc4e1ad1c645a869da6695a468da2684c66819f678ff2cc0b2f05f130f0128ee2cca52f18c241415c1412b0ac1044156cb25cd1d67475670983e59b3dd9a
            else
              if i.val / 16 < 13 then
                0x32ce132488110641080932d833249f5f1bd265bd32457334e921d042150312c4b298a6684ba6f1bb4e13f6e93d6e5b84d9b7120c46d94e120c56d5b46cdb23f5b16c14c0ec7f6bdae304d26b53f6b179
              else
                0x15c5727c9f4c1231bd213755b5f17340957731cb57d08709ca324da7250e469c871dc6554f871585711c3709c1701bf38dbe2d0d3104d250486505592b0d2650d5294a51384e3145630c54094d2090d5
        else
          if i.val / 16 < 16 then
            if i.val / 16 < 15 then
              0x585de22439775dc76d5321c624a86075dda495a95c15a3ad5b765d86b12b6f51d6f493634e0298df2c04f0704d328e0200df75dd6755d4365be74dd2745d073dce73588551875c88f5c48d12cdf330e8
            else
              0x59df2225f1415f07b1f07bdee7b5b7508fe684fc7b166488ea67412671287ada6441ea554d87a4d67a1e75b517455e644de55f11e265130d4a41cde42b8476604578de22ccf23c05a785e03c45a5a5df
          else
            if i.val / 16 < 17 then
              0x42d190811747dbd3e9bd2a48229c8064d8838d8742dbe429f57d0db7d09818d0818526409f34b9f3408624002a1ad19109177c0fe7c129414620446018cfe4c0fc7cd087cd7e5608f7648d408b2400df
            else
              if i.val / 16 < 18 then
                0x4148f80d537be027b6017cd5b6f55b6851c6f20063d4a0ec80365c835dff4686a7f8687f5fc460d27ed110810f56df056df47e9f27e5f1459f84515b6b5da6b1a918d011852d7ac6a7dc687a1f65b45c
              else
                0x375415f1154b8df4b0933c60276e016f5ca6f5245bcec6b0ea7e9c87e5c1685294512880df4489f44b8474b06e2b5371d9351c5061bd24401bd4b1bd3e5291bd287d0fc7d12801c704886e5c8fe5c406
    else
      if i.val / 16 < 29 then
        if i.val / 16 < 24 then
          if i.val / 16 < 21 then
            if i.val / 16 < 20 then
              0xa53750d351c4ff1bd2b8387781075684d96f1d3058c533db43220d1d93968e0c685394e0d26ea0b0a53f8293d62609319b7820774d87517a070f84d5d42c2542a75d377560650605479e6501d6811ce
            else
              0x320e51d8e38503f0503d4a8d8546130f03484832120566da111f8345243244d0344d212a0a02989e481f33edf3130c5128c32e8d82e0d67c0dc7c09a5121050dbe5095b459f85615e5596c75c747560f
          else
            if i.val / 16 < 22 then
              0x21d5e215aa561416b541561045583d2edf229df156d5b56d5b2b0a51044e5055b44d5b5055e505da408dc5ecdb56086558d2555be865d2861bf551be85e0273e01685528595071215709f1215f42fdf4
            else
              if i.val / 16 < 23 then
                0x7e8d87e49e5c95e1456c7ad9b4405c2415e2cd6c2a4a129c9f5c5136711314e1f1441731ce4318e259dbe5961e69df2679f17d08d7d0ea8759f7e4ff0e08c0dd6a1305a871df0e03a0de1b2ed6686964
              else
                0x7bcc47b5b13257e265243015c2fda956df356dbd500a4810e216d7e3e9247309a4b09818df01c5f088178685772ecd92e4d77cc627cc702b0a42a8a212c572989f480fe47c12414dc80c7556d4156d13
        else
          if i.val / 16 < 26 then
            if i.val / 16 < 25 then
              0x324f0335842b40b2ac7a375f35f1f344d5944cbe208a02009e078d3070d25fdee892232e9be6edd2888e4550e27a2215b5ea689bf319be674ec670ea7ccb27cd1d094a425ca2314df648e82b4a52aca3
            else
              0x7e9668a56468228678df7b06a488983ec063e9286859b89d9a185f41bdf44f1894e8c66f4606f46e10c4f1044d2d46d2cc092a48a29c885c1133ad1385d2d89a25301232fd2168dc0684e37f5114610f
          else
            if i.val / 16 < 27 then
              0x505045052312c56124546b4d26b0be44d6c44da96b4346b121132024ea01559136b1132dcf30501c2e9a661a2d69cba8b0b87a22b5b44d8a99f29cff685556f21957d57575cb4711c4e5397cd017cdd8
            else
              if i.val / 16 < 28 then
                0x471be801d255555551544b97e4b12468e186855449dd84952b44dcb44d795fc56892342b53f8cd3d8c8c74d8c66ce313f587536300ac9e6bc3f3043d5fe028922f21df0301f08b9b2685b11acba64586
              else
                0x3963b38dce8e99373ce33c019784e67acf84404d481080bdca37508325ca110501084e468d98e590712387089e8dd111090f19cd0024174a9f25463657df36adf37e9527e47f8d5c3325c14250141d6e
      else
        if i.val / 16 < 34 then
          if i.val / 16 < 31 then
            if i.val / 16 < 30 then
              0x909dc4e953364f8641857c08f7c0ec7bd2d906257764076dbe2cdda3ada97bc567b5870e1da671a950074811772cdd68fdd44ca3e4c13541d13495136ad7a5f579831bf4e5be75ca47563d1312d8f225
            else
              0x5fcc489249325ee922236ce473f5b77b1be489e53e5a63de46916212cdea58d81220393e5193de4457cdc5fcdb7c15b7d15b7e1e656de5228a02209e13057128555c9416754114de2144f290d6029c2e
          else
            if i.val / 16 < 32 then
              0x945b81d9b76ae505f4be505575057a470d846cd64820547e4f4a9c85464e7124d7087f471554e55449c2a4946e50862930602d8d0104177b1294892840908401ca69d6692d649299f224ff414fe80cfc
            else
              if i.val / 16 < 33 then
                0x930704506e4246241c470f02565933509f0459f04ed884e5873ee4f3e9e51adc8955c657c86576503c0563b8547089a5f49856e057e1e64ca544c1ce4160580dbe3c52d94e25949dc73d53459f4451f4
              else
                0x7cc8695d59639812983921d572153f110b01081c959596f4be45a57451bd7d1e67d1e57c2057c1e685cdf89a5863d820ec9f4248f75c8d241f35c25795de66f5e55c2563adbd1904f0244d2b03a6558a
        else
          if i.val / 16 < 36 then
            if i.val / 16 < 35 then
              0x5b4ec494ea0585733ce7971d04e9ce7465b73ce27c08604159375f05f0036ac3d5f521470f86a1852dcd10504e6f56e6f52b969dc7b5536ce593f601575bd5f5bd02c3a1f58a4254149d410f0a56598b
            else
              0x4f1cd4e9544815716dcb00d597d0be5f010265f42eda6981a469cf86965f6e65e4d9877c0b200d1d241f05c010145d86712b1ad55645c50411d7d0935c0033adf4468d871e5d7ce05959e602ca41e8a2
          else
            if i.val / 16 < 37 then
              0x3c0572209f9897a265795090498d0312cc52988049e65494935ca055c66498d2345121322221d95437557989cb985d83ad2b2ed552e5e90bd7a3e9792b4252ac97509f345a563010f2fd7912c19338e6
            else
              if i.val / 16 < 38 then
                0x52981200390943a4cd8a3ccd0070170f00b6587d314196d0e657d04574345c9010e16e834e44e4e27ad1944117501378113563d630ec88241019856e67664671e5424b241e65058f033de1314572009f
              else
                0x94a50704e02ca50244e2b0251041c2b00b1040912cf0298882dc6705009
  let row := packedField block 40 (i.val % 16)
  let atField (j : ℕ) : State := ⟨packedField row 10 j % 614, Nat.mod_lt _ (by decide)⟩
  (atField 0, atField 1, atField 2, atField 3)

def coefficient (k : ℕ) : ℤ :=
  if k < 8 then
    if k < 4 then
      if k < 2 then
        if k < 1 then
          -9
        else
          21
      else
        if k < 3 then
          23
        else
          -130
    else
      if k < 6 then
        if k < 5 then
          42
        else
          252
      else
        if k < 7 then
          -200
        else
          -112
  else
    if k < 12 then
      if k < 10 then
        if k < 9 then
          176
        else
          -96
      else
        if k < 11 then
          -32
        else
          64
    else
      0

def step (weight previous : State → ℤ) (c : ℤ) (i : State) : ℤ :=
  let (a,b,d,e) := successors i
  previous a + previous b + previous d + previous e + c * weight i

def horner (weight : State → ℤ) : ℕ → State → ℤ
  | 0 => weight
  | k+1 => step weight (horner weight k) (coefficient k)


def v0 (i : State) : ℤ :=
  let block : ℕ := if i.val / 16 < 19 then
      if i.val / 16 < 9 then
        if i.val / 16 < 4 then
          if i.val / 16 < 2 then
            if i.val / 16 < 1 then
              0x80222a2a
            else
              0xa88088a
          else
            if i.val / 16 < 3 then
              0x8080
            else
              0xaa082800
        else
          if i.val / 16 < 6 then
            if i.val / 16 < 5 then
              0x808800
            else
              0x8a28a200
          else
            if i.val / 16 < 7 then
              0x80008000
            else
              if i.val / 16 < 8 then
                0x20020000
              else
                0x20000008
      else
        if i.val / 16 < 14 then
          if i.val / 16 < 11 then
            if i.val / 16 < 10 then
              0xa0222800
            else
              0xa00002
          else
            if i.val / 16 < 12 then
              0x80a008
            else
              if i.val / 16 < 13 then
                0xa000a02
              else
                0x88200008
        else
          if i.val / 16 < 16 then
            if i.val / 16 < 15 then
              0xa0022082
            else
              0x282
          else
            if i.val / 16 < 17 then
              0x20200022
            else
              if i.val / 16 < 18 then
                0xa0000022
              else
                0xa000a02
    else
      if i.val / 16 < 29 then
        if i.val / 16 < 24 then
          if i.val / 16 < 21 then
            if i.val / 16 < 20 then
              0x2800022
            else
              0xa0020200
          else
            if i.val / 16 < 22 then
              0x88000080
            else
              if i.val / 16 < 23 then
                0x88808020
              else
                0x22280080
        else
          if i.val / 16 < 26 then
            if i.val / 16 < 25 then
              0x880008
            else
              0x28000088
          else
            if i.val / 16 < 27 then
              0x20228000
            else
              if i.val / 16 < 28 then
                0x8200a00
              else
                0xa8008000
      else
        if i.val / 16 < 34 then
          if i.val / 16 < 31 then
            if i.val / 16 < 30 then
              0x82000082
            else
              0x200a0200
          else
            if i.val / 16 < 32 then
              0x8a00000
            else
              if i.val / 16 < 33 then
                0x2002a228
              else
                0x22202020
        else
          if i.val / 16 < 36 then
            if i.val / 16 < 35 then
              0x8000a82
            else
              0x208000
          else
            if i.val / 16 < 37 then
              0xa0000a0a
            else
              if i.val / 16 < 38 then
                0x80800002
              else
                0x80
  signedField block 2 (i.val % 16)

def v1 (i : State) : ℤ :=
  let block : ℕ := if i.val / 16 < 19 then
      if i.val / 16 < 9 then
        if i.val / 16 < 4 then
          if i.val / 16 < 2 then
            if i.val / 16 < 1 then
              0x8880013c0d13dab13dad
            else
              0x1ad691a0009e0689ef
          else
            if i.val / 16 < 3 then
              0x10002108008884279002
            else
              0x6bdaf001a203e2410002
        else
          if i.val / 16 < 6 then
            if i.val / 16 < 5 then
              0x1004268004789e011000
            else
              0x781eb136226b44f20840
          else
            if i.val / 16 < 7 then
              0x78882100046804200080
            else
              if i.val / 16 < 8 then
                0x3c00008110100220080
              else
                0x144421084020000101a0
      else
        if i.val / 16 < 14 then
          if i.val / 16 < 11 then
            if i.val / 16 < 10 then
              0x6b40003c8d23de210000
            else
              0x108408b482000021000d
          else
            if i.val / 16 < 12 then
              0x10080788028bc00009e0
            else
              if i.val / 16 < 13 then
                0x22d20080101ed00051
              else
                0x591a213c4000800001a0
        else
          if i.val / 16 < 16 then
            if i.val / 16 < 15 then
              0x8bc020008f13c026880b
            else
              0x10040008422008f7808f
          else
            if i.val / 16 < 17 then
              0x340414402200021440d
            else
              if i.val / 16 < 18 then
                0x8bc4000002100400440d
              else
                0x211ed10800201eb10011
    else
      if i.val / 16 < 29 then
        if i.val / 16 < 24 then
          if i.val / 16 < 21 then
            if i.val / 16 < 20 then
              0x89178002008441444f
            else
              0x8bc041080f1081110000
          else
            if i.val / 16 < 22 then
              0x88222000001000068800
            else
              if i.val / 16 < 23 then
                0x781e0880007900003404
              else
                0x13c5113da01080269000
        else
          if i.val / 16 < 26 then
            if i.val / 16 < 25 then
              0x20880789a001002001a2
            else
              0x13e22008840000078a22
          else
            if i.val / 16 < 27 then
              0x340003c0d8888001000
            else
              if i.val / 16 < 28 then
                0x1a0144800022f20802
              else
                0x7ada2108008884010800
      else
        if i.val / 16 < 34 then
          if i.val / 16 < 31 then
            if i.val / 16 < 30 then
              0x7800d10040100827800f
            else
              0x23c00009f11000f10800
          else
            if i.val / 16 < 32 then
              0xa206c4001004020800
            else
              if i.val / 16 < 33 then
                0x44401080d5bc0d03da0
              else
                0x3c11144001440014400
        else
          if i.val / 16 < 36 then
            if i.val / 16 < 35 then
              0x209e411042211f16800f
            else
              0x2080413c008804200800
          else
            if i.val / 16 < 37 then
              0x6bc4410040101ef101ed
            else
              if i.val / 16 < 38 then
                0x7808259000108001004d
              else
                0x4088084
  signedField block 5 (i.val % 16)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 1000000 in
private theorem step1 : step v0 v0 (coefficient 0) = v1 := by
  have h : ∀ i : State, step v0 v0 (coefficient 0) i = v1 i := by
    decide +kernel
  exact funext h

set_option maxRecDepth 10000 in
set_option maxHeartbeats 1000000 in
private theorem value1 : horner v0 1 = v1 := by
  rw [horner, horner]
  exact step1

def v2 (i : State) : ℤ :=
  let block : ℕ := if i.val / 16 < 19 then
      if i.val / 16 < 9 then
        if i.val / 16 < 4 then
          if i.val / 16 < 2 then
            if i.val / 16 < 1 then
              0x78b1063d418625220b3d2206
            else
              0x18410419918810b50610d394
          else
            if i.val / 16 < 3 then
              0x3c610b34b08480d2c959918d
            else
              0x11611018419109491d1c410d
        else
          if i.val / 16 < 6 then
            if i.val / 16 < 5 then
              0x34034b18819b58f5842df008
            else
              0x48850d24290f2862566492c4
          else
            if i.val / 16 < 7 then
              0x58d74b3c409d08434b1866c6
            else
              if i.val / 16 < 8 then
                0x18e10618f19c19f1896c8544
              else
                0x3e03cf24b3467c00822c4086
      else
        if i.val / 16 < 14 then
          if i.val / 16 < 11 then
            if i.val / 16 < 10 then
              0x28620609664675450b246180
            else
              0x2453c078064b18c00d344206
          else
            if i.val / 16 < 12 then
              0x3406c040b10b790000009408
            else
              if i.val / 16 < 13 then
                0x2069865486442c65022062de
              else
                0x1db08b2d43c410d000000084
        else
          if i.val / 16 < 16 then
            if i.val / 16 < 15 then
              0x81418d00455a25620d10d207
            else
              0x2c02c010d24d6c26d25046d4
          else
            if i.val / 16 < 17 then
              0x18411b3601856c800f3e6186
            else
              if i.val / 16 < 18 then
                0x81424018218f2c03c0020182
              else
                0x6d158a351000548587340120
    else
      if i.val / 16 < 29 then
        if i.val / 16 < 24 then
          if i.val / 16 < 21 then
            if i.val / 16 < 20 then
              0x10775e40600d18d2d72e23d4
            else
              0x89211b24b09424d19e3c0008
          else
            if i.val / 16 < 22 then
              0x80080d0000002c000010f082
            else
              if i.val / 16 < 23 then
                0x38650088218639d08410211b
              else
                0x25a36225618434d20b19f080
        else
          if i.val / 16 < 26 then
            if i.val / 16 < 25 then
              0x64b54048d08411d10d30818d
            else
              0x2d478d18b75718418050d78f
          else
            if i.val / 16 < 27 then
              0x1040001120009096c801d008
            else
              if i.val / 16 < 28 then
                0x28026064618681464d109
              else
                0x58d0892c510480d34424f204
      else
        if i.val / 16 < 34 then
          if i.val / 16 < 31 then
            if i.val / 16 < 30 then
              0x4861042c02442466cb480214
            else
              0x65420020d4a22c001424d206
          else
            if i.val / 16 < 32 then
              0x18b7820de1001c43c064b180
            else
              if i.val / 16 < 33 then
                0x1a02c03cb103354002014100
              else
                0x1941a22e00001621862e0182
        else
          if i.val / 16 < 36 then
            if i.val / 16 < 35 then
              0x6c95173db2cb7575a410410e
            else
              0x74b09b25218670634b08d186
          else
            if i.val / 16 < 37 then
              0x11435b1c43c4246394246404
            else
              if i.val / 16 < 38 then
                0x5066cd35b1862cb1043c8344
              else
                0x2c28026dd
  signedField block 6 (i.val % 16)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 1000000 in
private theorem step2 : step v0 v1 (coefficient 1) = v2 := by
  have h : ∀ i : State, step v0 v1 (coefficient 1) i = v2 i := by
    decide +kernel
  exact funext h

set_option maxRecDepth 10000 in
set_option maxHeartbeats 1000000 in
private theorem value2 : horner v0 2 = v2 := by
  rw [horner, value1]
  exact step2

def v3 (i : State) : ℤ :=
  let block : ℕ := if i.val / 16 < 19 then
      if i.val / 16 < 9 then
        if i.val / 16 < 4 then
          if i.val / 16 < 2 then
            if i.val / 16 < 1 then
              0x701889d34e0cc00f09a603d01b40
            else
              0x3a2675484426252a29925a84ad36
          else
            if i.val / 16 < 3 then
              0x3464d85240c01560285074461292
            else
              0xa49ac3e225662e04d0a34222c984
        else
          if i.val / 16 < 6 then
            if i.val / 16 < 5 then
              0x80050a907cfa4445121300d0027
            else
              0x84b5b6e1770b1871306b02c44513
          else
            if i.val / 16 < 7 then
              0x641960434447aec44c6052295429
            else
              if i.val / 16 < 8 then
                0x334859f3670fc22ed0e8738a421d
              else
                0x34a0d16122491d6800289006ed1d
      else
        if i.val / 16 < 14 then
          if i.val / 16 < 11 then
            if i.val / 16 < 10 then
              0x713129f12b884c5cc1d07168cf80
            else
              0x1a6cd006da8b0d22d400a205d7ca
          else
            if i.val / 16 < 12 then
              0x1400b007c28b886550000002e627
            else
              if i.val / 16 < 13 then
                0x3e7cc4c08e52130a6575c565c1b8
              else
                0xac8ac0a14c8d1516200000003313
        else
          if i.val / 16 < 16 then
            if i.val / 16 < 15 then
              0x64c118e004421a1ac1384a829cce
            else
              0x600500321858a443cf40804522e
          else
            if i.val / 16 < 17 then
              0x3b584a00ca889b50c401a34512cc
            else
              if i.val / 16 < 18 then
                0x48d87802e010920600f0000d8bdc
              else
                0x2c551380cb800008c59521c008a4
    else
      if i.val / 16 < 29 then
        if i.val / 16 < 24 then
          if i.val / 16 < 21 then
            if i.val / 16 < 20 then
              0x2255732a89400642481861098a32
            else
              0x4108a9812245bc1a68eba2400025
          else
            if i.val / 16 < 22 then
              0x480121200000001400000b05810b
            else
              if i.val / 16 < 23 then
                0xb4a59005c2cc9da4d058b3768a98
              else
                0x16483201eba60f0c29389a8d0280
        else
          if i.val / 16 < 26 then
            if i.val / 16 < 25 then
              0x2c3468088231132ab8b8a82be504
            else
              0xae9c0a421560e465cb808029b1c
          else
            if i.val / 16 < 27 then
              0x3758000330806a281ce2900b0027
            else
              if i.val / 16 < 28 then
                0x1e000ea8c253a659302c00897
              else
                0x4dbb30f147cb9560288131a69289
      else
        if i.val / 16 < 34 then
          if i.val / 16 < 31 then
            if i.val / 16 < 30 then
              0x8494dd2060039d168510584016b6
            else
              0x20c92804a1a22608000360001597
          else
            if i.val / 16 < 32 then
              0x3e15d03e4e08802a3cc004818e80
            else
              if i.val / 16 < 33 then
                0x46d800030149f2e4c005c00caa00
              else
                0x46f11a000b800036b8fa300b8e83
        else
          if i.val / 16 < 36 then
            if i.val / 16 < 35 then
              0x440180628580094c39216ac4c7d4
            else
              0x4c1079e1b00d9f847c2041e311a5
          else
            if i.val / 16 < 37 then
              0xb8d022c226cc17228ea302e8e656
            else
              if i.val / 16 < 38 then
                0x6c7500ae4591a30c1848f289cd5c
              else
                0x389502562c
  signedField block 7 (i.val % 16)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 1000000 in
private theorem step3 : step v0 v2 (coefficient 2) = v3 := by
  have h : ∀ i : State, step v0 v2 (coefficient 2) i = v3 i := by
    decide +kernel
  exact funext h

set_option maxRecDepth 10000 in
set_option maxHeartbeats 1000000 in
private theorem value3 : horner v0 3 = v3 := by
  rw [horner, value2]
  exact step3

def v4 (i : State) : ℤ :=
  let block : ℕ := if i.val / 16 < 19 then
      if i.val / 16 < 9 then
        if i.val / 16 < 4 then
          if i.val / 16 < 2 then
            if i.val / 16 < 1 then
              0xb52e0d0f269d17292499270b128b3531
            else
              0x23545672f805d0d051687225b18a593
          else
            if i.val / 16 < 3 then
              0x261b28620c4e231ccf440220615c2a1c
            else
              0x6375734b3b0465113383a3382639185c
        else
          if i.val / 16 < 6 then
            if i.val / 16 < 5 then
              0x5c004016352d064a5d3a69043a620008
            else
              0x9d14970b3851b326595d3cb560640204
          else
            if i.val / 16 < 7 then
              0xad585c1e12111e6071083c4e332e3a3e
            else
              if i.val / 16 < 8 then
                0x1b81290e071a06cf1b620b2c76004c38
              else
                0xea7223a3c720c035a001302363c3d03
      else
        if i.val / 16 < 14 then
          if i.val / 16 < 11 then
            if i.val / 16 < 10 then
              0x6965091a02a58461507ba35e3c2a0300
            else
              0x3c281200b96374863b19003824142c5d
          else
            if i.val / 16 < 12 then
              0x300096004b02140ea9bb0000003c930d
            else
              if i.val / 16 < 13 then
                0x2d06e55d786428044e175b5110273ac9
              else
                0x2562391a066f2604294c000000008504
        else
          if i.val / 16 < 16 then
            if i.val / 16 < 15 then
              0xdf771628001d60a13cb50d5c67406400
            else
              0x4e000200245438385a1e6695cb114a5b
          else
            if i.val / 16 < 17 then
              0xb63316e48af33483a2c000e22c52e59
            else
              if i.val / 16 < 18 then
                0x939360001f231a4a5200120000ef1b4d
              else
                0x96705d59581100004c2cad0928001d93
    else
      if i.val / 16 < 29 then
        if i.val / 16 < 24 then
          if i.val / 16 < 21 then
            if i.val / 16 < 20 then
              0x113a60a9bb2200481a1c52760edd367f
            else
              0xb5a11c963c720aaf541106cd4a000011
          else
            if i.val / 16 < 22 then
              0x93009318000000001a000000733a3306
            else
              if i.val / 16 < 23 then
                0xa53e7f00f506170f81380a393c3d1c96
              else
                0x386d54a54ca5610d4c38085e815a1300
        else
          if i.val / 16 < 26 then
            if i.val / 16 < 25 then
              0x7486c000a54c710405501440302c5d60
            else
              0x62a3c930025a58560e141f00cb40b91a
          else
            if i.val / 16 < 27 then
              0x285f000024990063a32c7600005c0008
            else
              if i.val / 16 < 28 then
                0x7d0020af5c2a0217df77606c1188
              else
                0x750b854c0644101ccf44241854260935
      else
        if i.val / 16 < 34 then
          if i.val / 16 < 31 then
            if i.val / 16 < 30 then
              0xa12a28633a00243838025a5a9d001497
            else
              0x806f0d00114ca5dd2e000093186c1027
          else
            if i.val / 16 < 32 then
              0xe4acd2361b50d003a212e00282e0f00
            else
              if i.val / 16 < 33 then
                0x16ef3a002e4a08612b6b004d00875b00
              else
                0x2aaf2ab542c3000028f51a2a42c30f23
        else
          if i.val / 16 < 36 then
            if i.val / 16 < 35 then
              0x62187b763696365e745669b363040d99
            else
              0x742e1e663c950706cf03601e1e3c2a2a
          else
            if i.val / 16 < 37 then
              0x83835c26262826106416996b882a935f
            else
              if i.val / 16 < 38 then
                0x93066e382b96160e161631213a081183
              else
                0x5e02a7022658
  signedField block 8 (i.val % 16)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 1000000 in
private theorem step4 : step v0 v3 (coefficient 3) = v4 := by
  have h : ∀ i : State, step v0 v3 (coefficient 3) i = v4 i := by
    decide +kernel
  exact funext h

set_option maxRecDepth 10000 in
set_option maxHeartbeats 1000000 in
private theorem value4 : horner v0 4 = v4 := by
  rw [horner, value3]
  exact step4

def v5 (i : State) : ℤ :=
  let block : ℕ := if i.val / 16 < 19 then
      if i.val / 16 < 9 then
        if i.val / 16 < 4 then
          if i.val / 16 < 2 then
            if i.val / 16 < 1 then
              0x2a9f500e44886548b90a154cb3d50984a289
            else
              0x481d162ad6aa95b2c85011428a0769959a19
          else
            if i.val / 16 < 3 then
              0x50ae0947f0e95450181a2440030142e5007d
            else
              0x41851b2b5541c152ad250acb1251d3382e77
        else
          if i.val / 16 < 6 then
            if i.val / 16 < 5 then
              0x3b8010a457cc093cc104a5c142213d0400a2
            else
              0x1cba019e50a444e49b34b6454924f85c104e
          else
            if i.val / 16 < 7 then
              0xc2660a0a2aa50255f7b908fe173e151425c
            else
              if i.val / 16 < 8 then
                0x5c345147e3d29d5c3f3d505a01d72c302820
              else
                0x1c84562b51b9dc3aa48680020100b80e76a4
      else
        if i.val / 16 < 14 then
          if i.val / 16 < 11 then
            if i.val / 16 < 10 then
              0x4aa5a836081b142bd8d8381a650e1498400
            else
              0x1d1a0aa0023d8dae67545200055439193c8b
          else
            if i.val / 16 < 12 then
              0x10801be005a8008c1611a4c0000000715eee
            else
              if i.val / 16 < 13 then
                0x8127978c55a9e132220ba90d3115f328081d
              else
                0x96c7e12591011522704526c0000000020e22
        else
          if i.val / 16 < 16 then
            if i.val / 16 < 15 then
              0x2107d6c75002d0bad815249dc7756a14f101
            else
              0x2a80010000e20438556d8496633071d18269
          else
            if i.val / 16 < 17 then
              0x6838ce9311c81cf80550b80003958a00a8b1
            else
              if i.val / 16 < 18 then
                0x8864aa00550a0f0a5348014200000b8f531
              else
                0x658c012694cab400000a38031553a8016804
    else
      if i.val / 16 < 29 then
        if i.val / 16 < 24 then
          if i.val / 16 < 21 then
            if i.val / 16 < 20 then
              0x4a11abe2349a8000393c1f4d24b0b2592611
            else
              0x240d4090d1b9dc0c020f984c0375280000d4
          else
            if i.val / 16 < 22 then
              0x200022650000000002c80000006cad4941e
            else
              if i.val / 16 < 23 then
                0x6697022002907910d468c940cce01cec090d
              else
                0xa23102000e1b17a1a2c8e56c175cc342000
        else
          if i.val / 16 < 26 then
            if i.val / 16 < 25 then
              0x6b99d1a0019a6dee225046c8c8d762791683
            else
              0x3f8343a21681ce1a636b1195400072348ea7
          else
            if i.val / 16 < 27 then
              0x1b3ac00000e15401632c075cb0c0041400b6
            else
              if i.val / 16 < 28 then
                0x12001801d728048220841f4f9bce855
              else
                0xa7960e1c101f0d4181a2450e170fa85a874
      else
        if i.val / 16 < 34 then
          if i.val / 16 < 31 then
            if i.val / 16 < 30 then
              0x1aa306c830200028200e341b6731c801d00c
            else
              0x5291590006a16466961d8000004199bd7cca
          else
            if i.val / 16 < 32 then
              0x3f02c6e32a99550000232497600489f5c800
            else
              if i.val / 16 < 33 then
                0x5b0b84e005d82c8553c68dc013100051da00
              else
                0x1f008a4483384c0000341486c3e3384da832
        else
          if i.val / 16 < 36 then
            if i.val / 16 < 35 then
              0x8f8cc1c4b49b2c2e178598c1472719383487
            else
              0x858ec24b31d0ccf4ae1fb09060a091fc7c8c
          else
            if i.val / 16 < 37 then
              0x648aceea91d129366a0bad90e372a8f95eeb
            else
              if i.val / 16 < 38 then
                0x21826239c6b7d6cd608040e8924ba88c2c9
              else
                0xca1008841530d
  signedField block 9 (i.val % 16)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 1000000 in
private theorem step5 : step v0 v4 (coefficient 4) = v5 := by
  have h : ∀ i : State, step v0 v4 (coefficient 4) i = v5 i := by
    decide +kernel
  exact funext h

set_option maxRecDepth 10000 in
set_option maxHeartbeats 1000000 in
private theorem value5 : horner v0 5 = v5 := by
  rw [horner, value4]
  exact step5

def v6 (i : State) : ℤ :=
  let block : ℕ := if i.val / 16 < 19 then
      if i.val / 16 < 9 then
        if i.val / 16 < 4 then
          if i.val / 16 < 2 then
            if i.val / 16 < 1 then
              0x6103c1d4a50757c0943c0557c044602513c06020
            else
              0x1b48c2111c1f1255d01d2b464291455505c7b144
          else
            if i.val / 16 < 3 then
              0xc0253b4c10808524095520351904d0504943480
            else
              0x2a090670052d0955711819118340b407400074f9
        else
          if i.val / 16 < 6 then
            if i.val / 16 < 5 then
              0x324001146418031244101902d22030164150006d
            else
              0x511014113c1e4f44b030381742e4e8215311c031
          else
            if i.val / 16 < 7 then
              0x6c08d114510f06d2844856059195092e0d50c505
            else
              if i.val / 16 < 8 then
                0x9530000910d470365e01401529424244f5364cd
              else
                0x754c1b0450f5210806d1c4001e014224f92e06d
      else
        if i.val / 16 < 14 then
          if i.val / 16 < 11 then
            if i.val / 16 < 10 then
              0x2c15c19451050c45655c12088580ad3c4c124400
            else
              0x344510f000701d8345d12d0910005d1c0614a4b0
          else
            if i.val / 16 < 12 then
              0x2e4005a40001464184294c23000000000f174061
            else
              if i.val / 16 < 13 then
                0xc49164148285e528030424251f0f4244002c5d0
              else
                0x460480e064094a40749500039000000000082030
        else
          if i.val / 16 < 16 then
            if i.val / 16 < 15 then
              0x710d84243400065124882e4e8184c94704579419
            else
              0x214001c0001c4a13445d074a12e51c8002d0407c
          else
            if i.val / 16 < 17 then
              0x295581d0243e55c2e0710c5850001d1b160354b8
            else
              if i.val / 16 < 18 then
                0x3a14426400000902b4a92140025000002201412c
              else
                0x6a549191102351800000365856c0d00d000194a8
    else
      if i.val / 16 < 29 then
        if i.val / 16 < 24 then
          if i.val / 16 < 21 then
            if i.val / 16 < 20 then
              0x1b4c1121308c145000f92b480215150a57c06488
            else
              0x4717c1651d0f521011a8405140560c2a40000025
          else
            if i.val / 16 < 22 then
              0x2a0003a05c000000000019000000006704519011
            else
              if i.val / 16 < 23 then
                0x7b10522000980111206d4c0b4010003e4b81651d
              else
                0x1e409285604d4c457090314752b571760711e000
        else
          if i.val / 16 < 26 then
            if i.val / 16 < 25 then
              0x345d18a4005a039560302b44818404565292c121
            else
              0x30560740b92b4890b04d48461000008000470070
          else
            if i.val / 16 < 27 then
              0x2b558000001c57c001d834024244f500045000ad
            else
              if i.val / 16 < 28 then
                0x3e0001355c1250d1b448710d8215290b5b5
              else
                0x2413c821350952934495520351c01d404301948c
      else
        if i.val / 16 < 34 then
          if i.val / 16 < 31 then
            if i.val / 16 < 30 then
              0x5f1452b4a82c400054cd344ad074895100040504
            else
              0x494a407400094c55a17c08400000f42012924400
          else
            if i.val / 16 < 32 then
              0x2452d83080491841d400304080c0001203c29400
            else
              if i.val / 16 < 33 then
                0x48620164000c12d165244b0880012c000a455000
              else
                0x205a83051c02200000001466014481022001b480
        else
          if i.val / 16 < 36 then
            if i.val / 16 < 35 then
              0x1208022115065a9225712244d2212c5603124158
            else
              0x22421284b93451c0d4d978091484512846520545
          else
            if i.val / 16 < 37 then
              0x711183e48c074ed0c0d14c521560886d48174158
            else
              if i.val / 16 < 38 then
                0x3d015090754b169425211344d1d0080b46d451c4
              else
                0x2b414530142302c
  signedField block 10 (i.val % 16)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 1000000 in
private theorem step6 : step v0 v5 (coefficient 5) = v6 := by
  have h : ∀ i : State, step v0 v5 (coefficient 5) i = v6 i := by
    decide +kernel
  exact funext h

set_option maxRecDepth 10000 in
set_option maxHeartbeats 1000000 in
private theorem value6 : horner v0 6 = v6 := by
  rw [horner, value5]
  exact step6

def v7 (i : State) : ℤ :=
  let block : ℕ := if i.val / 16 < 19 then
      if i.val / 16 < 9 then
        if i.val / 16 < 4 then
          if i.val / 16 < 2 then
            if i.val / 16 < 1 then
              0x1c16842611440e9505181e479221a82a0190a078
            else
              0x445510a0406a1d83d1b14f4043043d36048120d9
          else
            if i.val / 16 < 3 then
              0x2a1a9071b0344e8504b03e578244813e5d822470
            else
              0x20692a2449f44d01018384b50e5c8316794a19c
        else
          if i.val / 16 < 6 then
            if i.val / 16 < 5 then
              0x4a0006300492251444e00e52c344180a61c00115
            else
              0x205e93e7381e5985651c2a0f4146e16808c424e9
          else
            if i.val / 16 < 7 then
              0x5b5bc7404519549252f8480195a0405b43c30000
            else
              if i.val / 16 < 8 then
                0x6a54c54479225103d44d4261c6a4096a23918460
              else
                0x50115020c581e8345797b000104410a12898179
      else
        if i.val / 16 < 14 then
          if i.val / 16 < 11 then
            if i.val / 16 < 10 then
              0x4e40479438105e17806c741094d5801400068400
            else
              0x2a4a51940006178ac2509f6b90009c2e06904490
          else
            if i.val / 16 < 12 then
              0x1b0008a000910911a4911a409000000005010221
            else
              if i.val / 16 < 13 then
                0x945118e468b205818418101414e1985a641014a1
              else
                0x642087806c3043c4404d545a800000000002e018
        else
          if i.val / 16 < 16 then
            if i.val / 16 < 15 then
              0x6c4a94c4e00016d1a349146e1885281018c161b8
            else
              0x3a00042400141741a09c58094530b9504d538138
          else
            if i.val / 16 < 17 then
              0x6a4a8606a0250595b4a83010900014501790f0b0
            else
              if i.val / 16 < 18 then
                0x44d9500006a541305e4540002a00000179425b8
              else
                0x8b0110e4086f01800000185095b628380005b40d
    else
      if i.val / 16 < 29 then
        if i.val / 16 < 24 then
          if i.val / 16 < 21 then
            if i.val / 16 < 20 then
              0x52439be0690243d000943047054078246a151008
            else
              0x2e5113c2b0581e8021e5320202446979000001e9
          else
            if i.val / 16 < 22 then
              0x34000444800000000001b000000002a20c38441
            else
              if i.val / 16 < 23 then
                0x12000020008944150639531c8022794a2603c2b0
              else
                0x1e5815d0511a1e11b021490814451c0c5ec10400
        else
          if i.val / 16 < 26 then
            if i.val / 16 < 25 then
              0xac2508a0003a5a8480184f5d01a4e83e4112426c
            else
              0x6c1352846c6f58048060594696a400504e806110
          else
            if i.val / 16 < 27 then
              0x609c0000014079001780e4096a239001d000111
            else
              if i.val / 16 < 28 then
                0x404002045976089445416c4a968160356a8
              else
                0x1a7382e068304c1054b03e5782e128320a879551
      else
        if i.val / 16 < 34 then
          if i.val / 16 < 31 then
            if i.val / 16 < 30 then
              0x4446906008014001e4601a1bd58180204007a4f9
            else
              0x7603c6c4007a5243a6a11c00000111171605a641
          else
            if i.val / 16 < 32 then
              0x1e4b41a4cd71070424000e54d6d0002016884400
            else
              if i.val / 16 < 33 then
                0x335790a4006d0b4065c488020001b8000c136000
              else
                0x15e5000b92b0e500000296250e0052b0e58e4cd
        else
          if i.val / 16 < 36 then
            if i.val / 16 < 35 then
              0x8205c424785122c0a11c7d060345592a0e90848d
            else
              0x7d0702514c2a4b9224f5135a19b0452516801469
          else
            if i.val / 16 < 37 then
              0x40b5670213141c47015230cd23420aa0051009c
            else
              if i.val / 16 < 38 then
                0x44491a8081882284c5650a4296054d4b11508010
              else
                0x600410444108520
  signedField block 10 (i.val % 16)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 1000000 in
private theorem step7 : step v0 v6 (coefficient 6) = v7 := by
  have h : ∀ i : State, step v0 v6 (coefficient 6) i = v7 i := by
    decide +kernel
  exact funext h

set_option maxRecDepth 10000 in
set_option maxHeartbeats 1000000 in
private theorem value7 : horner v0 7 = v7 := by
  rw [horner, value6]
  exact step7

def v8 (i : State) : ℤ :=
  let block : ℕ := if i.val / 16 < 19 then
      if i.val / 16 < 9 then
        if i.val / 16 < 4 then
          if i.val / 16 < 2 then
            if i.val / 16 < 1 then
              0x6b5ad711e4045412c02108501180c1504e118050
            else
              0x36071180f1404e49d414731150920c6b4e1704a1
          else
            if i.val / 16 < 3 then
              0xd5005b0191a02d02458000e1344506012178149
            else
              0xc0317544c0d4ec655cd024b52c6150119040544
        else
          if i.val / 16 < 6 then
            if i.val / 16 < 5 then
              0x240001b515325484d0d905075121112f0ad00124
            else
              0x246f8267013b1212849d62675351482254c2b51c
          else
            if i.val / 16 < 7 then
              0x634451c4b80d1342a27173444071ec434dc170e4
            else
              if i.val / 16 < 8 then
                0x401712d0a41f1358e1b91c4ad650e10e2485f084
              else
                0x2113159459694a41a1280b0004f4314010443528
      else
        if i.val / 16 < 14 then
          if i.val / 16 < 11 then
            if i.val / 16 < 10 then
              0xe1953c0500c4c4581e5654a41e451580d060000
            else
              0x490190d0007c6851e5d40d5d800074514905d079
          else
            if i.val / 16 < 12 then
              0x5300070000130d1240541469d00000001609458c
            else
              if i.val / 16 < 13 then
                0x521342a55162700385117b0b02e521491342c1bd
              else
                0x805f12016521071044ec2d1110000000000bf511
        else
          if i.val / 16 < 16 then
            if i.val / 16 < 15 then
              0x4941d90105001a41c5d835148630903c46dc0018
            else
              0xb4002b400170143b074364a82e01c8b4e8364b9
          else
            if i.val / 16 < 17 then
              0x6517d076257c135434891724800084594b937038
            else
              if i.val / 16 < 18 then
                0x94a12040029009490b01f40050400001891c58d
              else
                0x8e1d805179115cd000005f248636294140069054
    else
      if i.val / 16 < 29 then
        if i.val / 16 < 24 then
          if i.val / 16 < 21 then
            if i.val / 16 < 20 then
              0x4d0d89c451a760c001f0491491f55c150483646c
            else
              0x234711a4b0694a40b4b55127d0f2552c000000f4
          else
            if i.val / 16 < 22 then
              0x15000094e100000000005940000000754590242c
            else
              if i.val / 16 < 23 then
                0x704e41b0007d42c2a5b45c6150b5904110d1a4b0
              else
                0x3b148051617e0c4795cd1e19c671ac7842c4f400
        else
          if i.val / 16 < 26 then
            if i.val / 16 < 25 then
              0x1e5d4a4000275117351173195240c1a41741e46c
            else
              0x64796f54c6e0ad31445a3090290008b4c17c535
          else
            if i.val / 16 < 27 then
              0x3d1950000017101002852c4e10e248000710019c
            else
              if i.val / 16 < 28 then
                0x1040014135485e0360a94941d2254c3a0f4
              else
                0xc701bf5f82116853058000e151501510353c071
      else
        if i.val / 16 < 34 then
          if i.val / 16 < 31 then
            if i.val / 16 < 30 then
              0x1c6543d0302c000084843b1b8364ad24400be099
            else
              0x39071050003d0782744836400000247d54c49134
          else
            if i.val / 16 < 32 then
              0x291d49544d3b5ad710003601c4b400385ad79000
            else
              if i.val / 16 < 33 then
                0x7f1892f0004b5d4110ed8f4390018d000246b400
              else
                0x160b53408d4a60900000065f5140584a6096d04d
        else
          if i.val / 16 < 36 then
            if i.val / 16 < 35 then
              0x7c5f52915c36638401ac05045120a15f51c73414
            else
              0x50d92a0b84901c1f2386e5801b0b82a01c16254
          else
            if i.val / 16 < 37 then
              0x6c4b5510b10116c2754c531fc050393d05894595
            else
              if i.val / 16 < 38 then
                0x903c8959c8f5c09028c180600741c1d5249f5b1
              else
                0x144314c4312c4c5
  signedField block 10 (i.val % 16)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 1000000 in
private theorem step8 : step v0 v7 (coefficient 7) = v8 := by
  have h : ∀ i : State, step v0 v7 (coefficient 7) i = v8 i := by
    decide +kernel
  exact funext h

set_option maxRecDepth 10000 in
set_option maxHeartbeats 1000000 in
private theorem value8 : horner v0 8 = v8 := by
  rw [horner, value7]
  exact step8

def v9 (i : State) : ℤ :=
  let block : ℕ := if i.val / 16 < 19 then
      if i.val / 16 < 9 then
        if i.val / 16 < 4 then
          if i.val / 16 < 2 then
            if i.val / 16 < 1 then
              0x1a24c488190122580280a10a0340408410a028010811
            else
              0x2e0440a00903825c4408f028028038101160140680d0
          else
            if i.val / 16 < 3 then
              0x180240a0931440344d00d11a0504780302005c430800
            else
              0xa008038ae1600104801602005c0a08f120094100a11
        else
          if i.val / 16 < 6 then
            if i.val / 16 < 5 then
              0x142001208a0482700700800a2284c80810c038400060
            else
              0x1604c0b01d11805c460091182204603a0302244b0080
          else
            if i.val / 16 < 7 then
              0x2e048458840300540a09f10821c4a088122040418081
            else
              if i.val / 16 < 8 then
                0x1203c4800710c2204308c0120384a803012270018081
              else
                0x18450a21482885101b0162000180a0080804e89b0
      else
        if i.val / 16 < 14 then
          if i.val / 16 < 11 then
            if i.val / 16 < 10 then
              0x480400e0101140600f08c01425c1181c120250470000
            else
              0x1e00c0c000000000180b01600800000c10c2100b0841
          else
            if i.val / 16 < 12 then
              0x122000b08005c23c0200e01803000000000040450120
            else
              if i.val / 16 < 13 then
                0x380380e00e07027c510081102140d89712009c0080b0
              else
                0x282204b0860200084488412005840000000000050081
        else
          if i.val / 16 < 16 then
            if i.val / 16 < 15 then
              0x440580100a1000080303e0180e80900a1120904f88e1
            else
              0x1a2000b00000e2544808c1142504509802c0100401b1
          else
            if i.val / 16 < 17 then
              0x2a0340c02610e2000880a10600c00000014218080840
            else
              if i.val / 16 < 18 then
                0x2034090800240680481f122200028000000680480d1
              else
                0x44210428820242580000000600c0b8061142000100b1
    else
      if i.val / 16 < 29 then
        if i.val / 16 < 24 then
          if i.val / 16 < 21 then
            if i.val / 16 < 20 then
              0x2a0204f88c018040400071120000888201c098050881
            else
              0x8088108a4148288420300222280508c03e200000130
          else
            if i.val / 16 < 22 then
              0x16200008050000000000000c0000000000e288480010
            else
              if i.val / 16 < 23 then
                0x1a0204408004c0040782c01e23c42025040274508a41
              else
                0x180400a884012260060070282600309812402c418000
        else
          if i.val / 16 < 26 then
            if i.val / 16 < 25 then
              0x602c055080030058420881280284200301c258420b01
            else
              0x2628c0580912404c4500201c0100900002c00c000081
          else
            if i.val / 16 < 27 then
              0x102280000000e2340000002820c0489c00002c400061
            else
              if i.val / 16 < 28 then
                0x70000060000b88612e03c11016030264420421
              else
                0x4074450091200200508d11a050430a01222300e0110
      else
        if i.val / 16 < 34 then
          if i.val / 16 < 31 then
            if i.val / 16 < 30 then
              0x44010440850020000280812024805093116000098160
            else
              0x2e208478000260504c02600c00000012010264480270
          else
            if i.val / 16 < 32 then
              0xe25046008004234488000102440f08000c04c4c8000
            else
              if i.val / 16 < 33 then
                0xe2680300003c250438821142080000d10001c058000
              else
                0x102c00a0840040600000000609808088104060160080
        else
          if i.val / 16 < 36 then
            if i.val / 16 < 35 then
              0x102204b802014288420181282080c80c01a0200381a0
            else
              0x282180a08a11e0600308611803818084028250440841
          else
            if i.val / 16 < 37 then
              0x1005c108980200504488a11221c4d0020842204500a0
            else
              if i.val / 16 < 38 then
                0x24028530980142584100e0020040c011014218050080
              else
                0xe08a00c2280c00a0
  signedField block 11 (i.val % 16)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 1000000 in
private theorem step9 : step v0 v8 (coefficient 8) = v9 := by
  have h : ∀ i : State, step v0 v8 (coefficient 8) i = v9 i := by
    decide +kernel
  exact funext h

set_option maxRecDepth 10000 in
set_option maxHeartbeats 1000000 in
private theorem value9 : horner v0 9 = v9 := by
  rw [horner, value8]
  exact step9

def v10 (i : State) : ℤ :=
  let block : ℕ := if i.val / 16 < 19 then
      if i.val / 16 < 9 then
        if i.val / 16 < 4 then
          if i.val / 16 < 2 then
            if i.val / 16 < 1 then
              0x90120b0521180611846010000000402804118400
            else
              0x5c4415842060081980c098500181011848010021
          else
            if i.val / 16 < 3 then
              0x54491080d06459034430585c0080006854018510
            else
              0x144102c0c0404e1381302c4404c1504863184101
        else
          if i.val / 16 < 6 then
            if i.val / 16 < 5 then
              0x800058100701a1644503c0c0545203448000181
            else
              0x107a1202d06c590044e1602604c7215c0a034131
          else
            if i.val / 16 < 7 then
              0x2c05030151604d1142b05c0f00c511340514c4b0
            else
              if i.val / 16 < 8 then
                0x24590244d0344b074410040803c4b040521644d0
              else
                0x2c4c024050ec0b0645a1144006c04184450341a1
      else
        if i.val / 16 < 14 then
          if i.val / 16 < 11 then
            if i.val / 16 < 10 then
              0x604e00c491104b120510440b16c5804053034400
            else
              0x1441160400380f0980704060100021340610c460
          else
            if i.val / 16 < 12 then
              0x3c4006440030020184312855000000001015c1b1
            else
              if i.val / 16 < 13 then
                0x68591304a1e01212052044461581905c6d10c150
              else
                0x900703053004570180e1245a000000000006c120
        else
          if i.val / 16 < 16 then
            if i.val / 16 < 15 then
              0x41513447000151187814c7216c4200816048480
            else
              0x6400034000344702c4214c05034631341d114160
          else
            if i.val / 16 < 17 then
              0x3c441146b094500340e04c420000b12406014661
            else
              if i.val / 16 < 18 then
                0x4c421500001c4d1104b17000028000000d104060
              else
                0x346613c1201413000000644202c1601c00054471
    else
      if i.val / 16 < 29 then
        if i.val / 16 < 24 then
          if i.val / 16 < 21 then
            if i.val / 16 < 20 then
              0x34451ac0a1541010025110510701910c5b134111
            else
              0x1c66190000ec0b020501185b00c1202c400001e1
          else
            if i.val / 16 < 22 then
              0x1c4004c48000000000004c000000002c0502c461
            else
              if i.val / 16 < 23 then
                0x100b04440008061283116415020631140d090000
              else
                0x6c4201c080a84b1441403423130481200516c000
        else
          if i.val / 16 < 26 then
            if i.val / 16 < 25 then
              0x9807018400145a05c12098510184615843118120
            else
              0x341b1540f1545a00c420a04611c40034061380b0
          else
            if i.val / 16 < 27 then
              0x285000000034400000f04c0b040521000c0000c1
            else
              if i.val / 16 < 28 then
                0x1040000100500615c4a0041515c000745d0
              else
                0x42d06c2a1044a038430585c034210185510c441
      else
        if i.val / 16 < 34 then
          if i.val / 16 < 31 then
            if i.val / 16 < 30 then
              0x98591284510c000100d02c5514c1a010400e8480
            else
              0x2057030000784d0145b15c00000071980005c6d1
          else
            if i.val / 16 < 32 then
              0x341414808138640b040014400600002012048400
            else
              if i.val / 16 < 33 then
                0x84d134400601413c0e1840f0000600006018400
              else
                0x1c1014c0713c0300000004420244703c030c4481
        else
          if i.val / 16 < 36 then
            if i.val / 16 < 35 then
              0x1c2602c591340d184481180205441110531501e1
            else
              0x18170140d114631345d1040d148151140311c191
          else
            if i.val / 16 < 37 then
              0x300404044148420384e128021784f0740705c100
            else
              if i.val / 16 < 38 then
                0x1c430ac23184191346810842114400301816c0c0
              else
                0x600413004110431
  signedField block 10 (i.val % 16)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 1000000 in
private theorem step10 : step v0 v9 (coefficient 9) = v10 := by
  have h : ∀ i : State, step v0 v9 (coefficient 9) i = v10 i := by
    decide +kernel
  exact funext h

set_option maxRecDepth 10000 in
set_option maxHeartbeats 1000000 in
private theorem value10 : horner v0 10 = v10 := by
  rw [horner, value9]
  exact step10

def v11 (i : State) : ℤ :=
  let block : ℕ := if i.val / 16 < 19 then
      if i.val / 16 < 9 then
        if i.val / 16 < 4 then
          if i.val / 16 < 2 then
            if i.val / 16 < 1 then
              0x2c0d1344f0104412004110041000812044110041
            else
              0x2440010481001112c570140711c0d05444130400
          else
            if i.val / 16 < 3 then
              0x30530480b144400340911c45110440100b12c090
            else
              0x140b0104100c4502c4813c4a13c081184d0340a0
        else
          if i.val / 16 < 6 then
            if i.val / 16 < 5 then
              0x80001c071184400c151100202c4201405100020
            else
              0x104b01c5710003034021184b1044413c42010090
          else
            if i.val / 16 < 7 then
              0x180a120420044002815134420184902802030480
            else
              if i.val / 16 < 8 then
                0x4c0310c060080713806114451100712449000040
              else
                0x2800010410100304442048400100004047020420
      else
        if i.val / 16 < 14 then
          if i.val / 16 < 11 then
            if i.val / 16 < 10 then
              0x184b10400000000201612c4213c440301c040000
            else
              0x803104400184f1104700c4a0000700c4602c081
          else
            if i.val / 16 < 12 then
              0x18400404000404118011084d100000000c0100d0
            else
              if i.val / 16 < 13 then
                0x10030084c1085402042024080084301c04024000
              else
                0x105410012110471104500c021000000000044420
        else
          if i.val / 16 < 16 then
            if i.val / 16 < 15 then
              0x1045150000001601042004441340202047050061
            else
              0x10000000e0000701c0a0084a12449054421
          else
            if i.val / 16 < 17 then
              0x10181040510c0c02810130480000a0105c008101
            else
              if i.val / 16 < 18 then
                0x10400100001c0d00c4112c400204000000014431
              else
                0x1800010140284810000000080182010000058120
    else
      if i.val / 16 < 29 then
        if i.val / 16 < 24 then
          if i.val / 16 < 21 then
            if i.val / 16 < 20 then
              0x10054421344d0000300c4902c421044f008441
            else
              0xc471240101003030491104b12c0400440000110
          else
            if i.val / 16 < 22 then
              0x480001044100000000004840000000104103c4c0
            else
              if i.val / 16 < 23 then
                0x3048010400244c0140100c481304d01c08124010
              else
                0x403800010400584c10c030600702052110000
        else
          if i.val / 16 < 26 then
            if i.val / 16 < 25 then
              0x10470300001442134420140b118081500b020430
            else
              0x2c4f1000612c081244802c0601c0002448118471
          else
            if i.val / 16 < 27 then
              0x104d10000000041000f13c071244900008100180
            else
              if i.val / 16 < 28 then
                0x100c02c4b024450104513c50024090
              else
                0x2c17144441104401c0911c4510c4d0104c104000
      else
        if i.val / 16 < 34 then
          if i.val / 16 < 31 then
            if i.val / 16 < 30 then
              0x1c490104502400010040000b01c081104002c071
            else
              0x444715c00044030144f04040000010145001c040
          else
            if i.val / 16 < 32 then
              0x1806010050484b0344004002004000204d13c000
            else
              if i.val / 16 < 33 then
                0x380001400004060081213c4c1000310007054400
              else
                0x1809170031184a1000000c49100060184a104050
        else
          if i.val / 16 < 36 then
            if i.val / 16 < 35 then
              0x50451084210846040470040802c4d06049030431
            else
              0x410128021080a1080e0185000c0202806118090
          else
            if i.val / 16 < 37 then
              0x204a1280811852008470080e00c4c124060100d1
            else
              if i.val / 16 < 38 then
                0x40b0144303c501500b00000004020080202c481
              else
                0x100000000020491
  signedField block 10 (i.val % 16)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 1000000 in
private theorem step11 : step v0 v10 (coefficient 10) = v11 := by
  have h : ∀ i : State, step v0 v10 (coefficient 10) i = v11 i := by
    decide +kernel
  exact funext h

set_option maxRecDepth 10000 in
set_option maxHeartbeats 1000000 in
private theorem value11 : horner v0 11 = v11 := by
  rw [horner, value10]
  exact step11

def v12 (i : State) : ℤ :=
  let block : ℕ := if i.val / 16 < 19 then
      if i.val / 16 < 9 then
        if i.val / 16 < 4 then
          if i.val / 16 < 2 then
            if i.val / 16 < 1 then
              0x884e0780a1204c00004100000000000004000041
            else
              0x5008010000304e03852148061484205800000000
          else
            if i.val / 16 < 3 then
              0x48081384005012110440300c12000010040304c1
            else
              0x30481080e1280a0184a140061404205804050460
        else
          if i.val / 16 < 6 then
            if i.val / 16 < 5 then
              0x2040028461504c0380c0484614000008021000e0
            else
              0x180204814818110560104e1381400016128420
          else
            if i.val / 16 < 7 then
              0x284a0205003802120441284e118061284a0380e1
            else
              if i.val / 16 < 8 then
                0x20501084e13802020080300210848040081380e1
              else
                0x844118040684a1500c02800038440800a1184c0
      else
        if i.val / 16 < 14 then
          if i.val / 16 < 11 then
            if i.val / 16 < 10 then
              0x3006120500100610002008061500c12020120400
            else
              0x184c0380000002050521280c0000210800008441
          else
            if i.val / 16 < 12 then
              0x28000400003848000021000210000000080404a0
            else
              if i.val / 16 < 13 then
                0x300e03010050481200001840030581381a0204e1
              else
                0x405800002018581204a008481000000000008400
        else
          if i.val / 16 < 16 then
            if i.val / 16 < 15 then
              0x84e04046000021401403814028081000a1204c1
            else
              0x4840028400380a128021404812016018140300c1
          else
            if i.val / 16 < 17 then
              0x8520080a140121284c0381410002118141281c0
            else
              if i.val / 16 < 18 then
                0x380002040008441084802840000000000c030021
              else
                0x205c048541280a10000038141284c018000084a1
    else
      if i.val / 16 < 29 then
        if i.val / 16 < 24 then
          if i.val / 16 < 21 then
            if i.val / 16 < 20 then
              0x8441104000842000100084c1284e008400000a0
            else
              0x281c060441684a14806008020084a120000000e0
          else
            if i.val / 16 < 22 then
              0x2840038000000000000008000000000804040021
            else
              if i.val / 16 < 23 then
                0xe12800018021001a040420480402846160441
              else
                0x481412840070061080a03046028421000a038400
        else
          if i.val / 16 < 26 then
            if i.val / 16 < 25 then
              0x50521404000848128400480200010000021104a1
            else
              0x140384a0100611802138000084001810000020
          else
            if i.val / 16 < 27 then
              0x280a1000003800000020404804008100081000a1
            else
              if i.val / 16 < 28 then
                0x121100c150000084e00012150161
              else
                0x20481085c01854118040300c1081410812020480
      else
        if i.val / 16 < 34 then
          if i.val / 16 < 31 then
            if i.val / 16 < 30 then
              0x70020280c120400000e128040404610000060081
            else
              0x3818148400380c108400104000006128521381a0
          else
            if i.val / 16 < 32 then
              0x38460284a038221780001042018400000e028400
            else
              if i.val / 16 < 33 then
                0x384c00800018460384e0384c1000210012158000
              else
                0x20460804a00008000000300604008100080680a0
        else
          if i.val / 16 < 36 then
            if i.val / 16 < 35 then
              0x600a1184e00008180021184214004148020280a0
            else
              0x1844120480185603808020081285002046020420
          else
            if i.val / 16 < 37 then
              0x1046118040580e158060584e1280c158481404a1
            else
              if i.val / 16 < 38 then
                0x184212846038500404e00000008020184e008041
              else
                0x304401044010060
  signedField block 10 (i.val % 16)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 1000000 in
private theorem step12 : step v0 v11 (coefficient 11) = v12 := by
  have h : ∀ i : State, step v0 v11 (coefficient 11) i = v12 i := by
    decide +kernel
  exact funext h

set_option maxRecDepth 10000 in
set_option maxHeartbeats 1000000 in
private theorem value12 : horner v0 12 = v12 := by
  rw [horner, value11]
  exact step12

def v13 (i : State) : ℤ :=
  let block : ℕ := if i.val / 16 < 19 then
      if i.val / 16 < 9 then
        if i.val / 16 < 4 then
          if i.val / 16 < 2 then
            if i.val / 16 < 1 then
              0x100c0104c1000000000000000000000000000000
            else
              0x3040040400400c0400c140400100001040000000
          else
            if i.val / 16 < 3 then
              0x2044100040304805044000100000004050000041
            else
              0x1044120100404000008110000300800014130000
        else
          if i.val / 16 < 6 then
            if i.val / 16 < 5 then
              0x2040040000400812044020000304802040000000
            else
              0x10100140204c01040040100205815000020481
          else
            if i.val / 16 < 7 then
              0x1044000000404810014020080200811044000000
            else
              if i.val / 16 < 8 then
                0x1048020480200800000010000204400010100000
              else
                0x1048000080600803050110000000811008020101
      else
        if i.val / 16 < 14 then
          if i.val / 16 < 11 then
            if i.val / 16 < 10 then
              0x4040020440204000004020081204800004110400
            else
              0x2048040400200806008040501000002008120080
          else
            if i.val / 16 < 12 then
              0x1000010000400002048120480000000000010481
            else
              if i.val / 16 < 13 then
                0x2048100000800004048020400400c02058120400
              else
                0x4004000040000800000020480000000000020080
        else
          if i.val / 16 < 16 then
            if i.val / 16 < 15 then
              0x2048110400000410020120581204810010000000
            else
              0x2000020400000412000010400000812008110100
          else
            if i.val / 16 < 17 then
              0x2044020580204411048000000000410008110000
            else
              if i.val / 16 < 18 then
                0x205411048030000000000004110040
              else
                0x20081100810000000000104800000010441
    else
      if i.val / 16 < 29 then
        if i.val / 16 < 24 then
          if i.val / 16 < 21 then
            if i.val / 16 < 20 then
              0x2044150081200000008110441300812054100080
            else
              0x20101400006008010101100802004120000000c1
          else
            if i.val / 16 < 22 then
              0x1040000000000000000010000000002008010041
            else
              if i.val / 16 < 23 then
                0x20000000410018120080101412008040000
              else
                0x2040010400000001004020181104000004000000
        else
          if i.val / 16 < 26 then
            if i.val / 16 < 25 then
              0x6008000000204802008040480204000008020100
            else
              0x1008100040204402044140481204002000020080
          else
            if i.val / 16 < 27 then
              0x1000000000000000008030040001010000000041
            else
              if i.val / 16 < 28 then
                0x414000030400204815004120580
              else
                0x1054020000000000004000100200c01008120400
      else
        if i.val / 16 < 34 then
          if i.val / 16 < 31 then
            if i.val / 16 < 30 then
              0x4048110041204000000020081104400000040400
            else
              0x3008030400304802054110000000814004120581
          else
            if i.val / 16 < 32 then
              0x200001040000040104001040040000000c030400
            else
              if i.val / 16 < 33 then
                0x4120400400002000020040000400004010400
              else
                0x10110480000000000020000100000000060400
        else
          if i.val / 16 < 36 then
            if i.val / 16 < 35 then
              0x1010020481000001000000041304411008110101
            else
              0x4000000204812000000041400000008000081
          else
            if i.val / 16 < 37 then
              0x2000000081000000000000000404406000010400
            else
              if i.val / 16 < 38 then
                0x2048060181200401050100000204000000020080
              else
                0x200812008120481
  signedField block 10 (i.val % 16)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 1000000 in
private theorem step13 : step v0 v12 (coefficient 12) = v13 := by
  have h : ∀ i : State, step v0 v12 (coefficient 12) i = v13 i := by
    decide +kernel
  exact funext h

set_option maxRecDepth 10000 in
set_option maxHeartbeats 1000000 in
private theorem value13 : horner v0 13 = v13 := by
  rw [horner, value12]
  exact step13

def v14 (i : State) : ℤ :=
  let block : ℕ := if i.val / 16 < 19 then
      if i.val / 16 < 9 then
        if i.val / 16 < 4 then
          if i.val / 16 < 2 then
            if i.val / 16 < 1 then
              0x0
            else
              0x41000000000000000000000000000000
          else
            if i.val / 16 < 3 then
              0x40404141414140414041000000404140
            else
              0x40404000000000414141404040404040
        else
          if i.val / 16 < 6 then
            if i.val / 16 < 5 then
              0x414141410000000040
            else
              0x404141404040400000000041414100
          else
            if i.val / 16 < 7 then
              0x40410000004100410041400040414041
            else
              if i.val / 16 < 8 then
                0x40410041400000004100414140414041
              else
                0x40004040410041004100410000004000
      else
        if i.val / 16 < 14 then
          if i.val / 16 < 11 then
            if i.val / 16 < 10 then
              0x4100004100410041400000000000
            else
              0x41400000000000000000000000000000
          else
            if i.val / 16 < 12 then
              0x41000000000000000000000000000000
            else
              if i.val / 16 < 13 then
                0x4000404141
              else
                0x41414100000000000000000000
        else
          if i.val / 16 < 16 then
            if i.val / 16 < 15 then
              0x41000040004000000000000000000000
            else
              0x41004100404040004000004000404100
          else
            if i.val / 16 < 17 then
              0x41410000404040814081004040804180
            else
              if i.val / 16 < 18 then
                0x40000000004081408100000000804180
              else
                0x804180414100004081408140004040
    else
      if i.val / 16 < 29 then
        if i.val / 16 < 24 then
          if i.val / 16 < 21 then
            if i.val / 16 < 20 then
              0x41804100000000408140814000400040
            else
              0x404140410041004100004040000080
          else
            if i.val / 16 < 22 then
              0x40004000000000004100000040404140
            else
              if i.val / 16 < 23 then
                0x414000004041004140414000404140
              else
                0x40814000804141414100400000414100
        else
          if i.val / 16 < 26 then
            if i.val / 16 < 25 then
              0x0
            else
              0x41404141414100400000000000000000
          else
            if i.val / 16 < 27 then
              0x41000000400000004041404100000040
            else
              if i.val / 16 < 28 then
                0x4040414141410041404000
              else
                0x40410080418100414041004041404100
      else
        if i.val / 16 < 34 then
          if i.val / 16 < 31 then
            if i.val / 16 < 30 then
              0x40004140410000414041404100004041
            else
              0x410000804100408100000000400040
          else
            if i.val / 16 < 32 then
              0x41404000400000008041000000000000
            else
              if i.val / 16 < 33 then
                0x41800000004041400081008000000000
              else
                0x4000000000000000
        else
          if i.val / 16 < 36 then
            if i.val / 16 < 35 then
              0x4140000000000040414041004100
            else
              0x810000414040000000000000400000
          else
            if i.val / 16 < 37 then
              0x414000404140004141008100000000
            else
              if i.val / 16 < 38 then
                0x4141400000
              else
                0x0
  signedField block 8 (i.val % 16)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 1000000 in
private theorem step14 : step v0 v13 (coefficient 13) = v14 := by
  have h : ∀ i : State, step v0 v13 (coefficient 13) i = v14 i := by
    decide +kernel
  exact funext h

set_option maxRecDepth 10000 in
set_option maxHeartbeats 1000000 in
private theorem value14 : horner v0 14 = v14 := by
  rw [horner, value13]
  exact step14

def v15 (i : State) : ℤ :=
  let block : ℕ := if i.val / 16 < 19 then
      if i.val / 16 < 9 then
        if i.val / 16 < 4 then
          if i.val / 16 < 2 then
            if i.val / 16 < 1 then
              0x80c020101000000000000000000000000000
            else
              0x400000000004000101000020200800000000
          else
            if i.val / 16 < 3 then
              0x402050280402050280402040000002010281
            else
              0x40a050000000000081402050280402050280
        else
          if i.val / 16 < 6 then
            if i.val / 16 < 5 then
              0x8040a050000000000080
            else
              0x2010280402050280000000000402050200
          else
            if i.val / 16 < 7 then
              0x40a00000000204008000205000040a010081
            else
              if i.val / 16 < 8 then
                0x40a040081400000000400010280402050081
              else
                0x408010080408010000400010200800010000
      else
        if i.val / 16 < 14 then
          if i.val / 16 < 11 then
            if i.val / 16 < 10 then
              0x10300002040080002050000004060200
            else
              0x40a000000000000000000000000000000000
          else
            if i.val / 16 < 12 then
              0x400020000000000000000000000000020200
            else
              if i.val / 16 < 13 then
                0x81002010281
              else
                0x400008040a040000000000000000000000
        else
          if i.val / 16 < 16 then
            if i.val / 16 < 15 then
              0x408020280002040000000000000000000000
            else
              0x408010200402050000408000080002010000
          else
            if i.val / 16 < 17 then
              0x40a000000402050300404040081404050100
            else
              if i.val / 16 < 18 then
                0x400000000002040080000000000000010000
              else
                0x4010301402040000404050300400010281
    else
      if i.val / 16 < 29 then
        if i.val / 16 < 24 then
          if i.val / 16 < 21 then
            if i.val / 16 < 20 then
              0x408010000000000080002040080002040080
            else
              0x2010280408010000400000081400000000
          else
            if i.val / 16 < 22 then
              0x408010000000000000400000000402010081
            else
              if i.val / 16 < 23 then
                0x205000000205020040a010081002010280
              else
                0x404050200802050080408010200002010200
        else
          if i.val / 16 < 26 then
            if i.val / 16 < 25 then
              0x0
            else
              0x40201028040a000081000000000000000000
          else
            if i.val / 16 < 27 then
              0x40000000040000000040a010081000000081
            else
              if i.val / 16 < 28 then
                0x2050081402050200402050000
              else
                0x40a00010040c040080402040081402010200
      else
        if i.val / 16 < 34 then
          if i.val / 16 < 31 then
            if i.val / 16 < 30 then
              0x400010081408000081402050280000010081
            else
              0x802060200002040081000000000002040080
          else
            if i.val / 16 < 32 then
              0x40a010200404060000002040000004020200
            else
              if i.val / 16 < 33 then
                0x408000000002010280000000000004060000
              else
                0x20200000000000400020000000000000
        else
          if i.val / 16 < 36 then
            if i.val / 16 < 35 then
              0x800010280000020000002050081400010000
            else
              0x40a010000004040000002000000
          else
            if i.val / 16 < 37 then
              0x205000040205000040a040000000020200
            else
              if i.val / 16 < 38 then
                0x402020000000008140a000000
              else
                0x0
  signedField block 9 (i.val % 16)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 1000000 in
private theorem step15 : step v0 v14 (coefficient 14) = v15 := by
  have h : ∀ i : State, step v0 v14 (coefficient 14) i = v15 i := by
    decide +kernel
  exact funext h

set_option maxRecDepth 10000 in
set_option maxHeartbeats 1000000 in
private theorem value15 : horner v0 15 = v15 := by
  rw [horner, value14]
  exact step15

def v16 (_i : State) : ℤ := 0

set_option maxRecDepth 10000 in
set_option maxHeartbeats 1000000 in
private theorem step16 : step v0 v15 (coefficient 15) = v16 := by
  have h : ∀ i : State, step v0 v15 (coefficient 15) i = v16 i := by
    decide +kernel
  exact funext h

set_option maxRecDepth 10000 in
set_option maxHeartbeats 1000000 in
private theorem value16 : horner v0 16 = v16 := by
  rw [horner, value15]
  exact step16

set_option maxRecDepth 10000 in
set_option maxHeartbeats 1000000 in
theorem horner_annihilates : ∀ i : State, horner v0 16 i = 0 := by
  rw [value16]
  decide +kernel


end ConantCompact

end

section

namespace ConantCompact


def orbit : ℕ → State → ℤ
  | 0 => v0
  | k + 1 => step v0 (orbit k) 0

def seriesTerm (n : ℕ) : ℤ :=
  let z := orbit (n / 2)
  if n % 2 = 0 then z 0 else z 0 + z 2

def expected (n : ℕ) : ℤ :=
  if n < 22 then
    if n < 11 then
      if n < 5 then
        if n < 2 then
          if n < 1 then
            1
          else
            2
        else
          if n < 3 then
            3
          else
            if n < 4 then
              5
            else
              9
      else
        if n < 8 then
          if n < 6 then
            15
          else
            if n < 7 then
              27
            else
              48
        else
          if n < 9 then
            91
          else
            if n < 10 then
              169
            else
              325
    else
      if n < 16 then
        if n < 13 then
          if n < 12 then
            618
          else
            1201
        else
          if n < 14 then
            2319
          else
            if n < 15 then
              4527
            else
              8804
      else
        if n < 19 then
          if n < 17 then
            17227
          else
            if n < 18 then
              33649
            else
              65929
        else
          if n < 20 then
            129046
          else
            if n < 21 then
              252997
            else
              495779
  else
    if n < 33 then
      if n < 27 then
        if n < 24 then
          if n < 23 then
            972339
          else
            1906520
        else
          if n < 25 then
            3739775
          else
            if n < 26 then
              7335029
            else
              14389629
      else
        if n < 30 then
          if n < 28 then
            28227578
          else
            if n < 29 then
              55378713
            else
              108642983
        else
          if n < 31 then
            213148903
          else
            if n < 32 then
              418176700
            else
              820441299
    else
      if n < 39 then
        if n < 36 then
          if n < 34 then
            1609656953
          else
            if n < 35 then
              3158089841
            else
              6196050718
        else
          if n < 37 then
            12156483245
          else
            if n < 38 then
              23850681323
            else
              46794497819
      else
        if n < 42 then
          if n < 40 then
            91809753632
          else
            if n < 41 then
              180128888999
            else
              353409321213
        else
          if n < 43 then
            693382455013
          else
            if n < 44 then
              1360403619266
            else
              2669087380673

def col1 (i : State) : ℤ :=
  let block : ℕ := if i.val / 16 < 19 then
      if i.val / 16 < 9 then
        if i.val / 16 < 4 then
          if i.val / 16 < 2 then
            if i.val / 16 < 1 then
              0x2200240624682466
            else
              0x66646002406244
          else
            if i.val / 16 < 3 then
              0x2002220022224402
            else
              0x6464006204242002
        else
          if i.val / 16 < 6 then
            if i.val / 16 < 5 then
              0x2022600442402400
            else
              0x4048262266244220
          else
            if i.val / 16 < 7 then
              0x4242200460220040
            else
              if i.val / 16 < 8 then
                0x400020204024040
              else
                0x2222222040002060
      else
        if i.val / 16 < 14 then
          if i.val / 16 < 11 then
            if i.val / 16 < 10 then
              0x6600044644422000
            else
              0x2220264200022006
          else
            if i.val / 16 < 12 then
              0x2040420224000240
            else
              if i.val / 16 < 13 then
                0x26404020460022
              else
                0x8462242002000060
        else
          if i.val / 16 < 16 then
            if i.val / 16 < 15 then
              0x2402004424026208
            else
              0x2020022240444044
          else
            if i.val / 16 < 17 then
              0x604220240022206
            else
              if i.val / 16 < 18 then
                0x2420000220200206
              else
                0x4446220040482002
    else
      if i.val / 16 < 29 then
        if i.val / 16 < 24 then
          if i.val / 16 < 21 then
            if i.val / 16 < 20 then
              0x242400202242224
            else
              0x2404220422022000
          else
            if i.val / 16 < 22 then
              0x2022000020006200
            else
              if i.val / 16 < 23 then
                0x4040200044000604
              else
                0x2422246022026400
        else
          if i.val / 16 < 26 then
            if i.val / 16 < 25 then
              0x4240426004020062
            else
              0x2422024400004222
          else
            if i.val / 16 < 27 then
              0x600040622400400
            else
              if i.val / 16 < 28 then
                0x60224000244202
              else
                0x4862220022202200
      else
        if i.val / 16 < 34 then
          if i.val / 16 < 31 then
            if i.val / 16 < 30 then
              0x4006202020424004
            else
              0x4400024220042200
          else
            if i.val / 16 < 32 then
              0x220620020204200
            else
              if i.val / 16 < 33 then
                0x220220684060460
              else
                0x402220022002200
        else
          if i.val / 16 < 36 then
            if i.val / 16 < 35 then
              0x4244242244426004
            else
              0x4204240020220200
          else
            if i.val / 16 < 37 then
              0x6424202020442046
            else
              if i.val / 16 < 38 then
                0x4042840022002026
              else
                0x202044
  signedField block 4 (i.val % 16)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 1000000 in
private theorem colStep1 : step v0 v0 0 = col1 := by
  have h : ∀ i : State, step v0 v0 0 i = col1 i := by decide +kernel
  exact funext h

set_option maxRecDepth 10000 in
set_option maxHeartbeats 1000000 in
private theorem orbit1 : orbit 1 = col1 := by
  rw [orbit, orbit]
  exact colStep1

def col2 (i : State) : ℤ :=
  let block : ℕ := if i.val / 16 < 19 then
      if i.val / 16 < 9 then
        if i.val / 16 < 4 then
          if i.val / 16 < 2 then
            if i.val / 16 < 1 then
              0x32086238d25329423292
            else
              0x3121093248221c68190e
          else
            if i.val / 16 < 3 then
              0x21888320444190a830c6
            else
              0x8420a312421398861086
        else
          if i.val / 16 < 6 then
            if i.val / 16 < 5 then
              0x300c8920ca8120441808
            else
              0x621d253984b495062904
          else
            if i.val / 16 < 7 then
              0x8190821048710c831946
            else
              if i.val / 16 < 8 then
                0x32086310c4318ca52204
              else
                0x22084520c630042411c6
      else
        if i.val / 16 < 14 then
          if i.val / 16 < 11 then
            if i.val / 16 < 10 then
              0xb490614192439c8518c0
            else
              0x53880331883300631112
          else
            if i.val / 16 < 12 then
              0x30140520883280002948
            else
              if i.val / 16 < 13 then
                0x419d282184419ce41906
              else
                0xc29c84388421800001c4
        else
          if i.val / 16 < 16 then
            if i.val / 16 < 15 then
              0x438c6012145410681918
            else
              0x40100219465094c7114e
          else
            if i.val / 16 < 17 then
              0x3408a320ce52004238d2
            else
              if i.val / 16 < 18 then
                0x43940308c440080020ce
              else
                0x55216308008221830088
    else
      if i.val / 16 < 29 then
        if i.val / 16 < 24 then
          if i.val / 16 < 21 then
            if i.val / 16 < 20 then
              0x23106518063190e4288e
            else
              0x5308a5204e518c620008
          else
            if i.val / 16 < 22 then
              0x40106000004000081042
            else
              if i.val / 16 < 23 then
                0x419c0508c6420442388a
              else
                0x550ca542443190891840
        else
          if i.val / 16 < 26 then
            if i.val / 16 < 25 then
              0x62200619c42208662246
            else
              0x438c63210e310c0718c4
          else
            if i.val / 16 < 27 then
              0x240002300c6294802008
            else
              if i.val / 16 < 28 then
                0x2c0521863190e6188a
              else
                0x849ca43884418c451104
      else
        if i.val / 16 < 34 then
          if i.val / 16 < 31 then
            if i.val / 16 < 30 then
              0x6189040144519486010e
            else
              0x639004198a4000e51906
          else
            if i.val / 16 < 32 then
              0x320c25188061080620c0
            else
              if i.val / 16 < 33 then
                0x321002208a9380e03a00
              else
                0x338ca42000728c6420c2
        else
          if i.val / 16 < 36 then
            if i.val / 16 < 35 then
              0x529ce2290843a0c81088
            else
              0x4204a530c6218c8118c6
          else
            if i.val / 16 < 37 then
              0x838ca610845190e51950
            else
              if i.val / 16 < 38 then
                0x71946928c642084220d0
              else
                0x10240948
  signedField block 5 (i.val % 16)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 1000000 in
private theorem colStep2 : step v0 col1 0 = col2 := by
  have h : ∀ i : State, step v0 col1 0 i = col2 i := by decide +kernel
  exact funext h

set_option maxRecDepth 10000 in
set_option maxHeartbeats 1000000 in
private theorem orbit2 : orbit 2 = col2 := by
  rw [orbit, orbit1]
  exact colStep2

def col3 (i : State) : ℤ :=
  let block : ℕ := if i.val / 16 < 19 then
      if i.val / 16 < 9 then
        if i.val / 16 < 4 then
          if i.val / 16 < 2 then
            if i.val / 16 < 1 then
              0x2c90a1a28d0f3654b1e3e30a9f36
            else
              0x347193870a212420a17127079032
          else
            if i.val / 16 < 3 then
              0x287851a3c70910405942a60c091e
            else
              0x6cd1e164c4211628c14286468910
        else
          if i.val / 16 < 6 then
            if i.val / 16 < 5 then
              0x2000b287ca8c2a60399123c58022
            else
              0x587193a4cb9512a50923e5c81412
          else
            if i.val / 16 < 7 then
              0x804902228502226848c1a4c4970e
            else
              if i.val / 16 < 8 then
                0x3c60d183858c0e4058d2a4482008
              else
                0x2860a105058f1a2c0070a3c2961a
      else
        if i.val / 16 < 14 then
          if i.val / 16 < 11 then
            if i.val / 16 < 10 then
              0xa50921814f144244b1b184c50c00
            else
              0x48e8a0028a97124ce00163838d40
          else
            if i.val / 16 < 12 then
              0x2c00e002ca072620b00000099222
            else
              if i.val / 16 < 13 then
                0x5461f428041e12347952e3c80e16
              else
                0xb0a152850b8a1034500000001c12
        else
          if i.val / 16 < 16 then
            if i.val / 16 < 15 then
              0x44b0a1a005204c48f91107058850
            else
              0x38014001849316501122a785152a
          else
            if i.val / 16 < 17 then
              0x34e8e26246933a5c6001428e8942
            else
              if i.val / 16 < 18 then
                0x28c91004048b0c3800c00009902e
              else
                0x3931852245800080620543400a14
    else
      if i.val / 16 < 29 then
        if i.val / 16 < 24 then
          if i.val / 16 < 21 then
            if i.val / 16 < 20 then
              0x28b911058480122c78e304ca072e
            else
              0x44b081e50584384898d181800024
          else
            if i.val / 16 < 22 then
              0x2800a1e000000050000007840a08
            else
              if i.val / 16 < 23 then
                0x40397006020f1a30a041a14b081e
              else
                0x4d1092244f211624591169458700
        else
          if i.val / 16 < 26 then
            if i.val / 16 < 25 then
              0x5c498005c51a122088716586a010
            else
              0x34d8b162c6903828390007858a16
          else
            if i.val / 16 < 27 then
              0x14e800018b002a50a91200080022
            else
              if i.val / 16 < 28 then
                0x2b005469812347912c5c30a1a
              else
                0x68e9c2250d87104058e12485121c
      else
        if i.val / 16 < 34 then
          if i.val / 16 < 31 then
            if i.val / 16 < 30 then
              0x584853638015084c5941a5800e32
            else
              0x50b9200484972844000326030f20
          else
            if i.val / 16 < 32 then
              0x3068c104058a005c589007890d00
            else
              if i.val / 16 < 33 then
                0x2898f0024689207cb002e00b9c00
              else
                0x28e0a223c7800074c0c143c78d10
        else
          if i.val / 16 < 36 then
            if i.val / 16 < 35 then
              0x50c16301c70f1634e192a7448b1a
            else
              0x348822448a8e181c608220860a12
          else
            if i.val / 16 < 37 then
              0x80c0832642890e4050d2c345123a
            else
              if i.val / 16 < 38 then
                0x64693167c70a144890e161c89340
              else
                0xc0a3029920
  signedField block 7 (i.val % 16)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 1000000 in
private theorem colStep3 : step v0 col2 0 = col3 := by
  have h : ∀ i : State, step v0 col2 0 i = col3 i := by decide +kernel
  exact funext h

set_option maxRecDepth 10000 in
set_option maxHeartbeats 1000000 in
private theorem orbit3 : orbit 3 = col3 := by
  rw [orbit, orbit2]
  exact colStep3

def col4 (i : State) : ℤ :=
  let block : ℕ := if i.val / 16 < 19 then
      if i.val / 16 < 9 then
        if i.val / 16 < 4 then
          if i.val / 16 < 2 then
            if i.val / 16 < 1 then
              0x35270a85e2c2e8f4be4f28198cc34271a0b6
            else
              0x371d150bc65241ec901c2a13446641e8f8b2
          else
            if i.val / 16 < 3 then
              0x2c1d85c76371d0ac5840179289a542d09c7e
            else
              0x572e1a8524f101dc5e2c2c1409c5f178cc40
        else
          if i.val / 16 < 6 then
            if i.val / 16 < 5 then
              0x20000b4a87d298c096560d96452391380092
            else
              0x4e1a15cd24728944469b3d900d2532112852
          else
            if i.val / 16 < 7 then
              0x76138f07a22140308e5c158d06253149543e
            else
              if i.val / 16 < 8 then
                0x3b160dc683c178c03244138c4a63d1e1c02c
              else
                0x20180a84852188dc6a23000843237109486a
      else
        if i.val / 16 < 14 then
          if i.val / 16 < 11 then
            if i.val / 16 < 10 then
              0x933b928741934128f23f2518c6049180b000
            else
              0x4037888002a25974524f39000523a0f8dce4
          else
            if i.val / 16 < 12 then
              0x25000c800292507c8e202a0000000249107e
            else
              if i.val / 16 < 13 then
                0x53181f4f686131d852311e944a23b1f0c056
              else
                0xa42712cac4c2c8b040371500000000019052
        else
          if i.val / 16 < 16 then
            if i.val / 16 < 15 then
              0x41260986600111e91040348fc405e1689924
            else
              0x3a00128001e1291c524a060f8926a1412ca2
          else
            if i.val / 16 < 17 then
              0x31348f0961f1a94cfe5517000402a3d8a4fa
            else
              if i.val / 16 < 18 then
                0x282c9240042158c4343c000d0000025910a6
              else
                0x32471593627178000070171d940330008850
    else
      if i.val / 16 < 29 then
        if i.val / 16 < 24 then
          if i.val / 16 < 21 then
            if i.val / 16 < 20 then
              0x282b91c4054118003e311f8f0a44724064a2
            else
              0x41260b0765218850cc4c268e4641a000008c
          else
            if i.val / 16 < 22 then
              0x28000a07a0000000005600000006a120b024
            else
              if i.val / 16 < 23 then
                0x3e0f9440060090f45e2c270505e21290b076
              else
                0x473f094923f341e46621149244e8d1188400
        else
          if i.val / 16 < 26 then
            if i.val / 16 < 25 then
              0x5d14988005315170521c1f87c5a601b9c844
            else
              0x3b318ac4a251b8e8cc220f908006a168a85e
          else
            if i.val / 16 < 27 then
              0x1735800001e280009650298f478001e00092
            else
              if i.val / 16 < 28 then
                0x26c004d1a9684e371e90498530b0a072
              else
                0x5c349907e4c358745840178e8664c1612874
      else
        if i.val / 16 < 34 then
          if i.val / 16 < 31 then
            if i.val / 16 < 30 then
              0x4c1385cae300013c2c47129286e4e000d0ae
            else
              0x482c92000461094c904500000b2640b0ec7c
          else
            if i.val / 16 < 32 then
              0x34178c844341a8a800571489c0076270bc00
            else
              if i.val / 16 < 33 then
                0x26258e40027178ac686b29000a6002699000
              else
                0x30330c0823d1e800006f300e8603d1e8bc44
        else
          if i.val / 16 < 36 then
            if i.val / 16 < 35 then
              0x4e32128a419190dc4e2d33164a269148cc52
            else
              0x2d228307c40248f06019160887a0c1a0c04e
          else
            if i.val / 16 < 37 then
              0x742c080ba5f0b88c3a42130a4a43918110d6
            else
              if i.val / 16 < 38 then
                0x591c92c526b190984442210f0521b24934e8
              else
                0xc032300c97474
  signedField block 9 (i.val % 16)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 1000000 in
private theorem colStep4 : step v0 col3 0 = col4 := by
  have h : ∀ i : State, step v0 col3 0 i = col4 i := by decide +kernel
  exact funext h

set_option maxRecDepth 10000 in
set_option maxHeartbeats 1000000 in
private theorem orbit4 : orbit 4 = col4 := by
  rw [orbit, orbit3]
  exact colStep4

def col5 (i : State) : ℤ :=
  let block : ℕ := if i.val / 16 < 19 then
      if i.val / 16 < 9 then
        if i.val / 16 < 4 then
          if i.val / 16 < 2 then
            if i.val / 16 < 1 then
              0x37c960ba186318a80f72a249c941642ca3709296b28a
            else
              0x384781332a0590861bf22c1d8aa1151125987a8f6282
          else
            if i.val / 16 < 3 then
              0x2f87785d1d238c700c31844185a91c2464c8a809d1f6
            else
              0x4eca317c12e51c411b31aa320a212626057c678d50f4
        else
          if i.val / 16 < 6 then
            if i.val / 16 < 5 then
              0x1e8000a92a87acab8be2364b03493b12e3644b800242
            else
              0x490631412da4249492710a904df8ea3224cc8312015a
          else
            if i.val / 16 < 7 then
              0x6d0498f21d6228590342265685c8d61865544c95b0da
            else
              if i.val / 16 < 8 then
                0x3bc530f51a43b8608c60b24304b8cb26637c7b1a60a8
              else
                0x218540a412c4c85e8e31b2234000870d233c489321b2
      else
        if i.val / 16 < 14 then
          if i.val / 16 < 11 then
            if i.val / 16 < 10 then
              0x8a4d992e1c81a4c51203763b48617715047c610ac000
            else
              0x3c8cd88a0002608597114e51ce800013a3783c8d1354
          else
            if i.val / 16 < 12 then
              0x24c000be00025c8e0792421e8a20000000008f8fa1da
            else
              if i.val / 16 < 13 then
                0x55c5f1ef392820471de12e30c7b92525236c7f0b2142
              else
                0x9708e1212b84f8aa8c61043d44c0000000000017012e
        else
          if i.val / 16 < 16 then
            if i.val / 16 < 15 then
              0x4048409a17a000461c84143a8c88ed0f45405488e448
            else
              0x380001200001c04690d13a4681a0ec21e6105111b24a
          else
            if i.val / 16 < 17 then
              0x32cc190221a1ec629553ea56c5b00010c290f48993ca
            else
              if i.val / 16 < 18 then
                0x228a0911000448618c90dc3a0000dc0000009390c256
              else
                0x3210b12c48224c6a8000006985b1b449c2f40008c128
    else
      if i.val / 16 < 29 then
        if i.val / 16 < 24 then
          if i.val / 16 < 21 then
            if i.val / 16 < 20 then
              0x2c8a39130f4510448000f63247d8e82504848a05924e
            else
              0x3b48a0b81c64c85e84c3084c8998db17c1b800000214
          else
            if i.val / 16 < 22 then
              0x2500008a1ea00000000000570000000005f04b0c808c
            else
              if i.val / 16 < 23 then
                0x3d8369270005d8230e91762989804c19e244990b81c6
              else
                0x424ef08d2223bcc51bb1861f45592b12687446887000
        else
          if i.val / 16 < 26 then
            if i.val / 16 < 25 then
              0x5c4539800004fc4c15a12e1d87687914a5f8689aa10c
            else
              0x3a4bb8a1126224658dc2f82183c91200061052898182
          else
            if i.val / 16 < 27 then
              0x14cc88000001c094000216498998df1ec00079000256
            else
              if i.val / 16 < 28 then
                0x24700048c6295013a384749012104cc270a21aa
              else
                0x518b69701de4f8d58791844185a8de1aa4c85f12e1e0
      else
        if i.val / 16 < 34 then
          if i.val / 16 < 31 then
            if i.val / 16 < 30 then
              0x450518532762c8001270a84344491a196490000c6282
            else
              0x430aa9160004283e93f2284440000029e608270db1fc
          else
            if i.val / 16 < 32 then
              0x3485b8be1183106f8ba00051c52899000788960c3000
            else
              if i.val / 16 < 33 then
                0x268938d90002645b8b9188604990002560008a966000
              else
                0x2e0c20c21da3746e80000066cbb0e41703746e8bb118
        else
          if i.val / 16 < 36 then
            if i.val / 16 < 35 then
              0x470c110c250164640cf12629cbe13b24e60c568c3136
            else
              0x29c888341d83c8878ee18c164560861d60d06b0b8146
          else
            if i.val / 16 < 37 then
              0x6d0a207a2ea57c2e8850f24184d09b2643545c0fa322
            else
              if i.val / 16 < 38 then
                0x53c6d90d1566045f09a10c4188310214a1a490933368
              else
                0xa80d22a0349751b8
  signedField block 11 (i.val % 16)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 1000000 in
private theorem colStep5 : step v0 col4 0 = col5 := by
  have h : ∀ i : State, step v0 col4 0 i = col5 i := by decide +kernel
  exact funext h

set_option maxRecDepth 10000 in
set_option maxHeartbeats 1000000 in
private theorem orbit5 : orbit 5 = col5 := by
  rw [orbit, orbit4]
  exact colStep5

def col6 (i : State) : ℤ :=
  let block : ℕ := if i.val / 16 < 19 then
      if i.val / 16 < 9 then
        if i.val / 16 < 4 then
          if i.val / 16 < 2 then
            if i.val / 16 < 1 then
              0x3a32420bf061234026a8f249ae45722c1418a0c38822f1460962
            else
              0x38b1db120097450d1ef19ec8741d02aa0fac40e51e1e68f3893a
          else
            if i.val / 16 < 3 then
              0x31e1d585f475a38b1bc0d3c67040c16390b888248026d0a0c7d6
            else
              0x46d24e157045a52f0fa195c71233a26711209185211a28dd43a4
        else
          if i.val / 16 < 6 then
            if i.val / 16 < 5 then
              0x1ea00009f4aa87812a68ba084e4480ce922c47e34d12380008ee
            else
              0x44217c129ca523ed224914c3e286f33d8d80bce46121211605aa
          else
            if i.val / 16 < 7 then
              0x65e11f8ee06e222217103708525081818d6060a55b128951c35a
            else
              if i.val / 16 < 8 then
                0x3ab13b0fcc69039c1818c302824161238c9c91633d1ec18582d0
              else
                0x1fc13609f04a447e1788e2c6da213000089c37a30513c91f86da
      else
        if i.val / 16 < 14 then
          if i.val / 16 < 11 then
            if i.val / 16 < 10 then
              0x82732b93107181bd2e11138cea37b1f116444d844d1910a68000
            else
              0x39c2fc88880002401eb965c55252f39b00004b235e0f48c7cc60
          else
            if i.val / 16 < 12 then
              0x2250000b5000022d21707a48d61ea26c00000000002268ee86f6
            else
              if i.val / 16 < 13 then
                0x54d1741e34d7e7d611f1dd847e3051e491048923431f70a584da
              else
                0x8d4212113cae44f22978d003e83f31200000000000000154047e
        else
          if i.val / 16 < 16 then
            if i.val / 16 < 15 then
              0x3f11de09a05820001071af8fa03602f38dec3d44ba13e88f9034
            else
              0x37800011600001bc1148f944b243406e0dc87e257e139109c882
          else
            if i.val / 16 < 17 then
              0x3272d290887c21d917c956cf8654716900003f827c3cb8944e92
            else
              if i.val / 16 < 18 then
                0x20224e90a400044e1a78cfc3703960000e2000000023a905889a
              else
                0x30e3e9112110e23f1c4800000061616919791682c10000838478
    else
      if i.val / 16 < 29 then
        if i.val / 16 < 24 then
          if i.val / 16 < 21 then
            if i.val / 16 < 20 then
              0x2e226690a43d44d810380003b233f1f58e5886c46b2110504856
            else
              0x36b1fc0bf06e647e17884c0ba84c82558d5c5cc1b800000007e8
          else
            if i.val / 16 < 22 then
              0x23c000080879a0000000000000572000000000055c1290ce8234
            else
              if i.val / 16 < 23 then
                0x3ce0d690ac0005b208d0e045ba27624604c068a27923f0bf06e6
              else
                0x3ed39508a485237b2e119d45f61db16592c4442825109889c000
        else
          if i.val / 16 < 26 then
            if i.val / 16 < 25 then
              0x59715497d80004c7120142047e1d01bd87a44fa5f418f98c0400
            else
              0x3ad2c889b444a1fb1878d50b1c1fc0f4913800057e13e8900606
          else
            if i.val / 16 < 27 then
              0x1432fc80000001bc22c00007ae4482458cf47b00001dc0000962
            else
              if i.val / 16 < 28 then
                0x220c00044117c936850638b1c08fc477846109709c8656
              else
                0x49c29495406f64f234f876c67040c1638d786ea4c818f131076c
      else
        if i.val / 16 < 34 then
          if i.val / 16 < 31 then
            if i.val / 16 < 30 then
              0x3f814e850c8da296000115c2d03e50fd90d061e4420000be094e
            else
              0x3de29790e80003f40ed931c84443700000009e65d60970d0c7dc
          else
            if i.val / 16 < 32 then
              0x3481588b984582d21d18bf00004cd13d894400076e2420c24000
            else
              if i.val / 16 < 33 then
                0x25c23a8d340002511588c0c5a457d248000089a0001f59478000
              else
                0x2e82ea0c886d634d1a680000005f92d90e305d034d1a68b74458
        else
          if i.val / 16 < 36 then
            if i.val / 16 < 35 then
              0x4242eb0f8886c1411870c144422732c7122c8a65a516a8bec49e
            else
              0x27321b83706e439c1f88e7061814114d08006e20dc1ac0ba053a
          else
            if i.val / 16 < 37 then
              0x6682670748b725210be87c43b642412e093c92032b1740ee8bf2
            else
              if i.val / 16 < 38 then
                0x4f31ab8f8459657d16a09a03f83e61f310884f619d23b92accd0
              else
                0x9b037a26c0de96e46a8
  signedField block 13 (i.val % 16)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 1000000 in
private theorem colStep6 : step v0 col5 0 = col6 := by
  have h : ∀ i : State, step v0 col5 0 i = col6 i := by decide +kernel
  exact funext h

set_option maxRecDepth 10000 in
set_option maxHeartbeats 1000000 in
private theorem orbit6 : orbit 6 = col6 := by
  rw [orbit, orbit5]
  exact colStep6

def col7 (i : State) : ℤ :=
  let block : ℕ := if i.val / 16 < 19 then
      if i.val / 16 < 9 then
        if i.val / 16 < 4 then
          if i.val / 16 < 2 then
            if i.val / 16 < 1 then
              0x3b2489d0c10185a35688fe0ed323fa418c8321288251238b085a92bb235e
            else
              0x3844750110f22c84a5073d183120d01cf0a850e970fa64b707748eea2242
          else
            if i.val / 16 < 3 then
              0x327073385f71cf2383c6c70db31a5c3fd85628fe8203644389160a091ebe
            else
              0x41ac87d139e107252943d017cd1d3634a0921101622cc4cb46a18de10dc8
        else
          if i.val / 16 < 6 then
            if i.val / 16 < 5 then
              0x1e08000095f2a14750ca7b8b541f763f1832790d710de32bc464800022b6
            else
              0x40705a71199258a3b4c80a903f0e767f44c188c9c2d32413c83810d216ce
          else
            if i.val / 16 < 7 then
              0x5fe844e8ea21a2621905ee03881ffe4c506218d3017ba54dc46794a90cd6
            else
              if i.val / 16 < 8 then
                0x399c4bd101f1a0037b05ed8bfe093a3f304648c99222e302c7b116e00b5c
              else
                0x1f304740986123c44005bb8e0f1b4a202c00008990e122d3c51791001b4a
      else
        if i.val / 16 < 14 then
          if i.val / 16 < 11 then
            if i.val / 16 < 10 then
              0x7c24be693021b701c24afa109c3072348c751153711d0426c6470a240000
            else
              0x3790b2b8864000021c071495c1154a5294e3c000011f633803c08beb2ec4
          else
            if i.val / 16 < 12 then
              0x20f40000ac6000020e47f4078122ce1e0894f00000000000084d8e2e1a46
            else
              if i.val / 16 < 13 then
                0x53dc5aa1d6732fa78c04591d6e10de2f747698fe9202a31647bc09d212ae
              else
                0x84b07ac109d2aec4ef0a128d5a0f40407c43800000000000000013e610de
        else
          if i.val / 16 < 16 then
            if i.val / 16 < 15 then
              0x3dec6d1099a148600003ff197c3c343270b4c8d230f0445904af88b23dc8
            else
              0x363800010d200001a6842f8ea711f640681c40d141da251684bb0fbb1fd2
          else
            if i.val / 16 < 17 then
              0x3264a9890ac1c8e1c8c5b395373c8a52a459f00000f982618ee488cf3802
            else
              if i.val / 16 < 18 then
                0x1d608908ff1000044906d98d0b0d9437e80000e2c0000000089d8fcc1fe2
              else
                0x3000ebd0fc640b2227474d800000005b8059f17fa41ac290c00007fe1124
    else
      if i.val / 16 < 29 then
        if i.val / 16 < 24 then
          if i.val / 16 < 21 then
            if i.val / 16 < 20 then
              0x2f709158fff0f044a783e980000e46342c7af8dfa1f1c459c7f4049d1eca
            else
              0x32ec75c0c041a9644005bb848a2ccc4b509128ccd16681b2800000001e00
          else
            if i.val / 16 < 22 then
              0x224800007581dd200000000000000055d8000000000004e7848f0d280898
            else
              if i.val / 16 < 23 then
                0x3ba83358f65000058302260d71166a25e88b3048a1a8628bc8800c041a96
              else
                0x3b4cdd1085f1fe2345cafa183916e21c945a4929510327d3440588990000
        else
          if i.val / 16 < 26 then
            if i.val / 16 < 25 then
              0x57045529754000049b4438131410de1cf0691878112c25d485f597620f80
            else
              0x39e4a9b8957107a1df45d28cc229e41ed03c09124000051684b0887017b6
          else
            if i.val / 16 < 27 then
              0x12f4b65800000001a6883200001c52405888b8c0b1ec400007510000252a
            else
              if i.val / 16 < 28 then
                0x20370000406c5b3922c141238446b88f7b1b44413c24009761816
              else
                0x43e896293e61a2e4ef0d13875b1a5c3fd85628ce01bc24b5064e13021d40
      else
        if i.val / 16 < 34 then
          if i.val / 16 < 31 then
            if i.val / 16 < 30 then
              0x3ae054284bd20d6274800010630b5c3a9c3be901a174a40700000b4e2332
            else
              0x39e8a12906800003c00392926d1fd04234000000025ca59c02400c591ef0
          else
            if i.val / 16 < 32 then
              0x34005268b3411042a987648c10000048ac4db88e70000750889d0c2d0000
            else
              if i.val / 16 < 33 then
                0x258089d8caf0000239c5268c43154c517c8bf00001fe2000074b92dc0000
              else
                0x2d50b330c8e197631a463480000000595cb060db816a831a46348b351104
        else
          if i.val / 16 < 36 then
            if i.val / 16 < 35 then
              0x3d60b380ea21f1c12746000b4f10322504a7910d7207e54c45b38b7111ba
            else
              0x250484683881a2837907688dec17fc127451207c01a260e206980b54150a
          else
            if i.val / 16 < 37 then
              0x611092106e42cca4cb42fb873b0eb641c04b008dd22fc302c5aa0e2e2d96
            else
              if i.val / 16 < 38 then
                0x4b946668e471692517c563099a0f683c5878b10ac136e193c8ad92253088
              else
                0x8e80e1223a038496651984
  signedField block 15 (i.val % 16)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 1000000 in
private theorem colStep7 : step v0 col6 0 = col7 := by
  have h : ∀ i : State, step v0 col6 0 i = col7 i := by decide +kernel
  exact funext h

set_option maxRecDepth 10000 in
set_option maxHeartbeats 1000000 in
private theorem orbit7 : orbit 7 = col7 := by
  rw [orbit, orbit6]
  exact colStep7

def col8 (i : State) : ℤ :=
  let block : ℕ := if i.val / 16 < 19 then
      if i.val / 16 < 9 then
        if i.val / 16 < 4 then
          if i.val / 16 < 2 then
            if i.val / 16 < 1 then
              0x766683d85f90601a6b38874a734a874e7c9e7ca08a9c8a9c7080804c8bb08696
            else
              0x6e7e72348230814c8a8a6cc4b66e7f443890a5306d4e3bce8cbc748a748c80aa
          else
            if i.val / 16 < 3 then
              0x64bc70562f5a71826e7669e06f4e69a87c90539679347a4a823088ac4f8e7876
            else
              0x7a8a7e6091883dfaa3063ab8b446761268c48ba47988856890ba694a6e423474
        else
          if i.val / 16 < 6 then
            if i.val / 16 < 5 then
              0x3aec00004722a530e32aa3ea57d0779e7600313a7e6e4006621243e6000086c6
            else
              0x7a4c568885768b1270da79827b2e3652f126b66e5ed0acce7a0281b082305b12
          else
            if i.val / 16 < 7 then
              0xb5dc42567238635a41bc5f041c587b2290d0620667205ccaa6c6436aa04e31ba
            else
              if i.val / 16 < 8 then
                0x705648d480a666106b285cc65d7022427a0c43e6630e81e65a927958ac6c2db0
              else
                0x3c484298493846ec8124595a6e766b8a3da60000441e385a552a525a81246b8a
      else
        if i.val / 16 < 14 then
          if i.val / 16 < 11 then
            if i.val / 16 < 10 then
              0xecd6b44696086a60385aa7547fb4b73a63c66ef4a22242987fb263ec4eb40000
            else
              0x6ae8a85241bc000040086a26a83e5412a306ded4000044fa63243aea5b0eb120
          else
            if i.val / 16 < 12 then
              0x3eba0000523800003dfa79343aea87a63aec8f180000000000007fb26ccc63c6
            else
              if i.val / 16 < 13 then
                0xa3ea57d0e3f2c1f6e84443ece6ec40065cca734a77f279825e2e78c44ab4482a
              else
                0xfb6873407fb6a8249b349c3e6b383ab880a64008000000000000000096184006
        else
          if i.val / 16 < 16 then
            if i.val / 16 < 15 then
              0x78ca65304bc04d4200003d5cc1f4e7b85ed0acce63c63aec814c472243ecec0c
            else
              0x69e000008230000032c840fa6e5a44fa7ba81c58635c700297cc48cc779e77f2
          else
            if i.val / 16 < 17 then
              0x630ea04a84746ad236e257eaa6c6eb8ea04e586400003c484938e8d6436ad722
            else
              if i.val / 16 < 18 then
                0x36d480aa7af2000087046f4e67b635006cd4000070800000000084ea7a0c7792
              else
                0x5d74df347600f6d64256761200000000ac6c5864b5dcf9904d4200003d5c4210
    else
      if i.val / 16 < 29 then
        if i.val / 16 < 24 then
          if i.val / 16 < 21 then
            if i.val / 16 < 20 then
              0x5f048a0a7b223aec8f183bce000036e267b678766cd4740c87a67a9422427266
            else
              0x5f7e6e605f9866968124595a2308ac9893608c8662be56d43500000000007270
          else
            if i.val / 16 < 22 then
              0x4210000036d4748a0000000000000000a824000000000000918846ec68c421ac
            else
              if i.val / 16 < 23 then
                0x748c31ba72660000aab421ac6762572248d485682308694a525a81245f986696
              else
                0x70dad50440fa7af26296a754b73a582e36e65a6692023d4af12a3da6441e0000
        else
          if i.val / 16 < 26 then
            if i.val / 16 < 25 then
              0xa83e5412b62400008e06400890d04006389063c63aea47aab6205b0eb1203b68
            else
              0x7182a222482a3eba38c6594662789eec3b203aea8704000097cc47aa40085cc6
          else
            if i.val / 16 < 27 then
              0x241eaec20000000032c87ca000006a26798881e65a9279580000723800009202
            else
              if i.val / 16 < 28 then
                0xf49600007a4a57ea88ac4f8e6e7e676278ca65307a0222c448cc5bbe
              else
                0x7e608b12961862969b34ccee393e69a87c90539663246e42936064bc96087234
      else
        if i.val / 16 < 34 then
          if i.val / 16 < 31 then
            if i.val / 16 < 30 then
              0x6e605362241e7a8a4ab400007c9e2db06e5a38c67ba859467a4c000056888576
            else
              0x6cc49c3e7f440000727036e68e067a94812e000000009096acdc22c45e2e78c4
          else
            if i.val / 16 < 32 then
              0x66104e7a56d44268505c76665f9000008a0a4b3e44920000e46c83d8601a0000
            else
              if i.val / 16 < 33 then
                0x496084ea6212000044924e7a6206505c98aa86500000779200006d4e8cbc0000
              else
                0x58b0ac9863ec5f7e5e9a5e9a00000000a852aab46a6058b05e9a5e9a57224268
        else
          if i.val / 16 < 36 then
            if i.val / 16 < 35 then
              0x7340acdc6ef4740c22425d74552a3d4a46769eec7e6e7b2ea04a5b12582e444e
            else
              0x4676812e1c58635c6ae870026b285d7022424eb43b68635a1c58672058b05362
          else
            if i.val / 16 < 37 then
              0xb8d08ba43474ae9290ba2f5a3652393e81b04960444e86505bbe58b06cccaec2
            else
              if i.val / 16 < 38 then
                0x909662be6ad25a6698aa52384bc03b2073ec73ec84744b3e313a86c68c86b8d0
              else
                0x4298385a4298385aae926278
  signedField block 16 (i.val % 16)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 1000000 in
private theorem colStep8 : step v0 col7 0 = col8 := by
  have h : ∀ i : State, step v0 col7 0 i = col8 i := by decide +kernel
  exact funext h

set_option maxRecDepth 10000 in
set_option maxHeartbeats 1000000 in
private theorem orbit8 : orbit 8 = col8 := by
  rw [orbit, orbit7]
  exact colStep8

def col9 (i : State) : ℤ :=
  let block : ℕ := if i.val / 16 < 19 then
      if i.val / 16 < 9 then
        if i.val / 16 < 4 then
          if i.val / 16 < 2 then
            if i.val / 16 < 1 then
              0x75089f8f45df2179326a47200386fcba003a76c19db0882e020b826e7a1ed1a839da0312
            else
              0x6bea9bc387c8f9e570824619bdcaccc9ec6037482841467518e5fe844e1c4f2713d1e612
          else
            if i.val / 16 < 3 then
              0x634e1b47e2e879ba426bd799b3c6ee59a274792d1434273d61d24e7c8f205d04e0e9d49e
            else
              0x737f9db0c882f0ebea9f8a8e308ab529d5a6675e2169c73751ff9c892499ede6c588c818
        else
          if i.val / 16 < 6 then
            if i.val / 16 < 5 then
              0x39610000043aba8414dbffa7ea655001c8666f170bf3e77638f37e5e6f905d200002095e
            else
              0x749414b547f3ea077a6b959cd8a752b8cd36e58eab33259c8296ea73259fb687db11669e
          else
            if i.val / 16 < 7 then
              0xad0f0ff2a6f0f17b4e3ffa178d81c201d9968a241836e645a168f2a2c19021e9b508bfd6
            else
              if i.val / 16 < 8 then
                0x6d1f918747f1998e78671c168ee5ac9080aa75a8105d260f89ee6e55979dbdca3980b4cc
              else
                0x3a6c0fa80464b1134c7b2415a8e6bd79a4fa3b5b8000042cc8de8250a99476e7b241a4fa
      else
        if i.val / 16 < 14 then
          if i.val / 16 < 11 then
            if i.val / 16 < 10 then
              0xe29aaad4a92ef19aa037a0a80687af42b7fa5f039a6bc9b358fa807af3988ec4c3c00000
            else
              0x66ec27dc63ffa000003ce018fd2a29e949c29f8ab64280000108c65f2c0e5825737aa2bc
          else
            if i.val / 16 < 12 then
              0x3c18800004ea5000003afa9cf583960a0f8639612263c00000000000001ebce684b17c0e
            else
              if i.val / 16 < 13 then
                0x9fa995400dc89ae3d2df7e10744e0ff0f37e5a3c9bf2e71b89cd8a59f09d5b047651163e
              else
                0xeefe1b2e07af4a8ec497d225cb26a470e3087f198f3800000000000000000008e570f37e
        else
          if i.val / 16 < 16 then
            if i.val / 16 < 15 then
              0x756d97ae44a371243600000eca4b8f437c6c59c8296ea5f038e584795c10eae41d138840
            else
              0x66cf000007db10000030b10fb6e68b3908c676bf070805ed41a9aa8eeb1186c72199c6e2
          else
            if i.val / 16 < 17 then
              0x60f8a60fa824a191ae34d79526ea2c1b90e29b5095a2c00000e9b0464b3896a4087b3b12
            else
              if i.val / 16 < 18 then
                0x33741e612764080000840a1bb9665fb8ce3c697b000006e7a0000000002007e75a81c34a
              else
                0x5aca351246f173afaa3fca9d5a6000000000a39815a2cad0f3b724490d800003b290fe64
    else
      if i.val / 16 < 29 then
        if i.val / 16 < 24 then
          if i.val / 16 < 21 then
            if i.val / 16 < 20 then
              0x5e3620e7e76658e584898f0e5fe00000d35e65fb9d49e697b1b4b483e19d808202a9adda
            else
              0x5a3f9a0905e0a18b467b2415a8e21a52984c8f6c21f3a5ee694f78338f0000000001b548
          else
            if i.val / 16 < 22 then
              0x3f990000033741c4f2000000000000000000a3b100000000000000882f1134c675e082d8
            else
              if i.val / 16 < 23 then
                0x713d0bfd66b7680000a4ca082d8635c95222461d1ff9c21a519ede51db9ec905e0a18b46
              else
                0x6b95b35343edb9d9025d87a8068adfe9533234d8964c28e7c8ea0ae7fe8ed6e42cc80000
        else
          if i.val / 16 < 26 then
            if i.val / 16 < 25 then
              0xa29e949c2b0e00000088d28f3808a240f37e374817c0e396091182b0df15cdea8af0e4e8
            else
              0x6e90a6cd6458f8f06236209562a5eb525d3c39080e582840a000008eeb111823ce0168ee
          else
            if i.val / 16 < 27 then
              0x2262a9e3600000000030b11db08000018fd273751ee6e55979dbdc00001bc3c0000239f2
            else
              if i.val / 16 < 28 then
                0xe9278000074939526e81741383a6bea98d72756d97ae47325885d0461b15ebe
              else
                0x76c32077a8e571761e97d231f1e37bf9a274792d143425f2c1b1628f6c18d3892ef1bc38
      else
        if i.val / 16 < 34 then
          if i.val / 16 < 31 then
            if i.val / 16 < 30 then
              0x6824147e222629cdfe47650000076c18b4cc68b38d88276bf1562a74940000052d51fcfa
            else
              0x66f725cb27b18000006d520d36288d29d8087d9080000000022a4aa644085d059f09d5b0
          else
            if i.val / 16 < 32 then
              0x639e12c9253de101c44c6d1d4225df200000839f923b641eb80000de1d1f8f45e4c80000
            else
              if i.val / 16 < 33 then
                0x47a62007e5e6f8000041eb92c9260db931b49017a044400001c34a000019d46844e00000
              else
                0x56162984c623b168fe5a20968820000000009f71a932866a8158585a20968825488901c4
        else
          if i.val / 16 < 36 then
            if i.val / 16 < 35 then
              0x6cb82991069af1b4b4202a96b2850a98ea0a4334a5d3c77639d4ae983e9669e54cc906ea
            else
              0x43349f6421c2017b5066ec1a9aa671c16b24202a930f0393a17b4e1c20191685616147e2
          else
            if i.val / 16 < 37 then
              0xb05e2169c32062a57a89248ba1e334d8defe7eda11e9841baa044457af95858684b29e36
            else
              if i.val / 16 < 38 then
                0x8a9297b9a646b964c2901793a944a370e4206fa31be8c824a123b62fcfa095e87ceac178
              else
                0x3ea00de823ea00de82a95e97ad4
  signedField block 18 (i.val % 16)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 1000000 in
private theorem colStep9 : step v0 col8 0 = col9 := by
  have h : ∀ i : State, step v0 col8 0 i = col9 i := by decide +kernel
  exact funext h

set_option maxRecDepth 10000 in
set_option maxHeartbeats 1000000 in
private theorem orbit9 : orbit 9 = col9 := by
  rw [orbit, orbit8]
  exact colStep9

def col10 (i : State) : ℤ :=
  let block : ℕ := if i.val / 16 < 19 then
      if i.val / 16 < 9 then
        if i.val / 16 < 4 then
          if i.val / 16 < 2 then
            if i.val / 16 < 1 then
              0x72c2e790e05bb305befa6860079cfa6c25279cfe7188e718907c4fc7c4fc6be10768bc7cd107b88a
            else
              0x68e266ba3c776c072ad47b53a61dc4a477676e6c35ad09c6b86218e3730e7d3246dc3a6dc3c736ba
          else
            if i.val / 16 < 3 then
              0x613b469b762d7226b54268d76639f86d66e66a10757084e0fe6ee7c6f692776c07b1844c2d671ad6
            else
              0x6d6f2704a8807503833a9b68e36af8a374e73a1a6526c802b46e0907acd0828ea6563269d022fd5c
        else
          if i.val / 16 < 6 then
            if i.val / 16 < 5 then
              0x37b6c00000409fa9c6b8d49f29ae32521706d1de694782e522715ae3a1a65b04a3f1be000007de96
            else
              0x6f6944f7107994e7a5d266e326dfe26fd6e30b5adb26ea4776555b09f0766d32a7b8607949857c0a
          else
            if i.val / 16 < 7 then
              0xa53ec3d5ce6ba405aae23e1945c7ac1b9e871e4a840b05eec6615005783a9e3563dde2961d62e432
            else
              if i.val / 16 < 8 then
                0x69b76437547c80660cf0633285783657eb81e612716343f1be5e5d6761665153a73ed09bc542c608
              else
                0x386e83b4c8438e04294c75b2c53d8268d766674a3912600000412a63684a4cb925094275b2c6674a
      else
        if i.val / 16 < 14 then
          if i.val / 16 < 11 then
            if i.val / 16 < 10 then
              0xd921ea374e8f250630b03684a9961c764cca5e2a5ac7664f3494cca3b4c8764ca6003c49b1c00000
            else
              0x6310897b1a3e194000003a1a85ec9e9ce86505729b68ed299c000003f9d25b85c37b6a539aea10c8
          else
            if i.val / 16 < 12 then
              0x3993a000004b580000003833a6ee7c37b6a7fc4637b6c84480000000000000000764ca6427c5ac76
            else
              if i.val / 16 < 13 then
                0x9ae3252170d4fdab0e0ed702c3fb7cda84c3a1a65783a6c2526c3f26dfe25619671cac44554430d2
              else
                0xe4148672f0764ce9ed9493b9c920a66860036af87c8063a1a800000000000000000000878c03a1a6
        else
          if i.val / 16 < 16 then
            if i.val / 16 < 15 then
              0x71cb2595d8485084570a0000038efcb0e0cd6be0555b09f0765ac7637b6c72ad4409fa3fb7cd8c34
            else
              0x639f80000079498000002ec403cb9263a623f9d2722101b9e85aae465742874ec4374c6d1de6c3f2
          else
            if i.val / 16 < 17 then
              0x5e5d69127a7f50c5f1ba32d7a517429e356dcb76961d65439400000386e8438e0db6fe3dde2c6c42
            else
              if i.val / 16 < 18 then
                0x30a6c736ba71d12000008082c6d66e63a9631f78660d4000006be1000000000007b6c2716346b112
              else
                0x57ebcca89469478e1f7e3d5ce73a1a00000000009bc5454394a53ece33f84570a0000038efc3d3a8
    else
      if i.val / 16 < 29 then
        if i.val / 16 < 24 then
          if i.val / 16 < 21 then
            if i.val / 16 < 20 then
              0x5c7ac7dd0271e4a37b6c844803730e0000032d7a63a9671ad6660d46756c7fc46719fc1e6126588e
            else
              0x55ace62d105bea85f2e675b2c53d82205d09fdf08b2108315e5b56650f2c31f78000000000068ad0
          else
            if i.val / 16 < 22 then
              0x3d3a80000030a6c6dc3a000000000000000000009ed94000000000000000807504294c6526c1fb94
            else
              if i.val / 16 < 23 then
                0x6dc3c2e4326588e000009efec1fb945f8d251c52437547acd0205d0656325094275b2c5bea85f2e6
              else
                0x66e32c5c243cb9271d12590069961ca5e2a5196632d7e576ee8a7d237e1adf4ca39126412a600000
        else
          if i.val / 16 < 26 then
            if i.val / 16 < 25 then
              0x9ce8650572ab5bc0000083c6e3a1a8840b03a1a635ad05ac7637b6a4177aab5b8539aea10c837018
            else
              0x6b54294cca430d23993a33b7e5217e5b3409083c36df037b6a8082c00000874ec4177a3a1a857836
          else
            if i.val / 16 < 27 then
              0x20de6a0e1a00000000002ec4071890000005ec9e6e090761665153a73ed0000006ba40000008a7d2
            else
              if i.val / 16 < 28 then
                0xded26000006f692517427b1844c2d668e265f8d271cb2595d86d32a203ac4374c53ece
              else
                0x704a87a5d2878c05900693b9cc1fce35fee66a10757084e0fe5b85c69d028b210613b48f2506ba3c
      else
        if i.val / 16 < 34 then
          if i.val / 16 < 31 then
            if i.val / 16 < 30 then
              0x62d105005220de66d6f244554000007188e2c60863a6233b7e722105217e6f694000004f7107994e
            else
              0x61dc4920a676e6c0000068ad032d7e83c6e719fc79ac6000000000084f8ea0014203ac5619671cac
          else
            if i.val / 16 < 32 then
              0x60cf047faa50f2c3e6b048dac72c2e5bb30000007dd024676e3f6da00000d747c790e05befa00000
            else
              if i.val / 16 < 33 then
                0x459707b6c25b04a000003f6da47faa5eec648dac88be27c108000006b112000006218e7d32400000
              else
                0x537009fdf06003c55ace5632a5632a000000000097b1a9efec630b0537005632a5632a51c523e6b0
        else
          if i.val / 16 < 36 then
            if i.val / 16 < 35 then
              0x672f0a001464f346756c1e61257ebc4cb9237e1a404de9083c715ae6fd6e9127a57c0a519663f4b6
            else
              0x404de79ac61b9e85aae463108657426332857eb81e61249b1c370185aae21b9e8615005370050052
          else
            if i.val / 16 < 37 then
              0xa8c80802b42fd5ca4002828ea2d72230b5a35fee7b860459703f4b67c10853ece537006427ca0e1a
            else
              if i.val / 16 < 38 then
                0x84f8e5b5665f1ba576ee88be24b5804850836df06b66c6b66c7f50c4676e2e5227de968315ea8c80
              else
                0x3b4c83684a3b4c83684aa40025b340
  signedField block 20 (i.val % 16)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 1000000 in
private theorem colStep10 : step v0 col9 0 = col10 := by
  have h : ∀ i : State, step v0 col9 0 i = col10 i := by decide +kernel
  exact funext h

set_option maxRecDepth 10000 in
set_option maxHeartbeats 1000000 in
private theorem orbit10 : orbit 10 = col10 := by
  rw [orbit, orbit9]
  exact colStep10

def col11 (i : State) : ℤ :=
  let block : ℕ := if i.val / 16 < 19 then
      if i.val / 16 < 9 then
        if i.val / 16 < 4 then
          if i.val / 16 < 2 then
            if i.val / 16 < 1 then
              0x6fe529d0c7c592621653d265e211d1108687559d110a6cb9d9b2e78769401da50268dce1c824a76ec59dac66
            else
              0x65a989a074072a239b3ad8754d21756dc9d0029cae483405c25e04c5d8498d43ae770601a89a26a2691b80e2
          else
            if i.val / 16 < 3 then
              0x5eb08198d6e2c30599fac2659cb9814a46b1419907cc719af12d3da6a5801aac1672a231d5df84a05c9b7fee
            else
              0x682999aae2479d1d0d6fda96d088d2d989c4f89c43be628181ec15c692e31d7d347ca7498aaa666e208b7490
        else
          if i.val / 16 < 6 then
            if i.val / 16 < 5 then
              0x35f250000003dd4da5e04ccd409a57b3e4f37c1a2216642f90b32566c08b8de50e57a598f32fa000001e5ebe
            else
              0x6ab0613102c746f09cfbaa628d79a485a6affb8b9aced1b68a7400a5172c263042680079df64874ebf155aa6
          else
            if i.val / 16 < 7 then
              0x9e1f30ec242681d115b8963c1b41691501af841b63de7e7b01721ae5e28a152ab29950d8ed85690ec68b25be
            else
              if i.val / 16 < 8 then
                0x6635b903b14795459774185f724152aae54ffb0736ba6d3720f32fa5b8ee9c40be4d8a59c248494c960ad354
              else
                0x367940e195040ef91014cc70b9e144026659cb98da7a36e938000003f4da8d48524938793b16670b9e18da7a
      else
        if i.val / 16 < 14 then
          if i.val / 16 < 11 then
            if i.val / 16 < 10 then
              0xd0554a713e28af3117dd8035214a4c9e071daa27a3ca56e5b98291c8ecff8e195071da997590c4726a000000
            else
              0x5f5ac24328e3c1b400000037944168e3a974e493817296d08b2f7d0000000f490e57fde0d7c925040ba68894
          else
            if i.val / 16 < 12 then
              0x374188000004847300000035bf69a960035f249ee3d635f251fceb400000000000000001c76a66038315b96e
            else
              if i.val / 16 < 13 then
                0x95ecf93cdf0cd813aa5c2acee280f6394d39c70de50e54aac9a1d56675e89a485a528ae9b83b8418551025d6
              else
                0xda24618928071daaa670348f4a8233b5a65e210d2d98795458de51000000000000000000000008175d0de50e
        else
          if i.val / 16 < 16 then
            if i.val / 16 < 15 then
              0x6e0ef95317c46355108e4e000000db464a970a33acd45172c26304256e5b8d7c946ceb60f75363d8e5340528
            else
              0x6052900000074ebf0000002cef30ea6465f2b18f490e6db8906be1056e26183f2a80b5f103b0c6888599d7a2
          else
            if i.val / 16 < 17 then
              0x5b8eea2b04a7bd68169c3630ee59399c69950db5488a90ec6946ebc000000d9e5040ef93510923b615afc952
            else
              if i.val / 16 < 18 then
                0x2e38e1b80e26d8688000007ca781ac50660f038c15546292300000068dce000000000001db7866d372197fca
              else
                0x54ffc306e24642f9362e123b0909c43be0000000000094c96146ebc9e1f336660c4239380000036d190ebc5c
    else
      if i.val / 16 < 29 then
        if i.val / 16 < 24 then
          if i.val / 16 < 21 then
            if i.val / 16 < 20 then
              0x5a4541e20066d8f78d7c947f3ad0d43ae000000c3b9660f039b7fee629231891947b8f59b58101cdae981d32
            else
              0x51aab978850596aa16e96670b9e1440261f1f726772486a381f9a7257dd89383b03055500000000000191748
          else
            if i.val / 16 < 22 then
              0x3af170000002e38e1a89a2000000000000000000000099c0d0000000000000000079d1d1014cc6281807abe0
            else
              if i.val / 16 < 23 then
                0x6a2690b25be6074c8000009943807abe05be6493bff240ec51d7d341f1f718aaa64ec599c2e78596aa16e966
              else
                0x628d7af9d343a9919b61a254feba4c9e09e8f2939faa30ee6954caa863388d61dad6e068dba4e3f4da800000
        else
          if i.val / 16 < 26 then
            if i.val / 16 < 25 then
              0x974e4938172a5ab60000007ee288de5107e7b00de50e3405c15b96e35f248fb012a5ab514102e9a2250d3b98
            else
              0x67eb0a3b3fe409758dd0623187693b5c257c5f22944c34d6c0d7c927ca7800000080b5f0fb01237944152aae
          else
            if i.val / 16 < 27 then
              0x1f77ca6a34e000000000002cef31b2e7800000168e3a692e31c40be4d8a59c2484000001a074400000218ce2
            else
              if i.val / 16 < 28 then
                0xd560b8000006ab059399c67577e12817265a9896f9926e0ef95317c6800787c1f840ec3141e2e
              else
                0x6ab891cfbaa8175d153fae8f4a82ef85e343db9907cc719af12d3da57fde19b88286a3817ac208af311a0740
      else
        if i.val / 16 < 34 then
          if i.val / 16 < 31 then
            if i.val / 16 < 30 then
              0x5e2141373721f77c9a0a66418550000006cb9d8ad3545f2b18c61da6db8913b5c26ab060000004c40b1d1bc2
            else
              0x5d5b7233b5a72b92000000645d20c3b9a7ee289b581075ac2800000000001fece299f4207c1f8528ae9b83b8
          else
            if i.val / 16 < 32 then
              0x5dd061144524e0ec0f14cc45aa51bf94a59262000000788019102163d03d800000d03a11d0c7c594f4800000
            else
              if i.val / 16 < 33 then
                0x436f61db78657a598000003d03d9144525c86b916a948246d9dd38c00000197fca0000017612677060000000
              else
                0x50aba2677245d643146aae528e494a3920000000000090ca3a650e05f760142ae8528e494a3924effc8f14cc
        else
          if i.val / 16 < 36 then
            if i.val / 16 < 35 then
              0x624a0267d0860a471891941cdae953ff0493878d61da3d9cea2944c6c08b9abfee8ac12955aa64e7ea8f3b12
            else
              0x3d9ce9d6b0a1af8415b8985f5ac183f2a5f724153fec1cdae91c9a834ee615b8961af84178a2850aba137372
          else
            if i.val / 16 < 37 then
              0xa1bf21ec15c2dd24279eca7ca748b0c162e6b38d0f6e77d9210dbd83cec49dd38c5078b942ae86038326a34e
            else
              if i.val / 16 < 38 then
                0x7fb3895f7625a70d954caa8246d9211cc463550d35b0675d319d74c7bd681102162cc959e5ebe7e69ca86fc8
              else
                0x386540d4852386540d48529e7b295f17c
  signedField block 22 (i.val % 16)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 1000000 in
private theorem colStep11 : step v0 col10 0 = col11 := by
  have h : ∀ i : State, step v0 col10 0 i = col11 i := by decide +kernel
  exact funext h

set_option maxRecDepth 10000 in
set_option maxHeartbeats 1000000 in
private theorem orbit11 : orbit 11 = col11 := by
  rw [orbit, orbit10]
  exact colStep11

def col12 (i : State) : ℤ :=
  let block : ℕ := if i.val / 16 < 19 then
      if i.val / 16 < 9 then
        if i.val / 16 < 4 then
          if i.val / 16 < 2 then
            if i.val / 16 < 1 then
              0x6cad466f9d385666a05682aa6307686f3dea64c9ba6f3dee68469e6846a0716a9c716a9c65a3206db7ec71a6f07220fe
            else
              0x62521e648d646e207067d5bc6ff2ea594674963a9e6e9bc4324c709279a059627e33016e718bbc66844a66844c6927ca
          else
            if i.val / 16 < 3 then
              0x5be50c62b0462ad60a646f426247c65d029068497e6144c86db870489b36661364664fba6e2070705bec47ba0e6a4826
            else
              0x6372fa65c6a0740358337a1a9200f632c51895c1f66e07625f95f4762ca464b948715fd8774a1a5fb1fa63ba422bf384
        else
          if i.val / 16 < 6 then
            if i.val / 16 < 5 then
              0x34249c0000003b43f29279a0c5f3ba90ddca4c601064466e5fa6102b3e8a673eee3542165466423a8ef6000000751f46
            else
              0x664fbc4940086fa6f66e55a25e888a64aef26689ee2c5c02c8ffb6963a9e4de61092cc4e6356f27401d070aae052e042
          else
            if i.val / 16 < 7 then
              0x978eec38cc56648d6853592a3a164c57baf41a37386968d2794ef059d8165af59051ca8a9446963908aa8bc6de2af54a
            else
              if i.val / 16 < 8 then
                0x62b0463e7a1475ca465ab9405bd6b851ca86520f801b80e2692c7c3a8ef6589c1e6c56f64a21326d03788e6a5c2a1420
              else
                0x3487b835d0d83e71683e118c6c1ba44e2aca6247c66038aa34d4360000003d53ee3395da460aea4ca4ca6c1ba46038aa
      else
        if i.val / 16 < 14 then
          if i.val / 16 < 11 then
            if i.val / 16 < 10 then
              0xc80e6695c1f68688585bf9303395da8d4ce46d906497db6a5350865ca7c4892bd235d0d86d90625a8f3c44a0f4000000
            else
              0x5bc6988a85a23a164c00000035421856289691cf1e4b8f129200f6c502640000003acb4a54a29434249a4d150e93bda0
          else
            if i.val / 16 < 12 then
              0x35108a000000456618000000337a1a66136434249a77504634249c7a64a80000000000000000006d90625c7dbc535086
            else
              if i.val / 16 < 13 then
                0x90ddca4c6010c61fe2a288a6c711343b67eccc8fec35421651ca8a64c9ba62ec5264aef24f381e6a49243ee2943e351a
              else
                0xd105e85de7b06d90669493148aa96487e22e63076832c51875ca463542180000000000000000000000007beaa8354216
        else
          if i.val / 16 < 16 then
            if i.val / 16 < 15 then
              0x6a492a50be2043fc203f529200000034c40ca288a4c6f0e84de61092cc4e53508634249c67d5bc3b43f23b67ecc7e23c
            else
              0x5d029000000070aae00000002b3198387fda5b136a3acb4a6984d81a373853592c5ce4127ad4ec3e7a0c64466e62ec52
          else
            if i.val / 16 < 17 then
              0x589c1e84e4da781394564ed22f16524b766a944696cd9bbe8bc6de4f1a640000003487b83e7168cd02c63908aab7d9a2
            else
              if i.val / 16 < 18 then
                0x2c12c46927ca6966b200000078a25468497e5dfe862eadd05f1c0400000065a32000000000000072738a692c7c617302
              else
                0x520f84b99bf45fa610d00ec638cc566e07620000000000008e6a5c4f1a64978eecd0a7c03f529200000034c40c38bc30
    else
      if i.val / 16 < 29 then
        if i.val / 16 < 24 then
          if i.val / 16 < 21 then
            if i.val / 16 < 20 then
              0x57baf473910a6968d234249c7a64a833016e0000002f16525dfe866a48265f1c045dc53c7750466948841b80e25bf496
            else
              0x4e0c4e59ed7056b548583b466c1ba44e2aca1df0489415b882153079d5e6548c7e4b3a142eadd0000000000000605580
          else
            if i.val / 16 < 22 then
              0x38bc300000002c12c466844a0000000000000000000000009493140000000000000000007403583e118c5f95f41da3cc
            else
              if i.val / 16 < 23 then
                0x66844c2af54a5bf49600000093ad341da3cc5867724c39d23e7a14715fd81df0485fb1fa4ca4ca6c1ba456b548583b46
              else
                0x5e888ab76104387fda6966b25155568d4ce497db6a4b868e2f165652ba0681c8b23353dacecaea34d4363d53ee000000
        else
          if i.val / 16 < 26 then
            if i.val / 16 < 25 then
              0x91cf1e4b8f129ff5540000007a2856354218794ef0354216324c7053508634249a3c38ea9ff5504d150e93bda032eb58
            else
              0x646f42892bd23e351a35108a2f7ed64bc2e6547c5884985c32db3034249a78a2540000007ad4ec3c38ea35421851ca86
          else
            if i.val / 16 < 27 then
              0x1e2c9e948e620000000000002b31986846a000000056289664b9486c56f64a21326d0378000000648d6800000081c8b2
            else
              if i.val / 16 < 28 then
                0xcc9f76000000664fba4b766a705bec47ba0e62521e5867726a492a50be206356f21de0243e7a0c4d3b4e
              else
                0x65c6a06e55a27beaa85155568aa964b59eae3272ae6144c86db870489b3654a29463ba428215305be50c868858648d64
      else
        if i.val / 16 < 34 then
          if i.val / 16 < 31 then
            if i.val / 16 < 30 then
              0x59ed704b68d21e2c9e6372fa3ee29400000068469e2a14205b136a2f7ed66984d84bc2e6664fbc0000004940086fa6f6
            else
              0x59467487e22e6e9bc40000006055802f16567a285669488471a28e0000000000007ab7169425dc1de0244f381e6a4924
          else
            if i.val / 16 < 32 then
              0x5ab9404251da4b3a143a3c8842ba5c6cad465666a000000073910a419cde3ab532000000c91acc6f9d385682aa000000
            else
              if i.val / 16 < 33 then
                0x41346072738a5466420000003ab5324251da59d81642ba5c7c796a72c01000000061730200000059627e718bbc000000
              else
                0x4de5d09415b85a8f3c4e0c4e4f2f7a4f2f7a0000000000008a85a293ad345bf9304de5d04f2f7a4f2f7a4c39d23a3c88
        else
          if i.val / 16 < 36 then
            if i.val / 16 < 35 then
              0x5de7b09425dc5ca7c45dc53c1b80e2520f84460aea3353da3b1db684985c673eee6689ee84e4da52e0424b868e3aa50e
            else
              0x3b1db671a28e1a373853592c5bc6985ce4125bd6b8520f801b80e244a0f432eb5853592a1a37385af5904de5d04b68d2
          else
            if i.val / 16 < 37 then
              0x9b3510762ca42bf38498fa12774a1a2ad60a2c5c023272ae7401d04134603aa50e72c0104d3b4e4de5d05c7dbc948e62
            else
              if i.val / 16 < 38 then
                0x7ab716548c7e564ed252ba067c796a45661843fc2032db306377ac6377ac781394419cde2b3e8a751f4679d5e69b3510
              else
                0x35d0d83395da35d0d83395da98fa12547c58
  signedField block 24 (i.val % 16)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 1000000 in
private theorem colStep12 : step v0 col11 0 = col12 := by
  have h : ∀ i : State, step v0 col11 0 i = col12 i := by decide +kernel
  exact funext h

set_option maxRecDepth 10000 in
set_option maxHeartbeats 1000000 in
private theorem orbit12 : orbit 12 = col12 := by
  rw [orbit, orbit11]
  exact colStep12

def col13 (i : State) : ℤ :=
  let block : ℕ := if i.val / 16 < 19 then
      if i.val / 16 < 9 then
        if i.val / 16 < 4 then
          if i.val / 16 < 2 then
            if i.val / 16 < 1 then
              0x6943b09ad15345390c614e8fa25ff87b1aa7678612c0f9aa767a641a5199069486caf681b2bda2624cf21a64cfa6cd89d9b722fa
            else
              0x5ef47e9840b6869da9f98d03406b193e1561d6c8ffb2c9aa55c0309234235ab34559a7d8c4374e6c970e18b9af262e6bd192d072
          else
            if i.val / 16 < 3 then
              0x58f56e17cc6de296f7f983ca025eea57966e1bc6533ed978f22469dc31117d872620d3a188d9be69da9f1aea640455c5299a42de
            else
              0x5f2a4b985427c6ece9f0c580fa8d18628c392788fa8c29aae1065c86ca1c64e8c6098a91b404fc7256a097267ae6076e08a8c9f8
        else
          if i.val / 16 < 6 then
            if i.val / 16 < 5 then
              0x3255c9000000038de4ba35ab34becb0ba2f41b64999541811c865b85cf0a6db7e62de0b8cc631e5140978e18ab20000001c36eae
            else
              0x6236701199ac46b2df29a5555a5ac2cd9823a0a62626b8a9e776c0dfcaa3fecb24aa3b423488ba5f17299c062b86c85a1140d8de
          else
            if i.val / 16 < 7 then
              0x916edb0da9aea6102db1401ede38104215411d81968c8195af2674766015c09de57c57613bb0828f30e58db3fbe86b9e88a57f16
            else
              if i.val / 16 < 8 then
                0x5f31b78f08014720f3595e7108585f4013bb07e4f268d06927ca6542940e18ab2559e4099fe22e47007b9a5824c8887480a317ec
              else
                0x32a0900cde9203c0ecb0ef628c67c89412d7c2e5eea57973e89a32d4cf80000003b4bcc8c7d122431e3592952ae67c894173e89a
      else
        if i.val / 16 < 14 then
          if i.val / 16 < 11 then
            if i.val / 16 < 10 then
              0xc03af6a3ea30a820633162532031f448a1f11286970802468c6a4ff67f963b80c83d3918cde92069707f95e762c4226f80000000
            else
              0x585438212ff1638104200000003318c8149d0b28c75429242a528d1862af898d80000000e22f865169cc0c957224a14f3a371c0c
          else
            if i.val / 16 < 12 then
              0x32fe04800000042ada1000000031603e98834e83255c89cc66563255c91d701dc00000000000000000001a5c1fe58ef4b13fd9fe
            else
              if i.val / 16 < 13 then
                0x8bd06d9266550bee935a703602bf8e0a0e52144c57b0f0cc631e4eec20984b03e5ed2909823a0a4c170099a27d03c67650ef965e
              else
                0xc8870e1679a20697080a3d949485f6ea20bc9a25ff87b0c39278720f358cc63200000000000000000000000000076cad70cc631e
        else
          if i.val / 16 < 16 then
            if i.val / 16 < 15 then
              0x6689f5934858441b6630f2a2560000000cb27149c0d802fddfdc4aa3b423488ba4ff67f8c957246340d00e3792e3948513007330
            else
              0x59b86f00000006c85a100000002988f90d9c9ee574d738e22f86657eeb065a3205007b81645cda7580bf0f0800c60472197b4a42
          else
            if i.val / 16 < 17 then
              0x559e409fdd18a742b6214a392e2d507b92284ce8f30e5b18d45286b9e8931bfcc0000000ca82403c0ecb317325a36cfefac372b2
            else
              if i.val / 16 < 18 then
                0x2a22c4192d072656e908000000748ce2194cfb65aefc78b4246c5bb2c70000000624cf200000000000001b8bc2e6542941752f9a
              else
                0x4f268e2c841045b85cf31f855a36a6ba9aae1060000000000000888748131bfcc916edb32127543ca895800000032c9c50da6ec4
    else
      if i.val / 16 < 29 then
        if i.val / 16 < 24 then
          if i.val / 16 < 21 then
            if i.val / 16 < 20 then
              0x5504761bbc82e656bc98c9572475c0770c4374e0000000b541ee5aefc799a42de5bb2c7166c40473199599556d81a49f295f9cfa
            else
              0x4abdd39585d9053e47a153bb6667c89412d7c2e1ccd5d23a110c7d88d81d57bda515ab6921dff82d091b00000000000001722398
          else
            if i.val / 16 < 22 then
              0x369bb100000002a22c418b9af2000000000000000000000000008f6525000000000000000000006ece9f0ef628c5c86ca0726478
            else
              if i.val / 16 < 23 then
                0x62e6bd0a57f1657e73e80000008e3ce20726478550d04925fcd23c20051b404fc1ccd5d17267ae4a54ab99f225053e47a153bb66
              else
                0x5ac2cdac2291436727b995ba424df5efa1f112891a31a922b0f22d507c94070627d54988c5187ac7010e8cb533e3b4bcc8000000
        else
          if i.val / 16 < 26 then
            if i.val / 16 < 25 then
              0x8c75429242a529a4b2c00000007597428cc63207476600cc631e30923413fd9fe3255c88e75c429a4b2b12853ce8dc7030c3faf8
            else
              0x60f280a0f4e463be5978cbf8122d97dc92355ca514fad1fd008c30f3b40c95722748ce200000007580bf0e75c423318c813bb07e
          else
            if i.val / 16 < 27 then
              0x1cf692a3b5ab600000000000002988f91906948000000149d0b26098a919fe22e47007b9a5824c0000001840b6c0000001f55262
            else
              if i.val / 16 < 28 then
                0xc46cdf800000062366f92284ce6ba990115714a5ef47e95434126689f593485845f172987309503c2003128bc4e
              else
                0x61509f1a5555a76cad7137d7be85f6ea2bd5abe30ac53978f22469dc31117d8725169cc181db827d88d8163d5b88206331840b68
      else
        if i.val / 16 < 34 then
          if i.val / 16 < 31 then
            if i.val / 16 < 30 then
              0x561764123c1d21cf69297ca92e3c67650000000641a518a317ec574d738b65f72657eeb12355ca62367000000004666b11acb7ca
            else
              0x55875b20bc9a26a957000000005c88e60b541f275974299556d86da04c80000000000001d7e30a8e8f4c07309504c170099a27d0
          else
            if i.val / 16 < 32 then
              0x579c420fee6824877fe0e0a9844001011a50ec25390c600000006ef20b8fcf806387ccb8000000c205b51ad153453a3e88000000
            else
              if i.val / 16 < 33 then
                0x3ef6a21b8bc2e5140978000000387ccb8fee6825702779000404772c579b98d340000001752f9a00000015669f66c970e0000000
              else
                0x4b249e23a110c579d8b12af74e4c05c89301722000000000000084bfc5a38f3885894c812c92784c05c89301722497f348e0a984
        else
          if i.val / 16 < 36 then
            if i.val / 16 < 35 then
              0x59e68823a3d3058ee03166c4041a49f293c9a38431e358c5187a38c42c9fd008c62de0b98989ae7f7462940d8de48ac3c8e1c70a
            else
              0x38c42c9b681321968c81401ee05854381645cda585f4013c9a341a49f29089be030febe1401ede1968c815f15d84b249e123c1d2
          else
            if i.val / 16 < 37 then
              0x950cc61c64e8c2a327e24e1b1a7256a08a5bdfe2a79dd8c2b14e7018ae0fbda883871c29b98d344a2f1392c927858ef4b23b5ab6
            else
              if i.val / 16 < 38 then
                0x75f8c29456ada528e4b9407062772c5790ab68441b6630c3ced05fb8c317ee30c742b620fcf80629b6df9c36eae755ef6a543318
              else
                0x337a480c7d122337a480c7d1229386c69453eb4
  signedField block 26 (i.val % 16)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 1000000 in
private theorem colStep13 : step v0 col12 0 = col13 := by
  have h : ∀ i : State, step v0 col12 0 i = col13 i := by decide +kernel
  exact funext h

set_option maxRecDepth 10000 in
set_option maxHeartbeats 1000000 in
private theorem orbit13 : orbit 13 = col13 := by
  rw [orbit, orbit12]
  exact colStep13

def col14 (i : State) : ℤ :=
  let block : ℕ := if i.val / 16 < 19 then
      if i.val / 16 < 9 then
        if i.val / 16 < 4 then
          if i.val / 16 < 2 then
            if i.val / 16 < 1 then
              0x65c3cde67229d050b421050c131a5cd0b10664de1a5da2c62664de1e602a8ae602a8b06848b7c6848b7c5eef6b06597f1c6864dd069a0632
            else
              0x5b9b9765d86a0c65c8b205f0ea6466a251a520b6648a2836666aa7dc2eda9308867e68521876e2f2f02e68094d45f5875a5f5875c609395a
          else
            if i.val / 16 < 3 then
              0x55f7b445bc307628053925d7f4425b92476567ce4861f81ee5b1df20660ee7843635ce5e3c90c5e58b6265c8b20674a07442fa52662e6596
            else
              0x5b36a025d383786a107c02f674da882f9be2f12dd889efebe6745cca59693fc6d330b45cba92068d55c06db83aa59765025d2ad42288a68c
        else
          if i.val / 16 < 6 then
            if i.val / 16 < 5 then
              0x308bbac0000000369d74a8867e68b7cf34286d2e4246e4e905c8081e57b80482835f925ecefee3110ea64e3735a364904e00000006cb5656
            else
              0x5e58b6443b042066f597e64ca5925732d425cb14225e7a8ee28bb28ab93b13e8a28366479ad9087b99465b298fa6c303606880ec84d8145a
          else
            if i.val / 16 < 7 then
              0x8babfac349645e5d86a104ce4cb23610ba45237e5c18933c86196f1a6fe3010541b92654a0c204c187ba8a23f5634b26b281cc68627d69c2
            else
              if i.val / 16 < 8 then
                0x5bc307639dc6946e3ed6654849d05509cc84c187b64c4b008192d072617acc4364904e52a0f0663dc1e644194ca65ba7808307884276d918
              else
                0x30c59c8315382839c609039aba8c63b3a1c48a22325b9247659bbd8a30e94c600000003940d96304922a4064f6247ec33263b3a1c59bbd8a
      else
        if i.val / 16 < 14 then
          if i.val / 16 < 11 then
            if i.val / 16 < 10 then
              0xb8ca7ee89efebe7d82360554b6d0304922a828258c657807c8bcfaaa4cce6b6556b4d47ebd55a3153828657807a54a28dc3fbc16c0000000
            else
              0x55024287f5eaaa3610ba400000003110ea84f094ae87437964683692882f9beb75e9ec000000036652a24e535ac308bbaa473958e882a298
          else
            if i.val / 16 < 12 then
              0x310571a0000000401811000000002f674da5e3c90c308bbaa6ef4c66308bbac714bcb0000000000000000000000657807a55893dc4cce6b6
            else
              if i.val / 16 < 13 then
                0x86d2e4246e4e90b7e3cea95ee33eb85463c3733fdcbe78a0c3110ea64c187ba5da2c625afe8325cb1422491fc8662da01c3a0d29439a9e42
              else
                0xc08d60856321d0657807e8a47a54814738c7e238b65cd0b102f12dd86e3ed663110ea800000000000000000000000000007201bb03110ea6
        else
          if i.val / 16 < 16 then
            if i.val / 16 < 15 then
              0x62da02249d5b883f6f3183a2f13a000000030e1c1c95ee33cb8454f0479ad9087b99464cce6b6308bbac5f0ea64369d74a3733fdcb8b5e44
            else
              0x567ce4800000006880ec8000000027f2c10347296253c775236652a261a402018933c84ce4cb455877227098f0c39dc68c5c8081e5afe832
          else
            if i.val / 16 < 17 then
              0x52a0f067a5bbfa70371dc4f1b22a2b9b9ea45e68128a23f56befa10681cc68649c55f4000000030c59c839c6090beb2b0e34b26b2aa28342
            else
              if i.val / 16 < 18 then
                0x285bcbc609395a619ca5200000007079b5c61f81ee57d77362b6ade8585ca3400000005eef6b0000000000000006a10232617acc45974132
              else
                0x4c4b00caafa49457b8048c01e90e349645e6745cca00000000000000830788449c55f48babfacc065f083a2f13a000000030e1c1c348ebb8
    else
      if i.val / 16 < 29 then
        if i.val / 16 < 24 then
          if i.val / 16 < 21 then
            if i.val / 16 < 20 then
              0x5237e5c6a955326196f1a308bbac714bcb02f2f02e00000002b9b9ea57d773662e6596585ca3455f07cc6ef4c666187dcc192d07254307fe
            else
              0x47acb0e528ad70510a5c851c04c663b3a1c48a22321bb62408928240790c050710932e4e490d645ca5bc2b6ade80000000000000058eee30
          else
            if i.val / 16 < 22 then
              0x348ebb80000000285bcbc5f5875a00000000000000000000000000008a47a540000000000000000000006a107c039aba8c59693fc1b92744
            else
              if i.val / 16 < 23 then
                0x5f5875c27d69c254307fe000000088f763c1b9274451d4e7246d311239dc69468d55c01bb6240597650247ec33263b3a1c510a5c851c04c6
              else
                0x5732d42a9efea43472962619ca524acfbe6828258c8bcfaaa45ee0b62b9b9ee4d6f6de78e85522f5575abf8300a30e94c63940d960000000
        else
          if i.val / 16 < 26 then
            if i.val / 16 < 25 then
              0x8743796468369294ba9ec0000000712fa5e3110ea86fe30103110ea62eda9304cce6b6308bbaa37957da94ba9e8473958e882a2982f24b58
            else
              0x5d7f4427ebd55a39a9e42310571a2bcc5ee460a30e4e418307a380fc2f1d2b0308bbaa7079b5c00000007098f0c37957da3110ea84c187b6
          else
            if i.val / 16 < 27 then
              0x1bd249689606ea0000000000000027f2c10602a8b000000004f094ae5cba92063dc1e644194ca65ba78000000005d86a10000000078e8552
            else
              if i.val / 16 < 28 then
                0xbcb16c600000005e58b6245e6812674a07442fa5265b9b97651d4e7262da02249d5b885b298fa1bae99c39dc68c474b30e
              else
                0x5d3837864ca5927201bb04acfbe6814738ca91dd4e2eec6ae5b1df20660ee7843635ce4e535ac5d2ad42790c05055f7b447d823605d86a0c
      else
        if i.val / 16 < 34 then
          if i.val / 16 < 31 then
            if i.val / 16 < 30 then
              0x528ad7046719121bd24965b36a023a0d2940000000602a8ae276d91853c77522bcc5ee61a4020460a30e5e58b64000000043b042066f597e
            else
              0x520b6647e238b666aa7dc000000058eee302b9b9ee712fa5e6187dcc69aea360000000000000071723de892fae41bae99c491fc8662da01c
          else
            if i.val / 16 < 32 then
              0x54849d03d420ea45ca5bc36229203d72cec65c3cde50b421000000006a955323ced9ee365adca0000000bb0d41c67229d050c131a0000000
            else
              if i.val / 16 < 33 then
                0x3cbcdf06a102324e3735a0000000365adca3d420ea541b9263d72cec72445326a33d38000000059741320000000521876e68094d40000000
              else
                0x486f9e0892824054a28dc47acb0e490968a490968a000000000000007f5eaaa88f763c554b6d0486f9e0490968a490968a46d31123622920
        else
          if i.val / 16 < 36 then
            if i.val / 16 < 35 then
              0x56321d0892fae4556b4d455f07cc192d0724c4b00c4064f622f5575a368b9ce7a380fc5ecefee5e7a8ee7a5bbfa4d8145a45ee0b63653526
            else
              0x368b9ce69aea3618933c84ce4cb4550242855877225509cc84c4b008192d0723fbc16c2f24b584ce4cb218933c854a0c20486f9e04671912
          else
            if i.val / 16 < 37 then
              0x8f39de06d330b4288a68c8e2f7e26db83aa280539228bb28a2eec6ae6c303603cbcdf036535266a33d38474b30e486f9e055893dc89606ea
            else
              if i.val / 16 < 38 then
                0x71723de4e490d64f1b22a4d6f6de724453240181103f6f3182f1d2b05c1dd6c5c1dd6c70371dc3ced9ee2835f926cb5656710932e8f39de0
              else
                0x3153828304922a3153828304922a8e2f7e24e41830
  signedField block 28 (i.val % 16)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 1000000 in
private theorem colStep14 : step v0 col13 0 = col14 := by
  have h : ∀ i : State, step v0 col13 0 i = col14 i := by decide +kernel
  exact funext h

set_option maxRecDepth 10000 in
set_option maxHeartbeats 1000000 in
private theorem orbit14 : orbit 14 = col14 := by
  rw [orbit, orbit13]
  exact colStep14

def col15 (i : State) : ℤ :=
  let block : ℕ := if i.val / 16 < 19 then
      if i.val / 16 < 9 then
        if i.val / 16 < 4 then
          if i.val / 16 < 2 then
            if i.val / 16 < 1 then
              0x624002698cbe78c4ddbfe213793a9259a2155189004a85a31929989004aa5c6e2b5971b8ad8642668019099a025b96ef61870f3aa6439a159968c9ce
            else
              0x58509749687965061e51ab96ca86a86279bea13b19cdc84adede98b764982d2a9d420deee7c4ecf5f98b59124e63cd2e416f7ab825bdeae1172d7a82
          else
            if i.val / 16 < 3 then
              0x52f9a7c161a3e4e269cd21968747025847ad394d527f45eac85995feb17c62575d310391c8a5a9a9d416ab75a661e51ab18cba648409cb3897d3cf0e
            else
              0x5786e9d965a9ad465ae2990b62aefa83554748b5443f884877b498f1816e564bc9c1a4132dc591499f1935bb64695fc3495952d7659e370089bdf280
        else
          if i.val / 16 < 6 then
            if i.val / 16 < 5 then
              0x2eca59d00000000347b4e1a0deee7cb10675da07bcdae44454c4163a98f6542bdbd09af87865b026ab8bc9546e4b4917d8d10688a00000001a2bbe7e
            else
              0x5aadd6a10463ddc62f4ed49826740a53d0e3b9642ebfa5ac8beb89c6457eb1fefdca12b7b7a44c190420a331b2577dfdb9a150088649d41b12b334f6
          else
            if i.val / 16 < 7 then
              0x8637b4b0ca694b25a1e595127a8426341b2f813d9714017bbdac1779ff2e6b8b2b8144c926e518d41a12550f72852bf358cab63067d028d28996a38e
            else
              if i.val / 16 < 8 then
                0x5868f938debab146a6c30d945e821851d500412550f6e498105f0609395a5dd4c360d10688a4fad83a97fdc65e4160b6198876c547dd9c920984b3e4
              else
                0x2ef85f40bd4b37037951d50de3580c5fd42c2117de3965847ad395a1ff7a2f10bf380000000373a2568ba737723dd5e53915ed2965fd42c215a1ff7a
      else
        if i.val / 16 < 14 then
          if i.val / 16 < 11 then
            if i.val / 16 < 10 then
              0xb1b2188a121ded2790ae45148771002e9cddc9f5fb45061a5eb62194052a49d081b9485e61c79e22038bd4b37061a5eb5946a9b0c3d628d600000000
            else
              0x51cfd9c1e94145e341b2f8000000002f2551c12f6254a823c1c09100ad128355474ac2e642000000000d1536de4b5c5120bb29672447ef83a0b66b04
          else
            if i.val / 16 < 12 then
              0x2f23f88800000003da15ff000000002d8abbe96a6a7502eca59c9aba1d362eca59d1b40f064000000000000000000000018697ad65247fc31274206e
            else
              if i.val / 16 < 13 then
                0x81ef36b91115310b114887a407785ab1616dc0d4b5cb4b796e970bc9546e49543dc968c64a657646089642ebfa464d5fa97cfe20837cff850de07906
              else
                0xb902c9614aed50061a5eb6a15114d47ca79541e5e456a59a21550b5443f86a6c30d8bc954700000000000000000000000000000006d800590bc9546e
        else
          if i.val / 16 < 16 then
            if i.val / 16 < 15 then
              0x5f3f88391b268ec3d2e0810df736fe00000000bc2e624901de162c55c82444c190420a331b249d081b8bb296745b2a1aa0d1ed386352d72d2c690178
            else
              0x53549fd00000000649d41b00000000266dc770ca07cb65076acd8d1536de5df0e8d05eef6b049ea10a148ab46a6c076f70debab0c58ea63d95d91822
          else
            if i.val / 16 < 17 then
              0x4fad83a9d6313aa6c46c8412f9314629f73f190d16e36852bf35adfc77da7d028d291c8dd5c00000000bbe17d037951d52df047e232ad8c1a8ee04d2
            else
              if i.val / 16 < 18 then
                0x26b5862172d7a825defab8800000006c7444417ab216654c24138a757cc4551d393000000005b96ef60000000000000001985acd65dd4c361577054a
              else
                0x49810602911e424542bdbd2e2e69e2329a52c98f1816e0000000000000007dd9c9211c8dd5c8637b4b2e3a99dc37dcdbf800000002f0b9890ca54b0c
    else
      if i.val / 16 < 29 then
        if i.val / 16 < 24 then
          if i.val / 16 < 21 then
            if i.val / 16 < 20 then
              0x4f65c50199c6ad65de7fcb8bb296746d03c190b59124e00000000a7dcfc654c241397d3cf0e551d393149ca4146ae874d97776be01824e56942f9ae2
            else
              0x44cdc0393ce5bd04e32d4a13abc6265fd42c2117de3961aa9f2b20ffc1d474a70001b3591624b5547c90cc9fe029d5f3100000000000000015604748
          else
            if i.val / 16 < 22 then
              0x32952c30000000026b586216f7ab8200000000000000000000000000000085445350000000000000000000000065ae2990de3580c564bc9c06a464b0
            else
              if i.val / 16 < 23 then
                0x5bdeae10996a38e50be6b88000000083ddbb406a464b04ebd2b4910e471237aeac51935bb641aa9f2b15952d76457b4a597f50b084e32d4a13abc626
              else
                0x53d0e3ba8e468343281f2d977beae247d96539f5fb450865014a90d2b7da29f73f292b028fa748ea008b5fa2fab84cd968bc42fce373a25680000000
        else
          if i.val / 16 < 26 then
            if i.val / 16 < 25 then
              0x823c1c09100ad128f4bcc2000000006cf08848bc954706b8b2b80bc9546e2d2a9d41274206e2eca59c8d5c02b28f4bcc1111fbe0e82d9ac10b574ff8
            else
              0x5a1d1c09e78880e3781e418bc8fe222a188b290d786324b502131d5cfbac2d581940bb296726c74444000000006c076f70d5c02b22f2551c12550f6e
          else
            if i.val / 16 < 27 then
              0x1abd2c0a1095e7e000000000000000266dc77171b8ad8000000012f6254a591499f17fdc65e4160b6198876c5400000001687965400000001d23a802
            else
              if i.val / 16 < 28 then
                0xb55bad3800000005aadd6990d16e36632e99210272ce2585097493af4ad25f3f88391b268ec577dfdb86a9330837aeac31122ca0e
              else
                0x596a6b51826740a6d8005911f6594e7ca795428c088de2d36cd395feb17c62575d310391c8a4b5c5121678dc0274a700014be69f0790ae4516879650
      else
        if i.val / 16 < 34 then
          if i.val / 16 < 31 then
            if i.val / 16 < 30 then
              0x4f396f410fda1121abd2c095e1ba7637cff85000000005c6e2b58984b3e45076acd8a8622ca5df0e8d10d786325aadd6a000000004118f7718bd3b52
            else
              0x4ec67371e5e456a62dd9260000000055811d20a7dcfca6cf088497776be065d41b68000000000000001b47811284042de06a93308464d5fa97cfe208
          else
            if i.val / 16 < 32 then
              0x517a0860eb9f35243327f80d09d7dc3b091951890009a4ddbfe2000000006671ab58eab8856344dd2180000000b43cb2918cbe78c4de4ea480000000
            else
              if i.val / 16 < 33 then
                0x3a8cd561985acd64b4917d80000000344dd218eb9f352513249b8ec246546dad819998bc4dc00000001577054a000000013b3d7e663cd2e400000000
              else
                0x45cac6220ffc1d451aa6c31133700e4633d0c918cf4320000000000000007a50517a0f76ed0521dc401172b1884633d0c918cf43244391c48d09d7dc
        else
          if i.val / 16 < 36 then
            if i.val / 16 < 35 then
              0x52bb54021010b785217987149ca4141824e56926041803dd5e538b5fa2fa346f1e29d5cfbac5b026ab96b22fae758c4ea92b334f6434adf68d122ae2
            else
              0x346f1e2997506da17bbdac127a842851cfd9c148ab46a51d50041260417c1824e568f58a3582d5d3fe127a842617bbdac1463506845cac6210fda112
          else
            if i.val / 16 < 37 then
              0x89affba1a4132dc26f7ca0223e82ea695fc3489a73486271915f8b4db34e68540220ea335583448ab8998bc4dc448b2839172b1885247fc321095e7e
            else
              if i.val / 16 < 38 then
                0x6d1e04492d551f24be4c5192b028fa6dad8198f6857fc3d2e0810b56065058a5c33162970cc6c46c840eab885626be1e19a2bbe7e6cd6458a26bfee8
              else
                0x2f52cdc0ba737722f52cdc0ba7377288fa0ba92d4084c
  signedField block 30 (i.val % 16)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 1000000 in
private theorem colStep15 : step v0 col14 0 = col15 := by
  have h : ∀ i : State, step v0 col14 0 i = col15 i := by decide +kernel
  exact funext h

set_option maxRecDepth 10000 in
set_option maxHeartbeats 1000000 in
private theorem orbit15 : orbit 15 = col15 := by
  rw [orbit, orbit14]
  exact colStep15

def col16 (i : State) : ℤ :=
  let block : ℕ := if i.val / 16 < 19 then
      if i.val / 16 < 9 then
        if i.val / 16 < 4 then
          if i.val / 16 < 2 then
            if i.val / 16 < 1 then
              0x5ec458365f6800284b0f76c04b158eca5678c6b85e69d34a56dac80a5e69d34e58df243e58df2440603d285c603d285c584c22405e14f34c604a49b061cde1a6
            else
              0x5518938e56cda6b45e2bb1505784880c5e91374a4baf9a147f7ed0ae5f2ff6342b849ef07eadacb04bb5b21e2bac02ee5fd39e2c587d22ea587d22ec591024ea
          else
            if i.val / 16 < 3 then
              0x5004967c5526d9662539f09a56d062c255101b665042b8805b60c51e54ddf6385eb966403e7a33a6572286b4572fa80a5e2bb1505f4c683c3e4932fe5bcfe7c6
            else
              0x540f2d8a55d911906195d2a82bc6459a7e936a062b9ee1987f648e0660486ab25337f18465046bc4559e74386102d0a865428dba533e098a56a8fec225781294
        else
          if i.val / 16 < 6 then
            if i.val / 16 < 5 then
              0x2d13fafc000000003273fd227eadacb0aa73f24a7d2b71fa41bb3110557f3e0e50d5ba802550ae9a576d016e2d521cf6487609f2324c99260000000064c9ce66
            else
              0x572fa80c3e9e12f85f2504465cb1b1c25097987a5595fc1257459d6e258ed092ab1db2467f7ed0ae421011107d970ffe54091582648bac7060db6cb0482129f2
          else
            if i.val / 16 < 7 then
              0x8107d6ac30b1c8a656cda6b84712e03a3232567c4c987cc416e5bbd85a5d43e26767c1b04e504bf64e8e6df046a2ae6a8050f55630bee9fa785ed7ae24eb803a
            else
              if i.val / 16 < 8 then
                0x5526d9663595e99466a3bf064e814ca04ebf6e9846a2ae6646cb2190172d7a825a50228c324c99264cc97d6e5c428f163ecf13a25e92024878f1d9ac24ba7f90
              else
                0x2d39b2182d712df8357a97b8357f2b8c5c23a6544361109a55101b665364a4ea2d4a581600000000353c75be2cf4e9fa3b6a5f1a430c309a5c23a6545364a4ea
      else
        if i.val / 16 < 14 then
          if i.val / 16 < 11 then
            if i.val / 16 < 10 then
              0xaae92cf67f648e0674a983684f0c07302cf4e9fa78b3b7b45df89c1481187caa46f78e664eeceaa4753c85622d712df85df89c124ebd3f3c3b1b972400000000
            else
              0x4ebbe9f87587c8b23232567c000000002d521cf848d80b467d5ff74e418db5127e936a06aa3f6cf4000000003259ba7a48832b442d13fafa41e2950e7dcb9550
          else
            if i.val / 16 < 12 then
              0x2d57796a000000003b467fc8000000002bc6459a572286b42d13fafa66f89f062d13fafc68e63d380000000000000000000000005df89c124f28dd3c46f78e66
            else
              if i.val / 16 < 13 then
                0x7d2b71fa41bb3110aa7d8ef28a933c56aab214443336184cb0e0032c2d521cf646a2ae6a56dac80a53fb2b925595fc12439badee5bbe205435aca794356d766a
              else
                0xb1d88b284f77a5305df89c1680619b547820b5b474f4c6be5678c6b82b9ee19866a3bf062d521cf800000000000000000000000000000000693b1d382d521cf6
        else
          if i.val / 16 < 16 then
            if i.val / 16 < 15 then
              0x5bbe205a43f08df03af7b7d035ab9862000000002d46d36c8a933c54aaab0af8421011107d970ffe46f78e662d13fafc5784880c3273fd223336184caadf904c
            else
              0x5042b8800000000060db6cb00000000024f8a18830a122aa4d52e2ba3259ba7a5a635be816e5bbd84712e03c4efa0bf267bca1ac3595e98c557f3e0e53fb2b92
          else
            if i.val / 16 < 17 then
              0x4cc97d6e70fbb4da68652ae448e05e422862b28240bdea7a8050f556b120854e785ed7ae448f1304000000002d39b218357a97b8b0ff395630bee9fa9d8879e2
            else
              if i.val / 16 < 18 then
                0x2529a234591024ea5a6617f20000000068843be45b60c51e51b88526284bf48051f6a72400000000584c224000000000000000006241fa1a5a50228c52790322
              else
                0x46cb21949dea7b3450d5ba80b1a8f95630b1c8a660486ab2000000000000000078f1d9ac448f13048107d6acb1ca455035ab9862000000002d46d36c30ae4400
    else
      if i.val / 16 < 29 then
        if i.val / 16 < 24 then
          if i.val / 16 < 21 then
            if i.val / 16 < 20 then
              0x4c987cc462801c1a5a5d43e22d13fafc68e63d382bac02ee000000002862b28251b885265bcfe7c651f6a7244f2b0c9c66f89f065a563a94172d7a824d83e366
            else
              0x4218640e4c1908b04b65ac084bba8c065c23a6544361109a19a82d787f075b08705f163068c72c36487e5cee40b0c924284bf4800000000000000000523ae120
          else
            if i.val / 16 < 22 then
              0x30ae4400000000002529a234587d22ea0000000000000000000000000000000080619b540000000000000000000000006195d2a8357f2b8c5337f1841997877c
            else
              if i.val / 16 < 23 then
                0x587d22ec24eb803a4d83e366000000007ef09d041997877c4bc428b241b2de123595e9946102d0a819a82d78533e098a430c309a5c23a6544b65ac084bba8c06
              else
                0x5097987a9d6e374430a122aa5a6617f2450b56f678b3b7b481187caa40c16f1e2862b2864818d6f6704e70322bbdf29ab15c472a2d4a5816353c75be00000000
        else
          if i.val / 16 < 26 then
            if i.val / 16 < 25 then
              0x7d5ff74e418db5128a03bf040000000068d91be62d521cf86767c1b02d521cf62b849ef046f78e662d13fafa3363944a8a03bf0041e2950e7dcb95502ba73498
            else
              0x56d062c2753c8562356d766a2d57796a2879708640ce9076487ad84870eb0edc2ba3aff02d13fafa68843be40000000067bca1ac3363944a2d521cf846a2ae66
          else
            if i.val / 16 < 27 then
              0x19b54ece7f219db2000000000000000024f8a18858df24400000000048d80b46559e74385c428f163ecf13a25e9202480000000056cda6b800000000704e7032
            else
              if i.val / 16 < 28 then
                0xae5f501600000000572fa80a40bdea7a5f4c683c3e4932fe5518938e4bc428b25bbe205a43f08df05409158219a4a8d43595e98c41eae80e
              else
                0x55d911905cb1b1c2693b1d38450b56f67820b5b49d0c35ee2b8cf1ee54ddf6385eb966403e7a33a648832b4456a8fec2705f16305004967c74a9836856cda6b4
      else
        if i.val / 16 < 34 then
          if i.val / 16 < 31 then
            if i.val / 16 < 30 then
              0x4c1908b04185621219b54ece540f2d8a35aca7940000000058df243e24ba7f904d52e2ba287970865a635be840ce9076572fa80c000000003e9e12f85f250446
            else
              0x4baf9a1474f4c6be5f2ff63400000000523ae1202862b28668d91be65a563a9462147e1e000000000000000068f82ce67f0adfac19a4a8d4439badee5bbe2054
          else
            if i.val / 16 < 32 then
              0x4e814ca038a7ed7a40b0c924323aa97838beab7c5ec458364b0f76c00000000062801c1a3880897e3254ec2200000000ad9b4d6c5f6800284b158eca00000000
            else
              if i.val / 16 < 33 then
                0x3869cb806241fa1a487609f2000000003254ec2238a7ed7a4e504bf638beab7c695a2e3a6252a0200000000052790322000000004bb5b21e5fd39e2c00000000
              else
                0x43389d707f075b084ebd3f3c4218640e43805c1a43805c1a00000000000000007587c8b27ef09d044f0c073043389d7043805c1a43805c1a41b2de12323aa978
        else
          if i.val / 16 < 36 then
            if i.val / 16 < 35 then
              0x4f77a5307f0adfac4eeceaa44f2b0c9c172d7a8246cb21943b6a5f1a2bbdf29a326baa2670eb0edc576d016e57459d6e70fbb4da482129f240c16f1e3251677e
            else
              0x326baa2662147e1e16e5bbd84712e03c4ebbe9f84efa0bf24ebf6e9846cb2190172d7a823b1b97242ba734984712e03a16e5bbd84e8e6df043389d7041856212
          else
            if i.val / 16 < 37 then
              0x84675d3065046bc42578129483eb193265428dba2539f09a258ed0922b8cf1ee648bac703869cb803251677e6252a02041eae80e43389d704f28dd3c7f219db2
            else
              if i.val / 16 < 38 then
                0x68f82ce6487e5cee48e05e424818d6f6695a2e3a3b467fc83af7b7d02ba3aff0554f2b2c554f2b2c68652ae43880897e2550ae9a64c9ce6668c72c3684675d30
              else
                0x2d712df82cf4e9fa2d712df82cf4e9fa83eb1932487ad848
  signedField block 32 (i.val % 16)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 1000000 in
private theorem colStep16 : step v0 col15 0 = col16 := by
  have h : ∀ i : State, step v0 col15 0 i = col16 i := by decide +kernel
  exact funext h

set_option maxRecDepth 10000 in
set_option maxHeartbeats 1000000 in
private theorem orbit16 : orbit 16 = col16 := by
  rw [orbit, orbit15]
  exact colStep16

def col17 (i : State) : ℤ :=
  let block : ℕ := if i.val / 16 < 19 then
      if i.val / 16 < 9 then
        if i.val / 16 < 4 then
          if i.val / 16 < 2 then
            if i.val / 16 < 1 then
              0x5b58af8c96f21dc244853204e1215d2742535c954f16b0f1758539f85a396b0f175a5578bff9955e2ffe85c852e7817214b9e25514577a16a27355a5c8e264d9787940e2
            else
              0x51f6f30a94e5a37385a9955d79504dda905adead5612302028c7a90e90096e88c23029ea48841e808420448c4aa258a814c00e5c11f80a154d73e925535cfa515668e092
          else
            if i.val / 16 < 3 then
              0x4d1e74fa147f9773e23deedf394e6f918251eed54f9352393ec581ef2259473ba8d45b3751350f093b3a253d0864e14f65f88e5a9955d716e6ee6d03c0374be961ab693e
            else
              0x50c6cccf949e9b22c5dba8aa30a85c7eba79f020d68a7f0e0b87a7ef9569735b48965033cace184b9ba6c525263b517558888c6158de98940dfd13e5380fce08902577c8
        else
          if i.val / 16 < 6 then
            if i.val / 16 < 5 then
              0x2b6a1bb1000000000308476479e8084204a419302f9e22cd4a63f470b24148eaf5e64dad4d7b08fb9d9ce5406dd8b8ae522ebe45bd59938c1a63b220000000018419970e
            else
              0x53d97e240f0f5b4f45b80d23696414473a4d82dd799492917ea53ebf60b8906399c6a48d212e9ea43a4023f8103a41e352d8aa50c2a34d9836fd7185d3b3aa51160d844e
          else
            if i.val / 16 < 7 then
              0x7c14c22b0bb6f8eba53968dcf1116ed8ee30579f1e1275be5e81613089015bd49d3663736c6012defab3e4ba65ace110165da27b97d9558bb936e0e73e2556c88e25c4c6
            else
              if i.val / 16 < 8 then
                0x51fe5dcf8ce45721462ed8bb592e758be84bc7d2f8110165d9e442ab5910591024ea56ec2f780c1a63b2249f871a4962e4a68e3c5ee56796c71a6dc7446bdec08d9fe41c
              else
                0x2b89e3480aea70ec03375362f0ce07500c589d45601037ef13e51eed54f941572cda2b954247800000000334ac6308ad538ec2391d9a91902970f3e589d4560141572cda
      else
        if i.val / 16 < 14 then
          if i.val / 16 < 11 then
            if i.val / 16 < 10 then
              0xa46941da9e9fbe55a7063f4571305821e02b54e3b09d07137b85a6ebecc1f08084aa443f8fe792f9b8fec70c85cd58aea70ec05a6ebecb92f80e5ec38e7cb94000000000
            else
              0x4bc56bd01c3ef12a630579f1e0000000002b948bb01180127a278af147e8fc9fe89279f020d6a8fd54368000000000c1ca1a7645c651680ada86ec23f61f2a39e3e255fc
          else
            if i.val / 16 < 12 then
              0x2b9e3a1c80000000039051a3d0000000002a171fae94f4219382b6a1bb098c9e10d62b6a1bb1193c4d82c0000000000000000000000000169bafb2e4c29ba7b110fe3f9e
            else
              if i.val / 16 < 13 then
                0x788b35298fd1c2c90a41fc0d9a151d5432a443a02e0c53b17a4aa59af9f0ae522ebe4405976894e7e168e50bc9ae09492917ea4107c5249615fb78033a0e5050cdb0f96e
              else
                0xab036f9e1317e25e05a6ebecc9ee8ce15473b7e56e1c25d70b2535c954f0a7f0e0b862ed8bb58ae522ec00000000000000000000000000000000000652b2e8b0ae522ebe
        else
          if i.val / 16 < 16 then
            if i.val / 16 < 15 then
              0x5857ede190506f69438cf4b3f0ce5ab966000000000ae4b6c748547550c290fb476c3f8103a41e352d8aa443f8fe78ada86ec4541376a40c211d91e314ec5e92918ac4c0
            else
              0x4d48e4fb0000000005d3b3aa5000000000239269050bb4212be4a5649778c1ca1a7656f950cf0584c2240445bb63c12fbf6f3a63ad64df0ce45720c523abd79942f26b82
          else
            if i.val / 16 < 17 then
              0x49f871a49b289650a64990db611817e59e26dd62478f939325e7b97d955aaa204f6273e2556c9082e1bec000000000ae278d203375362f2a9c5576a2ee4db83a5e58da72
            else
              if i.val / 16 < 18 then
                0x23b3e13015668e09256fea76080000000064ae45b61607bc8964ebf9ccf89b37671c4eea0ccf0000000005514577a0000000000000000017a44717e56ec2f7813d0c593a
              else
                0x442ab59225f649bc44dad4d7b2ab951b6a2edbe3ae9735b4896000000000000000007446bdec1082e1bec7c14c22b2abf013643396ae598000000002b92db1d0bb65f214
    else
      if i.val / 16 < 29 then
        if i.val / 16 < 24 then
          if i.val / 16 < 21 then
            if i.val / 16 < 20 then
              0x49d6f97a17aee317e56f5274d8ada86ec464f1360b0a814c00e0000000009b75891e4ebf9ccf961ab693e4eea0ccf130454fe46327843595bc163e81644093a929df068a
            else
              0x3f86b32392489a09048a7e67a123877be6589d45601037ef13e18b05ac91e8fd455c6c3760181936ff82a45c309128f915530826cdd9c70000000000000000013c629938
          else
            if i.val / 16 < 22 then
              0x2ed97c8500000000023b3e130154d73e9200000000000000000000000000000000007ba33855000000000000000000000000005dba8aa30ce07500c5033cace06293ef28
            else
              if i.val / 16 < 23 then
                0x5535cfa508e25c4c64a77c1a28000000007a2fc8d606293ef2848e86fa48fd056e9233915c8517558888c18b05ac9140dfd13e40a5c3cf96275158048a7e67a123877be6
              else
                0x4d82dd79a5e111bd42ed084af95bfa9d82426066f79d07137b87c20212a8f942cf0226dd6248915f6c6526c2c01188a845c0baaaae8f9e8ae55091e334ac630800000000
        else
          if i.val / 16 < 26 then
            if i.val / 16 < 25 then
              0x78af147e8fc9fe89284e553b800000000064e83e368ae522ec063736c600ae522ebe29ea4884110fe3f9e2b6a1bb08c5b75ba284e553b70fd87ca8e78f8957f0a8079eb8
            else
              0x539be4609c3217356336c3e5b8ae78e87226eceac88f966ae5a45c0a1e91b25be90c29ff80840ada86ec264ae45b600000000063ad64df0c5b75ba22b948bb0110165d9e
          else
            if i.val / 16 < 27 then
              0x18b9529e9e94504060000000000000000023926905155e2ffe8000000001180127a2525263b5162e4a68e3c5ee56796c71a6dc0000000014e5a373c000000001b0b00462
            else
              if i.val / 16 < 28 then
                0xa7b2fc4780000000053d97e238f939325e5b9bb9b40f00dd2fa51f6f30a923a1be925857ede190506f69450c2a34d862b7ce8033915c830fd9e888e
              else
                0x527a6c8b16414473a652b2e8b109819bde73b7e56e25d055a7e29eff8039473ba8d45b3751350f093b3a245c6516814e03f3826c37601813479d3e87063f45714e5a3738
      else
        if i.val / 16 < 34 then
          if i.val / 16 < 31 then
            if i.val / 16 < 30 then
              0x492268240fc892a9218b9529e9431b333e33a0e5050000000005578bff988d9fe41c4a56497789bb3ab2256f950cf0f966ae5a53d97e240000000003c3d6d3d16e0348da
            else
              0x48c080a31c25d70b25ba2308c0000000004f18a64e09b75892264e83e3695bc163e85e720b6080000000000000000193f5d8da7a41b880062b7ce804107c5249615fb780
          else
            if i.val / 16 < 32 then
              0x4b9d62fa0da0121623e4554c20c1753a74368fd0d916d62be324853204e0000000005ebb8c5f8d9958366306f3e47800000000a72d1b9d16f21dc24485749d0800000000
            else
              if i.val / 16 < 33 then
                0x3655d85a17a44717e45bd5993800000000306f3e478da0121624b7beacf8da3f43646540668b97a71ed840000000013d0c593a0000000012312a8965c11f80a000000000
              else
                0x40ba9e261e8fd455c4be0397b0fe1acc8e40eb9ed0903ae7b420000000000000000070fbc4a99e8bf23584c160878102ea789840eb9ed0903ae7b423f415ba48c1753a74
        else
          if i.val / 16 < 36 then
            if i.val / 16 < 35 then
              0x4c5f89781e906e2004be6e3fb130454fe41644093a910aad648391d9a918a845c0ba307ec6c89b25be90c5406dd8b94fafd82e6ca259429160d844e3e50b3c08c1b35c7a
            else
              0x307ec6c8979c82d82161308901116ed8f04bc56bd012fbf6f3a4bc7d2f8110aad6441644093a8e39f2e502a01e7ae1116ed8ee1613089012e996b3840ba9e260fc892a92
          else
            if i.val / 16 < 37 then
              0x7f59abee184b9ba6c24095df21fc132fba6158de9888f7bb7ce2418e6718a7bfe00e60dbf5c60d9576168306cd71e97a71ed843f67a223902ea78984c29ba7b1e9450406
            else
              if i.val / 16 < 38 then
                0x64fd76369170c244a4605f967915f6c6526540668b8e41468f438cf4b3f0a7fe02105218c42314863108c64990db60d995836623ee767398419970e64dbfe0a9fd66afb8
              else
                0x2ba9c3b00ad538ec22ba9c3b00ad538ec27f04cbee9170287a4
  signedField block 34 (i.val % 16)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 1000000 in
private theorem colStep17 : step v0 col16 0 = col17 := by
  have h : ∀ i : State, step v0 col16 0 i = col17 i := by decide +kernel
  exact funext h

set_option maxRecDepth 10000 in
set_option maxHeartbeats 1000000 in
private theorem orbit17 : orbit 17 = col17 := by
  rw [orbit, orbit16]
  exact colStep17

def col18 (i : State) : ℤ :=
  let block : ℕ := if i.val / 16 < 19 then
      if i.val / 16 < 9 then
        if i.val / 16 < 4 then
          if i.val / 16 < 2 then
            if i.val / 16 < 1 then
              0x5801fd70e584e5630045a9cb67045aca327a5052869e0574881e7a50803ef32574881e7e523778ace523778ad058f8d723c58f8d723c51f2e42d05720e9a7c58fef73905a92a6d5a
            else
              0x4eed948a6507a1eddc572b85a8050cf6f734575ae227a45f47ffc475dcf0ff6583431b0c285c7cc30757b603f845f757bce286edd02e58808a7045209c057a5209c057c524e54d7a
          else
            if i.val / 16 < 3 then
              0x4a4b006b44ef0688d6228d3b0a25081182424ee5cc8d64a67fcab854ed9b8ce4ed23c75057d24830839e48e47e50a1b71dc50a7d7332572b85a805816dcb0439cdb21d6552173f76
            else
              0x4da7998924f47610a85a1334d90287b1d2da756f2014e2868bced875d0b0d4e5977ab99a4d433108c5d80046544f2c08f5059cea05905d9d00a4a4d4608c92506eb7e4222aa3749c
        else
          if i.val / 16 < 6 then
            if i.val / 16 < 5 then
              0x29cd84dcc0000000002eaa80afa757b603f89df67d6d27410783b23ce8cde104f19a4f7e4aac912b82297d70a250ca288ee29ea811c6431e5178a2e98206fe0000000005d64ac4f6
            else
              0x50a7d733439f54a5d058047c70e558ac8f724a8f94eb24f2440f8250b7c84ee22b4d349a9e45adece75dcf0ff63d10662107442ac7b64da4c1c8a5d47b010059bc4019842f6b938a
          else
            if i.val / 16 < 7 then
              0x7758c2fac2d17d646e507a1ede041c1e79422e8be045447259d62c154515de853ae34f2a5faa223d048b920fc648d61d3c0417df3e9a7703726562d1df65c26f8d533d622341f3b2
            else
              if i.val / 16 < 8 then
                0x4ef0688d631a0422945f4eb192648cffd27048ecf9668417df3e9641a06f69815668e09253a814dd42e98206fe473c798d65556f08c63a0c2687a57bfe7f106fd1e7bd4221d43108
              else
                0x29e90716829f8ff3c83183e6be03195a628c553d5c70c3e73f37024ee5cc8d64d5dbe24a29f0cb5660000000003166ea7e629bf06bca36ec14dd23e4c5b302553d5c70c4d5dbe24a
      else
        if i.val / 16 < 14 then
          if i.val / 16 < 11 then
            if i.val / 16 < 10 then
              0x9e2d2d97e75d0b0d4e6c3dbaef0493b4f11029bf06bca6fb4eb7dc5706fd72c7760873aa41a58c2964902316746c824f6ea29f8ff3c85706fd72a49168e91c36c7545dc000000000
            else
              0x48eb553c86ca56bc3a2e8be045400000000029ea811c8434c09cde7428f89063cd395e12756f2014e9dddfd17c0000000002e9e408524324718dc29cd84dca3cfb2e20e745b2cd08
          else
            if i.val / 16 < 12 then
              0x29f6eb6ba00000000036db58c80000000000287b1d2da50a1b71dc29cd84dca5f7649d2629cd84dcc6122e78c00000000000000000000000000005706fd72a4948c2d1c41a58c296
            else
              if i.val / 16 < 13 then
                0x7410783b23ce8cde109dfaf957a8034d7aee9e1379acc2f77c87bca4074084c29ea811c6417df3e9a50803ef324da3f6cf24f2440f823e8f4b856550dfff0c31aade294317dc6a92
              else
                0xa47b31848496d835105706fd72e770b36a546f7056fdc6c60d74465052869e02868bced85f4eb192629ea811c8000000000000000000000000000000000000614a7fcc029ea811c6
        else
          if i.val / 16 < 16 then
            if i.val / 16 < 15 then
              0x550dfff123eb6e3c5836b698488319ac2e8a00000000029ef272bc8034d7aec9e10315803d10662107442ac7b641a58c29629cd84dcc50cf6f7342eaa80afa2f77c87bc9e28b1ad4
            else
              0x4a67fcab800000000059bc40198000000000223a3f5002d1012072477c922222e9e4085253b10cb30154515de841c1e79444908517c25fd1ba7cc31a04228c4f19a4f7e4da3f6cf2
          else
            if i.val / 16 < 17 then
              0x473c798d6687a979ba60e6b116c434febeda2566bb49a3bf601a62770372656a4292d0166f8d533d63f9ab5e1400000000029e9071683183e6be0a419a481e2d1df65c291de6eb82
            else
              if i.val / 16 < 18 then
                0x22511b7ac524e54d7a53b805f9200000000060f52f36c54ed9b8ce4bdad6d16255c1f4984bf7d311400000000051f2e42d00000000000000000005b0315f0253a814dd44c34a3512
              else
                0x41a06f69c920c270d44aac912b8a468d501e2d17d646e5977ab99a0000000000000000006fd1e7bd43f9ab5e147758c2faca4785d818319ac2e8a00000000029ef272bc2d16321c8
    else
      if i.val / 16 < 29 then
        if i.val / 16 < 24 then
          if i.val / 16 < 21 then
            if i.val / 16 < 20 then
              0x47259d62c5b201230253ae34f2a29cd84dcc6122e78c0286edd02e0000000002566bb49a4bdad6d16552173f764bf7d3114491f2da6c5f7649d2653aaec9dc15668e09247936e4ce
            else
              0x3d144840e46504967045fc9cfc84624353c6553d5c70c3e73f370217c20453075a5367506831873106114696be4322339863befe190c255c1f4980000000000000000004c17a7110
          else
            if i.val / 16 < 22 then
              0x2d16321c800000000022511b7ac5209c057a000000000000000000000000000000000000770b36a540000000000000000000000000005a1334d903195a628c4d433108c17ba40134
            else
              if i.val / 16 < 23 then
                0x5209c057c22341f3b247936e4ce000000000759a9a74c17ba401344628b12723ce4ebc1231a04229459cea059017c2045304d4608c923e4c5b302553d5c70c45fc9cfc84624353c6
              else
                0x4a8f94eb291d22e8e42d101207253b805f923fd4ae6066fb4eb7dc7760873aa3bf7a5d062566bb49e42f2d718e6829c2f1228773b0daa4413904a29f0cb5663166ea7e6000000000
        else
          if i.val / 16 < 26 then
            if i.val / 16 < 25 then
              0x7428f89063cd395e127ff1e759c000000000611cc776e29ea811c85faa223d029ea811c6285c7cc3041a58c29629cd84dca2f8d007ba7ff1e75983cfb2e20e745b2cd08286c9f0d8
            else
              0x5081182426c824f6ea317dc6a9229f6eb6ba25715749e3bfdc5e5e43208f6e06872d35bc286afae3029cd84dca60f52f36c0000000005fd1ba7cc2f8d007ba29ea811c8417df3e96
          else
            if i.val / 16 < 27 then
              0x17c82468675b1769fa000000000000000000223a3f500523778ad0000000000434c09cde4f2c08f505556f08c63a0c2687a57bfe7f10000000000507a1ede00000000006829c2f12
            else
              if i.val / 16 < 28 then
                0xa14fae66600000000050a7d73323bf601a625816dcb0439cdb21d64eed948a64628b1272550dfff123eb6e3c584da4c1c8a17c06028c31a04228c3cff1040e
              else
                0x4f47610a8558ac8f72614a7fcc03fd4ae6066f7056fdc91a47638e28605ee2e4ed23c75057d24830839e48e47e4324718dc506eb7e426831873104a4b006b46c3dbaef0507a1eddc
      else
        if i.val / 16 < 34 then
          if i.val / 16 < 31 then
            if i.val / 16 < 30 then
              0x4650496703ccfb3c1217c8246864da79989231aade294000000000523778ace221d43108477c9222225715749e53b10cb303bfdc5e5e50a7d733400000000039f54a5d058047c70e
            else
              0x45f47ffc46c60d7446583431b0c0000000004c17a71102566bb49e611cc776e53aaec9dc5aedddf06000000000000000000612b4596e75a6da9f417c06028c3e8f4b856550dfff0c
          else
            if i.val / 16 < 32 then
              0x48cffd270346f2668a3befe190c2e8fc26503479c268c5801fd70e45a9cb6700000000005b2012302345cc628e2e9c028fa000000000a0f43dbbc584e5630045aca327a000000000
            else
              if i.val / 16 < 33 then
                0x34522a2905b0315f02431e5178a0000000002e9c028fa346f2668a48b920fc63479c268c6158fdec25b0ada3080000000004c34a351200000000045f757bce58808a704000000000
              else
                0x3e5177f0075a53675049168e91c3d144840e3e72f01aa3e72f01aa0000000000000000006ca56bc3a759a9a74c493b4f1103e5177f003e72f01aa3e72f01aa3ce4ebc122e8fc2650
        else
          if i.val / 16 < 36 then
            if i.val / 16 < 35 then
              0x496d8351075a6da9f4490231674491f2da6c15668e09241a06f69c36ec14dd228773b0da2ea69e8fe6872d35bc50ca288ee50b7c84ee687a979ba42f6b938a3bf7a5d062e9a5e656
            else
              0x2ea69e8fe5aedddf06154515de841c1e794448eb553c84908517c248ecf966841a06f69815668e09236c7545dc286c9f0d841c1e7942154515de848d61d3c03e5177f003ccfb3c12
          else
            if i.val / 16 < 37 then
              0x7a82324805d800465422aa3749c7a4839c825d9d00a4a228d3b0a222b4d349a28605ee2e5d47b010034522a2902e9a5e6565b0ada3083cff1040e3e5177f004948c2d1c75b1769fa
            else
              if i.val / 16 < 38 then
                0x612b4596e432233986434febeda42f2d718e6158fdec236db58c8036b698488286afae304f01598ec4f01598ec60e6b116c345cc628e2297d70a25d64ac4f66114696be7a8232480
              else
                0x29f8ff3c829bf06bca29f8ff3c829bf06bca7a4839c8243208f6e0
  signedField block 36 (i.val % 16)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 1000000 in
private theorem colStep18 : step v0 col17 0 = col18 := by
  have h : ∀ i : State, step v0 col17 0 i = col18 i := by decide +kernel
  exact funext h

set_option maxRecDepth 10000 in
set_option maxHeartbeats 1000000 in
private theorem orbit18 : orbit 18 = col18 := by
  rw [orbit, orbit17]
  exact colStep18

def col19 (i : State) : ℤ :=
  let block : ℕ := if i.val / 16 < 19 then
      if i.val / 16 < 9 then
        if i.val / 16 < 4 then
          if i.val / 16 < 2 then
            if i.val / 16 < 1 then
              0x54c3475f2953ddb2bbc43151609a10c5c1c6724d5dab9e914fcff62084d7ce5d3d94fcff620a4f1887dbd93c621f6f85593f8e301564fe38c24ee9b08be14f63c960a559827e8595ca56be36
            else
              0x4bfd71040935e2db3a053e031683936cbf0cf854008a98210d20717bc715d6c62295396467c826dbafb141c46b23c8c434a0d6f189ba0f304e5519b6ef013be5369a24ef94da6913ca093da2
          else
            if i.val / 16 < 3 then
              0x478c75e3812ff4da92e2145af24593602bb7024bf5f794b91e81080e451d0dc73192fab0f7ac548ab62370dee33ce3a4d93c1fe81365fc40f653e031683152e635cd837a9321e4947d116b6e
            else
              0x4aacff221930eb19d0456992bbed09bc26b2fa71126ae7889b9036ef871550e578958bbc03be4a686aa20167db76e7c4c28194eb159a951bb45a0aa9d9c929a96ec864d7421cc088565ed110
        else
          if i.val / 16 < 6 then
            if i.val / 16 < 5 then
              0x283e9774500000000002ce45f6ad9c46b23c8c980b63be19bef040d1e3aa0351a413065833d647cf1953908533b8d164db29636b8a1498e50e409828be98b35f496ba00000000016790c251e
            else
              0x4d97f103e0df10f538c54ad00638948f0dc76a47bb4d337930827f7da4da60926b88582e950e98417a1e09c575b188a3abb404a41bf7969d224aab0e11f9674191d28565dc75ef101f4763a6
          else
            if i.val / 16 < 7 then
              0x72cf6f86b0ad93aa6c24d78b6ce90fd0d584362ccf745041121c64b90147cb90b41421c47abe5c08b3068118295c18e461e232620fc308f45272952a2158ada4668166b5f81906883ad0b6fe
            else
              if i.val / 16 < 8 then
                0x4bfd36a4b8bf077cf145bca3e9bd91867d0838462dc040c0fc308f44e3f2c79e630524e54d7a5082e2e5a0b35f496ba4496b648e94863378be37d3da68d951f8a44e46b8e58e060836e97054
              else
                0x2856f57bc0a171269102fa5b82c90beea80b0c52010cb7e0f076ef9e64bf5f794b929f70753a285c437bb80000000002f91ec0ca8a0d2c591234d32b56f8f00ac2de652010cb7e129f70753a
      else
        if i.val / 16 < 14 then
          if i.val / 16 < 11 then
            if i.val / 16 < 10 then
              0x9830be08c9c554395e26838c86c9119ecf25c02834b16449adea3302053c00f1c21cb52f61aa3f272f013918f0f983c68679fbc78a1712691053c00f1c19198889dcc34ba113720000000000
            else
              0x462ca14641a1fe6b86e2ccf745040000000000285263944102dd8bcfa6fcccc49c8ea46dbe9271126ae78a5fea9ea300000000000b3700580e409c57c3e0a0fa5dd123aacc22a39bfbc5a274
          else
            if i.val / 16 < 12 then
              0x286072810800000000034c7bd41b000000000026f09acbe9364f07fa0283e9774496f95272f6283e97745175e6b30f4000000000000000000000000000014f003c70646846cb730fc9cbc04e
            else
              if i.val / 16 < 13 then
                0x6fbc103478ea80d4690980e73c8b9ed5e6038a981f2fde00b6c4a3a949dea3d4270a1498e50e3f0c23d14935f3974f64aadb81f8930827f7da3c30690ce94782ce1f82fc91e4c50be86249d6
              else
                0x9e396dc2611a761b5c053c00f1c29ca69e08546b4bb57081a1430e47a4d5dab9e909b9036ef85bca3e9bd8a1498e510000000000000000000000000000000000000005d94b7f3d0a1498e50e
        else
          if i.val / 16 < 16 then
            if i.val / 16 < 15 then
              0x51e0b387f8f12dd0f3c34aea321d0bed5551ce0000000000a16c920447b57980e226073c7a343abb404a41bf7969d223f272f0138a0fa5dd144db2fc33e0b3917dab62db128ea5260b6b7f88
            else
              0x47a0420390000000000565dc75ef000000000020ef71e130ad7e726c644c27d8e18b3700580e508902fb1051f2e42d03f435610e11901b598a5c23be3670bf077cf0c4c1960cf592ab6e07e2
          else
            if i.val / 16 < 17 then
              0x4496b648e992008a4ea5d508c7e8102e827cf623fe2fdfd8e6d0de38672952a215a780e4706a6b5f819068f4f6aa97c0000000000a15bd5ef02fa5b82c9277e3d70722b6919a05a317a42312
            else
              if i.val / 16 < 18 then
                0x20ff0efbe13ca093da25090fb08880000000005d5a728e81474371cc6490c2512b88fdbc33f4491ff132b00000000004ee9b08be000000000000000000015e5b4d2a65082e2e5a12525ea0aa
              else
                0x3f2c79e64231f72b06447cf19539278bc308722b64ea9b0958bbc03be00000000000000000006b8e58e060f4f6aa97c72cf6f86b278e6a086c2fb5554738000000000285b248110ad8f2e81c
    else
      if i.val / 16 < 29 then
        if i.val / 16 < 24 then
          if i.val / 16 < 21 then
            if i.val / 16 < 20 then
              0x4487192e415eaa7daa6508711eaf8a0fa5dd145d79acc3d09ba0f304e00000000008ff8bf7f6490c2512b947d116b6e491ff132b119402a0345be549cbd942134fd7014939535e913486aa32
            else
              0x3abde74a390e7b235504365a26aa10e02b66a652010cb7e0f076ef9e616dcc37a71c4dd709e4644e3b390175bf1acf2409acfbe88e6c02223023f6f0cfd0000000000000000000124d6b98a8
          else
            if i.val / 16 < 22 then
              0x2b63cba07000000000020ff0efbe13be5369a200000000000000000000000000000000000000729a782150000000000000000000000000000056992bbed0beea80b0c4a686aa2005b5dd5ea0
            else
              if i.val / 16 < 23 then
                0x4ef94da69083ad0b6fe44d21aa8c800000000071301d17805b5dd5ea04383bda548ea76386922fc1df3c5159a951bb416dcc37a7129a96ec863c02b0b799480432df84365a26aa10e02b66a6
              else
                0x47bb4d337a3158ca0742b5f9c9b194243ec2223d6542e5b9adea3302072d4bd86a8e6d55a22a23fe2fdfe901e9da3aa6448ed39089bb7cf2fa9e11d58268a1710deee2f91ec0ca8000000000
        else
          if i.val / 16 < 26 then
            if i.val / 16 < 25 then
              0x6fcccc49c8ea46dbe927b29dfb8e00000000005d757dbe88a1498e5105c08b30680a1498e50e26dbafb140fc9cbc04e283e977448b6fe9c2927b29dfb8d0eab308a8e6fef1689d09b9ad2ef8
            else
              0x4d80aedc09a19e7ef1e2fa1892758a181ca04224056eefe8e6e6163824099b0c3f191eb524ec26e595c140a0fa5dd125d5a728e800000000005c23be3670b6fe9c2922852639440fc308f44e
          else
            if i.val / 16 < 27 then
              0x16e0f27fc9c4fee8c8e000000000000000000020ef71e1313c621f6f8000000000102dd8bcfa4c28194eb14863378be37d3da68d951f8a44e4000000000135e2db3a400000000019123b4e42
            else
              if i.val / 16 < 28 then
                0x9b2fe207b80000000004d97f103d8e6d0de38654b98d7360dea4c87924bfd7104090e0ef695251e0b387f8f12dd0f3c4aab0e11f85b6e91ff82fc1df3c30eabda4a8e
              else
                0x4c3ac6741148f0dc76a5d94b7f3d0f5950b96e6b4bb5708230dbe131e26de56b1392fab0f7ac548ab62370dee33ce3a409c57c3e135d087302644e3b39011e31d78e06838c86c9135e2db3a0
      else
        if i.val / 16 < 34 then
          if i.val / 16 < 31 then
            if i.val / 16 < 30 then
              0x439ec8d540ea3c3fe9216e0f27fc92ab3fc8862fc91e4c500000000004f1887dbd8836e9705444c27d8e189015bbbfa508902fb10e6e6163824d97f103e000000000037c43d4e3152b4018e2
            else
              0x43481c5ef1a1430e47a54e5919f200000000004935ae62a08ff8bf7fa5d757dbe8942134fd705788552aa8000000000000000000175fd8f3a271387b22205b6e91ff83c30690ce94782ce1f8
          else
            if i.val / 16 < 32 then
              0x4619f420e0c9cc839f239b00888c0b3486d40c327a5ff7d1530d1d7ca43151609a000000000057aa9f6a98c99a4f5f62cda795ad80000000009af16d9d1153ddb2bbc43170719c8000000000
            else
              if i.val / 16 < 33 then
                0x325f54c7e15e5b4d2a6409828be980000000002cda795ad8c9cc839f2460a570638c9e97fdf45d9e9e03d95e70852ac00000000012525ea0aa00000000010d2835bc65519b6ef00000000000
              else
                0x3bfd65d2a1c4dd709e44662227730eaf79d28e3c1441fd48f05107f520000000000000000000687f9ae1b9c4c0745e0467b3c9700eff5974a83c1441fd48f05107f523a9d8e1a48b3486d40c
        else
          if i.val / 16 < 36 then
            if i.val / 16 < 35 then
              0x469d86d701c4e1ec888463c3e60f119402a03414939535e8fcb1e799034d32b56f89bb7cf2fa2ce1b86ae991eb524ec4db29636b93698249ae64802293a901f4763a639b55688a8b36569812
            else
              0x2ce1b86ae95e2154aaa147cb90b40fd0d58438462ca146411901b598a462dc040c0fcb1e798c14939535e8d2e844dc826e6b4bbe0fd0d58436147cb90b4118788c9883bfd65d2a0ea3c3fe92
          else
            if i.val / 16 < 37 then
              0x75dd241e2167db76e7c21597b4441d6d62f78a5a0aa9d9c88516bc9162160ba54389b795ac4e59d06474a0c97d531f82cd95a60495e70852ac3aaf692a38eff5974a846846cb731c4fee8c8e
            else
              if i.val / 16 < 38 then
                0x5d7f63ce89026b3efa240ba09f3d901e9da3aa5d9e9e03d8d31ef506c34aea321d09b96570504c07bd1131301ef444c5d508c7e80c99a4f5f6214cee34596790c251e5d6fc6b3c9d77490788
              else
                0x285c49a440a0d2c5912285c49a440a0d2c591275b58bde290266c30fc
  signedField block 38 (i.val % 16)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 1000000 in
private theorem colStep19 : step v0 col18 0 = col19 := by
  have h : ∀ i : State, step v0 col18 0 i = col19 i := by decide +kernel
  exact funext h

set_option maxRecDepth 10000 in
set_option maxHeartbeats 1000000 in
private theorem orbit19 : orbit 19 = col19 := by
  rw [orbit, orbit18]
  exact colStep19

def col20 (i : State) : ℤ :=
  let block : ℕ := if i.val / 16 < 19 then
      if i.val / 16 < 9 then
        if i.val / 16 < 4 then
          if i.val / 16 < 2 then
            if i.val / 16 < 1 then
              0x519e3f126651c1dcd2584095d26620409725e62a4a7fc96b8850c31bc0aa4a951d90da50c31bc0ae4c19b2845e4c19b28460525364da1c525364da1c4bf9b44c6050b0a320ac5256405f7053e109714e
            else
              0x4926dc9e3e4a92420b8450b59628b04aba0ed0dc50cbae50aa40b8ac23746d0e204fbe51b5aaba642568051b706ce09c7fc040b9ffa37e257097ab6e51d9487a5c4c045e5f0a4c045e5f0c4c245c970a
          else
            if i.val / 16 < 3 then
              0x44e40d0e6c4924a082462008b83b2a4a9ac8b5c2491fad7a4644f192a6704ecb288e7e491a1b08e8516087fb5035a1402fd64aa4baab844aa79630da50b59628b0518086334c3596961d2e4ee3583926
            else
              0x47d38e281a4950c0e6405347896cf825764eb61a6cdae57516256dbc26186d0869451652fefa6d0247a4b6d814569102b1e44943ff50e853278b34f8569e8849da47a60a581a4a923625c220163dd324
        else
          if i.val / 16 < 6 then
            if i.val / 16 < 5 then
              0x26bd67289c00000000002b30b2ce526ce09c7fc09256eb35da6b8e15f7ea386ccfe5104937dd24ee451190de70200dab432a4abcde706e26caecc0963e2a0f82a22b28203e5600000000005684411c86
            else
              0x4aa79630dc35a90ebd285177f3a3564f147b912245040b466a493cd02cf24ab44be06e201b30db22927bdc75d66d0e204fbe387f4885106ba5819fee47d23aa8125676bb8490531ef8a5003e1796e2a2
          else
            if i.val / 16 < 7 then
              0x6e7546cbac29c271dbb64a92420b883cde4bc6ca2b226933ac41fcf8e21413ba6c22f84d7e79bef2588c8f1ff04370e4f996437e6a91903cb024a1ca6e4d7a065629c54d610a6758387c7e1fae82b6aa
            else
              if i.val / 16 < 8 then
                0x4924a082462df57fb7945861e6d546437b8f0c40438914a4383cb024a1c63cceaeac2013ca093da24d7b9e399c2b28203e564207a2f4be4efc4be67635b3b8cfd25157f56b58677836b47c1fa3d8a400
              else
                0x26d36a88b826d1af8c982dd9d132882df08caf8c4ee6063c4439dcd4b5ea491fad7a4647b65f8faa26d70a10b600000000002dcc4b9a8e26b6a45c9a32d0d7af0a39ca5c15ea4ee6063c4447b65f8faa
      else
        if i.val / 16 < 14 then
          if i.val / 16 < 11 then
            if i.val / 16 < 10 then
              0x92706e60866d086945166455fd68f843d51555f026b6a45c9a676ab11c845098b7e9c46e78e653aa3cc29d41c64392fab4446475fba0f226d1af8c985098b7e9c243c3f035fc32bfb28f140000000000
            else
              0x438850a19864865cbe422b226933ac000000000026caecc0983e3f63a7f66b99840d3e3862e9d5126cdae57516924b7d208400000000002b2afbc3aa3e2ceb07f426bd67289a387562750e6bb0efb540
          else
            if i.val / 16 < 12 then
              0x26d9e5960a000000000032c90921b8000000000025764eb61a4aa4baab8426bd67289a58745f754626bd67289c59f40160c80000000000000000000000000000005098b7e9c243db5bddfc3cc29d41c6
            else
              if i.val / 16 < 13 then
                0x6b8e15f7ea386ccfe510925902b88276ac338d06926470cdd42bfab74c2c980305b36c26caecc0963cb024a1ca4a951d90da47d721ca52493cd02cf239e9964b3e4ecfee14442dfa72bf942dd6f5ad3a
              else
                0x98391c136843ec80fdf05098b7e9c66e51198e54674ab2e48464665e864e4a7fc96b88256dbc26185861e6d54626caecc09800000000000000000000000000000000000000005a067a00c826caecc096
        else
          if i.val / 16 < 16 then
            if i.val / 16 < 15 then
              0x4ecfee144a39fc0eeb4032b7e401c02de47b4532000000000026d6460e0c76ac338d049262e8c888387f4885106ba5819fee3cc29d41c626bd67289c4aba0ed0dc2b30b2ce522bfab74c2c926e56dddc
            else
              0x44f192a6700000000000531ef8a50000000000001fb15e3bf829bed253ba422589aa0a2b2afbc3aa4d7fcd3ef813ba6c22f83cde4bc6cc4395d63992589f07bfec2df57fb78c4937dd24ee47d721ca52
          else
            if i.val / 16 < 17 then
              0x4207a2f4be60af9be99a59d7ea6f743e41336bf222a338323237881cbdca6e4d7a0656981666ef5e6758387c7e3af4d73c24000000000026d36a88b82dd9d13288980f27df6629c54d610a871440cb22
            else
              if i.val / 16 < 18 then
                0x1fbc084ea44c245c970a4d8853e932000000000059dead3b744ecb288e7e46548a1d06229e452a3046620fb50400000000004bf9b44c6000000000000000000000544b37a96a4d7b9e399c467e6e6502
              else
                0x3cceaeac24872994f074451190de709834191f6629c271dbb652fefa6d0200000000000000000000677836b47c3af4d73c246e7546cbac983b582f602de47b4532000000000026d6460e0c29c1add910
    else
      if i.val / 16 < 29 then
        if i.val / 16 < 24 then
          if i.val / 16 < 21 then
            if i.val / 16 < 20 then
              0x41fcf8e2145458bd416a4d7e79bef226bd67289c59f40160c8257097ab6e000000000022a338323246548a1d064ee358392646620fb50443a0804c3c58745f75464d7cf1b9a413ca093da2423033bcb6
            else
              0x388118490e410af35d3040e3ea9a8840f6633a864ee6063c4439dcd4b5ea1600372b686cf420e118608d862ef059ed3e94c63e2bdf469e3785413874229e452a30000000000000000000004670e8cd00
          else
            if i.val / 16 < 22 then
              0x29c1add91000000000001fbc084ea44c045e5f0a00000000000000000000000000000000000000006e51198e540000000000000000000000000000005347896cf82df08caf8c47a4b6d81415fc97a36c
            else
              if i.val / 16 < 23 then
                0x4c045e5f0c1fae82b6aa423033bcb600000000006cef2dd91415fc97a36c40f87abd32386b0021122df57fb79453278b34f81600372b6847a60a581a39ca5c15ea4ee6063c4440e3ea9a8840f6633a86
              else
                0x45040b466a870e89c08429bed253ba4d8853e9323b0fe26c16676ab11c846e78e653aa3788e0c06e22a33832363e15c71ea66089e6a6f225747ef21a981e10e36a26d70a10b62dcc4b9a8e0000000000
        else
          if i.val / 16 < 26 then
            if i.val / 16 < 25 then
              0x6b99840d3e3862e9d512768cf957b4000000000059f125db7626caecc098588c8f1ff026caecc0962568051b703cc29d41c626bd67289a2c049d5c2a768cf957b0387562750e6bb0efb540256f8bea18
            else
              0x4a9ac8b5c26475fba0f22dd6f5ad3a26d9e5960a22a82b3a36378bbc45c63e2b1b43f860abfc619c256ec7e77026bd67289a59dead3b740000000000589f07bfec2c049d5c2a26caecc0983cb024a1c6
          else
            if i.val / 16 < 27 then
              0x160312b0be6cf9d7ebc2000000000000000000001fb15e3bf84c19b2846000000000003e3f63a7f64943ff50e84efc4be67635b3b8cfd25157f56b5800000000004a92420b8800000000006089e6a6f2
            else
              if i.val / 16 < 28 then
                0x954f2c61b600000000004aa79630da37881cbdca518086334c3596961d2e4926dc9e3e40f87abd324ecfee144a39fc0eeb4047d23aa81215ff7328c42df57fb78c387732390e
              else
                0x4950c0e6404f147b91225a067a00c83b0fe26c16674ab2e48486f9359b2e2569d4df6e491a1b08e8516087fb5035a1402fd63e2ceb07f44a923625c2608d862ef044e40d0e6c6455fd68f84a92420b84
      else
        if i.val / 16 < 34 then
          if i.val / 16 < 31 then
            if i.val / 16 < 30 then
              0x410af35d3038611a1112160312b0be47d38e281a2dfa72bf9400000000004c19b2845e1fa3d8a400422589aa0a22a82b3a364d7fcd3ef8378bbc45c64aa79630dc000000000035a90ebd285177f3a356
            else
              0x40b8ac237464665e864e51b5aaba6400000000004670e8cd0022a338323659f125db764d7cf1b9a4544151996e0000000000000000000059f7e8a7766cf4e4e3bc15ff7328c439e9964b3e4ecfee1444
          else
            if i.val / 16 < 32 then
              0x437b8f0c40308b0ca69a37854138742b2438f7a8308fffae9c519e3f12664095d2662000000000005458bd416a30827a169e2b29f002520000000000952484170c51c1dcd258409725e62a0000000000
            else
              if i.val / 16 < 33 then
                0x307d870ea0544b37a96a3e2a0f82a200000000002b29f00252308b0ca69a4370e4f996308fffae9c5a0d3cccca544ed731700000000000467e6e6502000000000040b9ffa37e51d9487a5c0000000000
              else
                0x39be4aab906cf420e11843c3f035fc388118490e39cde7c63a39cde7c63a0000000000000000000064865cbe426cef2dd91443d51555f039be4aab9039cde7c63a39cde7c63a386b0021122b2438f7a8
        else
          if i.val / 16 < 36 then
            if i.val / 16 < 35 then
              0x43ec80fdf06cf4e4e3bc4392fab44443a0804c3c13ca093da23cceaeac2432d0d7af0a25747ef21a2b2ee30a5660abfc619c4abcde706e4ab44be06e60af9be99a3e1796e2a23788e0c06e2b292bffae
            else
              0x2b2ee30a56544151996e13ba6c22f83cde4bc6cc438850a1984395d63992438914a4383cceaeac2013ca093da232bfb28f14256f8bea183cde4bc6ca13ba6c22f8437e6a919039be4aab9038611a1112
          else
            if i.val / 16 < 37 then
              0x71676c86d0569102b1e420163dd324714c6156d2569e8849da2008b83b2a201b30db222569d4df6e5676bb8490307d870ea02b292bffae544ed73170387732390e39be4aab9043db5bddfc6cf9d7ebc2
            else
              if i.val / 16 < 38 then
                0x59f7e8a7763e2bdf469e3e41336bf23e15c71ea65a0d3cccca32c90921b832b7e401c0256ec7e770492acfcaac492acfcaac59d7ea6f7430827a169e200dab432a5684411c8659ed3e94c671676c86d0
              else
                0x26d1af8c9826b6a45c9a26d1af8c9826b6a45c9a714c6156d23e2b1b43f8
  signedField block 40 (i.val % 16)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 1000000 in
private theorem colStep20 : step v0 col19 0 = col20 := by
  have h : ∀ i : State, step v0 col19 0 i = col20 i := by decide +kernel
  exact funext h

set_option maxRecDepth 10000 in
set_option maxHeartbeats 1000000 in
private theorem orbit20 : orbit 20 = col20 := by
  rw [orbit, orbit19]
  exact colStep20

def col21 (i : State) : ℤ :=
  let block : ℕ := if i.val / 16 < 19 then
      if i.val / 16 < 9 then
        if i.val / 16 < 4 then
          if i.val / 16 < 2 then
            if i.val / 16 < 1 then
              0x4e93b3bff893ab01d27d43e2c4862660f8b4c111a247b9c2f0a3136cd9555b847c85449f7936cd9555ba49391f1241924e47c49084f34980be813cd2602fa24923450c421369b1e7dba4f368baf3d942e1a13dca
            else
              0x4669c13f5691f19829a884daa29056f91f863ed7e04db9403f6e0f910582eec68ebb1baa493a8ecb6fe024016c36641a3326d92943e44fdedbd8901d1c818e4ebc0665f6124aa36e3b2492a8db8ed125019efbb2
          else
            if i.val / 16 < 3 then
              0x42524faa9611998e7fc1e1ed67e81f791f3cac4e824662d899079096e2fea5c4bddd6957d919842b40044e5356c9590ce756aaa5247d2fe5ca211f53c7ffde4daa29056f139a4c33d60339611fdea92fb96e489e
            else
              0x45189dd41391a1978455c501a9970970902cb99c3a68c8b41dfa890154df43868e7ca73fa93fa429ea6644f89f9c1214d32f3b68c467da7a20114012fdaa5c5355f93da0913e61df84e47c95029a087b7eeb47d8
        else
          if i.val / 16 < 6 then
            if i.val / 16 < 5 then
              0x2549d7e71900000000000298e5af7339a3326d92948cd7c9cbb399e188d5d16364e13cc64119cd7656c6427166009707b677f9fde47e672dc4b8954c50dc5e3bd333ffdf8a6220034d2000000000014d1019f92e
            else
              0x47d4f1fff80ce8abecfa44e6355e55a9303fadb09a426829b095919dafbeeca47e097f24b87b8c70dfd68cf10537b29a3aec6ea92365ab1826419e5889cd1a4517b5f21194ceb28b9384ffee480990ef1a59277e
          else
            if i.val / 16 < 7 then
              0x6a476b3aeb0a0bf1fb24a47c660a6a30ea456869fe298498c68a0fe20078ab812fe6d131812a4ce73cc655339465b0103b5aedbde40f6a806f60e9a6c791026a2c3c2b958a0c6ee3f9e6376922c80879f602b5b6
            else
              if i.val / 16 < 8 then
                0x466639ff078b0e9d7c414551671b305903d2d18e8840fdf0b3a00e9a6c790fe3a86b007d504c245c970a4a91462bdc0a6220034d23f8f4a8f5892ffd99bdee33a9f8609393935ef7d6c638c6c3280079d8e0030c
              else
                0x255e0b9db00955ec97c602c1f6b70c30b0dc522c0c4bea5e14bc0dec34c700e4662d899079141e9bd19a25608521af800000000002c162f20c489514e6fc6230e38002ad8de90d5980e4bea5e14bc1141e9bd19a
      else
        if i.val / 16 < 14 then
          if i.val / 16 < 11 then
            if i.val / 16 < 10 then
              0x8ce936aa5e9a39f29cfea6095854d5b105203f6ba0254539bf1898e0cbf8a084d8fc72d981a92792fbaa3a764f9a3f90412cdfe8c60ab5f53598955ec97c604d8fc72d97904f1681bac30d7ca2eb000000000000
            else
              0x40fd6ad2f8182da3d1ab6298498c68a0000000000025531437180ef871564d2678df1e49a8d91d44019268c8b41dfaa333fecf97800000000000a629cec2263bd527a334095275f9c623653eeb66399e77c4026c
          else
            if i.val / 16 < 12 then
              0x256278c5048000000000030de2af95900000000000240b2e670e91f4bf972882549d7e7189548c3da4162549d7e71915a41e32d3c00000000000000000000000000000001363f1cb65e414c5922eb0e9d93e68fe
            else
              if i.val / 16 < 13 then
                0x67862357458d9384f31908cd9378e5d9c8bf6496628ce1061bb20a9509166849251342b2f0954c50dc5e3a69b1e44091f215127de451e06db10919dafbeeca37b9898b5892f6d1b6af02c3dd757050b075df35be
              else
                0x9276256b2e105603bdba04d8fc72d989a8bad6be54636d55dc8218282d502c247b9c2f0a3090154df438551671b3058954c50dc60000000000000000000000000000000000000000000569d16814f0954c50dc5e
        else
          if i.val / 16 < 16 then
            if i.val / 16 < 15 then
              0x4bdb46dabd8df189d056430d275255b0b09ad075b600000000000957ffd0414722fd925982337fe9697c365ab1826419e5889cd1a3a764f9a3f895275f9c6447e18fb5f80a6396bdcce2a542459a12339f239ed0
            else
              0x425b8bfa97000000000004ffee48099000000000001e7f7450c10a0b539a24e3fa3b6d2ab8a629cec2264a9421b13304bf9b44c603a915a1a801041a9c8bda5540321baf0b0e9d7c40c46735d95b1914781b6c42
          else
            if i.val / 16 < 17 then
              0x3f8f4a8f58974193365ca567d4949fa0ef8c086cce2155513c938d5c399382e6a2c3c2b95a4981c4fdf26376922c808e30123440c0000000000095782e76c02c1f6b70c32496df8ddfa2831bb8fe7a07f53ca7b2
            else
              if i.val / 16 < 18 then
                0x1e86bcfd6c125019efbb24a9cec1e30800000000005681e771fa12f775a55f643b469f58788547bf5a4c43bda64587000000000004923450c420000000000000000000001447c90c24e4a91462bdc10f441b1e1a
              else
                0x3a86b007d62082f820d044271660097249d2e68dfa282fc7ec9293fa429ea66000000000000000000000638c6c32800e30123440c6a476b3aeb249e6b2adf42c26b41d6d80000000000255fff41050a0bd082fa4
    else
      if i.val / 16 < 29 then
        if i.val / 16 < 24 then
          if i.val / 16 < 21 then
            if i.val / 16 < 20 then
              0x3f8801e2ae144a182024e4a9339cf31895275f9c64569078cb4f0901d1c818e00000000000855544f24e43b469f58792fb96e489e43bda6458710437bf3e8455230f690592a48b8377813091725c28feabfdfd5a
            else
              0x365bee44638fa49f9ec103e77d54c5a0fa11cc09664bea5e14bc0dec34c700e152c05d0251a367bfefec5cef0510c815a2f6a8d3a3bd470c1de8d5bbcaaad82151efd69300000000000000000000010f1f29de18
          else
            if i.val / 16 < 22 then
              0x282f420be9000000000001e86bcfd6c124aa36e3b20000000000000000000000000000000000000000006a2eb5af9500000000000000000000000000000000501a9970970b0dc522c0c44f89f9c12054a6313098
            else
              if i.val / 16 < 23 then
                0x492a8db8ed079f602b5b63faaff7f568000000000068d68e95fa054a63130983e85e0c5048d9335c29922c3a75f10514012fdaa5c152c05d025113e61df84e37a435660392fa97852f03e77d54c5a0fa11cc0966
              else
                0x426829b095a07e59f8d14282d4e689392a73b078c238d2c170ff98e0cbf8a086a49e4beea8d5c5b0bad22155513c948ef15661f825cec8b8cc889027c6943a9263accb2e895821486be2c162f20c480000000000
        else
          if i.val / 16 < 26 then
            if i.val / 16 < 25 then
              0x678df1e49a8d91d440192721a85004400000000000568e8527fa8954c50dc6055339465b00954c50dc5e24016c36640e9d93e68fe2549d7e7188a96b9c9682721a8500430d94fbad98e679df1009b0901a40fc38
            else
              0x47cf2b13a0982ad7d4d662c1d77cd6f89589e314122158b2a2948d5cd7f482a3bd3eae1351740f4d55cc24060a5e64095275f9c625681e771fa000000000005540321baf0a96b9c968225531437180e9a6c790fe
          else
            if i.val / 16 < 27 then
              0x152df9737a9a3775d0a960000000000000000000001e7f7450c1124e47c490800000000000ef871564d2467da7a20112ffd99bdee33a9f8609393935ef7d6c000000000011f19829a8c0000000000173b22e3322
            else
              if i.val / 16 < 28 then
                0x8fa9e3ffef8000000000047d4f1fff78d5c399382e4e6930cf580ce5847f7aa4669c13f568fa178314124bdb46dabd8df189d05644517b5f211854adffbdf02c3a75f1030d954ade18e
              else
                0x46865e11571303fadb09a569d16814f0e34b05c3fe636d55dc82207ab5a27be2402a8f863919842b40044e5356c9590ce756aaa523bd527a33411f2540a6825cef0510c8109493eaa586095854d5b11f19829a88
      else
        if i.val / 16 < 34 then
          if i.val / 16 < 31 then
            if i.val / 16 < 30 then
              0x3e927e7b040d91850f992152df9737a9146277504e2c3dd757050000000000049391f1241879d8e0030c3fa3b6d2ab88562ca8a524a9421b1330d5cd7f482a47d4f1fff80000000000033a2afb3e91398d57956a
            else
              0x3e44160bbb18282d502c24ea3b2dbf80000000000043c7ca77860855544f252568e8527fa92a48b83778511861649480000000000000000000015a4c8d3fea68da75dca4054adffbdf037b9898b5892f6d1b6af0
          else
            if i.val / 16 < 32 then
              0x40f4b463a20bad79d1682356ef2aab60a6175622242eb948aba113a4eceffe23e2c4862660000000000051286080938bac0316e862989bccf33800000000008f8cc14d4513ab01d27d43e2d30446880000000000
            else
              if i.val / 16 < 33 then
                0x2eacaaf5a21447c90c24e3bd333ffdf800000000002989bccf338bad79d168240ed6bb6f78bae522ae8456a1b4a94f9448676d254000000000010f441b1e1a00000000000f913f7b6f64ebc0665f600000000000
              else
                0x3793d4f86e1a367bfefec413c5a06eb0d96fb9118e379e7f0b188de79fc2c6200000000000000000000060b68f46ad9a35a3a57e841480fdae80de4f53e1b8379e7f0b188de79fc2c62364cd70a648a617562224
        else
          if i.val / 16 < 36 then
            if i.val / 16 < 35 then
              0x41580ef6e81a369d772904104b37fa310437bf3e8413091725c28ea1ac01f5830e38002ad89027c6943a298d1e35349740f4d55cc47e672dc4b91f825fc92e5d064cd9728ef1a59277e35716c2eb48a624dbba2a
            else
              0x298d1e35349446185925212fe6d13180ea45686a0040fd6ad2f81041a9c8bda40fdf0b3a00ea1ac01f5413091725c28c35f28bac02406903f0e0ea456869fe12fe6d1318103daa01bd83793d4f86e0d91850f992
          else
            if i.val / 16 < 37 then
              0x6d1e730c1614d32f3b68c1edfbad1f61b42fe9b05a5355f93da087b59fa07de1ee31c37f58900aa3e18e533aca2e4e0bab2abd688298936ee8a9448676d25436552b78638de4f53e1b8414c5922eb1a3775d0a96
            else
              if i.val / 16 < 38 then
                0x5693234ffa8ef51c3077a3be3021b338ef15661f8256a1b4a94f8c378abe56430d275255b0901829799046697c4103119a5f1040c567d4949fa0bac0316e861ed9dfe7f794d1019f92e568bdaa34e9b479cc3058
              else
                0x2557b25f1809514e6fc622557b25f1809514e6fc626d0bfa6c168ef4fab84d4
  signedField block 42 (i.val % 16)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 1000000 in
private theorem colStep21 : step v0 col20 0 = col21 := by
  have h : ∀ i : State, step v0 col20 0 i = col21 i := by decide +kernel
  exact funext h

set_option maxRecDepth 10000 in
set_option maxHeartbeats 1000000 in
private theorem orbit21 : orbit 21 = col21 := by
  rw [orbit, orbit20]
  exact colStep21

def col22 (i : State) : ℤ :=
  let block : ℕ := if i.val / 16 < 19 then
      if i.val / 16 < 9 then
        if i.val / 16 < 4 then
          if i.val / 16 < 2 then
            if i.val / 16 < 1 then
              0x4ba3dc7513e4bb479f21303bd865294d03bd9038a4da450be4b65b04ac2d6685da4515d7e7b024ac2d6685de467539b62ee467539b62f04c35864cbfc4c35864cbfc46664cec2f04aba38795dc4c36db8f1504dae402a982
            else
              0x43c5c271d56451482a55ac4abc878d5e0452713c5b044ac6d62f5da3be8a735a2464f362ba0064baec97813c22a7b24a0b064de27150083be94596a2e22abb2110ae4bbf66f5134466b4684d9a466b4684d9c467a334ed9a
          else
            if i.val / 16 < 3 then
              0x3fd752ab1a443c16c2f8b61daefb80632451d5eaad4243bf1d1b8b63fdda1861a849097cf5d2e43bfcf078004b62869401831ac89fb8ae451d20945ac451e75d6b024abc878d5e04b71735e01431a79062e064914c5697d6
            else
              0x427a1202e2243d94d63d584d0f7c6aee022ae5c95b5a64db7c9055e22aa5cceb5864f0b83555e4ceda30feea426437fce1c5028856387443d359f98004d008fa0ee0502ed43e86a4264d65de2245195ee3d421db54a5b62c
        else
          if i.val / 16 < 6 then
            if i.val / 16 < 5 then
              0x23e3ad3c26c0000000000027fc65bbb2a64de2715008878c83aab6263a381653a23443669ca1043ca658f35e3fec8e501a81db14a94632452d45467ee23e9fc172663992c504f3a27f865f4b2e00000000000502291f9316
            else
              0x451e75d6b0431b02e51e004b6d739701e492bb1c17d23fe63f751a243ccb4a33624529457f7ee1db7996f62a879dbf88b5e64f362ba006344c048ba1063ae6e683a6427973a1e1a501c431e3204cfc8fd9ee8398a2715f3a
          else
            if i.val / 16 < 7 then
              0x6643733a7ac26ac5045d7e451482a55b0385b46c2ad227f5bb700843d2875a9c7c1248d14310847c42eecd3a51fbf0ef4103e8011e2c663e8660bdc6038385ccf1fa6630e21a25626ada5882d25fb9853afa61d57da68922
            else
              if i.val / 16 < 8 then
                0x43c16c2f8b62a901aef49451e80a8c9663e850b7b7103e8b5a5670838385ccf1f63853fe16028125019efbb247c2d9aa7e427f865f4b2e3d2d6f427264920694dd2631b527ea8aa4b5e86cd0205fc87204fa41d52e0cfe78
              else
                0x23f6727d90823ed2384a682a75ceeabb02a8dcbdb48c490c71c7efc359930aa75243bf1d1b8b6427156b9b0a23f82330906000000000002a6f800fbb623e085cea6a2f09d6dabc2359092bb752490c71c7efc427156b9b0a
      else
        if i.val / 16 < 14 then
          if i.val / 16 < 11 then
            if i.val / 16 < 10 then
              0x87986a7f60e64f0b83555e5cf713b21803ed35a832d023e085cea6a5fc22329fac4aa41805bdc664523ed7aa3840fabe1f63e8ff87e7145d06007c17a23ed2384a684aa41805bda3ecb5af52dc2f01d74cbcc00000000000
            else
              0x3e8afee5c685d0da4996ca27f5bb700840000000000023e9fc17268399cb83648e63a8d66e8f6343ec874a1264db7c9055e87872ea160c0000000000027f9bb3708239941a4748c23e3ad3c26a34476663a0e63b3c3718f8
          else
            if i.val / 16 < 12 then
              0x23f97872e5a000000000002f0632846700000000000022ae5c95b5a451d20945ac23e3ad3c26a51f0a87b96623e3ad3c26c534dbb361500000000000000000000000000000000004aa41805bda3ed647f82dc3840fabe1f6
            else
              if i.val / 16 < 13 then
                0x63a381653a23443669ca10878d7d7c60a6de01ed2e9e8792d285b5c28bd0ad439c8cd3e28508c23e9fc1726638385ccf1fa4515d7e7b0242809ef45b243ccb4a3362359f2414ca649022325efc2a926a034942a7479a8662
              else
                0x8ced1df10883ede47862d04aa41805bde663292cd2545fb3365ffac5cfeb7cf6d6450be4b65b022aa5cceb5851e80a8c96623e9fc17268000000000000000000000000000000000000000000005356592515023e9fc17266
        else
          if i.val / 16 < 16 then
            if i.val / 16 < 15 then
              0x49022325f0235a7c203ca82efe32f66782a7ac88365a0000000000023f7c7bfe5c6de01ed2e9c87921ba4610344c048ba1063ae6e683a63840fabe1f623e3ad3c26c452713c5b0427fc65bbb2a28bd0ad439c879770adb64
            else
              0x3fdda1861a8000000000004cfc8fd9ee8000000000001d592faae7026aa9f92d823d3b623ac7227f9bb3708247c4cd4dd401248d143108385b46c2ad43e914dc0c6252048ede40c2a901aef48c43ca658f35e42809ef45b2
          else
            if i.val / 16 < 17 then
              0x3d2d6f427265981f4d977a5340a0973fc399d908fc8a2013fd1674a336dcea6db26630e21a2568ce038555265fb9853afa6369fca43b340000000000023f6727d9082a75ceeabb08cdcd6ef52e26ada5882d27d17ae7e8c2
            else
              if i.val / 16 < 18 then
                0x1d5e294391c467a334ed9a47cda9534d2000000000005343c804bfc49097cf5d2e412bbe633f62011ae0274841320d3e3f40000000000046664cec2f000000000000000000000004e117bfa25247c2d9aa7e4413f49553f2
              else
                0x3853fe1602c7d21a1afe143fec8e501a88cee12cd52e26ac5045d7e4ceda30feea00000000000000000000005fc87204fa4369fca43b346643733a7ac8cf174335282a7ac88365a0000000000023f7c7bfe5c26abf4d52d8
    else
      if i.val / 16 < 29 then
        if i.val / 16 < 24 then
          if i.val / 16 < 21 then
            if i.val / 16 < 20 then
              0x3d2875a9c7c4e17cad525247c42eecd3a23e3ad3c26c534dbb3615022abb2110ae000000000002013fd1674a412bbe633f64914c5697d641320d3e3f43e96475970c51f0a87b96647c3780b7ec125019efbb23d405bd371e
            else
              0x344cdce520e3c3394d75f03c215f27b483c29fd16b46490c71c7efc359930aa752145fdaac72064e741ecd6059720e3dcd0534a93c894e39939d5e736336c796485c2011ae0274800000000000000000000004138fa7a3f0
          else
            if i.val / 16 < 22 then
              0x26abf4d52d8000000000001d5e294391c466b4684d9a00000000000000000000000000000000000000000000663292cd2540000000000000000000000000000000004d0f7c6aee02a8dcbdb48c426437fce1c145e29f9724
            else
              if i.val / 16 < 23 then
                0x466b4684d9c1d57da689223d405bd371e0000000000064e4f2d8d5c145e29f97243c2af6e85f234428e432122a901aef4944d008fa0ee0145fdaac7204264d65de22359092bb752490c71c7efc3c215f27b483c29fd16b46
              else
                0x3fe63f751a27d1503f9e2426aa9f92d8247cda9534d236ac67f9b265fc22329fac664523ed7aa336e2a178562013fd1674e39894ebc73e59705d8acd222ad843c35a8ce0803b08a23f823309062a6f800fbb600000000000
        else
          if i.val / 16 < 26 then
            if i.val / 16 < 25 then
              0x63a8d66e8f6343ec874a126dd18d7994c00000000000534c65f3bfe23e9fc1726851fbf0ef41023e9fc1726622a7b24a0b03840fabe1f623e3ad3c26a28c1a8fc39a6dd18d7994834476663a0e63b3c3718f822ab3528358
            else
              0x451d5eaad425d06007c17a2a7479a866223f97872e5a20164c2a74e336f7f59dae399341edc905980442677c22aad9b78b023e3ad3c26a5343c804bfc0000000000052048ede40c28c1a8fc39a23e9fc1726838385ccf1f6
          else
            if i.val / 16 < 27 then
              0x14612feec7664e9ec7180a00000000000000000000001d592faae70467539b62f000000000000399cb83648e43d359f98004920694dd2631b527ea8aa4b5e86cd02000000000000451482a55b00000000000059705d8acd2
            else
              if i.val / 16 < 28 then
                0x8a3cebad60600000000000451e75d6b02336dcea6db24b71735e01431a79062e0643c5c271d563c2af6e85f249022325f0235a7c203ca8427973a1e1a145f7f3bc7c2a901aef48c34483ebd20e
              else
                0x43d94d63d58492bb1c17d25356592515036ac67f9b265fb3365ffac7d0b10c88ce22a88aa38ae43bfcf078004b62869401831ac89fb8ae39941a4748c45195ee3d4259720e3dcd03fd752ab1a45cf713b2180451482a55ac
      else
        if i.val / 16 < 34 then
          if i.val / 16 < 31 then
            if i.val / 16 < 30 then
              0x3c3394d75f0343df01b21214612feec76427a1202e222a926a0349400000000000467539b62ee1d52e0cfe783d3b623ac7220164c2a74e47c4cd4dd40336f7f59dae451e75d6b040000000000031b02e51e004b6d739701e
            else
              0x3be8a735a245cfeb7cf6d64baec97813c000000000004138fa7a3f02013fd1674e534c65f3bfe47c3780b7ec4e0cddd22560000000000000000000000534f8d613fe64e79d5d804145f7f3bc7c359f2414ca649022325efc
          else
            if i.val / 16 < 32 then
              0x3e850b7b7102cf2cd715aa336c796485c27f693c98802cf51c855ac4ba3dc7513e3bd865294d0000000000004e17cad52522ceecdaa5ae27f93e4e32a000000000008a29054ab5c4bb479f21303bd9038a4da00000000000
            else
              if i.val / 16 < 33 then
                0x2cec7e965b04e117bfa2523992c504f3a0000000000027f93e4e32a2cf2cd715aa3e8011e2c662cf51c855ac535980929524e132cad25800000000000413f49553f2000000000003be94596a2e4bbf66f513400000000000
              else
                0x357d8f6392064e741ecd603ecb5af52dc344cdce520e3584d8103ca3584d8103ca00000000000000000000005d0da4996ca64e4f2d8d5c3ed35a832d0357d8f639203584d8103ca3584d8103ca34428e4321227f693c9880
        else
          if i.val / 16 < 36 then
            if i.val / 16 < 35 then
              0x3ede47862d064e79d5d8043e8ff87e7143e96475970c125019efbb23853fe1602c2f09d6dabc222ad843c35a27fb8d6232e5980442677c452d45467ee4529457f7ee5981f4d977a398a2715f3a336e2a1785627f8e2dd886
            else
              0x27fb8d6232e4e0cddd22561248d143108385b46c2ad43e8afee5c683e914dc0c623e8b5a567083853fe16028125019efbb22f01d74cbcc22ab3528358385b46c2ad21248d1431083e8660bdc60357d8f63920343df01b212
          else
            if i.val / 16 < 37 then
              0x68fffa6c620502885638741db54a5b62c68f35cb6622502ed43e86a1daefb806321db7996f62a22a88aa38ae501c431e3202cec7e965b027f8e2dd8864e132cad25834483ebd20e357d8f639203ed647f82dc64e9ec7180a
            else
              if i.val / 16 < 38 then
                0x534f8d613fe39939d5e736399d908fc8a39894ebc73e535980929522f0632846702efe32f667822aad9b78b043c2b85e86c43c2b85e86c5340a0973fc2ceecdaa5ae1db14a94632502291f9316534a93c894e68fffa6c620
              else
                0x23ed2384a6823e085cea6a23ed2384a6823e085cea6a68f35cb6622399341edc90
  signedField block 44 (i.val % 16)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 1000000 in
private theorem colStep22 : step v0 col21 0 = col22 := by
  have h : ∀ i : State, step v0 col21 0 i = col22 i := by decide +kernel
  exact funext h

set_option maxRecDepth 10000 in
set_option maxHeartbeats 1000000 in
private theorem orbit22 : orbit 22 = col22 := by
  rw [orbit, orbit21]
  exact colStep22

set_option maxRecDepth 10000 in
set_option maxHeartbeats 1000000 in
private theorem result0 : seriesTerm 0 = expected 0 := by
  rw [seriesTerm, show (0 : ℕ) / 2 = 0 by decide, orbit]
  decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 1000000 in
private theorem result1 : seriesTerm 1 = expected 1 := by
  rw [seriesTerm, show (1 : ℕ) / 2 = 0 by decide, orbit]
  decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 1000000 in
private theorem result2 : seriesTerm 2 = expected 2 := by
  rw [seriesTerm, show (2 : ℕ) / 2 = 1 by decide, orbit1]
  decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 1000000 in
private theorem result3 : seriesTerm 3 = expected 3 := by
  rw [seriesTerm, show (3 : ℕ) / 2 = 1 by decide, orbit1]
  decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 1000000 in
private theorem result4 : seriesTerm 4 = expected 4 := by
  rw [seriesTerm, show (4 : ℕ) / 2 = 2 by decide, orbit2]
  decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 1000000 in
private theorem result5 : seriesTerm 5 = expected 5 := by
  rw [seriesTerm, show (5 : ℕ) / 2 = 2 by decide, orbit2]
  decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 1000000 in
private theorem result6 : seriesTerm 6 = expected 6 := by
  rw [seriesTerm, show (6 : ℕ) / 2 = 3 by decide, orbit3]
  decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 1000000 in
private theorem result7 : seriesTerm 7 = expected 7 := by
  rw [seriesTerm, show (7 : ℕ) / 2 = 3 by decide, orbit3]
  decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 1000000 in
private theorem result8 : seriesTerm 8 = expected 8 := by
  rw [seriesTerm, show (8 : ℕ) / 2 = 4 by decide, orbit4]
  decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 1000000 in
private theorem result9 : seriesTerm 9 = expected 9 := by
  rw [seriesTerm, show (9 : ℕ) / 2 = 4 by decide, orbit4]
  decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 1000000 in
private theorem result10 : seriesTerm 10 = expected 10 := by
  rw [seriesTerm, show (10 : ℕ) / 2 = 5 by decide, orbit5]
  decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 1000000 in
private theorem result11 : seriesTerm 11 = expected 11 := by
  rw [seriesTerm, show (11 : ℕ) / 2 = 5 by decide, orbit5]
  decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 1000000 in
private theorem result12 : seriesTerm 12 = expected 12 := by
  rw [seriesTerm, show (12 : ℕ) / 2 = 6 by decide, orbit6]
  decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 1000000 in
private theorem result13 : seriesTerm 13 = expected 13 := by
  rw [seriesTerm, show (13 : ℕ) / 2 = 6 by decide, orbit6]
  decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 1000000 in
private theorem result14 : seriesTerm 14 = expected 14 := by
  rw [seriesTerm, show (14 : ℕ) / 2 = 7 by decide, orbit7]
  decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 1000000 in
private theorem result15 : seriesTerm 15 = expected 15 := by
  rw [seriesTerm, show (15 : ℕ) / 2 = 7 by decide, orbit7]
  decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 1000000 in
private theorem result16 : seriesTerm 16 = expected 16 := by
  rw [seriesTerm, show (16 : ℕ) / 2 = 8 by decide, orbit8]
  decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 1000000 in
private theorem result17 : seriesTerm 17 = expected 17 := by
  rw [seriesTerm, show (17 : ℕ) / 2 = 8 by decide, orbit8]
  decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 1000000 in
private theorem result18 : seriesTerm 18 = expected 18 := by
  rw [seriesTerm, show (18 : ℕ) / 2 = 9 by decide, orbit9]
  decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 1000000 in
private theorem result19 : seriesTerm 19 = expected 19 := by
  rw [seriesTerm, show (19 : ℕ) / 2 = 9 by decide, orbit9]
  decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 1000000 in
private theorem result20 : seriesTerm 20 = expected 20 := by
  rw [seriesTerm, show (20 : ℕ) / 2 = 10 by decide, orbit10]
  decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 1000000 in
private theorem result21 : seriesTerm 21 = expected 21 := by
  rw [seriesTerm, show (21 : ℕ) / 2 = 10 by decide, orbit10]
  decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 1000000 in
private theorem result22 : seriesTerm 22 = expected 22 := by
  rw [seriesTerm, show (22 : ℕ) / 2 = 11 by decide, orbit11]
  decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 1000000 in
private theorem result23 : seriesTerm 23 = expected 23 := by
  rw [seriesTerm, show (23 : ℕ) / 2 = 11 by decide, orbit11]
  decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 1000000 in
private theorem result24 : seriesTerm 24 = expected 24 := by
  rw [seriesTerm, show (24 : ℕ) / 2 = 12 by decide, orbit12]
  decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 1000000 in
private theorem result25 : seriesTerm 25 = expected 25 := by
  rw [seriesTerm, show (25 : ℕ) / 2 = 12 by decide, orbit12]
  decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 1000000 in
private theorem result26 : seriesTerm 26 = expected 26 := by
  rw [seriesTerm, show (26 : ℕ) / 2 = 13 by decide, orbit13]
  decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 1000000 in
private theorem result27 : seriesTerm 27 = expected 27 := by
  rw [seriesTerm, show (27 : ℕ) / 2 = 13 by decide, orbit13]
  decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 1000000 in
private theorem result28 : seriesTerm 28 = expected 28 := by
  rw [seriesTerm, show (28 : ℕ) / 2 = 14 by decide, orbit14]
  decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 1000000 in
private theorem result29 : seriesTerm 29 = expected 29 := by
  rw [seriesTerm, show (29 : ℕ) / 2 = 14 by decide, orbit14]
  decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 1000000 in
private theorem result30 : seriesTerm 30 = expected 30 := by
  rw [seriesTerm, show (30 : ℕ) / 2 = 15 by decide, orbit15]
  decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 1000000 in
private theorem result31 : seriesTerm 31 = expected 31 := by
  rw [seriesTerm, show (31 : ℕ) / 2 = 15 by decide, orbit15]
  decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 1000000 in
private theorem result32 : seriesTerm 32 = expected 32 := by
  rw [seriesTerm, show (32 : ℕ) / 2 = 16 by decide, orbit16]
  decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 1000000 in
private theorem result33 : seriesTerm 33 = expected 33 := by
  rw [seriesTerm, show (33 : ℕ) / 2 = 16 by decide, orbit16]
  decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 1000000 in
private theorem result34 : seriesTerm 34 = expected 34 := by
  rw [seriesTerm, show (34 : ℕ) / 2 = 17 by decide, orbit17]
  decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 1000000 in
private theorem result35 : seriesTerm 35 = expected 35 := by
  rw [seriesTerm, show (35 : ℕ) / 2 = 17 by decide, orbit17]
  decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 1000000 in
private theorem result36 : seriesTerm 36 = expected 36 := by
  rw [seriesTerm, show (36 : ℕ) / 2 = 18 by decide, orbit18]
  decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 1000000 in
private theorem result37 : seriesTerm 37 = expected 37 := by
  rw [seriesTerm, show (37 : ℕ) / 2 = 18 by decide, orbit18]
  decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 1000000 in
private theorem result38 : seriesTerm 38 = expected 38 := by
  rw [seriesTerm, show (38 : ℕ) / 2 = 19 by decide, orbit19]
  decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 1000000 in
private theorem result39 : seriesTerm 39 = expected 39 := by
  rw [seriesTerm, show (39 : ℕ) / 2 = 19 by decide, orbit19]
  decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 1000000 in
private theorem result40 : seriesTerm 40 = expected 40 := by
  rw [seriesTerm, show (40 : ℕ) / 2 = 20 by decide, orbit20]
  decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 1000000 in
private theorem result41 : seriesTerm 41 = expected 41 := by
  rw [seriesTerm, show (41 : ℕ) / 2 = 20 by decide, orbit20]
  decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 1000000 in
private theorem result42 : seriesTerm 42 = expected 42 := by
  rw [seriesTerm, show (42 : ℕ) / 2 = 21 by decide, orbit21]
  decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 1000000 in
private theorem result43 : seriesTerm 43 = expected 43 := by
  rw [seriesTerm, show (43 : ℕ) / 2 = 21 by decide, orbit21]
  decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 1000000 in
private theorem result44 : seriesTerm 44 = expected 44 := by
  rw [seriesTerm, show (44 : ℕ) / 2 = 22 by decide, orbit22]
  decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 1000000 in
theorem initial_terms_exact (n : Fin 45) : seriesTerm n.val = expected n.val := by
  fin_cases n
  · exact result0
  · exact result1
  · exact result2
  · exact result3
  · exact result4
  · exact result5
  · exact result6
  · exact result7
  · exact result8
  · exact result9
  · exact result10
  · exact result11
  · exact result12
  · exact result13
  · exact result14
  · exact result15
  · exact result16
  · exact result17
  · exact result18
  · exact result19
  · exact result20
  · exact result21
  · exact result22
  · exact result23
  · exact result24
  · exact result25
  · exact result26
  · exact result27
  · exact result28
  · exact result29
  · exact result30
  · exact result31
  · exact result32
  · exact result33
  · exact result34
  · exact result35
  · exact result36
  · exact result37
  · exact result38
  · exact result39
  · exact result40
  · exact result41
  · exact result42
  · exact result43
  · exact result44

def residual (a : ℕ → ℤ) (n : ℕ) : ℤ :=
  a n
    - (2) * a (n - 1)
    - (2) * a (n - 2)
    - (-6) * a (n - 3)
    - (7) * a (n - 4)
    - (-4) * a (n - 5)
    - (-12) * a (n - 6)
    - (20) * a (n - 7)
    - (-12) * a (n - 8)
    - (12) * a (n - 10)
    - (-16) * a (n - 11)
    - (8) * a (n - 12)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 1000000 in
private theorem residuals_expected : ∀ n : Fin 45, 13 ≤ n.val → residual expected n.val = 0 := by
  decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 1000000 in
theorem residuals_checked (n : Fin 45) (hn : 13 ≤ n.val) : residual seriesTerm n.val = 0 := by
  have h (i : ℕ) (hi : i ≤ n.val) : seriesTerm i = expected i :=
    initial_terms_exact ⟨i, lt_of_le_of_lt hi n.isLt⟩
  unfold residual
  rw [h n.val le_rfl, h (n.val - 1) (Nat.sub_le _ _), h (n.val - 2) (Nat.sub_le _ _), h (n.val - 3) (Nat.sub_le _ _), h (n.val - 4) (Nat.sub_le _ _), h (n.val - 5) (Nat.sub_le _ _), h (n.val - 6) (Nat.sub_le _ _), h (n.val - 7) (Nat.sub_le _ _), h (n.val - 8) (Nat.sub_le _ _), h (n.val - 10) (Nat.sub_le _ _), h (n.val - 11) (Nat.sub_le _ _), h (n.val - 12) (Nat.sub_le _ _)]
  exact residuals_expected n hn


end ConantCompact

end

section

namespace ConantTransfer

open Finset

/-- A monic relation propagates the vanishing of its first d values. -/
theorem propagate_zero {f r : ℕ → ℤ} (d : ℕ)
    (hinit : ∀ n < d, f n = 0)
    (hrec : ∀ n : ℕ, f (n + d) +
      ∑ j ∈ range d, r j * f (n + (d - 1 - j)) = 0) :
    ∀ n, f n = 0 := by
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    by_cases hn : n < d
    · exact hinit n hn
    have hd : d ≤ n := Nat.le_of_not_lt hn
    have H := hrec (n - d)
    rw [Nat.sub_add_cancel hd] at H
    have hsum : (∑ j ∈ range d, r j * f (n - d + (d - 1 - j))) = 0 := by
      apply sum_eq_zero
      intro j hj
      have hj' : j < d := mem_range.mp hj
      rw [ih _ (by omega), mul_zero]
    simpa only [hsum, add_zero] using H

/-- An annihilating relation for a vector propagates through any linear readout. -/
theorem linear_readout_zero {M : Type*} [AddCommGroup M] [Module ℤ M]
    (T : Module.End ℤ M) (readout : M →ₗ[ℤ] ℤ) (w : M) (r : ℕ → ℤ) (d : ℕ)
    (annihilates : (T ^ d) w + ∑ j ∈ range d, r j • (T ^ (d - 1 - j)) w = 0)
    (hinit : ∀ n < d, readout ((T ^ n) w) = 0) :
    ∀ n, readout ((T ^ n) w) = 0 := by
  refine propagate_zero (r := r) d hinit ?_
  intro n
  let F : M →ₗ[ℤ] ℤ := readout.comp (T ^ n)
  have H : F ((T ^ d) w) +
      ∑ j ∈ range d, r j * F ((T ^ (d - 1 - j)) w) = 0 := by
    calc
      _ = F ((T ^ d) w + ∑ j ∈ range d, r j • (T ^ (d - 1 - j)) w) := by
        rw [map_add, map_sum]
        congr 1
        refine sum_congr rfl (fun j _ => ?_)
        rw [map_zsmul, Int.zsmul_eq_mul]
      _ = F 0 := congrArg F annihilates
      _ = 0 := map_zero F
  simpa only [F, LinearMap.comp_apply, ← Module.End.mul_apply, ← pow_add] using H


end ConantTransfer

end

section

namespace ConantTransfer

open Finset

variable {M : Type*} [AddCommGroup M] [Module ℤ M]

/-- Horner evaluation of a monic polynomial, with the remaining coefficients in descending order. -/
def hornerVector (T : Module.End ℤ M) (r : ℕ → ℤ) (w : M) : ℕ → M
  | 0 => w
  | n + 1 => T (hornerVector T r w n) + r n • w

theorem horner_formula (T : Module.End ℤ M) (r : ℕ → ℤ) (w : M) (n : ℕ) :
    hornerVector T r w n =
      (T ^ n) w + ∑ j ∈ range n, r j • (T ^ (n - 1 - j)) w := by
  induction n with
  | zero => simp [hornerVector]
  | succ n ih =>
    have hs : (∑ j ∈ range n, T (r j • (T ^ (n - 1 - j)) w)) =
        ∑ j ∈ range n, r j • (T ^ (n + 1 - 1 - j)) w := by
      apply sum_congr rfl
      intro j hj
      have hj' : j < n := mem_range.mp hj
      rw [map_zsmul, show n + 1 - 1 - j = (n - 1 - j) + 1 by omega,
        pow_succ', Module.End.mul_apply]
    rw [hornerVector, ih, map_add, map_sum, hs, pow_succ', Module.End.mul_apply,
      sum_range_succ, show n + 1 - 1 - n = 0 by omega, pow_zero, Module.End.one_apply, add_assoc]


end ConantTransfer

end

section

namespace ConantCompact

open Finset ConantTransfer

abbrev Vector := State → ℤ

private def advance : Module.End ℤ Vector where
  toFun u i :=
    let (a, b, c, d) := successors i
    u a + u b + u c + u d
  map_add' := by
    intro u v
    funext i
    rcases h : successors i with ⟨a, b, c, d⟩
    simp only [h, Pi.add_apply]
    ring
  map_smul' := by
    intro c u
    funext i
    rcases h : successors i with ⟨a, b, d, e⟩
    simp only [h, Pi.smul_apply, RingHom.id_apply, Int.zsmul_eq_mul]
    ring

private theorem step_eq (w u : Vector) (c : ℤ) : step w u c = advance u + c • w := by
  funext i
  rcases h : successors i with ⟨a, b, d, e⟩
  simp [step, advance, h]

private theorem horner_eq (k : ℕ) :
    horner v0 k = hornerVector advance coefficient v0 k := by
  induction k with
  | zero => rfl
  | succ k ih => rw [horner, hornerVector, step_eq, ih]

private theorem annihilator_of_horner (k : ℕ) (hz : ∀ i : State, horner v0 k i = 0) :
    (advance ^ k) v0 + ∑ j ∈ range k, coefficient j • (advance ^ (k - 1 - j)) v0 = 0 :=
  (horner_formula advance coefficient v0 k).symm.trans ((horner_eq k).symm.trans (funext hz))

private theorem orbit_eq (k : ℕ) : orbit k = (advance ^ k) v0 := by
  induction k with
  | zero => simp [orbit]
  | succ k ih => rw [orbit, step_eq, ih, zero_smul, add_zero, pow_succ', Module.End.mul_apply]

section Readout

variable (T : Module.End ℤ Vector)

private def coordinate (i : State) : Vector →ₗ[ℤ] ℤ where
  toFun u := u i
  map_add' := fun _ _ => rfl
  map_smul' := fun _ _ => rfl

private def termReadout (n : ℕ) : Vector →ₗ[ℤ] ℤ :=
  (if n % 2 = 0 then coordinate 0 else coordinate 0 + coordinate 2).comp (T ^ (n / 2))

variable (w : Vector) (a : ℕ → ℤ)

private theorem term_readout_shift (k n : ℕ) :
    termReadout T (n + 2 * k) w = termReadout T n ((T ^ k) w) := by
  have hd : (n + 2 * k) / 2 = n / 2 + k := by omega
  have hm : (n + 2 * k) % 2 = n % 2 := by omega
  simp only [termReadout, hd, hm, pow_add, LinearMap.comp_apply, Module.End.mul_apply]

private def residualReadout (n : ℕ) : Vector →ₗ[ℤ] ℤ :=
  termReadout T n
    - (2 : ℤ) • termReadout T (n - 1)
    - (2 : ℤ) • termReadout T (n - 2)
    - (-6 : ℤ) • termReadout T (n - 3)
    - (7 : ℤ) • termReadout T (n - 4)
    - (-4 : ℤ) • termReadout T (n - 5)
    - (-12 : ℤ) • termReadout T (n - 6)
    - (20 : ℤ) • termReadout T (n - 7)
    - (-12 : ℤ) • termReadout T (n - 8)
    - (12 : ℤ) • termReadout T (n - 10)
    - (-16 : ℤ) • termReadout T (n - 11)
    - (8 : ℤ) • termReadout T (n - 12)

private theorem residual_readout_apply (n : ℕ) (u : Vector) :
    residualReadout T n u = residual (fun m => termReadout T m u) n := by
  simp only [residualReadout, residual, LinearMap.sub_apply, LinearMap.smul_apply, Int.zsmul_eq_mul]

private theorem residual_shift (ha : ∀ n, a n = termReadout T n w)
    (b k : ℕ) (hb : 12 ≤ b) :
    residual a (b + 2 * k) = residualReadout T b ((T ^ k) w) := by
  have term_sub (i : ℕ) (hi : i ≤ 12) :
      a (b + 2 * k - i) = termReadout T (b - i) ((T ^ k) w) := by
    rw [show b + 2 * k - i = (b - i) + 2 * k by omega, ha, term_readout_shift]
  rw [residual_readout_apply]
  simp only [residual, ha (b + 2 * k), term_readout_shift,
    term_sub 1 (by decide), term_sub 2 (by decide),
    term_sub 3 (by decide), term_sub 4 (by decide), term_sub 5 (by decide), term_sub 6 (by decide),
    term_sub 7 (by decide), term_sub 8 (by decide), term_sub 10 (by decide), term_sub 11 (by decide),
    term_sub 12 (by decide)]

private theorem parity_residual (r : ℕ → ℤ)
    (hz : (T ^ 16) w + ∑ j ∈ range 16, r j • (T ^ (16 - 1 - j)) w = 0)
    (ha : ∀ n, a n = termReadout T n w)
    (hc : ∀ n, 13 ≤ n → n < 45 → residual a n = 0)
    (b : ℕ) (h₁ : 13 ≤ b) (h₂ : b ≤ 14) (k : ℕ) :
    residual a (b + 2 * k) = 0 := by
  rw [residual_shift T w a ha b k (by omega)]
  refine linear_readout_zero T (residualReadout T b) w r 16 hz ?_ k
  intro n hn
  rw [← residual_shift T w a ha b n (by omega)]
  exact hc (b + 2 * n) (by omega) (by omega)

private theorem all_residuals (r : ℕ → ℤ)
    (hz : (T ^ 16) w + ∑ j ∈ range 16, r j • (T ^ (16 - 1 - j)) w = 0)
    (ha : ∀ n, a n = termReadout T n w)
    (hc : ∀ n, 13 ≤ n → n < 45 → residual a n = 0)
    (n : ℕ) (hn : 13 ≤ n) : residual a n = 0 := by
  by_cases h : n % 2 = 1
  · rw [show n = 13 + 2 * ((n - 13) / 2) by omega]
    exact parity_residual T w a r hz ha hc 13 (by decide) (by decide) _
  · rw [show n = 14 + 2 * ((n - 14) / 2) by omega]
    exact parity_residual T w a r hz ha hc 14 (by decide) (by decide) _

end Readout

private theorem series_eq_readout (n : ℕ) : seriesTerm n = termReadout advance n v0 := by
  by_cases h : n % 2 = 0 <;> simp [seriesTerm, termReadout, coordinate, orbit_eq, h]

theorem residuals_all (n : ℕ) (hn : 13 ≤ n) : residual seriesTerm n = 0 :=
  all_residuals advance v0 seriesTerm coefficient
    (annihilator_of_horner 16 horner_annihilates) series_eq_readout
    (fun m hlow hhigh => residuals_checked ⟨m, hhigh⟩ hlow) n hn


end ConantCompact

end

section

namespace A328078.Geometry

open OMA.S_oeis_a328078

/-- The down bit toggles exactly when the next perpendicular edge is marked. -/
theorem penDown_succ (f : ℕ → Bool) (j : ℕ) :
    penDown f (j+1) = (penDown f j != f (j+1)) := by
  have hI : Finset.Icc 1 (j+1) = insert (j+1) (Finset.Icc 1 j) := by
    ext t
    simp only [Finset.mem_Icc, Finset.mem_insert]
    omega
  have hj : j+1 ∉ Finset.Icc 1 j := by simp
  unfold penDown
  rw [hI]
  cases hf : f (j+1)
  · simp [Finset.filter_insert, hf]
  · have hj' : j+1 ∉ (Finset.Icc 1 j).filter (fun t => f t = true) :=
      fun h => hj (Finset.mem_filter.mp h).1
    rw [Finset.filter_insert, if_pos hf, Finset.card_insert_of_notMem hj']
    let c := ((Finset.Icc 1 j).filter (fun t => f t = true)).card
    change decide ((c+1)%2 = 0) = (decide (c%2 = 0) != true)
    by_cases h : c%2 = 0
    · have h' : (c+1)%2 ≠ 0 := by omega
      simp [h, h']
    · have h' : (c+1)%2 = 0 := by omega
      simp [h, h']

/-- Doubling a perpendicular wall, with all odd coordinates clear, preserves the pen state. -/
theorem penDown_double (f : ℕ → Bool) (j : ℕ) :
    penDown (fun t => t % 2 == 0 && f (t/2)) j = penDown f (j/2) := by
  induction j with
  | zero => simp [penDown]
  | succ j ih =>
    rw [penDown_succ, ih]
    by_cases h : (j+1) % 2 = 0
    · have he : (j+1)/2 = j/2+1 := by omega
      rw [he, penDown_succ f]
      simp [h]
    · have he : (j+1)/2 = j/2 := by omega
      have hfalse : ((j+1) % 2 == 0) = false := beq_eq_false_iff_ne.mpr h
      rw [he]
      simp [hfalse]

/-- Double all marked edges and fill in their unit subdivisions. -/
def doubleGrid (g : Grid) : Grid where
  vertical x y := x % 2 == 0 && g.vertical (x/2) (y/2)
  horizontal x y := y % 2 == 0 && g.horizontal (x/2) (y/2)

private theorem grid_ext {g₁ g₂ : Grid} (hv : g₁.vertical = g₂.vertical)
    (hh : g₁.horizontal = g₂.horizontal) : g₁ = g₂ := by
  cases g₁
  cases g₂
  simp only [Grid.mk.injEq]
  exact ⟨hv, hh⟩

private theorem double_guard (s d x : ℕ) :
    decide (0 < x ∧ x < 2*s ∧ x % (2*(2*d)) = 2*d) =
      (x % 2 == 0 && decide (0 < x/2 ∧ x/2 < s ∧ (x/2) % (2*d) = d)) := by
  by_cases hx : x % 2 = 0
  · have hx' : 2 * (x/2) = x := by omega
    have hmod : x % (2*(2*d)) = 2*((x/2) % (2*d)) := calc
      x % (2*(2*d)) = (2*(x/2)) % (2*(2*d)) := by rw [hx']
      _ = _ := Nat.mul_mod_mul_left ..
    have hiff : (0 < x ∧ x < 2*s ∧ x % (2*(2*d)) = 2*d) ↔
        (0 < x/2 ∧ x/2 < s ∧ (x/2) % (2*d) = d) := by
      rw [hmod]
      omega
    simp [hx, hiff]
  · have hmod : x % (2*(2*d)) ≠ 2*d := by
      intro he
      have h := Nat.mod_mod_of_dvd x (show 2 ∣ 2*(2*d) from dvd_mul_right 2 _)
      rw [he] at h
      apply hx
      omega
    simp [hx, hmod]

/-- Weaving at twice the scale commutes with subdividing all the marked edges. -/
theorem weave_double (s d : ℕ) (upright : Bool) (g : Grid) :
    weave (2*s) (2*d) upright (doubleGrid g) = doubleGrid (weave s d upright g) := by
  have hb (j : ℕ) : j < 2*s ↔ j/2 < s := by omega
  apply grid_ext
  · funext x y
    cases upright
    · rfl
    · change ((x % 2 == 0 && g.vertical (x/2) (y/2)) ||
        (decide (0 < x ∧ x < 2*s ∧ x % (2*(2*d)) = 2*d) && decide (y < 2*s) &&
          penDown (fun t => t % 2 == 0 && g.horizontal (x/2) (t/2)) y)) =
        (x % 2 == 0 && (g.vertical (x/2) (y/2) ||
          (decide (0 < x/2 ∧ x/2 < s ∧ (x/2) % (2*d) = d) && decide (y/2 < s) &&
            penDown (g.horizontal (x/2)) (y/2))))
      rw [double_guard, penDown_double]
      simp only [hb]
      cases (x % 2 == 0) <;> simp
  · funext x y
    cases upright
    · change ((y % 2 == 0 && g.horizontal (x/2) (y/2)) ||
        (decide (0 < y ∧ y < 2*s ∧ y % (2*(2*d)) = 2*d) && decide (x < 2*s) &&
          penDown (fun t => t % 2 == 0 && g.vertical (t/2) (y/2)) x)) =
        (y % 2 == 0 && (g.horizontal (x/2) (y/2) ||
          (decide (0 < y/2 ∧ y/2 < s ∧ (y/2) % (2*d) = d) && decide (x/2 < s) &&
            penDown (fun t => g.vertical t (y/2)) (x/2))))
      rw [double_guard, penDown_double (fun t => g.vertical t (y/2)) x]
      simp only [hb]
      cases (y % 2 == 0) <;> simp
    · rfl

private theorem boundary_double_bit (s i j : ℕ) :
    decide ((i = 0 ∨ i = 2*s) ∧ j < 2*s) =
      (i % 2 == 0 && decide ((i/2 = 0 ∨ i/2 = s) ∧ j/2 < s)) := by
  by_cases hi : i % 2 = 0
  · have h : ((i = 0 ∨ i = 2*s) ∧ j < 2*s) ↔ ((i/2 = 0 ∨ i/2 = s) ∧ j/2 < s) := by omega
    have ht : (i % 2 == 0) = true := beq_iff_eq.mpr hi
    simp [ht, h]
  · have hi0 : i ≠ 0 := by omega
    have his : i ≠ 2*s := by omega
    have hf : (i % 2 == 0) = false := beq_eq_false_iff_ne.mpr hi
    simp [hi0, his, hf]

/-- Boundary edges behave like any other doubled edges. -/
theorem boundary_double (s : ℕ) : boundary (2*s) = doubleGrid (boundary s) := by
  apply grid_ext
  · funext i j
    exact boundary_double_bit s i j
  · funext i j
    exact boundary_double_bit s j i

/-- Refining the grid commutes with running the same number of registered passes. -/
theorem passes_double (s n : ℕ) (hs : 2^((n+1)/2) ∣ s) :
    passes (2*s) n = doubleGrid (passes s n) := by
  induction n with
  | zero => exact boundary_double s
  | succ n ih =>
    have hpow : (n+1+1)/2 = n/2+1 := by omega
    have hd : 2^(n/2+1) ∣ s := by simpa only [hpow] using hs
    have he : 2^((n+1)/2) ∣ s := dvd_trans (Nat.pow_dvd_pow 2 (by omega)) hd
    rw [passes, passes, ih he, Nat.mul_div_assoc 2 hd, weave_double]

theorem side_even (l : ℕ) : side (2*l) = 2^l := by
  unfold side
  rw [show (2*l+1)/2 = l by omega]

theorem side_odd (l : ℕ) : side (2*l+1) = 2^(l+1) := by
  unfold side
  rw [show (2*l+1+1)/2 = l+1 by omega]

theorem side_next_even (l : ℕ) : side (2*l+2) = 2^(l+1) := by
  unfold side
  rw [show (2*l+2+1)/2 = l+1 by omega]

/-- On an odd generation, double the preceding even grid and weave new verticals. -/
theorem grid_odd (l : ℕ) :
    grid (2*l+1) = weave (2^(l+1)) 1 true (doubleGrid (grid (2*l))) := by
  have hs : 2^((2*l+1)/2) ∣ 2^l := by rw [show (2*l+1)/2 = l by omega]
  have hpass := passes_double (2^l) (2*l) hs
  rw [← pow_succ' 2 l] at hpass
  unfold grid
  rw [side_odd, side_even, passes, hpass]
  simp [show (2*l)%2 = 0 by omega]

/-- On the following even generation, retain the verticals and weave new horizontals. -/
theorem grid_next_even (l : ℕ) :
    grid (2*l+2) = weave (2^(l+1)) 1 false (grid (2*l+1)) := by
  unfold grid
  rw [side_next_even, side_odd, show 2*l+2 = (2*l+1)+1 by omega, passes]
  simp [show (2*l+1)/2+1 = l+1 by omega, show (2*l+1)%2 = 1 by omega]

theorem grid_next_even_vertical (l x y : ℕ) :
    (grid (2*l+2)).vertical x y = (grid (2*l+1)).vertical x y := by
  rw [grid_next_even]
  rfl

theorem grid_odd_horizontal (l x y : ℕ) :
    (grid (2*l+1)).horizontal x y =
       (y % 2 == 0 && (grid (2*l)).horizontal (x/2) (y/2)) := by
  rw [grid_odd]
  rfl

/-- The exact dyadic interior vertical wall recurrence of the registered drawing. -/
theorem grid_next_even_vertical_bit (l x y : ℕ) (hx : x < 2^(l+1)) (hy : y < 2^(l+1)) :
    (grid (2*l+2)).vertical x y =
      if x%2 = 0 then (grid (2*l)).vertical (x/2) (y/2)
      else penDown (fun j => (grid (2*l)).horizontal (x/2) j) (y/2) := by
  rw [grid_next_even_vertical, grid_odd]
  by_cases he : x % 2 = 0
  · simp [weave, doubleGrid, he]
  · have h1 : x % 2 = 1 := Nat.mod_two_ne_zero.mp he
    have h0 : 0 < x := by omega
    simp [weave, doubleGrid, h0, hx, hy, h1, penDown_double]

/-- The exact dyadic interior horizontal wall recurrence of the registered drawing. -/
theorem grid_next_even_horizontal_bit (l x y : ℕ) (hx : x < 2^(l+1)) (hy : y < 2^(l+1)) :
    (grid (2*l+2)).horizontal x y =
      if y%2 = 0 then (grid (2*l)).horizontal (x/2) (y/2)
      else penDown (fun i => (grid (2*l+2)).vertical i y) x := by
  simp only [grid_next_even_vertical]
  rw [grid_next_even]
  change ((grid (2*l+1)).horizontal x y ||
      (decide (0 < y ∧ y < 2^(l+1) ∧ y%(2*1) = 1) && decide (x < 2^(l+1)) &&
        penDown (fun i => (grid (2*l+1)).vertical i y) x)) = _
  rw [grid_odd_horizontal]
  by_cases he : y % 2 = 0
  · simp [he]
  · have h1 : y % 2 = 1 := Nat.mod_two_ne_zero.mp he
    have h0 : 0 < y := by omega
    simp [h0, hx, hy, h1]

/-- Only perpendicular coordinates at or before the pen can affect its state. -/
theorem penDown_congr {f g : ℕ → Bool} {j : ℕ} (h : ∀ i ≤ j, f i = g i) :
    penDown f j = penDown g j := by
  have hf : (Finset.Icc 1 j).filter (fun t => f t = true) =
      (Finset.Icc 1 j).filter (fun t => g t = true) := by
    ext t
    simp only [Finset.mem_filter]
    by_cases ht : t ∈ Finset.Icc 1 j
    · rw [h t (Finset.mem_Icc.mp ht).2]
    · simp [ht]
  unfold penDown
  rw [hf]

/-- McIlroy's two infinite wall recurrences, written using the registered pen definition. -/
structure WallModel where
  vertical : ℕ → ℕ → Bool
  horizontal : ℕ → ℕ → Bool
  v_zero : vertical 0 0 = true
  h_zero : horizontal 0 0 = true
  v_eq (x y : ℕ) : vertical x y =
    if x%2 = 0 then vertical (x/2) (y/2)
    else penDown (fun j => horizontal (x/2) j) (y/2)
  h_eq (x y : ℕ) : horizontal x y =
    if y%2 = 0 then horizontal (x/2) (y/2)
    else penDown (fun i => vertical i y) x

private theorem half_lt {x l : ℕ} (hx : x < 2^(l+1)) : x/2 < 2^l := by
  rw [pow_succ'] at hx
  omega

/-- Every infinite wall model obeying the displayed recurrences agrees with all
    interior edges of the exact registered even generations. -/
theorem wallModel_even (m : WallModel) (l : ℕ) :
    (∀ x y, x < 2^l → y < 2^l → (grid (2*l)).vertical x y = m.vertical x y) ∧
    (∀ x y, x < 2^l → y < 2^l → (grid (2*l)).horizontal x y = m.horizontal x y) := by
  induction l with
  | zero =>
    constructor <;> intro x y hx hy
    all_goals
      have hx0 : x = 0 := by simpa using hx
      have hy0 : y = 0 := by simpa using hy
      subst x
      subst y
    · exact m.v_zero.symm
    · exact m.h_zero.symm
  | succ l ih =>
    obtain ⟨ihv, ihh⟩ := ih
    have hgen : 2*(l+1) = 2*l+2 := by omega
    rw [hgen]
    have hv : ∀ x y, x < 2^(l+1) → y < 2^(l+1) →
        (grid (2*l+2)).vertical x y = m.vertical x y := by
      intro x y hx hy
      rw [grid_next_even_vertical_bit l x y hx hy, m.v_eq x y]
      split
      · exact ihv _ _ (half_lt hx) (half_lt hy)
      · apply penDown_congr
        intro j hj
        exact ihh _ _ (half_lt hx) (lt_of_le_of_lt hj (half_lt hy))
    refine ⟨hv, ?_⟩
    intro x y hx hy
    rw [grid_next_even_horizontal_bit l x y hx hy, m.h_eq x y]
    split
    · exact ihh _ _ (half_lt hx) (half_lt hy)
    · apply penDown_congr
      intro i hi
      exact hv _ _ (lt_of_le_of_lt hi hx) hy

/-- An odd registered generation has the same verticals as the next even
    generation and exactly its even-indexed horizontal rows. -/
theorem wallModel_odd (m : WallModel) (l x y : ℕ) (hx : x < 2^(l+1)) (hy : y < 2^(l+1)) :
    (grid (2*l+1)).vertical x y = m.vertical x y ∧
    (grid (2*l+1)).horizontal x y = (y % 2 == 0 && m.horizontal x y) := by
  have hgen : 2*(l+1) = 2*l+2 := by omega
  have hv := (wallModel_even m (l+1)).1 x y hx hy
  rw [hgen] at hv
  refine ⟨(grid_next_even_vertical l x y).symm.trans hv, ?_⟩
  rw [grid_odd_horizontal, (wallModel_even m l).2 _ _ (half_lt hx) (half_lt hy)]
  by_cases he : y%2 = 0
  · have hh := m.h_eq x y
    rw [if_pos he] at hh
    rw [hh]
  · simp [beq_eq_false_iff_ne.mpr he]

/-- Both wall arrays, defined together by well-founded recursion. -/
def wallBit (vertical : Bool) (x y : ℕ) : Bool :=
  if x = 0 ∧ y = 0 then true
  else if vertical = true then
    if x % 2 = 0 then wallBit true (x/2) (y/2)
    else penDown (fun j => if j ≤ y/2 then wallBit false (x/2) j else false) (y/2)
  else
    if y % 2 = 0 then wallBit false (x/2) (y/2)
    else penDown (fun i => if i ≤ x then wallBit true i y else false) x
termination_by 2*(x+y) + if vertical then 0 else 1
decreasing_by
  all_goals split_ifs <;> omega

private theorem wallBit_v_eq (x y : ℕ) : wallBit true x y =
    if x % 2 = 0 then wallBit true (x/2) (y/2)
    else penDown (fun j => wallBit false (x/2) j) (y/2) := by
  by_cases h : x=0 ∧ y=0
  · obtain ⟨rfl, rfl⟩ := h
    rfl
  · nth_rw 1 [wallBit]
    simp only [if_neg h, if_true]
    split
    · rfl
    · apply penDown_congr
      intro j hj
      rw [if_pos hj]

private theorem wallBit_h_eq (x y : ℕ) : wallBit false x y =
    if y % 2 = 0 then wallBit false (x/2) (y/2)
    else penDown (fun i => wallBit true i y) x := by
  by_cases h : x=0 ∧ y=0
  · obtain ⟨rfl, rfl⟩ := h
    rfl
  · nth_rw 1 [wallBit]
    simp only [if_neg h, Bool.false_eq_true, if_false]
    split
    · rfl
    · apply penDown_congr
      intro i hi
      rw [if_pos hi]

/-- The infinite wall model exists with the exact recursive pen convention. -/
def wallModel : WallModel where
  vertical := wallBit true
  horizontal := wallBit false
  v_zero := by rw [wallBit]; rfl
  h_zero := by rw [wallBit]; rfl
  v_eq := wallBit_v_eq
  h_eq := wallBit_h_eq


/-- The vertical wall array takes equal values in each pair of rows. -/
theorem WallModel.vertical_pair (m : WallModel) (x y : ℕ) :
    m.vertical x (2*y+1) = m.vertical x (2*y) := by
  nth_rw 1 [m.v_eq]
  nth_rw 2 [m.v_eq]
  have h₀ : (2*y)/2 = y := by omega
  have h₁ : (2*y+1)/2 = y := by omega
  rw [h₀, h₁]

/-- McIlroy's transpose-and-stretch identities hold for the exact wall arrays. -/
theorem WallModel.transpose (m : WallModel) (x y : ℕ) :
    m.vertical x y = m.horizontal y (2*x) ∧
    m.horizontal x y = m.vertical y (2*x) ∧
    m.horizontal x y = m.vertical y (2*x+1) := by
  suffices H : ∀ l x y : ℕ, x+y = l →
      m.vertical x y = m.horizontal y (2*x) ∧
      m.horizontal x y = m.vertical y (2*x) ∧
      m.horizontal x y = m.vertical y (2*x+1) from H (x+y) x y rfl
  intro l
  induction l using Nat.strong_induction_on with
  | h l ih =>
    intro x y hsum
    by_cases hzero : l=0
    · have hx : x=0 := by omega
      have hy : y=0 := by omega
      subst x
      subst y
      simp [m.v_zero, m.h_zero, m.vertical_pair 0 0]
    · have hhalf : x/2 + y/2 < l := by omega
      have hdiv : (2*x)/2 = x := by omega
      have hmod : (2*x)%2 = 0 := by omega
      have hH := m.h_eq y (2*x)
      rw [if_pos hmod, hdiv] at hH
      have hv : m.vertical x y = m.horizontal y (2*x) := by
        rw [hH]
        by_cases hx : x%2=0
        · have h := m.v_eq x y
          rw [if_pos hx] at h
          rw [h, (ih _ hhalf _ _ rfl).1]
          congr 1
          omega
        · have h₁ := m.v_eq x y
          have h₂ := m.h_eq (y/2) x
          rw [if_neg hx] at h₁ h₂
          rw [h₁, h₂]
          apply penDown_congr
          intro i hi
          have hi' : x/2+i < l := by omega
          rw [(ih _ hi' _ _ rfl).2.2]
          congr 1
          omega
      have hh : m.horizontal x y = m.vertical y (2*x) := by
        have h₁ := m.h_eq x y
        have h₂ := m.v_eq y (2*x)
        rw [hdiv] at h₂
        by_cases hy : y%2=0
        · rw [if_pos hy] at h₁ h₂
          rw [h₁, h₂]
          by_cases hx : x%2=0
          · exact (ih _ hhalf _ _ rfl).2.1.trans (congrArg (m.vertical (y/2)) (by omega))
          · exact (ih _ hhalf _ _ rfl).2.2.trans (congrArg (m.vertical (y/2)) (by omega))
        · rw [if_neg hy] at h₁ h₂
          rw [h₁, h₂]
          apply penDown_congr
          intro i hi
          have hi' : y/2+i < l := by omega
          rw [(ih _ hi' _ _ rfl).2.2]
          congr 1
          omega
      exact ⟨hv, hh, hh.trans (m.vertical_pair y x).symm⟩


/-- Every registered vertical edge is a unit edge of the square lattice. -/
theorem passes_vertical_valid (s n x y : ℕ) (h : (passes s n).vertical x y = true) :
    x ≤ s ∧ y < s := by
  induction n with
  | zero =>
    have h' : (x = 0 ∨ x = s) ∧ y < s := by simpa [passes, boundary] using h
    omega
  | succ n ih =>
    rw [passes] at h
    unfold weave at h
    split at h
    · simp only [Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] at h
      rcases h with h | ⟨⟨⟨_, hx, _⟩, hy⟩, _⟩
      · exact ih h
      · exact ⟨hx.le, hy⟩
    · exact ih h

/-- Every registered horizontal edge is a unit edge of the square lattice. -/
theorem passes_horizontal_valid (s n x y : ℕ) (h : (passes s n).horizontal x y = true) :
    x < s ∧ y ≤ s := by
  induction n with
  | zero =>
    have h' : (y = 0 ∨ y = s) ∧ x < s := by simpa [passes, boundary] using h
    omega
  | succ n ih =>
    rw [passes] at h
    unfold weave at h
    split at h
    · exact ih h
    · simp only [Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] at h
      rcases h with h | ⟨⟨⟨_, hy, _⟩, hx⟩, _⟩
      · exact ih h
      · exact ⟨hx, hy.le⟩

/-- Once marked, a vertical edge remains marked under all subsequent passes. -/
theorem passes_keep_vertical (s n m x y : ℕ) (hl : n ≤ m)
    (h : (passes s n).vertical x y = true) : (passes s m).vertical x y = true := by
  induction m, hl using Nat.le_induction with
  | base => exact h
  | succ m hnm ih =>
    rw [passes]
    unfold weave
    split <;> simp [ih]

/-- Once marked, a horizontal edge remains marked under all subsequent passes. -/
theorem passes_keep_horizontal (s n m x y : ℕ) (hl : n ≤ m)
    (h : (passes s n).horizontal x y = true) : (passes s m).horizontal x y = true := by
  induction m, hl using Nat.le_induction with
  | base => exact h
  | succ m hnm ih =>
    rw [passes]
    unfold weave
    split <;> simp [ih]

/-- The middle cut is a complete vertical segment at every positive generation. -/
theorem passes_mid_vertical (s m y : ℕ) (hm : 0 < m) (hs : 2 ∣ s) (hs' : 0 < s)
    (hy : y < s) : (passes s m).vertical (s/2) y = true := by
  apply passes_keep_vertical s 1 m (s/2) y (by omega)
  have hsize : s/2 < s := by omega
  have hpos : 0 < s/2 := by
    obtain ⟨c, h⟩ := hs
    omega
  have hmod : (s/2) % (2*(s/2)) = s/2 := Nat.mod_eq_of_lt (by omega)
  have hw : penDown (fun j => (boundary s).horizontal (s/2) j) y = true := by
    have he := penDown_congr (j := y) (f := fun j => (boundary s).horizontal (s/2) j)
      (g := fun j => j == 0) (by
        intro j hj
        have hjs : j ≠ s := by omega
        by_cases hz : j=0 <;> simp [boundary, hz, hjs, hsize, beq_eq_false_iff_ne])
    rw [he]
    have hfilter : (Finset.Icc 1 y).filter (fun j => (j == 0) = true) = ∅ := by
      ext j
      simp only [Finset.mem_filter, Finset.mem_Icc, Finset.notMem_empty, iff_false]
      intro ⟨hj, hb⟩
      have hz := beq_iff_eq.mp hb
      omega
    unfold penDown
    rw [hfilter]
    rfl
  simp [passes, weave, hmod, hpos, hsize, hy, hw]

/-- An interior endpoint of an incoming marked edge has an outgoing marked edge. -/
def InteriorNoSink (s : ℕ) (g : Grid) : Prop :=
  ∀ x y, x < s → y < s →
    ((0 < y ∧ g.vertical x (y-1) = true) ∨ (0 < x ∧ g.horizontal (x-1) y = true)) →
      g.vertical x y = true ∨ g.horizontal x y = true

private theorem boundary_noSink (s : ℕ) : InteriorNoSink s (boundary s) := by
  intro x y hx hy him
  rcases him with ⟨_, hv⟩ | ⟨_, hh⟩
  · have h : (x=0 ∨ x=s) ∧ y-1 < s := by simpa [boundary] using hv
    exact Or.inl (by simp [boundary, h.1, hy])
  · have h : (y=0 ∨ y=s) ∧ x-1 < s := by simpa [boundary] using hh
    exact Or.inr (by simp [boundary, h.1, hx])

private theorem weave_noSink (s d : ℕ) (upright : Bool) (g : Grid) (hg : InteriorNoSink s g) :
    InteriorNoSink s (weave s d upright g) := by
  intro x y hx hy hin
  cases upright with
  | true =>
    simp only [weave, if_true, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] at hin ⊢
    rcases hin with ⟨hy₀, hv | ⟨⟨hguard, _⟩, hpen⟩⟩ | hh
    · exact (hg x y hx hy (Or.inl ⟨hy₀, hv⟩)).imp Or.inl id
    · cases hc : g.horizontal x y
      · have hy₁ : y-1+1=y := by omega
        have hr := penDown_succ (g.horizontal x) (y-1)
        rw [hy₁, hpen, hc] at hr
        exact Or.inl (Or.inr ⟨⟨hguard, hy⟩, hr⟩)
      · exact Or.inr rfl
    · exact (hg x y hx hy (Or.inr hh)).imp Or.inl id
  | false =>
    simp only [weave, Bool.false_eq_true, if_false, Bool.or_eq_true, Bool.and_eq_true,
      decide_eq_true_eq] at hin ⊢
    rcases hin with hv | ⟨hx₀, hh | ⟨⟨hguard, _⟩, hpen⟩⟩
    · exact (hg x y hx hy (Or.inl hv)).imp id Or.inl
    · exact (hg x y hx hy (Or.inr ⟨hx₀, hh⟩)).imp id Or.inl
    · cases hc : g.vertical x y
      · have hx₁ : x-1+1=x := by omega
        have hr := penDown_succ (fun i => g.vertical i y) (x-1)
        rw [hx₁, hpen, hc] at hr
        exact Or.inr (Or.inr ⟨⟨hguard, hx⟩, hr⟩)
      · exact Or.inl rfl

/-- Thus Euler's interior vertex indicator can use only the two outgoing marks. -/
theorem grid_noSink (n : ℕ) : InteriorNoSink (side n) (grid n) := by
  unfold grid
  generalize side n = s
  induction n with
  | zero => exact boundary_noSink s
  | succ n ih => exact weave_noSink _ _ _ _ ih

private theorem lt_double {i l : ℕ} (h : i < 2^l) : i < 2^(l+1) := by
  rw [pow_succ']
  omega

/-- The two registered wall formulas for an even-to-odd left-half transition. -/
theorem leftHalf_odd_bits (l x y : ℕ) (hx : x < 2^l) (hy : y < 2^(l+1)) :
    (grid (2*l+1)).vertical x y = (grid (2*l)).horizontal (y/2) x ∧
    (grid (2*l+1)).horizontal x y =
      (y%2 == 0 && (grid (2*l)).vertical (y/2) x) := by
  have ho := wallModel_odd wallModel l x y (lt_double hx) hy
  have hv := (wallModel_even wallModel l).1 (y/2) x (half_lt hy) hx
  have hh := (wallModel_even wallModel l).2 (y/2) x (half_lt hy) hx
  rw [ho.1, ho.2, hv, hh]
  have ht := wallModel.transpose (y/2) x
  by_cases he : y%2=0
  · have h2 : 2*(y/2)=y := by omega
    rw [h2] at ht
    simp only [he, beq_self_eq_true, Bool.true_and]
    exact ⟨ht.2.1.symm, ht.1.symm⟩
  · have h2 : 2*(y/2)+1=y := by omega
    rw [h2] at ht
    simp only [beq_eq_false_iff_ne.mpr he, Bool.false_and, and_true]
    exact ht.2.2.symm

/-- The registered wall formulas for an odd-to-even left-half transition. -/
theorem leftHalf_even_bits (l x y : ℕ) (hx : x < 2^l) (hy : y < 2^(l+1)) :
    (grid (2*l+2)).vertical x y = (grid (2*l+1)).horizontal y (2*x) ∧
    (grid (2*l+2)).horizontal x y = (grid (2*l+1)).vertical y (2*x) ∧
    (grid (2*l+2)).horizontal x y = (grid (2*l+1)).vertical y (2*x+1) := by
  have h₂ : 2*x < 2^(l+1) := by rw [pow_succ']; omega
  have h₃ : 2*x+1 < 2^(l+1) := by rw [pow_succ']; omega
  have hn : 2*(l+1) = 2*l+2 := by omega
  have hv := (wallModel_even wallModel (l+1)).1 x y (lt_double hx) hy
  have hh := (wallModel_even wallModel (l+1)).2 x y (lt_double hx) hy
  rw [hn] at hv hh
  rw [hv, hh, (wallModel_odd wallModel l y (2*x) hy h₂).1,
    (wallModel_odd wallModel l y (2*x) hy h₂).2,
    (wallModel_odd wallModel l y (2*x+1) hy h₃).1]
  simpa using wallModel.transpose x y




end A328078.Geometry

end

section

namespace A328078.CellCount

open OMA.S_oeis_a328078
open A328078.Geometry

abbrev Cell (s : ℕ) := Fin s × Fin s

abbrev CanWest {s : ℕ} (g : Grid) (u : Cell s) : Prop :=
  0 < u.1.val ∧ g.vertical u.1 u.2 = false

abbrev CanSouth {s : ℕ} (g : Grid) (u : Cell s) : Prop :=
  0 < u.2.val ∧ g.horizontal u.1 u.2 = false

def west {s : ℕ} (u : Cell s) : Cell s := (⟨u.1.val - 1, by omega⟩, u.2)

def south {s : ℕ} (u : Cell s) : Cell s := (u.1, ⟨u.2.val - 1, by omega⟩)

def height {s : ℕ} (u : Cell s) : ℕ := u.1.val + u.2.val

private theorem height_west {s : ℕ} {u : Cell s} (hp : 0 < u.1.val) :
    height (west u) < height u := by
  simp only [height, west]
  omega

private theorem height_south {s : ℕ} {u : Cell s} (hp : 0 < u.2.val) :
    height (south u) < height u := by
  simp only [height, south]
  omega

/-- Follow west and south clear adjacencies until we reach a terminal cell. -/
def normalize {s : ℕ} (g : Grid) (u : Cell s) : Cell s :=
  if _hw : CanWest g u then normalize g (west u)
  else if _hs : CanSouth g u then normalize g (south u)
  else u
termination_by height u
decreasing_by
  · exact height_west _hw.1
  · exact height_south _hs.1

theorem normalize_west {s : ℕ} (g : Grid) (u : Cell s) (hw : CanWest g u) :
    normalize g u = normalize g (west u) := by
  rw [normalize, dif_pos hw]

/-- Local diamond: if both decreasing moves are open, the two incoming
    walls at the same vertex are clear as well. -/
theorem diamond {s : ℕ} {g : Grid} (hn : InteriorNoSink s g) (u : Cell s)
    (hw : CanWest g u) (hs : CanSouth g u) :
    CanSouth g (west u) ∧ CanWest g (south u) := by
  constructor
  · refine ⟨hs.1, ?_⟩
    change g.horizontal (u.1.val-1) u.2 = false
    cases h : g.horizontal (u.1.val-1) u.2
    · rfl
    · have hc := hn u.1 u.2 u.1.isLt u.2.isLt (Or.inr ⟨hw.1, h⟩)
      simp [hw.2, hs.2] at hc
  · refine ⟨hw.1, ?_⟩
    change g.vertical u.1 (u.2.val-1) = false
    cases h : g.vertical u.1 (u.2.val-1)
    · rfl
    · have hc := hn u.1 u.2 u.1.isLt u.2.isLt (Or.inl ⟨hs.1, h⟩)
      simp [hw.2, hs.2] at hc

/-- Any allowed south step preserves the normal form. -/
theorem normalize_south {s : ℕ} {g : Grid} (hn : InteriorNoSink s g) (u : Cell s)
    (hs : CanSouth g u) : normalize g u = normalize g (south u) := by
  suffices H : ∀ m : ℕ, ∀ v : Cell s, height v = m → CanSouth g v →
      normalize g v = normalize g (south v) by exact H (height u) u rfl hs
  intro m
  induction m using Nat.strong_induction_on with
  | h m ih =>
    intro v hv hs
    by_cases hw : CanWest g v
    · obtain ⟨hd₁, hd₂⟩ := diamond hn v hw hs
      calc
        normalize g v = normalize g (west v) := normalize_west g v hw
        _ = normalize g (south (west v)) := ih _ (hv ▸ height_west hw.1) _ rfl hd₁
        _ = normalize g (west (south v)) := rfl
        _ = normalize g (south v) := (normalize_west g (south v) hd₂).symm
    · rw [normalize, dif_neg hw, dif_pos hs]

abbrev Terminal {s : ℕ} (g : Grid) (u : Cell s) : Prop :=
  ¬CanWest g u ∧ ¬CanSouth g u

theorem normalize_terminal {s : ℕ} (g : Grid) (u : Cell s) (ht : Terminal g u) :
    normalize g u = u := by
  rw [normalize, dif_neg ht.1, dif_neg ht.2]

/-- The exact registered cell relation with the geometry parameter made explicit. -/
def cellGraph (s : ℕ) (g : Grid) : SimpleGraph (Cell s) :=
  SimpleGraph.fromRel fun u v =>
    ((v.1 : ℕ) = (u.1 : ℕ)+1 ∧ v.2 = u.2 ∧ g.vertical v.1 v.2 = false) ∨
    ((v.2 : ℕ) = (u.2 : ℕ)+1 ∧ v.1 = u.1 ∧ g.horizontal v.1 v.2 = false)

private theorem west_adj {s : ℕ} {g : Grid} {u : Cell s} (hw : CanWest g u) :
    (cellGraph s g).Adj (west u) u := by
  rw [cellGraph, SimpleGraph.fromRel_adj]
  have h₁ : (u.1.val-1)+1=u.1.val := by omega
  refine ⟨?_, Or.inl (Or.inl ⟨h₁.symm, rfl, hw.2⟩)⟩
  intro he
  have hval := congrArg (fun v : Cell s => v.1.val) he
  change u.1.val - 1 = u.1.val at hval
  omega

private theorem south_adj {s : ℕ} {g : Grid} {u : Cell s} (hs : CanSouth g u) :
    (cellGraph s g).Adj (south u) u := by
  rw [cellGraph, SimpleGraph.fromRel_adj]
  have h₁ : (u.2.val-1)+1=u.2.val := by omega
  refine ⟨?_, Or.inl (Or.inr ⟨h₁.symm, rfl, hs.2⟩)⟩
  intro he
  have hval := congrArg (fun v : Cell s => v.2.val) he
  change u.2.val - 1 = u.2.val at hval
  omega

/-- Reduction reaches a terminal cell of the original component. -/
theorem normalize_spec {s : ℕ} (g : Grid) (u : Cell s) :
    Terminal g (normalize g u) ∧ (cellGraph s g).Reachable u (normalize g u) := by
  suffices H : ∀ m : ℕ, ∀ v : Cell s, height v = m →
      Terminal g (normalize g v) ∧ (cellGraph s g).Reachable v (normalize g v) by
    exact H (height u) u rfl
  intro m
  induction m using Nat.strong_induction_on with
  | h m ih =>
    intro v hv
    by_cases hw : CanWest g v
    · rw [normalize_west g v hw]
      obtain ⟨ht, hr⟩ := ih _ (hv ▸ height_west hw.1) _ rfl
      exact ⟨ht, (west_adj hw).symm.reachable.trans hr⟩
    · by_cases hs : CanSouth g v
      · rw [normalize, dif_neg hw, dif_pos hs]
        obtain ⟨ht, hr⟩ := ih _ (hv ▸ height_south hs.1) _ rfl
        exact ⟨ht, (south_adj hs).symm.reachable.trans hr⟩
      · rw [normalize_terminal g v ⟨hw, hs⟩]
        exact ⟨⟨hw, hs⟩, SimpleGraph.Reachable.refl v⟩

private theorem normalize_forward {s : ℕ} {g : Grid} (hn : InteriorNoSink s g)
    (u v : Cell s)
    (he : ((v.1 : ℕ) = (u.1 : ℕ)+1 ∧ v.2 = u.2 ∧ g.vertical v.1 v.2 = false) ∨
      ((v.2 : ℕ) = (u.2 : ℕ)+1 ∧ v.1 = u.1 ∧ g.horizontal v.1 v.2 = false)) :
    normalize g u = normalize g v := by
  rcases he with ⟨hval, hsame, hwall⟩ | ⟨hval, hsame, hwall⟩
  · have h : west v = u := by
      apply Prod.ext
      · apply Fin.ext
        change v.1.val-1 = u.1.val
        omega
      · exact hsame
    have hw : CanWest g v := ⟨by omega, hwall⟩
    rw [normalize_west g v hw, h]
  · have h : south v = u := by
      apply Prod.ext
      · exact hsame
      · apply Fin.ext
        change v.2.val-1 = u.2.val
        omega
    have hs : CanSouth g v := ⟨by omega, hwall⟩
    rw [normalize_south hn v hs, h]

theorem normalize_adj {s : ℕ} {g : Grid} (hn : InteriorNoSink s g) {u v : Cell s}
    (ha : (cellGraph s g).Adj u v) : normalize g u = normalize g v := by
  rw [cellGraph, SimpleGraph.fromRel_adj] at ha
  rcases ha.2 with h | h
  · exact normalize_forward hn u v h
  · exact (normalize_forward hn v u h).symm

theorem normalize_reachable {s : ℕ} {g : Grid} (hn : InteriorNoSink s g) {u v : Cell s}
    (hr : (cellGraph s g).Reachable u v) : normalize g u = normalize g v := by
  obtain ⟨p⟩ := hr
  induction p with
  | nil => rfl
  | cons ha p ih => exact (normalize_adj hn ha).trans ih

/-- Each component has exactly one southwest terminal cell. -/
noncomputable def componentTerminalEquiv {s : ℕ} {g : Grid} (hn : InteriorNoSink s g) :
    (cellGraph s g).ConnectedComponent ≃ {u : Cell s // Terminal g u} where
  toFun := Quot.lift (fun u => ⟨normalize g u, (normalize_spec g u).1⟩) (by
    intro u v huv
    exact Subtype.ext (normalize_reachable hn huv))
  invFun := fun u => (cellGraph s g).connectedComponentMk u.val
  left_inv := by
    intro c
    obtain ⟨u, rfl⟩ := Quot.exists_rep c
    exact (SimpleGraph.ConnectedComponent.sound (normalize_spec g u).2).symm
  right_inv := by
    intro u
    exact Subtype.ext (normalize_terminal g u.val u.prop)

private theorem left_boundary (n : ℕ) (u : Cell (side n)) (hu : u.1.val = 0) :
    (grid n).vertical u.1 u.2 = true := by
  unfold grid
  apply passes_keep_vertical _ 0 _ _ _ (Nat.zero_le n)
  simp [passes, boundary, hu, u.2.isLt]

private theorem bottom_boundary (n : ℕ) (u : Cell (side n)) (hu : u.2.val = 0) :
    (grid n).horizontal u.1 u.2 = true := by
  unfold grid
  apply passes_keep_horizontal _ 0 _ _ _ (Nat.zero_le n)
  simp [passes, boundary, hu, u.1.isLt]

theorem terminal_iff_two_walls (n : ℕ) (u : Cell (side n)) :
    Terminal (grid n) u ↔ (grid n).vertical u.1 u.2 = true ∧
      (grid n).horizontal u.1 u.2 = true := by
  constructor
  · intro ht
    constructor
    · by_cases hu : u.1.val = 0
      · exact left_boundary n u hu
      · cases h : (grid n).vertical u.1 u.2
        · exact False.elim (ht.1 ⟨by omega, h⟩)
        · rfl
    · by_cases hu : u.2.val = 0
      · exact bottom_boundary n u hu
      · cases h : (grid n).horizontal u.1 u.2
        · exact False.elim (ht.2 ⟨by omega, h⟩)
        · rfl
  · intro h
    refine ⟨fun hw => ?_, fun hs => ?_⟩
    · have he : true = false := h.1.symm.trans hw.2
      cases he
    · have he : true = false := h.2.symm.trans hs.2
      cases he

/-- The exact registered component count is the count of cells whose left
    and bottom unit edges are both marked. No planar topology is needed. -/
theorem regions_eq_local_corner_count (n : ℕ) :
    a n = Nat.card {u : Cell (side n) //
      (grid n).vertical u.1 u.2 = true ∧ (grid n).horizontal u.1 u.2 = true} := by
  exact Nat.card_congr ((componentTerminalEquiv (grid_noSink n)).trans
    (Equiv.subtypeEquivRight (terminal_iff_two_walls n)))

theorem regions_eq_grid_sum (n : ℕ) :
    a n = ∑ u : Cell (side n), if (grid n).vertical u.1 u.2 = true ∧
      (grid n).horizontal u.1 u.2 = true then 1 else 0 := by
  rw [regions_eq_local_corner_count, Nat.card_eq_fintype_card,
    Fintype.card_subtype, Finset.sum_boole]
  rfl

/-- The exact even region count is the full two-wall weight of the binary transfer. -/
theorem regions_even_eq_wall_sum (l : ℕ) :
    a (2*l) = ∑ u : Cell (2^l), if wallModel.vertical u.1 u.2 = true ∧
      wallModel.horizontal u.1 u.2 = true then 1 else 0 := by
  rw [regions_eq_grid_sum, side_even]
  apply Finset.sum_congr rfl
  intro u _
  rw [(wallModel_even wallModel l).1 _ _ u.1.isLt u.2.isLt,
    (wallModel_even wallModel l).2 _ _ u.1.isLt u.2.isLt]

/-- In the odd region count only cells with even horizontal edge height contribute. -/
theorem regions_odd_eq_wall_sum (l : ℕ) :
    a (2*l+1) = ∑ u : Cell (2^(l+1)), if u.2.val % 2 = 0 ∧
      wallModel.vertical u.1 u.2 = true ∧ wallModel.horizontal u.1 u.2 = true then 1 else 0 := by
  rw [regions_eq_grid_sum, side_odd]
  apply Finset.sum_congr rfl
  intro u _
  obtain ⟨hv, hh⟩ := wallModel_odd wallModel l u.1 u.2 u.1.isLt u.2.isLt
  rw [hv, hh]
  simp [and_left_comm]



end A328078.CellCount

end

section

namespace A328078.Geometry

open OMA.S_oeis_a328078

private def OnUnit (i : ℕ) (t : ℝ) : Prop :=
  (i : ℝ) ≤ t ∧ t ≤ (i : ℝ) + 1

/-- A point of the drawing when coordinates are in lattice units. -/
private def RawPoint (g : Grid) (u v : ℝ) : Prop :=
  ∃ i j : ℕ,
    (g.vertical i j = true ∧ u = (i : ℝ) ∧ OnUnit j v) ∨
    (g.horizontal i j = true ∧ v = (j : ℝ) ∧ OnUnit i u)

private theorem onUnit_nonneg {i : ℕ} {t : ℝ} (h : OnUnit i t) : 0 ≤ t :=
  (Nat.cast_nonneg i).trans h.1

private theorem onUnit_le {i s : ℕ} {t : ℝ} (hi : i < s) (ht : OnUnit i t) :
    t ≤ (s : ℝ) := by
  have hs : (i : ℝ) + 1 ≤ s := by exact_mod_cast hi
  exact ht.2.trans hs

private theorem onUnit_cover (s : ℕ) (hs : 0 < s) (t : ℝ)
    (ht₀ : 0 ≤ t) (ht₁ : t ≤ (s : ℝ)) : ∃ i < s, OnUnit i t := by
  rcases ht₁.lt_or_eq with ht | he
  · refine ⟨⌊t⌋₊, ?_, Nat.floor_le ht₀, (Nat.lt_floor_add_one t).le⟩
    exact_mod_cast (Nat.floor_le ht₀).trans_lt ht
  · refine ⟨s - 1, by omega, ?_⟩
    have hi : ((s - 1 : ℕ) : ℝ) + 1 = s := by exact_mod_cast (show s - 1 + 1 = s by omega)
    unfold OnUnit
    rw [he]
    constructor <;> linarith

private theorem raw_bounds {s n : ℕ} {u v : ℝ} (h : RawPoint (passes s n) u v) :
    (0 ≤ u ∧ u ≤ (s : ℝ)) ∧ (0 ≤ v ∧ v ≤ (s : ℝ)) := by
  obtain ⟨i,j,hv | hh⟩ := h
  · obtain ⟨hmark, hu, hv⟩ := hv
    obtain ⟨hi, hj⟩ := passes_vertical_valid s n i j hmark
    exact ⟨⟨by rw [hu]; positivity, by rw [hu]; exact_mod_cast hi⟩,
      onUnit_nonneg hv, onUnit_le hj hv⟩
  · obtain ⟨hmark, hv, hu⟩ := hh
    obtain ⟨hi, hj⟩ := passes_horizontal_valid s n i j hmark
    exact ⟨⟨onUnit_nonneg hu, onUnit_le hi hu⟩,
      by rw [hv]; positivity, by rw [hv]; exact_mod_cast hj⟩

private theorem raw_right {s n : ℕ} (hs : 0 < s) {v : ℝ}
    (hv₀ : 0 ≤ v) (hv₁ : v ≤ (s : ℝ)) : RawPoint (passes s n) (s : ℝ) v := by
  obtain ⟨j,hj,hv⟩ := onUnit_cover s hs v hv₀ hv₁
  refine ⟨s,j,Or.inl ⟨?_,rfl,hv⟩⟩
  apply passes_keep_vertical s 0 n s j (Nat.zero_le _)
  simp [passes, boundary, hj]

private theorem raw_top {s n : ℕ} (hs : 0 < s) {u : ℝ}
    (hu₀ : 0 ≤ u) (hu₁ : u ≤ (s : ℝ)) : RawPoint (passes s n) u (s : ℝ) := by
  obtain ⟨i,hi,hu⟩ := onUnit_cover s hs u hu₀ hu₁
  refine ⟨i,s,Or.inr ⟨?_,rfl,hu⟩⟩
  apply passes_keep_horizontal s 0 n i s (Nat.zero_le _)
  simp [passes, boundary, hi]

private theorem raw_mid {s n : ℕ} (hs : 0 < s) (hn : 0 < n) {v : ℝ}
    (hv₀ : 0 ≤ v) (hv₁ : v ≤ ((2 * s : ℕ) : ℝ)) :
    RawPoint (passes (2*s) n) (s : ℝ) v := by
  have hs' : 0 < 2*s := by omega
  obtain ⟨j,hj,hv⟩ := onUnit_cover (2*s) hs' v hv₀ hv₁
  refine ⟨s,j,Or.inl ⟨?_,rfl,hv⟩⟩
  simpa only [show (2*s)/2 = s by omega] using
    passes_mid_vertical (2*s) n j hn (dvd_mul_right 2 s) hs' hj

private theorem half_onUnit {j : ℕ} {t : ℝ} (ht : OnUnit j t) :
    OnUnit (j/2) (t/2) := by
  have hj : (j : ℝ) = 2 * ((j/2 : ℕ) : ℝ) + ((j%2 : ℕ) : ℝ) := by
    exact_mod_cast (show j = 2*(j/2) + j%2 by omega)
  have hlow : (0 : ℝ) ≤ ((j%2 : ℕ) : ℝ) := Nat.cast_nonneg _
  have hhigh : ((j%2 : ℕ) : ℝ) ≤ 1 := by exact_mod_cast (show j%2 ≤ 1 by omega)
  obtain ⟨ht₀,ht₁⟩ := ht
  exact ⟨by linarith, by linarith⟩

private theorem unit_double_split {i : ℕ} {t : ℝ} (ht : OnUnit i (t/2)) :
    OnUnit (2*i) t ∨ OnUnit (2*i+1) t := by
  obtain ⟨ht₀,ht₁⟩ := ht
  by_cases hcut : t ≤ 2*(i : ℝ)+1
  · left
    unfold OnUnit
    push_cast
    exact ⟨by linarith, hcut⟩
  · right
    unfold OnUnit
    push_cast
    exact ⟨by linarith, by linarith⟩

private theorem half_cast_even {j : ℕ} (hj : j%2 = 0) :
    (j : ℝ)/2 = ((j/2 : ℕ) : ℝ) := by
  have h : (j : ℝ) = 2 * ((j/2 : ℕ) : ℝ) := by
    exact_mod_cast (show j = 2*(j/2) by omega)
  linarith

private theorem grid_bounds {n : ℕ} {u v : ℝ} (h : RawPoint (grid n) u v) :
    (0 ≤ u ∧ u ≤ (side n : ℝ)) ∧ (0 ≤ v ∧ v ≤ (side n : ℝ)) :=
  raw_bounds h

private theorem grid_right {n : ℕ} {v : ℝ} (hv₀ : 0 ≤ v) (hv₁ : v ≤ (side n : ℝ)) :
    RawPoint (grid n) (side n : ℝ) v :=
  raw_right (by unfold side; positivity) hv₀ hv₁

private theorem grid_top {n : ℕ} {u : ℝ} (hu₀ : 0 ≤ u) (hu₁ : u ≤ (side n : ℝ)) :
    RawPoint (grid n) u (side n : ℝ) :=
  raw_top (by unfold side; positivity) hu₀ hu₁

private theorem evenOdd_interior (l : ℕ) {a b : ℝ}
    (ha : a < (2^l : ℕ)) (hb : b < (2^(l+1) : ℕ)) :
    RawPoint (grid (2*l+1)) a b ↔ RawPoint (grid (2*l)) (b/2) a := by
  constructor
  · rintro ⟨i,j,hv | hh⟩
    · obtain ⟨hm, hai, hbj⟩ := hv
      have hi : i < 2^l := by exact_mod_cast hai ▸ ha
      have hj : j < 2^(l+1) := by exact_mod_cast hbj.1.trans_lt hb
      exact ⟨j/2,i,Or.inr ⟨(leftHalf_odd_bits l i j hi hj).1.symm.trans hm,
        hai, half_onUnit hbj⟩⟩
    · obtain ⟨hm, hbj, hai⟩ := hh
      have hi : i < 2^l := by exact_mod_cast hai.1.trans_lt ha
      have hj : j < 2^(l+1) := by exact_mod_cast hbj ▸ hb
      rw [(leftHalf_odd_bits l i j hi hj).2, Bool.and_eq_true] at hm
      exact ⟨j/2,i,Or.inl ⟨hm.2, hbj ▸ half_cast_even (beq_iff_eq.mp hm.1), hai⟩⟩
  · rintro ⟨i,j,hv | hh⟩
    · obtain ⟨hm, hbi, haj⟩ := hv
      have hiR : (i : ℝ) < (2^l : ℕ) := by
        push_cast at hb
        push_cast
        rw [pow_succ] at hb
        linarith
      have hi : i < 2^l := by exact_mod_cast hiR
      have hj : j < 2^l := by exact_mod_cast haj.1.trans_lt ha
      have hi₂ : 2*i < 2^(l+1) := by rw [pow_succ']; omega
      refine ⟨j,2*i,Or.inr ⟨?_,?_,haj⟩⟩
      · rw [(leftHalf_odd_bits l j (2*i) hj hi₂).2]
        simpa only [show (2*i)%2 = 0 by omega, show (2*i)/2 = i by omega,
          beq_self_eq_true, Bool.true_and] using hm
      · push_cast
        linarith
    · obtain ⟨hm, haj, hbi⟩ := hh
      have hiR : (i : ℝ) < (2^l : ℕ) := by
        have hbase : ((2^(l+1) : ℕ) : ℝ) = 2 * ((2^l : ℕ) : ℝ) := by
          rw [pow_succ']; push_cast; rfl
        rw [hbase] at hb
        linarith [hbi.1]
      have hi : i < 2^l := by exact_mod_cast hiR
      have hj : j < 2^l := by exact_mod_cast haj ▸ ha
      rcases unit_double_split hbi with h₀ | h₁
      · have hx : 2*i < 2^(l+1) := by rw [pow_succ']; omega
        refine ⟨j,2*i,Or.inl ⟨?_,haj,h₀⟩⟩
        rw [(leftHalf_odd_bits l j (2*i) hj hx).1, show (2*i)/2 = i by omega]
        exact hm
      · have hx : 2*i+1 < 2^(l+1) := by rw [pow_succ']; omega
        refine ⟨j,2*i+1,Or.inl ⟨?_,haj,h₁⟩⟩
        rw [(leftHalf_odd_bits l j (2*i+1) hj hx).1, show (2*i+1)/2 = i by omega]
        exact hm

private theorem oddEven_interior (l : ℕ) {a b : ℝ}
    (ha : a < (2^l : ℕ)) (hb : b < (2^(l+1) : ℕ)) :
    RawPoint (grid (2*l+2)) a b ↔ RawPoint (grid (2*l+1)) b (2*a) := by
  constructor
  · rintro ⟨i,j,hv | hh⟩
    · obtain ⟨hm, hai, hbj⟩ := hv
      have hi : i < 2^l := by exact_mod_cast hai ▸ ha
      have hj : j < 2^(l+1) := by exact_mod_cast hbj.1.trans_lt hb
      refine ⟨j,2*i,Or.inr ⟨(leftHalf_even_bits l i j hi hj).1.symm.trans hm,?_,hbj⟩⟩
      push_cast
      rw [hai]
    · obtain ⟨hm, hbj, hai⟩ := hh
      have hi : i < 2^l := by exact_mod_cast hai.1.trans_lt ha
      have hj : j < 2^(l+1) := by exact_mod_cast hbj ▸ hb
      have harg : OnUnit i ((2*a)/2) := by rwa [show 2*a/2=a by ring]
      rcases unit_double_split harg with h₀ | h₁
      · exact ⟨j,2*i,Or.inl ⟨(leftHalf_even_bits l i j hi hj).2.1.symm.trans hm,hbj,h₀⟩⟩
      · exact ⟨j,2*i+1,Or.inl ⟨(leftHalf_even_bits l i j hi hj).2.2.symm.trans hm,hbj,h₁⟩⟩
  · rintro ⟨i,j,hv | hh⟩
    · obtain ⟨hm, hbi, haj⟩ := hv
      have hhalf := half_onUnit haj
      have hra : OnUnit (j/2) a := by rwa [show 2*a/2=a by ring] at hhalf
      have hj : j/2 < 2^l := by exact_mod_cast hra.1.trans_lt ha
      have hi : i < 2^(l+1) := by exact_mod_cast hbi ▸ hb
      obtain h | h : j = 2*(j/2) ∨ j = 2*(j/2)+1 := by omega
      · exact ⟨j/2,i,Or.inr ⟨(leftHalf_even_bits l (j/2) i hj hi).2.1.trans
          (by rwa [← h]),hbi,hra⟩⟩
      · exact ⟨j/2,i,Or.inr ⟨(leftHalf_even_bits l (j/2) i hj hi).2.2.trans
          (by rwa [← h]),hbi,hra⟩⟩
    · obtain ⟨hm, haj, hbi⟩ := hh
      have hparity : j%2 = 0 := by
        have h := hm
        rw [grid_odd_horizontal, Bool.and_eq_true] at h
        exact beq_iff_eq.mp h.1
      have ha' : a = ((j/2 : ℕ) : ℝ) := by linarith [half_cast_even hparity]
      have hj : j/2 < 2^l := by exact_mod_cast ha' ▸ ha
      have hi : i < 2^(l+1) := by exact_mod_cast hbi.1.trans_lt hb
      exact ⟨j/2,i,Or.inl ⟨(leftHalf_even_bits l (j/2) i hj hi).1.trans
        (by rwa [show 2*(j/2) = j by omega]),ha',hbi⟩⟩

private theorem dyadic_cast (l : ℕ) :
    ((2^(l+1) : ℕ) : ℝ) = 2 * ((2^l : ℕ) : ℝ) := by
  rw [pow_succ']
  push_cast
  rfl

private theorem grid_mid {n l : ℕ} (hn : 0 < n) (hs : side n = 2^(l+1)) {b : ℝ}
    (hb₀ : 0 ≤ b) (hb₁ : b ≤ ((2^(l+1) : ℕ) : ℝ)) :
    RawPoint (grid n) ((2^l : ℕ) : ℝ) b := by
  rw [grid, hs, pow_succ']
  exact raw_mid (by positivity) hn hb₀ (by rw [← pow_succ']; exact hb₁)

private theorem evenOdd_raw (l : ℕ) (a b : ℝ) :
    (RawPoint (grid (2*l+1)) a b ∧ a ≤ ((2^l : ℕ) : ℝ)) ↔
      RawPoint (grid (2*l)) (b/2) a := by
  have hscale := dyadic_cast l
  constructor
  · rintro ⟨h,ha⟩
    have hbox := grid_bounds h
    rw [side_odd] at hbox
    obtain ⟨⟨ha₀,_⟩,⟨hb₀,hb⟩⟩ := hbox
    have hbhalf : b/2 ≤ ((2^l : ℕ) : ℝ) := by rw [hscale] at hb; linarith
    rcases ha.lt_or_eq with ha | ha
    · rcases hb.lt_or_eq with hb | hb
      · exact (evenOdd_interior l ha hb).mp h
      · rw [hb, hscale, show 2*((2^l : ℕ) : ℝ)/2 = ((2^l : ℕ) : ℝ) by ring,
          ← side_even l]
        exact grid_right ha₀ (by simpa only [side_even] using ha.le)
    · rw [ha, ← side_even l]
      exact grid_top (by linarith) (by simpa only [side_even] using hbhalf)
  · intro h
    have hbox := grid_bounds h
    rw [side_even] at hbox
    obtain ⟨⟨hbhalf₀,hbhalf⟩,⟨ha₀,ha⟩⟩ := hbox
    have hb : b ≤ ((2^(l+1) : ℕ) : ℝ) := by rw [hscale]; linarith
    refine ⟨?_, ha⟩
    rcases ha.lt_or_eq with ha | ha
    · rcases hb.lt_or_eq with hb | hb
      · exact (evenOdd_interior l ha hb).mpr h
      · rw [hb, ← side_odd l]
        exact grid_top ha₀ (by rw [side_odd, hscale]; linarith [ha.le, (show (0:ℝ) ≤ ((2^l : ℕ) : ℝ) by positivity)])
    · rw [ha]
      exact grid_mid (by omega) (side_odd l) (by linarith) hb

private theorem oddEven_raw (l : ℕ) (a b : ℝ) :
    (RawPoint (grid (2*l+2)) a b ∧ a ≤ ((2^l : ℕ) : ℝ)) ↔
      RawPoint (grid (2*l+1)) b (2*a) := by
  have hscale := dyadic_cast l
  constructor
  · rintro ⟨h,ha⟩
    have hbox := grid_bounds h
    rw [side_next_even] at hbox
    obtain ⟨⟨ha₀,_⟩,⟨hb₀,hb⟩⟩ := hbox
    have hda : 2*a ≤ ((2^(l+1) : ℕ) : ℝ) := by rw [hscale]; linarith
    rcases ha.lt_or_eq with ha | ha
    · rcases hb.lt_or_eq with hb | hb
      · exact (oddEven_interior l ha hb).mp h
      · rw [hb, ← side_odd l]
        exact grid_right (by linarith) (by simpa only [side_odd] using hda)
    · rw [ha, ← hscale, ← side_odd l]
      exact grid_top hb₀ (by simpa only [side_odd] using hb)
  · intro h
    have hbox := grid_bounds h
    rw [side_odd] at hbox
    obtain ⟨⟨hb₀,hb⟩,⟨hda₀,hda⟩⟩ := hbox
    have ha : a ≤ ((2^l : ℕ) : ℝ) := by rw [hscale] at hda; linarith
    refine ⟨?_,ha⟩
    rcases ha.lt_or_eq with ha | ha
    · rcases hb.lt_or_eq with hb | hb
      · exact (oddEven_interior l ha hb).mpr h
      · rw [hb, ← side_next_even l]
        exact grid_top (by linarith) (by rw [side_next_even, hscale]; linarith [ha.le, (show (0:ℝ) ≤ ((2^l : ℕ) : ℝ) by positivity)])
    · rw [ha]
      exact grid_mid (by omega) (side_next_even l) hb₀ hb

private theorem normalize_half (l : ℕ) (u : ℝ) :
    ((2^(l+1) : ℕ) : ℝ) * u ≤ ((2^l : ℕ) : ℝ) ↔ u ≤ 1/2 := by
  let s : ℝ := ((2^l : ℕ) : ℝ)
  have hs : 0 < s := by unfold s; positivity
  rw [dyadic_cast]
  change (2*s)*u ≤ s ↔ u ≤ 1/2
  calc
    (2*s)*u ≤ s ↔ s*(2*u) ≤ s*1 := by rw [mul_one, show 2*s*u = s*(2*u) by ring]
    _ ↔ 2*u ≤ 1 := mul_le_mul_iff_right₀ hs
    _ ↔ u ≤ 1/2 := by constructor <;> intro h <;> linarith

private theorem mem_image_swap (A : Set (ℝ × ℝ)) (q : ℝ × ℝ) :
    q ∈ (fun p : ℝ × ℝ => (p.2/2,p.1)) '' A ↔ (q.2,2*q.1) ∈ A := by
  constructor
  · rintro ⟨p,hp,hq⟩
    have he : p = (q.2,2*q.1) := by
      apply Prod.ext
      · exact congrArg Prod.snd hq
      · have hh := congrArg Prod.fst hq
        change p.2/2 = q.1 at hh
        change p.2 = 2*q.1
        linarith
    exact he ▸ hp
  · intro h
    refine ⟨(q.2,2*q.1),h,Prod.ext ?_ rfl⟩
    change 2*q.1/2 = q.1
    ring

/-- The registered normalized left-half equality, including all boundary points. -/
theorem leftHalf_drawing (n : ℕ) :
    drawing (n+1) ∩ {p | p.1 ≤ 1/2} =
      (fun p : ℝ × ℝ => (p.2/2,p.1)) '' drawing n := by
  ext q
  rw [Set.mem_inter_iff, mem_image_swap]
  change (RawPoint (grid (n+1)) ((side (n+1) : ℝ)*q.1) ((side (n+1) : ℝ)*q.2) ∧
    q.1 ≤ 1/2) ↔ RawPoint (grid n) ((side n : ℝ)*q.2) ((side n : ℝ)*(2*q.1))
  obtain ⟨l, hn | hn⟩ : ∃ l, n = 2*l ∨ n = 2*l+1 := ⟨n/2, by omega⟩
  · subst n
    rw [side_odd, side_even]
    have he₁ : ((2^(l+1) : ℕ) : ℝ)*q.2/2 = ((2^l : ℕ) : ℝ)*q.2 := by
      rw [dyadic_cast]
      ring
    have he₂ : ((2^(l+1) : ℕ) : ℝ)*q.1 = ((2^l : ℕ) : ℝ)*(2*q.1) := by
      rw [dyadic_cast]
      ring
    have h := evenOdd_raw l (((2^(l+1) : ℕ) : ℝ)*q.1) (((2^(l+1) : ℕ) : ℝ)*q.2)
    rw [normalize_half, he₁, he₂] at h
    have hleft : RawPoint (grid (2*l+1)) (((2^l : ℕ) : ℝ)*(2*q.1))
        (((2^(l+1) : ℕ) : ℝ)*q.2) =
      RawPoint (grid (2*l+1)) (((2^(l+1) : ℕ) : ℝ)*q.1)
        (((2^(l+1) : ℕ) : ℝ)*q.2) := by rw [← he₂]
    rw [hleft] at h
    exact h
  · subst n
    rw [side_next_even, side_odd]
    have he : 2*(((2^(l+1) : ℕ) : ℝ)*q.1) =
        ((2^(l+1) : ℕ) : ℝ)*(2*q.1) := by ring
    have h := oddEven_raw l (((2^(l+1) : ℕ) : ℝ)*q.1) (((2^(l+1) : ℕ) : ℝ)*q.2)
    rw [normalize_half, he] at h
    exact h

end A328078.Geometry

end

section

namespace A328078.DigitSum

open OMA.S_oeis_a328078
open A328078.Geometry A328078.CellCount

abbrev Digit := Fin 2
abbrev DigitPair := Digit × Digit
abbrev Point (l : ℕ) := Cell (2^l)

private theorem div2_lt_pow {i l : ℕ} (h : i < 2^(l+1)) : i/2 < 2^l := by
  rw [pow_succ'] at h
  omega

/-- Split the two coordinate values into their low digits and remaining values. -/
def pointPacking (l : ℕ) : DigitPair × Point l ≃ Point (l+1) where
  toFun p :=
    (⟨p.1.1.val + 2*p.2.1.val, by
        rw [pow_succ']
        have hp := p.1.1.isLt
        have hr := p.2.1.isLt
        omega⟩,
     ⟨p.1.2.val + 2*p.2.2.val, by
        rw [pow_succ']
        have hp := p.1.2.isLt
        have hr := p.2.2.isLt
        omega⟩)
  invFun p :=
    ((⟨p.1.val % 2, Nat.mod_lt _ (by decide)⟩, ⟨p.2.val % 2, Nat.mod_lt _ (by decide)⟩),
     (⟨p.1.val / 2, div2_lt_pow p.1.isLt⟩,
      ⟨p.2.val / 2, div2_lt_pow p.2.isLt⟩))
  left_inv p := by
    rcases p with ⟨⟨e, f⟩, ⟨x, y⟩⟩
    have he := e.isLt
    have hf := f.isLt
    apply Prod.ext <;> apply Prod.ext <;> apply Fin.ext <;> dsimp <;> omega
  right_inv p := by
    apply Prod.ext <;> apply Fin.ext <;> dsimp <;> omega

variable {R S : Type*}

private theorem sum_split [AddCommMonoid R] (l : ℕ) (f : Point (l+1) → R) :
    ∑ p, f p = ∑ d : DigitPair, ∑ q : Point l, f (pointPacking l (d,q)) := by
  rw [← Fintype.sum_prod_type']
  exact ((pointPacking l).sum_comp f).symm

/-- Read a fixed number of binary coordinate digits from least significant to most. -/
def playback (next : S → DigitPair → S) (weight : S → R) :
    ℕ → S → ℕ → ℕ → R
  | 0, state, _, _ => weight state
  | l+1, state, x, y =>
    playback next weight l
      (next state (⟨x%2, Nat.mod_lt _ (by decide)⟩, ⟨y%2, Nat.mod_lt _ (by decide)⟩))
      (x/2) (y/2)

private theorem playback_packed (next : S → DigitPair → S) (weight : S → R)
    (l : ℕ) (state : S) (d : DigitPair) (q : Point l) :
    playback next weight (l+1) state (pointPacking l (d,q)).1 (pointPacking l (d,q)).2 =
      playback next weight l (next state d) q.1 q.2 := by
  rcases d with ⟨e, f⟩
  have he := e.isLt
  have hf := f.isLt
  have hex : ((e.val+2*q.1.val)/2) = q.1.val := by omega
  have hfy : ((f.val+2*q.2.val)/2) = q.2.val := by omega
  have hem : ((e.val+2*q.1.val)%2) = e.val := by omega
  have hfm : ((f.val+2*q.2.val)%2) = f.val := by omega
  simp only [pointPacking, Equiv.coe_fn_mk, playback]
  rw [hex, hfy]
  have hD : ((⟨(e.val+2*q.1.val)%2, Nat.mod_lt _ (by decide)⟩ : Digit),
      (⟨(f.val+2*q.2.val)%2, Nat.mod_lt _ (by decide)⟩ : Digit)) = (e,f) :=
    Prod.ext (Fin.ext hem) (Fin.ext hfm)
  rw [hD]

/-- Repeatedly apply the four digit transitions and add their weights. -/
def transfer [AddCommMonoid R] (next : S → DigitPair → S) (weight : S → R) :
    ℕ → S → R
  | 0, state => weight state
  | l+1, state => ∑ d : DigitPair, transfer next weight l (next state d)

/-- The operator on endpoint weights used by the finite transfer matrix. -/
def oneStep [AddCommMonoid R] (next : S → DigitPair → S) (w : S → R) : S → R :=
  fun state => ∑ d : DigitPair, w (next state d)

theorem oneStep_four [AddCommMonoid R] (next : S → DigitPair → S)
    (w : S → R) (s : S) :
    oneStep next w s = w (next s (0,0)) + w (next s (0,1)) +
      w (next s (1,0)) + w (next s (1,1)) := by
  simp [oneStep, Fintype.sum_prod_type, Fin.sum_univ_two, add_assoc]

theorem transfer_eq_iterate [AddCommMonoid R] (next : S → DigitPair → S)
    (weight : S → R) (l : ℕ) : transfer next weight l = (oneStep next)^[l] weight := by
  induction l with
  | zero => rfl
  | succ l ih =>
    rw [Function.iterate_succ_apply', ← ih]
    rfl

theorem full_digit_sum [AddCommMonoid R] (next : S → DigitPair → S) (weight : S → R)
    (l : ℕ) (state : S) :
    ∑ p : Point l, playback next weight l state p.1 p.2 = transfer next weight l state := by
  induction l generalizing state with
  | zero => simp [Point, Cell, playback, transfer]
  | succ l ih =>
    rw [sum_split l]
    simp_rw [playback_packed, ih]
    rfl

theorem even_y_digit_sum [AddCommMonoid R] (next : S → DigitPair → S) (weight : S → R)
    (l : ℕ) (state : S) :
    ∑ p : Point (l+1), (if p.2.val%2=0 then
      playback next weight (l+1) state p.1 p.2 else 0) =
      ∑ e : Digit, transfer next weight l (next state (e, 0)) := by
  rw [sum_split l]
  have h (d : DigitPair) (q : Point l) :
      (if (pointPacking l (d,q)).2.val%2=0 then
          playback next weight (l+1) state (pointPacking l (d,q)).1 (pointPacking l (d,q)).2
        else 0) = if d.2 = 0 then playback next weight l (next state d) q.1 q.2 else 0 := by
    rw [playback_packed]
    have hd := d.2.isLt
    have he : (pointPacking l (d,q)).2.val%2=0 ↔ d.2=0 := by
      change (d.2.val+2*q.2.val)%2=0 ↔ d.2=0
      rw [Fin.ext_iff]
      omega
    simp only [he]
  simp_rw [h]
  rw [Fintype.sum_prod_type]
  simp [Fin.sum_univ_two, full_digit_sum]

/-- A local binary transition identity determines the semantics of every
    finite playback, including the all-zero coordinates after its last digit. -/
theorem playback_eq_meaning (next : S → DigitPair → S) (weight : S → R)
    (meaning : S → ℕ → ℕ → R)
    (h0 : ∀ state, meaning state 0 0 = weight state)
    (hstep : ∀ state (d : DigitPair) x y, meaning state (d.1.val+2*x) (d.2.val+2*y) =
      meaning (next state d) x y)
    (l : ℕ) (state : S) (x y : ℕ) (hx : x < 2^l) (hy : y < 2^l) :
    playback next weight l state x y = meaning state x y := by
  induction l generalizing state x y with
  | zero =>
    have hx0 : x=0 := by simpa using hx
    have hy0 : y=0 := by simpa using hy
    subst x
    subst y
    exact (h0 state).symm
  | succ l ih =>
    rw [playback, ih _ _ _ (div2_lt_pow hx) (div2_lt_pow hy)]
    have hh := hstep state (⟨x%2, Nat.mod_lt _ (by decide)⟩, ⟨y%2, Nat.mod_lt _ (by decide)⟩)
      (x/2) (y/2)
    change meaning state (x%2+2*(x/2)) (y%2+2*(y/2)) = _ at hh
    rw [Nat.mod_add_div, Nat.mod_add_div] at hh
    exact hh.symm

/-- Exact transfer formulas for the registered region counts once the particular
    transition's wall semantics have been proved. -/
theorem registered_of_playback (next : S → DigitPair → S) (weight : S → ℕ) (start : S)
    (hWall : ∀ l (p : Point l), playback next weight l start p.1 p.2 =
      if wallModel.vertical p.1 p.2 = true ∧ wallModel.horizontal p.1 p.2 = true
        then 1 else 0) :
    (∀ l, a (2*l) = transfer next weight l start) ∧
    (∀ l, a (2*l+1) = ∑ e : Digit, transfer next weight l (next start (e,0))) := by
  constructor
  · intro l
    rw [regions_even_eq_wall_sum, ← full_digit_sum next weight l start]
    simp_rw [hWall]
  · intro l
    rw [regions_odd_eq_wall_sum, ← even_y_digit_sum next weight l start]
    simp_rw [hWall]
    apply Finset.sum_congr rfl
    intro u _
    split <;> simp_all


end A328078.DigitSum

end

section

namespace A328078.Cartier

open MvPowerSeries

variable {σ R : Type*} [CommRing R]

/-- Halve each coordinate of an exponent, rounding down. -/
noncomputable def half (m : σ →₀ ℕ) : σ →₀ ℕ :=
  m.mapRange (· / 2) rfl

@[simp] theorem half_apply (m : σ →₀ ℕ) (i : σ) : half m i = m i / 2 := rfl

def HasDigits (m d : σ →₀ ℕ) : Prop := ∀ i, m i % 2 = d i

/-- Apply a Cartier digit filter to one monomial. -/
noncomputable def down (d m : σ →₀ ℕ) (a : R) : MvPowerSeries σ R := by
  classical
  exact if HasDigits m d then monomial (half m) a else 0

private theorem pack_apply (n d : σ →₀ ℕ) (i : σ) :
    (2 • n + d) i = 2 * n i + d i := by
  rw [Finsupp.add_apply, Finsupp.smul_apply, nsmul_eq_mul]
  rfl

private lemma bound_iff {m n d : σ →₀ ℕ} (hm : HasDigits m d) :
    m ≤ 2 • n + d ↔ half m ≤ n := by
  constructor <;> intro h i
  · have hi := h i
    rw [pack_apply] at hi
    have he := hm i
    simp only [half_apply]
    omega
  · have hi := h i
    rw [pack_apply]
    have he := hm i
    simp only [half_apply] at hi
    omega

/-- Taking binary digits commutes with multiplying by a monomial and then
    expanding the other factor at double exponents. -/
theorem coeff_down_monomial (F : MvPowerSeries σ R) (m n d : σ →₀ ℕ) (a : R)
    (hd : ∀ i, d i < 2) :
    coeff (2 • n+d) (monomial m a * expand 2 (by decide) F) =
      coeff n (down d m a * F) := by
  classical
  by_cases h : HasDigits m d
  · unfold down
    rw [if_pos h, coeff_monomial_mul, coeff_monomial_mul]
    simp only [bound_iff h]
    split
    · have hm : (2 • n+d)-m = 2 • (n-half m) := by
        ext i
        rw [Finsupp.tsub_apply, pack_apply, Finsupp.smul_apply, Finsupp.tsub_apply,
          half_apply, nsmul_eq_mul]
        have he := h i
        norm_num
        omega
      rw [hm, coeff_expand_smul]
    · rfl
  · unfold down
    rw [if_neg h, zero_mul, map_zero, coeff_monomial_mul]
    split
    · rename_i hw
      simp only [HasDigits, not_forall] at h
      obtain ⟨i, hi⟩ := h
      have he : ¬2 ∣ ((2 • n+d)-m) i := by
        intro hDiv
        rw [Finsupp.tsub_apply, pack_apply] at hDiv
        have hle := hw i
        rw [pack_apply] at hle
        have hdi := hd i
        omega
      rw [coeff_expand_of_not_dvd _ _ _ he, mul_zero]
    · rfl

/-- A whole finite row of monomials obeys the same digit-decimation law. -/
theorem coeff_down_sum {ι : Type*} (s : Finset ι) (F : MvPowerSeries σ R)
    (m : ι → σ →₀ ℕ) (a : ι → R) (n d : σ →₀ ℕ) (hd : ∀ i, d i < 2) :
    coeff (2 • n+d) ((∑ i ∈ s, monomial (m i) (a i)) * expand 2 (by decide) F) =
      coeff n ((∑ i ∈ s, down d (m i) (a i)) * F) := by
  classical
  simp only [Finset.sum_mul, map_sum, coeff_down_monomial _ _ _ _ _ hd]

/-- Delete polynomial monomials with different low digits and halve the rest. -/
noncomputable def downPolynomial (d : σ →₀ ℕ) (P : MvPolynomial σ R) : MvPolynomial σ R := by
  classical
  exact ∑ m ∈ P.support,
    if HasDigits m d then MvPolynomial.monomial (half m) (P.coeff m) else 0

theorem coe_downPolynomial (d : σ →₀ ℕ) (P : MvPolynomial σ R) :
    (downPolynomial d P : MvPowerSeries σ R) = ∑ m ∈ P.support, down d m (P.coeff m) := by
  classical
  unfold downPolynomial
  change MvPolynomial.coeToMvPowerSeries.ringHom (∑ m ∈ P.support, _) = _
  rw [map_sum]
  apply Finset.sum_congr rfl
  intro m hm
  unfold down
  split_ifs <;> simp

private theorem as_monomial_sum (P : MvPolynomial σ R) :
    (P : MvPowerSeries σ R) = ∑ m ∈ P.support, monomial m (P.coeff m) := by
  classical
  calc
    _ = (↑(∑ m ∈ P.support, MvPolynomial.monomial m (P.coeff m)) : MvPowerSeries σ R) :=
      congrArg (MvPolynomial.coeToMvPowerSeries.ringHom (σ := σ) (R := R)) P.as_sum
    _ = _ := by
      change MvPolynomial.coeToMvPowerSeries.ringHom (∑ m ∈ P.support, _) = _
      rw [map_sum]
      simp only [MvPolynomial.coeToMvPowerSeries.ringHom_apply, MvPolynomial.coe_monomial]

theorem coeff_down_polynomial (F : MvPowerSeries σ R) (P : MvPolynomial σ R)
    (n d : σ →₀ ℕ) (hd : ∀ i, d i < 2) :
    coeff (2 • n+d) ((P : MvPowerSeries σ R) * expand 2 (by decide) F) =
      coeff n ((downPolynomial d P : MvPowerSeries σ R) * F) := by
  rw [coe_downPolynomial]
  nth_rw 1 [as_monomial_sum P]
  exact coeff_down_sum P.support F id P.coeff n d hd

theorem downPolynomial_coeff (P : MvPolynomial σ R) (n d : σ →₀ ℕ) (hd : ∀ i, d i < 2) :
    (downPolynomial d P).coeff n = P.coeff (2 • n+d) := by
  simpa using (coeff_down_polynomial (1 : MvPowerSeries σ R) P n d hd).symm

theorem downPolynomial_add (P Q : MvPolynomial σ R) (d : σ →₀ ℕ) (hd : ∀ i, d i < 2) :
    downPolynomial d (P+Q) = downPolynomial d P + downPolynomial d Q := by
  ext n
  simp only [MvPolynomial.coeff_add, downPolynomial_coeff _ _ _ hd]

theorem downPolynomial_zero (d : σ →₀ ℕ) :
    downPolynomial d (0 : MvPolynomial σ R) = 0 := by
  classical simp [downPolynomial]

theorem downPolynomial_monomial (m d : σ →₀ ℕ) (a : R) :
    downPolynomial d (MvPolynomial.monomial m a) =
      @ite _ (HasDigits m d) (Classical.propDecidable _) (MvPolynomial.monomial (half m) a) 0 := by
  classical
  by_cases ha : a=0
  · subst a
    simp [downPolynomial_zero]
  · simp [downPolynomial, MvPolynomial.support_monomial, ha]

/-- The general two-state polynomial Cartier identity used by the gasket. -/
theorem coeff_state_transition
    (F G : MvPowerSeries σ R)
    (m00 m01 m10 m11 P Q : MvPolynomial σ R)
    (hF : F = (↑m00 : MvPowerSeries σ R) * expand 2 (by decide) F + (↑m01 : MvPowerSeries σ R) * expand 2 (by decide) G)
    (hG : G = (↑m10 : MvPowerSeries σ R) * expand 2 (by decide) F + (↑m11 : MvPowerSeries σ R) * expand 2 (by decide) G)
    (n d : σ →₀ ℕ) (hd : ∀ i, d i < 2) :
    coeff (2 • n+d) ((P : MvPowerSeries σ R) * F + (Q : MvPowerSeries σ R) * G) =
      coeff n ((downPolynomial d (P*m00+Q*m10) : MvPowerSeries σ R) * F +
        (downPolynomial d (P*m01+Q*m11) : MvPowerSeries σ R) * G) := by
  calc
    _ = coeff (2 • n+d)
        ((P : MvPowerSeries σ R) * ((↑m00 : MvPowerSeries σ R) * expand 2 (by decide) F + (↑m01 : MvPowerSeries σ R) * expand 2 (by decide) G) +
         (Q : MvPowerSeries σ R) * ((↑m10 : MvPowerSeries σ R) * expand 2 (by decide) F + (↑m11 : MvPowerSeries σ R) * expand 2 (by decide) G)) :=
      congrArg₂ (fun f g => coeff (2 • n+d) ((P : MvPowerSeries σ R) * f + (Q : MvPowerSeries σ R) * g))
        hF hG
    _ = coeff (2 • n+d)
        (((P*m00+Q*m10 : MvPolynomial σ R) : MvPowerSeries σ R) * expand 2 (by decide) F +
         ((P*m01+Q*m11 : MvPolynomial σ R) : MvPowerSeries σ R) * expand 2 (by decide) G) := by
      congr 1
      simp only [MvPolynomial.coe_add, MvPolynomial.coe_mul]
      ring
    _ = _ := by simp only [map_add, coeff_down_polynomial _ _ _ _ hd]



end A328078.Cartier

end

section

namespace A328078.Sparse

open A328078.Cartier

abbrev Term := ℕ × ℕ
abbrev Raw := List Term
abbrev Poly := MvPolynomial (Fin 2) (ZMod 2)

noncomputable def exp (m : Term) : Fin 2 →₀ ℕ :=
  Finsupp.single 0 m.1 + Finsupp.single 1 m.2

@[simp] theorem exp_zero (m : Term) : exp m 0 = m.1 := by simp [exp]
@[simp] theorem exp_one (m : Term) : exp m 1 = m.2 := by simp [exp]

theorem exp_add (m n : Term) : exp (m.1+n.1,m.2+n.2) = exp m+exp n := by
  ext i
  fin_cases i <;> simp

theorem exp_half (m : Term) : exp (m.1/2,m.2/2) = half (exp m) := by
  ext i
  fin_cases i <;> simp

theorem exp_digits (m d : Term) :
    HasDigits (exp m) (exp d) ↔ m.1%2=d.1 ∧ m.2%2=d.2 := by
  constructor
  · intro h
    exact ⟨by simpa using h 0, by simpa using h 1⟩
  · rintro ⟨h₀,h₁⟩ i
    fin_cases i <;> simpa using ‹_›

theorem exp_digit_bound (d : Term) (h₀ : d.1<2) (h₁ : d.2<2) (i : Fin 2) : exp d i < 2 := by
  fin_cases i
  · change exp d 0 < 2
    rw [exp_zero]
    exact h₀
  · change exp d 1 < 2
    rw [exp_one]
    exact h₁

/-- Sum the monomials of the list over F₂, so repetitions cancel in pairs. -/
noncomputable def meaning (A : Raw) : Poly :=
  (A.map fun m => MvPolynomial.monomial (exp m) 1).sum

@[simp] theorem meaning_nil : meaning [] = 0 := rfl

@[simp] theorem meaning_cons (m : Term) (A : Raw) :
    meaning (m::A) = MvPolynomial.monomial (exp m) 1 + meaning A := rfl

@[simp] theorem meaning_append (A B : Raw) : meaning (A++B) = meaning A+meaning B := by
  simp [meaning, List.sum_append]

def scale (m : Term) (A : Raw) : Raw :=
  A.map fun t => (m.1+t.1,m.2+t.2)

def multiply (A B : Raw) : Raw :=
  A.flatMap fun m => scale m B

def shrink (d : Term) (A : Raw) : Raw :=
  A.filterMap fun m => if m.1%2=d.1 ∧ m.2%2=d.2 then some (m.1/2,m.2/2) else none

private theorem meaning_scale (m : Term) (A : Raw) :
    meaning (scale m A) = MvPolynomial.monomial (exp m) 1 * meaning A := by
  induction A with
  | nil => simp [scale]
  | cons u A ih =>
    change meaning ((m.1+u.1,m.2+u.2)::scale m A) = _
    rw [meaning_cons, meaning_cons, ih, mul_add, exp_add, MvPolynomial.monomial_mul, one_mul]

theorem meaning_multiply (A B : Raw) : meaning (multiply A B) = meaning A * meaning B := by
  induction A with
  | nil => simp [multiply]
  | cons m A ih =>
    change meaning (scale m B ++ multiply A B) = _
    rw [meaning_append, meaning_scale, ih, meaning_cons, add_mul]

theorem meaning_shrink (d : Term) (h₀ : d.1<2) (h₁ : d.2<2) (A : Raw) :
    meaning (shrink d A) = downPolynomial (exp d) (meaning A) := by
  classical
  induction A with
  | nil => simp [shrink, downPolynomial_zero]
  | cons m A ih =>
    rw [meaning_cons, downPolynomial_add _ _ _ (exp_digit_bound d h₀ h₁),
      downPolynomial_monomial, exp_digits]
    by_cases h : m.1%2=d.1 ∧ m.2%2=d.2
    · rw [if_pos h]
      simp only [shrink, List.filterMap_cons, if_pos h]
      change meaning ((m.1/2,m.2/2)::shrink d A) = _
      rw [meaning_cons, exp_half, ih]
    · rw [if_neg h, zero_add]
      simp only [shrink, List.filterMap_cons, if_neg h]
      exact ih

/-- Toggle a term, using its presence or absence in the current list. -/
def toggle (m : Term) (A : Raw) : Raw :=
  if m ∈ A then A.erase m else m::A

private theorem meaning_erase (m : Term) (A : Raw) (hm : m ∈ A) :
    MvPolynomial.monomial (exp m) (1 : ZMod 2) + meaning (A.erase m) = meaning A := by
  induction A with
  | nil => simp at hm
  | cons u A ih =>
    by_cases hu : m=u
    · subst u
      simp
    · have hr : m ∈ A := by simpa [hu] using hm
      have hq : ¬(u == m) := fun he => hu (beq_iff_eq.mp he).symm
      rw [List.erase_cons_tail hq, meaning_cons, meaning_cons, ← ih hr]
      ac_rfl

theorem meaning_toggle (m : Term) (A : Raw) :
    meaning (toggle m A) = meaning (m::A) := by
  unfold toggle
  split_ifs with hm
  · rw [meaning_cons, ← meaning_erase m A hm, ← add_assoc, ← map_add]
    have h : (1 : ZMod 2) + 1 = 0 := by decide
    rw [h, map_zero, zero_add]
  · rfl

private def insertSorted (a : Term) : Raw → Raw
  | [] => [a]
  | b::A =>
    if a.1 < b.1 ∨ a.1=b.1 ∧ a.2≤b.2 then a::b::A
    else b::insertSorted a A

private theorem meaning_insertSorted (a : Term) (A : Raw) :
    meaning (insertSorted a A) = meaning (a::A) := by
  induction A with
  | nil => rfl
  | cons b A ih =>
    rw [insertSorted]
    split
    · rfl
    · rw [meaning_cons, ih]
      simp only [meaning_cons]
      ac_rfl

/-- Canonicalize a polynomial list by parity, then sort it lexicographically. -/
def canonical (A : Raw) : Raw :=
  (A.foldr toggle []).foldr insertSorted []

theorem meaning_canonical (A : Raw) : meaning (canonical A) = meaning A := by
  have ht : meaning (A.foldr toggle []) = meaning A := by
    induction A with
    | nil => rfl
    | cons m A ih =>
      simp [List.foldr, meaning_toggle, ih]
  have hs (B : Raw) : meaning (B.foldr insertSorted []) = meaning B := by
    induction B with
    | nil => rfl
    | cons m B ih => simp [List.foldr, meaning_insertSorted, ih]
  exact (hs _).trans ht


end A328078.Sparse

namespace A328078.Sparse

open A328078.Cartier
open MvPowerSeries

abbrev Row := Raw × Raw
abbrev Labels := Row × Row

def m00 : Raw := [(0,0),(0,1),(0,2),(0,3),(1,0),(1,1),(1,2),(1,3)]
def m01 : Raw := [(1,0),(1,1),(2,0),(2,1)]
def m10 : Raw := [(0,1),(0,3)]
def m11 : Raw := [(0,0),(0,2),(1,1),(2,0),(2,2)]
def q : Raw := [(0,0),(0,2),(1,0),(1,2)]

noncomputable abbrev X : Poly := MvPolynomial.X 0
noncomputable abbrev Y : Poly := MvPolynomial.X 1

private theorem monomial_xy (m : Term) :
    (MvPolynomial.monomial (exp m) 1 : Poly) = X^m.1 * Y^m.2 := by
  unfold exp
  rw [MvPolynomial.monomial_add_single, ← MvPolynomial.X_pow_eq_monomial]

private theorem one_plus_square (A : Poly) : (1+A)^2 = 1+A^2 := by
  have htwo : (2 : Poly) = 0 := CharP.cast_eq_zero Poly 2
  rw [add_sq, htwo]
  simp

theorem meaning_q : meaning q = (1+X)*(1+Y)^2 := by
  rw [one_plus_square]
  simp [q, monomial_xy]
  ring

theorem meaning_m00 : meaning m00 = (1+X)*(1+Y)^3 := by
  rw [show (3 : ℕ) = 2+1 from rfl, pow_succ, one_plus_square]
  simp [m00, monomial_xy]
  ring

theorem meaning_m01 : meaning m01 = X*(1+X)*(1+Y) := by
  simp [m01, monomial_xy]
  ring

theorem meaning_m10 : meaning m10 = Y*(1+Y)^2 := by
  rw [one_plus_square]
  simp [m10, monomial_xy]
  ring

theorem meaning_m11 : meaning m11 = (1+X)^2*(1+Y)^2 + X*Y := by
  rw [one_plus_square, one_plus_square]
  simp [m11, monomial_xy]
  ring

/-- Executable form of a polynomial row transition. -/
def stepRow (d : Term) (r : Row) : Row :=
  (canonical (shrink d (multiply r.1 m00 ++ multiply r.2 m10)),
   canonical (shrink d (multiply r.1 m01 ++ multiply r.2 m11)))

def stepLabels (d : Term) (p : Labels) : Labels := (stepRow d p.1, stepRow d p.2)

theorem stepRow_first (d : Term) (h₀ : d.1<2) (h₁ : d.2<2) (r : Row) :
    meaning (stepRow d r).1 =
      downPolynomial (exp d) (meaning r.1 * meaning m00 + meaning r.2 * meaning m10) := by
  simp [stepRow, meaning_canonical, meaning_shrink d h₀ h₁, meaning_multiply]

theorem stepRow_second (d : Term) (h₀ : d.1<2) (h₁ : d.2<2) (r : Row) :
    meaning (stepRow d r).2 =
      downPolynomial (exp d) (meaning r.1 * meaning m01 + meaning r.2 * meaning m11) := by
  simp [stepRow, meaning_canonical, meaning_shrink d h₀ h₁, meaning_multiply]

abbrev Series := MvPowerSeries (Fin 2) (ZMod 2)

noncomputable def rowValue (F G : Series) (r : Row) (x y : ℕ) : ZMod 2 :=
  coeff (exp (x,y)) ((meaning r.1 : Series) * F + (meaning r.2 : Series) * G)

theorem rowValue_step (F G : Series) (r : Row) (d : Term) (x y : ℕ)
    (h₀ : d.1<2) (h₁ : d.2<2)
    (hF : F = (meaning m00 : Series) * expand 2 (by decide) F +
      (meaning m01 : Series) * expand 2 (by decide) G)
    (hG : G = (meaning m10 : Series) * expand 2 (by decide) F +
      (meaning m11 : Series) * expand 2 (by decide) G) :
    rowValue F G r (d.1+2*x) (d.2+2*y) = rowValue F G (stepRow d r) x y := by
  have hd : exp (d.1+2*x,d.2+2*y) = 2 • exp (x,y) + exp d := by
    ext i
    fin_cases i <;> simp [nsmul_eq_mul, add_comm]
  unfold rowValue
  rw [hd, stepRow_first d h₀ h₁, stepRow_second d h₀ h₁]
  exact coeff_state_transition F G _ _ _ _ _ _ hF hG _ _ (exp_digit_bound d h₀ h₁)

def rawConst (A : Raw) : ZMod 2 := (A.count (0,0) : ℕ)

def rowConst (r : Row) : ZMod 2 := rawConst r.1 + rawConst r.2

def weight (p : Labels) : ℕ := if rowConst p.1 = 1 ∧ rowConst p.2 = 1 then 1 else 0

private theorem exp_eq_zero (m : Term) : exp m = 0 ↔ m = (0,0) := by
  constructor
  · intro h
    apply Prod.ext
    · simpa using congrFun (congrArg DFunLike.coe h) 0
    · simpa using congrFun (congrArg DFunLike.coe h) 1
  · rintro rfl
    simp [exp]

theorem rawConst_eq (A : Raw) : (meaning A).coeff 0 = rawConst A := by
  classical
  induction A with
  | nil => simp [rawConst]
  | cons m A ih =>
    rw [meaning_cons, MvPolynomial.coeff_add, MvPolynomial.coeff_monomial, ih]
    simp only [exp_eq_zero]
    by_cases h : m=(0,0)
    · subst m
      simp [rawConst, add_comm]
    · simp [rawConst, h]

theorem rowValue_constant (F G : Series) (r : Row)
    (hF : constantCoeff F = 1) (hG : constantCoeff G = 1) :
    rowValue F G r 0 0 = rowConst r := by
  simp only [rowValue, (exp_eq_zero (0,0)).mpr rfl, coeff_zero_eq_constantCoeff,
    map_add, map_mul, hF, hG, mul_one, rowConst]
  rw [← coeff_zero_eq_constantCoeff]
  change (meaning r.1).coeff 0 + (meaning r.2).coeff 0 = _
  rw [rawConst_eq, rawConst_eq]


end A328078.Sparse

end

section

namespace A328078.Compatibility

open A328078.Sparse
open ConantCompact

def label (i : State) : Labels :=
  if i.val < 307 then
    if i.val < 153 then
      if i.val < 76 then
        if i.val < 38 then
          if i.val < 19 then
            if i.val < 9 then
              if i.val < 4 then
                if i.val < 2 then
                  if i.val < 1 then
                    (([(0, 0), (0, 2), (1, 0), (1, 2)], []), ([], [(0, 0), (0, 2), (1, 0), (1, 2)]))
                  else
                    (([(0, 0), (0, 2), (1, 0), (1, 2)], []), ([(0, 0), (0, 2)], [(1, 0), (1, 1)]))
                else
                  if i.val < 3 then
                    (([], [(0, 0), (0, 1), (1, 0), (1, 1)]), ([], [(0, 0), (0, 2), (1, 0), (1, 2)]))
                  else
                    (([], [(0, 0), (0, 1), (1, 0), (1, 1)]), ([(0, 0), (0, 2)], [(0, 0), (0, 1)]))
              else
                if i.val < 6 then
                  if i.val < 5 then
                    (([(0, 0), (0, 2), (1, 0), (1, 2)], []), ([(0, 0), (0, 2)], [(1, 0)]))
                  else
                    (([(0, 0), (0, 2), (1, 0), (1, 2)], []), ([(0, 0), (0, 2)], [(1, 1)]))
                else
                  if i.val < 7 then
                    (([], [(0, 0), (0, 1), (1, 0), (1, 1)]), ([(0, 0), (0, 1)], [(1, 0), (1, 1)]))
                  else
                    if i.val < 8 then
                      (([], [(0, 0), (0, 1), (1, 0), (1, 1)]), ([(0, 1), (0, 2)], [(1, 0), (1, 1)]))
                    else
                      (([(0, 1), (0, 2)], [(0, 0), (0, 1), (1, 0)]), ([], [(0, 0), (0, 2), (1, 0), (1, 2)]))
            else
              if i.val < 14 then
                if i.val < 11 then
                  if i.val < 10 then
                    (([(0, 0), (0, 1)], [(0, 0), (0, 1), (1, 1)]), ([(0, 0), (0, 2)], [(1, 0), (1, 1)]))
                  else
                    (([(0, 1), (0, 2)], [(0, 0), (1, 0), (1, 1)]), ([], [(0, 0), (0, 2), (1, 0), (1, 2)]))
                else
                  if i.val < 12 then
                    (([(0, 0), (0, 1)], [(0, 1), (1, 0), (1, 1)]), ([(0, 0), (0, 2)], [(0, 0), (0, 1)]))
                  else
                    if i.val < 13 then
                      (([(0, 1), (0, 2)], [(0, 0), (0, 1), (1, 0)]), ([(0, 0), (0, 1)], [(0, 0), (0, 1)]))
                    else
                      (([(0, 0), (0, 1)], [(0, 0), (0, 1), (1, 1)]), ([(0, 1), (0, 2)], [(0, 0), (0, 1)]))
              else
                if i.val < 16 then
                  if i.val < 15 then
                    (([(0, 1), (0, 2)], [(0, 0), (1, 0), (1, 1)]), ([(0, 0), (0, 2)], [(0, 0)]))
                  else
                    (([(0, 0), (0, 1)], [(0, 1), (1, 0), (1, 1)]), ([(0, 0), (0, 2)], [(0, 1)]))
                else
                  if i.val < 17 then
                    (([], [(0, 0), (0, 1), (1, 0), (1, 1)]), ([(0, 0), (0, 2)], [(1, 0), (1, 1)]))
                  else
                    if i.val < 18 then
                      (([], [(0, 0), (0, 1), (1, 0), (1, 1)]), ([(0, 1), (0, 2)], [(0, 0), (0, 1)]))
                    else
                      (([], [(0, 0), (0, 1), (1, 0), (1, 1)]), ([(0, 0), (0, 1)], [(0, 0), (0, 1)]))
          else
            if i.val < 28 then
              if i.val < 23 then
                if i.val < 21 then
                  if i.val < 20 then
                    (([(0, 1), (0, 2)], [(0, 0), (0, 1), (1, 0)]), ([(0, 0), (0, 2)], [(1, 0)]))
                  else
                    (([(0, 0), (0, 1)], [(0, 0), (0, 1), (1, 1)]), ([], [(1, 0)]))
                else
                  if i.val < 22 then
                    (([(0, 1), (0, 2)], [(0, 0), (1, 0), (1, 1)]), ([(0, 0), (0, 1)], [(1, 0), (1, 1)]))
                  else
                    (([(0, 0), (0, 1)], [(0, 1), (1, 0), (1, 1)]), ([(0, 0), (0, 1)], [(0, 0), (0, 1), (1, 0), (1, 1)]))
              else
                if i.val < 25 then
                  if i.val < 24 then
                    (([(0, 1), (0, 2)], [(0, 0), (0, 1), (1, 0)]), ([], [(1, 1)]))
                  else
                    (([(0, 0), (0, 1)], [(0, 0), (0, 1), (1, 1)]), ([(0, 0), (0, 2)], [(1, 1)]))
                else
                  if i.val < 26 then
                    (([(0, 1), (0, 2)], [(0, 0), (1, 0), (1, 1)]), ([(0, 1), (0, 2)], [(0, 0), (0, 1), (1, 0), (1, 1)]))
                  else
                    if i.val < 27 then
                      (([(0, 0), (0, 1)], [(0, 1), (1, 0), (1, 1)]), ([(0, 1), (0, 2)], [(1, 0), (1, 1)]))
                    else
                      (([(0, 1), (0, 2)], [(0, 0), (0, 1), (1, 0), (1, 1)]), ([], [(0, 0), (0, 2), (1, 0), (1, 2)]))
            else
              if i.val < 33 then
                if i.val < 30 then
                  if i.val < 29 then
                    (([(0, 1), (0, 2)], [(0, 0), (0, 1), (1, 0)]), ([(0, 0), (0, 2)], [(1, 0), (1, 1)]))
                  else
                    (([], [(0, 0), (1, 0), (1, 1)]), ([], [(0, 0), (0, 2), (1, 0), (1, 2)]))
                else
                  if i.val < 31 then
                    (([(0, 1), (0, 2)], [(0, 1)]), ([(0, 0), (0, 2)], [(0, 0), (0, 1)]))
                  else
                    if i.val < 32 then
                      (([(0, 0), (0, 1)], [(0, 0), (0, 1), (1, 1)]), ([(0, 0), (0, 2)], [(1, 0)]))
                    else
                      (([(0, 0), (0, 1)], [(0, 0), (0, 1), (1, 0), (1, 1)]), ([(0, 0), (0, 2)], [(1, 1)]))
              else
                if i.val < 35 then
                  if i.val < 34 then
                    (([(0, 0), (0, 1)], [(0, 0)]), ([(0, 0), (0, 1)], [(1, 0), (1, 1)]))
                  else
                    (([], [(0, 1), (1, 0), (1, 1)]), ([(0, 1), (0, 2)], [(1, 0), (1, 1)]))
                else
                  if i.val < 36 then
                    (([], [(0, 0), (0, 1), (1, 0)]), ([], [(0, 0), (0, 2), (1, 0), (1, 2)]))
                  else
                    if i.val < 37 then
                      (([(0, 1), (0, 2)], [(1, 1)]), ([(0, 0), (0, 2)], [(1, 0), (1, 1)]))
                    else
                      (([(0, 1), (0, 2)], [(0, 0), (1, 0), (1, 1)]), ([(0, 0), (0, 2)], [(0, 0), (0, 1)]))
        else
          if i.val < 57 then
            if i.val < 47 then
              if i.val < 42 then
                if i.val < 40 then
                  if i.val < 39 then
                    (([(0, 0), (0, 1)], [(1, 0)]), ([(0, 0), (0, 1)], [(0, 0), (0, 1)]))
                  else
                    (([], [(0, 0), (0, 1), (1, 1)]), ([(0, 1), (0, 2)], [(0, 0), (0, 1)]))
                else
                  if i.val < 41 then
                    (([(0, 0), (0, 1)], [(0, 1), (1, 0), (1, 1)]), ([(0, 0), (0, 2)], [(0, 0)]))
                  else
                    (([(0, 0), (0, 1)], [(0, 0), (0, 1), (1, 0), (1, 1)]), ([(0, 0), (0, 2)], [(0, 1)]))
              else
                if i.val < 44 then
                  if i.val < 43 then
                    (([(0, 1), (0, 2)], [(0, 0), (0, 1), (1, 0), (1, 1)]), ([(0, 0), (0, 1)], [(0, 0), (0, 1)]))
                  else
                    (([(0, 1), (0, 2)], [(0, 0), (0, 1), (1, 0)]), ([(0, 0), (0, 1)], [(0, 0), (0, 1), (1, 0), (1, 1)]))
                else
                  if i.val < 45 then
                    (([], [(0, 0), (1, 0), (1, 1)]), ([(0, 0), (0, 2)], [(0, 0)]))
                  else
                    if i.val < 46 then
                      (([(0, 1), (0, 2)], [(0, 1)]), ([], [(0, 0)]))
                    else
                      (([(0, 0), (0, 1)], [(0, 0), (0, 1), (1, 1)]), ([(0, 1), (0, 2)], [(0, 0), (0, 1), (1, 0), (1, 1)]))
            else
              if i.val < 52 then
                if i.val < 49 then
                  if i.val < 48 then
                    (([(0, 0), (0, 1)], [(0, 0), (0, 1), (1, 0), (1, 1)]), ([(0, 1), (0, 2)], [(0, 0), (0, 1)]))
                  else
                    (([(0, 0), (0, 1)], [(0, 0)]), ([], [(0, 1)]))
                else
                  if i.val < 50 then
                    (([], [(0, 1), (1, 0), (1, 1)]), ([(0, 0), (0, 2)], [(0, 1)]))
                  else
                    if i.val < 51 then
                      (([], [(0, 0), (0, 1), (1, 0)]), ([(0, 0), (0, 2)], [(0, 0), (0, 1)]))
                    else
                      (([(0, 1), (0, 2)], [(1, 1)]), ([(0, 1), (0, 2)], [(1, 0), (1, 1)]))
              else
                if i.val < 54 then
                  if i.val < 53 then
                    (([(0, 1), (0, 2)], [(0, 0), (0, 1), (1, 0), (1, 1)]), ([(0, 0), (0, 2)], [(0, 0), (0, 1)]))
                  else
                    (([(0, 1), (0, 2)], [(0, 0), (1, 0), (1, 1)]), ([(0, 0), (0, 2)], [(0, 1)]))
                else
                  if i.val < 55 then
                    (([(0, 0), (0, 1)], [(1, 0)]), ([(0, 0), (0, 1)], [(1, 0), (1, 1)]))
                  else
                    if i.val < 56 then
                      (([], [(0, 0), (0, 1), (1, 1)]), ([(0, 0), (0, 2)], [(0, 0), (0, 1)]))
                    else
                      (([(0, 0), (0, 1)], [(0, 0), (0, 1), (1, 0), (1, 1)]), ([(0, 0), (0, 2)], [(0, 0), (0, 1)]))
          else
            if i.val < 66 then
              if i.val < 61 then
                if i.val < 59 then
                  if i.val < 58 then
                    (([(0, 1), (0, 2)], [(0, 0), (0, 1), (1, 0)]), ([(0, 1), (0, 2)], [(0, 0), (0, 1), (1, 0), (1, 1)]))
                  else
                    (([(0, 1), (0, 2)], [(0, 0), (1, 0), (1, 1)]), ([], [(0, 1)]))
                else
                  if i.val < 60 then
                    (([(0, 0), (0, 1)], [(0, 0), (0, 1), (1, 1)]), ([(0, 0), (0, 1)], [(0, 0), (0, 1), (1, 0), (1, 1)]))
                  else
                    (([(0, 0), (0, 1)], [(0, 1), (1, 0), (1, 1)]), ([], [(0, 0)]))
              else
                if i.val < 63 then
                  if i.val < 62 then
                    (([(0, 1), (0, 2)], [(0, 0), (0, 1), (1, 0), (1, 1)]), ([(0, 0), (0, 2)], [(1, 0), (1, 1)]))
                  else
                    (([(0, 1), (0, 2)], [(0, 0), (0, 1), (1, 0)]), ([(0, 0), (0, 2)], [(1, 1)]))
                else
                  if i.val < 64 then
                    (([], [(0, 0), (1, 0), (1, 1)]), ([(0, 0), (0, 2)], [(1, 0), (1, 1)]))
                  else
                    if i.val < 65 then
                      (([(0, 1), (0, 2)], [(0, 1)]), ([(0, 1), (0, 2)], [(0, 0), (0, 1)]))
                    else
                      (([(0, 0), (0, 1)], [(0, 0), (0, 1), (1, 1)]), ([], []))
            else
              if i.val < 71 then
                if i.val < 68 then
                  if i.val < 67 then
                    (([(0, 0), (0, 1)], [(0, 0), (0, 1), (1, 0), (1, 1)]), ([], [(1, 0)]))
                  else
                    (([(0, 0), (0, 1)], [(0, 0)]), ([], [(0, 0), (0, 1), (1, 0), (1, 1)]))
                else
                  if i.val < 69 then
                    (([], [(0, 1), (1, 0), (1, 1)]), ([(0, 0), (0, 1)], []))
                  else
                    if i.val < 70 then
                      (([], [(0, 0), (0, 1), (1, 0)]), ([(0, 0), (0, 2)], [(1, 0)]))
                    else
                      (([(0, 1), (0, 2)], [(1, 1)]), ([], [(1, 0)]))
              else
                if i.val < 73 then
                  if i.val < 72 then
                    (([(0, 1), (0, 2)], [(0, 0), (0, 1), (1, 0), (1, 1)]), ([(0, 0), (0, 1)], [(1, 0), (1, 1)]))
                  else
                    (([(0, 1), (0, 2)], [(0, 0), (1, 0), (1, 1)]), ([(0, 0), (0, 1)], [(0, 0), (0, 1), (1, 0), (1, 1)]))
                else
                  if i.val < 74 then
                    (([(0, 0), (0, 1)], [(1, 0)]), ([(0, 0), (0, 1)], [(0, 0), (0, 1), (1, 1)]))
                  else
                    if i.val < 75 then
                      (([], [(0, 0), (0, 1), (1, 1)]), ([(0, 0), (0, 1)], [(0, 0), (0, 1), (1, 1)]))
                    else
                      (([(0, 0), (0, 1)], [(0, 1), (1, 0), (1, 1)]), ([(0, 0), (0, 1)], [(0, 1), (1, 0), (1, 1)]))
      else
        if i.val < 114 then
          if i.val < 95 then
            if i.val < 85 then
              if i.val < 80 then
                if i.val < 78 then
                  if i.val < 77 then
                    (([(0, 0), (0, 1)], [(0, 0), (0, 1), (1, 0), (1, 1)]), ([(0, 0), (0, 1)], [(0, 1), (1, 0), (1, 1)]))
                  else
                    (([(0, 1), (0, 2)], [(0, 0), (0, 1), (1, 0), (1, 1)]), ([], [(1, 1)]))
                else
                  if i.val < 79 then
                    (([(0, 1), (0, 2)], [(0, 0), (0, 1), (1, 0)]), ([], []))
                  else
                    (([], [(0, 0), (1, 0), (1, 1)]), ([(0, 1), (0, 2)], []))
              else
                if i.val < 82 then
                  if i.val < 81 then
                    (([(0, 1), (0, 2)], [(0, 1)]), ([], [(0, 0), (0, 1), (1, 0), (1, 1)]))
                  else
                    (([(0, 0), (0, 1)], [(0, 0), (0, 1), (1, 0), (1, 1)]), ([(0, 0), (0, 2)], [(1, 0), (1, 1)]))
                else
                  if i.val < 83 then
                    (([(0, 0), (0, 1)], [(0, 0)]), ([(0, 0), (0, 1)], [(0, 0), (0, 1)]))
                  else
                    if i.val < 84 then
                      (([], [(0, 1), (1, 0), (1, 1)]), ([(0, 0), (0, 2)], [(1, 0), (1, 1)]))
                    else
                      (([], [(0, 0), (0, 1), (1, 0)]), ([(0, 1), (0, 2)], [(0, 0), (0, 1), (1, 0)]))
            else
              if i.val < 90 then
                if i.val < 87 then
                  if i.val < 86 then
                    (([(0, 1), (0, 2)], [(1, 1)]), ([(0, 1), (0, 2)], [(0, 0), (0, 1), (1, 0)]))
                  else
                    (([(0, 1), (0, 2)], [(0, 0), (0, 1), (1, 0), (1, 1)]), ([(0, 1), (0, 2)], [(0, 0), (1, 0), (1, 1)]))
                else
                  if i.val < 88 then
                    (([(0, 1), (0, 2)], [(0, 0), (1, 0), (1, 1)]), ([(0, 1), (0, 2)], [(0, 0), (1, 0), (1, 1)]))
                  else
                    if i.val < 89 then
                      (([(0, 0), (0, 1)], [(1, 0)]), ([], [(1, 1)]))
                    else
                      (([], [(0, 0), (0, 1), (1, 1)]), ([(0, 0), (0, 2)], [(1, 1)]))
              else
                if i.val < 92 then
                  if i.val < 91 then
                    (([(0, 0), (0, 1)], [(0, 1), (1, 0), (1, 1)]), ([(0, 1), (0, 2)], [(0, 0), (0, 1), (1, 0), (1, 1)]))
                  else
                    (([(0, 0), (0, 1)], [(0, 0), (0, 1), (1, 0), (1, 1)]), ([(0, 1), (0, 2)], [(1, 0), (1, 1)]))
                else
                  if i.val < 93 then
                    (([(0, 1), (0, 2)], [(0, 0), (0, 1), (1, 0), (1, 1)]), ([(0, 0), (0, 2)], [(1, 0)]))
                  else
                    if i.val < 94 then
                      (([], [(0, 0), (1, 0), (1, 1)]), ([(0, 0), (0, 1)], [(1, 0), (1, 1)]))
                    else
                      (([(0, 1), (0, 2)], [(0, 1)]), ([(0, 1), (0, 2)], [(1, 0), (1, 1)]))
          else
            if i.val < 104 then
              if i.val < 99 then
                if i.val < 97 then
                  if i.val < 96 then
                    (([(0, 0), (0, 1)], [(1, 0)]), ([(0, 0), (0, 2)], [(1, 0), (1, 1)]))
                  else
                    (([(0, 1), (0, 2)], []), ([(0, 0), (0, 1)], [(0, 0), (0, 1)]))
                else
                  if i.val < 98 then
                    (([(0, 0), (0, 2)], [(0, 0), (0, 1)]), ([(0, 1), (0, 2)], [(0, 0), (0, 1)]))
                  else
                    (([], [(0, 1)]), ([(0, 0), (0, 2)], [(0, 0)]))
              else
                if i.val < 101 then
                  if i.val < 100 then
                    (([(0, 0), (0, 2)], [(0, 0), (0, 1)]), ([(0, 0), (0, 2)], [(0, 1)]))
                  else
                    (([(0, 0), (0, 1)], [(0, 0)]), ([(0, 0), (0, 2)], [(1, 0), (1, 1)]))
                else
                  if i.val < 102 then
                    (([], [(0, 1), (1, 0), (1, 1)]), ([(0, 1), (0, 2)], [(0, 0), (0, 1)]))
                  else
                    if i.val < 103 then
                      (([(0, 0), (0, 1)], [(0, 1), (1, 0), (1, 1)]), ([(0, 0), (0, 1)], [(0, 0), (0, 1)]))
                    else
                      (([(0, 0), (0, 1)], [(0, 1), (1, 0), (1, 1)]), ([(0, 0), (0, 2)], [(1, 0), (1, 1)]))
            else
              if i.val < 109 then
                if i.val < 106 then
                  if i.val < 105 then
                    (([(0, 0), (0, 2)], [(0, 0), (0, 1)]), ([(0, 0), (0, 2)], [(1, 0)]))
                  else
                    (([(0, 0), (0, 1)], []), ([], [(1, 0)]))
                else
                  if i.val < 107 then
                    (([(0, 0), (0, 2)], [(0, 0), (0, 1)]), ([(0, 0), (0, 1)], [(1, 0), (1, 1)]))
                  else
                    if i.val < 108 then
                      (([], [(0, 0)]), ([(0, 0), (0, 1)], [(0, 0), (0, 1), (1, 0), (1, 1)]))
                    else
                      (([(0, 1), (0, 2)], [(1, 1)]), ([], [(1, 1)]))
              else
                if i.val < 111 then
                  if i.val < 110 then
                    (([(0, 0), (0, 1)], [(0, 0)]), ([(0, 0), (0, 2)], [(0, 0), (0, 1)]))
                  else
                    (([], [(1, 1)]), ([(0, 0), (0, 2)], [(1, 0)]))
                else
                  if i.val < 112 then
                    (([(0, 0), (0, 2)], [(1, 0), (1, 1)]), ([(0, 0), (0, 2)], [(1, 1)]))
                  else
                    if i.val < 113 then
                      (([(0, 1), (0, 2)], []), ([(0, 0), (0, 1)], [(1, 0), (1, 1)]))
                    else
                      (([(0, 0), (0, 2)], [(1, 0), (1, 1)]), ([(0, 1), (0, 2)], [(1, 0), (1, 1)]))
        else
          if i.val < 133 then
            if i.val < 123 then
              if i.val < 118 then
                if i.val < 116 then
                  if i.val < 115 then
                    (([], [(0, 0), (0, 1), (1, 0)]), ([(0, 0), (0, 1)], [(0, 0), (0, 1)]))
                  else
                    (([(0, 1), (0, 2)], [(1, 1)]), ([(0, 1), (0, 2)], [(0, 0), (0, 1)]))
                else
                  if i.val < 117 then
                    (([(0, 1), (0, 2)], [(0, 0), (0, 1), (1, 0), (1, 1)]), ([(0, 0), (0, 2)], [(0, 0)]))
                  else
                    (([(0, 0), (0, 2)], [(1, 0), (1, 1)]), ([(0, 0), (0, 1)], [(0, 0), (0, 1)]))
              else
                if i.val < 120 then
                  if i.val < 119 then
                    (([], [(1, 0)]), ([(0, 0), (0, 1)], [(0, 0), (0, 1), (1, 0), (1, 1)]))
                  else
                    (([(0, 0), (0, 2)], [(1, 0), (1, 1)]), ([(0, 0), (0, 2)], [(0, 0)]))
                else
                  if i.val < 121 then
                    (([(0, 0), (0, 1)], []), ([], [(0, 0)]))
                  else
                    if i.val < 122 then
                      (([(0, 1), (0, 2)], [(0, 1)]), ([], [(0, 1)]))
                    else
                      (([(0, 0), (0, 1)], [(1, 0)]), ([(0, 0), (0, 2)], [(0, 0), (0, 1)]))
            else
              if i.val < 128 then
                if i.val < 125 then
                  if i.val < 124 then
                    (([], [(0, 0), (0, 1), (1, 1)]), ([(0, 1), (0, 2)], [(1, 0), (1, 1)]))
                  else
                    (([(0, 0), (0, 1)], [(0, 0), (0, 1), (1, 1)]), ([(0, 0), (0, 1)], [(1, 0), (1, 1)]))
                else
                  if i.val < 126 then
                    (([(0, 0), (0, 1)], [(0, 0), (0, 1), (1, 1)]), ([(0, 0), (0, 2)], [(0, 0), (0, 1)]))
                  else
                    if i.val < 127 then
                      (([(0, 1), (0, 2)], [(0, 0), (1, 0), (1, 1)]), ([], [(0, 0)]))
                    else
                      (([(0, 1), (0, 2)], [(0, 0), (0, 1), (1, 0), (1, 1)]), ([(0, 0), (0, 1)], [(0, 0), (0, 1), (1, 1)]))
              else
                if i.val < 130 then
                  if i.val < 129 then
                    (([(0, 1), (0, 2)], [(0, 0), (0, 1), (1, 0)]), ([(0, 0), (0, 1)], [(0, 0), (0, 1), (1, 1)]))
                  else
                    (([], [(0, 0), (1, 0), (1, 1)]), ([(0, 0), (0, 1)], [(0, 1), (1, 0), (1, 1)]))
                else
                  if i.val < 131 then
                    (([(0, 1), (0, 2)], [(0, 1)]), ([(0, 0), (0, 1)], [(0, 1), (1, 0), (1, 1)]))
                  else
                    if i.val < 132 then
                      (([(0, 0), (0, 1)], [(1, 0)]), ([(0, 1), (0, 2)], [(1, 0), (1, 1)]))
                    else
                      (([(0, 1), (0, 2)], []), ([], [(0, 0), (0, 1), (1, 0), (1, 1)]))
          else
            if i.val < 143 then
              if i.val < 138 then
                if i.val < 135 then
                  if i.val < 134 then
                    (([(0, 0), (0, 2)], [(0, 0), (0, 1)]), ([(0, 0), (0, 1)], []))
                  else
                    (([], [(0, 1)]), ([], []))
                else
                  if i.val < 136 then
                    (([(0, 0), (0, 2)], [(0, 0), (0, 1)]), ([], [(0, 0)]))
                  else
                    if i.val < 137 then
                      (([(0, 0), (0, 1)], [(0, 0), (0, 1), (1, 1)]), ([(0, 1), (0, 2)], [(0, 0), (0, 1), (1, 0)]))
                    else
                      (([(0, 0), (0, 1)], [(0, 0), (0, 1), (1, 0), (1, 1)]), ([(0, 1), (0, 2)], [(0, 0), (0, 1), (1, 0)]))
              else
                if i.val < 140 then
                  if i.val < 139 then
                    (([(0, 0), (0, 1)], [(0, 0)]), ([(0, 1), (0, 2)], [(0, 0), (1, 0), (1, 1)]))
                  else
                    (([], [(0, 1), (1, 0), (1, 1)]), ([(0, 1), (0, 2)], [(0, 0), (1, 0), (1, 1)]))
                else
                  if i.val < 141 then
                    (([(0, 0), (0, 1)], [(0, 1), (1, 0), (1, 1)]), ([], [(0, 1)]))
                  else
                    if i.val < 142 then
                      (([(0, 0), (0, 2)], [(0, 0), (0, 1)]), ([(0, 1), (0, 2)], []))
                    else
                      (([(0, 0), (0, 1)], []), ([], [(0, 0), (0, 1), (1, 0), (1, 1)]))
            else
              if i.val < 148 then
                if i.val < 145 then
                  if i.val < 144 then
                    (([(0, 0), (0, 2)], [(0, 0), (0, 1)]), ([], [(0, 1)]))
                  else
                    (([], [(0, 0)]), ([], []))
                else
                  if i.val < 146 then
                    (([(0, 1), (0, 2)], [(1, 1)]), ([(0, 0), (0, 1)], [(1, 0), (1, 1)]))
                  else
                    if i.val < 147 then
                      (([(0, 0), (0, 1)], [(0, 0)]), ([(0, 0), (0, 2)], [(0, 1)]))
                    else
                      (([], [(1, 1)]), ([], [(1, 1)]))
              else
                if i.val < 150 then
                  if i.val < 149 then
                    (([(0, 1), (0, 2)], []), ([(0, 1), (0, 2)], [(0, 0), (0, 1), (1, 0), (1, 1)]))
                  else
                    (([(0, 1), (0, 2)], [(0, 0), (0, 1), (1, 0)]), ([(0, 1), (0, 2)], [(0, 0), (0, 1)]))
                else
                  if i.val < 151 then
                    (([], [(0, 0), (0, 1), (1, 0)]), ([(0, 0), (0, 1)], [(1, 0), (1, 1)]))
                  else
                    if i.val < 152 then
                      (([(0, 1), (0, 2)], [(1, 1)]), ([(0, 0), (0, 2)], [(0, 0), (0, 1)]))
                    else
                      (([(0, 0), (0, 2)], [(1, 0), (1, 1)]), ([(0, 0), (0, 2)], [(1, 0)]))
    else
      if i.val < 230 then
        if i.val < 191 then
          if i.val < 172 then
            if i.val < 162 then
              if i.val < 157 then
                if i.val < 155 then
                  if i.val < 154 then
                    (([], [(1, 0)]), ([], [(1, 0)]))
                  else
                    (([(0, 0), (0, 2)], [(1, 0), (1, 1)]), ([(0, 0), (0, 1)], [(1, 0), (1, 1)]))
                else
                  if i.val < 156 then
                    (([(0, 0), (0, 1)], []), ([(0, 0), (0, 1)], [(0, 0), (0, 1), (1, 0), (1, 1)]))
                  else
                    (([(0, 1), (0, 2)], [(0, 1)]), ([(0, 0), (0, 2)], [(0, 0)]))
              else
                if i.val < 159 then
                  if i.val < 158 then
                    (([(0, 0), (0, 1)], [(0, 0), (0, 1), (1, 1)]), ([(0, 0), (0, 1)], [(0, 0), (0, 1)]))
                  else
                    (([(0, 1), (0, 2)], [(0, 0), (0, 1), (1, 0), (1, 1)]), ([(0, 1), (0, 2)], [(0, 0), (0, 1), (1, 0)]))
                else
                  if i.val < 160 then
                    (([(0, 1), (0, 2)], [(0, 0), (0, 1), (1, 0)]), ([(0, 1), (0, 2)], [(0, 0), (0, 1), (1, 0)]))
                  else
                    if i.val < 161 then
                      (([], [(0, 0), (1, 0), (1, 1)]), ([(0, 1), (0, 2)], [(0, 0), (1, 0), (1, 1)]))
                    else
                      (([(0, 1), (0, 2)], [(0, 1)]), ([(0, 1), (0, 2)], [(0, 0), (1, 0), (1, 1)]))
            else
              if i.val < 167 then
                if i.val < 164 then
                  if i.val < 163 then
                    (([], [(0, 0), (0, 1), (1, 0)]), ([(0, 1), (0, 2)], []))
                  else
                    (([(0, 1), (0, 2)], [(1, 1)]), ([], [(0, 0), (0, 1), (1, 0), (1, 1)]))
                else
                  if i.val < 165 then
                    (([(0, 1), (0, 2)], [(0, 0), (0, 1), (1, 0), (1, 1)]), ([], [(0, 1)]))
                  else
                    if i.val < 166 then
                      (([(0, 1), (0, 2)], [(0, 0), (1, 0), (1, 1)]), ([], []))
                    else
                      (([(0, 0), (0, 1)], [(0, 0), (0, 1), (1, 1)]), ([(0, 0), (0, 1)], [(0, 0), (0, 1), (1, 1)]))
              else
                if i.val < 169 then
                  if i.val < 168 then
                    (([(0, 0), (0, 1)], [(0, 0), (0, 1), (1, 0), (1, 1)]), ([(0, 0), (0, 1)], [(0, 0), (0, 1), (1, 1)]))
                  else
                    (([(0, 0), (0, 1)], [(0, 0)]), ([(0, 0), (0, 1)], [(0, 1), (1, 0), (1, 1)]))
                else
                  if i.val < 170 then
                    (([], [(0, 1), (1, 0), (1, 1)]), ([(0, 0), (0, 1)], [(0, 1), (1, 0), (1, 1)]))
                  else
                    if i.val < 171 then
                      (([(0, 0), (0, 1)], [(1, 0)]), ([], [(0, 0), (0, 1), (1, 0), (1, 1)]))
                    else
                      (([], [(0, 0), (0, 1), (1, 1)]), ([(0, 0), (0, 1)], []))
          else
            if i.val < 181 then
              if i.val < 176 then
                if i.val < 174 then
                  if i.val < 173 then
                    (([(0, 0), (0, 1)], [(0, 1), (1, 0), (1, 1)]), ([], []))
                  else
                    (([(0, 0), (0, 1)], [(0, 0), (0, 1), (1, 0), (1, 1)]), ([], [(0, 0)]))
                else
                  if i.val < 175 then
                    (([(0, 1), (0, 2)], [(0, 0), (1, 0), (1, 1)]), ([(0, 1), (0, 2)], [(1, 0), (1, 1)]))
                  else
                    (([], [(0, 0), (1, 0), (1, 1)]), ([(0, 0), (0, 1)], [(0, 0), (0, 1)]))
              else
                if i.val < 178 then
                  if i.val < 177 then
                    (([(0, 1), (0, 2)], [(0, 1)]), ([(0, 0), (0, 2)], [(1, 0), (1, 1)]))
                  else
                    (([(0, 0), (0, 1)], [(1, 0)]), ([(0, 0), (0, 2)], [(1, 1)]))
                else
                  if i.val < 179 then
                    (([], [(0, 1)]), ([], [(0, 1)]))
                  else
                    if i.val < 180 then
                      (([(0, 0), (0, 1)], [(0, 0), (0, 1), (1, 0), (1, 1)]), ([], []))
                    else
                      (([(0, 0), (0, 1)], [(0, 0)]), ([], []))
            else
              if i.val < 186 then
                if i.val < 183 then
                  if i.val < 182 then
                    (([], [(0, 1), (1, 0), (1, 1)]), ([], []))
                  else
                    (([(0, 0), (0, 1)], [(0, 1), (1, 0), (1, 1)]), ([], [(0, 0), (0, 1), (1, 0), (1, 1)]))
                else
                  if i.val < 184 then
                    (([(0, 0), (0, 1)], [(0, 1), (1, 0), (1, 1)]), ([(0, 0), (0, 1)], []))
                  else
                    if i.val < 185 then
                      (([(0, 0), (0, 2)], [(0, 0), (0, 1)]), ([(0, 1), (0, 2)], [(0, 0), (0, 1), (1, 0)]))
                    else
                      (([(0, 0), (0, 1)], []), ([(0, 0), (0, 1)], [(0, 0), (0, 1), (1, 1)]))
              else
                if i.val < 188 then
                  if i.val < 187 then
                    (([(0, 0), (0, 2)], [(0, 0), (0, 1)]), ([(0, 1), (0, 2)], [(0, 0), (1, 0), (1, 1)]))
                  else
                    (([], [(0, 0)]), ([(0, 0), (0, 1)], [(0, 1), (1, 0), (1, 1)]))
                else
                  if i.val < 189 then
                    (([], [(0, 0), (0, 1), (1, 1)]), ([], []))
                  else
                    if i.val < 190 then
                      (([(0, 0), (0, 1)], [(0, 0)]), ([(0, 1), (0, 2)], [(0, 0), (0, 1)]))
                    else
                      (([], [(1, 1)]), ([], []))
        else
          if i.val < 210 then
            if i.val < 200 then
              if i.val < 195 then
                if i.val < 193 then
                  if i.val < 192 then
                    (([(0, 0), (0, 2)], [(1, 0), (1, 1)]), ([], [(1, 0)]))
                  else
                    (([(0, 0), (0, 2)], [(1, 0), (1, 1)]), ([(0, 0), (0, 1)], []))
                else
                  if i.val < 194 then
                    (([(0, 1), (0, 2)], [(0, 0), (0, 1), (1, 0)]), ([], [(1, 0)]))
                  else
                    (([], [(0, 0), (0, 1), (1, 0)]), ([(0, 0), (0, 1)], [(0, 0), (0, 1), (1, 1)]))
              else
                if i.val < 197 then
                  if i.val < 196 then
                    (([(0, 1), (0, 2)], [(1, 1)]), ([(0, 0), (0, 1)], [(0, 0), (0, 1), (1, 1)]))
                  else
                    (([(0, 1), (0, 2)], [(0, 0), (0, 1), (1, 0), (1, 1)]), ([(0, 0), (0, 1)], [(0, 1), (1, 0), (1, 1)]))
                else
                  if i.val < 198 then
                    (([(0, 1), (0, 2)], [(0, 0), (1, 0), (1, 1)]), ([(0, 0), (0, 1)], [(0, 1), (1, 0), (1, 1)]))
                  else
                    if i.val < 199 then
                      (([(0, 0), (0, 2)], [(1, 0), (1, 1)]), ([(0, 0), (0, 1)], [(0, 0), (0, 1), (1, 1)]))
                    else
                      (([(0, 0), (0, 2)], [(1, 0), (1, 1)]), ([(0, 0), (0, 1)], [(0, 0)]))
            else
              if i.val < 205 then
                if i.val < 202 then
                  if i.val < 201 then
                    (([(0, 0), (0, 1)], []), ([], [(0, 1), (1, 0), (1, 1)]))
                  else
                    (([(0, 0), (0, 1)], [(0, 0), (0, 1), (1, 0), (1, 1)]), ([(0, 0), (0, 1)], [(0, 0), (0, 1), (1, 0), (1, 1)]))
                else
                  if i.val < 203 then
                    (([(0, 1), (0, 2)], [(0, 1)]), ([(0, 0), (0, 1)], [(0, 0)]))
                  else
                    if i.val < 204 then
                      (([], [(0, 1), (1, 0), (1, 1)]), ([], [(0, 1), (1, 0), (1, 1)]))
                    else
                      (([(0, 0), (0, 1)], [(1, 0)]), ([(0, 0), (0, 1)], [(1, 0)]))
              else
                if i.val < 207 then
                  if i.val < 206 then
                    (([], [(0, 0), (0, 1), (1, 1)]), ([], [(0, 0), (0, 1), (1, 1)]))
                  else
                    (([(0, 0), (0, 1)], [(0, 0), (0, 1), (1, 1)]), ([(0, 0), (0, 1)], [(1, 0)]))
                else
                  if i.val < 208 then
                    (([(0, 0), (0, 1)], [(0, 0), (0, 1), (1, 1)]), ([], [(0, 0), (0, 1), (1, 1)]))
                  else
                    if i.val < 209 then
                      (([(0, 1), (0, 2)], [(0, 0), (1, 0), (1, 1)]), ([(0, 1), (0, 2)], []))
                    else
                      (([(0, 1), (0, 2)], [(0, 0), (1, 0), (1, 1)]), ([], [(0, 0), (0, 1), (1, 0), (1, 1)]))
          else
            if i.val < 220 then
              if i.val < 215 then
                if i.val < 212 then
                  if i.val < 211 then
                    (([(0, 1), (0, 2)], [(0, 0), (0, 1), (1, 0), (1, 1)]), ([], []))
                  else
                    (([], [(0, 0), (1, 0), (1, 1)]), ([], []))
                else
                  if i.val < 213 then
                    (([(0, 1), (0, 2)], [(0, 1)]), ([], []))
                  else
                    if i.val < 214 then
                      (([], [(0, 0), (0, 1), (1, 0)]), ([], []))
                    else
                      (([(0, 1), (0, 2)], []), ([(0, 1), (0, 2)], [(0, 0), (0, 1), (1, 0)]))
              else
                if i.val < 217 then
                  if i.val < 216 then
                    (([(0, 0), (0, 2)], [(0, 0), (0, 1)]), ([(0, 0), (0, 1)], [(0, 0), (0, 1), (1, 1)]))
                  else
                    (([], [(0, 1)]), ([(0, 1), (0, 2)], [(0, 0), (1, 0), (1, 1)]))
                else
                  if i.val < 218 then
                    (([(0, 0), (0, 2)], [(0, 0), (0, 1)]), ([(0, 0), (0, 1)], [(0, 1), (1, 0), (1, 1)]))
                  else
                    if i.val < 219 then
                      (([(0, 0), (0, 1)], [(0, 1), (1, 0), (1, 1)]), ([(0, 0), (0, 1)], [(1, 0), (1, 1)]))
                    else
                      (([(0, 0), (0, 2)], [(0, 0), (0, 1)]), ([(0, 0), (0, 1)], [(0, 0), (0, 1)]))
            else
              if i.val < 225 then
                if i.val < 222 then
                  if i.val < 221 then
                    (([(0, 0), (0, 2)], [(0, 0), (0, 1)]), ([(0, 0), (0, 2)], [(0, 0)]))
                  else
                    (([], [(0, 0)]), ([], [(0, 0)]))
                else
                  if i.val < 223 then
                    (([(0, 1), (0, 2)], [(1, 1)]), ([(0, 0), (0, 2)], [(1, 0)]))
                  else
                    if i.val < 224 then
                      (([(0, 1), (0, 2)], [(0, 0), (0, 1), (1, 0), (1, 1)]), ([(0, 1), (0, 2)], [(0, 0), (0, 1), (1, 0), (1, 1)]))
                    else
                      (([], [(0, 0), (1, 0), (1, 1)]), ([], [(0, 0), (1, 0), (1, 1)]))
              else
                if i.val < 227 then
                  if i.val < 226 then
                    (([(0, 0), (0, 1)], [(0, 0)]), ([(0, 1), (0, 2)], [(0, 1)]))
                  else
                    (([], [(1, 1)]), ([(0, 1), (0, 2)], [(0, 0), (0, 1), (1, 0), (1, 1)]))
                else
                  if i.val < 228 then
                    (([(0, 0), (0, 2)], [(1, 0), (1, 1)]), ([(0, 1), (0, 2)], [(0, 0), (0, 1), (1, 0)]))
                  else
                    if i.val < 229 then
                      (([(0, 1), (0, 2)], []), ([], [(0, 0), (1, 0), (1, 1)]))
                    else
                      (([(0, 0), (0, 2)], [(1, 0), (1, 1)]), ([(0, 1), (0, 2)], [(0, 1)]))
      else
        if i.val < 268 then
          if i.val < 249 then
            if i.val < 239 then
              if i.val < 234 then
                if i.val < 232 then
                  if i.val < 231 then
                    (([(0, 1), (0, 2)], [(0, 0), (0, 1), (1, 0)]), ([], [(0, 0), (0, 1), (1, 0)]))
                  else
                    (([(0, 1), (0, 2)], [(0, 0), (0, 1), (1, 0)]), ([(0, 1), (0, 2)], [(1, 1)]))
                else
                  if i.val < 233 then
                    (([], [(0, 0), (0, 1), (1, 0)]), ([], [(0, 0), (0, 1), (1, 0)]))
                  else
                    (([(0, 1), (0, 2)], [(1, 1)]), ([(0, 1), (0, 2)], [(1, 1)]))
              else
                if i.val < 236 then
                  if i.val < 235 then
                    (([(0, 0), (0, 2)], [(1, 0), (1, 1)]), ([], [(1, 1)]))
                  else
                    (([], [(1, 0)]), ([], []))
                else
                  if i.val < 237 then
                    (([(0, 0), (0, 2)], [(1, 0), (1, 1)]), ([(0, 1), (0, 2)], []))
                  else
                    if i.val < 238 then
                      (([(0, 1), (0, 2)], [(0, 1)]), ([(0, 0), (0, 1)], [(0, 0), (0, 1)]))
                    else
                      (([(0, 0), (0, 1)], [(1, 0)]), ([(0, 1), (0, 2)], [(0, 0), (0, 1), (1, 0)]))
            else
              if i.val < 244 then
                if i.val < 241 then
                  if i.val < 240 then
                    (([], [(0, 0), (0, 1), (1, 1)]), ([(0, 1), (0, 2)], [(0, 0), (0, 1), (1, 0)]))
                  else
                    (([(0, 0), (0, 1)], [(0, 1), (1, 0), (1, 1)]), ([(0, 1), (0, 2)], [(0, 0), (1, 0), (1, 1)]))
                else
                  if i.val < 242 then
                    (([(0, 0), (0, 1)], [(0, 0), (0, 1), (1, 0), (1, 1)]), ([(0, 1), (0, 2)], [(0, 0), (1, 0), (1, 1)]))
                  else
                    if i.val < 243 then
                      (([(0, 0), (0, 1)], [(0, 0), (0, 1), (1, 1)]), ([], [(1, 1)]))
                    else
                      (([(0, 1), (0, 2)], [(0, 0), (1, 0), (1, 1)]), ([(0, 0), (0, 2)], [(1, 0), (1, 1)]))
              else
                if i.val < 246 then
                  if i.val < 245 then
                    (([(0, 1), (0, 2)], [(0, 0), (1, 0), (1, 1)]), ([(0, 1), (0, 2)], [(0, 0), (0, 1)]))
                  else
                    (([(0, 0), (0, 1)], [(1, 0)]), ([], [(1, 0)]))
                else
                  if i.val < 247 then
                    (([(0, 1), (0, 2)], []), ([], [(1, 1)]))
                  else
                    if i.val < 248 then
                      (([(0, 0), (0, 2)], [(0, 0), (0, 1)]), ([(0, 0), (0, 2)], [(1, 1)]))
                    else
                      (([], [(0, 1)]), ([(0, 1), (0, 2)], [(0, 0), (0, 1), (1, 0), (1, 1)]))
          else
            if i.val < 258 then
              if i.val < 253 then
                if i.val < 251 then
                  if i.val < 250 then
                    (([(0, 0), (0, 2)], [(0, 0), (0, 1)]), ([(0, 1), (0, 2)], [(1, 0), (1, 1)]))
                  else
                    (([], [(1, 0)]), ([(0, 0), (0, 2)], [(1, 1)]))
                else
                  if i.val < 252 then
                    (([(0, 0), (0, 1)], []), ([(0, 1), (0, 2)], [(1, 0), (1, 1)]))
                  else
                    (([], []), ([(0, 0), (0, 1)], [(0, 0), (0, 1)]))
              else
                if i.val < 255 then
                  if i.val < 254 then
                    (([(0, 0), (0, 2)], [(1, 0), (1, 1)]), ([(0, 0), (0, 1)], [(0, 0), (0, 1), (1, 0), (1, 1)]))
                  else
                    (([], []), ([(0, 0), (0, 2)], [(0, 0)]))
                else
                  if i.val < 256 then
                    (([(0, 0), (0, 1)], [(0, 0), (0, 1)]), ([(0, 1), (0, 2)], [(0, 0), (0, 1), (1, 0), (1, 1)]))
                  else
                    if i.val < 257 then
                      (([(0, 1), (0, 2)], [(0, 0), (0, 1)]), ([(0, 1), (0, 2)], [(0, 0), (0, 1)]))
                    else
                      (([(0, 0), (0, 2)], [(0, 0)]), ([], [(0, 1)]))
            else
              if i.val < 263 then
                if i.val < 260 then
                  if i.val < 259 then
                    (([(0, 0), (0, 2)], [(0, 1)]), ([(0, 0), (0, 2)], [(0, 1)]))
                  else
                    (([(0, 1), (0, 2)], []), ([(0, 0), (0, 2)], [(0, 0), (0, 1)]))
                else
                  if i.val < 261 then
                    (([], [(0, 1)]), ([(0, 0), (0, 2)], [(0, 0), (0, 1)]))
                  else
                    if i.val < 262 then
                      (([], []), ([(0, 0), (0, 2)], [(0, 1)]))
                    else
                      (([(0, 0), (0, 1)], [(0, 0), (0, 1)]), ([(0, 0), (0, 1)], [(1, 0), (1, 1)]))
              else
                if i.val < 265 then
                  if i.val < 264 then
                    (([(0, 1), (0, 2)], [(0, 0), (0, 1)]), ([(0, 0), (0, 2)], [(0, 0), (0, 1)]))
                  else
                    (([(0, 0), (0, 2)], [(0, 0)]), ([(0, 0), (0, 2)], [(0, 0)]))
                else
                  if i.val < 266 then
                    (([(0, 0), (0, 2)], [(0, 1)]), ([(0, 0), (0, 2)], [(0, 0), (0, 1)]))
                  else
                    if i.val < 267 then
                      (([(0, 0), (0, 1)], []), ([(0, 0), (0, 2)], [(1, 1)]))
                    else
                      (([], [(0, 0)]), ([(0, 1), (0, 2)], [(1, 0), (1, 1)]))
        else
          if i.val < 287 then
            if i.val < 277 then
              if i.val < 272 then
                if i.val < 270 then
                  if i.val < 269 then
                    (([(0, 1), (0, 2)], [(1, 1)]), ([(0, 1), (0, 2)], [(0, 0), (0, 1), (1, 0), (1, 1)]))
                  else
                    (([], [(0, 0), (0, 1), (1, 1)]), ([(0, 0), (0, 1)], [(0, 0), (0, 1), (1, 0), (1, 1)]))
                else
                  if i.val < 271 then
                    (([(0, 0), (0, 1)], [(1, 0)]), ([(0, 0), (0, 2)], [(1, 0)]))
                  else
                    (([(0, 0), (0, 1)], [(0, 0), (0, 1)]), ([(0, 0), (0, 2)], [(1, 0), (1, 1)]))
              else
                if i.val < 274 then
                  if i.val < 273 then
                    (([(0, 1), (0, 2)], [(0, 0), (0, 1)]), ([(0, 0), (0, 2)], [(1, 1)]))
                  else
                    (([(0, 0), (0, 2)], [(0, 0)]), ([(0, 0), (0, 2)], [(1, 0), (1, 1)]))
                else
                  if i.val < 275 then
                    (([(0, 0), (0, 2)], [(0, 1)]), ([(0, 1), (0, 2)], [(0, 0), (0, 1)]))
                  else
                    if i.val < 276 then
                      (([(0, 0), (0, 2)], [(1, 0), (1, 1)]), ([], []))
                    else
                      (([], []), ([], [(1, 0)]))
            else
              if i.val < 282 then
                if i.val < 279 then
                  if i.val < 278 then
                    (([(0, 0), (0, 2)], [(0, 0), (0, 1)]), ([], [(0, 0), (0, 1), (1, 0), (1, 1)]))
                  else
                    (([], []), ([(0, 0), (0, 1)], []))
                else
                  if i.val < 280 then
                    (([(0, 0), (0, 1)], [(0, 0), (0, 1)]), ([(0, 0), (0, 2)], [(1, 0)]))
                  else
                    if i.val < 281 then
                      (([(0, 1), (0, 2)], [(0, 0), (0, 1)]), ([], [(1, 0)]))
                    else
                      (([(0, 0), (0, 2)], [(0, 0)]), ([(0, 0), (0, 1)], [(1, 0), (1, 1)]))
              else
                if i.val < 284 then
                  if i.val < 283 then
                    (([(0, 0), (0, 2)], [(0, 1)]), ([(0, 0), (0, 1)], [(0, 0), (0, 1), (1, 0), (1, 1)]))
                  else
                    (([], [(0, 0), (0, 1), (1, 0), (1, 1)]), ([(0, 0), (0, 1)], [(0, 0), (0, 1), (1, 1)]))
                else
                  if i.val < 285 then
                    (([], []), ([(0, 0), (0, 1)], [(0, 1), (1, 0), (1, 1)]))
                  else
                    if i.val < 286 then
                      (([(0, 1), (0, 2)], []), ([(0, 1), (0, 2)], []))
                    else
                      (([(0, 0), (0, 2)], [(1, 0), (1, 1)]), ([], [(0, 0), (0, 1), (1, 0), (1, 1)]))
          else
            if i.val < 297 then
              if i.val < 292 then
                if i.val < 289 then
                  if i.val < 288 then
                    (([(0, 0), (0, 1)], []), ([(0, 1), (0, 2)], [(0, 0), (0, 1)]))
                  else
                    (([], [(0, 0)]), ([(0, 0), (0, 2)], [(0, 1)]))
                else
                  if i.val < 290 then
                    (([], [(1, 1)]), ([(0, 0), (0, 2)], [(1, 0), (1, 1)]))
                  else
                    if i.val < 291 then
                      (([], []), ([(0, 0), (0, 2)], [(1, 1)]))
                    else
                      (([(0, 1), (0, 2)], []), ([(0, 0), (0, 2)], [(1, 0), (1, 1)]))
              else
                if i.val < 294 then
                  if i.val < 293 then
                    (([(0, 0), (0, 2)], [(1, 0)]), ([(0, 0), (0, 2)], [(1, 0)]))
                  else
                    (([(0, 0), (0, 2)], [(1, 1)]), ([(0, 0), (0, 2)], [(1, 0), (1, 1)]))
                else
                  if i.val < 295 then
                    (([(0, 0), (0, 1)], [(1, 0), (1, 1)]), ([(0, 0), (0, 1)], [(0, 0), (0, 1)]))
                  else
                    if i.val < 296 then
                      (([(0, 1), (0, 2)], [(1, 0), (1, 1)]), ([(0, 0), (0, 2)], [(1, 0), (1, 1)]))
                    else
                      (([], []), ([(0, 0), (0, 2)], [(1, 0)]))
            else
              if i.val < 302 then
                if i.val < 299 then
                  if i.val < 298 then
                    (([], []), ([(0, 0), (0, 1)], [(1, 0), (1, 1)]))
                  else
                    (([(0, 0), (0, 2)], [(0, 0), (0, 1)]), ([(0, 0), (0, 1)], [(0, 0), (0, 1), (1, 0), (1, 1)]))
                else
                  if i.val < 300 then
                    (([(0, 0), (0, 2)], [(1, 0)]), ([], [(1, 1)]))
                  else
                    if i.val < 301 then
                      (([(0, 0), (0, 2)], [(1, 1)]), ([(0, 0), (0, 2)], [(1, 1)]))
                    else
                      (([(0, 0), (0, 1)], [(1, 0), (1, 1)]), ([(0, 1), (0, 2)], [(0, 0), (0, 1), (1, 0), (1, 1)]))
              else
                if i.val < 304 then
                  if i.val < 303 then
                    (([(0, 1), (0, 2)], [(1, 0), (1, 1)]), ([(0, 1), (0, 2)], [(1, 0), (1, 1)]))
                  else
                    (([(0, 0), (0, 1)], [(0, 0)]), ([], [(0, 0)]))
                else
                  if i.val < 305 then
                    (([(0, 0), (0, 2)], [(1, 0), (1, 1)]), ([(0, 1), (0, 2)], [(0, 0), (0, 1)]))
                  else
                    if i.val < 306 then
                      (([(0, 1), (0, 2)], []), ([], [(0, 1)]))
                    else
                      (([(0, 0), (0, 2)], [(1, 0), (1, 1)]), ([(0, 0), (0, 2)], [(0, 1)]))
  else
    if i.val < 460 then
      if i.val < 383 then
        if i.val < 345 then
          if i.val < 326 then
            if i.val < 316 then
              if i.val < 311 then
                if i.val < 309 then
                  if i.val < 308 then
                    (([(0, 1), (0, 2)], [(0, 0), (0, 1), (1, 0)]), ([(0, 0), (0, 2)], [(0, 0), (0, 1)]))
                  else
                    (([(0, 1), (0, 2)], [(0, 0), (0, 1), (1, 0)]), ([(0, 1), (0, 2)], [(1, 0), (1, 1)]))
                else
                  if i.val < 310 then
                    (([(0, 0), (0, 2)], [(1, 0)]), ([(0, 0), (0, 1)], [(0, 0), (0, 1)]))
                  else
                    (([(0, 0), (0, 2)], [(1, 1)]), ([(0, 0), (0, 1)], [(0, 0), (0, 1), (1, 0), (1, 1)]))
              else
                if i.val < 313 then
                  if i.val < 312 then
                    (([(0, 0), (0, 1)], [(1, 0), (1, 1)]), ([(0, 0), (0, 2)], [(0, 0)]))
                  else
                    (([(0, 1), (0, 2)], [(1, 0), (1, 1)]), ([], [(0, 0)]))
                else
                  if i.val < 314 then
                    (([], []), ([(0, 0), (0, 1)], [(0, 0), (0, 1), (1, 1)]))
                  else
                    if i.val < 315 then
                      (([], [(1, 0)]), ([(0, 0), (0, 1)], [(0, 0), (0, 1), (1, 1)]))
                    else
                      (([], [(0, 0), (0, 1), (1, 0), (1, 1)]), ([(0, 0), (0, 1)], [(0, 1), (1, 0), (1, 1)]))
            else
              if i.val < 321 then
                if i.val < 318 then
                  if i.val < 317 then
                    (([(0, 0), (0, 1)], []), ([(0, 0), (0, 1)], [(0, 1), (1, 0), (1, 1)]))
                  else
                    (([(0, 0), (0, 2)], [(1, 0)]), ([(0, 0), (0, 2)], [(0, 0), (0, 1)]))
                else
                  if i.val < 319 then
                    (([(0, 0), (0, 2)], [(1, 1)]), ([(0, 1), (0, 2)], [(1, 0), (1, 1)]))
                  else
                    if i.val < 320 then
                      (([(0, 0), (0, 1)], [(1, 0), (1, 1)]), ([(0, 0), (0, 2)], [(0, 0), (0, 1)]))
                    else
                      (([(0, 1), (0, 2)], [(1, 0), (1, 1)]), ([(0, 0), (0, 2)], [(0, 1)]))
              else
                if i.val < 323 then
                  if i.val < 322 then
                    (([(0, 0), (0, 2)], [(0, 0), (0, 1)]), ([], []))
                  else
                    (([], []), ([], [(0, 0)]))
                else
                  if i.val < 324 then
                    (([], [(1, 0)]), ([(0, 1), (0, 2)], [(0, 0), (0, 1)]))
                  else
                    if i.val < 325 then
                      (([(0, 0), (0, 1)], []), ([(0, 0), (0, 2)], [(0, 1)]))
                    else
                      (([(0, 1), (0, 2)], [(0, 1)]), ([(0, 1), (0, 2)], [(0, 0), (0, 1), (1, 0), (1, 1)]))
          else
            if i.val < 335 then
              if i.val < 330 then
                if i.val < 328 then
                  if i.val < 327 then
                    (([], [(0, 1), (1, 0), (1, 1)]), ([(0, 0), (0, 1)], [(0, 0), (0, 1), (1, 0), (1, 1)]))
                  else
                    (([(0, 0), (0, 1)], [(0, 0)]), ([(0, 0), (0, 2)], [(0, 0)]))
                else
                  if i.val < 329 then
                    (([], [(0, 0), (0, 1), (1, 0)]), ([], [(0, 0), (0, 1), (1, 0), (1, 1)]))
                  else
                    (([(0, 1), (0, 2)], [(1, 1)]), ([(0, 0), (0, 1)], []))
              else
                if i.val < 332 then
                  if i.val < 331 then
                    (([(0, 1), (0, 2)], [(0, 0), (1, 0), (1, 1)]), ([(0, 0), (0, 1)], [(0, 0)]))
                  else
                    (([(0, 1), (0, 2)], [(0, 0), (1, 0), (1, 1)]), ([], [(0, 1), (1, 0), (1, 1)]))
                else
                  if i.val < 333 then
                    (([], [(0, 0), (1, 0), (1, 1)]), ([(0, 0), (0, 1)], [(0, 0)]))
                  else
                    if i.val < 334 then
                      (([(0, 1), (0, 2)], [(0, 1)]), ([], [(0, 1), (1, 0), (1, 1)]))
                    else
                      (([], [(0, 0), (0, 1), (1, 0)]), ([(0, 0), (0, 1)], [(1, 0)]))
            else
              if i.val < 340 then
                if i.val < 337 then
                  if i.val < 336 then
                    (([(0, 0), (0, 1)], [(1, 0)]), ([], [(0, 0), (0, 1), (1, 1)]))
                  else
                    (([(0, 1), (0, 2)], []), ([(0, 0), (0, 1)], [(1, 0)]))
                else
                  if i.val < 338 then
                    (([(0, 0), (0, 2)], [(0, 0), (0, 1)]), ([], [(0, 0), (0, 1), (1, 1)]))
                  else
                    if i.val < 339 then
                      (([], [(0, 1)]), ([(0, 0), (0, 1)], [(0, 1), (1, 0), (1, 1)]))
                    else
                      (([(0, 0), (0, 2)], [(1, 0), (1, 1)]), ([(0, 1), (0, 2)], [(0, 0), (0, 1), (1, 0), (1, 1)]))
              else
                if i.val < 342 then
                  if i.val < 341 then
                    (([], []), ([(0, 1), (0, 2)], [(0, 0), (0, 1), (1, 0)]))
                  else
                    (([], []), ([(0, 1), (0, 2)], [(0, 0), (1, 0), (1, 1)]))
                else
                  if i.val < 343 then
                    (([(0, 1), (0, 2)], [(0, 0), (0, 1)]), ([], []))
                  else
                    if i.val < 344 then
                      (([(0, 0), (0, 2)], [(0, 0)]), ([(0, 0), (0, 2)], [(0, 0), (0, 1)]))
                    else
                      (([(0, 0), (0, 2)], [(0, 1)]), ([], []))
        else
          if i.val < 364 then
            if i.val < 354 then
              if i.val < 349 then
                if i.val < 347 then
                  if i.val < 346 then
                    (([(0, 1), (0, 2)], []), ([], []))
                  else
                    (([], [(0, 0), (0, 1), (1, 0), (1, 1)]), ([], []))
                else
                  if i.val < 348 then
                    (([], []), ([], []))
                  else
                    (([(0, 0), (0, 1)], [(0, 0), (0, 1)]), ([], [(0, 0), (0, 1), (1, 0), (1, 1)]))
              else
                if i.val < 351 then
                  if i.val < 350 then
                    (([(0, 1), (0, 2)], [(0, 0), (0, 1)]), ([(0, 0), (0, 1)], []))
                  else
                    (([(0, 0), (0, 2)], [(0, 0)]), ([], []))
                else
                  if i.val < 352 then
                    (([(0, 0), (0, 2)], [(0, 1)]), ([], [(0, 0)]))
                  else
                    if i.val < 353 then
                      (([(0, 0), (0, 1)], [(0, 0)]), ([], [(0, 0), (1, 0), (1, 1)]))
                    else
                      (([], [(0, 1), (1, 0), (1, 1)]), ([(0, 1), (0, 2)], [(0, 1)]))
            else
              if i.val < 359 then
                if i.val < 356 then
                  if i.val < 355 then
                    (([(0, 0), (0, 1)], [(0, 1), (1, 0), (1, 1)]), ([], [(0, 0), (1, 0), (1, 1)]))
                  else
                    (([(0, 0), (0, 1)], [(0, 1), (1, 0), (1, 1)]), ([(0, 1), (0, 2)], [(0, 1)]))
                else
                  if i.val < 357 then
                    (([(0, 0), (0, 2)], [(0, 0), (0, 1)]), ([], [(0, 0), (0, 1), (1, 0)]))
                  else
                    if i.val < 358 then
                      (([(0, 0), (0, 1)], []), ([(0, 1), (0, 2)], [(1, 1)]))
                    else
                      (([(0, 0), (0, 2)], [(0, 0), (0, 1)]), ([(0, 1), (0, 2)], [(0, 0), (0, 1), (1, 0), (1, 1)]))
              else
                if i.val < 361 then
                  if i.val < 360 then
                    (([], [(0, 0)]), ([(0, 1), (0, 2)], [(0, 0), (1, 0), (1, 1)]))
                  else
                    (([(0, 1), (0, 2)], [(1, 1)]), ([], [(0, 0), (0, 1), (1, 0)]))
                else
                  if i.val < 362 then
                    (([], [(0, 0), (0, 1), (1, 1)]), ([(0, 1), (0, 2)], [(1, 1)]))
                  else
                    if i.val < 363 then
                      (([(0, 0), (0, 1)], [(1, 0)]), ([(0, 1), (0, 2)], []))
                    else
                      (([], [(0, 0), (0, 1), (1, 1)]), ([], [(0, 0), (0, 1), (1, 0), (1, 1)]))
          else
            if i.val < 373 then
              if i.val < 368 then
                if i.val < 366 then
                  if i.val < 365 then
                    (([(0, 0), (0, 1)], [(0, 0), (0, 1)]), ([], []))
                  else
                    (([(0, 1), (0, 2)], [(0, 0), (0, 1)]), ([(0, 0), (0, 2)], [(1, 0), (1, 1)]))
                else
                  if i.val < 367 then
                    (([(0, 0), (0, 1)], [(0, 0), (0, 1)]), ([(0, 1), (0, 2)], []))
                  else
                    (([(0, 1), (0, 2)], [(0, 0), (0, 1)]), ([], [(0, 0), (0, 1), (1, 0), (1, 1)]))
              else
                if i.val < 370 then
                  if i.val < 369 then
                    (([(0, 0), (0, 1)], []), ([], []))
                  else
                    (([(0, 0), (0, 1)], []), ([(0, 0), (0, 2)], [(0, 0), (0, 1)]))
                else
                  if i.val < 371 then
                    (([], [(0, 0)]), ([(0, 0), (0, 2)], [(0, 0), (0, 1)]))
                  else
                    if i.val < 372 then
                      (([], [(0, 0), (0, 1), (1, 0), (1, 1)]), ([], [(0, 0), (0, 1), (1, 0), (1, 1)]))
                    else
                      (([], [(0, 0), (1, 0), (1, 1)]), ([], [(0, 1)]))
            else
              if i.val < 378 then
                if i.val < 375 then
                  if i.val < 374 then
                    (([(0, 1), (0, 2)], [(0, 1)]), ([(0, 0), (0, 2)], [(0, 1)]))
                  else
                    (([(0, 0), (0, 1)], [(0, 0)]), ([(0, 0), (0, 1)], [(0, 0), (0, 1), (1, 0), (1, 1)]))
                else
                  if i.val < 376 then
                    (([], [(1, 1)]), ([(0, 0), (0, 1)], [(0, 0), (0, 1)]))
                  else
                    if i.val < 377 then
                      (([(0, 1), (0, 2)], []), ([(0, 0), (0, 2)], [(0, 0)]))
                    else
                      (([(0, 0), (0, 2)], [(1, 0)]), ([(0, 0), (0, 2)], [(1, 0), (1, 1)]))
              else
                if i.val < 380 then
                  if i.val < 379 then
                    (([(0, 0), (0, 1)], [(1, 0), (1, 1)]), ([(0, 0), (0, 2)], [(1, 0), (1, 1)]))
                  else
                    (([(0, 1), (0, 2)], [(1, 0), (1, 1)]), ([(0, 1), (0, 2)], [(0, 0), (0, 1)]))
                else
                  if i.val < 381 then
                    (([(0, 0), (0, 1)], []), ([(0, 0), (0, 1)], []))
                  else
                    if i.val < 382 then
                      (([(0, 0), (0, 2)], [(1, 1)]), ([], [(1, 0)]))
                    else
                      (([(0, 0), (0, 1)], [(1, 0), (1, 1)]), ([(0, 0), (0, 1)], [(1, 0), (1, 1)]))
      else
        if i.val < 421 then
          if i.val < 402 then
            if i.val < 392 then
              if i.val < 387 then
                if i.val < 385 then
                  if i.val < 384 then
                    (([(0, 1), (0, 2)], [(1, 0), (1, 1)]), ([(0, 0), (0, 1)], [(0, 0), (0, 1), (1, 0), (1, 1)]))
                  else
                    (([], [(0, 1), (1, 0), (1, 1)]), ([], [(0, 0)]))
                else
                  if i.val < 386 then
                    (([(0, 1), (0, 2)], [(0, 0), (1, 0), (1, 1)]), ([], [(0, 0), (1, 0), (1, 1)]))
                  else
                    (([(0, 1), (0, 2)], [(0, 0), (1, 0), (1, 1)]), ([(0, 1), (0, 2)], [(0, 1)]))
              else
                if i.val < 389 then
                  if i.val < 388 then
                    (([(0, 1), (0, 2)], [(0, 1)]), ([(0, 1), (0, 2)], [(0, 1)]))
                  else
                    (([(0, 0), (0, 1)], [(1, 0)]), ([(0, 1), (0, 2)], [(1, 1)]))
                else
                  if i.val < 390 then
                    (([(0, 1), (0, 2)], []), ([], [(0, 0), (0, 1), (1, 0)]))
                  else
                    if i.val < 391 then
                      (([(0, 0), (0, 2)], [(0, 0), (0, 1)]), ([(0, 1), (0, 2)], [(1, 1)]))
                    else
                      (([], [(1, 1)]), ([(0, 1), (0, 2)], [(0, 0), (0, 1), (1, 0)]))
            else
              if i.val < 397 then
                if i.val < 394 then
                  if i.val < 393 then
                    (([(0, 1), (0, 2)], []), ([(0, 1), (0, 2)], [(0, 0), (1, 0), (1, 1)]))
                  else
                    (([(0, 0), (0, 2)], [(1, 0), (1, 1)]), ([(0, 0), (0, 1)], [(0, 1), (1, 0), (1, 1)]))
                else
                  if i.val < 395 then
                    (([(0, 1), (0, 2)], [(0, 0), (0, 1), (1, 0)]), ([(0, 1), (0, 2)], []))
                  else
                    if i.val < 396 then
                      (([(0, 1), (0, 2)], [(0, 0), (0, 1), (1, 0)]), ([], [(0, 0), (0, 1), (1, 0), (1, 1)]))
                    else
                      (([(0, 1), (0, 2)], [(1, 1)]), ([], []))
              else
                if i.val < 399 then
                  if i.val < 398 then
                    (([(0, 0), (0, 1)], [(0, 0)]), ([(0, 0), (0, 1)], [(0, 0)]))
                  else
                    (([(0, 0), (0, 1)], [(0, 1), (1, 0), (1, 1)]), ([(0, 0), (0, 1)], [(0, 0)]))
                else
                  if i.val < 400 then
                    (([(0, 0), (0, 1)], [(0, 1), (1, 0), (1, 1)]), ([], [(0, 1), (1, 0), (1, 1)]))
                  else
                    if i.val < 401 then
                      (([(0, 0), (0, 2)], [(0, 0), (0, 1)]), ([(0, 0), (0, 1)], [(1, 0)]))
                    else
                      (([(0, 0), (0, 1)], []), ([], [(0, 0), (0, 1), (1, 1)]))
          else
            if i.val < 411 then
              if i.val < 406 then
                if i.val < 404 then
                  if i.val < 403 then
                    (([(0, 1), (0, 2)], [(1, 1)]), ([(0, 0), (0, 1)], [(1, 0)]))
                  else
                    (([(0, 0), (0, 2)], [(1, 0), (1, 1)]), ([(0, 1), (0, 2)], [(0, 0), (1, 0), (1, 1)]))
                else
                  if i.val < 405 then
                    (([(0, 0), (0, 1)], [(1, 0)]), ([], []))
                  else
                    (([(0, 0), (0, 1)], [(0, 0), (0, 1), (1, 1)]), ([], [(0, 0), (0, 1), (1, 0), (1, 1)]))
              else
                if i.val < 408 then
                  if i.val < 407 then
                    (([(0, 0), (0, 1)], [(0, 0), (0, 1), (1, 1)]), ([(0, 0), (0, 1)], []))
                  else
                    (([], [(0, 0), (0, 1), (1, 0)]), ([], [(1, 1)]))
                else
                  if i.val < 409 then
                    (([(0, 1), (0, 2)], [(1, 1)]), ([(0, 0), (0, 2)], [(1, 1)]))
                  else
                    if i.val < 410 then
                      (([(0, 0), (0, 1)], [(1, 0)]), ([(0, 0), (0, 1)], [(0, 0), (0, 1), (1, 0), (1, 1)]))
                    else
                      (([(0, 1), (0, 2)], []), ([(0, 0), (0, 2)], [(1, 0)]))
            else
              if i.val < 416 then
                if i.val < 413 then
                  if i.val < 412 then
                    (([], [(0, 1)]), ([(0, 0), (0, 1)], [(1, 0), (1, 1)]))
                  else
                    (([], [(1, 0)]), ([(0, 0), (0, 2)], [(1, 0), (1, 1)]))
                else
                  if i.val < 414 then
                    (([(0, 0), (0, 1)], []), ([(0, 0), (0, 2)], [(1, 0), (1, 1)]))
                  else
                    if i.val < 415 then
                      (([(0, 1), (0, 2)], [(0, 0), (0, 1)]), ([(0, 1), (0, 2)], [(0, 0), (0, 1), (1, 0)]))
                    else
                      (([(0, 0), (0, 2)], [(0, 0)]), ([], [(0, 0), (1, 0), (1, 1)]))
              else
                if i.val < 418 then
                  if i.val < 417 then
                    (([(0, 0), (0, 2)], [(0, 1)]), ([(0, 1), (0, 2)], [(0, 1)]))
                  else
                    (([], []), ([(0, 0), (0, 1)], [(0, 0), (0, 1), (1, 0), (1, 1)]))
                else
                  if i.val < 419 then
                    (([(0, 0), (0, 2)], [(0, 0), (0, 1)]), ([(0, 0), (0, 1)], [(0, 0)]))
                  else
                    if i.val < 420 then
                      (([], []), ([], [(0, 1), (1, 0), (1, 1)]))
                    else
                      (([(0, 0), (0, 1)], [(0, 0), (0, 1)]), ([], [(0, 0), (0, 1), (1, 0)]))
        else
          if i.val < 440 then
            if i.val < 430 then
              if i.val < 425 then
                if i.val < 423 then
                  if i.val < 422 then
                    (([(0, 1), (0, 2)], [(0, 0), (0, 1)]), ([(0, 1), (0, 2)], [(1, 1)]))
                  else
                    (([(0, 0), (0, 2)], [(0, 0)]), ([(0, 1), (0, 2)], [(0, 0), (0, 1), (1, 0), (1, 1)]))
                else
                  if i.val < 424 then
                    (([(0, 0), (0, 2)], [(0, 1)]), ([(0, 1), (0, 2)], [(0, 0), (1, 0), (1, 1)]))
                  else
                    (([], [(0, 0), (0, 1), (1, 0), (1, 1)]), ([(0, 0), (0, 1)], [(1, 0)]))
              else
                if i.val < 427 then
                  if i.val < 426 then
                    (([(0, 0), (0, 2)], [(1, 0)]), ([], []))
                  else
                    (([(0, 0), (0, 1)], [(1, 0), (1, 1)]), ([], [(0, 0), (0, 1), (1, 0), (1, 1)]))
                else
                  if i.val < 428 then
                    (([(0, 1), (0, 2)], [(1, 0), (1, 1)]), ([(0, 0), (0, 1)], []))
                  else
                    if i.val < 429 then
                      (([(0, 0), (0, 2)], [(1, 1)]), ([], []))
                    else
                      (([(0, 1), (0, 2)], [(1, 0), (1, 1)]), ([], []))
            else
              if i.val < 435 then
                if i.val < 432 then
                  if i.val < 431 then
                    (([], [(0, 0), (1, 0), (1, 1)]), ([], [(0, 0), (0, 1), (1, 0), (1, 1)]))
                  else
                    (([(0, 1), (0, 2)], [(0, 1)]), ([(0, 0), (0, 1)], []))
                else
                  if i.val < 433 then
                    (([(0, 0), (0, 1)], [(0, 0)]), ([], [(0, 1), (1, 0), (1, 1)]))
                  else
                    if i.val < 434 then
                      (([], [(1, 1)]), ([(0, 0), (0, 1)], [(0, 0), (0, 1), (1, 1)]))
                    else
                      (([(0, 1), (0, 2)], []), ([(0, 0), (0, 1)], [(0, 0)]))
              else
                if i.val < 437 then
                  if i.val < 436 then
                    (([(0, 0), (0, 2)], [(1, 0), (1, 1)]), ([], [(0, 1), (1, 0), (1, 1)]))
                  else
                    (([(0, 1), (0, 2)], [(0, 0), (0, 1), (1, 0)]), ([(0, 0), (0, 1)], [(1, 0)]))
                else
                  if i.val < 438 then
                    (([(0, 1), (0, 2)], [(0, 0), (0, 1), (1, 0)]), ([], [(0, 0), (0, 1), (1, 1)]))
                  else
                    if i.val < 439 then
                      (([(0, 1), (0, 2)], [(1, 1)]), ([], [(0, 0), (0, 1), (1, 1)]))
                    else
                      (([(0, 0), (0, 2)], [(1, 0)]), ([(0, 0), (0, 1)], [(0, 0), (0, 1), (1, 1)]))
          else
            if i.val < 450 then
              if i.val < 445 then
                if i.val < 442 then
                  if i.val < 441 then
                    (([(0, 0), (0, 1)], [(1, 0), (1, 1)]), ([(0, 0), (0, 1)], [(0, 0)]))
                  else
                    (([(0, 1), (0, 2)], [(1, 0), (1, 1)]), ([], [(0, 1), (1, 0), (1, 1)]))
                else
                  if i.val < 443 then
                    (([(0, 0), (0, 2)], [(1, 1)]), ([(0, 0), (0, 1)], []))
                  else
                    if i.val < 444 then
                      (([(0, 0), (0, 2)], [(1, 0), (1, 1)]), ([(0, 1), (0, 2)], [(1, 1)]))
                    else
                      (([], []), ([], [(0, 0), (0, 1), (1, 1)]))
              else
                if i.val < 447 then
                  if i.val < 446 then
                    (([(0, 0), (0, 2)], [(1, 0), (1, 1)]), ([(0, 0), (0, 2)], [(1, 0), (1, 1)]))
                  else
                    (([], []), ([(0, 1), (0, 2)], [(0, 0), (0, 1), (1, 0), (1, 1)]))
                else
                  if i.val < 448 then
                    (([], []), ([], [(0, 0), (1, 0), (1, 1)]))
                  else
                    if i.val < 449 then
                      (([(0, 0), (0, 2)], [(0, 0), (0, 1)]), ([(0, 1), (0, 2)], [(0, 1)]))
                    else
                      (([(0, 0), (0, 1)], [(0, 0), (0, 1)]), ([(0, 0), (0, 1)], [(0, 0), (0, 1), (1, 1)]))
            else
              if i.val < 455 then
                if i.val < 452 then
                  if i.val < 451 then
                    (([(0, 1), (0, 2)], [(0, 0), (0, 1)]), ([(0, 0), (0, 1)], [(0, 0), (0, 1), (1, 0), (1, 1)]))
                  else
                    (([(0, 0), (0, 2)], [(0, 0)]), ([(0, 0), (0, 1)], [(0, 0)]))
                else
                  if i.val < 453 then
                    (([(0, 0), (0, 2)], [(0, 1)]), ([], [(0, 1), (1, 0), (1, 1)]))
                  else
                    if i.val < 454 then
                      (([], [(0, 0), (0, 1), (1, 0), (1, 1)]), ([(0, 1), (0, 2)], [(1, 1)]))
                    else
                      (([(0, 0), (0, 1)], [(0, 0), (0, 1)]), ([(0, 0), (0, 1)], [(1, 0)]))
              else
                if i.val < 457 then
                  if i.val < 456 then
                    (([(0, 1), (0, 2)], [(0, 0), (0, 1)]), ([], [(0, 0), (0, 1), (1, 1)]))
                  else
                    (([(0, 0), (0, 2)], [(0, 0)]), ([(0, 0), (0, 1)], [(0, 1), (1, 0), (1, 1)]))
                else
                  if i.val < 458 then
                    (([], [(0, 0), (0, 1), (1, 1)]), ([], [(1, 0)]))
                  else
                    if i.val < 459 then
                      (([(0, 0), (0, 1)], [(0, 0), (0, 1)]), ([(0, 0), (0, 1)], [(0, 0), (0, 1)]))
                    else
                      (([(0, 0), (0, 1)], [(0, 0), (0, 1)]), ([(0, 0), (0, 2)], [(0, 0), (0, 1)]))
    else
      if i.val < 537 then
        if i.val < 498 then
          if i.val < 479 then
            if i.val < 469 then
              if i.val < 464 then
                if i.val < 462 then
                  if i.val < 461 then
                    (([(0, 1), (0, 2)], [(0, 0), (0, 1)]), ([(0, 1), (0, 2)], [(1, 0), (1, 1)]))
                  else
                    (([], [(0, 0), (0, 1), (1, 0), (1, 1)]), ([(0, 1), (0, 2)], [(0, 0), (1, 0), (1, 1)]))
                else
                  if i.val < 463 then
                    (([(0, 0), (0, 2)], [(1, 0)]), ([(0, 1), (0, 2)], [(0, 0), (0, 1), (1, 0), (1, 1)]))
                  else
                    (([(0, 0), (0, 2)], [(1, 1)]), ([(0, 1), (0, 2)], [(0, 0), (0, 1), (1, 0)]))
              else
                if i.val < 466 then
                  if i.val < 465 then
                    (([(0, 0), (0, 1)], [(1, 0), (1, 1)]), ([], [(0, 0), (1, 0), (1, 1)]))
                  else
                    (([(0, 1), (0, 2)], [(1, 0), (1, 1)]), ([(0, 1), (0, 2)], [(0, 1)]))
                else
                  if i.val < 467 then
                    (([], []), ([], [(0, 0), (0, 1), (1, 0)]))
                  else
                    if i.val < 468 then
                      (([(0, 0), (0, 2)], [(1, 0), (1, 1)]), ([(0, 0), (0, 1)], [(1, 0)]))
                    else
                      (([(0, 0), (0, 2)], [(1, 0)]), ([(0, 1), (0, 2)], []))
            else
              if i.val < 474 then
                if i.val < 471 then
                  if i.val < 470 then
                    (([(0, 0), (0, 2)], [(1, 1)]), ([(0, 0), (0, 2)], [(0, 0), (0, 1)]))
                  else
                    (([(0, 0), (0, 1)], [(1, 0), (1, 1)]), ([], [(0, 1)]))
                else
                  if i.val < 472 then
                    (([(0, 1), (0, 2)], [(1, 0), (1, 1)]), ([(0, 0), (0, 2)], [(0, 0), (0, 1)]))
                  else
                    if i.val < 473 then
                      (([(0, 0), (0, 1)], [(1, 0), (1, 1)]), ([(0, 1), (0, 2)], []))
                    else
                      (([(0, 1), (0, 2)], [(1, 0), (1, 1)]), ([], [(0, 0), (0, 1), (1, 0), (1, 1)]))
              else
                if i.val < 476 then
                  if i.val < 475 then
                    (([(0, 0), (0, 1)], [(1, 0), (1, 1)]), ([], []))
                  else
                    (([], [(1, 0)]), ([(0, 1), (0, 2)], [(0, 0), (0, 1), (1, 0)]))
                else
                  if i.val < 477 then
                    (([(0, 0), (0, 2)], [(1, 0), (1, 1)]), ([], [(0, 0), (1, 0), (1, 1)]))
                  else
                    if i.val < 478 then
                      (([(0, 0), (0, 1)], []), ([(0, 1), (0, 2)], [(0, 1)]))
                    else
                      (([(0, 1), (0, 2)], [(0, 1)]), ([], [(0, 0), (1, 0), (1, 1)]))
          else
            if i.val < 488 then
              if i.val < 483 then
                if i.val < 481 then
                  if i.val < 480 then
                    (([(0, 0), (0, 1)], [(1, 0)]), ([], [(0, 0), (0, 1), (1, 0)]))
                  else
                    (([(0, 0), (0, 1)], [(0, 0), (0, 1), (1, 1)]), ([], [(0, 0), (0, 1), (1, 0)]))
                else
                  if i.val < 482 then
                    (([(0, 0), (0, 1)], [(0, 0), (0, 1), (1, 1)]), ([(0, 1), (0, 2)], [(1, 1)]))
                  else
                    (([(0, 0), (0, 1)], [(0, 0)]), ([(0, 1), (0, 2)], []))
              else
                if i.val < 485 then
                  if i.val < 484 then
                    (([], [(0, 1), (1, 0), (1, 1)]), ([], [(0, 0), (0, 1), (1, 0), (1, 1)]))
                  else
                    (([], [(0, 0), (0, 1), (1, 0)]), ([(0, 1), (0, 2)], [(0, 0), (0, 1), (1, 0), (1, 1)]))
                else
                  if i.val < 486 then
                    (([], []), ([], [(1, 1)]))
                  else
                    if i.val < 487 then
                      (([], []), ([(0, 1), (0, 2)], []))
                    else
                      (([(0, 0), (0, 2)], [(0, 0)]), ([(0, 0), (0, 1)], [(0, 0), (0, 1)]))
            else
              if i.val < 493 then
                if i.val < 490 then
                  if i.val < 489 then
                    (([(0, 0), (0, 2)], [(0, 1)]), ([(0, 0), (0, 2)], [(1, 0), (1, 1)]))
                  else
                    (([], [(0, 0), (0, 1), (1, 0), (1, 1)]), ([(0, 1), (0, 2)], [(0, 0), (0, 1), (1, 0)]))
                else
                  if i.val < 491 then
                    (([(0, 0), (0, 1)], [(0, 0), (0, 1)]), ([], [(1, 1)]))
                  else
                    if i.val < 492 then
                      (([(0, 0), (0, 2)], [(0, 1)]), ([(0, 1), (0, 2)], [(1, 0), (1, 1)]))
                    else
                      (([], []), ([(0, 1), (0, 2)], [(1, 0), (1, 1)]))
              else
                if i.val < 495 then
                  if i.val < 494 then
                    (([(0, 0), (0, 2)], [(1, 1)]), ([(0, 0), (0, 1)], [(0, 0), (0, 1), (1, 1)]))
                  else
                    (([(0, 0), (0, 1)], [(1, 0), (1, 1)]), ([(0, 0), (0, 1)], [(0, 1), (1, 0), (1, 1)]))
                else
                  if i.val < 496 then
                    (([(0, 1), (0, 2)], [(1, 0), (1, 1)]), ([(0, 0), (0, 1)], [(0, 1), (1, 0), (1, 1)]))
                  else
                    if i.val < 497 then
                      (([], []), ([(0, 0), (0, 2)], [(0, 0), (0, 1)]))
                    else
                      (([(0, 0), (0, 1)], [(0, 0), (0, 1)]), ([(0, 1), (0, 2)], [(0, 0), (0, 1), (1, 0)]))
        else
          if i.val < 517 then
            if i.val < 507 then
              if i.val < 502 then
                if i.val < 500 then
                  if i.val < 499 then
                    (([(0, 0), (0, 2)], [(0, 0)]), ([(0, 1), (0, 2)], [(0, 0), (1, 0), (1, 1)]))
                  else
                    (([(0, 0), (0, 2)], [(0, 0), (0, 1)]), ([(0, 0), (0, 2)], [(0, 0), (0, 1)]))
                else
                  if i.val < 501 then
                    (([], []), ([(0, 0), (0, 2)], [(1, 0), (1, 1)]))
                  else
                    (([], [(0, 0), (0, 1), (1, 0), (1, 1)]), ([], [(1, 1)]))
              else
                if i.val < 504 then
                  if i.val < 503 then
                    (([], [(0, 1)]), ([(0, 0), (0, 1)], [(0, 0), (0, 1)]))
                  else
                    (([(0, 1), (0, 2)], [(1, 0), (1, 1)]), ([(0, 0), (0, 2)], [(1, 1)]))
                else
                  if i.val < 505 then
                    (([], []), ([], [(0, 0), (0, 1), (1, 0), (1, 1)]))
                  else
                    if i.val < 506 then
                      (([(0, 1), (0, 2)], [(0, 0), (0, 1)]), ([(0, 0), (0, 1)], [(0, 0), (0, 1), (1, 1)]))
                    else
                      (([(0, 0), (0, 2)], [(0, 1)]), ([(0, 0), (0, 1)], [(0, 1), (1, 0), (1, 1)]))
            else
              if i.val < 512 then
                if i.val < 509 then
                  if i.val < 508 then
                    (([], [(0, 0)]), ([(0, 1), (0, 2)], [(0, 0), (0, 1)]))
                  else
                    (([], [(0, 1)]), ([], [(0, 0), (0, 1), (1, 0), (1, 1)]))
                else
                  if i.val < 510 then
                    (([(0, 0), (0, 2)], [(0, 1)]), ([(0, 0), (0, 1)], []))
                  else
                    if i.val < 511 then
                      (([(0, 1), (0, 2)], [(1, 0), (1, 1)]), ([], [(1, 0)]))
                    else
                      (([(0, 0), (0, 1)], [(1, 0), (1, 1)]), ([(0, 0), (0, 1)], [(0, 0), (0, 1), (1, 1)]))
              else
                if i.val < 514 then
                  if i.val < 513 then
                    (([], []), ([(0, 0), (0, 1)], [(1, 0)]))
                  else
                    (([(0, 0), (0, 2)], [(1, 0)]), ([(0, 1), (0, 2)], [(0, 0), (0, 1), (1, 0)]))
                else
                  if i.val < 515 then
                    (([(0, 0), (0, 1)], [(1, 0), (1, 1)]), ([(0, 1), (0, 2)], [(0, 0), (1, 0), (1, 1)]))
                  else
                    if i.val < 516 then
                      (([], []), ([(0, 1), (0, 2)], [(0, 0), (0, 1)]))
                    else
                      (([(0, 0), (0, 2)], [(1, 1)]), ([(0, 1), (0, 2)], [(0, 0), (0, 1)]))
          else
            if i.val < 527 then
              if i.val < 522 then
                if i.val < 519 then
                  if i.val < 518 then
                    (([], []), ([], [(0, 1)]))
                  else
                    (([(0, 0), (0, 2)], [(1, 0)]), ([(0, 0), (0, 1)], [(1, 0), (1, 1)]))
                else
                  if i.val < 520 then
                    (([], [(0, 0), (1, 0), (1, 1)]), ([(0, 1), (0, 2)], [(0, 0), (0, 1), (1, 0), (1, 1)]))
                  else
                    if i.val < 521 then
                      (([(0, 1), (0, 2)], [(0, 0), (0, 1)]), ([], [(0, 0)]))
                    else
                      (([(0, 0), (0, 1)], [(0, 0), (0, 1)]), ([(0, 0), (0, 1)], [(0, 1), (1, 0), (1, 1)]))
              else
                if i.val < 524 then
                  if i.val < 523 then
                    (([], [(1, 0)]), ([(0, 1), (0, 2)], [(1, 0), (1, 1)]))
                  else
                    (([], [(1, 1)]), ([], [(0, 0), (0, 1), (1, 0), (1, 1)]))
                else
                  if i.val < 525 then
                    (([], []), ([(0, 0), (0, 1)], [(0, 0)]))
                  else
                    if i.val < 526 then
                      (([], [(0, 0), (0, 1), (1, 0), (1, 1)]), ([(0, 0), (0, 1)], [(0, 0)]))
                    else
                      (([(0, 1), (0, 2)], [(0, 0), (0, 1)]), ([(0, 0), (0, 2)], [(0, 1)]))
            else
              if i.val < 532 then
                if i.val < 529 then
                  if i.val < 528 then
                    (([], [(1, 1)]), ([(0, 0), (0, 1)], [(1, 0), (1, 1)]))
                  else
                    (([], [(0, 0), (0, 1), (1, 0), (1, 1)]), ([], [(0, 1)]))
                else
                  if i.val < 530 then
                    (([], [(0, 0), (0, 1), (1, 0)]), ([(0, 1), (0, 2)], [(1, 1)]))
                  else
                    if i.val < 531 then
                      (([(0, 0), (0, 1)], [(1, 0)]), ([(0, 0), (0, 1)], []))
                    else
                      (([(0, 1), (0, 2)], []), ([(0, 1), (0, 2)], [(1, 1)]))
              else
                if i.val < 534 then
                  if i.val < 533 then
                    (([(0, 0), (0, 1)], [(0, 0)]), ([(0, 0), (0, 1)], []))
                  else
                    (([(0, 0), (0, 2)], [(0, 0)]), ([(0, 1), (0, 2)], [(0, 1)]))
                else
                  if i.val < 535 then
                    (([], [(0, 0), (0, 1), (1, 0), (1, 1)]), ([], [(0, 0), (0, 1), (1, 1)]))
                  else
                    if i.val < 536 then
                      (([(0, 1), (0, 2)], [(1, 0), (1, 1)]), ([(0, 1), (0, 2)], [(0, 0), (1, 0), (1, 1)]))
                    else
                      (([], []), ([(0, 1), (0, 2)], [(0, 1)]))
      else
        if i.val < 575 then
          if i.val < 556 then
            if i.val < 546 then
              if i.val < 541 then
                if i.val < 539 then
                  if i.val < 538 then
                    (([], []), ([(0, 1), (0, 2)], [(1, 1)]))
                  else
                    (([(0, 0), (0, 1)], []), ([(0, 0), (0, 1)], [(1, 0)]))
                else
                  if i.val < 540 then
                    (([(0, 1), (0, 2)], [(1, 1)]), ([(0, 1), (0, 2)], []))
                  else
                    (([], [(0, 0), (0, 1), (1, 1)]), ([(0, 0), (0, 1)], [(1, 0)]))
              else
                if i.val < 543 then
                  if i.val < 542 then
                    (([(0, 0), (0, 2)], [(0, 1)]), ([(0, 0), (0, 1)], [(0, 0)]))
                  else
                    (([], [(0, 0), (0, 1), (1, 0), (1, 1)]), ([], [(0, 0), (0, 1), (1, 0)]))
                else
                  if i.val < 544 then
                    (([(0, 1), (0, 2)], [(0, 1)]), ([(0, 1), (0, 2)], []))
                  else
                    if i.val < 545 then
                      (([], [(0, 0), (0, 1), (1, 0), (1, 1)]), ([], [(0, 0)]))
                    else
                      (([(0, 0), (0, 2)], [(0, 0)]), ([(0, 1), (0, 2)], []))
            else
              if i.val < 551 then
                if i.val < 548 then
                  if i.val < 547 then
                    (([], [(0, 0), (0, 1), (1, 0), (1, 1)]), ([(0, 1), (0, 2)], [(0, 1)]))
                  else
                    (([(0, 0), (0, 2)], [(1, 0)]), ([(0, 0), (0, 1)], [(1, 0)]))
                else
                  if i.val < 549 then
                    (([(0, 0), (0, 2)], [(1, 1)]), ([], [(0, 0), (0, 1), (1, 1)]))
                  else
                    if i.val < 550 then
                      (([(0, 0), (0, 2)], [(1, 0)]), ([], [(0, 0), (0, 1), (1, 0)]))
                    else
                      (([(0, 0), (0, 2)], [(1, 1)]), ([(0, 1), (0, 2)], [(1, 1)]))
              else
                if i.val < 553 then
                  if i.val < 552 then
                    (([], [(0, 0), (0, 1), (1, 0), (1, 1)]), ([], [(1, 0)]))
                  else
                    (([], [(0, 1)]), ([], [(0, 0), (1, 0), (1, 1)]))
                else
                  if i.val < 554 then
                    (([(0, 1), (0, 2)], [(1, 0), (1, 1)]), ([(0, 0), (0, 1)], [(1, 0)]))
                  else
                    if i.val < 555 then
                      (([], [(0, 0)]), ([(0, 0), (0, 1)], [(0, 0)]))
                    else
                      (([], [(0, 1)]), ([(0, 1), (0, 2)], []))
          else
            if i.val < 565 then
              if i.val < 560 then
                if i.val < 558 then
                  if i.val < 557 then
                    (([(0, 1), (0, 2)], [(1, 0), (1, 1)]), ([(0, 1), (0, 2)], [(0, 0), (0, 1), (1, 0)]))
                  else
                    (([(0, 0), (0, 1)], [(1, 0), (1, 1)]), ([], [(0, 0), (0, 1), (1, 0)]))
                else
                  if i.val < 559 then
                    (([], [(0, 0), (0, 1), (1, 0), (1, 1)]), ([], [(0, 1), (1, 0), (1, 1)]))
                  else
                    (([(0, 0), (0, 2)], [(1, 0)]), ([(0, 1), (0, 2)], [(1, 1)]))
              else
                if i.val < 562 then
                  if i.val < 561 then
                    (([], [(0, 0), (1, 0), (1, 1)]), ([(0, 1), (0, 2)], [(0, 1)]))
                  else
                    (([(0, 1), (0, 2)], []), ([(0, 1), (0, 2)], [(0, 1)]))
                else
                  if i.val < 563 then
                    (([(0, 1), (0, 2)], [(0, 0), (0, 1)]), ([], [(0, 1), (1, 0), (1, 1)]))
                  else
                    if i.val < 564 then
                      (([], [(1, 0)]), ([(0, 0), (0, 1)], []))
                    else
                      (([], [(1, 1)]), ([(0, 1), (0, 2)], [(1, 1)]))
            else
              if i.val < 570 then
                if i.val < 567 then
                  if i.val < 566 then
                    (([], [(0, 0)]), ([], [(0, 1), (1, 0), (1, 1)]))
                  else
                    (([(0, 0), (0, 1)], [(1, 0), (1, 1)]), ([(0, 1), (0, 2)], [(1, 1)]))
                else
                  if i.val < 568 then
                    (([], [(0, 0)]), ([(0, 0), (0, 1)], []))
                  else
                    if i.val < 569 then
                      (([], [(0, 1)]), ([(0, 1), (0, 2)], [(0, 1)]))
                    else
                      (([(0, 1), (0, 2)], [(1, 0), (1, 1)]), ([], [(0, 0), (0, 1), (1, 1)]))
              else
                if i.val < 572 then
                  if i.val < 571 then
                    (([(0, 1), (0, 2)], [(0, 0), (0, 1)]), ([(0, 1), (0, 2)], [(0, 0), (1, 0), (1, 1)]))
                  else
                    (([(0, 0), (0, 1)], [(0, 0), (0, 1)]), ([], [(0, 0), (1, 0), (1, 1)]))
                else
                  if i.val < 573 then
                    (([], [(1, 0)]), ([(0, 0), (0, 1)], [(1, 0)]))
                  else
                    if i.val < 574 then
                      (([], [(1, 1)]), ([(0, 1), (0, 2)], []))
                    else
                      (([(0, 0), (0, 1)], [(0, 0), (0, 1)]), ([(0, 0), (0, 2)], [(0, 0)]))
        else
          if i.val < 594 then
            if i.val < 584 then
              if i.val < 579 then
                if i.val < 577 then
                  if i.val < 576 then
                    (([], [(1, 0)]), ([], [(0, 0), (0, 1), (1, 0), (1, 1)]))
                  else
                    (([], [(0, 0), (0, 1), (1, 0), (1, 1)]), ([], [(0, 0), (1, 0), (1, 1)]))
                else
                  if i.val < 578 then
                    (([(0, 0), (0, 2)], [(1, 1)]), ([(0, 0), (0, 1)], [(1, 0)]))
                  else
                    (([(0, 0), (0, 1)], []), ([(0, 0), (0, 1)], [(0, 0)]))
              else
                if i.val < 581 then
                  if i.val < 580 then
                    (([], [(0, 1), (1, 0), (1, 1)]), ([(0, 0), (0, 1)], [(0, 0)]))
                  else
                    (([(0, 0), (0, 1)], [(1, 0), (1, 1)]), ([(0, 0), (0, 2)], [(1, 0)]))
                else
                  if i.val < 582 then
                    (([], [(0, 0)]), ([], [(0, 0), (0, 1), (1, 0), (1, 1)]))
                  else
                    if i.val < 583 then
                      (([(0, 0), (0, 1)], [(1, 0), (1, 1)]), ([], [(1, 1)]))
                    else
                      (([(0, 0), (0, 1)], [(0, 0), (0, 1)]), ([(0, 0), (0, 1)], [(0, 0)]))
            else
              if i.val < 589 then
                if i.val < 586 then
                  if i.val < 585 then
                    (([], [(1, 0)]), ([], [(0, 0), (0, 1), (1, 1)]))
                  else
                    (([], [(1, 1)]), ([(0, 0), (0, 1)], [(1, 0)]))
                else
                  if i.val < 587 then
                    (([], [(0, 0)]), ([(0, 1), (0, 2)], [(0, 1)]))
                  else
                    if i.val < 588 then
                      (([(0, 1), (0, 2)], [(1, 0), (1, 1)]), ([(0, 1), (0, 2)], [(1, 1)]))
                    else
                      (([], [(0, 0), (0, 1), (1, 0), (1, 1)]), ([(0, 0), (0, 1)], [(0, 0), (0, 1), (1, 0), (1, 1)]))
              else
                if i.val < 591 then
                  if i.val < 590 then
                    (([], [(0, 1)]), ([(0, 0), (0, 1)], [(0, 0)]))
                  else
                    (([(0, 0), (0, 1)], [(1, 0), (1, 1)]), ([(0, 0), (0, 1)], [(1, 0)]))
                else
                  if i.val < 592 then
                    (([], [(0, 0), (0, 1), (1, 0), (1, 1)]), ([(0, 1), (0, 2)], [(0, 0), (0, 1), (1, 0), (1, 1)]))
                  else
                    if i.val < 593 then
                      (([(0, 1), (0, 2)], [(0, 0), (0, 1), (1, 0), (1, 1)]), ([], [(0, 0), (0, 1), (1, 0), (1, 1)]))
                    else
                      (([(0, 0), (0, 1)], [(0, 0), (0, 1), (1, 0), (1, 1)]), ([], [(0, 1), (1, 0), (1, 1)]))
          else
            if i.val < 604 then
              if i.val < 599 then
                if i.val < 596 then
                  if i.val < 595 then
                    (([(0, 1), (0, 2)], [(0, 0), (0, 1)]), ([(0, 1), (0, 2)], [(0, 1)]))
                  else
                    (([], [(1, 0)]), ([(0, 1), (0, 2)], [(1, 1)]))
                else
                  if i.val < 597 then
                    (([(0, 0), (0, 1)], [(0, 0), (0, 1)]), ([], [(0, 1)]))
                  else
                    if i.val < 598 then
                      (([(0, 0), (0, 1)], [(0, 0), (0, 1), (1, 0), (1, 1)]), ([], [(0, 0), (0, 1), (1, 1)]))
                    else
                      (([(0, 0), (0, 2)], [(1, 0), (1, 1)]), ([(0, 0), (0, 2)], [(0, 0), (0, 1)]))
              else
                if i.val < 601 then
                  if i.val < 600 then
                    (([(0, 0), (0, 2)], [(0, 0), (0, 1)]), ([(0, 0), (0, 2)], [(1, 0), (1, 1)]))
                  else
                    (([], [(1, 1)]), ([], [(0, 0), (0, 1), (1, 0)]))
                else
                  if i.val < 602 then
                    (([(0, 0), (0, 1)], [(0, 0), (0, 1)]), ([(0, 1), (0, 2)], [(0, 1)]))
                  else
                    if i.val < 603 then
                      (([(0, 1), (0, 2)], [(0, 0), (0, 1)]), ([(0, 0), (0, 1)], [(0, 0)]))
                    else
                      (([(0, 1), (0, 2)], [(0, 0), (0, 1), (1, 0), (1, 1)]), ([], [(0, 0), (1, 0), (1, 1)]))
            else
              if i.val < 609 then
                if i.val < 606 then
                  if i.val < 605 then
                    (([(0, 0), (0, 1)], [(0, 0), (0, 1), (1, 0), (1, 1)]), ([(0, 0), (0, 1)], [(0, 0)]))
                  else
                    (([(0, 1), (0, 2)], [(0, 0), (0, 1), (1, 0), (1, 1)]), ([(0, 1), (0, 2)], [(1, 1)]))
                else
                  if i.val < 607 then
                    (([(0, 1), (0, 2)], [(0, 0), (0, 1), (1, 0), (1, 1)]), ([(0, 1), (0, 2)], [(0, 1)]))
                  else
                    if i.val < 608 then
                      (([(0, 1), (0, 2)], [(0, 0), (0, 1), (1, 0), (1, 1)]), ([], [(0, 0), (0, 1), (1, 0)]))
                    else
                      (([(0, 0), (0, 1)], [(0, 0), (0, 1), (1, 0), (1, 1)]), ([(0, 0), (0, 1)], [(1, 0)]))
              else
                if i.val < 611 then
                  if i.val < 610 then
                    (([(0, 0), (0, 1)], [(0, 0), (0, 1), (1, 0), (1, 1)]), ([], [(0, 0), (0, 1), (1, 0), (1, 1)]))
                  else
                    (([(0, 0), (0, 1)], [(0, 0), (0, 1), (1, 0), (1, 1)]), ([(0, 0), (0, 1)], []))
                else
                  if i.val < 612 then
                    (([], [(0, 0), (0, 1), (1, 0), (1, 1)]), ([(0, 0), (0, 1)], []))
                  else
                    if i.val < 613 then
                      (([], [(0, 0), (0, 1), (1, 0), (1, 1)]), ([(0, 1), (0, 2)], []))
                    else
                      (([(0, 1), (0, 2)], [(0, 0), (0, 1), (1, 0), (1, 1)]), ([(0, 1), (0, 2)], []))

def next (i : State) (d : Fin 2 × Fin 2) : State :=
  let (a,b,c,e) := successors i
  if d.1 = 0 then if d.2 = 0 then a else b
  else if d.2 = 0 then c else e


set_option maxRecDepth 100000 in
set_option maxHeartbeats 3000000 in
theorem initial_labels : label 0 = ((q,[]),([],q)) := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 3000000 in
private theorem step_00 : ∀ i : State,
    stepLabels (0,0) (label i) = label (next i (0,0)) := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 3000000 in
private theorem step_01 : ∀ i : State,
    stepLabels (0,1) (label i) = label (next i (0,1)) := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 3000000 in
private theorem step_10 : ∀ i : State,
    stepLabels (1,0) (label i) = label (next i (1,0)) := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 3000000 in
private theorem step_11 : ∀ i : State,
    stepLabels (1,1) (label i) = label (next i (1,1)) := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 3000000 in
theorem step_checked (i : State) (d : Fin 2 × Fin 2) :
    stepLabels (d.1.val,d.2.val) (label i) = label (next i d) := by
  rcases d with ⟨x,y⟩
  fin_cases x <;> fin_cases y
  · exact step_00 i
  · exact step_01 i
  · exact step_10 i
  · exact step_11 i

set_option maxRecDepth 100000 in
set_option maxHeartbeats 3000000 in
theorem weight_checked : ∀ i : State, (weight (label i) : ℤ) = v0 i := by
  decide +kernel


end A328078.Compatibility

end

section

namespace A328078.WallSeries

open A328078.Geometry OMA.S_oeis_a328078 MvPowerSeries

abbrev Series := MvPowerSeries (Fin 2) (ZMod 2)
abbrev Poly := MvPolynomial (Fin 2) (ZMod 2)

noncomputable abbrev X : Series := MvPowerSeries.X (0 : Fin 2)
noncomputable abbrev Y : Series := MvPowerSeries.X (1 : Fin 2)

def bit (b : Bool) : ZMod 2 := if b then 1 else 0

@[simp] theorem bit_false : bit false = 0 := rfl
@[simp] theorem bit_true : bit true = 1 := rfl

private theorem xor_cancel (b c : Bool) : bit (b != c) + bit b = bit c := by
  cases b <;> cases c <;> decide

private theorem bit_cancel (b : Bool) : bit b + bit b = 0 := by
  cases b <;> decide

noncomputable def exponent (i j : ℕ) : Fin 2 →₀ ℕ :=
  Finsupp.single 0 i + Finsupp.single 1 j

@[simp] theorem exponent_zero (i j : ℕ) : exponent i j 0 = i := by
  simp [exponent]

@[simp] theorem exponent_one (i j : ℕ) : exponent i j 1 = j := by
  simp [exponent]

private theorem exponent_reconstruct (d : Fin 2 →₀ ℕ) :
    exponent (d 0) (d 1) = d := by
  ext k
  fin_cases k <;> simp

private theorem exponent_double (i j : ℕ) :
    exponent (2*i) (2*j) = 2 • exponent i j := by
  ext k
  fin_cases k <;> simp [Finsupp.smul_apply]

def verticalSeries (m : WallModel) : Series :=
  fun d => bit (m.vertical (d 0) (d 1))

def horizontalSeries (m : WallModel) : Series :=
  fun d => bit (m.horizontal (d 0) (d 1))

private def verticalEven (m : WallModel) : Series :=
  fun d => if d 1 % 2 = 0 then bit (m.vertical (d 0) (d 1)) else 0

private noncomputable abbrev atXY (f : Series) (i j : ℕ) : ZMod 2 :=
  coeff (exponent i j) f

@[simp] theorem coeff_verticalSeries (m : WallModel) (i j : ℕ) :
    atXY (verticalSeries m) i j = bit (m.vertical i j) := by
  change bit (m.vertical (exponent i j 0) (exponent i j 1)) = _
  simp

@[simp] theorem coeff_horizontalSeries (m : WallModel) (i j : ℕ) :
    atXY (horizontalSeries m) i j = bit (m.horizontal i j) := by
  change bit (m.horizontal (exponent i j 0) (exponent i j 1)) = _
  simp

@[simp] private theorem coeff_verticalEven (m : WallModel) (i j : ℕ) :
    atXY (verticalEven m) i j = if j%2=0 then bit (m.vertical i j) else 0 := by
  change (if exponent i j 1 % 2 = 0 then bit (m.vertical (exponent i j 0) (exponent i j 1)) else 0) = _
  simp

private theorem atXY_Xpow_mul (f : Series) (d i j : ℕ) :
    atXY (X^d * f) i j =
      if d ≤ i then atXY f (i-d) j else 0 := by
  unfold atXY
  rw [X_pow_eq, coeff_monomial_mul]
  have hle : Finsupp.single (0 : Fin 2) d ≤ exponent i j ↔ d ≤ i := by
    constructor
    · intro h
      simpa using h 0
    · intro h k
      fin_cases k <;> simp [h]
  have hsub : exponent i j - Finsupp.single 0 d = exponent (i-d) j := by
    ext k
    fin_cases k <;> simp [Finsupp.tsub_apply]
  simp only [hle, hsub, one_mul]

private theorem atXY_Ypow_mul (f : Series) (d i j : ℕ) :
    atXY (Y^d * f) i j =
      if d ≤ j then atXY f i (j-d) else 0 := by
  unfold atXY
  rw [X_pow_eq, coeff_monomial_mul]
  have hle : Finsupp.single (1 : Fin 2) d ≤ exponent i j ↔ d ≤ j := by
    constructor
    · intro h
      simpa using h 1
    · intro h k
      fin_cases k <;> simp [h]
  have hsub : exponent i j - Finsupp.single 1 d = exponent i (j-d) := by
    ext k
    fin_cases k <;> simp [Finsupp.tsub_apply]
  simp only [hle, hsub, one_mul]

private theorem atXY_X_mul (f : Series) (i j : ℕ) :
    atXY (X * f) i j =
      if 1 ≤ i then atXY f (i-1) j else 0 := by
  simpa only [pow_one] using atXY_Xpow_mul f 1 i j

private theorem atXY_Y_mul (f : Series) (i j : ℕ) :
    atXY (Y * f) i j =
      if 1 ≤ j then atXY f i (j-1) else 0 := by
  simpa only [pow_one] using atXY_Ypow_mul f 1 i j

theorem expand_two_eq_square (f : Series) : expand 2 (by decide) f = f^2 := by
  simpa only [ZMod.frobenius_zmod, MvPowerSeries.map_id, RingHom.id_apply] using
    (MvPowerSeries.map_frobenius_expand 2 (by decide) (f := f))

private theorem atXY_square (f : Series) (i j : ℕ) :
    atXY (f^2) i j =
      if i%2=0 ∧ j%2=0 then atXY f (i/2) (j/2) else 0 := by
  rw [← expand_two_eq_square]
  by_cases hi : i%2=0
  · by_cases hj : j%2=0
    · have hEq : exponent i j = 2 • exponent (i/2) (j/2) := by
        rw [← exponent_double]
        congr 1 <;> omega
      rw [if_pos ⟨hi,hj⟩]
      change coeff (exponent i j) (expand 2 (by decide) f) = _
      rw [hEq, coeff_expand_smul]
    · rw [if_neg (by tauto)]
      exact coeff_expand_of_not_dvd 2 (by decide) f (i := (1 : Fin 2))
        (by simp; omega)
  · rw [if_neg (by tauto)]
    exact coeff_expand_of_not_dvd 2 (by decide) f (i := (0 : Fin 2))
      (by simp; omega)


private theorem v_even_x (m : WallModel) (i j : ℕ) :
    m.vertical (2*i) j = m.vertical i (j/2) := by
  rw [m.v_eq (2*i) j]
  simp [show (2*i)%2=0 by omega, show (2*i)/2=i by omega]

private theorem v_odd_x (m : WallModel) (i j : ℕ) :
    m.vertical (2*i+1) j = penDown (m.horizontal i) (j/2) := by
  rw [m.v_eq (2*i+1) j]
  simp [show (2*i+1)%2=1 by omega, show (2*i+1)/2=i by omega]

private theorem h_even_y (m : WallModel) (i j : ℕ) :
    m.horizontal i (2*j) = m.horizontal (i/2) j := by
  rw [m.h_eq i (2*j)]
  simp [show (2*j)%2=0 by omega, show (2*j)/2=j by omega]

private theorem h_odd_y (m : WallModel) (i j : ℕ) :
    m.horizontal i (2*j+1) = penDown (fun t => m.vertical t (2*j+1)) i := by
  rw [m.h_eq i (2*j+1)]
  simp [show (2*j+1)%2=1 by omega]

private theorem h_axis (m : WallModel) (i : ℕ) : m.horizontal i 0 = true := by
  induction i using Nat.strong_induction_on with
  | h i ih =>
    rcases Nat.eq_zero_or_pos i with rfl | hi
    · exact m.h_zero
    · rw [m.h_eq i 0]
      simp only [Nat.zero_mod, if_true, Nat.zero_div]
      exact ih (i/2) (by omega)

private theorem v_axis (m : WallModel) (j : ℕ) : m.vertical 0 j = true := by
  simpa using (m.transpose 0 j).1.trans (h_axis m j)

private theorem v_odd_delta (m : WallModel) (i j : ℕ) :
    bit (m.vertical (2*i+1) (2*j)) +
      (if 1 ≤ 2*j then bit (m.vertical (2*i+1) (2*j-1)) else 0) =
        bit (m.horizontal i j) := by
  cases j with
  | zero => simp [v_odd_x, penDown, h_axis]
  | succ j =>
    rw [if_pos (by omega), show 2*(j+1)-1=2*j+1 by omega]
    simp only [v_odd_x, show (2*(j+1))/2=j+1 by omega, show (2*j+1)/2=j by omega]
    rw [penDown_succ]
    exact xor_cancel _ _

private theorem h_odd_delta (m : WallModel) (i j : ℕ) :
    bit (m.horizontal i (2*j+1)) +
      (if 1 ≤ i then bit (m.horizontal (i-1) (2*j+1)) else 0) =
        bit (m.vertical i (2*j+1)) := by
  cases i with
  | zero => simp [h_odd_y, penDown, v_axis]
  | succ i =>
    rw [if_pos (by omega), Nat.add_sub_cancel]
    simp only [h_odd_y, penDown_succ]
    exact xor_cancel _ _

private theorem ext_xy {f g : Series}
    (h : ∀ i j, atXY f i j = atXY g i j) : f = g := by
  apply MvPowerSeries.ext
  intro d
  simpa only [atXY, exponent_reconstruct] using h (d 0) (d 1)

private theorem square_even_even (f : Series) (i j : ℕ) :
    atXY (f^2) (2*i) (2*j) = atXY f i j := by
  simp [atXY_square, show (2*i)%2=0 by omega, show (2*j)%2=0 by omega,
    show (2*i)/2=i by omega, show (2*j)/2=j by omega]

private theorem square_odd_x (f : Series) (i j : ℕ) :
    atXY (f^2) (2*i+1) j = 0 := by
  simp [atXY_square, show (2*i+1)%2=1 by omega]

private theorem square_odd_y (f : Series) (i j : ℕ) :
    atXY (f^2) i (2*j+1) = 0 := by
  simp [atXY_square, show (2*j+1)%2=1 by omega]

private theorem square_shift_X_even (f : Series) (i j : ℕ) :
    atXY (X*f^2) (2*i) j = 0 := by
  rw [atXY_X_mul]
  split
  · rename_i hi
    rw [atXY_square, if_neg (by omega)]
  · rfl

private theorem square_shift_X_odd (f : Series) (i j : ℕ) :
    atXY (X*f^2) (2*i+1) j = atXY (f^2) (2*i) j := by
  rw [atXY_X_mul, if_pos (by omega), Nat.add_sub_cancel]

private theorem square_shift_Y2_odd_y (f : Series) (i j : ℕ) :
    atXY (Y^2*f^2) i (2*j+1) = 0 := by
  rw [atXY_Ypow_mul]
  split
  · rename_i hj
    rw [atXY_square, if_neg (by omega)]
  · rfl

private theorem square_shift_Y2_odd_x (f : Series) (i j : ℕ) :
    atXY (Y^2*f^2) (2*i+1) j = 0 := by
  rw [atXY_Ypow_mul]
  simp only [square_odd_x, ite_self]

private theorem square_shift_Y2_even_even (f : Series) (i j : ℕ) :
    atXY (Y^2*f^2) (2*i) (2*j) =
      if 1 ≤ j then atXY f i (j-1) else 0 := by
  rw [atXY_Ypow_mul, show 2*j-2=2*(j-1) by omega, square_even_even]
  simp only [show 2 ≤ 2*j ↔ 1 ≤ j by omega]

private theorem square_shift_X2_odd_y (f : Series) (i j : ℕ) :
    atXY (X^2*f^2) i (2*j+1) = 0 := by
  rw [atXY_Xpow_mul]
  simp only [square_odd_y, ite_self]

private theorem square_shift_X2_odd_x (f : Series) (i j : ℕ) :
    atXY (X^2*f^2) (2*i+1) j = 0 := by
  rw [atXY_Xpow_mul]
  split
  · rename_i hi
    rw [atXY_square, if_neg (by omega)]
  · rfl

private theorem square_shift_X2_even_even (f : Series) (i j : ℕ) :
    atXY (X^2*f^2) (2*i) (2*j) =
      if 1 ≤ i then atXY f (i-1) j else 0 := by
  rw [atXY_Xpow_mul, show 2*i-2=2*(i-1) by omega, square_even_even]
  simp only [show 2 ≤ 2*i ↔ 1 ≤ i by omega]

private theorem integer_parity (n : ℕ) : ∃ m, n = 2*m ∨ n = 2*m+1 :=
  ⟨n/2, by omega⟩


private theorem atXY_add (f g : Series) (i j : ℕ) :
    atXY (f+g) i j = atXY f i j + atXY g i j :=
  map_add (coeff (exponent i j)) f g

/-- Multiply the vertical wall series equation by the prefix denominator. -/
theorem vertical_identity (m : WallModel) :
    (1+Y) * verticalSeries m =
      (1+Y^2) * (verticalSeries m)^2 + X * (horizontalSeries m)^2 := by
  apply ext_xy
  intro i j
  simp only [add_mul, one_mul, atXY_add]
  rw [atXY_Y_mul]
  rcases integer_parity i with ⟨i,rfl | rfl⟩ <;> rcases integer_parity j with ⟨j,rfl | rfl⟩
  · simp only [coeff_verticalSeries, square_even_even, square_shift_Y2_even_even,
      square_shift_X_even, add_zero]
    rw [v_even_x, show (2*j)/2=j by omega]
    congr 1
    by_cases hj : 1 ≤ j
    · rw [if_pos hj, if_pos (by omega : 1 ≤ 2*j), v_even_x, show (2*j-1)/2=j-1 by omega]
    · rw [if_neg hj, if_neg (by omega : ¬1 ≤ 2*j)]
  · simp only [coeff_verticalSeries, square_odd_y, square_shift_Y2_odd_y,
      square_shift_X_even, add_zero]
    rw [if_pos (by omega), Nat.add_sub_cancel, m.vertical_pair, bit_cancel]
  · simp only [coeff_verticalSeries, square_odd_x, square_shift_Y2_odd_x,
      square_shift_X_odd, square_even_even, coeff_horizontalSeries, zero_add]
    exact v_odd_delta m i j
  · simp only [coeff_verticalSeries, square_odd_x, square_shift_Y2_odd_x,
      square_shift_X_odd, square_odd_y, add_zero]
    rw [if_pos (by omega), Nat.add_sub_cancel, m.vertical_pair, bit_cancel]

private theorem coeff_Y_verticalEven_even (m : WallModel) (i j : ℕ) :
    atXY (Y*verticalEven m) i (2*j) = 0 := by
  rw [atXY_Y_mul]
  split
  · rename_i h
    rw [coeff_verticalEven, if_neg (by omega)]
  · rfl

private theorem coeff_Y_verticalEven_odd (m : WallModel) (i j : ℕ) :
    atXY (Y*verticalEven m) i (2*j+1) = bit (m.vertical i (2*j+1)) := by
  rw [atXY_Y_mul, if_pos (by omega), Nat.add_sub_cancel, coeff_verticalEven,
    if_pos (by omega), m.vertical_pair]

private theorem vertical_interleave (m : WallModel) :
    (1+Y) * verticalEven m = verticalSeries m := by
  apply ext_xy
  intro i j
  simp only [add_mul, one_mul, atXY_add, coeff_verticalSeries]
  rcases integer_parity j with ⟨j,rfl | rfl⟩
  · rw [coeff_verticalEven, if_pos (by omega), coeff_Y_verticalEven_even, add_zero]
  · rw [coeff_verticalEven, if_neg (by omega), coeff_Y_verticalEven_odd, zero_add]

private theorem horizontal_identity_even_part (m : WallModel) :
    (1+X) * horizontalSeries m =
      (1+X^2) * (horizontalSeries m)^2 + Y * verticalEven m := by
  apply ext_xy
  intro i j
  simp only [add_mul, one_mul, atXY_add]
  rw [atXY_X_mul]
  rcases integer_parity j with ⟨j,rfl | rfl⟩
  · rcases integer_parity i with ⟨i,rfl | rfl⟩
    · simp only [coeff_horizontalSeries, square_even_even, square_shift_X2_even_even,
        coeff_Y_verticalEven_even, add_zero]
      rw [h_even_y, show (2*i)/2=i by omega]
      congr 1
      by_cases hi : 1 ≤ i
      · rw [if_pos hi, if_pos (by omega : 1 ≤ 2*i), h_even_y, show (2*i-1)/2=i-1 by omega]
      · rw [if_neg hi, if_neg (by omega : ¬1 ≤ 2*i)]
    · simp only [coeff_horizontalSeries, square_odd_x, square_shift_X2_odd_x,
        coeff_Y_verticalEven_even, add_zero]
      rw [if_pos (by omega), Nat.add_sub_cancel, h_even_y, h_even_y,
        show (2*i+1)/2=i by omega, show (2*i)/2=i by omega, bit_cancel]
  · simp only [coeff_horizontalSeries, square_odd_y, square_shift_X2_odd_y,
      coeff_Y_verticalEven_odd, zero_add]
    exact h_odd_delta m i j

/-- Multiply the horizontal wall series equation by both prefix denominators. -/
theorem horizontal_identity (m : WallModel) :
    (1+X)*(1+Y) * horizontalSeries m =
      (1+X^2)*(1+Y) * (horizontalSeries m)^2 + Y * verticalSeries m := by
  calc
    _ = (1+Y) * ((1+X) * horizontalSeries m) := by ring
    _ = (1+Y) * ((1+X^2) * (horizontalSeries m)^2 + Y * verticalEven m) :=
      congrArg _ (horizontal_identity_even_part m)
    _ = (1+X^2)*(1+Y) * (horizontalSeries m)^2 + Y * ((1+Y) * verticalEven m) := by ring
    _ = _ := by rw [vertical_interleave]


noncomputable def Q : Poly := (1+MvPolynomial.X 0)*(1+MvPolynomial.X 1)^2
noncomputable def M00 : Poly := (1+MvPolynomial.X 0)*(1+MvPolynomial.X 1)^3
noncomputable def M01 : Poly := MvPolynomial.X 0*(1+MvPolynomial.X 0)*(1+MvPolynomial.X 1)
noncomputable def M10 : Poly := MvPolynomial.X 1*(1+MvPolynomial.X 1)^2
noncomputable def M11 : Poly :=
  (1+MvPolynomial.X 0)^2*(1+MvPolynomial.X 1)^2 + MvPolynomial.X 0*MvPolynomial.X 1

theorem q_constant : constantCoeff (Q : Series) = 1 := by
  simp [Q, constantCoeff_X]

private theorem nonzero_const_one {f : Series} (h : constantCoeff f = 1) : f ≠ 0 := by
  intro hzero
  rw [hzero, map_zero] at h
  exact zero_ne_one h

noncomputable def normalV (m : WallModel) : Series := (Q : Series)⁻¹ * verticalSeries m
noncomputable def normalH (m : WallModel) : Series := (Q : Series)⁻¹ * horizontalSeries m

theorem vertical_factor (m : WallModel) : verticalSeries m = (Q : Series)*normalV m := by
  rw [normalV, ← mul_assoc, MvPowerSeries.mul_inv_cancel _ (by rw [q_constant]; exact one_ne_zero), one_mul]

theorem horizontal_factor (m : WallModel) : horizontalSeries m = (Q : Series)*normalH m := by
  rw [normalH, ← mul_assoc, MvPowerSeries.mul_inv_cancel _ (by rw [q_constant]; exact one_ne_zero), one_mul]

theorem normalV_constant (m : WallModel) : constantCoeff (normalV m) = 1 := by
  rw [normalV, map_mul, constantCoeff_inv, q_constant, inv_one, one_mul]
  change bit (m.vertical 0 0) = 1
  rw [m.v_zero, bit_true]

theorem normalH_constant (m : WallModel) : constantCoeff (normalH m) = 1 := by
  rw [normalH, map_mul, constantCoeff_inv, q_constant, inv_one, one_mul]
  change bit (m.horizontal 0 0) = 1
  rw [m.h_zero, bit_true]

private theorem one_add_square (f : Series) : (1+f)^2 = 1+f^2 := by
  have htwo : (2 : Series) = 0 := by
    change ((2 : ℕ) : Series) = 0
    rw [← map_natCast (C : ZMod 2 →+* Series), show ((2 : ℕ) : ZMod 2) = 0 by decide, map_zero]
  calc
    _ = 1 + 2*f + f^2 := by ring
    _ = _ := by rw [htwo, zero_mul, add_zero]

/-- The first polynomial Cartier equation for the normalized wall series. -/
theorem normalized_vertical (m : WallModel) :
    normalV m = (M00 : Series) * expand 2 (by decide) (normalV m) +
      (M01 : Series) * expand 2 (by decide) (normalH m) := by
  simp only [expand_two_eq_square]
  have hv := vertical_identity m
  rw [← one_add_square Y, vertical_factor m, horizontal_factor m] at hv
  have hn : (1+Y)*(Q : Series) ≠ 0 := nonzero_const_one (by simp [q_constant,constantCoeff_X])
  apply mul_left_cancel₀ hn
  calc
    _ = (1+Y) * ((Q : Series)*normalV m) := by ring
    _ = (1+Y)^2 * ((Q : Series)*normalV m)^2 + X*((Q : Series)*normalH m)^2 := hv
    _ = _ := by simp only [Q,M00,M01,MvPolynomial.coe_X,MvPolynomial.coe_add,
        MvPolynomial.coe_one,MvPolynomial.coe_mul,MvPolynomial.coe_pow]; ring

/-- The second polynomial Cartier equation for the normalized wall series. -/
theorem normalized_horizontal (m : WallModel) :
    normalH m = (M10 : Series) * expand 2 (by decide) (normalV m) +
      (M11 : Series) * expand 2 (by decide) (normalH m) := by
  simp only [expand_two_eq_square]
  have hh := horizontal_identity m
  rw [← one_add_square X, vertical_factor m, horizontal_factor m] at hh
  have hf := normalized_vertical m
  simp only [expand_two_eq_square] at hf
  have hn : (1+X)*(1+Y)*(Q : Series) ≠ 0 :=
    nonzero_const_one (by simp [q_constant,constantCoeff_X])
  apply mul_left_cancel₀ hn
  calc
    _ = (1+X)*(1+Y) * ((Q : Series)*normalH m) := by ring
    _ = (1+X)^2*(1+Y) * ((Q : Series)*normalH m)^2 + Y*((Q : Series)*normalV m) := hh
    _ = (1+X)^2*(1+Y) * ((Q : Series)*normalH m)^2 +
        Y*((Q : Series)*((M00 : Series)*(normalV m)^2+(M01 : Series)*(normalH m)^2)) := by
      exact congrArg (fun z => (1+X)^2*(1+Y) * ((Q : Series)*normalH m)^2 + Y*((Q : Series)*z)) hf
    _ = _ := by simp only [Q,M00,M01,M10,M11,MvPolynomial.coe_X,MvPolynomial.coe_add,
        MvPolynomial.coe_one,MvPolynomial.coe_mul,MvPolynomial.coe_pow]; ring


/-- Identify a binary cut of a bivariate exponent by its two ordinary indices. -/
theorem exponent_pack (i j e f : ℕ) :
    2 • exponent i j + exponent e f = exponent (2*i+e) (2*j+f) := by
  rw [← exponent_double]
  ext k
  fin_cases k <;> simp

@[simp] theorem exponent_zero_zero : exponent 0 0 = 0 := by
  simp [exponent]

theorem initial_vertical_coefficient (m : WallModel) (i j : ℕ) :
    coeff (exponent i j) ((Q : Series) * normalV m) = bit (m.vertical i j) := by
  rw [← vertical_factor]
  exact coeff_verticalSeries m i j

theorem initial_horizontal_coefficient (m : WallModel) (i j : ℕ) :
    coeff (exponent i j) ((Q : Series) * normalH m) = bit (m.horizontal i j) := by
  rw [← horizontal_factor]
  exact coeff_horizontalSeries m i j

end A328078.WallSeries

end

section

namespace A328078.AutomatonBridge

open OMA.S_oeis_a328078 A328078.Geometry A328078.Sparse A328078.DigitSum
open A328078.Compatibility
open MvPowerSeries

noncomputable abbrev F : Series := WallSeries.normalV wallModel
noncomputable abbrev G : Series := WallSeries.normalH wallModel

private theorem stepF :
    F = (meaning m00 : Series) * expand 2 (by decide) F +
      (meaning m01 : Series) * expand 2 (by decide) G := by
  simpa only [meaning_m00, meaning_m01, WallSeries.M00, WallSeries.M01] using
    WallSeries.normalized_vertical wallModel

private theorem stepG :
    G = (meaning m10 : Series) * expand 2 (by decide) F +
      (meaning m11 : Series) * expand 2 (by decide) G := by
  simpa only [meaning_m10, meaning_m11, WallSeries.M10, WallSeries.M11] using
    WallSeries.normalized_horizontal wallModel

private noncomputable def pointMeaning (i : ConantCompact.State) (x y : ℕ) : ℕ :=
  if rowValue F G (label i).1 x y = 1 ∧ rowValue F G (label i).2 x y = 1 then 1 else 0

private theorem pointMeaning_const (i : ConantCompact.State) :
    pointMeaning i 0 0 = weight (label i) := by
  simp only [pointMeaning, rowValue_constant _ _
    _ (WallSeries.normalV_constant wallModel) (WallSeries.normalH_constant wallModel), weight]

private theorem pointMeaning_step (i : ConantCompact.State) (d : DigitPair) (x y : ℕ) :
    pointMeaning i (d.1.val+2*x) (d.2.val+2*y) = pointMeaning (next i d) x y := by
  have hv := rowValue_step F G (label i).1 (d.1.val,d.2.val) x y
    d.1.isLt d.2.isLt stepF stepG
  have hh := rowValue_step F G (label i).2 (d.1.val,d.2.val) x y
    d.1.isLt d.2.isLt stepF stepG
  unfold pointMeaning
  simp only [hv, hh]
  rw [← step_checked i d]
  rfl

private theorem rowValue_initialV (x y : ℕ) :
    rowValue F G (label 0).1 x y = WallSeries.bit (wallModel.vertical x y) := by
  rw [initial_labels]
  simpa only [rowValue, meaning_nil, MvPolynomial.coe_zero, zero_mul, add_zero,
    meaning_q, WallSeries.Q, exp, WallSeries.exponent] using
    WallSeries.initial_vertical_coefficient wallModel x y

private theorem rowValue_initialH (x y : ℕ) :
    rowValue F G (label 0).2 x y = WallSeries.bit (wallModel.horizontal x y) := by
  rw [initial_labels]
  simpa only [rowValue, meaning_nil, MvPolynomial.coe_zero, zero_mul, zero_add,
    meaning_q, WallSeries.Q, exp, WallSeries.exponent] using
    WallSeries.initial_horizontal_coefficient wallModel x y

theorem playback_wall (l : ℕ) (u : Point l) :
    playback next (fun i => weight (label i)) l 0 u.1 u.2 =
      if wallModel.vertical u.1 u.2 = true ∧ wallModel.horizontal u.1 u.2 = true then 1 else 0 := by
  rw [playback_eq_meaning _ _ pointMeaning pointMeaning_const pointMeaning_step _
    _ _ _ u.1.isLt u.2.isLt, pointMeaning, rowValue_initialV, rowValue_initialH]
  cases wallModel.vertical u.1 u.2 <;> cases wallModel.horizontal u.1 u.2 <;> simp

private theorem transfer_cast (l : ℕ) (i : ConantCompact.State) :
    ((transfer next (fun j => weight (label j)) l i : ℕ) : ℤ) =
      transfer next ConantCompact.v0 l i := by
  induction l generalizing i with
  | zero => exact weight_checked i
  | succ l ih =>
    rw [transfer, transfer, Nat.cast_sum]
    simp_rw [ih]

theorem oneStep_eq_certificate (w : ConantCompact.State → ℤ) :
    oneStep next w = fun i => ConantCompact.step ConantCompact.v0 w 0 i := by
  funext i
  rw [oneStep_four]
  unfold next ConantCompact.step
  rcases ConantCompact.successors i with ⟨a,b,c,e⟩
  simp

/-- The registered region counts agree with the checked 614-state integer
    transfer at all indices, using the two parity-dependent starting rows. -/
theorem integers_eq_count :
    (∀ l, (a (2*l) : ℤ) = ((oneStep next)^[l] ConantCompact.v0) 0) ∧
    (∀ l, (a (2*l+1) : ℤ) =
      ∑ e : Digit, ((oneStep next)^[l] ConantCompact.v0) (next 0 (e,0))) := by
  obtain ⟨he, ho⟩ := registered_of_playback next (fun i => weight (label i)) 0 playback_wall
  constructor
  · intro l
    rw [he l, transfer_cast, transfer_eq_iterate]
  · intro l
    rw [ho l, Nat.cast_sum]
    simp_rw [transfer_cast, transfer_eq_iterate]


end A328078.AutomatonBridge

end

section

namespace A328078.AutomatonBridge

open OMA.S_oeis_a328078 A328078.DigitSum A328078.Compatibility

private theorem orbit_iterate (l : ℕ) :
    ConantCompact.orbit l = (oneStep next)^[l] ConantCompact.v0 := by
  induction l with
  | zero => rfl
  | succ l ih =>
    rw [ConantCompact.orbit, Function.iterate_succ_apply', ← ih,
      oneStep_eq_certificate]

private theorem odd_start_weights (w : ConantCompact.State → ℤ) :
    ∑ e : Digit, w (next 0 (e,0)) = w 0 + w 2 := by
  rw [Fin.sum_univ_two]
  rfl

/-- The exact registered count agrees at every index with the sequence
    computed by the checked transfer orbit. -/
theorem counts_eq_seriesTerm (n : ℕ) : (a n : ℤ) = ConantCompact.seriesTerm n := by
  obtain ⟨hEven,hOdd⟩ := integers_eq_count
  by_cases h : n%2=0
  · have h' := hEven (n/2)
    rw [show 2*(n/2)=n by omega, ← orbit_iterate] at h'
    simpa only [ConantCompact.seriesTerm, if_pos h] using h'
  · have h' := hOdd (n/2)
    rw [show 2*(n/2)+1=n by omega, ← orbit_iterate, odd_start_weights] at h'
    simpa only [ConantCompact.seriesTerm, if_neg h] using h'


end A328078.AutomatonBridge

end

section

namespace A328078

open OMA.S_oeis_a328078 PowerSeries
open scoped PowerSeries

noncomputable def denominator : ℤ⟦X⟧ :=
  (1-X)*(1+X^2)*(1-2*X^2)*(1-X-2*X^2+2*X^3-4*X^4+4*X^6-4*X^7)

noncomputable def numerator : ℤ⟦X⟧ :=
  1-C 3*X^2+X^3-C 2*X^4-C 5*X^5+C 8*X^6-X^7-C 4*X^8+C 8*X^9-C 4*X^10+C 4*X^12

def nextCount (f : ℕ → ℤ) (n : ℕ) : ℤ :=
  2*f (n-1) + 2*f (n-2) - 6*f (n-3) + 7*f (n-4)
    - 4*f (n-5) - 12*f (n-6) + 20*f (n-7) - 12*f (n-8)
    + 12*f (n-10) - 16*f (n-11) + 8*f (n-12)

def initialCount (n : ℕ) : ℤ :=
  [1, 2, 3, 5, 9, 15, 27, 48, 91, 169, 325, 618, 1201].getD n 0

private theorem denominator_expanded :
    denominator = 1-C 2*X-C 2*X^2+C 6*X^3-C 7*X^4+C 4*X^5+C 12*X^6
      -C 20*X^7+C 12*X^8-C 12*X^10+C 16*X^11-C 8*X^12 := by
  simp only [denominator, map_ofNat]
  ring

private theorem numerator_literal :
    numerator = (1-3*X^2+X^3-2*X^4-5*X^5+8*X^6-X^7-4*X^8+8*X^9-4*X^10+4*X^12 : ℤ⟦X⟧) := by
  simp only [numerator, map_ofNat]

private theorem coeff_X_mul_mk (f : ℕ → ℤ) (n : ℕ) :
    coeff n (X * mk f) = if 1 ≤ n then f (n - 1) else 0 := by
  simpa only [pow_one, coeff_mk] using (coeff_X_pow_mul' (mk f) 1 n)

private theorem coeff_X_pow_mul_mk (f : ℕ → ℤ) (j n : ℕ) :
    coeff n (X ^ j * mk f) = if j ≤ n then f (n - j) else 0 := by
  simpa only [coeff_mk] using (coeff_X_pow_mul' (mk f) j n)

private theorem coeff_after_denominator (f : ℕ → ℤ) (n : ℕ) (hn : 12 < n) :
    coeff n (denominator * mk f) = f n - nextCount f n := by
  rw [denominator_expanded]
  simp only [sub_mul, add_mul, one_mul, mul_assoc, map_sub, map_add, coeff_C_mul,
    coeff_mk, coeff_X_mul_mk, coeff_X_pow_mul_mk, if_pos (show 1 ≤ n by omega),
    if_pos (show 2 ≤ n by omega), if_pos (show 3 ≤ n by omega),
    if_pos (show 4 ≤ n by omega), if_pos (show 5 ≤ n by omega),
    if_pos (show 6 ≤ n by omega), if_pos (show 7 ≤ n by omega),
    if_pos (show 8 ≤ n by omega), if_pos (show 10 ≤ n by omega),
    if_pos (show 11 ≤ n by omega), if_pos (show 12 ≤ n by omega)]
  unfold nextCount
  ring

private theorem coeff_numerator_zero (n : ℕ) (hn : 12 < n) : coeff n numerator = 0 := by
  simp only [numerator, map_add, map_sub, coeff_C_mul, coeff_X_pow, coeff_one,
    if_neg (show n ≠ 0 by omega),
    if_neg (show n ≠ 2 by omega), if_neg (show n ≠ 3 by omega),
    if_neg (show n ≠ 4 by omega), if_neg (show n ≠ 5 by omega),
    if_neg (show n ≠ 6 by omega), if_neg (show n ≠ 7 by omega),
    if_neg (show n ≠ 8 by omega), if_neg (show n ≠ 9 by omega),
    if_neg (show n ≠ 10 by omega), if_neg (show n ≠ 12 by omega),
    mul_zero, add_zero, sub_zero]

/-- The recurrence is forced by the claimed generating function. -/
theorem recurrence_of_generating_function (f : ℕ → ℤ) (h : denominator * mk f = numerator) :
    ∀ n : ℕ, 12 < n → f n = nextCount f n := by
  intro n hn
  have hc := congrArg (coeff n) h
  rw [coeff_after_denominator f n hn, coeff_numerator_zero n hn] at hc
  exact sub_eq_zero.mp hc

private theorem low_coeff_match (f : ℕ → ℤ) (n : ℕ) (hn : n ≤ 12)
    (h : ∀ j ≤ n, f j = initialCount j) :
    coeff n (denominator * mk f) = coeff n numerator := by
  interval_cases n
  all_goals
    simp only [denominator_expanded, numerator, sub_mul, add_mul, one_mul, mul_assoc, map_add,
      map_sub, coeff_C_mul, coeff_X_mul_mk, coeff_X_pow_mul_mk, coeff_mk, coeff_X_pow, coeff_one]
    norm_num [h, initialCount]

private theorem initial_of_generating_function (f : ℕ → ℤ)
    (h : denominator * mk f = numerator) :
    ∀ n : ℕ, n ≤ 12 → f n = initialCount n := by
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro hn
    have hc := congrArg (coeff n) h
    interval_cases n
    all_goals
      simp only [denominator_expanded, numerator, sub_mul, add_mul, one_mul, mul_assoc, map_add,
        map_sub, coeff_C_mul, coeff_X_mul_mk, coeff_X_pow_mul_mk, coeff_mk, coeff_X_pow, coeff_one] at hc
      norm_num [ih, initialCount] at hc ⊢
      omega

/-- The recurrence together with the first thirteen terms characterizes
the claimed generating function for any integer sequence. -/
theorem generating_function_iff_recurrence (f : ℕ → ℤ) :
    denominator * mk f = numerator ↔
    (∀ n : ℕ, n ≤ 12 → f n = initialCount n) ∧
      (∀ n : ℕ, 12 < n → f n = nextCount f n) := by
  constructor
  · intro h
    exact ⟨initial_of_generating_function f h, recurrence_of_generating_function f h⟩
  · rintro ⟨hi, hr⟩
    ext n
    by_cases hn : n ≤ 12
    · exact low_coeff_match f n hn (fun j hj => hi j (hj.trans hn))
    · rw [coeff_after_denominator f n (by omega), coeff_numerator_zero n (by omega),
        hr n (by omega), sub_self]

/-- An exact equivalence for all three clauses of the registered statement. -/
theorem registered_iff_initial_recurrence :
    ( (∀ n : ℕ, drawing (n+1) ∩ {p | p.1 ≤ 1/2} =
       (fun p : ℝ × ℝ => (p.2/2,p.1)) '' drawing n) ∧
      ((1-X)*(1+X^2)*(1-2*X^2)*(1-X-2*X^2+2*X^3-4*X^4+4*X^6-4*X^7) *
        (PowerSeries.mk (fun n => (a n : ℤ)) : ℤ⟦X⟧) =
        1-3*X^2+X^3-2*X^4-5*X^5+8*X^6-X^7-4*X^8+8*X^9-4*X^10+4*X^12) ∧
      (∀ n : ℕ, 12 < n → recurrenceAt n)) ↔
    ( (∀ n : ℕ, drawing (n+1) ∩ {p | p.1 ≤ 1/2} =
       (fun p : ℝ × ℝ => (p.2/2,p.1)) '' drawing n) ∧
      (∀ n : ℕ, n ≤ 12 → (a n : ℤ) = initialCount n) ∧
      (∀ n : ℕ, 12 < n → recurrenceAt n)) := by
  rw [← numerator_literal, show (1-X)*(1+X^2)*(1-2*X^2)*(1-X-2*X^2+2*X^3-4*X^4+4*X^6-4*X^7)
    = denominator by rfl, generating_function_iff_recurrence]
  simp [recurrenceAt, nextCount]


end A328078

end

section

namespace A328078

open OMA.S_oeis_a328078
open scoped PowerSeries

/-- Assemble the exact registered statement from the checked symmetry and
    transfer sequence conclusions. -/
theorem fromTransfer
    (hSym : ∀ n : ℕ, drawing (n+1) ∩ {p | p.1 ≤ 1/2} =
      (fun p : ℝ × ℝ => (p.2/2,p.1)) '' drawing n)
    (hCount : ∀ n : ℕ, (a n : ℤ) = ConantCompact.seriesTerm n)
    (hRec : ∀ n : ℕ, 13 ≤ n → ConantCompact.residual ConantCompact.seriesTerm n = 0) :
    (∀ n : ℕ, drawing (n+1) ∩ {p | p.1 ≤ 1/2} =
      (fun p : ℝ × ℝ => (p.2/2,p.1)) '' drawing n) ∧
    ((1-PowerSeries.X)*(1+PowerSeries.X^2)*(1-2*PowerSeries.X^2)*
      (1-PowerSeries.X-2*PowerSeries.X^2+2*PowerSeries.X^3-4*PowerSeries.X^4+
        4*PowerSeries.X^6-4*PowerSeries.X^7) *
      (PowerSeries.mk (fun n => (a n : ℤ)) : ℤ⟦X⟧) =
      1-3*PowerSeries.X^2+PowerSeries.X^3-2*PowerSeries.X^4-5*PowerSeries.X^5+
      8*PowerSeries.X^6-PowerSeries.X^7-4*PowerSeries.X^8+8*PowerSeries.X^9-
      4*PowerSeries.X^10+4*PowerSeries.X^12) ∧
    (∀ n : ℕ, 12 < n → recurrenceAt n) := by
  apply registered_iff_initial_recurrence.mpr
  refine ⟨hSym, ?_, ?_⟩
  · intro n hn
    have ht := ConantCompact.initial_terms_exact ⟨n, by omega⟩
    change ConantCompact.seriesTerm n = ConantCompact.expected n at ht
    rw [hCount n, ht]
    interval_cases n <;> rfl
  · intro n hn
    have hr := hRec n (by omega)
    unfold ConantCompact.residual at hr
    unfold recurrenceAt
    simp_rw [hCount]
    omega


end A328078

end

theorem OMA.solution : type_of% @OMA.S_oeis_a328078.main :=
  A328078.fromTransfer A328078.Geometry.leftHalf_drawing
    A328078.AutomatonBridge.counts_eq_seriesTerm ConantCompact.residuals_all
