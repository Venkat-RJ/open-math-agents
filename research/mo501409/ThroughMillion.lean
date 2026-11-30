import OMAStatements.S_mo_501409


/-! Finite coverage of the prime-prefix sums from MathOverflow 501409. -/

namespace PrimePrefixCoverage

open OMA.S_mo_501409

def prefixes : ℕ → ℕ × List ℕ
  | 0 => (0, [])
  | p + 1 =>
    let (total, sums) := prefixes p
    if p.Prime then (total + p, (total + p) :: sums) else (total, sums)

theorem prefixes_sound (p : ℕ) :
    (prefixes p).1 = S (Nat.count Nat.Prime p) ∧
    ∀ s ∈ (prefixes p).2, ∃ i, 0 < i ∧ s = S i := by
  induction p with
  | zero => simp [prefixes, S]
  | succ p ih =>
    obtain ⟨a, l, h⟩ : ∃ (a : ℕ) (l : List ℕ), prefixes p = (a,l) := ⟨_, _, rfl⟩
    rw [h] at ih
    rcases ih with ⟨ha, hl⟩
    change a = S (Nat.count Nat.Prime p) at ha
    rw [prefixes, h, Nat.count_succ]
    by_cases hp : p.Prime
    · simp only [hp, if_true]
      have eqS : a + p = S (Nat.count Nat.Prime p + 1) := by
        simp [ha, S, Finset.sum_range_succ, Nat.nth_count hp]
      refine ⟨eqS, ?_⟩
      intro s hs
      rcases List.mem_cons.mp hs with rfl | hs
      · exact ⟨_, Nat.succ_pos _, eqS⟩
      · exact hl _ hs
    · simpa [hp] using And.intro ha hl

/-- The union of all translates of a set of integers encoded in a bit mask. -/
def shifts (ss : List ℕ) (b : ℕ) : ℕ :=
  ss.foldl (fun acc s => acc ||| (b <<< s)) 0

theorem shifts_sound {ss : List ℕ} {b n : ℕ} (h : (shifts ss b).testBit n = true) :
    ∃ s ∈ ss, ∃ t, b.testBit t = true ∧ n = s + t := by
  suffices H : ∀ (l : List ℕ) (acc : ℕ),
      (l.foldl (fun a s => a ||| (b <<< s)) acc).testBit n = true →
      acc.testBit n = true ∨ ∃ s ∈ l, ∃ t, b.testBit t = true ∧ n = s + t by
    simpa using H ss 0 h
  intro l
  induction l with
  | nil => simp
  | cons s l ih =>
    intro acc hh
    rcases ih _ hh with h | ⟨u, hu, q, hq, he⟩
    · rw [Nat.testBit_or, Bool.or_eq_true, Nat.testBit_shiftLeft] at h
      rcases h with h | h
      · exact Or.inl h
      · have hs : s ≤ n := by by_contra! hsn; simp [hsn.not_ge] at h
        refine Or.inr ⟨s, List.mem_cons_self, n-s, ?_, by omega⟩
        simpa [hs] using h
    · exact Or.inr ⟨u, List.mem_cons_of_mem _ hu, q, hq, he⟩

def mask (p : ℕ) : ℕ :=
  let ss := (prefixes p).2
  shifts (ss.map (2 * ·)) (shifts ss (shifts ss 1))

theorem mask_sound {p n : ℕ} (h : (mask p).testBit n = true) :
    ∃ i j k : ℕ, 1 ≤ i ∧ 1 ≤ j ∧ 1 ≤ k ∧ n = S i + S j + 2 * S k := by
  rcases shifts_sound h with ⟨s,hs,t,ht,he⟩
  rcases List.mem_map.mp hs with ⟨z,hz,rfl⟩
  rcases shifts_sound ht with ⟨x,hx,r,hr,he'⟩
  rcases shifts_sound hr with ⟨y,hy,q,hq,he''⟩
  have hzero : q = 0 := by
    by_contra hq'
    cases q with
    | zero => contradiction
    | succ q => simp [Nat.testBit_succ] at hq
  obtain ⟨i,hi,rfl⟩ := (prefixes_sound p).2 _ hx
  obtain ⟨j,hj,rfl⟩ := (prefixes_sound p).2 _ hy
  obtain ⟨k,hk,rfl⟩ := (prefixes_sound p).2 _ hz
  exact ⟨i,j,k,hi,hj,hk,by omega⟩

def filled (b lo hi : ℕ) : Prop :=
  (b >>> lo) % (2 ^ (hi + 1 - lo)) = 2 ^ (hi + 1 - lo) - 1

instance (b lo hi : ℕ) : Decidable (filled b lo hi) := inferInstanceAs (Decidable (_ = _))

theorem filled_sound {b lo hi n : ℕ} (h : filled b lo hi) (hl : lo ≤ n) (hr : n ≤ hi) :
    b.testBit n = true := by
  have hh := congrArg (fun x : ℕ => x.testBit (n-lo)) h
  have hlt : n-lo < hi+1-lo := by omega
  simpa [Nat.testBit_mod_two_pow, hlt, show lo + (n-lo) = n by omega] using hh

end PrimePrefixCoverage


namespace PrimePrefixCoverage

open OMA.S_mo_501409

/-- Trial division against every candidate divisor from 2 through w. -/
def trial (w n : ℕ) : Bool :=
  decide (2 ≤ n) && (List.range (w+1)).all
    (fun d => decide (d < 2 ∨ n ≤ d ∨ n % d ≠ 0))

theorem trial_correct {w n : ℕ} (hw : n < (w+1)^2) :
    trial w n = true ↔ n.Prime := by
  simp only [trial, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, List.mem_range]
  constructor
  · rintro ⟨hn,h⟩
    by_contra hnp
    have hd := Nat.minFac_sq_le_self (by omega : 0 < n) hnp
    have hf := (Nat.minFac_prime (by omega : n ≠ 1)).two_le
    have hlt : n.minFac < w + 1 := by
      by_contra! hneg
      have := Nat.pow_le_pow_left hneg 2
      omega
    have hne := (Nat.not_prime_iff_minFac_lt hn).1 hnp
    have := h n.minFac hlt
    have hm := Nat.mod_eq_zero_of_dvd (Nat.minFac_dvd n)
    omega
  · intro hp
    refine ⟨hp.two_le, ?_⟩
    intro d _
    by_cases h : d ∣ n
    · rcases (Nat.dvd_prime hp).mp h with rfl | rfl <;> omega
    · exact Or.inr (Or.inr (fun hm => h (Nat.dvd_of_mod_eq_zero hm)))

def trialPrefixes (w : ℕ) : ℕ → ℕ × List ℕ
  | 0 => (0, [])
  | p + 1 =>
    let (total, sums) := trialPrefixes w p
    if trial w p then (total+p, (total+p) :: sums) else (total, sums)

theorem trialPrefixes_eq (w p : ℕ) (hp : p ≤ (w+1)^2) :
    trialPrefixes w p = prefixes p := by
  induction p with
  | zero => rfl
  | succ p ih =>
    rw [trialPrefixes, ih (by omega), prefixes]
    generalize prefixes p = z
    obtain ⟨a,l⟩ := z
    by_cases hh : p.Prime
    · simp [hh, (trial_correct (by omega : p < (w+1)^2)).mpr hh]
    · have hf : trial w p = false := by
        apply Bool.eq_false_iff.mpr
        exact fun h => hh ((trial_correct (by omega : p < (w+1)^2)).mp h)
      simp [hh,hf]

end PrimePrefixCoverage


namespace PrimePrefixCoverage

open OMA.S_mo_501409

private def sums : List ℕ := [1013507,1009518,1005551,1001604,997661,993730,989801,985878,981959,978042,974131,970224,966335,962454,958577,954714,950861,947010,943163,939330,935507,931686,927883,924086,920293,916514,912745,908978,905217,901478,897745,894018,890299,886590,882889,879192,875501,871824,868151,864480,860821,857178,853541,849910,846287,842670,839057,835450,831857,828274,824693,821122,817563,814006,810459,806918,803379,799846,796317,792790,789273,785762,782263,778772,775303,771836,768373,764912,761455,758006,754573,751160,747753,744362,740973,737600,734229,730868,727509,724162,720819,717488,714159,710836,707517,704204,700897,697596,694297,691026,687767,684510,681257,678006,674777,671556,668339,665130,661927,658736,655549,652368,649199,646032,642869,639732,636611,633492,630383,627294,624211,621132,618065,615004,611955,608914,605877,602854,599835,596824,593823,590824,587853,584884,581921,578964,576011,573072,570145,567228,564319,561416,558519,555632,552753,549892,547035,544184,541341,538504,535671,532852,530049,527248,524451,521660,518871,516094,513327,510574,507825,505084,502353,499624,496905,494192,491481,488774,486075,483382,480693,478006,475323,472646,469975,467312,464653,461996,459349,456716,454095,451478,448869,446276,443685,441106,438549,435998,433449,430906,428367,425836,423315,420812,418335,415862,413395,410936,408489,406048,403611,401188,398771,396360,393961,391568,389179,386796,384415,382038,379667,377310,374959,372612,370271,367932,365599,363288,360979,358682,356389,354102,351821,349548,347279,345012,342761,340518,338279,336042,333821,331608,329401,327198,325019,322858,320705,318562,316421,314284,312153,310024,307911,305800,303701,301612,299525,297442,295361,293292,291229,289176,287137,285108,283081,281064,279053,277050,275051,273054,271061,269074,267095,265122,263171,261222,259289,257358,255445,253538,251637,249748,247869,245992,244119,242248,240381,238520,236673,234842,233019,231208,229407,227618,225831,224048,222271,220512,218759,217012,215271,213538,211815,210094,208385,206686,204989,203296,201627,199960,198297,196640,195003,193376,191755,190136,188523,186914,185307,183706,182109,180526,178947,177376,175809,174250,172697,171148,169605,168074,166551,165040,163541,162048,160559,159072,157589,156108,154637,153178,151725,150274,148827,147388,145955,144526,143099,141676,140267,138868,137487,136114,134747,133386,132059,130738,129419,128112,126809,125508,124211,122920,121631,120348,119069,117792,116533,115284,114047,112816,111587,110364,109147,107934,106733,105540,104353,103172,102001,100838,99685,98534,97405,96282,95165,94056,92953,91856,90763,89672,88585,87516,86453,85392,84341,83292,82253,81220,80189,79168,78149,77136,76127,75130,74139,73156,72179,71208,70241,69288,68341,67400,66463,65534,64615,63704,62797,61910,61027,60146,59269,58406,57547,56690,55837,54998,54169,53342,52519,51698,50887,50078,49281,48494,47721,46952,46191,45434,44683,43940,43201,42468,41741,41022,40313,39612,38921,38238,37561,36888,36227,35568,34915,34268,33625,32984,32353,31734,31117,30504,29897,29296,28697,28104,27517,26940,26369,25800,25237,24680,24133,23592,23069,22548,22039,21536,21037,20546,20059,19580,19113,18650,18189,17732,17283,16840,16401,15968,15537,15116,14697,14288,13887,13490,13101,12718,12339,11966,11599,11240,10887,10538,10191,9854,9523,9206,8893,8582,8275,7982,7699,7418,7141,6870,6601,6338,6081,5830,5589,5350,5117,4888,4661,4438,4227,4028,3831,3638,3447,3266,3087,2914,2747,2584,2427,2276,2127,1988,1851,1720,1593,1480,1371,1264,1161,1060,963,874,791,712,639,568,501,440,381,328,281,238,197,160,129,100,77,58,41,28,17,10,5,2]

set_option maxRecDepth 18000 in
private theorem prefix_table : (trialPrefixes 64 4000).2 = sums := by decide +kernel

set_option maxRecDepth 18000 in
private theorem coverage : filled (shifts (sums.map (2*·)) (shifts sums (shifts sums 1))) 5340 1000000 := by decide +kernel

/-- Every integer between 5,340 and one million has Sun's representation. -/
theorem through_million {n : ℕ} (hl : 5340 ≤ n) (hr : n ≤ 1000000) :
    ∃ i j k : ℕ, 1 ≤ i ∧ 1 ≤ j ∧ 1 ≤ k ∧ n = S i + S j + 2 * S k := by
  apply mask_sound (p := 4000)
  apply filled_sound (lo := 5340) (hi := 1000000) _ hl hr
  unfold mask
  rw [← trialPrefixes_eq 64 4000 (by decide), prefix_table]
  exact coverage

#print axioms through_million

end PrimePrefixCoverage
