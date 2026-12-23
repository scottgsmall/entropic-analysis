/-
Copyright (c) 2026 Scott G. Small. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott G. Small
-/

import HolarchicAnalysis.RealEntropy

/-!
# Measure of binary-digit constraint sets

Small, focused module proving the measure-theoretic facts about binary digits
under `realMeasure` (Lebesgue on `[0,1]`) needed for:

* the vacuity theorem `extropy_primeReveal_eq_top`
  (`docs/negative-results/extropy-vacuity.md`).

Key results so far:
* `bitPrefix_succ_int` / `bitPrefix_succ_nat` — the recurrence
  `bitPrefix (n+1) y = 2·bitPrefix n y + bitR (n+1) y`;
* `bitR_eq_digit` — digit extraction: `bitR m y` is a binary digit of `bitPrefix M y`;
* `realMeasure_bitR_eq_one` — a single digit constraint has measure exactly `1/2`.

Still to do (documented plan): the joint constraint lemma
`realMeasure {y | ∀ i ≤ K, bitR (m_i) y = c_i} = 2^{-K}` for distinct positions
(proof architecture: bitPrefix-M fibers + XOR-flip counting), then
`extropy_primeReveal_eq_top`.
-/

-- Line length and whitespace linters disabled: mathematical notation often
-- exceeds 100 chars and the mathlib whitespace linter flags dense notation.
set_option linter.style.longLine false
set_option linter.style.whitespace false

namespace BitMeasure

open Set MeasureTheory ENNReal
open HolarchicNatSet.Defs HolarchicNatSet.Theory RealEntropy

/-! ### 0. Floor conversion helper -/

/-- For nonnegative `a`, the natural floor cast to `ℤ` equals the integer floor. -/
lemma natFloor_cast_int {a : ℝ} (ha : 0 ≤ a) : (⌊a⌋₊ : ℤ) = ⌊a⌋ := by
  rw [eq_comm, Int.floor_eq_iff]
  exact_mod_cast (Nat.floor_eq_iff ha).mp rfl

/-! ### 1. The bitPrefix recurrence -/

/-- `bitR (n+1) y` expressed via integer floors (unfolding the definition). -/
lemma bitR_succ_eq_floors (y : ℝ) (n : ℕ) :
    bitR (n+1) y = ⌊(2:ℝ)^(n+1) * y⌋ - 2 * ⌊(2:ℝ)^n * y⌋ := by
  unfold bitR
  rw [show (n+1:ℕ)-1 = n by omega]

/-- **Recurrence:** `bitPrefix (n+1) y = 2·bitPrefix n y + bitR (n+1) y` (in `ℤ`),
for `y ≥ 0`. -/
lemma bitPrefix_succ_int (y : ℝ) (hy0 : 0 ≤ y) (n : ℕ) :
    (bitPrefix (n+1) y : ℤ) = 2 * (bitPrefix n y : ℤ) + bitR (n+1) y := by
  simp only [bitPrefix]
  rw [natFloor_cast_int (by positivity : 0 ≤ (2:ℝ)^(n+1) * y),
    natFloor_cast_int (by positivity : 0 ≤ (2:ℝ)^n * y)]
  rw [bitR_succ_eq_floors y n]
  ring

/-- For `y ∈ [0,1)`, `bitR (n+1) y ∈ {0,1}`, so the recurrence also holds in `ℕ`. -/
lemma bitPrefix_succ_nat (y : ℝ) (hy0 : 0 ≤ y) (hy1 : y < 1) (n : ℕ) :
    bitPrefix (n+1) y = 2 * bitPrefix n y + (bitR (n+1) y).toNat := by
  have h01 : bitR (n+1) y = 0 ∨ bitR (n+1) y = 1 :=
    bitR_mem_zero_one hy0 hy1 (by omega)
  have hbitnonneg : 0 ≤ bitR (n+1) y := by
    rcases h01 with (h | h) <;> simp [h]
  apply Int.ofNat_inj.mp
  push_cast
  rw [bitPrefix_succ_int y hy0 n, Int.toNat_of_nonneg hbitnonneg]

/-- For `m ≥ 1` and `y ∈ [0,1)`, the low bit of `bitPrefix m y` is `bitR m y`. -/
lemma bitPrefix_mod_two_eq_bitR (y : ℝ) (hy0 : 0 ≤ y) (hy1 : y < 1) {m : ℕ} (hm : 1 ≤ m) :
    bitPrefix m y % 2 = (bitR m y).toNat := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : m ≠ 0)
  rw [bitPrefix_succ_nat y hy0 hy1 k]
  have h01 : bitR (k+1) y = 0 ∨ bitR (k+1) y = 1 :=
    bitR_mem_zero_one hy0 hy1 (by omega)
  rcases h01 with (h | h) <;> rw [h] <;> simp

/-! ### 2. Digit extraction: the bits of `y` are binary digits of `bitPrefix M y` -/

/-- Raising the prefix length by one does not change any higher digit:
`bitPrefix (M+1) y / 2^(M+1-m) = bitPrefix M y / 2^(M-m)` for `m ≤ M`. -/
lemma bitPrefix_div_pow_succ (y : ℝ) (hy0 : 0 ≤ y) (hy1 : y < 1) {m M : ℕ} (hmM : m ≤ M) :
    bitPrefix (M+1) y / 2^(M+1-m) = bitPrefix M y / 2^(M-m) := by
  rw [bitPrefix_succ_nat y hy0 hy1 M]
  have hbit : (bitR (M+1) y).toNat < 2 := by
    have h01 := bitR_mem_zero_one hy0 hy1 (by omega : 0 < M+1)
    rcases h01 with (h | h) <;> simp [h]
  have hpow : (2:ℕ)^(M+1-m) = 2 * 2^(M-m) := by
    calc
      (2:ℕ)^(M+1-m) = (2:ℕ)^((M-m)+1) := by rw [show M+1-m = (M-m)+1 by omega]
      _ = 2^(M-m) * 2 := pow_succ _ _
      _ = 2 * 2^(M-m) := mul_comm _ _
  rw [hpow, ← Nat.div_div_eq_div_mul _ 2 (2^(M-m))]
  rw [Nat.mul_add_div (by norm_num : 0 < 2)]
  rw [Nat.div_eq_of_lt hbit]
  simp

/-- **Digit extraction:** for `1 ≤ m ≤ M` and `y ∈ [0,1)`, `bitR m y` is the
`(M-m)`-th binary digit of the integer `bitPrefix M y`. -/
lemma bitR_eq_digit (y : ℝ) (hy0 : 0 ≤ y) (hy1 : y < 1) {m M : ℕ} (hm : 1 ≤ m) (hmM : m ≤ M) :
    (bitR m y).toNat = (bitPrefix M y / 2^(M-m)) % 2 := by
  induction M generalizing m with
  | zero => omega
  | succ M ih =>
    by_cases h : m ≤ M
    · rw [bitPrefix_div_pow_succ y hy0 hy1 h]
      exact ih hm h
    · have heq : m = M+1 := by omega
      subst heq
      have hpow : M+1-(M+1) = 0 := by omega
      rw [hpow, pow_zero, Nat.div_one]
      rw [← bitPrefix_mod_two_eq_bitR y hy0 hy1 (by omega : 1 ≤ M+1)]

/-! ### 3. Interval characterization of bitPrefix fibers -/

/-- For `y ∈ [0,1)`, `y` lies in the dyadic interval `[j/2^m, (j+1)/2^m)` iff
`bitPrefix m y = j`. -/
lemma mem_Ico_iff_bitPrefix_eq {y : ℝ} (hy0 : 0 ≤ y) (_hy1 : y < 1) {m j : ℕ} :
    y ∈ Set.Ico ((j:ℝ)/(2^m : ℝ)) (((j:ℝ)+1)/(2^m : ℝ)) ↔ bitPrefix m y = j := by
  have h2pos : 0 < (2:ℝ)^m := by positivity
  rw [Set.mem_Ico, bitPrefix, Nat.floor_eq_iff (by positivity : 0 ≤ (2:ℝ)^m * y)]
  constructor
  · rintro ⟨hlo, hhi⟩
    constructor
    · rw [div_le_iff₀ h2pos] at hlo
      nlinarith
    · rw [lt_div_iff₀ h2pos] at hhi
      nlinarith
  · rintro ⟨hlo, hhi⟩
    constructor
    · rw [div_le_iff₀ h2pos]
      nlinarith
    · rw [lt_div_iff₀ h2pos]
      nlinarith

/-- `bitR m 1 = 0` for `m ≥ 1` (the point `y = 1` has all-zero fractional bits). -/
lemma bitR_one_eq_zero {m : ℕ} (hm : 1 ≤ m) : bitR m 1 = 0 := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : m ≠ 0)
  rw [bitR_succ_eq_floors 1 k]
  have h1 : ⌊(2:ℝ)^(k+1) * (1:ℝ)⌋ = (2:ℤ)^(k+1) := by
    rw [mul_one]
    apply Int.floor_eq_iff.mpr
    constructor
    · push_cast; rfl
    · push_cast; nlinarith [pow_pos (by norm_num : (0:ℝ) < 2) (k+1)]
  have h2 : ⌊(2:ℝ)^k * (1:ℝ)⌋ = (2:ℤ)^k := by
    rw [mul_one]
    apply Int.floor_eq_iff.mpr
    constructor
    · push_cast; rfl
    · push_cast; nlinarith [pow_pos (by norm_num : (0:ℝ) < 2) k]
  rw [h1, h2, pow_succ]
  ring

/-! ### 4. A single digit constraint has measure exactly `1/2` -/

/-- The dyadic interval carrying `bitR m y = 1` for index `i`: the "right half"
`[(2i+1)/2^m, (2i+2)/2^m)` of the `i`-th pair of `bitPrefix m` fibers. -/
def bitOneIvl (m i : ℕ) : Set ℝ :=
  Set.Ico (((2*i+1 : ℕ):ℝ)/(2^m : ℝ)) ((((2*i+1 : ℕ):ℝ)+1)/(2^m : ℝ))

/-- The set `{bitR m = 1}` inside `[0,1]` is the disjoint union of the intervals
`bitOneIvl m i` over `i < 2^(m-1)`. -/
lemma bitR_eq_one_set_eq {m : ℕ} (hm : 1 ≤ m) :
    {y : ℝ | bitR m y = 1} ∩ Set.Icc (0:ℝ) 1 =
      ⋃ i ∈ Finset.range (2^(m-1)), bitOneIvl m i := by
  have hpow : (2:ℕ)^m = 2 * 2^(m-1) := by
    calc
      (2:ℕ)^m = (2:ℕ)^((m-1)+1) := by rw [Nat.sub_add_cancel hm]
      _ = 2^(m-1) * 2 := pow_succ _ _
      _ = 2 * 2^(m-1) := mul_comm _ _
  ext y
  constructor
  · rintro ⟨hybit, hy0, hy1⟩
    have hy1' : y < 1 := by
      by_contra! hge
      have heq : y = 1 := by linarith
      have hbit1 : bitR m 1 = 1 := by simpa [heq] using hybit
      rw [bitR_one_eq_zero hm] at hbit1
      norm_num at hbit1
    have hjb : bitPrefix m y % 2 = 1 := by
      rw [bitPrefix_mod_two_eq_bitR y hy0 hy1' hm, hybit]
      rfl
    have hjlt : bitPrefix m y < 2^m := by
      rw [bitPrefix, Nat.floor_lt (by positivity : 0 ≤ (2:ℝ)^m * y)]
      simpa [Nat.cast_pow, mul_one] using
        mul_lt_mul_of_pos_left hy1' (by positivity : 0 < (2:ℝ)^m)
    set j := bitPrefix m y with hjdef
    set i := j / 2 with hidef
    have hjeq : j = 2*i+1 := by
      rw [hidef]
      omega
    have hilt : i < 2^(m-1) := by
      rw [hjeq] at hjlt
      rw [hpow] at hjlt
      omega
    refine Set.mem_iUnion₂.mpr ⟨i, Finset.mem_range.mpr hilt, ?_⟩
    · rw [bitOneIvl, mem_Ico_iff_bitPrefix_eq hy0 hy1']
      rw [← hjdef, hjeq]
  · intro hy
    rcases Set.mem_iUnion₂.mp hy with ⟨i, hi, hiY⟩
    rw [Finset.mem_range] at hi
    rw [bitOneIvl, Set.mem_Ico] at hiY
    have h2pos : 0 < (2:ℝ)^m := by positivity
    have hy0 : 0 ≤ y := by
      have hnonneg : 0 ≤ ((2*i+1 : ℕ):ℝ)/(2^m : ℝ) := by positivity
      linarith [hiY.1]
    have htopN : 2*i+2 ≤ 2^m := by
      rw [hpow]
      omega
    have htop : ((2*i+1 : ℕ):ℝ)+1 ≤ (2^m : ℝ) := by exact_mod_cast htopN
    have hy1 : y ≤ 1 := by
      have hle : (((2*i+1 : ℕ):ℝ)+1)/(2^m : ℝ) ≤ 1 := by
        rw [div_le_one h2pos]
        exact htop
      linarith [hiY.2]
    have hy1' : y < 1 := by
      by_contra! hge
      have heq : y = 1 := by linarith
      rw [heq] at hiY
      have hlt : (1:ℝ) < (((2*i+1 : ℕ):ℝ)+1)/(2^m : ℝ) := hiY.2
      rw [lt_div_iff₀ h2pos] at hlt
      push_cast at hlt htop
      linarith
    have hprefix : bitPrefix m y = 2*i+1 := by
      rw [← mem_Ico_iff_bitPrefix_eq hy0 hy1']
      exact hiY
    have hmod : bitPrefix m y % 2 = 1 := by rw [hprefix]; omega
    rw [bitPrefix_mod_two_eq_bitR y hy0 hy1' hm] at hmod
    have h01 : bitR m y = 0 ∨ bitR m y = 1 := bitR_mem_zero_one hy0 hy1' hm
    refine ⟨?_, hy0, hy1⟩
    rcases h01 with (h | h)
    · rw [h] at hmod; norm_num at hmod
    · exact h

/-- Each `bitOneIvl m i` with `i < 2^(m-1)` lies inside `[0,1]`. -/
lemma bitOneIvl_subset_Icc {m i : ℕ} (hm : 1 ≤ m) (hi : i < 2^(m-1)) :
    bitOneIvl m i ⊆ Set.Icc (0:ℝ) 1 := by
  intro y hy
  rw [bitOneIvl, Set.mem_Ico] at hy
  have h2pos : 0 < (2:ℝ)^m := by positivity
  have hpow : (2:ℕ)^m = 2 * 2^(m-1) := by
    calc
      (2:ℕ)^m = (2:ℕ)^((m-1)+1) := by rw [Nat.sub_add_cancel hm]
      _ = 2^(m-1) * 2 := pow_succ _ _
      _ = 2 * 2^(m-1) := mul_comm _ _
  constructor
  · have hnonneg : 0 ≤ ((2*i+1 : ℕ):ℝ)/(2^m : ℝ) := by positivity
    linarith [hy.1]
  · have htopN : 2*i+2 ≤ 2^m := by
      rw [hpow]
      omega
    have htop : (((2*i+1 : ℕ):ℝ)+1)/(2^m : ℝ) ≤ 1 := by
      rw [div_le_one h2pos]
      exact_mod_cast htopN
    linarith [hy.2]

/-- **Single digit constraint:** for `m ≥ 1`, the set `{bitR m = 1}` inside `[0,1]`
has `realMeasure` exactly `1/2`. Binary digits are fair coins under Lebesgue measure. -/
lemma realMeasure_bitR_eq_one {m : ℕ} (hm : 1 ≤ m) :
    realMeasure ({y : ℝ | bitR m y = 1} ∩ Set.Icc (0:ℝ) 1) = (2:ℝ≥0∞)⁻¹ := by
  rw [bitR_eq_one_set_eq hm]
  set U := ⋃ i ∈ Finset.range (2^(m-1)), bitOneIvl m i with hU
  have hmeas : MeasurableSet U := by
    rw [hU]
    refine MeasurableSet.biUnion (Finset.countable_toSet _) ?_
    intro i hi
    exact measurableSet_Ico
  have hsub : U ⊆ Set.Icc (0:ℝ) 1 := by
    rw [hU]
    refine Set.iUnion₂_subset ?_
    intro i hi
    rw [Finset.mem_range] at hi
    exact bitOneIvl_subset_Icc hm hi
  rw [realMeasure, Measure.restrict_apply hmeas]
  rw [Set.inter_eq_left.mpr hsub]
  rw [hU]
  rw [MeasureTheory.measure_biUnion_finset ?_ ?_]
  · -- main goal: sum of interval volumes = 2⁻¹
    simp only [bitOneIvl, Real.volume_Ico]
    have hvol : ∀ i, ENNReal.ofReal (((((2*i+1 : ℕ):ℝ)+1)/(2^m : ℝ)) - (((2*i+1 : ℕ):ℝ)/(2^m : ℝ)))
        = ((2:ℝ≥0∞)^m)⁻¹ := by
      intro i
      have hsub' : ((((2*i+1 : ℕ):ℝ)+1)/(2^m : ℝ)) - (((2*i+1 : ℕ):ℝ)/(2^m : ℝ))
          = (1:ℝ)/(2^m : ℝ) := by ring
      rw [hsub', ENNReal.ofReal_div_of_pos (by positivity : 0 < (2:ℝ)^m)]
      simp [ENNReal.ofReal_pow (by norm_num : 0 ≤ (2:ℝ))]
    simp_rw [hvol]
    have hsum : (∑ i ∈ Finset.range (2^(m-1)), ((2:ℝ≥0∞)^m)⁻¹)
        = ((2^(m-1) : ℕ) : ℝ≥0∞) * ((2:ℝ≥0∞)^m)⁻¹ := by simp
    rw [hsum]
    push_cast
    -- goal: (2:ℝ≥0∞)^(m-1) * ((2:ℝ≥0∞)^m)⁻¹ = 2⁻¹
    have h2m : (2:ℝ≥0∞)^m = (2:ℝ≥0∞)^(m-1) * 2 := by
      calc
        (2:ℝ≥0∞)^m = (2:ℝ≥0∞)^((m-1)+1) := by rw [Nat.sub_add_cancel hm]
        _ = (2:ℝ≥0∞)^(m-1) * 2 := pow_succ _ _
    rw [h2m]
    rw [ENNReal.mul_inv (Or.inl (pow_ne_zero _ (by norm_num : (2:ℝ≥0∞) ≠ 0)))
      (Or.inr (by norm_num : (2:ℝ≥0∞) ≠ 0))]
    rw [← mul_assoc,
      ENNReal.mul_inv_cancel (pow_ne_zero _ (by norm_num : (2:ℝ≥0∞) ≠ 0))
        (ENNReal.pow_ne_top (by norm_num : (2:ℝ≥0∞) ≠ ⊤))]
    rw [one_mul]
  · -- pairwise disjointness of the intervals
    intro i hi j hj hij
    rw [Finset.mem_coe, Finset.mem_range] at hi hj
    change Disjoint (bitOneIvl m i) (bitOneIvl m j)
    simp only [bitOneIvl, Set.Ico_disjoint_Ico]
    have h2pos : 0 < (2:ℝ)^m := by positivity
    rcases Nat.lt_or_gt_of_ne hij with (h | h)
    · -- i < j: right endpoint of i's interval ≤ left endpoint of j's
      have hdiv : (((2*i+1 : ℕ):ℝ)+1)/(2^m : ℝ) ≤ (((2*j+1 : ℕ):ℝ)/(2^m : ℝ)) := by
        gcongr
        push_cast
        have hleN : 2*i+2 ≤ 2*j+1 := by omega
        exact_mod_cast hleN
      exact le_trans (min_le_left _ _) (le_trans hdiv (le_max_right _ _))
    · -- j < i: symmetric
      have hdiv : (((2*j+1 : ℕ):ℝ)+1)/(2^m : ℝ) ≤ (((2*i+1 : ℕ):ℝ)/(2^m : ℝ)) := by
        gcongr
        push_cast
        have hleN : 2*j+2 ≤ 2*i+1 := by omega
        exact_mod_cast hleN
      exact le_trans (min_le_right _ _) (le_trans hdiv (le_max_left _ _))
  · -- measurability
    intro i hi
    exact measurableSet_Ico

/-! ### 5. Pieces for the joint constraint lemma `realMeasure = 2^{-K}` -/

/-- Dividing out `2^(M'-M)` from a longer prefix recovers the shorter prefix:
`bitPrefix M' y / 2^(M'-M) = bitPrefix M y` for `M ≤ M'`, `y ∈ [0,1)`. -/
lemma bitPrefix_div_pow_sub (y : ℝ) (hy0 : 0 ≤ y) (hy1 : y < 1) {M M' : ℕ} (hMM : M ≤ M') :
    bitPrefix M' y / 2^(M'-M) = bitPrefix M y := by
  induction M' generalizing M with
  | zero =>
    have hM : M = 0 := by omega
    subst hM; simp
  | succ M' ih =>
    by_cases h : M ≤ M'
    · rw [bitPrefix_div_pow_succ y hy0 hy1 h]
      exact ih h
    · have heq : M = M'+1 := by omega
      subst heq
      simp

/-- The measure of a single `bitPrefix M` fiber inside `[0,1]` is exactly `2^{-M}`. -/
lemma realMeasure_bitPrefix_eq {M j : ℕ} (hj : j < 2^M) :
    realMeasure ({y : ℝ | bitPrefix M y = j} ∩ Set.Icc (0:ℝ) 1) = ((2:ℝ≥0∞)⁻¹)^M := by
  have h2pos : 0 < (2:ℝ)^M := by positivity
  have htopN : j+1 ≤ 2^M := by omega
  have htop : ((j:ℝ)+1)/(2^M : ℝ) ≤ 1 := by
    rw [div_le_one h2pos]
    exact_mod_cast htopN
  have h1 : bitPrefix M 1 = 2^M := by
    rw [bitPrefix, mul_one, show (2:ℝ)^M = ((2^M : ℕ) : ℝ) by push_cast; rfl,
      Nat.floor_natCast]
  have hset : {y : ℝ | bitPrefix M y = j} ∩ Set.Icc (0:ℝ) 1 =
      Set.Ico ((j:ℝ)/(2^M : ℝ)) (((j:ℝ)+1)/(2^M : ℝ)) := by
    ext y; constructor
    · rintro ⟨hy, hy0, hy1⟩
      have hy1' : y < 1 := by
        by_contra! hge
        have heq : y = 1 := by linarith
        have hy' : bitPrefix M 1 = j := by simpa [heq] using hy
        rw [h1] at hy'
        omega
      exact (mem_Ico_iff_bitPrefix_eq hy0 hy1').mpr hy
    · intro hyI
      rw [Set.mem_Ico] at hyI
      have hy0 : 0 ≤ y := by
        have hnonneg : 0 ≤ (j:ℝ)/(2^M : ℝ) := by positivity
        linarith [hyI.1]
      have hy1 : y ≤ 1 := by linarith [hyI.2, htop]
      have hy1' : y < 1 := by
        by_contra! hge
        have heq : y = 1 := by linarith
        rw [heq] at hyI
        have hlt : (1:ℝ) < ((j:ℝ)+1)/(2^M : ℝ) := hyI.2
        rw [lt_div_iff₀ h2pos] at hlt
        have hltR : (2^M : ℝ) < (j:ℝ) + 1 := by simpa using hlt
        have hltN : 2^M < j+1 := by exact_mod_cast hltR
        omega
      exact ⟨(mem_Ico_iff_bitPrefix_eq hy0 hy1').mp hyI, hy0, hy1⟩
  rw [realMeasure, hset, Measure.restrict_apply measurableSet_Ico]
  rw [Set.inter_eq_left.mpr ?_]
  · rw [Real.volume_Ico]
    have hsub : (((j:ℝ)+1)/(2^M : ℝ)) - ((j:ℝ)/(2^M : ℝ)) = (1:ℝ)/(2^M : ℝ) := by ring
    rw [hsub, ENNReal.ofReal_div_of_pos h2pos]
    simp [ENNReal.ofReal_pow (by norm_num : 0 ≤ (2:ℝ)), ENNReal.inv_pow]
  · intro y hy
    rw [Set.mem_Ico] at hy
    have hnonneg : 0 ≤ (j:ℝ)/(2^M : ℝ) := by positivity
    exact ⟨by linarith [hy.1, hnonneg], by linarith [hy.2, htop]⟩

/-- Among `s < 2^d` (`d ≥ 1`), exactly `2^(d-1)` have `s % 2 = c` (for `c < 2`):
the bijection `i ↦ 2i + c` from `range (2^(d-1))`. -/
lemma card_mod_two_eq (d c : ℕ) (hd : 1 ≤ d) (hc : c < 2) :
    ((Finset.range (2^d)).filter (fun s => s % 2 = c)).card = 2^(d-1) := by
  have hpow : (2:ℕ)^d = 2 * 2^(d-1) := by
    calc
      (2:ℕ)^d = (2:ℕ)^((d-1)+1) := by rw [Nat.sub_add_cancel hd]
      _ = 2^(d-1) * 2 := pow_succ _ _
      _ = 2 * 2^(d-1) := mul_comm _ _
  have himg : (Finset.range (2^d)).filter (fun s => s % 2 = c) =
      (Finset.range (2^(d-1))).image (fun i => 2*i + c) := by
    ext s
    simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_image]
    constructor
    · rintro ⟨hs, hmod⟩
      refine ⟨s/2, ?_, ?_⟩
      · rw [hpow] at hs; omega
      · omega
    · rintro ⟨i, hi, rfl⟩
      constructor
      · rw [hpow]; omega
      · omega
  rw [himg, Finset.card_image_of_injective _ (fun a b h => by omega), Finset.card_range]

/-- The measure of a disjoint union of `bitPrefix M` fibers (indices `< 2^M`)
inside `[0,1]` is `card · 2^{-M}`. -/
lemma realMeasure_fiber_union {M : ℕ} (J : Finset ℕ) (hJ : ∀ j ∈ J, j < 2^M) :
    realMeasure (⋃ j ∈ J, ({y : ℝ | bitPrefix M y = j} ∩ Set.Icc (0:ℝ) 1))
    = (J.card : ℝ≥0∞) * ((2:ℝ≥0∞)⁻¹)^M := by
  have h2pos : 0 < (2:ℝ)^M := by positivity
  have h1 : bitPrefix M 1 = 2^M := by
    rw [bitPrefix, mul_one, show (2:ℝ)^M = ((2^M : ℕ) : ℝ) by push_cast; rfl,
      Nat.floor_natCast]
  have hset : (⋃ j ∈ J, ({y : ℝ | bitPrefix M y = j} ∩ Set.Icc (0:ℝ) 1)) =
      ⋃ j ∈ J, Set.Ico ((j:ℝ)/(2^M : ℝ)) (((j:ℝ)+1)/(2^M : ℝ)) := by
    ext y
    simp only [Set.mem_iUnion₂, Set.mem_inter_iff, Set.mem_ofPred_eq, Set.mem_Ico]
    constructor
    · rintro ⟨j, hj, hy, hy0, hy1⟩
      have hy1' : y < 1 := by
        by_contra! hge
        have heq : y = 1 := by linarith
        rw [heq, h1] at hy
        have := hJ j hj
        omega
      exact ⟨j, hj, (mem_Ico_iff_bitPrefix_eq hy0 hy1').mpr hy⟩
    · rintro ⟨j, hj, hlo, hhi⟩
      have hy0 : 0 ≤ y := by
        have hnonneg : 0 ≤ (j:ℝ)/(2^M : ℝ) := by positivity
        linarith
      have htop : ((j:ℝ)+1)/(2^M : ℝ) ≤ 1 := by
        rw [div_le_one h2pos]
        exact_mod_cast (by have := hJ j hj; omega : j+1 ≤ 2^M)
      have hy1 : y ≤ 1 := by linarith
      have hy1' : y < 1 := by
        by_contra! hge
        have heq : y = 1 := by linarith
        rw [heq] at hhi
        rw [lt_div_iff₀ h2pos] at hhi
        have hhiR : (2^M : ℝ) < (j:ℝ) + 1 := by simpa using hhi
        have hhiN : 2^M < j+1 := by exact_mod_cast hhiR
        have := hJ j hj
        omega
      have hyIco : y ∈ Set.Ico ((j:ℝ)/(2^M : ℝ)) (((j:ℝ)+1)/(2^M : ℝ)) := by
        rw [Set.mem_Ico]; exact ⟨hlo, hhi⟩
      exact ⟨j, hj, (mem_Ico_iff_bitPrefix_eq hy0 hy1').mp hyIco, hy0, hy1⟩
  rw [hset]
  rw [realMeasure, Measure.restrict_apply ?_]
  · rw [Set.inter_eq_left.mpr ?_]
    · rw [MeasureTheory.measure_biUnion_finset ?_ ?_]
      · simp only [Real.volume_Ico]
        have hvol : ∀ j, ENNReal.ofReal ((((j:ℝ)+1)/(2^M : ℝ)) - ((j:ℝ)/(2^M : ℝ)))
            = ((2:ℝ≥0∞)⁻¹)^M := by
          intro j
          have hsub : (((j:ℝ)+1)/(2^M : ℝ)) - ((j:ℝ)/(2^M : ℝ)) = (1:ℝ)/(2^M : ℝ) := by ring
          rw [hsub, ENNReal.ofReal_div_of_pos h2pos]
          simp [ENNReal.ofReal_pow (by norm_num : 0 ≤ (2:ℝ)), ENNReal.inv_pow]
        simp_rw [hvol]
        simp
      · -- pairwise disjoint
        intro i hi j hj hij
        simp only [Set.Ico_disjoint_Ico]
        rcases Nat.lt_or_gt_of_ne hij with (h | h)
        · have hle : (i:ℝ)+1 ≤ (j:ℝ) := by exact_mod_cast (by omega : i+1 ≤ j)
          have hdiv : (((i:ℝ)+1)/(2^M : ℝ)) ≤ ((j:ℝ)/(2^M : ℝ)) := by gcongr
          exact le_trans (min_le_left _ _) (le_trans hdiv (le_max_right _ _))
        · have hle : (j:ℝ)+1 ≤ (i:ℝ) := by exact_mod_cast (by omega : j+1 ≤ i)
          have hdiv : (((j:ℝ)+1)/(2^M : ℝ)) ≤ ((i:ℝ)/(2^M : ℝ)) := by gcongr
          exact le_trans (min_le_right _ _) (le_trans hdiv (le_max_left _ _))
      · intro i hi; exact measurableSet_Ico
    · -- each Ico ⊆ Icc 0 1
      refine Set.iUnion₂_subset ?_
      intro j hj y hy
      rw [Set.mem_Ico] at hy
      have htop : ((j:ℝ)+1)/(2^M : ℝ) ≤ 1 := by
        rw [div_le_one h2pos]
        exact_mod_cast (by have := hJ j hj; omega : j+1 ≤ 2^M)
      have hnonneg : 0 ≤ (j:ℝ)/(2^M : ℝ) := by positivity
      exact ⟨by linarith [hy.1, hnonneg], by linarith [hy.2, htop]⟩
  · -- measurability of the union of Icos
    refine MeasurableSet.biUnion (Finset.countable_toSet _) ?_
    intro j hj; exact measurableSet_Ico

/-! ### 6. The joint constraint lemma: `K` digit constraints have measure `2^{-K}`

Architecture: work with `Ico`-based fibers (excluding the point `y = 1`, which
makes every set equality exact).  After `K` constraints the constraint set is a
union of `bitPrefix`-`M` fibers (`M` = position of the last constraint); each
additional constraint refines every fiber into exactly half as many sub-fibers
(`step_set_eq`), halving the measure (`realMeasure_step`). -/

/-- A `bitPrefix`-`M` fiber restricted to `[0,1)`.  Using `Ico` (not `Icc`)
excludes `y = 1`, making all set equalities below exact. -/
def fiber (M j : ℕ) : Set ℝ := {y : ℝ | bitPrefix M y = j} ∩ Set.Ico (0:ℝ) 1

/-- For `j < 2^M` the fiber is exactly a half-open dyadic interval. -/
lemma fiber_eq_Ico {M j : ℕ} (hj : j < 2^M) :
    fiber M j = Set.Ico ((j:ℝ)/(2^M : ℝ)) (((j:ℝ)+1)/(2^M : ℝ)) := by
  ext y
  rw [fiber, Set.mem_inter_iff, Set.mem_ofPred_eq, Set.mem_Ico]
  constructor
  · rintro ⟨hy, hy0, hy1⟩
    exact (mem_Ico_iff_bitPrefix_eq hy0 hy1).mpr hy
  · intro hyI
    rw [Set.mem_Ico] at hyI
    have hy0 : 0 ≤ y := by
      have hnonneg : 0 ≤ (j:ℝ)/(2^M : ℝ) := by positivity
      linarith [hyI.1]
    have htop : ((j:ℝ)+1)/(2^M : ℝ) ≤ 1 := by
      rw [div_le_one (by positivity : 0 < (2:ℝ)^M)]
      exact_mod_cast (by omega : j+1 ≤ 2^M)
    have hy1 : y < 1 := by linarith [hyI.2, htop]
    exact ⟨(mem_Ico_iff_bitPrefix_eq hy0 hy1).mp hyI, hy0, hy1⟩

/-- `realMeasure` does not see the endpoint `y = 1`: intersecting with `Icc` or
with `Ico` gives the same measure (the sets differ only at the null point 1). -/
lemma realMeasure_inter_Icc_eq_inter_Ico (A : Set ℝ) :
    realMeasure (A ∩ Set.Icc (0:ℝ) 1) = realMeasure (A ∩ Set.Ico (0:ℝ) 1) := by
  let μ := volume.restrict (Set.Icc (0:ℝ) 1)
  have hnull : μ ({(1:ℝ)} : Set ℝ) = 0 := by
    rw [Measure.restrict_apply (measurableSet_singleton (1:ℝ))]
    simp
  have hAE : A ∩ Set.Icc (0:ℝ) 1 =ᵐ[μ] A ∩ Set.Ico (0:ℝ) 1 := by
    have hne : ∀ᵐ y ∂μ, y ≠ (1:ℝ) := by
      have hmem : ({y : ℝ | y ≠ (1:ℝ)}) ∈ ae μ := by
        rw [show {y : ℝ | y ≠ (1:ℝ)} = ({(1:ℝ)} : Set ℝ)ᶜ by ext z; simp]
        exact compl_mem_ae_iff.mpr hnull
      exact hmem
    filter_upwards [hne] with y hy
    by_cases hyA : y ∈ A
    · simp only [Set.mem_inter_iff, Set.mem_Icc, Set.mem_Ico, hyA, true_and]
      apply propext
      exact ⟨fun h => ⟨h.1, lt_of_le_of_ne h.2 hy⟩, fun h => ⟨h.1, h.2.le⟩⟩
    · simp [hyA, Set.mem_inter_iff, Set.mem_Icc, Set.mem_Ico]
  exact Filter.EventuallyEqSet.measure_eq hAE

/-- Each fiber has measure exactly `2^{-M}` under `realMeasure`. -/
lemma realMeasure_fiber {M j : ℕ} (hj : j < 2^M) :
    realMeasure (fiber M j) = ((2:ℝ≥0∞)⁻¹)^M := by
  rw [fiber, ← realMeasure_inter_Icc_eq_inter_Ico]
  exact realMeasure_bitPrefix_eq hj

/-- Disjoint fiber unions: measure = card · 2^{-M}. -/
lemma realMeasure_fiber_union_i {M : ℕ} (J : Finset ℕ) (hJ : ∀ j ∈ J, j < 2^M) :
    realMeasure (⋃ j ∈ J, fiber M j) = (J.card : ℝ≥0∞) * ((2:ℝ≥0∞)⁻¹)^M := by
  have hA : (⋃ j ∈ J, fiber M j) = (⋃ j ∈ J, {y : ℝ | bitPrefix M y = j}) ∩ Set.Ico (0:ℝ) 1 := by
    ext y
    simp only [fiber, Set.mem_iUnion₂, Set.mem_inter_iff, Set.mem_ofPred_eq, Set.mem_Ico]
    constructor
    · rintro ⟨j, hj, hy, hy0, hy1⟩; exact ⟨⟨j, hj, hy⟩, hy0, hy1⟩
    · rintro ⟨⟨j, hj, hy⟩, hy0, hy1⟩; exact ⟨j, hj, hy, hy0, hy1⟩
  have hA' : (⋃ j ∈ J, ({y : ℝ | bitPrefix M y = j} ∩ Set.Icc (0:ℝ) 1)) =
      (⋃ j ∈ J, {y : ℝ | bitPrefix M y = j}) ∩ Set.Icc (0:ℝ) 1 := by
    ext y
    simp only [Set.mem_iUnion₂, Set.mem_inter_iff, Set.mem_ofPred_eq, Set.mem_Icc]
    constructor
    · rintro ⟨j, hj, hy, hy0, hy1⟩; exact ⟨⟨j, hj, hy⟩, hy0, hy1⟩
    · rintro ⟨⟨j, hj, hy⟩, hy0, hy1⟩; exact ⟨j, hj, hy, hy0, hy1⟩
  rw [hA, ← realMeasure_inter_Icc_eq_inter_Ico, ← hA']
  exact realMeasure_fiber_union J hJ

/-- `(j·2^d + s) % 2 = s % 2` for `d ≥ 1`: the high part `j·2^d` is even. -/
lemma mod_two_add_mul_pow_two (j s d : ℕ) (hd : 1 ≤ d) : (j * 2^d + s) % 2 = s % 2 := by
  have h2d : 2 ∣ 2^d := by
    simpa using pow_dvd_pow (2:ℕ) hd
  rw [Nat.add_mod, Nat.mul_mod, Nat.mod_eq_zero_of_dvd h2d, mul_zero, Nat.zero_mod, zero_add,
    Nat.mod_mod]

/-- The refined fiber index set after adding one digit constraint `d` positions
beyond `M`: pairs `(j, s)` with `j ∈ J`, `s < 2^d`, `s % 2 = c`, mapped to
`j·2^d + s`. -/
def stepIndex (d : ℕ) (J : Finset ℕ) (c : ℕ) : Finset ℕ :=
  (J ×ˢ ((Finset.range (2^d)).filter (fun s => s % 2 = c))).image
    (fun q : ℕ × ℕ => q.1 * 2^d + q.2)

/-- Every index in `stepIndex d J c` is `< 2^(M+d)` when all `j ∈ J` are `< 2^M`. -/
lemma stepIndex_lt {M d : ℕ} (J : Finset ℕ) (hJ : ∀ j ∈ J, j < 2^M) (c : ℕ) :
    ∀ p ∈ stepIndex d J c, p < 2^(M+d) := by
  intro p hp
  rw [stepIndex, Finset.mem_image] at hp
  rcases hp with ⟨⟨j, s⟩, hp, rfl⟩
  simp only [Finset.mem_product, Finset.mem_filter, Finset.mem_range] at hp
  rcases hp with ⟨hj, hs_lt, _hs_mod⟩
  calc
    j * 2^d + s < j * 2^d + 2^d := Nat.add_lt_add_left hs_lt _
    _ = (j+1) * 2^d := by ring
    _ ≤ 2^M * 2^d := Nat.mul_le_mul_right _ (by have := hJ j hj; omega : j+1 ≤ 2^M)
    _ = 2^(M+d) := by rw [pow_add]

/-- Card of the refined index set: `J.card · 2^(d-1)`. -/
lemma card_stepIndex (d : ℕ) (hd : 1 ≤ d) (J : Finset ℕ) (c : ℕ) (hc : c < 2) :
    (stepIndex d J c).card = J.card * 2^(d-1) := by
  rw [stepIndex, Finset.card_image_of_injOn ?_]
  · rw [Finset.card_product, card_mod_two_eq d c hd hc]
  · intro a ha b hb heq
    rcases a with ⟨j₁, s₁⟩
    rcases b with ⟨j₂, s₂⟩
    simp only [Finset.mem_coe, Finset.mem_product, Finset.mem_filter, Finset.mem_range] at ha hb
    rcases ha with ⟨hj₁, hs₁lt, _⟩
    rcases hb with ⟨hj₂, hs₂lt, _⟩
    simp only at heq
    have hdiv1 : (j₁ * 2^d + s₁) / 2^d = j₁ := by
      rw [mul_comm j₁ (2^d), Nat.mul_add_div (by positivity : 0 < 2^d) j₁ s₁,
        Nat.div_eq_of_lt hs₁lt, add_zero]
    have hdiv2 : (j₂ * 2^d + s₂) / 2^d = j₂ := by
      rw [mul_comm j₂ (2^d), Nat.mul_add_div (by positivity : 0 < 2^d) j₂ s₂,
        Nat.div_eq_of_lt hs₂lt, add_zero]
    have hj12 : j₁ = j₂ := by rw [← hdiv1, ← hdiv2, heq]
    have hs12 : s₁ = s₂ := by
      rw [hj12] at heq
      omega
    simp [hj12, hs12]

/-- **Step set equality.**  Adding the digit constraint `bitR (M+d) y = c` to a
union of `bitPrefix`-`M` fibers refines it into the union of the `bitPrefix`-(M+d)
fibers indexed by `stepIndex d J c`. -/
lemma step_set_eq {M d : ℕ} (hd : 1 ≤ d) (J : Finset ℕ) (c : ℕ) :
    (⋃ j ∈ J, fiber M j) ∩ {y : ℝ | bitR (M+d) y = (c : ℤ)} =
      ⋃ p ∈ stepIndex d J c, fiber (M+d) p := by
  have hM1 : 1 ≤ M+d := by omega
  ext y
  simp only [Set.mem_inter_iff, Set.mem_iUnion₂, Set.mem_ofPred_eq, fiber, Set.mem_Ico,
    stepIndex, Finset.mem_image, Finset.mem_product, Finset.mem_filter, Finset.mem_range]
  constructor
  · rintro ⟨⟨j, hj, hy, hy0, hy1⟩, hybit⟩
    set j' := bitPrefix (M+d) y with hj'def
    have hdiv : j' / 2^d = j := by
      rw [hj'def]
      have h := bitPrefix_div_pow_sub y hy0 hy1 (M := M) (M' := M+d) (by omega : M ≤ M+d)
      rw [Nat.add_sub_cancel_left] at h
      rw [h]
      exact hy
    have hmod : j' % 2 = c := by
      rw [hj'def, bitPrefix_mod_two_eq_bitR y hy0 hy1 hM1, hybit]
      simp
    set s := j' % 2^d with hsdef
    have hjeq : j' = j * 2^d + s := by
      calc
        j' = 2^d * (j' / 2^d) + j' % 2^d := (Nat.div_add_mod j' (2^d)).symm
        _ = 2^d * j + s := by rw [hdiv, hsdef]
        _ = j * 2^d + s := by rw [mul_comm]
    have hs_lt : s < 2^d := Nat.mod_lt _ (by positivity : 0 < 2^d)
    have hs_mod : s % 2 = c := by
      rw [← hmod, hjeq, mod_two_add_mul_pow_two j s d hd]
    refine ⟨j * 2^d + s, ⟨(j, s), ⟨hj, hs_lt, hs_mod⟩, rfl⟩, ?_, hy0, hy1⟩
    exact hjeq
  · rintro ⟨p, ⟨⟨j, s⟩, ⟨hj, hs_lt, hs_mod⟩, rfl⟩, hprefix, hy0, hy1⟩
    have hdiv : bitPrefix M y = j := by
      rw [← bitPrefix_div_pow_sub y hy0 hy1 (M := M) (M' := M+d) (by omega : M ≤ M+d)]
      rw [Nat.add_sub_cancel_left, hprefix, mul_comm j (2^d),
        Nat.mul_add_div (by positivity : 0 < 2^d) j s, Nat.div_eq_of_lt hs_lt, add_zero]
    have hmod : (j * 2^d + s) % 2 = c := by
      rw [mod_two_add_mul_pow_two j s d hd, hs_mod]
    have hbitR : bitR (M+d) y = (c : ℤ) := by
      have htoNat : (bitR (M+d) y).toNat = c := by
        rw [← bitPrefix_mod_two_eq_bitR y hy0 hy1 hM1, hprefix, hmod]
      have h01 := bitR_mem_zero_one hy0 hy1 (by omega : 0 < M+d)
      rcases h01 with (h | h)
      · have hc0 : c = 0 := by simpa [h] using htoNat.symm
        simp [h, hc0]
      · have hc1 : c = 1 := by simpa [h] using htoNat.symm
        simp [h, hc1]
    exact ⟨⟨j, hj, hdiv, hy0, hy1⟩, hbitR⟩

/-- **Step measure.**  Adding one digit constraint `d ≥ 1` positions beyond `M`
halves the measure of a fiber union: `card · 2^{-(M+1)}`. -/
lemma realMeasure_step {M d : ℕ} (hd : 1 ≤ d) (J : Finset ℕ) (hJ : ∀ j ∈ J, j < 2^M)
    (c : ℕ) (hc : c < 2) :
    realMeasure ((⋃ j ∈ J, fiber M j) ∩ {y : ℝ | bitR (M+d) y = (c : ℤ)})
    = (J.card : ℝ≥0∞) * ((2:ℝ≥0∞)⁻¹)^(M+1) := by
  rw [step_set_eq hd J c]
  rw [realMeasure_fiber_union_i _ (stepIndex_lt J hJ c)]
  rw [card_stepIndex d hd J c hc]
  push_cast
  rw [mul_assoc (J.card : ℝ≥0∞) ((2:ℝ≥0∞)^(d-1))]
  congr 1
  -- goal: (2:ℝ≥0∞)^(d-1) * ((2:ℝ≥0∞)⁻¹)^(M+d) = ((2:ℝ≥0∞)⁻¹)^(M+1)
  have hpow : M+d = (d-1) + (M+1) := by omega
  rw [hpow, pow_add, ← mul_assoc, ← mul_pow]
  rw [show (2:ℝ≥0∞) * (2:ℝ≥0∞)⁻¹ = 1 from ENNReal.mul_inv_cancel (by norm_num) (by norm_num)]
  simp

/-- `step_set_eq` with the target position `M'` given explicitly via `M' = M + d`. -/
lemma step_set_eq' {M M' d : ℕ} (hd : 1 ≤ d) (hM' : M' = M + d) (J : Finset ℕ) (c : ℕ) :
    (⋃ j ∈ J, fiber M j) ∩ {y : ℝ | bitR M' y = (c : ℤ)} =
      ⋃ p ∈ stepIndex d J c, fiber M' p := by
  subst hM'
  exact step_set_eq hd J c

/-- `realMeasure_step` with the target position `M'` given explicitly via `M' = M + d`. -/
lemma realMeasure_step' {M M' d : ℕ} (hd : 1 ≤ d) (hM' : M' = M + d) (J : Finset ℕ)
    (hJ : ∀ j ∈ J, j < 2^M) (c : ℕ) (hc : c < 2) :
    realMeasure ((⋃ j ∈ J, fiber M j) ∩ {y : ℝ | bitR M' y = (c : ℤ)})
    = (J.card : ℝ≥0∞) * ((2:ℝ≥0∞)⁻¹)^(M+1) := by
  subst hM'
  exact realMeasure_step hd J hJ c hc

/-- Position of the last digit constraint after `K` constraints:
`pos f 0 = 0`, `pos f (K+1) = f K`. -/
def pos (f : ℕ → ℕ) : ℕ → ℕ
  | 0 => 0
  | K+1 => f K

/-- The constraint set after `K` digit constraints, defined recursively. -/
def constraintSet (f c : ℕ → ℕ) : ℕ → Set ℝ
  | 0 => Set.Ico (0:ℝ) 1
  | K+1 => constraintSet f c K ∩ {y : ℝ | bitR (f K) y = (c K : ℤ)}

lemma constraintSet_eq (f c : ℕ → ℕ) (K : ℕ) :
    constraintSet f c K = {y : ℝ | ∀ i < K, bitR (f i) y = (c i : ℤ)} ∩ Set.Ico (0:ℝ) 1 := by
  induction K with
  | zero => ext y; simp [constraintSet]
  | succ K ih =>
    rw [constraintSet, ih]
    ext y
    simp only [Set.mem_inter_iff, Set.mem_ofPred_eq, Set.mem_Ico]
    constructor
    · rintro ⟨⟨hy, hy0, hy1⟩, hbit⟩
      refine ⟨?_, hy0, hy1⟩
      intro i hi
      by_cases hiK : i < K
      · exact hy i hiK
      · have heq : i = K := by omega
        subst heq; exact hbit
    · rintro ⟨hy, hy0, hy1⟩
      refine ⟨⟨?_, hy0, hy1⟩, hy K (by omega)⟩
      intro i hi
      exact hy i (by omega)

/-- Strictly monotone `f` with `f 0 ≥ 1` grows at least as fast as `i ↦ i+1`. -/
lemma strictMono_succ_le (f : ℕ → ℕ) (hf : StrictMono f) (hf0 : 1 ≤ f 0) (i : ℕ) :
    i+1 ≤ f i := by
  induction i with
  | zero => omega
  | succ i ih =>
    have hlt : f i < f (i+1) := hf (Nat.lt_succ_self i)
    omega

lemma pos_lt_f (f : ℕ → ℕ) (hf : StrictMono f) (hf0 : 1 ≤ f 0) (K : ℕ) : pos f K < f K := by
  cases K with
  | zero => simpa [pos] using (by omega : 0 < f 0)
  | succ K => rw [pos]; exact hf (Nat.lt_succ_self K)

lemma le_pos (f : ℕ → ℕ) (hf : StrictMono f) (hf0 : 1 ≤ f 0) (K : ℕ) : K ≤ pos f K := by
  cases K with
  | zero => omega
  | succ K => rw [pos]; exact strictMono_succ_le f hf hf0 K

/-- **Main theorem (joint constraint lemma).**  For strictly increasing positions
`f` with `f 0 ≥ 1` and digits `c i < 2`, the set of `y ∈ [0,1)` matching the first
`K` constraints `bitR (f i) y = c i` has `realMeasure` exactly `2^{-K}`. -/
theorem realMeasure_constraintSet (f c : ℕ → ℕ) (hf : StrictMono f) (hf0 : 1 ≤ f 0)
    (hc : ∀ i, c i < 2) (K : ℕ) :
    realMeasure (constraintSet f c K) = ((2:ℝ≥0∞)⁻¹)^K := by
  have hspec : ∀ K : ℕ, ∃ (J : Finset ℕ), (∀ j ∈ J, j < 2^(pos f K)) ∧
      J.card = 2^(pos f K - K) ∧ constraintSet f c K = ⋃ j ∈ J, fiber (pos f K) j ∧
      realMeasure (constraintSet f c K) = ((2:ℝ≥0∞)⁻¹)^K := by
    intro K
    induction K with
    | zero =>
      refine ⟨{0}, ?_, ?_, ?_, ?_⟩
      · intro j hj; simp at hj; subst j; norm_num [pos]
      · norm_num [pos]
      · rw [constraintSet]
        ext y
        simp only [pos, Finset.mem_singleton, Set.mem_iUnion₂, fiber, Set.mem_inter_iff,
          Set.mem_ofPred_eq, Set.mem_Ico]
        constructor
        · rintro ⟨hy0, hy1⟩
          refine ⟨0, rfl, ?_, hy0, hy1⟩
          exact (mem_Ico_iff_bitPrefix_eq hy0 hy1 (m := 0) (j := 0)).mp
            (by simpa using Set.mem_Ico.mpr ⟨hy0, hy1⟩)
        · rintro ⟨j, rfl, hy, hy0, hy1⟩; exact ⟨hy0, hy1⟩
      · rw [constraintSet, realMeasure, Measure.restrict_apply measurableSet_Ico]
        rw [Set.inter_eq_left.mpr Set.Ico_subset_Icc_self]
        simp [Real.volume_Ico]
    | succ K ih =>
      rcases ih with ⟨J, hJ, hcard, hset, _hmeas⟩
      have hlt : pos f K < f K := pos_lt_f f hf hf0 K
      have hd1 : 1 ≤ f K - pos f K := by omega
      have hM'set : f K = pos f K + (f K - pos f K) := by omega
      have hKM : K ≤ pos f K := le_pos f hf hf0 K
      have hpos_succ : pos f (K+1) = f K := rfl
      refine ⟨stepIndex (f K - pos f K) J (c K), ?_, ?_, ?_, ?_⟩
      · -- all refined indices are < 2^(pos f (K+1)) = 2^(f K)
        rw [hpos_succ]
        intro p hp
        have h := stepIndex_lt J hJ (c K) p hp
        rw [← hM'set] at h
        exact h
      · -- card: J.card · 2^(d-1) = 2^(f K - (K+1))
        rw [hpos_succ, card_stepIndex (f K - pos f K) hd1 J (c K) (hc K), hcard, ← pow_add]
        congr 1
        omega
      · -- set equality via the step lemma
        rw [constraintSet, hset, hpos_succ]
        exact step_set_eq' (M := pos f K) (M' := f K) (d := f K - pos f K) hd1 hM'set J (c K)
      · -- measure via the step lemma + ENNReal exponent arithmetic
        rw [constraintSet, hset]
        rw [realMeasure_step' (M := pos f K) (M' := f K) (d := f K - pos f K) hd1 hM'set J hJ
          (c K) (hc K)]
        rw [hcard]
        push_cast
        have hpow : pos f K + 1 = (pos f K - K) + (K+1) := by omega
        rw [hpow, pow_add, ← mul_assoc, ← mul_pow]
        rw [show (2:ℝ≥0∞) * (2:ℝ≥0∞)⁻¹ = 1 from
          ENNReal.mul_inv_cancel (by norm_num) (by norm_num)]
        simp
  rcases hspec K with ⟨J, _hJ, _hcard, _hset, hmeas⟩
  exact hmeas

/-- The joint constraint lemma in `∀`-form, on `[0,1)`. -/
theorem realMeasure_bitR_constraints (f c : ℕ → ℕ) (hf : StrictMono f) (hf0 : 1 ≤ f 0)
    (hc : ∀ i, c i < 2) (K : ℕ) :
    realMeasure ({y : ℝ | ∀ i < K, bitR (f i) y = (c i : ℤ)} ∩ Set.Ico (0:ℝ) 1)
    = ((2:ℝ≥0∞)⁻¹)^K := by
  rw [← constraintSet_eq f c K]
  exact realMeasure_constraintSet f c hf hf0 hc K

/-- The joint constraint lemma on `[0,1]` (the endpoint `y = 1` is null). -/
theorem realMeasure_bitR_constraints_Icc (f c : ℕ → ℕ) (hf : StrictMono f) (hf0 : 1 ≤ f 0)
    (hc : ∀ i, c i < 2) (K : ℕ) :
    realMeasure ({y : ℝ | ∀ i < K, bitR (f i) y = (c i : ℤ)} ∩ Set.Icc (0:ℝ) 1)
    = ((2:ℝ≥0∞)⁻¹)^K := by
  rw [realMeasure_inter_Icc_eq_inter_Ico]
  exact realMeasure_bitR_constraints f c hf hf0 hc K

/-! ### 7. The vacuity theorem: primeReveal extropy is `⊤` when the spectrum is nonempty

The fiber of `primeReveal x n` at `x` constrains the bits of `y` at all positions
`p, p², p³, …` (for the least prime `p` of the spectrum of `x`), because
`p^(k+1) ∈ smoothPart Q S ↔ p^(k+1) ∈ S` whenever `p ∈ Q`.  Infinitely many
independent bit constraints force measure zero by the joint `2^-K` lemma, so the
extropy `log(μ univ / μ fiber)` is `log(1/0) = ⊤`. -/

open Entropy.Defs

/-- The least prime of a nonempty prime spectrum lies in every prime prefix
of length `≥ 1`. -/
lemma spectrum_primePrefix_nonempty (x : ℝ) (hP : (primeSpectrumOfReal x).Nonempty) {n : ℕ}
    (hn : 1 ≤ n) : ∃ p ∈ primePrefix (primeSpectrumOfReal x) n, Nat.Prime p := by
  classical
  let p₀ := Nat.find hP
  have hp₀mem : p₀ ∈ primeSpectrumOfReal x := Nat.find_spec hP
  have hp₀prime : Nat.Prime p₀ := by
    simp only [primeSpectrumOfReal, primeDivisors, Set.mem_ofPred_eq] at hp₀mem
    exact hp₀mem.1
  have hempty : {q ∈ primeSpectrumOfReal x | q < p₀} = (∅ : Set ℕ) := by
    ext q
    simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
    rintro ⟨hqP, hqlt⟩
    exact Nat.find_min hP hqlt hqP
  refine ⟨p₀, ?_, hp₀prime⟩
  simp only [primePrefix, Set.mem_ofPred_eq]
  refine ⟨hp₀mem, ?_⟩
  rw [hempty]
  simp
  omega

/-- For `m = p^(k+1)` with `p ∈ Q` prime, membership in `smoothPart Q S` is just
membership in `S`: every prime divisor of `p^(k+1)` equals `p`. -/
lemma mem_smoothPart_pow_succ_iff {Q S : Set ℕ} {p : ℕ} (hpQ : p ∈ Q) (hp : Nat.Prime p) (k : ℕ) :
    p^(k+1) ∈ smoothPart Q S ↔ p^(k+1) ∈ S := by
  simp only [smoothPart, Set.mem_ofPred_eq]
  constructor
  · exact fun h => h.1
  · intro hm
    refine ⟨hm, ?_⟩
    intro q hqprime hqdvd
    have hqp : q ∣ p := hqprime.dvd_of_dvd_pow hqdvd
    have hqeq : q = p := (Nat.prime_dvd_prime_iff_eq hqprime hp).mp hqp
    rw [hqeq]
    exact hpQ

/-- If `y` lies in the primeReveal fiber of `x` at stage `n`, then for every `k`,
`p^(k+1) ∈ natSetOfReal y ↔ p^(k+1) ∈ natSetOfReal x` (for `p` in the prefix). -/
lemma primeReveal_fiber_pow_mem_iff {x y : ℝ} {n p : ℕ}
    (hpQ : p ∈ primePrefix (primeSpectrumOfReal x) n) (hp : Nat.Prime p)
    (hy : primeReveal x n y = primeReveal x n x) (k : ℕ) :
    p^(k+1) ∈ natSetOfReal y ↔ p^(k+1) ∈ natSetOfReal x := by
  have hmem : p^(k+1) ∈ primeReveal x n y ↔ p^(k+1) ∈ primeReveal x n x := by rw [hy]
  simp only [primeReveal] at hmem
  rw [mem_smoothPart_pow_succ_iff hpQ hp k, mem_smoothPart_pow_succ_iff hpQ hp k] at hmem
  exact hmem

/-- **Vacuity theorem.**  Whenever the prime spectrum of `x` is nonempty, the
extropy of `x` along `primeReveal x n` (any stage `n ≥ 1`) under `realMeasure`
is `⊤`: the fiber constrains infinitely many independent bits (at positions
`p, p², p³, …` for the least spectrum prime `p`), hence has measure zero. -/
theorem extropy_primeReveal_eq_top (x : ℝ) (hP : (primeSpectrumOfReal x).Nonempty) {n : ℕ}
    (hn : 1 ≤ n) :
    extropy (inferInstance : MeasurableSpace ℝ) x (primeReveal x n) realMeasure = ⊤ := by
  classical
  obtain ⟨p, hpQ, hpprime⟩ := spectrum_primePrefix_nonempty x hP hn
  have hp2 : 2 ≤ p := hpprime.two_le
  -- digit sequence and constraint positions
  let c : ℕ → ℕ := fun k => if p^(k+1) ∈ natSetOfReal x then 1 else 0
  have hc : ∀ k, c k < 2 := by
    intro k; dsimp [c]; split <;> norm_num
  let f : ℕ → ℕ := fun k => p^(k+1)
  have hf : StrictMono f := by
    apply strictMono_nat_of_lt_succ
    intro k
    dsimp [f]
    exact Nat.pow_lt_pow_right hpprime.one_lt (by omega)
  have hf0 : 1 ≤ f 0 := by
    dsimp [f]
    rw [pow_one]
    omega
  have hfpos : ∀ k, 0 < f k := by
    intro k; dsimp [f]; positivity
  -- the fiber and the rational set
  let F : Set ℝ := functionalEquivalenceClass x (primeReveal x n)
  have hFmem : ∀ y, y ∈ F ↔ primeReveal x n y = primeReveal x n x := by
    intro y; simp [F, functionalEquivalenceClass]
  let R : Set ℝ := Set.range (fun q : ℚ => (q : ℝ))
  have hRcount : R.Countable := Set.countable_range _
  have hRnull : volume R = 0 := hRcount.measure_zero volume
  have hirr_iff : ∀ y : ℝ, Irrational y ↔ y ∉ R := by
    intro y; simp [R, Irrational]
  -- key inclusion: F ∩ Icc ⊆ (constraint set ∩ Icc) ∪ (R ∩ Icc), for each K
  have hincl : ∀ K : ℕ, F ∩ Set.Icc (0:ℝ) 1 ⊆
      ({y : ℝ | ∀ k < K, bitR (f k) y = (c k : ℤ)} ∩ Set.Icc (0:ℝ) 1) ∪ (R ∩ Set.Icc (0:ℝ) 1) := by
    intro K y hy
    rcases hy with ⟨hyF, hy0, hy1⟩
    by_cases hirr : Irrational y
    · apply Set.mem_union_left
      have hy1' : y < 1 := by
        by_contra! hge
        have heq : y = 1 := by linarith
        have h1R : (1:ℝ) ∈ R := by
          refine ⟨1, ?_⟩
          norm_num
        rw [heq] at hirr
        exact ((hirr_iff 1).mp hirr) h1R
      refine ⟨?_, hy0, hy1⟩
      intro k hk
      have hbridge : f k ∈ natSetOfReal y ↔ bitR (f k) y = 1 := by
        simpa [natSetOfReal] using
          mem_realToInfiniteNatSet_iff_bitR_of_irrational hy0 hy1' hirr (hfpos k)
      have hfiber : f k ∈ natSetOfReal y ↔ f k ∈ natSetOfReal x := by
        dsimp [f]
        exact primeReveal_fiber_pow_mem_iff hpQ hpprime ((hFmem y).mp hyF) k
      have hcdef : c k = 1 ↔ f k ∈ natSetOfReal x := by
        dsimp [c, f]; simp
      have h01 : bitR (f k) y = 0 ∨ bitR (f k) y = 1 :=
        bitR_mem_zero_one hy0 hy1' (hfpos k)
      by_cases hc1 : c k = 1
      · have hmemy : f k ∈ natSetOfReal y := hfiber.mpr (hcdef.mp hc1)
        have hbit1 : bitR (f k) y = 1 := hbridge.mp hmemy
        simpa [hc1] using hbit1
      · have hc0 : c k = 0 := by have := hc k; omega
        have hmemx : f k ∉ natSetOfReal x := by
          intro h; have := hcdef.mpr h; omega
        have hmemy : f k ∉ natSetOfReal y := fun h => hmemx (hfiber.mp h)
        have hbit0 : bitR (f k) y = 0 := by
          rcases h01 with (h | h)
          · exact h
          · exact absurd (hbridge.mpr h) hmemy
        simpa [hc0] using hbit0
    · apply Set.mem_union_right
      refine ⟨?_, hy0, hy1⟩
      have hyR : y ∈ R := by
        have h := (not_congr (hirr_iff y)).mp hirr
        simpa using h
      exact hyR
  -- measure bound: realMeasure F ≤ 2^-K for every K
  have hbound : ∀ K : ℕ, realMeasure F ≤ ((2:ℝ≥0∞)⁻¹)^K := by
    intro K
    rw [realMeasure, Measure.restrict_apply' measurableSet_Icc]
    have hCK : volume ({y : ℝ | ∀ k < K, bitR (f k) y = (c k : ℤ)} ∩ Set.Icc (0:ℝ) 1)
        = ((2:ℝ≥0∞)⁻¹)^K := by
      rw [← realMeasure_bitR_constraints_Icc f c hf hf0 hc K, realMeasure,
        Measure.restrict_apply' measurableSet_Icc]
      simp [Set.inter_assoc]
    have hRz : volume (R ∩ Set.Icc (0:ℝ) 1) = 0 := by
      have hsub : volume (R ∩ Set.Icc (0:ℝ) 1) ≤ volume R :=
        measure_mono (fun _ h => h.1)
      rw [hRnull] at hsub
      exact bot_unique hsub
    calc
      volume (F ∩ Set.Icc (0:ℝ) 1) ≤
          volume (({y : ℝ | ∀ k < K, bitR (f k) y = (c k : ℤ)} ∩ Set.Icc (0:ℝ) 1) ∪
            (R ∩ Set.Icc (0:ℝ) 1)) := measure_mono (hincl K)
      _ ≤ volume ({y : ℝ | ∀ k < K, bitR (f k) y = (c k : ℤ)} ∩ Set.Icc (0:ℝ) 1) +
            volume (R ∩ Set.Icc (0:ℝ) 1) := measure_union_le _ _
      _ = ((2:ℝ≥0∞)⁻¹)^K + 0 := by rw [hCK, hRz]
      _ = ((2:ℝ≥0∞)⁻¹)^K := add_zero _
  have hFzero : realMeasure F = 0 := by
    have hlim : Filter.Tendsto (fun K : ℕ => ((2:ℝ≥0∞)⁻¹)^K) Filter.atTop (nhds 0) :=
      ENNReal.tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num)
    have hzero : realMeasure F ≤ 0 :=
      ge_of_tendsto hlim (Filter.Eventually.of_forall hbound)
    exact bot_unique hzero
  -- extropy = log(μ univ / μ fiber) = log(1/0) = log ⊤ = ⊤
  unfold extropy
  have huniv : realMeasure Set.univ = 1 := by
    rw [realMeasure, Measure.restrict_apply' measurableSet_Icc]
    simp [Real.volume_Icc]
  rw [show functionalEquivalenceClass x (primeReveal x n) = F from rfl, hFzero, huniv]
  rw [ENNReal.div_zero (by norm_num : (1:ℝ≥0∞) ≠ 0)]
  exact ENNReal.log_top

end BitMeasure