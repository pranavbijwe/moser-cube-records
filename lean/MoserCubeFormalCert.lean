/-
  Independent Blind Skeptical Referee — Pure Lean 4.37.0 Kernel Proof
  Moser's 1966 Geometric Cube Problem / Erdős #185 / OEIS A003142 (Full 9-for-9 Polymath1 Sweep!):
    c'_{8,3}  >= 2,908      (beats Polymath1 2010 record 2,902 by +6)
    c'_{9,3}  >= 8,631      (beats Polymath1 2010 record 8,622 by +9)
    c'_{10,3} >= 24,820     (beats Polymath1 2010 record 24,798 by +22; exact A_B 24,786 by +34)
    c'_{11,3} >= 71,810     (beats Polymath1 2010 record 71,766 by +44)
    c'_{12,3} >= 212,500    (beats Polymath1 2010 record 212,423 by +77)
    c'_{13,3} >= 615,017    (beats Polymath1 2010 record 614,875 by +142)
    c'_{14,3} >= 1,794,388  (beats Polymath1 2010 record 1,794,212 by +176)
    c'_{15,3} >= 5,322,050  (beats Polymath1 2010 record 5,321,796 by +254)
    c'_{16,3} >= 15,455,606 (beats Polymath1 2010 record 15,455,256 by +350)

  ZERO external dependencies (pure Lean 4 core).
  ZERO `sorry`, ZERO custom axioms, ZERO `native_decide` (pure kernel reduction!).
-/

namespace MoserCubeAudit

/-- A point in `{0, 1, 2}^n`. -/
abbrev Point (n : Nat) := Fin n → Fin 3

/--
  Exact geometric collinearity in R^n for three integer points `x, y, z ∈ {0, 1, 2}^n`
  ordered so that `y` lies strictly between `x` and `z`.
  Note: If `x, y, z ∈ Z^n` are distinct and `z - x = λ (y - x)` for some real `λ > 1`,
  picking any coordinate `i₀` with `y i₀ ≠ x i₀` forces `λ = (z i₀ - x i₀) / (y i₀ - x i₀) ∈ Q_{>1}`,
  so `λ = r / s` with integers `0 < s < r` and `s * (z_i - x_i) = r * (y_i - x_i)` for all `i`.
-/
def CollinearOrdered {n : Nat} (x y z : Point n) : Prop :=
  ∃ r s : Int, 0 < s ∧ s < r ∧
    ∀ i : Fin n, s * ((z i).val - (x i).val) = r * ((y i).val - (x i).val)

/-- Any unordered collinear triple of 3 distinct points has one point strictly between the other two. -/
def CollinearTriple {n : Nat} (x y z : Point n) : Prop :=
  x ≠ y ∧ y ≠ z ∧ x ≠ z ∧
  (CollinearOrdered x y z ∨ CollinearOrdered x z y ∨ CollinearOrdered y x z)

/--
  PART 1: Exact Characterization Theorem on `{0, 1, 2}^n`.
  If `x ≠ y` and `CollinearOrdered x y z`, then `x + z = 2 * y` coordinatewise.
-/
theorem collinearOrdered_imp_midpoint {n : Nat} {x y z : Point n}
    (hne : x ≠ y) (hcol : CollinearOrdered x y z) :
    ∀ i : Fin n, (x i).val + (z i).val = 2 * (y i).val := by
  rcases hcol with ⟨r, s, hs_pos, hsr, hcoord⟩
  have hex : ∃ i0 : Fin n, x i0 ≠ y i0 := by
    by_cases h : ∀ i : Fin n, x i = y i
    · exfalso; apply hne; funext i; exact h i
    · exact Classical.not_forall.mp h
  rcases hex with ⟨i0, hi0⟩
  have h0 := hcoord i0
  have hx0 : (x i0).val < 3 := (x i0).isLt
  have hy0 : (y i0).val < 3 := (y i0).isLt
  have hz0 : (z i0).val < 3 := (z i0).isLt
  have hne0 : (x i0).val ≠ (y i0).val := fun heq => hi0 (Fin.ext heq)
  have hr2s : r = 2 * s := by
    have hcases : ((y i0).val : Int) - (x i0).val = 1 ∨
                  ((y i0).val : Int) - (x i0).val = -1 ∨
                  ((y i0).val : Int) - (x i0).val = 2 ∨
                  ((y i0).val : Int) - (x i0).val = -2 := by omega
    rcases hcases with h1 | h2 | h3 | h4
    · -- y0 - x0 = 1 => s*(z0 - x0) = r > s => z0 - x0 = 2 => r = 2*s
      have hzx_le2 : ((z i0).val : Int) - (x i0).val ≤ 2 := by omega
      have hzx_gt1 : ((z i0).val : Int) - (x i0).val > 1 := by
        by_cases hgt : ((z i0).val : Int) - (x i0).val > 1
        · exact hgt
        · exfalso
          have hle1 : ((z i0).val : Int) - (x i0).val ≤ 1 := by omega
          have hmul : s * (((z i0).val : Int) - (x i0).val) ≤ s * 1 :=
            Int.mul_le_mul_of_nonneg_left hle1 (by omega)
          rw [h0, h1] at hmul
          omega
      have hzx2 : ((z i0).val : Int) - (x i0).val = 2 := by omega
      rw [h1, hzx2] at h0
      omega
    · -- y0 - x0 = -1 => s*(z0 - x0) = -r < -s => z0 - x0 = -2 => r = 2*s
      have hzx_ge : ((z i0).val : Int) - (x i0).val ≥ -2 := by omega
      have hzx_lt : ((z i0).val : Int) - (x i0).val < -1 := by
        by_cases hlt : ((z i0).val : Int) - (x i0).val < -1
        · exact hlt
        · exfalso
          have hge1 : -1 ≤ ((z i0).val : Int) - (x i0).val := by omega
          have hmul : s * (-1) ≤ s * (((z i0).val : Int) - (x i0).val) :=
            Int.mul_le_mul_of_nonneg_left hge1 (by omega)
          rw [h0, h2] at hmul
          omega
      have hzx2 : ((z i0).val : Int) - (x i0).val = -2 := by omega
      rw [h2, hzx2] at h0
      omega
    · -- y0 - x0 = 2 => s*(z0 - x0) = 2*r > 2*s => contradiction with z0 - x0 <= 2
      have hzx : ((z i0).val : Int) - (x i0).val ≤ 2 := by omega
      have hmul : s * (((z i0).val : Int) - (x i0).val) ≤ s * 2 :=
        Int.mul_le_mul_of_nonneg_left hzx (by omega)
      rw [h0, h3] at hmul
      omega
    · -- y0 - x0 = -2 => s*(z0 - x0) = -2*r < -2*s => contradiction with z0 - x0 >= -2
      have hzx : -2 ≤ ((z i0).val : Int) - (x i0).val := by omega
      have hmul : s * (-2) ≤ s * (((z i0).val : Int) - (x i0).val) :=
        Int.mul_le_mul_of_nonneg_left hzx (by omega)
      rw [h0, h4] at hmul
      omega
  intro i
  have hi := hcoord i
  rw [hr2s] at hi
  have hmul : s * (((z i).val : Int) - (x i).val) = s * (2 * (((y i).val : Int) - (x i).val)) := by
    rw [hi, Int.mul_assoc, Int.mul_left_comm]
  have hcancel : ((z i).val : Int) - (x i).val = 2 * (((y i).val : Int) - (x i).val) :=
    Int.eq_of_mul_eq_mul_left (by omega) hmul
  omega

/-- Coordinatewise exact characterization of a midpoint triple in `{0, 1, 2}`. -/
theorem midpoint_coord_cases {a b c : Fin 3} (h : a.val + c.val = 2 * b.val) :
    (a.val = 0 ∧ b.val = 0 ∧ c.val = 0) ∨
    (a.val = 1 ∧ b.val = 1 ∧ c.val = 1) ∨
    (a.val = 2 ∧ b.val = 2 ∧ c.val = 2) ∨
    (a.val = 0 ∧ b.val = 1 ∧ c.val = 2) ∨
    (a.val = 2 ∧ b.val = 1 ∧ c.val = 0) := by
  have ha := a.isLt; have hb := b.isLt; have hc := c.isLt
  omega

/-
  PART 2: Coordinate Counting and Bitmask Operations (for `Point n`).
-/

def countDigitAux {n : Nat} (x : Point n) (d : Nat) : (m : Nat) → m ≤ n → Nat
  | 0, _ => 0
  | m + 1, hm =>
    countDigitAux x d m (Nat.le_of_succ_le hm) +
      if (x ⟨m, hm⟩).val == d then 1 else 0

def countDigit {n : Nat} (x : Point n) (d : Nat) : Nat :=
  countDigitAux x d n (Nat.le_refl n)

def tripleOf {n : Nat} (x : Point n) : Nat × Nat × Nat :=
  (countDigit x 0, countDigit x 1, countDigit x 2)

def binMaskAux {n : Nat} (x : Point n) : (m : Nat) → m ≤ n → Nat
  | 0, _ => 0
  | m + 1, hm =>
    binMaskAux x m (Nat.le_of_succ_le hm) +
      if (x ⟨m, hm⟩).val == 2 then (2 ^ m) else 0

def binMask {n : Nat} (x : Point n) : Nat :=
  binMaskAux x n (Nat.le_refl n)

def countLineTypeAux {n : Nat} (x y z : Point n) (dx dy dz : Nat) : (m : Nat) → m ≤ n → Nat
  | 0, _ => 0
  | m + 1, hm =>
    countLineTypeAux x y z dx dy dz m (Nat.le_of_succ_le hm) +
      if (x ⟨m, hm⟩).val == dx && (y ⟨m, hm⟩).val == dy && (z ⟨m, hm⟩).val == dz then 1 else 0

def countLineType {n : Nat} (x y z : Point n) (dx dy dz : Nat) : Nat :=
  countLineTypeAux x y z dx dy dz n (Nat.le_refl n)

/-- Key invariant relating `(a0, b0, c0, k0, k2)` to the weight triples of `x, y, z`. -/
theorem line_counts_invariant_aux {n : Nat} (x y z : Point n)
    (hmid : ∀ i : Fin n, (x i).val + (z i).val = 2 * (y i).val) :
    ∀ (m : Nat) (hm : m ≤ n),
      let a0 := countLineTypeAux x y z 0 0 0 m hm
      let b0 := countLineTypeAux x y z 1 1 1 m hm
      let c0 := countLineTypeAux x y z 2 2 2 m hm
      let k0 := countLineTypeAux x y z 0 1 2 m hm
      let k2 := countLineTypeAux x y z 2 1 0 m hm
      a0 + b0 + c0 + k0 + k2 = m ∧
      countDigitAux x 0 m hm = a0 + k0 ∧
      countDigitAux x 1 m hm = b0 ∧
      countDigitAux x 2 m hm = c0 + k2 ∧
      countDigitAux y 0 m hm = a0 ∧
      countDigitAux y 1 m hm = b0 + k0 + k2 ∧
      countDigitAux y 2 m hm = c0 ∧
      countDigitAux z 0 m hm = a0 + k2 ∧
      countDigitAux z 1 m hm = b0 ∧
      countDigitAux z 2 m hm = c0 + k0 := by
  intro m
  induction m with
  | zero =>
    intro hm
    simp [countLineTypeAux, countDigitAux]
  | succ m ih =>
    intro hm
    have ih' := ih (Nat.le_of_succ_le hm)
    have hcase := midpoint_coord_cases (hmid ⟨m, hm⟩)
    rcases hcase with ⟨hx, hy, hz⟩ | ⟨hx, hy, hz⟩ | ⟨hx, hy, hz⟩ | ⟨hx, hy, hz⟩ | ⟨hx, hy, hz⟩
    all_goals
      dsimp only at ih' ⊢
      simp [countLineTypeAux, countDigitAux, hx, hy, hz]
      omega

/-- If `x ≠ y` and `x + z = 2 * y`, then `k0 + k2 ≥ 1`. -/
theorem line_active_pos {n : Nat} (x y z : Point n)
    (hne : x ≠ y)
    (hmid : ∀ i : Fin n, (x i).val + (z i).val = 2 * (y i).val) :
    countLineType x y z 0 1 2 + countLineType x y z 2 1 0 ≥ 1 := by
  have hex : ∃ i0 : Fin n, x i0 ≠ y i0 := by
    by_cases h : ∀ i : Fin n, x i = y i
    · exfalso; apply hne; funext i; exact h i
    · exact Classical.not_forall.mp h
  rcases hex with ⟨⟨idx, hidx⟩, hneq⟩
  have haux : ∀ (m : Nat) (hm : m ≤ n), idx < m →
      countLineTypeAux x y z 0 1 2 m hm + countLineTypeAux x y z 2 1 0 m hm ≥ 1 := by
    intro m
    induction m with
    | zero => intro _ hlt; omega
    | succ m ih =>
      intro hm hlt
      by_cases heq : idx = m
      · subst heq
        have hcase := midpoint_coord_cases (hmid ⟨idx, hm⟩)
        have hne_val : (x ⟨idx, hm⟩).val ≠ (y ⟨idx, hm⟩).val := fun h => hneq (Fin.ext h)
        rcases hcase with ⟨hx, hy, hz⟩ | ⟨hx, hy, hz⟩ | ⟨hx, hy, hz⟩ | ⟨hx, hy, hz⟩ | ⟨hx, hy, hz⟩
        · omega
        · omega
        · omega
        · simp [countLineTypeAux, hx, hy, hz]; omega
        · simp [countLineTypeAux, hx, hy, hz]; omega
      · have hlt' : idx < m := by omega
        have hprev := ih (Nat.le_of_succ_le hm) hlt'
        simp only [countLineTypeAux]
        omega
  exact haux n (Nat.le_refl n) hidx

theorem binMaskAux_lt {n : Nat} (x : Point n) :
    ∀ (m : Nat) (hm : m ≤ n), binMaskAux x m hm < 2 ^ m := by
  intro m
  induction m with
  | zero => intro _; simp [binMaskAux]
  | succ m ih =>
    intro hm
    have hprev := ih (Nat.le_of_succ_le hm)
    simp only [binMaskAux]
    have hpow : 2 ^ (m + 1) = 2 ^ m + 2 ^ m := by rw [Nat.pow_succ]; omega
    by_cases h : (x ⟨m, hm⟩).val = 2
    · simp [h]; omega
    · simp [h]; omega

theorem testBit_add_two_pow {a m k : Nat} (ha : a < 2 ^ m) :
    (a + 2 ^ m).testBit k = if k = m then true else a.testBit k := by
  simp only [Nat.testBit_eq_decide_div_mod_eq]
  by_cases hkm : k = m
  · subst hkm
    simp only [ite_true]
    have hdiv : (a + 2 ^ k) / 2 ^ k = 1 := by
      have hpos : 0 < 2 ^ k := Nat.two_pow_pos k
      rw [Nat.add_div_right _ hpos, Nat.div_eq_of_lt ha]
    rw [hdiv]
    rfl
  · simp only [hkm, ite_false]
    by_cases hklt : k < m
    · have hpow : 2 ^ m = 2 ^ k * 2 ^ (m - k) := by
        rw [← Nat.pow_add, Nat.add_sub_of_le (Nat.le_of_lt hklt)]
      have hpos : 0 < 2 ^ k := Nat.two_pow_pos k
      have heven : 2 ^ (m - k) = 2 * 2 ^ (m - k - 1) := by
        have hsub : m - k = (m - k - 1) + 1 := by omega
        conv => lhs; rw [hsub, Nat.pow_succ, Nat.mul_comm]
      have hdiv : (a + 2 ^ m) / 2 ^ k = a / 2 ^ k + 2 * 2 ^ (m - k - 1) := by
        rw [hpow, Nat.mul_comm (2 ^ k), Nat.add_mul_div_right _ _ hpos, heven]
      rw [hdiv]
      have hmod : (a / 2 ^ k + 2 * 2 ^ (m - k - 1)) % 2 = (a / 2 ^ k) % 2 := by omega
      rw [hmod]
    · have hgt : m < k := by omega
      have h2m_le : 2 ^ (m + 1) ≤ 2 ^ k := Nat.pow_le_pow_right (by omega) hgt
      have hsum_lt : a + 2 ^ m < 2 ^ k := by
        have h2m1 : 2 ^ (m + 1) = 2 ^ m + 2 ^ m := by rw [Nat.pow_succ]; omega
        omega
      have ha_lt : a < 2 ^ k := by omega
      rw [Nat.div_eq_of_lt hsum_lt, Nat.div_eq_of_lt ha_lt]

/-- Bit `k` of `binMaskAux x m hm` is `(x k == 2)` when `k < m`, else `false`. -/
theorem binMaskAux_testBit {n : Nat} (x : Point n) :
    ∀ (m : Nat) (hm : m ≤ n) (k : Nat),
      (binMaskAux x m hm).testBit k =
        if hk : k < m then ((x ⟨k, Nat.lt_of_lt_of_le hk hm⟩).val == 2) else false := by
  intro m
  induction m with
  | zero =>
    intro hm k
    simp [binMaskAux]
  | succ m ih =>
    intro hm k
    have hlt_pow := binMaskAux_lt x m (Nat.le_of_succ_le hm)
    simp only [binMaskAux]
    by_cases hval : (x ⟨m, hm⟩).val = 2
    · simp only [hval, beq_self_eq_true, ite_true]
      rw [testBit_add_two_pow hlt_pow]
      by_cases hkm : k = m
      · subst hkm
        simp [hval]
      · simp only [hkm, ite_false]
        rw [ih (Nat.le_of_succ_le hm) k]
        by_cases hklt : k < m
        · have hklt' : k < m + 1 := Nat.lt_succ_of_lt hklt
          simp [hklt, hklt']
        · have hnot : ¬(k < m + 1) := by omega
          simp [hklt, hnot]
    · have hbf : ((x ⟨m, hm⟩).val == 2) = false := beq_false_of_ne hval
      simp only [hbf, Bool.false_eq_true, ite_false, Nat.add_zero]
      rw [ih (Nat.le_of_succ_le hm) k]
      by_cases hkm : k = m
      · subst hkm
        simp [hbf]
      · by_cases hklt : k < m
        · have hklt' : k < m + 1 := Nat.lt_succ_of_lt hklt
          simp [hklt, hklt']
        · have hnot : ¬(k < m + 1) := by omega
          simp [hklt, hnot]

/-- Count of matching `0`s, differing bits, and matching `2`s directly from two bitmasks `m1, m2`. -/
def maskPairCounts : Nat → Nat → Nat → Nat × Nat × Nat
  | 0, _, _ => (0, 0, 0)
  | m + 1, m1, m2 =>
    let (a, b, c) := maskPairCounts m m1 m2
    match m1.testBit m, m2.testBit m with
    | false, false => (a + 1, b, c)
    | true,  true  => (a, b, c + 1)
    | _,     _     => (a, b + 1, c)

/-- Helper: if `countDigit p 1 = 0`, no coordinate of `p` equals `1`. -/
theorem countDigit_one_zero_imp_ne_one {n : Nat} {p : Point n} (hp : countDigit p 1 = 0) :
    ∀ i : Fin n, (p i).val ≠ 1 := by
  intro ⟨idx, hidx⟩
  have haux : ∀ (m : Nat) (hm : m ≤ n), countDigitAux p 1 m hm = 0 →
      ∀ j : Nat, (hj : j < m) → (p ⟨j, Nat.lt_of_lt_of_le hj hm⟩).val ≠ 1 := by
    intro m
    induction m with
    | zero => intro _ _ _ hj; omega
    | succ m ih =>
      intro hm hzero j hj
      simp only [countDigitAux] at hzero
      have h1 : countDigitAux p 1 m (Nat.le_of_succ_le hm) = 0 := by omega
      have h2 : (if (p ⟨m, hm⟩).val == 1 then 1 else 0) = 0 := by omega
      by_cases hjm : j = m
      · subst hjm
        intro hpeq
        rw [hpeq] at h2
        simp at h2
      · exact ih (Nat.le_of_succ_le hm) h1 j (by omega)
  exact haux n (Nat.le_refl n) hp idx hidx

/--
  If `x, z` are binary points (`countDigit x 1 = 0`, `countDigit z 1 = 0`) and `x + z = 2*y`,
  then `tripleOf y = maskPairCounts n (binMask x) (binMask z)`.
-/
theorem binary_endpoints_midpoint_triple {n : Nat} (x y z : Point n)
    (hx1 : countDigit x 1 = 0)
    (hz1 : countDigit z 1 = 0)
    (hmid : ∀ i : Fin n, (x i).val + (z i).val = 2 * (y i).val) :
    tripleOf y = maskPairCounts n (binMask x) (binMask z) := by
  have hxno1 := countDigit_one_zero_imp_ne_one hx1
  have hzno1 := countDigit_one_zero_imp_ne_one hz1
  have haux : ∀ (m : Nat) (hm : m ≤ n),
      (countDigitAux y 0 m hm, countDigitAux y 1 m hm, countDigitAux y 2 m hm) =
        maskPairCounts m (binMask x) (binMask z) := by
    intro m
    induction m with
    | zero => intro _; simp [countDigitAux, maskPairCounts]
    | succ m ih =>
      intro hm
      have ih' := ih (Nat.le_of_succ_le hm)
      have hmlt : m < n := hm
      have htbx : (binMask x).testBit m = ((x ⟨m, hm⟩).val == 2) := by
        unfold binMask
        rw [binMaskAux_testBit x n (Nat.le_refl n) m]
        simp [hmlt]
      have htbz : (binMask z).testBit m = ((z ⟨m, hm⟩).val == 2) := by
        unfold binMask
        rw [binMaskAux_testBit z n (Nat.le_refl n) m]
        simp [hmlt]
      have hcase := midpoint_coord_cases (hmid ⟨m, hm⟩)
      have hxm1 := hxno1 ⟨m, hm⟩
      rcases hcase with ⟨hx, hy, hz⟩ | ⟨hx, hy, hz⟩ | ⟨hx, hy, hz⟩ | ⟨hx, hy, hz⟩ | ⟨hx, hy, hz⟩
      · simp only [maskPairCounts, htbx, htbz, countDigitAux, hx, hy, hz, ← ih']; rfl
      · omega
      · simp only [maskPairCounts, htbx, htbz, countDigitAux, hx, hy, hz, ← ih']; rfl
      · simp only [maskPairCounts, htbx, htbz, countDigitAux, hx, hy, hz, ← ih']; rfl
      · simp only [maskPairCounts, htbx, htbz, countDigitAux, hx, hy, hz, ← ih']; rfl
  exact haux n (Nat.le_refl n)

/-- If two binary points have the same `binMask`, they are equal! -/
theorem binMask_inj_on_binary {n : Nat} {x z : Point n}
    (hx1 : countDigit x 1 = 0) (hz1 : countDigit z 1 = 0)
    (hmask : binMask x = binMask z) : x = z := by
  have hxno1 := countDigit_one_zero_imp_ne_one hx1
  have hzno1 := countDigit_one_zero_imp_ne_one hz1
  funext ⟨i, hi⟩
  have htb : (binMask x).testBit i = (binMask z).testBit i := by rw [hmask]
  unfold binMask at htb
  rw [binMaskAux_testBit x n (Nat.le_refl n) i, binMaskAux_testBit z n (Nat.le_refl n) i] at htb
  simp only [hi, dite_true] at htb
  have hxlt := (x ⟨i, hi⟩).isLt
  have hzlt := (z ⟨i, hi⟩).isLt
  have hxne := hxno1 ⟨i, hi⟩
  have hzne := hzno1 ⟨i, hi⟩
  apply Fin.ext
  by_cases h2 : (x ⟨i, hi⟩).val = 2
  · rw [h2] at htb
    have h2z : ((z ⟨i, hi⟩).val == 2) = true := htb.symm
    have : (z ⟨i, hi⟩).val = 2 := by simpa using h2z
    omega
  · have h0 : (x ⟨i, hi⟩).val = 0 := by omega
    rw [h0] at htb
    have h0z : ((z ⟨i, hi⟩).val == 2) = false := htb.symm
    have : (z ⟨i, hi⟩).val ≠ 2 := by
      intro hzeq; rw [hzeq] at h0z; simp at h0z
    omega

/-
  PART 3: Cell + Binary Witness Definition & Computable Kernel Checkers.
-/

def inCellBinSet {n : Nat} (cells : List (Nat × Nat × Nat)) (bins : List Nat) (x : Point n) : Bool :=
  let (a, b, c) := tripleOf x
  if b ≥ 1 then
    cells.contains (a, b, c)
  else
    bins.contains (binMask x)

/-- Check all `(a0, b0, c0, k0, k2)` with `b0 ≥ 1`, `k0 + k2 ≥ 1`, `a0+b0+c0+k0+k2 = n`. -/
def checkAllCellLines (n : Nat) (cells : List (Nat × Nat × Nat)) : Bool :=
  (List.range (n + 1)).all fun a0 =>
    (List.range (n + 1)).all fun b0 =>
      if b0 == 0 then true else
      (List.range (n + 1)).all fun c0 =>
        if a0 + b0 + c0 ≥ n then true else
        let k := n - (a0 + b0 + c0)
        if !cells.contains (a0, b0 + k, c0) then true else
        (List.range (k + 1)).all fun k0 =>
          let k2 := k - k0
          !(cells.contains (a0 + k0, b0, c0 + k2) && cells.contains (a0 + k2, b0, c0 + k0))

/-- Fast O(m) shift-and-mod version of `maskPairCounts` for instant kernel reduction. -/
def maskPairCountsFast : Nat → Nat → Nat → Nat × Nat × Nat
  | 0, _, _ => (0, 0, 0)
  | m + 1, m1, m2 =>
    let (a, b, c) := maskPairCountsFast m (m1 / 2) (m2 / 2)
    match m1 % 2 == 1, m2 % 2 == 1 with
    | false, false => (a + 1, b, c)
    | true,  true  => (a, b, c + 1)
    | _,     _     => (a, b + 1, c)

theorem testBit_zero_eq_mod (x : Nat) : x.testBit 0 = (x % 2 == 1) := by
  rw [Nat.testBit_eq_decide_div_mod_eq]
  simp only [Nat.pow_zero, Nat.div_one]
  apply Bool.eq_iff_iff.mpr
  simp

theorem testBit_succ_eq_div (x k : Nat) : x.testBit (k + 1) = (x / 2).testBit k := by
  simp only [Nat.testBit_eq_decide_div_mod_eq, Nat.div_div_eq_div_mul]
  have hpow : 2 ^ (k + 1) = 2 * 2 ^ k := by rw [Nat.pow_succ, Nat.mul_comm]
  rw [hpow]

theorem maskPairCounts_eq_fast : ∀ (m m1 m2 : Nat),
    maskPairCounts m m1 m2 = maskPairCountsFast m m1 m2 := by
  intro m
  induction m with
  | zero => intro _ _; rfl
  | succ m ih =>
    -- Prove step: adding bit `m` on top of `maskPairCountsFast m m1 m2`
    -- equals adding bit `0` on top of `maskPairCountsFast m (m1/2) (m2/2)` with bit `m-1`...
    -- Direct induction on `m` for the helper lemma `step_comm`:
    intro m1 m2
    have hstep : ∀ (k a b : Nat),
        (let (x, y, z) := maskPairCountsFast k a b
         match a.testBit k, b.testBit k with
         | false, false => (x + 1, y, z)
         | true,  true  => (x, y, z + 1)
         | _,     _     => (x, y + 1, z)) = maskPairCountsFast (k + 1) a b := by
      intro k
      induction k with
      | zero =>
        intro a b
        rw [testBit_zero_eq_mod a, testBit_zero_eq_mod b]
        rfl
      | succ k ihk =>
        intro a b
        rw [testBit_succ_eq_div a k, testBit_succ_eq_div b k]
        unfold maskPairCountsFast
        rw [← ihk (a / 2) (b / 2)]
        cases maskPairCountsFast k (a / 2) (b / 2) with
        | mk x yz =>
          cases yz with
          | mk y z =>
            cases (a / 2).testBit k <;> cases (b / 2).testBit k <;>
            cases (a % 2 == 1) <;> cases (b % 2 == 1) <;> rfl
    unfold maskPairCounts
    rw [ih m1 m2]
    exact hstep m m1 m2

theorem maskPairCountsFast_comm (m m1 m2 : Nat) :
    maskPairCountsFast m m1 m2 = maskPairCountsFast m m2 m1 := by
  induction m generalizing m1 m2 with
  | zero => rfl
  | succ m ih =>
    unfold maskPairCountsFast
    rw [ih (m1 / 2) (m2 / 2)]
    cases maskPairCountsFast m (m2 / 2) (m1 / 2) with
    | mk a bc =>
      cases bc with
      | mk b c =>
        cases (m1 % 2 == 1) <;> cases (m2 % 2 == 1) <;> rfl

/-- 4-bit popcount lookup table for O(1) kernel evaluation on 16-bit masks. -/
def pop4 : Nat → Nat
  | 0 => 0 | 1 => 1 | 2 => 1 | 3 => 2
  | 4 => 1 | 5 => 2 | 6 => 2 | 7 => 3
  | 8 => 1 | 9 => 2 | 10 => 2 | 11 => 3
  | 12 => 2 | 13 => 3 | 14 => 3 | _ => 4

def popcount16 (x : Nat) : Nat :=
  pop4 (x % 16) + pop4 ((x / 16) % 16) + pop4 ((x / 256) % 16) + pop4 ((x / 4096) % 16)

def popcount : Nat → Nat → Nat
  | 0, _ => 0
  | m + 1, x => popcount m (x / 2) + if x % 2 == 1 then 1 else 0

theorem popcount_zero (m : Nat) : popcount m 0 = 0 := by
  induction m with
  | zero => rfl
  | succ m ih => simp [popcount, ih]

theorem popcount_eq_of_lt : ∀ (n m x : Nat), n ≤ m → x < 2 ^ n → popcount n x = popcount m x := by
  intro n
  induction n with
  | zero =>
    intro m x _ hx
    have hx0 : x = 0 := by omega
    subst hx0
    rw [popcount, popcount_zero]
  | succ n ih =>
    intro m x hnm hx
    cases m with
    | zero => omega
    | succ m' =>
      unfold popcount
      have hx' : x / 2 < 2 ^ n := by
        have hpow : 2 ^ (n + 1) = 2 ^ n * 2 := Nat.pow_succ 2 n
        omega
      rw [ih m' (x / 2) (by omega) hx']

theorem popcount_4_step (k x : Nat) : popcount (k + 4) x = popcount k (x / 16) + pop4 (x % 16) := by
  have h4 : popcount (k + 4) x =
      popcount k (x / 2 / 2 / 2 / 2) +
      (if (x / 2 / 2 / 2) % 2 == 1 then 1 else 0) +
      (if (x / 2 / 2) % 2 == 1 then 1 else 0) +
      (if (x / 2) % 2 == 1 then 1 else 0) +
      (if x % 2 == 1 then 1 else 0) := rfl
  rw [h4]
  have hdiv : x / 2 / 2 / 2 / 2 = x / 16 := by omega
  rw [hdiv]
  have hr : x % 16 < 16 := Nat.mod_lt x (by decide)
  have hb0 : x % 2 = (x % 16) % 2 := by omega
  have hb1 : (x / 2) % 2 = ((x % 16) / 2) % 2 := by omega
  have hb2 : (x / 2 / 2) % 2 = ((x % 16) / 4) % 2 := by omega
  have hb3 : (x / 2 / 2 / 2) % 2 = ((x % 16) / 8) % 2 := by omega
  rw [hb0, hb1, hb2, hb3]
  have htab : ∀ r < 16,
      (if r / 8 % 2 == 1 then 1 else 0) + (if r / 4 % 2 == 1 then 1 else 0) +
      (if r / 2 % 2 == 1 then 1 else 0) + (if r % 2 == 1 then 1 else 0) = pop4 r := by
    intro r hr'
    match r with
    | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 | 8 | 9 | 10 | 11 | 12 | 13 | 14 | 15 => rfl
    | r + 16 => omega
  have ht := htab (x % 16) hr
  omega

theorem popcount_eq_popcount16 {n x : Nat} (hn : n ≤ 16) (hx : x < 2 ^ n) :
    popcount n x = popcount16 x := by
  rw [popcount_eq_of_lt n 16 x hn hx]
  have h16 : (16 : Nat) = 0 + 4 + 4 + 4 + 4 := rfl
  rw [h16, popcount_4_step, popcount_4_step, popcount_4_step, popcount_4_step]
  have hd1 : x / 16 / 16 = x / 256 := by omega
  have hd2 : x / 256 / 16 = x / 4096 := by omega
  rw [hd1, hd2]
  unfold popcount popcount16
  omega

theorem and_mod_two (a b : Nat) : ((a &&& b) % 2 == 1) = ((a % 2 == 1) && (b % 2 == 1)) := by
  rw [← testBit_zero_eq_mod, ← testBit_zero_eq_mod, ← testBit_zero_eq_mod, Nat.testBit_and]

theorem and_div_two (a b : Nat) : (a &&& b) / 2 = (a / 2) &&& (b / 2) := by
  apply Nat.eq_of_testBit_eq
  intro k
  rw [← testBit_succ_eq_div, Nat.testBit_and, Nat.testBit_and,
      testBit_succ_eq_div, testBit_succ_eq_div]

theorem maskPairCountsFast_eq_popcount (n m1 m2 : Nat) :
    let w1 := popcount n m1
    let w2 := popcount n m2
    let c := popcount n (m1 &&& m2)
    maskPairCountsFast n m1 m2 = (n - (w1 + w2 - c), w1 + w2 - 2 * c, c) ∧
    c ≤ w1 ∧ c ≤ w2 ∧ w1 + w2 - c ≤ n := by
  induction n generalizing m1 m2 with
  | zero => simp [maskPairCountsFast, popcount]
  | succ n ih =>
    have ih' := ih (m1 / 2) (m2 / 2)
    dsimp only at ih' ⊢
    rcases ih' with ⟨heq, hc1, hc2, hsum⟩
    unfold maskPairCountsFast popcount
    rw [heq, and_div_two, and_mod_two]
    cases (m1 % 2 == 1) <;> cases (m2 % 2 == 1)
    all_goals
      simp only [Bool.false_eq_true, ite_true, ite_false, Nat.add_zero, Bool.and_false, Bool.and_true]
      refine ⟨Prod.ext (by dsimp only; omega) (Prod.ext (by dsimp only; try omega) (by dsimp only)),
              by omega, by omega, by omega⟩

/-- Single bit extraction (0 or 1). -/
def bit (x i : Nat) : Nat := if (x / 2 ^ i) % 2 == 1 then 1 else 0

theorem bit_le_one (x i : Nat) : bit x i ≤ 1 := by
  unfold bit; split <;> omega

def sumRange (f : Nat → Nat) : Nat → Nat
  | 0 => 0
  | k + 1 => sumRange f k + f k

theorem sumRange_add (f g : Nat → Nat) (k : Nat) :
    sumRange (fun i => f i + g i) k = sumRange f k + sumRange g k := by
  induction k with
  | zero => rfl
  | succ k ih => unfold sumRange; rw [ih]; omega

theorem sumRange_mul_right (f : Nat → Nat) (c k : Nat) :
    sumRange f k * c = sumRange (fun i => f i * c) k := by
  induction k with
  | zero => simp [sumRange]
  | succ k ih => unfold sumRange; rw [Nat.add_mul, ih]

theorem sumRange_mul_left (c : Nat) (f : Nat → Nat) (k : Nat) :
    c * sumRange f k = sumRange (fun i => c * f i) k := by
  induction k with
  | zero => simp [sumRange]
  | succ k ih => unfold sumRange; rw [Nat.mul_add, ih]

theorem sumRange_le (f g : Nat → Nat) (k : Nat) (h : ∀ i < k, f i ≤ g i) :
    sumRange f k ≤ sumRange g k := by
  induction k with
  | zero => exact Nat.le_refl 0
  | succ k ih =>
    unfold sumRange
    have h1 := ih (fun i hi => h i (Nat.lt_succ_of_lt hi))
    have h2 := h k (Nat.lt_succ_self k)
    omega

theorem sumRange_congr {f g : Nat → Nat} {k : Nat} (h : ∀ i < k, f i = g i) :
    sumRange f k = sumRange g k := by
  induction k with
  | zero => rfl
  | succ k ih =>
    unfold sumRange
    rw [ih (fun i hi => h i (Nat.lt_succ_of_lt hi)), h k (Nat.lt_succ_self k)]

/-- Base-32 polynomial encoding of a 16-bit binary vector (forward and reversed). -/
def packFwd16 (x : Nat) : Nat := sumRange (fun i => bit x i * 32 ^ i) 16
def packRev16 (y : Nat) : Nat := sumRange (fun j => bit y j * 32 ^ (15 - j)) 16

def lowSum (x y : Nat) : Nat :=
  sumRange (fun i => sumRange (fun j => if i < j then bit x i * bit y j * 32 ^ (15 + i - j) else 0) 16) 16

def lowSumMax : Nat :=
  sumRange (fun i => sumRange (fun j => if i < j then 32 ^ (15 + i - j) else 0) 16) 16

def midSum (x y : Nat) : Nat :=
  sumRange (fun i => bit x i * bit y i) 16

def highSum (x y : Nat) : Nat :=
  sumRange (fun i => sumRange (fun j => if j < i then bit x i * bit y j * 32 ^ (i - j - 1) else 0) 16) 16

theorem lowSum_lt (x y : Nat) : lowSum x y < 32 ^ 15 := by
  have hle : lowSum x y ≤ lowSumMax := by
    apply sumRange_le; intro i _
    apply sumRange_le; intro j _
    split
    · have hxy : bit x i * bit y j ≤ 1 := by
        have := Nat.mul_le_mul (bit_le_one x i) (bit_le_one y j)
        omega
      calc bit x i * bit y j * 32 ^ (15 + i - j) ≤ 1 * 32 ^ (15 + i - j) :=
            Nat.mul_le_mul_right _ hxy
        _ = 32 ^ (15 + i - j) := Nat.one_mul _
    · exact Nat.le_refl 0
  have hmax : lowSumMax < 32 ^ 15 := by decide
  omega

theorem midSum_le (x y : Nat) : midSum x y ≤ 16 := by
  have hle : midSum x y ≤ sumRange (fun _ => 1) 16 := by
    apply sumRange_le; intro i _
    have := Nat.mul_le_mul (bit_le_one x i) (bit_le_one y i)
    omega
  have h16 : sumRange (fun _ => 1) 16 = 16 := rfl
  omega

theorem pack_mul_decomp (x y : Nat) :
    packFwd16 x * packRev16 y = lowSum x y + midSum x y * 32 ^ 15 + highSum x y * 32 ^ 16 := by
  unfold packFwd16 packRev16 lowSum midSum highSum
  rw [sumRange_mul_right]
  have hinner : ∀ i < 16,
      bit x i * 32 ^ i * sumRange (fun j => bit y j * 32 ^ (15 - j)) 16 =
      sumRange (fun j => if i < j then bit x i * bit y j * 32 ^ (15 + i - j) else 0) 16 +
      (bit x i * bit y i) * 32 ^ 15 +
      sumRange (fun j => if j < i then bit x i * bit y j * 32 ^ (i - j - 1) else 0) 16 * 32 ^ 16 := by
    intro i hi
    rw [sumRange_mul_left, sumRange_mul_right]
    have hdiag : (bit x i * bit y i) * 32 ^ 15 =
        sumRange (fun j => if i = j then bit x i * bit y j * 32 ^ 15 else 0) 16 := by
      have haux : ∀ k ≤ 16,
          sumRange (fun j => if i = j then bit x i * bit y j * 32 ^ 15 else 0) k =
          if i < k then bit x i * bit y i * 32 ^ 15 else 0 := by
        intro k
        induction k with
        | zero => intro _; simp [sumRange]
        | succ k ih =>
          intro hk
          unfold sumRange
          rw [ih (Nat.le_of_succ_le hk)]
          by_cases heq : i = k
          · subst heq; simp
          · by_cases hlt : i < k
            · have hlt' : i < k + 1 := Nat.lt_succ_of_lt hlt
              simp [heq, hlt, hlt']
            · have hnot : ¬(i < k + 1) := by omega
              simp [heq, hlt, hnot]
      rw [haux 16 (Nat.le_refl 16)]
      simp only [hi, ite_true]
    rw [hdiag, ← sumRange_add, ← sumRange_add]
    apply sumRange_congr
    intro j hj
    have hre : bit x i * 32 ^ i * (bit y j * 32 ^ (15 - j)) =
        bit x i * bit y j * (32 ^ i * 32 ^ (15 - j)) := by
      simp only [Nat.mul_assoc, Nat.mul_left_comm]
    rw [hre, ← Nat.pow_add]
    by_cases hlt : i < j
    · have hne : ¬(i = j) := by omega
      have hgt : ¬(j < i) := by omega
      have hexp : i + (15 - j) = 15 + i - j := by omega
      simp [hlt, hne, hgt, hexp]
    · by_cases heq : i = j
      · subst heq
        have hexp : i + (15 - i) = 15 := by omega
        simp [hexp]
      · have hgt : j < i := by omega
        have hexp : i + (15 - j) = (i - j - 1) + 16 := by omega
        simp only [hlt, heq, hgt, ite_false, ite_true, Nat.zero_add, hexp, Nat.pow_add]
        simp only [Nat.mul_assoc]
  rw [sumRange_congr hinner]
  rw [sumRange_add, sumRange_add, ← sumRange_mul_right, ← sumRange_mul_right]

/-- 1-GMP-multiplication inner-product theorem: `((packFwd16 x * packRev16 y) / 32^15) % 32 = popcount 16 (x &&& y)`. -/
theorem pack_mul_eq_popcount16 (x y : Nat) :
    Nat.mod (Nat.div (Nat.mul (packFwd16 x) (packRev16 y)) 37778931862957161709568) 32 =
      popcount 16 (x &&& y) := by
  have hpow15 : (37778931862957161709568 : Nat) = 32 ^ 15 := rfl
  rw [hpow15]
  have hinner : ((packFwd16 x * packRev16 y) / 32 ^ 15) % 32 = midSum x y := by
    rw [pack_mul_decomp]
    have hpow : 32 ^ 16 = 32 * 32 ^ 15 := by rw [Nat.pow_succ, Nat.mul_comm]
    have hpos : 0 < 32 ^ 15 := by decide
    rw [hpow, ← Nat.mul_assoc, Nat.add_assoc, ← Nat.add_mul,
        Nat.add_mul_div_right _ _ hpos, Nat.div_eq_of_lt (lowSum_lt x y), Nat.zero_add]
    have hmid_lt : midSum x y < 32 := by have := midSum_le x y; omega
    have hmod : (midSum x y + highSum x y * 32) % 32 = midSum x y % 32 := by omega
    rw [hmod, Nat.mod_eq_of_lt hmid_lt]
  change ((packFwd16 x * packRev16 y) / 32 ^ 15) % 32 = popcount 16 (x &&& y)
  rw [hinner]
  -- Show midSum x y = popcount 16 (x &&& y)
  have hsum_eq : ∀ (k a b : Nat), sumRange (fun i => bit a i * bit b i) k = popcount k (a &&& b) := by
    intro k
    induction k with
    | zero => intro _ _; rfl
    | succ k ih =>
      intro a b
      have hstep : ∀ (f : Nat → Nat) (m : Nat), sumRange f (m + 1) = f 0 + sumRange (fun i => f (i + 1)) m := by
        intro f m
        induction m with
        | zero => simp [sumRange]
        | succ m ihm =>
          unfold sumRange
          rw [ihm]
          omega
      rw [hstep]
      have hbit_succ : ∀ (z i : Nat), bit z (i + 1) = bit (z / 2) i := by
        intro z i
        unfold bit
        rw [Nat.div_div_eq_div_mul]
        have hp : 2 ^ (i + 1) = 2 * 2 ^ i := by rw [Nat.pow_succ, Nat.mul_comm]
        rw [hp]
      have hcongr : sumRange (fun i => bit a (i + 1) * bit b (i + 1)) k =
          sumRange (fun i => bit (a / 2) i * bit (b / 2) i) k := by
        apply sumRange_congr; intro i _; rw [hbit_succ, hbit_succ]
      rw [hcongr, ih (a / 2) (b / 2)]
      change bit a 0 * bit b 0 + popcount k (a / 2 &&& b / 2) =
             popcount k ((a &&& b) / 2) + if (a &&& b) % 2 == 1 then 1 else 0
      unfold bit
      rw [and_div_two, and_mod_two, Nat.pow_zero, Nat.div_one, Nat.div_one]
      cases (a % 2 == 1) <;> cases (b % 2 == 1) <;> simp <;> omega
  exact hsum_eq 16 x y

theorem pack_mul_eq_popcount {n x y : Nat} (hn : n ≤ 16) (hx : x < 2 ^ n) :
    Nat.mod (Nat.div (Nat.mul (packFwd16 x) (packRev16 y)) 37778931862957161709568) 32 =
      popcount n (x &&& y) := by
  rw [pack_mul_eq_popcount16, popcount_eq_of_lt n 16 _ hn (Nat.lt_of_le_of_lt Nat.and_le_left hx)]

/-- Verify every `(a, b, c) ∈ cells` has bit `b * (n + 1) + c` set in `cbits` (ZERO `Nat.lor` / `Nat.shiftLeft`!). -/
def cellBitsValid (n cbits : Nat) (cells : List (Nat × Nat × Nat)) : Bool :=
  cells.all (fun (_, b, c) =>
    Nat.beq (Nat.mod (Nat.div cbits (Nat.pow 2 (Nat.add (Nat.mul b (n + 1)) c))) 2) 1)

theorem cellBitsValid_sound {n cbits a b c : Nat} {cells : List (Nat × Nat × Nat)}
    (h : cellBitsValid n cbits cells = true) (hmem : (a, b, c) ∈ cells) :
    Nat.mod (Nat.div cbits (Nat.pow 2 (Nat.add (Nat.mul b (n + 1)) c))) 2 = 1 := by
  unfold cellBitsValid at h
  rw [List.all_eq_true] at h
  exact Nat.beq_eq.mp (h (a, b, c) hmem)

/-- Compute maximum `b` across `cells` to short-circuit high-distance binary pairs in O(1). -/
def maxCellB : List (Nat × Nat × Nat) → Nat
  | [] => 0
  | (_, b, _) :: rest => max b (maxCellB rest)

theorem le_maxCellB {cells : List (Nat × Nat × Nat)} {a b c : Nat}
    (h : (a, b, c) ∈ cells) : b ≤ maxCellB cells := by
  induction cells with
  | nil => cases h
  | cons hd tl ih =>
    rcases hd with ⟨ha, hb, hc⟩
    cases List.mem_cons.mp h with
    | inl heq =>
      cases heq
      exact Nat.le_max_left b (maxCellB tl)
    | inr htl =>
      exact Nat.le_trans (ih htl) (Nat.le_max_right hb (maxCellB tl))

/-- Pre-packed binary mask with base-32 forward/reverse encodings for 1-GMP-mul inner product. -/
structure MaskPack where
  m : Nat
  w : Nat
  pf : Nat
  pr : Nat
  deriving BEq

def mkMaskPack (m : Nat) : MaskPack :=
  ⟨m, popcount16 m, packFwd16 m, packRev16 m⟩

def checkPairPack (stride maxB cbits : Nat) (u v : MaskPack) : Bool :=
  match Nat.beq u.m v.m with
  | true => true
  | false =>
    let c := Nat.mod (Nat.div (Nat.mul u.pf v.pr) 37778931862957161709568) 32
    let b := Nat.sub (Nat.add u.w v.w) (Nat.mul 2 c)
    match Nat.ble b maxB with
    | false => true
    | true =>
      Nat.beq (Nat.mod (Nat.div cbits (Nat.pow 2 (Nat.add (Nat.mul b stride) c))) 2) 0

def checkOnePack (stride maxB cbits : Nat) (u : MaskPack) : List MaskPack → Bool
  | [] => true
  | v :: rest =>
    match checkPairPack stride maxB cbits u v with
    | false => false
    | true => checkOnePack stride maxB cbits u rest

def checkAllPack (stride maxB cbits : Nat) : List MaskPack → Bool
  | [] => true
  | u :: rest =>
    match checkOnePack stride maxB cbits u rest with
    | false => false
    | true => checkAllPack stride maxB cbits rest

/-- Soundness of `checkAllCellLines`: extracts the universal statement. -/
theorem checkAllCellLines_sound {n : Nat} {cells : List (Nat × Nat × Nat)}
    (h : checkAllCellLines n cells = true)
    {a0 b0 c0 k0 k2 : Nat}
    (hb0 : b0 ≥ 1) (hk : k0 + k2 ≥ 1) (hsum : a0 + b0 + c0 + k0 + k2 = n)
    (hx : cells.contains (a0 + k0, b0, c0 + k2) = true)
    (hy : cells.contains (a0, b0 + k0 + k2, c0) = true)
    (hz : cells.contains (a0 + k2, b0, c0 + k0) = true) : False := by
  unfold checkAllCellLines at h
  rw [List.all_eq_true] at h
  have ha := h a0 (List.mem_range.mpr (by omega))
  rw [List.all_eq_true] at ha
  have hb := ha b0 (List.mem_range.mpr (by omega))
  have hbne : (b0 == 0) = false := by
    cases b0 with
    | zero => omega
    | succ _ => rfl
  rw [hbne] at hb
  simp only [Bool.false_eq_true, ite_false] at hb
  rw [List.all_eq_true] at hb
  have hc := hb c0 (List.mem_range.mpr (by omega))
  have hlt : ¬(a0 + b0 + c0 ≥ n) := by omega
  simp only [hlt, ite_false] at hc
  have hk_eq : n - (a0 + b0 + c0) = k0 + k2 := by omega
  rw [hk_eq] at hc
  have hy' : cells.contains (a0, b0 + (k0 + k2), c0) = true := by
    rwa [← Nat.add_assoc]
  rw [hy'] at hc
  simp only [Bool.not_true, Bool.false_eq_true, ite_false] at hc
  rw [List.all_eq_true] at hc
  have hk0 := hc k0 (List.mem_range.mpr (by omega))
  have hk2_eq : k0 + k2 - k0 = k2 := by omega
  rw [hk2_eq, hx, hz] at hk0
  contradiction

theorem checkOnePack_sound {stride maxB cbits : Nat} {u v : MaskPack} {l : List MaskPack}
    (h : checkOnePack stride maxB cbits u l = true) (hv : v ∈ l) :
    checkPairPack stride maxB cbits u v = true := by
  induction l with
  | nil => cases hv
  | cons hd tl ih =>
    unfold checkOnePack at h
    cases hpair : checkPairPack stride maxB cbits u hd
    · rw [hpair] at h; contradiction
    · rw [hpair] at h
      cases List.mem_cons.mp hv with
      | inl heq => subst heq; exact hpair
      | inr htl => exact ih h htl

theorem checkAllPack_sound {stride maxB cbits : Nat} {u v : MaskPack} {l : List MaskPack}
    (h : checkAllPack stride maxB cbits l = true) (hu : u ∈ l) (hv : v ∈ l) (hne : u ≠ v) :
    checkPairPack stride maxB cbits u v = true ∨ checkPairPack stride maxB cbits v u = true := by
  induction l with
  | nil => cases hu
  | cons hd tl ih =>
    unfold checkAllPack at h
    cases hone : checkOnePack stride maxB cbits hd tl
    · rw [hone] at h; contradiction
    · rw [hone] at h
      cases List.mem_cons.mp hu with
      | inl heq1 =>
        subst heq1
        cases List.mem_cons.mp hv with
        | inl heq2 => exact absurd heq2.symm hne
        | inr hv' => left; exact checkOnePack_sound hone hv'
      | inr hu' =>
        cases List.mem_cons.mp hv with
        | inl heq2 => subst heq2; right; exact checkOnePack_sound hone hu'
        | inr hv' => exact ih h hu' hv'

theorem checkPairPack_eq_false_of_hit {stride maxB cbits : Nat} {u v : MaskPack}
    (hne : Nat.beq u.m v.m = false)
    {c b : Nat}
    (hc : Nat.mod (Nat.div (Nat.mul u.pf v.pr) 37778931862957161709568) 32 = c)
    (hb : Nat.sub (Nat.add u.w v.w) (Nat.mul 2 c) = b)
    (hble : Nat.ble b maxB = true)
    (hbit : Nat.mod (Nat.div cbits (Nat.pow 2 (Nat.add (Nat.mul b stride) c))) 2 = 1) :
    checkPairPack stride maxB cbits u v = false := by
  unfold checkPairPack
  rw [hne]; dsimp only
  rw [hc, hb, hble]; dsimp only
  rw [hbit]; rfl

/-- Soundness of `checkAllPack` + `mkMaskPack`: ZERO trust in precomputed `pack` or `cbits`! -/
theorem checkAllPack_bin_sound {n cbits maxB : Nat} {cells : List (Nat × Nat × Nat)}
    {bins : List Nat} {pack : List MaskPack}
    (hn16 : n ≤ 16)
    (hcbits : cellBitsValid n cbits cells = true)
    (hmaxB : maxB = maxCellB cells)
    (hbins_lt : bins.all (fun m => decide (m < 2 ^ n)) = true)
    (hpack : pack = bins.map mkMaskPack)
    (hall : checkAllPack (n + 1) maxB cbits pack = true)
    {m1 m2 : Nat} (hm1 : bins.contains m1 = true) (hm2 : bins.contains m2 = true) (hne : m1 ≠ m2)
    (hmid : cells.contains (maskPairCounts n m1 m2) = true) : False := by
  subst hmaxB hpack
  rw [List.all_eq_true] at hbins_lt
  have hm1' : m1 ∈ bins := by simpa [List.contains_iff_exists_mem_beq] using hm1
  have hm2' : m2 ∈ bins := by simpa [List.contains_iff_exists_mem_beq] using hm2
  have hm1_lt : m1 < 2 ^ n := by simpa using hbins_lt m1 hm1'
  have hm2_lt : m2 < 2 ^ n := by simpa using hbins_lt m2 hm2'
  have hw1 : popcount n m1 = (mkMaskPack m1).w := popcount_eq_popcount16 hn16 hm1_lt
  have hw2 : popcount n m2 = (mkMaskPack m2).w := popcount_eq_popcount16 hn16 hm2_lt
  have hwc12 : Nat.mod (Nat.div (Nat.mul (mkMaskPack m1).pf (mkMaskPack m2).pr) 37778931862957161709568) 32 =
      popcount n (m1 &&& m2) := pack_mul_eq_popcount hn16 hm1_lt
  have hwc21 : Nat.mod (Nat.div (Nat.mul (mkMaskPack m2).pf (mkMaskPack m1).pr) 37778931862957161709568) 32 =
      popcount n (m1 &&& m2) := by
    change Nat.mod (Nat.div (Nat.mul (packFwd16 m2) (packRev16 m1)) 37778931862957161709568) 32 = _
    rw [pack_mul_eq_popcount hn16 hm2_lt, Nat.and_comm]
  rw [maskPairCounts_eq_fast] at hmid
  have hmem_mid : maskPairCountsFast n m1 m2 ∈ cells := by
    simpa [List.contains_iff_exists_mem_beq] using hmid
  have hmp := maskPairCountsFast_eq_popcount n m1 m2
  dsimp only at hmp
  rcases hmp with ⟨hmp_eq, _, _, _⟩
  rw [hmp_eq] at hmem_mid
  let c := popcount n (m1 &&& m2)
  let b := popcount n m1 + popcount n m2 - 2 * c
  have hb_le : b ≤ maxCellB cells := le_maxCellB hmem_mid
  have hble : Nat.ble b (maxCellB cells) = true := Nat.ble_eq.mpr hb_le
  have hbit : Nat.mod (Nat.div cbits (Nat.pow 2 (Nat.add (Nat.mul b (n + 1)) c))) 2 = 1 :=
    cellBitsValid_sound hcbits hmem_mid
  have hu1_mem : mkMaskPack m1 ∈ bins.map mkMaskPack := List.mem_map.mpr ⟨m1, hm1', rfl⟩
  have hu2_mem : mkMaskPack m2 ∈ bins.map mkMaskPack := List.mem_map.mpr ⟨m2, hm2', rfl⟩
  have hne_u : mkMaskPack m1 ≠ mkMaskPack m2 := fun heq => hne (congrArg MaskPack.m heq)
  rcases checkAllPack_sound hall hu1_mem hu2_mem hne_u with h12 | h21
  · have hf : checkPairPack (n + 1) (maxCellB cells) cbits (mkMaskPack m1) (mkMaskPack m2) = false :=
      checkPairPack_eq_false_of_hit (beq_false_of_ne hne) hwc12
        (by change (mkMaskPack m1).w + (mkMaskPack m2).w - 2 * c = b; rw [← hw1, ← hw2]) hble hbit
    rw [hf] at h12; contradiction
  · have hf : checkPairPack (n + 1) (maxCellB cells) cbits (mkMaskPack m2) (mkMaskPack m1) = false :=
      checkPairPack_eq_false_of_hit (beq_false_of_ne (Ne.symm hne)) hwc21
        (by change (mkMaskPack m2).w + (mkMaskPack m1).w - 2 * c = b; rw [← hw1, ← hw2, Nat.add_comm]) hble hbit
    rw [hf] at h21; contradiction

/-- Master Soundness Theorem (ordered): if cell-lines and packed binary-pairs pass, no ordered collinear triple exists. -/
theorem cellBinSet_moser_ordered {n cbits maxB : Nat} {cells : List (Nat × Nat × Nat)}
    {bins : List Nat} {pack : List MaskPack}
    (hn16 : n ≤ 16)
    (hcbits : cellBitsValid n cbits cells = true)
    (hmaxB : maxB = maxCellB cells)
    (hbins_lt : bins.all (fun m => decide (m < 2 ^ n)) = true)
    (hpack : pack = bins.map mkMaskPack)
    (hcell : checkAllCellLines n cells = true)
    (hbin : checkAllPack (n + 1) maxB cbits pack = true)
    {x y z : Point n} (hne : x ≠ y) (hcol : CollinearOrdered x y z)
    (hx : inCellBinSet cells bins x = true)
    (hy : inCellBinSet cells bins y = true)
    (hz : inCellBinSet cells bins z = true) : False := by
  have hmid := collinearOrdered_imp_midpoint hne hcol
  have hinv := line_counts_invariant_aux x y z hmid n (Nat.le_refl n)
  have hact := line_active_pos x y z hne hmid
  dsimp only [countLineType] at hact
  let a0 := countLineTypeAux x y z 0 0 0 n (Nat.le_refl n)
  let b0 := countLineTypeAux x y z 1 1 1 n (Nat.le_refl n)
  let c0 := countLineTypeAux x y z 2 2 2 n (Nat.le_refl n)
  let k0 := countLineTypeAux x y z 0 1 2 n (Nat.le_refl n)
  let k2 := countLineTypeAux x y z 2 1 0 n (Nat.le_refl n)
  rcases hinv with ⟨hsum, hx0, hx1, hx2, hy0, hy1, hy2, hz0, hz1, hz2⟩
  have hy_in_cells : cells.contains (a0, b0 + k0 + k2, c0) = true := by
    simp only [inCellBinSet, tripleOf, countDigit, hy0, hy1, hy2] at hy
    split at hy
    · exact hy
    · omega
  by_cases hb0 : b0 ≥ 1
  · have hx_in_cells : cells.contains (a0 + k0, b0, c0 + k2) = true := by
      simp only [inCellBinSet, tripleOf, countDigit, hx0, hx1, hx2] at hx
      split at hx
      · exact hx
      · omega
    have hz_in_cells : cells.contains (a0 + k2, b0, c0 + k0) = true := by
      simp only [inCellBinSet, tripleOf, countDigit, hz0, hz1, hz2] at hz
      split at hz
      · exact hz
      · omega
    exact checkAllCellLines_sound hcell hb0 hact hsum hx_in_cells hy_in_cells hz_in_cells
  · have hb0_eq : b0 = 0 := by omega
    have hx1_zero : countDigit x 1 = 0 := by unfold countDigit; omega
    have hz1_zero : countDigit z 1 = 0 := by unfold countDigit; omega
    have hnot1 : ¬((0 : Nat) ≥ 1) := by omega
    have hx_in_bins : bins.contains (binMask x) = true := by
      simp only [inCellBinSet, tripleOf, hx1_zero, hnot1, ite_false] at hx
      exact hx
    have hz_in_bins : bins.contains (binMask z) = true := by
      simp only [inCellBinSet, tripleOf, hz1_zero, hnot1, ite_false] at hz
      exact hz
    have hxz_ne : x ≠ z := by
      intro heq
      subst heq
      apply hne
      funext i
      have hmi := hmid i
      apply Fin.ext; omega
    have hmask_ne : binMask x ≠ binMask z := fun hm =>
      hxz_ne (binMask_inj_on_binary hx1_zero hz1_zero hm)
    have hmp := binary_endpoints_midpoint_triple x y z hx1_zero hz1_zero hmid
    have hy_mp : cells.contains (maskPairCounts n (binMask x) (binMask z)) = true := by
      rw [← hmp]
      unfold tripleOf countDigit
      rw [hy0, hy1, hy2]
      exact hy_in_cells
    exact checkAllPack_bin_sound hn16 hcbits hmaxB hbins_lt hpack hbin hx_in_bins hz_in_bins hmask_ne hy_mp

/-- Master Soundness Theorem (unordered): NO 3 distinct points in the set are geometrically collinear! -/
theorem cellBinSet_no_collinear_triple {n cbits maxB : Nat} {cells : List (Nat × Nat × Nat)}
    {bins : List Nat} {pack : List MaskPack}
    (hn16 : n ≤ 16)
    (hcbits : cellBitsValid n cbits cells = true)
    (hmaxB : maxB = maxCellB cells)
    (hbins_lt : bins.all (fun m => decide (m < 2 ^ n)) = true)
    (hpack : pack = bins.map mkMaskPack)
    (hcell : checkAllCellLines n cells = true)
    (hbin : checkAllPack (n + 1) maxB cbits pack = true)
    {x y z : Point n} (hcol : CollinearTriple x y z)
    (hx : inCellBinSet cells bins x = true)
    (hy : inCellBinSet cells bins y = true)
    (hz : inCellBinSet cells bins z = true) : False := by
  rcases hcol with ⟨hxy, _, hxz, h1 | h2 | h3⟩
  · exact cellBinSet_moser_ordered hn16 hcbits hmaxB hbins_lt hpack hcell hbin hxy h1 hx hy hz
  · exact cellBinSet_moser_ordered hn16 hcbits hmaxB hbins_lt hpack hcell hbin hxz h2 hx hz hy
  · exact cellBinSet_moser_ordered hn16 hcbits hmaxB hbins_lt hpack hcell hbin (Ne.symm hxy) h3 hy hx hz

/-
  PART 4: Exact Cardinality Certification via Trinomial Recurrence + Injection.
-/

def trinom : Nat → Nat → Nat → Nat → Nat
  | 0, 0, 0, 0 => 1
  | 0, _, _, _ => 0
  | n + 1, a, b, c =>
    (match a with | 0 => 0 | a' + 1 => trinom n a' b c) +
    (match b with | 0 => 0 | b' + 1 => trinom n a b' c) +
    (match c with | 0 => 0 | c' + 1 => trinom n a b c')

def prependDigit {n : Nat} (d : Fin 3) (x : Point n) : Point (n + 1) :=
  fun i => if h : i.val < n then x ⟨i.val, h⟩ else d

def allPoints : (n : Nat) → List (Point n)
  | 0 => [fun i => Fin.elim0 i]
  | n + 1 =>
    (allPoints n).map (prependDigit 0) ++
    (allPoints n).map (prependDigit 1) ++
    (allPoints n).map (prependDigit 2)

theorem countDigit_prepend {n : Nat} (d : Fin 3) (x : Point n) (k : Nat) :
    countDigit (prependDigit d x) k = countDigit x k + if d.val == k then 1 else 0 := by
  have haux : ∀ (m : Nat) (hm : m ≤ n),
      countDigitAux (prependDigit d x) k m (Nat.le_trans hm (Nat.le_succ n)) =
      countDigitAux x k m hm := by
    intro m
    induction m with
    | zero => intro _; rfl
    | succ m ih =>
      intro hm
      have hlt : m < n := hm
      simp only [countDigitAux, prependDigit, hlt, dite_true]
      rw [ih (Nat.le_of_succ_le hm)]
  unfold countDigit
  simp only [countDigitAux, prependDigit, Nat.lt_irrefl, dite_false]
  rw [haux n (Nat.le_refl n)]

theorem binMask_prepend {n : Nat} (d : Fin 3) (x : Point n) :
    binMask (prependDigit d x) = binMask x + if d.val == 2 then (2 ^ n) else 0 := by
  have haux : ∀ (m : Nat) (hm : m ≤ n),
      binMaskAux (prependDigit d x) m (Nat.le_trans hm (Nat.le_succ n)) =
      binMaskAux x m hm := by
    intro m
    induction m with
    | zero => intro _; rfl
    | succ m ih =>
      intro hm
      have hlt : m < n := hm
      simp only [binMaskAux, prependDigit, hlt, dite_true]
      rw [ih (Nat.le_of_succ_le hm)]
  unfold binMask
  simp only [binMaskAux, prependDigit, Nat.lt_irrefl, dite_false]
  rw [haux n (Nat.le_refl n)]

/-- `allPoints n` contains every `x : Point n`! -/
theorem mem_allPoints {n : Nat} (x : Point n) : x ∈ allPoints n := by
  induction n with
  | zero =>
    simp only [allPoints, List.mem_singleton]
    funext i; exact Fin.elim0 i
  | succ n ih =>
    let x' : Point n := fun i => x ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩
    have hx' : x' ∈ allPoints n := ih x'
    have hrecon : prependDigit (x ⟨n, Nat.lt_succ_self n⟩) x' = x := by
      funext ⟨i, hi⟩
      unfold prependDigit
      by_cases hlt : i < n
      · simp [hlt, x']
      · have heq : i = n := by omega
        subst heq; simp
    have hd_cases : x ⟨n, Nat.lt_succ_self n⟩ = 0 ∨
                    x ⟨n, Nat.lt_succ_self n⟩ = 1 ∨
                    x ⟨n, Nat.lt_succ_self n⟩ = 2 := by
      rcases h : x ⟨n, Nat.lt_succ_self n⟩ with ⟨v, hv⟩
      match v with
      | 0 => left; rfl
      | 1 => right; left; rfl
      | 2 => right; right; rfl
    simp only [allPoints, List.mem_append, List.mem_map]
    rcases hd_cases with h0 | h1 | h2
    · left; left; exact ⟨x', hx', by rw [← h0, hrecon]⟩
    · left; right; exact ⟨x', hx', by rw [← h1, hrecon]⟩
    · right; exact ⟨x', hx', by rw [← h2, hrecon]⟩

theorem prependDigit_inj {n : Nat} {d1 d2 : Fin 3} {x1 x2 : Point n}
    (h : prependDigit d1 x1 = prependDigit d2 x2) : d1 = d2 ∧ x1 = x2 := by
  have hd : d1 = d2 := by
    have := congrFun h ⟨n, Nat.lt_succ_self n⟩
    simp [prependDigit] at this
    exact this
  have hx : x1 = x2 := by
    funext ⟨i, hi⟩
    have := congrFun h ⟨i, Nat.lt_succ_of_lt hi⟩
    simp [prependDigit, hi] at this
    exact this
  exact ⟨hd, hx⟩

/-- `allPoints n` has no duplicates! -/
theorem nodup_allPoints (n : Nat) : (allPoints n).Nodup := by
  induction n with
  | zero => simp [allPoints]
  | succ n ih =>
    simp only [allPoints]
    have hmap : ∀ d : Fin 3, ((allPoints n).map (prependDigit d)).Nodup := fun d =>
      List.Pairwise.map (prependDigit d) (fun _ _ hne heq => hne (prependDigit_inj heq).2) ih
    have hdisj : ∀ d1 d2 : Fin 3, d1 ≠ d2 →
        ∀ p, p ∈ (allPoints n).map (prependDigit d1) → p ∉ (allPoints n).map (prependDigit d2) := by
      intro d1 d2 hne p hp1 hp2
      rcases List.mem_map.mp hp1 with ⟨x1, _, rfl⟩
      rcases List.mem_map.mp hp2 with ⟨x2, _, heq⟩
      exact hne (prependDigit_inj heq).1.symm
    rw [List.nodup_append, List.nodup_append]
    refine ⟨⟨hmap 0, hmap 1, ?_⟩, hmap 2, ?_⟩
    · intro p hp0 q hq1 hpq; subst hpq; exact hdisj 0 1 (by decide) p hp0 hq1
    · intro p hp01 q hq2 hpq; subst hpq
      rcases List.mem_append.mp hp01 with hp0 | hp1
      · exact hdisj 0 2 (by decide) p hp0 hq2
      · exact hdisj 1 2 (by decide) p hp1 hq2

/-- Exact count of points in `allPoints n` with `tripleOf x = (a, b, c)` equals `trinom n a b c`! -/
theorem countP_triple_eq_trinom (n a b c : Nat) :
    (allPoints n).countP (fun x => tripleOf x == (a, b, c)) = trinom n a b c := by
  induction n generalizing a b c with
  | zero =>
    simp only [allPoints, List.countP_cons, List.countP_nil, tripleOf, countDigit, countDigitAux]
    cases a <;> cases b <;> cases c <;> rfl
  | succ n ih =>
    simp only [allPoints, List.countP_append, List.countP_map]
    have h0 : (allPoints n).countP ((fun x => tripleOf x == (a, b, c)) ∘ prependDigit 0) =
        match a with | 0 => 0 | a' + 1 => trinom n a' b c := by
      cases a with
      | zero =>
        rw [List.countP_eq_zero]
        intro x _
        simp [Function.comp, tripleOf, countDigit_prepend]
      | succ a' =>
        dsimp only
        rw [← ih a' b c]
        congr 1; funext x
        simp only [Function.comp, tripleOf, countDigit_prepend]
        change ((countDigit x 0 + 1, countDigit x 1 + 0, countDigit x 2 + 0) == (a' + 1, b, c)) =
               ((countDigit x 0, countDigit x 1, countDigit x 2) == (a', b, c))
        apply Bool.eq_iff_iff.mpr; simp
    have h1 : (allPoints n).countP ((fun x => tripleOf x == (a, b, c)) ∘ prependDigit 1) =
        match b with | 0 => 0 | b' + 1 => trinom n a b' c := by
      cases b with
      | zero =>
        rw [List.countP_eq_zero]
        intro x _
        simp [Function.comp, tripleOf, countDigit_prepend]
      | succ b' =>
        dsimp only
        rw [← ih a b' c]
        congr 1; funext x
        simp only [Function.comp, tripleOf, countDigit_prepend]
        change ((countDigit x 0 + 0, countDigit x 1 + 1, countDigit x 2 + 0) == (a, b' + 1, c)) =
               ((countDigit x 0, countDigit x 1, countDigit x 2) == (a, b', c))
        apply Bool.eq_iff_iff.mpr; simp
    have h2 : (allPoints n).countP ((fun x => tripleOf x == (a, b, c)) ∘ prependDigit 2) =
        match c with | 0 => 0 | c' + 1 => trinom n a b c' := by
      cases c with
      | zero =>
        rw [List.countP_eq_zero]
        intro x _
        simp [Function.comp, tripleOf, countDigit_prepend]
      | succ c' =>
        dsimp only
        rw [← ih a b c']
        congr 1; funext x
        simp only [Function.comp, tripleOf, countDigit_prepend]
        change ((countDigit x 0 + 0, countDigit x 1 + 0, countDigit x 2 + 1) == (a, b, c' + 1)) =
               ((countDigit x 0, countDigit x 1, countDigit x 2) == (a, b, c'))
        apply Bool.eq_iff_iff.mpr; simp
    rw [h0, h1, h2]
    cases a <;> cases b <;> cases c <;> rfl

/-- Exact count of binary points in `allPoints n` with `binMask x = m` equals `1` if `m < 2^n`! -/
theorem countP_binMask_eq_one (n m : Nat) (hm : m < 2 ^ n) :
    (allPoints n).countP (fun x => (countDigit x 1 == 0) && (binMask x == m)) = 1 := by
  induction n generalizing m with
  | zero =>
    have hm0 : m = 0 := by omega
    subst hm0
    simp [allPoints, countDigit, countDigitAux, binMask, binMaskAux]
  | succ n ih =>
    simp only [allPoints, List.countP_append, List.countP_map]
    have h1 : (allPoints n).countP ((fun x : Point (n + 1) => (countDigit x 1 == 0) && (binMask x == m)) ∘ prependDigit 1) = 0 := by
      rw [List.countP_eq_zero]
      intro x _
      simp [Function.comp, countDigit_prepend]
    have hlt_mask : ∀ x : Point n, binMask x < 2 ^ n := fun x => binMaskAux_lt x n (Nat.le_refl n)
    by_cases hlow : m < 2 ^ n
    · have h0 : (allPoints n).countP ((fun x : Point (n + 1) => (countDigit x 1 == 0) && (binMask x == m)) ∘ prependDigit 0) = 1 := by
        have heq_f : ((fun x : Point (n + 1) => (countDigit x 1 == 0) && (binMask x == m)) ∘ prependDigit 0) =
            (fun x : Point n => (countDigit x 1 == 0) && (binMask x == m)) := by
          funext x; simp [Function.comp, countDigit_prepend, binMask_prepend]
        rw [heq_f, ih m hlow]
      have h2 : (allPoints n).countP ((fun x : Point (n + 1) => (countDigit x 1 == 0) && (binMask x == m)) ∘ prependDigit 2) = 0 := by
        rw [List.countP_eq_zero]
        intro x _
        simp [Function.comp, countDigit_prepend, binMask_prepend]
        omega
      omega
    · have h0 : (allPoints n).countP ((fun x : Point (n + 1) => (countDigit x 1 == 0) && (binMask x == m)) ∘ prependDigit 0) = 0 := by
        rw [List.countP_eq_zero]
        intro x _
        have hlt := hlt_mask x
        simp [Function.comp, countDigit_prepend, binMask_prepend]
        omega
      have h2 : (allPoints n).countP ((fun x : Point (n + 1) => (countDigit x 1 == 0) && (binMask x == m)) ∘ prependDigit 2) = 1 := by
        have hm' : m - 2 ^ n < 2 ^ n := by
          have : 2 ^ (n + 1) = 2 ^ n + 2 ^ n := by rw [Nat.pow_succ]; omega
          omega
        have heq_f : ((fun x : Point (n + 1) => (countDigit x 1 == 0) && (binMask x == m)) ∘ prependDigit 2) =
            (fun x : Point n => (countDigit x 1 == 0) && (binMask x == m - 2 ^ n)) := by
          funext x
          simp only [Function.comp, countDigit_prepend, binMask_prepend]
          change ((countDigit x 1 + 0 == 0) && (binMask x + 2 ^ n == m)) =
                 ((countDigit x 1 == 0) && (binMask x == m - 2 ^ n))
          have hadd : (binMask x + 2 ^ n == m) = (binMask x == m - 2 ^ n) := by
            apply Bool.eq_iff_iff.mpr
            simp only [beq_iff_eq]
            omega
          rw [Nat.add_zero, hadd]
        rw [heq_f, ih (m - 2 ^ n) hm']
      omega

theorem countP_or_disjoint {α : Type} (l : List α) (p q : α → Bool)
    (hdisj : ∀ x ∈ l, !(p x && q x) = true) :
    l.countP (fun x => p x || q x) = l.countP p + l.countP q := by
  induction l with
  | nil => rfl
  | cons hd tl ih =>
    have hhd := hdisj hd (List.mem_cons_self ..)
    have htl := ih (fun x hx => hdisj x (List.mem_cons_of_mem hd hx))
    simp only [List.countP_cons]
    cases hp : p hd <;> cases hq : q hd
    · simp [htl]
    · simp [htl]; omega
    · simp [htl]; omega
    · rw [hp, hq] at hhd; contradiction

theorem list_contains_cons {β : Type} [BEq β] [LawfulBEq β] (k x : β) (ks : List β) :
    (k :: ks).contains x = ((x == k) || ks.contains x) := by
  by_cases h : x = k
  · subst h
    simp
  · have hne : (x == k) = false := beq_false_of_ne h
    rw [hne, Bool.false_or]
    cases hc : ks.contains x
    · cases hc2 : (k :: ks).contains x
      · rfl
      · exfalso
        rw [List.contains_iff_exists_mem_beq] at hc2
        rcases hc2 with ⟨y, hy, hxy⟩
        have hxy' : x = y := eq_of_beq hxy
        subst hxy'
        cases List.mem_cons.mp hy with
        | inl heq => exact h heq
        | inr hmem =>
          have : ks.contains x = true := by
            rw [List.contains_iff_exists_mem_beq]; exact ⟨x, hmem, beq_self_eq_true x⟩
          rw [this] at hc; contradiction
    · rw [List.contains_iff_exists_mem_beq] at hc
      rcases hc with ⟨y, hy, hxy⟩
      rw [List.contains_iff_exists_mem_beq]
      exact ⟨y, List.mem_cons_of_mem k hy, hxy⟩

theorem countP_mem_list {α β : Type} [BEq β] [LawfulBEq β]
    (l : List α) (f : α → β) (keys : List β) (hnodup : keys.Nodup) :
    l.countP (fun x => keys.contains (f x)) = (keys.map (fun k => l.countP (fun x => f x == k))).sum := by
  induction keys with
  | nil => simp
  | cons k ks ih =>
    rw [List.nodup_cons] at hnodup
    rcases hnodup with ⟨hk_not_in, hks_nodup⟩
    have heq : (fun x => (k :: ks).contains (f x)) = (fun x => (f x == k) || ks.contains (f x)) := by
      funext x; exact list_contains_cons k (f x) ks
    rw [heq]
    have hdisj : ∀ x ∈ l, !((f x == k) && ks.contains (f x)) = true := by
      intro x _
      by_cases hfk : f x = k
      · subst hfk
        have hnc : ks.contains (f x) = false := by
          cases hc : ks.contains (f x)
          · rfl
          · exfalso
            have : f x ∈ ks := by simpa [List.contains_iff_exists_mem_beq] using hc
            exact hk_not_in this
        rw [hnc, Bool.and_false]; rfl
      · rw [beq_false_of_ne hfk, Bool.false_and]; rfl
    rw [countP_or_disjoint l _ _ hdisj, ih hks_nodup]
    simp [List.sum_cons]

/-- Exact cardinality of `inCellBinSet cells bins` over `allPoints n`! -/
theorem card_inCellBinSet {n : Nat} (cells : List (Nat × Nat × Nat)) (bins : List Nat)
    (hcells_nodup : cells.Nodup)
    (hcells_bpos : cells.all (fun (_, b, _) => b ≥ 1) = true)
    (hbins_nodup : bins.Nodup)
    (hbins_lt : bins.all (fun m => m < 2 ^ n) = true) :
    (allPoints n).countP (inCellBinSet cells bins) =
      (cells.map (fun (a, b, c) => trinom n a b c)).sum + bins.length := by
  have hnot_cell_of_b0 : ∀ x : Point n, countDigit x 1 = 0 → cells.contains (tripleOf x) = false := by
    intro x hb0
    cases hc : cells.contains (tripleOf x)
    · rfl
    · exfalso
      have hmem : tripleOf x ∈ cells := by simpa [List.contains_iff_exists_mem_beq] using hc
      rw [List.all_eq_true] at hcells_bpos
      have hge := hcells_bpos (tripleOf x) hmem
      simp [tripleOf, hb0] at hge
  have hsplit : inCellBinSet cells bins =
      (fun x : Point n =>
        cells.contains (tripleOf x) || ((countDigit x 1 == 0) && bins.contains (binMask x))) := by
    funext x
    unfold inCellBinSet
    by_cases hb : countDigit x 1 ≥ 1
    · have hb0 : (countDigit x 1 == 0) = false := by
        cases h : countDigit x 1 with
        | zero => omega
        | succ _ => rfl
      dsimp only [tripleOf]
      simp only [hb, ite_true, hb0, Bool.false_and, Bool.or_false]
    · have hb0 : countDigit x 1 = 0 := by omega
      have hnc := hnot_cell_of_b0 x hb0
      dsimp only [tripleOf] at hnc ⊢
      rw [hnc]
      simp only [hb0, beq_self_eq_true, Bool.true_and, Bool.false_or]
      simp
  rw [hsplit]
  have hdisj : ∀ x ∈ allPoints n,
      !(cells.contains (tripleOf x) && ((countDigit x 1 == 0) && bins.contains (binMask x))) = true := by
    intro x _
    by_cases hb0 : countDigit x 1 = 0
    · rw [hnot_cell_of_b0 x hb0, Bool.false_and]; rfl
    · rw [beq_false_of_ne hb0, Bool.false_and, Bool.and_false]; rfl
  rw [countP_or_disjoint (allPoints n) _ _ hdisj]
  have hA : (allPoints n).countP (fun x => cells.contains (tripleOf x)) =
      (cells.map (fun (a, b, c) => trinom n a b c)).sum := by
    rw [countP_mem_list (allPoints n) tripleOf cells hcells_nodup]
    congr 1
    apply List.map_congr_left
    intro ⟨a, b, c⟩ _
    exact countP_triple_eq_trinom n a b c
  have hB : (allPoints n).countP (fun x => (countDigit x 1 == 0) && bins.contains (binMask x)) =
      bins.length := by
    have hbin_sum : ∀ (bs : List Nat), bs.Nodup → bs.all (fun m => m < 2 ^ n) = true →
        (allPoints n).countP (fun x => (countDigit x 1 == 0) && bs.contains (binMask x)) = bs.length := by
      intro bs
      induction bs with
      | nil => intro _ _; simp
      | cons m ms ih =>
        intro hnd hall
        rw [List.nodup_cons] at hnd
        simp only [List.all_cons, Bool.and_eq_true, decide_eq_true_eq] at hall
        have heq : (fun x : Point n => (countDigit x 1 == 0) && (m :: ms).contains (binMask x)) =
            (fun x => ((countDigit x 1 == 0) && (binMask x == m)) ||
                      ((countDigit x 1 == 0) && ms.contains (binMask x))) := by
          funext x
          rw [list_contains_cons m (binMask x) ms]
          cases (countDigit x 1 == 0) <;> simp
        rw [heq]
        have hd : ∀ x ∈ allPoints n,
            !(((countDigit x 1 == 0) && (binMask x == m)) &&
              ((countDigit x 1 == 0) && ms.contains (binMask x))) = true := by
          intro x _
          by_cases hbm : binMask x = m
          · subst hbm
            have hnc : ms.contains (binMask x) = false := by
              cases hc : ms.contains (binMask x)
              · rfl
              · exfalso
                have : binMask x ∈ ms := by simpa [List.contains_iff_exists_mem_beq] using hc
                exact hnd.1 this
            rw [hnc, Bool.and_false, Bool.and_false]; rfl
          · rw [beq_false_of_ne hbm, Bool.and_false, Bool.false_and]; rfl
        rw [countP_or_disjoint (allPoints n) _ _ hd]
        rw [countP_binMask_eq_one n m hall.1]
        rw [ih hnd.2 hall.2]
        simp [Nat.add_comm]
    exact hbin_sum bins hbins_nodup hbins_lt
  rw [hA, hB]

/-- Closed-form factorial for O(1) kernel evaluation of trinomial coefficients! -/
def fact : Nat → Nat
  | 0 => 1
  | n + 1 => (n + 1) * fact n

theorem fact_pos (n : Nat) : 0 < fact n := by
  induction n with
  | zero => exact Nat.zero_lt_one
  | succ n ih => exact Nat.mul_pos (Nat.succ_pos n) ih

theorem trinom_mul_fact (n a b c : Nat) (h : a + b + c = n) :
    trinom n a b c * (fact a * fact b * fact c) = fact n := by
  induction n generalizing a b c with
  | zero =>
    have ha : a = 0 := by omega
    have hb : b = 0 := by omega
    have hc : c = 0 := by omega
    subst ha; subst hb; subst hc; rfl
  | succ n ih =>
    have hA : ∀ a, a + b + c = n + 1 →
        (match a with | 0 => 0 | a' + 1 => trinom n a' b c) * (fact a * fact b * fact c) = a * fact n := by
      intro a ha
      cases a with
      | zero => simp
      | succ a' =>
        have hih := ih a' b c (by omega)
        change trinom n a' b c * (((a' + 1) * fact a') * fact b * fact c) = (a' + 1) * fact n
        have hre : trinom n a' b c * (((a' + 1) * fact a') * fact b * fact c) =
            (a' + 1) * (trinom n a' b c * (fact a' * fact b * fact c)) := by
          simp only [Nat.mul_assoc, Nat.mul_left_comm]
        rw [hre, hih]
    have hB : ∀ b, a + b + c = n + 1 →
        (match b with | 0 => 0 | b' + 1 => trinom n a b' c) * (fact a * fact b * fact c) = b * fact n := by
      intro b hb
      cases b with
      | zero => simp
      | succ b' =>
        have hih := ih a b' c (by omega)
        change trinom n a b' c * (fact a * ((b' + 1) * fact b') * fact c) = (b' + 1) * fact n
        have hre : trinom n a b' c * (fact a * ((b' + 1) * fact b') * fact c) =
            (b' + 1) * (trinom n a b' c * (fact a * fact b' * fact c)) := by
          simp only [Nat.mul_assoc, Nat.mul_left_comm]
        rw [hre, hih]
    have hC : ∀ c, a + b + c = n + 1 →
        (match c with | 0 => 0 | c' + 1 => trinom n a b c') * (fact a * fact b * fact c) = c * fact n := by
      intro c hc
      cases c with
      | zero => simp
      | succ c' =>
        have hih := ih a b c' (by omega)
        change trinom n a b c' * (fact a * fact b * ((c' + 1) * fact c')) = (c' + 1) * fact n
        have hre : trinom n a b c' * (fact a * fact b * ((c' + 1) * fact c')) =
            (c' + 1) * (trinom n a b c' * (fact a * fact b * fact c')) := by
          simp only [Nat.mul_assoc, Nat.mul_left_comm]
        rw [hre, hih]
    unfold trinom
    rw [Nat.add_mul, Nat.add_mul, hA a h, hB b h, hC c h, ← Nat.add_mul, ← Nat.add_mul, h]
    rfl

theorem trinom_eq_fact_div {n a b c : Nat} (h : a + b + c = n) :
    trinom n a b c = fact n / (fact a * fact b * fact c) := by
  have hpos : 0 < fact a * fact b * fact c :=
    Nat.mul_pos (Nat.mul_pos (fact_pos a) (fact_pos b)) (fact_pos c)
  rw [← trinom_mul_fact n a b c h, Nat.mul_div_cancel _ hpos]

/-- O(L) strict-monotonicity checker proving `List.Nodup` without quadratic recursion depth! -/
def isSortedStrict : List Nat → Bool
  | [] => true
  | [_] => true
  | a :: b :: rest => decide (a < b) && isSortedStrict (b :: rest)

theorem isSortedStrict_all_gt : ∀ (a : Nat) (l : List Nat),
    isSortedStrict (a :: l) = true → ∀ x ∈ l, a < x := by
  intro a l
  induction l generalizing a with
  | nil => intro _ _ hx; cases hx
  | cons b rest ih =>
    intro h x hx
    unfold isSortedStrict at h
    rw [Bool.and_eq_true, decide_eq_true_eq] at h
    cases List.mem_cons.mp hx with
    | inl heq => subst heq; exact h.1
    | inr hrest => exact Nat.lt_trans h.1 (ih b h.2 x hrest)

theorem isSortedStrict_imp_nodup : ∀ (l : List Nat), isSortedStrict l = true → l.Nodup := by
  intro l
  induction l with
  | nil => intro _; exact List.nodup_nil
  | cons a rest ih =>
    intro h
    rw [List.nodup_cons]
    refine ⟨?_, ?_⟩
    · intro ha
      have hlt := isSortedStrict_all_gt a rest h a ha
      exact Nat.lt_irrefl a hlt
    · cases rest with
      | nil => exact List.nodup_nil
      | cons b tl =>
        unfold isSortedStrict at h
        rw [Bool.and_eq_true] at h
        exact ih h.2

/-- Fast O(|cells|) exact cardinality theorem using closed-form `n! / (a! b! c!)`. -/
theorem card_inCellBinSet_fact {n : Nat} (cells : List (Nat × Nat × Nat)) (bins : List Nat)
    (hcells_nodup : cells.Nodup)
    (hcells_bpos : cells.all (fun (_, b, _) => b ≥ 1) = true)
    (hcells_sum : cells.all (fun (a, b, c) => a + b + c == n) = true)
    (hbins_nodup : bins.Nodup)
    (hbins_lt : bins.all (fun m => m < 2 ^ n) = true) :
    (allPoints n).countP (inCellBinSet cells bins) =
      (cells.map (fun (a, b, c) => fact n / (fact a * fact b * fact c))).sum + bins.length := by
  rw [card_inCellBinSet cells bins hcells_nodup hcells_bpos hbins_nodup hbins_lt]
  congr 1
  congr 1
  apply List.map_congr_left
  intro ⟨a, b, c⟩ hmem
  rw [List.all_eq_true] at hcells_sum
  have hsum := hcells_sum (a, b, c) hmem
  simp only [beq_iff_eq] at hsum
  exact trinom_eq_fact_div hsum

/-
  PART 5: THE FIVE EXPLICIT WORLD-RECORD WITNESSES (n = 8, 9, 10, 11, 12)
  Certified 100% by the pinned Lean 4.37.0 kernel via pure `decide`!
-/

-- ======================== n = 8 : 2,908 points (+6 over Polymath1 2,902) ========================
def cells8 : List (Nat × Nat × Nat) :=
  [(0, 2, 6), (0, 3, 5), (0, 4, 4), (1, 4, 3), (2, 1, 5), (2, 3, 3), (3, 2, 3), (3, 3, 2)
  , (3, 4, 1), (4, 4, 0), (5, 1, 2), (5, 3, 0), (6, 2, 0)]

def bins8 : List Nat :=
  [3, 6, 10, 18, 34, 61, 66, 69, 73, 81, 97, 126, 130, 157, 173
  , 181, 185, 190, 193, 222, 238, 246, 250, 252]

def bins8Pack : List MaskPack :=
  [⟨3,2,33,38959523483674573012992⟩, ⟨6,2,1056,1217485108864830406656⟩, ⟨10,2,32800,1181744542222018150400⟩, ⟨18,2,1048608,1180627649514430267392⟩
  , ⟨34,2,33554464,1180592746617318146048⟩, ⟨61,5,34636801,37817015427306113466368⟩, ⟨66,2,1073741856,1180591655901783392256⟩, ⟨69,3,1073742849,37815825386288952901632⟩
  , ⟨73,3,1073774593,37780084819646140645376⟩, ⟨81,3,1074790401,37778967926938552762368⟩, ⟨97,3,1107296257,37778933024041440641024⟩, ⟨126,6,1108378656,1218675220250735149056⟩
  , ⟨130,2,34359738400,1180591621816922931200⟩, ⟨157,5,34360820737,37817014302505718251520⟩, ⟨173,5,34393326593,37816979399608606130176⟩, ⟨181,5,34394342401,37815862506901018247168⟩
  , ⟨185,5,34394374145,37780121940258205990912⟩, ⟨190,6,34394375200,1218675186165874688000⟩, ⟨193,3,35433480193,37778931899241045426176⟩, ⟨222,6,35434562592,1218674095450339934208⟩
  , ⟨238,6,35467068448,1218639192553227812864⟩, ⟨246,6,35468084256,1217522299845639929856⟩, ⟨250,6,35468116000,1181781733202827673600⟩, ⟨252,6,35468116992,38083600632835473408⟩]

def S8 : Point 8 → Bool := inCellBinSet cells8 bins8

set_option maxHeartbeats 1000000 in
set_option maxRecDepth 2000 in
theorem moser_n8_no_collinear_triple :
    ∀ x y z : Point 8, CollinearTriple x y z → S8 x = true → S8 y = true → S8 z = true → False := by
  intro x y z hcol hx hy hz
  exact cellBinSet_no_collinear_triple (cbits := 1861484824576) (maxB := 4) (pack := bins8Pack)
    (by decide) rfl rfl rfl rfl (by decide) rfl hcol hx hy hz

set_option maxRecDepth 2000 in
theorem moser_n8_card : (allPoints 8).countP S8 = 2908 := by
  have h := card_inCellBinSet_fact (n := 8) cells8 bins8
    (by decide) (by decide) (by decide) (isSortedStrict_imp_nodup bins8 (by decide)) (by decide)
  exact h.trans rfl

-- ======================== n = 9 : 8,631 points (+9 over Polymath1 8,622) ========================
def cells9 : List (Nat × Nat × Nat) :=
  [(0, 1, 8), (0, 4, 5), (1, 1, 7), (1, 3, 5), (2, 2, 5), (2, 3, 4), (2, 4, 3), (3, 4, 2)
  , (4, 1, 4), (4, 3, 2), (5, 2, 2), (5, 3, 1), (5, 4, 0), (7, 1, 1), (8, 1, 0)]

def bins9 : List Nat :=
  [53, 54, 60, 75, 116, 139, 180, 195, 201, 202, 255, 257, 258, 260, 264
  , 272, 288, 320, 383, 384, 447, 479, 495, 503, 507, 509, 510]

def bins9Pack : List MaskPack :=
  [⟨53,4,34604033,37815862505801506619392⟩, ⟨54,4,34604064,1217522263561756213248⟩, ⟨60,4,34636800,38083564348951756800⟩, ⟨75,4,1073774625,38960676440363551948800⟩
  , ⟨116,4,1108345856,36930678028716998656⟩, ⟨139,4,34359771169,38960676406278691487744⟩, ⟨180,4,34394342400,36930643943856537600⟩, ⟨195,4,35433480225,38959523519958456729600⟩
  , ⟨201,4,35433512961,37780084820745652273152⟩, ⟨202,4,35433512992,1181744578505901867008⟩, ⟨255,8,35468117025,38997607084307408486400⟩, ⟨257,2,1099511627777,37778931862991521447936⟩
  , ⟨258,2,1099511627808,1180591620751771041792⟩, ⟨260,2,1099511628800,36893488181778841600⟩, ⟨264,2,1099511660544,1152921538966585344⟩, ⟨272,2,1099512676352,36028831378702336⟩
  , ⟨288,2,1099545182208,1125934266580992⟩, ⟨320,2,1100585369600,35218731827200⟩, ⟨383,8,1100620006433,38997607083242256596992⟩, ⟨384,2,1133871366144,1133871366144⟩
  , ⟨447,8,1133906002977,38997607049157396135936⟩, ⟨479,8,1134946190369,38997605958441861382144⟩, ⟨495,8,1134978696225,38997571055544749260800⟩, ⟨503,8,1134979712033,38996454162837161377792⟩
  , ⟨507,8,1134979743777,38960713596194349121536⟩, ⟨509,8,1134979744769,37817015463624356921344⟩, ⟨510,8,1134979744800,1218675221384606515200⟩]

def S9 : Point 9 → Bool := inCellBinSet cells9 bins9

set_option maxHeartbeats 1000000 in
set_option maxRecDepth 2000 in
theorem moser_n9_no_collinear_triple :
    ∀ x y z : Point 9, CollinearTriple x y z → S9 x = true → S9 y = true → S9 z = true → False := by
  intro x y z hcol hx hy hz
  exact cellBinSet_no_collinear_triple (cbits := 49536043469824) (maxB := 4) (pack := bins9Pack)
    (by decide) rfl rfl rfl rfl (by decide) rfl hcol hx hy hz

set_option maxRecDepth 2000 in
theorem moser_n9_card : (allPoints 9).countP S9 = 8631 := by
  have h := card_inCellBinSet_fact (n := 9) cells9 bins9
    (by decide) (by decide) (by decide) (isSortedStrict_imp_nodup bins9 (by decide)) (by decide)
  exact h.trans rfl

-- ======================== n = 10 : 24,820 points (+22 over Polymath1 24,798) ========================
def cells10 : List (Nat × Nat × Nat) :=
  [(0, 1, 9), (0, 4, 6), (1, 1, 8), (1, 3, 6), (2, 2, 6), (2, 3, 5), (2, 4, 4), (3, 4, 3)
  , (4, 1, 5), (4, 3, 3), (5, 2, 3), (5, 3, 2), (5, 4, 1), (6, 4, 0), (7, 1, 2), (7, 3, 0)
  , (8, 2, 0)]

def bins10 : List Nat :=
  [15, 16, 57, 86, 101, 106, 149, 172, 178, 195, 216, 247, 282, 291, 308
  , 319, 332, 337, 390, 393, 475, 480, 494, 531, 540, 550, 585, 624, 637, 650
  , 673, 708, 719, 762, 773, 808, 834, 862, 871, 912, 919, 939, 956, 1009, 1023]

def bins10Pack : List MaskPack :=
  [⟨15,4,33825,38997569893326598963200⟩, ⟨16,1,1048576,36028797018963968⟩, ⟨57,4,34635777,37780121939158694363136⟩, ⟨86,4,1074791456,1217521172846221459456⟩
  , ⟨101,4,1107297281,37815826512188859744256⟩, ⟨106,4,1107329056,1181745703306297081856⟩, ⟨149,4,34360787969,37815861381001111404544⟩, ⟨172,4,34393326592,38047536651444420608⟩
  , ⟨178,4,34394341408,1180628776513848737792⟩, ⟨195,4,35433480225,38959523519958456729600⟩, ⟨216,4,35434561536,1188986585509527552⟩, ⟨247,7,35468084257,38996454162802801639424⟩
  , ⟨282,4,1099512709152,1181780571053396852736⟩, ⟨291,4,1099545182241,38959524609608839593984⟩, ⟨308,4,1099546231808,36930642878704648192⟩, ⟨319,7,1099546264609,38997607048057884508160⟩
  , ⟨332,4,1100585403392,38046444870757777408⟩, ⟨337,4,1100586418177,37778967926972912500736⟩, ⟨390,4,1133871367200,1217485109998701772800⟩, ⟨393,4,1133871398913,37780084785595639922688⟩
  , ⟨475,7,1134946189345,38960712470294442278912⟩, ⟨480,4,1134978662400,1162218150297600⟩, ⟨494,7,1134978696224,1218639192587587551232⟩, ⟨531,4,35184373137441,38959559512472665718784⟩
  , ⟨540,4,35184373171200,38082438450118656000⟩, ⟨550,4,35184405644320,1217486234765810991104⟩, ⟨585,4,35185445863425,37780084819647214387200⟩, ⟨624,4,35185480433664,37189882371637248⟩
  , ⟨637,7,35185480467457,37817015462491559297024⟩, ⟨650,4,35218731860000,1181744543322603520000⟩, ⟨673,4,35218765381633,37778932989957653921792⟩, ⟨708,4,35219805570048,36893524432376561664⟩
  , ⟨719,7,35219805602849,38997569929611556421632⟩, ⟨762,7,35219840204832,1181781733203901415424⟩, ⟨773,4,36283883717633,37815825351140014292992⟩, ⟨808,4,36283917303808,1154047439947169792⟩
  , ⟨834,4,36284957458464,1180591655937216872448⟩, ⟨862,7,36284958540832,1218674094386261786624⟩, ⟨871,7,36284991013921,38996418132941704527872⟩, ⟨912,4,36318244503552,36029931964071936⟩
  , ⟨919,7,36318244504609,38996453001753956188160⟩, ⟨939,7,36318277042209,38960677532214031810560⟩, ⟨956,7,36318278091776,38083565483896864768⟩, ⟨1009,7,36319351799809,37778969053973404712960⟩
  , ⟨1023,10,36319351833633,38997607084342841966592⟩]

def S10 : Point 10 → Bool := inCellBinSet cells10 bins10

set_option maxHeartbeats 1000000 in
set_option maxRecDepth 2000 in
theorem moser_n10_no_collinear_triple :
    ∀ x y z : Point 10, CollinearTriple x y z → S10 x = true → S10 y = true → S10 z = true → False := by
  intro x y z hcol hx hy hz
  exact cellBinSet_no_collinear_triple (cbits := 1601825540743168) (maxB := 4) (pack := bins10Pack)
    (by decide) rfl rfl rfl rfl (by decide) rfl hcol hx hy hz

set_option maxRecDepth 2000 in
theorem moser_n10_card : (allPoints 10).countP S10 = 24820 := by
  have h := card_inCellBinSet_fact (n := 10) cells10 bins10
    (by decide) (by decide) (by decide) (isSortedStrict_imp_nodup bins10 (by decide)) (by decide)
  exact h.trans rfl

-- ======================== n = 11 : 71,810 points (+44 over Polymath1 71,766) ========================
def cells11 : List (Nat × Nat × Nat) :=
  [(0, 3, 8), (1, 2, 8), (1, 4, 6), (2, 1, 8), (2, 3, 6), (2, 4, 5), (2, 5, 4), (3, 5, 3)
  , (4, 2, 5), (4, 4, 3), (5, 3, 3), (5, 4, 2), (5, 5, 1), (7, 2, 2), (8, 1, 2), (8, 2, 1)
  , (8, 3, 0)]

def bins11 : List Nat :=
  [0, 126, 175, 221, 243, 315, 343, 365, 414, 437, 459, 486, 504, 567, 591
  , 633, 667, 700, 726, 741, 746, 797, 814, 858, 867, 884, 903, 937, 946, 972
  , 977, 1055, 1131, 1141, 1206, 1209, 1223, 1242, 1260, 1319, 1340, 1358, 1369, 1394, 1421
  , 1427, 1450, 1492, 1505, 1581, 1594, 1619, 1628, 1638, 1678, 1685, 1699, 1737, 1776, 1803
  , 1814, 1841, 1861, 1896, 1944, 1956, 1986, 2047]

def bins11Pack : List MaskPack :=
  [⟨0,0,0,0⟩, ⟨126,6,1108378656,1218675220250735149056⟩, ⟨175,6,34393326625,38997571020326017433600⟩, ⟨221,6,35434562561,37817014337690090340352⟩
  , ⟨243,6,35468083233,38959560674655382536192⟩, ⟨315,6,1099546263585,38960713559910465404928⟩, ⟨343,6,1100586419233,38996453035837742907392⟩, ⟨365,6,1100618957825,37816979433727826329600⟩
  , ⟨414,6,1133872448544,1218674060300327583744⟩, ⟨437,6,1133905970177,37815862506935377985536⟩, ⟨459,6,1134945140769,38960676441497423314944⟩, ⟨486,6,1134978663456,1217486271082980704256⟩
  , ⟨504,6,1134979743744,1190112519776108544⟩, ⟨567,6,35184406692897,38996454126519991664640⟩, ⟨591,6,35185445864481,38997569928512044793856⟩, ⟨633,6,35185480466433,37780121974344140193792⟩
  , ⟨667,6,35218732908577,38960712435076784193536⟩, ⟨700,6,35218766464000,38083565449537126400⟩, ⟨726,6,35219806618656,1217521173946806829056⟩, ⟨741,6,35219839124481,37815826513289445113856⟩
  , ⟨746,6,35219839156256,1181745704406882451456⟩, ⟨797,6,36283884798977,37817014301441640103936⟩, ⟨814,6,36283917304864,1218639156304777576448⟩, ⟨858,6,36284958539808,1181780606238842683392⟩
  , ⟨867,6,36284991012897,38959524644794285424640⟩, ⟨884,6,36284992062464,36930678064150478848⟩, ⟨903,6,36318243456033,38996416972956937224192⟩, ⟨937,6,36318277042177,37780085911496620507136⟩
  , ⟨946,6,36318278058016,1180628776549282217984⟩, ⟨972,6,36319317230592,38046445971343147008⟩, ⟨977,6,36319318245377,37778967928073497870336⟩, ⟨1055,6,1125899907925025,38997605922123651481600⟩
  , ⟨1131,6,1125901014171681,38960677566263492345856⟩, ⟨1141,6,1125901015188481,37815862540985912262656⟩, ⟨1206,6,1125934301185056,1217522264661301395456⟩, ⟨1209,6,1125934301216769,37780121940258239545344⟩
  , ⟨1223,6,1125935340323873,38996417008105909387264⟩, ⟨1242,6,1125935341404192,1181780607302954385408⟩, ⟨1260,6,1125935373911040,38047571835850063872⟩, ⟨1319,6,1126999452025889,38996418097756292251648⟩
  , ⟨1340,6,1126999453107200,38083564383345049600⟩, ⟨1358,6,1127000492246048,1218638065588202635264⟩, ⟨1369,6,1127000493293569,37780120848477552902144⟩, ⟨1394,6,1127000526815264,1180628810633102491648⟩
  , ⟨1421,6,1127033778242561,37816978273743092580352⟩, ⟨1427,6,1127033779257377,38959559513605496897536⟩, ⟨1450,6,1127033811796000,1181745669255829913600⟩, ⟨1492,6,1127034853000192,36929553262715076608⟩
  , ⟨1505,6,1127034885505025,37778933025175345561600⟩, ⟨1581,6,1161084312519681,37816979398510201798656⟩, ⟨1594,6,1161084313567264,1181781696920051253248⟩, ⟨1619,6,1161085353721889,38959559547657071362048⟩
  , ⟨1628,6,1161085353755648,38082473634524299264⟩, ⟨1638,6,1161085386228768,1217486269950216634368⟩, ⟨1678,6,1161118638703648,1218638031470056177664⟩, ⟨1685,6,1161118639719425,37815861381002218700800⟩
  , ⟨1699,6,1161118672224289,38959524610675098779648⟩, ⟨1737,6,1161119712444417,37780084820746759569408⟩, ⟨1776,6,1161119747014656,37190981916819456⟩, ⟨1803,6,1162183790592033,38960676405214646894592⟩
  , ⟨1814,6,1162183791608864,1217521137697316405248⟩, ⟨1841,6,1162183825162241,37778969017689554550784⟩, ⟨1861,6,1162184864302081,37815825386324419936256⟩, ⟨1896,6,1162184897888256,1154082624352813056⟩
  , ⟨1944,6,1162218151378944,1188951436604473344⟩, ⟨1956,6,1162218183853056,36894615182304608256⟩, ⟨1986,6,1162219224039456,1180591657036762054656⟩, ⟨2047,11,1162219258676257,38997607084342875521024⟩]

def S11 : Point 11 → Bool := inCellBinSet cells11 bins11

set_option maxHeartbeats 1000000 in
set_option maxRecDepth 2000 in
theorem moser_n11_no_collinear_triple :
    ∀ x y z : Point 11, CollinearTriple x y z → S11 x = true → S11 y = true → S11 z = true → False := by
  intro x y z hcol hx hy hz
  exact cellBinSet_no_collinear_triple (cbits := 30006381030904184832) (maxB := 5) (pack := bins11Pack)
    (by decide) rfl rfl rfl rfl (by decide) rfl hcol hx hy hz

set_option maxRecDepth 2000 in
theorem moser_n11_card : (allPoints 11).countP S11 = 71810 := by
  have h := card_inCellBinSet_fact (n := 11) cells11 bins11
    (by decide) (by decide) (by decide) (isSortedStrict_imp_nodup bins11 (by decide)) (by decide)
  exact h.trans rfl

-- ======================== n = 12 : 212,500 points (+77 over Polymath1 212,423) ========================
def cells12 : List (Nat × Nat × Nat) :=
  [(0, 2, 10), (0, 4, 8), (1, 1, 10), (1, 3, 8), (1, 4, 7), (1, 5, 6), (2, 5, 5), (3, 2, 7)
  , (3, 4, 5), (4, 3, 5), (4, 4, 4), (4, 5, 3), (5, 5, 2), (6, 2, 4), (6, 4, 2), (7, 3, 2)
  , (7, 4, 1), (7, 5, 0), (9, 2, 1), (10, 1, 1), (10, 2, 0)]

def bins12 : List Nat :=
  [59, 94, 117, 143, 182, 227, 301, 345, 405, 440, 466, 484, 535, 558, 589
  , 626, 668, 681, 721, 794, 820, 838, 865, 899, 968, 1053, 1095, 1132, 1189, 1194
  , 1240, 1291, 1302, 1329, 1378, 1420, 1473, 1571, 1592, 1610, 1682, 1732, 1797, 1872, 1952
  , 2087, 2131, 2154, 2202, 2220, 2249, 2260, 2332, 2373, 2416, 2438, 2465, 2571, 2648, 2660
  , 2693, 2736, 2754, 2833, 2856, 3086, 3113, 3122, 3203, 3296, 3364, 3400, 3472, 3604, 3649
  , 3720, 3842, 4031, 4095]

def bins12Pack : List MaskPack :=
  [⟨59,5,34635809,38960713559876105666560⟩, ⟨94,5,1074824224,1218674094350828306432⟩, ⟨117,5,1108345857,37815862540985878708224⟩, ⟨143,5,34359772193,38997569894426110590976⟩
  , ⟨182,5,34394342432,1217522264661267841024⟩, ⟨227,5,35467034657,38959524645858363572224⟩, ⟨301,5,1099545216001,37816979398543454240768⟩, ⟨345,5,1100586450945,37780120848477519347712⟩
  , ⟨405,5,1133872415745,37815861381035471142912⟩, ⟨440,5,1133906001920,1190077335404019712⟩, ⟨466,5,1134946156576,1180627685832673722368⟩, ⟨484,5,1134978663424,36894650365569400832⟩
  , ⟨535,5,35184373138465,38996453000620084822016⟩, ⟨558,5,35184405677088,1218639156270417838080⟩, ⟨589,5,35185445864449,37816978307794633490432⟩, ⟨626,5,35185480433696,1180628810599782940672⟩
  , ⟨668,5,35218732909568,38082439549630283776⟩, ⟨681,5,35218765414401,37780085911462260768768⟩, ⟨721,5,35219806617601,37778967928039138131968⟩, ⟨794,5,36283884797984,1181780571054470594560⟩
  , ⟨820,5,36283918320640,36930642879778390016⟩, ⟨838,5,36284957459488,1217485144084635975680⟩, ⟨865,5,36284991012865,37778933024076874121216⟩, ⟨899,5,36318243455009,38959523484809518120960⟩
  , ⟨968,5,36319317229568,1152957823924043776⟩, ⟨1053,5,1125899907924993,37817014301406240178176⟩, ⟨1095,5,1125900980585505,38996417007006397759488⟩, ⟨1132,5,1125901014172672,38047570736338436096⟩
  , ⟨1189,5,1125934300136449,37815826478104032837632⟩, ⟨1194,5,1125934300168224,1181745669221470175232⟩, ⟨1240,5,1125935341404160,1188986585543081984⟩, ⟨1291,5,1126999418503201,38960676405213573152768⟩
  , ⟨1302,5,1126999419520032,1217521137696242663424⟩, ⟨1329,5,1126999453073409,37778969017688480808960⟩, ⟨1378,5,1127000525766688,1180592781836083527680⟩, ⟨1420,5,1127033778242560,38046410785930870784⟩
  , ⟨1473,5,1127034851950593,37778931899275438718976⟩, ⟨1571,5,1161084312485921,38959524609575587151872⟩, ⟨1592,5,1161084313567232,1190076202639949824⟩, ⟨1610,5,1161085352706080,1181744577407497535488⟩
  , ⟨1682,5,1161118639718432,1180627650615049191424⟩, ⟨1732,5,1161119712412672,36893524432410116096⟩, ⟨1797,5,1162183790560257,37815825351140047847424⟩, ⟨1872,5,1162184865349632,36064016858087424⟩
  , ⟨1952,5,1162218183852032,1127034885505024⟩, ⟨2087,5,36028797052519457,38996418097721900007424⟩, ⟨2131,5,36028798093754401,38959559547655965114368⟩, ⟨2154,5,36028798126293024,1181745703306298130432⟩
  , ⟨2202,5,36028831379783712,1181780572118549790720⟩, ⟨2220,5,36028831412290560,38047536651445469184⟩, ⟨2249,5,36028832452476929,37780084820745653321728⟩, ⟨2260,5,36028832453493760,36929553228322832384⟩
  , ⟨2332,5,36029896531674112,38082438483405701120⟩, ⟨2373,5,36029897604334593,37815825386323313688576⟩, ⟨2416,5,36029897638936576,37189915658682368⟩, ⟨2438,5,36029930890331168,1217485109998702821376⟩
  , ⟨2465,5,36029930923884545,37778932989990940966912⟩, ⟨2571,5,36063981391085601,38960676405180254650368⟩, ⟨2648,5,36063982465875968,1188985487072690176⟩, ⟨2660,5,36063982498350080,36894649232772825088⟩
  , ⟨2693,5,36064015750792193,37815825352205167230976⟩, ⟨2736,5,36064015785394176,37155797512224768⟩, ⟨2754,5,36064016824533024,1180591657002369810432⟩, ⟨2833,5,36065080903729153,37778967891789615202304⟩
  , ⟨2856,5,36065080936267776,1154047439948218368⟩, ⟨3086,5,37154696925840416,1218638030369471856640⟩, ⟨3113,5,37154696959393793,37780085910361710002176⟩, ⟨3122,5,37154696960409632,1180628775414371713024⟩
  , ⟨3203,5,37154731285544993,38959523484774119243776⟩, ⟨3296,5,37154732392841216,1162183825162240⟩, ⟨3364,5,37155796470989824,36894614081720287232⟩, ⟨3400,5,37155797511208960,1152956723373277184⟩
  , ⟨3472,5,37155830798221312,36029930924933120⟩, ⟨3604,5,37189881298945024,36929516945546412032⟩, ⟨3649,5,37189882371637249,37778931898142642143232⟩, ⟨3720,5,37189915657666560,1152922605226819584⟩
  , ⟨3842,5,37190980809523232,1180591620752879386624⟩, ⟨4031,11,37191015203898401,38997607049158504480768⟩, ⟨4095,12,37191016277640225,38997607084342876569600⟩]

def S12 : Point 12 → Bool := inCellBinSet cells12 bins12

set_option maxHeartbeats 1000000 in
set_option maxRecDepth 2000 in
theorem moser_n12_no_collinear_triple :
    ∀ x y z : Point 12, CollinearTriple x y z → S12 x = true → S12 y = true → S12 z = true → False := by
  intro x y z hcol hx hy hz
  exact cellBinSet_no_collinear_triple (cbits := 4023362945312761069568) (maxB := 5) (pack := bins12Pack)
    (by decide) rfl rfl rfl rfl (by decide) rfl hcol hx hy hz

set_option maxRecDepth 2000 in
theorem moser_n12_card : (allPoints 12).countP S12 = 212500 := by
  have h := card_inCellBinSet_fact (n := 12) cells12 bins12
    (by decide) (by decide) (by decide) (isSortedStrict_imp_nodup bins12 (by decide)) (by decide)
  exact h.trans rfl

-- ======================== n = 13 : 615,017 points (+142 over Polymath1 614,875) ========================
def cells13 : List (Nat × Nat × Nat) :=
  [(0, 1, 12), (0, 3, 10), (0, 4, 9), (0, 5, 8), (1, 5, 7), (2, 2, 9), (2, 4, 7), (3, 3, 7)
  , (3, 4, 6), (3, 5, 5), (4, 5, 4), (5, 2, 6), (5, 4, 4), (6, 3, 4), (6, 4, 3), (6, 5, 2)
  , (7, 5, 1), (8, 2, 3), (8, 4, 1), (9, 3, 1), (9, 4, 0), (11, 1, 1), (11, 2, 0)]

def bins13 : List Nat :=
  [0, 223, 375, 508, 701, 747, 758, 799, 877, 954, 974, 979, 1024, 1087, 1261
  , 1359, 1431, 1454, 1465, 1498, 1646, 1657, 1694, 1715, 1735, 1845, 1884, 1906, 1933, 2017
  , 2238, 2279, 2297, 2351, 2395, 2483, 2509, 2518, 2538, 2615, 2653, 2682, 2715, 2796, 2876
  , 2887, 2929, 2965, 2982, 2985, 3032, 3187, 3196, 3243, 3253, 3278, 3386, 3413, 3430, 3433
  , 3484, 3523, 3568, 3659, 3670, 3685, 3768, 3793, 3810, 3854, 3865, 3875, 3986, 4036, 4221
  , 4334, 4339, 4414, 4507, 4551, 4585, 4702, 4751, 4825, 4837, 4903, 4980, 5014, 5036, 5041
  , 5090, 5207, 5287, 5306, 5323, 5340, 5405, 5427, 5477, 5496, 5556, 5585, 5659, 5677, 5686
  , 5731, 5781, 5842, 5864, 5930, 5958, 5961, 6019, 6040, 6203, 6223, 6262, 6317, 6357, 6362
  , 6453, 6492, 6499, 6542, 6584, 6628, 6702, 6739, 6761, 6812, 6819, 6854, 6896, 6925, 6962
  , 6986, 7105, 7198, 7257, 7274, 7315, 7393, 7435, 7468, 7506, 7557, 7586, 7624, 7687, 7729
  , 7756, 7818, 7844, 7956, 8032, 8191]

def bins13Pack : List MaskPack :=
  [⟨0,0,0,0⟩, ⟨223,7,35434562593,38997605958407501643776⟩, ⟨375,7,1100619973665,38996454161737649750016⟩, ⟨508,7,1134979744768,38083600667195211776⟩
  , ⟨701,7,35218766464001,37817015428406698835968⟩, ⟨747,7,35219839156257,38960677567364044161024⟩, ⟨758,7,35219840173088,1217522299846713671680⟩, ⟨799,7,36283884799009,38997605922159051407360⟩
  , ⟨877,7,36284991046657,37816979433728900071424⟩, ⟨954,7,36318278090784,1181781698053889064960⟩, ⟨974,7,36319317230624,1218638066688754450432⟩, ⟨979,7,36319318245409,38959559548790909173760⟩
  , ⟨1024,1,1125899906842624,33554432⟩, ⟨1087,7,1125899941479457,38997607048023558324224⟩, ⟨1261,7,1125935373911041,37816979434793011773440⟩, ⟨1359,7,1127000492246049,38997569928545364344832⟩
  , ⟨1431,7,1127033779258401,38996453001752916000768⟩, ⟨1454,7,1127033811797024,1218639157403249016832⟩, ⟨1465,7,1127033812844545,37780121940292599283712⟩, ⟨1498,7,1127034853031968,1181780607337314123776⟩
  , ⟨1646,7,1161085386261536,1218639191454823481344⟩, ⟨1657,7,1161085387309057,37780121974344173748224⟩, ⟨1694,7,1161118639752224,1218674060267075141632⟩, ⟨1715,7,1161118673272865,38959560639472117743616⟩
  , ⟨1735,7,1161119712412705,38996417008106983129088⟩, ⟨1845,7,1162183825163265,37815862505836973654016⟩, ⟨1884,7,1162184865383424,38082473668884037632⟩, ⟨1906,7,1162184898904096,1180628810634176233472⟩
  , ⟨1933,7,1162218150331393,37816978273744166322176⟩, ⟨2017,7,1162219257593857,37778933025176419303424⟩, ⟨2238,7,36028831413339168,1218675186165875736576⟩, ⟨2279,7,36028832485999649,38996418134005783724032⟩
  , ⟨2297,7,36028832487079937,37780121975442579128320⟩, ⟨2351,7,36029896564180001,38997571019260866592768⟩, ⟨2395,7,36029897605414945,38960712469194931699712⟩, ⟨2483,7,36029930924933153,38959560639505371234304⟩
  , ⟨2509,7,36029931964105729,37816978308927432163328⟩, ⟨2518,7,36029931965121568,1217521173980093874176⟩, ⟨2538,7,36029931997659168,1181745704440169496576⟩, ⟨2615,7,36063981425656865,38996454126519992713216⟩
  , ⟨2653,7,36063982465876993,37817014336591653502976⟩, ⟨2682,7,36063982499430432,1181781732104390836224⟩, ⟨2715,7,36064015751872545,38960712435076785242112⟩, ⟨2796,7,36064016858121216,38047571836891299840⟩
  , ⟨2876,7,36065080937317376,38083564384386285568⟩, ⟨2887,7,36065081976423457,38996417007041798733824⟩, ⟨2929,7,36065082011025409,37778969052873894133760⟩, ⟨2965,7,36065115263468545,37815861381036545933312⟩
  , ⟨2982,7,36065115295974432,1217486235899683405824⟩, ⟨2985,7,36065115296006145,37780085911496621555712⟩, ⟨3032,7,36065116337242112,1188986620944056320⟩, ⟨3187,7,37154698034151457,38959560673555905511424⟩
  , ⟨3196,7,37154698034185216,38083599533358448640⟩, ⟨3243,7,37154731319132193,38960677532178632933376⟩, ⟨3253,7,37154731320148993,37815862506901052850176⟩, ⟨3278,7,37154732359320608,1218638066653355573248⟩
  , ⟨3386,7,37155796472070176,1181781696953338298368⟩, ⟨3413,7,37155797512225793,37815861415120366206976⟩, ⟨3430,7,37155797544731680,1217486269983503679488⟩, ⟨3433,7,37155797544763393,37780085945580441829376⟩
  , ⟨3484,7,37155830798255104,38082439582950883328⟩, ⟨3523,7,37155831870914593,38959523519992851070976⟩, ⟨3568,7,37155831905517568,37191015203864576⟩, ⟨3659,7,37189882371670049,38960676440364660293632⟩
  , ⟨3670,7,37189882372686880,1217521172847329804288⟩, ⟨3685,7,37189882405192705,37815826512189968089088⟩, ⟨3768,7,37189915692269568,1190077302152626176⟩, ⟨3793,7,37189916732424193,37778967928039172734976⟩
  , ⟨3810,7,37189916764930080,1180592782902310207488⟩, ⟨3854,7,37190980809557024,1218638030404905336832⟩, ⟨3865,7,37190980810604545,37780120813294255603712⟩, ⟨3875,7,37190980843077665,38959524609609947938816⟩
  , ⟨3986,7,37191015170310176,1180627650649409978368⟩, ⟨4036,7,37191016243004416,36893524466770903040⟩, ⟨4221,7,1152921505715225601,37817015462490485587968⟩, ⟨4334,7,1152921540073915424,1218639192553227845632⟩
  , ⟨4339,7,1152921540074930209,38959560674655382568960⟩, ⟨4414,7,1152922604153111584,1218675185100722831360⟩, ⟨4507,7,1152922638479294497,38960712435110070222848⟩, ⟨4551,7,1152922639551956001,38996417008140235603968⟩
  , ⟨4585,7,1152922639585542145,37780085946679918886912⟩, ⟨4702,7,1152956690053760032,1218674094351902081024⟩, ⟨4751,7,1152956723338708001,38997569894427184365568⟩, ⟨4825,7,1152956724413497345,37780120849543745011712⟩
  , ⟨4837,7,1152956724445971457,37815826513289445146624⟩, ⟨4903,7,1152957788524119073,38996418097757332471808⟩, ⟨4980,7,1152957789598909440,36930678064150511616⟩, ⟨5014,7,1152957822851351584,1217521138796794511360⟩
  , ⟨5036,7,1152957822883890176,38047536686877933568⟩, ⟨5041,7,1152957822884904961,37778969018789032656896⟩, ⟨5090,7,1152957823957598240,1180592782936635375616⟩, ⟨5207,7,1154047405588481057,38996453035803416756224⟩
  , ⟨5287,7,1154047438906983457,38996418098821444173824⟩, ⟨5306,7,1154047438908063776,1181781698018489171968⟩, ⟨5323,7,1154047439947202593,38960676441463097163776⟩, ⟨5340,7,1154047439948252160,38082474732962217984⟩
  , ⟨5405,7,1154048504026399745,37817014301440599949312⟩, ⟨5427,7,1154048504059920417,38959560638405892145152⟩, ⟨5477,7,1154048505132614657,37815826512223253069824⟩, ⟨5496,7,1154048505133694976,1190111420298067968⟩
  , ⟨5556,7,1154048538419659776,36930643978249863168⟩, ⟨5585,7,1154048539459846145,37778967928072457715712⟩, ⟨5659,7,1154082588886859809,38960712433977306152960⟩, ⟨5677,7,1154082588919366657,37816979398510201831424⟩
  , ⟨5686,7,1154082588920382496,1217522263562863542272⟩, ⟨5731,7,1154082589993074721,38959524644759959273472⟩, ⟨5781,7,1154082623246566401,37815861381002218733568⟩, ⟨5842,7,1154082624320307232,1180627685799421313024⟩
  , ⟨5864,7,1154082624352845824,1154083689504735232⟩, ⟨5930,7,1154083688430993440,1181745668157392060416⟩, ⟨5958,7,1154083689471149088,1217485144084669562880⟩, ⟨5961,7,1154083689471180801,37780084819681607712768⟩
  , ⟨6019,7,1154083722757144609,38959523484809551708160⟩, ⟨6040,7,1154083722758225920,1188951436604506112⟩, ⟨6203,7,1188950301660446753,38960713559876106747904⟩, ⟨6223,7,1188950302699586593,38997569928510972133376⟩
  , ⟨6262,7,1188950302734156832,1217522298746129383424⟩, ⟨6317,7,1188950336019137537,37816979399608607211520⟩, ⟨6357,7,1188950337060340737,37815861416185484574720⟩, ⟨6362,7,1188950337060372512,1181780607302921912320⟩
  , ⟨6453,7,1188951401172042753,37815862505835867439104⟩, ⟨6492,7,1188951402212262912,38082473667777822720⟩, ⟨6499,7,1188951402244735009,38959524644793212764160⟩, ⟨6542,7,1188951435497210912,1218638031503309701120⟩
  , ⟨6584,7,1188951435531812864,1190077335405101056⟩, ⟨6628,7,1188951436604474368,36894650365570482176⟩, ⟨6702,7,1188985486031488032,1218639156270418919424⟩, ⟨6739,7,1188985487072690209,38959559547657038888960⟩
  , ⟨6761,7,1188985487105228801,37780085945547122311168⟩, ⟨6812,7,1188985520358720512,38082439549631365120⟩, ⟨6819,7,1188985520391192609,38959524610675066306560⟩, ⟨6854,7,1188985521431381024,1217485145149788946432⟩
  , ⟨6896,7,1188985521465982976,37190981884346368⟩, ⟨6925,7,1188986585509561345,37816978272644622221312⟩, ⟨6962,7,1188986585544130592,1180628775449771671552⟩, ⟨6986,7,1188986586583302176,1181744577441824800768⟩
  , ⟨7105,7,1188986620943007745,37778931899276479987712⟩, ⟨7198,7,1190076201533735968,1218674059166490853376⟩, ⟨7257,7,1190076202607476737,37780120848443194245120⟩, ⟨7274,7,1190076202639982624,1181745703306331717632⟩
  , ⟨7315,7,1190076235893440545,38959559513571138240512⟩, ⟨7393,7,1190076236999688193,37778933025140986904576⟩, ⟨7435,7,1190077301044314145,38960676405213574234112⟩, ⟨7468,7,1190077301077869568,38047535586327166976⟩
  , ⟨7506,7,1190077302119071776,1180627684733196730368⟩, ⟨7557,7,1190077335404020737,37815825352238486814720⟩, ⟨7586,7,1190077335437574176,1180592747751224147968⟩, ⟨7624,7,1190077336477794304,1152957822884937728⟩
  , ⟨7687,7,1190111385904743457,38996416971823100493824⟩, ⟨7729,7,1190111385939345409,37778969017655195893760⟩, ⟨7756,7,1190111386978518016,38046444837506416640⟩, ⟨7818,7,1190111420264513568,1181744543322638155776⟩
  , ⟨7844,7,1190111420298036224,36894615147945951232⟩, ⟨7956,7,1190112485417419776,36929516979906183168⟩, ⟨8032,7,1190112486523666432,1161119747047424⟩, ⟨8191,13,1190112520884487201,38997607084342876602368⟩]

def S13 : Point 13 → Bool := inCellBinSet cells13 bins13

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 2000 in
theorem moser_n13_no_collinear_triple :
    ∀ x y z : Point 13, CollinearTriple x y z → S13 x = true → S13 y = true → S13 z = true → False := by
  intro x y z hcol hx hy hz
  exact cellBinSet_no_collinear_triple (cbits := 517151809121339396096000) (maxB := 5) (pack := bins13Pack)
    (by decide) rfl rfl rfl rfl (by decide) rfl hcol hx hy hz

set_option maxRecDepth 2000 in
theorem moser_n13_card : (allPoints 13).countP S13 = 615017 := by
  have h := card_inCellBinSet_fact (n := 13) cells13 bins13
    (by decide) (by decide) (by decide) (isSortedStrict_imp_nodup bins13 (by decide)) (by decide)
  exact h.trans rfl

-- ======================== n = 14 : 1,794,388 points (+176 over Polymath1 1,794,212) ========================
def cells14 : List (Nat × Nat × Nat) :=
  [(0, 1, 13), (0, 4, 10), (1, 1, 12), (1, 3, 10), (1, 5, 8), (2, 2, 10), (2, 4, 8), (2, 5, 7)
  , (2, 6, 6), (3, 6, 5), (4, 3, 7), (4, 5, 5), (5, 4, 5), (5, 5, 4), (5, 6, 3), (6, 6, 2)
  , (7, 3, 4), (7, 5, 2), (8, 4, 2), (8, 5, 1), (10, 2, 2), (10, 3, 1), (10, 4, 0), (12, 1, 1)
  , (13, 1, 0)]

def bins14 : List Nat :=
  [0, 5, 571, 574, 619, 622, 634, 683, 686, 698, 746, 811, 814, 826, 874
  , 938, 1025, 1028, 1029, 1039, 1047, 1053, 1063, 1069, 1077, 1095, 1101, 1109, 1125, 1159
  , 1165, 1173, 1189, 1221, 1287, 1293, 1301, 1317, 1349, 1413, 1543, 1549, 1557, 1573, 1594
  , 1605, 1642, 1669, 1706, 1797, 1834, 2603, 2606, 2618, 2666, 2730, 2858, 3036, 3079, 3085
  , 3093, 3109, 3141, 3205, 3333, 3571, 3589, 3626, 4651, 4654, 4666, 4714, 4778, 4906, 5084
  , 5127, 5133, 5141, 5157, 5189, 5253, 5381, 5619, 5637, 5674, 6620, 6643, 6698, 6876, 7004
  , 7068, 7116, 7124, 7128, 7173, 7411, 7539, 7603, 7635, 7651, 7665, 7666, 8747, 8750, 8762
  , 8810, 8874, 9002, 9180, 9223, 9229, 9237, 9253, 9285, 9349, 9477, 9715, 9733, 9770, 10716
  , 10739, 10794, 10972, 11100, 11164, 11212, 11220, 11224, 11269, 11507, 11635, 11699, 11731, 11747, 11761
  , 11762, 12764, 12787, 12842, 13020, 13148, 13212, 13260, 13268, 13272, 13317, 13555, 13683, 13747, 13779
  , 13795, 13809, 13810, 14556, 14579, 14684, 14707, 14748, 14771, 14796, 14803, 14819, 14833, 14834, 14940
  , 15004, 15052, 15060, 15064, 15132, 15180, 15188, 15192, 15244, 15252, 15256, 15300, 15304, 15475, 15539
  , 15571, 15587, 15601, 15602, 15667, 15699, 15715, 15729, 15730, 15763, 15779, 15793, 15794, 15811, 15825
  , 15826, 15841, 15842, 15856, 15859, 15863, 15867, 16371, 16383]

def bins14Pack : List MaskPack :=
  [⟨0,0,0,0⟩, ⟨5,2,1025,37815825351104580812800⟩, ⟨571,6,35184406724641,38960713559877179408384⟩, ⟨574,6,35184406725664,1218675185067436802048⟩
  , ⟨619,6,35185479417889,38960677566264532533248⟩, ⟨622,6,35185479418912,1218639191454789926912⟩, ⟨634,6,35185480466464,1181781732104389787648⟩, ⟨683,6,35218765414433,38960677532179672072192⟩
  , ⟨686,6,35218765415456,1218639157369929465856⟩, ⟨698,6,35218766463008,1181781698019529326592⟩, ⟨746,6,35219839156256,1181745704406882451456⟩, ⟨811,6,36283917303841,38960677531114520182784⟩
  , ⟨814,6,36283917304864,1218639156304777576448⟩, ⟨826,6,36283918352416,1181781696954377437184⟩, ⟨874,6,36284991045664,1181745703341730562048⟩, ⟨938,6,36318277042208,1181745669256870100992⟩
  , ⟨1025,2,1125899906842625,37778931862957195264000⟩, ⟨1028,2,1125899906843648,36893488147452657664⟩, ⟨1029,3,1125899906843649,37815825351104614367232⟩, ⟨1039,5,1125899906876449,38997569893326632517632⟩
  , ⟨1047,5,1125899907892257,38996453000619044634624⟩, ⟨1053,5,1125899907924993,37817014301406240178176⟩, ⟨1063,5,1125899940398113,38996418097721932513280⟩, ⟨1069,5,1125899940430849,37816979398509128056832⟩
  , ⟨1077,5,1125899941446657,37815862505801540173824⟩, ⟨1095,5,1125900980585505,38996417007006397759488⟩, ⟨1101,5,1125900980618241,37816978307793593303040⟩, ⟨1109,5,1125900981634049,37815861415086005420032⟩
  , ⟨1125,5,1125901014139905,37815826512188893298688⟩, ⟨1159,5,1125934266582049,38996416972921537298432⟩, ⟨1165,5,1125934266614785,37816978273708732841984⟩, ⟨1173,5,1125934267630593,37815861381001144958976⟩
  , ⟨1189,5,1125934300136449,37815826478104032837632⟩, ⟨1221,5,1125935340323841,37815825387388498083840⟩, ⟨1287,5,1126999418471457,38996416971856385409024⟩, ⟨1293,5,1126999418504193,37816978272643580952576⟩
  , ⟨1301,5,1126999419520001,37815861379935993069568⟩, ⟨1317,5,1126999452025857,37815826477038880948224⟩, ⟨1349,5,1127000492213249,37815825386323346194432⟩, ⟨1413,5,1127033778209793,37815825352238485733376⟩
  , ⟨1543,5,1161084278932513,38996416971823099412480⟩, ⟨1549,5,1161084278965249,37816978272610294956032⟩, ⟨1557,5,1161084279981057,37815861379902707073024⟩, ⟨1573,5,1161084312486913,37815826477005594951680⟩
  , ⟨1594,6,1161084313567264,1181781696920051253248⟩, ⟨1605,5,1161085352674305,37815825386290060197888⟩, ⟨1642,6,1161085386260512,1181745703307404378112⟩, ⟨1669,5,1161118638670849,37815825352205199736832⟩
  , ⟨1706,6,1161118672257056,1181745669222543917056⟩, ⟨1797,5,1162183790560257,37815825351140047847424⟩, ⟨1834,6,1162183824146464,1181745668157392027648⟩, ⟨2603,6,36063981424640033,38960677531080161492992⟩
  , ⟨2606,6,36063981424641056,1218639156270418886656⟩, ⟨2618,6,36063981425688608,1181781696920018747392⟩, ⟨2666,6,36063982498381856,1181745703307371872256⟩, ⟨2730,6,36064015784378400,1181745669222511411200⟩
  , ⟨2858,6,36065080936267808,1181745668157359521792⟩, ⟨3036,8,36065116337243136,38082474768363159552⟩, ⟨3079,5,37154696925807649,38996416971822026719232⟩, ⟨3085,5,37154696925840385,37816978272609222262784⟩
  , ⟨3093,5,37154696926856193,37815861379901634379776⟩, ⟨3109,5,37154696959362049,37815826477004522258432⟩, ⟨3141,5,37154697999549441,37815825386288987504640⟩, ⟨3205,5,37154731285545985,37815825352204127043584⟩
  , ⟨3333,5,37155796437435393,37815825351138975154176⟩, ⟨3571,9,37155831905517601,38959560674689776877568⟩, ⟨3589,5,37189881297896449,37815825351105689157632⟩, ⟨3626,6,37189881331482656,1181745668123033337856⟩
  , ⟨4651,6,1152956689012523041,38960677531080160477184⟩, ⟨4654,6,1152956689012524064,1218639156270417870848⟩, ⟨4666,6,1152956689013571616,1181781696920017731584⟩, ⟨4714,6,1152956690086264864,1181745703307370856448⟩
  , ⟨4778,6,1152956723372261408,1181745669222510395392⟩, ⟨4906,6,1152957788524150816,1181745668157358505984⟩, ⟨5084,8,1152957823925126144,38082474768362143744⟩, ⟨5127,5,1154047404513690657,38996416971822025703424⟩
  , ⟨5133,5,1154047404513723393,37816978272609221246976⟩, ⟨5141,5,1154047404514739201,37815861379901633363968⟩, ⟨5157,5,1154047404547245057,37815826477004521242624⟩, ⟨5189,5,1154047405587432449,37815825386288986488832⟩
  , ⟨5253,5,1154047438873428993,37815825352204126027776⟩, ⟨5381,5,1154048504025318401,37815825351138974138368⟩, ⟨5619,9,1154048539493400609,38959560674689775861760⟩, ⟨5637,5,1154082588885779457,37815825351105688141824⟩
  , ⟨5674,6,1154082588919365664,1181745668123032322048⟩, ⟨6620,8,1188951436572001280,38082474767289450496⟩, ⟨6643,9,1188951436605521953,38959560674689743355904⟩, ⟨6698,6,1188985486031487008,1181745668122999816192⟩
  , ⟨6876,8,1188985521432462336,38082474734003453952⟩, ⟨7004,8,1188986586584351744,38082473668851564544⟩, ⟨7068,8,1188986619870348288,38082439583991103488⟩, ⟨7116,8,1188986620943041536,38046445971344228352⟩
  , ⟨7124,8,1188986620944057344,36929553263756345344⟩, ⟨7128,8,1188986620944089088,1188986620944089088⟩, ⟨7173,5,1190076201532654593,37815825351104615448576⟩, ⟨7411,9,1190076237000736801,38959560674655417171968⟩
  , ⟨7539,9,1190077302152626209,38959560673590265282560⟩, ⟨7603,9,1190077335438622753,38959560639505404821504⟩, ⟨7635,9,1190077336478810145,38959559548789870067712⟩, ⟨7651,9,1190077336511316001,38959524645892757946368⟩
  , ⟨7665,9,1190077336512364545,37778969053972365606912⟩, ⟨7666,9,1190077336512364576,1180628811732615200768⟩, ⟨8747,6,36893523331824779297,38960677531080160445440⟩, ⟨8750,6,36893523331824780320,1218639156270417839104⟩
  , ⟨8762,6,36893523331825827872,1181781696920017699840⟩, ⟨8810,6,36893523332898521120,1181745703307370824704⟩, ⟨8874,6,36893523366184517664,1181745669222510363648⟩, ⟨9002,6,36893524431336407072,1181745668157358474240⟩
  , ⟨9180,8,36893524466737382400,38082474768362112000⟩, ⟨9223,5,36894614047325946913,38996416971822025671680⟩, ⟨9229,5,36894614047325979649,37816978272609221215232⟩, ⟨9237,5,36894614047326995457,37815861379901633332224⟩
  , ⟨9253,5,36894614047359501313,37815826477004521210880⟩, ⟨9285,5,36894614048399688705,37815825386288986457088⟩, ⟨9349,5,36894614081685685249,37815825352204125996032⟩, ⟨9477,5,36894615146837574657,37815825351138974106624⟩
  , ⟨9715,9,36894615182305656865,38959560674689775830016⟩, ⟨9733,5,36894649231698035713,37815825351105688110080⟩, ⟨9770,6,36894649231731621920,1181745668123032290304⟩, ⟨10716,8,36929518079384257536,38082474767289418752⟩
  , ⟨10739,9,36929518079417778209,38959560674689743324160⟩, ⟨10794,6,36929552128843743264,1181745668122999784448⟩, ⟨10972,8,36929552164244718592,38082474734003422208⟩, ⟨11100,8,36929553229396608000,38082473668851532800⟩
  , ⟨11164,8,36929553262682604544,38082439583991071744⟩, ⟨11212,8,36929553263755297792,38046445971344196608⟩, ⟨11220,8,36929553263756313600,36929553263756313600⟩, ⟨11224,8,36929553263756345344,1188986620944057344⟩
  , ⟨11269,5,36930642844344910849,37815825351104615416832⟩, ⟨11507,9,36930642879812993057,38959560674655417140224⟩, ⟨11635,9,36930643944964882465,38959560673590265250816⟩, ⟨11699,9,36930643978250879009,38959560639505404789760⟩
  , ⟨11731,9,36930643979291066401,38959559548789870035968⟩, ⟨11747,9,36930643979323572257,38959524645892757914624⟩, ⟨11761,9,36930643979324620801,37778969053972365575168⟩, ⟨11762,9,36930643979324620832,1180628811732615169024⟩
  , ⟨12764,8,38046410786972140544,38082474767288402944⟩, ⟨12787,9,38046410787005661217,38959560674689742308352⟩, ⟨12842,6,38046444836431626272,1181745668122998768640⟩, ⟨13020,8,38046444871832601600,38082474734002406400⟩
  , ⟨13148,8,38046445936984491008,38082473668850516992⟩, ⟨13212,8,38046445970270487552,38082439583990055936⟩, ⟨13260,8,38046445971343180800,38046445971343180800⟩, ⟨13268,8,38046445971344196608,36929553263755297792⟩
  , ⟨13272,8,38046445971344228352,1188986620943041536⟩, ⟨13317,5,38047535551932793857,37815825351104614401024⟩, ⟨13555,9,38047535587400876065,38959560674655416124416⟩, ⟨13683,9,38047536652552765473,38959560673590264235008⟩
  , ⟨13747,9,38047536685838762017,38959560639505403773952⟩, ⟨13779,9,38047536686878949409,38959559548789869020160⟩, ⟨13795,9,38047536686911455265,38959524645892756898816⟩, ⟨13809,9,38047536686912503809,37778969053972364559360⟩
  , ⟨13810,9,38047536686912503840,1180628811732614153216⟩, ⟨14556,8,38082438484479476736,38082474732929713152⟩, ⟨14579,9,38082438484512997409,38959560674655383618560⟩, ⟨14684,8,38082439549631366144,38082473667777823744⟩
  , ⟨14707,9,38082439549664886817,38959560673590231729152⟩, ⟨14748,8,38082439582917362688,38082439582917362688⟩, ⟨14771,9,38082439582950883361,38959560639505371268096⟩, ⟨14796,8,38082439583990055936,38046445970270487552⟩
  , ⟨14803,9,38082439583991070753,38959559548789836514304⟩, ⟨14819,9,38082439584023576609,38959524645892724392960⟩, ⟨14833,9,38082439584024625153,37778969053972332053504⟩, ⟨14834,9,38082439584024625184,1180628811732581647360⟩
  , ⟨14940,8,38082473634491827200,38082473634491827200⟩, ⟨15004,8,38082473667777823744,38082439549631366144⟩, ⟨15052,8,38082473668850516992,38046445936984491008⟩, ⟨15060,8,38082473668851532800,36929553229396608000⟩
  , ⟨15064,8,38082473668851564544,1188986586584351744⟩, ⟨15132,8,38082474732929713152,38082438484479476736⟩, ⟨15180,8,38082474734002406400,38046444871832601600⟩, ⟨15188,8,38082474734003422208,36929552164244718592⟩
  , ⟨15192,8,38082474734003453952,1188985521432462336⟩, ⟨15244,8,38082474767288402944,38046410786972140544⟩, ⟨15252,8,38082474767289418752,36929518079384257536⟩, ⟨15256,8,38082474767289450496,1188951436572001280⟩
  , ⟨15300,8,38082474768362112000,36893524466737382400⟩, ⟨15304,8,38082474768362143744,1152957823925126144⟩, ⟨15475,9,38083564350060101665,38959560673555905545216⟩, ⟨15539,9,38083564383346098209,38959560639471045084160⟩
  , ⟨15571,9,38083564384386285601,38959559548755510330368⟩, ⟨15587,9,38083564384418791457,38959524645858398209024⟩, ⟨15601,9,38083564384419840001,37778969053938005869568⟩, ⟨15602,9,38083564384419840032,1180628811698255463424⟩
  , ⟨15667,9,38083565448497987617,38959560638405893194752⟩, ⟨15699,9,38083565449538175009,38959559547690358440960⟩, ⟨15715,9,38083565449570680865,38959524644793246319616⟩, ⟨15729,9,38083565449571729409,37778969052872853980160⟩
  , ⟨15730,9,38083565449571729440,1180628810633103574016⟩, ⟨15763,9,38083565482824171553,38959559513605497979904⟩, ⟨15779,9,38083565482856677409,38959524610708385858560⟩, ⟨15793,9,38083565482857725953,37778969018787993519104⟩
  , ⟨15794,9,38083565482857725984,1180628776548243112960⟩, ⟨15811,9,38083565483896864801,38959523519992851104768⟩, ⟨15825,9,38083565483897913345,37778967928072458765312⟩, ⟨15826,9,38083565483897913376,1180627685832708359168⟩
  , ⟨15841,9,38083565483930419201,37778933025175346643968⟩, ⟨15842,9,38083565483930419232,1180592782935596237824⟩, ⟨15856,9,38083565483931467776,37191015203898368⟩, ⟨15859,11,38083565483931467809,38959560674689776911360⟩
  , ⟨15863,12,38083565483931468833,38996454162837196014592⟩, ⟨15867,12,38083565483931500577,38960713596194383758336⟩, ⟨16371,12,38083600668303556641,38959560674690850653184⟩, ⟨16383,14,38083600668303590433,38997607084342876603392⟩]

def S14 : Point 14 → Bool := inCellBinSet cells14 bins14

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4000 in
theorem moser_n14_no_collinear_triple :
    ∀ x y z : Point 14, CollinearTriple x y z → S14 x = true → S14 y = true → S14 z = true → False := by
  intro x y z hcol hx hy hz
  exact cellBinSet_no_collinear_triple (cbits := 133714072933415833312704954368) (maxB := 6) (pack := bins14Pack)
    (by decide) rfl rfl rfl rfl (by decide) rfl hcol hx hy hz

set_option maxRecDepth 4000 in
theorem moser_n14_card : (allPoints 14).countP S14 = 1794388 := by
  have h := card_inCellBinSet_fact (n := 14) cells14 bins14
    (by decide) (by decide) (by decide) (isSortedStrict_imp_nodup bins14 (by decide)) (by decide)
  exact h.trans rfl

-- ======================== n = 15 : 5,322,050 points (+254 over Polymath1 5,321,796) ========================
def cells15 : List (Nat × Nat × Nat) :=
  [(0, 1, 14), (0, 4, 11), (1, 1, 13), (1, 3, 11), (1, 5, 9), (2, 2, 11), (2, 4, 9), (2, 5, 8)
  , (2, 6, 7), (3, 6, 6), (4, 3, 8), (4, 5, 6), (5, 4, 6), (5, 5, 5), (5, 6, 4), (6, 6, 3)
  , (7, 3, 5), (7, 5, 3), (8, 4, 3), (8, 5, 2), (8, 6, 1), (10, 3, 2), (11, 2, 2), (11, 3, 1)
  , (11, 4, 0), (13, 1, 1), (14, 1, 0)]

def bins15 : List Nat :=
  [727, 1059, 1061, 1062, 1065, 1066, 1068, 1073, 1074, 1076, 1080, 1121, 1122, 1124, 1128
  , 1136, 1185, 1186, 1188, 1192, 1200, 1248, 1313, 1314, 1316, 1320, 1328, 1376, 1440, 1531
  , 1534, 1569, 1570, 1572, 1576, 1584, 1632, 1696, 1824, 2042, 2774, 3009, 3105, 3106, 3108
  , 3112, 3120, 3168, 3232, 3360, 3578, 3616, 4381, 4702, 4766, 4819, 4821, 4822, 4828, 4950
  , 5014, 5076, 5153, 5154, 5156, 5160, 5168, 5216, 5280, 5408, 5626, 5664, 6639, 6866, 6868
  , 7200, 7727, 7735, 7783, 7847, 7975, 8285, 8349, 8905, 8918, 9249, 9250, 9252, 9256, 9264
  , 9312, 9376, 9504, 9722, 9760, 10449, 10735, 11033, 11200, 11296, 11823, 11831, 11879, 11943, 12071
  , 12377, 12441, 12572, 12783, 13010, 13012, 13344, 13871, 13879, 13927, 13991, 14119, 14575, 14703, 14767
  , 14799, 14823, 14827, 14829, 14830, 14903, 15415, 15887, 15895, 15911, 15915, 15917, 15918, 15923, 15925
  , 15926, 15943, 15971, 15973, 15974, 16007, 16035, 16037, 16038, 16135, 16163, 16165, 16166, 17402, 17441
  , 17442, 17444, 17448, 17456, 17504, 17568, 17659, 17662, 17696, 17787, 17790, 17851, 17854, 17883, 17886
  , 17907, 17910, 17913, 17914, 17916, 17952, 18170, 18298, 18362, 18394, 18410, 18418, 18424, 18927, 19137
  , 19225, 19268, 19332, 19488, 19706, 19834, 19898, 19930, 19954, 19960, 20509, 20975, 21078, 21142, 21204
  , 21260, 21536, 21754, 21882, 21946, 21978, 22002, 22008, 22767, 22804, 22895, 22959, 22991, 23015, 23019
  , 23021, 23022, 23360, 23424, 24103, 25071, 25369, 25632, 25850, 25978, 26042, 26074, 26098, 26104, 26863
  , 26991, 27055, 27087, 27111, 27115, 27117, 27118, 27161, 27328, 27409, 27416, 28199, 28700, 28911, 29039
  , 29103, 29135, 29159, 29163, 29165, 29166, 30247, 30831, 30895, 30927, 30951, 30955, 30957, 30958, 31023
  , 31055, 31079, 31083, 31085, 31086, 31119, 31143, 31147, 31149, 31150, 31175, 31179, 31181, 31182, 31203
  , 31205, 31206, 31209, 31210, 31212, 31215, 31231, 31727, 32239, 32263, 32291, 32293, 32294, 32767]

def bins15Pack : List MaskPack :=
  [⟨727,7,35219806618657,38996453036903968538624⟩, ⟨1059,4,1125899940397089,38959524609574513410048⟩, ⟨1061,4,1125899940398081,37815826477004521209856⟩, ⟨1062,4,1125899940398112,1217486234764770803712⟩
  , ⟨1065,4,1125899940429825,37780085910361708953600⟩, ⟨1066,4,1125899940429856,1181745668121958547456⟩, ⟨1068,4,1125899940430848,38047535551966347264⟩, ⟨1073,4,1125899941445633,37778969017654121070592⟩
  , ⟨1074,4,1125899941445664,1180628775414370664448⟩, ⟨1076,4,1125899941446656,36930642844378464256⟩, ⟨1080,4,1125899941478400,1190076201566208000⟩, ⟨1121,4,1125901014138881,37778933024041474195456⟩
  , ⟨1122,4,1125901014138912,1180592781801723789312⟩, ⟨1124,4,1125901014139904,36894649231731589120⟩, ⟨1128,4,1125901014171648,1154082588919332864⟩, ⟨1136,4,1125901015187456,37189881331449856⟩
  , ⟨1185,4,1125934300135425,37778932989956613734400⟩, ⟨1186,4,1125934300135456,1180592747716863328256⟩, ⟨1188,4,1125934300136448,36894615146871128064⟩, ⟨1192,4,1125934300168192,1154048504058871808⟩
  , ⟨1200,4,1125934301184000,37155796470988800⟩, ⟨1248,4,1125935373877248,1162183824113664⟩, ⟨1313,4,1126999452024833,37778932988891461844992⟩, ⟨1314,4,1126999452024864,1180592746651711438848⟩
  , ⟨1316,4,1126999452025856,36894614081719238656⟩, ⟨1320,4,1126999452057600,1154047438906982400⟩, ⟨1328,4,1126999453073408,37154731319099392⟩, ⟨1376,4,1127000525766656,1161118672224256⟩
  , ⟨1440,4,1127033811763200,1127033811763200⟩, ⟨1531,9,1127034886586401,38960713596194382675968⟩, ⟨1534,9,1127034886587424,1218675221384640069632⟩, ⟨1569,4,1161084312485889,37778932988858175848448⟩
  , ⟨1570,4,1161084312485920,1180592746618425442304⟩, ⟨1572,4,1161084312486912,36894614048433242112⟩, ⟨1576,4,1161084312518656,1154047405620985856⟩, ⟨1584,4,1161084313534464,37154698033102848⟩
  , ⟨1632,4,1161085386227712,1161085386227712⟩, ⟨1696,4,1161118672224256,1127000525766656⟩, ⟨1824,4,1162183824113664,1125935373877248⟩, ⟨2042,9,1162219258675232,1181781733238294708224⟩
  , ⟨2774,7,36064016825582624,1217521173946807877632⟩, ⟨3009,6,36065116336160769,37778931899276479954944⟩, ⟨3105,4,37154696959361025,37778932988857103155200⟩, ⟨3106,4,37154696959361056,1180592746617352749056⟩
  , ⟨3108,4,37154696959362048,36894614047360548864⟩, ⟨3112,4,37154696959393792,1154047404548292608⟩, ⟨3120,4,37154696960409600,37154696960409600⟩, ⟨3168,4,37154698033102848,1161084313534464⟩
  , ⟨3232,4,37154731319099392,1126999453073408⟩, ⟨3360,4,37155796470988800,1125934301184000⟩, ⟨3578,9,37155831905550368,1181781733237222014976⟩, ⟨3616,4,37189881331449856,1125901015187456⟩
  , ⟨4381,6,1152922604119557121,37817014301440566394880⟩, ⟨4702,7,1152956690053760032,1218674094351902081024⟩, ⟨4766,7,1152956723339756576,1218674060267041619968⟩, ⟨4819,7,1152956724413464609,38959559548756549468160⟩
  , ⟨4821,7,1152956724413465601,37815861416186557267968⟩, ⟨4822,7,1152956724413465632,1217521173946806861824⟩, ⟨4828,7,1152956724413498368,38082474734002405376⟩, ⟨4950,7,1152957789565355040,1217521172881654972416⟩
  , ⟨5014,7,1152957822851351584,1217521138796794511360⟩, ⟨5076,7,1152957823925093376,36929553263755296768⟩, ⟨5153,4,1154047404547244033,37778932988857102139392⟩, ⟨5154,4,1154047404547244064,1180592746617351733248⟩
  , ⟨5156,4,1154047404547245056,36894614047359533056⟩, ⟨5160,4,1154047404547276800,1154047404547276800⟩, ⟨5168,4,1154047404548292608,37154696959393792⟩, ⟨5216,4,1154047405620985856,1161084312518656⟩
  , ⟨5280,4,1154047438906982400,1126999452057600⟩, ⟨5408,4,1154048504058871808,1125934300168192⟩, ⟨5626,9,1154048539493433376,1181781733237220999168⟩, ⟨5664,4,1154082588919332864,1125901014171648⟩
  , ⟨6639,10,1188951436604507169,38997571055544750342144⟩, ⟨6866,7,1188985521432428576,1180627685799388807168⟩, ⟨6868,7,1188985521432429568,36929553229396606976⟩, ⟨7200,4,1190076201566208000,1125899941478400⟩
  , ⟨7727,9,1190111385938330657,38997571019227614183424⟩, ⟨7735,9,1190111385939346465,38996454126520026300416⟩, ⟨7783,9,1190111387012039713,38996418132907379425280⟩, ⟨7847,9,1190111420298036257,38996418098822518964224⟩
  , ⟨7975,9,1190112485449925665,38996418097757367074816⟩, ⟨8285,6,36893488148493927425,37817014336590578713600⟩, ⟨8349,6,36893488181779923969,37817014302505718252544⟩, ⟨8905,6,36893523367224705025,37780084820746726016000⟩
  , ⟨8918,7,36893523367225721888,1217521173946806830080⟩, ⟨9249,4,36894614047359500289,37778932988857102107648⟩, ⟨9250,4,36894614047359500320,1180592746617351701504⟩, ⟨9252,4,36894614047359501312,36894614047359501312⟩
  , ⟨9256,4,36894614047359533056,1154047404547245056⟩, ⟨9264,4,36894614047360548864,37154696959362048⟩, ⟨9312,4,36894614048433242112,1161084312486912⟩, ⟨9376,4,36894614081719238656,1126999452025856⟩
  , ⟨9504,4,36894615146871128064,1125934300136448⟩, ⟨9722,9,36894615182305689632,1181781733237220967424⟩, ⟨9760,4,36894649231731589120,1125901014139904⟩, ⟨10449,6,36929516979872595969,37778967928038065439744⟩
  , ⟨10735,10,36929518079416763425,38997571055544750310400⟩, ⟨11033,7,36929553228322865153,37780120813294222050304⟩, ⟨11200,6,36929553263755264000,36319318246400⟩, ⟨11296,4,36930642844378464256,1125899941446656⟩
  , ⟨11823,9,36930678028750586913,38997571019227614151680⟩, ⟨11831,9,36930678028751602721,38996454126520026268672⟩, ⟨11879,9,36930678029824295969,38996418132907379393536⟩, ⟨11943,9,36930678063110292513,38996418098822518932480⟩
  , ⟨12071,9,36930679128262181921,38996418097757367043072⟩, ⟨12377,6,38046409653100773377,37780120848443159643136⟩, ⟨12441,6,38046409686386769921,37780120814358299182080⟩, ⟨12572,6,38046410751538660352,38082438483404686336⟩
  , ⟨12783,10,38046410787004646433,38997571055544749294592⟩, ⟨13010,7,38046444871832567840,1180627685799387759616⟩, ⟨13012,7,38046444871832568832,36929553229395559424⟩, ⟨13344,4,38047535551966347264,1125899940430848⟩
  , ⟨13871,9,38047570736338469921,38997571019227613135872⟩, ⟨13879,9,38047570736339485729,38996454126520025252864⟩, ⟨13927,9,38047570737412178977,38996418132907378377728⟩, ⟨13991,9,38047570770698175521,38996418098822517916672⟩
  , ⟨14119,9,38047571835850064929,38996418097757366027264⟩, ⟨14575,10,38082438484511982625,38997571055510390604800⟩, ⟨14703,10,38082439549663872033,38997571054445238715392⟩, ⟨14767,10,38082439582949868577,38997571020360378254336⟩
  , ⟨14799,10,38082439583990055969,38997569929644843500544⟩, ⟨14823,10,38082439584023577633,38996418134040143496192⟩, ⟨14827,10,38082439584023609377,38960677567397331239936⟩, ⟨14829,10,38082439584023610369,37816979434827339039744⟩
  , ⟨14830,10,38082439584023610400,1218639192587588633600⟩, ⟨14903,9,38082473633451607073,38996454126519992747008⟩, ⟨15415,9,38083564348986360865,38996454126518952559616⟩, ⟨15887,9,38083599533323879457,38997569893327707341824⟩
  , ⟨15895,9,38083599533324895265,38996453000620119458816⟩, ⟨15911,9,38083599533357401121,38996418097723007337472⟩, ⟨15915,9,38083599533357432865,38960677531080195081216⟩, ⟨15917,9,38083599533357433857,37816979398510202881024⟩
  , ⟨15918,9,38083599533357433888,1218639156270452474880⟩, ⟨15923,9,38083599533358448673,38959560638372607198208⟩, ⟨15925,9,38083599533358449665,37815862505802614998016⟩, ⟨15926,9,38083599533358449696,1217522263562864591872⟩
  , ⟨15943,9,38083599534397588513,38996417007007472583680⟩, ⟨15971,9,38083599534431141921,38959524644759960323072⟩, ⟨15973,9,38083599534431142913,37815826512189968122880⟩, ⟨15974,9,38083599534431142944,1217486269950217716736⟩
  , ⟨16007,9,38083599567683585057,38996416972922612122624⟩, ⟨16035,9,38083599567717138465,38959524610675099862016⟩, ⟨16037,9,38083599567717139457,37815826478105107661824⟩, ⟨16038,9,38083599567717139488,1217486235865357255680⟩
  , ⟨16135,9,38083600632835474465,38996416971857460233216⟩, ⟨16163,9,38083600632869027873,38959524609609947972608⟩, ⟨16165,9,38083600632869028865,37815826477039955772416⟩, ⟨16166,9,38083600632869028896,1217486234800205366272⟩
  , ⟨17402,9,1180591657036763136032,1181781733238261153824⟩, ⟨17441,4,1180592746617351700481,37778932988857102106656⟩, ⟨17442,4,1180592746617351700512,1180592746617351700512⟩, ⟨17444,4,1180592746617351701504,36894614047359500320⟩
  , ⟨17448,4,1180592746617351733248,1154047404547244064⟩, ⟨17456,4,1180592746617352749056,37154696959361056⟩, ⟨17504,4,1180592746618425442304,1161084312485920⟩, ⟨17568,4,1180592746651711438848,1126999452024864⟩
  , ⟨17659,9,1180592746652786262049,38960713596160022937632⟩, ⟨17662,9,1180592746652786263072,1218675221350280331296⟩, ⟨17696,4,1180592747716863328256,1125934300135456⟩, ⟨17787,9,1180592747717938151457,38960713595094871048224⟩
  , ⟨17790,9,1180592747717938152480,1218675220285128441888⟩, ⟨17851,9,1180592747751224148001,38960713561010010587168⟩, ⟨17854,9,1180592747751224149024,1218675186200267980832⟩, ⟨17883,9,1180592747752264335393,38960712470294475833376⟩
  , ⟨17886,9,1180592747752264336416,1218674095484733227040⟩, ⟨17907,9,1180592747752297857057,38959560674689775829024⟩, ⟨17910,9,1180592747752297858080,1217522299880033222688⟩, ⟨17913,9,1180592747752297889793,37780121975476971372576⟩
  , ⟨17914,9,1180592747752297889824,1181781733237220966432⟩, ⟨17916,9,1180592747752297890816,38083600667228766240⟩, ⟨17952,4,1180592781801723789312,1125901014138912⟩, ⟨18170,9,1180592781837158350880,1181781733203934969888⟩
  , ⟨18298,9,1180592782902310240288,1181781732138783080480⟩, ⟨18362,9,1180592782935596236832,1181781698053922619424⟩, ⟨18394,9,1180592782936636424224,1181780607338387865632⟩, ⟨18410,9,1180592782936668930080,1181745704441275744288⟩
  , ⟨18418,9,1180592782936669945888,1180628811733687861280⟩, ⟨18424,9,1180592782936669978624,1190112520883404832⟩, ⟨18927,10,1180627650649408963617,38997571055544750309408⟩, ⟨19137,6,1180627684734235836417,37778931899242120216608⟩
  , ⟨19225,7,1180627685798315065345,37780120813294222049312⟩, ⟨19268,6,1180627685799387726848,36893523367225720864⟩, ⟨19332,6,1180627685832673723392,36893489282365259808⟩, ⟨19488,4,1180628775414370664448,1125899941445664⟩
  , ⟨19706,9,1180628775449805226016,1181781733202862276640⟩, ⟨19834,9,1180628776514957115424,1181781732137710387232⟩, ⟨19898,9,1180628776548243111968,1181781698052849926176⟩, ⟨19930,9,1180628776549283299360,1181780607337315172384⟩
  , ⟨19954,9,1180628776549316821024,1180628811732615168032⟩, ⟨19960,9,1180628776549316853760,1190112519810711584⟩, ⟨20509,6,1181744542222019232769,37817014301406206656544⟩, ⟨20975,10,1181744543356996846625,38997571055544749293600⟩
  , ⟨21078,7,1181744577407465030688,1217521172847295234080⟩, ⟨21142,7,1181744577440751027232,1217521138762434773024⟩, ⟨21204,7,1181744577441824769024,36929553229395558432⟩, ⟨21260,6,1181744578505901900800,38046409687459463200⟩
  , ⟨21536,4,1181745668121958547456,1125899940429856⟩, ⟨21754,9,1181745668157393109024,1181781733202861260832⟩, ⟨21882,9,1181745669222544998432,1181781732137709371424⟩, ⟨21946,9,1181745669255830994976,1181781698052848910368⟩
  , ⟨21978,9,1181745669256871182368,1181780607337314156576⟩, ⟨22002,9,1181745669256904704032,1180628811732614152224⟩, ⟨22008,9,1181745669256904736768,1190112519809695776⟩, ⟨22767,10,1181780571054504182817,38997571055510390603808⟩
  , ⟨22804,6,1181780572118549791744,36929516978798886944⟩, ⟨22895,10,1181780572119656072225,38997571054445238714400⟩, ⟨22959,10,1181780572152942068769,38997571020360378253344⟩, ⟨22991,10,1181780572153982256161,38997569929644843499552⟩
  , ⟨23015,10,1181780572154015777825,38996418134040143495200⟩, ⟨23019,10,1181780572154015809569,38960677567397331238944⟩, ⟨23021,10,1181780572154015810561,37816979434827339038752⟩, ⟨23022,10,1181780572154015810592,1218639192587588632608⟩
  , ⟨23360,6,1181780607303994572800,35219806650400⟩, ⟨23424,6,1181780607337280569344,1134946189344⟩, ⟨24103,9,1181781732103349601313,38996418097723007336480⟩, ⟨25071,10,1217485109999809102881,38997571055544749261856⟩
  , ⟨25369,7,1217485145148715204609,37780120813294221001760⟩, ⟨25632,4,1217486234764770803712,1125899940398112⟩, ⟨25850,9,1217486234800205365280,1181781733202861229088⟩, ⟨25978,9,1217486235865357254688,1181781732137709339680⟩
  , ⟨26042,9,1217486235898643251232,1181781698052848878624⟩, ⟨26074,9,1217486235899683438624,1181780607337314124832⟩, ⟨26098,9,1217486235899716960288,1180628811732614120480⟩, ⟨26104,9,1217486235899716993024,1190112519809664032⟩
  , ⟨26863,10,1217521137697316439073,38997571055510390572064⟩, ⟨26991,10,1217521138762468328481,38997571054445238682656⟩, ⟨27055,10,1217521138795754325025,38997571020360378221600⟩, ⟨27087,10,1217521138796794512417,38997569929644843467808⟩
  , ⟨27111,10,1217521138796828034081,38996418134040143463456⟩, ⟨27115,10,1217521138796828065825,38960677567397331207200⟩, ⟨27117,10,1217521138796828066817,37816979434827339007008⟩, ⟨27118,10,1217521138796828066848,1218639192587588600864⟩
  , ⟨27161,7,1217521172846222540801,37780120813259862311968⟩, ⟨27328,6,1217521172881654939648,36284958508064⟩, ⟨27409,7,1217521173945734135809,37778967891789615203360⟩, ⟨27416,7,1217521173945734168576,1188950337060340768⟩
  , ⟨28199,9,1217522298746161857569,38996418097723007304736⟩, ⟨28700,6,1218638030369438336000,38082438449044948000⟩, ⟨28911,10,1218638030404904322081,38997571055510389556256⟩, ⟨29039,10,1218638031470056211489,38997571054445237666848⟩
  , ⟨29103,10,1218638031503342208033,38997571020360377205792⟩, ⟨29135,10,1218638031504382395425,38997569929644842452000⟩, ⟨29159,10,1218638031504415917089,38996418134040142447648⟩, ⟨29163,10,1218638031504415948833,38960677567397330191392⟩
  , ⟨29165,10,1218638031504415949825,37816979434827337991200⟩, ⟨29166,10,1218638031504415949856,1218639192587587585056⟩, ⟨30247,9,1218639191453749740577,38996418097723006288928⟩, ⟨30831,10,1218674059167563547681,38997571054410878977056⟩
  , ⟨30895,10,1218674059200849544225,38997571020326018516000⟩, ⟨30927,10,1218674059201889731617,38997569929610483762208⟩, ⟨30951,10,1218674059201923253281,38996418134005783757856⟩, ⟨30955,10,1218674059201923285025,38960677567362971501600⟩
  , ⟨30957,10,1218674059201923286017,37816979434792979301408⟩, ⟨30958,10,1218674059201923286048,1218639192553228895264⟩, ⟨31023,10,1218674060266001433633,38997571019260866626592⟩, ⟨31055,10,1218674060267041621025,38997569928545331872800⟩
  , ⟨31079,10,1218674060267075142689,38996418132940631868448⟩, ⟨31083,10,1218674060267075174433,38960677566297819612192⟩, ⟨31085,10,1218674060267075175425,37816979433727827412000⟩, ⟨31086,10,1218674060267075175456,1218639191488077005856⟩
  , ⟨31119,10,1218674060300327617569,38997569894460471411744⟩, ⟨31143,10,1218674060300361139233,38996418098855771407392⟩, ⟨31147,10,1218674060300361170977,38960677532212959151136⟩, ⟨31149,10,1218674060300361171969,37816979399642966950944⟩
  , ⟨31150,10,1218674060300361172000,1218639157403216544800⟩, ⟨31175,10,1218674060301401326625,38996417008140236653600⟩, ⟨31179,10,1218674060301401358369,38960676441497424397344⟩, ⟨31181,10,1218674060301401359361,37816978308927432197152⟩
  , ⟨31182,10,1218674060301401359392,1218638066687681791008⟩, ⟨31203,10,1218674060301434880033,38959524645892724392992⟩, ⟨31205,10,1218674060301434881025,37815826513322732192800⟩, ⟨31206,10,1218674060301434881056,1217486271082981786656⟩
  , ⟨31209,10,1218674060301434912769,37780085946679919936544⟩, ⟨31210,10,1218674060301434912800,1181745704440169530400⟩, ⟨31212,10,1218674060301434913792,38047571870177330208⟩, ⟨31215,12,1218674060301434913825,38997571055544750343200⟩
  , ⟨31231,13,1218674060301435962401,38997607084341769307168⟩, ⟨31727,13,1218674095485807002657,38997571055545824085024⟩, ⟨32239,13,1218675186201341756449,38997571055544783897632⟩, ⟨32263,9,1218675220250735150113,38996416971823100494880⟩
  , ⟨32291,9,1218675220250768703521,38959524609575588234272⟩, ⟨32293,9,1218675220250768704513,37815826477005596034080⟩, ⟨32294,9,1218675220250768704544,1217486234765845627936⟩, ⟨32767,15,1218675221385714893857,38997607084342876603424⟩]

def S15 : Point 15 → Bool := inCellBinSet cells15 bins15

set_option maxHeartbeats 12000000 in
set_option maxRecDepth 4000 in
theorem moser_n15_no_collinear_triple :
    ∀ x y z : Point 15, CollinearTriple x y z → S15 x = true → S15 y = true → S15 z = true → False := by
  intro x y z hcol hx hy hz
  exact cellBinSet_no_collinear_triple (cbits := 17272798495698544379837213245440) (maxB := 6) (pack := bins15Pack)
    (by decide) rfl rfl rfl rfl (by decide) rfl hcol hx hy hz

set_option maxRecDepth 4000 in
theorem moser_n15_card : (allPoints 15).countP S15 = 5322050 := by
  have h := card_inCellBinSet_fact (n := 15) cells15 bins15
    (by decide) (by decide) (by decide) (isSortedStrict_imp_nodup bins15 (by decide)) (by decide)
  exact h.trans rfl

-- ======================== n = 16 : 15,455,606 points (+350 over Polymath1 15,455,256) ========================
def cells16 : List (Nat × Nat × Nat) :=
  [(0, 1, 15), (0, 4, 12), (1, 1, 14), (1, 3, 12), (1, 6, 9), (2, 2, 12), (2, 3, 11), (2, 5, 9)
  , (3, 4, 9), (3, 5, 8), (3, 6, 7), (4, 6, 6), (5, 3, 8), (5, 5, 6), (6, 4, 6), (6, 5, 5)
  , (6, 6, 4), (7, 6, 3), (8, 3, 5), (8, 5, 3), (9, 4, 3), (9, 5, 2), (9, 6, 1), (11, 3, 2)
  , (12, 2, 2), (12, 3, 1), (12, 4, 0), (14, 1, 1), (15, 1, 0)]

def bins16 : List Nat :=
  [0, 1651, 1654, 1658, 1778, 1906, 2675, 2678, 2682, 2802, 2930, 3187, 3190, 3194, 3314
  , 3442, 3635, 3638, 3642, 3667, 3670, 3674, 3683, 3686, 3690, 3697, 3698, 3700, 3704, 3762
  , 3794, 3810, 3824, 3890, 3922, 3938, 3952, 4095, 4416, 4423, 4429, 4430, 4437, 4438, 4444
  , 4453, 4454, 4460, 4468, 4549, 4550, 4556, 4564, 4580, 4933, 4934, 4940, 4948, 4964, 5060
  , 5445, 5446, 5452, 5460, 5476, 5572, 5746, 5956, 6469, 6470, 6476, 6484, 6500, 6596, 6770
  , 6980, 7282, 7492, 7730, 7762, 7778, 7792, 8495, 8509, 8621, 9005, 9517, 9842, 10239, 10541
  , 10866, 11263, 11378, 11775, 11826, 11858, 11874, 11888, 12031, 12159, 12223, 12255, 12271, 12279, 12283
  , 12285, 12286, 12613, 12614, 12620, 12628, 12644, 12740, 13124, 13636, 14660, 17435, 17451, 17465, 17547
  , 17561, 17577, 17931, 17945, 17961, 18034, 18057, 19058, 19467, 19481, 19497, 19570, 19593, 19977, 20018
  , 20050, 20066, 20080, 20805, 20806, 20812, 20820, 20836, 20932, 21316, 21828, 22423, 22453, 22852, 23447
  , 23453, 23477, 23959, 23989, 24455, 24469, 24476, 24485, 24877, 25611, 25625, 25737, 26121, 27657, 28996
  , 30613, 31395, 31398, 31402, 31637, 31650, 32149, 32405, 32533, 32645, 32657, 32660, 33071, 33085, 33197
  , 33581, 34093, 34418, 34815, 35117, 35442, 35839, 35954, 36351, 36402, 36434, 36450, 36464, 36607, 36735
  , 36799, 36831, 36847, 36855, 36859, 36861, 36862, 37189, 37190, 37196, 37204, 37220, 37316, 37700, 38212
  , 39236, 41007, 41021, 41069, 41133, 41231, 41245, 41255, 41259, 41261, 41262, 41269, 41273, 41276, 41321
  , 41357, 41381, 41385, 41388, 41517, 41741, 41765, 41769, 41772, 41983, 42029, 42253, 42277, 42281, 42284
  , 42495, 42751, 42879, 42943, 42975, 42991, 42999, 43003, 43005, 43006, 43053, 43277, 43301, 43305, 43308
  , 43519, 43775, 43903, 43967, 43999, 44015, 44023, 44027, 44029, 44030, 44287, 44415, 44479, 44511, 44527
  , 44535, 44539, 44541, 44542, 44671, 44735, 44767, 44783, 44791, 44795, 44797, 44798, 44863, 44895, 44911
  , 44919, 44923, 44925, 44926, 44959, 44975, 44983, 44987, 44989, 44990, 45007, 45015, 45019, 45021, 45022
  , 45031, 45035, 45037, 45038, 45043, 45045, 45046, 45049, 45050, 45052, 45101, 45353, 45380, 49453, 50187
  , 50201, 50313, 50697, 52233, 53572, 55189, 55971, 55974, 55978, 56213, 56226, 56725, 56981, 57109, 57221
  , 57233, 57236, 57389, 57613, 57637, 57641, 57644, 61659, 61662, 61914, 62043, 62046, 62115, 62118, 62122
  , 62130, 62178, 62298, 62370, 62558, 62682, 62810, 63138, 63579, 63582, 63651, 63654, 63658, 63666, 63714
  , 63834, 63906, 64035, 64038, 64042, 64131, 64134, 64138, 64146, 64161, 64162, 64164, 64168, 64176, 64194
  , 64224, 64290, 64386, 64416, 64674, 65154, 65184]

def bins16Pack : List MaskPack :=
  [⟨0,0,0,0⟩, ⟨1651,7,1161085387276321,38959560673556978204672⟩, ⟨1654,7,1161085387277344,1217522298747235598336⟩, ⟨1658,7,1161085387309088,1181781732104423342080⟩
  , ⟨1778,7,1161119747014688,1180628811699328122880⟩, ⟨1906,7,1162184898904096,1180628810634176233472⟩, ⟨2675,7,36063982499397665,38959560673556945698816⟩, ⟨2678,7,36063982499398688,1217522298747203092480⟩
  , ⟨2682,7,36063982499430432,1181781732104390836224⟩, ⟨2802,7,36064016859136032,1180628811699295617024⟩, ⟨2930,7,36065082011025440,1180628810634143727616⟩, ⟨3187,7,37154698034151457,38959560673555905511424⟩
  , ⟨3190,7,37154698034152480,1217522298746162905088⟩, ⟨3194,7,37154698034184224,1181781732103350648832⟩, ⟨3314,7,37154732393889824,1180628811698255429632⟩, ⟨3442,7,37155797545779232,1180628810633103540224⟩
  , ⟨3635,7,37189881332498465,38959560638372607164416⟩, ⟨3638,7,37189881332499488,1217522263562864558080⟩, ⟨3642,7,37189881332531232,1181781696920052301824⟩, ⟨3667,7,37189882372685857,38959559547657072410624⟩
  , ⟨3670,7,37189882372686880,1217521172847329804288⟩, ⟨3674,7,37189882372718624,1181780606204517548032⟩, ⟨3683,7,37189882405191713,38959524644759960289280⟩, ⟨3686,7,37189882405192736,1217486269950217682944⟩
  , ⟨3690,7,37189882405224480,1181745703307405426688⟩, ⟨3697,7,37189882406240257,37778969052839567949824⟩, ⟨3698,7,37189882406240288,1180628810599817543680⟩, ⟨3700,7,37189882406241280,36930678029825343488⟩
  , ⟨3704,7,37189882406273024,1190111387013087232⟩, ⟨3762,7,37189915692236832,1180628776514957082624⟩, ⟨3794,7,37189916732424224,1180627685799422328832⟩, ⟨3810,7,37189916764930080,1180592782902310207488⟩
  , ⟨3824,7,37189916765978624,37190981917868032⟩, ⟨3890,7,37190980844126240,1180628775449805193216⟩, ⟨3922,7,37190981884313632,1180627684734270439424⟩, ⟨3938,7,37190981916819488,1180592781837158318080⟩
  , ⟨3952,7,37190981917868032,37189916765978624⟩, ⟨4095,12,37191016277640225,38997607084342876569600⟩, ⟨4416,3,1152922605192216576,35218731859968⟩, ⟨4423,6,1152922605192217633,38996417007040723976192⟩
  , ⟨4429,6,1152922605192250369,37816978307827919519744⟩, ⟨4430,6,1152922605192250400,1218638065588169113600⟩, ⟨4437,6,1152922605193266177,37815861415120331636736⟩, ⟨4438,6,1152922605193266208,1217521172880581230592⟩
  , ⟨4444,6,1152922605193298944,38082473667776774144⟩, ⟨4453,6,1152922605225772033,37815826512223219515392⟩, ⟨4454,6,1152922605225772064,1217486269983469109248⟩, ⟨4460,6,1152922605225804800,38047570770664652800⟩
  , ⟨4468,6,1152922605226820608,36930678063076769792⟩, ⟨4549,6,1152922639551955969,37815825387422824300544⟩, ⟨4550,6,1152922639551956000,1217485145183073894400⟩, ⟨4556,6,1152922639551988736,38046445970269437952⟩
  , ⟨4564,6,1152922639553004544,36929553262681554944⟩, ⟨4580,6,1152922639585510400,36894650365569433600⟩, ⟨4933,6,1152957789564306433,37815825386324386414592⟩, ⟨4934,6,1152957789564306464,1217485144084636008448⟩
  , ⟨4940,6,1152957789564339200,38046444871831552000⟩, ⟨4948,6,1152957789565355008,36929552164243668992⟩, ⟨4964,6,1152957789597860864,36894649267131547648⟩, ⟨5060,6,1152957823924044800,36893524466736332800⟩
  , ⟨5445,6,1154048505099060225,37815825386323346227200⟩, ⟨5446,6,1154048505099060256,1217485144083595821056⟩, ⟨5452,6,1154048505099092992,38046444870791364608⟩, ⟨5460,6,1154048505100108800,36929552163203481600⟩
  , ⟨5476,6,1154048505132614656,36894649266091360256⟩, ⟨5572,6,1154048539458798592,36893524465696145408⟩, ⟨5746,7,1154082589994123296,1180628810599816527872⟩, ⟨5956,6,1154083689471149056,36893523367258259456⟩
  , ⟨6469,6,1188951402211181569,37815825386323313721344⟩, ⟨6470,6,1188951402211181600,1217485144083563315200⟩, ⟨6476,6,1188951402211214336,38046444870758858752⟩, ⟨6484,6,1188951402212230144,36929552163170975744⟩
  , ⟨6500,6,1188951402244736000,36894649266058854400⟩, ⟨6596,6,1188951436570919936,36893524465663639552⟩, ⟨6770,7,1188985487106244640,1180628810599784022016⟩, ⟨6980,6,1188986586583270400,36893523367225753600⟩
  , ⟨7282,7,1190076202640998432,1180628810598743834624⟩, ⟨7492,6,1190077302118024192,36893523366185566208⟩, ⟨7730,7,1190111385939345440,1180628775415445487616⟩, ⟨7762,7,1190111386979532832,1180627684699910733824⟩
  , ⟨7778,7,1190111387012038688,1180592781802798612480⟩, ⟨7792,7,1190111387013087232,37189882406273024⟩, ⟨8495,7,36893489246964319265,38997571019260865545216⟩, ⟨8509,7,36893489246965367809,37817015427340473205760⟩
  , ⟨8621,7,36893489281324057601,37816979399642965869568⟩, ⟨9005,7,36893524431336408065,37816979398544527983616⟩, ⟨9517,7,36894615146871161857,37816979398543487796224⟩, ⟨9842,7,36894649232806379552,1180628810599816496128⟩
  , ⟨10239,12,36894650366677779489,38997607084342875522048⟩, ⟨10541,7,36929518043983283201,37816979398543455290368⟩, ⟨10866,7,36929552129918500896,1180628810599783990272⟩, ⟨11263,12,36929553263789900833,38997607084342843016192⟩
  , ⟨11378,7,36930642845453254688,1180628810598743802880⟩, ⟨11775,12,36930643979324654625,38997607084341802828800⟩, ⟨11826,7,36930678028751601696,1180628775415445455872⟩, ⟨11858,7,36930678029791789088,1180627684699910702080⟩
  , ⟨11874,7,36930678029824294944,1180592781802798580736⟩, ⟨11888,7,36930678029825343488,37189882406241280⟩, ⟨12031,12,36930678064185115681,38997607084308516832256⟩, ⟨12159,12,36930679129337005089,38997607083243364942848⟩
  , ⟨12223,12,36930679162623001633,38997607049158504481792⟩, ⟨12255,12,36930679163663189025,38997605958442969728000⟩, ⟨12271,12,36930679163695694881,38997571055545857606656⟩, ⟨12279,12,36930679163696710689,38996454162838269723648⟩
  , ⟨12283,12,36930679163696742433,38960713596195457467392⟩, ⟨12285,12,36930679163696743425,37817015463625465267200⟩, ⟨12286,12,36930679163696743456,1218675221385714861056⟩, ⟨12613,6,38046410752611320833,37815825386323312673792⟩
  , ⟨12614,6,38046410752611320864,1217485144083562267648⟩, ⟨12620,6,38046410752611353600,38046444870757811200⟩, ⟨12628,6,38046410752612369408,36929552163169928192⟩, ⟨12644,6,38046410752644875264,36894649266057806848⟩
  , ⟨12740,6,38046410786971059200,36893524465662592000⟩, ⟨13124,6,38046445936983409664,36893523367224706048⟩, ⟨13636,6,38047536652518163456,36893523366184518656⟩, ⟨14660,6,38082439549630284800,36893523366152012800⟩
  , ⟨17435,6,1180592746617319227425,38960712433976232378400⟩, ⟨17451,6,1180592746617351733281,38960677531079120257056⟩, ⟨17465,6,1180592746617352781825,37780121939158727917600⟩, ⟨17547,6,1180592746651677917217,38960676406278725042208⟩
  , ⟨17561,6,1180592746651678965761,37780120814358332702752⟩, ⟨17577,6,1180592746651711471617,37780085911461220581408⟩, ⟨17931,6,1180592781801690267681,38960676405180287156256⟩, ⟨17945,6,1180592781801691316225,37780120813259894816800⟩
  , ⟨17961,6,1180592781801723822081,37780085910362782695456⟩, ⟨18034,7,1180592781802798579744,1180628810599816495136⟩, ⟨18057,6,1180592781836050006017,37780084785562387480608⟩, ⟨19058,7,1180627684699910701088,1180628810599783989280⟩
  , ⟨19467,6,1180628775414337142817,38960676405179214463008⟩, ⟨19481,6,1180628775414338191361,37780120813258822123552⟩, ⟨19497,6,1180628775414370697217,37780085910361710002208⟩, ⟨19570,7,1180628775415445454880,1180628810598743801888⟩
  , ⟨19593,6,1180628775448696881153,37780084785561314787360⟩, ⟨19977,6,1180628810598709231617,37780084784462876901408⟩, ⟨20018,7,1180628810598743801888,1180628775415445454880⟩, ⟨20050,7,1180628810599783989280,1180627684699910701088⟩
  , ⟨20066,7,1180628810599816495136,1180592781802798579744⟩, ⟨20080,7,1180628810599817543680,37189882406240288⟩, ⟨20805,6,1181744543322603521025,37815825386323312672800⟩, ⟨20806,6,1181744543322603521056,1217485144083562266656⟩
  , ⟨20812,6,1181744543322603553792,38046444870757810208⟩, ⟨20820,6,1181744543322604569600,36929552163169927200⟩, ⟨20836,6,1181744543322637075456,36894649266057805856⟩, ⟨20932,6,1181744543356963259392,36893524465662591008⟩
  , ⟨21316,6,1181744578506975609856,36893523367224705056⟩, ⟨21828,6,1181745669222510363648,36893523366184517664⟩, ⟨22423,10,1181745704440169497633,38996453001753989775392⟩, ⟨22453,10,1181745704440203052033,37815862506936485314592⟩
  , ⟨22852,6,1181780572119622484992,36893523366152011808⟩, ⟨23447,10,1181780607337281618977,38996453001753957269536⟩, ⟨23453,10,1181780607337281651713,37817014302541152813088⟩, ⟨23477,10,1181780607337315173377,37815862506936452808736⟩
  , ⟨23959,10,1181781698052816372769,38996453001752917082144⟩, ⟨23989,10,1181781698052849927169,37815862506935412621344⟩, ⟨24455,10,1181781733237187413025,38996416972956971860000⟩, ⟨24469,10,1181781733237188461569,37815861381036579520544⟩
  , ⟨24476,10,1181781733237188494336,38082439584024657952⟩, ⟨24485,10,1181781733237220967425,37815826478139467399200⟩, ⟨24877,7,1217485109964375622657,37816979398543454241824⟩, ⟨25611,6,1217486234764737282081,38960676405179213415456⟩
  , ⟨25625,6,1217486234764738330625,37780120813258821076000⟩, ⟨25737,6,1217486234799097020417,37780084785561313739808⟩, ⟨26121,6,1217486269949109370881,37780084784462875853856⟩, ⟨27657,6,1217522263561756246017,37780084784461803160608⟩
  , ⟨28996,6,1218638031470022624256,36893523366150964256⟩, ⟨30613,10,1218639192587588600833,37815861381036578472992⟩, ⟨31395,9,1218674094385221599265,38959524610675066307616⟩, ⟨31398,9,1218674094385221600288,1217486235865323701280⟩
  , ⟨31402,9,1218674094385221632032,1181745669222511445024⟩, ⟨31637,10,1218674095484700722177,37815861381036545967136⟩, ⟨31650,9,1218674095484733227040,1180592747752264336416⟩, ⟨32149,10,1218675186200235475969,37815861381035505779744⟩
  , ⟨32405,10,1218675220285095937025,37815861381002219783200⟩, ⟨32533,10,1218675221350247826433,37815861379937067893792⟩, ⟨32645,10,1218675221384606516225,37815825352239560557600⟩, ⟨32657,10,1218675221384607563777,37778967892889160418336⟩
  , ⟨32660,10,1218675221384607564800,36929518079417812000⟩, ⟨33071,7,37778931864056706925601,38997571019260865544193⟩, ⟨33085,7,37778931864056707974145,37817015427340473204737⟩, ⟨33197,7,37778931864091066663937,37816979399642965868545⟩
  , ⟨33581,7,37778931899241079014401,37816979398544527982593⟩, ⟨34093,7,37778932989956613768193,37816979398543487795201⟩, ⟨34418,7,37778933024042548985888,1180628810599816495105⟩, ⟨34815,12,37778933025176420385825,38997607084342875521025⟩
  , ⟨35117,7,37778967892853725889537,37816979398543455289345⟩, ⟨35442,7,37778967926939661107232,1180628810599783989249⟩, ⟨35839,12,37778967928073532507169,38997607084342843015169⟩, ⟨35954,7,37778969017655195861024,1180628810598743801857⟩
  , ⟨36351,12,37778969018789067260961,38997607084341802827777⟩, ⟨36402,7,37778969052838494208032,1180628775415445454849⟩, ⟨36434,7,37778969052839534395424,1180627684699910701057⟩, ⟨36450,7,37778969052839566901280,1180592781802798579713⟩
  , ⟨36464,7,37778969052839567949824,37189882406240257⟩, ⟨36607,12,37778969052873927722017,38997607084308516831233⟩, ⟨36735,12,37778969053939079611425,38997607083243364941825⟩, ⟨36799,12,37778969053972365607969,38997607049158504480769⟩
  , ⟨36831,12,37778969053973405795361,38997605958442969726977⟩, ⟨36847,12,37778969053973438301217,38997571055545857605633⟩, ⟨36855,12,37778969053973439317025,38996454162838269722625⟩, ⟨36859,12,37778969053973439348769,38960713596195457466369⟩
  , ⟨36861,12,37778969053973439349761,37817015463625465266177⟩, ⟨36862,12,37778969053973439349792,1218675221385714860033⟩, ⟨37189,6,37780084785562353927169,37815825386323312672769⟩, ⟨37190,6,37780084785562353927200,1217485144083562266625⟩
  , ⟨37196,6,37780084785562353959936,38046444870757810177⟩, ⟨37204,6,37780084785562354975744,36929552163169927169⟩, ⟨37220,6,37780084785562387481600,36894649266057805825⟩, ⟨37316,6,37780084785596713665536,36893524465662590977⟩
  , ⟨37700,6,37780084820746726016000,36893523367224705025⟩, ⟨38212,6,37780085911462260769792,36893523366184517633⟩, ⟨39236,6,37780120814359372891136,36893523366152011777⟩, ⟨41007,7,37815825351104614401057,38997571019226505806849⟩
  , ⟨41021,7,37815825351104615449601,37817015427306113467393⟩, ⟨41069,7,37815825351105688142849,37816979433693466592257⟩, ⟨41133,7,37815825351138974139393,37816979399608606131201⟩, ⟨41231,7,37815825352204092474401,38997569893360958702593⟩
  , ⟨41245,7,37815825352204093522945,37817014301440566363137⟩, ⟨41255,7,37815825352204125996065,38996418097756258698241⟩, ⟨41259,7,37815825352204126027809,38960677531113446441985⟩, ⟨41261,7,37815825352204126028801,37816979398543454241793⟩
  , ⟨41262,7,37815825352204126028832,1218639156303703835649⟩, ⟨41269,7,37815825352204127044609,37815862505835866358785⟩, ⟨41273,7,37815825352204127076353,37780121939193054102529⟩, ⟨41276,7,37815825352204127077376,38083564383311496193⟩
  , ⟨41321,7,37815825352205199769601,37780085945580407227393⟩, ⟨41357,7,37815825352238452212737,37816978273743059026945⟩, ⟨41381,7,37815825352238485734401,37815826478138359022593⟩, ⟨41385,7,37815825352238485766145,37780085911495546766337⟩
  , ⟨41388,7,37815825352238485767168,38047536685804160001⟩, ⟨41517,7,37815825386288986489857,37816979398510168245249⟩, ⟨41741,7,37815825387388464563201,37816978272644621140993⟩, ⟨41765,7,37815825387388498084865,37815826477039921136641⟩
  , ⟨41769,7,37815825387388498116609,37780085910397108880385⟩, ⟨41772,7,37815825387388498117632,38047535587366274049⟩, ⟨41983,12,37815825387423932646433,38997607084342841967617⟩, ⟨42029,7,37815826477004521243649,37816979398509128057857⟩
  , ⟨42253,7,37815826478103999316993,37816978272643580953601⟩, ⟨42277,7,37815826478104032838657,37815826477038880949249⟩, ⟨42281,7,37815826478104032870401,37780085910396068692993⟩, ⟨42284,7,37815826478104032871424,38047535586326086657⟩
  , ⟨42495,12,37815826478139467400225,38997607084341801780225⟩, ⟨42751,12,37815826512224327861281,38997607084308515783681⟩, ⟨42879,12,37815826513289479750689,38997607083243363894273⟩, ⟨42943,12,37815826513322765747233,38997607049158503433217⟩
  , ⟨42975,12,37815826513323805934625,38997605958442968679425⟩, ⟨42991,12,37815826513323838440481,38997571055545856558081⟩, ⟨42999,12,37815826513323839456289,38996454162838268675073⟩, ⟨43003,12,37815826513323839488033,38960713596195456418817⟩
  , ⟨43005,12,37815826513323839489025,37817015463625464218625⟩, ⟨43006,12,37815826513323839489056,1218675221385713812481⟩, ⟨43053,7,37815861379901633364993,37816979398509095552001⟩, ⟨43277,7,37815861381001111438337,37816978272643548447745⟩
  , ⟨43301,7,37815861381001144960001,37815826477038848443393⟩, ⟨43305,7,37815861381001144991745,37780085910396036187137⟩, ⟨43308,7,37815861381001144992768,38047535586293580801⟩, ⟨43519,12,37815861381036579521569,38997607084341769274369⟩
  , ⟨43775,12,37815861415121439982625,38997607084308483277825⟩, ⟨43903,12,37815861416186591872033,38997607083243331388417⟩, ⟨43967,12,37815861416219877868577,38997607049158470927361⟩, ⟨43999,12,37815861416220918055969,38997605958442936173569⟩
  , ⟨44015,12,37815861416220950561825,38997571055545824052225⟩, ⟨44023,12,37815861416220951577633,38996454162838236169217⟩, ⟨44027,12,37815861416220951609377,38960713596195423912961⟩, ⟨44029,12,37815861416220951610369,37817015463625431712769⟩
  , ⟨44030,12,37815861416220951610400,1218675221385681306625⟩, ⟨44287,12,37815862505836974736417,38997607084307443090433⟩, ⟨44415,12,37815862506902126625825,38997607083242291201025⟩, ⟨44479,12,37815862506935412622369,38997607049157430739969⟩
  , ⟨44511,12,37815862506936452809761,38997605958441895986177⟩, ⟨44527,12,37815862506936485315617,38997571055544783864833⟩, ⟨44535,12,37815862506936486331425,38996454162837195981825⟩, ⟨44539,12,37815862506936486363169,38960713596194383725569⟩
  , ⟨44541,12,37815862506936486364161,37817015463624391525377⟩, ⟨44542,12,37815862506936486364192,1218675221384641119233⟩, ⟨44671,12,37815862540986987086881,38997607083209005204481⟩, ⟨44735,12,37815862541020273083425,38997607049124144743425⟩
  , ⟨44767,12,37815862541021313270817,38997605958408609989633⟩, ⟨44783,12,37815862541021345776673,38997571055511497868289⟩, ⟨44791,12,37815862541021346792481,38996454162803909985281⟩, ⟨44795,12,37815862541021346824225,38960713596161097729025⟩
  , ⟨44797,12,37815862541021346825217,37817015463591105528833⟩, ⟨44798,12,37815862541021346825248,1218675221351355122689⟩, ⟨44863,12,37815862542085424972833,38997607048058992854017⟩, ⟨44895,12,37815862542086465160225,38997605957343458100225⟩
  , ⟨44911,12,37815862542086497666081,38997571054446345978881⟩, ⟨44919,12,37815862542086498681889,38996454161738758095873⟩, ⟨44923,12,37815862542086498713633,38960713595095945839617⟩, ⟨44925,12,37815862542086498714625,37817015462525953639425⟩
  , ⟨44926,12,37815862542086498714656,1218675220286203233281⟩, ⟨44959,12,37815862542119751156769,38997605923258597639169⟩, ⟨44975,12,37815862542119783662625,38997571020361485517825⟩, ⟨44983,12,37815862542119784678433,38996454127653897634817⟩
  , ⟨44987,12,37815862542119784710177,38960713561011085378561⟩, ⟨44989,12,37815862542119784711169,37817015428441093178369⟩, ⟨44990,12,37815862542119784711200,1218675186201342772225⟩, ⟨45007,12,37815862542120823850017,38997569929645950764033⟩
  , ⟨45015,12,37815862542120824865825,38996453036938362881025⟩, ⟨45019,12,37815862542120824897569,38960712470295550624769⟩, ⟨45021,12,37815862542120824898561,37817014337725558424577⟩, ⟨45022,12,37815862542120824898592,1218674095485808018433⟩
  , ⟨45031,12,37815862542120857371681,38996418134041250759681⟩, ⟨45035,12,37815862542120857403425,38960677567398438503425⟩, ⟨45037,12,37815862542120857404417,37816979434828446303233⟩, ⟨45038,12,37815862542120857404448,1218639192588695897089⟩
  , ⟨45043,12,37815862542120858419233,38959560674690850620417⟩, ⟨45045,12,37815862542120858420225,37815862542120858420225⟩, ⟨45046,12,37815862542120858420256,1217522299881108014081⟩, ⟨45049,12,37815862542120858451969,37780121975478046163969⟩
  , ⟨45050,12,37815862542120858452000,1181781733238295757825⟩, ⟨45052,12,37815862542120858452992,38083600668303557633⟩, ⟨45101,7,37816978272609221248001,37816979398509094536193⟩, ⟨45353,7,37816978273708732874753,37780085910396035171329⟩
  , ⟨45380,6,37816978273709773030400,36893523366150964225⟩, ⟨49453,7,38959523484774118228993,37816979398543454240801⟩, ⟨50187,6,38959524609574479888417,38960676405179213414433⟩, ⟨50201,6,38959524609574480936961,37780120813258821074977⟩
  , ⟨50313,6,38959524609608839626753,37780084785561313738785⟩, ⟨50697,6,38959524644758851977217,37780084784462875852833⟩, ⟨52233,6,38959560638371498852353,37780084784461803159585⟩, ⟨53572,6,38960676406279765230592,36893523366150963233⟩
  , ⟨55189,10,38960677567397331207169,37815861381036578471969⟩, ⟨55971,9,38960712469194964205601,38959524610675066306593⟩, ⟨55974,9,38960712469194964206624,1217486235865323700257⟩, ⟨55978,9,38960712469194964238368,1181745669222511444001⟩
  , ⟨56213,10,38960712470294443328513,37815861381036545966113⟩, ⟨56226,9,38960712470294475833376,1180592747752264335393⟩, ⟨56725,10,38960713561009978082305,37815861381035505778721⟩, ⟨56981,10,38960713595094838543361,37815861381002219782177⟩
  , ⟨57109,10,38960713596159990432769,37815861379937067892769⟩, ⟨57221,10,38960713596194349122561,37815825352239560556577⟩, ⟨57233,10,38960713596194350170113,37778967892889160417313⟩, ⟨57236,10,38960713596194350171136,36929518079417810977⟩
  , ⟨57389,7,38996416971822025704449,37816979398509094503457⟩, ⟨57613,7,38996416972921503777793,37816978272643547399201⟩, ⟨57637,7,38996416972921537299457,37815826477038847394849⟩, ⟨57641,7,38996416972921537331201,37780085910396035138593⟩
  , ⟨57644,7,38996416972921537332224,38047535586292532257⟩, ⟨61659,10,38997569893362033524769,38960712470260082574369⟩, ⟨61662,10,38997569893362033525792,1218674095450339968033⟩, ⟨61914,10,38997569894461545152544,1181780607337280603169⟩
  , ⟨62043,10,38997569928512045875233,38960712469161644688417⟩, ⟨62046,10,38997569928512045876256,1218674094351902082081⟩, ⟨62115,9,38997569928545364344865,38959524610675065259041⟩, ⟨62118,9,38997569928545364345888,1217486235865322652705⟩
  , ⟨62122,9,38997569928545364377632,1181745669222510396449⟩, ⟨62130,9,38997569928545365393440,1180628776514922513441⟩, ⟨62178,9,38997569928546438086688,1180592782902275638305⟩, ⟨62298,10,38997569929611557503008,1181780606238842717217⟩
  , ⟨62370,9,38997569929644875972640,1180592747752263287841⟩, ⟨62558,10,38997571019227580630048,1218674094350861894689⟩, ⟨62682,10,38997571019261940367392,1181780607302954419233⟩, ⟨62810,10,38997571020327092256800,1181780606237802529825⟩
  , ⟨63138,9,38997571054445271187488,1180592747717937103905⟩, ⟨63579,10,38997605922124692750369,38960712469160571995169⟩, ⟨63582,10,38997605922124692751392,1218674094350829388833⟩, ⟨63651,9,38997605922158011220001,38959524610673992565793⟩
  , ⟨63654,9,38997605922158011221024,1217486235864249959457⟩, ⟨63658,9,38997605922158011252768,1181745669221437703201⟩, ⟨63666,9,38997605922158012268576,1180628776513849820193⟩, ⟨63714,9,38997605922159084961824,1180592782901202945057⟩
  , ⟨63834,10,38997605923224204378144,1181780606237770023969⟩, ⟨63906,9,38997605923257522847776,1180592747751190594593⟩, ⟨64035,9,38997605957308023570465,38959524609575554679841⟩, ⟨64038,9,38997605957308023571488,1217486234765812073505⟩
  , ⟨64042,9,38997605957308023603232,1181745668122999817249⟩, ⟨64131,9,38997605957342349754401,38959523484775159464993⟩, ⟨64134,9,38997605957342349755424,1217485109965416858657⟩, ⟨64138,9,38997605957342349787168,1181744543322604602401⟩
  , ⟨64146,9,38997605957342350802976,1180627650615016719393⟩, ⟨64161,9,38997605957342383308801,37778932989957655004193⟩, ⟨64162,9,38997605957342383308832,1180592747717904598049⟩, ⟨64164,9,38997605957342383309824,36894615147912397857⟩
  , ⟨64168,9,38997605957342383341568,1154048505100141601⟩, ⟨64176,9,38997605957342384357376,37155797512258593⟩, ⟨64194,9,38997605957343423496224,1180591657002369844257⟩, ⟨64224,9,38997605957343457050624,1162184865383457⟩
  , ⟨64290,9,38997605958407535198240,1180592746652752708641⟩, ⟨64386,9,38997605958441861382176,1180591621852357493793⟩, ⟨64416,9,38997605958441894936576,1127034853032993⟩, ⟨64674,9,38997607048057918062624,1180592747716864410657⟩
  , ⟨65154,9,38997607083242256597024,1180591621818031309857⟩, ⟨65184,9,38997607083242290151424,1127000526849057⟩]

def S16 : Point 16 → Bool := inCellBinSet cells16 bins16

set_option maxHeartbeats 12000000 in
set_option maxRecDepth 4000 in
theorem moser_n16_no_collinear_triple :
    ∀ x y z : Point 16, CollinearTriple x y z → S16 x = true → S16 y = true → S16 z = true → False := by
  intro x y z hcol hx hy hz
  exact cellBinSet_no_collinear_triple (cbits := 3701573642656607130957593713180672) (maxB := 6) (pack := bins16Pack)
    (by decide) rfl rfl rfl rfl (by decide) rfl hcol hx hy hz

set_option maxRecDepth 4000 in
theorem moser_n16_card : (allPoints 16).countP S16 = 15455606 := by
  have h := card_inCellBinSet_fact (n := 16) cells16 bins16
    (by decide) (by decide) (by decide) (isSortedStrict_imp_nodup bins16 (by decide)) (by decide)
  exact h.trans rfl

-- Verify ZERO custom axioms / ZERO sorryAx across ALL 18 THEOREMS (n = 8..16)!
#print axioms moser_n8_no_collinear_triple
#print axioms moser_n8_card
#print axioms moser_n9_no_collinear_triple
#print axioms moser_n9_card
#print axioms moser_n10_no_collinear_triple
#print axioms moser_n10_card
#print axioms moser_n11_no_collinear_triple
#print axioms moser_n11_card
#print axioms moser_n12_no_collinear_triple
#print axioms moser_n12_card
#print axioms moser_n13_no_collinear_triple
#print axioms moser_n13_card
#print axioms moser_n14_no_collinear_triple
#print axioms moser_n14_card
#print axioms moser_n15_no_collinear_triple
#print axioms moser_n15_card
#print axioms moser_n16_no_collinear_triple
#print axioms moser_n16_card

end MoserCubeAudit
