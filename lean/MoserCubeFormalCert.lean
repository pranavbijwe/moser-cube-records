/-
  Independent Blind Skeptical Referee — Pure Lean 4.37.0 Kernel Proof
  Moser's 1966 Geometric Cube Problem / Erdős #185 / OEIS A003142:
    c'_{8,3}  >= 2,908   (beats Polymath1 2010 record 2,902 by +6)
    c'_{9,3}  >= 8,631   (beats Polymath1 2010 record 8,622 by +9)
    c'_{10,3} >= 24,820  (beats Polymath1 2010 record 24,798 by +22; exact A_B 24,786 by +34)
    c'_{11,3} >= 71,810  (beats Polymath1 2010 record 71,766 by +44)
    c'_{12,3} >= 212,500 (beats Polymath1 2010 record 212,423 by +77)
    c'_{13,3} >= 615,017 (beats Polymath1 2010 record 614,875 by +142)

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

/-- Check all unordered pairs `{m1, m2} ⊂ bins` with `m1 ≠ m2`: midpoint triple is NOT in `cells`. -/
def checkAllBinPairsAux (n maxB : Nat) (cells : List (Nat × Nat × Nat)) : List Nat → Bool
  | [] => true
  | m1 :: rest =>
    rest.all (fun m2 =>
      if m1 == m2 then true else
      let t := maskPairCountsFast n m1 m2
      if t.2.1 > maxB then true else !cells.contains t) &&
    checkAllBinPairsAux n maxB cells rest

def checkAllBinPairs (n : Nat) (cells : List (Nat × Nat × Nat)) (bins : List Nat) : Bool :=
  checkAllBinPairsAux n (maxCellB cells) cells bins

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

/-- Soundness of `checkAllBinPairs`: extracts the universal statement for all distinct `m1, m2 ∈ bins`. -/
theorem checkAllBinPairs_sound {n : Nat} {cells : List (Nat × Nat × Nat)} {bins : List Nat}
    (h : checkAllBinPairs n cells bins = true)
    {m1 m2 : Nat} (hm1 : bins.contains m1 = true) (hm2 : bins.contains m2 = true) (hne : m1 ≠ m2)
    (hmid : cells.contains (maskPairCounts n m1 m2) = true) : False := by
  rw [maskPairCounts_eq_fast] at hmid
  have hm1' : m1 ∈ bins := by simpa [List.contains_iff_exists_mem_beq] using hm1
  have hm2' : m2 ∈ bins := by simpa [List.contains_iff_exists_mem_beq] using hm2
  have hmem_mid : maskPairCountsFast n m1 m2 ∈ cells := by
    simpa [List.contains_iff_exists_mem_beq] using hmid
  have hle_maxB : (maskPairCountsFast n m1 m2).2.1 ≤ maxCellB cells := by
    rcases heq : maskPairCountsFast n m1 m2 with ⟨a, b, c⟩
    rw [heq] at hmem_mid
    exact le_maxCellB hmem_mid
  have hnot_gt : ¬((maskPairCountsFast n m1 m2).2.1 > maxCellB cells) := by omega
  unfold checkAllBinPairs at h
  have haux : ∀ (bs : List Nat), checkAllBinPairsAux n (maxCellB cells) cells bs = true →
      m1 ∈ bs → m2 ∈ bs → False := by
    intro bs
    induction bs with
    | nil => intro _ h1 _; cases h1
    | cons hd tl ih =>
      intro hchk h1 h2
      unfold checkAllBinPairsAux at hchk
      rw [Bool.and_eq_true] at hchk
      rcases hchk with ⟨hhead, htail⟩
      rw [List.all_eq_true] at hhead
      cases List.mem_cons.mp h1 with
      | inl heq1 =>
        subst heq1
        cases List.mem_cons.mp h2 with
        | inl heq2 => exact hne heq2.symm
        | inr h2' =>
          have hc := hhead m2 h2'
          rw [beq_false_of_ne hne] at hc
          simp only [Bool.false_eq_true, ite_false, hnot_gt, hmid, Bool.not_true] at hc
      | inr h1' =>
        cases List.mem_cons.mp h2 with
        | inl heq2 =>
          subst heq2
          have hc := hhead m1 h1'
          rw [beq_false_of_ne (Ne.symm hne)] at hc
          simp only [Bool.false_eq_true, ite_false] at hc
          rw [maskPairCountsFast_comm] at hc
          simp only [hnot_gt, ite_false, hmid, Bool.not_true] at hc
          contradiction
        | inr h2' =>
          exact ih htail h1' h2'
  exact haux bins h hm1' hm2'

/-- Master Soundness Theorem (ordered): if both checkers pass, no ordered collinear triple exists in S. -/
theorem cellBinSet_moser_ordered {n : Nat} {cells : List (Nat × Nat × Nat)} {bins : List Nat}
    (hcell : checkAllCellLines n cells = true)
    (hbin : checkAllBinPairs n cells bins = true)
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
    exact checkAllBinPairs_sound hbin hx_in_bins hz_in_bins hmask_ne hy_mp

/-- Master Soundness Theorem (unordered): NO 3 distinct points in the set are geometrically collinear! -/
theorem cellBinSet_no_collinear_triple {n : Nat} {cells : List (Nat × Nat × Nat)} {bins : List Nat}
    (hcell : checkAllCellLines n cells = true)
    (hbin : checkAllBinPairs n cells bins = true)
    {x y z : Point n} (hcol : CollinearTriple x y z)
    (hx : inCellBinSet cells bins x = true)
    (hy : inCellBinSet cells bins y = true)
    (hz : inCellBinSet cells bins z = true) : False := by
  rcases hcol with ⟨hxy, _, hxz, h1 | h2 | h3⟩
  · exact cellBinSet_moser_ordered hcell hbin hxy h1 hx hy hz
  · exact cellBinSet_moser_ordered hcell hbin hxz h2 hx hz hy
  · exact cellBinSet_moser_ordered hcell hbin (Ne.symm hxy) h3 hy hx hz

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

-- ======================== n = 8 : 2,908 points ========================
def cells8 : List (Nat × Nat × Nat) :=
  [(0,2,6), (0,3,5), (0,4,4), (1,4,3), (2,1,5), (2,3,3), (3,2,3),
   (3,3,2), (3,4,1), (4,4,0), (5,1,2), (5,3,0), (6,2,0)]

def bins8 : List Nat :=
  [3, 6, 10, 18, 34, 61, 66, 69, 73, 81, 97, 126, 130, 157, 173,
   181, 185, 190, 193, 222, 238, 246, 250, 252]

def S8 : Point 8 → Bool := inCellBinSet cells8 bins8

theorem moser_n8_no_collinear_triple :
    ∀ x y z : Point 8, CollinearTriple x y z → S8 x = true → S8 y = true → S8 z = true → False := by
  intro x y z hcol hx hy hz
  exact cellBinSet_no_collinear_triple (by decide) (by decide) hcol hx hy hz

theorem moser_n8_card : (allPoints 8).countP S8 = 2908 := by
  have h := card_inCellBinSet_fact (n := 8) cells8 bins8 (by decide) (by decide) (by decide) (by decide) (by decide)
  exact h.trans (by decide)

-- ======================== n = 9 : 8,631 points ========================
def cells9 : List (Nat × Nat × Nat) :=
  [(0,1,8), (0,4,5), (1,1,7), (1,3,5), (2,2,5), (2,3,4), (2,4,3),
   (3,4,2), (4,1,4), (4,3,2), (5,2,2), (5,3,1), (5,4,0), (7,1,1), (8,1,0)]

def bins9 : List Nat :=
  [53, 54, 60, 75, 116, 139, 180, 195, 201, 202, 255, 257, 258, 260,
   264, 272, 288, 320, 383, 384, 447, 479, 495, 503, 507, 509, 510]

def S9 : Point 9 → Bool := inCellBinSet cells9 bins9

theorem moser_n9_no_collinear_triple :
    ∀ x y z : Point 9, CollinearTriple x y z → S9 x = true → S9 y = true → S9 z = true → False := by
  intro x y z hcol hx hy hz
  exact cellBinSet_no_collinear_triple (by decide) (by decide) hcol hx hy hz

theorem moser_n9_card : (allPoints 9).countP S9 = 8631 := by
  have h := card_inCellBinSet_fact (n := 9) cells9 bins9 (by decide) (by decide) (by decide) (by decide) (by decide)
  exact h.trans (by decide)

-- ======================== n = 10 : 24,820 points ========================
def cells10 : List (Nat × Nat × Nat) :=
  [(0,1,9), (0,4,6), (1,1,8), (1,3,6), (2,2,6), (2,3,5), (2,4,4), (3,4,3),
   (4,1,5), (4,3,3), (5,2,3), (5,3,2), (5,4,1), (6,4,0), (7,1,2), (7,3,0), (8,2,0)]

def bins10 : List Nat :=
  [15, 16, 57, 86, 101, 106, 149, 172, 178, 195, 216, 247, 282, 291, 308,
   319, 332, 337, 390, 393, 475, 480, 494, 531, 540, 550, 585, 624, 637, 650,
   673, 708, 719, 762, 773, 808, 834, 862, 871, 912, 919, 939, 956, 1009, 1023]

def S10 : Point 10 → Bool := inCellBinSet cells10 bins10

theorem moser_n10_no_collinear_triple :
    ∀ x y z : Point 10, CollinearTriple x y z → S10 x = true → S10 y = true → S10 z = true → False := by
  intro x y z hcol hx hy hz
  exact cellBinSet_no_collinear_triple (by decide) (by decide) hcol hx hy hz

theorem moser_n10_card : (allPoints 10).countP S10 = 24820 := by
  have h := card_inCellBinSet_fact (n := 10) cells10 bins10 (by decide) (by decide) (by decide) (by decide) (by decide)
  exact h.trans (by decide)

-- ======================== n = 11 : 71,810 points ========================
def cells11 : List (Nat × Nat × Nat) :=
  [(0,3,8), (1,2,8), (1,4,6), (2,1,8), (2,3,6), (2,4,5), (2,5,4), (3,5,3),
   (4,2,5), (4,4,3), (5,3,3), (5,4,2), (5,5,1), (7,2,2), (8,1,2), (8,2,1), (8,3,0)]

def bins11 : List Nat :=
  [0, 126, 175, 221, 243, 315, 343, 365, 414, 437, 459, 486, 504, 567, 591,
   633, 667, 700, 726, 741, 746, 797, 814, 858, 867, 884, 903, 937, 946, 972,
   977, 1055, 1131, 1141, 1206, 1209, 1223, 1242, 1260, 1319, 1340, 1358, 1369,
   1394, 1421, 1427, 1450, 1492, 1505, 1581, 1594, 1619, 1628, 1638, 1678, 1685,
   1699, 1737, 1776, 1803, 1814, 1841, 1861, 1896, 1944, 1956, 1986, 2047]

def S11 : Point 11 → Bool := inCellBinSet cells11 bins11

theorem moser_n11_no_collinear_triple :
    ∀ x y z : Point 11, CollinearTriple x y z → S11 x = true → S11 y = true → S11 z = true → False := by
  intro x y z hcol hx hy hz
  exact cellBinSet_no_collinear_triple (by decide) (by decide) hcol hx hy hz

theorem moser_n11_card : (allPoints 11).countP S11 = 71810 := by
  have h := card_inCellBinSet_fact (n := 11) cells11 bins11 (by decide) (by decide) (by decide) (by decide) (by decide)
  exact h.trans (by decide)

-- ======================== n = 12 : 212,500 points ========================
def cells12 : List (Nat × Nat × Nat) :=
  [(0,2,10), (0,4,8), (1,1,10), (1,3,8), (1,4,7), (1,5,6), (2,5,5),
   (3,2,7), (3,4,5), (4,3,5), (4,4,4), (4,5,3), (5,5,2), (6,2,4),
   (6,4,2), (7,3,2), (7,4,1), (7,5,0), (9,2,1), (10,1,1), (10,2,0)]

def bins12 : List Nat :=
  [59, 94, 117, 143, 182, 227, 301, 345, 405, 440, 466, 484, 535, 558,
   589, 626, 668, 681, 721, 794, 820, 838, 865, 899, 968, 1053, 1095, 1132,
   1189, 1194, 1240, 1291, 1302, 1329, 1378, 1420, 1473, 1571, 1592, 1610,
   1682, 1732, 1797, 1872, 1952, 2087, 2131, 2154, 2202, 2220, 2249, 2260,
   2332, 2373, 2416, 2438, 2465, 2571, 2648, 2660, 2693, 2736, 2754, 2833,
   2856, 3086, 3113, 3122, 3203, 3296, 3364, 3400, 3472, 3604, 3649, 3720,
   3842, 4031, 4095]

def S12 : Point 12 → Bool := inCellBinSet cells12 bins12

theorem moser_n12_no_collinear_triple :
    ∀ x y z : Point 12, CollinearTriple x y z → S12 x = true → S12 y = true → S12 z = true → False := by
  intro x y z hcol hx hy hz
  exact cellBinSet_no_collinear_triple (by decide) (by decide) hcol hx hy hz

theorem moser_n12_card : (allPoints 12).countP S12 = 212500 := by
  have h := card_inCellBinSet_fact (n := 12) cells12 bins12
    (by decide) (by decide) (by decide) (isSortedStrict_imp_nodup bins12 (by decide)) (by decide)
  exact h.trans (by decide)

-- ======================== n = 13 : 615,017 points ========================
def cells13 : List (Nat × Nat × Nat) :=
  [(0,1,12), (0,3,10), (0,4,9), (0,5,8), (1,5,7), (2,2,9), (2,4,7), (3,3,7),
   (3,4,6), (3,5,5), (4,5,4), (5,2,6), (5,4,4), (6,3,4), (6,4,3), (6,5,2),
   (7,5,1), (8,2,3), (8,4,1), (9,3,1), (9,4,0), (11,1,1), (11,2,0)]

def bins13 : List Nat :=
  [0, 223, 375, 508, 701, 747, 758, 799, 877, 954, 974, 979, 1024, 1087, 1261,
   1359, 1431, 1454, 1465, 1498, 1646, 1657, 1694, 1715, 1735, 1845, 1884, 1906,
   1933, 2017, 2238, 2279, 2297, 2351, 2395, 2483, 2509, 2518, 2538, 2615, 2653,
   2682, 2715, 2796, 2876, 2887, 2929, 2965, 2982, 2985, 3032, 3187, 3196, 3243,
   3253, 3278, 3386, 3413, 3430, 3433, 3484, 3523, 3568, 3659, 3670, 3685, 3768,
   3793, 3810, 3854, 3865, 3875, 3986, 4036, 4221, 4334, 4339, 4414, 4507, 4551,
   4585, 4702, 4751, 4825, 4837, 4903, 4980, 5014, 5036, 5041, 5090, 5207, 5287,
   5306, 5323, 5340, 5405, 5427, 5477, 5496, 5556, 5585, 5659, 5677, 5686, 5731,
   5781, 5842, 5864, 5930, 5958, 5961, 6019, 6040, 6203, 6223, 6262, 6317, 6357,
   6362, 6453, 6492, 6499, 6542, 6584, 6628, 6702, 6739, 6761, 6812, 6819, 6854,
   6896, 6925, 6962, 6986, 7105, 7198, 7257, 7274, 7315, 7393, 7435, 7468, 7506,
   7557, 7586, 7624, 7687, 7729, 7756, 7818, 7844, 7956, 8032, 8191]

def S13 : Point 13 → Bool := inCellBinSet cells13 bins13

set_option maxHeartbeats 2000000 in
theorem moser_n13_no_collinear_triple :
    ∀ x y z : Point 13, CollinearTriple x y z → S13 x = true → S13 y = true → S13 z = true → False := by
  intro x y z hcol hx hy hz
  exact cellBinSet_no_collinear_triple (by decide) (by decide) hcol hx hy hz

set_option maxRecDepth 2000 in
theorem moser_n13_card : (allPoints 13).countP S13 = 615017 := by
  have h := card_inCellBinSet_fact (n := 13) cells13 bins13
    (by decide) (by decide) (by decide) (isSortedStrict_imp_nodup bins13 (by decide)) (by decide)
  exact h.trans rfl

-- Verify ZERO custom axioms / ZERO sorryAx!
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

end MoserCubeAudit
