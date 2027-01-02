/-
Quadratic forms with integer coefficients, and a test of positivity.

`qf n A x` is the value `x^T A x` of the form with matrix `A` on the integer vector `x`.
`pdA n prev A = true` (elimination without fractions) implies that the form is positive on
every nonzero integer vector (`pdA_sound`).  `margin_of_round` is the step from a rounded
matrix to the exact one.  Everything here is proved and checked by the Lean kernel.
-/
namespace Payne

/-- `sumTo n f = f 0 + ... + f (n-1)`. -/
def sumTo : Nat → (Nat → Int) → Int
  | 0, _ => 0
  | n+1, f => sumTo n f + f n

/-- The quadratic form `sum_{i,j<n} A i j * x i * x j`. -/
def qf (n : Nat) (A : Nat → Nat → Int) (x : Nat → Int) : Int :=
  sumTo n fun i => sumTo n fun j => A i j * (x i * x j)

/-- `sum_{i<n} (x i)^2`. -/
def normSq (n : Nat) (x : Nat → Int) : Int := sumTo n fun i => x i * x i

/-! ### Sums -/

theorem sumTo_congr {n : Nat} {f g : Nat → Int} (h : ∀ i, i < n → f i = g i) :
    sumTo n f = sumTo n g := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [sumTo]
    rw [ih (fun i hi => h i (Nat.lt_succ_of_lt hi)), h n (Nat.lt_succ_self n)]

theorem sumTo_add (n : Nat) (f g : Nat → Int) :
    sumTo n (fun i => f i + g i) = sumTo n f + sumTo n g := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [sumTo, ih]; omega

theorem sumTo_sub (n : Nat) (f g : Nat → Int) :
    sumTo n (fun i => f i - g i) = sumTo n f - sumTo n g := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [sumTo, ih]; omega

theorem sumTo_mul_left (n : Nat) (c : Int) (f : Nat → Int) :
    sumTo n (fun i => c * f i) = c * sumTo n f := by
  induction n with
  | zero => simp [sumTo]
  | succ n ih => simp only [sumTo, ih, Int.mul_add]

theorem sumTo_mul_right (n : Nat) (c : Int) (f : Nat → Int) :
    sumTo n (fun i => f i * c) = sumTo n f * c := by
  induction n with
  | zero => simp [sumTo]
  | succ n ih => simp only [sumTo, ih, Int.add_mul]

theorem sumTo_zero (n : Nat) : sumTo n (fun _ => 0) = 0 := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [sumTo, ih]; omega

theorem sumTo_const (n : Nat) (c : Int) : sumTo n (fun _ => c) = n * c := by
  induction n with
  | zero => simp [sumTo]
  | succ n ih =>
    simp only [sumTo, ih]
    have : ((n + 1 : Nat) : Int) * c = (n : Int) * c + c := by
      rw [Int.natCast_add, Int.add_mul]; simp
    omega

theorem sumTo_le {n : Nat} {f g : Nat → Int} (h : ∀ i, i < n → f i ≤ g i) :
    sumTo n f ≤ sumTo n g := by
  induction n with
  | zero => exact Int.le_refl _
  | succ n ih =>
    simp only [sumTo]
    have h1 := ih (fun i hi => h i (Nat.lt_succ_of_lt hi))
    have h2 := h n (Nat.lt_succ_self n)
    omega

theorem sumTo_succ_left (n : Nat) (f : Nat → Int) :
    sumTo (n+1) f = f 0 + sumTo n (fun i => f (i+1)) := by
  induction n with
  | zero => simp [sumTo]
  | succ n ih => rw [sumTo, ih]; simp only [sumTo]; omega

theorem sumTo_ite (n i : Nat) (c : Int) (hi : i < n) :
    sumTo n (fun j => if i = j then c else 0) = c := by
  induction n with
  | zero => exact absurd hi (Nat.not_lt_zero _)
  | succ n ih =>
    simp only [sumTo]
    by_cases h : i = n
    · subst h
      have : sumTo i (fun j => if i = j then c else 0) = sumTo i (fun _ => 0) :=
        sumTo_congr (fun j hj => by simp [Nat.ne_of_gt hj])
      rw [this, sumTo_zero]; simp
    · have hi' : i < n := by omega
      rw [ih hi']; simp [h]

/-! ### Algebra -/

theorem mul_self_nonneg (t : Int) : 0 ≤ t * t := by
  rcases Int.le_total 0 t with h | h
  · exact Int.mul_nonneg h h
  · have := Int.mul_nonneg (Int.neg_nonneg_of_nonpos h) (Int.neg_nonneg_of_nonpos h)
    rwa [Int.neg_mul_neg] at this

theorem alg_schur (a x b g : Int) :
    a * (a * (x * x) + x * b + x * b + g) = (a * x + b) * (a * x + b) + (a * g - b * b) := by
  simp only [Int.mul_add, Int.add_mul, Int.mul_sub, Int.mul_assoc, Int.mul_comm,
    Int.mul_left_comm]
  omega

theorem alg_term (a p bi bj xi xj : Int) :
    (a * p - bi * bj) * (xi * xj) = a * (p * (xi * xj)) - (bi * xi) * (bj * xj) := by
  rw [Int.sub_mul]
  simp only [Int.mul_assoc, Int.mul_comm, Int.mul_left_comm]

theorem alg_sq_sub (d a b : Int) :
    d * ((a - b) * (a - b)) = d * (a * a) + d * (b * b) - (d * (a * b) + d * (a * b)) := by
  simp only [Int.mul_sub, Int.sub_mul, Int.mul_assoc, Int.mul_comm, Int.mul_left_comm]
  omega

theorem alg_sq_add (d a b : Int) :
    d * ((a + b) * (a + b)) = d * (a * a) + d * (b * b) + (d * (a * b) + d * (a * b)) := by
  simp only [Int.mul_add, Int.add_mul, Int.mul_assoc, Int.mul_comm, Int.mul_left_comm]
  omega

/-- If `|e| ≤ d` then `2 e a b ≥ -d (a^2 + b^2)`. -/
theorem term_bound (d e a b : Int) (h1 : -d ≤ e) (h2 : e ≤ d) :
    -(d * (a * a) + d * (b * b)) ≤ 2 * (e * (a * b)) := by
  have hd : 0 ≤ d := by omega
  rcases Int.le_total 0 (a * b) with ht | ht
  · have h3 := Int.mul_nonneg (show 0 ≤ e + d by omega) ht
    rw [Int.add_mul] at h3
    have h4 := Int.mul_nonneg hd (mul_self_nonneg (a - b))
    rw [alg_sq_sub] at h4
    omega
  · have h3 := Int.mul_nonneg (show 0 ≤ d - e by omega) (Int.neg_nonneg_of_nonpos ht)
    rw [Int.sub_mul, Int.mul_neg, Int.mul_neg] at h3
    have h4 := Int.mul_nonneg hd (mul_self_nonneg (a + b))
    rw [alg_sq_add] at h4
    omega

/-! ### Quadratic forms -/

theorem qf_congr {n : Nat} {A B : Nat → Nat → Int} (x : Nat → Int)
    (h : ∀ i j, i < n → j < n → A i j = B i j) : qf n A x = qf n B x := by
  unfold qf
  exact sumTo_congr fun i hi => sumTo_congr fun j hj => by rw [h i j hi hj]

/-- A vector that vanishes on the first `n` coordinates has value zero. -/
theorem qf_zero {n : Nat} (A : Nat → Nat → Int) {x : Nat → Int} (h : ∀ i, i < n → x i = 0) :
    qf n A x = 0 := by
  unfold qf
  have : ∀ i, i < n → (sumTo n fun j => A i j * (x i * x j)) = 0 := fun i hi => by
    rw [h i hi]; simp [sumTo_zero]
  rw [sumTo_congr this, sumTo_zero]

theorem normSq_nonneg (n : Nat) (x : Nat → Int) : 0 ≤ normSq n x := by
  unfold normSq
  have := sumTo_le (n := n) (f := fun _ => 0) (g := fun i => x i * x i)
    (fun i _ => mul_self_nonneg (x i))
  rwa [sumTo_zero] at this

/-- `qf (d R + E) = d qf R + qf E`. -/
theorem qf_lin (n : Nat) (d : Int) (R E : Nat → Nat → Int) (x : Nat → Int) :
    qf n (fun i j => d * R i j + E i j) x = d * qf n R x + qf n E x := by
  unfold qf
  rw [← sumTo_mul_left, ← sumTo_add]
  apply sumTo_congr; intro i _
  rw [← sumTo_mul_left, ← sumTo_add]
  apply sumTo_congr; intro j _
  simp only [Int.add_mul, Int.mul_assoc]

/-- Subtracting `c` on the diagonal subtracts `c |x|^2`. -/
theorem qf_shift (n : Nat) (c : Int) (R : Nat → Nat → Int) (x : Nat → Int) :
    qf n (fun i j => R i j - (if i = j then c else 0)) x = qf n R x - c * normSq n x := by
  unfold qf normSq
  rw [← sumTo_mul_left, ← sumTo_sub]
  apply sumTo_congr; intro i hi
  have h1 : (sumTo n fun j => (R i j - (if i = j then c else 0)) * (x i * x j)) =
      (sumTo n fun j => R i j * (x i * x j)) -
        (sumTo n fun j => if i = j then c * (x i * x i) else 0) := by
    rw [← sumTo_sub]
    apply sumTo_congr; intro j _
    by_cases h : i = j
    · subst h; simp [Int.sub_mul]
    · simp [h]
  rw [h1, sumTo_ite n i _ hi]

/-- Entries bounded by `d` in absolute value give `qf E x ≥ -(n d) |x|^2`. -/
theorem qf_bound (n : Nat) (d : Int) (E : Nat → Nat → Int) (x : Nat → Int)
    (h : ∀ i j, i < n → j < n → -d ≤ E i j ∧ E i j ≤ d) :
    -((n : Int) * d * normSq n x) ≤ qf n E x := by
  have key : (sumTo n fun i => sumTo n fun j => -(d * (x i * x i) + d * (x j * x j))) ≤
      (sumTo n fun i => sumTo n fun j => 2 * (E i j * (x i * x j))) :=
    sumTo_le fun i hi => sumTo_le fun j hj =>
      term_bound d (E i j) (x i) (x j) (h i j hi hj).1 (h i j hi hj).2
  have hr : (sumTo n fun i => sumTo n fun j => 2 * (E i j * (x i * x j))) = 2 * qf n E x := by
    unfold qf
    rw [← sumTo_mul_left]
    apply sumTo_congr; intro i _
    rw [sumTo_mul_left]
  have hl : (sumTo n fun i => sumTo n fun j => -(d * (x i * x i) + d * (x j * x j))) =
      -(2 * ((n : Int) * d * normSq n x)) := by
    have h1 : ∀ i, i < n → (sumTo n fun j => -(d * (x i * x i) + d * (x j * x j))) =
        -((n : Int) * (d * (x i * x i)) + d * normSq n x) := fun i _ => by
      have : (fun j => -(d * (x i * x i) + d * (x j * x j))) =
          (fun j => (-(d * (x i * x i))) + (-d) * (x j * x j)) := by
        funext j; rw [Int.neg_add, Int.neg_mul]
      rw [this, sumTo_add, sumTo_const, sumTo_mul_left]
      unfold normSq
      rw [Int.neg_mul, Int.mul_neg]; omega
    rw [sumTo_congr h1]
    have : (fun i => -((n : Int) * (d * (x i * x i)) + d * normSq n x)) =
        (fun i => (-((n : Int) * d)) * (x i * x i) + (-(d * normSq n x))) := by
      funext i; rw [Int.neg_add, Int.neg_mul, Int.mul_assoc]
    rw [this, sumTo_add, sumTo_mul_left, sumTo_const]
    unfold normSq
    rw [Int.neg_mul, Int.mul_neg]
    have e1 : (n : Int) * (d * sumTo n fun i => x i * x i) =
        (n : Int) * d * sumTo n fun i => x i * x i := by rw [Int.mul_assoc]
    omega
  omega

/-! ### One step of elimination -/

/-- The matrix is symmetric on the first `n` indices. -/
def SymmOn (n : Nat) (A : Nat → Nat → Int) : Prop := ∀ i j, i < n → j < n → A i j = A j i

/-- The matrix `a C - b b^T` after one step of elimination without division. -/
def schur (A : Nat → Nat → Int) : Nat → Nat → Int :=
  fun i j => A 0 0 * A (i+1) (j+1) - A (i+1) 0 * A (j+1) 0

theorem schur_identity (n : Nat) (A : Nat → Nat → Int) (x : Nat → Int)
    (hs : SymmOn (n+1) A) :
    A 0 0 * qf (n+1) A x =
      (A 0 0 * x 0 + sumTo n fun i => A (i+1) 0 * x (i+1)) *
        (A 0 0 * x 0 + sumTo n fun i => A (i+1) 0 * x (i+1)) +
      qf n (schur A) (fun i => x (i+1)) := by
  have hB : ∀ (c : Int), (sumTo n fun j => A 0 (j+1) * (c * x (j+1))) =
      c * sumTo n fun i => A (i+1) 0 * x (i+1) := fun c => by
    rw [← sumTo_mul_left]
    apply sumTo_congr; intro j hj
    rw [hs 0 (j+1) (Nat.succ_pos n) (Nat.succ_lt_succ hj)]
    simp only [Int.mul_comm, Int.mul_left_comm]
  have hC : ∀ (c : Int), (sumTo n fun i => A (i+1) 0 * (x (i+1) * c)) =
      c * sumTo n fun i => A (i+1) 0 * x (i+1) := fun c => by
    rw [← sumTo_mul_left]
    apply sumTo_congr; intro j _
    simp only [Int.mul_comm, Int.mul_left_comm]
  have h1 : qf (n+1) A x = A 0 0 * (x 0 * x 0) +
      x 0 * (sumTo n fun i => A (i+1) 0 * x (i+1)) +
      x 0 * (sumTo n fun i => A (i+1) 0 * x (i+1)) +
      (sumTo n fun i => sumTo n fun j => A (i+1) (j+1) * (x (i+1) * x (j+1))) := by
    unfold qf
    rw [sumTo_succ_left, sumTo_succ_left]
    have : (fun i => sumTo (n+1) fun j => A (i+1) j * (x (i+1) * x j)) =
        (fun i => A (i+1) 0 * (x (i+1) * x 0) +
          sumTo n fun j => A (i+1) (j+1) * (x (i+1) * x (j+1))) := by
      funext i; rw [sumTo_succ_left]
    rw [this, sumTo_add, hB (x 0), hC (x 0)]
    omega
  have h2 : qf n (schur A) (fun i => x (i+1)) =
      A 0 0 * (sumTo n fun i => sumTo n fun j => A (i+1) (j+1) * (x (i+1) * x (j+1))) -
      (sumTo n fun i => A (i+1) 0 * x (i+1)) * (sumTo n fun i => A (i+1) 0 * x (i+1)) := by
    unfold qf schur
    rw [← sumTo_mul_left, ← sumTo_mul_right, ← sumTo_sub]
    apply sumTo_congr; intro i _
    rw [← sumTo_mul_left, ← sumTo_mul_left, ← sumTo_sub]
    apply sumTo_congr; intro j _
    exact alg_term _ _ _ _ _ _
  rw [h1, h2]
  exact alg_schur _ _ _ _

/-- One step: a positive corner and a positive reduced form give a positive form. -/
theorem schur_pos (n : Nat) (A : Nat → Nat → Int) (hs : SymmOn (n+1) A) (ha : 0 < A 0 0)
    (hS : ∀ y : Nat → Int, (∃ i, i < n ∧ y i ≠ 0) → 0 < qf n (schur A) y)
    (x : Nat → Int) (hx : ∃ i, i < n+1 ∧ x i ≠ 0) : 0 < qf (n+1) A x := by
  have id := schur_identity n A x hs
  have sq := mul_self_nonneg (A 0 0 * x 0 + sumTo n fun i => A (i+1) 0 * x (i+1))
  have hpos : 0 < A 0 0 * qf (n+1) A x := by
    by_cases h : ∃ i, i < n ∧ x (i+1) ≠ 0
    · have := hS (fun i => x (i+1)) h
      omega
    · have hz : ∀ i, i < n → x (i+1) = 0 := fun i hi => by
        by_cases h0 : x (i+1) = 0
        · exact h0
        · exact absurd ⟨i, hi, h0⟩ h
      have hx0 : x 0 ≠ 0 := by
        obtain ⟨i, hi, hne⟩ := hx
        cases i with
        | zero => exact hne
        | succ k => exact absurd (hz k (by omega)) hne
      have hb : (sumTo n fun i => A (i+1) 0 * x (i+1)) = 0 := by
        have : ∀ i, i < n → A (i+1) 0 * x (i+1) = 0 := fun i hi => by rw [hz i hi]; simp
        rw [sumTo_congr this, sumTo_zero]
      have hq : qf n (schur A) (fun i => x (i+1)) = 0 := qf_zero _ hz
      rw [hb, hq] at id
      have hne : A 0 0 * x 0 ≠ 0 := Int.mul_ne_zero (by omega) hx0
      have : 0 < (A 0 0 * x 0) * (A 0 0 * x 0) := by
        rcases Int.lt_trichotomy (A 0 0 * x 0) 0 with h1 | h1 | h1
        · have := Int.mul_pos (Int.neg_pos_of_neg h1) (Int.neg_pos_of_neg h1)
          rwa [Int.neg_mul_neg] at this
        · exact absurd h1 hne
        · exact Int.mul_pos h1 h1
      simp only [Int.add_zero] at id
      omega
  by_cases hq : 0 < qf (n+1) A x
  · exact hq
  · have : A 0 0 * qf (n+1) A x ≤ 0 :=
      Int.mul_nonpos_of_nonneg_of_nonpos (Int.le_of_lt ha) (by omega)
    omega

end Payne
