/-
A passed test implies the statement.

Main results: `marginB_sound` (the integer elimination proves the matrix inequality),
`Slab.check_sound` (a file that passes `Slab.check` is `Certified`) and `farB_sound`.
All proofs in this file are checked by the Lean kernel; none uses `native_decide`.
-/
import Payne.Check

namespace Payne

/-! ### Bounded quantifiers -/

theorem allTo_sound {n : Nat} {p : Nat → Bool} (h : allTo n p = true) :
    ∀ i, i < n → p i = true := by
  induction n with
  | zero => intro i hi; exact absurd hi (Nat.not_lt_zero _)
  | succ n ih =>
    intro i hi
    simp only [allTo, Bool.and_eq_true] at h
    by_cases hin : i = n
    · subst hin; exact h.2
    · exact ih h.1 i (by omega)

theorem parAll_sound {n : Nat} {p : Nat → Bool} (h : parAll n p = true) :
    ∀ i, i < n → p i = true := by
  intro i hi
  unfold parAll at h
  rw [List.all_eq_true] at h
  exact h (Task.spawn fun _ => p i) (List.mem_map.2 ⟨i, List.mem_range.2 hi, rfl⟩)

theorem idx_div {n i j : Nat} (hj : j < n) : (i * n + j) / n = i := by
  have hn : 0 < n := by omega
  rw [Nat.add_comm, Nat.add_mul_div_right j i hn, Nat.div_eq_of_lt hj, Nat.zero_add]

theorem idx_mod {n i j : Nat} (hj : j < n) : (i * n + j) % n = j := by
  rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hj]

theorem idx_lt {n m i j : Nat} (hi : i < n) (hj : j < m) : i * m + j < n * m := by
  have h : (i + 1) * m ≤ n * m := Nat.mul_le_mul_right m hi
  rw [Nat.add_mul, Nat.one_mul] at h
  omega

/-! ### Tables -/

theorem ent_tab (n : Nat) (f : Nat → Nat → Int) (i j : Nat) (hi : i < n) (hj : j < n) :
    ent n (tab n f) i j = f i j := by
  have hlt : i * n + j < n * n := idx_lt hi hj
  unfold ent tab
  simp [Array.getD, hlt, idx_div hj, idx_mod hj]

/-! ### Positive definite integer matrices -/

theorem qf_smul (n : Nat) (c : Int) (B : Nat → Nat → Int) (x : Nat → Int) :
    qf n (fun i j => c * B i j) x = c * qf n B x := by
  unfold qf
  rw [← sumTo_mul_left]
  apply sumTo_congr; intro i _
  rw [← sumTo_mul_left]
  apply sumTo_congr; intro j _
  rw [Int.mul_assoc]

theorem pdA_sound : ∀ (n : Nat) (prev : Int) (A : Array Int), 0 < prev → SymmOn n (ent n A) →
    pdA n prev A = true →
    ∀ x : Nat → Int, (∃ i, i < n ∧ x i ≠ 0) → 0 < qf n (ent n A) x := by
  intro n
  induction n with
  | zero =>
    intro prev A _ _ _ x hx
    obtain ⟨i, hi, _⟩ := hx
    exact absurd hi (Nat.not_lt_zero _)
  | succ n ih =>
    intro prev A hprev hsym h x hx
    simp only [pdA, Bool.and_eq_true, decide_eq_true_eq] at h
    obtain ⟨ha, hex, hrec⟩ := h
    have hT : ∀ i j, i < n → j < n →
        prev * ent n (tab n fun i j => ent n (tab n fun i j =>
          ent (n+1) A 0 0 * ent (n+1) A (i+1) (j+1) -
            ent (n+1) A (i+1) 0 * ent (n+1) A (j+1) 0) i j / prev) i j =
        schur (ent (n+1) A) i j := by
      intro i j hi hj
      have h0 := of_decide_eq_true (allTo_sound (allTo_sound hex i hi) j hj)
      rw [ent_tab n _ i j hi hj] at h0
      rw [ent_tab n _ i j hi hj, ent_tab n _ i j hi hj]
      have h1 := Int.emod_add_ediv (ent (n+1) A 0 0 * ent (n+1) A (i+1) (j+1) -
            ent (n+1) A (i+1) 0 * ent (n+1) A (j+1) 0) prev
      rw [h0] at h1
      unfold schur
      omega
    have hsym' : SymmOn n (ent n (tab n fun i j => ent n (tab n fun i j =>
          ent (n+1) A 0 0 * ent (n+1) A (i+1) (j+1) -
            ent (n+1) A (i+1) 0 * ent (n+1) A (j+1) 0) i j / prev)) := by
      intro i j hi hj
      rw [ent_tab n _ i j hi hj, ent_tab n _ j i hj hi, ent_tab n _ i j hi hj,
        ent_tab n _ j i hj hi, hsym (i+1) (j+1) (by omega) (by omega),
        Int.mul_comm (ent (n+1) A (i+1) 0)]
    have hS : ∀ y : Nat → Int, (∃ i, i < n ∧ y i ≠ 0) → 0 < qf n (schur (ent (n+1) A)) y := by
      intro y hy
      have h2 := ih _ _ ha hsym' hrec y hy
      have h3 : qf n (schur (ent (n+1) A)) y = prev * qf n (ent n (tab n fun i j =>
          ent n (tab n fun i j => ent (n+1) A 0 0 * ent (n+1) A (i+1) (j+1) -
            ent (n+1) A (i+1) 0 * ent (n+1) A (j+1) 0) i j / prev)) y := by
        rw [← qf_smul]
        exact qf_congr y fun i j hi hj => (hT i j hi hj).symm
      rw [h3]
      exact Int.mul_pos hprev h2
    exact schur_pos n (ent (n+1) A) hsym ha hS x hx

theorem hit_comm (a b p q : Nat) : hit a b p q = hit a b q p := by
  unfold hit
  rw [Bool.or_comm, Bool.and_comm (p == b), Bool.and_comm (p == a)]

theorem nsign_comm (l p q : Nat) : nsign l p q = nsign l q p := by
  unfold nsign
  rw [hit_comm _ _ p q, hit_comm _ _ p q]

theorem kmat_comm (m : Nat → Int) (p q : Nat) : kmat m p q = kmat m q p := by
  unfold kmat
  exact sumTo_congr fun l _ => by rw [nsign_comm]

theorem round_alg (den G k q r : Int) (h : r + den * q = 2 ^ 40 * G) :
    2 ^ 40 * (2 ^ 21 * G + den * k) = den * 2 ^ 21 * (q + 2 ^ 19 * k) + 2 ^ 21 * r := by
  have e1 : (2 : Int) ^ 40 * (2 ^ 21 * G + den * k) = 2 ^ 21 * (2 ^ 40 * G) + 2 ^ 40 * (den * k) := by
    rw [Int.mul_add, Int.mul_left_comm]
  have e2 : den * 2 ^ 21 * (q + 2 ^ 19 * k) = 2 ^ 21 * (den * q) + 2 ^ 21 * (2 ^ 19 * (den * k)) := by
    rw [Int.mul_add, Int.mul_comm den (2 ^ 21), Int.mul_assoc, Int.mul_assoc,
      Int.mul_left_comm den (2 ^ 19) k]
  rw [e1, e2, ← h, Int.mul_add]
  omega

/-- The test of one control matrix proves the matrix inequality. -/
theorem marginB_sound (den : Int) (G : Nat → Nat → Int) (m : Nat → Int) (hden : 0 < den)
    (hG : ∀ p q, G p q = G q p) (h : marginB 16 den G m = true) : MarginOK 38 den G m := by
  intro x
  unfold marginB at h
  have hsym : SymmOn 12 (ent 12 (tab 12 (roundM 16 den G m))) := by
    intro p q hp hq
    rw [ent_tab 12 _ p q hp hq, ent_tab 12 _ q p hq hp]
    unfold roundM
    rw [hG p q, kmat_comm m p q]
    by_cases hpq : p = q
    · subst hpq; rfl
    · have hqp : ¬ q = p := fun e => hpq e.symm
      simp [hpq, hqp]
  have hpd := pdA_sound 12 1 _ (by decide) hsym h
  -- the form of the rounded matrix is nonnegative
  have hR : 0 ≤ qf 12 (roundM 16 den G m) x := by
    have e : qf 12 (ent 12 (tab 12 (roundM 16 den G m))) x = qf 12 (roundM 16 den G m) x :=
      qf_congr x fun i j hi hj => ent_tab 12 _ i j hi hj
    by_cases hx : ∃ i, i < 12 ∧ x i ≠ 0
    · have := hpd x hx
      omega
    · have hz : ∀ i, i < 12 → x i = 0 := fun i hi => by
        by_cases h0 : x i = 0
        · exact h0
        · exact absurd ⟨i, hi, h0⟩ hx
      rw [qf_zero _ hz]
      exact Int.le_refl _
  have hshift : qf 12 (roundM 16 den G m) x =
      qf 12 (fun p q => (2 ^ 40 * G p q) / den + 2 ^ 19 * kmat m p q) x - 16 * normSq 12 x := by
    rw [← qf_shift]
    rfl
  -- the exact matrix
  have hD : 0 < den * 2 ^ 21 := Int.mul_pos hden (by decide)
  have hexact : 2 ^ 40 * qf 12 (fun p q => 2 ^ 21 * G p q + den * kmat m p q) x =
      den * 2 ^ 21 * qf 12 (fun p q => (2 ^ 40 * G p q) / den + 2 ^ 19 * kmat m p q) x +
      qf 12 (fun p q => 2 ^ 21 * ((2 ^ 40 * G p q) % den)) x := by
    rw [← qf_smul, ← qf_lin]
    exact qf_congr x fun p q _ _ => round_alg den (G p q) (kmat m p q) _ _
      (Int.emod_add_ediv (2 ^ 40 * G p q) den)
  have hE := qf_bound 12 (den * 2 ^ 21) (fun p q => 2 ^ 21 * ((2 ^ 40 * G p q) % den)) x
    (fun p q _ _ => by
      dsimp only
      have h1 := Int.emod_nonneg (2 ^ 40 * G p q) (Int.ne_of_gt hden)
      have h2 := Int.emod_lt_of_pos (2 ^ 40 * G p q) hden
      have e : den * 2 ^ 21 = 2 ^ 21 * den := Int.mul_comm _ _
      constructor
      · have := Int.mul_nonneg (show (0 : Int) ≤ 2 ^ 21 by decide) h1
        omega
      · rw [e]
        exact Int.mul_le_mul_of_nonneg_left (Int.le_of_lt h2) (by decide))
  have hN := normSq_nonneg 12 x
  have hmul : den * 2 ^ 21 * (16 * normSq 12 x) ≤
      den * 2 ^ 21 * qf 12 (fun p q => (2 ^ 40 * G p q) / den + 2 ^ 19 * kmat m p q) x :=
    Int.mul_le_mul_of_nonneg_left (by omega) (Int.le_of_lt hD)
  have e16 : den * 2 ^ 21 * (16 * normSq 12 x) = 16 * (den * 2 ^ 21 * normSq 12 x) := by
    rw [Int.mul_left_comm]
  have e12 : ((12 : Nat) : Int) * (den * 2 ^ 21) * normSq 12 x = 12 * (den * 2 ^ 21 * normSq 12 x) := by
    rw [Int.mul_assoc]; rfl
  rw [e16] at hmul
  rw [e12] at hE
  omega

/-! ### The loop over the control matrices -/

theorem ctrlLoop_sound (test : Nat → Array Int → Bool) :
    ∀ (k t : Nat) (cur : Array Int) (rest : List (Array Int)),
      ctrlLoop test k t cur rest = true → ∀ s, t ≤ s → s < t + k → ∃ v, test s v = true := by
  intro k
  induction k with
  | zero => intro t cur rest _ s h1 h2; omega
  | succ k ih =>
    intro t cur rest h s h1 h2
    unfold ctrlLoop at h
    by_cases hc : test t cur = true
    · rw [if_pos hc] at h
      by_cases hs : s = t
      · subst hs; exact ⟨cur, hc⟩
      · exact ih _ _ _ h s (by omega) (by omega)
    · rw [if_neg hc] at h
      cases rest with
      | nil => simp at h
      | cons v rest' =>
        simp only [Bool.and_eq_true] at h
        by_cases hs : s = t
        · subst hs; exact ⟨v, h.1⟩
        · exact ih _ _ _ h.2 s (by omega) (by omega)

/-! ### Nets and boxes -/

theorem nmin_comm (p q : Nat) : p.min q = q.min p := Nat.min_comm p q
theorem nmax_comm (p q : Nat) : p.max q = q.max p := Nat.max_comm p q

theorem Net.at_comm (N : Net) (t p q : Nat) : N.at t p q = N.at t q p := by
  unfold Net.at
  rw [nmin_comm p q, nmax_comm p q]

theorem agreeB_sound {E : Array Mat} {N : Net} {n1 n2 : Nat} (h : agreeB E N n1 n2 = true) :
    NodeAgree E N n1 n2 := by
  intro k hk l hl p hp q hq
  unfold agreeB at h
  have h1 := allTo_sound (allTo_sound (allTo_sound (allTo_sound h k hk) l hl) p hp) q hq
  simp only [Bool.and_eq_true, decide_eq_true_eq] at h1
  exact h1

theorem netB_sound (c : Ctx) (I : Region → Inv × Inv) (B : Box) (i1 i2 : Nat) (reg : Region)
    (upper : Bool) (ms : List (Array Int)) (h : c.netB 16 I B i1 i2 reg upper ms = true) :
    c.NetOK 38 B i1 i2 reg upper := by
  unfold Ctx.netB at h
  simp only [Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨hden, hag⟩, hloop⟩ := h
  refine ⟨_, hden, agreeB_sound hag, ?_⟩
  intro t ht
  obtain ⟨v, hv⟩ := ctrlLoop_sound _ _ _ _ _ hloop t (Nat.zero_le _) (by omega)
  exact ⟨mvec v, marginB_sound _ _ _ hden (Net.at_comm _ t) hv⟩

theorem leafB_sound (c : Ctx) (I : Region → Inv × Inv) (B : Box) (ms : List (List (Array Int)))
    (h : c.leafB 16 I B ms = true) : c.LeafOK 38 B := by
  unfold Ctx.leafB at h
  simp only [Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨hp, ha⟩, hb⟩, hc1⟩, hc2⟩, hside⟩, hin⟩, hout⟩ := h
  refine ⟨_, _, hp, ha, hb, hc1, hc2, hside, ?_, ?_⟩
  · intro hlt
    rcases hin with h | h
    · rw [hlt] at h; exact absurd h (by decide)
    · exact ⟨netB_sound _ _ _ _ _ _ _ _ h.1, netB_sound _ _ _ _ _ _ _ _ h.2⟩
  · intro hlt
    rcases hout with h | h
    · rw [hlt] at h; exact absurd h (by decide)
    · exact ⟨netB_sound _ _ _ _ _ _ _ _ h.1, netB_sound _ _ _ _ _ _ _ _ h.2⟩

theorem wallB_sound (c : Ctx) (I : Inv) (B : Box) (u : Unit) (h : c.wallB I B u = true) :
    c.WallOK B := by
  unfold Ctx.wallB at h
  simp only [Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨hp, ha⟩, hb⟩, hc1⟩, hc2⟩, hc0⟩, hden⟩, hag⟩, hpos⟩ := h
  exact ⟨_, _, _, hp, ha, hb, hc1, hc2, hc0, _, hden, hag, hpos⟩

/-! ### Covering -/

theorem halves_cover (B : Box) (d : Bool) (z1 z2 : Q) (h : B.contains z1 z2) :
    (B.halves d).1.contains z1 z2 ∨ (B.halves d).2.contains z1 z2 := by
  obtain ⟨h1, h2, h3, h4⟩ := h
  cases d
  · rcases Q.le_total z2 ((B.a2 + B.b2) * half) with h | h
    · exact Or.inl ⟨h1, h2, h3, h⟩
    · exact Or.inr ⟨h1, h2, h, h4⟩
  · rcases Q.le_total z1 ((B.a1 + B.b1) * half) with h | h
    · exact Or.inl ⟨h1, h, h3, h4⟩
    · exact Or.inr ⟨h, h2, h3, h4⟩

/-- The boxes at the leaves of a tree of halvings of `B`. -/
def leavesOf {α : Type} : Box → Tree α → List Box
  | B, .leaf _ => [B]
  | B, .split d l r => leavesOf (B.halves d).1 l ++ leavesOf (B.halves d).2 r

theorem treeB_sound {α : Type} {leaf : Box → α → Bool} {P : Box → Prop}
    (hleaf : ∀ B a, leaf B a = true → P B) :
    ∀ (T : Tree α) (B : Box), treeB leaf B T = true →
      (∀ B', B' ∈ leavesOf B T → P B') ∧
      ∀ z1 z2, B.contains z1 z2 → ∃ B', B' ∈ leavesOf B T ∧ B'.contains z1 z2 := by
  intro T
  induction T with
  | leaf a =>
    intro B h
    refine ⟨?_, ?_⟩
    · intro B' hB'
      rw [leavesOf, List.mem_singleton] at hB'
      rw [hB']; exact hleaf B a h
    · intro z1 z2 hz
      exact ⟨B, by rw [leavesOf, List.mem_singleton], hz⟩
  | split d l r ihl ihr =>
    intro B h
    simp only [treeB, Bool.and_eq_true] at h
    have hl := ihl _ h.1
    have hr := ihr _ h.2
    refine ⟨?_, ?_⟩
    · intro B' hB'
      rw [leavesOf, List.mem_append] at hB'
      rcases hB' with hm | hm
      · exact hl.1 B' hm
      · exact hr.1 B' hm
    · intro z1 z2 hz
      rcases halves_cover B d z1 z2 hz with hc | hc
      · obtain ⟨B', hm, hc'⟩ := hl.2 z1 z2 hc
        exact ⟨B', by rw [leavesOf, List.mem_append]; exact Or.inl hm, hc'⟩
      · obtain ⟨B', hm, hc'⟩ := hr.2 z1 z2 hc
        exact ⟨B', by rw [leavesOf, List.mem_append]; exact Or.inr hm, hc'⟩

/-- A point between the first and a later entry of a list of cut points lies between two
neighbours. -/
theorem chain_find (c : Array Q) (z : Q) : ∀ n, Q.le (c.getD 0 0) z = true →
    Q.le z (c.getD (n+1) 0) = true →
    ∃ i, i ≤ n ∧ Q.le (c.getD i 0) z = true ∧ Q.le z (c.getD (i+1) 0) = true := by
  intro n
  induction n with
  | zero => intro h0 h1; exact ⟨0, Nat.le_refl _, h0, h1⟩
  | succ n ih =>
    intro h0 h1
    rcases Q.le_total z (c.getD (n+1) 0) with h | h
    · obtain ⟨i, hi, ha, hb⟩ := ih h0 h
      exact ⟨i, Nat.le_succ_of_le hi, ha, hb⟩
    · exact ⟨n+1, Nat.le_refl _, h, h1⟩

/-- The boxes at the leaves of all trees of a grid. -/
def gridBoxes {α : Type} [Inhabited α] (c1 c2 : Array Q) (trees : Array (Tree α)) : List Box :=
  (List.range ((c1.size - 1) * (c2.size - 1))).flatMap fun idx =>
    leavesOf ⟨c1.getD (idx / (c2.size - 1)) 0, c1.getD (idx / (c2.size - 1) + 1) 0,
              c2.getD (idx % (c2.size - 1)) 0, c2.getD (idx % (c2.size - 1) + 1) 0⟩
      (trees.getD idx default)

theorem gridB_sound {α : Type} [Inhabited α] {leaf : Box → α → Bool} {P : Box → Prop}
    (hleaf : ∀ B a, leaf B a = true → P B) (c1 c2 : Array Q) (trees : Array (Tree α))
    (h : gridB leaf c1 c2 trees = true) (s1 : 2 ≤ c1.size) (s2 : 2 ≤ c2.size) :
    (∀ B, B ∈ gridBoxes c1 c2 trees → P B) ∧
    ∀ z1 z2 : Q, Q.le (c1.getD 0 0) z1 = true → Q.le z1 (c1.getD (c1.size - 1) 0) = true →
      Q.le (c2.getD 0 0) z2 = true → Q.le z2 (c2.getD (c2.size - 1) 0) = true →
      ∃ B, B ∈ gridBoxes c1 c2 trees ∧ B.contains z1 z2 := by
  unfold gridB at h
  refine ⟨?_, ?_⟩
  · intro B hB
    unfold gridBoxes at hB
    rw [List.mem_flatMap] at hB
    obtain ⟨idx, hidx, hm⟩ := hB
    exact (treeB_sound hleaf _ _ (parAll_sound h idx (List.mem_range.1 hidx))).1 B hm
  · intro z1 z2 a1 b1 a2 b2
    have e1 : c1.size - 2 + 1 = c1.size - 1 := by omega
    have e2 : c2.size - 2 + 1 = c2.size - 1 := by omega
    rw [← e1] at b1
    rw [← e2] at b2
    obtain ⟨i, hi, ia, ib⟩ := chain_find c1 z1 _ a1 b1
    obtain ⟨j, hj, ja, jb⟩ := chain_find c2 z2 _ a2 b2
    have hj' : j < c2.size - 1 := by omega
    have hi' : i < c1.size - 1 := by omega
    have hlt := idx_lt hi' hj'
    have ht := parAll_sound h (i * (c2.size - 1) + j) hlt
    have hc : (⟨c1.getD ((i * (c2.size - 1) + j) / (c2.size - 1)) 0,
                c1.getD ((i * (c2.size - 1) + j) / (c2.size - 1) + 1) 0,
                c2.getD ((i * (c2.size - 1) + j) % (c2.size - 1)) 0,
                c2.getD ((i * (c2.size - 1) + j) % (c2.size - 1) + 1) 0⟩ : Box).contains z1 z2 := by
      rw [idx_div hj', idx_mod hj']
      exact ⟨ia, ib, ja, jb⟩
    obtain ⟨B', hm, hc'⟩ := (treeB_sound hleaf _ _ ht).2 z1 z2 hc
    refine ⟨B', ?_, hc'⟩
    unfold gridBoxes
    rw [List.mem_flatMap]
    exact ⟨_, List.mem_range.2 hlt, hm⟩

/-! ### One file -/

theorem Slab.coverB_sound (s : Slab) (I : Region → Inv × Inv) (h : Hints)
    (hc : s.coverB 16 I h = true) :
    ∃ L : List Box, (∀ B, B ∈ L → s.ctx.LeafOK 38 B) ∧
      ∀ z1 z2 : Q, Q.le (-s.dp) z1 = true → Q.le z1 X = true → Q.le 0 z2 = true →
        Q.le z2 X = true → ∃ B, B ∈ L ∧ B.contains z1 z2 := by
  unfold Slab.coverB at hc
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hc
  obtain ⟨⟨⟨⟨⟨⟨s1, s2⟩, e1⟩, e2⟩, e3⟩, e4⟩, hg⟩ := hc
  have hs := gridB_sound (fun B a hl => leafB_sound s.ctx I B a hl) _ _ _ hg s1 s2
  refine ⟨_, hs.1, ?_⟩
  intro z1 z2 h1 h2 h3 h4
  refine hs.2 z1 z2 ?_ ?_ ?_ ?_
  · rw [e1]; exact h1
  · rw [e2]; exact h2
  · rw [e3]; exact h3
  · rw [e4]; exact h4

theorem Slab.wallCoverB_sound (s : Slab) (I : Inv) (h : Hints)
    (hc : s.wallCoverB I h = true) :
    ∃ L : List Box, (∀ B, B ∈ L → s.ctx.WallOK B) ∧
      ∀ z1 t : Q, Q.le (-s.dp) z1 = true → Q.le z1 (-s.dm) = true → Q.le 0 t = true →
        Q.le t X = true → ∃ B, B ∈ L ∧ B.contains z1 t := by
  unfold Slab.wallCoverB at hc
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hc
  obtain ⟨⟨⟨⟨⟨⟨s1, s2⟩, e1⟩, e2⟩, e3⟩, e4⟩, hg⟩ := hc
  have hs := gridB_sound (fun B a hl => wallB_sound s.ctx I B a hl) _ _ _ hg s1 s2
  refine ⟨_, hs.1, ?_⟩
  intro z1 t h1 h2 h3 h4
  refine hs.2 z1 t ?_ ?_ ?_ ?_
  · rw [e1]; exact h1
  · rw [e2]; exact h2
  · rw [e3]; exact h3
  · rw [e4]; exact h4

/-- A file that passes the test satisfies the finite statements of Section 4.3 with the
margin `2^-38`. -/
theorem Slab.check_sound (s : Slab) (h : Hints) (hc : s.check h = true) : s.Certified 38 := by
  unfold Slab.check Slab.checkWith at hc
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hc
  obtain ⟨⟨⟨⟨⟨⟨⟨h0, h1⟩, h2⟩, h3⟩, h4⟩, h5⟩, hcov⟩, hwall⟩ := hc
  exact ⟨h0, h1, h2, h3, h4, h5, s.coverB_sound _ h hcov, s.wallCoverB_sound _ h hwall⟩

/-! ### The unbounded region -/

theorem farG_comm (p q : Nat) : farG p q = farG q p := by
  unfold farG
  rw [nmin_comm p q, nmax_comm p q]

theorem farB_sound (m : Array Int) (h : farB 16 m = true) : FarOK 38 := by
  unfold farB at h
  simp only [Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨hpos, hag⟩, hm⟩ := h
  exact ⟨_, _, hpos, hag, mvec m, marginB_sound _ _ _ hpos farG_comm hm⟩

end Payne
