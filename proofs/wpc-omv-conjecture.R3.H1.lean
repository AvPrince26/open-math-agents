import OMAReductions.R_wpc_omv_conjecture_R3

/-!
# Proof of `OMA.R_wpc_omv_conjecture_R3.H1`

Finite sampling / Chernoff-type counting lemma (purely integral):
assign weight `w(r) = 2` if `p x r = false` and `1` otherwise.
For each `x`, `∑ u : Fin (2 * k) → R, ∏ i, w (u i) = (N + q)^(2k)`, where `3q ≤ N`,
so `9^k * |bad x| ≤ 8^k * N^(2k)`. Summing over `x : X` with `|X| * 8^k < 9^k` yields
`|⋃ x, bad x| < N^(2k)`, hence a good tuple `u` exists.
-/

theorem OMA.solution : OMA.R_wpc_omv_conjecture_R3.H1 := by
  classical
  intro X R _ _ _ p k hX hp
  let U := Fin (2 * k) → R
  let bad (x : X) : Finset U :=
    Finset.univ.filter fun u => k ≤ (Finset.univ.filter fun i => p x (u i) = false).card
  have hbad_le : ∀ x : X, 9 ^ k * (bad x).card ≤ 8 ^ k * (Fintype.card R) ^ (2 * k) := by
    intro x
    let N := Fintype.card R
    let q := (Finset.univ.filter fun r => p x r = false).card
    have hq_add : (Finset.univ.filter fun r => p x r = true).card + q = N := by
      have hpart := Finset.sum_filter_add_sum_filter_not (Finset.univ : Finset R)
        (fun r => p x r = true) (fun _ => (1 : ℕ))
      have hfilt : (Finset.univ.filter fun r => ¬ p x r = true) =
          Finset.univ.filter fun r => p x r = false := by
        ext r; simp
      rw [hfilt] at hpart
      simpa [q, N] using hpart
    have h3q : 3 * q ≤ N := by
      have := hp x
      omega
    let w : R → ℕ := fun r => if p x r = false then 2 else 1
    have hsum_w : ∑ r : R, w r = N + q := by
      calc ∑ r : R, w r
          = ∑ r : R, (1 + if p x r = false then 1 else 0) :=
            Finset.sum_congr rfl fun r _ => by dsimp [w]; split_ifs <;> rfl
        _ = (∑ _r : R, 1) + ∑ r : R, (if p x r = false then 1 else 0) := Finset.sum_add_distrib
        _ = N + q := by simp [N, q]
    have hprod_eq : ∀ u : U,
        ∏ i : Fin (2 * k), w (u i) = 2 ^ (Finset.univ.filter fun i => p x (u i) = false).card := by
      intro u
      rw [← Finset.prod_filter_mul_prod_filter_not (s := (Finset.univ : Finset (Fin (2 * k))))
        (p := fun i => p x (u i) = false)]
      have h1 : ∏ i ∈ Finset.univ.filter (fun i => p x (u i) = false), w (u i) =
          2 ^ (Finset.univ.filter fun i => p x (u i) = false).card := by
        rw [Finset.prod_congr rfl (g := fun _ => (2 : ℕ))
          (fun i hi => by simp [w, (Finset.mem_filter.mp hi).2])]
        simp
      have h2 : ∏ i ∈ Finset.univ.filter (fun i => ¬ p x (u i) = false), w (u i) = 1 :=
        Finset.prod_eq_one fun i hi => by simp [w, (Finset.mem_filter.mp hi).2]
      rw [h1, h2, mul_one]
    have hsum_all : ∑ u : U, ∏ i : Fin (2 * k), w (u i) = (N + q) ^ (2 * k) := by
      rw [← Fintype.prod_sum (fun (_ : Fin (2 * k)) (r : R) => w r)]
      simp [hsum_w]
    have hmarkov : 2 ^ k * (bad x).card ≤ (N + q) ^ (2 * k) := by
      rw [← hsum_all]
      calc 2 ^ k * (bad x).card
          = ∑ _u ∈ bad x, 2 ^ k := by simp [mul_comm]
        _ ≤ ∑ u ∈ bad x, ∏ i : Fin (2 * k), w (u i) := by
            refine Finset.sum_le_sum fun u hu => ?_
            rw [hprod_eq u]
            exact Nat.pow_le_pow_right (by omega) (Finset.mem_filter.mp hu).2
        _ ≤ ∑ u : U, ∏ i : Fin (2 * k), w (u i) :=
            Finset.sum_le_univ_sum_of_nonneg fun _ => Nat.zero_le _
    have h9 : 9 ^ k * (2 ^ k * (bad x).card) ≤ 2 ^ k * (8 ^ k * N ^ (2 * k)) := by
      calc 9 ^ k * (2 ^ k * (bad x).card)
          ≤ 9 ^ k * (N + q) ^ (2 * k) := Nat.mul_le_mul_left _ hmarkov
        _ = (3 * (N + q)) ^ (2 * k) := by
            rw [mul_pow, pow_mul 3, show (3 : ℕ) ^ 2 = 9 by decide]
        _ ≤ (4 * N) ^ (2 * k) := Nat.pow_le_pow_left (by omega) _
        _ = 2 ^ k * (8 ^ k * N ^ (2 * k)) := by
            rw [mul_pow, pow_mul 4, show (4 : ℕ) ^ 2 = 2 * 8 by decide, mul_pow, mul_assoc]
    have h2pos : 0 < 2 ^ k := by positivity
    exact Nat.le_of_mul_le_mul_left (by linarith) h2pos
  have hunion : (Finset.univ.biUnion bad).card < Fintype.card U := by
    have hNpos : 0 < (Fintype.card R) ^ (2 * k) := by positivity
    have hle : 9 ^ k * (Finset.univ.biUnion bad).card ≤
        Fintype.card X * 8 ^ k * (Fintype.card R) ^ (2 * k) := by
      calc 9 ^ k * (Finset.univ.biUnion bad).card
          ≤ 9 ^ k * ∑ x : X, (bad x).card :=
            Nat.mul_le_mul_left _ Finset.card_biUnion_le
        _ = ∑ x : X, 9 ^ k * (bad x).card := Finset.mul_sum ..
        _ ≤ ∑ _x : X, 8 ^ k * (Fintype.card R) ^ (2 * k) :=
            Finset.sum_le_sum fun x _ => hbad_le x
        _ = Fintype.card X * 8 ^ k * (Fintype.card R) ^ (2 * k) := by
            simp [mul_assoc]
    have hlt : 9 ^ k * (Finset.univ.biUnion bad).card < 9 ^ k * (Fintype.card R) ^ (2 * k) :=
      lt_of_le_of_lt hle (Nat.mul_lt_mul_of_pos_right hX hNpos)
    have hcardU : Fintype.card U = (Fintype.card R) ^ (2 * k) := by
      simp [U]
    rw [hcardU]
    exact Nat.lt_of_mul_lt_mul_left hlt
  have hne : (Finset.univ \ Finset.univ.biUnion bad).Nonempty := by
    rw [Finset.nonempty_iff_ne_empty]
    intro hemp
    have hsub : (Finset.univ : Finset U) ⊆ Finset.univ.biUnion bad :=
      Finset.sdiff_eq_empty_iff_subset.mp hemp
    exact hunion.not_ge (Finset.card_le_card hsub)
  obtain ⟨u, hu⟩ := hne
  refine ⟨u, fun x => ?_⟩
  have hnot : u ∉ bad x := fun h =>
    (Finset.mem_sdiff.mp hu).2 (Finset.mem_biUnion.mpr ⟨x, Finset.mem_univ x, h⟩)
  simpa [bad] using hnot
