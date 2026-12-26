import OMAReductions.R_oeis_a221902_R2

namespace OMA.P_oeis_a221902_R2_H1

/-- Multiplication in the ring of Eisenstein integers `ℤ[ω]`, represented as `(a, b) ↦ a + b·ω`
with `ω² = -1 - ω`. -/
private def emul (x y : ℤ × ℤ) : ℤ × ℤ :=
  (x.1 * y.1 - x.2 * y.2, x.1 * y.2 + x.2 * y.1 - x.2 * y.2)

/-- Complex conjugation in `ℤ[ω]`: `conj (a + b·ω) = (a - b) - b·ω`. -/
private def econj (x : ℤ × ℤ) : ℤ × ℤ :=
  (x.1 - x.2, -x.2)

private lemma emul_comm (x y : ℤ × ℤ) : emul x y = emul y x := by
  ext <;> simp [emul] <;> ring

private lemma emul_assoc (x y z : ℤ × ℤ) : emul (emul x y) z = emul x (emul y z) := by
  ext <;> simp [emul] <;> ring

private lemma emul_add_left (x y z : ℤ × ℤ) : emul (x + y) z = emul x z + emul y z := by
  ext <;> simp [emul] <;> ring

private lemma emul_add_right (x y z : ℤ × ℤ) : emul x (y + z) = emul x y + emul x z := by
  ext <;> simp [emul] <;> ring

private lemma emul_zero_left (x : ℤ × ℤ) : emul (0, 0) x = (0, 0) := by
  ext <;> simp [emul]

private lemma emul_zero_right (x : ℤ × ℤ) : emul x (0, 0) = (0, 0) := by
  ext <;> simp [emul]

private lemma econj_add (x y : ℤ × ℤ) : econj (x + y) = econj x + econj y := by
  ext <;> simp [econj] <;> ring

private lemma econj_zero : econj (0, 0) = (0, 0) := by
  ext <;> simp [econj]

private lemma econj_mul (x y : ℤ × ℤ) : econj (emul x y) = emul (econj x) (econj y) := by
  ext <;> simp [emul, econj] <;> ring

private lemma emul_econj_self (x : ℤ × ℤ) :
    emul x (econj x) = (x.1 ^ 2 - x.1 * x.2 + x.2 ^ 2, 0) := by
  ext <;> simp [emul, econj] <;> ring

private lemma emul_sum_right {α : Type*} (s : Finset α) (x : ℤ × ℤ) (f : α → ℤ × ℤ) :
    emul x (∑ a ∈ s, f a) = ∑ a ∈ s, emul x (f a) := by
  classical
  induction s using Finset.induction_on with
  | empty => exact emul_zero_right x
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha, emul_add_right, ih]

private lemma emul_sum_left {α : Type*} (s : Finset α) (f : α → ℤ × ℤ) (y : ℤ × ℤ) :
    emul (∑ a ∈ s, f a) y = ∑ a ∈ s, emul (f a) y := by
  rw [emul_comm, emul_sum_right]
  exact Finset.sum_congr rfl (fun _ _ => emul_comm _ _)

private lemma econj_sum {α : Type*} (s : Finset α) (f : α → ℤ × ℤ) :
    econj (∑ a ∈ s, f a) = ∑ a ∈ s, econj (f a) := by
  classical
  induction s using Finset.induction_on with
  | empty => exact econj_zero
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha, econj_add, ih]

private lemma even_card_of_involution {α : Type*} [DecidableEq α] (s : Finset α) (f : α → α)
    (hmem : ∀ x ∈ s, f x ∈ s) (hinv : ∀ x ∈ s, f (f x) = x) (hne : ∀ x ∈ s, f x ≠ x) :
    Even s.card := by
  induction hn : s.card using Nat.strong_induction_on generalizing s with
  | h n ih =>
    rcases s.eq_empty_or_nonempty with rfl | ⟨x, hx⟩
    · rw [← hn]; exact ⟨0, rfl⟩
    · let t := (s.erase x).erase (f x)
      have hfx : f x ∈ s := hmem x hx
      have hfx_ne : f x ≠ x := hne x hx
      have hfx_in : f x ∈ s.erase x := Finset.mem_erase.mpr ⟨hfx_ne, hfx⟩
      have ht_card : t.card + 2 = s.card := by
        have h1 : (s.erase x).card + 1 = s.card := Finset.card_erase_add_one hx
        have h2 : t.card + 1 = (s.erase x).card := Finset.card_erase_add_one hfx_in
        omega
      have ht_even : Even t.card := by
        refine ih t.card (by omega) t ?_ ?_ ?_ rfl
        · intro y hy
          have hy1 : y ≠ f x := (Finset.mem_erase.mp hy).1
          have hy2 : y ≠ x := (Finset.mem_erase.mp (Finset.mem_erase.mp hy).2).1
          have hys : y ∈ s := (Finset.mem_erase.mp (Finset.mem_erase.mp hy).2).2
          refine Finset.mem_erase.mpr ⟨?_, Finset.mem_erase.mpr ⟨?_, hmem y hys⟩⟩
          · intro h
            apply hy2
            have := congrArg f h
            rw [hinv y hys, hinv x hx] at this
            exact this
          · intro h
            apply hy1
            have := congrArg f h
            rw [hinv y hys] at this
            exact this
        · intro y hy
          exact hinv y (Finset.mem_erase.mp (Finset.mem_erase.mp hy).2).2
        · intro y hy
          exact hne y (Finset.mem_erase.mp (Finset.mem_erase.mp hy).2).2
      rw [← hn, ← ht_card]
      exact ht_even.add ⟨1, rfl⟩

private lemma gauss_cubic_two (q : ℕ) (hq : q.Prime) (hq3 : q % 3 = 1)
    (hz : ∃ z : ZMod q, z ^ 3 = 2) :
    ∃ a b : ℕ, a ^ 2 + 27 * b ^ 2 = q := by
  classical
  have : Fact q.Prime := ⟨hq⟩
  have hq2 : q ≠ 2 := by intro h; subst h; omega
  have hq_odd : q % 2 = 1 := by
    have := hq.eq_two_or_odd
    omega
  have hq_ge7 : 7 ≤ q := by
    have h2 := hq.two_le
    by_contra hlt
    push Not at hlt
    interval_cases q <;> simp_all
  have hm_eq : 3 * ((q - 1) / 3) = q - 1 := by omega
  have hm_even : Even ((q - 1) / 3) := by
    refine ⟨(q - 1) / 6, ?_⟩
    omega
  -- Choose a generator g of (ZMod q)ˣ
  obtain ⟨g, hg⟩ := IsCyclic.exists_generator (α := (ZMod q)ˣ)
  have hcard_u : Fintype.card (ZMod q)ˣ = q - 1 := by
    rw [ZMod.card_units_eq_totient, Nat.totient_prime hq]
  have hord_g : orderOf g = q - 1 := by
    rw [orderOf_eq_card_of_forall_mem_zpowers hg, Nat.card_eq_fintype_card, hcard_u]
  let m : ℕ := (q - 1) / 3
  let ω : (ZMod q)ˣ := g ^ m
  have hω3 : ω ^ 3 = 1 := by
    change (g ^ m) ^ 3 = 1
    rw [← pow_mul, show m * 3 = q - 1 by omega, ← hord_g, pow_orderOf_eq_one]
  have hω_ne1 : ω ≠ 1 := by
    intro h
    have hdvd : orderOf g ∣ m := orderOf_dvd_of_pow_eq_one h
    rw [hord_g] at hdvd
    have hm_pos : 0 < m := by omega
    have hle := Nat.le_of_dvd hm_pos hdvd
    omega
  have hω2_ne1 : ω ^ 2 ≠ 1 := by
    intro h
    have h1 : (g ^ m) ^ 2 = 1 := h
    rw [← pow_mul] at h1
    have hdvd : orderOf g ∣ m * 2 := orderOf_dvd_of_pow_eq_one h1
    rw [hord_g] at hdvd
    have hm2_pos : 0 < m * 2 := by omega
    have hle := Nat.le_of_dvd hm2_pos hdvd
    omega
  have hω2_ne_ω : ω ^ 2 ≠ ω := by
    intro h
    apply hω_ne1
    have : ω * ω = ω * 1 := by simpa [sq] using h
    exact mul_left_cancel this
  -- Cubic character values in (ZMod q)ˣ: ψ u = u ^ m ∈ {1, ω, ω²}
  let ψ : (ZMod q)ˣ →* (ZMod q)ˣ := powMonoidHom m
  have hψ_vals : ∀ u : (ZMod q)ˣ, ψ u = 1 ∨ ψ u = ω ∨ ψ u = ω ^ 2 := by
    intro u
    obtain ⟨k, rfl⟩ := hg u
    have h1 : ψ (g ^ k) = ω ^ k := by
      change (g ^ k) ^ m = (g ^ m) ^ k
      rw [← zpow_natCast, ← zpow_mul, ← zpow_natCast, ← zpow_mul, mul_comm]
    rw [h1]
    have hmod : ω ^ k = ω ^ (k % 3) := by
      have hk : 3 * (k / 3) + k % 3 = k := by omega
      conv_lhs => rw [← hk]
      rw [zpow_add, zpow_mul, show ω ^ (3 : ℤ) = 1 from by exact_mod_cast hω3, one_zpow, one_mul]
    rw [hmod]
    have h0 : 0 ≤ k % 3 := Int.emod_nonneg k (by decide)
    have h3 : k % 3 < 3 := Int.emod_lt_of_pos k (by decide)
    have hcases : k % 3 = 0 ∨ k % 3 = 1 ∨ k % 3 = 2 := by omega
    rcases hcases with hc | hc | hc
    · left; simp [hc]
    · right; left; simp [hc]
    · right; right; rw [hc]; rfl
  have hψ_neg1 : ψ (-1) = 1 := by
    change (-1 : (ZMod q)ˣ) ^ m = 1
    exact hm_even.neg_one_pow
  -- Cubic character χ : ZMod q → ℤ × ℤ
  let e0 : ℤ × ℤ := (1, 0)
  let e1 : ℤ × ℤ := (0, 1)
  let e2 : ℤ × ℤ := (-1, -1)
  let valOf : (ZMod q)ˣ → ℤ × ℤ := fun t =>
    if t = 1 then e0 else if t = ω then e1 else e2
  let χ : ZMod q → ℤ × ℤ := fun x =>
    if hx : x = 0 then (0, 0) else valOf (ψ (Units.mk0 x hx))
  have hval_1 : valOf 1 = e0 := by simp [valOf]
  have hval_ω : valOf ω = e1 := by simp [valOf, hω_ne1]
  have hval_ω2 : valOf (ω ^ 2) = e2 := by simp [valOf, hω2_ne1, hω2_ne_ω]
  have hval_mul : ∀ t₁ t₂ : (ZMod q)ˣ,
      (t₁ = 1 ∨ t₁ = ω ∨ t₁ = ω ^ 2) → (t₂ = 1 ∨ t₂ = ω ∨ t₂ = ω ^ 2) →
      valOf (t₁ * t₂) = emul (valOf t₁) (valOf t₂) := by
    intro t₁ t₂ h₁ h₂
    have hω4 : ω ^ 2 * ω ^ 2 = ω := by
      calc ω ^ 2 * ω ^ 2 = ω ^ 3 * ω := by group
        _ = ω := by rw [hω3, one_mul]
    have hω3' : ω * ω ^ 2 = 1 := by
      calc ω * ω ^ 2 = ω ^ 3 := by group
        _ = 1 := hω3
    have hω3'' : ω ^ 2 * ω = 1 := by
      calc ω ^ 2 * ω = ω ^ 3 := by group
        _ = 1 := hω3
    rcases h₁ with rfl | rfl | rfl <;> rcases h₂ with rfl | rfl | rfl <;>
      simp [hval_1, hval_ω, hval_ω2, hω4, hω3', hω3'', show ω * ω = ω ^ 2 from (sq ω).symm,
        e0, e1, e2, emul]
  have hval_inv : ∀ t : (ZMod q)ˣ,
      (t = 1 ∨ t = ω ∨ t = ω ^ 2) → valOf t⁻¹ = econj (valOf t) := by
    intro t ht
    have hinv1 : ω⁻¹ = ω ^ 2 := by
      apply inv_eq_of_mul_eq_one_right
      calc ω * ω ^ 2 = ω ^ 3 := by group
        _ = 1 := hω3
    have hinv2 : (ω ^ 2)⁻¹ = ω := by
      apply inv_eq_of_mul_eq_one_right
      calc ω ^ 2 * ω = ω ^ 3 := by group
        _ = 1 := hω3
    rcases ht with rfl | rfl | rfl <;>
      simp [hval_1, hval_ω, hval_ω2, hinv1, hinv2, e0, e1, e2, econj]
  have hχ_zero : χ 0 = (0, 0) := by simp [χ]
  have hχ_one : χ 1 = e0 := by
    simp [χ, hval_1]
  have hχ_mul : ∀ x y : ZMod q, χ (x * y) = emul (χ x) (χ y) := by
    intro x y
    by_cases hx : x = 0
    · subst hx; simp [hχ_zero, emul_zero_left]
    · by_cases hy : y = 0
      · subst hy; simp [hχ_zero, emul_zero_right]
      · have hxy : x * y ≠ 0 := mul_ne_zero hx hy
        simp only [χ, hx, hy, hxy, ↓reduceDIte]
        have hu : Units.mk0 (x * y) hxy = Units.mk0 x hx * Units.mk0 y hy := by ext; rfl
        rw [hu, map_mul]
        exact hval_mul _ _ (hψ_vals _) (hψ_vals _)
  have hχ_inv : ∀ x : ZMod q, χ x⁻¹ = econj (χ x) := by
    intro x
    by_cases hx : x = 0
    · subst hx; simp [hχ_zero, econj_zero]
    · have hxi : x⁻¹ ≠ 0 := inv_ne_zero hx
      simp only [χ, hx, hxi, ↓reduceDIte]
      have hu : Units.mk0 x⁻¹ hxi = (Units.mk0 x hx)⁻¹ := by ext; simp
      rw [hu, map_inv]
      exact hval_inv _ (hψ_vals _)
  have hχ_neg1 : χ (-1) = e0 := by
    have hne : (-1 : ZMod q) ≠ 0 := by
      intro h
      have : (1 : ZMod q) = 0 := by simpa using congrArg Neg.neg h
      exact one_ne_zero this
    simp only [χ, hne, ↓reduceDIte]
    have hu : Units.mk0 (-1 : ZMod q) hne = -1 := by ext; rfl
    rw [hu, hψ_neg1, hval_1]
  have hχ_neg : ∀ x : ZMod q, χ (-x) = χ x := by
    intro x
    rw [show -x = (-1) * x by ring, hχ_mul, hχ_neg1]
    ext <;> simp [e0, emul]
  have hχ_g : χ (g : ZMod q) = e1 := by
    have hne : (g : ZMod q) ≠ 0 := g.ne_zero
    simp only [χ, hne, ↓reduceDIte]
    have hu : Units.mk0 (g : ZMod q) hne = g := by ext; rfl
    rw [hu]
    exact hval_ω
  have hχ_sq : ∀ x : ZMod q, emul (χ x) (χ x) = econj (χ x) := by
    intro x
    by_cases hx : x = 0
    · subst hx; simp [hχ_zero, emul, econj]
    · simp only [χ, hx, ↓reduceDIte]
      rcases hψ_vals (Units.mk0 x hx) with h | h | h <;>
        simp [h, hval_1, hval_ω, hval_ω2, e0, e1, e2, emul, econj]
  have hχ_vals : ∀ x : ZMod q, x ≠ 0 → χ x = e0 ∨ χ x = e1 ∨ χ x = e2 := by
    intro x hx
    simp only [χ, hx, ↓reduceDIte]
    rcases hψ_vals (Units.mk0 x hx) with h | h | h
    · left; rw [h, hval_1]
    · right; left; rw [h, hval_ω]
    · right; right; rw [h, hval_ω2]
  have hχ_eq_zero_iff : ∀ x : ZMod q, χ x = (0, 0) ↔ x = 0 := by
    intro x
    constructor
    · intro h
      by_contra hx
      rcases hχ_vals x hx with hc | hc | hc <;> rw [hc] at h <;>
        simp [e0, e1, e2] at h
    · rintro rfl; exact hχ_zero
  -- Character sum ∑ x, χ x = (0, 0)
  have hsum_χ : ∑ x : ZMod q, χ x = (0, 0) := by
    set S := ∑ x : ZMod q, χ x
    have hfix : emul e1 S = S := by
      rw [← hχ_g, emul_sum_right]
      simp_rw [← hχ_mul]
      exact Fintype.sum_equiv (Equiv.mulLeft₀ (g : ZMod q) g.ne_zero) _ _ (fun _ => rfl)
    rcases S with ⟨r, s⟩
    have h1 := congrArg Prod.fst hfix
    have h2 := congrArg Prod.snd hfix
    simp [e1, emul] at h1 h2
    ext <;> dsimp <;> omega
  -- Jacobi sum J = ∑ x, χ x * χ (1 - x)
  let J : ℤ × ℤ := ∑ x : ZMod q, emul (χ x) (χ (1 - x))
  -- Prove J * conj(J) = (q, 0)
  have hJ_norm : emul J (econj J) = ((q : ℤ), 0) := by
    have h1 : emul J (econj J) =
        ∑ y : ZMod q, ∑ x : ZMod q,
          emul (emul (χ x) (χ (1 - x))) (emul (χ y⁻¹) (χ (1 - y)⁻¹)) := by
      rw [econj_sum, emul_sum_right]
      refine Finset.sum_congr rfl fun y _ => ?_
      rw [emul_sum_left]
      refine Finset.sum_congr rfl fun x _ => ?_
      rw [econj_mul, hχ_inv, hχ_inv]
    -- Drop y = 0 and y = 1 (their terms are 0), then reindex x = y * u
    let Y : Finset (ZMod q) := (Finset.univ.erase 0).erase 1
    have hY_sum : emul J (econj J) =
        ∑ u : ZMod q, emul (χ u) (∑ y ∈ Y, χ ((1 - y * u) * (1 - y)⁻¹)) := by
      rw [h1]
      have hdrop : ∑ y : ZMod q, ∑ x : ZMod q,
            emul (emul (χ x) (χ (1 - x))) (emul (χ y⁻¹) (χ (1 - y)⁻¹)) =
          ∑ y ∈ Y, ∑ x : ZMod q,
            emul (emul (χ x) (χ (1 - x))) (emul (χ y⁻¹) (χ (1 - y)⁻¹)) := by
        symm
        refine Finset.sum_subset (Finset.subset_univ _) fun y _ hy => ?_
        have hy01 : y = 0 ∨ y = 1 := by
          by_contra h
          push Not at h
          exact hy (Finset.mem_erase.mpr ⟨h.2, Finset.mem_erase.mpr ⟨h.1, Finset.mem_univ _⟩⟩)
        refine Finset.sum_eq_zero fun x _ => ?_
        rcases hy01 with rfl | rfl
        · simp [hχ_zero, emul_zero_left, emul_zero_right]
        · simp [hχ_zero, emul_zero_right]
      rw [hdrop]
      have hreindex : ∀ y ∈ Y,
          ∑ x : ZMod q, emul (emul (χ x) (χ (1 - x))) (emul (χ y⁻¹) (χ (1 - y)⁻¹)) =
          ∑ u : ZMod q, emul (χ u) (χ ((1 - y * u) * (1 - y)⁻¹)) := by
        intro y hy
        have hy1 : y ≠ 1 := (Finset.mem_erase.mp hy).1
        have hy0 : y ≠ 0 := (Finset.mem_erase.mp (Finset.mem_erase.mp hy).2).1
        refine Fintype.sum_equiv (Equiv.mulLeft₀ y hy0).symm _ _ fun x => ?_
        have hxy : y * ((Equiv.mulLeft₀ y hy0).symm x) = x := (Equiv.mulLeft₀ y hy0).apply_symm_apply x
        set u := (Equiv.mulLeft₀ y hy0).symm x
        rw [← hxy]
        have hmul1 : emul (χ (y * u)) (χ y⁻¹) = χ u := by
          rw [← hχ_mul, show y * u * y⁻¹ = u by field_simp [hy0]]
        have hmul2 : emul (χ (1 - y * u)) (χ (1 - y)⁻¹) = χ ((1 - y * u) * (1 - y)⁻¹) :=
          (hχ_mul _ _).symm
        rw [← hmul1, ← hmul2]
        -- Rearrange 4-fold associative commutative emul
        calc emul (emul (χ (y * u)) (χ (1 - y * u))) (emul (χ y⁻¹) (χ (1 - y)⁻¹))
            = emul (χ (y * u)) (emul (χ (1 - y * u)) (emul (χ y⁻¹) (χ (1 - y)⁻¹))) := by
              rw [emul_assoc]
          _ = emul (χ (y * u)) (emul (χ y⁻¹) (emul (χ (1 - y * u)) (χ (1 - y)⁻¹))) := by
              rw [← emul_assoc (χ (1 - y * u)), emul_comm (χ (1 - y * u)) (χ y⁻¹), emul_assoc]
          _ = emul (emul (χ (y * u)) (χ y⁻¹)) (emul (χ (1 - y * u)) (χ (1 - y)⁻¹)) := by
              rw [emul_assoc]
      rw [Finset.sum_congr rfl hreindex, Finset.sum_comm]
      refine Finset.sum_congr rfl fun u _ => ?_
      rw [emul_sum_right]
    -- Evaluate inner sum S(u) = ∑ y ∈ Y, χ ((1 - y * u) * (1 - y)⁻¹)
    have hY_card : Y.card = q - 2 := by
      have h10 : (1 : ZMod q) ≠ 0 := one_ne_zero
      have hmem1 : (1 : ZMod q) ∈ Finset.univ.erase (0 : ZMod q) :=
        Finset.mem_erase.mpr ⟨h10, Finset.mem_univ _⟩
      have hc1 : (Finset.univ.erase (0 : ZMod q)).card = q - 1 := by
        rw [Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, ZMod.card]
      rw [Finset.card_erase_of_mem hmem1, hc1]
      omega
    have hinner_one : ∑ y ∈ Y, χ ((1 - y * 1) * (1 - y)⁻¹) = ((q - 2 : ℤ), 0) := by
      have heq : ∀ y ∈ Y, χ ((1 - y * 1) * (1 - y)⁻¹) = e0 := by
        intro y hy
        have hy1 : y ≠ 1 := (Finset.mem_erase.mp hy).1
        have hsub : (1 : ZMod q) - y ≠ 0 := sub_ne_zero.mpr hy1.symm
        rw [mul_one, mul_inv_cancel₀ hsub, hχ_one]
      rw [Finset.sum_congr rfl heq, Finset.sum_const, hY_card]
      ext <;> simp [e0] <;> omega
    have hinner_other : ∀ u : ZMod q, u ≠ 0 → u ≠ 1 →
        ∑ y ∈ Y, χ ((1 - y * u) * (1 - y)⁻¹) = -(e0 + χ u) := by
      intro u hu0 hu1
      -- Bijection y ↦ (1 - y * u) * (1 - y)⁻¹ from Y to (univ.erase 1).erase u
      let Z : Finset (ZMod q) := (Finset.univ.erase 1).erase u
      have hbij : ∑ y ∈ Y, χ ((1 - y * u) * (1 - y)⁻¹) = ∑ z ∈ Z, χ z := by
        refine Finset.sum_bij (fun y _ => (1 - y * u) * (1 - y)⁻¹) ?_ ?_ ?_ ?_
        · intro y hy
          have hy1 : y ≠ 1 := (Finset.mem_erase.mp hy).1
          have hy0 : y ≠ 0 := (Finset.mem_erase.mp (Finset.mem_erase.mp hy).2).1
          have hsub : (1 : ZMod q) - y ≠ 0 := sub_ne_zero.mpr hy1.symm
          refine Finset.mem_erase.mpr ⟨?_, Finset.mem_erase.mpr ⟨?_, Finset.mem_univ _⟩⟩
          · intro h
            have h' : 1 - y * u = u * (1 - y) := by
              have := congrArg (· * (1 - y)) h
              simpa [div_eq_mul_inv, inv_mul_cancel_right₀ hsub] using this
            have : (1 : ZMod q) = u := by linear_combination h'
            exact hu1 this.symm
          · intro h
            have h' : 1 - y * u = 1 - y := by
              have := congrArg (· * (1 - y)) h
              simpa [inv_mul_cancel_right₀ hsub] using this
            have : y * (1 - u) = 0 := by linear_combination h'
            rcases mul_eq_zero.mp this with h0 | h1u
            · exact hy0 h0
            · exact hu1 (sub_eq_zero.mp h1u).symm
        · intro y₁ hy₁ y₂ hy₂ heq
          have h1 : (1 : ZMod q) - y₁ ≠ 0 := sub_ne_zero.mpr (Finset.mem_erase.mp hy₁).1.symm
          have h2 : (1 : ZMod q) - y₂ ≠ 0 := sub_ne_zero.mpr (Finset.mem_erase.mp hy₂).1.symm
          have hcross : (1 - y₁ * u) * (1 - y₂) = (1 - y₂ * u) * (1 - y₁) := by
            have := congrArg (fun t => t * (1 - y₁) * (1 - y₂)) heq
            rw [inv_mul_cancel_right₀ h1] at this
            have hr : (1 - y₂ * u) * (1 - y₂)⁻¹ * (1 - y₁) * (1 - y₂) = (1 - y₂ * u) * (1 - y₁) := by
              calc (1 - y₂ * u) * (1 - y₂)⁻¹ * (1 - y₁) * (1 - y₂)
                  = (1 - y₂ * u) * ((1 - y₂)⁻¹ * (1 - y₂)) * (1 - y₁) := by ring
                _ = (1 - y₂ * u) * 1 * (1 - y₁) := by rw [inv_mul_cancel₀ h2]
                _ = (1 - y₂ * u) * (1 - y₁) := by ring
            exact this.trans hr
          have hfac : (y₁ - y₂) * (1 - u) = 0 := by linear_combination hcross
          rcases mul_eq_zero.mp hfac with h12 | h1u
          · exact sub_eq_zero.mp h12
          · exact absurd (sub_eq_zero.mp h1u).symm hu1
        · intro z hz
          have hzu : z ≠ u := (Finset.mem_erase.mp hz).1
          have hz1 : z ≠ 1 := (Finset.mem_erase.mp (Finset.mem_erase.mp hz).2).1
          have hzu_ne : z - u ≠ 0 := sub_ne_zero.mpr hzu
          let y := (z - 1) * (z - u)⁻¹
          have hy1 : y ≠ 1 := by
            intro h
            have h' : z - 1 = z - u := by
              have := congrArg (· * (z - u)) h
              rw [one_mul, show y * (z - u) = z - 1 from inv_mul_cancel_right₀ hzu_ne (z - 1)] at this
              exact this
            have : (1 : ZMod q) = u := by linear_combination -h'
            exact hu1 this.symm
          have hy0 : y ≠ 0 := by
            intro h
            rcases mul_eq_zero.mp h with h0 | hinv
            · exact hz1 (sub_eq_zero.mp h0)
            · exact inv_ne_zero hzu_ne hinv
          refine ⟨y, Finset.mem_erase.mpr ⟨hy1, Finset.mem_erase.mpr ⟨hy0, Finset.mem_univ _⟩⟩, ?_⟩
          have hsub : (1 : ZMod q) - y ≠ 0 := sub_ne_zero.mpr hy1.symm
          have hnum : 1 - y * u = z * (1 - y) := by
            have : (1 - y * u) * (z - u) = z * (1 - y) * (z - u) := by
              have hyz : y * (z - u) = z - 1 := inv_mul_cancel_right₀ hzu_ne (z - 1)
              calc (1 - y * u) * (z - u) = (z - u) - u * (y * (z - u)) := by ring
                _ = (z - u) - u * (z - 1) := by rw [hyz]
                _ = z * ((z - u) - (z - 1)) := by ring
                _ = z * ((z - u) - y * (z - u)) := by rw [hyz]
                _ = z * (1 - y) * (z - u) := by ring
            exact mul_right_cancel₀ hzu_ne this
          rw [hnum, mul_inv_cancel_right₀ hsub]
        · intro _ _; rfl
      rw [hbij]
      have hZ_add : ∑ z ∈ Z, χ z + χ u + χ 1 = ∑ z : ZMod q, χ z := by
        have hu_mem : u ∈ Finset.univ.erase (1 : ZMod q) :=
          Finset.mem_erase.mpr ⟨hu1, Finset.mem_univ _⟩
        rw [Finset.sum_erase_add _ _ hu_mem, Finset.sum_erase_add _ _ (Finset.mem_univ (1 : ZMod q))]
      rw [hsum_χ, hχ_one] at hZ_add
      have h1 := congrArg Prod.fst hZ_add
      have h2 := congrArg Prod.snd hZ_add
      simp [e0] at h1 h2
      ext <;> simp [e0] <;> omega
    -- Split outer sum over u into u = 0, u = 1, and u ∈ Y
    rw [hY_sum]
    have hsplit : ∑ u : ZMod q, emul (χ u) (∑ y ∈ Y, χ ((1 - y * u) * (1 - y)⁻¹)) =
        emul (χ 0) (∑ y ∈ Y, χ ((1 - y * 0) * (1 - y)⁻¹)) +
        emul (χ 1) (∑ y ∈ Y, χ ((1 - y * 1) * (1 - y)⁻¹)) +
        ∑ u ∈ Y, emul (χ u) (∑ y ∈ Y, χ ((1 - y * u) * (1 - y)⁻¹)) := by
      have h1mem : (1 : ZMod q) ∈ Finset.univ.erase (0 : ZMod q) :=
        Finset.mem_erase.mpr ⟨one_ne_zero, Finset.mem_univ _⟩
      have hstep1 := Finset.add_sum_erase Finset.univ
        (fun u => emul (χ u) (∑ y ∈ Y, χ ((1 - y * u) * (1 - y)⁻¹))) (Finset.mem_univ (0 : ZMod q))
      have hstep2 := Finset.add_sum_erase (Finset.univ.erase (0 : ZMod q))
        (fun u => emul (χ u) (∑ y ∈ Y, χ ((1 - y * u) * (1 - y)⁻¹))) h1mem
      rw [← hstep1, ← hstep2, add_assoc]
    rw [hsplit, hχ_zero, emul_zero_left, show (0, 0) = (0 : ℤ × ℤ) from rfl, zero_add, hχ_one, hinner_one]
    have htail : ∑ u ∈ Y, emul (χ u) (∑ y ∈ Y, χ ((1 - y * u) * (1 - y)⁻¹)) =
        -(∑ u ∈ Y, χ u) - econj (∑ u ∈ Y, χ u) := by
      have hterm : ∀ u ∈ Y,
          emul (χ u) (∑ y ∈ Y, χ ((1 - y * u) * (1 - y)⁻¹)) = -χ u - econj (χ u) := by
        intro u hu
        have hu1 : u ≠ 1 := (Finset.mem_erase.mp hu).1
        have hu0 : u ≠ 0 := (Finset.mem_erase.mp (Finset.mem_erase.mp hu).2).1
        rw [hinner_other u hu0 hu1]
        have hneg : ∀ a b : ℤ × ℤ, emul a (-b) = -emul a b := by
          intro a b; ext <;> simp [emul] <;> ring
        rw [hneg, emul_add_right, hχ_sq]
        have he0 : emul (χ u) e0 = χ u := by ext <;> simp [e0, emul]
        rw [he0]
        ext <;> simp <;> ring
      rw [Finset.sum_congr rfl hterm, Finset.sum_sub_distrib, Finset.sum_neg_distrib, econj_sum]
    have hsumY : ∑ u ∈ Y, χ u = -e0 := by
      have h1mem : (1 : ZMod q) ∈ Finset.univ.erase (0 : ZMod q) :=
        Finset.mem_erase.mpr ⟨one_ne_zero, Finset.mem_univ _⟩
      have hstep1 := Finset.add_sum_erase Finset.univ χ (Finset.mem_univ (0 : ZMod q))
      have hstep2 := Finset.add_sum_erase (Finset.univ.erase (0 : ZMod q)) χ h1mem
      rw [hsum_χ, hχ_zero, show (0, 0) = (0 : ℤ × ℤ) from rfl, zero_add] at hstep1
      rw [hstep1, hχ_one] at hstep2
      change e0 + ∑ u ∈ Y, χ u = (0, 0) at hstep2
      ext
      · have := congrArg Prod.fst hstep2; simp [e0] at this ⊢; omega
      · have := congrArg Prod.snd hstep2; simp [e0] at this ⊢; omega
    rw [htail, hsumY]
    ext <;> simp [e0, emul, econj] <;> omega
  -- Cyclotomic numbers N c1 c2 = |{x : ZMod q | χ x = c1 ∧ χ (x + 1) = c2}|
  let N : (ℤ × ℤ) → (ℤ × ℤ) → ℕ := fun c₁ c₂ =>
    (Finset.univ.filter fun x : ZMod q => χ x = c₁ ∧ χ (x + 1) = c₂).card
  have hN_symm : ∀ c₁ c₂, N c₁ c₂ = N c₂ c₁ := by
    intro c₁ c₂
    refine Finset.card_bij (fun x _ => -(x + 1)) ?_ ?_ ?_
    · intro x hx
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx ⊢
      refine ⟨by rw [hχ_neg]; exact hx.2, ?_⟩
      rw [show -(x + 1) + 1 = -x by ring, hχ_neg]
      exact hx.1
    · intro x₁ _ x₂ _ h
      have := congrArg (fun t => -t - 1) h
      simpa using this
    · intro y hy
      refine ⟨-(y + 1), ?_, by ring⟩
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hy ⊢
      refine ⟨by rw [hχ_neg]; exact hy.2, ?_⟩
      rw [show -(y + 1) + 1 = -y by ring, hχ_neg]
      exact hy.1
  have hN_inv : ∀ c₁ c₂, c₁ ≠ (0, 0) → N c₁ c₂ = N (econj c₁) (emul (econj c₁) c₂) := by
    intro c₁ c₂ hc₁
    refine Finset.card_bij (fun x _ => x⁻¹) ?_ ?_ ?_
    · intro x hx
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx ⊢
      have hx0 : x ≠ 0 := by
        intro h0; rw [h0, hχ_zero] at hx; exact hc₁ hx.1.symm
      refine ⟨by rw [hχ_inv, hx.1], ?_⟩
      rw [show x⁻¹ + 1 = x⁻¹ * (x + 1) by field_simp [hx0]; ring, hχ_mul, hχ_inv, hx.1, hx.2]
    · intro x₁ _ x₂ _ h
      have := congrArg Inv.inv h
      simpa using this
    · intro y hy
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hy
      have hc₁' : econj c₁ ≠ (0, 0) := by
        intro h; apply hc₁; rcases c₁ with ⟨a, b⟩
        have h1 := congrArg Prod.fst h; have h2 := congrArg Prod.snd h
        simp [econj] at h1 h2; ext <;> dsimp <;> omega
      have hy0 : y ≠ 0 := by
        intro h0; rw [h0, hχ_zero] at hy; exact hc₁' hy.1.symm
      refine ⟨y⁻¹, ?_, inv_inv y⟩
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      have heconj_inv : ∀ t : ℤ × ℤ, econj (econj t) = t := by
        intro t; ext <;> simp [econj] <;> ring
      have hc₁_unit : emul c₁ (econj c₁) = e0 := by
        have hy_inv_ne : y⁻¹ ≠ 0 := inv_ne_zero hy0
        have := hχ_vals y⁻¹ hy_inv_ne
        have heq : χ y⁻¹ = c₁ := by rw [hχ_inv, hy.1, heconj_inv]
        rw [heq] at this
        rcases this with h | h | h <;> rw [h] <;> ext <;> simp [e0, e1, e2, emul, econj]
      refine ⟨by rw [hχ_inv, hy.1, heconj_inv], ?_⟩
      rw [show y⁻¹ + 1 = y⁻¹ * (y + 1) by field_simp [hy0]; ring, hχ_mul, hχ_inv, hy.1, hy.2,
        heconj_inv, ← emul_assoc, hc₁_unit]
      ext <;> simp [e0, emul]
  let A := N e0 e0
  let B := N e0 e1
  let C := N e0 e2
  let D := N e1 e2
  have hB1 : N e1 e0 = B := hN_symm e1 e0
  have hB2 : N e2 e2 = B := by
    have h := hN_inv e1 e0 (by decide)
    have h1 : econj e1 = e2 := by decide
    have h2 : emul e2 e0 = e2 := by decide
    rw [h1, h2] at h
    exact h.symm.trans hB1
  have hC1 : N e2 e0 = C := hN_symm e2 e0
  have hC2 : N e1 e1 = C := by
    have h := hN_inv e2 e0 (by decide)
    have h1 : econj e2 = e1 := by decide
    have h2 : emul e1 e0 = e1 := by decide
    rw [h1, h2] at h
    exact h.symm.trans hC1
  have hD1 : N e2 e1 = D := hN_symm e2 e1
  -- Sizes of cosets {x | χ x = c} are all equal to m = (q - 1) / 3
  let Cset : (ℤ × ℤ) → Finset (ZMod q) := fun c => Finset.univ.filter (fun x => χ x = c)
  have hC01 : (Cset e0).card = (Cset e1).card := by
    refine Finset.card_bij (fun x _ => (g : ZMod q) * x) ?_ ?_ ?_
    · intro x hx
      simp only [Cset, Finset.mem_filter, Finset.mem_univ, true_and] at hx ⊢
      rw [hχ_mul, hχ_g, hx]; decide
    · intro x₁ _ x₂ _ h
      exact mul_left_cancel₀ g.ne_zero h
    · intro y hy
      refine ⟨(g : ZMod q)⁻¹ * y, ?_, mul_inv_cancel_left₀ g.ne_zero y⟩
      simp only [Cset, Finset.mem_filter, Finset.mem_univ, true_and] at hy ⊢
      rw [hχ_mul, hχ_inv, hχ_g, hy]; decide
  have hC12 : (Cset e1).card = (Cset e2).card := by
    refine Finset.card_bij (fun x _ => (g : ZMod q) * x) ?_ ?_ ?_
    · intro x hx
      simp only [Cset, Finset.mem_filter, Finset.mem_univ, true_and] at hx ⊢
      rw [hχ_mul, hχ_g, hx]; decide
    · intro x₁ _ x₂ _ h
      exact mul_left_cancel₀ g.ne_zero h
    · intro y hy
      refine ⟨(g : ZMod q)⁻¹ * y, ?_, mul_inv_cancel_left₀ g.ne_zero y⟩
      simp only [Cset, Finset.mem_filter, Finset.mem_univ, true_and] at hy ⊢
      rw [hχ_mul, hχ_inv, hχ_g, hy]; decide
  have hC_sum : (Cset e0).card + (Cset e1).card + (Cset e2).card = q - 1 := by
    have hd01 : Disjoint (Cset e0) (Cset e1) :=
      Finset.disjoint_filter.mpr fun _ _ h1 h2 => by rw [h1] at h2; exact absurd h2 (by decide)
    have hd012 : Disjoint (Cset e0 ∪ Cset e1) (Cset e2) := by
      rw [Finset.disjoint_union_left]
      exact ⟨Finset.disjoint_filter.mpr fun _ _ h1 h2 => by rw [h1] at h2; exact absurd h2 (by decide),
             Finset.disjoint_filter.mpr fun _ _ h1 h2 => by rw [h1] at h2; exact absurd h2 (by decide)⟩
    have hunion : Cset e0 ∪ Cset e1 ∪ Cset e2 = Finset.univ.erase 0 := by
      ext x
      simp only [Cset, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and,
        Finset.mem_erase]
      constructor
      · rintro ((h | h) | h)
        · exact ⟨fun h0 => by rw [h0, hχ_zero] at h; exact absurd h (by decide), trivial⟩
        · exact ⟨fun h0 => by rw [h0, hχ_zero] at h; exact absurd h (by decide), trivial⟩
        · exact ⟨fun h0 => by rw [h0, hχ_zero] at h; exact absurd h (by decide), trivial⟩
      · rintro ⟨hx0, _⟩
        rcases hχ_vals x hx0 with h | h | h
        · exact Or.inl (Or.inl h)
        · exact Or.inl (Or.inr h)
        · exact Or.inr h
    rw [← Finset.card_union_of_disjoint hd01, ← Finset.card_union_of_disjoint hd012, hunion,
      Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, ZMod.card]
  have hC0_card : (Cset e0).card = m := by omega
  have hC1_card : (Cset e1).card = m := by omega
  -- Row sums: A + B + C = m - 1, and B + C + D = m
  have hrow : ∀ c : ℤ × ℤ,
      N c e0 + N c e1 + N c e2 = ((Cset c).erase (-1)).card := by
    intro c
    let F := fun d => Finset.univ.filter fun x : ZMod q => χ x = c ∧ χ (x + 1) = d
    have hd01 : Disjoint (F e0) (F e1) :=
      Finset.disjoint_filter.mpr fun _ _ h1 h2 => by rw [h1.2] at h2; exact absurd h2.2 (by decide)
    have hd012 : Disjoint (F e0 ∪ F e1) (F e2) := by
      rw [Finset.disjoint_union_left]
      exact ⟨Finset.disjoint_filter.mpr fun _ _ h1 h2 => by rw [h1.2] at h2; exact absurd h2.2 (by decide),
             Finset.disjoint_filter.mpr fun _ _ h1 h2 => by rw [h1.2] at h2; exact absurd h2.2 (by decide)⟩
    have hunion : F e0 ∪ F e1 ∪ F e2 = (Cset c).erase (-1) := by
      ext x
      simp only [F, Cset, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and,
        Finset.mem_erase]
      constructor
      · rintro ((⟨hc, h⟩ | ⟨hc, h⟩) | ⟨hc, h⟩) <;>
        · refine ⟨?_, hc⟩
          intro hx; subst hx; simp [hχ_zero] at h; exact absurd h (by decide)
      · rintro ⟨hx, hc⟩
        have hx1 : x + 1 ≠ 0 := by intro h; apply hx; linear_combination h
        rcases hχ_vals (x + 1) hx1 with h | h | h
        · exact Or.inl (Or.inl ⟨hc, h⟩)
        · exact Or.inl (Or.inr ⟨hc, h⟩)
        · exact Or.inr ⟨hc, h⟩
    change (F e0).card + (F e1).card + (F e2).card = _
    rw [← Finset.card_union_of_disjoint hd01, ← Finset.card_union_of_disjoint hd012, hunion]
  have hABC : A + B + C = m - 1 := by
    have h := hrow e0
    have hneg1 : (-1 : ZMod q) ∈ Cset e0 := by
      simp [Cset, hχ_neg1]
    rw [Finset.card_erase_of_mem hneg1, hC0_card] at h
    exact h
  have hBCD : B + C + D = m := by
    have h := hrow e1
    have hneg1 : (-1 : ZMod q) ∉ Cset e1 := by
      simp only [Cset, Finset.mem_filter, Finset.mem_univ, true_and, hχ_neg1]
      decide
    rw [Finset.erase_eq_of_notMem hneg1, hC1_card, hB1, hC2] at h
    exact h
  -- Express J in terms of A, B, C, D
  have hJ_val : J = ((A + 2 * D : ℤ) - 3 * C, 3 * (B : ℤ) - 3 * C) := by
    have hJ_shift : J = ∑ x : ZMod q, emul (χ x) (χ (x + 1)) := by
      refine Fintype.sum_equiv (Equiv.neg (ZMod q)) _ _ fun x => ?_
      rw [Equiv.neg_apply, hχ_neg, show (1 : ZMod q) - x = -x + 1 by ring]
    rw [hJ_shift]
    let f : ZMod q → ℤ × ℤ := fun x => emul (χ x) (χ (x + 1))
    let G0 := Finset.univ.filter fun x : ZMod q => f x = e0
    let G1 := Finset.univ.filter fun x : ZMod q => f x = e1
    let G2 := Finset.univ.filter fun x : ZMod q => f x = e2
    have hdisj01 : Disjoint G0 G1 :=
      Finset.disjoint_filter.mpr fun _ _ h1 h2 => by rw [h1] at h2; exact absurd h2 (by decide)
    have hdisj012 : Disjoint (G0 ∪ G1) G2 := by
      rw [Finset.disjoint_union_left]
      exact ⟨Finset.disjoint_filter.mpr fun _ _ h1 h2 => by rw [h1] at h2; exact absurd h2 (by decide),
             Finset.disjoint_filter.mpr fun _ _ h1 h2 => by rw [h1] at h2; exact absurd h2 (by decide)⟩
    have hf_vals : ∀ x : ZMod q, f x = (0, 0) ∨ f x = e0 ∨ f x = e1 ∨ f x = e2 := by
      intro x
      by_cases hx0 : x = 0
      · left; simp [f, hx0, hχ_zero, emul_zero_left]
      · by_cases hx1 : x + 1 = 0
        · left; simp [f, hx1, hχ_zero, emul_zero_right]
        · right
          rcases hχ_vals x hx0 with h1 | h1 | h1 <;>
            rcases hχ_vals (x + 1) hx1 with h2 | h2 | h2 <;>
            simp [f, h1, h2, e0, e1, e2, emul]
    have hsum_split : ∑ x : ZMod q, f x =
        G0.card • e0 + G1.card • e1 + G2.card • e2 := by
      have hsub : ∑ x : ZMod q, f x = ∑ x ∈ G0 ∪ G1 ∪ G2, f x := by
        symm
        refine Finset.sum_subset (Finset.subset_univ _) fun x _ hx => ?_
        simp only [G0, G1, G2, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and,
          not_or] at hx
        rcases hf_vals x with h | h | h | h
        · exact h
        · exact absurd h hx.1.1
        · exact absurd h hx.1.2
        · exact absurd h hx.2
      rw [hsub, Finset.sum_union hdisj012, Finset.sum_union hdisj01]
      have hs0 : ∑ x ∈ G0, f x = G0.card • e0 := by
        rw [Finset.sum_congr rfl (fun x hx => (Finset.mem_filter.mp hx).2), Finset.sum_const]
      have hs1 : ∑ x ∈ G1, f x = G1.card • e1 := by
        rw [Finset.sum_congr rfl (fun x hx => (Finset.mem_filter.mp hx).2), Finset.sum_const]
      have hs2 : ∑ x ∈ G2, f x = G2.card • e2 := by
        rw [Finset.sum_congr rfl (fun x hx => (Finset.mem_filter.mp hx).2), Finset.sum_const]
      rw [hs0, hs1, hs2]
    let P := fun c₁ c₂ => Finset.univ.filter fun x : ZMod q => χ x = c₁ ∧ χ (x + 1) = c₂
    have hPdisj : ∀ a₁ a₂ b₁ b₂, (a₁, a₂) ≠ (b₁, b₂) → Disjoint (P a₁ a₂) (P b₁ b₂) := by
      intro a₁ a₂ b₁ b₂ hne
      exact Finset.disjoint_filter.mpr fun x _ h1 h2 =>
        hne (Prod.ext (h1.1.symm.trans h2.1) (h1.2.symm.trans h2.2))
    have hG0 : G0.card = A + 2 * D := by
      have hu : G0 = P e0 e0 ∪ P e1 e2 ∪ P e2 e1 := by
        ext x
        simp only [G0, P, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
        by_cases hx0 : x = 0
        · simp [f, hx0, hχ_zero, emul_zero_left, e0, e1, e2]
        · by_cases hx1 : x + 1 = 0
          · simp [f, hx1, hχ_zero, emul_zero_right, e0, e1, e2]
          · rcases hχ_vals x hx0 with h1 | h1 | h1 <;>
              rcases hχ_vals (x + 1) hx1 with h2 | h2 | h2 <;>
              simp [f, h1, h2, e0, e1, e2, emul]
      rw [hu, Finset.card_union_of_disjoint, Finset.card_union_of_disjoint]
      · change N e0 e0 + N e1 e2 + N e2 e1 = A + 2 * D
        rw [hD1]; omega
      · exact hPdisj _ _ _ _ (by decide)
      · rw [Finset.disjoint_union_left]
        exact ⟨hPdisj _ _ _ _ (by decide), hPdisj _ _ _ _ (by decide)⟩
    have hG1 : G1.card = 3 * B := by
      have hu : G1 = P e0 e1 ∪ P e1 e0 ∪ P e2 e2 := by
        ext x
        simp only [G1, P, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
        by_cases hx0 : x = 0
        · simp [f, hx0, hχ_zero, emul_zero_left, e0, e1, e2]
        · by_cases hx1 : x + 1 = 0
          · simp [f, hx1, hχ_zero, emul_zero_right, e0, e1, e2]
          · rcases hχ_vals x hx0 with h1 | h1 | h1 <;>
              rcases hχ_vals (x + 1) hx1 with h2 | h2 | h2 <;>
              simp [f, h1, h2, e0, e1, e2, emul]
      rw [hu, Finset.card_union_of_disjoint, Finset.card_union_of_disjoint]
      · change N e0 e1 + N e1 e0 + N e2 e2 = 3 * B
        rw [hB1, hB2]; omega
      · exact hPdisj _ _ _ _ (by decide)
      · rw [Finset.disjoint_union_left]
        exact ⟨hPdisj _ _ _ _ (by decide), hPdisj _ _ _ _ (by decide)⟩
    have hG2 : G2.card = 3 * C := by
      have hu : G2 = P e0 e2 ∪ P e2 e0 ∪ P e1 e1 := by
        ext x
        simp only [G2, P, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
        by_cases hx0 : x = 0
        · simp [f, hx0, hχ_zero, emul_zero_left, e0, e1, e2]
        · by_cases hx1 : x + 1 = 0
          · simp [f, hx1, hχ_zero, emul_zero_right, e0, e1, e2]
          · rcases hχ_vals x hx0 with h1 | h1 | h1 <;>
              rcases hχ_vals (x + 1) hx1 with h2 | h2 | h2 <;>
              simp [f, h1, h2, e0, e1, e2, emul]
      rw [hu, Finset.card_union_of_disjoint, Finset.card_union_of_disjoint]
      · change N e0 e2 + N e2 e0 + N e1 e1 = 3 * C
        rw [hC1, hC2]; omega
      · exact hPdisj _ _ _ _ (by decide)
      · rw [Finset.disjoint_union_left]
        exact ⟨hPdisj _ _ _ _ (by decide), hPdisj _ _ _ _ (by decide)⟩
    change ∑ x : ZMod q, f x = _
    rw [hsum_split, hG0, hG1, hG2]
    ext <;> simp [e0, e1, e2] <;> ring
  -- Odd A: x ↦ x⁻¹ is a fixed-point-free involution on {χ x = e0 ∧ χ (x+1) = e0} \ {1}
  have h2_e0 : χ 2 = e0 := by
    obtain ⟨z, hz3⟩ := hz
    have h2ne : (2 : ZMod q) ≠ 0 := by
      intro h
      have hdvd : q ∣ 2 := (ZMod.natCast_eq_zero_iff 2 q).mp (by simpa using h)
      have := Nat.le_of_dvd (by decide) hdvd
      omega
    have hzne : z ≠ 0 := by
      intro h; rw [h] at hz3; simp at hz3; exact h2ne hz3.symm
    have hpow : (Units.mk0 z hzne) ^ 3 = Units.mk0 2 h2ne := by
      ext; simpa using hz3
    simp only [χ, h2ne, ↓reduceDIte]
    have hψ2 : ψ (Units.mk0 2 h2ne) = 1 := by
      rw [← hpow, map_pow]
      change (Units.mk0 z hzne ^ m) ^ 3 = 1
      rw [← pow_mul, show m * 3 = q - 1 by omega, ← hcard_u, pow_card_eq_one]
    rw [hψ2, hval_1]
  have hA_odd : Odd A := by
    let S00 := Finset.univ.filter fun x : ZMod q => χ x = e0 ∧ χ (x + 1) = e0
    have h1_mem : (1 : ZMod q) ∈ S00 := by
      simp only [S00, Finset.mem_filter, Finset.mem_univ, true_and, hχ_one, true_and]
      simpa [one_add_one_eq_two] using h2_e0
    let T := S00.erase 1
    have hT_even : Even T.card := by
      refine even_card_of_involution T Inv.inv ?_ ?_ ?_
      · intro x hx
        have hx1 : x ≠ 1 := (Finset.mem_erase.mp hx).1
        have hxS : x ∈ S00 := (Finset.mem_erase.mp hx).2
        simp only [S00, Finset.mem_filter, Finset.mem_univ, true_and] at hxS
        have hx0 : x ≠ 0 := by intro h; rw [h, hχ_zero] at hxS; exact absurd hxS.1 (by decide)
        refine Finset.mem_erase.mpr ⟨by intro h; exact hx1 (by simpa using congrArg Inv.inv h), ?_⟩
        simp only [S00, Finset.mem_filter, Finset.mem_univ, true_and]
        refine ⟨by rw [hχ_inv, hxS.1]; decide, ?_⟩
        rw [show x⁻¹ + 1 = x⁻¹ * (x + 1) by field_simp [hx0]; ring, hχ_mul, hχ_inv, hxS.1, hxS.2]
        decide
      · intro x _; exact inv_inv x
      · intro x hx hinv
        have hx1 : x ≠ 1 := (Finset.mem_erase.mp hx).1
        have hxS : x ∈ S00 := (Finset.mem_erase.mp hx).2
        simp only [S00, Finset.mem_filter, Finset.mem_univ, true_and] at hxS
        have hx0 : x ≠ 0 := by intro h; rw [h, hχ_zero] at hxS; exact absurd hxS.1 (by decide)
        have hxsq : x * x = 1 := by
          have := congrArg (x * ·) hinv
          simpa [mul_inv_cancel₀ hx0] using this.symm
        have hfac : (x - 1) * (x + 1) = 0 := by linear_combination hxsq
        rcases mul_eq_zero.mp hfac with h | h
        · exact hx1 (sub_eq_zero.mp h)
        · rw [h, hχ_zero] at hxS; exact absurd hxS.2 (by decide)
    have hcard : T.card + 1 = A := Finset.card_erase_add_one h1_mem
    obtain ⟨k, hk⟩ := hT_even
    exact ⟨k, by omega⟩
  -- Assemble 4*q = L^2 + 27*M^2 with L even, hence M even, hence q = a^2 + 27*b^2
  have hnorm_eq : J.1 ^ 2 - J.1 * J.2 + J.2 ^ 2 = (q : ℤ) := by
    have := congrArg Prod.fst (emul_econj_self J ▸ hJ_norm)
    simpa using this
  let L : ℤ := 2 * J.1 - J.2
  let M : ℤ := (B : ℤ) - C
  have hJ2 : J.2 = 3 * M := by rw [hJ_val]; dsimp [M]; ring
  have hL_eq : L = 9 * (A : ℤ) + 8 - q := by
    rw [show L = 2 * J.1 - J.2 from rfl, hJ_val]
    dsimp
    omega
  have h4q : L ^ 2 + 27 * M ^ 2 = 4 * (q : ℤ) := by
    have h1 : (2 * J.1 - J.2) ^ 2 + 3 * J.2 ^ 2 = 4 * (J.1 ^ 2 - J.1 * J.2 + J.2 ^ 2) := by ring
    rw [hnorm_eq, show 2 * J.1 - J.2 = L from rfl, hJ2] at h1
    linarith
  have hL_even : 2 ∣ L := by
    obtain ⟨k, hk⟩ := hA_odd
    refine ⟨(9 * (k : ℤ) + 8 - ((q - 1) / 2 : ℕ)), ?_⟩
    omega
  obtain ⟨a', ha'⟩ := hL_even
  have hM_even : 2 ∣ M := by
    have h27 : 27 * M ^ 2 = 4 * ((q : ℤ) - a' ^ 2) := by rw [ha'] at h4q; linarith
    have h2M2 : (2 : ℤ) ∣ M ^ 2 := by omega
    exact Int.Prime.dvd_pow' (by norm_num) h2M2
  obtain ⟨b', hb'⟩ := hM_even
  refine ⟨a'.natAbs, b'.natAbs, ?_⟩
  zify
  rw [sq_abs, sq_abs]
  rw [ha', hb'] at h4q
  linarith

end OMA.P_oeis_a221902_R2_H1

theorem OMA.solution : OMA.R_oeis_a221902_R2.H1 :=
  OMA.P_oeis_a221902_R2_H1.gauss_cubic_two
