import OMAStatements.S_arxiv_2105_04673
import Mathlib.Tactic

-- Reduction arxiv-2105.04673.R2 of Doubled patterns with reversal and square-free doubled patterns
-- Credit: @SirMacke
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.

namespace OMA.R_arxiv_2105_04673_R2

open OMA.S_arxiv_2105_04673

/-! ### Compactness -/

private lemma compact (P : List (Fin 2) → Prop)
    (hpre : ∀ l l' : List (Fin 2), l <+: l' → P l' → P l)
    (hex : ∀ n : ℕ, ∃ l : List (Fin 2), l.length = n ∧ P l) :
    ∃ w : ℕ → Fin 2, ∀ n : ℕ, P (List.ofFn (fun i : Fin n => w i)) := by
  let t : ℕ → Set (ℕ → Fin 2) := fun n => {w | P (List.ofFn (fun i : Fin n => w i))}
  have hcl : ∀ n, IsClosed (t n) := by
    intro n
    have hc : Continuous (fun (w : ℕ → Fin 2) (i : Fin n) => w i) := by fun_prop
    exact (isClosed_discrete {f : Fin n → Fin 2 | P (List.ofFn f)}).preimage hc
  have hne : (⋂ n, t n).Nonempty := by
    apply IsCompact.nonempty_iInter_of_sequence_nonempty_isCompact_isClosed t
    · intro n w hw
      refine hpre _ _ ?_ hw
      rw [List.prefix_iff_eq_take]
      apply List.ext_getElem
      · simp
      · intro i h1 h2
        rw [List.getElem_take, List.getElem_ofFn, List.getElem_ofFn]
    · intro n
      obtain ⟨l, hl, hP⟩ := hex n
      refine ⟨fun i => l.getD i 0, ?_⟩
      have : List.ofFn (fun i : Fin n => l.getD i 0) = l := by
        apply List.ext_getElem
        · simp [hl]
        · intro i h1 h2
          simp [h2]
      show P _
      rw [this]
      exact hP
    · exact (hcl 0).isCompact
    · exact hcl
  obtain ⟨w, hw⟩ := hne
  exact ⟨w, fun n => Set.mem_iInter.mp hw n⟩

/-! ### Counting -/

private lemma length_flatMap_eq (p : List ℕ) (h : ℕ → List (Fin 2)) :
    (p.flatMap h).length = ∑ v : {x // x ∈ p.toFinset}, p.count v.1 * (h v.1).length := by
  rw [List.length_flatMap, Finset.sum_list_map_count]
  simp only [smul_eq_mul]
  exact (Finset.sum_coe_sort p.toFinset (fun v => p.count v * (h v).length)).symm

private lemma flatMap_congr' (p : List ℕ) (h h' : ℕ → List (Fin 2)) (hh : ∀ x ∈ p, h x = h' x) :
    p.flatMap h = p.flatMap h' := by
  induction p with
  | nil => rfl
  | cons a t ih =>
    simp only [List.flatMap_cons]
    rw [hh a (by simp), ih (fun x hx => hh x (by simp [hx]))]

private lemma geom_bound (r : ℝ) (h0 : 0 ≤ r) (h1 : r < 1) (N : ℕ) :
    ∑ j ∈ Finset.Icc 1 N, r ^ j ≤ r / (1 - r) := by
  have key : ∀ N : ℕ, (∑ j ∈ Finset.Icc 1 N, r ^ j) * (1 - r) = r - r ^ (N + 1) := by
    intro N
    induction N with
    | zero => simp
    | succ N ih =>
      rw [Finset.sum_Icc_succ_top (by omega), add_mul, ih]
      ring
  rw [le_div_iff₀ (by linarith), key]
  have : 0 ≤ r ^ (N + 1) := pow_nonneg h0 _
  linarith

private lemma sum_bound (p : List ℕ) (β : ℝ) (hβ : 0 < β)
    (hc : ∀ x ∈ p, 2 < β ^ p.count x) (N : ℕ) :
    ∑ a ∈ Fintype.piFinset (fun _ : {x // x ∈ p.toFinset} => Finset.Icc 1 N),
      ∏ v, (2 / β ^ p.count v.1) ^ (a v) ≤ ∏ v ∈ p.toFinset, 2 / (β ^ p.count v - 2) := by
  rw [← Finset.prod_univ_sum (fun _ : {x // x ∈ p.toFinset} => Finset.Icc 1 N)
    (fun v j => (2 / β ^ p.count v.1) ^ j)]
  rw [← Finset.prod_coe_sort p.toFinset (fun v => 2 / (β ^ p.count v - 2))]
  apply Finset.prod_le_prod
  · intro v _
    exact Finset.sum_nonneg (fun j _ => by positivity)
  · intro v _
    have h2 := hc v.1 (List.mem_toFinset.mp v.2)
    have hpos : 0 < β ^ p.count v.1 := by positivity
    have hr1 : 2 / β ^ p.count v.1 < 1 := by rw [div_lt_one hpos]; exact h2
    refine (geom_bound _ (by positivity) hr1 N).trans (le_of_eq ?_)
    have h3 : β ^ p.count v.1 - 2 ≠ 0 := by linarith
    have h4 : 1 - 2 / β ^ p.count v.1 ≠ 0 := by linarith
    field_simp

private lemma count_step (p : List ℕ) (hp : p ≠ []) (S : ℕ → Finset (List (Fin 2)))
    (hS : ∀ n l, l ∈ S n ↔ l.length = n ∧
      ∀ h : ℕ → List (Fin 2), (∀ x ∈ p, h x ≠ []) → ¬ p.flatMap h <:+: l) (n : ℕ) :
    2 * (S n).card ≤ (S (n + 1)).card +
      ∑ a ∈ (Fintype.piFinset (fun _ : {x // x ∈ p.toFinset} => Finset.Icc 1 (n + 1))).filter
          (fun a => ∑ v, p.count v.1 * a v ≤ n + 1),
        (S (n + 1 - ∑ v, p.count v.1 * a v)).card * ∏ v, 2 ^ (a v) := by
  classical
  let I := (Fintype.piFinset (fun _ : {x // x ∈ p.toFinset} => Finset.Icc 1 (n + 1))).filter
          (fun a => ∑ v, p.count v.1 * a v ≤ n + 1)
  let F : (a : {x // x ∈ p.toFinset} → ℕ) → Finset (List (Fin 2)) := fun a =>
    (S (n + 1 - ∑ v, p.count v.1 * a v) ×ˢ
      (Finset.univ : Finset ((v : {x // x ∈ p.toFinset}) → (Fin (a v) → Fin 2)))).image
      (fun ug => ug.1 ++ p.flatMap (fun y => if hy : y ∈ p.toFinset then
        List.ofFn (ug.2 ⟨y, hy⟩) else []))
  let T : Finset (List (Fin 2)) :=
    (S n ×ˢ (Finset.univ : Finset (Fin 2))).image (fun lc => lc.1 ++ [lc.2])
  have hT : T.card = 2 * (S n).card := by
    rw [Finset.card_image_of_injective, Finset.card_product]
    · simp [mul_comm]
    · rintro ⟨l, c⟩ ⟨l', c'⟩ h
      have := List.append_inj' h rfl
      simpa using this
  have hF : ∀ a, (F a).card ≤ (S (n + 1 - ∑ v, p.count v.1 * a v)).card * ∏ v, 2 ^ (a v) := by
    intro a
    refine Finset.card_image_le.trans (le_of_eq ?_)
    rw [Finset.card_product, Finset.card_univ, Fintype.card_pi]
    simp
  have hsub : T ⊆ S (n + 1) ∪ I.biUnion F := by
    intro z hz
    obtain ⟨⟨l, c⟩, hlc, rfl⟩ := Finset.mem_image.mp hz
    have hl : l ∈ S n := (Finset.mem_product.mp hlc).1
    obtain ⟨hlen, hav⟩ := (hS n l).mp hl
    simp only [Finset.mem_union, Finset.mem_biUnion]
    by_cases hgood : ∀ h : ℕ → List (Fin 2), (∀ x ∈ p, h x ≠ []) → ¬ p.flatMap h <:+: l ++ [c]
    · left
      exact (hS _ _).mpr ⟨by simp [hlen], hgood⟩
    · right
      push Not at hgood
      obtain ⟨h, hne, hin⟩ := hgood
      have hsuf : p.flatMap h <:+ l ++ [c] := by
        rcases List.infix_concat_iff.mp hin with h1 | h1
        · exact h1
        · exact absurd h1 (hav h hne)
      obtain ⟨u, hu⟩ := hsuf
      have hL := length_flatMap_eq p h
      have hpos : 0 < (p.flatMap h).length := by
        obtain ⟨x, xs, rfl⟩ := List.exists_cons_of_ne_nil hp
        have := List.length_pos_iff.mpr (hne x (by simp))
        simp only [List.flatMap_cons, List.length_append]
        omega
      have hlen2 : u.length + (p.flatMap h).length = n + 1 := by
        have := congrArg List.length hu
        simpa [hlen] using this
      have hle1 : ∀ v : {x // x ∈ p.toFinset}, (h v.1).length ≤ n + 1 := by
        intro v
        have h1 : p.count v.1 * (h v.1).length ≤ (p.flatMap h).length := by
          rw [hL]
          exact Finset.single_le_sum (f := fun v : {x // x ∈ p.toFinset} =>
            p.count v.1 * (h v.1).length) (fun _ _ => Nat.zero_le _) (Finset.mem_univ v)
        have h2 : 1 ≤ p.count v.1 := List.count_pos_iff.mpr (List.mem_toFinset.mp v.2)
        nlinarith
      refine ⟨fun v => (h v.1).length, ?_, ?_⟩
      · refine Finset.mem_filter.mpr ⟨Fintype.mem_piFinset.mpr fun v => ?_, ?_⟩
        · exact Finset.mem_Icc.mpr
            ⟨List.length_pos_iff.mpr (hne v.1 (List.mem_toFinset.mp v.2)), hle1 v⟩
        · rw [← hL]; omega
      · refine Finset.mem_image.mpr ⟨(u, fun v i => (h v.1).get i), ?_, ?_⟩
        · refine Finset.mem_product.mpr ⟨(hS _ _).mpr ⟨?_, ?_⟩, Finset.mem_univ _⟩
          · show u.length = _
            rw [← hL]; omega
          · intro g hg hgi
            apply hav g hg
            have hpre : u <+: l := by
              have h1 : u <+: l ++ [c] := ⟨_, hu⟩
              refine List.prefix_of_prefix_length_le h1 (List.prefix_append l [c]) ?_
              omega
            exact hgi.trans hpre.isInfix
        · show u ++ _ = l ++ [c]
          rw [← hu]
          congr 1
          apply flatMap_congr'
          intro x hx
          rw [dif_pos (List.mem_toFinset.mpr hx)]
          exact List.ofFn_get _
  calc 2 * (S n).card = T.card := hT.symm
    _ ≤ (S (n + 1) ∪ I.biUnion F).card := Finset.card_le_card hsub
    _ ≤ (S (n + 1)).card + (I.biUnion F).card := Finset.card_union_le _ _
    _ ≤ (S (n + 1)).card + ∑ a ∈ I, (F a).card := by
        gcongr
        exact Finset.card_biUnion_le
    _ ≤ _ := by
        gcongr with a ha
        exact hF a

private lemma growth (p : List ℕ) (hp : p ≠ []) (S : ℕ → Finset (List (Fin 2)))
    (hS : ∀ n l, l ∈ S n ↔ l.length = n ∧
      ∀ h : ℕ → List (Fin 2), (∀ x ∈ p, h x ≠ []) → ¬ p.flatMap h <:+: l)
    (β : ℝ) (hβ : 0 < β) (hc : ∀ x ∈ p, 2 < β ^ p.count x)
    (hcrit : β * ∏ v ∈ p.toFinset, 2 / (β ^ p.count v - 2) ≤ 2 - β) (n : ℕ) :
    ∀ k ≤ n, β ^ (n - k) * ((S k).card : ℝ) ≤ (S n).card := by
  induction n with
  | zero =>
    intro k hk
    obtain rfl : k = 0 := by omega
    simp
  | succ n ih =>
    have hstep : β * ((S n).card : ℝ) ≤ (S (n + 1)).card := by
      have h1 : (2 : ℝ) * (S n).card ≤ (S (n + 1)).card +
        ∑ a ∈ (Fintype.piFinset (fun _ : {x // x ∈ p.toFinset} => Finset.Icc 1 (n + 1))).filter
          (fun a => ∑ v, p.count v.1 * a v ≤ n + 1),
        ((S (n + 1 - ∑ v, p.count v.1 * a v)).card : ℝ) * ∏ v, (2 : ℝ) ^ (a v) := by
        exact_mod_cast count_step p hp S hS n
      have h2 : ∑ a ∈ (Fintype.piFinset
          (fun _ : {x // x ∈ p.toFinset} => Finset.Icc 1 (n + 1))).filter
          (fun a => ∑ v, p.count v.1 * a v ≤ n + 1),
        ((S (n + 1 - ∑ v, p.count v.1 * a v)).card : ℝ) * ∏ v, (2 : ℝ) ^ (a v) ≤
          ∑ a ∈ Fintype.piFinset (fun _ : {x // x ∈ p.toFinset} => Finset.Icc 1 (n + 1)),
            (β * (S n).card) * ∏ v, (2 / β ^ p.count v.1) ^ (a v) := by
        refine le_trans (Finset.sum_le_sum (g := fun a =>
          (β * (S n).card) * ∏ v, (2 / β ^ p.count v.1) ^ (a v)) ?_) ?_
        · intro a ha
          obtain ⟨ha1, ha2⟩ := Finset.mem_filter.mp ha
          set M := ∑ v, p.count v.1 * a v with hM
          have hM1 : 1 ≤ M := by
            obtain ⟨x, hx⟩ := List.exists_mem_of_ne_nil p hp
            have hx' : x ∈ p.toFinset := List.mem_toFinset.mpr hx
            have h3 : p.count x * a ⟨x, hx'⟩ ≤ M :=
              Finset.single_le_sum (f := fun v : {x // x ∈ p.toFinset} =>
                p.count v.1 * a v) (fun _ _ => Nat.zero_le _) (Finset.mem_univ ⟨x, hx'⟩)
            have h4 : 0 < p.count x := List.count_pos_iff.mpr hx
            have h5 := (Finset.mem_Icc.mp (Fintype.mem_piFinset.mp ha1 ⟨x, hx'⟩)).1
            have h6 : 0 < p.count x * a ⟨x, hx'⟩ := Nat.mul_pos h4 h5
            omega
          have h7 := ih (n + 1 - M) (by omega)
          have h8 : n - (n + 1 - M) = M - 1 := by omega
          rw [h8] at h7
          have h9 : ∏ v : {x // x ∈ p.toFinset}, (2 / β ^ p.count v.1) ^ (a v) =
              (∏ v : {x // x ∈ p.toFinset}, (2 : ℝ) ^ (a v)) / β ^ M := by
            rw [hM, ← Finset.prod_pow_eq_pow_sum, ← Finset.prod_div_distrib]
            refine Finset.prod_congr rfl fun v _ => ?_
            rw [div_pow, pow_mul]
          rw [h9]
          have h10 : β ^ M = β * β ^ (M - 1) := by
            rw [← pow_succ']; congr 1; omega
          have hP : 0 ≤ ∏ v : {x // x ∈ p.toFinset}, (2 : ℝ) ^ (a v) := by positivity
          have hb : 0 < β ^ (M - 1) := by positivity
          have h11 : ((S (n + 1 - M)).card : ℝ) ≤ (S n).card / β ^ (M - 1) := by
            rw [le_div_iff₀ hb]; linarith
          calc ((S (n + 1 - M)).card : ℝ) * ∏ v : {x // x ∈ p.toFinset}, (2 : ℝ) ^ (a v)
              ≤ ((S n).card / β ^ (M - 1)) * ∏ v : {x // x ∈ p.toFinset}, (2 : ℝ) ^ (a v) :=
                mul_le_mul_of_nonneg_right h11 hP
            _ = _ := by rw [h10]; field_simp
        · apply Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
          intro a _ _
          positivity
      rw [← Finset.mul_sum] at h2
      have h3 := sum_bound p β hβ hc (n + 1)
      have h4 : (β * (S n).card) * ∑ a ∈ Fintype.piFinset
          (fun _ : {x // x ∈ p.toFinset} => Finset.Icc 1 (n + 1)),
            ∏ v, (2 / β ^ p.count v.1) ^ (a v) ≤ (2 - β) * (S n).card := by
        calc _ ≤ (β * (S n).card) * ∏ v ∈ p.toFinset, 2 / (β ^ p.count v - 2) :=
              mul_le_mul_of_nonneg_left h3 (by positivity)
          _ = (β * ∏ v ∈ p.toFinset, 2 / (β ^ p.count v - 2)) * (S n).card := by ring
          _ ≤ _ := mul_le_mul_of_nonneg_right hcrit (by positivity)
      linarith
    intro k hk
    rcases Nat.lt_or_ge n k with h | h
    · obtain rfl : k = n + 1 := by omega
      simp
    · have h1 := ih k h
      have h2 : n + 1 - k = (n - k) + 1 := by omega
      rw [h2, pow_succ']
      calc β * β ^ (n - k) * ((S k).card : ℝ) = β * (β ^ (n - k) * ((S k).card : ℝ)) := by ring
        _ ≤ β * (S n).card := mul_le_mul_of_nonneg_left h1 hβ.le
        _ ≤ _ := hstep

private lemma avoids_of_growth (p : List ℕ) (hp : p ≠ [])
    (β : ℝ) (hβ : 0 < β) (hc : ∀ x ∈ p, 2 < β ^ p.count x)
    (hcrit : β * ∏ v ∈ p.toFinset, 2 / (β ^ p.count v - 2) ≤ 2 - β) :
    ∃ w : ℕ → Fin 2, Avoids w p := by
  classical
  have hfin : ∀ n : ℕ, {l : List (Fin 2) | l.length = n ∧
      ∀ h : ℕ → List (Fin 2), (∀ x ∈ p, h x ≠ []) → ¬ p.flatMap h <:+: l}.Finite := fun n =>
    (List.finite_length_eq (Fin 2) n).subset (fun l hl => hl.1)
  have hS : ∀ n l, l ∈ (hfin n).toFinset ↔ l.length = n ∧
      ∀ h : ℕ → List (Fin 2), (∀ x ∈ p, h x ≠ []) → ¬ p.flatMap h <:+: l := by
    intro n l
    simp
  have hgr := growth p hp (fun n => (hfin n).toFinset) hS β hβ hc hcrit
  have h0 : ([] : List (Fin 2)) ∈ (hfin 0).toFinset := by
    rw [hS]
    refine ⟨rfl, fun h hne hin => ?_⟩
    obtain ⟨x, xs, rfl⟩ := List.exists_cons_of_ne_nil hp
    have h1 := List.length_pos_iff.mpr (hne x (by simp))
    have h2 := hin.length_le
    simp only [List.flatMap_cons, List.length_append, List.length_nil] at h2
    omega
  obtain ⟨w, hw⟩ := compact (fun l => ∀ h : ℕ → List (Fin 2), (∀ x ∈ p, h x ≠ []) →
      ¬ p.flatMap h <:+: l)
    (fun l l' hl hP h hne hin => hP h hne (hin.trans hl.isInfix))
    (by
      intro n
      have h1 := hgr n 0 (Nat.zero_le n)
      have h2 : (0 : ℝ) < ((hfin 0).toFinset.card : ℝ) := by
        exact_mod_cast Finset.card_pos.mpr ⟨_, h0⟩
      have h3 : (0 : ℝ) < ((hfin n).toFinset.card : ℝ) := lt_of_lt_of_le (by positivity) h1
      obtain ⟨l, hl⟩ := Finset.card_pos.mp (by exact_mod_cast h3 : 0 < (hfin n).toFinset.card)
      exact ⟨l, (hS n l).mp hl⟩)
  refine ⟨w, fun h hne i heq => hw (i + (p.flatMap h).length) h hne ?_⟩
  refine ⟨List.ofFn (fun j : Fin i => w j), [], ?_⟩
  rw [List.append_nil]
  apply List.ext_getElem
  · simp
  · intro j h1 h2
    rw [List.getElem_append]
    split_ifs with hj
    · simp
    · simp only [List.length_ofFn, not_lt] at hj
      have h3 : j - i < (p.flatMap h).length := by
        simp only [List.length_ofFn] at h2
        omega
      have h4 : (p.flatMap h)[j - i]? = some (w j) := by
        rw [← heq, List.getElem?_map, List.getElem?_range h3]
        simp only [Option.map_some]
        congr 2
        omega
      rw [List.getElem?_eq_getElem h3] at h4
      simpa using Option.some.inj h4

/-! ### The numerical criterion -/

private lemma one_sub_sum_le (s : Finset ℕ) (f : ℕ → ℝ) (h0 : ∀ i ∈ s, 0 ≤ f i)
    (h1 : ∀ i ∈ s, f i ≤ 1) : 1 - ∑ i ∈ s, f i ≤ ∏ i ∈ s, (1 - f i) := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.prod_insert ha]
    have h2 := ih (fun i hi => h0 i (Finset.mem_insert_of_mem hi))
      (fun i hi => h1 i (Finset.mem_insert_of_mem hi))
    have h3 := h0 a (Finset.mem_insert_self a s)
    have h4 := h1 a (Finset.mem_insert_self a s)
    have h5 : 0 ≤ ∑ i ∈ s, f i :=
      Finset.sum_nonneg fun i hi => h0 i (Finset.mem_insert_of_mem hi)
    have h6 := mul_le_mul_of_nonneg_left h2 (sub_nonneg.mpr h4)
    nlinarith [mul_nonneg h3 h5]

private lemma criterion (p : List ℕ) (hp : p ≠ []) (hd : IsDoubled p)
    (hbig : (8 : ℝ) * p.length ≤ ∏ v ∈ p.toFinset, ((2 : ℝ) ^ (p.count v - 1) - 1)) :
    ∃ w : ℕ → Fin 2, Avoids w p := by
  have hL : (0 : ℝ) < p.length := by exact_mod_cast List.length_pos_iff.mpr hp
  set δ : ℝ := 1 / (4 * p.length) with hδ
  have hδ0 : 0 < δ := by positivity
  have hδL : δ * p.length = 1 / 4 := by rw [hδ]; field_simp
  have hcle : ∀ x ∈ p, (p.count x : ℝ) * δ ≤ 1 / 4 := by
    intro x _
    have : (p.count x : ℝ) ≤ p.length := by exact_mod_cast List.count_le_length
    nlinarith
  have hδ1 : δ ≤ 1 / 4 := by
    have : (1 : ℝ) ≤ p.length := by exact_mod_cast List.length_pos_iff.mpr hp
    nlinarith
  -- the local inequality
  have hloc : ∀ x ∈ p, (0 : ℝ) < ((2 : ℝ) ^ (p.count x - 1) - 1) * (1 - 2 * (p.count x * δ)) ∧
      2 * (((2 : ℝ) ^ (p.count x - 1) - 1) * (1 - 2 * (p.count x * δ))) ≤
        (2 * (1 - δ)) ^ p.count x - 2 := by
    intro x hx
    have h2 := hd x hx
    have hq : (2 : ℝ) ≤ 2 ^ (p.count x - 1) := by
      calc (2 : ℝ) = 2 ^ 1 := by norm_num
        _ ≤ _ := pow_le_pow_right₀ (by norm_num) (by omega)
    have hB : 1 + (p.count x : ℝ) * (-δ) ≤ (1 + -δ) ^ p.count x :=
      one_add_mul_le_pow (by linarith) _
    have hs : (2 : ℝ) ^ p.count x = 2 * 2 ^ (p.count x - 1) := by
      rw [← pow_succ']; congr 1; omega
    have h3 := hcle x hx
    have h4 : 0 ≤ (p.count x : ℝ) * δ := by positivity
    set q : ℝ := 2 ^ (p.count x - 1)
    set e : ℝ := (p.count x : ℝ) * δ
    constructor
    · apply mul_pos <;> linarith
    · rw [mul_pow, hs]
      have h5 : 1 - e ≤ (1 - δ) ^ p.count x := by
        have : (1 - δ) = 1 + -δ := by ring
        rw [this]
        calc 1 - e = 1 + (p.count x : ℝ) * (-δ) := by ring
          _ ≤ _ := hB
      have h6 : 2 * q * (1 - e) ≤ 2 * q * (1 - δ) ^ p.count x :=
        mul_le_mul_of_nonneg_left h5 (by linarith)
      nlinarith [mul_nonneg h4 (by linarith : (0 : ℝ) ≤ q - 2)]
  apply avoids_of_growth p hp (2 * (1 - δ)) (by linarith)
  · intro x hx
    have := hloc x hx
    linarith [this.1, this.2]
  · have hsum : ∑ v ∈ p.toFinset, 2 * ((p.count v : ℝ) * δ) = 1 / 2 := by
      have h1 : ∑ v ∈ p.toFinset, (p.count v : ℝ) = p.length := by
        exact_mod_cast List.sum_toFinset_count_eq_length p
      rw [← Finset.mul_sum, ← Finset.sum_mul, h1]
      linarith
    have hW : (1 : ℝ) / 2 ≤ ∏ v ∈ p.toFinset, (1 - 2 * ((p.count v : ℝ) * δ)) := by
      have := one_sub_sum_le p.toFinset (fun v => 2 * ((p.count v : ℝ) * δ))
        (fun i _ => by positivity)
        (fun i hi => by have := hcle i (List.mem_toFinset.mp hi); linarith)
      rw [hsum] at this
      linarith
    set Q : ℝ := ∏ v ∈ p.toFinset, ((2 : ℝ) ^ (p.count v - 1) - 1)
    set W : ℝ := ∏ v ∈ p.toFinset, (1 - 2 * ((p.count v : ℝ) * δ))
    have hQ : 0 < Q := lt_of_lt_of_le (by positivity) hbig
    have hQW : (4 : ℝ) * p.length ≤ Q * W := by nlinarith
    have hprod : ∏ v ∈ p.toFinset, 2 / ((2 * (1 - δ)) ^ p.count v - 2) ≤ 1 / (Q * W) := by
      rw [show 1 / (Q * W) = ∏ v ∈ p.toFinset,
        1 / (((2 : ℝ) ^ (p.count v - 1) - 1) * (1 - 2 * (p.count v * δ))) by
          rw [Finset.prod_div_distrib, Finset.prod_mul_distrib]; simp [Q, W]]
      apply Finset.prod_le_prod
      · intro v hv
        have := hloc v (List.mem_toFinset.mp hv)
        apply div_nonneg (by norm_num)
        linarith [this.1, this.2]
      · intro v hv
        have := hloc v (List.mem_toFinset.mp hv)
        rw [div_le_div_iff₀ (by linarith [this.1, this.2]) this.1]
        linarith [this.2]
    have hd2 : 1 / (Q * W) ≤ δ := by
      rw [hδ]
      exact one_div_le_one_div_of_le (by positivity) hQW
    have h0 : 0 ≤ ∏ v ∈ p.toFinset, 2 / ((2 * (1 - δ)) ^ p.count v - 2) := by
      apply Finset.prod_nonneg
      intro v hv
      have := hloc v (List.mem_toFinset.mp hv)
      apply div_nonneg (by norm_num)
      linarith [this.1, this.2]
    nlinarith [hprod.trans hd2]

/-! ### Splitting a variable and passing to a factor -/

private lemma split_letter (x z : ℕ) (hxz : z ≠ x) :
    ∀ (p : List ℕ) (k : ℕ), k ≤ p.count x → z ∉ p →
      ∃ q : List ℕ, q.map (fun y => if y = z then x else y) = p ∧ q.count z = k ∧
        q.count x = p.count x - k ∧ ∀ y, y ≠ x → y ≠ z → q.count y = p.count y := by
  intro p
  induction p with
  | nil =>
    intro k hk _
    have : k = 0 := by simpa using hk
    exact ⟨[], by simp [this]⟩
  | cons a t ih =>
    intro k hk hz
    have hza : a ≠ z := fun h => hz (by simp [h])
    have hzt : z ∉ t := fun h => hz (by simp [h])
    by_cases hax : a = x
    · subst hax
      rw [List.count_cons_self] at hk
      rcases k with _ | k
      · obtain ⟨q, h1, h2, h3, h4⟩ := ih 0 (Nat.zero_le _) hzt
        refine ⟨a :: q, ?_, ?_, ?_, ?_⟩
        · simp [h1, hza]
        · rw [List.count_cons_of_ne hza, h2]
        · rw [List.count_cons_self, List.count_cons_self, h3]; omega
        · intro y hy hy'
          rw [List.count_cons_of_ne (Ne.symm hy), List.count_cons_of_ne (Ne.symm hy), h4 y hy hy']
      · obtain ⟨q, h1, h2, h3, h4⟩ := ih k (by omega) hzt
        refine ⟨z :: q, ?_, ?_, ?_, ?_⟩
        · simp [h1]
        · rw [List.count_cons_self, h2]
        · rw [List.count_cons_of_ne hxz, List.count_cons_self, h3]; omega
        · intro y hy hy'
          rw [List.count_cons_of_ne (Ne.symm hy'), List.count_cons_of_ne (Ne.symm hy), h4 y hy hy']
    · rw [List.count_cons_of_ne hax] at hk
      obtain ⟨q, h1, h2, h3, h4⟩ := ih k hk hzt
      refine ⟨a :: q, ?_, ?_, ?_, ?_⟩
      · simp [h1, hza]
      · rw [List.count_cons_of_ne hza, h2]
      · rw [List.count_cons_of_ne hax, List.count_cons_of_ne hax, h3]
      · intro y hy hy'
        by_cases hya : a = y
        · subst hya
          rw [List.count_cons_self, List.count_cons_self, h4 a hy hy']
        · rw [List.count_cons_of_ne hya, List.count_cons_of_ne hya, h4 y hy hy']

private lemma avoids_map (w : ℕ → Fin 2) (q : List ℕ) (f : ℕ → ℕ) (h : Avoids w q) :
    Avoids w (q.map f) := by
  intro g hg i heq
  have hfl : (q.map f).flatMap g = q.flatMap (fun x => g (f x)) := by
    rw [List.flatMap_map]
  rw [hfl] at heq
  exact h (fun x => g (f x)) (fun x hx => hg (f x) (List.mem_map_of_mem hx)) i heq

private lemma avoids_factor (w : ℕ → Fin 2) (s q t : List ℕ) (h : Avoids w q) :
    Avoids w (s ++ q ++ t) := by
  intro g hg i heq
  apply h g (fun x hx => hg x (by simp [hx])) (i + (s.flatMap g).length)
  apply List.ext_getElem
  · simp
  · intro j h1 h2
    have h3 := congrArg (fun l => l[(s.flatMap g).length + j]?) heq
    simp only [List.flatMap_append, List.append_assoc] at h3
    rw [List.getElem?_append_right (by omega), Nat.add_sub_cancel_left,
      List.getElem?_append_left h2, List.getElem?_map,
      List.getElem?_range (by simp only [List.length_append]; omega),
      List.getElem?_eq_getElem h2] at h3
    simp only [Option.map_some, Option.some.injEq] at h3
    rw [List.getElem_map, List.getElem_range, ← h3]
    congr 1
    omega

private lemma squareFree_of_map (q : List ℕ) (f : ℕ → ℕ) (h : SquareFree (q.map f)) :
    SquareFree q := by
  rintro ⟨u, v, w, hu, rfl⟩
  exact h ⟨u.map f, v.map f, w.map f, by simpa using hu, by simp⟩

private lemma squareFree_factor (s q t : List ℕ) (h : SquareFree (s ++ q ++ t)) :
    SquareFree q := by
  rintro ⟨u, v, w, hu, rfl⟩
  exact h ⟨u, s ++ v, w ++ t, hu, by simp⟩

private lemma reduce_all
    (hcore : ∀ p : List ℕ, p ≠ [] → SquareFree p → (∀ x ∈ p, p.count x = 2 ∨ p.count x = 3) →
      (∀ s q t : List ℕ, p = s ++ q ++ t → q ≠ [] → IsDoubled q → q = p) →
      ∃ w : ℕ → Fin 2, Avoids w p) :
    ∀ (n k : ℕ) (p : List ℕ), p.length ≤ n → p.length ≤ p.toFinset.card + k → p ≠ [] →
      IsDoubled p → SquareFree p → ∃ w : ℕ → Fin 2, Avoids w p := by
  intro n
  induction n with
  | zero =>
    intro k p h1 _ h2
    exact absurd (List.length_eq_zero_iff.mp (by omega)) h2
  | succ n ihn =>
    intro k
    induction k with
    | zero =>
      intro p _ hk hne hd _
      -- a doubled pattern has fewer variables than letters
      exfalso
      obtain ⟨x, hx⟩ := List.exists_mem_of_ne_nil p hne
      have h1 : p.Nodup := by
        have h2 : p.dedup.length = p.length := by
          have h3 := List.card_toFinset p
          have h4 := (List.dedup_sublist p).length_le
          omega
        exact List.dedup_eq_self.mp ((List.dedup_sublist p).eq_of_length h2)
      have h5 := hd x hx
      have h6 := List.nodup_iff_count_le_one.mp h1 x
      omega
    | succ k ihk =>
      intro p hn hk hne hd hsf
      by_cases hfac : ∃ s q t : List ℕ, p = s ++ q ++ t ∧ q ≠ [] ∧ IsDoubled q ∧ q ≠ p
      · obtain ⟨s, q, t, hpq, hq, hqd, hqp⟩ := hfac
        have hlt : q.length < p.length := by
          rcases s with _ | ⟨a, s⟩
          · rcases t with _ | ⟨b, t⟩
            · exact absurd (by simpa using hpq.symm) hqp
            · rw [hpq]; simp
          · rw [hpq]; simp; omega
        obtain ⟨w, hw⟩ := ihn q.length q (by omega) (by omega) hq hqd
          (squareFree_factor s q t (hpq ▸ hsf))
        exact ⟨w, by rw [hpq]; exact avoids_factor w s q t hw⟩
      · by_cases h4 : ∃ x ∈ p, 4 ≤ p.count x
        · obtain ⟨x, hx, hx4⟩ := h4
          obtain ⟨z, hz⟩ := Infinite.exists_notMem_finset p.toFinset
          have hz' : z ∉ p := fun h => hz (List.mem_toFinset.mpr h)
          have hzx : z ≠ x := fun h => hz' (h ▸ hx)
          obtain ⟨q, h1, h2, h3, h5⟩ := split_letter x z hzx p 2 (by omega) hz'
          have hlen : q.length = p.length := by rw [← h1]; simp
          have hqd : IsDoubled q := by
            intro y hy
            by_cases hyx : y = x
            · subst hyx; omega
            · by_cases hyz : y = z
              · subst hyz; omega
              · rw [h5 y hyx hyz]
                apply hd
                apply List.count_pos_iff.mp
                rw [← h5 y hyx hyz]
                exact List.count_pos_iff.mpr hy
          have hsub : insert z p.toFinset ⊆ q.toFinset := by
            intro y hy
            rw [List.mem_toFinset]
            apply List.count_pos_iff.mp
            rcases Finset.mem_insert.mp hy with rfl | hy
            · omega
            · have hyp : y ∈ p := List.mem_toFinset.mp hy
              by_cases hyx : y = x
              · subst hyx; omega
              · rw [h5 y hyx (fun h => hz' (h ▸ hyp))]
                exact List.count_pos_iff.mpr hyp
          have hcard := Finset.card_le_card hsub
          rw [Finset.card_insert_of_notMem hz] at hcard
          have hqne : q ≠ [] := by
            intro h
            rw [h] at hlen
            exact hne (List.length_eq_zero_iff.mp hlen.symm)
          obtain ⟨w, hw⟩ := ihk q (by omega) (by omega) hqne hqd
            (squareFree_of_map q _ (h1 ▸ hsf))
          exact ⟨w, by rw [← h1]; exact avoids_map w q _ hw⟩
        · refine hcore p hne hsf ?_ ?_
          · intro x hx
            have h1 := hd x hx
            have h2 : ¬ 4 ≤ p.count x := fun h => h4 ⟨x, hx, h⟩
            omega
          · intro s q t h1 h2 h3
            by_contra h5
            exact hfac ⟨s, q, t, h1, h2, h3, h5⟩

private lemma prod_eq (p : List ℕ) (h : ∀ x ∈ p, p.count x = 2 ∨ p.count x = 3) :
    ∏ v ∈ p.toFinset, ((2 : ℝ) ^ (p.count v - 1) - 1) =
      3 ^ (p.toFinset.filter (fun x => p.count x = 3)).card := by
  rw [← Finset.prod_const, Finset.prod_filter]
  refine Finset.prod_congr rfl fun v hv => ?_
  rcases h v (List.mem_toFinset.mp hv) with h1 | h1 <;> rw [h1] <;> norm_num

/-- Square-free patterns in which every variable occurs exactly twice, with no shorter doubled
factor, are 2-avoidable. -/
def H1 : Prop :=
  ∀ p : List ℕ, p ≠ [] → SquareFree p → (∀ x ∈ p, p.count x = 2) →
    (∀ s q t : List ℕ, p = s ++ q ++ t → q ≠ [] → IsDoubled q → q = p) →
    ∃ w : ℕ → Fin 2, Avoids w p

/-- Square-free patterns in which every variable occurs two or three times, with no shorter doubled
factor, and with `m ≥ 1` variables occurring three times where `3 ^ m < 8 * |p|`, are 2-avoidable. -/
def H2 : Prop :=
  ∀ p : List ℕ, p ≠ [] → SquareFree p → (∀ x ∈ p, p.count x = 2 ∨ p.count x = 3) →
    (∀ s q t : List ℕ, p = s ++ q ++ t → q ≠ [] → IsDoubled q → q = p) →
    (∃ x ∈ p, p.count x = 3) →
    3 ^ (p.toFinset.filter (fun x => p.count x = 3)).card < 8 * p.length →
    ∃ w : ℕ → Fin 2, Avoids w p

theorem main : H1 → H2 → type_of% @OMA.S_arxiv_2105_04673.main := by
  intro h1 h2 p hne hd hsf
  refine reduce_all ?_ p.length p.length p le_rfl (by omega) hne hd hsf
  intro p hne hsf hc hmin
  by_cases h3 : ∃ x ∈ p, p.count x = 3
  · by_cases hs : 3 ^ (p.toFinset.filter (fun x => p.count x = 3)).card < 8 * p.length
    · exact h2 p hne hsf hc hmin h3 hs
    · refine criterion p hne (fun x hx => by rcases hc x hx with h | h <;> omega) ?_
      rw [prod_eq p hc]
      exact_mod_cast not_lt.mp hs
  · refine h1 p hne hsf (fun x hx => ?_) hmin
    rcases hc x hx with h | h
    · exact h
    · exact absurd ⟨x, hx, h⟩ h3

end OMA.R_arxiv_2105_04673_R2
