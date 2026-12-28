import OMAReductions.R_Erdos23_erdos_23_variants_n5_R1_H1_R1_H2_R1

-- Reduction Erdos23.erdos_23.variants.n5.R1.H1.R1.H2.R1.H1.R1 of step Erdos23.erdos_23.variants.n5.R1.H1.R1.H2.R1.H1
-- Credit: @AvPrince26
-- Source: https://github.com/lefttosolve2/open-math-agents/pull/219799
-- Source: https://github.com/lefttosolve2/open-math-agents/pull/378724
-- Source: https://github.com/lefttosolve2/open-math-agents/pull/381822
-- Source: https://github.com/lefttosolve2/open-math-agents/pull/382176

namespace OMA.R_Erdos23_erdos_23_variants_n5_R1_H1_R1_H2_R1_H1_R1

open SimpleGraph Finset
open scoped Classical

/- Transfer to Fin 23, then extend up to saturation or exactly 87
   edges. All following edge counts are unordered. Suppose every
   cut leaves at least twenty edges within its two parts.

   * Optimizing the positions of independent vertices excludes an
     independent set of size twelve. The tight cases use a second
     sum over the columns with largest contributions.
   * For an edge with maximum degree sum h, cut outside its two
     neighborhoods and try both orientations. Applying this bound
     recursively and estimating the sum of squared degrees gives
     at least 64 edges. On seven and nine vertices at most one
     and two deletions respectively suffice for bipartiteness.
   * For an independent set A of size ten or eleven, write g for
     the excess over twenty edges outside A and k for the number
     of vertices with neighborhood A. Two mixed moment bounds
     control g. They also force h to be at least fourteen or
     fifteen respectively. The vertex estimate below gives the
     additional bound that h exceeds each degree by at least five.

   H1 and H2 choose a maximum independent set of size eleven or
   ten. For independence number at most nine, H3 treats maximum
   degree at most eight, H4 maximum degree nine. In each case B
   is a maximum independent set in the stated complement. -/
def H1 : Prop :=
  ∀ (F : SimpleGraph (Fin 23)) [DecidableRel F.Adj] (h : ℕ),
    let m := F.edgeFinset.card
    let d (x : Fin 23) := F.degree x
    let N (x : Fin 23) := F.neighborFinset x
    let r (x : Fin 23) (T : Finset (Fin 23)) := (N x ∩ T).card
    let ind (T : Finset (Fin 23)) := ∀ x ∈ T, ∀ y ∈ T, ¬ F.Adj x y
    F.CliqueFree 3 → 69 ≤ m → m ≤ 87 →
    (m = 87 ∨ ((∀ x y, x ≠ y → ¬ F.Adj x y → ∃ z, F.Adj x z ∧ F.Adj y z) ∧
      ∀ x, 3 ≤ d x ∧ 22 ≤ ∑ y ∈ N x, d y)) →
    (∀ x, d x ≤ 11) → (∀ I, ind I → I.card ≤ 11 ∧ (∑ x ∈ I, d x) + 20 ≤ m) →
    (∀ S : Finset (Fin 23), (∑ x ∈ S, r x Sᶜ) + 20 ≤ m) →
    (∀ X Y : Finset (Fin 23), Disjoint X Y →
      20 ≤ (∑ x ∈ X, r x X)/2 + (∑ x ∈ Y, r x Y)/2 + ∑ x ∈ (X ∪ Y)ᶜ, d x/2) →
    15 ≤ h → h ≤ 18 → 4*m ≤ 23*h →
    (∃ x y, F.Adj x y ∧ d x + d y = h) → (∀ x y, F.Adj x y → d x + d y ≤ h) →
    (14 ≤ h → h+54 ≤ m) → (16 ≤ h → h+56 ≤ m) →
    (∀ x, d x + 5 ≤ h ∧ (h ≤ d x + 5 → 9*m ≤ 440+25*d x) ∧
      (h ≤ d x + 6 → 8*m ≤ 440+28*d x)) →
    ∀ (A B : Finset (Fin 23)) (g : ℕ),
      let k := ((Aᶜ).filter fun z => N z = A).card
      let t (v : Fin 23) := r v Aᶜ
      ind A → A.card = 11 → ((∀ z, d z < 11) ∨ ∃ v, A = N v) →
      (∀ z ∈ Aᶜ, 1 ≤ r z A) → (∑ p ∈ A, d p) + (20+g) = m →
      (148+14*k)*g ≤ 1072 →
      (∑ p ∈ A, d p * d p) + (∑ v ∈ Aᶜ, t v * d v) + k*g ≤ 12*((∑ p ∈ A, d p)+g) →
      (∑ v ∈ Aᶜ, t v*(2*t v-d v)) + k*g ≤ 12*g →
      B ⊆ Aᶜ → ind B → 5 ≤ B.card → B.card ≤ 8 →
      (∀ T ⊆ Aᶜ, ind T → T.card ≤ B.card) →
      (∀ T ⊆ Aᶜ, 20 + (∑ v ∈ T, r v Aᶜ) ≤
        20+g + (∑ v ∈ T, r v T) + ∑ p ∈ A, min (r p T) (d p-r p T)) →
      False

def H2 : Prop :=
  ∀ (F : SimpleGraph (Fin 23)) [DecidableRel F.Adj] (h : ℕ),
    let m := F.edgeFinset.card
    let d (x : Fin 23) := F.degree x
    let N (x : Fin 23) := F.neighborFinset x
    let r (x : Fin 23) (T : Finset (Fin 23)) := (N x ∩ T).card
    let ind (T : Finset (Fin 23)) := ∀ x ∈ T, ∀ y ∈ T, ¬ F.Adj x y
    F.CliqueFree 3 → 68 ≤ m → m ≤ 87 →
    (m = 87 ∨ ((∀ x y, x ≠ y → ¬ F.Adj x y → ∃ z, F.Adj x z ∧ F.Adj y z) ∧
      ∀ x, 3 ≤ d x ∧ 22 ≤ ∑ y ∈ N x, d y)) →
    (∀ x, d x ≤ 10) → (∀ I, ind I → I.card ≤ 10 ∧ (∑ x ∈ I, d x) + 20 ≤ m) →
    (∀ S : Finset (Fin 23), (∑ x ∈ S, r x Sᶜ) + 20 ≤ m) →
    (∀ X Y : Finset (Fin 23), Disjoint X Y →
      20 ≤ (∑ x ∈ X, r x X)/2 + (∑ x ∈ Y, r x Y)/2 + ∑ x ∈ (X ∪ Y)ᶜ, d x/2) →
    14 ≤ h → h ≤ 18 → 4*m ≤ 23*h →
    (∃ x y, F.Adj x y ∧ d x + d y = h) → (∀ x y, F.Adj x y → d x + d y ≤ h) →
    (14 ≤ h → h+54 ≤ m) → (16 ≤ h → h+56 ≤ m) →
    (∀ x, d x + 5 ≤ h ∧ (h ≤ d x + 5 → 9*m ≤ 440+25*d x) ∧
      (h ≤ d x + 6 → 8*m ≤ 440+28*d x)) →
    ∀ (A B : Finset (Fin 23)) (g : ℕ),
      let k := ((Aᶜ).filter fun z => N z = A).card
      let t (v : Fin 23) := r v Aᶜ
      ind A → A.card = 10 → ((∀ z, d z < 10) ∨ ∃ v, A = N v) →
      (∀ z ∈ Aᶜ, 1 ≤ r z A) → (∑ p ∈ A, d p) + (20+g) = m →
      (62+6*k)*g ≤ 800 → 10*m + (52+6*k)*g ≤ 1500 →
      (∑ p ∈ A, d p * d p) + (∑ v ∈ Aᶜ, t v * d v) + k*g ≤ 13*((∑ p ∈ A, d p)+g) →
      (∑ v ∈ Aᶜ, t v*(2*t v-d v)) + k*g ≤ 13*g →
      B ⊆ Aᶜ → ind B → 5 ≤ B.card → B.card ≤ 9 →
      (∀ T ⊆ Aᶜ, ind T → T.card ≤ B.card) →
      (∀ T ⊆ Aᶜ, 20 + (∑ v ∈ T, r v Aᶜ) ≤
        20+g + (∑ v ∈ T, r v T) + ∑ p ∈ A, min (r p T) (d p-r p T)) →
      False

def H3 : Prop :=
  ∀ (F : SimpleGraph (Fin 23)) [DecidableRel F.Adj] (h : ℕ),
    let m := F.edgeFinset.card
    let d (x : Fin 23) := F.degree x
    let N (x : Fin 23) := F.neighborFinset x
    let r (x : Fin 23) (T : Finset (Fin 23)) := (N x ∩ T).card
    let ind (T : Finset (Fin 23)) := ∀ x ∈ T, ∀ y ∈ T, ¬ F.Adj x y
    F.CliqueFree 3 → 64 ≤ m → m ≤ 87 →
    (m = 87 ∨ ((∀ x y, x ≠ y → ¬ F.Adj x y → ∃ z, F.Adj x z ∧ F.Adj y z) ∧
      ∀ x, 3 ≤ d x ∧ 22 ≤ ∑ y ∈ N x, d y)) →
    (∀ x, d x ≤ 8) → (∀ I, ind I → I.card ≤ 9 ∧ (∑ x ∈ I, d x) + 20 ≤ m) →
    (∀ S : Finset (Fin 23), (∑ x ∈ S, r x Sᶜ) + 20 ≤ m) →
    (∀ X Y : Finset (Fin 23), Disjoint X Y →
      20 ≤ (∑ x ∈ X, r x X)/2 + (∑ x ∈ Y, r x Y)/2 + ∑ x ∈ (X ∪ Y)ᶜ, d x/2) →
    12 ≤ h → h ≤ 16 → 4*m ≤ 23*h →
    (∃ x y, F.Adj x y ∧ d x + d y = h) → (∀ x y, F.Adj x y → d x + d y ≤ h) →
    (14 ≤ h → h+54 ≤ m) → (16 ≤ h → h+56 ≤ m) →
    (∀ x, d x + 5 ≤ h ∧ (h ≤ d x + 5 → 9*m ≤ 440+25*d x) ∧
      (h ≤ d x + 6 → 8*m ≤ 440+28*d x)) →
    (h = 13 → 65 ≤ m ∧ m ≤ 72) →
    (∀ v, ∃ g : ℕ, (∑ p ∈ N v, d p) + (20+g) = m ∧
      (∑ p ∈ N v, d p) ≤ d v*(h-d v) ∧
      ∀ a : ℕ, 4*(2*a+1)*(20+g) ≤ (20+g)*h + (22-d v)*(g+2*(a*(a+1)))) →
    (∀ A, ind A → ∀ q : ℕ, (∑ p ∈ A, d p) + q = m →
      ∀ T ⊆ Aᶜ, 20 + (∑ z ∈ T, r z Aᶜ) ≤
        q + (∑ z ∈ T, r z T) + ∑ p ∈ A, min (r p T) (d p-r p T)) →
    ∀ v, 6 ≤ d v → (∀ w, d w ≤ d v) →
      ∀ B ⊆ (N v)ᶜ, ind B → 5 ≤ B.card →
        (∀ T ⊆ (N v)ᶜ, ind T → T.card ≤ B.card) → False

def H4 : Prop :=
  ∀ (F : SimpleGraph (Fin 23)) [DecidableRel F.Adj] (h : ℕ),
    let m := F.edgeFinset.card
    let d (x : Fin 23) := F.degree x
    let N (x : Fin 23) := F.neighborFinset x
    let r (x : Fin 23) (T : Finset (Fin 23)) := (N x ∩ T).card
    let ind (T : Finset (Fin 23)) := ∀ x ∈ T, ∀ y ∈ T, ¬ F.Adj x y
    F.CliqueFree 3 → 68 ≤ m → m ≤ 87 →
    (m = 87 ∨ ((∀ x y, x ≠ y → ¬ F.Adj x y → ∃ z, F.Adj x z ∧ F.Adj y z) ∧
      ∀ x, 3 ≤ d x ∧ 22 ≤ ∑ y ∈ N x, d y)) →
    (∀ x, d x ≤ 9) → (∀ I, ind I → I.card ≤ 9 ∧ (∑ x ∈ I, d x) + 20 ≤ m) →
    (∀ S : Finset (Fin 23), (∑ x ∈ S, r x Sᶜ) + 20 ≤ m) →
    (∀ X Y : Finset (Fin 23), Disjoint X Y →
      20 ≤ (∑ x ∈ X, r x X)/2 + (∑ x ∈ Y, r x Y)/2 + ∑ x ∈ (X ∪ Y)ᶜ, d x/2) →
    14 ≤ h → h ≤ 18 → 4*m ≤ 23*h →
    (∃ x y, F.Adj x y ∧ d x + d y = h) → (∀ x y, F.Adj x y → d x + d y ≤ h) →
    (14 ≤ h → h+54 ≤ m) → (16 ≤ h → h+56 ≤ m) →
    (∀ x, d x + 5 ≤ h ∧ (h ≤ d x + 5 → 9*m ≤ 440+25*d x) ∧
      (h ≤ d x + 6 → 8*m ≤ 440+28*d x)) →
    (∀ v, d v = 9 → ∀ z ∈ (N v)ᶜ, 1 ≤ r z (N v)) →
    (∀ v, ∃ g : ℕ, (∑ p ∈ N v, d p) + (20+g) = m ∧
      (∑ p ∈ N v, d p) ≤ d v*(h-d v) ∧
      ∀ a : ℕ, 4*(2*a+1)*(20+g) ≤ (20+g)*h + (22-d v)*(g+2*(a*(a+1)))) →
    (∀ A, ind A → ∀ q : ℕ, (∑ p ∈ A, d p) + q = m →
      ∀ T ⊆ Aᶜ, 20 + (∑ z ∈ T, r z Aᶜ) ≤
        q + (∑ z ∈ T, r z T) + ∑ p ∈ A, min (r p T) (d p-r p T)) →
    ∀ v, d v = 9 → (∀ w, d w ≤ d v) →
      ∀ B ⊆ (N v)ᶜ, ind B → 5 ≤ B.card →
        (∀ T ⊆ (N v)ᶜ, ind T → T.card ≤ B.card) → False

lemma total_twice (F : SimpleGraph (Fin 23)) [DecidableRel F.Adj] :
    (∑ x, ∑ y, if F.Adj x y then (1 : ℕ) else 0) = 2 * F.edgeFinset.card := by
  rw [← F.sum_degrees_eq_twice_card_edges]
  refine sum_congr rfl fun x _ => ?_
  rw [← F.card_neighborFinset_eq_degree, ← card_filter]
  congr 1
  ext y
  simp

lemma reindex (U : Finset (Fin 25)) (e : Fin 23 ≃ ↥U) (w : Fin 25 → Fin 25 → ℕ) :
    (∑ u ∈ U, ∑ v ∈ U, w u v) = ∑ i, ∑ j, w (e i) (e j) := by
  have one (f : Fin 25 → ℕ) : ∑ u ∈ U, f u = ∑ i, f (e i) := by
    exact (sum_attach U f).symm.trans (e.sum_comp fun u : ↥U => f u).symm
  rw [one]
  exact sum_congr rfl fun i _ => one _

lemma on_order (G : SimpleGraph (Fin 25)) [dg : DecidableRel G.Adj] (tf : G.CliqueFree 3)
    (U : Finset (Fin 25)) (size : U.card = 23)
    (hi : (∑ u ∈ U, ∑ v ∈ U, if G.Adj u v then (1 : ℕ) else 0) ≤ 174)
    (bad : ∀ c : Fin 25 → Bool,
      38 < ∑ u ∈ U, ∑ v ∈ U, if G.Adj u v ∧ c u = c v then (1 : ℕ) else 0) :
    ∃ (F : SimpleGraph (Fin 23)) (_ : DecidableRel F.Adj),
      F.CliqueFree 3 ∧ F.edgeFinset.card ≤ 87 ∧
      ∀ c : Fin 23 → Bool,
        38 < ∑ u, ∑ v, if F.Adj u v ∧ c u = c v then (1 : ℕ) else 0 := by
  let e := (equivFinOfCardEq size).symm
  let f : Fin 23 → Fin 25 := fun i => (e i).val
  have inj : Function.Injective f := fun _ _ h => e.injective (Subtype.ext h)
  let F := SimpleGraph.comap f G
  let decF : DecidableRel F.Adj := fun i j => dg (f i) (f j)
  have count : (∑ u ∈ U, ∑ v ∈ U, if G.Adj u v then (1 : ℕ) else 0)
      = 2 * F.edgeFinset.card :=
    (reindex U e (fun u v => if G.Adj u v then (1 : ℕ) else 0)).trans (total_twice F)
  refine ⟨F, inferInstance, ?_, by omega, ?_⟩
  · intro s hs
    obtain ⟨i,j,k,ij,ik,jk,_⟩ := is3Clique_iff.mp hs
    exact tf {f i,f j,f k} (is3Clique_triple_iff.mpr ⟨ij,ik,jk⟩)
  · intro c
    let d (u : Fin 25) := c (Function.invFun f u)
    have h := bad d
    rw [reindex U e] at h
    change 38 < ∑ i, ∑ j, if G.Adj (f i) (f j) ∧ d (f i) = d (f j) then (1 : ℕ) else 0 at h
    have ids (i) : d (f i) = c i := congrArg c (Function.leftInverse_invFun inj i)
    simp only [ids] at h
    exact h

lemma can_extend (F : SimpleGraph (Fin 23))
    (tf : F.CliqueFree 3) (x y : Fin 23)
    (miss : ¬ ∃ z, F.Adj x z ∧ F.Adj y z) :
    (F ⊔ edge x y).CliqueFree 3 := by
  intro t ht
  have hx := tf.mem_of_sup_edge_isNClique ht
  have hy : y ∈ t := tf.mem_of_sup_edge_isNClique
    (show (F ⊔ edge y x).IsNClique 3 t by rw [edge_comm y x]; exact ht)
  have ex : ¬ t ⊆ {x,y} := by
    intro h
    have le := card_le_card h
    rw [ht.2] at le
    have cp : ({x,y} : Finset (Fin 23)).card ≤ 2 := by
      exact (card_insert_le x {y}).trans (by simp)
    omega
  obtain ⟨z,hz,hout⟩ := not_subset.mp ex
  simp only [mem_insert, mem_singleton, not_or] at hout
  have get (a : Fin 23) (ha : a ∈ t) (az : z ≠ a) : F.Adj a z := by
    rcases (sup_adj _ _ _ _).mp (ht.1 ha hz az.symm) with h | h
    · exact h
    rcases ((edge_adj x y a z).mp h).1 with h | h
    · exact (hout.2 h.2).elim
    · exact (hout.1 h.2).elim
  exact miss ⟨z,get x hx hout.1,get y hy hout.2⟩

lemma saturate (F : SimpleGraph (Fin 23)) [DecidableRel F.Adj]
    (tf : F.CliqueFree 3) (hi : F.edgeFinset.card ≤ 87)
    (bad : ∀ c : Fin 23 → Bool,
        38 < ∑ u, ∑ v, if F.Adj u v ∧ c u = c v then (1 : ℕ) else 0)
    (n : ℕ) (fuel : 87 ≤ F.edgeFinset.card + n) :
    ∃ (H : SimpleGraph (Fin 23)) (_ : DecidableRel H.Adj),
      H.CliqueFree 3 ∧ H.edgeFinset.card ≤ 87 ∧
      (H.edgeFinset.card = 87 ∨ (∀ x y, x ≠ y → ¬ H.Adj x y → ∃ z, H.Adj x z ∧ H.Adj y z)) ∧
      ∀ c : Fin 23 → Bool,
        38 < ∑ u, ∑ v, if H.Adj u v ∧ c u = c v then (1 : ℕ) else 0 := by
  induction n generalizing F with
  | zero => exact ⟨F, inferInstance, tf, hi, Or.inl (by omega), bad⟩
  | succ n ih =>
    by_cases h : F.edgeFinset.card = 87 ∨ (∀ x y, x ≠ y → ¬ F.Adj x y → ∃ z, F.Adj x z ∧ F.Adj y z)
    · exact ⟨F, inferInstance, tf, hi, h, bad⟩
    obtain ⟨lt,miss⟩ := not_or.mp h
    obtain ⟨x,miss⟩ := not_forall.mp miss
    obtain ⟨y,miss⟩ := not_forall.mp miss
    obtain ⟨ne,miss⟩ := Classical.not_imp.mp miss
    obtain ⟨notA,none⟩ := Classical.not_imp.mp miss
    have count (H : SimpleGraph (Fin 23)) [DecidableRel H.Adj] (he : H = F ⊔ edge x y) :
        H.edgeFinset.card = F.edgeFinset.card + 1 := by
      subst H
      have fixed (i j : Fintype ↥(F ⊔ edge x y).edgeSet) :
          @edgeFinset _ (F ⊔ edge x y) i = @edgeFinset _ (F ⊔ edge x y) j :=
        congrArg (@edgeFinset _ (F ⊔ edge x y)) (Subsingleton.elim i j)
      exact (congrArg card (fixed _ _)).trans (F.card_edgeFinset_sup_edge notA ne)
    have grow := count (F ⊔ edge x y) rfl
    refine ih (F ⊔ edge x y) (can_extend F tf x y none)
      (by omega) ?_ (by omega)
    intro c
    refine lt_of_lt_of_le (bad c) (sum_le_sum fun u _ => sum_le_sum fun v _ => ?_)
    split_ifs with a b b
    · exact le_rfl
    · exact (b ⟨(sup_adj _ _ _ _).mpr (Or.inl a.1),a.2⟩).elim
    · exact Nat.zero_le _
    · exact le_rfl

lemma sum_flip (G : SimpleGraph (Fin 23)) [DecidableRel G.Adj]
    (X Y : Finset (Fin 23)) :
    (∑ x ∈ X, (G.neighborFinset x ∩ Y).card) = ∑ y ∈ Y, (G.neighborFinset y ∩ X).card := by
  simp_rw [inter_comm (G.neighborFinset _), ← filter_mem_eq_inter, card_filter,
    mem_neighborFinset]
  rw [sum_comm]
  exact sum_congr rfl fun x _ => sum_congr rfl fun a _ => by simp [adj_comm]

lemma independent_neighbors (G : SimpleGraph (Fin 23)) [DecidableRel G.Adj]
    (tf : G.CliqueFree 3) (v) : ∀ x ∈ G.neighborFinset v, ∀ y ∈ G.neighborFinset v, ¬ G.Adj x y := by
  intro x hx y hy xy
  rw [mem_neighborFinset] at hx hy
  exact tf {v,x,y} (is3Clique_triple_iff.mpr ⟨hx,hy,xy⟩)

lemma all_outside (G : SimpleGraph (Fin 23)) [DecidableRel G.Adj]
    (B : Finset (Fin 23)) (bi : ∀ x ∈ B, ∀ y ∈ B, ¬ G.Adj x y) (x) (hx : x ∈ B) :
    G.neighborFinset x ⊆ Bᶜ := by
  intro y hy
  rw [mem_neighborFinset] at hy
  exact mem_compl.mpr fun h => bi x hx y h hy

lemma failed_cuts (F : SimpleGraph (Fin 23)) [DecidableRel F.Adj]
    (bad : ∀ c : Fin 23 → Bool,
        38 < ∑ u, ∑ v, if F.Adj u v ∧ c u = c v then (1 : ℕ) else 0) :
    ∀ S : Finset (Fin 23), (∑ x ∈ S, (F.neighborFinset x ∩ Sᶜ).card) + 20 ≤ F.edgeFinset.card := by
  intro S
  let c : Fin 23 → Bool := fun x => decide (x ∈ S)
  let a (x) := ∑ y, if F.Adj x y ∧ c x = c y then (1 : ℕ) else 0
  have side (U : Finset (Fin 23)) (agree : ∀ x ∈ U, ∀ y, (c x = c y ↔ y ∈ U)) :
      (∑ x ∈ U, a x) + (∑ x ∈ U, (F.neighborFinset x ∩ Uᶜ).card) = ∑ x ∈ U, F.degree x := by
    rw [← sum_add_distrib]
    refine sum_congr rfl fun x hx => ?_
    have ax : a x = (F.neighborFinset x ∩ U).card := by
      dsimp only [a]
      rw [← card_filter]
      congr 1
      ext y
      simp only [mem_filter, mem_univ, true_and, mem_inter, mem_neighborFinset, agree x hx]
    rw [ax, ← card_neighborFinset_eq_degree]
    have cc := card_inter_add_card_sdiff (F.neighborFinset x) U
    rwa [sdiff_eq_inter_compl] at cc
  have left := side S (fun x hx y => by simp [c,hx])
  have right := side Sᶜ (fun x hx y => by simp [c,mem_compl.mp hx])
  have both := congrArg₂ (· + ·) left right
  rw [compl_compl, sum_flip F Sᶜ S, add_add_add_comm,
    sum_add_sum_compl, sum_add_sum_compl, F.sum_degrees_eq_twice_card_edges] at both
  have b : 38 < ∑ x, a x := bad c
  omega

lemma move_bound (G : SimpleGraph (Fin 23)) [DecidableRel G.Adj]
    (A : Finset (Fin 23)) (ai : ∀ x ∈ A, ∀ y ∈ A, ¬ G.Adj x y)
    (bad : ∀ S : Finset (Fin 23),
      (∑ x ∈ S, (G.neighborFinset x ∩ Sᶜ).card) + 20 ≤ G.edgeFinset.card)
    (U T : Finset (Fin 23)) (ua : U ⊆ A) (at' : Disjoint A T) :
    (∑ x ∈ A, G.degree x) + 20 +
      (∑ x ∈ T, (G.degree x + 2 * (G.neighborFinset x ∩ U).card)) ≤
    G.edgeFinset.card + (∑ a ∈ U, G.degree a) +
      (∑ x ∈ T, (2 * (G.neighborFinset x ∩ A).card +
        (G.neighborFinset x ∩ T).card)) := by
  let B := A \ U
  have bu : Disjoint B U := disjoint_left.mpr fun _ h h' => (mem_sdiff.mp h).2 h'
  have bt : Disjoint B T := at'.mono_left sdiff_subset
  have ba : B ⊆ A := sdiff_subset
  have h := bad (B ∪ T)
  rw [sum_union bt] at h
  have old : (∑ x ∈ B, (G.neighborFinset x ∩ (B ∪ T)ᶜ).card) +
      (∑ x ∈ T, (G.neighborFinset x ∩ B).card) = ∑ x ∈ B, G.degree x := by
    rw [sum_flip G T B, ← sum_add_distrib]
    refine sum_congr rfl fun x hx => ?_
    have eq : G.neighborFinset x ∩ (B ∪ T)ᶜ = G.neighborFinset x \ T := by
      ext y
      have n : y ∈ G.neighborFinset x → y ∉ B := fun hy hB =>
        ai x (ba hx) y (ba hB) (by simpa only [mem_neighborFinset] using hy)
      simp only [mem_inter, mem_compl, mem_union, mem_sdiff]
      tauto
    rw [eq, card_sdiff_add_card_inter, card_neighborFinset_eq_degree]
  have split : (∑ x ∈ T, (G.neighborFinset x ∩ B).card) +
      (∑ x ∈ T, (G.neighborFinset x ∩ U).card) =
      ∑ x ∈ T, (G.neighborFinset x ∩ A).card := by
    rw [← sum_add_distrib]
    refine sum_congr rfl fun x _ => ?_
    rw [← card_union_of_disjoint
      (show Disjoint (G.neighborFinset x ∩ B) (G.neighborFinset x ∩ U) from
        bu.mono inter_subset_right inter_subset_right),
      ← inter_union_distrib_left, show B ∪ U = A from sdiff_union_of_subset ua]
  have new : (∑ x ∈ T, (G.neighborFinset x ∩ (B ∪ T)ᶜ).card) +
      ((∑ x ∈ T, (G.neighborFinset x ∩ B).card) +
       (∑ x ∈ T, (G.neighborFinset x ∩ T).card)) = ∑ x ∈ T, G.degree x := by
    rw [← sum_add_distrib, ← sum_add_distrib]
    refine sum_congr rfl fun x _ => ?_
    have eq : G.neighborFinset x ∩ (B ∪ T)ᶜ = G.neighborFinset x \ (B ∪ T) := by
      ext; simp
    rw [← card_union_of_disjoint (bt.mono inter_subset_right inter_subset_right),
      ← inter_union_distrib_left, eq, card_sdiff_add_card_inter, card_neighborFinset_eq_degree]
  have weight : (∑ x ∈ B, G.degree x) + (∑ x ∈ U, G.degree x) =
      ∑ x ∈ A, G.degree x := by
    rw [← sum_union bu,
      show B ∪ U = A from sdiff_union_of_subset ua]
  simp only [sum_add_distrib, ← mul_sum]
  omega

lemma pinned_best (G : SimpleGraph (Fin 23)) [DecidableRel G.Adj]
    (X Y : Finset (Fin 23)) (dis : Disjoint X Y) :
    ∃ S : Finset (Fin 23), X ⊆ S ∧ Y ⊆ Sᶜ ∧ ∀ z ∈ (X ∪ Y)ᶜ,
      (if z ∈ S then (G.neighborFinset z ∩ S).card
       else (G.neighborFinset z ∩ Sᶜ).card) ≤ G.degree z / 2 := by
  let cut := fun U : Finset (Fin 23) => ∑ x ∈ U, (G.neighborFinset x ∩ Uᶜ).card
  have inv (U : Finset (Fin 23)) : cut Uᶜ = cut U := by
    dsimp only [cut]
    rw [compl_compl, sum_flip G Uᶜ U]
  have stable (U : Finset (Fin 23)) (z : Fin 23) (hz : z ∈ U)
      (opt : cut (U.erase z) ≤ cut U) :
      (G.neighborFinset z ∩ U).card ≤ G.degree z / 2 := by
    have co : (U.erase z)ᶜ = insert z Uᶜ := by
      ext w
      by_cases hw : w = z <;> simp [hw]
    have out : z ∉ Uᶜ := fun h => mem_compl.mp h hz
    have same : G.neighborFinset z ∩ U.erase z = G.neighborFinset z ∩ U := by
      ext w
      by_cases hw : w = z
      · subst w
        simp [G.notMem_neighborFinset_self z]
      · simp [hw]
    dsimp only [cut] at opt
    rw [sum_flip G (U.erase z) (U.erase z)ᶜ, co, sum_insert out, same,
      sum_flip G Uᶜ (U.erase z)] at opt
    have old := sum_erase_add U (fun x => (G.neighborFinset x ∩ Uᶜ).card) hz
    have split := card_sdiff_add_card_inter (G.neighborFinset z) U
    have eq : G.neighborFinset z \ U = G.neighborFinset z ∩ Uᶜ := by
      ext w
      simp
    rw [eq, card_neighborFinset_eq_degree] at split
    omega
  let A := univ.filter fun U : Finset (Fin 23) => X ⊆ U ∧ Y ⊆ Uᶜ
  have hx : X ∈ A := mem_filter.mpr ⟨mem_univ _, fun _ h => h,
    fun _ hy => mem_compl.mpr fun h => disjoint_left.mp dis h hy⟩
  obtain ⟨S, hS, best⟩ := exists_max_image A cut ⟨X, hx⟩
  obtain ⟨xs, ys⟩ := (mem_filter.mp hS).2
  refine ⟨S, xs, ys, ?_⟩
  intro z hz
  have nx : z ∉ X := fun h => mem_compl.mp hz (mem_union_left _ h)
  have ny : z ∉ Y := fun h => mem_compl.mp hz (mem_union_right _ h)
  by_cases h : z ∈ S
  · rw [if_pos h]
    apply stable S z h
    apply best
    refine mem_filter.mpr ⟨mem_univ _, ?_, ?_⟩
    · exact fun w hw => mem_erase.mpr ⟨fun e => nx (e ▸ hw), xs hw⟩
    · exact fun w hw => mem_compl.mpr fun hw' => mem_compl.mp (ys hw) (mem_erase.mp hw').2
  · rw [if_neg h]
    apply stable Sᶜ z (mem_compl.mpr h)
    rw [← inv (Sᶜ.erase z), inv S]
    apply best
    refine mem_filter.mpr ⟨mem_univ _, ?_, ?_⟩
    · exact fun w hw => mem_compl.mpr fun hw' => mem_compl.mp (mem_erase.mp hw').2 (xs hw)
    · rw [compl_compl]
      exact fun w hw => mem_erase.mpr ⟨fun e => ny (e ▸ hw), ys hw⟩

lemma pinned (G : SimpleGraph (Fin 23)) [DecidableRel G.Adj]
    (bad : ∀ S : Finset (Fin 23), (∑ x ∈ S, (G.neighborFinset x ∩ Sᶜ).card) + 20 ≤
      G.edgeFinset.card)
    (X Y : Finset (Fin 23)) (dis : Disjoint X Y) :
    20 ≤ (∑ x ∈ X, (G.neighborFinset x ∩ X).card) / 2 +
      (∑ x ∈ Y, (G.neighborFinset x ∩ Y).card) / 2 +
      ∑ x ∈ (X ∪ Y)ᶜ, G.degree x / 2 := by
  have twice (U : Finset (Fin 23)) :
      ∃ k : ℕ, (∑ z ∈ U, (G.neighborFinset z ∩ U).card) = 2 * k := by
    induction U using Finset.induction_on with
    | empty => exact ⟨0, by simp⟩
    | @insert z U hz ih =>
      obtain ⟨k, hk⟩ := ih
      have same : G.neighborFinset z ∩ insert z U = G.neighborFinset z ∩ U := by
        ext w
        by_cases hw : w = z
        · subst w
          simp [G.notMem_neighborFinset_self z]
        · simp
      refine ⟨(G.neighborFinset z ∩ U).card + k, ?_⟩
      rw [sum_insert hz, same, sum_flip G U (insert z U), sum_insert hz, hk]
      omega
  have side (T U : Finset (Fin 23)) (sub : U ⊆ T)
      (pay : ∀ z ∈ T \ U, (G.neighborFinset z ∩ T).card ≤ G.degree z / 2) :
      (∑ z ∈ T, G.degree z) ≤ (∑ z ∈ T, (G.neighborFinset z ∩ Tᶜ).card) +
        (∑ z ∈ U, (G.neighborFinset z ∩ U).card) + 2 * ∑ z ∈ T \ U, G.degree z / 2 := by
    have split : (∑ z ∈ T, G.degree z) =
        (∑ z ∈ T, (G.neighborFinset z ∩ T).card) +
        (∑ z ∈ T, (G.neighborFinset z ∩ Tᶜ).card) := by
      rw [← sum_add_distrib]
      refine sum_congr rfl fun z _ => ?_
      rw [← Finset.sdiff_eq_inter_compl (G.neighborFinset z) T, card_inter_add_card_sdiff,
        card_neighborFinset_eq_degree]
    have outside : (∑ z ∈ T \ U, (G.neighborFinset z ∩ T).card) ≤
        ∑ z ∈ T \ U, G.degree z / 2 := sum_le_sum pay
    have inside : (∑ z ∈ T \ U, (G.neighborFinset z ∩ U).card) ≤
        ∑ z ∈ T \ U, G.degree z / 2 := by
      refine le_trans ?_ outside
      refine sum_le_sum fun z _ => card_le_card ?_
      exact fun _ h => mem_inter.mpr ⟨(mem_inter.mp h).1, sub (mem_inter.mp h).2⟩
    rw [← sum_sdiff sub (f := fun z => (G.neighborFinset z ∩ T).card),
      sum_flip G U T, ← sum_sdiff sub (f := fun z => (G.neighborFinset z ∩ U).card)] at split
    omega
  obtain ⟨S, xs, ys, opt⟩ := pinned_best G X Y dis
  have cover : (S \ X) ∪ (Sᶜ \ Y) ⊆ (X ∪ Y)ᶜ := by
    intro z hz
    refine mem_compl.mpr fun h => ?_
    rcases mem_union.mp hz with h₁ | h₂
    · obtain ⟨hzS, hzX⟩ := mem_sdiff.mp h₁
      exact (mem_union.mp h).elim hzX (fun hy => mem_compl.mp (ys hy) hzS)
    · obtain ⟨hzS, hzY⟩ := mem_sdiff.mp h₂
      exact (mem_union.mp h).elim (fun hx => mem_compl.mp hzS (xs hx)) hzY
  have left := side S X xs (by
    intro z hz
    have h := opt z (cover (mem_union.mpr (Or.inl hz)))
    rwa [if_pos (mem_sdiff.mp hz).1] at h)
  have right := side Sᶜ Y ys (by
    intro z hz
    have h := opt z (cover (mem_union.mpr (Or.inr hz)))
    rwa [if_neg (mem_compl.mp (mem_sdiff.mp hz).1)] at h)
  rw [compl_compl, sum_flip G Sᶜ S] at right
  have separate : Disjoint (S \ X) (Sᶜ \ Y) :=
    disjoint_left.mpr fun _ h k => mem_compl.mp (mem_sdiff.mp k).1 (mem_sdiff.mp h).1
  have bound : (∑ z ∈ S \ X, G.degree z / 2) + (∑ z ∈ Sᶜ \ Y, G.degree z / 2) ≤
      ∑ z ∈ (X ∪ Y)ᶜ, G.degree z / 2 := by
    rw [← sum_union separate]
    exact sum_le_sum_of_subset cover
  have whole := sum_add_sum_compl S (fun z => G.degree z)
  rw [sum_degrees_eq_twice_card_edges] at whole
  obtain ⟨a, ha⟩ := twice X
  obtain ⟨b, hb⟩ := twice Y
  have fail := bad S
  omega

lemma inside_zero (G : SimpleGraph (Fin 23)) [DecidableRel G.Adj]
    (X : Finset (Fin 23)) (h : ∀ x ∈ X, ∀ y ∈ X, ¬ G.Adj x y) :
    (∑ x ∈ X, (G.neighborFinset x ∩ X).card) = 0 := by
  refine sum_eq_zero fun x hx => card_eq_zero.mpr ?_
  refine eq_empty_iff_forall_notMem.mpr fun y hy => ?_
  exact h x hx y (mem_inter.mp hy).2 ((G.mem_neighborFinset x y).mp (mem_inter.mp hy).1)

lemma independent_cap (G : SimpleGraph (Fin 23)) [DecidableRel G.Adj]
    (bad : ∀ S : Finset (Fin 23), (∑ x ∈ S, (G.neighborFinset x ∩ Sᶜ).card) + 20 ≤ G.edgeFinset.card)
    (X : Finset (Fin 23)) (h : ∀ x ∈ X, ∀ y ∈ X, ¬ G.Adj x y) :
    (∑ x ∈ X, G.degree x) + 20 ≤ G.edgeFinset.card := by
  have eq : (∑ x ∈ X, G.degree x) = ∑ x ∈ X, (G.neighborFinset x ∩ Xᶜ).card := by
    refine sum_congr rfl fun x hx => ?_
    rw [inter_eq_left.mpr (all_outside G X h x hx), card_neighborFinset_eq_degree]
  rw [eq]
  exact bad X

lemma two_sides (G : SimpleGraph (Fin 23)) [DecidableRel G.Adj]
    (deg : ∀ x, G.degree x ≤ 13)
    (bad : ∀ S : Finset (Fin 23), (∑ x ∈ S, (G.neighborFinset x ∩ Sᶜ).card) + 20 ≤ G.edgeFinset.card)
    (X Y : Finset (Fin 23)) (dis : Disjoint X Y)
    (hx : ∀ x ∈ X, ∀ y ∈ X, ¬ G.Adj x y) (hy : ∀ x ∈ Y, ∀ y ∈ Y, ¬ G.Adj x y) :
    X.card + Y.card ≤ 19 := by
  have h := pinned G bad X Y dis
  rw [inside_zero G X hx, inside_zero G Y hy] at h
  have high : (∑ x ∈ (X ∪ Y)ᶜ, G.degree x / 2) ≤ ∑ _x ∈ (X ∪ Y)ᶜ, 6 := by
    refine sum_le_sum fun x _ => ?_
    have := deg x
    omega
  rw [sum_const, smul_eq_mul, Finset.card_compl, Fintype.card_fin,
    card_union_of_disjoint dis] at high
  omega

lemma degree_pair (G : SimpleGraph (Fin 23)) [DecidableRel G.Adj]
    (deg : ∀ x, G.degree x ≤ 13)
    (bad : ∀ S : Finset (Fin 23), (∑ x ∈ S, (G.neighborFinset x ∩ Sᶜ).card) + 20 ≤ G.edgeFinset.card)
    (tf : G.CliqueFree 3) (x y) (xy : G.Adj x y) :
    G.degree x + G.degree y ≤ 19 := by
  have dis : Disjoint (G.neighborFinset x) (G.neighborFinset y) := by
    refine disjoint_left.mpr fun z hx hy => ?_
    exact independent_neighbors G tf x y ((G.mem_neighborFinset x y).mpr xy) z hx
      ((G.mem_neighborFinset y z).mp hy)
  simpa only [card_neighborFinset_eq_degree] using two_sides G deg bad _ _ dis
    (independent_neighbors G tf x) (independent_neighbors G tf y)

lemma double_mantel (F : SimpleGraph (Fin 23)) [DecidableRel F.Adj]
    (tf : F.CliqueFree 3) (R : Finset (Fin 23)) :
    2 * (∑ x ∈ R, (F.neighborFinset x ∩ R).card) ≤ R.card * R.card := by
  by_cases er : R = ∅
  · simp [er]
  let d (x : Fin 23) := (F.neighborFinset x ∩ R).card
  obtain ⟨x, _, mx⟩ := R.exists_max_image d (nonempty_iff_ne_empty.mpr er)
  let Y := F.neighborFinset x ∩ R
  have yr : Y ⊆ R := inter_subset_right
  have bd : (∑ y ∈ Y, d y) ≤ ∑ _y ∈ Y, (R \ Y).card := by
    refine sum_le_sum fun y hy => card_le_card fun z hz => ?_
    refine mem_sdiff.mpr ⟨(mem_inter.mp hz).2, fun h => ?_⟩
    exact independent_neighbors F tf x y (mem_inter.mp hy).1 z (mem_inter.mp h).1
      ((F.mem_neighborFinset y z).mp (mem_inter.mp hz).1)
  have bd' : (∑ y ∈ R \ Y, d y) ≤ ∑ _y ∈ R \ Y, Y.card :=
    sum_le_sum fun y hy => mx y (mem_sdiff.mp hy).1
  have lt := add_le_add bd bd'
  rw [add_comm, sum_sdiff yr, sum_const, sum_const, smul_eq_mul, smul_eq_mul] at lt
  have eq : Y.card + (R \ Y).card = R.card := by
    have le := card_le_card yr
    rw [card_sdiff_of_subset yr]
    omega
  change 2 * (∑ x ∈ R, d x) ≤ _
  rw [← eq]
  rcases le_total Y.card (R \ Y).card with h | h
  · have eq' := Nat.sub_add_cancel h
    generalize (R \ Y).card - Y.card = w at eq'
    rw [← eq'] at lt ⊢
    nlinarith
  · have eq' := Nat.sub_add_cancel h
    generalize Y.card - (R \ Y).card = w at eq'
    rw [← eq'] at lt ⊢
    nlinarith

lemma inside_count (F : SimpleGraph (Fin 23)) [DecidableRel F.Adj]
    (A : Finset (Fin 23)) (ai : ∀ x ∈ A, ∀ y ∈ A, ¬ F.Adj x y) :
    (∑ x ∈ Aᶜ, (F.neighborFinset x ∩ Aᶜ).card) + 2 * (∑ x ∈ A, F.degree x) =
      2 * F.edgeFinset.card := by
  have cross := sum_flip F Aᶜ A
  have out : (∑ x ∈ A, (F.neighborFinset x ∩ Aᶜ).card) = ∑ x ∈ A, F.degree x := by
    refine sum_congr rfl fun x hx => ?_
    rw [inter_eq_left.mpr (all_outside F A ai x hx), card_neighborFinset_eq_degree]
  have split : (∑ x ∈ Aᶜ, (F.neighborFinset x ∩ A).card) +
      (∑ x ∈ Aᶜ, (F.neighborFinset x ∩ Aᶜ).card) = ∑ x ∈ Aᶜ, F.degree x := by
    rw [← sum_add_distrib]
    refine sum_congr rfl fun x _ => ?_
    rw [← Finset.sdiff_eq_inter_compl, card_inter_add_card_sdiff, card_neighborFinset_eq_degree]
  have h := sum_add_sum_compl A (fun x => F.degree x)
  rw [F.sum_degrees_eq_twice_card_edges] at h
  omega

lemma disj_edge (F : SimpleGraph (Fin 23)) [DecidableRel F.Adj] (tf : F.CliqueFree 3)
    {x y : Fin 23} (e : F.Adj x y) :
    Disjoint (F.neighborFinset x) (F.neighborFinset y) := by
  refine disjoint_left.mpr fun z hx hy => ?_
  exact tf {x,y,z} (is3Clique_triple_iff.mpr ⟨e,(F.mem_neighborFinset x z).mp hx,
    (F.mem_neighborFinset y z).mp hy⟩)

lemma cross_join (F : SimpleGraph (Fin 23)) [DecidableRel F.Adj]
    (S X Y : Finset (Fin 23)) (d : Disjoint X Y) :
    (∑ z ∈ S, (F.neighborFinset z ∩ (X ∪ Y)).card) =
      (∑ z ∈ S, (F.neighborFinset z ∩ X).card) +
      (∑ z ∈ S, (F.neighborFinset z ∩ Y).card) := by
  rw [← sum_add_distrib]
  refine sum_congr rfl fun z _ => ?_
  rw [inter_union_distrib_left, card_union_of_disjoint
    (d.mono inter_subset_right inter_subset_right)]

lemma inside_join (F : SimpleGraph (Fin 23)) [DecidableRel F.Adj]
    (X Y : Finset (Fin 23)) (d : Disjoint X Y) :
    (∑ z ∈ X ∪ Y, (F.neighborFinset z ∩ (X ∪ Y)).card) =
      (∑ z ∈ X, (F.neighborFinset z ∩ X).card) +
      (∑ z ∈ Y, (F.neighborFinset z ∩ Y).card) +
      2 * ∑ z ∈ X, (F.neighborFinset z ∩ Y).card := by
  rw [sum_union d, cross_join F X X Y d, cross_join F Y X Y d, sum_flip F Y X]
  omega

lemma paired_edge (F : SimpleGraph (Fin 23)) [DecidableRel F.Adj]
    (bad : ∀ S : Finset (Fin 23), (∑ x ∈ S, (F.neighborFinset x ∩ Sᶜ).card) + 20 ≤ F.edgeFinset.card)
    (top : ∀ z, F.degree z ≤ 11)
    (X Y : Finset (Fin 23)) (d : Disjoint X Y)
    (xi : ∀ x ∈ X, ∀ y ∈ X, ¬ F.Adj x y)
    (yi : ∀ x ∈ Y, ∀ y ∈ Y, ¬ F.Adj x y)
    (sz : X.card + Y.card = 19)
    (r : Fin 23) (hr : r ∈ (X ∪ Y)ᶜ) : 5 ≤ (F.neighborFinset r ∩ X).card := by
  have nr := mem_compl.mp hr
  have rX : Disjoint {r} X := disjoint_singleton_left.mpr fun h => nr (mem_union_left _ h)
  have rY : Disjoint {r} Y := disjoint_singleton_left.mpr fun h => nr (mem_union_right _ h)
  have dy := disjoint_union_left.mpr ⟨rY,d⟩
  have win := pinned F bad _ _ dy
  have ri : ∀ i ∈ ({r} : Finset (Fin 23)), ∀ j ∈ ({r} : Finset (Fin 23)), ¬ F.Adj i j := by
    simp
  rw [inside_join F _ _ rX, inside_zero F _ ri, inside_zero F X xi, inside_zero F Y yi,
    sum_singleton] at win
  have bound : (∑ z ∈ (({r} ∪ X) ∪ Y)ᶜ, F.degree z / 2) ≤
      ∑ _z ∈ (({r} ∪ X) ∪ Y)ᶜ, 5 := by
    refine sum_le_sum fun z _ => ?_
    have := top z
    omega
  rw [sum_const, smul_eq_mul, Finset.card_compl, Fintype.card_fin,
    card_union_of_disjoint dy, card_union_of_disjoint rX, card_singleton] at bound
  omega

lemma parts_bound (F : SimpleGraph (Fin 23)) [DecidableRel F.Adj]
    (bad : ∀ S : Finset (Fin 23), (∑ x ∈ S, (F.neighborFinset x ∩ Sᶜ).card) + 20 ≤ F.edgeFinset.card)
    (X Y R : Finset (Fin 23)) (d : Disjoint X Y) (r : R = (X ∪ Y)ᶜ)
    (xi : ∀ x ∈ X, ∀ y ∈ X, ¬ F.Adj x y)
    (yi : ∀ x ∈ Y, ∀ y ∈ Y, ¬ F.Adj x y)
    (ri : ∀ x ∈ R, ∀ y ∈ R, ¬ F.Adj x y)
    (U T : Finset (Fin 23)) (ux : U ⊆ X) (ty : T ⊆ Y) :
    20 ≤ (∑ z ∈ U, (F.neighborFinset z ∩ T).card) +
      (∑ z ∈ X \ U, (F.neighborFinset z ∩ (Y \ T)).card) +
      (∑ z ∈ X \ U, (F.neighborFinset z ∩ R).card) +
      (∑ z ∈ Y \ T, (F.neighborFinset z ∩ R).card) := by
  let L := X \ U
  let M := Y \ T
  have xt : Disjoint U T := d.mono ux ty
  have lm : Disjoint L M := d.mono sdiff_subset sdiff_subset
  have ru : Disjoint (X ∪ Y) R := by rw [r]; exact disjoint_compl_right
  have lr : Disjoint (L ∪ M) R :=
    ru.mono_left (union_subset_union sdiff_subset sdiff_subset)
  have both : (L ∪ M) ∪ R = (U ∪ T)ᶜ := by
    ext z
    have hu : z ∈ U → z ∈ X := fun hz => ux hz
    have ht : z ∈ T → z ∈ Y := fun hz => ty hz
    have notboth : z ∈ X → z ∈ Y → False := fun hx hy => disjoint_left.mp d hx hy
    simp only [L,M,r,mem_union,mem_sdiff,mem_compl]
    tauto
  have win := pinned F bad (U ∪ T) ((L ∪ M) ∪ R) (by rw [both]; exact disjoint_compl_right)
  have nil : ((U ∪ T) ∪ ((L ∪ M) ∪ R))ᶜ = ∅ := by
    rw [both]
    ext z
    simp only [mem_compl, mem_union, notMem_empty, iff_false]
    tauto
  have si (A B : Finset (Fin 23)) (sub : A ⊆ B)
      (bi : ∀ x ∈ B, ∀ y ∈ B, ¬ F.Adj x y) :
      (∑ z ∈ A, (F.neighborFinset z ∩ A).card) = 0 :=
    inside_zero F A (fun x hx y hy => bi x (sub hx) y (sub hy))
  rw [nil, sum_empty, inside_join F U T xt, inside_join F _ _ lr, inside_join F L M lm,
    sum_union lm, si U X ux xi, si T Y ty yi, si L X sdiff_subset xi,
    si M Y sdiff_subset yi, inside_zero F R ri] at win
  dsimp only [L,M] at win
  omega

lemma touched_edge (F : SimpleGraph (Fin 23)) [DecidableRel F.Adj]
    (hi : F.edgeFinset.card ≤ 99)
    (bad : ∀ S : Finset (Fin 23), (∑ x ∈ S, (F.neighborFinset x ∩ Sᶜ).card) + 20 ≤ F.edgeFinset.card)
    (X Y R : Finset (Fin 23)) (d : Disjoint X Y) (r : R = (X ∪ Y)ᶜ)
    (xi : ∀ x ∈ X, ∀ y ∈ X, ¬ F.Adj x y)
    (yi : ∀ x ∈ Y, ∀ y ∈ Y, ¬ F.Adj x y)
    (ri : ∀ x ∈ R, ∀ y ∈ R, ¬ F.Adj x y) :
    ∃ x ∈ X, ∃ y ∈ Y, F.Adj x y ∧
      0 < (F.neighborFinset x ∩ R).card ∧ 0 < (F.neighborFinset y ∩ R).card := by
  let S := X.filter fun x => 0 < (F.neighborFinset x ∩ R).card
  let T := Y.filter fun x => 0 < (F.neighborFinset x ∩ R).card
  have sx : S ⊆ X := filter_subset _ _
  have ty : T ⊆ Y := filter_subset _ _
  by_contra no
  have sep (x) (hx : x ∈ S) (y) (hy : y ∈ T) (e : F.Adj x y) : False :=
    no ⟨x,sx hx,y,ty hy,e,(mem_filter.mp hx).2,(mem_filter.mp hy).2⟩
  have st : ∀ x ∈ S ∪ T, ∀ y ∈ S ∪ T, ¬ F.Adj x y := by
    intro x hx y hy e
    rcases mem_union.mp hx with hx | hx <;> rcases mem_union.mp hy with hy | hy
    · exact xi x (sx hx) y (sx hy) e
    · exact sep x hx y hy e
    · exact sep y hy x hx e.symm
    · exact yi x (ty hx) y (ty hy) e
  have rest (A : Finset (Fin 23)) (ar : Disjoint A R)
      (ai : ∀ x ∈ A, ∀ y ∈ A, ¬ F.Adj x y) :
      let U := A.filter fun x => 0 < (F.neighborFinset x ∩ R).card
      (∑ x ∈ A \ U, F.degree x) + (∑ x ∈ R, F.degree x) + 20 ≤ F.edgeFinset.card := by
    intro U
    have sep' (x) (hx : x ∈ A \ U) (y) (hy : y ∈ R) (e : F.Adj x y) : False := by
      exact (mem_sdiff.mp hx).2 (mem_filter.mpr ⟨(mem_sdiff.mp hx).1,
        card_pos.mpr ⟨y,mem_inter.mpr ⟨(F.mem_neighborFinset x y).mpr e,hy⟩⟩⟩)
    rw [← sum_union (ar.mono_left (show A \ U ⊆ A from sdiff_subset))]
    refine independent_cap F bad _ ?_
    intro x hx y hy e
    rcases mem_union.mp hx with hx | hx <;> rcases mem_union.mp hy with hy | hy
    · exact ai x (mem_sdiff.mp hx).1 y (mem_sdiff.mp hy).1 e
    · exact sep' x hx y hy e
    · exact sep' y hy x hx e.symm
    · exact ri x hx y hy e
  have a := independent_cap F bad X xi
  have b := independent_cap F bad Y yi
  have c := independent_cap F bad _ st
  rw [sum_union (d.mono sx ty)] at c
  have ru : Disjoint (X ∪ Y) R := by rw [r]; exact disjoint_compl_right
  have f := rest X (ru.mono_left subset_union_left) xi
  have g := rest Y (ru.mono_left subset_union_right) yi
  have xsum := sum_sdiff sx (f := fun z => F.degree z)
  have ysum := sum_sdiff ty (f := fun z => F.degree z)
  have total := sum_add_sum_compl (X ∪ Y) (fun z => F.degree z)
  rw [← r, sum_union d, F.sum_degrees_eq_twice_card_edges] at total
  dsimp only [S,T] at c xsum ysum
  dsimp only at f g
  omega

lemma meet_bound (F : SimpleGraph (Fin 23)) [DecidableRel F.Adj] (tf : F.CliqueFree 3)
    (R : Finset (Fin 23)) {x y : Fin 23} (e : F.Adj x y) :
    (F.neighborFinset x ∩ R).card + (F.neighborFinset y ∩ R).card ≤ R.card := by
  rw [← card_union_of_disjoint ((disj_edge F tf e).mono inter_subset_left inter_subset_left)]
  exact card_le_card (union_subset inter_subset_right inter_subset_right)

lemma touches (F : SimpleGraph (Fin 23)) [DecidableRel F.Adj] (tf : F.CliqueFree 3)
    (R Y : Finset (Fin 23))
    (many : ∀ r ∈ R, 5 ≤ (F.neighborFinset r ∩ Y).card)
    (z : Fin 23) (live : 0 < (F.neighborFinset z ∩ R).card) :
    let T := Y.filter fun y => 0 < (F.neighborFinset y ∩ R).card
    (F.neighborFinset z ∩ T).card + 5 ≤ T.card := by
  intro T
  obtain ⟨r, hr⟩ := card_pos.mp live
  obtain ⟨zr,rr⟩ := mem_inter.mp hr
  have sub : F.neighborFinset r ∩ Y ⊆ F.neighborFinset r ∩ T := by
    intro w hw
    obtain ⟨rw',wy⟩ := mem_inter.mp hw
    refine mem_inter.mpr ⟨rw',mem_filter.mpr ⟨wy,card_pos.mpr ⟨r,mem_inter.mpr ⟨?_,rr⟩⟩⟩⟩
    exact (F.mem_neighborFinset w r).mpr ((F.mem_neighborFinset r w).mp rw').symm
  exact (Nat.add_le_add_left ((many r rr).trans (card_le_card sub)) _).trans
    (meet_bound F tf T ((F.mem_neighborFinset z r).mp zr))

lemma support_weight (F : SimpleGraph (Fin 23)) [DecidableRel F.Adj]
    (X R : Finset (Fin 23)) (k : ℕ) (large : 2 ≤ k)
    (cap : ∀ x ∈ X, (F.neighborFinset x ∩ R).card ≤ k) :
    let s (x : Fin 23) := (F.neighborFinset x ∩ R).card
    (∑ x ∈ X, s x) + (k-1) * (X.filter fun x => s x = 1).card +
      (k-2) * (X.filter fun x => s x = 2).card ≤
    k * (X.filter fun x => 0 < s x).card := by
  intro s
  rw [card_filter, card_filter, card_filter, mul_sum, mul_sum, mul_sum,
    ← sum_add_distrib, ← sum_add_distrib]
  refine sum_le_sum fun x hx => ?_
  have h : s x ≤ k := cap x hx
  split_ifs <;> simp only [Nat.mul_zero, Nat.mul_one] <;> omega

lemma all_seen (F : SimpleGraph (Fin 23)) [DecidableRel F.Adj] (tf : F.CliqueFree 3)
    (Y R : Finset (Fin 23)) (rsize : R.card = 4) (x : Fin 23)
    (full : (F.neighborFinset x ∩ R).card = 4) :
    (F.neighborFinset x ∩ Y).card + (Y.filter fun y => 0 < (F.neighborFinset y ∩ R).card).card
      ≤ Y.card := by
  let T := Y.filter fun y => 0 < (F.neighborFinset y ∩ R).card
  have d : Disjoint (F.neighborFinset x ∩ Y) T := by
    refine disjoint_left.mpr fun y hy ht => ?_
    have h := meet_bound F tf R ((F.mem_neighborFinset x y).mp (mem_inter.mp hy).1)
    have pos := (mem_filter.mp ht).2
    omega
  rw [← card_union_of_disjoint d]
  exact card_le_card (union_subset inter_subset_right (filter_subset _ _))

lemma support_options (F : SimpleGraph (Fin 23)) [DecidableRel F.Adj] (tf : F.CliqueFree 3)
    (bad : ∀ S : Finset (Fin 23), (∑ x ∈ S, (F.neighborFinset x ∩ Sᶜ).card) + 20 ≤ F.edgeFinset.card)
    (X Y R : Finset (Fin 23)) (d : Disjoint X Y) (r : R = (X ∪ Y)ᶜ)
    (xi : ∀ x ∈ X, ∀ y ∈ X, ¬ F.Adj x y)
    (yi : ∀ x ∈ Y, ∀ y ∈ Y, ¬ F.Adj x y)
    (ri : ∀ x ∈ R, ∀ y ∈ R, ¬ F.Adj x y)
    (rsize : R.card = 4) (many : ∀ z ∈ R, 5 ≤ (F.neighborFinset z ∩ X).card) :
    let s (x : Fin 23) := (F.neighborFinset x ∩ R).card
    let a := (X.filter fun x => 0 < s x).card
    let b := (Y.filter fun y => 0 < s y).card
    let i := (X.filter fun x => s x = 1).card
    let j := (X.filter fun x => s x = 2).card
    3*i+2*j+20 ≤ 4*a ∧ (2*i+j+20 ≤ 3*a ∨ 3*i+2*j+24+b ≤ 4*a+Y.card) := by
  intro s a b i j
  have cap (x) (_ : x ∈ X) : s x ≤ 4 := (card_le_card inter_subset_right).trans rsize.le
  have base : 20 ≤ ∑ x ∈ X, s x := by
    have le : (∑ _z ∈ R, 5) ≤ ∑ z ∈ R, (F.neighborFinset z ∩ X).card :=
      sum_le_sum many
    rw [sum_const, smul_eq_mul, rsize, sum_flip F R X] at le
    exact le
  have w : (∑ x ∈ X, s x) + 3*i + 2*j ≤ 4*a :=
    support_weight F X R 4 (by decide) cap
  refine ⟨by omega, ?_⟩
  by_cases full : ∃ f ∈ X, s f = 4
  · obtain ⟨f,hf,sz⟩ := full
    right
    have h := parts_bound F bad X Y R d r xi yi ri {f} Y (singleton_subset_iff.mpr hf)
      (Subset.refl _)
    simp only [show Y \ Y = ∅ by simp, sum_empty, inter_empty, card_empty, sum_singleton,
      sum_const_zero, add_zero] at h
    have total := sum_sdiff (singleton_subset_iff.mpr hf) (f := s)
    rw [sum_singleton] at total
    have rem := all_seen F tf Y R rsize f sz
    change 20 ≤ (F.neighborFinset f ∩ Y).card + ∑ x ∈ X \ {f}, s x at h
    change (F.neighborFinset f ∩ Y).card + b ≤ Y.card at rem
    omega
  · left
    have lim (x) (hx : x ∈ X) : s x ≤ 3 := by
      have ne : s x ≠ 4 := fun e => full ⟨x,hx,e⟩
      have := cap x hx
      omega
    have w' : (∑ x ∈ X, s x) + 2*i + 1*j ≤ 3*a :=
      support_weight F X R 3 (by decide) lim
    omega

lemma touch_count (F : SimpleGraph (Fin 23)) [DecidableRel F.Adj] (tf : F.CliqueFree 3)
    (X Y R : Finset (Fin 23))
    (rsize : R.card = 4) (mx : ∀ z ∈ R, 5 ≤ (F.neighborFinset z ∩ X).card)
    (my : ∀ z ∈ R, 5 ≤ (F.neighborFinset z ∩ Y).card) :
    let s (x : Fin 23) := (F.neighborFinset x ∩ R).card
    let S := X.filter fun x => 0 < s x
    let T := Y.filter fun y => 0 < s y
    let U := X.filter fun x => 2 ≤ s x
    let J := X.filter fun x => s x = 2
    let P := Y.filter fun y => s y = 1
    (∑ x ∈ U, (F.neighborFinset x ∩ T).card) ≤
      J.card * (T.card-5) + P.card * (S.card-5) := by
  intro s S T U J P
  have ju : J ⊆ U := by
    intro x hx
    obtain ⟨a,b⟩ := mem_filter.mp hx
    exact mem_filter.mpr ⟨a,le_of_eq b.symm⟩
  have pt : P ⊆ T := by
    intro y hy
    obtain ⟨a,b⟩ := mem_filter.mp hy
    exact mem_filter.mpr ⟨a,by omega⟩
  have us : U ⊆ S := by
    intro x hx
    obtain ⟨a,b⟩ := mem_filter.mp hx
    exact mem_filter.mpr ⟨a,by omega⟩
  have low : (∑ x ∈ J, (F.neighborFinset x ∩ T).card) ≤
      ∑ _x ∈ J, (T.card-5) := by
    refine sum_le_sum fun x hx => Nat.le_sub_of_add_le ?_
    exact touches F tf R Y my x (mem_filter.mp (us (ju hx))).2
  have sup (x) (hx : x ∈ U \ J) : F.neighborFinset x ∩ T ⊆ P := by
    have hu := (mem_sdiff.mp hx).1
    have ex : s x ≠ 2 := fun eq => (mem_sdiff.mp hx).2 (mem_filter.mpr ⟨(mem_filter.mp hu).1,eq⟩)
    have h₀ : 2 ≤ s x := (mem_filter.mp hu).2
    intro y hy
    obtain ⟨xy,ty⟩ := mem_inter.mp hy
    obtain ⟨yy,pos⟩ := mem_filter.mp ty
    have cc : s x + s y ≤ R.card := meet_bound F tf R ((F.mem_neighborFinset x y).mp xy)
    exact mem_filter.mpr ⟨yy,by omega⟩
  have high : (∑ x ∈ U \ J, (F.neighborFinset x ∩ T).card) ≤
      ∑ _y ∈ P, (S.card-5) := by
    have same : (∑ x ∈ U \ J, (F.neighborFinset x ∩ T).card) =
        ∑ x ∈ U \ J, (F.neighborFinset x ∩ P).card := by
      refine sum_congr rfl fun x hx => congrArg card (Subset.antisymm ?_ ?_)
      · exact subset_inter inter_subset_left (sup x hx)
      · exact inter_subset_inter (Subset.refl _) pt
    rw [same, sum_flip F _ P]
    refine sum_le_sum fun y hy => le_trans (card_le_card
      (inter_subset_inter (Subset.refl _) (show U \ J ⊆ S from sdiff_subset.trans us))) ?_
    exact Nat.le_sub_of_add_le (touches F tf R X mx y (mem_filter.mp (pt hy)).2)
  rw [← sum_sdiff ju, add_comm]
  simpa only [sum_const, smul_eq_mul] using add_le_add low high

lemma light_rows (F : SimpleGraph (Fin 23)) [DecidableRel F.Adj]
    (X R : Finset (Fin 23)) :
    let s (x : Fin 23) := (F.neighborFinset x ∩ R).card
    let S := X.filter fun x => 0 < s x
    let U := X.filter fun x => 2 ≤ s x
    let I := X.filter fun x => s x = 1
    (X \ U).card = X.card-S.card+I.card ∧
    (∑ x ∈ X \ U, s x) = I.card := by
  intro s S U I
  have eq : X \ U = (X \ S) ∪ I := by
    ext x
    simp only [U,S,I,mem_sdiff,mem_filter,mem_union]
    by_cases h : x ∈ X
    · simp only [h, true_and]
      omega
    · simp [h]
  have d : Disjoint (X \ S) I := by
    refine disjoint_left.mpr fun x hx hi => (mem_sdiff.mp hx).2 ?_
    have h := (mem_filter.mp hi).2
    exact mem_filter.mpr ⟨(mem_filter.mp hi).1,by omega⟩
  have zz : (∑ x ∈ X \ S, s x) = 0 := by
    refine sum_eq_zero fun x hx => Nat.eq_zero_of_not_pos fun p => ?_
    exact (mem_sdiff.mp hx).2 (mem_filter.mpr ⟨(mem_sdiff.mp hx).1,p⟩)
  have oo : (∑ x ∈ I, s x) = ∑ _x ∈ I, (1 : ℕ) :=
    sum_congr rfl fun x hx => (mem_filter.mp hx).2
  rw [eq,card_union_of_disjoint d,card_sdiff_of_subset (show S ⊆ X from filter_subset _ _),
    sum_union d,zz,oo,sum_const,smul_eq_mul,zero_add,mul_one]
  exact ⟨rfl,rfl⟩

lemma layer_test (F : SimpleGraph (Fin 23)) [DecidableRel F.Adj] (tf : F.CliqueFree 3)
    (bad : ∀ S : Finset (Fin 23), (∑ x ∈ S, (F.neighborFinset x ∩ Sᶜ).card) + 20 ≤ F.edgeFinset.card)
    (X Y R : Finset (Fin 23)) (d : Disjoint X Y) (r : R = (X ∪ Y)ᶜ)
    (xi : ∀ x ∈ X, ∀ y ∈ X, ¬ F.Adj x y)
    (yi : ∀ x ∈ Y, ∀ y ∈ Y, ¬ F.Adj x y)
    (ri : ∀ x ∈ R, ∀ y ∈ R, ¬ F.Adj x y)
    (rsize : R.card = 4) (mx : ∀ z ∈ R, 5 ≤ (F.neighborFinset z ∩ X).card)
    (my : ∀ z ∈ R, 5 ≤ (F.neighborFinset z ∩ Y).card) :
    let s (x : Fin 23) := (F.neighborFinset x ∩ R).card
    let a := (X.filter fun x => 0 < s x).card
    let b := (Y.filter fun y => 0 < s y).card
    let i := (X.filter fun x => s x = 1).card
    let j := (X.filter fun x => s x = 2).card
    let u := (Y.filter fun x => s x = 1).card
    20 ≤ j*(b-5) + u*(a-5) + (X.card-a+i)*(Y.card-b) + i := by
  intro s a b i j u
  let T := Y.filter fun y => 0 < s y
  let U := X.filter fun x => 2 ≤ s x
  have eq : (∑ z ∈ Y \ T, (F.neighborFinset z ∩ R).card) = 0 := by
    refine sum_eq_zero fun z hz => Nat.eq_zero_of_not_pos fun p => ?_
    exact (mem_sdiff.mp hz).2 (mem_filter.mpr ⟨(mem_sdiff.mp hz).1,p⟩)
  have win := parts_bound F bad X Y R d r xi yi ri U T (filter_subset _ _) (filter_subset _ _)
  have pair : (∑ x ∈ U, (F.neighborFinset x ∩ T).card) ≤ j*(b-5)+u*(a-5) :=
    touch_count F tf X Y R rsize mx my
  have small : (X \ U).card = X.card-a+i ∧
      (∑ x ∈ X \ U, (F.neighborFinset x ∩ R).card) = i := light_rows F X R
  have other : (∑ x ∈ X \ U, (F.neighborFinset x ∩ (Y \ T)).card) ≤
      ∑ _x ∈ X \ U, (Y \ T).card := sum_le_sum fun _ _ => card_le_card inter_subset_right
  rw [sum_const, smul_eq_mul, small.1, card_sdiff_of_subset (show T ⊆ Y from filter_subset _ _)] at other
  rw [small.2,eq,add_zero] at win
  exact win.trans (Nat.add_le_add_right (add_le_add pair other) _)

set_option maxHeartbeats 900000 in
lemma tight_grid :
    ([10,11].all fun A : ℕ =>
      let B := 19-A
      (List.range (A-6)).all fun a' =>
        let a := 6+a'
        (List.range (B-6)).all fun b' =>
          let b := 6+b'
          (List.range 7).all fun i =>
            (List.range 5).all fun u =>
              let j := max (3*a-(20+2*i)) ((4*a+B-(24+b+3*i))/2)
              let v := max (3*b-(20+2*u)) ((4*b+A-(24+a+3*u))/2)
              decide (3*i+20 ≤ 4*a → 3*u+20 ≤ 4*b →
                (2*i+20 ≤ 3*a ∨ 3*i+24+b ≤ 4*a+B) →
                (2*u+20 ≤ 3*b ∨ 3*u+24+a ≤ 4*b+A) →
                j*(b-5) + u*(a-5) + (A-a+i)*(B-b) + i < 20 ∨
                v*(a-5) + i*(b-5) + (B-b+u)*(A-a) + u < 20)) = true := by
  decide +kernel

lemma end_grid (A B a b i j u v : ℕ)
    (ord : B ≤ A) (tot : A+B = 19) (top : A ≤ 11)
    (ha : 6 ≤ a) (hb : 6 ≤ b) (na : a < A) (nb : b < B)
    (x : 3*i+2*j+20 ≤ 4*a ∧ (2*i+j+20 ≤ 3*a ∨ 3*i+2*j+24+b ≤ 4*a+B))
    (y : 3*u+2*v+20 ≤ 4*b ∧ (2*u+v+20 ≤ 3*b ∨ 3*u+2*v+24+a ≤ 4*b+A))
    (l : 20 ≤ j*(b-5) + u*(a-5) + (A-a+i)*(B-b) + i)
    (r : 20 ≤ v*(a-5) + i*(b-5) + (B-b+u)*(A-a) + u) : False := by
  have book := tight_grid
  simp only [List.all_eq_true, List.mem_range, decide_eq_true_eq] at book
  have ab : A ∈ ([10,11] : List ℕ) := by simp; omega
  have run := book A ab (a-6) (by omega) (b-6) (by omega) i (by omega) u (by omega)
  rw [show 19-A=B by omega, show 6+(a-6)=a by omega, show 6+(b-6)=b by omega] at run
  have jb : j ≤ max (3*a-(20+2*i)) ((4*a+B-(24+b+3*i))/2) := by omega
  have vb : v ≤ max (3*b-(20+2*u)) ((4*b+A-(24+a+3*u))/2) := by omega
  have left := Nat.mul_le_mul_right (b-5) jb
  have right := Nat.mul_le_mul_right (a-5) vb
  rcases run (by omega) (by omega) (by omega) (by omega) with f | f <;> omega

lemma proper_side (F : SimpleGraph (Fin 23)) [DecidableRel F.Adj]
    (x y : Fin 23) (e : F.Adj x y)
    (R : Finset (Fin 23)) (r : R = (F.neighborFinset x ∪ F.neighborFinset y)ᶜ) :
    ((F.neighborFinset x).filter fun z => 0 < (F.neighborFinset z ∩ R).card).card <
      (F.neighborFinset x).card := by
  refine card_lt_card ⟨filter_subset _ _,fun h => ?_⟩
  have pos := (mem_filter.mp (h ((F.mem_neighborFinset x y).mpr e))).2
  obtain ⟨z,hz⟩ := card_pos.mp pos
  obtain ⟨yz,zr⟩ := mem_inter.mp hz
  rw [r] at zr
  exact mem_compl.mp zr (mem_union_right _ yz)

lemma nineteen (F : SimpleGraph (Fin 23)) [DecidableRel F.Adj] (tf : F.CliqueFree 3)
    (hi : F.edgeFinset.card ≤ 99)
    (bad : ∀ S : Finset (Fin 23), (∑ x ∈ S, (F.neighborFinset x ∩ Sᶜ).card) + 20 ≤ F.edgeFinset.card)
    (top : ∀ z, F.degree z ≤ 11)
    (x y : Fin 23) (e : F.Adj x y)
    (sz : F.degree x + F.degree y = 19)
    (ord : F.degree y ≤ F.degree x) : False := by
  let X := F.neighborFinset x
  let Y := F.neighborFinset y
  let R := (X ∪ Y)ᶜ
  let s (z : Fin 23) := (F.neighborFinset z ∩ R).card
  let S := X.filter fun z => 0 < s z
  let T := Y.filter fun z => 0 < s z
  have d : Disjoint X Y := disj_edge F tf e
  have r : R = (X ∪ Y)ᶜ := rfl
  have r' : R = (Y ∪ X)ᶜ := by rw [union_comm]
  have dx : X.card = F.degree x := F.card_neighborFinset_eq_degree x
  have dy : Y.card = F.degree y := F.card_neighborFinset_eq_degree y
  have tot : X.card + Y.card = 19 := by omega
  have size : R.card = 4 := by
    rw [r,Finset.card_compl,Fintype.card_fin,card_union_of_disjoint d,tot]
  have xi := independent_neighbors F tf x
  have yi := independent_neighbors F tf y
  have mx (z) (hz : z ∈ R) : 5 ≤ (F.neighborFinset z ∩ X).card :=
    paired_edge F bad top X Y d xi yi tot z hz
  have my (z) (hz : z ∈ R) : 5 ≤ (F.neighborFinset z ∩ Y).card :=
    paired_edge F bad top Y X d.symm yi xi (by omega) z (by rwa [← r'])
  have high (z) (hz : z ∈ R) : 10 ≤ F.degree z := by
    have le := add_le_add (mx z hz) (my z hz)
    rw [← card_union_of_disjoint (d.mono inter_subset_right inter_subset_right)] at le
    rw [← card_neighborFinset_eq_degree]
    exact le.trans (card_le_card (union_subset inter_subset_left inter_subset_left))
  have ri : ∀ u ∈ R, ∀ v ∈ R, ¬ F.Adj u v := by
    intro u hu v hv edge
    have cap := degree_pair F (fun z => Nat.le_trans (top z) (by decide)) bad tf u v edge
    have := high u hu
    have := high v hv
    omega
  obtain ⟨f,hf,g,hg,fg,fp,gp⟩ := touched_edge F hi bad X Y R d r xi yi ri
  have seen₁ : 6 ≤ S.card := by
    have grow : (F.neighborFinset g ∩ S).card + 5 ≤ S.card := touches F tf R X mx g gp
    have hpos := card_pos.mpr (show (F.neighborFinset g ∩ S).Nonempty from
      ⟨f,mem_inter.mpr ⟨(F.mem_neighborFinset g f).mpr fg.symm,mem_filter.mpr ⟨hf,fp⟩⟩⟩)
    omega
  have seen₂ : 6 ≤ T.card := by
    have grow : (F.neighborFinset f ∩ T).card + 5 ≤ T.card := touches F tf R Y my f fp
    have hpos := card_pos.mpr (show (F.neighborFinset f ∩ T).Nonempty from
      ⟨g,mem_inter.mpr ⟨(F.mem_neighborFinset f g).mpr fg,mem_filter.mpr ⟨hg,gp⟩⟩⟩)
    omega
  exact end_grid X.card Y.card S.card T.card _ _ _ _ (by omega) tot (by rw [dx]; exact top x)
    seen₁ seen₂ (proper_side F x y e R r) (proper_side F y x e.symm R r')
    (support_options F tf bad X Y R d r xi yi ri size mx)
    (support_options F tf bad Y X R d.symm r' yi xi ri size my)
    (layer_test F tf bad X Y R d r xi yi ri size mx my)
    (layer_test F tf bad Y X R d.symm r' yi xi ri size my mx)

lemma edge_eighteen (F : SimpleGraph (Fin 23)) [DecidableRel F.Adj] (tf : F.CliqueFree 3)
    (top : ∀ x, F.degree x ≤ 11) (hi : F.edgeFinset.card ≤ 99)
    (bad : ∀ S : Finset (Fin 23), (∑ x ∈ S, (F.neighborFinset x ∩ Sᶜ).card) + 20 ≤ F.edgeFinset.card)
    (x y : Fin 23) (e : F.Adj x y) : F.degree x + F.degree y ≤ 18 := by
  have cap := degree_pair F (fun v => (top v).trans (by decide)) bad tf x y e
  by_contra! h
  rcases le_total (F.degree y) (F.degree x) with ord | ord
  · exact nineteen F tf hi bad top x y e (by omega) ord
  · exact nineteen F tf hi bad top y x e.symm (by omega) ord

lemma cover_weight (G : SimpleGraph (Fin 23)) [DecidableRel G.Adj]
    (sat : ∀ x y, x ≠ y → ¬ G.Adj x y → ∃ z, G.Adj x z ∧ G.Adj y z)
    (deg : ∀ x, G.degree x ≤ 11) (x) :
    22 ≤ (∑ a ∈ G.neighborFinset x, G.degree a) := by
  let A := G.neighborFinset x
  let R := (Aᶜ).erase x
  have xa : x ∈ Aᶜ := mem_compl.mpr (G.notMem_neighborFinset_self x)
  have size : R.card + A.card = 22 := by
    dsimp only [R]
    rw [card_erase_of_mem xa, Finset.card_compl, Fintype.card_fin]
    have h : A.card ≤ 11 := (G.card_neighborFinset_eq_degree x).trans_le (deg x)
    omega
  have cover : (∑ _y ∈ R, 1) ≤ ∑ y ∈ R, (G.neighborFinset y ∩ A).card := by
    refine sum_le_sum fun y hy => ?_
    have hn : ¬ G.Adj x y := fun e => mem_compl.mp (mem_erase.mp hy).2
      ((G.mem_neighborFinset x y).mpr e)
    obtain ⟨z, hxz, hyz⟩ := sat x y (mem_erase.mp hy).1.symm hn
    exact card_pos.mpr ⟨z,mem_inter.mpr ⟨(G.mem_neighborFinset y z).mpr hyz,
      (G.mem_neighborFinset x z).mpr hxz⟩⟩
  rw [sum_const, smul_eq_mul, mul_one, sum_flip] at cover
  have cap : (∑ a ∈ A, ((G.neighborFinset a ∩ R).card + 1)) ≤
      ∑ a ∈ A, G.degree a := by
    refine sum_le_sum fun a ha => ?_
    have h : x ∈ G.neighborFinset a :=
      (G.mem_neighborFinset a x).mpr ((G.mem_neighborFinset x a).mp ha).symm
    rw [← card_neighborFinset_eq_degree, ← card_erase_add_one h]
    exact Nat.add_le_add_right (card_le_card fun z hz => mem_erase.mpr
      ⟨(mem_erase.mp (mem_inter.mp hz).2).1,(mem_inter.mp hz).1⟩) 1
  rw [sum_add_distrib, sum_const, smul_eq_mul, mul_one] at cap
  change 22 ≤ (∑ a ∈ A, G.degree a)
  omega

lemma degree_three (F : SimpleGraph (Fin 23)) [DecidableRel F.Adj] (tf : F.CliqueFree 3)
    (sat : ∀ x y, x ≠ y → ¬ F.Adj x y → ∃ z, F.Adj x z ∧ F.Adj y z)
    (top : ∀ x, F.degree x ≤ 11)
    (bad : ∀ S : Finset (Fin 23), (∑ x ∈ S, (F.neighborFinset x ∩ Sᶜ).card) + 20 ≤ F.edgeFinset.card)
    (x : Fin 23) : 3 ≤ F.degree x := by
  by_contra! h
  have high : (∑ a ∈ F.neighborFinset x, F.degree a) ≤ ∑ _a ∈ F.neighborFinset x, 11 :=
    sum_le_sum fun a _ => top a
  rw [sum_const, smul_eq_mul] at high
  have low := cover_weight F sat top x
  have size := F.card_neighborFinset_eq_degree x
  obtain ⟨a,b,_,ab⟩ := card_eq_two.mp (show (F.neighborFinset x).card = 2 by omega)
  let X := F.neighborFinset a
  let Y := F.neighborFinset b \ X
  have dis : Disjoint X Y := disjoint_left.mpr fun _ hx hy => (mem_sdiff.mp hy).2 hx
  have cap := two_sides F (fun z => Nat.le_trans (top z) (by decide)) bad X Y dis
    (independent_neighbors F tf a)
    (fun u hu v hv => independent_neighbors F tf b u (mem_sdiff.mp hu).1 v (mem_sdiff.mp hv).1)
  have sub : (F.neighborFinset x)ᶜ ⊆ X ∪ Y := by
    intro z hz
    by_cases hx : z ∈ X
    · exact mem_union_left _ hx
    refine mem_union_right _ (mem_sdiff.mpr ⟨?_,hx⟩)
    by_cases eq : x = z
    · subst z
      exact (F.mem_neighborFinset b x).mpr
        (((F.mem_neighborFinset x b).mp (by rw [ab]; simp)).symm)
    obtain ⟨u,hu,zu⟩ := sat x z eq (by simpa using mem_compl.mp hz)
    have hmem := (F.mem_neighborFinset x u).mpr hu
    rw [ab, mem_insert, mem_singleton] at hmem
    rcases hmem with rfl | rfl
    · exact (hx ((F.mem_neighborFinset _ z).mpr zu.symm)).elim
    · exact (F.mem_neighborFinset _ z).mpr zu.symm
  have many := card_le_card sub
  rw [card_union_of_disjoint dis, Finset.card_compl, Fintype.card_fin] at many
  omega

lemma maximal_contact (F : SimpleGraph (Fin 23)) [DecidableRel F.Adj]
    (k : ℕ) (cap : ∀ I : Finset (Fin 23), (∀ x ∈ I, ∀ y ∈ I, ¬ F.Adj x y) → I.card ≤ k)
    (A : Finset (Fin 23)) (ai : ∀ i ∈ A, ∀ j ∈ A, ¬ F.Adj i j)
    (sz : A.card = k) : ∀ z ∈ Aᶜ, 1 ≤ (F.neighborFinset z ∩ A).card := by
  intro z hz
  by_contra! h
  have no (x) (hx : x ∈ A) : ¬ F.Adj z x := by
    intro e
    have := card_pos.mpr (show (F.neighborFinset z ∩ A).Nonempty from
      ⟨x,mem_inter.mpr ⟨(F.mem_neighborFinset z x).mpr e,hx⟩⟩)
    omega
  have ex := cap (insert z A) (by
    intro x hx y hy
    rcases mem_insert.mp hx with rfl | ha <;> rcases mem_insert.mp hy with rfl | hb
    · exact F.loopless.irrefl _
    · exact no _ hb
    · exact fun e => no _ ha e.symm
    · exact ai _ ha _ hb)
  rw [card_insert_of_notMem (mem_compl.mp hz), sz] at ex
  omega

lemma choose_side (F : SimpleGraph (Fin 23)) [DecidableRel F.Adj] (tf : F.CliqueFree 3)
    (k : ℕ) (cap : ∀ I : Finset (Fin 23), (∀ x ∈ I, ∀ y ∈ I, ¬ F.Adj x y) → I.card ≤ k)
    (att : ∃ I : Finset (Fin 23), (∀ x ∈ I, ∀ y ∈ I, ¬ F.Adj x y) ∧ k ≤ I.card) :
    ∃ A : Finset (Fin 23), (∀ x ∈ A, ∀ y ∈ A, ¬ F.Adj x y) ∧ A.card = k ∧
      ((∀ z, F.degree z < k) ∨ ∃ v, A = F.neighborFinset v) ∧
      (∀ z ∈ Aᶜ, 1 ≤ (F.neighborFinset z ∩ A).card) := by
  have pick : ∃ A : Finset (Fin 23), (∀ x ∈ A, ∀ y ∈ A, ¬ F.Adj x y) ∧ A.card = k ∧
      ((∀ z, F.degree z < k) ∨ ∃ v, A = F.neighborFinset v) := by
    by_cases small : ∀ z, F.degree z < k
    · obtain ⟨A,hA,hk⟩ := att
      exact ⟨A,hA,le_antisymm (cap _ hA) hk,Or.inl small⟩
    push Not at small
    obtain ⟨v,hv⟩ := small
    have vi := independent_neighbors F tf v
    exact ⟨_,vi,le_antisymm (cap _ vi) (by rwa [card_neighborFinset_eq_degree]),
      Or.inr ⟨v,rfl⟩⟩
  obtain ⟨A,ai,sz,center⟩ := pick
  exact ⟨A,ai,sz,center,maximal_contact F k cap A ai sz⟩

lemma degree_bound_of_size (F : SimpleGraph (Fin 23)) [DecidableRel F.Adj] (tf : F.CliqueFree 3)
    (k : ℕ) (cap : ∀ I : Finset (Fin 23), (∀ x ∈ I, ∀ y ∈ I, ¬ F.Adj x y) → I.card ≤ k)
    (x : Fin 23) : F.degree x ≤ k := by
  rw [← card_neighborFinset_eq_degree]
  exact cap _ (independent_neighbors F tf x)

lemma arbitrary_cost (F : SimpleGraph (Fin 23)) [DecidableRel F.Adj]
    (A : Finset (Fin 23)) (ai : ∀ x ∈ A, ∀ y ∈ A, ¬ F.Adj x y)
    (bad : ∀ S : Finset (Fin 23),
      (∑ x ∈ S, (F.neighborFinset x ∩ Sᶜ).card) + 20 ≤ F.edgeFinset.card)
    (q : ℕ) (balance : (∑ p ∈ A, F.degree p) + q = F.edgeFinset.card)
    (X : Finset (Fin 23)) (sub : X ⊆ Aᶜ) :
    20 + (∑ x ∈ X, (F.neighborFinset x ∩ Aᶜ).card) ≤
      q + (∑ x ∈ X, (F.neighborFinset x ∩ X).card) + ∑ p ∈ A, min (F.neighborFinset p ∩ X).card
        (F.degree p - (F.neighborFinset p ∩ X).card) := by
  let l (p : Fin 23) := (F.neighborFinset p ∩ X).card
  let U := A.filter fun p => F.degree p < 2*l p
  have ua : U ⊆ A := filter_subset _ _
  have dis := disjoint_left.mpr (show ∀ x ∈ A, x ∈ X → False from
    fun _ hx hx' => mem_compl.mp (sub hx') hx)
  have pay := move_bound F A ai bad U X ua dis
  have short : (∑ p ∈ A, min (l p) (F.degree p-l p)) + 2*(∑ p ∈ U, l p) =
      (∑ p ∈ A, l p) + ∑ p ∈ U, F.degree p := by
    simp only [U,sum_filter,mul_sum,← sum_add_distrib]
    refine sum_congr rfl fun p _ => ?_
    have le : l p ≤ F.degree p :=
      (card_le_card inter_subset_left).trans_eq (F.card_neighborFinset_eq_degree p)
    split <;> omega
  have ds : (∑ x ∈ X, F.degree x) = (∑ p ∈ A, l p) +
      (∑ x ∈ X, (F.neighborFinset x ∩ Aᶜ).card) := by
    dsimp only [l]
    rw [sum_flip F A X,← sum_add_distrib]
    refine sum_congr rfl fun x _ => ?_
    rw [← sdiff_eq_inter_compl,card_inter_add_card_sdiff,card_neighborFinset_eq_degree]
  rw [sum_add_distrib,sum_add_distrib,← mul_sum,← mul_sum,
    sum_flip F X U,sum_flip F X A] at pay
  dsimp only [l] at short ds
  omega

lemma choose_cost (F : SimpleGraph (Fin 23)) [DecidableRel F.Adj]
    (A : Finset (Fin 23)) (ai : ∀ x ∈ A, ∀ y ∈ A, ¬ F.Adj x y)
    (bad : ∀ S : Finset (Fin 23),
      (∑ x ∈ S, (F.neighborFinset x ∩ Sᶜ).card) + 20 ≤ F.edgeFinset.card)
    (q : ℕ) (balance : (∑ p ∈ A, F.degree p) + q = F.edgeFinset.card)
    (X : Finset (Fin 23)) (sub : X ⊆ Aᶜ)
    (xi : ∀ x ∈ X, ∀ y ∈ X, ¬ F.Adj x y) :
    20 + (∑ x ∈ X, (F.neighborFinset x ∩ Aᶜ).card) ≤
      q + ∑ p ∈ A, min (F.neighborFinset p ∩ X).card
        (F.degree p - (F.neighborFinset p ∩ X).card) := by
  have h := arbitrary_cost F A ai bad q balance X sub
  rwa [inside_zero F X xi,add_zero] at h

/- Average the cuts of the neighborhoods inside C, choosing the side
   of each vertex of A separately for each cut. -/
lemma sum_neighbor_weight (F : SimpleGraph (Fin 23)) [DecidableRel F.Adj]
    (C : Finset (Fin 23)) (w : Fin 23 → ℕ) :
    (∑ x ∈ C, ∑ y ∈ F.neighborFinset x ∩ C, w y) =
      ∑ y ∈ C, (F.neighborFinset y ∩ C).card * w y := by
  simp_rw [inter_comm (F.neighborFinset _), ← filter_mem_eq_inter, sum_filter,
    card_filter, mem_neighborFinset, sum_mul]
  rw [sum_comm]
  refine sum_congr rfl fun y _ => sum_congr rfl fun x _ => ?_
  simp [adj_comm, ite_mul]

lemma neighborhood_total (F : SimpleGraph (Fin 23)) [DecidableRel F.Adj]
    (tf : F.CliqueFree 3)
    (A : Finset (Fin 23)) (ai : ∀ x ∈ A, ∀ y ∈ A, ¬ F.Adj x y)
    (bad : ∀ S : Finset (Fin 23),
      (∑ x ∈ S, (F.neighborFinset x ∩ Sᶜ).card) + 20 ≤ F.edgeFinset.card)
    (q : ℕ) (balance : (∑ p ∈ A, F.degree p) + q = F.edgeFinset.card) :
    (Aᶜ).card * 20 + (∑ v ∈ Aᶜ, (F.neighborFinset v ∩ Aᶜ).card * (F.neighborFinset v ∩ Aᶜ).card) ≤
      (Aᶜ).card * q + ∑ p ∈ A, ∑ v ∈ Aᶜ, min (F.neighborFinset v ∩ F.neighborFinset p).card
        (F.degree p - (F.neighborFinset v ∩ F.neighborFinset p).card) := by
  have h (v : Fin 23) (_hv : v ∈ Aᶜ) : 20 +
      (∑ x ∈ F.neighborFinset v ∩ Aᶜ, (F.neighborFinset x ∩ Aᶜ).card) ≤
      q + ∑ p ∈ A, min (F.neighborFinset v ∩ F.neighborFinset p).card
        (F.degree p - (F.neighborFinset v ∩ F.neighborFinset p).card) := by
    have r := choose_cost F A ai bad q balance (F.neighborFinset v ∩ Aᶜ)
      inter_subset_right (fun x hx y hy => independent_neighbors F tf v x
        (mem_inter.mp hx).1 y (mem_inter.mp hy).1)
    refine r.trans_eq (congrArg (q + ·) (sum_congr rfl fun p hp => ?_))
    rw [inter_comm (F.neighborFinset p),inter_assoc,
      inter_eq_right.mpr (all_outside F A ai p hp)]
  have z := sum_le_sum h
  rw [sum_add_distrib, sum_add_distrib, sum_const, sum_const, smul_eq_mul, smul_eq_mul,
    sum_neighbor_weight, sum_comm] at z
  exact z

lemma contribution_bound (F : SimpleGraph (Fin 23)) [DecidableRel F.Adj]
    (C I : Finset (Fin 23)) (sub : I ⊆ C)
    (ii : ∀ x ∈ I, ∀ y ∈ I, ¬ F.Adj x y) :
    (∑ v ∈ C, min (F.neighborFinset v ∩ I).card (I.card - (F.neighborFinset v ∩ I).card)) ≤
      (C.card - I.card) * (I.card / 2) := by
  let f (v : Fin 23) := min (F.neighborFinset v ∩ I).card
    (I.card - (F.neighborFinset v ∩ I).card)
  have zero : ∑ v ∈ I, f v = 0 := by
    refine Nat.eq_zero_of_le_zero ((sum_le_sum
      (show ∀ v ∈ I, f v ≤ (F.neighborFinset v ∩ I).card from
        fun v _ => min_le_left _ _)).trans_eq (inside_zero F I ii))
  have rest : (∑ v ∈ C \ I, f v) ≤ ∑ _v ∈ C \ I, I.card / 2 := by
    refine sum_le_sum fun v _ => ?_
    dsimp only [f]
    omega
  rw [sum_const, smul_eq_mul, card_sdiff_of_subset sub] at rest
  change (∑ v ∈ C, f v) ≤ _
  rw [← sum_sdiff sub, zero, add_zero]
  exact rest

lemma neighborhood_bound (F : SimpleGraph (Fin 23)) [DecidableRel F.Adj]
    (tf : F.CliqueFree 3)
    (A : Finset (Fin 23)) (ai : ∀ x ∈ A, ∀ y ∈ A, ¬ F.Adj x y)
    (bad : ∀ S : Finset (Fin 23),
      (∑ x ∈ S, (F.neighborFinset x ∩ Sᶜ).card) + 20 ≤ F.edgeFinset.card)
    (q : ℕ) (balance : (∑ p ∈ A, F.degree p) + q = F.edgeFinset.card) :
    (Aᶜ).card * 20 + (∑ v ∈ Aᶜ, (F.neighborFinset v ∩ Aᶜ).card * (F.neighborFinset v ∩ Aᶜ).card) ≤
      (Aᶜ).card * q + ∑ p ∈ A, ((Aᶜ).card - F.degree p) * (F.degree p / 2) := by
  refine (neighborhood_total F tf A ai bad q balance).trans
    (Nat.add_le_add_left (sum_le_sum fun p hp => ?_) _)
  have h := contribution_bound F Aᶜ (F.neighborFinset p)
    (all_outside F A ai p hp) (independent_neighbors F tf p)
  rwa [card_neighborFinset_eq_degree] at h

lemma twice_prod_le_squares (z d : ℕ) : 2 * z * d ≤ d * d + z * z := by
  rcases le_total z d with h | h
  · obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le h
    nlinarith
  · obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le h
    nlinarith

lemma alpha_twelve (F : SimpleGraph (Fin 23)) [DecidableRel F.Adj]
    (tf : F.CliqueFree 3)
    (bad : ∀ S : Finset (Fin 23),
      (∑ x ∈ S, (F.neighborFinset x ∩ Sᶜ).card) + 20 ≤ F.edgeFinset.card)
    (I : Finset (Fin 23)) (ii : ∀ x ∈ I, ∀ y ∈ I, ¬ F.Adj x y) : I.card ≤ 12 := by
  by_contra! h
  obtain ⟨A,sub,sz⟩ := exists_subset_card_eq (show 13 ≤ I.card from h)
  have ai (x) (hx : x ∈ A) (y) (hy : y ∈ A) := ii x (sub hx) y (sub hy)
  have rows : (Aᶜ).card = 10 := by rw [Finset.card_compl, Fintype.card_fin,sz]
  let q := F.edgeFinset.card - ∑ p ∈ A, F.degree p
  have cap := independent_cap F bad A ai
  have balance : (∑ p ∈ A, F.degree p) + q = F.edgeFinset.card :=
    Nat.add_sub_of_le (by omega)
  have mass := inside_count F A ai
  have lower : (∑ v ∈ Aᶜ, 8 * (F.neighborFinset v ∩ Aᶜ).card) ≤
      ∑ v ∈ Aᶜ, ((F.neighborFinset v ∩ Aᶜ).card * (F.neighborFinset v ∩ Aᶜ).card + 16) := by
    refine sum_le_sum fun v _ => ?_
    generalize (F.neighborFinset v ∩ Aᶜ).card = d
    exact twice_prod_le_squares 4 d
  rw [← mul_sum, sum_add_distrib, sum_const, smul_eq_mul,rows] at lower
  have bound (d : ℕ) : (10 - d) * (d / 2) ≤ 12 := by
    by_cases small : d ≤ 10
    · have h₁ := Nat.mul_le_mul_left (10 - d) (show 2 * (d / 2) ≤ d by omega)
      have h₂ : (10 - d) * d ≤ 25 := by
        rw [Nat.sub_mul]
        have : 10 * d ≤ 25 + d * d := by
          have s := twice_prod_le_squares 5 d
          omega
        omega
      rw [mul_left_comm] at h₁
      omega
    · rw [Nat.sub_eq_zero_of_le (by omega : 10 ≤ d),zero_mul]
      decide
  have high := neighborhood_bound F tf A ai bad q balance
  rw [rows] at high
  have total : (∑ p ∈ A, (10 - F.degree p) * (F.degree p / 2)) ≤ ∑ _p ∈ A, 12 :=
    sum_le_sum fun p _ => bound _
  rw [sum_const, smul_eq_mul,sz] at total
  omega

lemma split_inside (F : SimpleGraph (Fin 23)) [DecidableRel F.Adj]
    (C S T : Finset (Fin 23)) (sub : T ⊆ C) :
    (∑ x ∈ S, (F.neighborFinset x ∩ T).card) +
      (∑ x ∈ S, (F.neighborFinset x ∩ (C \ T)).card) =
      ∑ x ∈ S, (F.neighborFinset x ∩ C).card := by
  have ds : Disjoint T (C \ T) := disjoint_left.mpr fun _ a b => (mem_sdiff.mp b).2 a
  rw [← cross_join F S T _ ds, union_sdiff_of_subset sub]

lemma inner_limit (F : SimpleGraph (Fin 23)) [DecidableRel F.Adj]
    (C : Finset (Fin 23)) (m t : ℕ)
    (bound : ∀ S : Finset (Fin 23), S ⊆ C →
      (∑ x ∈ S, (F.neighborFinset x ∩ (C \ S)).card) + t ≤ m)
    (S : Finset (Fin 23)) (sub : S ⊆ C) :
    (∑ x ∈ S, (F.neighborFinset x ∩ C).card) + t ≤
      m + ∑ x ∈ S, (F.neighborFinset x ∩ S).card := by
  have := bound S sub
  have := split_inside F C S S sub
  omega

lemma residual_cuts (F : SimpleGraph (Fin 23)) [DecidableRel F.Adj]
    (C : Finset (Fin 23)) (m t : ℕ)
    (mass : (∑ x ∈ C, (F.neighborFinset x ∩ C).card) = 2*m)
    (bound : ∀ S : Finset (Fin 23), S ⊆ C →
      (∑ x ∈ S, (F.neighborFinset x ∩ (C \ S)).card) + t ≤ m)
    (X Y R : Finset (Fin 23)) (sub : X ∪ Y ⊆ C) (dis : Disjoint X Y)
    (xi : ∀ x ∈ X, ∀ y ∈ X, ¬ F.Adj x y)
    (yi : ∀ x ∈ Y, ∀ y ∈ Y, ¬ F.Adj x y)
    (eq : R = C \ (X ∪ Y)) (S : Finset (Fin 23)) (sr : S ⊆ R) :
    2*t + 2 * (∑ x ∈ S, (F.neighborFinset x ∩ (R \ S)).card) ≤
      ∑ x ∈ R, (F.neighborFinset x ∩ C).card := by
  subst R
  have sc : S ⊆ C := sr.trans sdiff_subset
  have dx : Disjoint S X := disjoint_left.mpr fun _ a b =>
    (mem_sdiff.mp (sr a)).2 (mem_union_left _ b)
  have dy : Disjoint S Y := disjoint_left.mpr fun _ a b =>
    (mem_sdiff.mp (sr a)).2 (mem_union_right _ b)
  have b := inner_limit F C m t bound (S ∪ X)
    (union_subset sc (Subset.trans subset_union_left sub))
  have c := inner_limit F C m t bound (S ∪ Y)
    (union_subset sc (Subset.trans subset_union_right sub))
  rw [inside_join F S X dx,inside_zero F X xi,sum_union dx] at b
  rw [inside_join F S Y dy,inside_zero F Y yi,sum_union dy] at c
  have total := sum_sdiff sub (f := fun z => (F.neighborFinset z ∩ C).card)
  rw [sum_union dis,mass] at total
  have localSum := split_inside F C S (X ∪ Y) sub
  rw [cross_join F S X Y dis] at localSum
  have cut := split_inside F _ S S sr
  omega

lemma outside_mass (F : SimpleGraph (Fin 23)) [DecidableRel F.Adj]
    (C D : Finset (Fin 23)) (sub : D ⊆ C) :
    2 * (∑ x ∈ C \ D, (F.neighborFinset x ∩ C).card) +
      (∑ x ∈ D, (F.neighborFinset x ∩ D).card) =
      (∑ x ∈ C, (F.neighborFinset x ∩ C).card) +
      (∑ x ∈ C \ D, (F.neighborFinset x ∩ (C \ D)).card) := by
  have a := sum_sdiff sub (f := fun z => (F.neighborFinset z ∩ C).card)
  have b := split_inside F C D D sub
  have c := split_inside F C (C \ D) D sub
  rw [sum_flip F (C \ D) D] at c
  omega

lemma sum_integer_floor (C : Finset (Fin 23)) (d : Fin 23 → ℕ) (a : ℕ) :
    (2*a+1) * (∑ x ∈ C, d x) ≤ (∑ x ∈ C, d x*d x) + C.card * (a*(a+1)) := by
  have floor (x : Fin 23) (_ : x ∈ C) :
      (2*a+1) * d x ≤ d x*d x + a*(a+1) := by
    rcases le_or_gt (d x) a with h | h
    · obtain ⟨k,eq⟩ := Nat.exists_eq_add_of_le h
      rw [eq]
      nlinarith
    · obtain ⟨k,eq⟩ := Nat.exists_eq_add_of_le (show a+1 ≤ d x from h)
      rw [eq]
      nlinarith
  have z := sum_le_sum floor
  rw [← mul_sum, sum_add_distrib, sum_const, smul_eq_mul] at z
  exact z

/- Twelve independent vertices. Pick the column with the largest sum
   of costs in the eleven neighborhood cuts. Its support I has size
   four or six. No saturation or upper bound on the edge count is used. -/
lemma contribution_outside (F : SimpleGraph (Fin 23)) [DecidableRel F.Adj]
    (C I : Finset (Fin 23)) (sub : I ⊆ C)
    (ii : ∀ x ∈ I, ∀ y ∈ I, ¬ F.Adj x y) :
    (∑ v ∈ C, min (F.neighborFinset v ∩ I).card (I.card - (F.neighborFinset v ∩ I).card)) =
      ∑ v ∈ C \ I, min (F.neighborFinset v ∩ I).card (I.card - (F.neighborFinset v ∩ I).card) := by
  let f (v : Fin 23) := min (F.neighborFinset v ∩ I).card
    (I.card - (F.neighborFinset v ∩ I).card)
  have zero : ∑ v ∈ I, f v = 0 := by
    refine Nat.eq_zero_of_le_zero ((sum_le_sum
      (show ∀ v ∈ I, f v ≤ (F.neighborFinset v ∩ I).card from
        fun v _ => min_le_left _ _)).trans_eq (inside_zero F I ii))
  change (∑ v ∈ C, f v) = ∑ v ∈ C \ I, f v
  rw [← sum_sdiff sub,zero,add_zero]

lemma column_size (d : ℕ) (cap : d ≤ 11) (large : 13 ≤ (11 - d) * (d / 2)) :
    d = 4 ∨ d = 6 := by
  have split : d = 0 ∨ d = 1 ∨ d = 2 ∨ d = 3 ∨ d = 4 ∨ d = 5 ∨
      d = 6 ∨ d = 7 ∨ d = 8 ∨ d = 9 ∨ d = 10 ∨ d = 11 := by omega
  rcases split with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> omega

lemma best_column (F : SimpleGraph (Fin 23)) [DecidableRel F.Adj]
    (tf : F.CliqueFree 3)
    (A : Finset (Fin 23)) (ai : ∀ x ∈ A, ∀ y ∈ A, ¬ F.Adj x y) (sz : A.card = 12)
    (bad : ∀ S : Finset (Fin 23),
      (∑ x ∈ S, (F.neighborFinset x ∩ Sᶜ).card) + 20 ≤ F.edgeFinset.card)
    (g : ℕ) (balance : (∑ p ∈ A, F.degree p) + (20+g) = F.edgeFinset.card) :
    ∃ p ∈ A, ∃ (I : Finset (Fin 23)) (M : ℕ),
      I = F.neighborFinset p ∧ (I.card = 4 ∨ I.card = 6) ∧
      M = (∑ v ∈ Aᶜ \ I, min (F.neighborFinset v ∩ I).card
        (I.card - (F.neighborFinset v ∩ I).card)) ∧ 13 ≤ M ∧
      (∑ v ∈ Aᶜ, (F.neighborFinset v ∩ Aᶜ).card * (F.neighborFinset v ∩ Aᶜ).card) ≤
        12*M + 11*g := by
  let c (p : Fin 23) := ∑ v ∈ Aᶜ, min (F.neighborFinset v ∩ F.neighborFinset p).card
    (F.degree p - (F.neighborFinset v ∩ F.neighborFinset p).card)
  obtain ⟨p,hp,best⟩ := A.exists_max_image c (card_pos.mp (by omega))
  have rows : (Aᶜ).card = 11 := by rw [Finset.card_compl,Fintype.card_fin,sz]
  have sub := all_outside F A ai p hp
  have ind := independent_neighbors F tf p
  have total : (∑ z ∈ A, c z) ≤ ∑ _z ∈ A, c p := sum_le_sum best
  rw [sum_const,smul_eq_mul,sz] at total
  dsimp only [c] at total
  have need := neighborhood_total F tf A ai bad (20+g) balance
  rw [rows] at need
  have low := sum_integer_floor Aᶜ (fun v => (F.neighborFinset v ∩ Aᶜ).card) 3
  rw [rows] at low
  have inner := inside_count F A ai
  have high : 13 ≤ c p := by dsimp only [c]; omega
  have cap := contribution_bound F Aᶜ (F.neighborFinset p) sub ind
  rw [rows,card_neighborFinset_eq_degree] at cap
  have size := card_le_card sub
  rw [rows,card_neighborFinset_eq_degree] at size
  refine ⟨p,hp,_,c p,rfl,?_,?_,high,?_⟩
  · rw [card_neighborFinset_eq_degree]
    exact column_size _ size (high.trans cap)
  · have eq := contribution_outside F Aᶜ (F.neighborFinset p) sub ind
    rw [card_neighborFinset_eq_degree] at eq ⊢
    exact eq
  · dsimp only [c]
    omega

lemma column_split (F : SimpleGraph (Fin 23)) [DecidableRel F.Adj]
    (R I B : Finset (Fin 23)) (sub : I ⊆ R) (rest : B = R \ I)
    (ii : ∀ x ∈ I, ∀ y ∈ I, ¬ F.Adj x y) :
    (∑ x ∈ I, (F.neighborFinset x ∩ R).card) =
      (∑ v ∈ B, (F.neighborFinset v ∩ I).card) ∧
    (∀ x ∈ I, F.neighborFinset x ∩ R = F.neighborFinset x ∩ B) ∧
    (∀ v, (F.neighborFinset v ∩ I).card + (F.neighborFinset v ∩ B).card =
      (F.neighborFinset v ∩ R).card) := by
  subst B
  have eq (x) (hx : x ∈ I) : F.neighborFinset x ∩ R = F.neighborFinset x ∩ (R \ I) := by
    ext z
    constructor
    · intro hz
      obtain ⟨xz,zr⟩ := mem_inter.mp hz
      exact mem_inter.mpr ⟨xz,mem_sdiff.mpr ⟨zr,fun zi =>
        ii x hx z zi ((F.mem_neighborFinset x z).mp xz)⟩⟩
    · intro hz
      obtain ⟨xz,zr⟩ := mem_inter.mp hz
      exact mem_inter.mpr ⟨xz,(mem_sdiff.mp zr).1⟩
  refine ⟨?_,eq,?_⟩
  · rw [sum_flip F (R \ I) I]
    exact sum_congr rfl fun x hx => congrArg card (eq x hx)
  · intro v
    simpa only [sum_singleton] using split_inside F R {v} I sub

lemma column_minimum (B : Finset (Fin 23)) (s : Fin 23 → ℕ) (r M : ℕ)
    (le : ∀ v ∈ B, s v ≤ 2*r)
    (defM : M = ∑ v ∈ B, min (s v) (2*r - s v)) :
    M + (∑ v ∈ B, s v) + 2 * (∑ v ∈ B, (r - s v)) = B.card * (2*r) ∧
    M + (∑ v ∈ B, (r - s v)) ≤ B.card * r := by
  constructor
  · rw [defM,mul_sum,← sum_add_distrib,← sum_add_distrib,
      ← show (∑ _v ∈ B, 2*r) = B.card * (2*r) by rw [sum_const,smul_eq_mul]]
    refine sum_congr rfl fun v hv => ?_
    have := le v hv
    omega
  · rw [defM,← sum_add_distrib,
      ← show (∑ _v ∈ B, r) = B.card * r by rw [sum_const,smul_eq_mul]]
    refine sum_le_sum fun v hv => ?_
    omega

lemma degree_floor_split (R I B : Finset (Fin 23)) (sub : I ⊆ R) (rest : B = R \ I)
    (t : Fin 23 → ℕ) (a b : ℕ) :
    (2*a+1) * (∑ v ∈ I, t v) + (2*b+1) * (∑ v ∈ B, t v) ≤
      (∑ v ∈ R, t v*t v) + I.card * (a*(a+1)) + B.card * (b*(b+1)) := by
  subst B
  have l := sum_integer_floor I t a
  have r := sum_integer_floor (R \ I) t b
  have s := sum_sdiff sub (f := fun v => t v*t v)
  omega

lemma column_profile (R I B : Finset (Fin 23)) (sub : I ⊆ R) (rest : B = R \ I)
    (nr : R.card = 11) (r : ℕ) (opt : r = 2 ∨ r = 3) (ni : I.card = 2*r)
    (s t : Fin 23 → ℕ) (g M z D : ℕ)
    (le : ∀ v ∈ B, s v ≤ 2*r)
    (defM : M = ∑ v ∈ B, min (s v) (2*r - s v)) (high : 13 ≤ M)
    (defD : D = ∑ v ∈ B, (r - s v))
    (cross : z = ∑ v ∈ B, s v) (inner : z = ∑ v ∈ I, t v)
    (mass : (∑ v ∈ R, t v) = 2*(20+g))
    (cap : (∑ v ∈ R, t v*t v) ≤ 12*M + 11*g) :
    M ≤ 15 ∧ B.card + M + z ≤ 35 ∧
    ((r = 2 ∧ B.card = 7 ∧ z ≤ 15 ∧ g ≤ 3 ∧
      ((D = 1 ∧ z = 13 ∧ g ≤ 1) ∨ (D = 0 ∧ 14 ≤ z))) ∨
     (r = 3 ∧ B.card = 5 ∧ z ≤ 17 ∧ D = 0)) := by
  obtain ⟨eq,lim⟩ := column_minimum B s r M le defM
  rw [← defD,← cross] at eq
  rw [← defD] at lim
  have nb : B.card + I.card = 11 := by
    rw [rest,card_sdiff_add_card_eq_card sub,nr]
  have sum : (∑ v ∈ B, t v) + z = 2*(20+g) := by
    rw [rest,inner,sum_sdiff sub,mass]
  rcases opt with rfl|rfl
  · have ni' : I.card = 4 := ni
    have nb' : B.card = 7 := by omega
    have lower := degree_floor_split R I B sub rest t 3 4
    rw [ni',nb',← inner] at lower
    rw [nb'] at eq lim
    omega
  · have ni' : I.card = 6 := ni
    have nb' : B.card = 5 := by omega
    have lower := degree_floor_split R I B sub rest t 2 5
    rw [ni',nb',← inner] at lower
    rw [nb'] at eq lim
    have : D = 0 := by omega
    omega

/- A star in the outside block would force one degree above average
   and at least two very small degrees. Two linear bounds for the
   excess over the integer lower bound for squares suffice. -/
lemma no_large_star (R : Finset (Fin 23)) (t : Fin 23 → ℕ) (g M : ℕ)
    (nr : R.card = 11) (high : 13 ≤ M)
    (mass : (∑ v ∈ R, t v) = 2*(20+g))
    (cap : (∑ v ∈ R, t v*t v) ≤ 12*M + 11*g)
    (x : Fin 23) (xr : x ∈ R) (big : M ≤ t x + 7)
    (L : Finset (Fin 23)) (lr : L ⊆ R) (out : x ∉ L) (two : 2 ≤ L.card)
    (low : ∀ i ∈ L, t i + M ≤ 15) : False := by
  let e (v : Fin 23) := t v * t v + 12 - 7*t v
  have line (v : Fin 23) (a : ℕ) : (2*a+1)*t v ≤ t v*t v + a*(a+1) := by
    simpa only [sum_singleton,card_singleton,one_mul] using sum_integer_floor {v} t a
  have balance : (∑ v ∈ R, e v) + 7 * (∑ v ∈ R, t v) =
      (∑ v ∈ R, t v*t v) + R.card * 12 := by
    rw [mul_sum,← sum_add_distrib,← show (∑ _v ∈ R, 12) = R.card * 12 by rw [sum_const,smul_eq_mul],
      ← sum_add_distrib]
    refine sum_congr rfl fun v _ => ?_
    exact Nat.sub_add_cancel (line v 3)
  have pay : 2*(4*M-50) ≤ ∑ v ∈ L, e v := by
    refine (Nat.mul_le_mul_right _ two).trans ?_
    rw [← show (∑ _v ∈ L, (4*M-50)) = L.card * (4*M-50) by rw [sum_const,smul_eq_mul]]
    refine sum_le_sum fun v hv => ?_
    have := line v 1
    have := low v hv
    dsimp only [e]
    omega
  have all : e x + (∑ v ∈ L, e v) ≤ ∑ v ∈ R, e v := by
    rw [← sum_insert out]
    exact sum_le_sum_of_subset (insert_subset xr lr)
  have peak : 6*M ≤ e x + 72 := by
    have := line x 6
    dsimp only [e]
    omega
  rw [nr,mass] at balance
  omega

lemma star_center (F : SimpleGraph (Fin 23)) [DecidableRel F.Adj]
    (B K : Finset (Fin 23)) (nb : 1 ≤ B.card) (sub : K ⊆ B)
    (ki : ∀ i ∈ K, ∀ j ∈ K, ¬ F.Adj i j)
    (large : B.card ≤ K.card + 1) :
    ∃ x ∈ B, (∑ v ∈ B, (F.neighborFinset v ∩ B).card) =
      2 * (F.neighborFinset x ∩ B).card := by
  have pick : ∃ x ∈ B, B.erase x ⊆ K := by
    by_cases test : (B \ K).Nonempty
    · obtain ⟨x,hx⟩ := test
      have one : (B \ K).card ≤ 1 := by rw [card_sdiff_of_subset sub]; omega
      refine ⟨x,(mem_sdiff.mp hx).1,?_⟩
      intro v hv
      by_contra miss
      exact (mem_erase.mp hv).1 (card_le_one.mp one v
        (mem_sdiff.mpr ⟨(mem_erase.mp hv).2,miss⟩) x hx)
    · obtain ⟨x,hx⟩ := card_pos.mp nb
      exact ⟨x,hx,fun v hv => by
        by_contra miss
        exact test ⟨v,mem_sdiff.mpr ⟨(mem_erase.mp hv).2,miss⟩⟩⟩
  obtain ⟨x,hx,cov⟩ := pick
  have ds : Disjoint ({x} : Finset (Fin 23)) (B.erase x) :=
    disjoint_singleton_left.mpr (notMem_erase _ _)
  have hj := inside_join F {x} (B.erase x) ds
  have si : ∀ i ∈ ({x} : Finset (Fin 23)), ∀ j ∈ ({x} : Finset (Fin 23)), ¬ F.Adj i j := by simp
  have free := inside_zero F (B.erase x) (fun u hu v hv => ki u (cov hu) v (cov hv))
  have eq : F.neighborFinset x ∩ B.erase x = F.neighborFinset x ∩ B := by
    ext z
    by_cases h : z = x
    · subst z; simp
    simp [h]
  rw [inside_zero F {x} si,free,sum_singleton,eq,singleton_union,insert_erase hx] at hj
  exact ⟨x,hx,by omega⟩

lemma outside_independent (F : SimpleGraph (Fin 23)) [DecidableRel F.Adj]
    (tf : F.CliqueFree 3)
    (R I B : Finset (Fin 23)) (sub : I ⊆ R) (rest : B = R \ I)
    (ii : ∀ i ∈ I, ∀ j ∈ I, ¬ F.Adj i j)
    (nr : R.card = 11) (r g M z D : ℕ)
    (high : 13 ≤ M) (many : B.card + M + z ≤ 35)
    (shape : (r = 2 ∧ B.card = 7 ∧ ((D = 1 ∧ z = 13) ∨ D = 0)) ∨
      (r = 3 ∧ B.card = 5 ∧ D = 0))
    (cross : z = ∑ i ∈ I, (F.neighborFinset i ∩ R).card)
    (defD : D = ∑ v ∈ B, (r - (F.neighborFinset v ∩ I).card))
    (mass : (∑ v ∈ R, (F.neighborFinset v ∩ R).card) = 2*(20+g))
    (cap : (∑ v ∈ R, (F.neighborFinset v ∩ R).card * (F.neighborFinset v ∩ R).card) ≤
      12*M + 11*g)
    (K : Finset (Fin 23)) (kb : K ⊆ B)
    (ki : ∀ i ∈ K, ∀ j ∈ K, ¬ F.Adj i j) :
    K.card + 2 ≤ B.card := by
  by_contra! h
  obtain ⟨x,hx,center⟩ := star_center F B K (by omega) kb ki (by omega)
  let N := F.neighborFinset x
  let L := N ∩ I
  let b := (N ∩ B).card
  have nb : b < B.card := by
    refine card_lt_card ⟨inter_subset_right,fun e => ?_⟩
    exact F.notMem_neighborFinset_self x (mem_inter.mp (e hx)).1
  have all := outside_mass F R I sub
  have sum := sum_sdiff sub (f := fun z => (F.neighborFinset z ∩ R).card)
  rw [← rest,inside_zero F I ii,mass,center] at all
  rw [← rest,← cross,mass] at sum
  have eq : z + b = 20+g := by dsimp only [b,N]; omega
  have zero : D = 0 := by omega
  have atx : r ≤ L.card := by
    have pay := single_le_sum (f := fun v => r - (F.neighborFinset v ∩ I).card)
      (fun v _ => Nat.zero_le _) hx
    rw [← defD] at pay
    change r - L.card ≤ D at pay
    omega
  have xr : x ∈ R := (mem_sdiff.mp (show x ∈ R \ I by rwa [← rest])).1
  have xi : x ∉ I := (mem_sdiff.mp (show x ∈ R \ I by rwa [← rest])).2
  obtain ⟨_,neighbors,split⟩ := column_split F R I B sub rest ii
  have bump : L.card + b = (F.neighborFinset x ∩ R).card := split x
  refine no_large_star R (fun v => (F.neighborFinset v ∩ R).card) g M nr high mass cap
    x xr (by omega) L (Subset.trans inter_subset_right sub)
    (fun h => xi (mem_inter.mp h).2) (by omega) ?_
  intro i hi
  have adj := (F.mem_neighborFinset x i).mp (mem_inter.mp hi).1
  have dis : Disjoint (N ∩ B) (F.neighborFinset i ∩ B) :=
    (disj_edge F tf adj).mono inter_subset_left inter_subset_left
  have le := card_le_card (show (N ∩ B) ∪ (F.neighborFinset i ∩ B) ⊆ B from
    union_subset inter_subset_right inter_subset_right)
  rw [card_union_of_disjoint dis] at le
  change b + (F.neighborFinset i ∩ B).card ≤ B.card at le
  rw [neighbors i (mem_inter.mp hi).2]
  omega

/- For each i in I cut off the set S i consisting of I without i
   together with every row of B adjacent to i. This is the union of
   two independent sets. Sum their cut inequalities. -/
lemma cross_weight (F : SimpleGraph (Fin 23)) [DecidableRel F.Adj]
    (I B : Finset (Fin 23)) (w : Fin 23 → ℕ) :
    (∑ x ∈ I, ∑ y ∈ F.neighborFinset x ∩ B, w y) =
      ∑ y ∈ B, (F.neighborFinset y ∩ I).card * w y := by
  simp_rw [inter_comm (F.neighborFinset _), ← filter_mem_eq_inter, sum_filter,
    card_filter, mem_neighborFinset, sum_mul]
  rw [sum_comm]
  refine sum_congr rfl fun y _ => sum_congr rfl fun x _ => ?_
  simp [adj_comm, ite_mul]

lemma cut_interior (F : SimpleGraph (Fin 23)) [DecidableRel F.Adj]
    (tf : F.CliqueFree 3)
    (I B : Finset (Fin 23)) (ii : ∀ i ∈ I, ∀ j ∈ I, ¬ F.Adj i j)
    (dis : Disjoint I B)
    (x : Fin 23) (hx : x ∈ I) (S : Finset (Fin 23))
    (eq : S = (F.neighborFinset x ∩ B) ∪ I.erase x) :
    (∑ v ∈ S, (F.neighborFinset v ∩ S).card) =
      2 * ∑ y ∈ F.neighborFinset x ∩ B, ((F.neighborFinset y ∩ I).card - 1) := by
  have ds : Disjoint (F.neighborFinset x ∩ B) (I.erase x) :=
    dis.symm.mono inter_subset_right (erase_subset _ _)
  have ni := inside_zero F (F.neighborFinset x ∩ B)
    (fun u hu v hv => independent_neighbors F tf x u (mem_inter.mp hu).1 v (mem_inter.mp hv).1)
  have ui := inside_zero F (I.erase x) (fun i hi j hj =>
    ii i (mem_erase.mp hi).2 j (mem_erase.mp hj).2)
  rw [eq,inside_join F _ _ ds,ni,ui,zero_add,zero_add]
  refine congrArg (2 * ·) (sum_congr rfl fun y hy => ?_)
  have adj := (F.mem_neighborFinset x y).mp (mem_inter.mp hy).1
  have mem := mem_inter.mpr ⟨(F.mem_neighborFinset y x).mpr adj.symm,hx⟩
  have same : F.neighborFinset y ∩ I.erase x = (F.neighborFinset y ∩ I).erase x := by
    ext z; simp; tauto
  rw [same,card_erase_of_mem mem]

lemma cut_family (F : SimpleGraph (Fin 23)) [DecidableRel F.Adj]
    (tf : F.CliqueFree 3)
    (I B : Finset (Fin 23)) (ii : ∀ i ∈ I, ∀ j ∈ I, ¬ F.Adj i j)
    (dis : Disjoint I B)
    (s t : Fin 23 → ℕ) (defS : ∀ v, s v = (F.neighborFinset v ∩ I).card)
    (S : Fin 23 → Finset (Fin 23)) (f : Fin 23 → ℕ)
    (eq : ∀ x, S x = (F.neighborFinset x ∩ B) ∪ I.erase x)
    (g z : ℕ) (cross : z = ∑ x ∈ I, t x)
    (cut : ∀ x ∈ I, (∑ v ∈ S x, t v) ≤
      g + (∑ v ∈ S x, (F.neighborFinset v ∩ S x).card) + f x) :
    I.card * z + (∑ v ∈ B, s v * t v) ≤
      I.card * g + z + 2 * (∑ v ∈ B, s v * (s v - 1)) + ∑ x ∈ I, f x := by
  have one (x : Fin 23) (hx : x ∈ I) :
      z + (∑ v ∈ F.neighborFinset x ∩ B, t v) ≤
      g + t x + 2 * (∑ v ∈ F.neighborFinset x ∩ B, (s v - 1)) + f x := by
    have d := cut x hx
    rw [cut_interior F tf I B ii dis x hx (S x) (eq x),eq,
      sum_union (dis.symm.mono inter_subset_right (erase_subset _ _))] at d
    have rest := sum_erase_add _ t hx
    simp only [defS]
    omega
  have total := sum_le_sum one
  rw [sum_add_distrib,sum_add_distrib,sum_add_distrib,sum_add_distrib,
    sum_const,sum_const,smul_eq_mul,smul_eq_mul,← mul_sum,
    cross_weight,cross_weight,← cross] at total
  simp only [defS] at total ⊢
  exact total

lemma family_estimate (F : SimpleGraph (Fin 23)) [DecidableRel F.Adj]
    (tf : F.CliqueFree 3)
    (A R I B : Finset (Fin 23)) (rest : B = R \ I)
    (sub : I ⊆ R) (ii : ∀ i ∈ I, ∀ j ∈ I, ¬ F.Adj i j)
    (s t : Fin 23 → ℕ) (defS : ∀ v, s v = (F.neighborFinset v ∩ I).card)
    (S : Fin 23 → Finset (Fin 23)) (eq : ∀ x, S x = (F.neighborFinset x ∩ B) ∪ I.erase x)
    (c : Fin 23 → Fin 23 → ℕ) (g z : ℕ) (cross : z = ∑ x ∈ I, t x)
    (cut : ∀ x, x ∈ I → S x ⊆ R → (∑ v ∈ S x, t v) ≤
      g + (∑ v ∈ S x, (F.neighborFinset v ∩ S x).card) + ∑ p ∈ A, c x p) :
    I.card * z + (∑ v ∈ B, s v * t v) ≤
      I.card * g + z + 2 * (∑ v ∈ B, s v * (s v - 1)) + ∑ p ∈ A, ∑ x ∈ I, c x p := by
  have dis : Disjoint I B :=
    disjoint_left.mpr fun _ a b => (mem_sdiff.mp (rest ▸ b : _ ∈ R \ I)).2 a
  have sc (x) : S x ⊆ R := by
    rw [eq,rest]
    exact union_subset (Subset.trans inter_subset_right sdiff_subset) ((erase_subset x I).trans sub)
  rw [sum_comm]
  exact cut_family F tf I B ii dis s t defS S (fun x => ∑ p ∈ A, c x p) eq g z cross
    fun x hx => cut x hx (sc x)

/- In the row cut indexed by x, the support J meets I in U and
   the outside block in K. Upper bound the price of this one column
   separately for x in U and x outside U. -/
lemma support_hits (F : SimpleGraph (Fin 23)) [DecidableRel F.Adj]
    (R I B J U K : Finset (Fin 23)) (rest : B = R \ I)
    (jr : J ⊆ R) (u : U = J ∩ I) (k : K = J \ I)
    (x : Fin 23) (S : Finset (Fin 23)) (eq : S = (F.neighborFinset x ∩ B) ∪ I.erase x) :
    (J ∩ S).card = (F.neighborFinset x ∩ K).card + (U.erase x).card := by
  have e : J ∩ S = (F.neighborFinset x ∩ K) ∪ U.erase x := by
    ext z
    rw [eq,u,k,rest]
    have imp : z ∈ J → z ∈ R := fun p => jr p
    simp only [mem_inter,mem_union,mem_sdiff,mem_erase]
    tauto
  have ds : Disjoint (F.neighborFinset x ∩ K) (U.erase x) := by
    rw [u,k]
    exact disjoint_left.mpr fun _ a b => (mem_sdiff.mp (mem_inter.mp a).2).2
      (mem_inter.mp (mem_erase.mp b).2).2
  rw [e,card_union_of_disjoint ds]

lemma support_blank (F : SimpleGraph (Fin 23)) [DecidableRel F.Adj]
    (J U K : Finset (Fin 23))
    (ji : ∀ i ∈ J, ∀ j ∈ J, ¬ F.Adj i j)
    (uj : U ⊆ J) (kj : K ⊆ J) (x : Fin 23) (hx : x ∈ U) :
    (F.neighborFinset x ∩ K).card = 0 := by
  refine card_eq_zero.mpr (eq_empty_iff_forall_notMem.mpr fun y hy => ?_)
  exact ji _ (uj hx) y (kj (mem_inter.mp hy).2) ((F.mem_neighborFinset x y).mp (mem_inter.mp hy).1)

lemma support_total (I U : Finset (Fin 23)) (ui : U ⊆ I)
    (a c : Fin 23 → ℕ) (u k : ℕ) (hu : U.card = u)
    (inU : ∀ x ∈ U, a x = 0)
    (both : ∀ x ∈ I, c x = min (a x + (U.erase x).card) (u+k-(a x + (U.erase x).card)))
    (small : ∀ x ∈ I, a x ≤ k) :
    ((∑ x ∈ I, c x) + (∑ x ∈ I, a x) ≤ u*(u-1) + (I.card-u)*k) ∧
    (k = 0 → (∑ x ∈ I, c x) ≤ I.card) ∧
    (u = 0 → (∑ x ∈ I, c x) ≤ I.card*(k/2)) := by
  have main (x : Fin 23) (hx : x ∈ I) :
      c x + a x ≤ if x ∈ U then u-1 else k := by
    have := small x hx
    rw [both x hx]
    split
    · rename_i h
      rw [inU x h,card_erase_of_mem h,hu]
      omega
    · rename_i h
      rw [erase_eq_of_notMem h,hu]
      omega
  refine ⟨?_,?_,?_⟩
  · have total := sum_le_sum main
    have eq (x : Fin 23) : (if x ∈ U then u-1 else k) =
        (if x ∈ U then u-1 else 0) + (if x ∉ U then k else 0) := by
      by_cases h : x ∈ U <;> simp [h]
    have right : I.filter (fun x => x ∉ U) = I \ U := by ext; simp
    simp only [eq,sum_add_distrib,← sum_filter,filter_mem_eq_inter,inter_eq_right.mpr ui,
      right,sum_const,smul_eq_mul,card_sdiff_of_subset ui,hu] at total
    exact total
  · intro hk
    have cap : (∑ x ∈ I, c x) ≤ ∑ _x ∈ I, 1 := by
      refine sum_le_sum fun x hx => ?_
      have := small x hx
      rw [both x hx]
      by_cases h : x ∈ U
      · rw [card_erase_of_mem h,hu]
        omega
      · rw [erase_eq_of_notMem h,hu]
        omega
    simpa only [sum_const,smul_eq_mul,mul_one] using cap
  · intro hz
    rw [← show (∑ _x ∈ I, (k/2)) = I.card * (k/2) by rw [sum_const,smul_eq_mul]]
    refine sum_le_sum fun x hx => ?_
    rw [both x hx]
    omega

lemma support_fee (r u k a e : ℕ)
    (shape : (r = 2 ∧ k ≤ 5 ∧ e ≤ 1) ∨ (r = 3 ∧ k ≤ 3 ∧ e = 0))
    (income : a + r*k + u*k ≤ u*(u-1) + 2*r*k + e)
    (allow : u*k ≤ r*k + e)
    (none : k = 0 → a ≤ 2*r)
    (blank : u = 0 → a ≤ 2*r*(k/2)) :
    (r = 2 → a + 3*min u k ≤ 8+e) ∧ (r = 3 → a ≤ 6) := by
  by_cases hk : k = 0
  · have := none hk
    omega
  by_cases hu : u = 0
  · have h := blank hu
    rcases shape with ⟨rfl,_,_⟩ | ⟨rfl,_,_⟩ <;> omega
  have up : u ≤ 3 := by
    rcases shape with ⟨rfl,_,_⟩ | ⟨rfl,_,_⟩
    · by_contra! h
      have := Nat.mul_le_mul_right k (show 4 ≤ u from h)
      omega
    · by_contra! h
      have := Nat.mul_le_mul_right k (show 4 ≤ u from h)
      omega
  have split : u = 1 ∨ u = 2 ∨ u = 3 := by omega
  rcases split with rfl|rfl|rfl <;>
    rcases shape with ⟨rfl,_,_⟩ | ⟨rfl,_,_⟩ <;> omega

set_option maxHeartbeats 850000 in
lemma fee_for_one (F : SimpleGraph (Fin 23)) [DecidableRel F.Adj]
    (R I B : Finset (Fin 23)) (rest : B = R \ I)
    (r : ℕ) (size : I.card = 2*r)
    (shape : (r = 2 ∧ B.card = 7) ∨ (r = 3 ∧ B.card = 5))
    (s : Fin 23 → ℕ) (defS : ∀ v, s v = (F.neighborFinset v ∩ I).card)
    (poor : (∑ v ∈ B, (r - s v)) ≤ 1)
    (rich : r = 3 → (∑ v ∈ B, (r - s v)) = 0)
    (tiny : ∀ K : Finset (Fin 23), K ⊆ B →
      (∀ i ∈ K, ∀ j ∈ K, ¬ F.Adj i j) → K.card + 2 ≤ B.card)
    (S : Fin 23 → Finset (Fin 23)) (eq : ∀ x, S x = (F.neighborFinset x ∩ B) ∪ I.erase x)
    (J : Finset (Fin 23)) (jr : J ⊆ R) (ji : ∀ i ∈ J, ∀ j ∈ J, ¬ F.Adj i j)
    (c : Fin 23 → ℕ) (cost : ∀ x, c x = min (J ∩ S x).card (J.card - (J ∩ S x).card)) :
    (r = 2 → (∑ x ∈ I, c x) + 3*min (J ∩ I).card (J.card - (J ∩ I).card) ≤
      8 + ∑ v ∈ J \ I, (r - s v)) ∧
    (r = 3 → (∑ x ∈ I, c x) ≤ 6) ∧ (J = I → (∑ x ∈ I, c x) ≤ 2*r) := by
  let U := J ∩ I
  let K := J \ I
  let u := U.card
  let k := K.card
  let e := ∑ v ∈ K, (r - s v)
  let a (x : Fin 23) := (F.neighborFinset x ∩ K).card
  have ui : U ⊆ I := inter_subset_right
  have kb : K ⊆ B := by
    rw [rest]
    exact fun _ a => mem_sdiff.mpr ⟨jr (mem_sdiff.mp a).1,(mem_sdiff.mp a).2⟩
  have short := tiny K kb (fun i hi j hj => ji i (mem_sdiff.mp hi).1 j (mem_sdiff.mp hj).1)
  have budget : e ≤ ∑ v ∈ B, (r - s v) := sum_le_sum_of_subset kb
  have tot : u + k = J.card := card_inter_add_card_sdiff _ _
  have both (x) (_ : x ∈ I) : c x =
      min (a x + (U.erase x).card) (u+k-(a x + (U.erase x).card)) := by
    rw [cost,support_hits F R I B J U K rest jr rfl rfl x (S x) (eq x),tot]
  obtain ⟨price,none,blank⟩ := support_total I U ui a c u k rfl
    (fun x hx => support_blank F J U K ji inter_subset_left sdiff_subset x hx) both
    (fun x _ => card_le_card inter_subset_right)
  have pay : (∑ x ∈ I, a x) = ∑ v ∈ K, s v := by
    simp only [a,defS,sum_flip F I K]
  have low : k*r ≤ (∑ v ∈ K, s v) + e := by
    have le : (∑ _v ∈ K, r) ≤ ∑ v ∈ K, (s v + (r-s v)) :=
      sum_le_sum fun v _ => by omega
    rw [sum_const,smul_eq_mul,sum_add_distrib] at le
    exact le
  have high : (∑ v ∈ K, s v) + k*u ≤ k*(2*r) := by
    have le : (∑ v ∈ K, (s v + u)) ≤ ∑ _v ∈ K, 2*r := by
      refine sum_le_sum fun v hv => ?_
      have ds : Disjoint (F.neighborFinset v ∩ I) U := by
        refine disjoint_left.mpr fun w a b => ?_
        exact ji v (mem_sdiff.mp hv).1 w (mem_inter.mp b).1
          ((F.mem_neighborFinset v w).mp (mem_inter.mp a).1)
      rw [defS,← size]
      change _ + U.card ≤ _
      rw [← card_union_of_disjoint ds]
      exact card_le_card (union_subset inter_subset_right ui)
    rw [sum_add_distrib,sum_const,sum_const,smul_eq_mul,smul_eq_mul] at le
    exact le
  have du : I.card - u + u = 2*r := (Nat.sub_add_cancel (card_le_card ui)).trans size
  have fee := support_fee r u k (∑ x ∈ I, c x) e (by
    dsimp only [k]
    rcases shape with h|h
    · omega
    · have := rich h.1
      omega)
    (by rw [pay] at price; nlinarith [congrArg (· * k) du]) (by nlinarith)
    (by rwa [← size]) (by rwa [← size])
  refine ⟨?_,fee.2,?_⟩
  · intro h
    have kk : J.card - (J ∩ I).card = k := by
      change J.card - u = k
      omega
    rw [kk]
    exact fee.1 h
  · intro same
    have empty : k = 0 := by simp [k,K,same]
    exact (none empty).trans_eq size

/- Count the exceptional incidences with their multiplicity. For a
   row with s < r, its charge on the two sides together is at most
   its full degree minus s, hence at most eleven. -/
lemma row_charge (r s t a : ℕ) (pos : 1 ≤ s) (sub : s ≤ t) (top : t+a ≤ 12) :
    s*(s-1) + s + r*t + a*(r-s) ≤ s*t + r*s + 11*(r-s) := by
  have sq : s*(s-1) + s = s*s := by
    have eq : s-1+1 = s := by omega
    calc
      _ = s * (s-1+1) := by rw [mul_add,mul_one]
      _ = _ := by rw [eq]
  rw [sq]
  rcases le_total r s with h|h
  · rw [Nat.sub_eq_zero_of_le h]
    obtain ⟨i,hi⟩ := Nat.exists_eq_add_of_le h
    obtain ⟨j,hj⟩ := Nat.exists_eq_add_of_le sub
    rw [hj,hi]
    nlinarith
  · have eq := Nat.sub_add_cancel h
    have le := Nat.mul_le_mul_right (r-s) (show t+a ≤ 11+s by omega)
    generalize r-s = k at eq le ⊢
    rw [← eq]
    nlinarith

lemma row_estimate (B : Finset (Fin 23)) (s t a : Fin 23 → ℕ)
    (r z g D C E : ℕ)
    (pos : ∀ v ∈ B, 1 ≤ s v)
    (sub : ∀ v ∈ B, s v ≤ t v)
    (top : ∀ v ∈ B, t v + a v ≤ 12)
    (cross : z = ∑ v ∈ B, s v)
    (sum : (∑ v ∈ B, t v) + z = 2*(20+g))
    (debt : D = ∑ v ∈ B, (r - s v))
    (fee : E = ∑ v ∈ B, a v*(r-s v))
    (pay : 2*r*z + (∑ v ∈ B, s v * t v) ≤
      2*r*g + z + 2 * (∑ v ∈ B, s v * (s v - 1)) + C) :
    40*r + E ≤ C + (∑ v ∈ B, s v * (s v - 1)) + 11*D := by
  have all := sum_le_sum (s := B) (fun v hv =>
    row_charge r (s v) (t v) (a v) (pos v hv) (sub v hv) (top v hv))
  simp only [sum_add_distrib,← mul_sum,← cross,← fee,← debt] at all
  nlinarith [congrArg (r * ·) sum]

lemma contact_range (B : Finset (Fin 23)) (s : Fin 23 → ℕ)
    (r z D : ℕ) (cross : z = ∑ v ∈ B, s v)
    (debt : D = ∑ v ∈ B, (r - s v)) (v : Fin 23) (hv : v ∈ B) :
    r - s v ≤ D ∧ s v + (B.card-1)*r ≤ z + D := by
  constructor
  · rw [debt]
    exact single_le_sum (f := fun i => r - s i) (fun _ _ => Nat.zero_le _) hv
  · have other : (∑ _i ∈ B.erase v, r) ≤ ∑ i ∈ B.erase v, (s i + (r-s i)) :=
      sum_le_sum fun i _ => by omega
    rw [sum_const,smul_eq_mul,card_erase_of_mem hv,sum_add_distrib] at other
    have a := sum_erase_add _ s hv
    have b := sum_erase_add _ (fun i => r - s i) hv
    omega

lemma sum_rows_four (B : Finset (Fin 23)) (s : Fin 23 → ℕ)
    (z D : ℕ) (nb : B.card = 7) (cross : z = ∑ v ∈ B, s v)
    (debt : D = ∑ v ∈ B, (2 - s v)) (cases : z + D ≤ 15 ∧ D ≤ 1) :
    (∑ v ∈ B, s v * (s v - 1)) + 42 ≤ 4*z + 2*D := by
  have point (v) (hv : v ∈ B) :
      s v*(s v-1) + 6 ≤ 4*s v + 2*(2-s v) := by
    obtain ⟨lower,this⟩ := contact_range B s 2 z D cross debt v hv
    rw [nb] at this
    have h : s v = 1 ∨ s v = 2 ∨ s v = 3 := by omega
    rcases h with h | h | h <;> rw [h]
  have all := sum_le_sum point
  rw [sum_add_distrib,sum_add_distrib,sum_const,smul_eq_mul,nb,← mul_sum,← mul_sum,← cross,← debt] at all
  exact all

lemma sum_rows_six (B : Finset (Fin 23)) (s : Fin 23 → ℕ)
    (z D : ℕ) (nb : B.card = 5) (cross : z = ∑ v ∈ B, s v)
    (debt : D = ∑ v ∈ B, (3 - s v)) (cases : z ≤ 17 ∧ D = 0) :
    (∑ v ∈ B, s v * (s v - 1)) ≤ 44 := by
  have point (v) (hv : v ∈ B) :
      s v*(s v-1) + 15 ≤ 7*s v := by
    obtain ⟨a,b⟩ := contact_range B s 3 z D cross debt v hv
    rw [nb] at b
    have h : s v = 3 ∨ s v = 4 ∨ s v = 5 := by omega
    rcases h with h | h | h <;> rw [h]
    decide
  have all := sum_le_sum point
  rw [sum_add_distrib,sum_const,smul_eq_mul,nb,← mul_sum,← cross] at all
  omega

lemma weighted_columns (A : Finset (Fin 23)) (p : Fin 23) (hp : p ∈ A)
    (sz : A.card = 12) (c f e : Fin 23 → ℕ)
    (cap : ∀ i ∈ A, c i + 3*f i ≤ 8 + e i)
    (better : c p ≤ 4) (zero : f p = 0) :
    (∑ i ∈ A, c i) + 3*(∑ i ∈ A, f i) ≤ 92 + ∑ i ∈ A, e i := by
  have total := sum_le_sum (s := A.erase p)
    (fun i hi => cap i (mem_erase.mp hi).2)
  rw [sum_add_distrib,sum_add_distrib,sum_const,smul_eq_mul,card_erase_of_mem hp,sz,← mul_sum] at total
  have a := sum_erase_add _ c hp
  have b := sum_erase_add _ f hp
  have d := sum_erase_add _ e hp
  omega

lemma finish_columns (A B : Finset (Fin 23))
    (p : Fin 23) (hp : p ∈ A) (sz : A.card = 12)
    (s c f e : Fin 23 → ℕ) (g r z D : ℕ)
    (cross : z = ∑ v ∈ B, s v)
    (debt : D = ∑ v ∈ B, (r - s v))
    (shape : (r = 2 ∧ B.card = 7 ∧ z ≤ 15 ∧ g ≤ 3 ∧
      ((D = 1 ∧ z = 13 ∧ g ≤ 1) ∨ (D = 0 ∧ 14 ≤ z))) ∨
     (r = 3 ∧ B.card = 5 ∧ z ≤ 17 ∧ D = 0))
    (lower : 40*r + (∑ i ∈ A, e i) ≤
      (∑ i ∈ A, c i) + (∑ v ∈ B, s v * (s v - 1)) + 11*D)
    (price : z ≤ g + ∑ i ∈ A, f i)
    (cap : ∀ i ∈ A, (r = 2 → c i + 3*f i ≤ 8 + e i) ∧ (r = 3 → c i ≤ 6))
    (better : c p ≤ 2*r) (zero : f p = 0) : False := by
  rcases shape with ⟨rfl,nb,zs,gs,sub⟩|⟨rfl,nb,zs,zeroD⟩
  · have row := sum_rows_four B s z D nb cross debt (by omega)
    have col := weighted_columns A p hp sz c f e (fun i hi => (cap i hi).1 rfl) better zero
    omega
  · have row := sum_rows_six B s z D nb cross debt ⟨zs,zeroD⟩
    have col : (∑ i ∈ A, c i) ≤ ∑ _i ∈ A, 6 := sum_le_sum fun i hi => (cap i hi).2 rfl
    rw [sum_const,smul_eq_mul,sz] at col
    omega

lemma fee_balance (F : SimpleGraph (Fin 23)) [DecidableRel F.Adj]
    (A R I B : Finset (Fin 23)) (rest : B = R \ I)
    (outside : ∀ p ∈ A, F.neighborFinset p ⊆ R) (w : Fin 23 → ℕ) :
    (∑ p ∈ A, ∑ v ∈ F.neighborFinset p \ I, w v) =
      ∑ v ∈ B, (F.neighborFinset v ∩ A).card * w v := by
  rw [← cross_weight]
  refine sum_congr rfl fun p hp => ?_
  have eq : F.neighborFinset p \ I = F.neighborFinset p ∩ B := by
    ext v
    rw [rest]
    have imp : v ∈ F.neighborFinset p → v ∈ R := fun h => outside p hp h
    simp only [mem_sdiff,mem_inter]
    tauto
  rw [eq]

set_option maxHeartbeats 1300000 in
lemma column_obstruction (F : SimpleGraph (Fin 23)) [DecidableRel F.Adj]
    (tf : F.CliqueFree 3)
    (A : Finset (Fin 23)) (ai : ∀ x ∈ A, ∀ y ∈ A, ¬ F.Adj x y) (sz : A.card = 12)
    (bad : ∀ S : Finset (Fin 23),
      (∑ x ∈ S, (F.neighborFinset x ∩ Sᶜ).card) + 20 ≤ F.edgeFinset.card)
    (top : ∀ x, F.degree x ≤ 12)
    (g : ℕ) (balance : (∑ p ∈ A, F.degree p) + (20+g) = F.edgeFinset.card)
    (p : Fin 23) (hp : p ∈ A) (I : Finset (Fin 23)) (link : I = F.neighborFinset p)
    (r M : ℕ) (opt : r = 2 ∨ r = 3) (ni : I.card = 2*r)
    (defM : M = ∑ v ∈ Aᶜ \ I, min (F.neighborFinset v ∩ I).card
      (I.card - (F.neighborFinset v ∩ I).card)) (high : 13 ≤ M)
    (cap : (∑ v ∈ Aᶜ, (F.neighborFinset v ∩ Aᶜ).card * (F.neighborFinset v ∩ Aᶜ).card) ≤
      12*M + 11*g) : False := by
  let R := Aᶜ
  let B := R \ I
  let s (v : Fin 23) := (F.neighborFinset v ∩ I).card
  let t (v : Fin 23) := (F.neighborFinset v ∩ R).card
  let a (v : Fin 23) := (F.neighborFinset v ∩ A).card
  let z := ∑ x ∈ I, t x
  let D := ∑ v ∈ B, (r - s v)
  have out := all_outside F A ai
  have nr : R.card = 11 := by dsimp only [R]; rw [Finset.card_compl,Fintype.card_fin,sz]
  have sub : I ⊆ R := by rw [link]; exact out p hp
  have ii : ∀ i ∈ I, ∀ j ∈ I, ¬ F.Adj i j := by rw [link]; exact independent_neighbors F tf p
  have mass : (∑ v ∈ R, t v) = 2*(20+g) := by
    have := inside_count F A ai
    dsimp only [t,R]
    omega
  obtain ⟨cross,_,split⟩ := column_split F R I B sub rfl ii
  have zz : z = ∑ v ∈ B, s v := cross
  have hex : ∀ v ∈ B, s v ≤ 2*r :=
    fun v _ => (card_le_card inter_subset_right).trans_eq ni
  have defM' : M = ∑ v ∈ B, min (s v) (2*r - s v) := by rw [← ni]; exact defM
  obtain ⟨_,many,shape⟩ := column_profile R I B sub rfl nr r opt ni s t g M z D hex
    defM' high rfl zz rfl mass cap
  have tiny := outside_independent F tf R I B sub rfl ii nr r g M z D high many
    (by omega) rfl rfl mass cap
  let S (x : Fin 23) := (F.neighborFinset x ∩ B) ∪ I.erase x
  let cost (x j : Fin 23) := min (F.neighborFinset j ∩ S x).card
    ((F.neighborFinset j).card - (F.neighborFinset j ∩ S x).card)
  let c (j : Fin 23) := ∑ x ∈ I, cost x j
  let f (j : Fin 23) := min (F.neighborFinset j ∩ I).card
    ((F.neighborFinset j).card - (F.neighborFinset j ∩ I).card)
  let e (j : Fin 23) := ∑ v ∈ F.neighborFinset j \ I, (r - s v)
  have fees (j : Fin 23) (hj : j ∈ A) :
      (r = 2 → c j + 3*f j ≤ 8 + e j) ∧ (r = 3 → c j ≤ 6) ∧
        (F.neighborFinset j = I → c j ≤ 2*r) := by
    have poor : D ≤ 1 := by omega
    have rich : r = 3 → D = 0 := by omega
    exact fee_for_one F R I B rfl r ni (by omega) s (fun _ => rfl) poor rich tiny
      S (fun _ => rfl) (F.neighborFinset j) (out j hj) (independent_neighbors F tf j)
      (fun x => cost x j) (fun _ => rfl)
  have price : z ≤ g + ∑ j ∈ A, f j := by
    have lo := choose_cost F A ai bad (20+g) balance I sub ii
    dsimp only [z,t,R,f]
    simp only [card_neighborFinset_eq_degree]
    omega
  refine finish_columns A B p hp sz s c f e g r z D zz rfl shape ?_ price
    (fun j hj => ⟨(fees j hj).1,(fees j hj).2.1⟩) ((fees p hp).2.2 link.symm) ?_
  · have cut (x) (_ : x ∈ I) (sr : S x ⊆ R) : (∑ v ∈ S x, t v) ≤
        g + (∑ v ∈ S x, (F.neighborFinset v ∩ S x).card) + ∑ j ∈ A, cost x j := by
      have lo := arbitrary_cost F A ai bad (20+g) balance (S x) sr
      dsimp only [t,R,cost]
      simp only [card_neighborFinset_eq_degree]
      omega
    have pay := family_estimate F tf A R I B rfl sub ii s t (fun _ => rfl)
      S (fun _ => rfl) cost g z rfl cut
    rw [ni] at pay
    have sum : (∑ v ∈ B, t v) + z = 2*(20+g) := by
      dsimp only [B,z]; rw [sum_sdiff sub,mass]
    have fee : (∑ j ∈ A, e j) = ∑ v ∈ B, a v*(r-s v) :=
      fee_balance F A R I B rfl out (fun v => r-s v)
    refine row_estimate B s t a r z g D (∑ j ∈ A, c j) (∑ j ∈ A, e j)
      ?_ ?_ ?_ zz sum rfl fee pay
    · intro v hv
      have := (contact_range B s r z D zz rfl v hv).1
      omega
    · intro v _
      exact Nat.le.intro (split v)
    · intro v _
      dsimp only [t,R,a]
      rw [add_comm,← sdiff_eq_inter_compl,card_inter_add_card_sdiff,card_neighborFinset_eq_degree]
      exact top v
  · dsimp only [f]
    rw [← link,inter_self,Nat.sub_self,min_eq_right (Nat.zero_le _)]

lemma alpha_eleven (F : SimpleGraph (Fin 23)) [DecidableRel F.Adj]
    (tf : F.CliqueFree 3)
    (bad : ∀ S : Finset (Fin 23),
      (∑ x ∈ S, (F.neighborFinset x ∩ Sᶜ).card) + 20 ≤ F.edgeFinset.card)
    (J : Finset (Fin 23)) (ji : ∀ v ∈ J, ∀ w ∈ J, ¬ F.Adj v w) : J.card ≤ 11 := by
  by_contra! h
  obtain ⟨A,sub,sz⟩ := exists_subset_card_eq (show 12 ≤ J.card from h)
  have ai (i) (hi : i ∈ A) (j) (hj : j ∈ A) := ji i (sub hi) j (sub hj)
  have top := degree_bound_of_size F tf 12 (alpha_twelve F tf bad)
  have lim := independent_cap F bad A ai
  let g := F.edgeFinset.card - ((∑ p ∈ A, F.degree p)+20)
  have balance : (∑ p ∈ A, F.degree p) + (20+g) = F.edgeFinset.card := by
    dsimp only [g]; omega
  obtain ⟨p,hp,I,M,link,size,defM,high,cap⟩ := best_column F tf A ai sz bad g balance
  exact column_obstruction F tf A ai sz bad top g balance p hp I link
    (I.card / 2) M (by omega) (by omega) defM high cap

/- Induced subgraphs. For an edge maximizing the sum of its endpoint
   degrees, this sum is at least four times the edge count divided by
   the order. The degrees and edge counts below are local to C. -/
lemma square_lower (C : Finset (Fin 23)) (d : Fin 23 → ℕ) :
    (∑ x ∈ C, d x) * (∑ x ∈ C, d x) ≤ C.card * ∑ x ∈ C, d x * d x := by
  simpa only [sq,Nat.cast_id] using (sq_sum_le_card_mul_sum_sq (s := C) (f := d))

lemma edge_average (F : SimpleGraph (Fin 23)) [DecidableRel F.Adj]
    (C : Finset (Fin 23)) (m h : ℕ)
    (mass : (∑ x ∈ C, (F.neighborFinset x ∩ C).card) = 2*m)
    (cap : ∀ x ∈ C, ∀ y ∈ C, F.Adj x y →
      (F.neighborFinset x ∩ C).card + (F.neighborFinset y ∩ C).card ≤ h) :
    4 * m ≤ C.card * h := by
  let d (x : Fin 23) := (F.neighborFinset x ∩ C).card
  have high (x : Fin 23) (hx : x ∈ C) :
      d x * d x + (∑ y ∈ F.neighborFinset x ∩ C, d y) ≤ d x * h := by
    have q : (∑ y ∈ F.neighborFinset x ∩ C, (d x + d y)) ≤
        ∑ _y ∈ F.neighborFinset x ∩ C, h := sum_le_sum fun y hy =>
      cap x hx y (mem_inter.mp hy).2 ((F.mem_neighborFinset x y).mp (mem_inter.mp hy).1)
    rw [sum_add_distrib, sum_const, sum_const, smul_eq_mul, smul_eq_mul] at q
    exact q
  have total := sum_le_sum high
  rw [sum_add_distrib, sum_neighbor_weight, ← sum_mul] at total
  change (∑ x ∈ C, d x * d x) + (∑ x ∈ C, d x * d x) ≤ (∑ x ∈ C, d x) * h at total
  have lo := square_lower C d
  change (∑ x ∈ C, d x) = 2*m at mass
  rw [mass] at total lo
  by_cases zero : m = 0
  · simp [zero]
  apply Nat.le_of_mul_le_mul_left _ (Nat.pos_of_ne_zero zero)
  nlinarith [Nat.mul_le_mul_left C.card total]

lemma optimal_pair (F : SimpleGraph (Fin 23)) [DecidableRel F.Adj]
    (C : Finset (Fin 23)) (m : ℕ) (pos : 0 < m)
    (mass : (∑ x ∈ C, (F.neighborFinset x ∩ C).card) = 2*m) :
    ∃ x ∈ C, ∃ y ∈ C, F.Adj x y ∧ ∃ h : ℕ,
      (F.neighborFinset x ∩ C).card + (F.neighborFinset y ∩ C).card = h ∧
      4*m ≤ C.card*h ∧
      ∀ i ∈ C, ∀ j ∈ C, F.Adj i j →
        (F.neighborFinset i ∩ C).card + (F.neighborFinset j ∩ C).card ≤ h := by
  let P := (C ×ˢ C).filter fun z => F.Adj z.1 z.2
  have pair (x y) : (x,y) ∈ P ↔ (x ∈ C ∧ y ∈ C) ∧ F.Adj x y := by
    simp only [P,mem_filter,mem_product]
  have np : P.Nonempty := by
    by_contra no
    have eq := inside_zero F C (fun x hx y hy e => no ⟨(x,y),(pair x y).mpr ⟨⟨hx,hy⟩,e⟩⟩)
    omega
  let d (x : Fin 23) := (F.neighborFinset x ∩ C).card
  obtain ⟨⟨x,y⟩,mem,best⟩ := P.exists_max_image (fun z => d z.1 + d z.2) np
  obtain ⟨⟨hx,hy⟩,e⟩ := (pair x y).mp mem
  have cap (i) (hi : i ∈ C) (j) (hj : j ∈ C) (f : F.Adj i j) :
      d i + d j ≤ d x + d y := best (i,j) ((pair i j).mpr ⟨⟨hi,hj⟩,f⟩)
  exact ⟨x,hx,y,hy,e,d x + d y,rfl,edge_average F C m _ mass cap,cap⟩

lemma even_mass (F : SimpleGraph (Fin 23)) [DecidableRel F.Adj] (C : Finset (Fin 23)) :
    ∃ m : ℕ, (∑ x ∈ C, (F.neighborFinset x ∩ C).card) = 2*m := by
  induction C using Finset.induction_on with
  | empty => exact ⟨0,by simp⟩
  | @insert x C miss ih =>
    obtain ⟨m,hm⟩ := ih
    have hj := inside_join F {x} C (disjoint_singleton_left.mpr miss)
    have si : ∀ i ∈ ({x} : Finset (Fin 23)), ∀ j ∈ ({x} : Finset (Fin 23)), ¬ F.Adj i j := by
      simp
    rw [inside_zero F {x} si, sum_singleton, singleton_union, hm] at hj
    exact ⟨m + (F.neighborFinset x ∩ C).card, by omega⟩

lemma max_cut_on (F : SimpleGraph (Fin 23)) [DecidableRel F.Adj]
    (C : Finset (Fin 23)) (m : ℕ)
    (mass : (∑ x ∈ C, (F.neighborFinset x ∩ C).card) = 2*m) :
    ∃ t : ℕ, (∀ S : Finset (Fin 23), S ⊆ C →
      (∑ x ∈ S, (F.neighborFinset x ∩ (C \ S)).card) + t ≤ m) ∧
      (∃ S : Finset (Fin 23), S ⊆ C ∧
        (∑ x ∈ S, (F.neighborFinset x ∩ (C \ S)).card) + t = m) := by
  let f (S : Finset (Fin 23)) := ∑ x ∈ S, (F.neighborFinset x ∩ (C \ S)).card
  obtain ⟨S,hs,best⟩ := C.powerset.exists_max_image f ⟨C,mem_powerset.mpr (Subset.refl _)⟩
  have sub := mem_powerset.mp hs
  have hj := inside_join F S (C \ S) (disjoint_left.mpr fun _ a b => (mem_sdiff.mp b).2 a)
  rw [union_sdiff_of_subset sub,mass] at hj
  have le : f S ≤ m := by dsimp only [f]; omega
  refine ⟨m - f S,?_,S,sub,Nat.add_sub_of_le le⟩
  intro T ht
  exact (Nat.add_le_add_right (best T (mem_powerset.mpr ht)) _).trans_eq (Nat.add_sub_of_le le)

lemma pair_inside (F : SimpleGraph (Fin 23)) [DecidableRel F.Adj]
    (x y : Fin 23) (xy : F.Adj x y) :
    (∑ z ∈ ({x,y} : Finset (Fin 23)), (F.neighborFinset z ∩ {x,y}).card) = 2 := by
  have ne := xy.ne
  have xe := (F.mem_neighborFinset x y).mpr xy
  have ye := (F.mem_neighborFinset y x).mpr xy.symm
  have sx : F.neighborFinset x ∩ {x,y} = {y} := by
    ext z
    simp only [mem_inter,mem_insert,mem_singleton]
    have := F.notMem_neighborFinset_self x
    by_cases a : z = x
    · subst z; tauto
    by_cases b : z = y
    · subst z; tauto
    tauto
  have sy : F.neighborFinset y ∩ {x,y} = {x} := by
    ext z
    simp only [mem_inter,mem_insert,mem_singleton]
    have := F.notMem_neighborFinset_self y
    have neq := ne.symm
    by_cases a : z = x
    · subst z; tauto
    by_cases b : z = y
    · subst z; tauto
    tauto
  rw [sum_insert (by simpa using ne : x ∉ ({y} : Finset (Fin 23))),sum_singleton,sx,sy,
    card_singleton,card_singleton]

/- The cut with the two endpoints and the residual set on the same
   side. The two endpoints also account for at least h-1 edges in D. -/
lemma central_cut (F : SimpleGraph (Fin 23)) [DecidableRel F.Adj]
    (C : Finset (Fin 23)) (m t : ℕ)
    (mass : (∑ x ∈ C, (F.neighborFinset x ∩ C).card) = 2*m)
    (bound : ∀ S : Finset (Fin 23), S ⊆ C →
      (∑ x ∈ S, (F.neighborFinset x ∩ (C \ S)).card) + t ≤ m)
    (D P R : Finset (Fin 23)) (sub : D ⊆ C) (pd : P ⊆ D) (eq : R = C \ D)
    (cover : ∀ x ∈ P, F.neighborFinset x ∩ C ⊆ D)
    (one : (∑ x ∈ P, (F.neighborFinset x ∩ P).card) = 2)
    (h q : ℕ) (weight : (∑ x ∈ P, (F.neighborFinset x ∩ C).card) = h)
    (edges : (∑ x ∈ R, (F.neighborFinset x ∩ R).card) = 2*q) :
    (∑ x ∈ R, (F.neighborFinset x ∩ C).card) + h + t ≤ m + 2 + 2*q ∧
    (∑ x ∈ R, (F.neighborFinset x ∩ C).card) + h ≤ m + q + 1 := by
  subst R
  have zero : (∑ x ∈ P, (F.neighborFinset x ∩ (C \ D)).card) = 0 := by
    refine sum_eq_zero fun x hx => card_eq_zero.mpr ?_
    refine eq_empty_iff_forall_notMem.mpr fun y hy => ?_
    obtain ⟨yx,ycd⟩ := mem_inter.mp hy
    exact (mem_sdiff.mp ycd).2 (cover x hx (mem_inter.mpr ⟨yx,(mem_sdiff.mp ycd).1⟩))
  have ds : Disjoint P (C \ D) := disjoint_left.mpr fun _ a b => (mem_sdiff.mp b).2 (pd a)
  have cut := inner_limit F C m t bound (P ∪ (C \ D))
    (union_subset (pd.trans sub) sdiff_subset)
  rw [inside_join F _ _ ds,one,edges,zero,sum_union ds,weight] at cut
  have sumP := split_inside F C P D sub
  rw [weight,zero] at sumP
  have big := outside_mass F C D sub
  rw [mass,edges] at big
  have other := outside_mass F D P pd
  rw [one] at other
  have a := sum_sdiff pd (f := fun z => (F.neighborFinset z ∩ D).card)
  omega

lemma endpoints (F : SimpleGraph (Fin 23)) [DecidableRel F.Adj]
    (C : Finset (Fin 23)) (m t : ℕ)
    (mass : (∑ x ∈ C, (F.neighborFinset x ∩ C).card) = 2*m)
    (bound : ∀ S : Finset (Fin 23), S ⊆ C →
      (∑ x ∈ S, (F.neighborFinset x ∩ (C \ S)).card) + t ≤ m)
    (x y : Fin 23) (hx : x ∈ C) (hy : y ∈ C) (xy : F.Adj x y)
    (D R : Finset (Fin 23)) (en : D = (F.neighborFinset x ∩ C) ∪ (F.neighborFinset y ∩ C))
    (eq : R = C \ D) (h q : ℕ)
    (hg : (F.neighborFinset x ∩ C).card + (F.neighborFinset y ∩ C).card = h)
    (edges : (∑ x ∈ R, (F.neighborFinset x ∩ R).card) = 2*q) :
    (∑ x ∈ R, (F.neighborFinset x ∩ C).card) + h + t ≤ m + 2 + 2*q ∧
    (∑ x ∈ R, (F.neighborFinset x ∩ C).card) + h ≤ m + q + 1 := by
  subst D
  have ne := xy.ne
  have xe := (F.mem_neighborFinset x y).mpr xy
  have ye := (F.mem_neighborFinset y x).mpr xy.symm
  have pd : ({x,y} : Finset (Fin 23)) ⊆ (F.neighborFinset x ∩ C) ∪ (F.neighborFinset y ∩ C) := by
    intro z hz
    rcases mem_insert.mp hz with rfl | hz
    · exact mem_union_right _ (mem_inter.mpr ⟨ye,hx⟩)
    · rw [mem_singleton] at hz
      subst z
      exact mem_union_left _ (mem_inter.mpr ⟨xe,hy⟩)
  refine central_cut F C m t mass bound _ {x,y} R (union_subset inter_subset_right inter_subset_right)
    pd eq ?_ ?_ h q ?_ edges
  · intro z hz
    rcases mem_insert.mp hz with rfl | hz
    · exact subset_union_left
    · rw [mem_singleton] at hz
      subst z
      exact subset_union_right
  · exact pair_inside F x y xy
  · rwa [sum_insert (by simpa using ne : x ∉ ({y} : Finset (Fin 23))),sum_singleton]

/- Sum an endpoint inequality over a subgraph. If b=1, the edges on
   which the extra unit is lost must cross the prescribed cut. -/
lemma sum_endpoint (F : SimpleGraph (Fin 23)) [DecidableRel F.Adj]
    (C A : Finset (Fin 23)) (sub : A ⊆ C) (m h b : ℕ) (w : Fin 23 → ℕ)
    (mass : (∑ x ∈ C, (F.neighborFinset x ∩ C).card) = 2*m)
    (cap : ∀ x ∈ C, ∀ y ∈ C, F.Adj x y →
      w x + w y + b ≤ h + if y ∈ (if x ∈ A then C \ A else A) then 1 else 0) :
    (∑ x ∈ C, (F.neighborFinset x ∩ C).card * w x) + m*b ≤
      m*h + ∑ x ∈ A, (F.neighborFinset x ∩ (C \ A)).card := by
  let T (x : Fin 23) := if x ∈ A then C \ A else A
  let d (x : Fin 23) := (F.neighborFinset x ∩ C).card
  have high (x : Fin 23) (hx : x ∈ C) :
      d x * w x + (∑ y ∈ F.neighborFinset x ∩ C, w y) + d x * b ≤
        d x * h + (F.neighborFinset x ∩ T x).card := by
    have q : (∑ y ∈ F.neighborFinset x ∩ C, (w x + w y + b)) ≤
        ∑ y ∈ F.neighborFinset x ∩ C, (h + if y ∈ T x then 1 else 0) :=
      sum_le_sum fun y hy =>
        cap x hx y (mem_inter.mp hy).2 ((F.mem_neighborFinset x y).mp (mem_inter.mp hy).1)
    have ts : T x ⊆ C := by dsimp only [T]; split; exact sdiff_subset; exact sub
    simp only [sum_add_distrib, sum_const, smul_eq_mul, ← card_filter,
      filter_mem_eq_inter,inter_assoc, inter_eq_right.mpr ts] at q
    exact q
  have cuts : (∑ x ∈ C, (F.neighborFinset x ∩ T x).card) =
      2 * ∑ x ∈ A, (F.neighborFinset x ∩ (C \ A)).card := by
    rw [← sum_sdiff sub, two_mul]
    refine congrArg₂ (· + ·) ?_ ?_
    · rw [sum_flip F A (C \ A)]
      refine sum_congr rfl fun x hx => ?_
      dsimp only [T]
      rw [if_neg (mem_sdiff.mp hx).2]
    · refine sum_congr rfl fun x hx => ?_
      dsimp only [T]
      rw [if_pos hx]
  have z := sum_le_sum high
  simp only [d,sum_add_distrib,sum_neighbor_weight,← sum_mul,mass,cuts] at z
  rw [mul_assoc 2 m b, mul_assoc 2 m h] at z
  omega

lemma odd_edge_cap (F : SimpleGraph (Fin 23)) [DecidableRel F.Adj]
    (C : Finset (Fin 23)) (m t h : ℕ)
    (mass : (∑ x ∈ C, (F.neighborFinset x ∩ C).card) = 2*m)
    (bound : ∀ S : Finset (Fin 23), S ⊆ C →
      (∑ x ∈ S, (F.neighborFinset x ∩ (C \ S)).card) + t ≤ m)
    (odd : h % 2 = 1)
    (cap : ∀ x ∈ C, ∀ y ∈ C, F.Adj x y →
      (F.neighborFinset x ∩ C).card + (F.neighborFinset y ∩ C).card ≤ h) :
    (∑ x ∈ C, (F.neighborFinset x ∩ C).card * (F.neighborFinset x ∩ C).card) + t ≤ m*h := by
  let d (x : Fin 23) := (F.neighborFinset x ∩ C).card
  let A := C.filter fun x => d x % 2 = 0
  have sub : A ⊆ C := filter_subset _ _
  have f (x) (hx : x ∈ C) (y) (hy : y ∈ C) (e : F.Adj x y) :
      d x + d y + 1 ≤ h + if y ∈ (if x ∈ A then C \ A else A) then 1 else 0 := by
    have top : d x + d y ≤ h := cap x hx y hy e
    simp only [A,mem_filter,hx,true_and]
    split_ifs <;> simp_all only [mem_sdiff,mem_filter,true_and] <;> omega
  have total := sum_endpoint F C A sub m h 1 d mass f
  have cut := bound A sub
  dsimp only [d] at total
  omega

/- Suppose we put the endpoints P opposite the two shortened
   neighborhoods. The initial cut uses up all but B units of the
   budget. Moving an independent set T out of R gains the sum of
   twice the residual degrees minus the full degrees on T. -/
lemma move_residual (F : SimpleGraph (Fin 23)) [DecidableRel F.Adj]
    (C : Finset (Fin 23)) (m t : ℕ)
    (bound : ∀ S : Finset (Fin 23), S ⊆ C →
      (∑ x ∈ S, (F.neighborFinset x ∩ (C \ S)).card) + t ≤ m)
    (P R : Finset (Fin 23)) (pc : P ⊆ C) (rc : R ⊆ C) (dis : Disjoint P R)
    (blank : ∀ x ∈ P, ∀ y ∈ R, ¬ F.Adj x y)
    (one : (∑ x ∈ P, (F.neighborFinset x ∩ P).card) = 2)
    (h q B : ℕ) (weight : (∑ x ∈ P, (F.neighborFinset x ∩ C).card) = h)
    (edges : (∑ x ∈ R, (F.neighborFinset x ∩ R).card) = 2*q)
    (slack : (∑ x ∈ R, (F.neighborFinset x ∩ C).card) + h + t + B = m + 2 + 2*q)
    (T : Finset (Fin 23)) (tr : T ⊆ R)
    (ti : ∀ x ∈ T, ∀ y ∈ T, ¬ F.Adj x y) :
    2 * (∑ x ∈ T, (F.neighborFinset x ∩ R).card) ≤
      B + (∑ x ∈ T, (F.neighborFinset x ∩ C).card) := by
  have ds : Disjoint P (R \ T) := dis.mono_right sdiff_subset
  have no : (∑ x ∈ P, (F.neighborFinset x ∩ (R \ T)).card) = 0 := by
    refine sum_eq_zero fun x hx => card_eq_zero.mpr ?_
    refine eq_empty_iff_forall_notMem.mpr fun y hy => ?_
    exact blank x hx y (mem_sdiff.mp (mem_inter.mp hy).2).1
      ((F.mem_neighborFinset x y).mp (mem_inter.mp hy).1)
  have cut := inner_limit F C m t bound (P ∪ (R \ T))
    (union_subset pc (Subset.trans sdiff_subset rc))
  rw [inside_join F _ _ ds,one,no,sum_union ds,weight] at cut
  have split := sum_sdiff tr (f := fun z => (F.neighborFinset z ∩ C).card)
  have localSum := sum_sdiff tr (f := fun z => (F.neighborFinset z ∩ R).card)
  have left := outside_mass F R T tr
  rw [inside_zero F T ti,edges] at left
  omega

lemma residual_squares (F : SimpleGraph (Fin 23)) [DecidableRel F.Adj]
    (tf : F.CliqueFree 3)
    (C R : Finset (Fin 23)) (rc : R ⊆ C) (q h B : ℕ)
    (edges : (∑ x ∈ R, (F.neighborFinset x ∩ R).card) = 2*q)
    (cap : ∀ x ∈ C, ∀ y ∈ C, F.Adj x y →
      (F.neighborFinset x ∩ C).card + (F.neighborFinset y ∩ C).card ≤ h)
    (gain : ∀ T : Finset (Fin 23), T ⊆ R →
      (∀ x ∈ T, ∀ y ∈ T, ¬ F.Adj x y) →
      2 * (∑ x ∈ T, (F.neighborFinset x ∩ R).card) ≤
        B + (∑ x ∈ T, (F.neighborFinset x ∩ C).card)) :
    2 * (∑ v ∈ R, (F.neighborFinset v ∩ R).card * (F.neighborFinset v ∩ R).card) ≤
      q*h + R.card*B := by
  have ave := sum_endpoint F R ∅ (empty_subset _) q h 0
    (fun x => (F.neighborFinset x ∩ C).card) edges (by
      intro x hx y hy e
      have := cap x (rc hx) y (rc hy) e
      simp only [add_zero]
      exact this.trans (Nat.le_add_right _ _))
  rw [sum_empty] at ave
  have z := sum_le_sum (s := R) (fun v _ => gain (F.neighborFinset v ∩ R) inter_subset_right
    (fun x hx y hy => independent_neighbors F tf v x (mem_inter.mp hx).1 y (mem_inter.mp hy).1))
  rw [← mul_sum,sum_add_distrib,sum_const,smul_eq_mul,sum_neighbor_weight,sum_neighbor_weight] at z
  omega

lemma edge_data (F : SimpleGraph (Fin 23)) [DecidableRel F.Adj]
    (tf : F.CliqueFree 3)
    (C : Finset (Fin 23)) (m t : ℕ)
    (mass : (∑ x ∈ C, (F.neighborFinset x ∩ C).card) = 2*m)
    (bound : ∀ S : Finset (Fin 23), S ⊆ C →
      (∑ x ∈ S, (F.neighborFinset x ∩ (C \ S)).card) + t ≤ m)
    (x y : Fin 23) (hx : x ∈ C) (hy : y ∈ C) (xy : F.Adj x y)
    (h : ℕ) (hg : (F.neighborFinset x ∩ C).card + (F.neighborFinset y ∩ C).card = h) :
    ∃ (R : Finset (Fin 23)) (q r B : ℕ),
      R ⊆ C ∧ R.card + h = C.card ∧
      (∑ v ∈ R, (F.neighborFinset v ∩ R).card) = 2*q ∧
      (∀ S : Finset (Fin 23), S ⊆ R →
        (∑ v ∈ S, (F.neighborFinset v ∩ (R \ S)).card) + r ≤ q) ∧
      (∑ v ∈ R, (F.neighborFinset v ∩ C).card) +
        ((∑ v ∈ F.neighborFinset x ∩ C, (F.neighborFinset v ∩ C).card) +
         (∑ v ∈ F.neighborFinset y ∩ C, (F.neighborFinset v ∩ C).card)) = 2*m ∧
      (∑ v ∈ R, (F.neighborFinset v ∩ C).card) + h + t + B = m + 2 + 2*q ∧
      3*t + h + B ≤ m + 2 + 2*r ∧ 2*t + q + h ≤ m + 1 + 2*r ∧
      ∀ T : Finset (Fin 23), T ⊆ R →
        (∀ i ∈ T, ∀ j ∈ T, ¬ F.Adj i j) →
        2 * (∑ v ∈ T, (F.neighborFinset v ∩ R).card) ≤
          B + (∑ v ∈ T, (F.neighborFinset v ∩ C).card) := by
  let X := F.neighborFinset x ∩ C
  let Y := F.neighborFinset y ∩ C
  let R := C \ (X ∪ Y)
  have dis : Disjoint X Y := (disj_edge F tf xy).mono inter_subset_left inter_subset_left
  have sub : X ∪ Y ⊆ C := union_subset inter_subset_right inter_subset_right
  have size := card_sdiff_add_card_eq_card sub
  rw [card_union_of_disjoint dis] at size
  have tot := sum_sdiff sub (f := fun z => (F.neighborFinset z ∩ C).card)
  rw [sum_union dis,mass] at tot
  obtain ⟨q,massR⟩ := even_mass F R
  obtain ⟨r,lim,S,sr,win⟩ := max_cut_on F R q massR
  have cut := residual_cuts F C m t mass bound X Y R sub dis
    (fun u hu v hv => independent_neighbors F tf x u (mem_inter.mp hu).1 v (mem_inter.mp hv).1)
    (fun u hu v hv => independent_neighbors F tf y u (mem_inter.mp hu).1 v (mem_inter.mp hv).1)
    rfl S sr
  obtain ⟨first,second⟩ := endpoints F C m t mass bound x y hx hy xy (X ∪ Y) R rfl rfl h q hg massR
  obtain ⟨B,hB⟩ := Nat.exists_eq_add_of_le first
  refine ⟨R,q,r,B,sdiff_subset,?_,massR,lim,tot,hB.symm,by omega,by omega,?_⟩
  · rw [← hg]; exact size
  have pc : ({x,y} : Finset (Fin 23)) ⊆ C := insert_subset hx (singleton_subset_iff.mpr hy)
  have pr : Disjoint ({x,y} : Finset (Fin 23)) R := by
    refine disjoint_left.mpr fun w hw hr => (mem_sdiff.mp hr).2 ?_
    simp only [mem_insert,mem_singleton] at hw
    rcases hw with rfl|rfl
    · exact mem_union_right _ (mem_inter.mpr ⟨(F.mem_neighborFinset _ _).mpr xy.symm,hx⟩)
    · exact mem_union_left _ (mem_inter.mpr ⟨(F.mem_neighborFinset _ _).mpr xy,hy⟩)
  have blank (w) (hw : w ∈ ({x,y} : Finset (Fin 23))) (v) (hv : v ∈ R)
      (e : F.Adj w v) : False := by
    refine (mem_sdiff.mp hv).2 ?_
    have mem := mem_inter.mpr ⟨(F.mem_neighborFinset _ _).mpr e,(mem_sdiff.mp hv).1⟩
    simp only [mem_insert,mem_singleton] at hw
    rcases hw with rfl|rfl
    · exact mem_union_left _ mem
    · exact mem_union_right _ mem
  have ne := xy.ne
  refine move_residual F C m t bound {x,y} R pc sdiff_subset pr blank ?_ h q B ?_ massR hB.symm
  · exact pair_inside F x y xy
  · rwa [sum_insert (by simpa using ne : x ∉ ({y} : Finset (Fin 23))),sum_singleton]

lemma descend_edge (F : SimpleGraph (Fin 23)) [DecidableRel F.Adj]
    (tf : F.CliqueFree 3)
    (C : Finset (Fin 23)) (m t : ℕ) (pos : 0 < m)
    (mass : (∑ x ∈ C, (F.neighborFinset x ∩ C).card) = 2*m)
    (bound : ∀ S : Finset (Fin 23), S ⊆ C →
      (∑ x ∈ S, (F.neighborFinset x ∩ (C \ S)).card) + t ≤ m) :
    ∃ (R : Finset (Fin 23)) (h q r : ℕ),
      R.card + h = C.card ∧ 2 ≤ h ∧ 4*m ≤ C.card*h ∧
      (∑ x ∈ R, (F.neighborFinset x ∩ R).card) = 2*q ∧
      (∀ S : Finset (Fin 23), S ⊆ R →
        (∑ x ∈ S, (F.neighborFinset x ∩ (R \ S)).card) + r ≤ q) ∧
      3*t + h ≤ m + 2 + 2*r ∧ 2*t + q + h ≤ m + 1 + 2*r := by
  obtain ⟨x,hx,y,hy,xy,h,hg,peak,_⟩ := optimal_pair F C m pos mass
  obtain ⟨R,q,r,B,_,size,massR,lim,_,_,first,last,_⟩ :=
    edge_data F tf C m t mass bound x y hx hy xy h hg
  have one := card_pos.mpr (show (F.neighborFinset x ∩ C).Nonempty from
    ⟨y,mem_inter.mpr ⟨(F.mem_neighborFinset x y).mpr xy,hy⟩⟩)
  have two := card_pos.mpr (show (F.neighborFinset y ∩ C).Nonempty from
    ⟨x,mem_inter.mpr ⟨(F.mem_neighborFinset y x).mpr xy.symm,hx⟩⟩)
  exact ⟨R,h,q,r,size,by omega,peak,massR,lim,by omega,last⟩

lemma half_edges (F : SimpleGraph (Fin 23)) [DecidableRel F.Adj]
    (tf : F.CliqueFree 3)
    (C : Finset (Fin 23)) (m t : ℕ)
    (mass : (∑ x ∈ C, (F.neighborFinset x ∩ C).card) = 2*m)
    (bound : ∀ S : Finset (Fin 23), S ⊆ C →
      (∑ x ∈ S, (F.neighborFinset x ∩ (C \ S)).card) + t ≤ m) :
    2*t ≤ m := by
  generalize eq : C.card = n
  induction n using Nat.strong_induction_on generalizing C m t with
  | h n ih =>
    by_cases zero : m = 0
    · have := bound ∅ (empty_subset _)
      omega
    obtain ⟨R,h,q,r,sz,hh,_,massR,lim,_,last⟩ :=
      descend_edge F tf C m t (Nat.pos_of_ne_zero zero) mass bound
    have := ih R.card (by omega) R q r massR lim rfl
    omega

lemma margin_positive (F : SimpleGraph (Fin 23)) [DecidableRel F.Adj]
    (tf : F.CliqueFree 3)
    (C : Finset (Fin 23)) (m t : ℕ) (pos : 0 < m)
    (mass : (∑ x ∈ C, (F.neighborFinset x ∩ C).card) = 2*m)
    (bound : ∀ S : Finset (Fin 23), S ⊆ C →
      (∑ x ∈ S, (F.neighborFinset x ∩ (C \ S)).card) + t ≤ m)
    (n : ℕ) (size : C.card ≤ n) :
    2*t < m ∧ 4*m ≤ n*(m+1-2*t) := by
  obtain ⟨R,h,q,r,_,hh,peak,massR,lim,_,last⟩ :=
    descend_edge F tf C m t pos mass bound
  have := half_edges F tf R q r massR lim
  exact ⟨by omega,peak.trans (Nat.mul_le_mul size (by omega))⟩

lemma margin_eight (F : SimpleGraph (Fin 23)) [DecidableRel F.Adj]
    (tf : F.CliqueFree 3)
    (C : Finset (Fin 23)) (m t : ℕ)
    (mass : (∑ x ∈ C, (F.neighborFinset x ∩ C).card) = 2*m)
    (bound : ∀ S : Finset (Fin 23), S ⊆ C →
      (∑ x ∈ S, (F.neighborFinset x ∩ (C \ S)).card) + t ≤ m)
    (size : C.card ≤ 13) (small : m ≤ 2*t+8) : t ≤ 5 := by
  by_contra! high
  have := half_edges F tf C m t mass bound
  obtain ⟨R,h,q,r,sz,hh,av,massR,lim,first,last⟩ :=
    descend_edge F tf C m t (by omega) mass bound
  have peak := av.trans (Nat.mul_le_mul_right h size)
  have := half_edges F tf R q r massR lim
  have pos : 0 < q := by omega
  have lt := (margin_positive F tf R q r pos massR lim R.card le_rfl).1
  have narrow := (margin_positive F tf R q r pos massR lim 7 (by omega)).2
  have hs : 6 ≤ h := by omega
  by_cases six : h = 6
  · have : m ≤ 19 := by omega
    omega
  have : 2 ≤ r := by omega
  have : q ≤ 2*r + 2 := by omega
  omega

lemma at_least_fifty_nine (F : SimpleGraph (Fin 23)) [DecidableRel F.Adj]
    (tf : F.CliqueFree 3)
    (bad : ∀ S : Finset (Fin 23),
      (∑ x ∈ S, (F.neighborFinset x ∩ Sᶜ).card) + 20 ≤ F.edgeFinset.card) :
    59 ≤ F.edgeFinset.card := by
  have mass : (∑ x ∈ (univ : Finset (Fin 23)), (F.neighborFinset x ∩ univ).card) =
      2 * F.edgeFinset.card := by
    simp only [inter_univ,card_neighborFinset_eq_degree,sum_degrees_eq_twice_card_edges]
  have bound (S : Finset (Fin 23)) (_ : S ⊆ univ) :
      (∑ x ∈ S, (F.neighborFinset x ∩ (univ \ S)).card) + 20 ≤ F.edgeFinset.card := by
    exact bad S
  by_contra! small
  have := bad ∅
  obtain ⟨R,h,q,r,sz,hh,peak,massR,lim,first,last⟩ :=
    descend_edge F tf univ F.edgeFinset.card 20 (by omega) mass bound
  rw [card_univ,Fintype.card_fin] at sz peak
  have := half_edges F tf R q r massR lim
  have narrow := (margin_positive F tf R q r (by omega) massR lim 14 (by omega)).2
  have := margin_eight F tf R q r massR lim (by omega) (by omega)
  omega

lemma margin_seven (F : SimpleGraph (Fin 23)) [DecidableRel F.Adj]
    (tf : F.CliqueFree 3)
    (C : Finset (Fin 23)) (m t : ℕ)
    (mass : (∑ x ∈ C, (F.neighborFinset x ∩ C).card) = 2*m)
    (bound : ∀ S : Finset (Fin 23), S ⊆ C →
      (∑ x ∈ S, (F.neighborFinset x ∩ (C \ S)).card) + t ≤ m)
    (size : C.card ≤ 12) (small : m ≤ 2*t+6 ∨ C.card ≤ 11 ∧ m ≤ 2*t+7) : t ≤ 4 := by
  by_contra! high
  have := half_edges F tf C m t mass bound
  obtain ⟨R,h,q,r,sz,hh,av,massR,lim,first,last⟩ :=
    descend_edge F tf C m t (by omega) mass bound
  have peak := av.trans (Nat.mul_le_mul_right h size)
  have := half_edges F tf R q r massR lim
  have hs : 5 ≤ h := by omega
  have thin : m ≤ 2*t+h := by
    rcases small with small | ⟨smaller,small⟩
    · by_cases eq : h = 5 <;> omega
    · have := av.trans (Nat.mul_le_mul_right h smaller)
      by_cases eq : h ≤ 6
      · have : m ≤ 16 := by omega
        by_cases f : h = 5 <;> omega
      omega
  have : 2 ≤ r := by omega
  have : q ≤ 2*r+1 := by omega
  have narrow := (margin_positive F tf R q r (by omega) massR lim 7 (by omega)).2
  omega

lemma gain_set (F : SimpleGraph (Fin 23))
    (R : Finset (Fin 23)) (d k : Fin 23 → ℕ) (B : ℕ) (small : B ≤ 1)
    (gain : ∀ T : Finset (Fin 23), T ⊆ R →
      (∀ x ∈ T, ∀ y ∈ T, ¬ F.Adj x y) →
      2 * (∑ x ∈ T, k x) ≤ B + (∑ x ∈ T, d x))
    (P : Finset (Fin 23)) (ep : P = R.filter fun v => d v < 2*k v) :
    (∀ x ∈ P, ∀ y ∈ P, x ≠ y → F.Adj x y) ∧
    (∀ x ∈ R, 2*k x ≤ d x + (if x ∈ P then B else 0)) := by
  constructor
  · intro x hx y hy ne
    rw [ep,mem_filter] at hx hy
    by_contra miss
    have both : ({x,y} : Finset (Fin 23)) ⊆ R :=
      insert_subset hx.1 (singleton_subset_iff.mpr hy.1)
    have free : ∀ i ∈ ({x,y} : Finset (Fin 23)), ∀ j ∈ ({x,y} : Finset (Fin 23)), ¬ F.Adj i j := by
      intro i hi j hj
      simp only [mem_insert,mem_singleton] at hi hj
      rcases hi with rfl|rfl <;> rcases hj with rfl|rfl
      · exact F.loopless.irrefl _
      · exact miss
      · exact fun a => miss a.symm
      · exact F.loopless.irrefl _
    have c := gain _ both free
    simp only [sum_insert (by simpa using ne : x ∉ ({y} : Finset (Fin 23))),sum_singleton] at c
    omega
  · intro x hx
    have sg := gain {x} (singleton_subset_iff.mpr hx) (by simp)
    rw [sum_singleton,sum_singleton] at sg
    rw [ep]
    simp only [mem_filter,hx,true_and]
    split <;> omega

lemma gain_positive_weight (F : SimpleGraph (Fin 23))
    (tf : F.CliqueFree 3)
    (R : Finset (Fin 23)) (d k : Fin 23 → ℕ) (h B : ℕ) (small : B ≤ 1)
    (peak : ∀ x ∈ R, d x ≤ h)
    (cap : ∀ x ∈ R, ∀ y ∈ R, F.Adj x y → d x + d y ≤ h)
    (gain : ∀ T : Finset (Fin 23), T ⊆ R →
      (∀ x ∈ T, ∀ y ∈ T, ¬ F.Adj x y) →
      2 * (∑ x ∈ T, k x) ≤ B + (∑ x ∈ T, d x)) :
    (∑ v ∈ R, k v * (2*k v - d v)) ≤ (h+2)/2 := by
  let P := R.filter fun v => d v < 2*k v
  obtain ⟨cl,lim⟩ := gain_set F R d k B small gain P rfl
  have sub : P ⊆ R := filter_subset _ _
  have low (x : Fin 23) (hx : x ∈ P) : 2*k x ≤ d x + 1 := by
    have := lim x (sub hx)
    split at this <;> omega
  have sum : (∑ v ∈ P, k v) ≤ (h+2)/2 := by
    rcases lt_or_ge P.card 2 with sm | big
    · by_cases zero : P.card = 0
      · rw [card_eq_zero.mp zero,sum_empty]
        exact Nat.zero_le _
      obtain ⟨x,xe⟩ := card_eq_one.mp (show P.card = 1 by omega)
      have xp : x ∈ P := by rw [xe];simp
      rw [xe,sum_singleton]
      have := low x xp
      have := peak x (sub xp)
      omega
    obtain ⟨U,up,size⟩ := exists_subset_card_eq big
    obtain ⟨x,y,ne,eq⟩ := card_eq_two.mp size
    have xp := up (show x ∈ U by rw [eq];simp)
    have yp := up (show y ∈ U by rw [eq];simp)
    have xy := cl x xp y yp ne
    have both : P = {x,y} := by
      ext z
      simp only [mem_insert,mem_singleton]
      constructor
      · intro hz
        by_contra! no
        exact tf {z,x,y} (is3Clique_triple_iff.mpr ⟨cl z hz x xp no.1,cl z hz y yp no.2,xy⟩)
      · rintro (rfl|rfl) <;> assumption
    rw [both,sum_insert (by simpa using ne : x ∉ ({y} : Finset (Fin 23))),sum_singleton]
    have := cap x (sub xp) y (sub yp) xy
    have := low x xp
    have := low y yp
    omega
  have cover : (∑ v ∈ R, k v * (2*k v - d v)) ≤ ∑ v ∈ R, if v ∈ P then k v else 0 := by
    refine sum_le_sum fun v hv => ?_
    have z := lim v hv
    split_ifs at z ⊢
    · exact (Nat.mul_le_mul_left (k v) (show 2*k v - d v ≤ 1 by omega)).trans_eq (mul_one _)
    · rw [Nat.sub_eq_zero_of_le (by omega : 2*k v ≤ d v),mul_zero]
  rw [← sum_filter,filter_mem_eq_inter,inter_eq_right.mpr sub] at cover
  exact cover.trans sum

lemma square_gain (R : Finset (Fin 23)) (d k : Fin 23 → ℕ) :
    2 * (∑ v ∈ R, k v * k v) ≤
      (∑ v ∈ R, k v * d v) + (∑ v ∈ R, k v * (2*k v - d v)) := by
  rw [mul_sum,← sum_add_distrib]
  refine sum_le_sum fun v _ => ?_
  rw [← mul_add,mul_left_comm 2]
  have z : 2*k v ≤ d v + (2*k v - d v) := by omega
  exact Nat.mul_le_mul_left _ z

lemma gain_from_weight (F : SimpleGraph (Fin 23))
    (tf : F.CliqueFree 3)
    (R : Finset (Fin 23)) (d k : Fin 23 → ℕ) (h B : ℕ) (small : B ≤ 1)
    (peak : ∀ x ∈ R, d x ≤ h)
    (cap : ∀ x ∈ R, ∀ y ∈ R, F.Adj x y → d x + d y ≤ h)
    (gain : ∀ T : Finset (Fin 23), T ⊆ R →
      (∀ x ∈ T, ∀ y ∈ T, ¬ F.Adj x y) →
      2 * (∑ x ∈ T, k x) ≤ B + (∑ x ∈ T, d x)) :
    2 * (∑ v ∈ R, k v * k v) ≤ (∑ v ∈ R, k v * d v) + (h+2)/2 := by
  exact (square_gain R d k).trans (Nat.add_le_add_left
    (gain_positive_weight F tf R d k h B small peak cap gain) _)

/- At both exceptional sizes (nine and eleven vertices), an endpoint
   bound of six would leave exactly one vertex of degree two. -/
lemma almost_cubic (F : SimpleGraph (Fin 23)) [DecidableRel F.Adj]
    (C : Finset (Fin 23)) (m : ℕ) (size : 2*m + 1 = 3*C.card)
    (d : Fin 23 → ℕ) (ed : ∀ x, d x = (F.neighborFinset x ∩ C).card)
    (mass : (∑ x ∈ C, d x) = 2*m)
    (peak : ∀ x ∈ C, ∀ y ∈ C, F.Adj x y → d x + d y ≤ 6) :
    ∀ x ∈ C, d x ≤ 3 := by
  have ave : (∑ x ∈ C, d x * d x) ≤ m*6 := by
    have hm : (∑ v ∈ C, (F.neighborFinset v ∩ C).card) = 2*m := by
      simp only [← ed]; exact mass
    have a := sum_endpoint F C ∅ (empty_subset _) m 6 0 d hm (by
      intro i hi j hj e
      exact (peak i hi j hj e).trans (Nat.le_add_right _ _))
    simp only [← ed,sum_empty,add_zero,mul_zero] at a
    exact a
  intro x hx
  by_contra! h
  let T := F.neighborFinset x ∩ C
  have tc : T ⊆ C := inter_subset_right
  have sz : T.card = d x := (ed x).symm
  have neighbor : (∑ y ∈ T, d y) ≤ ∑ _y ∈ T, 2 := by
    refine sum_le_sum fun y hy => ?_
    have := peak x hx y (mem_inter.mp hy).2 ((F.mem_neighborFinset x y).mp (mem_inter.mp hy).1)
    omega
  rw [sum_const,smul_eq_mul] at neighbor
  have floor := degree_floor_split C T (C \ T) tc rfl d 2 3
  have total := sum_sdiff tc (f := d)
  have both := card_sdiff_add_card_eq_card tc
  omega

lemma almost_path (F : SimpleGraph (Fin 23)) [DecidableRel F.Adj]
    (C : Finset (Fin 23)) (m : ℕ) (size : 2*m + 1 = 3*C.card)
    (d : Fin 23 → ℕ) (ed : ∀ x, d x = (F.neighborFinset x ∩ C).card)
    (mass : (∑ x ∈ C, d x) = 2*m)
    (top : ∀ x ∈ C, d x ≤ 3) :
    ∃ y ∈ C, ∃ z ∈ C, F.Adj y z ∧ d y + d z = 6 ∧
      (∑ v ∈ F.neighborFinset y ∩ C, d v) + (∑ v ∈ F.neighborFinset z ∩ C, d v) ≤ 17 := by
  have tot : (∑ v ∈ C, (3-d v)) + (∑ v ∈ C, d v) = C.card*3 := by
    rw [← sum_add_distrib,← show (∑ _i ∈ C, 3) = C.card*3 by rw [sum_const,smul_eq_mul]]
    exact sum_congr rfl fun v hv => Nat.sub_add_cancel (top v hv)
  rw [mass] at tot
  obtain ⟨x,hx,miss⟩ := exists_ne_zero_of_sum_ne_zero (show (∑ v ∈ C, (3-d v)) ≠ 0 by omega)
  have low := single_le_sum (f := fun i => 3 - d i) (fun _ _ => Nat.zero_le _) hx
  have rest := sum_erase_add _ (fun i => 3 - d i) hx
  have other (y) (hy : y ∈ C) (ne : y ≠ x) : d y = 3 := by
    have := single_le_sum (f := fun i => 3 - d i) (fun _ _ => Nat.zero_le _)
      (mem_erase.mpr ⟨ne,hy⟩)
    have := top y hy
    omega
  have dx : (F.neighborFinset x ∩ C).card = 2 := by rw [← ed];omega
  obtain ⟨y,ym⟩ := card_pos.mp (show 0 < (F.neighborFinset x ∩ C).card by omega)
  have hy := (mem_inter.mp ym).2
  have xy := (F.mem_neighborFinset x y).mp (mem_inter.mp ym).1
  have dy := other y hy xy.ne.symm
  have mem : x ∈ F.neighborFinset y ∩ C :=
    mem_inter.mpr ⟨(F.mem_neighborFinset y x).mpr xy.symm,hx⟩
  have ny := card_erase_of_mem mem
  rw [← ed,dy] at ny
  obtain ⟨z,hz⟩ := card_pos.mp (show 0 < ((F.neighborFinset y ∩ C).erase x).card by omega)
  obtain ⟨zx,zm⟩ := mem_erase.mp hz
  have zc := (mem_inter.mp zm).2
  have dz := other z zc zx
  refine ⟨y,hy,z,zc,(F.mem_neighborFinset y z).mp (mem_inter.mp zm).1,by omega,?_⟩
  have a : (∑ v ∈ (F.neighborFinset y ∩ C).erase x, d v) ≤
      ∑ _v ∈ (F.neighborFinset y ∩ C).erase x, 3 :=
    sum_le_sum fun v hv => top v (mem_inter.mp (mem_erase.mp hv).2).2
  have b : (∑ v ∈ F.neighborFinset z ∩ C, d v) ≤ ∑ _v ∈ F.neighborFinset z ∩ C, 3 :=
    sum_le_sum fun v hv => top v (mem_inter.mp hv).2
  rw [sum_const,smul_eq_mul,ny] at a
  rw [sum_const,smul_eq_mul,← ed,dz] at b
  have := sum_erase_add _ d mem
  omega

lemma eleven_six (F : SimpleGraph (Fin 23)) [DecidableRel F.Adj]
    (tf : F.CliqueFree 3)
    (C : Finset (Fin 23)) (size : C.card = 11)
    (mass : (∑ x ∈ C, (F.neighborFinset x ∩ C).card) = 2*16)
    (bound : ∀ S : Finset (Fin 23), S ⊆ C →
      (∑ x ∈ S, (F.neighborFinset x ∩ (C \ S)).card) + 4 ≤ 16)
    (cap : ∀ x ∈ C, ∀ y ∈ C, F.Adj x y →
      (F.neighborFinset x ∩ C).card + (F.neighborFinset y ∩ C).card ≤ 6) :
    False := by
  let d (v) := (F.neighborFinset v ∩ C).card
  have top := almost_cubic F C 16 (by omega) d (fun _ => rfl) mass cap
  obtain ⟨x,hx,y,hy,xy,hg,weight⟩ := almost_path F C 16 (by omega) d (fun _ => rfl) mass top
  obtain ⟨R,q,r,B,rc,sz,massR,lim,total,slack,_,last,_⟩ :=
    edge_data F tf C 16 4 mass bound x y hx hy xy 6 hg
  have sm : (∑ v ∈ R, d v) ≤ ∑ _v ∈ R, 3 := sum_le_sum fun v hv => top v (rc hv)
  rw [sum_const,smul_eq_mul] at sm
  dsimp only [d] at sm weight
  have ar := (margin_positive F tf R q r (by omega) massR lim 5 (by omega)).2
  omega

lemma eleven_margin (F : SimpleGraph (Fin 23)) [DecidableRel F.Adj]
    (tf : F.CliqueFree 3)
    (C : Finset (Fin 23)) (m t : ℕ)
    (mass : (∑ x ∈ C, (F.neighborFinset x ∩ C).card) = 2*m)
    (bound : ∀ S : Finset (Fin 23), S ⊆ C →
      (∑ x ∈ S, (F.neighborFinset x ∩ (C \ S)).card) + t ≤ m)
    (size : C.card ≤ 11) (large : 4 ≤ t) : 2*t+9 ≤ m := by
  by_contra! h
  have := half_edges F tf C m t mass bound
  obtain ⟨x,hx,y,hy,xy,H,hg,av,cap⟩ := optimal_pair F C m (by omega) mass
  obtain ⟨R,q,r,B,rc,sz,massR,lim,_,_,first,last,_⟩ :=
    edge_data F tf C m t mass bound x y hx hy xy H hg
  have peak := av.trans (Nat.mul_le_mul_right H size)
  have := half_edges F tf R q r massR lim
  have minH : 6 ≤ H := by
    by_contra! small
    have pos : 0 < q := by omega
    have lt := (margin_positive F tf R q r pos massR lim R.card le_rfl).1
    have five : H = 5 := by omega
    have odd := odd_edge_cap F C m t H mass bound (by omega) cap
    have low := sum_integer_floor C (fun v => (F.neighborFinset v ∩ C).card) 2
    rw [mass] at low
    rw [five] at odd
    omega
  have maxH : H ≤ 6 := by
    by_contra! big
    have := (margin_positive F tf R q r (by omega) massR lim 4 (by omega)).2
    omega
  have h6 : H = 6 := by omega
  obtain rfl := h6
  have pair : m = 16 ∧ t = 4 := by
    by_cases zero : q = 0
    · omega
    have := (margin_positive F tf R q r (by omega) massR lim 5 (by omega)).2
    omega
  obtain ⟨rfl,rfl⟩ := pair
  exact eleven_six F tf C (by omega) mass bound cap

lemma gain_arithmetic (m h s q r B V : ℕ)
    (low : 59 ≤ m) (av : 4*m ≤ 23*h) (odd : h = 11 → m ≤ 60) (size : s + h = 23)
    (first : 60 + h + B ≤ m + 2 + 2*r)
    (a : (s ≤ 12 ∧ 5 ≤ r) → 2*r+7 ≤ q)
    (b : (s ≤ 12 ∧ 6 ≤ r) → 2*r+9 ≤ q)
    (c : (s ≤ 11 ∧ 4 ≤ r) → 2*r+9 ≤ q)
    (f2 : 10*q ≤ V + 6*s) (f3 : 14*q ≤ V + 12*s)
    (g : 2*V ≤ q*h + s*B) (tight : B ≤ 1 → 2*V ≤ q*h + (h+2)/2) :
    64 ≤ m := by
  by_contra! small
  have large : 11 ≤ h := by omega
  by_cases eq : h = 11
  · have le := odd eq
    have twelve : s = 12 := by omega
    rw [eq,twelve] at g
    by_cases four : 6 ≤ r
    · have := b ⟨by omega,four⟩
      omega
    have := a (by omega)
    have win := tight (by omega)
    rw [eq] at win
    omega
  have narrow : s ≤ 11 := by omega
  have margin := c (by omega)
  have prune : 10*r + 45 ≤ 8*s := by
    have atS : s*B + 18*s ≤ s*(s+2*r) := by
      have e := Nat.mul_le_mul_left s (show B + 18 ≤ s + 2*r by omega)
      nlinarith
    have hq := congrArg (q * ·) size
    have ss := Nat.mul_le_mul_left s narrow
    have price := Nat.mul_le_mul_left (s+5) margin
    nlinarith
  have h12 : h = 12 := by omega
  have win := tight (by omega)
  rw [h12] at win
  omega

lemma gain_total (F : SimpleGraph (Fin 23)) [DecidableRel F.Adj]
    (tf : F.CliqueFree 3)
    (C : Finset (Fin 23)) (m : ℕ) (size : C.card = 23) (low : 59 ≤ m)
    (mass : (∑ x ∈ C, (F.neighborFinset x ∩ C).card) = 2*m)
    (bound : ∀ S : Finset (Fin 23), S ⊆ C →
      (∑ x ∈ S, (F.neighborFinset x ∩ (C \ S)).card) + 20 ≤ m) :
    64 ≤ m := by
  obtain ⟨x,hx,y,hy,xy,h,hg,av,cap⟩ := optimal_pair F C m (by omega) mass
  obtain ⟨R,q,r,B,rc,sz,massR,lim,_,_,first,_,gain⟩ :=
    edge_data F tf C m 20 mass bound x y hx hy xy h hg
  rw [size] at av sz
  let d (v) := (F.neighborFinset v ∩ C).card
  let k (v) := (F.neighborFinset v ∩ R).card
  have odd (e : h = 11) : m ≤ 60 := by
    have pair := odd_edge_cap F C m 20 h mass bound (by omega) cap
    have floor := sum_integer_floor C d 5
    dsimp only [d] at floor
    rw [mass,size] at floor
    rw [e] at pair
    omega
  have weak := residual_squares F tf C R rc q h B massR cap gain
  refine gain_arithmetic m h R.card q r B (∑ v ∈ R, k v * k v) low av odd sz first
    ?_ ?_ ?_ ?_ ?_ weak ?_
  · rintro ⟨le,rr⟩
    by_contra! no
    have := margin_seven F tf R q r massR lim le (Or.inl (by omega))
    omega
  · rintro ⟨le,rr⟩
    by_contra! no
    have := margin_eight F tf R q r massR lim (by omega) (by omega)
    omega
  · exact fun a => eleven_margin F tf R q r massR lim a.1 a.2
  · have f := sum_integer_floor R k 2
    have eq : (∑ v ∈ R, k v) = 2*q := massR
    rw [eq] at f
    omega
  · have f := sum_integer_floor R k 3
    have eq : (∑ v ∈ R, k v) = 2*q := massR
    rw [eq] at f
    omega
  · intro small
    have peak (v) (hv : v ∈ R) : d v ≤ h := by
      by_contra! big
      obtain ⟨w,hw⟩ := card_pos.mp
        (show 0 < (F.neighborFinset v ∩ C).card from lt_of_le_of_lt (Nat.zero_le h) big)
      have := cap v (rc hv) w (mem_inter.mp hw).2 ((F.mem_neighborFinset _ _).mp (mem_inter.mp hw).1)
      dsimp only [d] at big
      omega
    have strong := gain_from_weight F tf R d k h B small peak
      (fun i hi j hj => cap i (rc hi) j (rc hj)) gain
    have sum := sum_endpoint F R ∅ (empty_subset _) q h 0 d massR (by
      intro i hi j hj e
      exact (cap i (rc hi) j (rc hj) e).trans (Nat.le_add_right _ _))
    rw [sum_empty,mul_zero,add_zero,add_zero] at sum
    exact strong.trans (Nat.add_le_add_right sum _)

lemma at_least_sixty_four (F : SimpleGraph (Fin 23)) [DecidableRel F.Adj]
    (tf : F.CliqueFree 3)
    (bad : ∀ S : Finset (Fin 23),
      (∑ x ∈ S, (F.neighborFinset x ∩ Sᶜ).card) + 20 ≤ F.edgeFinset.card) :
    64 ≤ F.edgeFinset.card := by
  refine gain_total F tf univ F.edgeFinset.card (by simp) (at_least_fifty_nine F tf bad) ?_
    (fun S _ => bad S)
  simp only [inter_univ,card_neighborFinset_eq_degree,sum_degrees_eq_twice_card_edges]

/- Small induced subgraphs. In a bad cut problem of cost at least
   three, a vertex needs at least four non-neighbors other than itself. -/
lemma off_neighborhood (F : SimpleGraph (Fin 23)) [DecidableRel F.Adj]
    (tf : F.CliqueFree 3)
    (C : Finset (Fin 23)) (m t : ℕ)
    (mass : (∑ x ∈ C, (F.neighborFinset x ∩ C).card) = 2*m)
    (bound : ∀ S : Finset (Fin 23), S ⊆ C →
      (∑ x ∈ S, (F.neighborFinset x ∩ (C \ S)).card) + t ≤ m)
    (v : Fin 23) (hv : v ∈ C)
    (A B : Finset (Fin 23)) (an : A = F.neighborFinset v ∩ C)
    (be : B = (C \ A).erase v) :
    B.card + A.card + 1 = C.card ∧
    2*t ≤ (∑ x ∈ B, (F.neighborFinset x ∩ B).card) ∧
    (∑ x ∈ B, (F.neighborFinset x ∩ B).card) +
      2 * (∑ x ∈ A, (F.neighborFinset x ∩ C).card) = 2*m := by
  subst A B
  let A := F.neighborFinset v ∩ C
  have ac : A ⊆ C := inter_subset_right
  have mv : v ∈ C \ A :=
    mem_sdiff.mpr ⟨hv,fun a => F.notMem_neighborFinset_self _ (mem_inter.mp a).1⟩
  have eq : F.neighborFinset v ∩ (C \ A).erase v = ∅ := by
    refine eq_empty_iff_forall_notMem.mpr fun w hw => ?_
    obtain ⟨e,z⟩ := mem_inter.mp hw
    obtain ⟨wc,wa⟩ := mem_sdiff.mp (mem_erase.mp z).2
    exact wa (mem_inter.mpr ⟨e,wc⟩)
  have ds : Disjoint ({v} : Finset (Fin 23)) ((C \ A).erase v) :=
    disjoint_singleton_left.mpr (notMem_erase _ _)
  have iso := inside_join F {v} _ ds
  rw [inside_zero F {v} (by simp),sum_singleton,eq,card_empty,singleton_union,insert_erase mv] at iso
  have z := inside_zero F A
    (fun x hx y hy => independent_neighbors F tf v x (mem_inter.mp hx).1 y (mem_inter.mp hy).1)
  have inner := inside_join F A (C \ A)
    (disjoint_left.mpr fun _ a b => (mem_sdiff.mp b).2 a)
  rw [union_sdiff_of_subset ac,mass,z] at inner
  have side := split_inside F C A A ac
  have good := bound A ac
  have sz := card_sdiff_add_card_eq_card ac
  have rm := card_erase_add_one mv
  change ((C \ A).erase v).card + A.card + 1 = _ ∧
    2*t ≤ (∑ x ∈ (C \ A).erase v, (F.neighborFinset x ∩ (C \ A).erase v).card) ∧
    (∑ x ∈ (C \ A).erase v, (F.neighborFinset x ∩ (C \ A).erase v).card) +
      2 * (∑ x ∈ A, (F.neighborFinset x ∩ C).card) = _
  omega

lemma degree_on_nine (F : SimpleGraph (Fin 23)) [DecidableRel F.Adj]
    (tf : F.CliqueFree 3)
    (C : Finset (Fin 23)) (m t : ℕ)
    (mass : (∑ x ∈ C, (F.neighborFinset x ∩ C).card) = 2*m)
    (bound : ∀ S : Finset (Fin 23), S ⊆ C →
      (∑ x ∈ S, (F.neighborFinset x ∩ (C \ S)).card) + t ≤ m)
    (v : Fin 23) (hv : v ∈ C)
    (large : 3 ≤ t) :
    (F.neighborFinset v ∩ C).card + 5 ≤ C.card := by
  let A := F.neighborFinset v ∩ C
  let B := (C \ A).erase v
  obtain ⟨size,inner,_⟩ := off_neighborhood F tf C m t mass bound v hv A B rfl rfl
  have lo : 4 ≤ B.card := by
    by_contra! h
    have b : B.card ≤ 3 := by omega
    have := (double_mantel F tf B).trans (Nat.mul_le_mul b b)
    omega
  change A.card + 5 ≤ _
  omega

lemma tiny_zero (F : SimpleGraph (Fin 23)) [DecidableRel F.Adj]
    (tf : F.CliqueFree 3)
    (C : Finset (Fin 23)) (m t : ℕ)
    (mass : (∑ x ∈ C, (F.neighborFinset x ∩ C).card) = 2*m)
    (bound : ∀ S : Finset (Fin 23), S ⊆ C →
      (∑ x ∈ S, (F.neighborFinset x ∩ (C \ S)).card) + t ≤ m)
    (size : C.card ≤ 4) : t = 0 := by
  by_cases zero : m = 0
  · have := half_edges F tf C m t mass bound
    omega
  have := (margin_positive F tf C m t (by omega) mass bound 4 size).2
  omega

lemma tiny_residual (F : SimpleGraph (Fin 23)) [DecidableRel F.Adj]
    (tf : F.CliqueFree 3)
    (C : Finset (Fin 23)) (m t : ℕ)
    (mass : (∑ x ∈ C, (F.neighborFinset x ∩ C).card) = 2*m)
    (bound : ∀ S : Finset (Fin 23), S ⊆ C →
      (∑ x ∈ S, (F.neighborFinset x ∩ (C \ S)).card) + t ≤ m)
    (x y : Fin 23) (xy : F.Adj x y)
    (R : Finset (Fin 23)) (eq : R = C \ ((F.neighborFinset x ∩ C) ∪ (F.neighborFinset y ∩ C)))
    (size : R.card ≤ 4) :
    2*t + (∑ v ∈ R, (F.neighborFinset v ∩ R).card) ≤
      ∑ v ∈ R, (F.neighborFinset v ∩ C).card := by
  obtain ⟨q,massR⟩ := even_mass F R
  obtain ⟨r,lim,S,sr,win⟩ := max_cut_on F R q massR
  have zero := tiny_zero F tf R q r massR lim size
  have a := residual_cuts F C m t mass bound _ _ R
    (union_subset inter_subset_right inter_subset_right)
    ((disj_edge F tf xy).mono inter_subset_left inter_subset_left)
    (fun i hi j hj => independent_neighbors F tf x i (mem_inter.mp hi).1 j (mem_inter.mp hj).1)
    (fun i hi j hj => independent_neighbors F tf y i (mem_inter.mp hi).1 j (mem_inter.mp hj).1)
    eq S sr
  omega

lemma residual_pair (F : SimpleGraph (Fin 23)) [DecidableRel F.Adj]
    (tf : F.CliqueFree 3)
    (C : Finset (Fin 23)) (m t : ℕ)
    (mass : (∑ x ∈ C, (F.neighborFinset x ∩ C).card) = 2*m)
    (bound : ∀ S : Finset (Fin 23), S ⊆ C →
      (∑ x ∈ S, (F.neighborFinset x ∩ (C \ S)).card) + t ≤ m)
    (large : 3 ≤ t) (size : C.card ≤ 9)
    (x y : Fin 23) (hx : x ∈ C) (hy : y ∈ C) (xy : F.Adj x y)
    (R : Finset (Fin 23)) (eq : R = C \ ((F.neighborFinset x ∩ C) ∪ (F.neighborFinset y ∩ C)))
    (small : R.card ≤ 2) :
    R.card = 2 ∧ ∀ i ∈ R, ∀ j ∈ R, ¬ F.Adj i j := by
  have rc : R ⊆ C := by rw [eq]; exact sdiff_subset
  have low := tiny_residual F tf C m t mass bound x y xy R eq (by omega)
  have cap : (∑ v ∈ R, (F.neighborFinset v ∩ C).card) ≤ ∑ _v ∈ R, 4 := by
    refine sum_le_sum fun v hv => ?_
    have := degree_on_nine F tf C m t mass bound v (rc hv) large
    omega
  rw [sum_const,smul_eq_mul] at cap
  have two : R.card = 2 := by omega
  refine ⟨two,?_⟩
  intro i hi j hj ij
  have sub (v) (hv : v ∈ R) : F.neighborFinset v ∩ C ⊆ C \ {x,y} := by
    intro w hw
    have e := (F.mem_neighborFinset v w).mp (mem_inter.mp hw).1
    refine mem_sdiff.mpr ⟨(mem_inter.mp hw).2,?_⟩
    intro inP
    have vc := rc hv
    rw [eq] at hv
    refine (mem_sdiff.mp hv).2 ?_
    simp only [mem_insert,mem_singleton] at inP
    rcases inP with rfl|rfl
    · exact mem_union_left _ (mem_inter.mpr ⟨(F.mem_neighborFinset _ v).mpr e.symm,vc⟩)
    · exact mem_union_right _ (mem_inter.mpr ⟨(F.mem_neighborFinset _ v).mpr e.symm,vc⟩)
  have union := card_le_card (union_subset (sub i hi) (sub j hj))
  have pc : ({x,y} : Finset (Fin 23)) ⊆ C := insert_subset hx (singleton_subset_iff.mpr hy)
  have ds : Disjoint (F.neighborFinset i ∩ C) (F.neighborFinset j ∩ C) :=
    (disj_edge F tf ij).mono inter_subset_left inter_subset_left
  rw [card_union_of_disjoint ds,card_sdiff_of_subset pc,card_pair xy.ne] at union
  have pair : ({i,j} : Finset (Fin 23)) = R :=
    eq_of_subset_of_card_le (insert_subset hi (singleton_subset_iff.mpr hj))
      (by rw [card_pair ij.ne,two])
  have one : 2 ≤ ∑ v ∈ R, (F.neighborFinset v ∩ R).card := by
    rw [← pair]
    exact (pair_inside F i j ij).ge
  have tot : (∑ v ∈ R, (F.neighborFinset v ∩ C).card) =
      (F.neighborFinset i ∩ C).card + (F.neighborFinset j ∩ C).card := by
    rw [← pair,sum_insert (by simpa using ij.ne : i ∉ ({j} : Finset (Fin 23))),sum_singleton]
  omega

lemma nine_six (F : SimpleGraph (Fin 23)) [DecidableRel F.Adj]
    (tf : F.CliqueFree 3)
    (C : Finset (Fin 23)) (size : C.card = 9)
    (mass : (∑ x ∈ C, (F.neighborFinset x ∩ C).card) = 2*13)
    (bound : ∀ S : Finset (Fin 23), S ⊆ C →
      (∑ x ∈ S, (F.neighborFinset x ∩ (C \ S)).card) + 3 ≤ 13)
    (cap : ∀ x ∈ C, ∀ y ∈ C, F.Adj x y →
      (F.neighborFinset x ∩ C).card + (F.neighborFinset y ∩ C).card ≤ 6) :
    False := by
  let d (v) := (F.neighborFinset v ∩ C).card
  have top := almost_cubic F C 13 (by omega) d (fun _ => rfl) mass cap
  obtain ⟨x,hx,y,hy,xy,hg,weight⟩ := almost_path F C 13 (by omega) d (fun _ => rfl) mass top
  obtain ⟨R,q,r,B,rc,sz,massR,lim,total,slack,first,_,_⟩ :=
    edge_data F tf C 13 3 mass bound x y hx hy xy 6 hg
  have sm : (∑ v ∈ R, d v) ≤ ∑ _v ∈ R, 3 := sum_le_sum fun v hv => top v (rc hv)
  rw [sum_const,smul_eq_mul] at sm
  dsimp only [d] at sm weight
  have := tiny_zero F tf R q r massR lim (by omega)
  have := double_mantel F tf R
  rw [massR,show R.card = 3 by omega] at this
  omega

/- A bipartite graph on four vertices with at least three edges
   has only one bipartition, up to reversing its sides. -/
lemma four_sides (F : SimpleGraph (Fin 23)) [DecidableRel F.Adj]
    (B U V : Finset (Fin 23)) (ub : U ⊆ B) (ve : V = B \ U)
    (us : U.card = 2) (vs : V.card = 2)
    (iu : ∀ i ∈ U, ∀ j ∈ U, ¬ F.Adj i j)
    (iv : ∀ i ∈ V, ∀ j ∈ V, ¬ F.Adj i j)
    (many : 6 ≤ ∑ v ∈ B, (F.neighborFinset v ∩ B).card)
    (K : Finset (Fin 23)) (kb : K ⊆ B) (ks : K.card = 2)
    (ik : ∀ i ∈ K, ∀ j ∈ K, ¬ F.Adj i j)
    (it : ∀ i ∈ B \ K, ∀ j ∈ B \ K, ¬ F.Adj i j)
    (a : Fin 23) (au : a ∈ U) (ak : a ∈ K)
    (b : Fin 23) (bv : b ∈ V) (bk : b ∈ K) : False := by
  have vb : V ⊆ B := by rw [ve]; exact sdiff_subset
  have ue : U = B \ V := by
    ext z
    have := @ub z
    simp only [ve,mem_sdiff]
    tauto
  have low (P : Finset (Fin 23)) (p : Fin 23) (hp : p ∈ P) (pk : p ∈ K)
      (sz : P.card = 2) (z : Fin 23) (zk : z ∈ K) (sub : F.neighborFinset z ∩ B ⊆ P) :
      (F.neighborFinset z ∩ B).card ≤ 1 := by
    have sub' : F.neighborFinset z ∩ B ⊆ P.erase p := by
      intro i hi
      refine mem_erase.mpr ⟨?_,sub hi⟩
      rintro rfl
      exact ik z zk i pk ((F.mem_neighborFinset z i).mp (mem_inter.mp hi).1)
    have := card_le_card sub'
    rw [card_erase_of_mem hp,sz] at this
    exact this
  have small : (∑ z ∈ K, (F.neighborFinset z ∩ B).card) ≤ ∑ _z ∈ K, 1 := by
    refine sum_le_sum fun z zk => ?_
    by_cases zu : z ∈ U
    · apply low V b bv bk vs z zk
      rw [(column_split F B U V ub ve iu).2.1 z zu]
      exact inter_subset_right
    have zv : z ∈ V := by rw [ve]; exact mem_sdiff.mpr ⟨kb zk,zu⟩
    apply low U a au ak us z zk
    rw [(column_split F B V U vb ue iv).2.1 z zv]
    exact inter_subset_right
  have join := sum_sdiff kb (f := fun z => (F.neighborFinset z ∩ B).card)
  have cut := (column_split F B K _ kb rfl ik).1
  have split := split_inside F B (B \ K) K kb
  rw [inside_zero F _ it] at split
  rw [sum_const,smul_eq_mul,ks] at small
  omega

lemma extend_sides (F : SimpleGraph (Fin 23)) [DecidableRel F.Adj]
    (C : Finset (Fin 23)) (m t : ℕ)
    (mass : (∑ x ∈ C, (F.neighborFinset x ∩ C).card) = 2*m)
    (bound : ∀ S : Finset (Fin 23), S ⊆ C →
      (∑ x ∈ S, (F.neighborFinset x ∩ (C \ S)).card) + t ≤ m)
    (x : Fin 23) (hx : x ∈ C)
    (A B U V : Finset (Fin 23))
    (ac : A ⊆ C) (xa : x ∉ A) (be : B = (C \ A).erase x)
    (ub : U ⊆ B) (ve : V = B \ U)
    (ia : ∀ i ∈ A, ∀ j ∈ A, ¬ F.Adj i j)
    (iu : ∀ i ∈ U, ∀ j ∈ U, ¬ F.Adj i j)
    (iv : ∀ i ∈ V, ∀ j ∈ V, ¬ F.Adj i j)
    (same : ∀ i ∈ A, ∀ a ∈ U, F.Adj i a → ∀ b ∈ V, ¬ F.Adj i b) :
    2*t ≤ (F.neighborFinset x ∩ C).card := by
  let L := A.filter fun i => ∃ a ∈ U, F.Adj i a
  let d (v) := (F.neighborFinset v ∩ C).card
  have la : L ⊆ A := filter_subset _ _
  have vb : V ⊆ B := by rw [ve]; exact sdiff_subset
  have cost (P Q : Finset (Fin 23)) (pa : P ⊆ A) (qb : Q ⊆ B)
      (iq : ∀ i ∈ Q, ∀ j ∈ Q, ¬ F.Adj i j)
      (none : ∀ i ∈ P, ∀ j ∈ Q, ¬ F.Adj i j) :
      (∑ i ∈ P, d i) + (∑ i ∈ Q, d i) + t ≤ m := by
    have ba : B ⊆ C \ A := by rw [be]; exact erase_subset _ _
    have sep : Disjoint P Q :=
      disjoint_left.mpr fun _ p q => (mem_sdiff.mp (ba (qb q))).2 (pa p)
    have z := inner_limit F C m t bound (P ∪ Q)
      (union_subset (pa.trans ac) (qb.trans (ba.trans sdiff_subset)))
    have pure : ∀ i ∈ P ∪ Q, ∀ j ∈ P ∪ Q, ¬ F.Adj i j := by
      intro i hi j hj
      rcases mem_union.mp hi with a|a <;> rcases mem_union.mp hj with b|b
      · exact ia _ (pa a) _ (pa b)
      · exact none i a j b
      · exact fun e => none j b i a e.symm
      · exact iq i a j b
    rw [inside_zero F _ pure,add_zero,sum_union sep] at z
    exact z
  have first := cost L V la vb iv (by
    intro i hi
    obtain ⟨a,au,ia'⟩ := (mem_filter.mp hi).2
    exact same i (la hi) a au ia')
  have second := cost (A \ L) U sdiff_subset ub iu (by
    intro i hi j hj e
    obtain ⟨a,n⟩ := mem_sdiff.mp hi
    exact n (mem_filter.mpr ⟨a,j,hj,e⟩))
  have a := sum_sdiff la (f := d)
  have b := sum_sdiff ub (f := d)
  rw [← ve] at b
  have c := sum_sdiff ac (f := d)
  have r := sum_erase_add _ d (mem_sdiff.mpr ⟨hx,xa⟩)
  rw [← be] at r
  change (∑ v ∈ C, d v) = 2*m at mass
  change 2*t ≤ d x
  omega

lemma nine_seven (F : SimpleGraph (Fin 23)) [DecidableRel F.Adj]
    (tf : F.CliqueFree 3)
    (C : Finset (Fin 23)) (m t : ℕ)
    (mass : (∑ x ∈ C, (F.neighborFinset x ∩ C).card) = 2*m)
    (bound : ∀ S : Finset (Fin 23), S ⊆ C →
      (∑ x ∈ S, (F.neighborFinset x ∩ (C \ S)).card) + t ≤ m)
    (large : 3 ≤ t) (size : C.card ≤ 9)
    (x y : Fin 23) (hx : x ∈ C) (hy : y ∈ C) (xy : F.Adj x y)
    (dx : (F.neighborFinset x ∩ C).card = 4)
    (dy : 3 ≤ (F.neighborFinset y ∩ C).card) : False := by
  let A := F.neighborFinset x ∩ C
  let B := (C \ A).erase x
  have ac : A ⊆ C := inter_subset_right
  have xa : x ∉ A := fun h => F.notMem_neighborFinset_self _ (mem_inter.mp h).1
  have ia : ∀ i ∈ A, ∀ j ∈ A, ¬ F.Adj i j := fun i hi j hj =>
    independent_neighbors F tf x i (mem_inter.mp hi).1 j (mem_inter.mp hj).1
  obtain ⟨len,low,_⟩ := off_neighborhood F tf C m t mass bound x hx A B rfl rfl
  change A.card = 4 at dx
  have full : C.card = 9 := by
    have := degree_on_nine F tf C m t mass bound x hx large
    change A.card + 5 ≤ _ at this
    omega
  have bs : B.card = 4 := by omega
  have rem (i : Fin 23) (hi : i ∈ A) (K : Finset (Fin 23))
      (ke : K = F.neighborFinset i ∩ B) :
      (B \ K).card + (F.neighborFinset i ∩ C).card + 4 = C.card ∧
        ((B \ K).card ≤ 2 →
          (B \ K).card = 2 ∧ ∀ u ∈ B \ K, ∀ v ∈ B \ K, ¬ F.Adj u v) := by
    have xi := (F.mem_neighborFinset x i).mp (mem_inter.mp hi).1
    have e : B \ K = C \ (A ∪ (F.neighborFinset i ∩ C)) := by
      ext z
      have avoid (h : z = x) : z ∈ F.neighborFinset i := h.symm ▸ (F.mem_neighborFinset i x).mpr xi.symm
      simp only [ke,B,mem_erase,mem_sdiff,mem_inter,mem_union]
      tauto
    have dis : Disjoint A (F.neighborFinset i ∩ C) :=
      (disj_edge F tf xi).mono inter_subset_left inter_subset_left
    have tot := card_sdiff_add_card_eq_card (union_subset ac
      (show F.neighborFinset i ∩ C ⊆ C from inter_subset_right))
    rw [← e,card_union_of_disjoint dis] at tot
    exact ⟨by omega,residual_pair F tf C m t mass bound large size x i hx (ac hi) xi _ e⟩
  let U := F.neighborFinset y ∩ B
  let V := B \ U
  have ub : U ⊆ B := inter_subset_right
  have iu : ∀ i ∈ U, ∀ j ∈ U, ¬ F.Adj i j := fun i hi j hj =>
    independent_neighbors F tf y i (mem_inter.mp hi).1 j (mem_inter.mp hj).1
  obtain ⟨cnt,data⟩ := rem y (mem_inter.mpr ⟨(F.mem_neighborFinset x y).mpr xy,hy⟩) U rfl
  obtain ⟨vs,iv⟩ := data (by omega)
  have us : U.card = 2 := by have := card_sdiff_add_card_eq_card ub; omega
  have same (i) (hi : i ∈ A) (a) (au : a ∈ U) (ia' : F.Adj i a)
      (b) (bv : b ∈ V) (ib : F.Adj i b) : False := by
    let K := F.neighborFinset i ∩ B
    have kb : K ⊆ B := inter_subset_right
    have ak : a ∈ K := mem_inter.mpr ⟨(F.mem_neighborFinset i a).mpr ia',ub au⟩
    have bk : b ∈ K := mem_inter.mpr ⟨(F.mem_neighborFinset i b).mpr ib,(mem_sdiff.mp bv).1⟩
    have ab : a ≠ b := fun h => (mem_sdiff.mp bv).2 (h ▸ au)
    have pair : ({a,b} : Finset (Fin 23)) ⊆ K := insert_subset ak (singleton_subset_iff.mpr bk)
    have minimum := card_le_card pair
    rw [card_pair ab] at minimum
    have diff := card_sdiff_add_card_eq_card kb
    obtain ⟨_,it⟩ := (rem i hi K rfl).2 (by omega)
    exact four_sides F B U V ub rfl us vs iu iv (by omega) K kb (by omega)
      (fun z hz w hw => independent_neighbors F tf i z (mem_inter.mp hz).1 w (mem_inter.mp hw).1)
      it a au ak b bv bk
  have := extend_sides F C m t mass bound x hx A B U V ac xa rfl ub rfl ia iu iv same
  change 2*t ≤ A.card at this
  omega

lemma seven_vertices (F : SimpleGraph (Fin 23)) [DecidableRel F.Adj]
    (tf : F.CliqueFree 3)
    (C : Finset (Fin 23)) (m t : ℕ)
    (mass : (∑ x ∈ C, (F.neighborFinset x ∩ C).card) = 2*m)
    (bound : ∀ S : Finset (Fin 23), S ⊆ C →
      (∑ x ∈ S, (F.neighborFinset x ∩ (C \ S)).card) + t ≤ m)
    (size : C.card ≤ 7) : t ≤ 1 := by
  by_contra! h
  have := half_edges F tf C m t mass bound
  obtain ⟨x,hx,y,hy,xy,H,hg,av,_⟩ := optimal_pair F C m (by omega) mass
  obtain ⟨R,q,r,B,rc,sz,massR,lim,_,slack,first,last,_⟩ :=
    edge_data F tf C m t mass bound x y hx hy xy H hg
  have peak := av.trans (Nat.mul_le_mul_right H size)
  have := half_edges F tf R q r massR lim
  have := tiny_zero F tf R q r massR lim (by omega)
  have top : (∑ z ∈ R, (F.neighborFinset z ∩ C).card) ≤ ∑ _z ∈ R, 3 := by
    refine sum_le_sum fun z hz => ?_
    let A := F.neighborFinset z ∩ C
    let W := (C \ A).erase z
    obtain ⟨len,low,_⟩ := off_neighborhood F tf C m t mass bound z (rc hz) A W rfl rfl
    change A.card ≤ 3
    by_contra! g
    have ws : W.card ≤ 2 := by omega
    have := (double_mantel F tf W).trans (Nat.mul_le_mul ws ws)
    omega
  rw [sum_const,smul_eq_mul] at top
  omega

lemma nine_vertices (F : SimpleGraph (Fin 23)) [DecidableRel F.Adj]
    (tf : F.CliqueFree 3)
    (C : Finset (Fin 23)) (m t : ℕ)
    (mass : (∑ x ∈ C, (F.neighborFinset x ∩ C).card) = 2*m)
    (bound : ∀ S : Finset (Fin 23), S ⊆ C →
      (∑ x ∈ S, (F.neighborFinset x ∩ (C \ S)).card) + t ≤ m)
    (size : C.card ≤ 9) : t ≤ 2 := by
  by_contra! h
  have := half_edges F tf C m t mass bound
  obtain ⟨x,hx,y,hy,xy,H,hg,av,cap⟩ := optimal_pair F C m (by omega) mass
  have small : H ≤ 6 := by
    by_contra! big
    have := degree_on_nine F tf C m t mass bound x hx h
    have := degree_on_nine F tf C m t mass bound y hy h
    by_cases four : (F.neighborFinset x ∩ C).card = 4
    · exact nine_seven F tf C m t mass bound h size x y hx hy xy four (by omega)
    exact nine_seven F tf C m t mass bound h size y x hy hx xy.symm (by omega) (by omega)
  obtain ⟨R,q,r,B,_,sz,massR,lim,_,_,first,last,_⟩ :=
    edge_data F tf C m t mass bound x y hx hy xy H hg
  have peak := av.trans (Nat.mul_le_mul_right H size)
  have := half_edges F tf R q r massR lim
  have big : 5 ≤ H := by
    by_contra! too
    have := (margin_positive F tf R q r (by omega) massR lim R.card le_rfl).1
    omega
  have := tiny_zero F tf R q r massR lim (by omega)
  obtain ⟨rfl,rfl,rfl⟩ : H = 6 ∧ m = 13 ∧ t = 3 := by omega
  exact nine_six F tf C (by omega) mass bound cap

lemma edge_threshold (F : SimpleGraph (Fin 23)) [DecidableRel F.Adj]
    (tf : F.CliqueFree 3)
    (bad : ∀ S : Finset (Fin 23),
      (∑ x ∈ S, (F.neighborFinset x ∩ Sᶜ).card) + 20 ≤ F.edgeFinset.card) :
    ∀ x y, F.Adj x y →
      (14 ≤ F.degree x + F.degree y → F.degree x + F.degree y + 54 ≤ F.edgeFinset.card) ∧
      (16 ≤ F.degree x + F.degree y → F.degree x + F.degree y + 56 ≤ F.edgeFinset.card) := by
  intro x y xy
  have mass : (∑ x ∈ univ, (F.neighborFinset x ∩ univ).card) = 2*F.edgeFinset.card := by
    simp only [inter_univ,card_neighborFinset_eq_degree,sum_degrees_eq_twice_card_edges]
  obtain ⟨R,q,r,B,_,sz,massR,lim,_,_,first,_,_⟩ :=
    edge_data F tf univ F.edgeFinset.card 20 mass (fun S _ => bad S)
      x y (mem_univ _) (mem_univ _) xy (F.degree x + F.degree y) (by simp)
  rw [card_univ,Fintype.card_fin] at sz
  constructor
  · intro l
    have := nine_vertices F tf R q r massR lim (by omega)
    omega
  · intro l
    have := seven_vertices F tf R q r massR lim (by omega)
    omega

lemma gain_independent (F : SimpleGraph (Fin 23)) [DecidableRel F.Adj]
    (bad : ∀ S : Finset (Fin 23),
      (∑ x ∈ S, (F.neighborFinset x ∩ Sᶜ).card) + 20 ≤ F.edgeFinset.card)
    (A : Finset (Fin 23)) (ai : ∀ i ∈ A, ∀ j ∈ A, ¬ F.Adj i j)
    (g : ℕ) (balance : (∑ p ∈ A, F.degree p) + (20+g) = F.edgeFinset.card)
    (T : Finset (Fin 23)) (sub : T ⊆ Aᶜ)
    (ti : ∀ i ∈ T, ∀ j ∈ T, ¬ F.Adj i j) :
    2 * (∑ v ∈ T, (F.neighborFinset v ∩ Aᶜ).card) ≤ g + ∑ v ∈ T, F.degree v := by
  have raw := choose_cost F A ai bad (20+g) balance T sub ti
  have upper : (∑ p ∈ A, min (F.neighborFinset p ∩ T).card
      (F.degree p - (F.neighborFinset p ∩ T).card)) ≤ ∑ p ∈ A, (F.neighborFinset p ∩ T).card :=
    sum_le_sum fun _ _ => min_le_left _ _
  rw [sum_flip F A T] at upper
  have both := split_inside F univ T A (subset_univ _)
  simp only [inter_univ,card_neighborFinset_eq_degree] at both
  change (∑ x ∈ T, (F.neighborFinset x ∩ A).card) +
    (∑ x ∈ T, (F.neighborFinset x ∩ Aᶜ).card) = _ at both
  omega

lemma degree_sum_for_side (F : SimpleGraph (Fin 23)) [DecidableRel F.Adj]
    (tf : F.CliqueFree 3)
    (bad : ∀ S : Finset (Fin 23),
      (∑ x ∈ S, (F.neighborFinset x ∩ Sᶜ).card) + 20 ≤ F.edgeFinset.card)
    (A : Finset (Fin 23)) (ai : ∀ i ∈ A, ∀ j ∈ A, ¬ F.Adj i j)
    (g : ℕ) (balance : (∑ p ∈ A, F.degree p) + (20+g) = F.edgeFinset.card)
    (H : ℕ) (cap : ∀ x y, F.Adj x y → F.degree x + F.degree y ≤ H) :
    (A.card = 11 → 14 ≤ H) ∧ (A.card = 10 → 13 ≤ H) := by
  have edges : (∑ v ∈ Aᶜ, (F.neighborFinset v ∩ Aᶜ).card) = 2*(20+g) := by
    have := inside_count F A ai
    omega
  have gain := gain_independent F bad A ai g balance
  have low := sum_integer_floor Aᶜ (fun v => (F.neighborFinset v ∩ Aᶜ).card) 3
  rw [edges] at low
  have sq := residual_squares F tf univ Aᶜ (subset_univ _) (20+g) H g edges
    (fun x _ y _ e => by simpa only [inter_univ,card_neighborFinset_eq_degree] using cap x y e)
    (by simpa only [inter_univ,card_neighborFinset_eq_degree] using gain)
  rw [Finset.card_compl,Fintype.card_fin] at low sq
  constructor
  · intro eleven
    by_contra! h
    have := Nat.mul_le_mul_left (20+g) (show H ≤ 13 by omega)
    rw [eleven] at low sq
    omega
  · intro ten
    by_contra! h
    have := Nat.mul_le_mul_left (20+g) (show H ≤ 12 by omega)
    rw [ten] at low sq
    omega

/- The mixed second moment counts all two-step walks starting
   outside the independent set. The centers save one full margin
   apiece in each of the two bounds below. -/
lemma sum_from (F : SimpleGraph (Fin 23)) [DecidableRel F.Adj]
    (C : Finset (Fin 23)) (w : Fin 23 → ℕ) :
    (∑ x ∈ C, ∑ y ∈ F.neighborFinset x, w y) =
      ∑ y, (F.neighborFinset y ∩ C).card * w y := by
  have eq (x) : (∑ y ∈ F.neighborFinset x, w y) = ∑ y ∈ F.neighborFinset x ∩ univ, w y := by
    rw [inter_univ]
  simp_rw [eq,inter_comm (F.neighborFinset _), ← filter_mem_eq_inter, sum_filter,
    card_filter, mem_neighborFinset, sum_mul]
  rw [sum_comm]
  refine sum_congr rfl fun y _ => sum_congr rfl fun x _ => ?_
  simp [adj_comm, ite_mul]

lemma weighted_side (F : SimpleGraph (Fin 23)) [DecidableRel F.Adj]
    (tf : F.CliqueFree 3)
    (bad : ∀ S : Finset (Fin 23),
      (∑ x ∈ S, (F.neighborFinset x ∩ Sᶜ).card) + 20 ≤ F.edgeFinset.card)
    (A : Finset (Fin 23)) (ai : ∀ i ∈ A, ∀ j ∈ A, ¬ F.Adj i j)
    (g : ℕ) (balance : (∑ p ∈ A, F.degree p) + (20+g) = F.edgeFinset.card)
    (Z : Finset (Fin 23)) (sub : Z ⊆ Aᶜ) (centers : ∀ z ∈ Z, F.neighborFinset z = A)
    (k : Fin 23 → ℕ) (ed : ∀ v, k v = (F.neighborFinset v ∩ Aᶜ).card) :
    (∑ p ∈ A, F.degree p * F.degree p) + (∑ v ∈ Aᶜ, k v * F.degree v) + Z.card*g ≤
      (Aᶜ).card * ((∑ p ∈ A, F.degree p) + g) ∧
    (∑ v ∈ Aᶜ, k v * (2*k v - F.degree v)) + Z.card*g ≤ (Aᶜ).card*g := by
  let G (v) := 2*k v - F.degree v
  let credit (v : Fin 23) := if v ∈ Z then g else 0
  have saved : (∑ v ∈ Aᶜ, credit v) = Z.card*g := by
    simp only [credit,← sum_filter,filter_mem_eq_inter,inter_eq_right.mpr sub,sum_const,smul_eq_mul]
  constructor
  · have step (v) (_ : v ∈ Aᶜ) :
        (∑ p ∈ F.neighborFinset v, F.degree p) + credit v ≤ (∑ p ∈ A, F.degree p) + g := by
      by_cases hz : v ∈ Z
      · rw [centers v hz,show credit v = g from if_pos hz]
      have := independent_cap F bad _ (independent_neighbors F tf v)
      rw [show credit v = 0 from if_neg hz]
      omega
    have est := sum_le_sum step
    rw [sum_add_distrib,saved,sum_const,smul_eq_mul,sum_from,← sum_add_sum_compl A] at est
    have eq : (∑ v ∈ A, (F.neighborFinset v ∩ Aᶜ).card * F.degree v) =
        ∑ p ∈ A, F.degree p * F.degree p := by
      refine sum_congr rfl fun p hp => ?_
      rw [inter_eq_left.mpr (all_outside F A ai p hp),card_neighborFinset_eq_degree]
    rw [eq] at est
    simp only [ed]
    exact est
  · have step (v) (_ : v ∈ Aᶜ) :
        (∑ p ∈ F.neighborFinset v ∩ Aᶜ, G p) + credit v ≤ g := by
      by_cases hz : v ∈ Z
      · have empty : A ∩ Aᶜ = ∅ := by
          ext x
          simp
        rw [centers v hz,empty,sum_empty,show credit v = g from if_pos hz,zero_add]
      let T := (F.neighborFinset v ∩ Aᶜ).filter fun z => F.degree z < 2*k z
      have subT : T ⊆ F.neighborFinset v ∩ Aᶜ := filter_subset _ _
      have gain := gain_independent F bad A ai g balance T (subT.trans inter_subset_right)
        (fun i hi j hj => independent_neighbors F tf v i (mem_inter.mp (subT hi)).1
          j (mem_inter.mp (subT hj)).1)
      have eq : (∑ p ∈ F.neighborFinset v ∩ Aᶜ, G p) = ∑ p ∈ T, G p := by
        simp only [T,sum_filter,G]
        refine sum_congr rfl fun p _ => ?_
        split <;> omega
      have cost : (∑ p ∈ T, G p) + (∑ p ∈ T, F.degree p) = 2 * ∑ p ∈ T, k p := by
        rw [← sum_add_distrib,mul_sum]
        exact sum_congr rfl fun p hp => Nat.sub_add_cancel (mem_filter.mp hp).2.le
      rw [eq,show credit v = 0 from if_neg hz]
      simp only [ed] at cost
      omega
    have est := sum_le_sum step
    rw [sum_add_distrib,saved,sum_const,smul_eq_mul,sum_neighbor_weight] at est
    change (∑ v ∈ Aᶜ, k v * G v) + Z.card*g ≤ _
    simp only [ed]
    exact est

lemma estimate10 (t d : ℕ) (touch : t + 1 ≤ d) (lim : d ≤ 10) :
    50*t + 20*d ≤ 5*(t*d) + t*(2*t-d) + 200 := by
  have cap : t ≤ 9 := by omega
  have cases' : t = 0 ∨ t = 1 ∨ t = 2 ∨ t = 3 ∨ t = 4 ∨ t = 5 ∨ t = 6 ∨ t = 7 ∨ t = 8 ∨ t = 9 := by omega
  rcases cases' with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> omega

lemma estimate11 (t d : ℕ) (touch : t + 1 ≤ d) (lim : d ≤ 11) :
    118*t + 40*d ≤ 11*(t*d) + 3*(t*(2*t-d)) + 440 := by
  have cap : t ≤ 10 := by omega
  have cases' : t = 0 ∨ t = 1 ∨ t = 2 ∨ t = 3 ∨ t = 4 ∨ t = 5 ∨ t = 6 ∨ t = 7 ∨ t = 8 ∨ t = 9 ∨ t = 10 := by omega
  rcases cases' with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> omega

lemma residual_bound (F : SimpleGraph (Fin 23)) [DecidableRel F.Adj]
    (tf : F.CliqueFree 3)
    (bad : ∀ S : Finset (Fin 23),
      (∑ x ∈ S, (F.neighborFinset x ∩ Sᶜ).card) + 20 ≤ F.edgeFinset.card)
    (A : Finset (Fin 23)) (ai : ∀ i ∈ A, ∀ j ∈ A, ¬ F.Adj i j)
    (g : ℕ) (balance : (∑ p ∈ A, F.degree p) + (20+g) = F.edgeFinset.card)
    (contact : ∀ v ∈ Aᶜ, 1 ≤ (F.neighborFinset v ∩ A).card)
    (top : ∀ v, F.degree v ≤ A.card)
    (Z : Finset (Fin 23)) (sub : Z ⊆ Aᶜ) (centers : ∀ z ∈ Z, F.neighborFinset z = A) :
    (A.card = 10 → (62+6*Z.card)*g ≤ 800 ∧ 10*F.edgeFinset.card + (52+6*Z.card)*g ≤ 1500) ∧
    (A.card = 11 → (148+14*Z.card)*g ≤ 1072) := by
  let k (v) := (F.neighborFinset v ∩ Aᶜ).card
  have small (v) (hv : v ∈ Aᶜ) : k v + 1 ≤ F.degree v := by
    have := contact v hv
    have split : (F.neighborFinset v ∩ A).card + k v = F.degree v := by
      dsimp only [k]
      rw [← sdiff_eq_inter_compl,card_inter_add_card_sdiff,
        card_neighborFinset_eq_degree]
    omega
  obtain ⟨ds,gain⟩ := weighted_side F tf bad A ai g balance Z sub centers k (fun _ => rfl)
  have size := Finset.card_compl A
  rw [Fintype.card_fin] at size
  have vol := sum_add_sum_compl A (fun v => F.degree v)
  rw [sum_degrees_eq_twice_card_edges] at vol
  have edges : (∑ v ∈ Aᶜ, k v) = 2*(20+g) := by
    have := inside_count F A ai
    dsimp only [k]
    omega
  have four := sum_integer_floor A (fun x => F.degree x) 4
  constructor
  · intro ten
    have five := sum_integer_floor A (fun x => F.degree x) 5
    have sum := sum_le_sum (s := Aᶜ) (fun v hv =>
      estimate10 (k v) (F.degree v) (small v hv) (by rw [← ten]; exact top v))
    rw [sum_add_distrib,sum_add_distrib,sum_add_distrib,← mul_sum,← mul_sum,← mul_sum,
      sum_const,smul_eq_mul] at sum
    have rs : (Aᶜ).card = 13 := by omega
    rw [rs] at ds gain sum
    rw [ten] at four five
    simp only [add_mul,mul_assoc]
    omega
  · intro eleven
    have three := sum_integer_floor A (fun x => F.degree x) 3
    have sum := sum_le_sum (s := Aᶜ) (fun v hv =>
      estimate11 (k v) (F.degree v) (small v hv) (by rw [← eleven]; exact top v))
    rw [sum_add_distrib,sum_add_distrib,sum_add_distrib,← mul_sum,← mul_sum,← mul_sum,← mul_sum,
      sum_const,smul_eq_mul] at sum
    have rs : (Aᶜ).card = 12 := by omega
    rw [rs] at ds gain sum
    rw [eleven] at four three
    simp only [add_mul,mul_assoc]
    omega

lemma threshold_thirteen (F : SimpleGraph (Fin 23)) [DecidableRel F.Adj]
    (tf : F.CliqueFree 3)
    (bad : ∀ S : Finset (Fin 23),
      (∑ x ∈ S, (F.neighborFinset x ∩ Sᶜ).card) + 20 ≤ F.edgeFinset.card)
    (x y : Fin 23) (xy : F.Adj x y)
    (hg : F.degree x + F.degree y = 13)
    (cap : ∀ i j, F.Adj i j → F.degree i + F.degree j ≤ 13) :
    65 ≤ F.edgeFinset.card := by
  by_contra! h
  have mass : (∑ x ∈ univ, (F.neighborFinset x ∩ univ).card) = 2*F.edgeFinset.card := by
    simp only [inter_univ,card_neighborFinset_eq_degree,sum_degrees_eq_twice_card_edges]
  obtain ⟨R,q,r,B,rc,sz,massR,lim,_,_,first,_,gain⟩ :=
    edge_data F tf univ F.edgeFinset.card 20 mass (fun S _ => bad S)
      x y (mem_univ _) (mem_univ _) xy 13 (by simpa using hg)
  rw [card_univ,Fintype.card_fin] at sz
  have sq := residual_squares F tf univ R rc q 13 B massR
    (fun i _ j _ e => by simpa only [inter_univ,card_neighborFinset_eq_degree] using cap i j e)
    gain
  have margin := eleven_margin F tf R q r massR lim (by omega) (by omega)
  have f := sum_integer_floor R (fun v => (F.neighborFinset v ∩ R).card) 3
  rw [massR] at f
  rw [show R.card = 10 by omega] at sq
  omega

lemma maximum_edge (F : SimpleGraph (Fin 23)) [DecidableRel F.Adj]
    (tf : F.CliqueFree 3)
    (bad : ∀ S : Finset (Fin 23),
      (∑ x ∈ S, (F.neighborFinset x ∩ Sᶜ).card) + 20 ≤ F.edgeFinset.card) :
    ∃ x y, F.Adj x y ∧
      12 ≤ F.degree x + F.degree y ∧
      4*F.edgeFinset.card ≤ 23*(F.degree x + F.degree y) ∧
      (F.degree x + F.degree y = 13 → 65 ≤ F.edgeFinset.card ∧ F.edgeFinset.card ≤ 72) ∧
      ∀ i j, F.Adj i j → F.degree i + F.degree j ≤ F.degree x + F.degree y := by
  have mass : (∑ x ∈ univ, (F.neighborFinset x ∩ univ).card) = 2*F.edgeFinset.card := by
    simp only [inter_univ,card_neighborFinset_eq_degree,sum_degrees_eq_twice_card_edges]
  have low := at_least_sixty_four F tf bad
  obtain ⟨x,_,y,_,xy,h,hg,av,cap⟩ := optimal_pair F univ F.edgeFinset.card (by omega) mass
  simp only [inter_univ,card_neighborFinset_eq_degree] at hg
  rw [card_univ,Fintype.card_fin,← hg] at av
  have all (i j) (e : F.Adj i j) : F.degree i + F.degree j ≤ F.degree x + F.degree y := by
    rw [hg]
    simpa only [inter_univ,card_neighborFinset_eq_degree] using cap i (mem_univ _) j (mem_univ _) e
  refine ⟨x,y,xy,by omega,av,?_,all⟩
  intro eq
  have up := odd_edge_cap F univ F.edgeFinset.card 20 h mass (fun S _ => bad S) (by omega) cap
  have fl := sum_integer_floor univ (fun v => (F.neighborFinset v ∩ univ).card) 6
  rw [mass,card_univ,Fintype.card_fin] at fl
  rw [eq] at all
  rw [show h = 13 by omega] at up
  exact ⟨threshold_thirteen F tf bad x y xy eq all,by omega⟩

/- The coefficient of the possible improvement drops from one
   to three fifths on this narrow range of residual degrees. -/
lemma degree_band (R : Finset (Fin 23)) (k : Fin 23 → ℕ)
    (small : (∑ v ∈ R, k v * k v) + 12*R.card < 7*(∑ v ∈ R, k v) + 6) :
    ∀ v ∈ R, 2 ≤ k v ∧ k v ≤ 5 := by
  intro v hv
  have minSq := sum_integer_floor (R.erase v) k 3
  have a := sum_erase_add _ k hv
  have b := sum_erase_add _ (fun x => k x * k x) hv
  have c := card_erase_add_one hv
  have less : k v*k v + 6 < 7*k v := by omega
  constructor
  · by_contra! h
    have : k v = 0 ∨ k v = 1 := by omega
    rcases this with z|z <;> rw [z] at less <;> omega
  · by_contra! h
    obtain ⟨q,e⟩ := Nat.exists_eq_add_of_le (show 6 ≤ k v by omega)
    rw [e] at less
    nlinarith

lemma mixed_row (t d : ℕ) (range' : 2 ≤ t ∧ t ≤ 5) :
    10*(t*t) + 10*d ≤ 5*(t*d) + 3*(t*(2*t-d)) + 20*t := by
  have : t = 2 ∨ t = 3 ∨ t = 4 ∨ t = 5 := by omega
  rcases this with rfl|rfl|rfl|rfl <;> omega

lemma mixed_moment (R : Finset (Fin 23)) (d k : Fin 23 → ℕ)
    (small : (∑ v ∈ R, k v * k v) + 12*R.card < 7*(∑ v ∈ R, k v) + 6) :
    10*(∑ v ∈ R, k v*k v) + 10*(∑ v ∈ R, d v) ≤
      5*(∑ v ∈ R, k v*d v) + 3*(∑ v ∈ R, k v*(2*k v-d v)) + 20*(∑ v ∈ R, k v) := by
  have gap := degree_band R k small
  have total := sum_le_sum (s := R) (fun v hv => mixed_row (k v) (d v) (gap v hv))
  rw [sum_add_distrib,sum_add_distrib,sum_add_distrib,← mul_sum,← mul_sum,← mul_sum,
    ← mul_sum,← mul_sum] at total
  exact total

lemma side_edge_threshold (F : SimpleGraph (Fin 23)) [DecidableRel F.Adj]
    (tf : F.CliqueFree 3)
    (bad : ∀ S : Finset (Fin 23),
      (∑ x ∈ S, (F.neighborFinset x ∩ Sᶜ).card) + 20 ≤ F.edgeFinset.card)
    (A : Finset (Fin 23)) (ai : ∀ i ∈ A, ∀ j ∈ A, ¬ F.Adj i j)
    (g : ℕ) (balance : (∑ p ∈ A, F.degree p) + (20+g) = F.edgeFinset.card)
    (top : ∀ v, F.degree v ≤ 11)
    (H : ℕ) (cap : ∀ i j, F.Adj i j → F.degree i + F.degree j ≤ H)
    (thirteen : H = 13 → 65 ≤ F.edgeFinset.card)
    (fourteen : 14 ≤ H → H + 54 ≤ F.edgeFinset.card) :
    (A.card = 11 → 15 ≤ H ∧ 69 ≤ F.edgeFinset.card) ∧
    (A.card = 10 → 14 ≤ H ∧ 68 ≤ F.edgeFinset.card) := by
  let k (v) := (F.neighborFinset v ∩ Aᶜ).card
  have edges : (∑ v ∈ Aᶜ, k v) = 2*(20+g) := by
    have := inside_count F A ai
    dsimp only [k]
    omega
  have size := Finset.card_compl A
  rw [Fintype.card_fin] at size
  have vol := sum_add_sum_compl A (fun v => F.degree v)
  rw [sum_degrees_eq_twice_card_edges] at vol
  have upper : (∑ v ∈ Aᶜ, k v * F.degree v) ≤ (20+g)*H := by
    have z := sum_endpoint F Aᶜ ∅ (empty_subset _) (20+g) H 0 (fun v => F.degree v) edges
      (fun i _ j _ e => (cap i j e).trans (Nat.le_add_right _ _))
    rw [sum_empty,mul_zero,add_zero,add_zero] at z
    exact z
  have profit := (weighted_side F tf bad A ai g balance ∅ (empty_subset _) (by simp)
    k (fun _ => rfl)).2
  rw [card_empty,zero_mul,add_zero] at profit
  have raw := square_gain Aᶜ (fun v => F.degree v) k
  have fl := sum_integer_floor Aᶜ k 3
  have mixed := mixed_moment Aᶜ (fun v => F.degree v) k
  have base := degree_sum_for_side F tf bad A ai g balance H cap
  constructor
  · intro eleven
    have minH := base.1 eleven
    have low := fourteen minH
    by_cases ok : H = 14
    · have sz : (Aᶜ).card = 12 := by omega
      rw [ok] at upper
      rw [sz] at profit
      have := mixed (by omega)
      omega
    omega
  · intro ten
    have minH := base.2 ten
    by_cases big : 14 ≤ H
    · have := fourteen big
      omega
    have eq : H = 13 := by omega
    have low := thirteen eq
    have sz : (Aᶜ).card = 13 := by omega
    rw [eq] at upper cap
    rw [sz] at profit
    have gain := gain_independent F bad A ai g balance
    have pos : 0 < g := by
      by_contra! h
      have small (v) (hv : v ∈ Aᶜ) : 2*k v ≤ F.degree v := by
        have r := gain {v} (singleton_subset_iff.mpr hv) (by simp)
        rw [sum_singleton,sum_singleton] at r
        dsimp only [k]
        omega
      have avg := edge_average F Aᶜ (20+g) 6 edges (by
        intro x hx y hy xy
        have := small x hx
        have := small y hy
        have := cap x y xy
        change k x + k y ≤ 6
        omega)
      omega
    have := mixed (by omega)
    have tight := gain_positive_weight F tf Aᶜ (fun v => F.degree v) k 13 g (by omega)
      (fun x _ => (top x).trans (by decide)) (fun x _ y _ => cap x y) gain
    omega

lemma secondary_five (F : SimpleGraph (Fin 23)) [DecidableRel F.Adj]
    (tf : F.CliqueFree 3)
    (A : Finset (Fin 23)) (ai : ∀ i ∈ A, ∀ j ∈ A, ¬ F.Adj i j)
    (size : A.card ≤ 11) (budget : 47 + 2*A.card ≤ F.edgeFinset.card) :
    ∃ B : Finset (Fin 23), B ⊆ Aᶜ ∧
      (∀ i ∈ B, ∀ j ∈ B, ¬ F.Adj i j) ∧ 5 ≤ B.card ∧
      ∀ T : Finset (Fin 23), T ⊆ Aᶜ →
        (∀ i ∈ T, ∀ j ∈ T, ¬ F.Adj i j) → T.card ≤ B.card := by
  let S := (Aᶜ).powerset.filter fun T => ∀ i ∈ T, ∀ j ∈ T, ¬ F.Adj i j
  have sm (T) : T ∈ S ↔ T ⊆ Aᶜ ∧ ∀ i ∈ T, ∀ j ∈ T, ¬ F.Adj i j := by
    simp only [S,mem_filter,mem_powerset]
  obtain ⟨B,hb,best⟩ := S.exists_max_image card ⟨∅,by simp [S]⟩
  obtain ⟨bc,bi⟩ := (sm B).mp hb
  have high (T) (sub : T ⊆ Aᶜ) (ti : ∀ i ∈ T, ∀ j ∈ T, ¬ F.Adj i j) :=
    best T ((sm T).mpr ⟨sub,ti⟩)
  refine ⟨B,bc,bi,?_,high⟩
  by_contra! h
  have col : (∑ p ∈ A, F.degree p) ≤ ∑ _p ∈ A, 4 := by
    refine sum_le_sum fun p hp => ?_
    have := high _ (all_outside F A ai p hp) (independent_neighbors F tf p)
    rw [card_neighborFinset_eq_degree] at this
    omega
  have row : (∑ v ∈ Aᶜ, (F.neighborFinset v ∩ Aᶜ).card) ≤ ∑ _v ∈ Aᶜ, 4 := by
    refine sum_le_sum fun v _ => ?_
    have := high (F.neighborFinset v ∩ Aᶜ) inter_subset_right
      (fun i hi j hj => independent_neighbors F tf v i (mem_inter.mp hi).1 j (mem_inter.mp hj).1)
    omega
  rw [sum_const,smul_eq_mul] at row col
  rw [Finset.card_compl,Fintype.card_fin] at row
  have := inside_count F A ai
  omega

lemma vertex_estimate (F : SimpleGraph (Fin 23)) [DecidableRel F.Adj]
    (tf : F.CliqueFree 3)
    (bad : ∀ S : Finset (Fin 23),
      (∑ x ∈ S, (F.neighborFinset x ∩ Sᶜ).card) + 20 ≤ F.edgeFinset.card)
    (H : ℕ) (cap : ∀ i j, F.Adj i j → F.degree i + F.degree j ≤ H)
    (v : Fin 23) :
    ∃ g : ℕ, (∑ p ∈ F.neighborFinset v, F.degree p) + (20+g) = F.edgeFinset.card ∧
      (∑ p ∈ F.neighborFinset v, F.degree p) ≤ F.degree v * (H - F.degree v) ∧
      ∀ a : ℕ, 4*(2*a+1)*(20+g) ≤ (20+g)*H + (22-F.degree v)*(g+2*(a*(a+1))) := by
  let A := F.neighborFinset v
  have ai := independent_neighbors F tf v
  obtain ⟨g,eq⟩ := Nat.exists_eq_add_of_le (independent_cap F bad A ai)
  have bal : (∑ p ∈ A, F.degree p) + (20+g) = F.edgeFinset.card := by
    rw [← add_assoc,← eq]
  have upper : (∑ p ∈ A, F.degree p) ≤ ∑ _p ∈ A, (H - F.degree v) := by
    refine sum_le_sum fun p hp => ?_
    have := cap v p ((F.mem_neighborFinset v p).mp hp)
    omega
  rw [sum_const,smul_eq_mul,show A.card = F.degree v from F.card_neighborFinset_eq_degree v] at upper
  refine ⟨g,bal,upper,?_⟩
  let k (i) := (F.neighborFinset i ∩ Aᶜ).card
  have mem : v ∈ Aᶜ := mem_compl.mpr (F.notMem_neighborFinset_self _)
  have zero : k v = 0 := by
    change (A ∩ Aᶜ).card = 0
    exact card_eq_zero.mpr (by ext; simp)
  have len := card_erase_add_one mem
  have size := Finset.card_compl A
  rw [Fintype.card_fin,show A.card = F.degree v from F.card_neighborFinset_eq_degree v] at size
  have edges : (∑ i ∈ Aᶜ, k i) = 2*(20+g) := by
    have := inside_count F A ai
    dsimp only [k]
    omega
  have mix := sum_endpoint F Aᶜ ∅ (empty_subset _) (20+g) H 0 (fun i => F.degree i) edges
    (fun i _ j _ e => (cap i j e).trans (Nat.le_add_right _ _))
  rw [sum_empty,mul_zero,add_zero,add_zero] at mix
  change (∑ i ∈ Aᶜ, k i * F.degree i) ≤ _ at mix
  have profit := (weighted_side F tf bad A ai g bal {v} (singleton_subset_iff.mpr mem)
    (by simp [A]) k (fun _ => rfl)).2
  rw [card_singleton,one_mul] at profit
  have raw := square_gain Aᶜ (fun i => F.degree i) k
  intro a
  have low := sum_integer_floor ((Aᶜ).erase v) k a
  have rm := sum_erase_add _ k mem
  have r2 := sum_erase_add _ (fun i => k i*k i) mem
  rw [zero,add_zero,edges] at rm
  rw [zero,mul_zero,add_zero] at r2
  rw [rm,r2] at low
  have rem : (Aᶜ).card = ((Aᶜ).erase v).card + 1 := len.symm
  rw [rem,add_mul,one_mul] at profit
  rw [show 22 - F.degree v = ((Aᶜ).erase v).card by omega]
  nlinarith

lemma vertex_band (F : SimpleGraph (Fin 23)) [DecidableRel F.Adj]
    (tf : F.CliqueFree 3)
    (bad : ∀ S : Finset (Fin 23),
      (∑ x ∈ S, (F.neighborFinset x ∩ Sᶜ).card) + 20 ≤ F.edgeFinset.card)
    (H : ℕ) (cap : ∀ i j, F.Adj i j → F.degree i + F.degree j ≤ H)
    (top : ∀ i, F.degree i ≤ 11)
    (fourteen : 14 ≤ H → H + 54 ≤ F.edgeFinset.card)
    (v : Fin 23) :
    F.degree v + 5 ≤ H ∧
    (H ≤ F.degree v + 5 → 9*F.edgeFinset.card ≤ 440+25*F.degree v) ∧
    (H ≤ F.degree v + 6 → 8*F.edgeFinset.card ≤ 440+28*F.degree v) := by
  obtain ⟨g,bal,cost,est⟩ := vertex_estimate F tf bad H cap v
  have formula (j : ℕ) (hj : H ≤ F.degree v + j) :
      14*(20+g) + 20*F.degree v ≤ j*(20+g) + 440 := by
    have d := top v
    have e := est 4
    have sub : (22-F.degree v)*(g+40) + F.degree v*(g+40) = 22*(g+40) := by
      rw [← add_mul,Nat.sub_add_cancel (by omega : F.degree v ≤ 22)]
    have high := Nat.mul_le_mul_left (20+g) hj
    nlinarith
  have vol (j : ℕ) (hj : H ≤ F.degree v + j) : F.edgeFinset.card ≤ F.degree v*j + (20+g) :=
    bal.symm.le.trans (Nat.add_le_add_right
      (cost.trans (Nat.mul_le_mul_left _ (by omega))) _)
  refine ⟨?_,fun h => ?_,fun h => ?_⟩
  · by_contra! h
    have := at_least_sixty_four F tf bad
    have := formula 4 (by omega)
    have := vol 4 (by omega)
    have := top v
    by_cases small : F.degree v ≤ 9
    · omega
    have upper : H ≤ 13 := by by_contra! high; have := fourteen high; omega
    have := vol 3 (by omega)
    omega
  · have := formula 5 h
    have := vol 5 h
    omega
  · have := formula 6 h
    have := vol 6 h
    omega

set_option maxHeartbeats 800000 in
theorem main : H1 → H2 → H3 → H4 → OMA.R_Erdos23_erdos_23_variants_n5_R1_H1_R1_H2_R1.H1 := by
  intro eleven ten eight nine G di tri U sz ub
  by_contra! no
  obtain ⟨B,db,tb,hb,nb⟩ := on_order G tri U sz ub no
  obtain ⟨F,df,tf,hi,base,failure⟩ := saturate B tb hb nb 87 (by omega)
  have bad := failed_cuts F failure
  have ca := alpha_eleven F tf bad
  have top := degree_bound_of_size F tf 11 ca
  have ip := independent_cap F bad
  have piF := pinned F bad
  have finish : F.edgeFinset.card = 87 ∨
      ((∀ x y, x ≠ y → ¬ F.Adj x y → ∃ z, F.Adj x z ∧ F.Adj y z) ∧
        ∀ x, 3 ≤ F.degree x ∧ 22 ≤ ∑ y ∈ F.neighborFinset x, F.degree y) := by
    rcases base with edge | sat
    · exact Or.inl edge
    · exact Or.inr ⟨sat,fun x => ⟨degree_three F tf sat top bad x,cover_weight F sat top x⟩⟩
  obtain ⟨x,y,xy,low,av,thirteen,cap⟩ := maximum_edge F tf bad
  let h := F.degree x + F.degree y
  have peak : ∃ i j, F.Adj i j ∧ F.degree i + F.degree j = h := ⟨x,y,xy,rfl⟩
  have high := edge_eighteen F tf top (by omega) bad x y xy
  obtain ⟨fourteen,sixteen⟩ := edge_threshold F tf bad x y xy
  have band := vertex_band F tf bad h cap top fourteen
  have wide := two_sides F (fun z => (top z).trans (by decide)) bad
  by_cases a : ∃ I : Finset (Fin 23), (∀ x ∈ I, ∀ y ∈ I, ¬ F.Adj x y) ∧ 11 ≤ I.card
  · obtain ⟨A,ai,szA,center,cov⟩ := choose_side F tf 11 ca a
    obtain ⟨g,eq⟩ := Nat.exists_eq_add_of_le (ip A ai)
    have bal : (∑ p ∈ A, F.degree p) + (20+g) = F.edgeFinset.card := by rw [← add_assoc,← eq]
    obtain ⟨minH,minM⟩ :=
      (side_edge_threshold F tf bad A ai g bal top h cap (fun e => (thirteen e).1) fourteen).1 szA
    obtain ⟨T,sub,ti,big,best⟩ := secondary_five F tf A ai (by omega) (by omega)
    have cnt := wide A T (disjoint_left.mpr fun _ u v => mem_compl.mp (sub v) u) ai ti
    let Z := (Aᶜ).filter fun z => F.neighborFinset z = A
    have zs : Z ⊆ Aᶜ := filter_subset _ _
    have ze : ∀ z ∈ Z, F.neighborFinset z = A := fun _ hz => (mem_filter.mp hz).2
    have cost := (residual_bound F tf bad A ai g bal cov (by rw [szA]; exact top) Z zs ze).2 szA
    have weight := weighted_side F tf bad A ai g bal Z zs ze
      (fun z => (F.neighborFinset z ∩ Aᶜ).card) (fun _ => rfl)
    rw [Finset.card_compl,Fintype.card_fin,szA] at weight
    exact eleven F h tf minM hi finish top (fun I ii => ⟨ca I ii,ip I ii⟩) bad piF
      minH high av peak cap fourteen sixteen band A T g ai szA center cov bal cost
      weight.1 weight.2 sub ti big (by omega) best (arbitrary_cost F A ai bad (20+g) bal)
  have cb (I : Finset (Fin 23)) (ii : ∀ x ∈ I, ∀ y ∈ I, ¬ F.Adj x y) : I.card ≤ 10 :=
    Nat.le_of_not_gt fun h' => a ⟨I,ii,h'⟩
  by_cases b : ∃ I : Finset (Fin 23), (∀ x ∈ I, ∀ y ∈ I, ¬ F.Adj x y) ∧ 10 ≤ I.card
  · obtain ⟨A,ai,szA,center,cov⟩ := choose_side F tf 10 cb b
    obtain ⟨g,eq⟩ := Nat.exists_eq_add_of_le (ip A ai)
    have bal : (∑ p ∈ A, F.degree p) + (20+g) = F.edgeFinset.card := by rw [← add_assoc,← eq]
    obtain ⟨minH,minM⟩ :=
      (side_edge_threshold F tf bad A ai g bal top h cap (fun e => (thirteen e).1) fourteen).2 szA
    obtain ⟨T,sub,ti,big,best⟩ := secondary_five F tf A ai (by omega) (by omega)
    have cnt := wide A T (disjoint_left.mpr fun _ u v => mem_compl.mp (sub v) u) ai ti
    let Z := (Aᶜ).filter fun z => F.neighborFinset z = A
    have zs : Z ⊆ Aᶜ := filter_subset _ _
    have ze : ∀ z ∈ Z, F.neighborFinset z = A := fun _ hz => (mem_filter.mp hz).2
    have bound := degree_bound_of_size F tf 10 cb
    have cost := (residual_bound F tf bad A ai g bal cov (by rw [szA]; exact bound) Z zs ze).1 szA
    have weight := weighted_side F tf bad A ai g bal Z zs ze
      (fun z => (F.neighborFinset z ∩ Aᶜ).card) (fun _ => rfl)
    rw [Finset.card_compl,Fintype.card_fin,szA] at weight
    exact ten F h tf minM hi finish bound (fun I ii => ⟨cb I ii,ip I ii⟩) bad piF
      minH high av peak cap fourteen sixteen band A T g ai szA center cov bal cost.1 cost.2
      weight.1 weight.2 sub ti big (by omega) best (arbitrary_cost F A ai bad (20+g) bal)
  have cc (I : Finset (Fin 23)) (ii : ∀ x ∈ I, ∀ y ∈ I, ¬ F.Adj x y) : I.card ≤ 9 :=
    Nat.le_of_not_gt fun h' => b ⟨I,ii,h'⟩
  have up := degree_bound_of_size F tf 9 cc
  have lo := at_least_sixty_four F tf bad
  obtain ⟨v,_,best⟩ := univ.exists_max_image (fun w => F.degree w) univ_nonempty
  have most (w) : F.degree w ≤ F.degree v := best w (mem_univ _)
  have six : 6 ≤ F.degree v := by
    have ds : (∑ w, F.degree w) ≤ ∑ _w : Fin 23, F.degree v := sum_le_sum fun w _ => most w
    rw [sum_degrees_eq_twice_card_edges,sum_const,card_univ,Fintype.card_fin,smul_eq_mul] at ds
    omega
  have nv := independent_neighbors F tf v
  obtain ⟨T,sub,ti,big,tb'⟩ := secondary_five F tf (F.neighborFinset v) nv
    (by have := cc _ nv; omega) (by
      rw [card_neighborFinset_eq_degree]
      have := up v
      by_cases last : F.degree v = 9
      · have hh : 14 ≤ h := by have := (band v).1; omega
        have := fourteen hh
        omega
      omega)
  have estimate := vertex_estimate F tf bad h cap
  have prices := fun A ai => arbitrary_cost F A ai bad
  by_cases nine' : F.degree v = 9
  · have hh : 14 ≤ h := by have := (band v).1; omega
    have hm : 68 ≤ F.edgeFinset.card := by have := fourteen hh; omega
    have touch (w) (dw : F.degree w = 9) :=
      maximal_contact F 9 cc _ (independent_neighbors F tf w) (by rwa [card_neighborFinset_eq_degree])
    exact nine F h tf hm hi finish up (fun I ii => ⟨cc I ii,ip I ii⟩) bad piF
      hh high av peak cap fourteen sixteen band touch estimate prices v nine' most T sub ti big tb'
  have small (w : Fin 23) : F.degree w ≤ 8 := by have := most w; have := up v; omega
  have maxH : h ≤ 16 := Nat.add_le_add (small x) (small y)
  exact eight F h tf lo hi finish small (fun I ii => ⟨cc I ii,ip I ii⟩) bad piF
    low maxH av peak cap fourteen sixteen band thirteen estimate prices v six most T sub ti big tb'

end OMA.R_Erdos23_erdos_23_variants_n5_R1_H1_R1_H2_R1_H1_R1
