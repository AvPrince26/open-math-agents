import OMAReductions.R_finance_relative_arbitrage_eigenvalue_bound_R1

-- Step finance-relative-arbitrage-eigenvalue-bound.R1.H4: hypothesis H4 of reduction finance-relative-arbitrage-eigenvalue-bound.R1
-- Credit: @amp2600
-- H4 := ∀ (n k : ℕ), 4 ≤ n → 2 ≤ k → k ≤ n - 2 → ∀ (L : ℝ), 1 ≤ L →     ∀ (p : Fin n → ℝ) (M : Matrix (Fin n) (Fin n) ℝ), M.transpose = M →       pdeFLower n k L p M ≤ pdeFLower n k 1 p M ∧       ((∀ v : Fin n → ℝ, dotProduct v p = 0 → dotProduct v (M.mulVec v) ≤ 0) →         pdeFUpper n k L p M = pdeFUpper n k 1 p M)

-- Diagonalize a feasible matrix. In this basis the trace objective is a weighted sum of quadratic forms.
namespace CapComparison
open Matrix Set OMA.S_finance_relative_arbitrage_eigenvalue_bound
noncomputable section
variable {n k : ℕ} {L : ℝ}
abbrev Vec (n : ℕ) := Fin n → ℝ
abbrev Mat (n : ℕ) := Matrix (Fin n) (Fin n) ℝ

def Feas (k : ℕ) (L : ℝ) (p : Vec n) (A : Mat n) : Prop :=
  Aᵀ = A ∧ (∀ v, 0 ≤ v ⬝ᵥ A *ᵥ v) ∧ A *ᵥ p = 0 ∧
    (∃ W : Submodule ℝ (Vec n), Module.finrank ℝ W = n-k ∧
      ∀ v ∈ W, v ⬝ᵥ v ≤ v ⬝ᵥ A *ᵥ v) ∧ (∀ v, v ⬝ᵥ A *ᵥ v ≤ L * (v ⬝ᵥ v))

def spec (U : Mat n) (d : Vec n) := U * diagonal d * Uᵀ

lemma factor {A : Mat n} (h : Aᵀ = A) :
    ∃ U : Mat n, Uᵀ * U = 1 ∧ U * Uᵀ = 1 ∧ ∃ d : Vec n, A = spec U d := by
  have hh : A.IsHermitian := Matrix.isHermitian_iff_isSymm.mpr h
  let u := hh.eigenvectorUnitary
  refine ⟨u, ?_, ?_, hh.eigenvalues, ?_⟩
  · simpa only [star_eq_conjTranspose, conjTranspose_eq_transpose_of_trivial] using u.property.1
  · simpa only [star_eq_conjTranspose, conjTranspose_eq_transpose_of_trivial] using u.property.2
  · simpa [spec, Unitary.conjStarAlgAut_apply, star_eq_conjTranspose,
      conjTranspose_eq_transpose_of_trivial, Function.comp_def, u] using hh.spectral_theorem

variable {U : Mat n} {d : Vec n} {p : Vec n}

lemma qspec (U : Mat n) (d v : Vec n) :
    v ⬝ᵥ spec U d *ᵥ v = ∑ i, d i * ((Uᵀ *ᵥ v) i)^2 := by
  rw [spec, ← mulVec_mulVec, ← mulVec_mulVec, dotProduct_mulVec, ← mulVec_transpose]
  unfold dotProduct
  apply Finset.sum_congr rfl
  intro i _
  rw [mulVec_diagonal]
  ring

lemma vspec (hu : U * Uᵀ = 1) (v : Vec n) :
    v ⬝ᵥ v = ∑ i, ((Uᵀ *ᵥ v) i)^2 := by
  have h := qspec U 1 v
  simpa [spec, hu] using h

lemma coord (ht : Uᵀ * U = 1) (d v : Vec n) (i : Fin n) :
    (Uᵀ *ᵥ (spec U d *ᵥ v)) i = d i * (Uᵀ *ᵥ v) i := by
  rw [mulVec_mulVec, spec, ← Matrix.mul_assoc, ← Matrix.mul_assoc, ht, one_mul,
    ← mulVec_mulVec, mulVec_diagonal]

lemma traceSpec (M U : Mat n) (d : Vec n) :
    (M * spec U d).trace = ∑ i, (U.col i ⬝ᵥ M *ᵥ U.col i) * d i := by
  rw [spec, ← Matrix.mul_assoc, trace_mul_comm, ← Matrix.mul_assoc, ← Matrix.mul_assoc]
  unfold Matrix.trace
  apply Finset.sum_congr rfl
  intro i _
  change (Uᵀ * M * U * diagonal d) i i = _
  rw [mul_diagonal, Matrix.mul_assoc, Matrix.mul_apply]
  rfl

lemma vcol (ht : Uᵀ * U = 1) (i : Fin n) : U.col i ⬝ᵥ U.col i = 1 := by
  have h := congrArg (fun a : Mat n => a i i) ht
  simpa [Matrix.mul_apply, dotProduct, Matrix.col] using h

lemma eig (ht : Uᵀ * U = 1) (d : Vec n) (i : Fin n) :
    spec U d *ᵥ U.col i = d i • U.col i := by
  have h : spec U d * U = U * diagonal d := by rw [spec, Matrix.mul_assoc, ht, mul_one]
  funext j
  change (spec U d * U) j i = d i * U j i
  rw [h, mul_diagonal, mul_comm]

lemma bounds (ht : Uᵀ * U = 1) (h : Feas k L p (spec U d)) (i : Fin n) :
    0 ≤ d i ∧ d i ≤ L ∧ (d i ≠ 0 → U.col i ⬝ᵥ p = 0) := by
  have a := h.2.1 (U.col i)
  have b := h.2.2.2.2 (U.col i)
  rw [eig ht, dotProduct_smul, vcol ht, smul_eq_mul, mul_one] at a b
  refine ⟨a, by simpa [vcol ht] using b, fun hn => ?_⟩
  have h' := coord ht d p i
  rw [h.2.2.1, mulVec_zero, Pi.zero_apply] at h'
  exact (mul_eq_zero.mp h'.symm).resolve_left hn
end
end CapComparison

-- Project onto the eigenvectors with eigenvalue at least one. This map is injective on the original witness subspace, so its image has the required dimension.
namespace CapComparison
open Matrix Set OMA.S_finance_relative_arbitrage_eigenvalue_bound
noncomputable section
variable {n k : ℕ} {L : ℝ} {U : Mat n} {d p : Vec n}

def mask (d : Vec n) (i : Fin n) : ℝ := if 1 ≤ d i then 1 else 0

lemma kill (ht : Uᵀ * U = 1) (_hu : U * Uᵀ = 1) (h : Feas k L p (spec U d)) :
    spec U (mask d) *ᵥ p = 0 := by
  have hc : ∀ i, mask d i * (Uᵀ *ᵥ p) i = 0 := by
    intro i
    unfold mask
    split
    · rename_i h1
      have e := (bounds ht h i).2.2 (by linarith)
      change (1 : ℝ) * (U.col i ⬝ᵥ p) = 0
      rw [e, mul_zero]
    · exact zero_mul _
  have hz : diagonal (mask d) *ᵥ (Uᵀ *ᵥ p) = 0 :=
    funext fun i => (mulVec_diagonal _ _ _).trans (hc i)
  rw [spec, ← mulVec_mulVec, ← mulVec_mulVec, hz, mulVec_zero]

lemma trivialKer (ht : Uᵀ * U = 1) (hu : U * Uᵀ = 1)
    {v : Vec n} (hv : v ⬝ᵥ v ≤ v ⬝ᵥ spec U d *ᵥ v)
    (hz : spec U (mask d) *ᵥ v = 0) : v = 0 := by
  have sel (i : Fin n) (h : 1 ≤ d i) : (Uᵀ *ᵥ v) i = 0 := by
    have hp := coord ht (mask d) v i
    simpa [hz, mask, h] using hp.symm
  rw [qspec, vspec hu v] at hv
  by_contra hne
  have ex : ∃ i, (Uᵀ *ᵥ v) i ≠ 0 := by
    by_contra! h
    have h0 : Uᵀ *ᵥ v = 0 := funext h
    apply hne
    rw [← one_mulVec v, ← hu, ← mulVec_mulVec, h0, mulVec_zero]
  obtain ⟨i, hi⟩ := ex
  apply (not_lt_of_ge hv)
  refine Finset.sum_lt_sum (fun j _ => ?_) ⟨i, Finset.mem_univ i, ?_⟩
  · rcases le_total 1 (d j) with he|he
    · simp [sel j he]
    · exact mul_le_of_le_one_left (sq_nonneg _) he
  · exact mul_lt_of_lt_one_left (sq_pos_of_ne_zero hi) (lt_of_not_ge (fun h => hi (sel i h)))

lemma clipped (ht : Uᵀ * U = 1) (hu : U * Uᵀ = 1) (h : Feas k L p (spec U d)) :
    Feas k 1 p (spec U (mask d)) := by
  refine ⟨?_, ?_, kill ht hu h, ?_, ?_⟩
  · simp [spec, transpose_mul, Matrix.mul_assoc]
  · intro v
    rw [qspec]
    exact Finset.sum_nonneg fun i _ => mul_nonneg (by unfold mask; split <;> norm_num) (sq_nonneg _)
  · obtain ⟨W, hw, hq⟩ := h.2.2.2.1
    let B := spec U (mask d)
    let F := B.mulVecLin.comp W.subtype
    have hi : Function.Injective F := by
      intro a b he
      have hz : F (a - b) = 0 := by rw [map_sub, he, sub_self]
      apply sub_eq_zero.mp
      apply Subtype.ext
      exact trivialKer ht hu (hq _ (a - b).property) hz
    refine ⟨LinearMap.range F, (LinearMap.finrank_range_of_inj hi).trans hw, ?_⟩
    rintro _ ⟨a, rfl⟩
    have he : B * B = B := by
      have idm : diagonal (mask d) * diagonal (mask d) = diagonal (mask d) := by
        rw [diagonal_mul_diagonal]
        congr 1
        funext i
        simp [mask]
      unfold B spec
      rw [Matrix.mul_assoc, ← Matrix.mul_assoc Uᵀ, ← Matrix.mul_assoc Uᵀ, ht, one_mul,
        ← Matrix.mul_assoc, Matrix.mul_assoc U, idm]
    change (F a ⬝ᵥ F a) ≤ F a ⬝ᵥ B *ᵥ (B *ᵥ (a : Vec n))
    rw [mulVec_mulVec, he]
    exact le_rfl
  · intro v
    rw [qspec, one_mul, vspec hu v]
    refine Finset.sum_le_sum fun i _ => mul_le_of_le_one_left (sq_nonneg _) ?_
    unfold mask
    split <;> norm_num
end
end CapComparison

-- Use compactness of the coordinate box to control all unit vectors at once. The tube argument does not divide by the constraint vector, even when it vanishes.
namespace CapComparison
open Matrix Set OMA.S_finance_relative_arbitrage_eigenvalue_bound
noncomputable section
variable {n k : ℕ} {L : ℝ} {U : Mat n} {d p : Vec n}

abbrev Rows (n : ℕ) := Fin n → Fin n → ℝ

def Near (p : Vec n) (M : Mat n) (r : ℝ) (q : Vec n) (N : Mat n) : Prop :=
  Nᵀ = N ∧ (∀ i, |q i - p i| < r) ∧ (∀ i j, |N i j - M i j| < r)

variable {M N : Mat n} {q : Vec n} {r s : ℝ}

lemma Near.mono (h : Near p M r q N) (hrs : r ≤ s) : Near p M s q N :=
  ⟨h.1, fun i => lt_of_lt_of_le (h.2.1 i) hrs, fun i j => lt_of_lt_of_le (h.2.2 i j) hrs⟩

lemma Near.dist (h : Near p M r q N) (hr : 0 < r) :
    dist (q, (fun i j => N i j)) (p, (fun i j => M i j)) < r := by
  rw [Prod.dist_eq, max_lt_iff]
  exact ⟨(dist_pi_lt_iff hr).mpr fun i => by simpa [Real.dist_eq] using h.2.1 i,
    (dist_pi_lt_iff hr).mpr fun i => (dist_pi_lt_iff hr).mpr fun j => by
      simpa [Real.dist_eq] using h.2.2 i j⟩

lemma box (v : Vec n) (hv : v ⬝ᵥ v = 1) : v ∈ Icc (-1 : Vec n) 1 := by
  have hs (i : Fin n) : v i * v i ≤ 1 := by
    rw [← hv]
    exact Finset.single_le_sum (f := fun j => v j * v j)
      (fun j _ => mul_self_nonneg _) (Finset.mem_univ i)
  constructor <;> intro i <;> simp only [Pi.neg_apply, Pi.one_apply] <;> nlinarith [hs i]

lemma boundedQ (M : Mat n) (hr : 0 < r) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (q : Vec n) (N : Mat n), Near p M r q N →
      ∀ v : Vec n, v ⬝ᵥ v = 1 → |v ⬝ᵥ N *ᵥ v| ≤ C := by
  let f : (Vec n × Rows n) × Vec n → ℝ := fun x =>
    |x.2 ⬝ᵥ (Matrix.of x.1.2) *ᵥ x.2|
  have hc : Continuous f := by
    simp only [f, Matrix.mulVec, dotProduct, Matrix.of_apply]
    fun_prop
  have hcomp := (isCompact_closedBall (p,(fun i j => M i j)) r).prod
    (isCompact_Icc (a := (-1 : Vec n)) (b := 1))
  obtain ⟨c, h⟩ := (hcomp.image hc).bddAbove
  refine ⟨max 0 c, le_max_left _ _, fun q N hq v hv => ?_⟩
  apply le_trans _ (le_max_right _ _)
  exact h ⟨((q,(fun i j => N i j)),v), ⟨Metric.mem_closedBall.mpr (hq.dist hr).le, box v hv⟩, rfl⟩

lemma tangent (h : ∀ v : Vec n, v ⬝ᵥ p = 0 → v ⬝ᵥ M *ᵥ v ≤ 0) (hs : 0 < s) :
    ∃ r : ℝ, 0 < r ∧ ∀ (q : Vec n) (N : Mat n), Near p M r q N →
      ∀ v : Vec n, v ⬝ᵥ v = 1 → v ⬝ᵥ q = 0 → v ⬝ᵥ N *ᵥ v ≤ s := by
  let A : Set ((Vec n × Rows n) × Vec n) := {x |
    x.2 ⬝ᵥ x.1.1 ≠ 0 ∨ x.2 ⬝ᵥ (Matrix.of x.1.2) *ᵥ x.2 < s}
  have ho : IsOpen A := by
    apply IsOpen.union
    · apply isOpen_ne_fun _ continuous_const
      unfold dotProduct
      fun_prop
    · refine isOpen_lt (f := fun x : (Vec n × Rows n) × Vec n => x.2 ⬝ᵥ (Matrix.of x.1.2) *ᵥ x.2) ?_ (continuous_const (y := s))
      simp only [Matrix.mulVec, dotProduct, Matrix.of_apply]
      fun_prop
  have hin : {(p,(fun i j => M i j))} ×ˢ Icc (-1 : Vec n) 1 ⊆ A := by
    rintro ⟨x,v⟩ ⟨hx,_⟩
    change x = _ at hx
    subst x
    exact or_iff_not_imp_left.mpr fun hv => (h v (not_not.mp hv)).trans_lt hs
  obtain ⟨a,b,ha,_,ha',hb',hab⟩ := generalized_tube_lemma isCompact_singleton isCompact_Icc ho hin
  obtain ⟨r, hr, hra⟩ := Metric.mem_nhds_iff.mp (ha.mem_nhds (ha' (mem_singleton _)))
  refine ⟨r,hr,fun q N hn v hv hp => ?_⟩
  have he : ((q,(fun i j => N i j)),v) ∈ A :=
    hab ⟨hra (Metric.mem_ball.mpr (hn.dist hr)), hb' (box v hv)⟩
  exact le_of_lt (he.resolve_left (not_not.mpr hp))
end
end CapComparison

-- The two feasible sets are simultaneously empty or nonempty. Bound the objectives on each neighborhood, then pass the pointwise comparison to the envelopes.
namespace CapComparison
open Matrix Set OMA.S_finance_relative_arbitrage_eigenvalue_bound
noncomputable section
variable {n k : ℕ} {L : ℝ} {U : Mat n} {d p : Vec n}

variable {M N : Mat n} {q : Vec n} {r s C : ℝ}

def costs (k : ℕ) (L : ℝ) (p : Vec n) (M : Mat n) : Set ℝ :=
  {r | ∃ A : Mat n, Feas k L p A ∧ r = -(1/2:ℝ) * (M * A).trace}

lemma asInf : pdeF n k L p M = sInf (costs k L p M) := by
  unfold pdeF costs Feas
  simp only [and_assoc]

lemma costBound (_hl : 0 ≤ L) (hc : 0 ≤ C)
    (hm : ∀ v : Vec n, v ⬝ᵥ v = 1 → |v ⬝ᵥ M *ᵥ v| ≤ C) {x : ℝ}
    (hx : x ∈ costs k L p M) : |x| ≤ (n : ℝ) * (C * L) := by
  obtain ⟨A, hA, rfl⟩ := hx
  obtain ⟨U,ht,hu,d,rfl⟩ := factor hA.1
  rw [traceSpec, abs_mul]
  refine le_trans (mul_le_of_le_one_left (abs_nonneg _) (by norm_num : |-(1/2:ℝ)| ≤ 1)) ?_
  refine le_trans (Finset.abs_sum_le_sum_abs _ _) ?_
  calc
    _ ≤ ∑ _i : Fin n, C * L := by
      apply Finset.sum_le_sum
      intro i _
      obtain ⟨hd,hl',_⟩ := bounds ht hA i
      rw [abs_mul,abs_of_nonneg hd]
      exact mul_le_mul (hm _ (vcol ht i)) hl' hd hc
    _ = _ := by simp

lemma valueBound (hl : 0 ≤ L) (hc : 0 ≤ C)
    (hm : ∀ v : Vec n, v ⬝ᵥ v = 1 → |v ⬝ᵥ M *ᵥ v| ≤ C) :
    |pdeF n k L p M| ≤ (n : ℝ) * (C * L) := by
  rw [asInf]
  rcases (costs k L p M).eq_empty_or_nonempty with he|he
  · rw [he,Real.sInf_empty,abs_zero]
    positivity
  have lo : ∀ x ∈ costs k L p M, -((n : ℝ) * (C * L)) ≤ x :=
    fun _ hx => (abs_le.mp (costBound hl hc hm hx)).1
  obtain ⟨x,hx⟩ := he
  exact abs_le.mpr ⟨le_csInf ⟨x,hx⟩ lo,
    (csInf_le ⟨_,lo⟩ hx).trans (abs_le.mp (costBound hl hc hm hx)).2⟩

lemma costLower (hl : 0 ≤ L) (p : Vec n) (M : Mat n) (hs : Mᵀ = M) :
    BddBelow (costs k L p M) := by
  obtain ⟨c,hc,hb⟩ := boundedQ (p := p) M (show (0:ℝ) < 1 by norm_num)
  have he : Near p M 1 p M := ⟨hs, by simp, by simp⟩
  exact ⟨_, fun _ hx => (abs_le.mp (costBound hl hc (hb p M he) hx)).1⟩

lemma costLE (hl : 1 ≤ L) : costs k 1 p M ⊆ costs k L p M := by
  rintro x ⟨A,⟨hs,hp,hq,hw,hb⟩,hx⟩
  refine ⟨A,⟨hs,hp,hq,hw,fun v => (hb v).trans ?_⟩,hx⟩
  exact mul_le_mul_of_nonneg_right hl (Finset.sum_nonneg fun _ _ => mul_self_nonneg _)

lemma numLE (hl : 1 ≤ L) (p : Vec n) (hs : Mᵀ = M) :
    pdeF n k L p M ≤ pdeF n k 1 p M := by
  rw [asInf, asInf]
  rcases (costs k L p M).eq_empty_or_nonempty with he|⟨x,A,hA,_⟩
  · have eq := Set.eq_empty_of_subset_empty (show costs k 1 p M ⊆ ∅ by rw [← he]; exact costLE hl)
    rw [eq, he]
  obtain ⟨U,ht,hu,d,rfl⟩ := factor hA.1
  exact csInf_le_csInf (costLower (by linarith : 0 ≤ L) p M hs)
    ⟨_, _, clipped ht hu hA, rfl⟩ (costLE hl)

lemma loss (hl : 1 ≤ L) (hs : 0 < s)
    (hm : ∀ v : Vec n, v ⬝ᵥ v = 1 → v ⬝ᵥ p = 0 → v ⬝ᵥ M *ᵥ v ≤ s)
    (ht : Uᵀ * U = 1) (h : Feas k L p (spec U d)) :
    (M * spec U d).trace - (M * spec U (mask d)).trace ≤ (n:ℝ) * (s*L) := by
  rw [traceSpec, traceSpec, ← Finset.sum_sub_distrib]
  calc
    _ ≤ ∑ _i : Fin n, s * L := by
      apply Finset.sum_le_sum
      intro i _
      rw [← mul_sub]
      obtain ⟨hd,hL,hp⟩ := bounds ht h i
      by_cases he : d i = 0
      · rw [show mask d i = 0 from if_neg (by linarith : ¬ 1 ≤ d i), he, sub_self, mul_zero]
        exact mul_nonneg hs.le (zero_le_one.trans hl)
      refine mul_le_mul (hm _ (vcol ht i) (hp he)) ?_ ?_ hs.le <;>
        unfold mask <;> split <;> linarith
    _ = _ := by simp

lemma numGE (hl : 1 ≤ L) (hs : 0 < s) (hM : Mᵀ = M)
    (hm : ∀ v : Vec n, v ⬝ᵥ v = 1 → v ⬝ᵥ p = 0 → v ⬝ᵥ M *ᵥ v ≤ s) :
    pdeF n k 1 p M ≤ pdeF n k L p M + (n:ℝ) * (s*L) := by
  have hn : 0 ≤ (n:ℝ) * (s*L) := by
    have : 0 < L := by linarith
    positivity
  rw [asInf, asInf]
  rcases (costs k L p M).eq_empty_or_nonempty with he|he
  · have eq := Set.eq_empty_of_subset_empty (show costs k 1 p M ⊆ ∅ by rw [← he]; exact costLE hl)
    rw [eq, he]
    exact le_add_of_nonneg_right hn
  rw [← sub_le_iff_le_add]
  apply le_csInf he
  rintro x ⟨A,ha,rfl⟩
  obtain ⟨U,ht,hu,d,rfl⟩ := factor ha.1
  have hb := clipped ht hu ha
  have hle := csInf_le (costLower (k := k) zero_le_one p M hM)
    (show -(1/2:ℝ) * (M * spec U (mask d)).trace ∈ costs k 1 p M from ⟨_,hb,rfl⟩)
  linarith only [hle, loss hl hs hm ht ha, hn]
end
end CapComparison

namespace CapComparison
open Matrix Set OMA.S_finance_relative_arbitrage_eigenvalue_bound
noncomputable section
variable {n k : ℕ} {L : ℝ} {U : Mat n} {d p : Vec n}

variable {M N : Mat n} {q : Vec n} {r s : ℝ}

def vals (k : ℕ) (L : ℝ) (p : Vec n) (M : Mat n) (r : ℝ) : Set ℝ :=
  {x | ∃ q N, Near p M r q N ∧ x = pdeF n k L q N}

lemma memVals (h : Mᵀ = M) (hr : 0 < r) :
    pdeF n k L p M ∈ vals k L p M r :=
  ⟨p,M,⟨h,by simpa using fun _ : Fin n => hr,by simpa using fun _ _ : Fin n => hr⟩,rfl⟩

lemma vBdd (hl : 0 ≤ L) (p : Vec n) (M : Mat n) (hr : 0 < r) :
    BddBelow (vals k L p M r) ∧ BddAbove (vals k L p M r) := by
  obtain ⟨c,hc,hb⟩ := boundedQ (p := p) M hr
  have b : ∀ x ∈ vals k L p M r, |x| ≤ (n:ℝ) * (c*L) := by
    rintro _ ⟨q,N,hn,rfl⟩
    exact valueBound hl hc (hb q N hn)
  exact ⟨⟨_, fun _ hx => (abs_le.mp (b _ hx)).1⟩, ⟨_, fun _ hx => (abs_le.mp (b _ hx)).2⟩⟩

def regular (f : Set ℝ → ℝ) (k : ℕ) (L : ℝ) (p : Vec n) (M : Mat n) : Set ℝ :=
  {x | ∃ r > (0:ℝ), x = f (vals k L p M r)}

lemma lowEq : pdeFLower n k L p M = sSup (regular sInf k L p M) := by
  unfold pdeFLower regular vals Near
  simp only [and_assoc]

lemma highEq : pdeFUpper n k L p M = sInf (regular sSup k L p M) := by
  unfold pdeFUpper regular vals Near
  simp only [and_assoc]

lemma active (f : Set ℝ → ℝ) : (regular f k L p M).Nonempty :=
  ⟨_,1,one_pos,rfl⟩

lemma regLo (hl : 0 ≤ L) (p : Vec n) (h : Mᵀ = M) : BddBelow (regular sSup k L p M) := by
  refine ⟨pdeF n k L p M, ?_⟩
  rintro _ ⟨r,hr,rfl⟩
  exact le_csSup (vBdd hl p M hr).2 (memVals h hr)

lemma regHi (hl : 0 ≤ L) (p : Vec n) (h : Mᵀ = M) : BddAbove (regular sInf k L p M) := by
  refine ⟨pdeF n k L p M, ?_⟩
  rintro _ ⟨r,hr,rfl⟩
  exact csInf_le (vBdd hl p M hr).1 (memVals h hr)

lemma lower (hl : 1 ≤ L) (p : Vec n) (h : Mᵀ = M) :
    pdeFLower n k L p M ≤ pdeFLower n k 1 p M := by
  rw [lowEq, lowEq]
  apply csSup_le (active _)
  rintro _ ⟨r,hr,rfl⟩
  apply le_trans _ (le_csSup (regHi zero_le_one p h)
    (show sInf (vals k 1 p M r) ∈ regular sInf k 1 p M from ⟨r,hr,rfl⟩))
  apply le_csInf ⟨_, memVals h hr⟩
  rintro _ ⟨q,N,hn,rfl⟩
  exact le_trans (csInf_le (vBdd (zero_le_one.trans hl) p M hr).1 ⟨q,N,hn,rfl⟩)
    (numLE hl q hn.1)

lemma upper (hl : 1 ≤ L) (p : Vec n) (h : Mᵀ = M) :
    pdeFUpper n k L p M ≤ pdeFUpper n k 1 p M := by
  rw [highEq, highEq]
  apply le_csInf (active _)
  rintro _ ⟨r,hr,rfl⟩
  apply le_trans (csInf_le (regLo (zero_le_one.trans hl) p h)
    (show sSup (vals k L p M r) ∈ regular sSup k L p M from ⟨r,hr,rfl⟩))
  apply csSup_le ⟨_, memVals h hr⟩
  rintro _ ⟨q,N,hn,rfl⟩
  exact le_trans (numLE hl q hn.1)
    (le_csSup (vBdd zero_le_one p M hr).2 ⟨q,N,hn,rfl⟩)

lemma reverseUpper (hl : 1 ≤ L) (h : Mᵀ = M)
    (ht : ∀ v : Vec n, v ⬝ᵥ p = 0 → v ⬝ᵥ M *ᵥ v ≤ 0) :
    pdeFUpper n k 1 p M ≤ pdeFUpper n k L p M := by
  rw [highEq, highEq]
  apply le_csInf (active _)
  rintro _ ⟨r,hr,rfl⟩
  apply le_of_forall_pos_le_add
  intro ε he
  have hL := zero_lt_one.trans_le hl
  let δ := ε / ((n:ℝ) * L + 1)
  have hd : 0 < δ := by unfold δ; positivity
  have bound : (n:ℝ) * (δ*L) ≤ ε := by
    have eq : δ * ((n:ℝ) * L + 1) = ε := div_mul_cancel₀ _ (by positivity)
    linarith
  obtain ⟨s,hs,hm⟩ := tangent ht hd
  have hp := lt_min hr hs
  apply le_trans (csInf_le (regLo zero_le_one p h)
    (show sSup (vals k 1 p M (min r s)) ∈ regular sSup k 1 p M from ⟨_,hp,rfl⟩))
  apply csSup_le ⟨_, memVals h hp⟩
  rintro _ ⟨q,N,hn,rfl⟩
  refine (numGE hl hd hn.1 (hm q N (hn.mono (min_le_right _ _)))).trans
    (add_le_add ?_ bound)
  exact le_csSup (vBdd hL.le p M hr).2 ⟨q,N,hn.mono (min_le_left _ _),rfl⟩
end
end CapComparison

theorem OMA.solution : OMA.R_finance_relative_arbitrage_eigenvalue_bound_R1.H4 := by
  intro n k _ _ _ L hl p M h
  exact ⟨CapComparison.lower hl p h, fun ht =>
    le_antisymm (CapComparison.upper hl p h) (CapComparison.reverseUpper hl h ht)⟩

