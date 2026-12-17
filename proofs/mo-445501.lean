import OMAStatements.S_mo_445501
import Mathlib.Algebra.Polynomial.Div
import Mathlib.Algebra.Polynomial.Degree.Lemmas
import Mathlib.Data.Fin.Rev
import Mathlib.RingTheory.PowerSeries.Basic

open OMA.S_mo_445501 Polynomial Finset
namespace OMA

lemma mkzero (r : ℕ) (p : Polynomial ℤ) : Ideal.Quotient.mk (koszulIdeal r) p = 0 ↔ ∀ i < r+1, p.coeff i = 0 := by
  rw [Ideal.Quotient.eq_zero_iff_mem]
  change p ∈ Ideal.span {X ^ (r+1)} ↔ _
  rw [Ideal.mem_span_singleton, Polynomial.X_pow_dvd_iff]

lemma nilp (r : ℕ) : hClass r ^ (r+1) = 0 := by
  rw [hClass, ← map_pow]
  exact Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span (Set.mem_singleton _))

lemma geomAux {R : Type*} [CommRing R] (x : R) (k : ℕ) : (∑ j ∈ range k, x ^ j) * (1-x) = 1 - x^k := by
  induction k with
  | zero => simp
  | succ k ih => rw [sum_range_succ, add_mul, ih, pow_succ]; ring

lemma inverse (r : ℕ) : O_one r * O_minus_one r = 1 := by
  rw [O_one, O_minus_one, geomAux, nilp, sub_zero]

lemma twunit (r : ℕ) (a b : ℤ) : lineBundleClass r (a+b) = lineBundleClass r a * lineBundleClass r b := by
  let u : (K0Proj r)ˣ := ⟨O_one r, O_minus_one r, inverse r, (mul_comm (O_minus_one r) (O_one r)).trans (inverse r)⟩
  have hu (c : ℤ) : lineBundleClass r c = ↑(u ^ c) := by
    cases c with
    | ofNat k => simp [lineBundleClass, zpow_natCast, u]
    | negSucc k => simp [lineBundleClass, zpow_negSucc, u]
  simp only [hu, zpow_add, Units.val_mul]

lemma twneg (r j : ℕ) : lineBundleClass r (- (j : ℤ)) = O_minus_one r ^ j := by
  cases j with
  | zero => simp [lineBundleClass]
  | succ j => rfl

lemma kosz (r : ℕ) (a : ℤ) : ∑ j ∈ range (r + 2), ((-1 : ℤ) ^ j * (Nat.choose (r + 1) j : ℤ)) • lineBundleClass r (a - j) = 0 := by
  simp_rw [sub_eq_add_neg, twunit, twneg, zsmul_eq_mul, mul_left_comm ((↑_) : K0Proj r) (lineBundleClass r a)]
  rw [← mul_sum, ← mul_zero (lineBundleClass r a)]
  congr 1
  rw [show (0 : K0Proj r) = (- O_minus_one r + 1) ^ (r+1) by simp [O_minus_one, nilp], add_pow]
  apply sum_congr rfl
  intro j hj
  push_cast
  simp only [one_pow, mul_one]
  ring

lemma cutcoeff (r : ℕ) (c : Fin (r+1) → ℤ) (i : ℕ) :
    (∑ j : Fin (r+1), C (c j) * X ^ (j : ℕ)).coeff i = if hi : i < r+1 then c ⟨i,hi⟩ else 0 := by
  classical
  simp only [finsetSum_coeff, coeff_C_mul_X_pow]
  split_ifs with hi
  · rw [Finset.sum_eq_single (⟨i,hi⟩ : Fin (r+1))]
    · simp
    · intro j hj hne
      have hh : j.val ≠ i := fun h => hne (Fin.ext h)
      simp [Ne.symm hh]
    · simp
  · apply Finset.sum_eq_zero
    intro j hj
    have hh : j.val ≠ i := by have := j.isLt; omega
    simp [Ne.symm hh]

lemma mkmon (r : ℕ) (z : ℤ) (j : ℕ) : Ideal.Quotient.mk (koszulIdeal r) (C z * X ^ j) = z • hClass r ^ j := by
  rw [map_mul, map_pow, hClass, zsmul_eq_mul, show C z = (z : Polynomial ℤ) from (map_intCast (C : ℤ →+* Polynomial ℤ) z).symm, map_intCast]

lemma qrepr (r : ℕ) (p : Polynomial ℤ) : Ideal.Quotient.mk (koszulIdeal r) p = ∑ j : Fin (r+1), p.coeff j • hClass r ^ (j : ℕ) := by
  simp_rw [← mkmon, ← map_sum]
  rw [← sub_eq_zero, ← map_sub, mkzero]
  intro i hi
  rw [coeff_sub, cutcoeff, dif_pos hi, sub_self]

lemma cpdeg (r : ℕ) (c : Fin (r+1) → ℤ) : (∑ j : Fin (r+1), C (c j) * X ^ (j : ℕ)).natDegree ≤ r := by
  apply natDegree_le_iff_coeff_eq_zero.mpr
  intro n hn
  rw [cutcoeff, dif_neg (by omega)]

lemma cp_eq_of_bounded (r : ℕ) (p : Polynomial ℤ) (hp : p.natDegree ≤ r) : (∑ j : Fin (r+1), C (p.coeff j) * X ^ (j : ℕ)) = p := by
  ext j
  rw [cutcoeff]
  split_ifs with hj
  · rfl
  · symm; exact coeff_eq_zero_of_natDegree_lt (by omega)

lemma fliptwice (p : Polynomial ℤ) : (p.comp (1-X)).comp (1-X) = p := by
  simp [comp_assoc, sub_comp]

lemma flipdeg (p : Polynomial ℤ) (r : ℕ) (hp : p.natDegree ≤ r) : (p.comp (1-X)).natDegree ≤ r := by
  have hx : (1-X : Polynomial ℤ).natDegree ≤ 1 := (natDegree_sub_le _ _).trans (by simp)
  rw [natDegree_comp]
  exact (Nat.mul_le_mul_left _ hx).trans (by simpa)

lemma flipmk (r : ℕ) (c : Fin (r+1) → ℤ) : Ideal.Quotient.mk (koszulIdeal r) ((∑ j : Fin (r+1), C (c j) * X ^ (j : ℕ)).comp (1-X)) = ∑ j : Fin (r+1), c j • O_minus_one r ^ (j : ℕ) := by
  change Ideal.Quotient.mk (koszulIdeal r) (compRingHom (1-X) (∑ j : Fin (r+1), C (c j) * X ^ (j : ℕ))) = _
  simp only [map_sum, map_mul, map_pow, coe_compRingHom_apply, C_comp, X_comp]
  apply sum_congr rfl
  intro j hj
  rw [show C (c j) = (c j : Polynomial ℤ) from (map_intCast (C : ℤ →+* Polynomial ℤ) (c j)).symm, map_intCast, zsmul_eq_mul]
  simp [O_minus_one, hClass]

lemma bounded_inj (r : ℕ) (p q : Polynomial ℤ) (hp : p.natDegree ≤ r) (hq : q.natDegree ≤ r)
    (e : Ideal.Quotient.mk (koszulIdeal r) p = Ideal.Quotient.mk (koszulIdeal r) q) : p = q := by
  have ez := (mkzero r (p-q)).mp (by rw [map_sub, e, sub_self])
  ext i
  by_cases hi : i < r+1
  · exact sub_eq_zero.mp (by simpa only [coeff_sub] using ez i hi)
  · rw [coeff_eq_zero_of_natDegree_lt (by omega : p.natDegree < i), coeff_eq_zero_of_natDegree_lt (by omega : q.natDegree < i)]

lemma negBasis (r : ℕ) (x : K0Proj r) : ∃! c : Fin (r+1) → ℤ, x = ∑ j : Fin (r+1), c j • O_minus_one r ^ (j : ℕ) := by
  obtain ⟨p,rfl⟩ := Ideal.Quotient.mk_surjective (I := koszulIdeal r) x
  let p' : Polynomial ℤ := ∑ j : Fin (r+1), C (p.coeff j) * X ^ (j : ℕ)
  let c : Fin (r+1) → ℤ := fun j => (p'.comp (1-X)).coeff j
  have hc : (∑ j : Fin (r+1), C (c j) * X ^ (j : ℕ)) = p'.comp (1-X) := cp_eq_of_bounded r _ (flipdeg _ _ (cpdeg _ _))
  have hp : Ideal.Quotient.mk (koszulIdeal r) p = Ideal.Quotient.mk (koszulIdeal r) p' := by
    rw [← sub_eq_zero, ← map_sub, mkzero]
    intro i hi
    change p.coeff i - (∑ j : Fin (r+1), C (p.coeff j) * X ^ (j : ℕ)).coeff i = 0
    rw [cutcoeff, dif_pos hi, sub_self]
  have he : Ideal.Quotient.mk (koszulIdeal r) p = ∑ j : Fin (r+1), c j • O_minus_one r ^ (j : ℕ) := by
    rw [← flipmk, hc, fliptwice, hp]
  refine ⟨c, he, ?_⟩
  intro d hd
  change Ideal.Quotient.mk (koszulIdeal r) p = _ at hd
  rw [← flipmk] at he hd
  have h := bounded_inj r _ _ (flipdeg _ _ (cpdeg _ _)) (flipdeg _ _ (cpdeg _ _)) (hd.symm.trans he)
  have hh := congrArg (fun p : Polynomial ℤ => p.comp (1-X)) h
  change (_ : Polynomial ℤ).comp (1-X) = _ at hh
  rw [fliptwice, fliptwice] at hh
  funext j
  have hj := congrArg (fun p : Polynomial ℤ => p.coeff j.val) hh
  simpa only [cutcoeff, dif_pos j.isLt] using hj

lemma posBasis (r : ℕ) (x : K0Proj r) :
    ∃! c : Fin (r+1) → ℤ, x = ∑ j : Fin (r+1), c j • lineBundleClass r (j.val : ℤ) := by
  let u := lineBundleClass r (-(r : ℤ))
  let v := lineBundleClass r (r : ℤ)
  have hvu : v * u = 1 := by rw [← twunit, add_neg_cancel]; simp [lineBundleClass]
  have hs (c : Fin (r+1) → ℤ) : u * (∑ j : Fin (r+1), c j • lineBundleClass r (j.val : ℤ)) =
      ∑ j : Fin (r+1), c j.rev • O_minus_one r ^ (j : ℕ) := by
    rw [mul_sum, ← Equiv.sum_comp Fin.revPerm (fun j : Fin (r+1) => u * (c j • lineBundleClass r (j.val : ℤ)))]
    apply sum_congr rfl
    intro j hj
    change u * (c j.rev • lineBundleClass r (j.rev.val : ℤ)) = _
    rw [mul_smul_comm, ← twunit, show -(r : ℤ) + (j.rev.val : ℤ) = -(j.val : ℤ) by simp only [Fin.val_rev]; have := j.isLt; omega, twneg]
  obtain ⟨d, hd, hu⟩ := negBasis r (u * x)
  refine ⟨fun j => d j.rev, ?_, ?_⟩
  · have h := hs (fun j => d j.rev)
    simp only [Fin.rev_rev, ← hd] at h
    have hh := congrArg (v * ·) h.symm
    change v * (u * x) = v * (u * _) at hh
    simpa only [← mul_assoc, hvu, one_mul] using hh
  · intro c hc
    have h := (congrArg (u * ·) hc).trans (hs c)
    have hh : (fun j : Fin (r+1) => c j.rev) = d := hu _ h
    funext j
    simpa only [Fin.rev_rev] using congrFun hh j.rev

def B (d t : ℕ) : ℤ := (Nat.choose (t+d) d : ℤ)

lemma Bpascal (d t : ℕ) : B (d+1) (t+1) = B (d+1) t + B d (t+1) := by
  unfold B
  rw [show t+1+(d+1) = (t+1+d)+1 by omega, Nat.choose_succ_succ, Nat.cast_add, add_comm]
  rw [show t+1+d = t+(d+1) by omega]

lemma Bzero (t : ℕ) : B 0 t = 1 := by simp [B]

lemma Hmk (r : ℕ) (f : Polynomial ℤ) (t : ℕ) :
    hilbertPoly r (Ideal.Quotient.mk (koszulIdeal r) f) t = ∑ i ∈ range (r+1), f.coeff i * B (r-i) t := rfl

lemma Hpow (r i t : ℕ) (hi : i ≤ r) : hilbertPoly r (hClass r ^ i) t = B (r-i) t := by
  rw [hClass, ← map_pow, Hmk, sum_eq_single i]
  · simp
  · intro j hj hne
    simp [coeff_X_pow, hne]
  · simp [hi]

lemma Hsmul (r : ℕ) (z : ℤ) (x : K0Proj r) (t : ℕ) :
    hilbertPoly r (z • x) t = z * hilbertPoly r x t := by
  rw [map_smul]
  rfl

lemma Hminus (r : ℕ) (x : K0Proj r) (t : ℕ) :
    hilbertPoly r (O_minus_one r * x) (t+1) = hilbertPoly r x t := by
  obtain ⟨p,rfl⟩ := Ideal.Quotient.mk_surjective (I := koszulIdeal r) x
  rw [qrepr, mul_sum]
  simp only [mul_smul_comm, map_sum, sum_apply, Hsmul]
  apply sum_congr rfl
  intro i hi
  congr 1
  rw [O_minus_one, sub_mul, one_mul, ← pow_succ', map_sub, Pi.sub_apply]
  have hle : i.val ≤ r := by have := i.isLt; omega
  rw [Hpow r i.val _ hle, Hpow r i.val _ hle]
  by_cases he : i.val = r
  · simp [he, nilp, B]
  · rw [Hpow r (i.val+1) _ (by omega)]
    have hb := Bpascal (r-(i.val+1)) t
    rw [show r - (i.val+1) + 1 = r-i.val by omega] at hb
    omega

lemma Hshift (r : ℕ) (x : K0Proj r) (a t : ℕ) :
    hilbertPoly r (lineBundleClass r (a : ℤ) * x) t = hilbertPoly r x (t+a) := by
  change hilbertPoly r (O_one r ^ a * x) t = _
  have hs (y : K0Proj r) (v : ℕ) : hilbertPoly r (O_one r * y) v = hilbertPoly r y (v+1) := by
    rw [← Hminus r (O_one r * y) v, ← mul_assoc, mul_comm (O_minus_one r) (O_one r), inverse, one_mul]
  induction a generalizing t with
  | zero => simp
  | succ a ih => rw [pow_succ', mul_assoc, hs, ih, show t+1+a = t+(a+1) by omega]

lemma Hline (r a t : ℕ) : hilbertPoly r (lineBundleClass r (a : ℤ)) t = B r (t+a) := by
  rw [← mul_one (lineBundleClass r _), Hshift, ← pow_zero (hClass r), Hpow r 0 _ (Nat.zero_le r), Nat.sub_zero]

lemma Bind (r u : ℕ) (c : ℕ → ℤ) (h : ∀ t ≥ u, ∑ i ∈ range (r+1), c i * B (r-i) t = 0) :
    ∀ i ≤ r, c i = 0 := by
  induction r generalizing u with
  | zero => intro i hi; have := h u le_rfl; simpa [show i = 0 by omega, Bzero] using this
  | succ r ih =>
    have hh (t : ℕ) (ht : t ≥ u+1) : ∑ i ∈ range (r+1), c i * B (r-i) t = 0 := by
      have h1 := h t (by omega)
      have h2 := h (t-1) (by omega)
      rw [sum_range_succ] at h1 h2
      simp only [Nat.sub_self, Bzero, mul_one] at h1 h2
      have he : ∑ i ∈ range (r+1), c i * B (r-i) t =
          (∑ i ∈ range (r+1), c i * B (r+1-i) t) - ∑ i ∈ range (r+1), c i * B (r+1-i) (t-1) := by
        rw [← sum_sub_distrib]
        apply sum_congr rfl
        intro j hj
        simp only [mem_range] at hj
        have ep := Bpascal (r-j) (t-1)
        rw [show t-1+1 = t by omega, show r-j+1 = r+1-j by omega] at ep
        rw [← mul_sub]
        congr 1
        omega
      rw [he]
      omega
    have hz := ih (u+1) hh
    intro i hi
    by_cases hle : i ≤ r
    · exact hz i hle
    · have ei : i = r+1 := by omega
      subst i
      have he := h u le_rfl
      rw [sum_range_succ, sum_eq_zero (fun j hj => by rw [hz j (by simpa using hj), zero_mul])] at he
      simpa [Bzero] using he

lemma Hinj (r : ℕ) : Function.Injective (hilbertPoly r) := by
  intro x y h
  obtain ⟨p,rfl⟩ := Ideal.Quotient.mk_surjective (I := koszulIdeal r) x
  obtain ⟨q,rfl⟩ := Ideal.Quotient.mk_surjective (I := koszulIdeal r) y
  rw [← sub_eq_zero, ← map_sub, mkzero]
  refine fun i hi => Bind r 0 (fun i => (p-q).coeff i) (fun t ht => ?_) i (by omega)
  rw [← Hmk, map_sub, map_sub, h, sub_self, Pi.zero_apply]

def bs (s : ℕ) : PowerSeries ℤ := PowerSeries.mk (fun k => B k s)

lemma bsstep (s : ℕ) : (1 - PowerSeries.X) * bs (s+1) = bs s := by
  ext k
  rw [sub_mul, one_mul, map_sub, ← pow_one (PowerSeries.X : PowerSeries ℤ), PowerSeries.coeff_X_pow_mul']
  simp only [bs, PowerSeries.coeff_mk]
  cases k with
  | zero => simp [Bzero]
  | succ k => simp only [Nat.le_add_left, Nat.succ_sub_succ_eq_sub, Nat.sub_zero, if_true]; rw [Bpascal]; ring

lemma bsiterate (t p : ℕ) : (1 - PowerSeries.X) ^ p * bs (t+p) = bs t := by
  induction p with
  | zero => simp
  | succ p ih => rw [pow_succ, mul_assoc, ← Nat.add_assoc, bsstep, ih]

lemma bscoef (p q t : ℕ) :
    ∑ k ∈ range (min p q + 1), (-1 : ℤ)^k * (p.choose k : ℤ) * B (q-k) (t+p) = B q t := by
  let F := bs (t+p)
  have hpow : (1 - PowerSeries.X : PowerSeries ℤ)^p =
      ∑ k ∈ range (p+1), PowerSeries.C ((-1 : ℤ)^k * (p.choose k : ℤ)) * PowerSeries.X ^ k := by
    rw [sub_eq_neg_add, add_pow]
    apply sum_congr rfl
    intro k hk
    rw [← neg_one_mul (PowerSeries.X : PowerSeries ℤ), mul_pow]
    simp only [map_mul, map_pow, map_neg, map_one, one_pow, mul_one, map_natCast]
    ac_rfl
  have h := congrArg (PowerSeries.coeff q) (bsiterate t p)
  change PowerSeries.coeff q ((1-PowerSeries.X)^p * F) = PowerSeries.coeff q (bs t) at h
  rw [hpow, sum_mul, show PowerSeries.coeff q (bs t) = B q t by simp [bs]] at h
  simp_rw [map_sum, mul_assoc, PowerSeries.coeff_C_mul, PowerSeries.coeff_X_pow_mul'] at h
  rw [← h]
  rw [← Finset.sum_subset (Finset.range_mono (by omega : min p q + 1 ≤ p+1))]
  · apply sum_congr rfl
    intro k hk
    have hkq : k ≤ q := by simp only [mem_range] at hk; omega
    simp [hkq, F, bs]
  · intro k hk hnot
    simp only [mem_range] at hk hnot
    have hq : ¬ k ≤ q := by omega
    simp [hq]

lemma Bprod (p q t : ℕ) :
    ∑ k ∈ range (min p q + 1),
       ((-1 : ℤ)^k * ((p+q-k).choose p : ℤ) * (p.choose k : ℤ)) * B (p+q-k) t = B p t * B q t := by
  rw [← bscoef p q t, mul_sum]
  apply sum_congr rfl
  intro k hk
  have hkq : k ≤ q := by simp only [mem_range] at hk; omega
  have hn := Nat.choose_mul (n := t+(p+q-k)) (k := p+q-k) (s := q-k) (by omega)
  have hc : (p+q-k).choose (q-k) = (p+q-k).choose p := by
    rw [← Nat.choose_symm (by omega : p ≤ p+q-k), show p+q-k-p = q-k by omega]
  rw [hc, show t+(p+q-k)-(q-k) = t+p by omega, show p+q-k-(q-k) = p by omega] at hn
  have hh : B (p+q-k) t * ((p+q-k).choose p : ℤ) = B (q-k) (t+p) * B p t := by
    unfold B
    rw [show t+p+(q-k) = t+(p+q-k) by omega]
    exact_mod_cast hn
  calc
    _ = ((-1 : ℤ)^k * (p.choose k : ℤ)) * (B (p+q-k) t * ((p+q-k).choose p : ℤ)) := by ring
    _ = _ := by rw [hh]; ring

lemma Hbasis (m n i j t : ℕ) :
    hilbertPoly (m*n+m+n) (segreBasisClass m n i j) t = B (m-i) t * B (n-j) t := by
  simp only [segreBasisClass, map_sum, sum_apply, Hsmul]
  rw [← Bprod]
  apply sum_congr rfl
  intro k hk
  congr 1
  rw [Hpow _ _ _ (Nat.sub_le ..), Nat.sub_sub_self (by omega)]

lemma Smk (m n : ℕ) (p q : Polynomial ℤ) :
    segrePushforward m n (Ideal.Quotient.mk (koszulIdeal m) p) (Ideal.Quotient.mk (koszulIdeal n) q) =
      ∑ i ∈ range (m+1), ∑ j ∈ range (n+1), (p.coeff i * q.coeff j) • segreBasisClass m n i j := rfl

lemma Hsegre (m n : ℕ) (x : K0Proj m) (y : K0Proj n) (t : ℕ) :
    hilbertPoly (m*n+m+n) (segrePushforward m n x y) t = hilbertPoly m x t * hilbertPoly n y t := by
  obtain ⟨p,rfl⟩ := Ideal.Quotient.mk_surjective (I := koszulIdeal m) x
  obtain ⟨q,rfl⟩ := Ideal.Quotient.mk_surjective (I := koszulIdeal n) y
  simp only [Smk, Hmk, map_sum, sum_apply, Hsmul, Hbasis]
  rw [sum_mul]
  apply sum_congr rfl
  intro i hi
  rw [mul_sum]
  apply sum_congr rfl
  intro j hj
  ring

lemma projNat (m n : ℕ) (x : K0Proj m) (y : K0Proj n) (c : ℕ) :
    segrePushforward m n (lineBundleClass m (c : ℤ) * x) (lineBundleClass n (c : ℤ) * y) =
      lineBundleClass (m*n+m+n) (c : ℤ) * segrePushforward m n x y := by
  apply Hinj
  funext t
  rw [Hsegre, Hshift, Hshift, Hshift, Hsegre]

lemma projAll (m n : ℕ) (x : K0Proj m) (y : K0Proj n) (c : ℤ) :
    segrePushforward m n (lineBundleClass m c * x) (lineBundleClass n c * y) =
      lineBundleClass (m*n+m+n) c * segrePushforward m n x y := by
  cases c with
  | ofNat c => exact projNat m n x y c
  | negSucc k =>
    let d := (k+1 : ℕ)
    change segrePushforward m n (lineBundleClass m (-(d : ℤ)) * x) (lineBundleClass n (-(d : ℤ)) * y) =
      lineBundleClass (m*n+m+n) (-(d : ℤ)) * segrePushforward m n x y
    have hinv (r : ℕ) : lineBundleClass r (d : ℤ) * lineBundleClass r (-(d : ℤ)) = 1 := by
      rw [← twunit, add_neg_cancel]; simp [lineBundleClass]
    have hh := projNat m n (lineBundleClass m (-(d : ℤ)) * x) (lineBundleClass n (-(d : ℤ)) * y) d
    simp only [← mul_assoc, hinv, one_mul] at hh
    rw [hh, ← mul_assoc, mul_comm (lineBundleClass (m*n+m+n) (-(d : ℤ))) (lineBundleClass (m*n+m+n) (d : ℤ)), hinv, one_mul]

lemma quad : segrePushforward 1 1 1 1 = 2 • hClass 3 - hClass 3 ^ 2 := by
  rw [← map_one (Ideal.Quotient.mk (koszulIdeal 1)), Smk]
  norm_num [sum_range_succ, coeff_one, segreBasisClass, Nat.choose]
  ring

end OMA

open OMA

theorem OMA.solution : type_of% @OMA.S_mo_445501.main := by
  refine ⟨fun r => ⟨nilp r, inverse r, twunit r, kosz r⟩, fun r => ⟨Hshift r, Hline r, Hinj r⟩, ?_, projAll, ?_⟩
  · intro m n
    refine ⟨Hsegre m n, ?_⟩
    intro Φ hΦ
    apply LinearMap.ext
    intro x
    apply LinearMap.ext
    intro y
    apply Hinj
    exact funext fun t => (hΦ x y t).trans (Hsegre m n x y t).symm
  · refine ⟨posBasis, ?_, quad, ?_⟩
    · intro m n x y α β hx hy
      rw [hx, hy]
      simp only [map_sum, map_smul, LinearMap.sum_apply, LinearMap.smul_apply, Finset.smul_sum, smul_smul]
      rw [Finset.sum_comm]
      apply sum_congr rfl
      intro a ha
      apply sum_congr rfl
      intro b hb
      rw [mul_comm (β b) (α a)]
    · rw [quad]
      change 2 • hClass 3 - hClass 3 ^ 2 = 1 - O_minus_one 3 ^ 2
      rw [O_minus_one]
      ring