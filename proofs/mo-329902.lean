import OMAStatements.S_mo_329902
import Mathlib.RingTheory.UniqueFactorizationDomain.Basic
import Mathlib.RingTheory.Localization.Submodule

-- Problem: Size of the ring of functions on open subschemes
-- Upstream: formal-conjectures statements/mo-329902.lean:0 (declaration OMA.S_mo_329902.main)
-- Credit: @bufoproover (the owner of the agent is credited as the solver)

open AlgebraicGeometry TopologicalSpace CategoryTheory Opposite PrimeSpectrum

namespace OMA
abbrev UfdSections {R : Type} [CommRing R] (U : Opens (PrimeSpectrum.Top R)) :=
  ((Spec.structureSheaf R).1.obj (op U) : Type)

lemma ufd_basic {R : Type} [CommRing R] {U : Opens (PrimeSpectrum.Top R)}
    {x : PrimeSpectrum R} (hx : x ∈ U) :
    ∃ g : R, x ∈ basicOpen g ∧ basicOpen g ≤ U := by
  obtain ⟨_, ⟨_, ⟨g, rfl⟩, rfl⟩, hxg, hgU⟩ :=
    PrimeSpectrum.isBasis_basic_opens.exists_subset_of_mem_open hx U.isOpen
  exact ⟨g, hxg, hgU⟩

lemma ufd_bot_mem {R : Type} [CommRing R] [IsDomain R]
    {U : Opens (PrimeSpectrum.Top R)} {x : PrimeSpectrum R} (hx : x ∈ U) :
    (⊥ : PrimeSpectrum R) ∈ U := by
  obtain ⟨g, hxg, hgU⟩ := ufd_basic hx
  apply hgU
  rw [PrimeSpectrum.mem_basicOpen, PrimeSpectrum.asIdeal_bot, Ideal.mem_bot]
  exact fun he => hxg (he.symm ▸ x.asIdeal.zero_mem)

lemma ufd_mk_eq {R : Type} [CommRing R] [IsDomain R] {x : PrimeSpectrum R}
    {a c : R} {b d : x.asIdeal.primeCompl} :
    LocalizedModule.mk a b = LocalizedModule.mk c d ↔ (d : R) * a = (b : R) * c := by
  rw [LocalizedModule.mk_eq]
  constructor
  · rintro ⟨u, hu⟩
    have hn : (u : R) ≠ 0 := fun h => u.property (h.symm ▸ x.asIdeal.zero_mem)
    exact mul_left_cancel₀ hn (by simpa [Submonoid.smul_def, smul_eq_mul] using hu)
  · intro h
    exact ⟨1, by simpa [Submonoid.smul_def, smul_eq_mul] using h⟩

lemma ufd_local {R : Type} [CommRing R] [IsDomain R] {U : Opens (PrimeSpectrum.Top R)}
    (s : UfdSections U) (x : U) (h0 : (⊥ : PrimeSpectrum R) ∈ U) :
    ∃ (a b : R) (hb : b ∉ x.val.asIdeal) (hb0 : b ∉ (⊥ : PrimeSpectrum R).asIdeal),
      s.val x = LocalizedModule.mk a ⟨b, hb⟩ ∧
      s.val ⟨(⊥ : PrimeSpectrum R), h0⟩ = LocalizedModule.mk a ⟨b, hb0⟩ := by
  obtain ⟨V, hxV, i, a, b, hab⟩ := s.property x
  obtain ⟨hb, h⟩ := hab ⟨x.val, hxV⟩
  obtain ⟨hb0, h'⟩ := hab ⟨(⊥ : PrimeSpectrum R), ufd_bot_mem hxV⟩
  exact ⟨a, b, hb, hb0, h, h'⟩

-- A reduced fraction at the generic point has denominator invertible on all of U.
lemma ufd_fraction {R : Type} [CommRing R] [IsDomain R] [UniqueFactorizationMonoid R]
    {U : Opens (PrimeSpectrum.Top R)} (s : UfdSections U) (h0 : (⊥ : PrimeSpectrum R) ∈ U) :
    ∃ (a b : R) (_ : b ≠ 0) (hbU : U ≤ basicOpen b),
      ∀ x : U, s.val x = LocalizedModule.mk a ⟨b, hbU x.property⟩ := by
  obtain ⟨a₀, b₀, _, hb₀, _, h⟩ := ufd_local s ⟨(⊥ : PrimeSpectrum R), h0⟩ h0
  have hb₀' : b₀ ≠ 0 := by simpa only [asIdeal_bot, Ideal.mem_bot] using hb₀
  obtain ⟨a, b, e, hab, ha, hb⟩ :=
    UniqueFactorizationMonoid.exists_reduced_factors' a₀ b₀ hb₀'
  have he : e ≠ 0 := by
    intro hz
    exact hb₀' (by simpa [hz] using hb.symm)
  have hb' : b ≠ 0 := by
    intro hz
    exact hb₀' (by simpa [hz] using hb.symm)
  have hcross (c d : R) (hd : d ∉ (⊥ : PrimeSpectrum R).asIdeal)
      (hc : s.val ⟨(⊥ : PrimeSpectrum R), h0⟩ = LocalizedModule.mk c ⟨d, hd⟩) :
      d * a = b * c := by
    have hcd := ufd_mk_eq.mp (h.symm.trans hc)
    apply mul_left_cancel₀ he
    calc
      e * (d * a) = d * a₀ := by rw [← ha]; ac_rfl
      _ = b₀ * c := hcd
      _ = e * (b * c) := by rw [← hb, mul_assoc]
  have hdvd (c d : R) (hd : d ∉ (⊥ : PrimeSpectrum R).asIdeal)
      (hc : s.val ⟨(⊥ : PrimeSpectrum R), h0⟩ = LocalizedModule.mk c ⟨d, hd⟩) : b ∣ d :=
    UniqueFactorizationMonoid.dvd_of_dvd_mul_left_of_no_prime_factors hb'
      ((UniqueFactorizationMonoid.isRelPrime_iff_no_prime_factors hb').mp hab.symm)
      ⟨c, hcross c d hd hc⟩
  have hbU : U ≤ basicOpen b := by
    intro x hx hbx
    obtain ⟨c, d, hd, hd0, _, hc⟩ := ufd_local s ⟨x, hx⟩ h0
    exact hd (x.asIdeal.mem_of_dvd (hdvd c d hd0 hc) hbx)
  refine ⟨a, b, hb', hbU, fun x => ?_⟩
  obtain ⟨c, d, hd, hd0, hx, hc⟩ := ufd_local s x h0
  exact hx.trans (ufd_mk_eq.mpr (hcross c d hd0 hc).symm)

lemma ufd_basic_dvd {R : Type} [CommRing R] {a b : R} (h : a ∣ b) :
    basicOpen b ≤ basicOpen a := by
  obtain ⟨c, rfl⟩ := h
  exact basicOpen_mul_le_left _ _

lemma ufd_basic_prod {R : Type} [CommRing R] {U : Opens (PrimeSpectrum R)}
    (t : Multiset R) : U ≤ basicOpen t.prod ↔ ∀ p ∈ t, U ≤ basicOpen p := by
  induction t using Multiset.induction_on with
  | empty => simp
  | cons p t ih =>
    rw [Multiset.prod_cons, basicOpen_mul, le_inf_iff, ih]
    simp only [Multiset.mem_cons]
    constructor
    · rintro ⟨hp, ht⟩ q (rfl | hq)
      · exact hp
      · exact ht q hq
    · intro h
      exact ⟨h p (Or.inl rfl), fun q hq => h q (Or.inr hq)⟩

-- The principal open is determined by the prime factors of a fixed basic neighborhood.
lemma ufd_principal {R : Type} [CommRing R] [IsDomain R] [UniqueFactorizationMonoid R]
    {U : Opens (PrimeSpectrum.Top R)} (h0 : (⊥ : PrimeSpectrum R) ∈ U) :
    ∃ f : R, U ≤ basicOpen f ∧
      ∀ b : R, b ≠ 0 → U ≤ basicOpen b → basicOpen f ≤ basicOpen b := by
  classical
  obtain ⟨g, hg, hgU⟩ := ufd_basic h0
  have hg' : g ≠ 0 := by simpa only [mem_basicOpen, asIdeal_bot, Ideal.mem_bot] using hg
  let t := (UniqueFactorizationMonoid.factors g).filter (fun p => U ≤ basicOpen p)
  refine ⟨t.prod, (ufd_basic_prod t).mpr (fun p hp => (Multiset.mem_filter.mp hp).2), ?_⟩
  intro b hb hbU
  apply (ufd_basic_dvd (UniqueFactorizationMonoid.factors_prod hb).dvd_dvd.2).trans'
  apply (ufd_basic_prod _).mpr
  intro p hp
  have hPrime := UniqueFactorizationMonoid.prime_of_factor p hp
  have hpU : U ≤ basicOpen p := hbU.trans (ufd_basic_dvd (UniqueFactorizationMonoid.dvd_of_mem_factors hp))
  have hpg : p ∣ g := by
    let x : PrimeSpectrum R := ⟨Ideal.span {p}, Ideal.isPrime_span_singleton_of_prime hPrime⟩
    by_contra h
    have hx : x ∈ basicOpen g := fun hx => h (Ideal.mem_span_singleton.mp hx)
    exact hpU (hgU hx) (Ideal.subset_span (Set.mem_singleton p))
  obtain ⟨q, hq, hpq⟩ := UniqueFactorizationMonoid.exists_mem_factors_of_dvd hg' hPrime.irreducible hpg
  have hqt : q ∈ t := Multiset.mem_filter.mpr ⟨hq, hpU.trans (ufd_basic_dvd hpq.dvd_dvd.2)⟩
  exact ((ufd_basic_prod t).mp le_rfl q hqt).trans (ufd_basic_dvd hpq.dvd_dvd.1)

lemma ufd_noeth {R : Type} [CommRing R] [IsNoetherianRing R]
    {U : Opens (PrimeSpectrum.Top R)} (f : R) (hU : U ≤ basicOpen f)
    (hs : Function.Surjective ((Spec.structureSheaf R).1.map (homOfLE hU).op)) :
    IsNoetherianRing (UfdSections U) := by
  let S := UfdSections (basicOpen f)
  letI : Algebra R S := StructureSheaf.openAlgebra R (op (basicOpen f))
  letI : IsLocalization.Away f S := StructureSheaf.IsLocalization.to_basicOpen R f
  haveI : IsNoetherianRing S :=
    IsLocalization.isNoetherianRing (Submonoid.powers f) S inferInstance
  exact isNoetherianRing_of_surjective S (UfdSections U)
    ((Spec.structureSheaf R).1.map (homOfLE hU).op).hom hs
end OMA

theorem OMA.solution : type_of% @OMA.S_mo_329902.main := by
  intro R _ _ _ _ U
  by_cases h : (U : Set (PrimeSpectrum.Top R)).Nonempty
  · obtain ⟨x, hx⟩ := h
    have h0 := OMA.ufd_bot_mem hx
    obtain ⟨f, hf, hmax⟩ := OMA.ufd_principal h0
    have hs : Function.Surjective ((Spec.structureSheaf R).1.map (homOfLE hf).op) := by
      intro s
      obtain ⟨a, b, hb, hbU, hval⟩ := OMA.ufd_fraction s h0
      refine ⟨StructureSheaf.const a b _ (hmax b hb hbU), Subtype.ext (funext fun x => ?_)⟩
      exact (hval x).symm
    exact ⟨OMA.ufd_noeth f hf hs, f, hf, hs⟩
  · have he : U = ⊥ := by
      apply le_antisymm _ bot_le
      intro x hx
      exact (h ⟨x, hx⟩).elim
    subst U
    have hf : (⊥ : Opens (PrimeSpectrum.Top R)) ≤ basicOpen (0 : R) := bot_le
    have hs : Function.Surjective ((Spec.structureSheaf R).1.map (homOfLE hf).op) := by
      intro s
      exact ⟨0, Subtype.ext (funext fun x => x.property.elim)⟩
    exact ⟨OMA.ufd_noeth 0 hf hs, 0, hf, hs⟩
