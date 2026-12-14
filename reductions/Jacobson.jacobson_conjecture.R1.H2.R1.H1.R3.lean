import OMAReductions.R_Jacobson_jacobson_conjecture_R1_H2_R1

/-!
Consider a maximal two-sided ideal A with J^n A J^n = 0 for some n.
If A is proper, maximize the left and then the right annihilator of a
nonzero ideal B/A. Every nonzero subideal of this layer has the same
two prime annihilators, neither of which contains J.

Either B/A has square zero or it embeds as an ideal in a prime quotient.
In each case the remaining question asks for separation from the least
nonzero ideal at just one finite stage of the filtration on B.
-/

namespace OMA.R_Jacobson_jacobson_conjecture_R1_H2_R1_H1_R3

variable {S : Type} [Ring S]

private theorem twoSup (A B : Ideal S) [A.IsTwoSided] [B.IsTwoSided] :
    (A ⊔ B : Ideal S).IsTwoSided := by
  constructor
  intro x r hx
  obtain ⟨a, ha, b, hb, rfl⟩ := Submodule.mem_sup.mp hx
  rw [add_mul]
  exact Submodule.mem_sup.mpr ⟨_, A.mul_mem_right r ha, _, B.mul_mem_right r hb, rfl⟩

/-- Maximize the acting ideal itself, with a witness on which it acts trivially. -/
private theorem findLayer [IsNoetherianRing S] (A D : Ideal S) [A.IsTwoSided]
    [D.IsTwoSided] (hd : A < D) :
    ∃ B P Q : Ideal S, B.IsTwoSided ∧ P.IsTwoSided ∧ Q.IsTwoSided ∧
      A < B ∧ B ≤ D ∧
      (∀ (C : Ideal S) [C.IsTwoSided], A < C → C ≤ B →
      ∀ (X : Ideal S) [X.IsTwoSided], (X * C ≤ A ↔ X ≤ P) ∧ (C * X ≤ A ↔ X ≤ Q)) := by
  let L : Set (Ideal S) := {X | X.IsTwoSided ∧
    ∃ C : Ideal S, C.IsTwoSided ∧ A < C ∧ C ≤ D ∧ X * C ≤ A}
  have hL : L.Nonempty := ⟨A, inferInstance, D, inferInstance, hd, le_rfl, Ideal.mul_le_left⟩
  obtain ⟨P, ⟨hp, E, he, ae, ed, pe⟩, maxP⟩ :=
    set_has_maximal_iff_noetherian.mpr (inferInstance : IsNoetherian S S) L hL
  let R : Set (Ideal S) := {Y | Y.IsTwoSided ∧
    ∃ C : Ideal S, C.IsTwoSided ∧ A < C ∧ C ≤ E ∧ C * Y ≤ A}
  have hR : R.Nonempty := ⟨A, inferInstance, E, he, ae, le_rfl, Ideal.mul_le_right⟩
  obtain ⟨Q, ⟨hq, B, hb, ab, be, bq⟩, maxQ⟩ :=
    set_has_maximal_iff_noetherian.mpr (inferInstance : IsNoetherian S S) R hR
  refine ⟨B, P, Q, hb, hp, hq, ab, be.trans ed, ?_⟩
  intro C hc ac cb X hx
  have ce := cb.trans be
  have pc : P * C ≤ A := (Ideal.mul_mono_right ce).trans pe
  have cq : C * Q ≤ A := (Ideal.mul_mono_left cb).trans bq
  refine ⟨⟨fun h => ?_, fun h => (Ideal.mul_mono_left h).trans pc⟩,
    ⟨fun h => ?_, fun h => (Ideal.mul_mono_right h).trans cq⟩⟩
  · by_contra hn
    apply maxP (P ⊔ X) ⟨twoSup P X, C, hc, ac, ce.trans ed, ?_⟩
      (lt_of_le_not_ge le_sup_left (fun t => hn (le_sup_right.trans t)))
    rw [Ideal.sup_mul]
    exact sup_le pc h
  · by_contra hn
    apply maxQ (Q ⊔ X) ⟨twoSup Q X, C, hc, ac, ce, ?_⟩
      (lt_of_le_not_ge le_sup_left (fun t => hn (le_sup_right.trans t)))
    rw [Ideal.mul_sup]
    exact sup_le cq h

private theorem primes {A B P Q : Ideal S} [A.IsTwoSided] [B.IsTwoSided]
    (ab : A < B) (h : (∀ (C : Ideal S) [C.IsTwoSided], A < C → C ≤ B →
      ∀ (X : Ideal S) [X.IsTwoSided], (X * C ≤ A ↔ X ≤ P) ∧ (C * X ≤ A ↔ X ≤ Q))) :
    (P ≠ ⊤ ∧ ∀ (X Y : Ideal S) [X.IsTwoSided] [Y.IsTwoSided], X * Y ≤ P → X ≤ P ∨ Y ≤ P) ∧
    (Q ≠ ⊤ ∧ ∀ (X Y : Ideal S) [X.IsTwoSided] [Y.IsTwoSided], X * Y ≤ Q → X ≤ Q ∨ Y ≤ Q) := by
  have atB := h B ab le_rfl
  constructor
  · constructor
    · intro eq
      have htop := (atB ⊤).1.mpr eq.ge
      rw [Ideal.top_mul] at htop
      exact ab.not_ge htop
    intro X Y _ _ xy
    by_cases y : Y ≤ P
    · exact Or.inr y
    have ac : A < A ⊔ Y * B :=
      lt_of_le_not_ge le_sup_left (fun t => y ((atB Y).1.mp (le_sup_right.trans t)))
    let := twoSup A (Y * B)
    left
    apply (h _ ac (sup_le ab.le Ideal.mul_le_right) X).1.mp
    rw [Ideal.mul_sup, ← Ideal.mul_assoc]
    exact sup_le Ideal.mul_le_right ((atB _).1.mpr xy)
  · constructor
    · intro eq
      have htop := (atB ⊤).2.mpr eq.ge
      rw [Ideal.mul_top] at htop
      exact ab.not_ge htop
    intro X Y _ _ xy
    by_cases x : X ≤ Q
    · exact Or.inl x
    have ac : A < A ⊔ B * X :=
      lt_of_le_not_ge le_sup_left (fun t => x ((atB X).2.mp (le_sup_right.trans t)))
    let := twoSup A (B * X)
    right
    apply (h _ ac (sup_le ab.le Ideal.mul_le_left) Y).2.mp
    rw [Ideal.sup_mul, Ideal.mul_assoc]
    exact sup_le Ideal.mul_le_left ((atB _).2.mpr xy)

/-- If multiplication survives on the layer, the two primes coincide and the
map from B/A into S/P has trivial kernel. -/
private theorem faithful {A B P Q : Ideal S} [A.IsTwoSided] [B.IsTwoSided]
    [P.IsTwoSided] [Q.IsTwoSided] (ab : A < B) (h : (∀ (C : Ideal S) [C.IsTwoSided], A < C → C ≤ B →
      ∀ (X : Ideal S) [X.IsTwoSided], (X * C ≤ A ↔ X ≤ P) ∧ (C * X ≤ A ↔ X ≤ Q)))
    (hne : ¬ B * B ≤ A) : B ⊓ P = A ∧ P = Q := by
  have atB := h B ab le_rfl
  have ap : A ≤ P := (atB A).1.mp Ideal.mul_le_left
  have aq : A ≤ Q := (atB A).2.mp Ideal.mul_le_right
  have both (X : Ideal S) [X.IsTwoSided] : (B ⊓ X : Ideal S).IsTwoSided := by
    constructor
    intro x r hx
    exact ⟨B.mul_mem_right r hx.1, X.mul_mem_right r hx.2⟩
  let := both P
  let := both Q
  have bp : B ⊓ P ≤ A := by
    by_contra hn
    have lt := lt_of_le_not_ge (le_inf ab.le ap) hn
    have small : (B ⊓ P) * B ≤ A := (atB _).1.mpr inf_le_right
    exact hne ((atB B).2.mpr ((h _ lt inf_le_left B).2.mp small))
  have bq : B ⊓ Q ≤ A := by
    by_contra hn
    have lt := lt_of_le_not_ge (le_inf ab.le aq) hn
    have small : B * (B ⊓ Q) ≤ A := (atB _).2.mpr inf_le_right
    exact hne ((atB B).1.mpr ((h _ lt inf_le_left B).1.mp small))
  refine ⟨le_antisymm bp (le_inf ab.le ap), le_antisymm ?_ ?_⟩
  · exact (atB P).2.mp ((le_inf Ideal.mul_le_left Ideal.mul_le_right).trans bp)
  · exact (atB Q).1.mp ((le_inf Ideal.mul_le_right Ideal.mul_le_left).trans bq)

private theorem step (B : Ideal S) (n : ℕ) :
    Ring.jacobson S ^ (n+1) * B * Ring.jacobson S ^ (n+1) =
      Ring.jacobson S ^ n * (Ring.jacobson S * B * Ring.jacobson S) * Ring.jacobson S ^ n := by
  conv_lhs =>
    lhs
    lhs
    rw [Submodule.pow_succ]
  rw [Ideal.IsTwoSided.pow_succ]
  simp only [Ideal.mul_assoc]

private theorem escape {A B : Ideal S}
    (ha : ∃ n, Ring.jacobson S ^ n * A * Ring.jacobson S ^ n = ⊥)
    (hb : ¬ ∃ n, Ring.jacobson S ^ n * B * Ring.jacobson S ^ n = ⊥) :
    ¬ Ring.jacobson S * B * Ring.jacobson S ≤ A := by
  intro le
  obtain ⟨n, hn⟩ := ha
  apply hb
  refine ⟨n+1, ?_⟩
  rw [step]
  exact le_bot_iff.mp ((Ideal.mul_mono_left (Ideal.mul_mono_right le)).trans hn.le)

/-- Separation on a square-zero ideal of S/A with constant annihilators. -/
def H1 : Prop :=
  ∀ (S : Type) [Ring S] [IsNoetherianRing S] [IsRightNoetherianRing S],
  ∀ (M A B P Q : Ideal S) [M.IsTwoSided] [A.IsTwoSided] [B.IsTwoSided]
    [P.IsTwoSided] [Q.IsTwoSided],
    (M ≠ ⊥ ∧ (∀ (I : Ideal S) [I.IsTwoSided], I ≠ ⊥ → M ≤ I) ∧
    M ^ 2 = 0 ∧ Ring.jacobson S * M = 0 ∧ M * Ring.jacobson S = 0 ∧
    (∀ (I : Ideal S) [I.IsTwoSided], I ≠ ⊥ → Jacobson.JacobsonConjectureFor (S ⧸ I)) ∧
    (¬ ∃ f : S ⧸ M →+* S, ∀ q, Ideal.Quotient.mk M (f q) = q) ∧
    ∃ p e : ℕ, p.Prime ∧ 0 < e ∧ ringChar S = p ^ e ∧ (∀ x ∈ M, (p : S) * x = 0)) → M ≤ A → A < B →
    (∃ n, Ring.jacobson S ^ n * A * Ring.jacobson S ^ n = ⊥) →
    (∀ (C : Ideal S) [C.IsTwoSided], A < C → C ≤ B →
      ∀ (X : Ideal S) [X.IsTwoSided], (X * C ≤ A ↔ X ≤ P) ∧ (C * X ≤ A ↔ X ≤ Q)) →
    (P ≠ ⊤ ∧ ∀ (X Y : Ideal S) [X.IsTwoSided] [Y.IsTwoSided], X * Y ≤ P → X ≤ P ∨ Y ≤ P) →
    (Q ≠ ⊤ ∧ ∀ (X Y : Ideal S) [X.IsTwoSided] [Y.IsTwoSided], X * Y ≤ Q → X ≤ Q ∨ Y ≤ Q) →
    ¬ Ring.jacobson S ≤ P → ¬ Ring.jacobson S ≤ Q →
    B * B ≤ A → B ≤ P → B ≤ Q →
    ∃ n, ¬ M ≤ Ring.jacobson S ^ n * B * Ring.jacobson S ^ n

/-- Separation when B/A maps injectively to the prime ring S/P. -/
def H2 : Prop :=
  ∀ (S : Type) [Ring S] [IsNoetherianRing S] [IsRightNoetherianRing S],
  ∀ (M A B P : Ideal S) [M.IsTwoSided] [A.IsTwoSided] [B.IsTwoSided]
    [P.IsTwoSided],
    (M ≠ ⊥ ∧ (∀ (I : Ideal S) [I.IsTwoSided], I ≠ ⊥ → M ≤ I) ∧
    M ^ 2 = 0 ∧ Ring.jacobson S * M = 0 ∧ M * Ring.jacobson S = 0 ∧
    (∀ (I : Ideal S) [I.IsTwoSided], I ≠ ⊥ → Jacobson.JacobsonConjectureFor (S ⧸ I)) ∧
    (¬ ∃ f : S ⧸ M →+* S, ∀ q, Ideal.Quotient.mk M (f q) = q) ∧
    ∃ p e : ℕ, p.Prime ∧ 0 < e ∧ ringChar S = p ^ e ∧ (∀ x ∈ M, (p : S) * x = 0)) → M ≤ A → A < B →
    (∃ n, Ring.jacobson S ^ n * A * Ring.jacobson S ^ n = ⊥) →
    (∀ (C : Ideal S) [C.IsTwoSided], A < C → C ≤ B →
      ∀ (X : Ideal S) [X.IsTwoSided], (X * C ≤ A ↔ X ≤ P) ∧ (C * X ≤ A ↔ X ≤ P)) →
    (P ≠ ⊤ ∧ ∀ (X Y : Ideal S) [X.IsTwoSided] [Y.IsTwoSided], X * Y ≤ P → X ≤ P ∨ Y ≤ P) →
    ¬ Ring.jacobson S ≤ P → ¬ B * B ≤ A → B ⊓ P = A →
    ∃ n, ¬ M ≤ Ring.jacobson S ^ n * B * Ring.jacobson S ^ n

theorem main : H1 → H2 → OMA.R_Jacobson_jacobson_conjecture_R1_H2_R1.H1 := by
  intro square faithfulCase R _ _ _ M _ nz least sq lm rm quot nonsplit p e hp he hc kill
  have extM : (M ≠ ⊥ ∧ (∀ (I : Ideal R) [I.IsTwoSided], I ≠ ⊥ → M ≤ I) ∧
    M ^ 2 = 0 ∧ Ring.jacobson R * M = 0 ∧ M * Ring.jacobson R = 0 ∧
    (∀ (I : Ideal R) [I.IsTwoSided], I ≠ ⊥ → Jacobson.JacobsonConjectureFor (R ⧸ I)) ∧
    (¬ ∃ f : R ⧸ M →+* R, ∀ q, Ideal.Quotient.mk M (f q) = q) ∧
    ∃ p e : ℕ, p.Prime ∧ 0 < e ∧ ringChar R = p ^ e ∧ (∀ x ∈ M, (p : R) * x = 0)) :=
    ⟨nz, least, sq, lm, rm, quot, nonsplit, p, e, hp, he, hc, kill⟩
  let T : Set (Ideal R) :=
    {A | A.IsTwoSided ∧ M ≤ A ∧ ∃ n, Ring.jacobson R ^ n * A * Ring.jacobson R ^ n = ⊥}
  have init : T.Nonempty := by
    refine ⟨M, inferInstance, le_rfl, 1, ?_⟩
    rw [Submodule.pow_one, lm]
    exact Ideal.bot_mul _
  obtain ⟨A, ⟨ha, ma, vanish⟩, maximal⟩ :=
    set_has_maximal_iff_noetherian.mpr (inferInstance : IsNoetherian R R) T init
  by_cases ht : A = ⊤
  · obtain ⟨n, hn⟩ := vanish
    rw [ht, Ideal.mul_top, ← Ideal.IsTwoSided.pow_add] at hn
    exact ⟨n+n, hn⟩
  obtain ⟨B, P, Q, hb, hP, hQ, ab, _, layer⟩ :=
    findLayer A ⊤ (lt_top_iff_ne_top.mpr ht)
  obtain ⟨pp, pq⟩ := primes ab layer
  have persist : ¬ ∃ n, Ring.jacobson R ^ n * B * Ring.jacobson R ^ n = ⊥ :=
    fun v => maximal B ⟨hb, ma.trans ab.le, v⟩ ab
  have wide := escape vanish persist
  have atB := layer B ab le_rfl
  have jp : ¬ Ring.jacobson R ≤ P :=
    fun h => wide (Ideal.mul_le_left.trans ((atB _).1.mpr h))
  have jq : ¬ Ring.jacobson R ≤ Q := by
    intro h
    apply wide
    rw [Ideal.mul_assoc]
    exact Ideal.mul_le_right.trans ((atB _).2.mpr h)
  have cut : ∃ n, ¬ M ≤ Ring.jacobson R ^ n * B * Ring.jacobson R ^ n := by
    by_cases small : B * B ≤ A
    · exact square R M A B P Q extM ma ab vanish layer pp pq jp jq small
        ((atB B).1.mp small) ((atB B).2.mp small)
    obtain ⟨bp, rfl⟩ := faithful ab layer small
    exact faithfulCase R M A B P extM ma ab vanish layer pp jp small bp
  obtain ⟨n, hn⟩ := cut
  have two : (Ring.jacobson R ^ n * B * Ring.jacobson R ^ n).IsTwoSided := by infer_instance
  exact (hn (least _ (fun h => persist ⟨n, h⟩))).elim

end OMA.R_Jacobson_jacobson_conjecture_R1_H2_R1_H1_R3
