import OMAReductions.R_arxiv_2210_02711_R1

/-!
# Reduction of arxiv-2210.02711.R1.H2 to pattern graphs on the canonical vertex set `ℕ`

Every infinite connected locally finite graph `H` on `X : Type` is countably infinite, hence admits
a bijection `e : X ≃ ℕ` transporting connectedness, local finiteness, and minor packings to `H.comap e.symm`.
-/

namespace OMA.R_arxiv_2210_02711_R1_H2_R1

/-- Bijection `X ≃ ℕ` and packing invariance for infinite connected locally finite graphs. -/
def H1 : Prop :=
  ∀ (X : Type) (H : SimpleGraph X),
    Infinite X → H.Connected → (∀ x, (H.neighborSet x).Finite) →
    ∃ e : X ≃ ℕ,
      (H.comap e.symm).Connected ∧
      (∀ m : ℕ, ((H.comap e.symm).neighborSet m).Finite) ∧
      ∀ (Y I : Type) (G : SimpleGraph Y),
        OMA.S_arxiv_2210_02711.HasPacking I H G ↔
          OMA.S_arxiv_2210_02711.HasPacking I (H.comap e.symm) G

/-- Connected locally finite minor packing conjecture on the canonical vertex set `ℕ`. -/
def H2 : Prop :=
  ∀ (Y : Type) (H : SimpleGraph ℕ) (G : SimpleGraph Y),
    H.Connected → (∀ m : ℕ, (H.neighborSet m).Finite) →
    (∀ n : ℕ, OMA.S_arxiv_2210_02711.HasPacking (Fin n) H G) →
    OMA.S_arxiv_2210_02711.HasPacking ℕ H G

theorem main : H1 → H2 → OMA.R_arxiv_2210_02711_R1.H2 := by
  intro h1 h2 X Y H G hinf hconn hloc hpack
  obtain ⟨e, hconn', hloc', hiff⟩ := h1 X H hinf hconn hloc
  exact (hiff Y ℕ G).mpr (h2 Y (H.comap e.symm) G hconn' hloc' fun n => (hiff Y (Fin n) G).mp (hpack n))

end OMA.R_arxiv_2210_02711_R1_H2_R1
