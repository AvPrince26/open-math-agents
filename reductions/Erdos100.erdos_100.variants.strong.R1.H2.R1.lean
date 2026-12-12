import OMAReductions.R_Erdos100_erdos_100_variants_strong_R1

namespace OMA.R_Erdos100_erdos_100_variants_strong_R1_H2_R1

/-- One-dimensional packing with slack. Sort the distinct entries starting at
zero and subtract the zero-based rank from each. The remainders increase
weakly, and even the last remainder is strictly below the rank deficit. -/
def H1 : Prop :=
  ∀ (n : ℕ) (d : Fin n → Fin n → ℝ), 2 ≤ n →
    (∀ i j, 0 ≤ d i j) → (∀ i, d i i = 0) →
    (∀ i j, d i j = d j i) →
    (∀ i j k l, d i j ≠ d k l → 1 ≤ |d i j - d k l|) →
    (∀ i j, d i j < ((n - 1 : ℕ) : ℝ)) →
    ∃ (m : ℕ) (c : Fin n → Fin n → Fin m) (t : Fin m → ℝ),
      m < n ∧ (∀ a, ∃ i j, c i j = a) ∧ (∀ i j, c i j = c j i) ∧
      Monotone t ∧ (∀ a, 0 ≤ t a ∧ t a < (n : ℝ) - m) ∧
      ∀ i j, d i j = ((c i j).val : ℝ) + t (c i j)

/-- Polynomial obstruction for symmetric colourings with fewer colours than
vertices. For each colouring only m slack variables remain. The matrix G is
twice the Gram matrix based at o. A negative principal minor of order two
or any nonzero mixed minor of order three rules out planar realization. -/
def H2 : Prop :=
  ∃ N : ℕ, ∀ (n : ℕ), N ≤ n → ∀ (m : ℕ), m < n →
    ∀ (c : Fin n → Fin n → Fin m) (t : Fin m → ℝ),
    (∀ a, ∃ i j, c i j = a) → (∀ i j, c i j = c j i) →
    Monotone t → (∀ a, 0 ≤ t a ∧ t a < (n : ℝ) - m) →
    let q := fun i j => (((c i j).val : ℝ) + t (c i j)) ^ 2
    (∀ i j, q i j = 0 ↔ i = j) →
    ∃ o : Fin n,
      let G := fun i j => q i o + q j o - q i j
      (∃ i j, G i i * G j j < G i j ^ 2) ∨
      ∃ i j k a b e,
        G i a * (G j b * G k e - G j e * G k b) -
        G i b * (G j a * G k e - G j e * G k a) +
        G i e * (G j a * G k b - G j b * G k a) ≠ 0

theorem main : H1 → H2 → OMA.R_Erdos100_erdos_100_variants_strong_R1.H2 := by
  intro pack obstruct
  obtain ⟨N, bad⟩ := obstruct
  refine ⟨max N 2, ?_⟩
  intro n hn x y inj sep
  by_contra! small
  let d := fun i j => Real.sqrt ((x i - x j) ^ 2 + (y i - y j) ^ 2)
  have sq (i j : Fin n) : d i j ^ 2 = (x i - x j) ^ 2 + (y i - y j) ^ 2 :=
    Real.sq_sqrt (by positivity)
  have bound (i j : Fin n) : d i j < ((n - 1 : ℕ) : ℝ) := by
    apply lt_of_not_ge
    intro h
    have h' := pow_le_pow_left₀ (by positivity) h 2
    rw [sq] at h'
    exact (small i j).not_ge h'
  obtain ⟨m,c,t,hm,onto,sym,mono,slack,repr⟩ :=
    pack n d (le_of_max_le_right hn) (fun _ _ => Real.sqrt_nonneg _)
      (by intro i; simp [d]) (by intro i j; unfold d; congr 1; ring) sep bound
  let q := fun i j => (((c i j).val : ℝ) + t (c i j)) ^ 2
  have eq (i j : Fin n) : q i j = (x i - x j) ^ 2 + (y i - y j) ^ 2 := by
    unfold q
    rw [← repr, sq]
  have zero (i j : Fin n) : q i j = 0 ↔ i = j := by
    rw [eq]
    constructor
    · intro h
      by_contra ne
      apply inj i j ne
      exact Prod.ext (by nlinarith [sq_nonneg (y i - y j)])
        (by nlinarith [sq_nonneg (x i - x j)])
    · rintro rfl
      simp
  obtain ⟨o, fail⟩ := bad n (le_of_max_le_left hn) m hm c t onto sym mono slack zero
  let G := fun i j => q i o + q j o - q i j
  have gram (i j : Fin n) : G i j =
      2 * ((x i - x o) * (x j - x o) + (y i - y o) * (y j - y o)) := by
    unfold G
    rw [eq, eq, eq]
    ring
  rcases fail with ⟨i,j,h⟩ | ⟨i,j,k,a,b,e,h⟩
  · change G i i * G j j < G i j ^ 2 at h
    rw [gram, gram, gram] at h
    nlinarith only [h, sq_nonneg ((x i - x o) * (y j - y o) - (x j - x o) * (y i - y o))]
  · apply h
    change G i a * (G j b * G k e - G j e * G k b) -
      G i b * (G j a * G k e - G j e * G k a) +
      G i e * (G j a * G k b - G j b * G k a) = 0
    simp only [gram]
    generalize x i - x o = u, x j - x o = v, x k - x o = w,
      y i - y o = r, y j - y o = s, y k - y o = z,
      x a - x o = p, x b - x o = l, x e - x o = f,
      y a - y o = g, y b - y o = d', y e - y o = h'
    ring

end OMA.R_Erdos100_erdos_100_variants_strong_R1_H2_R1
