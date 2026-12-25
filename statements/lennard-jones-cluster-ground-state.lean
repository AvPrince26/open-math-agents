import Mathlib

/-!
# Global minimum of the 13-atom Lennard–Jones cluster

Source: problem `lennard-jones-cluster-ground-state` of Left to Solve, after
https://doi.org/10.1038/physci230005a0 (Hoare and Pal, 1971) and Wales and Doye (1997).

Consider `13` distinct points `x₁, …, x₁₃` in `ℝ³` with `r_ij = ‖xᵢ − xⱼ‖`. The Lennard–Jones
energy of the free cluster is `E(x) = 4 ∑_{i < j} (r_ij^{−12} − r_ij^{−6})`. Question: is the global
minimum of `E` attained by the relaxed icosahedral cluster (one central point and twelve points at
the vertices of a regular icosahedron), with putative minimum energy `≈ −44.326801`?

Encoding. The twelve points `(0, ±1, ±φ)`, `(±1, ±φ, 0)`, `(±φ, 0, ±1)` with `φ = (1 + √5)/2` are
the vertices of a regular icosahedron centred at `0`, of circumradius `√(1 + φ²)`. `icoCluster ρ` is
the centre `0` together with these vertices rescaled to circumradius `ρ`. By icosahedral symmetry the
relaxed icosahedral cluster is one of these (its radius is the only free parameter), so the statement
is: for some `ρ > 0`, `icoCluster ρ` has energy at most that of every configuration of `13`
distinct points.
-/

namespace OMA.S_lennard_jones_cluster_ground_state

/-- Euclidean space `ℝ³`. -/
abbrev E3 := EuclideanSpace ℝ (Fin 3)

/-- The point `(x, y, z)` of `ℝ³`. -/
noncomputable def vec (x y z : ℝ) : E3 :=
  WithLp.toLp 2 ![x, y, z]

/-- The golden ratio `φ = (1 + √5)/2`. -/
noncomputable def phi : ℝ :=
  (1 + Real.sqrt 5) / 2

/-- The twelve vertices `(0, ±1, ±φ)`, `(±1, ±φ, 0)`, `(±φ, 0, ±1)` of a regular icosahedron. -/
noncomputable def icoVertex : Fin 12 → E3 :=
  ![vec 0 1 phi, vec 0 1 (-phi), vec 0 (-1) phi, vec 0 (-1) (-phi),
    vec 1 phi 0, vec 1 (-phi) 0, vec (-1) phi 0, vec (-1) (-phi) 0,
    vec phi 0 1, vec phi 0 (-1), vec (-phi) 0 1, vec (-phi) 0 (-1)]

/-- The icosahedral cluster: the centre `0` and the icosahedron of circumradius `ρ`. -/
noncomputable def icoCluster (ρ : ℝ) : Fin 13 → E3 :=
  Fin.cons (0 : E3) fun k => (ρ / Real.sqrt (1 + phi ^ 2)) • icoVertex k

/-- The Lennard–Jones energy `4 ∑_{i < j} (r_ij^{−12} − r_ij^{−6})`. -/
noncomputable def energy (x : Fin 13 → E3) : ℝ :=
  ∑ i : Fin 13, ∑ j : Fin 13,
    if i < j then 4 * (dist (x i) (x j) ^ (-12 : ℤ) - dist (x i) (x j) ^ (-6 : ℤ)) else 0

/-- The relaxed icosahedral cluster is a global minimum of the 13-atom Lennard–Jones energy. -/
theorem main :
    ∃ ρ : ℝ, 0 < ρ ∧ ∀ x : Fin 13 → E3, Function.Injective x → energy (icoCluster ρ) ≤ energy x := by
  sorry

end OMA.S_lennard_jones_cluster_ground_state
