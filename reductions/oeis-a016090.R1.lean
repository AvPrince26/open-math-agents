import OMAStatements.S_oeis_a016090

-- Reduction oeis-a016090.R1 of A016090
-- Credit: @para1lel
-- Source: https://oeis.org/A016090

/-!
The new test only counts decimal blocks divisible by m. Neither open
hypothesis requires frequencies of any nonzero residue or individual
decimal words. H1 asks for existence of the test densities. H2 asks
for occasional low values on finite progressions of block lengths.

The prefix identity and coprimality turn this one divisibility test into
a count of coinciding residues. The deterministic finite_bias inequality
then bounds each individual bias using K shifted copies. For any ε > 0
one can take K ≥ 16/ε², allowing off-diagonal coincidence frequencies up
to 1/m + ε²/16. The convergence in H1 synchronizes the samples of H2.
-/

namespace OMA.R_oeis_a016090_R1
open Finset Filter Topology OMA.S_oeis_a016090

/-- The truncations at the two prime powers underlying the decimal prefix. -/
theorem components (i n : ℕ) (h : i ≤ n) :
    a n ≡ 0 [MOD 2^i] ∧ a n ≡ 1 [MOD 5^i] := by
  have hpow : 16 ^ 5 ^ n ≡ 1 [MOD 5^(n+1)] := by
    have ht := Nat.ModEq.pow_totient ((show Nat.Coprime 2 5 by decide).pow_right (n+1))
    rw [Nat.totient_prime_pow_succ (by decide : Nat.Prime 5), mul_comm, pow_mul] at ht
    exact ht
  have h2 : 2^i ∣ 16 ^ 5 ^ n :=
    dvd_trans (pow_dvd_pow 2 (show i ≤ 5^n from le_trans h (Nat.lt_pow_self (by decide)).le))
      (pow_dvd_pow_of_dvd (by decide : 2 ∣ 16) _)
  have hd (p : ℕ) (hp : p ∣ 10) : p^i ∣ 10^n :=
    dvd_trans (pow_dvd_pow p h) (pow_dvd_pow_of_dvd hp n)
  constructor
  · unfold a Nat.ModEq
    rw [Nat.mod_mod_of_dvd _ (hd 2 (by decide)), Nat.dvd_iff_mod_eq_zero.mp h2, Nat.zero_mod]
  · unfold a Nat.ModEq
    rw [Nat.mod_mod_of_dvd _ (hd 5 (by decide))]
    exact Nat.ModEq.of_dvd (pow_dvd_pow 5 (show i ≤ n+1 by omega)) hpow

theorem truncate_digits (n h : ℕ) : a (n+h) % 10^n = a n := by
  have c := components n (n+h) (by omega)
  have b := components n n le_rfl
  have hmod : a (n+h) ≡ a n [MOD 10^n] := by
    rw [show (10 : ℕ) = 2*5 by decide, mul_pow]
    exact (Nat.modEq_and_modEq_iff_modEq_mul
      (((show Nat.Coprime 2 5 by decide).pow_left n).pow_right n)).mp
        ⟨c.1.trans b.1.symm, c.2.trans b.2.symm⟩
  exact Eq.trans hmod (Nat.mod_eq_of_lt (Nat.mod_lt _ (by positivity : 0 < 10^n)))

theorem collision {m : ℕ} (hc : m.Coprime 10) (n h : ℕ) :
    a n % m = a (n+h) % m ↔ m ∣ a (n+h) / 10^n := by
  have e := Nat.mod_add_div (a (n+h)) (10^n)
  rw [truncate_digits] at e
  constructor
  · intro he
    have he' : a n + 10^n * (a (n+h)/10^n) ≡ a n + 0 [MOD m] := by
      rw [e, Nat.add_zero]
      exact he.symm
    exact (hc.pow_right n).dvd_of_dvd_mul_left
      (Nat.modEq_zero_iff_dvd.mp (Nat.ModEq.add_left_cancel' _ he'))
  · intro hd
    have he := (Nat.modEq_zero_iff_dvd.mpr (dvd_mul_of_dvd_right hd (10^n))).add_left (a n)
    rw [e, Nat.add_zero] at he
    exact he.symm

/-- Squared bias of any one bin, controlled by *all* pair coincidences.
This is a deterministic inequality for a finite array of symbols. -/
theorem variance {m K : ℕ} (hm : 0 < m) (f : ℕ → ℕ)
    (hf : ∀ i, f i < m) {r : ℕ} (hr : r < m) :
    ((∑ i ∈ range K, if f i = r then (1 : ℝ) else 0) - (K : ℝ) * (1 / m)) ^ 2 ≤
      (∑ i ∈ range K, ∑ j ∈ range K, if f i = f j then (1 : ℝ) else 0)
        - (K : ℝ)^2 * (1 / m) := by
  let c := fun b : ℕ => ∑ i ∈ range K, if f i = b then (1 : ℝ) else 0
  have mt : (m : ℝ) ≠ 0 := by positivity
  have h₁ : ∑ b ∈ range m, c b = (K : ℝ) := by
    unfold c
    rw [sum_comm]
    simp [mem_range,hf]
  have h₂ : ∑ b ∈ range m, (c b)^2 =
      ∑ i ∈ range K, ∑ j ∈ range K, if f i = f j then (1 : ℝ) else 0 := by
    simp only [sq, c, sum_mul]
    rw [sum_comm]
    refine sum_congr rfl fun i _ => ?_
    simp [ite_mul, mem_range, hf, eq_comm]
  calc
    _ ≤ ∑ b ∈ range m, (c b - (K : ℝ) * (1 / m)) ^ 2 :=
      single_le_sum (f := fun b => (c b - (K : ℝ) * (1 / m)) ^ 2)
        (fun _ _ => sq_nonneg _) (mem_range.mpr hr)
    _ = _ := by
      simp only [sub_sq, sum_add_distrib, sum_sub_distrib, ← sum_mul, ← mul_sum,
        h₂, h₁, sum_const, card_range, nsmul_eq_mul]
      field_simp
      ring

theorem sum_bound (f : ℕ → ℝ) (hf : ∀ n, 0 ≤ f n ∧ f n ≤ 1) (N t : ℕ) :
    |(∑ n ∈ range N, f (t+n)) - ∑ n ∈ range N, f n| ≤ t := by
  have h : (∑ n ∈ range t, f n) + (∑ n ∈ range N, f (t+n)) =
      (∑ n ∈ range N, f n) + ∑ n ∈ range t, f (N+n) := by
    rw [← sum_range_add, ← sum_range_add, Nat.add_comm]
  have b (g : ℕ → ℕ) :
      0 ≤ (∑ n ∈ range t, f (g n)) ∧ (∑ n ∈ range t, f (g n)) ≤ t :=
    ⟨sum_nonneg fun _ _ => (hf _).1,
      (sum_le_sum (s := range t) (fun n _ => (hf (g n)).2)).trans (by simp)⟩
  have b₁ := b id
  simp only [id_eq] at b₁
  have b₂ := b (fun n => N+n)
  exact abs_le.mpr ⟨by linarith, by linarith⟩

theorem many_rows {N m K r : ℕ} (hm : 0 < m) (hr : r < m) (f : ℕ → ℕ → ℕ)
    (hf : ∀ n i, f n i < m) {δ : ℝ} (hδ : 0 ≤ δ)
    (hcol : ∀ i ∈ range K, ∀ j ∈ range K, i ≠ j →
      (∑ n ∈ range N, if f n i = f n j then (1 : ℝ) else 0) ≤
        (N : ℝ) * (1 / m + δ)) :
    ((∑ n ∈ range N, ∑ i ∈ range K, if f n i = r then (1 : ℝ) else 0) -
      (N : ℝ) * K * (1 / m)) ^ 2 ≤ (N : ℝ)^2 * (K + (K : ℝ)^2 * δ) := by
  let c := fun n : ℕ => (∑ i ∈ range K, if f n i = r then (1 : ℝ) else 0)
  let b := fun n => c n - (K : ℝ) * (1/m)
  let g := fun n i j => if f n i = f n j then (1 : ℝ) else 0
  have hB : ∑ n ∈ range N, b n = (∑ n ∈ range N, c n) - (N : ℝ)*K*(1/m) := by
    simp [b, sum_sub_distrib, mul_assoc]
  have C := sum_mul_sq_le_sq_mul_sq (range N) (fun _ => (1 : ℝ)) b
  simp only [one_pow, one_mul, sum_const, card_range, nsmul_eq_mul, mul_one, hB] at C
  have hG : (∑ n ∈ range N, ∑ i ∈ range K, ∑ j ∈ range K, g n i j) ≤
      (K : ℝ) * ((K : ℝ)*((N : ℝ)*(1/m+δ)) + N) := by
    rw [sum_comm]
    refine le_trans (b := ∑ _i ∈ range K, ((K : ℝ)*((N : ℝ)*(1/m+δ)) + N)) ?_ (by simp only [sum_const,card_range,nsmul_eq_mul, le_refl])
    refine sum_le_sum fun i hi => ?_
    rw [sum_comm]
    refine le_trans (b := ∑ j ∈ range K, ((N : ℝ)*(1/m+δ) + if i = j then (N : ℝ) else 0))
      (sum_le_sum fun j hj => ?_) (by simp [sum_add_distrib,hi])
    by_cases he : i = j
    · subst j
      simp only [g, if_true, sum_const, card_range, nsmul_eq_mul, mul_one]
      exact le_add_of_nonneg_left (by positivity)
    · simpa only [if_neg he, add_zero] using hcol i hi j hj he
  have hsq : (∑ n ∈ range N, (b n)^2) ≤
      (N : ℝ)*((K : ℝ) + (K : ℝ)^2*δ) := by
    refine le_trans (sum_le_sum (s := range N) fun n _ =>
      variance (K := K) hm (f n) (hf n) hr) ?_
    rw [sum_sub_distrib, sum_const, card_range, nsmul_eq_mul]
    unfold g at hG
    linarith only [hG]
  exact C.trans ((mul_le_mul_of_nonneg_left hsq (by positivity : (0 : ℝ) ≤ N)).trans
    (by apply le_of_eq; ring))

theorem finite_bias {N m K r d : ℕ} (hm : 0 < m) (hr : r < m)
    (hN : 0 < N) (hK : 0 < K) (f : ℕ → ℕ) (hf : ∀ i, f i < m)
    {ε : ℝ} (hε : 0 < ε)
    (hsize : 1 ≤ K * ε^2 / 16) (hboundary : (K : ℝ)*d ≤ N*ε/4)
    (hcol : ∀ i ∈ range K, ∀ j ∈ range K, i ≠ j →
      (∑ n ∈ range N, if f (i*d+n) = f (j*d+n) then (1 : ℝ) else 0) ≤
        (N : ℝ) * (1 / m + ε^2/16)) :
    |((∑ n ∈ range N, if f n = r then (1 : ℝ) else 0) / N) - (1 : ℝ)/m| < ε := by
  let y := fun n => if f n = r then (1 : ℝ) else 0
  let B : ℝ := ∑ n ∈ range N, ∑ i ∈ range K, y (i*d+n)
  have hn : (0 : ℝ) < N := by exact_mod_cast hN
  have hk : (0 : ℝ) < K := by exact_mod_cast hK
  have hv := many_rows hm hr (fun n i => f (i*d+n)) (fun n i => hf _) (by positivity) hcol
  have hsmall : |B - (N : ℝ)*K*(1/m)| ≤ (N : ℝ)*K*ε/2 := by
    have hl : (B - (N : ℝ)*K*(1/m))^2 ≤ ((N : ℝ)*K*ε/2)^2 := by
      refine hv.trans ?_
      have h := mul_le_mul_of_nonneg_left hsize (by positivity : (0 : ℝ) ≤ (N : ℝ)^2*K)
      nlinarith only [h, sq_nonneg ((N : ℝ)*K*ε)]
    exact le_of_sq_le_sq (by rwa [sq_abs]) (by positivity)
  have hshift : |B - (K : ℝ) * ∑ n ∈ range N, y n| ≤ (K : ℝ)*(N*ε/4) := by
    have hid : B - (K : ℝ) * ∑ n ∈ range N, y n =
        ∑ i ∈ range K, ((∑ n ∈ range N, y (i*d+n)) - ∑ n ∈ range N, y n) := by
      unfold B
      rw [sum_comm, sum_sub_distrib, sum_const, card_range, nsmul_eq_mul]
    rw [hid]
    refine (abs_sum_le_sum_abs _ _).trans ?_
    refine le_trans (b := ∑ _i ∈ range K, (N : ℝ)*ε/4) (sum_le_sum fun i hi => ?_) (by simp)
    have h := sum_bound y (by intro t; unfold y; split <;> norm_num) N (i*d)
    have lt : (i : ℝ) < K := by exact_mod_cast mem_range.mp hi
    rw [Nat.cast_mul] at h
    exact h.trans ((mul_le_mul_of_nonneg_right lt.le (by positivity)).trans hboundary)
  change |(∑ n ∈ range N, y n) / (N : ℝ) - 1/m| < ε
  rw [abs_lt]
  obtain ⟨sl,su⟩ := abs_le.mp hsmall
  obtain ⟨bl,bu⟩ := abs_le.mp hshift
  constructor
  · rw [lt_sub_iff_add_lt, lt_div_iff₀ hn]
    apply lt_of_mul_lt_mul_left _ hk.le
    linarith only [sl,bu,show 0 < (N : ℝ)*K*ε by positivity]
  · rw [sub_lt_iff_lt_add, div_lt_iff₀ hn]
    apply lt_of_mul_lt_mul_left _ hk.le
    linarith only [su,bl,show 0 < (N : ℝ)*K*ε by positivity]

/-- Existence of densities for one test only: a fixed-length block,
read after dropping n low digits, is divisible by m. -/
def H1 : Prop :=
  ∀ m : ℕ, 0 < m → m.Coprime 10 → ∀ h : ℕ, 0 < h →
    ∃ l : ℝ, Tendsto
      (fun N : ℕ => (((range N).filter fun n => m ∣ a (n+h) / 10^n).card : ℝ) / N)
      atTop (𝓝 l)

/-- At each finite scale choose one spacing d. For each multiple d to Kd
the test is infrequent enough along some subsequence. These subsequences
need not be synchronized and d may depend on m, K and ε. -/
def H2 : Prop :=
  ∀ m : ℕ, 0 < m → m.Coprime 10 → ∀ K : ℕ, 0 < K → ∀ ε : ℝ, 0 < ε →
    ∃ d : ℕ, 0 < d ∧ ∀ j : ℕ, 1 ≤ j → j ≤ K →
      ∃ᶠ N : ℕ in atTop,
        (((range N).filter fun n => m ∣ a (n+j*d) / 10^n).card : ℝ) / N ≤ 1 / (m : ℝ) + ε

theorem late_bound {m h : ℕ} (hc : m.Coprime 10)
    {b l : ℝ} (hl : Tendsto
      (fun N : ℕ => (((range N).filter fun n => m ∣ a (n+h) / 10^n).card : ℝ) / N)
      atTop (𝓝 l))
    (hb : ∃ᶠ N : ℕ in atTop,
      (((range N).filter fun n => m ∣ a (n+h) / 10^n).card : ℝ) / N ≤ b)
    (t : ℕ) {δ : ℝ} (hδ : 0 < δ) :
    ∀ᶠ N : ℕ in atTop,
      (∑ n ∈ range N, if a (t+n) % m = a (t+n+h) % m then (1 : ℝ) else 0)
        ≤ (N : ℝ) * (b+δ) := by
  have hle : l ≤ b := by
    by_contra! hlt
    obtain ⟨N,hN,hN'⟩ := (hb.and_eventually (hl.eventually (lt_mem_nhds hlt))).exists
    exact (not_lt.mpr hN) hN'
  have hlim := hl.add (tendsto_const_div_atTop_nhds_zero_nat (t : ℝ))
  have hε : l + 0 < b+δ := by linarith
  filter_upwards [hlim.eventually (gt_mem_nhds hε), eventually_gt_atTop 0] with N hN hn
  have hn' : (0 : ℝ) < N := by positivity
  change (((range N).filter fun n => m ∣ a (n+h) / 10^n).card : ℝ) / N + t/N < b+δ at hN
  rw [← add_div, div_lt_iff₀ hn', mul_comm (b+δ)] at hN
  let f := fun n => if m ∣ a (n+h) / 10^n then (1 : ℝ) else 0
  have hshift := (abs_le.mp (sum_bound f (by intro i; unfold f; split <;> norm_num) N t)).2
  simp only [collision hc]
  unfold f at hshift
  rw [sum_boole (fun n => m ∣ a (n+h) / 10^n)] at hshift
  linarith only [hshift,hN]

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a016090.main := by
  intro h₁ h₂ m k hm hc
  rw [Metric.tendsto_nhds]
  intro ε hε
  obtain ⟨K,hK⟩ := exists_nat_gt (16 / ε^2)
  have hsize : 1 ≤ (K : ℝ) * ε^2 / 16 := by
    have := (div_lt_iff₀ (by positivity : 0 < ε^2)).mp hK
    linarith
  have hk : 0 < K := by
    have : 0 < (K : ℝ) := lt_trans (by positivity) hK
    exact_mod_cast this
  obtain ⟨d,hd,ht⟩ := h₂ m hm hc K hk (ε^2/32) (by positivity)
  let f := fun n => a n % m
  have hlt (i j : ℕ) (hij : i < j) (hj : j < K) :
      ∀ᶠ N : ℕ in atTop,
        (∑ n ∈ range N, if f (i*d+n) = f (j*d+n) then (1 : ℝ) else 0) ≤
        (N : ℝ) * (1 / m + ε^2/16) := by
    obtain ⟨l,hl⟩ := h₁ m hm hc ((j-i)*d) (Nat.mul_pos (by omega) hd)
    have hb := ht (j-i) (by omega) (by omega)
    have he := late_bound hc hl hb (i*d) (δ := ε^2/32) (by positivity)
    have hf (n : ℕ) : i*d+n+(j-i)*d = j*d+n := by
      rw [Nat.sub_mul]
      have := Nat.mul_le_mul_right d hij.le
      omega
    rw [show (1 : ℝ) / m + ε^2/16 = 1 / m + ε^2/32 + ε^2/32 by ring]
    simpa only [hf, f] using he
  have he : ∀ᶠ N : ℕ in atTop, ∀ i ∈ range K, ∀ j ∈ range K, i ≠ j →
      (∑ n ∈ range N, if f (i*d+n) = f (j*d+n) then (1 : ℝ) else 0) ≤
        (N : ℝ) * (1 / m + ε^2/16) := by
    apply (eventually_all_finset _).mpr
    intro i hi
    apply (eventually_all_finset _).mpr
    intro j hj
    rcases lt_trichotomy i j with h|rfl|h
    · exact (hlt i j h (mem_range.mp hj)).mono fun _ hn _ => hn
    · exact Eventually.of_forall fun _ hn => False.elim (hn rfl)
    · filter_upwards [hlt j i h (mem_range.mp hi)] with N hn
      intro _
      simpa only [@eq_comm ℕ (f (j*d+_)) (f (i*d+_))] using hn
  have hN : ∀ᶠ N : ℕ in atTop, (K : ℝ)*d ≤ N*ε/4 := by
    filter_upwards [tendsto_natCast_atTop_atTop.eventually
      (eventually_ge_atTop (4*(K : ℝ)*d/ε))] with N hn
    have := (div_le_iff₀ hε).mp hn
    linarith
  filter_upwards [he,hN,eventually_gt_atTop 0] with N hcol hbd hn
  rw [Real.dist_eq]
  simpa only [f, sum_boole] using
    finite_bias hm (Nat.mod_lt k hm) hn hk f (fun i => Nat.mod_lt _ hm) hε hsize hbd hcol

end OMA.R_oeis_a016090_R1
