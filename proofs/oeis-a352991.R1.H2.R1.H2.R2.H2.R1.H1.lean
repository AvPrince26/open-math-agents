import OMAReductions.R_oeis_a352991_R1_H2_R1_H2_R2_H2_R1

-- Step: a finite check. For each m ≤ 300 and rotation r passing the cheap filters, some prime
-- q in [11, 31, 41, 61, 71, 101, 131, 151] (all q ≡ 1 mod 5) has N % q ≠ 0 and
-- (N % q) ^ ((q - 1) / 5) % q ≠ 1, where N is the concatenation. The kernel evaluates N modulo
-- L = 11 * 31 * ... * 151 with a structural evaluator (ccm, proved equal to concat % L), one
-- declaration per m. If N = b ^ 5, Fermat gives (N % q) ^ ((q - 1) / 5) ≡ b ^ (q - 1) ≡ 1, a
-- contradiction.

namespace OMA.A352991Cert

def nd (a : ℕ) : ℕ := if a < 10 then 1 else if a < 100 then 2 else 3

theorem nd_eq (a : ℕ) (h1 : 1 ≤ a) (h2 : a < 1000) : (Nat.digits 10 a).length = nd a := by
  unfold nd
  split_ifs with h3 h4
  · rw [Nat.digits_of_lt 10 a (by omega) h3]
    rfl
  · rw [Nat.digits_def' (by norm_num) (by omega), Nat.digits_of_lt 10 (a / 10) (by omega) (by omega)]
    rfl
  · rw [Nat.digits_def' (by norm_num) (by omega), Nat.digits_def' (by norm_num) (by omega),
      Nat.digits_of_lt 10 (a / 10 / 10) (by omega) (by omega)]
    rfl

theorem concat_cons (a : ℕ) (t : List ℕ) : OMA.S_oeis_a352991.concat (a :: t) =
    OMA.S_oeis_a352991.concat t + 10 ^ (t.reverse.flatMap (Nat.digits 10)).length * a := by
  unfold OMA.S_oeis_a352991.concat
  rw [List.reverse_cons, List.flatMap_append, Nat.ofDigits_append]
  simp [Nat.ofDigits_digits]

theorem len_cons (a : ℕ) (t : List ℕ) (h1 : 1 ≤ a) (h2 : a < 1000) :
    ((a :: t).reverse.flatMap (Nat.digits 10)).length =
      (t.reverse.flatMap (Nat.digits 10)).length + nd a := by
  rw [List.reverse_cons, List.flatMap_append, List.length_append]
  simp [nd_eq a h1 h2]

def L : ℕ := 120975112924391

def ccm : List ℕ → ℕ × ℕ
  | [] => (0, 1 % L)
  | a :: t => match ccm t with
    | (v, pw) => ((v + pw * a) % L, pw * 10 ^ nd a % L)

theorem ccm_eq : ∀ l : List ℕ, (∀ a ∈ l, 1 ≤ a ∧ a < 1000) →
    ccm l = (OMA.S_oeis_a352991.concat l % L, 10 ^ (l.reverse.flatMap (Nat.digits 10)).length % L)
  | [], _ => by simp [ccm, OMA.S_oeis_a352991.concat]
  | a :: t, h => by
    have ih := ccm_eq t (fun x hx => h x (List.mem_cons_of_mem a hx))
    have ha := h a (by simp)
    simp only [ccm, ih]
    rw [concat_cons, len_cons a t ha.1 ha.2, pow_add]
    refine Prod.ext ?_ ?_
    · exact Nat.ModEq.add (Nat.mod_modEq _ L) (Nat.ModEq.mul_right a (Nat.mod_modEq _ L))
    · exact Nat.ModEq.mul_right _ (Nat.mod_modEq _ L)

def wit (N : ℕ) : Bool :=
  [11, 31, 41, 61, 71, 101, 131, 151].any (fun q => N % q != 0 && (N % q) ^ ((q - 1) / 5) % q != 1)

def F (m r : ℕ) : Prop :=
  2 ≤ m ∧ m % 9 ∈ [0, 1, 4, 7, 8] ∧
    (10 ≤ (if r = 0 then m else r) → (if r = 0 then m else r) % 4 ≠ 2 ∧
      ((if r = 0 then m else r) % 25 = 0 ∨ (if r = 0 then m else r) % 5 ≠ 0)) ∧
    (100 ≤ (if r = 0 then m else r) → ((if r = 0 then m else r) % 8 = 0 ∨ (if r = 0 then m else r) % 2 = 1) ∧
      ((if r = 0 then m else r) % 125 = 0 ∨ (if r = 0 then m else r) % 5 ≠ 0)) ∧
    ((if r = 0 then m else r) < 10 → (if r = 0 then m else r) ∈ [1, 2, 3, 6, 7, 9]) ∧
    (10 ≤ (if r = 0 then m else r) → (if r = 0 then m else r) % 100 ∈
      [0, 1, 7, 24, 25, 32, 43, 49, 51, 57, 68, 75, 76, 93, 99])

instance (m r : ℕ) : Decidable (F m r) := by unfold F; infer_instance


def T (c : ℕ) : Prop :=
  ∀ r < c, F c r → wit (ccm ((List.range' 1 c).rotate r)).1 = true

instance (c : ℕ) : Decidable (T c) := by unfold T; infer_instance

theorem t4 : T 4 := by
  decide +kernel

theorem t7 : T 7 := by
  decide +kernel

theorem t8 : T 8 := by
  decide +kernel

theorem t9 : T 9 := by
  decide +kernel

theorem t10 : T 10 := by
  decide +kernel

theorem t13 : T 13 := by
  decide +kernel

theorem t16 : T 16 := by
  decide +kernel

theorem t17 : T 17 := by
  decide +kernel

theorem t18 : T 18 := by
  decide +kernel

theorem t19 : T 19 := by
  decide +kernel

theorem t22 : T 22 := by
  decide +kernel

theorem t25 : T 25 := by
  decide +kernel

theorem t26 : T 26 := by
  decide +kernel

theorem t27 : T 27 := by
  decide +kernel

theorem t28 : T 28 := by
  decide +kernel

theorem t31 : T 31 := by
  decide +kernel

theorem t34 : T 34 := by
  decide +kernel

theorem t35 : T 35 := by
  decide +kernel

theorem t36 : T 36 := by
  decide +kernel

theorem t37 : T 37 := by
  decide +kernel

theorem t40 : T 40 := by
  decide +kernel

theorem t43 : T 43 := by
  decide +kernel

theorem t44 : T 44 := by
  decide +kernel

theorem t45 : T 45 := by
  decide +kernel

theorem t46 : T 46 := by
  decide +kernel

theorem t49 : T 49 := by
  decide +kernel

theorem t52 : T 52 := by
  decide +kernel

theorem t53 : T 53 := by
  decide +kernel

theorem t54 : T 54 := by
  decide +kernel

theorem t55 : T 55 := by
  decide +kernel

theorem t58 : T 58 := by
  decide +kernel

theorem t61 : T 61 := by
  decide +kernel

theorem t62 : T 62 := by
  decide +kernel

theorem t63 : T 63 := by
  decide +kernel

theorem t64 : T 64 := by
  decide +kernel

theorem t67 : T 67 := by
  decide +kernel

theorem t70 : T 70 := by
  decide +kernel

theorem t71 : T 71 := by
  decide +kernel

theorem t72 : T 72 := by
  decide +kernel

theorem t73 : T 73 := by
  decide +kernel

theorem t76 : T 76 := by
  decide +kernel

theorem t79 : T 79 := by
  decide +kernel

theorem t80 : T 80 := by
  decide +kernel

theorem t81 : T 81 := by
  decide +kernel

theorem t82 : T 82 := by
  decide +kernel

theorem t85 : T 85 := by
  decide +kernel

theorem t88 : T 88 := by
  decide +kernel

theorem t89 : T 89 := by
  decide +kernel

theorem t90 : T 90 := by
  decide +kernel

theorem t91 : T 91 := by
  decide +kernel

theorem t94 : T 94 := by
  decide +kernel

theorem t97 : T 97 := by
  decide +kernel

theorem t98 : T 98 := by
  decide +kernel

theorem t99 : T 99 := by
  decide +kernel

theorem t100 : T 100 := by
  decide +kernel

theorem t103 : T 103 := by
  decide +kernel

theorem t106 : T 106 := by
  decide +kernel

theorem t107 : T 107 := by
  decide +kernel

theorem t108 : T 108 := by
  decide +kernel

theorem t109 : T 109 := by
  decide +kernel

theorem t112 : T 112 := by
  decide +kernel

theorem t115 : T 115 := by
  decide +kernel

theorem t116 : T 116 := by
  decide +kernel

theorem t117 : T 117 := by
  decide +kernel

theorem t118 : T 118 := by
  decide +kernel

theorem t121 : T 121 := by
  decide +kernel

theorem t124 : T 124 := by
  decide +kernel

theorem t125 : T 125 := by
  decide +kernel

theorem t126 : T 126 := by
  decide +kernel

theorem t127 : T 127 := by
  decide +kernel

theorem t130 : T 130 := by
  decide +kernel

theorem t133 : T 133 := by
  decide +kernel

theorem t134 : T 134 := by
  decide +kernel

theorem t135 : T 135 := by
  decide +kernel

theorem t136 : T 136 := by
  decide +kernel

theorem t139 : T 139 := by
  decide +kernel

theorem t142 : T 142 := by
  decide +kernel

theorem t143 : T 143 := by
  decide +kernel

theorem t144 : T 144 := by
  decide +kernel

theorem t145 : T 145 := by
  decide +kernel

theorem t148 : T 148 := by
  decide +kernel

theorem t151 : T 151 := by
  decide +kernel

theorem t152 : T 152 := by
  decide +kernel

theorem t153 : T 153 := by
  decide +kernel

theorem t154 : T 154 := by
  decide +kernel

theorem t157 : T 157 := by
  decide +kernel

theorem t160 : T 160 := by
  decide +kernel

theorem t161 : T 161 := by
  decide +kernel

theorem t162 : T 162 := by
  decide +kernel

theorem t163 : T 163 := by
  decide +kernel

theorem t166 : T 166 := by
  decide +kernel

theorem t169 : T 169 := by
  decide +kernel

theorem t170 : T 170 := by
  decide +kernel

theorem t171 : T 171 := by
  decide +kernel

theorem t172 : T 172 := by
  decide +kernel

theorem t175 : T 175 := by
  decide +kernel

theorem t178 : T 178 := by
  decide +kernel

theorem t179 : T 179 := by
  decide +kernel

theorem t180 : T 180 := by
  decide +kernel

theorem t181 : T 181 := by
  decide +kernel

theorem t184 : T 184 := by
  decide +kernel

theorem t187 : T 187 := by
  decide +kernel

theorem t188 : T 188 := by
  decide +kernel

theorem t189 : T 189 := by
  decide +kernel

theorem t190 : T 190 := by
  decide +kernel

theorem t193 : T 193 := by
  decide +kernel

theorem t196 : T 196 := by
  decide +kernel

theorem t197 : T 197 := by
  decide +kernel

theorem t198 : T 198 := by
  decide +kernel

theorem t199 : T 199 := by
  decide +kernel

theorem t202 : T 202 := by
  decide +kernel

theorem t205 : T 205 := by
  decide +kernel

theorem t206 : T 206 := by
  decide +kernel

theorem t207 : T 207 := by
  decide +kernel

theorem t208 : T 208 := by
  decide +kernel

theorem t211 : T 211 := by
  decide +kernel

theorem t214 : T 214 := by
  decide +kernel

theorem t215 : T 215 := by
  decide +kernel

theorem t216 : T 216 := by
  decide +kernel

theorem t217 : T 217 := by
  decide +kernel

theorem t220 : T 220 := by
  decide +kernel

theorem t223 : T 223 := by
  decide +kernel

theorem t224 : T 224 := by
  decide +kernel

theorem t225 : T 225 := by
  decide +kernel

theorem t226 : T 226 := by
  decide +kernel

theorem t229 : T 229 := by
  decide +kernel

theorem t232 : T 232 := by
  decide +kernel

theorem t233 : T 233 := by
  decide +kernel

theorem t234 : T 234 := by
  decide +kernel

theorem t235 : T 235 := by
  decide +kernel

theorem t238 : T 238 := by
  decide +kernel

theorem t241 : T 241 := by
  decide +kernel

theorem t242 : T 242 := by
  decide +kernel

theorem t243 : T 243 := by
  decide +kernel

theorem t244 : T 244 := by
  decide +kernel

theorem t247 : T 247 := by
  decide +kernel

theorem t250 : T 250 := by
  decide +kernel

theorem t251 : T 251 := by
  decide +kernel

theorem t252 : T 252 := by
  decide +kernel

theorem t253 : T 253 := by
  decide +kernel

theorem t256 : T 256 := by
  decide +kernel

theorem t259 : T 259 := by
  decide +kernel

theorem t260 : T 260 := by
  decide +kernel

theorem t261 : T 261 := by
  decide +kernel

theorem t262 : T 262 := by
  decide +kernel

theorem t265 : T 265 := by
  decide +kernel

theorem t268 : T 268 := by
  decide +kernel

theorem t269 : T 269 := by
  decide +kernel

theorem t270 : T 270 := by
  decide +kernel

theorem t271 : T 271 := by
  decide +kernel

theorem t274 : T 274 := by
  decide +kernel

theorem t277 : T 277 := by
  decide +kernel

theorem t278 : T 278 := by
  decide +kernel

theorem t279 : T 279 := by
  decide +kernel

theorem t280 : T 280 := by
  decide +kernel

theorem t283 : T 283 := by
  decide +kernel

theorem t286 : T 286 := by
  decide +kernel

theorem t287 : T 287 := by
  decide +kernel

theorem t288 : T 288 := by
  decide +kernel

theorem t289 : T 289 := by
  decide +kernel

theorem t292 : T 292 := by
  decide +kernel

theorem t295 : T 295 := by
  decide +kernel

theorem t296 : T 296 := by
  decide +kernel

theorem t297 : T 297 := by
  decide +kernel

theorem t298 : T 298 := by
  decide +kernel

theorem table : ∀ m < 301, ∀ r < m, F m r → wit (ccm ((List.range' 1 m).rotate r)).1 = true := by
  intro m hm r hr hF
  have h2 : 2 ≤ m := hF.1
  interval_cases m
  · exact absurd hF.2.1 (by decide)
  · exact absurd hF.2.1 (by decide)
  · exact t4 r hr hF
  · exact absurd hF.2.1 (by decide)
  · exact absurd hF.2.1 (by decide)
  · exact t7 r hr hF
  · exact t8 r hr hF
  · exact t9 r hr hF
  · exact t10 r hr hF
  · exact absurd hF.2.1 (by decide)
  · exact absurd hF.2.1 (by decide)
  · exact t13 r hr hF
  · exact absurd hF.2.1 (by decide)
  · exact absurd hF.2.1 (by decide)
  · exact t16 r hr hF
  · exact t17 r hr hF
  · exact t18 r hr hF
  · exact t19 r hr hF
  · exact absurd hF.2.1 (by decide)
  · exact absurd hF.2.1 (by decide)
  · exact t22 r hr hF
  · exact absurd hF.2.1 (by decide)
  · exact absurd hF.2.1 (by decide)
  · exact t25 r hr hF
  · exact t26 r hr hF
  · exact t27 r hr hF
  · exact t28 r hr hF
  · exact absurd hF.2.1 (by decide)
  · exact absurd hF.2.1 (by decide)
  · exact t31 r hr hF
  · exact absurd hF.2.1 (by decide)
  · exact absurd hF.2.1 (by decide)
  · exact t34 r hr hF
  · exact t35 r hr hF
  · exact t36 r hr hF
  · exact t37 r hr hF
  · exact absurd hF.2.1 (by decide)
  · exact absurd hF.2.1 (by decide)
  · exact t40 r hr hF
  · exact absurd hF.2.1 (by decide)
  · exact absurd hF.2.1 (by decide)
  · exact t43 r hr hF
  · exact t44 r hr hF
  · exact t45 r hr hF
  · exact t46 r hr hF
  · exact absurd hF.2.1 (by decide)
  · exact absurd hF.2.1 (by decide)
  · exact t49 r hr hF
  · exact absurd hF.2.1 (by decide)
  · exact absurd hF.2.1 (by decide)
  · exact t52 r hr hF
  · exact t53 r hr hF
  · exact t54 r hr hF
  · exact t55 r hr hF
  · exact absurd hF.2.1 (by decide)
  · exact absurd hF.2.1 (by decide)
  · exact t58 r hr hF
  · exact absurd hF.2.1 (by decide)
  · exact absurd hF.2.1 (by decide)
  · exact t61 r hr hF
  · exact t62 r hr hF
  · exact t63 r hr hF
  · exact t64 r hr hF
  · exact absurd hF.2.1 (by decide)
  · exact absurd hF.2.1 (by decide)
  · exact t67 r hr hF
  · exact absurd hF.2.1 (by decide)
  · exact absurd hF.2.1 (by decide)
  · exact t70 r hr hF
  · exact t71 r hr hF
  · exact t72 r hr hF
  · exact t73 r hr hF
  · exact absurd hF.2.1 (by decide)
  · exact absurd hF.2.1 (by decide)
  · exact t76 r hr hF
  · exact absurd hF.2.1 (by decide)
  · exact absurd hF.2.1 (by decide)
  · exact t79 r hr hF
  · exact t80 r hr hF
  · exact t81 r hr hF
  · exact t82 r hr hF
  · exact absurd hF.2.1 (by decide)
  · exact absurd hF.2.1 (by decide)
  · exact t85 r hr hF
  · exact absurd hF.2.1 (by decide)
  · exact absurd hF.2.1 (by decide)
  · exact t88 r hr hF
  · exact t89 r hr hF
  · exact t90 r hr hF
  · exact t91 r hr hF
  · exact absurd hF.2.1 (by decide)
  · exact absurd hF.2.1 (by decide)
  · exact t94 r hr hF
  · exact absurd hF.2.1 (by decide)
  · exact absurd hF.2.1 (by decide)
  · exact t97 r hr hF
  · exact t98 r hr hF
  · exact t99 r hr hF
  · exact t100 r hr hF
  · exact absurd hF.2.1 (by decide)
  · exact absurd hF.2.1 (by decide)
  · exact t103 r hr hF
  · exact absurd hF.2.1 (by decide)
  · exact absurd hF.2.1 (by decide)
  · exact t106 r hr hF
  · exact t107 r hr hF
  · exact t108 r hr hF
  · exact t109 r hr hF
  · exact absurd hF.2.1 (by decide)
  · exact absurd hF.2.1 (by decide)
  · exact t112 r hr hF
  · exact absurd hF.2.1 (by decide)
  · exact absurd hF.2.1 (by decide)
  · exact t115 r hr hF
  · exact t116 r hr hF
  · exact t117 r hr hF
  · exact t118 r hr hF
  · exact absurd hF.2.1 (by decide)
  · exact absurd hF.2.1 (by decide)
  · exact t121 r hr hF
  · exact absurd hF.2.1 (by decide)
  · exact absurd hF.2.1 (by decide)
  · exact t124 r hr hF
  · exact t125 r hr hF
  · exact t126 r hr hF
  · exact t127 r hr hF
  · exact absurd hF.2.1 (by decide)
  · exact absurd hF.2.1 (by decide)
  · exact t130 r hr hF
  · exact absurd hF.2.1 (by decide)
  · exact absurd hF.2.1 (by decide)
  · exact t133 r hr hF
  · exact t134 r hr hF
  · exact t135 r hr hF
  · exact t136 r hr hF
  · exact absurd hF.2.1 (by decide)
  · exact absurd hF.2.1 (by decide)
  · exact t139 r hr hF
  · exact absurd hF.2.1 (by decide)
  · exact absurd hF.2.1 (by decide)
  · exact t142 r hr hF
  · exact t143 r hr hF
  · exact t144 r hr hF
  · exact t145 r hr hF
  · exact absurd hF.2.1 (by decide)
  · exact absurd hF.2.1 (by decide)
  · exact t148 r hr hF
  · exact absurd hF.2.1 (by decide)
  · exact absurd hF.2.1 (by decide)
  · exact t151 r hr hF
  · exact t152 r hr hF
  · exact t153 r hr hF
  · exact t154 r hr hF
  · exact absurd hF.2.1 (by decide)
  · exact absurd hF.2.1 (by decide)
  · exact t157 r hr hF
  · exact absurd hF.2.1 (by decide)
  · exact absurd hF.2.1 (by decide)
  · exact t160 r hr hF
  · exact t161 r hr hF
  · exact t162 r hr hF
  · exact t163 r hr hF
  · exact absurd hF.2.1 (by decide)
  · exact absurd hF.2.1 (by decide)
  · exact t166 r hr hF
  · exact absurd hF.2.1 (by decide)
  · exact absurd hF.2.1 (by decide)
  · exact t169 r hr hF
  · exact t170 r hr hF
  · exact t171 r hr hF
  · exact t172 r hr hF
  · exact absurd hF.2.1 (by decide)
  · exact absurd hF.2.1 (by decide)
  · exact t175 r hr hF
  · exact absurd hF.2.1 (by decide)
  · exact absurd hF.2.1 (by decide)
  · exact t178 r hr hF
  · exact t179 r hr hF
  · exact t180 r hr hF
  · exact t181 r hr hF
  · exact absurd hF.2.1 (by decide)
  · exact absurd hF.2.1 (by decide)
  · exact t184 r hr hF
  · exact absurd hF.2.1 (by decide)
  · exact absurd hF.2.1 (by decide)
  · exact t187 r hr hF
  · exact t188 r hr hF
  · exact t189 r hr hF
  · exact t190 r hr hF
  · exact absurd hF.2.1 (by decide)
  · exact absurd hF.2.1 (by decide)
  · exact t193 r hr hF
  · exact absurd hF.2.1 (by decide)
  · exact absurd hF.2.1 (by decide)
  · exact t196 r hr hF
  · exact t197 r hr hF
  · exact t198 r hr hF
  · exact t199 r hr hF
  · exact absurd hF.2.1 (by decide)
  · exact absurd hF.2.1 (by decide)
  · exact t202 r hr hF
  · exact absurd hF.2.1 (by decide)
  · exact absurd hF.2.1 (by decide)
  · exact t205 r hr hF
  · exact t206 r hr hF
  · exact t207 r hr hF
  · exact t208 r hr hF
  · exact absurd hF.2.1 (by decide)
  · exact absurd hF.2.1 (by decide)
  · exact t211 r hr hF
  · exact absurd hF.2.1 (by decide)
  · exact absurd hF.2.1 (by decide)
  · exact t214 r hr hF
  · exact t215 r hr hF
  · exact t216 r hr hF
  · exact t217 r hr hF
  · exact absurd hF.2.1 (by decide)
  · exact absurd hF.2.1 (by decide)
  · exact t220 r hr hF
  · exact absurd hF.2.1 (by decide)
  · exact absurd hF.2.1 (by decide)
  · exact t223 r hr hF
  · exact t224 r hr hF
  · exact t225 r hr hF
  · exact t226 r hr hF
  · exact absurd hF.2.1 (by decide)
  · exact absurd hF.2.1 (by decide)
  · exact t229 r hr hF
  · exact absurd hF.2.1 (by decide)
  · exact absurd hF.2.1 (by decide)
  · exact t232 r hr hF
  · exact t233 r hr hF
  · exact t234 r hr hF
  · exact t235 r hr hF
  · exact absurd hF.2.1 (by decide)
  · exact absurd hF.2.1 (by decide)
  · exact t238 r hr hF
  · exact absurd hF.2.1 (by decide)
  · exact absurd hF.2.1 (by decide)
  · exact t241 r hr hF
  · exact t242 r hr hF
  · exact t243 r hr hF
  · exact t244 r hr hF
  · exact absurd hF.2.1 (by decide)
  · exact absurd hF.2.1 (by decide)
  · exact t247 r hr hF
  · exact absurd hF.2.1 (by decide)
  · exact absurd hF.2.1 (by decide)
  · exact t250 r hr hF
  · exact t251 r hr hF
  · exact t252 r hr hF
  · exact t253 r hr hF
  · exact absurd hF.2.1 (by decide)
  · exact absurd hF.2.1 (by decide)
  · exact t256 r hr hF
  · exact absurd hF.2.1 (by decide)
  · exact absurd hF.2.1 (by decide)
  · exact t259 r hr hF
  · exact t260 r hr hF
  · exact t261 r hr hF
  · exact t262 r hr hF
  · exact absurd hF.2.1 (by decide)
  · exact absurd hF.2.1 (by decide)
  · exact t265 r hr hF
  · exact absurd hF.2.1 (by decide)
  · exact absurd hF.2.1 (by decide)
  · exact t268 r hr hF
  · exact t269 r hr hF
  · exact t270 r hr hF
  · exact t271 r hr hF
  · exact absurd hF.2.1 (by decide)
  · exact absurd hF.2.1 (by decide)
  · exact t274 r hr hF
  · exact absurd hF.2.1 (by decide)
  · exact absurd hF.2.1 (by decide)
  · exact t277 r hr hF
  · exact t278 r hr hF
  · exact t279 r hr hF
  · exact t280 r hr hF
  · exact absurd hF.2.1 (by decide)
  · exact absurd hF.2.1 (by decide)
  · exact t283 r hr hF
  · exact absurd hF.2.1 (by decide)
  · exact absurd hF.2.1 (by decide)
  · exact t286 r hr hF
  · exact t287 r hr hF
  · exact t288 r hr hF
  · exact t289 r hr hF
  · exact absurd hF.2.1 (by decide)
  · exact absurd hF.2.1 (by decide)
  · exact t292 r hr hF
  · exact absurd hF.2.1 (by decide)
  · exact absurd hF.2.1 (by decide)
  · exact t295 r hr hF
  · exact t296 r hr hF
  · exact t297 r hr hF
  · exact t298 r hr hF
  · exact absurd hF.2.1 (by decide)
  · exact absurd hF.2.1 (by decide)

theorem main1 : ∀ m r x b : ℕ, m ≤ 300 → 2 ≤ m → r < m → x = (if r = 0 then m else r) →
    m % 9 ∈ [0, 1, 4, 7, 8] →
    (10 ≤ x → x % 4 ≠ 2 ∧ (x % 25 = 0 ∨ x % 5 ≠ 0)) →
    (100 ≤ x → (x % 8 = 0 ∨ x % 2 = 1) ∧ (x % 125 = 0 ∨ x % 5 ≠ 0)) →
    (x < 10 → x ∈ [1, 2, 3, 6, 7, 9]) →
    (∃ c : ℕ, c ^ 5 % 10 ^ (Nat.digits 10 (OMA.S_oeis_a352991.concat (List.range' 1 x))).length =
      OMA.S_oeis_a352991.concat (List.range' 1 x)) →
    (10 ≤ x → x % 100 ∈ [0, 1, 7, 24, 25, 32, 43, 49, 51, 57, 68, 75, 76, 93, 99]) →
    OMA.S_oeis_a352991.concat ((List.range' 1 m).rotate r) ≠ b ^ 5 := by
  intro m r x b hm h2 hr hx h5 h6 h7 h8 _ h10 heq
  subst hx
  have hF : F m r := ⟨h2, h5, h6, h7, h8, h10⟩
  have hw := table m (by omega) r hr hF
  have hmem : ∀ a ∈ (List.range' 1 m).rotate r, 1 ≤ a ∧ a < 1000 := by
    intro a ha
    rw [List.mem_rotate, List.mem_range'_1] at ha
    omega
  rw [ccm_eq _ hmem, heq] at hw
  unfold wit at hw
  rw [List.any_eq_true] at hw
  obtain ⟨q, hq, hcond⟩ := hw
  have hqp : q.Prime ∧ (q - 1) % 5 = 0 ∧ q ∣ L := by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num [L]
  rw [Nat.mod_mod_of_dvd _ hqp.2.2] at hcond
  simp only [Bool.and_eq_true, bne_iff_ne, ne_eq] at hcond
  obtain ⟨h0, h1⟩ := hcond
  apply h1
  rw [← Nat.pow_mod, ← pow_mul, show 5 * ((q - 1) / 5) = q - 1 by omega]
  have hcop : Nat.Coprime b q := by
    rw [Nat.coprime_comm, Nat.Prime.coprime_iff_not_dvd hqp.1]
    intro hd
    exact h0 (Nat.mod_eq_zero_of_dvd (dvd_pow hd (by norm_num)))
  have hf := Nat.ModEq.pow_totient hcop
  rw [Nat.totient_prime hqp.1] at hf
  rw [hf]
  exact Nat.mod_eq_of_lt hqp.1.one_lt


end OMA.A352991Cert

theorem OMA.solution : OMA.R_oeis_a352991_R1_H2_R1_H2_R2_H2_R1.H1 := OMA.A352991Cert.main1
