import Gln.GaussianModel.RankTwo.SecondReduction.Orbits.LargePrime.GenericDegree.IntegralJets
import Gln.GaussianModel.RankTwo.Lattices.Mertens
import Mathlib.NumberTheory.Primorial

noncomputable section
namespace RankTwoForms.Integers.Orbits.Sharp
open GaussianFoundations Maass Planes Filter Topology Finset Real
open GaussianFoundations.Motives (Qbar)

theorem exists_primes : ∃ C ≥ 0, ∀ x y : ℝ, 1 ≤ x → 1 ≤ y → ∃ S : Finset SplitPrime, (∀ p ∈ S, (p.1 : ℝ) ∈ Set.Ioc x y) ∧ log y - log x - C ≤ ∑ p ∈ S, log p.1 / p.1 := by
  classical
  obtain ⟨C, C0, h⟩ := SplitPrime.mertens
  refine ⟨2 * C, by positivity, fun x y a b => ⟨SplitPrime.upTo y \ SplitPrime.upTo x, by simp +contextual, ?_⟩⟩
  have := sum_sdiff_sub_sum_sdiff (s₁ := SplitPrime.upTo x) (s₂ := SplitPrime.upTo y) (f := fun p => log p.1 / p.1)
  have : 0 ≤ ∑ p ∈ SplitPrime.upTo x \ SplitPrime.upTo y, log p.1 / p.1 := by positivity
  linarith [(abs_le.1 (h x a)).2, (abs_le.1 (h y b)).1]

variable {τ : Scale} {Q : Width τ} [Q.Linear] {L : Lin} [World L] {W : AllFields τ L} (Φ : Frame W Q) (κ : Type) [Finite κ] (d e : ℝ) (n : ℕ) (Z : Finset Frac)

def evalMap : L.Map κ (Z × κ) := .tuple fun z => Φ.oper κ κ (evalOp Q d e n z)

def code (v : ℝ) : L.Sub (Z × κ) := (evalMap Φ κ d e n Z).image (Φ.polys κ v)

variable {κ d e n Z} {u v A B : ℝ}

theorem bdl_code_jets : Bdl (code Φ κ d e n Z v) := (Class.HasMap.tuple fun _ => Φ.bdl_hasMap_oper isOper_evalOp).image Φ.neutral_polys.1

theorem jet_mem_of_eval (o : n ≠ 0) {x} (m : x ∈ Φ.polys κ d) {Y} (y : On Φ.sitesᶜ Y) (z : Z) (h : (fun k => evalMap Φ κ d e n Z x (z, k)) ∈ Lin.Sub.pow κ Y) :
    Φ.jet κ z.1 e x ∈ Lin.Sub.pow κ Y := by
  simp only [evalMap, Lin.Map.tuple_apply] at h
  rw [jet_eq_scaleOp Φ o m]; exact Φ.oper_mem (isOper_scaleOp (.adm _) (.adm _)) (Φ.stable y) h

theorem rk_code (inj : Set.InjOn Frac.val Z) (o : n ≠ 0) (he : 0 ≤ e) (hv : 0 ≤ v) (l : v ≤ d) (fit : v ≤ Nat.card κ) (m : v ≤ #Z * e) : rk (code Φ κ d e n Z v) = v := by
  refine .trans ?_ (((evalMap Φ κ d e n Z).rk_exact _).trans (Φ.rk_polys hv fit))
  rw [code, right_eq_add, rk_eq_zero, ← le_bot_iff]
  refine fun x h => Lin.Sub.mem_bot.2 <| Φ.eq_zero_of_jets (s := Z) (c := fun z => z) (ε := fun _ => e) (by simp) (fun _ _ => he)
    (fun _ a _ b n => distinct_adm.2 (datum.emb.injective.ne (inj.ne a b n))) (Φ.polys_mono (by simpa) h.1) fun z m => Acts.mem_bot_pow.1 <|
      jet_mem_of_eval Φ o (Φ.polys_mono l h.1) (Class.bot _) ⟨z, m⟩ ?_
  rw [Lin.Sub.mem_bot.1 (Lin.Map.mem_preimage.1 h.2)]; exact zero_mem _

theorem ht_code_step (inj : Set.InjOn Frac.val Z) (s : 0 < Q.scale) (o : n ≠ 0) (he : 0 ≤ e) (hu : 0 ≤ u) (hv : u ≤ v) (l : v ≤ d) (fit : v ≤ Nat.card κ) (m : v ≤ #Z * e) (hA : 1 ≤ A) (hB : 1 ≤ B)
    (h : ∀ z ∈ Z, ‖toArch z.den‖ ≤ A ∧ ‖toArch z.val‖ ≤ B) (S : Finset SplitPrime) (k : ∀ p ∈ S, p.1 ∣ n ∧ v + u / p.1 < d) : ht (code Φ κ d e n Z v) ≤
      ht (code Φ κ d e n Z u) + (v - u) * Q.scale * (d * log A + v * log (2 * B) + e * log n - u / fldDeg * ∑ p ∈ S, log p.1 / p.1) := by
  wlog pos : ∀ p ∈ S, 0 < u generalizing S
  · obtain rfl := hu.antisymm (not_lt.1 fun h => pos fun _ _ => h); simpa using this ∅ (by simp) (by simp)
  have P (p : S) : (0 : ℝ) < p.1.1 := Nat.cast_pos.2 p.1.2.pos
  have θ (p : S) := div_pos (pos p p.2) (P p)
  have loc (p : S) := Local.split (W := W) (p := p) (mul_pos (θ p) s)
  have f (p) := (loc p).fact
  have hv0 := hu.trans hv
  have hd := hv0.trans l
  let T : L.Map κ (Z × κ) := .tuple fun z => (Φ.oper κ κ (evalOp Q d e n z)).comp (Φ.cut κ v)
  let V (p : S) := powerAt W datum.emb p.1.ideal (u / p.1.1 * Q.scale)
  let U (p : S) : (Red (V p)).Map κ (Z × κ) := .tuple fun z => (Φ.mod (V p)).oper κ κ (evalOp Q d e n z)
  have lifts (p : S) : Degree.Lifts (V p) (evalMap Φ κ d e n Z) (U p) := .tuple fun z => (Φ.red_oper isOper_evalOp_at).le
  have le : code Φ κ d e n Z u ≤ code Φ κ d e n Z v := Lin.Map.image_mono _ (Φ.polys_mono hv)
  have im : T.image (Φ.polys κ v) = code Φ κ d e n Z v := by
    ext y; simp only [code, Lin.Map.mem_image]
    exact exists_congr fun x => and_congr_right fun m => by rw [show T x = evalMap Φ κ d e n Z (Φ.cut κ v x) from rfl, Φ.mem_polys.1 m]
  have := Degree.zeros_le (u := T) (K := Φ.polys κ v) (A := code Φ κ d e n Z u) (V := V) (u' := fun p => (U p).comp ((Φ.mod (V p)).cut κ v))
    (.tuple fun z => mor_evalOp Φ hd he hv0 o (h z z.2).1 (h z z.2).2 hB)
    (by have := log_nonneg hA; have := log_nonneg (x := 2 * B) (by linarith); positivity) (fun p => (loc p).modulus)
    (fun p q n => powerAt_inf (loc p).pos.le (loc q).pos.le (SplitPrime.ideal_injective.ne (Subtype.coe_injective.ne n)))
    (fun p => (lifts p).comp (u := Φ.cut κ v) (Φ.red_oper (.jet .zero _)).le) Φ.neutral_polys.1 (bdl_code_jets Φ)
  have z (p : S) : exc (((U p).comp ((Φ.mod (V p)).cut κ v)).image (red (V p) (Φ.polys κ v))) (red (V p) (code Φ κ d e n Z u)) = 0 := by
    rw [excess_eq_zero₂, Φ.red_polys hv0, Lin.Map.image_le_iff]
    intro x m
    have q := (Φ.mod (V p)).rem_mem_polys (IsMonic.equation (Q := Q) (s := range p.1) (fun j _ => Powers.nat (R := W.Integral (V p)) j) fun _ _ => (θ p).le) x
    rw [sum_const, card_range, nsmul_eq_mul, mul_div_cancel₀ _ (P p).ne', ← Φ.red_polys hu] at q
    rw [Lin.Map.mem_preimage, Lin.Map.comp_apply, (Φ.mod (V p)).mem_polys.1 m]
    convert (lifts p).reduces.mapsTo (Y := code Φ κ d e n Z u) (fun x m => Lin.Map.mem_image.2 ⟨x, m, rfl⟩) _ q using 1
    exact funext fun z => (congrFun (evalOp_rem ((loc p).kills Φ (θ p).le) (fun _ => isOper_evalOp_at)
      ((loc p).powers (p.1.norm_int_le _)) ((loc p).cases _) (θ p) (k p p.2).1 ((mul_div_cancel₀ _ (P p).ne').trans_le hv) (k p p.2).2 m) z.2).symm
  simp only [z, im, sup_of_le_left le, excess_of_ge₂ le, Φ.neutral_polys.2, rk_code Φ inj o he hv0 l fit m, rk_code Φ inj o he hu (hv.trans l) (hv.trans fit) (hv.trans m)] at this
  rw [show ∑ p : S, ddeg (V p) * (v - u - 0) = (v - u) * Q.scale * (u / fldDeg) * ∑ p ∈ S, log p.1 / p.1 by
    rw [← sum_coe_sort S, mul_sum]; exact sum_congr rfl fun _ _ => by rw [degree_powerAt, SplitPrime.absNorm_ideal]; ring] at this
  linarith

omit [Q.Linear] in
variable (W) in
theorem exists_ht_code : ∃ C ≥ 0, ∀ {Q : Width τ} [Q.Linear] (Φ : Frame W Q) {κ : Type} [Finite κ] {q : ℕ} {e v c A B : ℝ} {Z : Finset Frac}, Q.scale = q → 0 < q →
    0 ≤ e → 0 < v → v ≤ Nat.card κ → v ≤ #Z * e → 1 ≤ A → 1 ≤ B → (∀ z ∈ Z, ‖toArch z.den‖ ≤ A ∧ ‖toArch z.val‖ ≤ B) → 2 * B * A ^ 2 ≤ c * fldRoot q ^ 2 → Set.InjOn Frac.val Z →
      ht (code Φ κ (v / q * (q + 1)) e (primorial q) Z v) ≤ q * v * (v * (c + C) + 3 * (e * q)) := by
  obtain ⟨C, C0, primes⟩ := exists_primes
  refine ⟨C + 2, by positivity, fun {Q} _ Φ κ _ q e v c A B Z s q0 he hv fit m hA hB h size inj => ?_⟩
  have q1 : (1 : ℝ) ≤ q := Nat.one_le_cast.2 q0
  obtain ⟨t, rfl⟩ : ∃ t, v = t * q := ⟨v / q, by field⟩
  have t0 : 0 < t := pos_of_mul_pos_left hv q.cast_nonneg
  rw [mul_div_cancel_right₀ _ (by positivity)]
  have prim : log (primorial q) ≤ q * 3 := (log_le_log (Nat.cast_pos.2 (primorial_pos q)) (Nat.cast_le.2 (primorial_le_four_pow q))).trans <| by
    rw [Nat.cast_pow, log_pow]; gcongr; exact (log_le_sub_one_of_pos (by simp)).trans (by norm_num)
  have key (j : ℕ) (l : j ≤ q) : ht (code Φ κ (t * (q + 1)) e (primorial q) Z (t * j)) ≤ t * q * (t * (j * (q + 1) * log A + j * (j + 1) / 2 * log (2 * B) -
      (j * (j - 1) / 2 * log q - q * (j * (C + 1) - (q - j) * (log q - log (q - j)))) / fldDeg) + j * (e * (q * 3))) := by
    induction j with
    | zero => simp [code]
    | succ j ih =>
      replace ih := ih (by omega)
      replace l : (j + 1 : ℝ) ≤ q := mod_cast l
      have r : (0 : ℝ) < q - j := by linarith
      have r1 : (1 : ℝ) ≤ q / (q - j) := (one_le_div r).2 (by simp)
      obtain ⟨S, a, b⟩ := primes _ q r1 q1
      have l' : t * (j + 1) ≤ t * q := by gcongr
      push_cast
      refine (ht_code_step Φ inj (u := t * j) (by rw [s]; positivity) (primorial_pos q).ne' he (by positivity) (by linarith) (by linarith) (l'.trans fit) (l'.trans m) hA hB h S
        fun p m => ⟨p.2.dvd_primorial_iff.2 (mod_cast (a p m).2), ?_⟩).trans ?_
      · have : (j / p.1 : ℝ) < q - j := (div_lt_comm₀ r (Nat.cast_pos.2 p.2.pos)).1 (lt_of_le_of_lt (div_le_div_of_nonneg_right (by linarith) r.le) (a p m).1)
        rw [mul_div_assoc]; nlinarith
      replace r1 := log_nonneg r1
      rw [log_div (by positivity) r.ne'] at b r1
      have x : j * log q - q * (log q - log (q - j) + C) ≤ j * ∑ p ∈ S, log p.1 / p.1 := by nlinarith [j.cast_nonneg (α := ℝ)]
      have y : (q - (j + 1)) * (log (q - j) - log (q - (j + 1))) ≤ 1 := by
        obtain l | l := (sub_nonneg.2 l).eq_or_lt
        · simp [← l]
        rw [← log_div r.ne' l.ne']; grw [log_le_sub_one_of_pos (by positivity)]; exact le_of_eq (by field)
      rw [s]
      linear_combination ih + t * q * (e * prim + t * (fldDeg : ℝ)⁻¹ * (x + (q : ℝ) * y))
  refine (key q le_rfl).trans ?_
  have c0 : 0 ≤ c := nonneg_of_mul_nonneg_left (le_trans (by positivity) size) (by positivity)
  have x : log (2 * B) + 2 * log A - 2 * (log q / (2 * fldDeg)) ≤ c := by
    have := (log_le_self (by positivity)).trans ((div_le_iff₀ (by positivity)).2 size)
    rwa [log_div (by positivity) (by positivity), log_mul (by positivity) (by positivity), log_pow, log_pow, log_exp] at this
  have y : (log q + q * (C + 1)) / fldDeg ≤ _ := div_le_self (by positivity) (Nat.one_le_cast.2 fldDeg_pos)
  linear_combination t ^ 2 * q ^ 2 * ((q + 1 : ℝ) / 2 * x + y + log_le_self q.cast_nonneg + c / 2 * q1)

end RankTwoForms.Integers.Orbits.Sharp
