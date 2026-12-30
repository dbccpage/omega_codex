import Gln.GaussianModel.RankTwo.Planes.States.GenericFibreProperties
import Gln.GaussianModel.RankTwo.Planes.Lines.Main

noncomputable section
namespace RankTwoForms.Planes.States
open GaussianFoundations Maass Lattices Letters Sheets Lines Points Filter Topology MeasureTheory Finset Real
open scoped BigOperators
variable {τ : Scale} {L : Lin} [World L] {W : AllFields τ L} {d : ℕ} {b : G} {A c θ : ℝ} {X : Script W d A} {ρ : Reader W X.T X.S X.J} (Λ : Pair (X := X) ρ c b)

def corr (P : Problem) (g : Stage d) : ℝ := 𝔼 k, meet (ρ.cell (X.word P (k * g))) (Λ.E k)

theorem abs_expect_sub_le {α : Type} [Fintype α] [Nonempty α] {f g d : α → ℝ} (h : ∀ a, |f a - g a| ≤ d a + c) : |𝔼 a, f a - 𝔼 a, g a| ≤ 𝔼 a, d a + c := by
  grw [← expect_sub_distrib, abs_expect_le, expect_le_expect fun a _ => h a]; simp [expect_add_distrib]

variable [Sheaves L] [Places L]

variable (W) in
def meetAt (p : RayPrime) (v : L.Place) (θ : ℝ) (Y E : L.Sub Unit) : ℝ := rk Y - (testAt (power W p 1) v).exc θ Y E

variable (W) in
def drop (p : RayPrime) (Y E : L.Sub Unit) (v : L.Place) : ℝ := exc Y E - (testAt (power W p 1) v).exc (√p)⁻¹ Y E

theorem drop_nonneg (p Y E v) : 0 ≤ drop W p Y E v := by simp [drop]

theorem sum_drop_le {Y E} (y : Bdl Y) (e : Bdl E) (S : Finset RayPrime) : ∑ p ∈ S, log p / √p * ∫ v, drop W p Y E v ∂placesOver W.primes p ≤ classDeg * (ht Y + ht E) := by
  have n := classDeg_pos
  have := sum_integral_loss_le (.fst + .snd) W.primes S (fun p => log p / classDeg * (√p)⁻¹) (Class.prod _ y e)
  grw [← ht_prod y e, ← this, mul_sum]
  refine sum_le_sum fun p _ => le_of_eq ?_
  simp only [drop, Tests.exc, exc, ← Lin.Sub.sup_eq_map, sub_sub_sub_cancel_right, one_mul, power_eq,
    testAt_smul _ _ _ _ (W.primes.div_nonneg _) (div_nonneg (log_prime_pos _).le classDeg.cast_nonneg)]
  rw [← mul_assoc]; congr 1; field_simp

theorem abs_meetAt_sub_le {p : RayPrime} {t} (m : t ∈ Set.Icc (√p)⁻¹ θ) (v Y Z E) :
    |meetAt W p v t Z E - rk (Y ⊓ E)| ≤ (testAt (power W p 1) v).dist θ Y Z + drop W p Y E v := by
  have swap := testAt_excess_swap (ι := Unit) (power W p 1) v t
  have tri := testAt_excess_triangle (ι := Unit) (power W p 1) v t
  have := monotone_testAt_excess (power W p 1) v Y E m.1
  have := testAt_excess_le_excess (power W p 1) v t Y E
  grw [← testAt_dist_mono _ _ _ _ m.2]
  simp only [meetAt, drop, exc, abs_le] at *
  constructor <;> linarith [swap Z E, swap Y E, tri E Y Z, tri E Z Y, rk_sup_add_inf Y E, testAt_excess_le_dist (power W p 1) v t Y Z,
    testAt_excess_swap_le_dist (power W p 1) v t Y Z]

theorem eventually_meetAt (F : Far W) (Z : F.I → L.Sub Unit) [HasLim Z] (E) (p : 0 < c) :
    ∀ᶠ t in 𝓝[>] 0, ∀ᶠ i in F.𝒰, |rk (fibre F Z ⊓ fibre F fun _ => E) - meetAt W (F.p i) (F.v i) t (Z i) E| ≤ c := by
  have e : rk (fibre F Z ⊓ fibre F fun _ => E) = rk (F.limit.lim Z) - exc (fibre F Z) (fibre F fun _ => E) := by
    rw [← ValuedField.red.rk_eq (F.limit.lim Z), exc]; linarith [rk_sup_add_inf (fibre F Z) (fibre F fun _ => E)]
  filter_upwards [((ValuedField.tendsto_excMod_zero (F.limit.lim Z) (F.limit.lim fun _ => E)).const_sub (rk (F.limit.lim Z))).eventually
    (eventually_abs_sub_lt _ p).eventually_nhds, self_mem_nhdsWithin] with t h o
  exact (((F.limit.tendsto_rk Z).sub (F.limit.tendsto_excMod Z (fun _ => E) o)).eventually h).mono fun _ l => by rw [e, abs_sub_comm]; exact l.le

def Copies (θ : ℝ) (p : RayPrime) (P Q : Problem) (u : Stage d) (v : L.Place) : Prop := ∀ s ∈ Set.Icc (√p)⁻¹ θ, ∀ g,
  |𝔼 k, 𝔼 t, meetAt W p v s (ρ.cell (X.word Q (k * g)) t) (Λ.E k t) - corr Λ P (g * u)| ≤ c

def fibreCorrelation (F : Far W) (Q : F.I → Problem) (g : F.I → Stage d) : ℝ :=
  𝔼 k, meet (fun t => fibre F fun i => ρ.cell (X.word (Q i) (k * g i)) t) fun t => fibre F fun _ => Λ.E k t

theorem eventually_copies (p : 0 < c) (o : 0 < θ) (F : Far W) (Q : F.I → Problem) (g : F.I → Stage d) :
    ∀ᶠ i in F.𝒰, ∀ P u, Copies Λ θ (F.p i) P (Q i) u (F.v i) → |fibreCorrelation Λ F Q g - corr Λ P (g i * u)| ≤ 2 * c := by
  have (k : Stage d) (t) : HasLim fun i => ρ.cell (X.word (Q i) (k * g i)) t := .of_on (X.countable.1.union ρ.countable) fun _ => ρ.on ..
  have h k t := eventually_meetAt F (fun i => ρ.cell (X.word (Q i) (k * g i)) t) (Λ.E k t) p
  simp only [← eventually_all] at h
  obtain ⟨s, h, z, l⟩ := (h.and (Ioc_mem_nhdsGT o)).exists
  filter_upwards [h, (tendsto_sqrt_atTop.comp F.tendsto_real).inv_tendsto_atTop.eventually_le_const z] with i h z P u k
  refine (abs_sub_le ..).trans ((add_le_add ?_ (k s ⟨z, l⟩ _)).trans (two_mul c).ge)
  exact (abs_expect_sub_le fun k => abs_expect_sub_le (d := 0) fun t => (h k t).trans (zero_add c).ge).trans (by simp)

theorem measure_copies (z : 0 < c) (o : 0 < θ) (p P Q u) : c * (placesOver W.primes p).real {v | ¬Copies Λ θ p P Q u v} ≤
    𝔼 k, 𝔼 t, distAt (power W p θ) (ρ.cell (X.word P (k * u)) t) (ρ.cell (X.word Q k) t) +
      ∑ z : Stage d × Stage d × X.T, ∫ v, drop W p (ρ.cell (X.word P z.1) z.2.2) (Λ.E z.2.1 z.2.2) v ∂placesOver W.primes p := by
  let D v k := 𝔼 t, (testAt (power W p 1) v).dist θ (ρ.cell (X.word P (k * u)) t) (ρ.cell (X.word Q k) t)
  let E v (z : Stage d × Stage d × X.T) := drop W p (ρ.cell (X.word P z.1) z.2.2) (Λ.E z.2.1 z.2.2) v
  have key v (l : 𝔼 k, D v k + ∑ z, E v z ≤ c) : Copies Λ θ p P Q u v := fun s m g => by
    rw [← Fintype.expect_equiv (.mulRight g) (fun k => D v (k * g)) _ fun _ => rfl] at l
    have one k t : drop W p (ρ.cell (X.word P (k * g * u)) t) (Λ.E k t) v ≤ ∑ z, E v z :=
      le_of_eq_of_le (by simp only [E]) (single_le_sum (f := E v) (fun _ _ => drop_nonneg _ _ _ _) (mem_univ (k * g * u, k, t)))
    have := abs_expect_sub_le fun k => abs_expect_sub_le fun t =>
      (abs_meetAt_sub_le m v _ (ρ.cell (X.word Q (k * g)) t) _).trans (add_le_add le_rfl (one k t))
    simp only [corr, meet, ← mul_assoc]; exact this.trans l
  have mean {α : Type} [Fintype α] {f : α → L.Place → ℝ} {g : α → ℝ} (h : ∀ a, Integrable (f a) (placesOver W.primes p) ∧ ∫ v, f a v ∂placesOver W.primes p = g a) :
      Integrable (fun v => 𝔼 a, f a v) (placesOver W.primes p) ∧ ∫ v, 𝔼 a, f a v ∂placesOver W.primes p = 𝔼 a, g a := by
    simp only [Fintype.expect_eq_sum_div_card, integral_div, integral_finsetSum _ fun a _ => (h a).1, h, and_true]
    exact (integrable_finsetSum _ fun a _ => (h a).1).div_const _
  have d := mean (f := fun k v => D v k) fun k => mean fun t => ⟨integrable_testAt_dist .., (placeLaw_power (θ := 1) W p).integral_dist o ..⟩
  have i z : Integrable (E · z) (placesOver W.primes p) := (integrable_const _).sub (integrable_testAt_excess ..)
  have e := integrable_finsetSum univ fun z _ => i z
  have pos v : 0 ≤ 𝔼 k, D v k + ∑ z, E v z := add_nonneg (expect_nonneg fun _ _ => expect_nonneg (by simp)) (sum_nonneg fun _ _ => drop_nonneg ..)
  have markov := mul_meas_ge_le_integral_of_nonneg (f := fun v => 𝔼 k, D v k + ∑ z, E v z) (.of_forall pos) (d.1.add e) c
  rw [integral_add d.1 e, d.2, integral_finsetSum _ fun z _ => i z, smul_power, mul_one] at markov
  have : {v | ¬Copies Λ θ p P Q u v} ⊆ {v | c ≤ 𝔼 k, D v k + ∑ z, E v z} := fun v n => le_of_not_ge (α := ℝ) (mt (key v) n)
  exact (mul_le_mul_of_nonneg_left (measureReal_mono this) z.le).trans markov

def CopiesAtMostPlaces (θ : ℝ) (p : RayPrime) (P : Problem) : Prop :=
  ∀ Q u, Tied W (power W p θ) Λ.h X.lip d P Q u → (placesOver W.primes p).real {v | ¬Copies Λ θ p P Q u v} ≤ 1 / 40

theorem eventually_firm₂ {B} (p : 0 < c) (a : 1 ≤ A) (r : Rigid ρ B Λ.r Λ.h (c / 1000)) : ∀ᶠ ζ in atTop, ∀ θ > 0, ∀ f : ℕ → ℕ,
    (∀ᶠ x in atTop, f x ∈ Set.Icc ζ x) → ∀ᶠ x in usual, CopiesAtMostPlaces Λ θ x.1 ⟨B, Λ.r, 1, f x.2⟩ := by
  obtain ⟨C, cost, r⟩ := r
  filter_upwards [eventually_forall_ge_atTop.2 (r.and ((eventually_bound B Λ.one_le).and (eventually_gt_atTop 0)))] with ζ r θ o f m
  have log_le {x} (m : f x ∈ Set.Icc ζ x) : log (f x) ≤ log x := log_le_log (mod_cast (r _ m.1).2.2) (mod_cast m.2)
  let Y (x : ℕ) k t := ρ.cell (X.word ⟨B, Λ.r, 1, f x⟩ k) t
  let I := Stage d × Stage d × X.T
  have u := usual_le (d := fun p x => cost (f x) (power W p θ)) (C := |C| / (θ / classDeg)) (ε := c / 1000) (by positivity) <| m.mono fun x m => by
    obtain ⟨s, r⟩ := (r _ m.1).1
    refine ⟨fun _ => (r _ (modulus_power o)).1, fun S => ?_⟩
    grw [div_mul_eq_mul_div, le_div_iff₀' (div_pos o (mod_cast classDeg_pos)), mul_sum, ← log_le m, ← le_abs_self, ← s S (power W · θ) (fun _ _ => modulus_power o) fun _ _ _ _ => power_inf o.le o.le]
    gcongr 1 with p; rw [divisorDegree_power, mul_div_right_comm, ← mul_assoc]; gcongr
    exacts [(r _ (modulus_power o)).1, div_le_self (log_prime_pos p).le (one_le_sqrt.2 (one_lt_prime p).le)]
  have v (z : I) := usual_le (d := fun p x => ∫ v, drop W p (Y x z.1 z.2.2) (Λ.E z.2.1 z.2.2) v ∂placesOver W.primes p) (ε := c / 1000 / Fintype.card I)
      (C := classDeg * (Fintype.card X.T * A * 3 * Λ.r + 1)) (by positivity) <| by
    obtain ⟨k, k', t⟩ := z
    filter_upwards [m, (tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).eventually_ge_atTop (ht (Λ.E k' t))] with x m (l : _ ≤ log x)
    refine ⟨fun _ => integral_nonneg (drop_nonneg _ _ _), fun S => (sum_drop_le (ρ.bdl ..) (Λ.on ..).2 S).trans ?_⟩
    have h := ρ.ht_cell (X.word ⟨B, Λ.r, 1, f x⟩ k)
    rw [mul_assoc]; gcongr _ * ?_
    grw [Fintype.expect_eq_sum_div_card, div_le_div_iff_of_pos_right (by positivity), ← single_le_sum (fun t _ => ht_nonneg (ρ.bdl _ t)) (mem_univ t),
      (X.size k (r _ m.1).2.1.tame).1, log_le m] at h
    linarith
  filter_upwards [u, eventually_all.2 v, usual_snd.eventually m] with ⟨q, x⟩ u v m Q w link
  have := measure_copies Λ p o q ⟨B, Λ.r, 1, f x⟩ Q w
  grw [sum_le_sum fun z _ => v z, sum_const, card_univ, nsmul_eq_mul, mul_div_cancel₀ _ (by positivity), ((r _ m.1).1.2 _ (modulus_power o)).2 Q w link, u] at this
  exact le_of_mul_le_mul_left (this.trans (by linarith)) p

end RankTwoForms.Planes.States
