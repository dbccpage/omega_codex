import Gln.GaussianModel.RankTwo.Congruence.Fibre.GaussFibre.Charts
import Gln.GaussianModel.RankTwo.Foundations.SampledSystems.Product

noncomputable section
namespace RankTwoForms.Congruence.Fibre.Twist
open GaussianFoundations GaussianFoundations.Galois Maass Lin.Sub ValuedField Filter Topology
variable {K : Lin} [Tensor K] [ValuedField K] {P : Type} {M C : K.Mod Unit} {J R : K.Sub Unit} {A B : P → K.Sub Unit} {S : Set Site} {τ Λ δ n : ℝ} (w : Weight P)

def smallExponentMeanLeak (A : P → K.Sub Unit) (J : K.Sub Unit) (τ : ℝ) : ℝ := w fun z => exc (lead τ (lat J ⊔ sub (A z))) (red (A z) ⊔ red J)

theorem rankModulo_lead_le_excMod_sub (J A : K.Sub Unit) (p : 0 < τ) : exc (lead τ (lat J ⊔ sub A)) (red A ⊔ red J) ≤ 2 * (excMod (2 * τ) J A - exc (red J) (red A)) := by
  have q : τ ≤ 2 * τ := by linarith
  have e (t) (p : 0 ≤ t) : lead t (lat J ⊔ sub A) = lead t (lat J ⊔ lat A) := by rw [← lead_inf_ball _ p, sup_inf_assoc_of_le _ (lat_le_ball J)]; rfl
  have f : fib (lat J ⊔ lat A) = red A ⊔ red J := by rw [fib_sup (lat_le_ball J), fib_lat, fib_lat, sup_comm]
  have a := mul_rk_fib_le (lat J ⊔ lat A) p.le
  have b := mul_rk_lead_le (lat J ⊔ lat A) q
  have c := len_eq_of_le_right (lat J ⊔ lat A) (ball_le_ball q)
  have : len (lat J) (lat A ⊔ ball (2 * τ)) = 2 * τ * excMod (2 * τ) J A := by
    rw [excMod, mul_div_cancel₀ _ (by positivity), sup_comm, sup_comm (sub A), lat.eq_1 A, ← sup_inf_assoc_of_le _ (ball_le_ball (p.le.trans q)),
      len_inf_of_le (lat_le_ball J)]
  rw [len_sup_eq (lat J) (lat A) (ball (2 * τ)), len_lat_ball _ (p.le.trans q), this] at c
  rw [f] at a
  rw [e τ p.le, excess_of_ge₂ (by simpa [f] using lead_mono p.le (le_refl (lat J ⊔ lat A))), exc, sup_comm (red J), red.rk_eq A]
  exact le_of_mul_le_mul_left (by linarith) p

variable {w} in
theorem eventually_smallExponentMeanLeak_le (h : w.Steady A) (J) (p : 0 < δ) : ∀ᶠ τ in 𝓝[>] 0, smallExponentMeanLeak w A J τ ≤ δ := by
  filter_upwards [eventually_nhdsGT_zero_mul_left two_pos ((w.steady_iff.1 h J).eventually_lt_const (lt_add_of_pos_right _ (half_pos p))),
    self_mem_nhdsWithin] with τ k q
  refine (w.mono (fun z => rankModulo_lead_le_excMod_sub J (A z) q) (by fun_prop) ((Bdd.const 2).mul ((bdd_excMod _ _ _ (mul_pos two_pos q)).sub (by fun_prop)))).trans ?_
  rw [w.const_mul, w.map_sub]; unfold Weight.share at k; linarith

theorem hull_piece_le [HasLim A] [HasLim B] {c : Chart M} {d : Chart C} (o : c.Sits S) (o' : d.Sits Sᶜ) (a : ∀ z, On S (A z)) (b : ∀ z, On Sᶜ (B z))
    (r : On S R) (j : On S J) (i : R ≤ c.E) (i' : J ≤ c.E) (e : ∀ z, exc (span C) (B z) = n) (p : 0 ≤ τ) (l : 0 ≤ Λ) :
    τ * (sampledSystem₂ (red R) (fun z => c.kernel A z ⊔ red J) * d.fibre B C).hull w Λ ≤
      w.lenHull Λ (c.φ.act (lat R) * C) (fun z => vanish (M * C) (fun z => A z ⊔ B z) (fun _ => τ) z ⊔ c.φ.act (lat J) * C) +
        τ * Λ * (smallExponentMeanLeak w (c.ker A) J τ * n) := by
  have := o.E; have := o'.E; have ka z := o.ker (a z); have kb z := o'.ker (b z)
  have act {R} (r : On S R) : (Chart.mul o o').φ.act (lat (R ⊓ d.E)) = c.φ.act (lat R) * C := by
    rw [← lat_mul_lat (by sites), Chart.mul_φ, Chart.act_mul_mul o o' (by sites) (by sites), d.act]
  let Z (z) := c.φ.act (lat J) * C ⊔ sub (A z ⊔ B z)
  let L (z) := lead τ (lat J ⊔ sub (c.ker A z))
  have h := Chart.hull_lead_le w (lat_le_ball (R ⊓ d.E)) (fun z => (Chart.mul o o').down (Z z)) p l
  have k (z) : lead τ ((Chart.mul o o').down (Z z)) ≤ L z ⊔ red (d.ker B z) := by
    simp only [Z, L]
    rw [← act j, Chart.down_sup _ (lat_le_sub_iff.2 (inf_le_inf_right _ i')), Chart.down_sub _ (fun z => A z ⊔ B z), Chart.ker_mul o o' a b,
      ← lead_sub τ, ← Apart.lead_sup (by sites), sup_assoc, ← Hom.map_sup]
    exact lead_mono le_rfl (sup_le_sup (lat_mono inf_le_left) (sub.mono inf_le_right))
  rw [← Chart.lenHull_eq w _ (lat_mono (inf_le_inf_right _ i)) τ Z l, act r, fib_lat, red.map_inf_of_indep (by sites)] at h
  have v (z) : vanish (M * C) (fun z => A z ⊔ B z) (fun _ => τ) z ⊔ c.φ.act (lat J) * C = twist τ (M * C) ⊔ Z z := by simp only [vanish, Z]; ac_rfl
  simp only [v, Chart.fibre, Chart.leads_self, Chart.kernel_eq]
  grw [← h, ← w.hull_mono le_rfl le_rfl k l, sampledSystem_mul (S := S) (by sites) (by sites) (by sites) (by sites), Samp.hull_sampled _ _ _ l,
    w.hull_le_add_inf (red R ⊓ red d.E) _ (fun z => L z ⊔ red (d.ker B z)) l, mul_add, mul_assoc, smallExponentMeanLeak, ← w.mul_const]
  gcongr _ + _ * (_ * w fun z => ?_) with z
  have := excess_inf_sup_pow (S := S) (N := L z) (X := red (c.ker A z) ⊔ red J) (M := red d.E) (M' := red (d.ker B z)) (by simp only [L]; sites) (by sites)
    (by sites) (by sites)
  rw [pow_unit, pow_unit] at this
  rw [← e z, ← d.excess_kernel, Chart.kernel_eq, ← this]
  have : red R ⊓ red d.E ⊓ (L z ⊔ red (d.ker B z)) ≤ red (d.ker B z) ⊔ L z ⊓ red d.E := by rw [← sup_inf_assoc_of_le _ (red.mono (d.ker_le B z))]; order
  exact sub_le_sub_right (rk_mono (by order)) _

end RankTwoForms.Congruence.Fibre.Twist
