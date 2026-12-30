import Gln.GaussianModel.QuaternionForms.LocalFactors.NewtonPotentialPoles
import Gln.GaussianModel.QuaternionForms.Cone.ConeFromCrossingMeasure

noncomputable section
namespace QuaternionForms.Factors
open MeasureTheory Set Filter Cone Spin Complex ComplexConjugate GaussianFoundations.Zeros.LFun
open GaussianFoundations (Flow)
open GaussianFoundations.Zeros (Full URep)
open GaussianFoundations.Laurent (haarLaw)
open GaussianFoundations.Statement (factorAt)
variable {Z : Flow} {G : Type} [Group G] [TopologicalSpace G] [MeasurableSpace G] [Scaled G] {κ : Measure Z} {D : Spot → Subgroup Z} {μ : Spot → Measure Z}
  {Y : Shape G} {ι : ScaledHom G Z} {a : ℝ → ℂ} {ρ : URep Z} {L : ℂ → ℂ} (t : IsTerms κ ρ a)
include t

theorem hasEquation {M : Nat.Primes → ℂ → ℂ} (h : Arch a L) (k : ∀ p s, 1 < s.re → M p s = factorAt a p s) :
    ∃ r : ℕ, ∫ g, ρ.char g ∂GaussianFoundations.Zeros.haar Z = r ∧ HasEquation L M r := by
  obtain ⟨r, n, e, F⟩ := t.formula
  have c := GaussianFoundations.Motives.Conductors.completes_product F
  obtain ⟨B, A, f⟩ := c.eq
  obtain ⟨B', A', g⟩ := h.eq
  obtain ⟨x, y, rfl⟩ : ∃ x y : ℝ, B = B' + (x + y * I) := ⟨(B - B').re, (B - B').im, by rw [re_add_im]; ring⟩
  refine ⟨r, e, Real.exp x, exp (A' - A - conj (A' - A) - y * I), _, Real.exp_pos _, by simp [norm_exp],
    c.entire.fun_mul (b := fun s => exp (A' - A - y * I * s)) (by fun_prop), fun s z => by_contra fun l => ?_, fun s => ?_, fun s l => ⟨_,
      (hasSum_loc t.bound l).cexp.congr_fun fun p => k p s l, ?_⟩⟩
  · simp [Sparse.product_eq_exp (n := fun t => n t) (u := up s) F.sparse (fun e => l (by simp [up] at e; linarith))] at z
  · rw [star_def, map_mul, conj_product, mul_left_comm, ← exp_conj, ← exp_add]
    congr 2 <;> simp [up, map_ofNat] <;> ring
  · rw [show product _ (up s) = _ from f s l, g s (by linarith), cpow_def_of_ne_zero (by simp), ← ofReal_log (Real.exp_nonneg x), Real.log_exp]
    simp only [mul_assoc (_ ^ r), ← exp_add, GaussianFoundations.Motives.Conductors.logLocalFactorProduct]; congr 2; ring

variable (h : Cone.Splits κ D μ) (full : Full κ) (bot : Y.H = ⊥)
include h full bot

theorem arch_real (l : Local none (μ none) Y ι) {w : G → WeilReal} (u : ∀ σ, (w σ).1.1 = Y.u σ) (im : Y.image (inertia G) = pin) {χ}
    (f : FactorOf WeilReal.Basic χ L) (e : ∀ σ, ρ.char (ι σ) = χ (w σ)) : Arch a L := by
  obtain ⟨F, b, c, A, val, int⟩ := terms_real f
  have ae : ∀ᵐ ξ, 0 < ξ → a ξ = b ξ := by
    rw [← (Spot.line l.periods).map_pos, ae_map_iff measurable_pos.aemeasurable (measurableSet_Ioi.imp (measurableSet_eq_fun t.measurable A.measurable))]
    refine (l.mean h full t).mono fun σ m p => smul_right_injective ℂ (zero_lt_one.trans_le (Spot.one_le_density none p)).ne' ((m p).symm.trans ?_)
    have k : Continuous ((Y.hom bot).comp (inertia G).subtype) := (Y.continuous_hom bot).comp continuous_subtype_val
    have map := map_eq_haarOn (haarLaw (inertia G)) ((Y.hom bot).comp (inertia G).subtype) k
    rw [MonoidHom.range_comp, Subgroup.range_subtype, ← Y.image_of_bot, im] at map
    have := continuous_weight p
    refine .trans ?_ ((int _ p).trans (mul_comm ..))
    rw [← integral_haarOn_mul_left ((mem_weil (u σ)).1 (w σ).2), ← map, integral_map k.aemeasurable (Continuous.aestronglyMeasurable (by fun_prop))]
    congr 1; ext τ
    rw [e, val _ _ _ (u _), Y.density_one_one, bot, pos_coset, show Y.rot (σ * τ) = _ from (Y.hom bot).map_mul σ τ]
    exact real_smul.trans (mul_comm ..)
  obtain ⟨B, C, eq⟩ := A.eq
  exact ⟨t.measurable, ⟨_, t.bound⟩, B, C, fun s p => (eq s p).trans
    (congrArg (exp <| · + _) (setIntegral_congr_ae measurableSet_Ioi (ae.mono fun ξ e p => by rw [e p])))⟩

theorem factor_prime {p : Nat.Primes} [Fact p.1.Prime] (l : Local p (μ p) Y ι) (w : G ≃ₜ* WeilGroup p × S3) (u : ∀ σ, (w σ).2 = Y.rot σ)
    (d : ∀ σ, pos σ = WeilGroup.deg (w σ).1 * Real.log p) {χ} (f : FactorOf (WeilGroup.Basic p) χ L) (e : ∀ σ, ρ.char (ι σ) = χ (w σ)) {s : ℂ} (z : 0 < s.re) :
    L s = factorAt a p s := by
  have log := log_prime_pos p
  obtain ⟨b, C, -, eq, int⟩ := terms_prime (haarLaw (inertia G)) (j := w.toMonoidHom.comp (inertia G).subtype) (w.continuous.comp continuous_subtype_val)
    (w.surjective.forall.2 fun σ => by simp [d, log.ne', -Real.log_eq_zero, show ∀ a, (w : G ≃* _) a = w a from fun _ => rfl]) f
  refine (eq s z).trans (congrArg exp (tsum_congr fun j => congrArg (· / _ * _) ?_))
  obtain ⟨θ, k⟩ := (Spot.cyclic l.periods).exists_frobenius
  obtain ⟨σ, q, m⟩ := ((frequently_ae_iff.2 (((Spot.cyclic l.periods).haar_fibre (θ ^ j.1)).trans_ne one_ne_zero)).and_eventually (l.mean h full t)).exists
  rw [pos_pow, k] at q
  rw [q] at m
  refine .trans ?_ ((m (mul_pos (mod_cast j.2) log)).trans (one_smul ..))
  rw [← int j (w σ) j.2 (Int.cast_injective (α := ℝ) (mul_right_cancel₀ log.ne' ((d σ).symm.trans q)))]
  congr 1; ext τ
  rw [e, Y.density_one_one, bot, pos_coset, q, ← u, map_mul w]; exact mul_comm ..

end QuaternionForms.Factors
