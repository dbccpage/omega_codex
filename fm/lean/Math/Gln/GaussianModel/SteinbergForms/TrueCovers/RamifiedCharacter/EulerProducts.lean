import Gln.GaussianModel.SteinbergForms.Automorphic.StandardLFunction.Main
import Gln.GaussianModel.RankTwo.Automorphic.Ideals.Moments

noncomputable section
namespace SteinbergForms.Actual.Sign
open NumberField GaussianFoundations.Ideles Filter Topology Analysis.Standard
open MeasureTheory hiding integral
open GaussianFoundations.HeckeCharacters₂ (pull)
open SteinbergRankThree.Statement (charAt)
open scoped Classical
variable [Datum] {f : Frame} {α : Place F → Fin n → ℂ} {φ : AlgebraAdelesˣ → ℂ} {Φ : AlgebraAdeles → ℂ} {s : ℂ}

structure IsEigen (f : Frame) (α : Place F → Fin n → ℂ) (φ : AlgebraAdelesˣ → ℂ) : Prop extends IsBounded φ where
  satake (v h g) : Satake (fun a => φ (g * gl (f.ι v h) a)) (α v)
  norm : ∀ v ∉ f.S, ∀ i, ‖α v i‖ ≠ 0 ∧ ‖α v i‖ ≤ n * pnorm v ^ ((n + 1) * n) ∧ ‖α v i‖⁻¹ ≤ n * pnorm v ^ ((n + 1) * n)

def far : ℕ := (n + 1) * n + n + 2

theorem of_far (l : far < s.re) : n + 1 < s.re := l.trans_le' (mod_cast (by unfold far; omega : n + 1 ≤ far))

def product (S : Finset (Place F)) (α : Place F → Fin n → ℂ) (s : ℂ) : ℂ :=
  ∏ i, ∏' v : {v // v ∉ S}, (1 - (√(pnorm v.1 : ℝ) : ℝ) ^ m * ((pnorm v.1 : ℂ) ^ (-(s + m / 2)) * α v i))

theorem hasProd_product {S} (h : ∀ v ∉ S, ∀ i, ‖α v i‖ ≤ n * pnorm v ^ ((n + 1) * n)) (l : far < s.re) : product S α s ≠ 0 ∧
    HasProd (fun v : {v // v ∉ S} => ∏ i, (1 - (√(pnorm v.1 : ℝ) : ℝ) ^ m * ((pnorm v.1 : ℂ) ^ (-(s + m / 2)) * α v i))) (product S α s) := by
  have le (i) (v : {v // v ∉ S}) : ‖-((√(pnorm v.1 : ℝ) : ℝ) ^ m * ((pnorm v.1 : ℂ) ^ (-(s + m / 2)) * α v i))‖ ≤ (pnorm v.1 : ℝ) ^ (-2 : ℝ) := by
    have two := Automorphic.two_le_pnorm v.1
    have big : (n : ℝ) ≤ pnorm v.1 ^ n := mod_cast (Nat.lt_pow_self (one_lt_pnorm v.1)).le
    grw [norm_neg, norm_mul, norm_mul, h v v.2, big]
    rw [norm_pow, Complex.norm_of_nonneg (by positivity), Complex.norm_natCast_cpow_of_pos (one_lt_pnorm _).pos, Real.sqrt_eq_rpow, ← pow_add, ← Real.rpow_natCast,
      ← Real.rpow_natCast, ← Real.rpow_mul (by positivity), ← Real.rpow_add (by positivity), ← Real.rpow_add (by positivity)]
    refine Real.rpow_le_rpow_of_exponent_le (by linarith) ?_
    simp [far] at l ⊢; linarith
  have sum (i) := (((Automorphic.summable_pnorm (F := F) one_lt_two).congr fun _ => (Real.rpow_neg (Nat.cast_nonneg _) 2).symm).comp_injective (Subtype.val_injective (p := (· ∉ S)))).of_nonneg_of_le (fun _ => norm_nonneg _) (le i)
  simp only [product, sub_eq_add_neg]
  exact ⟨Finset.prod_ne_zero_iff.2 fun i _ => tprod_one_add_ne_zero_of_summable (fun v z => ((le i v).trans_lt
    (Real.rpow_lt_one_of_one_lt_of_neg (mod_cast one_lt_pnorm _) (by simp))).ne (by rw [eq_neg_of_add_eq_zero_right z]; simp)) (sum i),
    hasProd_prod fun i _ => (multipliable_one_add_of_summable (sum i)).hasProd⟩

namespace IsEigen
variable (h : IsEigen f α φ)
include h

theorem enlarge {S} (l : f.S ⊆ S) : IsEigen (f.enlarge l) α φ := ⟨h.1, fun v _ => h.satake v _, fun v k => h.norm v (mt (@l v) k)⟩

theorem satake_mul (χ : Idele F →* ℂ) {v : Place F} {z} (k) (e : ∀ ϖ : (v.adicCompletion F)ˣ, Valued.v ϖ.1 = WithZero.exp (-1 : ℤ) → χ (atFin v ϖ) = z) (x g) :
    Satake (fun a => φ (x * (g * gl (f.ι v k) a)) * χ (det (g * gl (f.ι v k) a))) (z * α v ·) := by
  convert (h.satake v k (x * g)).twist (χ.comp (atFin v)) e (χ (det g)) using 2
  rw [map_mul, map_mul, det_gl, mul_assoc x, mul_comm]; rfl

theorem twist {χ} (u : ∀ v ∉ f.S, charAt v χ ≠ 0) : IsEigen f (fun v i => charAt v χ * α v i) fun g => φ g * pull χ (det g) where
  continuous := h.continuous.mul (continuous_subtype_val.comp ((pull χ).continuous.comp continuous_unitNrd))
  bounded := by simpa using h.bounded
  left δ g := by rw [h.left, map_mul, map_mul, det_rational, GaussianFoundations.HeckeCharacters₂.pull_diag, one_mul]
  satake v k g := by simpa only [one_mul] using! h.satake_mul (Circle.coeHom.comp (pull χ).toMonoidHom) k (charAt_spec (u v k)) 1 g
  norm v k i := by simpa only [norm_mul, norm_charAt (u v k), one_mul] using h.norm v k i

theorem satake_size (z : ℂ) (v k x g) :
    Satake (fun a => φ (x * (g * gl (f.ι v k) a)) * (size (g * gl (f.ι v k) a) : ℂ) ^ z) ((pnorm v : ℂ) ^ (-z) * α v ·) :=
  h.satake_mul ⟨⟨fun a => (inorm a : ℂ) ^ z, by simp⟩, fun a b => by simp [Complex.mul_cpow_ofReal_nonneg (inorm_pos a).le (inorm_pos b).le]⟩ k (fun ϖ u => by
    show (inorm _ : ℂ) ^ z = _
    rw [inorm_atFin, norm_eq_zpow u, zpow_neg_one, Complex.ofReal_inv, Complex.inv_cpow_ofReal_nonneg (by positivity), Complex.cpow_neg]; rfl) x g

theorem euler_direct (big : far < s.re) (x) (b : IsBruhat Φ) (u : IsUsual f Φ) :
    ∫ g in core f, term Φ (fun g => φ (x * g)) s g = product f.S α s * ∫ g, term Φ (fun g => φ (x * g)) s g := by
  have l := of_far big
  refine reduces (Ψ := (Φ ·)) (w := fun g => φ (x * g) * (size g : ℂ) ^ (s + m / 2)) (P := fun v => ∏ i, (1 - (√(pnorm v : ℝ) : ℝ) ^ m * (_ * α v i)))
    ?_ (fun y => ((h.direct b x).comp (continuous_mul_const y)).integrable_mul l y) fun v k => ⟨_, _, inverts _, h.satake_size _ v k x, by convert! u.mul_gl (h := k)⟩
  exact (hasProd_product (h.norm · · · |>.2.1) big).2

theorem euler_dual (big : far < s.re) (x) (b : IsBruhat Φ) (u : IsUsual f (transform Φ)) :
    ∫ g in core f, term (transform Φ) (fun g => φ (x * g⁻¹)) s g = product f.S α⁻¹ s * ∫ g, term (transform Φ) (fun g => φ (x * g⁻¹)) s g := by
  have l := of_far big
  have e (g : AlgebraAdelesˣ) (z : ℂ) : (size g⁻¹ : ℂ) ^ z = (size g : ℂ) ^ (-z) := by
    rw [map_inv, Complex.ofReal_inv, Complex.inv_cpow_ofReal_nonneg (size_pos g).le, Complex.cpow_neg]
  rw [← integral_inv_eq_self _ (volume : Measure AlgebraAdelesˣ), ← (Measure.measurePreserving_inv (volume : Measure AlgebraAdelesˣ)).setIntegral_preimage_emb measurableEmbedding_inv _ (core f : Set AlgebraAdelesˣ), Set.inv_preimage, inv_coe_set]
  simp only [term, inv_inv, e]
  refine reduces (Ψ := fun g => transform Φ g⁻¹.1) (w := fun g => φ (x * g) * (size g : ℂ) ^ (-(s + m / 2))) ?_ (fun y => ?_)
    fun v k => ⟨_, _, inverts_inv fun i => ?_, h.satake_size _ v k x, fun g a e => ?_⟩
  · simpa only [mul_inv, ← Complex.cpow_neg, neg_neg, Pi.inv_apply] using! (hasProd_product (α := α⁻¹) (fun v k i => by simpa using (h.norm v k i).2.2) big).2
  · refine (((h.dual b x).comp (continuous_const_mul y⁻¹)).integrable_mul l y⁻¹).comp_inv.congr (.of_forall fun g => ?_)
    simp only [← e, mul_inv_rev, inv_inv]; rw [map_mul size, map_mul size, mul_comm (size g⁻¹)]
  · exact mul_ne_zero (Complex.cpow_ne_zero_iff.2 (.inl (mod_cast (one_lt_pnorm v).ne_bot))) (norm_ne_zero_iff.1 (h.norm v k i).1)
  · rw [← (commute_gl _ (congrArg Units.val e) a).eq, mul_inv_rev, ← map_inv]
    convert! u.mul_gl g⁻¹ a⁻¹ (by rw [map_inv, e, inv_one])

end IsEigen
end SteinbergForms.Actual.Sign
