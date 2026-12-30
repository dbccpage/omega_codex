import Gln.GaussianModel.SteinbergForms.Automorphic.StandardLFunction.Order
import Gln.GaussianModel.SteinbergForms.Automorphic.StandardLFunction.Continuation
import Gln.GaussianModel.SteinbergForms.Automorphic.StandardLFunction.UnitaryEulerProduct
import Gln.GaussianModel.SteinbergForms.Automorphic.StandardLFunction.Characters

noncomputable section
namespace SteinbergForms.Analysis.Standard
open NumberField GaussianFoundations.Ideles Filter Topology
open MeasureTheory hiding integral
open RamanujanBound.Statement (maximalCompact)
open GaussianFoundations.HeckeCharacters₂ (pull)
open SteinbergRankThree.Statement (charAt)
open scoped Classical

variable [Datum] {f : Frame} {α : Place F → Fin n → ℂ} {φ : AlgebraAdelesˣ → ℂ} {Φ : AlgebraAdeles → ℂ} {s : ℂ}

theorem reduces {Ψ w : AlgebraAdelesˣ → ℂ} {P : Place F → ℂ} {c} (p : HasProd (fun v : {v // v ∉ f.S} => P v) c) (i : ∀ y, Integrable fun g => Ψ g * w (g * y))
    (l : ∀ v h, ∃ S α, Inverts S α (P v) ∧ (∀ g, Satake (fun a => w (g * gl (f.ι v h) a)) α) ∧
      ∀ g a, glAt (f.ι v h) g = 1 → Ψ (g * gl (f.ι v h) a) = if a ∈ S then Ψ g else 0) :
    ∫ g in core f, Ψ g * w g = c * ∫ g, Ψ g * w g := by
  have : Countable (Place F) := Set.countable_univ_iff.1 <| (Set.countable_iUnion fun N : ℕ => (eventually_norm_nat F N.succ_ne_zero).countable).mono fun v _ =>
    Set.mem_iUnion.2 ⟨pnorm v - 1, fun h => by
      have := norm_nat_eq_one.1 h
      rw [Nat.succ_eq_add_one, Nat.sub_add_cancel (one_lt_pnorm v).le, Nat.coprime_self] at this; exact (one_lt_pnorm v).ne' this⟩
  let U (T : Finset {v // v ∉ f.S}) := {g : AlgebraAdelesˣ | ∀ v ∈ T, glAt (f.ι v v.2) g ∈ maximalCompact n v.1}
  have o (T) : MeasurableSet (U T) := by
    simp only [U, mem_compact, mem_whole, ← map_inv, Set.ofPred_forall, Set.ofPred_and]
    refine (isClosed_biInter fun v _ => .inter ?_ ?_).measurableSet <;>
      exact isClosed_iInter fun i => isClosed_iInter fun j => isClosed_le (((continuous_mat _).comp (by fun_prop)).matrix_elem i j).norm continuous_const
  have e (T) : ∫ g in U T, Ψ g * w g = (∏ v ∈ T, P v) * ∫ g, Ψ g * w g := by
    induction T using Finset.induction with
    | empty => simp [U]
    | insert v T ne ih =>
      obtain ⟨S, α, h, s, c⟩ := l v v.2
      rw [Finset.prod_insert ne, mul_assoc, ← ih]
      simp only [← integral_indicator (o _), Set.indicator_mul_left]
      refine .trans ?_ (h.integral (glAt_gl _) s (fun g a e => ?_) fun y => ((i y).indicator (o T)).congr (.of_forall fun _ => Set.indicator_mul_left ..))
      · simp only [Set.indicator_indicator, U, Finset.forall_mem_insert]; rfl
      · have : g * gl (f.ι v v.2) a ∈ U T ↔ g ∈ U T := forall₂_congr fun w t => by
          rw [map_mul, glAt_gl_ne _ _ (Subtype.coe_ne_coe.2 (ne_of_mem_of_not_mem t ne)), mul_one]
        by_cases k : g ∈ U T <;> simp [this, c g a e, k]
  have := tendsto_setIntegral_of_antitone o (fun _ _ l _ h v t => h v (Finset.mem_of_subset l t)) ⟨∅, (i 1).integrableOn⟩
  simp only [mul_one, e] at this
  rw [tendsto_nhds_unique (Tendsto.mul_const _ p) this]
  congr 2; ext g
  exact mem_core.trans ⟨fun h => Set.mem_iInter.2 fun _ v _ => h v v.2, fun a v h => Set.mem_iInter.1 a {⟨v, h⟩} ⟨v, h⟩ (by simp)⟩

structure IsUsual (f : Frame) (Φ : AlgebraAdeles → ℂ) : Prop where
  support {x} : Φ x ≠ 0 → x ∈ order f
  period {v h a} (x) : a ∈ whole n v → Φ (x + emb (f.ι v h) a) = Φ x

theorem IsUsual.mul_gl (u : IsUsual f Φ) {v h} (g a) (e : glAt (f.ι v h) g = 1) : Φ (g * gl (f.ι v h) a).1 = if a.1 ∈ whole n v then Φ g else 0 := by
  have e : mat (f.ι v h) g = 1 := congrArg Units.val e
  split_ifs with k
  · rw [Units.val_mul, Standard.mul_gl, e, one_mul, u.period _ (sub_mem k (one_mem _))]
  · exact not_not.1 fun z => k (by simpa [e] using mem_order.1 (u.support z) v h)

structure IsForm (f : Frame) (α : Place F → Fin n → ℂ) (φ : AlgebraAdelesˣ → ℂ) : Prop extends IsBounded φ where
  central (z) : ∃ c : Circle, ∀ g, φ (scalar z * g) = c * φ g
  satake (v h g) : Satake (fun a => φ (g * gl (f.ι v h) a)) (α v)
  norm : ∀ v ∉ f.S, ∀ i, ‖α v i‖ = 1

namespace IsForm
variable (h : IsForm f α φ)
include h

theorem satake_mul (χ : Idele F →* ℂ) {v : Place F} {z} (k) (e : ∀ ϖ : (v.adicCompletion F)ˣ, Valued.v ϖ.1 = WithZero.exp (-1 : ℤ) → χ (atFin v ϖ) = z) (x g) :
    Satake (fun a => φ (x * (g * gl (f.ι v k) a)) * χ (det (g * gl (f.ι v k) a))) (z * α v ·) := by
  convert (h.satake v k (x * g)).twist (χ.comp (atFin v)) e (χ (det g)) using 2
  rw [map_mul, map_mul, det_gl, mul_assoc x, mul_comm]; rfl

theorem twist {χ} (u : ∀ v ∉ f.S, charAt v χ ≠ 0) : IsForm f (fun v i => charAt v χ * α v i) fun g => φ g * pull χ (det g) where
  continuous := h.continuous.mul (continuous_subtype_val.comp ((pull χ).continuous.comp continuous_unitNrd))
  bounded := by simpa using h.bounded
  left δ g := by rw [h.left, map_mul, map_mul, det_rational, GaussianFoundations.HeckeCharacters₂.pull_diag, one_mul]
  central z := have ⟨c, e⟩ := h.central z; ⟨c * pull χ (det (scalar z)), fun g => by simp only [e, map_mul, Circle.coe_mul]; ring⟩
  satake v k g := by simpa only [one_mul] using! h.satake_mul (Circle.coeHom.comp (pull χ).toMonoidHom) k (charAt_spec (u v k)) 1 g
  norm v k i := by rw [norm_mul, norm_charAt (u v k), h.norm v k, one_mul]

theorem satake_size (z : ℂ) (v k x g) :
    Satake (fun a => φ (x * (g * gl (f.ι v k) a)) * (size (g * gl (f.ι v k) a) : ℂ) ^ z) ((pnorm v : ℂ) ^ (-z) * α v ·) :=
  h.satake_mul ⟨⟨fun a => (inorm a : ℂ) ^ z, by simp⟩, fun a b => by simp [Complex.mul_cpow_ofReal_nonneg (inorm_pos a).le (inorm_pos b).le]⟩ k (fun ϖ u => by
    show (inorm _ : ℂ) ^ z = _
    rw [inorm_atFin, norm_eq_zpow u, zpow_neg_one, Complex.ofReal_inv, Complex.inv_cpow_ofReal_nonneg (by positivity), Complex.cpow_neg]; rfl) x g

end IsForm

theorem hasProd_shift {S} (h : ∀ v ∉ S, ∀ i, ‖α v i‖ = 1) (l : n + 1 < s.re) :
    HasProd (fun v : {v // v ∉ S} => ∏ i, (1 - (√(pnorm v.1 : ℝ) : ℝ) ^ m * ((pnorm v.1 : ℂ) ^ (-(s + m / 2)) * α v i))) (euler S α s)⁻¹ := by
  have k (v : Place F) : (√(pnorm v : ℝ) : ℝ) ^ m * (pnorm v : ℂ) ^ (-(s + m / 2)) = (pnorm v : ℂ) ^ (-s) := by
    rw [Real.sqrt_eq_rpow, Complex.ofReal_cpow (by positivity), ← Complex.cpow_nat_mul, Complex.ofReal_natCast,
      ← Complex.cpow_add _ _ (mod_cast (one_lt_pnorm v).ne_bot)]
    congr 1; push_cast; ring
  refine (Tendsto.inv₀ (hasProd_euler h (l.trans_le' (by simp only [le_add_iff_nonneg_left, Nat.cast_nonneg]))) (Complex.exp_ne_zero _)).congr fun T => ?_
  simp only [← mul_assoc, k, Finset.prod_inv_distrib, inv_inv, mul_comm (α ..)]

theorem Converges.integrable_mul (c : Converges Φ φ) (l : n + 1 < s.re) (y) :
    Integrable fun g : AlgebraAdelesˣ => Φ g * (φ g * (size (g * y) : ℂ) ^ (s + m / 2)) :=
  ((c.integrable l).mul_const ((size y : ℂ) ^ (s + m / 2))).congr <| .of_forall fun g => by
    simp only [term, map_mul, Complex.ofReal_mul, Complex.mul_cpow_ofReal_nonneg (size_pos g).le (size_pos y).le, mul_assoc]

variable (h : IsForm f α φ) (l : n + 1 < s.re) (x : AlgebraAdelesˣ)
include h l

theorem IsForm.euler_direct (b : IsBruhat Φ) (u : IsUsual f Φ) :
    ∫ g, term Φ (fun g => φ (x * g)) s g = euler f.S α s * ∫ g in core f, term Φ (fun g => φ (x * g)) s g := by
  refine (inv_mul_eq_iff_eq_mul₀ (Complex.exp_ne_zero _)).1 (.symm ?_)
  refine reduces (Ψ := (Φ ·)) (w := fun g => φ (x * g) * (size g : ℂ) ^ (s + m / 2)) (P := fun v => ∏ i, (1 - (√(pnorm v : ℝ) : ℝ) ^ m * (_ * α v i)))
    ?_ (fun y => ((h.direct b x).comp (continuous_mul_const y)).integrable_mul l y) fun v k => ⟨_, _, inverts _, h.satake_size _ v k x, by convert! u.mul_gl (h := k)⟩
  exact hasProd_shift h.norm l

theorem IsForm.euler_dual (b : IsBruhat Φ) (u : IsUsual f (transform Φ)) :
    ∫ g, term (transform Φ) (fun g => φ (x * g⁻¹)) s g = euler f.S α⁻¹ s * ∫ g in core f, term (transform Φ) (fun g => φ (x * g⁻¹)) s g := by
  have e (g : AlgebraAdelesˣ) (z : ℂ) : (size g⁻¹ : ℂ) ^ z = (size g : ℂ) ^ (-z) := by
    rw [map_inv, Complex.ofReal_inv, Complex.inv_cpow_ofReal_nonneg (size_pos g).le, Complex.cpow_neg]
  rw [← integral_inv_eq_self, ← (Measure.measurePreserving_inv (volume : Measure AlgebraAdelesˣ)).setIntegral_preimage_emb measurableEmbedding_inv _ (core f : Set AlgebraAdelesˣ), Set.inv_preimage, inv_coe_set]
  simp only [term, inv_inv, e]
  refine (inv_mul_eq_iff_eq_mul₀ (Complex.exp_ne_zero _)).1 (.symm ?_)
  refine reduces (Ψ := fun g => transform Φ g⁻¹.1) (w := fun g => φ (x * g) * (size g : ℂ) ^ (-(s + m / 2))) ?_ (fun y => ?_)
    fun v k => ⟨_, _, inverts_inv fun i => ?_, h.satake_size _ v k x, fun g a e => ?_⟩
  · simpa only [mul_inv, ← Complex.cpow_neg, neg_neg, Pi.inv_apply] using! hasProd_shift (α := α⁻¹) (S := f.S) (by simpa using h.norm) l
  · refine (((h.dual b x).comp (continuous_const_mul y⁻¹)).integrable_mul l y⁻¹).comp_inv.congr (.of_forall fun g => ?_)
    simp only [← e, mul_inv_rev, inv_inv]; rw [map_mul size, map_mul size, mul_comm (size g⁻¹)]
  · exact mul_ne_zero (Complex.cpow_ne_zero_iff.2 (.inl (mod_cast (one_lt_pnorm v).ne_bot))) (norm_ne_zero_iff.1 (ne_zero_of_eq_one (h.norm v k i)))
  · rw [← (commute_gl _ (congrArg Units.val e) a).eq, mul_inv_rev, ← map_inv]
    convert! u.mul_gl g⁻¹ a⁻¹ (by rw [map_inv, e, inv_one])

end SteinbergForms.Analysis.Standard
