import Gln.GaussianModel.QuaternionForms.ValuedField.ConvergenceInMeasure.Main
import Gln.GaussianModel.QuaternionForms.ValuedField.Depth.Ratio

noncomputable section
namespace QuaternionForms
open GaussianFoundations.Laurent Set Function Filter Topology
open scoped ENNReal

variable {E E' E'' K : Type} [VField E] [VField E'] [VField E''] [OpField K] {s s' t : ℝ}

open Valued.Depth

theorem lipschitz_red : LipschitzWith 1 (red : 𝒪 E → Res E) := .mk_one fun a b => by
  rw [dist_eq_norm, ← map_sub, rank_red, 𝒪.dist_eq]
  simpa using rks_le_distInMeasureFromZero 0 ((a : E) - b)

@[fun_prop] theorem continuous_red : Continuous (red : 𝒪 E → Res E) := lipschitz_red.continuous

namespace Valued.Depth

theorem fraction_left (a : E) : ∃ d b : 𝒪 E, IsUnit (d : E) ∧ d * a = b :=
  let ⟨d, u, p, q, _⟩ := exists_fraction_left a; ⟨.mk d p, .mk _ q, u, rfl⟩

theorem fraction_right (a : E) : ∃ d b : 𝒪 E, IsUnit (d : E) ∧ a * d = b :=
  let ⟨d, u, p, q, _⟩ := exists_fraction_right a; ⟨.mk d p, .mk _ q, u, rfl⟩

theorem exists_extension (x : 𝒪 E →ᵣ K) (h : ∀ a : 𝒪 E, IsUnit (a : E) → IsUnit (x a)) : ∃ φ : E →ᵣ K, ∀ a : 𝒪 E, φ a = x a := by
  have (a : E) : ∃ y : K, ∀ c d b : 𝒪 E, c * a * d = b → x c * y * x d = x b := by
    obtain ⟨q, p, u, e⟩ := fraction_right a
    refine ⟨x p * Ring.inverse (x q), fun c d b k => ?_⟩
    obtain ⟨m, n, w, f⟩ := fraction_left (c * a)
    have i : m * c * p = n * q := by ext; simp [← e, ← f, mul_assoc]
    have j : n * d = m * b := by ext; simp [← k, ← f, mul_assoc]
    refine (h m w).mul_left_cancel ?_
    simp only [← mul_assoc, ← map_mul]
    rw [i, ← j, map_mul, map_mul, Ring.mul_inverse_cancel_right _ _ (h q u)]
  choose φ k using this
  have left {a : E} {c b : 𝒪 E} (e : c * a = b) : x c * φ a = x b := by simpa using k a c 1 b (by simpa)
  have right {a : E} {d b : 𝒪 E} (e : a * d = b) : φ a * x d = x b := by simpa using k a 1 d b (by simpa)
  have int (a : 𝒪 E) : φ a = x a := by simpa using left (c := 1) (one_mul (a : E))
  have both (a b : E) : φ (a * b) = φ a * φ b ∧ φ (a + b) = φ a + φ b := by
    obtain ⟨c, p, u, e⟩ := fraction_left a
    obtain ⟨d, q, w, f⟩ := fraction_right b
    constructor <;> refine (h c u).mul_left_cancel ((h d w).mul_right_cancel ?_)
    · simp [k (a * b) c d (p * q) (by simp [← e, ← f, mul_assoc]), ← left e, ← right f, ← mul_assoc]
    · rw [k (a + b) c d (p * d + c * q) (by simp [← e, ← f, mul_add, add_mul, mul_assoc])]
      simp [← left e, ← right f, mul_add, add_mul, mul_assoc]
  refine ⟨⟨.mk' ⟨⟨φ, by simpa using int 1⟩, fun a b => (both a b).1⟩ fun a b => (both a b).2, fun g a => ?_⟩, int⟩
  obtain ⟨c, p, u, e⟩ := fraction_left a
  refine (h (g • c) (u.map (MulSemiringAction.toRingHom 𝔖 E g))).mul_left_cancel ((left (a := g • a) (b := g • p) (by simp [← e])).trans ?_)
  change _ = _ * g • φ a
  simp [← left e]

theorem v_eq_of_rks {a : E} {b : E'} (p : 0 < t) (h : ∀ s, rks s b = rks (s / t) a) : v b = t * v a := by
  have k (s : ℝ) : (s : EReal) ≤ t * v a ↔ (s / t : ℝ) ≤ v a := by rw [EReal.coe_div, EReal.div_le_iff_le_mul (mod_cast p) (by simp)]
  have m (s : ℝ) : s ≤ v b ↔ (s : EReal) ≤ t * v a := by
    simp only [k, le_v_iff_rks, h]
    exact (Equiv.divRight₀ t p.ne').forall_congr (by simp [div_lt_div_iff_of_pos_right p])
  exact le_antisymm (EReal.ge_of_forall_gt_iff_ge.1 fun s l => (m s).1 l.le) (EReal.ge_of_forall_gt_iff_ge.1 fun s l => (m s).2 l.le)

theorem rks_of_le_v (φ : E →ₒ E') (p : 0 < t) (h : ∀ (s : ℝ) a, s ≤ v a → (t * s : ℝ) ≤ v (φ a)) (s : ℝ) (a : E) : rks (t * s) (φ a) = rks s a := by
  obtain ⟨b, k⟩ := exists_splits s a
  have z (c : E) : rks (t * s) (φ c) ≤ rks s c := le_rks_of_gt fun r l => by
    obtain ⟨d, m, -, e⟩ := exists_le_v_rank r c
    rw [← e, ← φ.rank_map, map_sub]
    exact rks_le (lt_of_lt_of_le (EReal.coe_lt_coe (by gcongr)) (h r d m)) _
  have m : Splits (t * s) (φ a) (φ b) := ⟨by simpa using congrArg φ k.quasi, by simpa using h 0 _ k.left, by simpa using h 0 _ k.right,
    by simpa using h _ _ k.inv, by simpa using h _ _ k.rest, by simpa using ((z _).trans k.null.le).antisymm (rks_nonneg ..)⟩
  rw [← m.rank, ← k.rank, φ.rank_map]

theorem lenTo_of_rks {a : E} (p : 0 ≤ s) (h : ∀ r, 0 ≤ r → rks r a = t) : lenTo s a = s * (1 - t) := by
  rw [lenTo, MeasureTheory.setIntegral_congr_fun measurableSet_Ioc fun r m => by rw [h r m.1.le]]
  simp [p]

theorem depth_eq (x : 𝒪 E →ᵣ 𝒪 E') {T : ℝ≥0∞} (h : ∀ a : 𝒪 E, IsUnit (a : E) → rks 0 (a : E) = 0 → len (x a : E') = T * len (a : E)) : x.depth = T := by
  obtain ⟨a, e, u, z⟩ := exists_len_one E
  simpa [(ratio x).len_eq (.inr u), e] using h a u z

end Valued.Depth

namespace NHom
variable (x : 𝒪 E →ᵣ 𝒪 E') {a : 𝒪 E}

theorem rks_depth (h : x.depth = .ofReal t) (p : 0 < t) (s : ℝ) (a : 𝒪 E) : rks s (x a : E') = rks (s / t) (a : E) := (h ▸ ratio x).rks_eq p s a

theorem rks_depth_top (h : x.depth = ∞) (p : 0 ≤ s) (a : 𝒪 E) : rks s (x a : E') = rks 0 (a : E) := (h ▸ ratio x).rks_top p a
theorem rks_depth_zero (h : x.depth = 0) (p : 0 ≤ s) (a : 𝒪 E) : rks s (x a : E') = ‖(a : E)‖ := (h ▸ ratio x).rks_zero p a

theorem len_depth (h : x.depth ≠ 0 ∨ IsUnit (a : E)) : len (x a : E') = x.depth * len (a : E) := (ratio x).len_eq h

theorem lenTo_depth (h : x.depth = .ofReal t) (p : 0 < t) (s : ℝ) (a : 𝒪 E) : lenTo s (x a : E') = t * lenTo (s / t) (a : E) :=
  (h ▸ ratio x).lenTo_eq p s a

theorem lenTo_depth_top (h : x.depth = ∞) (p : 0 ≤ s) (a : 𝒪 E) : lenTo s (x a : E') = s * (1 - rks 0 (a : E)) :=
  lenTo_of_rks p fun _ q => x.rks_depth_top h q a

theorem lenTo_depth_zero (h : x.depth = 0) (p : 0 ≤ s) (a : 𝒪 E) : lenTo s (x a : E') = s * (1 - ‖(a : E)‖) :=
  lenTo_of_rks p fun _ q => x.rks_depth_zero h q a

theorem v_depth (h : x.depth = .ofReal t) (p : 0 < t) (a : 𝒪 E) : v (x a : E') = t * v (a : E) := v_eq_of_rks p fun s => x.rks_depth h p s a

theorem le_v_depth (h : .ofReal t ≤ x.depth) (p : 0 ≤ t) (k : s ≤ v (a : E)) : (t * s : ℝ) ≤ v (x a : E') := by
  refine le_v_iff_rks.2 fun u l => ?_
  rcases lt_or_ge u 0 with q | q
  · exact rks_eq_zero_of_le (r := 0) (by simp) q
  obtain ⟨r, m, l⟩ := (((continuous_const_mul t).tendsto s).eventually_const_lt l).exists_lt
  refine le_antisymm (((ratio x).rks_le ?_ a).trans (rks_eq_zero_of_le k m).le) (rks_nonneg ..)
  grw [← h]
  rwa [← ENNReal.ofReal_mul p, ENNReal.ofReal_lt_ofReal_iff_of_nonneg q]

theorem within_depth (h : x.depth = .ofReal t) (p : 0 ≤ t) (w : Within s s' (a : E)) : Within (t * s) (t * s') (x a : E') := by
  refine within_iff_rks.2 ⟨x.le_v_depth h.ge p w.le, ?_⟩
  obtain rfl | p := p.eq_or_lt
  · rw [x.rks_depth_zero (by simpa using h) (by simp), isUnit_iff_rank.1 w.unit]
  · rw [x.rks_depth h p, w.rks_eq_one (by simp [p.ne'])]

theorem rank_depth (h : x.depth ≠ ∞) (a : 𝒪 E) : ‖(x a : E')‖ = ‖(a : E)‖ := by
  refine (x.rank_le a).antisymm ?_
  obtain e | e | ⟨t, p, e⟩ := three x.depth
  · exact x.rks_depth_zero e le_rfl a ▸ rks_le_rank ..
  · contradiction
  · exact le_of_tendsto' (tendsto_rks_atTop _) fun s => by simpa [x.rks_depth e p, p.ne'] using rks_le_rank (t * s) (x a : E')

theorem rks_zero_depth (h : x.depth ≠ 0) (a : 𝒪 E) : rks 0 (x a : E') = rks 0 (a : E) := by
  obtain e | ⟨t, p, e⟩ := (three x.depth).resolve_left h
  · exact x.rks_depth_top e le_rfl a
  · rw [x.rks_depth e p, zero_div]

theorem continuous_depth (h : x.depth ≠ 0) : Continuous x := by
  refine continuous_iff_continuousAt.2 fun a => 𝒪.tendsto_iff.2 fun s => ?_
  simp only [← 𝒪.coe_sub, ← map_sub]
  obtain e | ⟨t, p, e⟩ := (three x.depth).resolve_left h
  · exact squeeze_zero (by simp) (fun b => (ratio x).rks_le (by simp [e]) (b - a)) (Valued.Measure.tendstoM_coe a 1)
  · simpa only [x.rks_depth e p, 𝒪.coe_sub] using Valued.Measure.tendstoM_coe a _

theorem depth_eq_top_iff : x.depth = ∞ ↔ ∀ a : 𝒪 E, rks 0 (a : E) = 0 → x a = 0 := by
  refine ⟨fun h a z => 𝒪.ext (eq_zero_of_forall_le_v fun s => ?_), fun h => depth_eq x fun a _ z => ?_⟩
  · exact le_v_of_le (le_v_of_rks ((x.rks_depth_top h (abs_nonneg s) a).trans z)) (le_abs_self s)
  · rw [h a z, 𝒪.coe_zero, len_zero, ENNReal.top_mul (mt len_eq_zero_iff.1 (by simp [z]))]

theorem depth_ne_top_iff : x.depth ≠ ∞ ↔ Injective x := by
  rw [injective_iff_map_eq_zero]
  refine ⟨fun h a z => 𝒪.ext (by simpa [z] using (x.rank_depth h a).symm), fun i h => ?_⟩
  obtain ⟨a, -, u, z⟩ := exists_len_one E
  simp [i a (x.depth_eq_top_iff.1 h a z)] at u

theorem exists_opHom (h : x.depth ≠ ∞) : ∃ φ : E →ₒ E', (∀ a : 𝒪 E, φ a = x a) ∧ ∀ t, 0 < t → x.depth = .ofReal t →
    ∀ a, v (φ a) = t * v a ∧ ∀ s, rks s (φ a) = rks (s / t) a := by
  obtain ⟨φ, e⟩ := exists_extension ((𝒪.incl E').comp x) fun a => by simp [isUnit_iff_rank, x.rank_depth h]
  refine ⟨φ.toOpHom, e, fun t p d a => ?_⟩
  have k (s : ℝ) (a : E) (m : s ≤ v a) : (t * s : ℝ) ≤ v (φ a) := le_v_of_forall_lt fun r l => by
    obtain ⟨τ, w⟩ := exists_int E (abs_nonneg s) (lt_add_of_pos_right _ (div_pos (sub_pos.2 l) p))
    have i := le_v_mul w.le m
    lift τ * a to 𝒪 E using le_v_of_le (r := 0) i (by linarith [neg_abs_le s]) with b j
    have w' := x.within_depth d p.le w
    have f : φ a = Ring.inverse (x τ : E') * x b := (Ring.inverse_mul_cancel_left _ _ w'.unit).symm.trans (by congr 1; simpa [j, e τ] using e b)
    exact f ▸ le_v_mul_of_le w'.inv (x.le_v_depth (a := b) d.ge p.le i) (by field_simp; linarith)
  have r (s) : rks s (φ a) = rks (s / t) a := by simpa [mul_div_cancel₀ _ p.ne'] using rks_of_le_v φ.toOpHom p k (s / t) a
  exact ⟨v_eq_of_rks p r, r⟩

theorem exists_vHom (h : x.depth = 1) : ∃ φ : E →ᵥ E', φ.int = x :=
  let ⟨φ, e, k⟩ := x.exists_opHom (by simp [h])
  ⟨⟨φ, fun a => by simpa using (k 1 one_pos (by simpa) a).1⟩, ext fun a => 𝒪.ext (e a)⟩

@[simp] theorem depth_id : (NHom.id (𝒪 E)).depth = 1 := depth_eq _ (by simp)

theorem depth_comp (y : 𝒪 E' →ᵣ 𝒪 E'') (h : x.depth ≠ ∞ ∨ y.depth ≠ 0) : (y.comp x).depth = y.depth * x.depth := depth_eq _ fun a u _ => by
  rw [comp_apply, y.len_depth (h.symm.imp_right fun n => by rwa [isUnit_iff_rank, x.rank_depth n, ← isUnit_iff_rank]), x.len_depth (.inr u), mul_assoc]

theorem depth_comp_top (y : 𝒪 E' →ᵣ 𝒪 E'') (h : x.depth = ∞) : (y.comp x).depth = ∞ :=
  (depth_eq_top_iff _).2 fun a z => by simp [x.depth_eq_top_iff.1 h a z]

theorem pt_eq_iff_depth (y : 𝒪 E →ᵣ 𝒪 E'') : x.pt = y.pt ↔ x.depth = y.depth := by
  refine ⟨fun h => by simp only [depth, ← len_pt, h], fun h => ?_⟩
  ext s a
  simp only [lenTo_pt]
  rcases le_total s 0 with q | q
  · simp only [lenTo_of_nonpos q]
  obtain e | e | ⟨t, p, e⟩ := three y.depth
  · rw [x.lenTo_depth_zero (h.trans e) q, y.lenTo_depth_zero e q]
  · rw [x.lenTo_depth_top (h.trans e) q, y.lenTo_depth_top e q]
  · rw [x.lenTo_depth (h.trans e) p, y.lenTo_depth e p]

end NHom

@[simp] theorem ValuedFieldHom.depth_int (φ : E →ᵥ E') : φ.int.depth = 1 := depth_eq _ (by simp)

theorem 𝒪.opHom_ext {φ ψ : E →ₒ K} (h : ∀ a : 𝒪 E, φ a = ψ a) : φ = ψ := OpHom.ext fun a => by
  obtain ⟨d, b, u, e⟩ := fraction_left a
  exact (u.map ψ).mul_left_cancel (by simpa [← e, h d] using h b)

theorem ValuedFieldHom.int_injective : Injective (ValuedFieldHom.int : (E →ᵥ E') → 𝒪 E →ᵣ 𝒪 E') := fun φ ψ h =>
  ValuedFieldHom.ext (OpHom.ext_iff.1 (𝒪.opHom_ext (φ := φ.toOpHom) (ψ := ψ.toOpHom) fun a => congrArg 𝒪.val (DFunLike.congr_fun h a)))

end QuaternionForms
