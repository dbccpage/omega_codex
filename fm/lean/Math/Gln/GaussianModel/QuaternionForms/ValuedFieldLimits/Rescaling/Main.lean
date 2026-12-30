import Gln.GaussianModel.QuaternionForms.ValuedFieldLimits.Rescaling.Defs
import Gln.GaussianModel.QuaternionForms.ValuedFieldLimits.Ultraproduct.Main

noncomputable section
namespace QuaternionForms
open GaussianFoundations.Laurent Set Function Filter Topology
open scoped ENNReal

variable {E F K : Type} [VField E] [VField F] [VField K] {c d s s' : ℝ} {φ : E →ₒ F} {ψ : F →ₒ K} {a : E} {α : Type*} {l : Filter α}

namespace Limit

theorem mul_le_iff (p : 0 < c) {x y : EReal} : c * x ≤ c * y ↔ x ≤ y := by
  induction x <;> induction y <;> simp [EReal.coe_mul_bot_of_pos p, EReal.coe_mul_top_of_pos p, ← EReal.coe_mul, p]

theorem mul_lt_iff (p : 0 < c) {x y : EReal} : c * x < c * y ↔ x < y := lt_iff_lt_of_le_iff_le (mul_le_iff p)
theorem le_mul_iff (p : 0 < c) {x : EReal} : s ≤ c * x ↔ (s / c : ℝ) ≤ x := by rw [← mul_le_iff p (y := x), ← EReal.coe_mul, mul_div_cancel₀ _ p.ne']
theorem lt_mul_iff (p : 0 < c) {x : EReal} : s < c * x ↔ (s / c : ℝ) < x := by rw [← mul_lt_iff p (y := x), ← EReal.coe_mul, mul_div_cancel₀ _ p.ne']
theorem nonneg_mul_iff (p : 0 < c) {x : EReal} : 0 ≤ c * x ↔ 0 ≤ x := by simpa using mul_le_iff p (x := 0)

theorem isValuation_mul (p : 0 < c) : IsValuation fun a : E => c * v a where
  zero := by simp [EReal.coe_mul_top_of_pos p]
  const m n := by simp [v_const m n]
  add a b := by simpa only [min_le_iff, mul_le_iff p] using VField.isValuation.add a b
  mul a b := by rw [← EReal.left_distrib_of_nonneg_of_ne_top (mod_cast p.le) (by simp), mul_le_iff p]; exact v_add_v_le a b
  dense := VField.isValuation.dense.mono fun _ h => bot_lt_of_lt ((mul_lt_iff p).2 h)
  split a s := by simpa only [nonneg_mul_iff p, le_mul_iff p, lt_mul_iff p, neg_div] using VField.isValuation.split a (s / c)
  small {ε} q := by simpa only [← EReal.coe_zero, lt_mul_iff p, neg_div, zero_div] using VField.isValuation.small (E := E) (div_pos q p)

open MeasureTheory in
theorem lintegral_div (p : 0 < c) (f : ℝ → ℝ≥0∞) (S : Set ℝ) : ∫⁻ s in S, f (s / c) = .ofReal c * ∫⁻ s in (c * ·) ⁻¹' S, f s := by
  conv_lhs => rw [← Real.smul_map_volume_mul_left p.ne']
  have e := measurableEmbedding_mulLeft₀ p.ne'
  simp [e.restrict_map, e.lintegral_map, abs_of_pos p, p.ne']

end Limit

theorem ValuedFieldHom.scales (φ : E →ᵥ F) : Scales 1 φ.toOpHom := ⟨one_pos, by simp⟩

namespace Scales

theorem of_le_iff (p : 0 < c) (h : ∀ (a : E) (s : ℝ), (c * s : ℝ) ≤ v (φ a) ↔ s ≤ v a) : Scales c φ := by
  have k a (s : ℝ) : s ≤ v (φ a) ↔ s ≤ c * v a := by rw [Limit.le_mul_iff p, ← h, mul_div_cancel₀ _ p.ne']
  exact ⟨p, fun a => (Limit.ereal_le fun s => (k a s).1).antisymm (Limit.ereal_le fun s => (k a s).2)⟩

theorem of_rks (p : 0 < c) (h : ∀ (a : E) (s : ℝ), rks (c * s) (φ a) = rks s a) : Scales c φ := of_le_iff p fun a s => by
  rw [le_v_iff_rks, le_v_iff_rks, (mul_left_surjective₀ p.ne').forall]; simp [h, p]

protected theorem id : Scales 1 (OpHom.id E) := (ValuedFieldHom.id E).scales

protected theorem comp (k : Scales d ψ) (h : Scales c φ) : Scales (d * c) (ψ.comp φ) :=
  ⟨mul_pos k.pos h.pos, by simp [k.v_map, h.v_map, mul_assoc]⟩

theorem of_comp (k : Scales d ψ) (h : Scales c (ψ.comp φ)) : Scales (c / d) φ := ⟨div_pos h.pos k.pos, fun a => by
  rw [div_eq_inv_mul, EReal.coe_mul, mul_assoc, ← h.v_map, OpHom.comp_apply, k.v_map, ← mul_assoc, ← EReal.coe_mul, inv_mul_cancel₀ k.pos.ne']; simp⟩

protected theorem unique (h : Scales c φ) (k : Scales d φ) : c = d := by
  obtain ⟨a, w⟩ := exists_within E one_lt_two
  have e := (h.v_map a).symm.trans (k.v_map a)
  have p := w.le
  lift v a to ℝ using ⟨(w.v_le.trans_lt (EReal.coe_lt_top _)).ne, ((EReal.bot_lt_coe _).trans_le p).ne'⟩ with r
  exact mul_right_cancel₀ (one_pos.trans_le (EReal.coe_le_coe_iff.1 p)).ne' (mod_cast e)

theorem le_v_iff (h : Scales c φ) : s ≤ v (φ a) ↔ (s / c : ℝ) ≤ v a := by rw [h.v_map, Limit.le_mul_iff h.pos]
theorem lt_v_iff (h : Scales c φ) : s < v (φ a) ↔ (s / c : ℝ) < v a := by rw [h.v_map, Limit.lt_mul_iff h.pos]
theorem v_nonneg_iff (h : Scales c φ) : 0 ≤ v (φ a) ↔ 0 ≤ v a := by rw [h.v_map, Limit.nonneg_mul_iff h.pos]

theorem rks_map (h : Scales c φ) (s : ℝ) (a : E) : rks s (φ a) = rks (s / c) a := by
  refine le_antisymm (le_of_forall_gt fun r p => ?_) ?_
  · obtain ⟨b, l, p⟩ := exists_of_rks_lt p
    exact (rks_le (h.lt_v_iff.2 l) _).trans_lt (by rwa [← map_sub, φ.rank_map])
  · obtain ⟨b, k⟩ := exists_splits (s / c) a
    have := rks_mul_le_of_right (h.le_v_iff.2 (neg_div c s ▸ k.inv)) 0 (φ a)
    rwa [← map_mul, rks_idem (by rw [← map_mul, k.idem_left]) le_rfl, φ.rank_map, k.rank_left, zero_sub, neg_neg] at this

theorem lenTo_map (h : Scales c φ) (s : ℝ) (a : E) : lenTo s (φ a) = c * lenTo (s / c) a := by
  obtain p | p := le_total s 0
  · simp [lenTo_of_nonpos p, lenTo_of_nonpos (div_nonpos_of_nonpos_of_nonneg p h.pos.le)]
  simp only [lenTo, h.rks_map, ← intervalIntegral.integral_of_le p, ← intervalIntegral.integral_of_le (div_nonneg p h.pos.le)]
  simpa using intervalIntegral.integral_comp_div (a := 0) (b := s) (1 - rks · a) h.pos.ne'

theorem len_map (h : Scales c φ) (a : E) : len (φ a) = .ofReal c * len a := by
  simpa [len, h.rks_map, h.pos] using Limit.lintegral_div h.pos (fun s => .ofReal (1 - rks s a)) (Ioi 0)

theorem poleAt_map (h : Scales c φ) (s : ℝ) (a : E) : poleAt s (φ a) = .ofReal c * poleAt (s / c) a := by
  simpa [poleAt, h.rks_map, h.pos] using Limit.lintegral_div h.pos (fun s => .ofReal (rks s a)) (Iio s)

theorem pole_map (h : Scales c φ) (a : E) : pole (φ a) = .ofReal c * pole a := by simp [pole_eq_poleAt, h.poleAt_map]
theorem mean_map (h : Scales c φ) (a : E) : mean (φ a) = c * mean a := by simp [mean, h.len_map, h.pole_map, h.pos.le, mul_sub]
theorem within_iff (h : Scales c φ) : Within s s' (φ a) ↔ Within (s / c) (s' / c) a := by simp only [within_iff_rks, h.le_v_iff, h.rks_map]
theorem within (h : Scales c φ) (k : Within s s' a) : Within (c * s) (c * s') (φ a) := by simpa [h.within_iff, h.pos.ne']

theorem tendstoM_iff (h : Scales c φ) {f : α → E} : TendstoM (fun i => φ (f i)) l (φ a) ↔ TendstoM f l a := by
  rw [TendstoM, (mul_left_surjective₀ h.pos.ne').forall]; simp [TendstoM, ← map_sub, h.rks_map, h.pos.ne']

def toVHom (h : Scales 1 φ) : E →ᵥ F := ⟨φ, by simpa using h.v_map⟩
@[simp] theorem coe_toVHom (h : Scales 1 φ) : ⇑h.toVHom = φ := rfl

def int (h : Scales c φ) : 𝒪 E →ᵣ 𝒪 F := ⟨⟨⟨⟨fun a => .mk (φ a) (h.v_nonneg_iff.2 a.v_nonneg),
  𝒪.ext (map_one φ)⟩, fun _ _ => 𝒪.ext (map_mul φ _ _)⟩, 𝒪.ext (map_zero φ), fun _ _ => 𝒪.ext (map_add φ _ _)⟩, fun _ _ => 𝒪.ext (map_smul φ _ _)⟩

@[simp] theorem coe_int (h : Scales c φ) (a : 𝒪 E) : (h.int a : F) = φ a := rfl

@[simp] theorem depth_int (h : Scales c φ) : h.int.depth = .ofReal c := by
  simp only [NHom.depth, coe_int, h.len_map]
  obtain ⟨a, w, e⟩ := exists_within_mean E one_pos one_lt_two
  have l : len a = 1 := (ENNReal.toReal_eq_one_iff _).1 ((mean_eq_len w.le).symm.trans e)
  exact le_antisymm (iSup₂_le fun _ => mul_le_of_le_one_right') (le_iSup₂_of_le (.mk a w.le) l.le (le_mul_of_one_le_right' l.ge))

end Scales

def Rescale (E : Type) [VField E] (_ : ℝ) : Type := E

namespace Rescale

instance field : VField (Rescale E c) where
  toCField := inferInstanceAs (CField E)
  v a := (if 0 < c then c else 1 : ℝ) * v (E := E) a
  isValuation := Limit.isValuation_mul (E := E) (by grind)

variable (c) in
def of : E →ₒ Rescale E c := OpHom.id E

def out : Rescale E c →ₒ E := OpHom.id E

@[simp] theorem out_of (a : E) : out (of c a) = a := rfl
@[simp] theorem of_out (a : Rescale E c) : of c (out a) = a := rfl
theorem surjective_of : Surjective (of c : E → Rescale E c) := fun a => ⟨out a, rfl⟩
@[simp] theorem of_mem_consts : of c a ∈ consts (Rescale E c) ↔ a ∈ consts E := .rfl
@[simp] theorem out_mem_consts {a : Rescale E c} : out a ∈ consts E ↔ a ∈ consts (Rescale E c) := .rfl

variable (E) in
theorem scales (p : 0 < c) : Scales c (of c : E →ₒ Rescale E c) := ⟨p, fun a => congrArg (fun r : ℝ => r * v a) (ite_eq_left p)⟩

variable (E) in
theorem scales_out (p : 0 < c) : Scales c⁻¹ (out : Rescale E c →ₒ E) := ⟨inv_pos.2 p, surjective_of.forall.2 fun a => by
  rw [(scales E p).v_map, ← mul_assoc, ← EReal.coe_mul, inv_mul_cancel₀ p.ne']; simp⟩

variable (E c) in
theorem scales_ite : Scales (if 0 < c then c else 1) (of c : E →ₒ Rescale E c) := ⟨by grind, fun _ => rfl⟩

@[simp] theorem v_of_nonneg : 0 ≤ v (of c a) ↔ 0 ≤ v a := (scales_ite E c).v_nonneg_iff
@[simp] theorem v_out_nonneg {a : Rescale E c} : 0 ≤ v (out a) ↔ 0 ≤ v a := (v_of_nonneg (c := c)).symm

instance complete [VComplete E] : VComplete (Rescale E c) := ⟨fun a h =>
  let ⟨b, t⟩ := VComplete.out (fun n => out (a n)) ((scales_ite E c).tendstoM_iff.1 h); ⟨of c b, (scales_ite E c).tendstoM_iff.2 t⟩⟩

instance hasPure [HasPure E] : HasPure (Rescale E c) := ⟨fun _ =>
  surjective_of.exists.2 (by simpa only [(scales_ite E c).within_iff] using HasPure.out _)⟩

variable (E c) in
def int : 𝒪 E →ᵣ 𝒪 (Rescale E c) := ⟨⟨⟨⟨fun a => .mk (of c a) (by simp), rfl⟩, fun _ _ => rfl⟩, rfl, fun _ _ => rfl⟩, fun _ _ => rfl⟩

variable (E c) in
def intOut : 𝒪 (Rescale E c) →ᵣ 𝒪 E :=
  ⟨⟨⟨⟨fun a => .mk (out (a : Rescale E c)) (by simp), rfl⟩, fun _ _ => rfl⟩, rfl, fun _ _ => rfl⟩, fun _ _ => rfl⟩

@[simp] theorem coe_int (a : 𝒪 E) : (int E c a : Rescale E c) = of c (a : E) := rfl
@[simp] theorem coe_intOut (a : 𝒪 (Rescale E c)) : (intOut E c a : E) = out (a : Rescale E c) := rfl
@[simp] theorem intOut_int (a : 𝒪 E) : intOut E c (int E c a) = a := rfl
@[simp] theorem int_intOut (a : 𝒪 (Rescale E c)) : int E c (intOut E c a) = a := rfl

variable (c) in
def map (φ : E →ᵥ F) : Rescale E c →ᵥ Rescale F c := ⟨(of c).comp (φ.toOpHom.comp out),
  fun a => congrArg ((if 0 < c then c else 1 : ℝ) * · : EReal → EReal) (φ.v_map (out a))⟩

@[simp] theorem map_of (φ : E →ᵥ F) (a : E) : map c φ (of c a) = of c (φ a) := rfl

end Rescale

attribute [irreducible] Rescale

def Scales.fromRescale (h : Scales c φ) : Rescale E c →ᵥ F := ⟨φ.comp Rescale.out,
  by simpa [h.pos.ne'] using (h.comp (Rescale.scales_out E h.pos)).v_map⟩

def Scales.toRescale (h : Scales c φ) : E →ᵥ Rescale F c⁻¹ := ⟨(Rescale.of c⁻¹).comp φ,
  by simpa [h.pos.ne'] using ((Rescale.scales F (inv_pos.2 h.pos)).comp h).v_map⟩

@[simp] theorem Scales.fromRescale_of (h : Scales c φ) (a : E) : h.fromRescale (Rescale.of c a) = φ a := congrArg φ (Rescale.out_of a)
@[simp] theorem Scales.toRescale_apply (h : Scales c φ) (a : E) : h.toRescale a = Rescale.of c⁻¹ (φ a) := rfl

variable {ι : Type} {U : Ultrafilter ι} {A B : ι → Type} [∀ i, VField (A i)] [∀ i, VField (B i)]

theorem Scales.tight_iff {m : Filter ι} {φ : ∀ i, A i →ₒ B i} (h : ∀ i, Scales c (φ i)) {a : ∀ i, A i} :
    Tight m (fun i => φ i (a i)) ↔ Tight m a := by
  obtain _ | ⟨⟨j⟩⟩ := isEmpty_or_nonempty ι
  · simp [Subsingleton.elim a fun _ => 0]
  refine ⟨fun t => ⟨Family.lies_of t.lies fun _ i => (φ i).smul_eq_iff.1, fun ε p => ?_⟩,
    fun t => ⟨Family.lies_of t.lies fun _ i => (φ i).smul_eq_iff.2, fun ε p => ?_⟩⟩ <;> obtain ⟨s, e⟩ := t.small ε p
  · exact ⟨s / c, by simpa only [(h _).rks_map] using e⟩
  · exact ⟨c * s, by simpa [(h _).rks_map, (h j).pos.ne']⟩

theorem Tight.scales {m : Filter ι} {a : ∀ i, A i} (t : Tight m a) {φ : ∀ i, A i →ₒ B i} {k : ι → ℝ} (h : ∀ i, Scales (k i) (φ i))
    (b : ∀ᶠ i in m, k i ≤ c) : Tight m fun i => φ i (a i) := by
  refine ⟨Family.lies_of t.lies fun _ i => (φ i).smul_eq_iff.2, fun ε p => ?_⟩
  obtain ⟨s, e⟩ := t.small ε p
  refine ⟨min s 0 * c, (e.and b).mono fun i e => ?_⟩
  rw [(h i).rks_map]
  exact (rks_mono _ ((div_le_iff₀ (h i).pos).2 (by nlinarith [min_le_left s 0, min_le_right s 0, (h i).pos]))).trans_lt e.1

theorem Lim.exists_scales (Λ : Lim U A F) {φ : ∀ i, E →ₒ A i} {k : ι → ℝ} (h : ∀ i, Scales (k i) (φ i)) (t : Tendsto k U (𝓝 c)) (p : 0 < c) :
    ∃ ψ : E →ₒ F, Scales c ψ ∧ ∀ a, Tight U (φ · a) ∧ ψ a = Λ (φ · a) := by
  have u a : Tight U (φ · a) := (Tight.const a).scales h (t.eventually_le_const (lt_add_one c))
  refine ⟨(Λ.tightHom (fun i => (φ i).toNHom) u).toOpHom, .of_rks p fun a s => ?_, fun a => ⟨u a, rfl⟩⟩
  refine ((Λ.lawTo (u a)).rks_eq (y := Rescale.of c a) ⟨fun {s r} => ?_, fun {s s' r} l => ?_⟩ _).trans ?_ <;>
    simp only [(Rescale.scales E p).rks_map, (h _).rks_map, mul_div_cancel_left₀ _ p.ne'] <;> intro e
  · obtain ⟨s', l, e⟩ := Limit.exists_gt_rks_lt e
    exact ((tendsto_const_nhds.div t p.ne').eventually_le_const l).mono fun i l => (rks_mono _ l).trans_lt e
  · exact ((tendsto_const_nhds.div t p.ne').eventually_const_le (div_lt_div_of_pos_right l p)).mono fun i l => e.trans_le (rks_mono _ l)

theorem Ultra.exists_scales [GaussianFoundations.Unbounded (U : Filter ι)] {φ : ∀ i, A i →ₒ B i} (h : ∀ i, Scales c (φ i)) :
    ∃ ψ : Ultra U A →ₒ Ultra U B, Scales c ψ ∧ ∀ a, ψ (ulim U a) = ulim U fun i => φ i (a i) := by
  obtain ⟨j⟩ := nonempty_of_neBot U.1
  have p := (h j).pos
  have e := (Rescale.scales (Ultra U B) (inv_pos.2 p)).rks_map
  have t {a} := Scales.tight_iff (m := U.1) (a := a) h
  let Λ : Lim U A (Rescale (Ultra U B) c⁻¹) := ⟨fun a => Rescale.of c⁻¹ (ulim U fun i => φ i (a i)), by simp,
    fun k l => by simp [Lim.map_add, t, k, l], fun k l => by simp [Lim.map_mul, t, k, l], by simp,
    fun {a} k => have law := (ulim U).lawTo (t.2 k)
      ⟨fun l => by simpa [(h _).rks_map, p.ne'] using law.lt ((e ..).symm.trans_lt l),
        fun o l => by simpa [(h _).rks_map, p.ne'] using law.gt (div_lt_div_of_pos_right o (inv_pos.2 p)) (l.trans_eq (e ..))⟩,
    fun n => by simp [Lim.junk _ (mt t.1 n)]⟩
  exact ⟨Rescale.out.comp Λ.lift.toOpHom, by simpa using (Rescale.scales_out _ (inv_pos.2 p)).comp Λ.lift.scales, by simp [Λ]⟩

end QuaternionForms
