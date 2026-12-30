import Gln.GaussianModel.FormsAsCovers.MainTheorem.PiecesTheorem.AlgebraicClosure.OneLeg
import Gln.GaussianModel.SteinbergRankThree.ConstantExtension.Curve.Heights

noncomputable section

namespace FormsAsCovers.Summit.Closed

open GaussianFoundations GaussianFoundations.Galois Maass FormsAsCovers.Powers RankTwoForms.Slopes SteinbergRankThree.Constants Filter Topology
open GaussianFoundations.Integers (constants)
open Grand (Arith)
open Grand.Far (Const)

variable {L Ω Ω' : Lin} [World L] [Arith L] [Tensor Ω] [Complete Ω] [Tensor Ω'] [Complete Ω'] {ι : Type} [Finite ι] (F : CoverField L) [IsCover F]
  {u x η : ℝ}

abbrev ground := heightOn (coverSubfieldFamily F).field

def pads : Frames ((coverSubfieldFamily F).field ⊓ constants L) (coverSubfieldFamily F).field :=
  frames (ground F) fun p => (frequently_true_iff_neBot _).1 (((coverSubfieldFamily F).frequently p).mono fun _ _ => trivial)

variable (Ω) in
structure Curve where
  k : SubField Ω
  a : SitedFieldEmbedding F.lin Ω
  isLeg : IsLeg k a
  gen : k ⊔ a.range = ⊤

namespace Curve

variable {F} (C : Curve Ω F) {X : Ω.Sub ι}

theorem mem (X : Ω.Sub ι) : (C.k ⊔ C.a.range) X := C.gen.ge trivial

instance : Plenty C.k := ⟨C.isLeg.rich, fun X => C.isLeg.sup_range_le (C.mem X)⟩

def flow (t : ℝ) : SitedFieldEmbedding Ω Ω := (C.isLeg.flow t).after (.id Ω) fun _ _ => C.mem

theorem flow_const (t) (x : C.k X) : C.flow t X = X := C.isLeg.flow_const t x

@[simp] theorem flow_leg (t) (A : F.lin.Sub ι) : C.flow t (C.a A) = C.a (F.flow t A) := C.isLeg.flow_leg t A

def action : Action GaussianFoundations.Flow.line Ω where
  toFun z := C.flow (GaussianFoundations.Flow.line.pos z)
  one_apply X := by rw [GaussianFoundations.Flow.pos_one]; exact C.isLeg.flow_zero (C.mem X)
  mul_apply z z' X := by rw [GaussianFoundations.Flow.pos_mul, add_comm]; exact (C.isLeg.flow_flow _ _ (C.mem X)).symm
  continuous X := (C.isLeg.continuous_flow (C.mem X)).comp GaussianFoundations.Flow.line.continuous_pos

def emb : PartialFieldEmb F.field Ω := C.a.compPartialFieldEmb F.field.toLin

@[simp] theorem emb_incl (A : F.lin.Sub ι) : C.emb (F.incl A) = C.a A := congrArg (C.a ·) (F.field.toLin_incl A)

theorem emb_const {X : L.Sub ι} (n : constants L X) : C.k (C.emb X) := by
  obtain ⟨X, rfl⟩ := (constants L).exists_incl n
  rw [← F.incl_const, emb_incl]; exact C.isLeg.const X

def ext : RankTwoForms.Slopes.Ext ((coverSubfieldFamily F).field ⊓ constants L) (coverSubfieldFamily F).field C.k := ⟨C.emb.restrict (coverSubfieldFamily F).le, inf_le_left, (C.emb_const ·.2), fun n a =>
  rawHull_equivariant (C.emb.restrict (coverSubfieldFamily F).le) C.action inf_le_left (fun _ x => C.emb_const x.2) (fun _ _ => C.flow_const _)
    (fun _ X x => by
      obtain ⟨A, rfl⟩ := F.field.exists_incl ((coverSubfieldFamily F).le x)
      exact ⟨_, (coverSubfieldFamily F).flow_mem _ x, (C.emb_incl _).trans ((C.flow_leg _ A).symm.trans (congrArg _ (C.emb_incl A).symm))⟩)
    (fun X x h => by
      obtain ⟨A, rfl⟩ := F.field.exists_incl ((coverSubfieldFamily F).le x)
      refine ⟨x, F.consts_iff.1 (consts_of_fixed fun t => C.a.eq_iff.1 ?_)⟩
      simpa [action, GaussianFoundations.Flow.pos_real] using h (GaussianFoundations.Flow.line.real t)) n.1 a⟩

abbrev frames : Frames C.k ⊤ := C.ext.frames (pads F)

theorem dense (X : Ω.Sub ι) : C.frames.finiteHeightClass.closure X := by
  let N : SubField Ω := ⟨C.frames.finiteHeightClass.closure, Class.closed_closure _, fun g _ h =>
    map_mem_closure (perm g).continuous h fun X ⟨c, h⟩ => ⟨c, fun _ _ p q => ((Frames.gauge _ p q).perm g X).trans_le (h p q)⟩⟩
  let V : Padded L := ⟨_, _, inf_le_left, (coverSubfieldFamily F).rich, (coverSubfieldFamily F).swaps, ground F, (pads F).neBot⟩
  have const : C.k ≤ N := fun _ _ _ c => Class.le_closure _ ⟨0, Frames.le_const _ c⟩
  have old : F.field ≤ Integers.into C.emb N := (coverSubfieldFamily F).generate.trans <| sup_le
    (fun _ _ _ x => Integers.into_apply.2 ⟨F.constants_le x, const (C.emb_const x)⟩)
    fun _ _ _ x => Integers.into_apply.2 ⟨(coverSubfieldFamily F).le x, Padded.mem_closure (V := V) C.ext x⟩
  have le : C.k ⊔ C.a.range ≤ N := sup_le const (C.a.range_le.2 fun _ _ A => C.emb_incl A ▸ (old (F.field.incl_mem A)).2)
  exact le (C.mem X)

def height : Height C.k ⊤ :=
  letI := C.frames.world fun _ _ => C.dense
  ⟨Ω, .refl _, le_top, Frames.Computes.neutral (𝓐 := C.frames) (Frames.height_le_iff _)⟩

theorem tiltHt_eq (x0 : 0 < x) (Y : Ω.Sub ι) : tiltHt x (C.height.emb Y) = C.frames.tilt x x Y := by
  let := C.frames.world fun _ _ => C.dense
  have H : C.frames.Computes := Frames.height_le_iff _
  have e (X : Ω.Sub ι) : ht X + x * exc X Y + x * exc Y X = ht X + x * dist X Y := by rw [dist_eq_excess_add_excess]; ring
  obtain ⟨X, b, l⟩ := H.exists_tilt x0.le x0 Y
  exact le_antisymm ((tiltHt_le x0.le b Y).trans (e X ▸ l)) (le_tiltHt (L := Ω) fun X b => e X ▸ H.le_add b x0.le x0 Y)

theorem tilt_map_le (D : Curve Ω' F) (φ : SitedFieldEmbedding Ω Ω') (const : C.k ≤ D.k.preimage φ) (leg : ∀ A : F.lin.Sub Unit, φ (C.a A) = D.a A) (u0 : 0 ≤ u) (x0 : 0 < x)
    (Y : Ω.Sub Unit) : D.frames.tilt u x (φ Y) ≤ C.frames.tilt u x Y := by
  have := (pads F).neBot x0
  have := le_of_tendsto_of_tendsto (tendsto_map'_iff.1 (D.frames.cost_tendsto_corank_add_tilt u0 x0 (φ Y))) (tendsto_map'_iff.1 (C.frames.cost_tendsto_corank_add_tilt u0 x0 Y)) <|
    ((pads F).mem x).mono fun P p => by
      have := P.κ_pos; have := P.r_pos
      have le := unnormalisedHull_point_le (k := C.k) (k' := D.k) (φ.toPartialFieldEmb ⊤).toPPoint le_top (fun _ x => const x) (N := ⊤) (A := Y ⊔ C.ext.emb P.A) trivial trivial
        (Λ := (x + u) * P.κ) (by positivity)
      change rawHull _ _ (φ ⊤) (φ (Y ⊔ C.a _)) ≤ _ at le
      rw [show φ (⊤ : Ω.Sub Unit) = ⊤ by simp, Hom.map_sup, leg] at le
      simp only [Function.comp, Pad.cost, Ext.pad_r _ p, Ext.pad_A _ p, pow_unit]
      exact div_le_div_of_nonneg_right le (show 0 ≤ P.κ * P.r by positivity)
  simpa using this

theorem eventually_tilt (Y : Ω.Sub ι) (e : 0 < η) : ∀ᶠ D in atTop, C.frames.tilt D D Y < η * D := by
  obtain ⟨X, ⟨c, le⟩, d⟩ := Metric.mem_closure_iff.1 (C.dense Y) (η / 4) (by positivity)
  filter_upwards [eventually_gt_atTop 0, (tendsto_id.const_mul_atTop (half_pos e)).eventually_gt_atTop c] with D p (l : _ < _ * D)
  have := (C.frames.gauge p.le p).le_dist p.le p.le X Y
  rw [dist_comm] at d
  nlinarith [le p.le p]

theorem pad_le_good (h : Height C.k ⊤) (even : ∀ {x η}, 0 < x → 0 < η → ∀ᶠ P in C.frames.pad x, IsEven ⊤ (h.emb P.A) x η η) (x0 : 0 < x) :
    C.frames.pad x ≤ good h x := fun p e => by
  obtain ⟨t, R, η, count, η0, fine⟩ := exists_fine (p := (· ∈ p)) C.isLeg.rich e
  suffices flat : ∀ Y, rk Y < 1 → ∀ᶠ P in C.frames.pad x, ∃ V D, V.Over C.k ⊤ ∧ 0 < D ∧ h.Even V D η η ∧ Flat C.k (sys ⊤ Y * sys ⊤ P.A * V) (P.κ * D) η by
    filter_upwards [C.frames.off x count, even x0 η0, (C.frames.tendstoCostBot₂ x0 le_rfl).eventually_const_le (sub_lt_self x η0),
      t.eventually_all.2 fun Y _ => eventually_imp_distrib_left.2 (flat Y)] with P a b c d using fine P ⟨trivial, a, b, c, fun Y m _ => d Y m⟩
  intro Y l
  have ρ := sub_pos.2 l
  obtain ⟨D, big, huge, few⟩ := ((eventually_gt_atTop x).and <| ((tendsto_id.const_mul_atTop (div_pos η0 four_pos)).eventually_ge_atTop x).and
    ((tendsto_id.const_mul_atTop two_pos).eventually (C.eventually_tilt Y (η := η * (1 - rk Y) / 8) (by positivity)))).exists
  have D0 := x0.trans big
  have gap := (sub_pos.2 big).le
  have top := (C.frames.tilt_mono gap (add_pos D0 x0) (u' := 2 * D) (y := 2 * D) (by linarith) (by linarith) Y).trans_lt few
  have θ : 0 < η * (1 - rk Y) * D / 2 := by positivity
  have := C.frames.neBot D0
  obtain ⟨V, ev, i, up, lo⟩ := ((even D0 η0).and <| (C.frames.indep D Y).and <|
    ((C.frames.tendsto_twist gap D0 x0 Y).eventually_lt_const (add_lt_add_right top _)).and <|
    (C.frames.tendsto_twist le_rfl D0 x0 Y).eventually_const_lt (add_lt_add_right ((neg_neg_of_pos θ).trans_le ((C.frames.gauge le_rfl (add_pos D0 x0)).nonneg Y)) _)).exists
  simp only [pow_unit, Nat.card_unique, Nat.cast_one, div_lt_iff₀ V.r_pos, lt_div_iff₀ V.r_pos, add_zero, id] at up lo huge
  have cork : 1 - rk (Y ⊔ V.A) = (1 - rk Y) * V.r := by rw [i.rk_sup, sub_sub_cancel, Pad.r]
  have t₁ := C.frames.cost_tendsto_corank_add_tilt (add_nonneg D0.le gap) x0 (Y ⊔ V.A)
  have t₂ := C.frames.cost_tendsto_corank_add_tilt D0.le x0 (Y ⊔ V.A)
  rw [Nat.card_unique, Nat.cast_one, cork] at t₁ t₂
  rw [show x + (D + (D - x)) = 2 * D by ring] at t₁
  filter_upwards [C.frames.indep x (Y ⊔ V.A), t₁.eventually_lt_const (add_lt_add_right up _), t₂.eventually_const_lt (add_lt_add_right lo _)] with P j a b
  refine ⟨sys ⊤ V.A, D, by simp [V.rk_lt], D0, (even_top h trivial).2 ev, ?_⟩
  have κ := P.κ_pos; have r := V.r_pos
  have concave : D * P.cost C.k (x + D) (Y ⊔ V.A) ≤ (x + D) * P.cost C.k D (Y ⊔ V.A) := by
    simp only [Pad.cost, ← mul_div_assoc]
    refine div_le_div_of_nonneg_right (le_mul_rawHull (by positivity) fun K k => ?_) (mul_pos κ P.r_pos).le
    grw [rawHull_le (by positivity) k]
    linear_combination x * exc_nonneg ⊤ K
  have low : (1 - rk Y) * V.r * (D - η * D / 2) ≤ P.cost C.k D (Y ⊔ V.A) :=
    le_of_mul_le_mul_left (by linear_combination concave + D * b + x * V.r * θ) (add_pos x0 D0)
  have main : P.cost C.k (2 * D) (Y ⊔ V.A) ≤ P.cost C.k D (Y ⊔ V.A) + (1 - rk Y) * V.r * (η * D) := by
    linear_combination a + low + (1 - rk Y) * V.r * huge
  rw [P.cost_auxiliarySystem_value_eq_corank_mul_hull j (by positivity), P.cost_auxiliarySystem_value_eq_corank_mul_hull j D0.le, cork, ← mul_add, mul_le_mul_iff_right₀ (by positivity),
    div_add' _ _ _ κ.ne', div_le_div_iff_of_pos_right κ] at main
  obtain ⟨R, o, o'⟩ := i
  rwa [Flat, mul_right_comm, sys_mul (Class.top _) o (Class.top _) o', inf_idem, mul_comm P.κ, ← mul_assoc, ← mul_assoc]

end Curve

end FormsAsCovers.Summit.Closed
