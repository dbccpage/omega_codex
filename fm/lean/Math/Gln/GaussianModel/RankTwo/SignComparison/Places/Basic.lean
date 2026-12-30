import Gln.GaussianModel.RankTwo.SignComparison.Defs
import Gln.GaussianModel.RankTwo.Arithmetic.Closure.Main
import Gln.GaussianModel.RankTwo.Arithmetic.Assembly.GaloisClasses
import Gln.GaussianModel.RankTwo.Arithmetic.Assembly.RationalFunctions
import Gln.GaussianModel.RankTwo.BaseChange.Continuity
import Gln.GaussianModel.RankTwo.Points.Legs.Embedding
import Gln.GaussianModel.RankTwo.Square.FunctionField.Field

noncomputable section
namespace RankTwoForms.Same
open GaussianFoundations GaussianFoundations.Galois GaussianFoundations.Integers Maass Planes Points Descent Arithmetic ArithmeticSynthesis Filter Topology

variable {L : Lin} [World L] [Sheaves L] [Places L] [Large L] {Θ : Integers.Theta L} (Q : Square Θ) {ι I : Type} [Finite ι] {𝒰 : Ultrafilter I} {τ : Scale}
  {W : AllFields τ L}

namespace Places
variable (C : Closure Θ) {A : Posn → L.Sub ι} {B : L.Sub ι}

omit [Sheaves L] [Places L] [Large L] in
theorem move_tr (t g) (b : Θ.field B) : C.move t g B = Θ.tr (posn t) B := (C.move_base t g b).trans (C.act_base t b)

variable {Q} in
theorem isFunction {P} (a : Q.IsFn P A) (l : P ≤ C.field := by field_le) : C.IsFunction Θ.field fun t _ => A (posn t) := by
  refine .of_near (a.sites.imp fun _ h => ⟨h.1, fun _ _ => h.2 _⟩) fun ε p => ?_
  obtain ⟨R, ⟨_, _, Y, B, m, y, b, e⟩, d⟩ := a.exists_rat p
  exact ⟨_, C.isFunction_expr (l y) b m, (tendsto_toLogPosition.eventually (d.filter_mono Posn.atTop_le_cocompact)).mono fun t d g => by rwa [move_tr C t g b, ← e]⟩

theorem tendsto_infinity : Tendsto posn infinity (cocompact Posn) := (tendsto_toLogPosition.mono_left infinity_le).mono_right Posn.atTop_le_cocompact

theorem exists_isFn {X : (FieldUltrapower infinity L).Sub ι} (x : C.germs Θ.field X) : ∃ A, Q.IsFn C.field A ∧ (∀ t, C.field (A t)) ∧ C.germ (fun t _ => A (posn t)) = X :=
  (Square.legField_iff Q C.le tendsto_infinity).1 <| C.germs_le.2 ⟨fun _ _ _ => Square.legField_const, fun _ _ _ b => by
    simpa only [C.far_apply, Closure.germ, move_tr C _ _ b] using Square.legField_tr b⟩ x

variable {Q} [Q.Crossings] [Q.Taylor]

theorem exists_emb {F : Far W} {c ξ σ} (u : F.HasUnit Q c) (t : Tendsto (fun i => σ i - (F.p i).leg.log) F.𝒰 (𝓝 ξ)) (big : Tendsto σ F.𝒰 remote) (g) :
    ∃ e : PartialFieldEmb (C.germs C.field) F.K, ∀ {ι : Type} [Finite ι] (X : (FieldUltrapower infinity L).Sub ι), e X = F.limit.point (C.eval big g X) := by
  let x := (F.limit.point.toPPoint ⊤).comp (C.eval big g).toPPoint fun _ _ _ _ => trivial
  refine C.isClosure_germs.1.exists_emb_of_point (C.germs_isRich _) x ((x.restrict C.germs_mono).toPartialFieldEmb fun _ _ X Y m n => ?_) fun _ _ _ _ => rfl
  obtain ⟨A, a, -, rfl⟩ := exists_isFn Q C m
  obtain ⟨B, b, -, rfl⟩ := exists_isFn Q C n
  have e {A} (a : Q.IsFn C.field A) : x (C.germ (ι := ‹Type›) fun t _ => A (posn t)) = F.limit.lim fun i => A (posn (σ i)) := congrArg _ (C.eval_germ big g (isFunction C a))
  have := (u.exc_lim_eq_genericExcess C.isClosure.1 a b (σ := fun i => posn (σ i)) (((continuous_toLogPosition.tendsto _).comp t).congr fun _ => map_sub posn ..)).trans
    (a.excess_ulim_eq_genericExcess tendsto_infinity b).symm
  rw [← e a, ← e b, exc, x.rk_eq (isFunction C b).algebraic.mem] at this
  exact (sub_left_inj.1 this).ge

theorem tendsto_log (F : Far W) : Tendsto (fun i => (F.p i).leg.log) F.𝒰 remote :=
  tendsto_remote.2 (Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop.comp F.tendsto))

theorem tendsto_leg (P : Arithmetic.Path W) : Tendsto P.σ P.𝒰 remote :=
  tendsto_remote.2 (by simpa using P.position_fst.add_atTop (tendsto_remote.1 (tendsto_log P.toFar)))

end Places

namespace Algebraic
open Places
variable {Ω : Lin} [Tensor Ω] [Complete Ω] {S : GenericSurface Ω} {Y : Coordinate W} (R : S.Realises Y) [Q.Crossings] [H : Q.HasMembers Y]

include H in
theorem atLegs_mem (C : Closure Θ) (t : Tendsto (fun t => ((1, .exp t) : Leg × Leg)) infinity genericLegs) (X : S.const.lin.Sub ι) :
    C.germs Θ.field (R.atLegs t (S.const.incl X)) :=
  ((SubField.adjoin_le (F := (R.atLegs t).preimage (C.germs Θ.field))).2 ⟨fun _ _ _ x => ⟨R.base_le x, by
    change C.germs Θ.field (R.atLegs t _); rw [R.atLegs_base t x]; exact C.udiag_mem (C.constants_le (R.neutral x))⟩, fun x => ⟨S.const_value .., by
    change C.germs Θ.field (R.atLegs t _); rw [Legs.atLegs_fn (σ := fun t => t) _ infinity_le]; exact (isFunction C (H.isFn x.1 x.2).toIsFn C.le).mem⟩⟩ (R.const_eq.le (S.const.incl_mem X))).2

def of (C : Closure Θ) : Algebraic R Θ where
  toClosure := C
  generic := Legs.generic (σ := fun t => t) infinity_le
  f := ((C.germs C.field).toLin.comp (R.atLegs (Legs.generic (σ := fun t => t) infinity_le)) fun _ _ _ x =>
    C.germs_mono (S.const.incl_toLin x ▸ atLegs_mem Q R C _ _)).toSitedFieldEmbedding
  comm X := SubField.incl_toLin (C.germs_mono (atLegs_mem Q R C _ X))

variable {R} (𝔈 : Algebraic R Θ) {g h : 𝔈.G}

theorem eval_f {σ : I → LogLeg} (big : Tendsto σ 𝒰 remote) (g) (t : Tendsto (fun i => ((1, .exp (σ i)) : Leg × Leg)) 𝒰 genericLegs) (X : S.const.lin.Sub ι) (_ : Q.HasMembers Y := by infer_instance) :
    𝔈.eval big g (SubField.incl _ (𝔈.f X)) = R.atLegs t (S.const.incl X) := by
  rw [𝔈.comm]
  refine R.ext_const ((𝔈.eval big g).comp (R.atLegs 𝔈.generic) fun _ _ _ x => 𝔈.germs_mono (S.const.incl_toLin x ▸ atLegs_mem Q R 𝔈.toClosure _ _)) _
    (fun X x => ?_) (fun a m _ => ?_) (S.const.incl_mem X) <;> change 𝔈.eval big g (R.atLegs _ _) = _
  · rw [R.atLegs_base _ x, R.atLegs_base _ x, ← 𝔈.germ_const, 𝔈.eval_germ (F := Θ.field) _ _ (.const (𝔈.constants_le (R.neutral x))), ulim_const_eq_ultrapowerDiagonal]
  · rw [Legs.atLegs_fn (σ := fun t => t) _ infinity_le, Legs.atLegs_fn _ big]; exact 𝔈.eval_germ big g (isFunction _ (‹Q.HasMembers Y›.isFn _ m).toIsFn 𝔈.le)

def conj (g : 𝔈.G) : 𝔈.coeff.Hom 𝔈.coeff := ⟨𝔈.galExt.action g, SitedFieldEmbedding.ext fun _ _ X => (SubField.incl _).eq_iff.1 <|
  (𝔈.galExt.incl_action ..).trans (𝔈.galExt.fixes g (𝔈.comm X ▸ atLegs_mem Q R _ _ X))⟩

theorem conj_mul (g h) : 𝔈.conj Q (g * h) = (𝔈.conj Q h).comp (𝔈.conj Q g) := hom_ext fun _ _ => 𝔈.galExt.action.mul_apply g h
@[simp] theorem conj_one : 𝔈.conj Q 1 = 𝔈.coeff.id := hom_ext fun _ _ => 𝔈.galExt.action.one_apply

@[simp] theorem conj_conj_inv (g ν) : (𝔈.conj Q g).prim ((𝔈.conj Q g⁻¹).prim ν) = ν := by
  rw [← Coeff.Hom.prim_comp, ← conj_mul, inv_mul_cancel, conj_one]
  exact 𝔈.coeff.id.prim.injective (Coeff.Hom.prim_comp ..).symm

theorem conj_surjective (g) : Function.Surjective (𝔈.conj Q g).prim := fun ν => ⟨_, 𝔈.conj_conj_inv Q g ν⟩

theorem continuous_conj (ν) : Continuous fun g => (𝔈.conj Q g).prim ν := by
  obtain ⟨E, i, r⟩ := exists_sub 𝔈.coeff (P := (𝔈.germs Θ.field).preimage (SubField.incl _)) (.of_image (SubField.incl _) <| by
    convert 𝔈.germs_isRich Θ.field
    exact ((SubField.gc _).l_u_le _).antisymm fun _ _ X x => have e := SubField.incl_toLin (𝔈.germs_mono x); ⟨_, SubField.preimage_apply.2 (e.symm ▸ x), e⟩)
    fun _ _ X => SubField.preimage_apply.2 (𝔈.comm X ▸ atLegs_mem Q R _ _ X)
  have fix g : (𝔈.conj Q g).comp i = i := hom_ext fun _ _ X => (SubField.incl _).eq_iff.1 <|
    (𝔈.galExt.incl_action ..).trans (𝔈.galExt.fixes g (r.le (i.emb.range_self X)))
  refine Metric.continuous_iff'.2 fun g ε e => ?_
  obtain ⟨n, a, δ, d, near⟩ := Ground.exists_near i.ground ν (half_pos e)
  filter_upwards [Metric.tendsto_nhds.1 ((𝔈.galExt.action.continuous a).tendsto g) δ d] with h l
  exact (near _ (𝔈.conj Q h).ground (𝔈.conj Q g).ground (congrArg Coeff.Hom.ground ((fix h).trans (fix g).symm) :) l.le).trans_lt (half_lt_self e)

theorem tendsto_conj (ν) : Tendsto (fun g => (𝔈.conj Q g).prim ν) (𝓝 1) (𝓝 ν) :=
  (𝔈.continuous_conj Q ν).tendsto' _ _ (by rw [conj_one]; exact 𝔈.coeff.id.prim.injective (Coeff.Hom.prim_comp ..).symm)

variable {P : Arithmetic.Path W} {B : P.Chosen R (Canonical R)} {e e' : 𝔈.coeff.Hom B.shallow.coeff}

variable {Q} in
theorem exists_evaluates [Q.Taylor] {c} (u : P.HasUnit Q c) (B : P.Chosen R (Canonical R)) (g) : ∃ e : 𝔈.coeff.Hom B.shallow.coeff, 𝔈.Evaluates g e := by
  obtain ⟨e, h⟩ := exists_emb 𝔈.toClosure u P.position (tendsto_leg P) fun _ => g
  refine ⟨⟨e.toSitedFieldEmbedding, SitedFieldEmbedding.ext fun _ _ X => (h _).trans ?_⟩, fun _ _ _ => h _⟩
  exact (congrArg _ (𝔈.eval_f Q _ _ P.generic X)).trans (by simpa using (B.embeds.eq_point P.generic (S.const.incl_mem X)).symm)

variable {𝔈}

theorem Evaluates.unique (a : 𝔈.Evaluates g e) (b : 𝔈.Evaluates g e') : e = e' := hom_ext fun _ _ X => (a X).trans (b X).symm

theorem Evaluates.conj (a : 𝔈.Evaluates h e) (g) : 𝔈.Evaluates (g * h) (e.comp (𝔈.conj Q g)) := fun _ _ X => (a _).trans <|
  congrArg (P.limit.point ·) <| (congrArg (𝔈.eval (tendsto_leg P) (fun _ => h) ·) (𝔈.galExt.incl_action g X)).trans
    (𝔈.eval_galExt _ _ g (SubField.incl_mem _ X))

theorem Evaluates.prim_eq (a : 𝔈.Evaluates 1 e) (b : 𝔈.Evaluates g e') (ν) : e'.prim ν = e.prim ((𝔈.conj Q g).prim ν) := by
  rw [← (a.conj Q g).unique (e' := e') (by rwa [mul_one]), Coeff.Hom.prim_comp]

end Algebraic
end RankTwoForms.Same
