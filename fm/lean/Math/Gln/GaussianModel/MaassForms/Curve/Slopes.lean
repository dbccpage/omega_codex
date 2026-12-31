import Gln.GaussianModel.MaassForms.Curve.Slopes.Constants
import Gln.GaussianModel.MaassForms.Curve.Slopes.Degrees
import Gln.GaussianModel.MaassForms.Curve.Slopes.FullFunctionField
import Gln.GaussianModel.Foundations.Slopes.Main

noncomputable section

namespace Maass.Curve

open GaussianFoundations GaussianFoundations.Galois Lin.Sub Filter Topology Function

variable {Ω Ω' k : Lin} {G : HaarGroup} {P P' : Type} [MulAction G P] [Points G P] [MulAction G P'] [Points G P'] {ι κ : Type} [Finite ι] [Finite κ]

structure Var.IsFunctionFieldOf [World Ω] {C : Curve Ω G P} (v : C.Var) where
  field_eq : v.field = ⊤
  bdl_iff {ι : Type} [Finite ι] {X : Ω.Sub ι} : Degrees.Bdl X ↔ v.Subbundle₃ X
  ht_eq {ι : Type} [Finite ι] (X : Ω.Sub ι) : Degrees.ht X = v.ht X
  div : Divisor G P →+ Ω.Div
  div_smul {c : ℝ} (E) : 0 ≤ c → div (c • E) = c • div E
  div_sup (E E') : div (E ⊔ E') = div E ⊔ div E'
  divisorDegree_div {E} : v.Div E → ddeg (div E) = E.mass
  exists_div (D : Ω.Div) : ∃ E E', v.Div E ∧ v.Div E' ∧ D = div E - div E'
  deg_eq {ι : Type} [Finite ι] {E : ι → Divisor G P} {X : Ω.Sub ι} : (∀ i, v.Div (E i)) → v.Subbundle₃ X →
    deg (fun i => -div (E i)) X = -v.htm (.range fun i => (E i, ker (.pull fun _ : Unit => i))) X

def _root_.Maass.Slopes.functionFieldOfVariable [Tensor Ω] [Complete Ω] [IsRich Ω] {C : Curve Ω G P} {v : C.Var} (top : v.field = ⊤) :
    letI := Slopes.world top; v.IsFunctionFieldOf :=
  letI := Slopes.world top
  ⟨top, .rfl, fun _ => rfl, Slopes.toDiv v.toGround, Slopes.toDiv_smul, Slopes.toDiv_sup, Slopes.degree_toDiv, Slopes.exists_toDiv, fun d x =>
    sub_eq_of_eq_add <| (Slopes.volume_eq v.div_zero d (fun _ => (zero_sub _).symm) x).trans (by rw [Divisor.mass_zero, zero_mul, zero_sub]; rfl)⟩

structure FunctionField [Tensor k] [Complete k] (C : Curve k G P) (Ω : Lin) [World Ω] (P' : Type) [MulAction G P'] [Points G P'] where
  curve : Curve Ω G P'
  ext : C.Ext curve
  var : curve.Var
  world : var.IsFunctionFieldOf
  bound_eq : curve.bound = C.bound
  nhd_eq : curve.nhd = C.nhd
  const_eq : var.const = ext.emb.range
  base_mem : var.base ∈ Set.range ext.pt
  rational (y) : var.Rational (ext.pt y)
  frames_eq : var.frames = ext.frame '' C.frames

theorem exists_functionField [Tensor k] [Complete k] [IsRich k] (C : Curve k G P) :
    ∃ (Ω : Lin) (_ : World Ω) (_ : IsRich Ω) (P' : Type) (_ : MulAction G P') (_ : Points G P'), Nonempty (C.FunctionField Ω P') := by
  obtain ⟨x⟩ := Points.nonempty G (P := P)
  obtain ⟨Ω, _, _, r, P', _, p, C', e, v, b, n, g, top, f, q⟩ := C.exists_var x
  let _ := Slopes.world top
  exact ⟨Ω, ‹_›, r, P', _, p, ⟨C', e, v, Slopes.functionFieldOfVariable top, b, n, congrArg Ground.const g, ⟨x, (congrArg Ground.base g).symm⟩, q, f⟩⟩

namespace Var

section

variable [Tensor Ω] [Complete Ω] [IsRich Ω] {C : Curve Ω G P} (v : C.Var) {A X : Ω.Sub ι} {B : Ω.Sub κ} {T : Frame Ω G P} {ε : ℝ}

structure Small (L : Lin) [World L] (Q : Type) [MulAction G Q] [Points G Q] where
  curve : Curve L G Q
  ext : curve.Ext C
  var : curve.Var
  world : var.IsFunctionFieldOf
  bound_eq : curve.bound = C.bound
  range_eq : ext.emb.range = v.field
  const_eq : var.const = v.const.preimage ext.emb
  base_eq : ext.pt var.base = v.base
  pt_eq : ext.pt var.pt = v.pt
  rational : {y | v.Rational y} = ext.pt '' {y | var.Rational y}
  frames_eq : v.frames = ext.frame '' var.frames
  bdl_iff {ι : Type} [Finite ι] {X : L.Sub ι} : v.Subbundle₃ (ext.emb X) ↔ Degrees.Bdl X
  ht_eq {ι : Type} [Finite ι] (X : L.Sub ι) : v.ht (ext.emb X) = Degrees.ht X
  h0_eq {ι : Type} [Finite ι] (X : L.Sub ι) : v.h0 (ext.emb X) = var.h0 X
  Γ_eq {ι : Type} [Finite ι] {T} {X : L.Sub ι} : T ∈ var.frames → On T.sitesᶜ X → v.Γ (ext.frame T) (ext.emb X) = ext.emb (var.Γ T X)
  val_eq {ι : Type} [Finite ι] (y) (X : L.Sub ι) : v.val (ext.pt y) (ext.emb X) = ext.emb (var.val y X)

theorem exists_small : ∃ (L : Lin) (_ : World L) (_ : IsRich L) (Q : Type) (_ : MulAction G Q) (_ : Points G Q), Nonempty (v.Small L Q) := by
  obtain ⟨L, _, _, r, Q, _, p, C₀, e, u, rfl, top, b, range, rational, frames⟩ := Slopes.exists_descent v
  have f {ι} [Finite ι] {X : L.Sub ι} : u.field X := top ▸ trivial
  obtain ⟨T, m, l, o⟩ := u.wide 1
  let ρ := e.varHom u
  let _ := Slopes.world top
  exact ⟨L, ‹_›, r, Q, _, p, ⟨C₀, e, u, Slopes.functionFieldOfVariable top, b, range, (SubField.preimage_image _).symm, rfl, rfl, rational, frames, ρ.subbundle_emb_iff f,
    fun X => (ρ.ht_eq f).trans (by rw [HaarGroup.Level.scale_refl, one_mul]),
    fun X => funext fun w => by have := ρ.h0_eq (A := X) f w; rwa [HaarGroup.Level.scale_refl, one_mul, one_mul] at this,
    fun m o => ρ.Γ_eq m (e.frame_mem m) (e.maps m.1 _) ⟨f, o⟩ (by rwa [e.sites_eq m.1]),
    fun y X => ρ.val_eq (y := y) (e.emb.toPartialFieldEmb _) (fun _ _ _ _ => rfl) ⟨m, o⟩ (e.frame_mem ⟨m, o⟩) (one_pos.trans_le l) (e.maps m _) (e.maps m y) f⟩⟩

open Slopes (marking_empty)

theorem step_tens_le (a : v.field A) (b : v.field B) (i : Indep A B) (s t) : (v.step A s).tens (v.step B t) ≤ v.step (A.tens B) (s + t) := by
  obtain ⟨S, o, o'⟩ := i
  simpa only [stepm_empty] using v.markedStep_tens_le marking_empty marking_empty marking_empty nofun a b o o' nofun nofun s t
theorem ht_tens (a : v.Subbundle₃ A) (b : v.Subbundle₃ B) (i : Indep A B) : v.ht (A.tens B) = rk B * v.ht A + rk A * v.ht B := by
  obtain ⟨S, o, o'⟩ := i
  have := ((Slopes.product (v := v) (S := S) (ι := ι) (κ := κ) marking_empty marking_empty marking_empty nofun nofun nofun
    (by simp [(v.const_iff.1 v.const.top).2])).apply ⟨a, o⟩ ⟨b, o'⟩).2.2
  simp only [markedHeight_empty] at this; linarith
theorem exists_subbundle_on {R : Set Site} (a : v.field A) (o : On R A) (p : 0 < ε) : ∃ B, v.Subbundle₃ B ∧ On R B ∧ dist A B < ε := Slopes.exists_bundle_on a o p

theorem Hom.tilt_le [Tensor Ω'] [Complete Ω'] [IsRich Ω'] {C' : Curve Ω' G P'} {v : C.Var} {v' : C'.Var} (ρ : v.Hom v' (.refl G)) [Fintype κ]
    {R : κ → Ω.Sub ι} {a : κ → ℝ} {w m : ℝ} (r : ∀ k, v.field (R k)) (p : 0 ≤ a) (h : ∀ X, v.Subbundle₃ X → w * rk X - v.ht X - ∑ k, a k * exc X (R k) ≤ m)
    {X : Ω'.Sub ι} (x : v'.Subbundle₃ X) : w * rk X - v'.ht X - ∑ k, a k * exc X (ρ.emb (R k)) ≤ m := Slopes.tilt_le ρ r p h x

end

namespace IsFunctionFieldOf

variable [World Ω] {C : Curve Ω G P} {v : C.Var} (W : v.IsFunctionFieldOf) {X : Ω.Sub ι} {E E' : Divisor G P}

theorem div_nonneg (E) : 0 ≤ W.div E := sup_eq_right.1 (by rw [← map_zero W.div, ← W.div_sup, sup_eq_right.2 zero_le])
theorem div_mono : Monotone W.div := fun _ _ h => sup_eq_right.1 (by rw [← W.div_sup, sup_eq_right.2 h])
theorem div_inf (E E') : W.div (E ⊓ E') = W.div E ⊓ W.div E' := by
  have : E ⊓ E' + E ⊔ E' = E + E' := Divisor.ext fun _ => min_add_max ..
  refine add_right_cancel (b := W.div (E ⊔ E')) ?_
  rw [← map_add, this, map_add, W.div_sup]
  exact Subtype.ext (funext fun _ => (min_add_max ..).symm)

include W

theorem field (X : Ω.Sub ι) : v.field X := W.field_eq ▸ trivial
theorem isRich : IsRich Ω := ⟨W.field_eq ▸ v.rich_field⟩
theorem neutral_iff : Neutral X ↔ v.const X := by rw [v.const_iff, ← W.bdl_iff, ← W.ht_eq]; rfl
theorem h0_eq (b : Degrees.Bdl X) : GaussianFoundations.h0 ⊥ X = v.h0 X := funext fun w => by
  have h : HarderNarasimhanLattice.Pair (Degrees.Bdl (L := Ω)).Mem ⊥ X := ⟨Class.bot _, b, bot_le⟩
  refine le_antisymm ((hn 0).h0_le h fun Y y _ l => ?_) (le_of_eq_of_le ?_
    ((hn 0).le_h0 h (W.bdl_iff.2 (v.subbundle_step (W.field X) w)) bot_le (v.step_le (W.field X) w) w)) <;> rw [deg_bot, deg_zero, rk_bot, W.ht_eq]
  · linarith [v.le_ht (W.bdl_iff.1 y) w, v.h0_mono (W.field Y) (W.field X) l w]
  · linarith [v.h0_eq_step (W.field X) w]
theorem h1_eq (b : Degrees.Bdl X) : GaussianFoundations.h1 ⊥ X = v.h1 X := funext fun w => by
  rw [Var.h1, ← W.h0_eq b, GaussianFoundations.h1, GaussianFoundations.h0, HarderNarasimhanLattice.h1, deg_bot, deg_zero, rk_bot, W.ht_eq]; ring
theorem hasSwaps : (Neutral : Class Ω).HasSwaps := fun g R c f ι _ X ε p => by
  obtain ⟨Θ, m, o, k, d⟩ := v.rich.swaps_iff_le_exchangeable.2 v.field_le_overfield_const g R c f (W.field X) ε p
  have top : packBase Θ = ⊤ := eq_of_le_of_rk_le le_top (by simp [k.rk_base])
  have iso (i : Unit → Unit ⊕ Unit) (s : Θ.map (.pull i) = ⊤) (z : Θ ⊓ Lin.Sub.ker (.pull i) = ⊥) : ∃ a : Θ.group ≃+ Ω.M, ∀ x, a x = x.1 (i ()) :=
    ⟨.ofBijective ((Pi.evalAddMonoidHom _ (i ())).comp Θ.group.subtype)
      ⟨(injective_iff_map_eq_zero _).2 fun x h => Subtype.ext (Lin.Sub.mem_bot.1 (z.le (Lin.Sub.mem_inf.2 ⟨x.2, by simpa [funext_iff, Unique.forall_iff] using h⟩))),
        fun a => by simpa [funext_iff, Unique.forall_iff] using s.ge (Lin.Sub.mem_top (x := fun _ => a))⟩, fun _ => rfl⟩
  obtain ⟨a, ha⟩ := iso .inl (by simp [k.packs.map_fst, top]) k.functional
  obtain ⟨b, hb⟩ := iso .inr k.target k.injective
  obtain ⟨θ, e⟩ : ∃ θ : Ω.M ≃+ Ω.M, ∀ x, x ∈ Θ ↔ x (.inr ()) = θ (x (.inl ())) := by
    refine ⟨a.symm.trans b, fun x => ⟨fun h => ?_, fun h => ?_⟩⟩
    · exact (hb ⟨x, h⟩).symm.trans (congrArg b (a.eq_symm_apply.2 (ha _)))
    · have : (a.symm (x (.inl ()))).1 = x := funext (Sum.forall.2 ⟨fun _ => (ha _).symm.trans (a.apply_symm_apply _), fun _ => (hb _).symm.trans h.symm⟩)
      exact this ▸ (a.symm _).2
  exact ⟨θ, Θ, _, W.neutral_iff.2 m, o, e, fun x => by simp [mem_turn, e, ← funext_iff], d⟩

end IsFunctionFieldOf

end Var

end Maass.Curve
