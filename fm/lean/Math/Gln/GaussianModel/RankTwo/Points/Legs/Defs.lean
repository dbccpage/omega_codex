import Gln.GaussianModel.RankTwo.Points.FarLegs
import Gln.GaussianModel.RankTwo.Planes.Basic
import Gln.GaussianModel.RankTwo.GenericSurface.UltrapowerEmbedding
import Gln.GaussianModel.RankTwo.Foundations.ValuedLimits.SubspaceLimit

noncomputable section
namespace RankTwoForms.Points.Far
open GaussianFoundations GaussianFoundations.Galois Maass Lattices Planes Filter Topology Generic

variable {τ : Scale} {L Ω : Lin} [World L] [Sheaves L] [Places L] {W : AllFields τ L} (F : Far W) {ι : Type} [Finite ι] {a b a' b' : F.I → Leg} {s w : Leg}

structure IsFar (a b : F.I → Leg) (s w : Leg) : Prop where
  fst : Tendsto (fun i => a i / (F.p i).leg) F.𝒰 (𝓝 s)
  snd : Tendsto b F.𝒰 (𝓝 w)

structure Asymptotic (a a' : F.I → Leg) : Prop where
  ratio : Tendsto (fun i => a' i / a i) F.𝒰 (𝓝 1)

theorem isFar_mul (s w) : F.IsFar (fun i => s * (F.p i).leg) (fun _ => w) s w := ⟨by simp, tendsto_const_nhds⟩

theorem isFar_one : F.IsFar (fun i => (F.p i).leg) (fun _ => 1) 1 1 := by simpa using F.isFar_mul 1 1

theorem isFar_exp {σ : F.I → LogLeg} {ξ} (h : Tendsto (fun i => σ i - (F.p i).leg.log) F.𝒰 (𝓝 ξ)) : F.IsFar (fun i => .exp (σ i)) (fun _ => 1) (.exp ξ) 1 :=
  ⟨(Leg.continuous_exp.tendsto _).comp h, tendsto_const_nhds⟩

variable {F}

theorem Asymptotic.eventually (r : F.Asymptotic a a') {h} (p : 0 < h) : ∀ᶠ i in F.𝒰, ‖(a' i).log - (a i).log‖ ≤ h :=
  r.ratio.norm'.eventually (ge_mem_nhds (by simpa using p))

namespace IsFar
variable (h : F.IsFar a b s w)
include h

theorem asymptotic_fst : F.Asymptotic (fun i => s * (F.p i).leg) a := ⟨by simpa [div_div, mul_comm] using h.fst.div_const' s⟩

theorem asymptotic_snd : F.Asymptotic (fun _ => w) b := ⟨by simpa using h.snd.div_const' w⟩

theorem norm_fst : Tendsto (fun i => (a i : ℝ) / (F.p i : ℕ)) F.𝒰 (𝓝 s) :=
  ((Leg.continuous_log.fst.rexp.tendsto s).comp h.fst).congr fun i => (Leg.coe_div ..).trans (by rw [RayPrime.coe_leg])

theorem norm_snd : Tendsto (fun i => (b i : ℝ)) F.𝒰 (𝓝 w) := (Leg.continuous_log.fst.rexp.tendsto w).comp h.snd

theorem tendsto_ratio : Tendsto (fun i => (a i : ℝ) / b i) F.𝒰 atTop :=
  ((h.norm_fst.div h.norm_snd w.pos.ne').pos_mul_atTop (div_pos s.pos w.pos) (tendsto_natCast_atTop_atTop.comp F.tendsto)).congr fun i => by
    have := prime_pos (F.p i); simp only [Pi.div_apply, Function.comp]; field_simp

theorem le : ∀ᶠ i in F.𝒰, (b i : ℝ) ≤ a i := (h.tendsto_ratio.eventually_ge_atTop 1).mono fun i => (one_le_div (b i).pos).1

theorem scale (m : Member) : F.IsFar (fun i => m.leg 0 * a i) (fun i => m.leg 1 * b i) (m.leg 0 * s) (m.leg 1 * w) :=
  ⟨by simpa only [mul_div_assoc] using h.fst.const_mul _, h.snd.const_mul _⟩

theorem generic : Tendsto (fun i => (a i, b i)) F.𝒰 genericLegs := .mono_right (y := farLegs) (tendsto_comap_iff.2 h.tendsto_ratio) le_sup_left

theorem generic' : Tendsto (fun i => (b i, a i)) F.𝒰 genericLegs := GenericLegs.swap.comp h.generic

end IsFar

theorem member_eq_of_near (Y : Rules W) {P P' : F.I → Problem} {m m' : Member} (n : ∀ h > 0, ∀ᶠ i in F.𝒰, Near h (m.problem (P i)) (m'.problem (P' i))) :
    F.member Y P m = F.member Y P' m' := by
  refine eq_of_forall_dist_le fun ε p => F.limit.dist_lim_le ((n _ (div_pos (pow_pos p 2) Y.C_pos)).mono fun i n => ?_)
  exact le_of_sq_le_sq (mul_div_cancel₀ (ε ^ 2) Y.C_pos.ne' ▸ Y.dist_near n) p.le

theorem member_asymptotic_on (Y : Rules W) (x : F.Asymptotic a a') (y : F.Asymptotic b b') {B B' : F.I → G} (t : Tendsto (fun i => B' i * (B i)⁻¹) F.𝒰 (𝓝 1))
    (α : F.I → Motives.Qbar) {c c' : F.I → Cls} (e : c =ᶠ[F.𝒰] c') :
    F.member Y (fun i => .on (c i) (B i) (a i) (b i) (α i)) = F.member Y fun i => .on (c' i) (B' i) (a' i) (b' i) (α i) := by
  refine funext fun m => member_eq_of_near Y fun h p => ?_
  have p := half_pos p
  filter_upwards [e, x.eventually p, y.eventually p,
    ((continuous_move.tendsto _).comp ((t.const_mul m.g).mul_const m.g⁻¹)).eventually (ge_mem_nhds (a := h / 2) (by simpa using p))] with i e x y l
  convert (Near.of_scale (P := m.problem (.on (c i) (B i) (a i) (b i) (α i))) (a := a' i / a i) (b := b' i / b i) x y).trans ((Near.of_move _).mono l) using 1
  · ring
  ext : 1 <;> simp [e, mul_assoc, mul_left_comm _ (m.leg _)]

theorem member_asymptotic (Y : Rules W) (x : F.Asymptotic a a') (y : F.Asymptotic b b') {B B' : F.I → G} (t : Tendsto (fun i => B' i * (B i)⁻¹) F.𝒰 (𝓝 1))
    (α : F.I → Motives.Qbar) : F.member Y (fun i => ⟨B i, a i, b i, α i⟩) = F.member Y fun i => ⟨B' i, a' i, b' i, α i⟩ :=
  member_asymptotic_on Y x y t α (c := 0) .rfl

theorem Asymptotic.cls (x : F.Asymptotic a a') : ∀ᶠ i in F.𝒰, (a' i).cls = (a i).cls :=
  (((Leg.continuous_log.snd.snd.tendsto _).comp x.ratio).eventually (p := (· = 0)) (by simp)).mono fun _ => sub_eq_zero.1

variable [Tensor Ω] [Complete Ω] {S : GenericSurface Ω} {Y : Coordinate W} {X : Ω.Sub ι}

variable (F) in
structure EmbedsAt (R : S.Realises Y) (f : SitedFieldEmbedding S.const.lin F.K) (a b : F.I → Leg) : Prop where
  base {ι : Type} [Finite ι] {X : Ω.Sub ι} : R.base X → f (S.const.toLin X) = F.limit.lim fun _ => R.emb X
  value (g m) (e : Cls := 0) : f (S.const.toLin (S.value g m e)) = F.member Y.toRules (fun i => .ofPoint g (a i) (b i) e) m

variable {R : S.Realises Y} {f f' : SitedFieldEmbedding S.const.lin F.K}

theorem embeds_iff : F.Embeds R f ↔ F.EmbedsAt R f (fun i => (F.p i).leg) fun _ => 1 := ⟨fun h => ⟨h.1, (h.2 · · ·)⟩, fun h => ⟨h.1, (h.2 · · ·)⟩⟩

namespace EmbedsAt
variable (e : F.EmbedsAt R f a b)
include e

theorem unique (e' : F.EmbedsAt R f' a b) : f = f' := SitedFieldEmbedding.ext fun _ _ X => by
  simpa using R.ext_const (.ofLin f) (.ofLin f') (fun _ x => (e.base x).trans (e'.base x).symm) (fun g m c => (e.value g m c).trans (e'.value g m c).symm)
    (S.const.incl_mem X)

theorem eq_point (t : Tendsto (fun i => (a i, b i)) F.𝒰 genericLegs) (c : S.const X) : f (S.const.toLin X) = F.limit.point (R.atLegs t X) := by
  refine (PPoint.eq_adjoin (((F.limit.point.toPPoint ⊤).comp (R.atLegs t).toPPoint fun _ _ _ _ => trivial).restrict R.const_eq.ge)
    ((PartialFieldEmb.ofLin f).restrict R.const_eq.ge) (fun X x => ?_) (fun x => ?_) (R.const_eq.le c)).symm
  · change F.limit.point (R.atLegs t X) = f _
    rw [R.atLegs_base t x]; exact (e.base x).symm
  change F.limit.point (R.atLegs t _) = f _
  rw [R.atLegs_value]; exact (e.value _ _ _).symm

theorem asymptotic (x : F.Asymptotic a a') (y : F.Asymptotic b b') : F.EmbedsAt R f a' b' := by
  refine ⟨e.base, fun g m c => (e.value g m c).trans (congrFun (member_asymptotic_on _ x y ?_ _
    ((x.cls.and y.cls).mono fun _ ⟨p, q⟩ => (congrArg (c + ·) (congrArg₂ (· - ·) q p)).symm)) m)⟩
  have t := (((continuous_dil.tendsto _).comp (y.ratio.div' x.ratio)).const_mul g).mul_const g⁻¹
  simp only [div_one, dil_one, mul_one, mul_inv_cancel] at t
  refine t.congr fun i => ?_
  rw [Function.comp, div_div_div_comm, div_eq_mul_inv _ (b i / a i), dil_mul, dil_inv]
  simp [mul_assoc]

theorem act (u : Member)
    (h : ∀ {ι : Type} [Finite ι] {X : Ω.Sub ι}, S.const X → f' (S.const.toLin X) = f (S.const.toLin (S.act u X))) :
    F.EmbedsAt R f' (fun i => u.leg 0 * a i) fun i => u.leg 1 * b i := by
  refine ⟨fun x => by rw [h (R.base_le x), R.act_base u x, e.base x], fun g m c => ?_⟩
  rw [h (S.const_value ..), S.act_value, e.value _ _ _]
  exact F.limit.lim_congr (.of_forall fun i => by simp [Rules.member, problem_mul, problem_ofPoint u, mul_assoc])

theorem mirror (h : ∀ {ι : Type} [Finite ι] {X : Ω.Sub ι}, S.const X → f' (S.const.toLin X) = f (S.const.toLin (S.mirror X))) : F.EmbedsAt R f' b a := by
  refine ⟨fun x => by rw [h (R.base_le x), R.mirror_base x, e.base x], fun g m c => ?_⟩
  rw [h (S.const_value ..), S.mirror_valueOn, e.value _ _ _]
  refine F.limit.lim_congr (.of_forall fun i => ?_)
  simp only [← flip_ofPoint]
  exact Y.val_eq (near_flip m rfl)

end EmbedsAt

omit [Complete Ω] in
private theorem exists_comp (f : SitedFieldEmbedding S.const.lin F.K) (σ : SitedFieldEmbedding Ω Ω) (h : ∀ {ι : Type} [Finite ι] {X : Ω.Sub ι}, S.const X → S.const (σ X)) :
    ∃ f' : SitedFieldEmbedding S.const.lin F.K, ∀ {ι : Type} [Finite ι] {X : Ω.Sub ι}, S.const X → f' (S.const.toLin X) = f (S.const.toLin (σ X)) :=
  ⟨((PartialFieldEmb.ofLin f).comp (σ.toPartialFieldEmb _) fun _ _ _ => h).toSitedFieldEmbedding, fun c => by rw [PartialFieldEmb.toFEmb_apply, S.const.incl_toLin c]; rfl⟩

theorem Embeds.scale (e : F.Embeds R f) (l : F.IsFar a b s w)
    (h : ∀ {ι : Type} [Finite ι] {X : Ω.Sub ι}, S.const X → f' (S.const.toLin X) = f (S.const.toLin (S.act (.ofLegs s w) X))) : F.EmbedsAt R f' a b :=
  .asymptotic (by simpa using (embeds_iff.1 e).act _ h) l.asymptotic_fst l.asymptotic_snd

theorem Embeds.exists_at (e : F.Embeds R f) (l : F.IsFar a b s w) : ∃ f', F.EmbedsAt R f' a b :=
  let ⟨f', h⟩ := exists_comp f _ (S.const_act (.ofLegs s w)); ⟨f', e.scale l h⟩

theorem EmbedsAt.exists_mirror (e : F.EmbedsAt R f a b) : ∃ f', F.EmbedsAt R f' b a :=
  let ⟨f', h⟩ := exists_comp f _ S.const_mirror; ⟨f', e.mirror h⟩

end RankTwoForms.Points.Far
