import Gln.GaussianModel.SteinbergForms.Definite.WangSpecialCase.Embeddings.LargerGroupEmbedding
import Gln.GaussianModel.SteinbergForms.Minors.Main
import Gln.GaussianModel.SteinbergForms.Descent.Classes.PairingContinuity

noncomputable section
namespace SteinbergForms.Definite.Wang.FrameExtension
open GaussianFoundations GaussianFoundations.Galois GaussianFoundations.Integers Maass RankTwoForms Filter MeasureTheory Minors SteinbergForms.Variety Minors.Modules

theorem sym_mul {G : DimGroup} {Φ : Type} [Group Φ] [TopologicalSpace Φ] {E Fn : Lin} [Tensor E] [Complete E] [Tensor Fn] [Complete Fn] [IsRich Fn]
    {𝓕 : Functions G Φ E Fn} {𝓜 : 𝓕.Framed} {T} (m : T ∈ 𝓜.v.frames) (s t) : (𝓜.sym t).frame ((𝓜.sym s).frame T) = (𝓜.sym (s * t)).frame T := by
  have m' := (𝓜.sym s).mem m
  have mul : 𝓕.scaling (s * t) = 𝓕.scaling t * 𝓕.scaling s := Scaling.ext ((𝓕.scale_mul ..).trans (mul_comm ..)) (DFunLike.ext _ _ (𝓕.aut_mul _ _))
  refine frame_ext 𝓜.v ((𝓜.sym t).mem m') ((𝓜.sym _).mem m) ?_ ?_ ((𝓕.scaling (s * t)).app_bijective.2.forall.2 fun ψ => ?_)
  · rw [(𝓜.sym _).width_eq m, (𝓜.sym _).width_eq m', (𝓜.sym _).width_eq m, mul, Scaling.mul_scale, mul_assoc]
  · rw [(𝓜.sym _).sites_eq m, (𝓜.sym _).sites_eq m', (𝓜.sym _).sites_eq m]
  · rw [← 𝓜.act_K _ (𝓜.v.subset m), mul, Scaling.mul_app, ← 𝓜.act_K _ (𝓜.v.subset m'), ← 𝓜.act_K _ (𝓜.v.subset m), Galois.Action.mul_apply]

variable [Datum] {O : SteinbergRankThree.Origin} [Sheaves O.L] [Places O.L] [Legs.Claims O.W] {C : TrueCover O} [C.Large] {E : Lin} [Tensor E] [Complete E] [IsRich E]
  {𝔰 : Scope C E} {S : O.Stretch} {𝒱 : Ultrafilter ℕ} {𝓜 : Model 𝔰} {𝔊 : GroundField S 𝒱} {X : SteinbergForms.Variety 𝔊.K 𝔾 Lam.Point} (τ : Model.IsLimitOfLamination 𝓜 𝔊 X)

structure Moves (φ : 𝔰.Sym) (t : 𝔾) : Prop where
  scale : (𝔰.functions.scaling φ).scale = 1
  aut (g) : τ.hom ((𝔰.functions.scaling φ).aut g) = t⁻¹ * τ.hom g * t
  act (A : 𝔰.Far.Sub Unit) : τ.emb (𝔰.act φ A) = τ.Λ.v.act t (τ.emb A)

theorem exists_into : ∃ (j : _) (g : Into τ.hom 𝓜.v.toGround τ.Λ.L.full j), (∀ A : E.Sub Unit, j (𝔰.const A) = τ.const A) ∧
    ∀ T ∈ 𝓜.v.frames, ∀ ψ, (τ.Λ.ext.frame (g.frame T)).K τ.Λ.v.pt (τ.hom.push ψ) = τ.emb (T.K 𝓜.v.pt ψ) := by
  have n : τ.Λ.L.nhd ⊆ τ.hom.range := τ.Λ.limitOf.nhd_eq ▸ τ.subset
  obtain ⟨e, emb, frame⟩ := τ.hom.exists_ext τ.Λ.ext n τ.small
  let v := τ.hom.var τ.small τ.Λ.v
  have h : e.Faithful v := ⟨emb ▸ τ.Λ.faithful.const_eq,
    (congrArg (τ.hom.frame '' ·) τ.Λ.faithful.frames_eq).trans (Set.image_comm frame).symm, fun h => τ.Λ.isCopy (emb ▸ h)⟩
  have c {ι : Type} [Finite ι] (A : E.Sub ι) : 𝓜.v.const (𝔰.const A) := 𝓜.const_eq.ge (𝔰.const.range_self A)
  have eq {ι : Type} [Finite ι] (A : E.Sub ι) : τ.comes.hom.emb (𝔰.const A) = e.emb (τ.const A) := emb ▸ (τ.comes.hom_emb (c A)).trans congr($τ.emb_const A)
  obtain ⟨g, k, r⟩ := h.exists_hom
    (by rintro _ ⟨W, m, rfl⟩ _ b; obtain ⟨U, a, e⟩ := exists_copy b; exact ⟨U, isFull_full _ W m U a, e⟩) τ.comes.hom τ.comes.bound_eq τ.comes.nhd_eq
    ((PartialFieldEmb.range_le _).2 fun ι _ _ m => by obtain ⟨A, -, rfl⟩ := 𝓜.const_eq.le m; exact h.const_eq.ge ⟨_, trivial, (eq A).symm⟩)
    fun _ m => τ.comes.values (𝓜.v.subset m)
  have := (τ.Λ.L.exists_frame Width.pos_one).nonempty
  choose! U mem u using fun T m => g.mem (T := T) m
  refine ⟨_, .ofHom (V := τ.Λ.L.full) g n (τ.Λ.limitOf.bound_eq.trans τ.like.bound_eq.symm)
    ((congrArg (τ.hom ⁻¹' ·) τ.Λ.limitOf.nhd_eq).trans τ.like.nhd_eq.symm) mem u, fun A => e.emb.eq_iff.1 ((k (c A)).trans (eq A)), fun T m ψ => ?_⟩
  have l := (v.tendsto_dist (τ.comes.values (𝓜.v.subset m) ψ) (v.values_K (T := e.frame (g.frame T))
    (Set.image_mono τ.Λ.frames_eq.ge (e.mem (g.mem m))) ψ)).comp e.tendsto_generic
  simp only [Function.comp_def, e.K_eq (g.mem m), (r T m).K, dist_self] at l
  rw [tendsto_const_nhds_iff, zero_eq_dist, ← u T m, frame] at l
  rw [τ.comes.emb_K (𝓜.v.subset m), τ.comes.pt_generic]; exact l.symm

variable {τ} in
theorem Moves.frame_eq {φ t j} (h : Moves τ φ t) {g : Into τ.hom 𝓜.v.toGround τ.Λ.L.full j}
    (k : ∀ T ∈ 𝓜.v.frames, ∀ ψ, (τ.Λ.ext.frame (g.frame T)).K τ.Λ.v.pt (τ.hom.push ψ) = τ.emb (T.K 𝓜.v.pt ψ)) {T} (m : T ∈ 𝓜.v.frames) :
    g.frame ((𝓜.sym φ).frame T) = (g.frame T).translate t := by
  have n := (𝓜.sym φ).mem m
  have mem {T} (m : T ∈ 𝓜.v.frames) := τ.Λ.frames_eq.ge (τ.Λ.ext.mem (g.mem m))
  refine frame_inj τ.Λ.ext (g.mem n) (translate_mem _ (g.mem m) t) (τ.hom.frame_injective ?_)
  rw [τ.Λ.ext.frame_translate (g.mem m)]
  refine frame_ext (τ.hom.var τ.small τ.Λ.v) ⟨_, mem n, rfl⟩ ⟨_, τ.Λ.v.translate_mem (mem m) t, rfl⟩ ?_ ?_
    ((𝔰.functions.scaling φ).app_bijective.2.forall.2 fun ψ => (k _ n _).trans ?_)
  · simp only [OpenHom.frame_width, SteinbergForms.Frame.translate_width, τ.Λ.ext.width_eq (g.mem n), τ.Λ.ext.width_eq (g.mem m), g.width_eq n, g.width_eq m,
      (𝓜.sym φ).width_eq m, h.scale, one_mul]
  · simp only [OpenHom.frame_sites, SteinbergForms.Frame.translate_sites, τ.Λ.ext.sites_eq (g.mem n), τ.Λ.ext.sites_eq (g.mem m), g.sites_eq n, g.sites_eq m,
      (𝓜.sym φ).sites_eq m]
  rw [← 𝓜.act_K _ (𝓜.v.subset m)]
  refine (h.act _).trans ?_
  rw [← k T m, τ.Λ.v.act_K _ (mem m), SteinbergForms.Frame.K_smul, ← push_app h.scale h.aut]; rfl

variable {J : Type} {φ : J → 𝔰.Sym} {t : J → 𝔾} {e : 𝔾 → ℝ} {r : ℕ} {c : (Fin r ⊕ Fin r ≃ Fin r ⊕ Fin r) → ℝ}

variable (X e c) in
def Adically : Prop := ∀ {N : Lin} [Tensor N] [Complete N] [IsRich N] {P : Type} [MulAction 𝔾 P] {V : SteinbergForms.Variety N 𝔾 P} [V.Smooth] (a : X.Ext V),
  SteinbergRankThree.Picard.Adic a.emb → V.ground.Obeys e c

variable {τ} (apt : IsApt C X) (moves : ∀ i, Moves τ (φ i) (t i)) (int : Integrable e) (h : Adically X e c)
include apt moves int h

theorem twisted_of_adic {N : Lin} [Tensor N] [Complete N] [IsRich N] {j : SitedFieldEmbedding 𝔊.K N} (adic : SteinbergRankThree.Picard.Adic j) :
    Twisted (F := 𝓜.v.toGround) τ.hom ((𝔰.const.transfer ((j.upow _).comp τ.const)).restrict 𝓜.const_eq.le) (fun i => (𝓜.sym (φ i)).frame) t e c := by
  have := Smooth.of_scalars apt.scalars
  obtain ⟨_, g, eq, ker⟩ := exists_into τ
  obtain ⟨V, a, a₁, -, a₂, a₃, -⟩ := X.full.exists_map j
  obtain ⟨W, b, b₁, -, b₂, b₃, -⟩ := τ.Λ.L.full.exists_map (j.upow _)
  have v := (a.target_like a₃.le).trans X.full_like
  have w := ((b.target_like b₃.le).trans (full_like _)).trans τ.Λ.limitOf.like
  have := Like.smooth v
  replace adic : SteinbergRankThree.Picard.Adic a.emb := a₁ ▸ adic
  replace adic : V.ground.AlwaysObeys e c := Ground.alwaysObeys_of_powers int fun _ W _ _ b =>
    h (W.ext.comp (a.comp (.ofFull X))) (adic.flat (τ := W.ext.emb) (W.emb_eq ▸ .diagonal _)) _ _ (b.mono (Ground.le_ground _) le_rfl)
  refine ⟨_, _, W, g.comp b fun m => ?_, Like.smooth w, alwaysObeys_of_limits (𝒰 := hyperfilter ℕ) (W := W) adic int Model.ratio_pos (Like.smooth w)
    (w.bound_eq.trans v.bound_eq.symm) (w.nhd_eq.trans v.nhd_eq.symm) (b.ground ((Ext.ofFull _).ground (ground _))) ?_,
    fun i T m => ⟨(𝓜.sym _).mem m, (congrArg b.frame ((moves i).frame_eq ker m)).trans (b.frame_translate (g.mem m) _)⟩⟩
  · obtain ⟨A, rfl⟩ := 𝔰.const.range_apply.1 (𝓜.const_eq.le m)
    rw [eq, b₁]; exact 𝔰.const.transfer_apply ((j.upow _).comp τ.const) (X := A)
  rintro _ ⟨_, ⟨U, m, rfl⟩, rfl⟩
  obtain ⟨T, m, l⟩ := τ.Λ.limits.le m
  refine ⟨_, fun i => a.mem (m i), ?_⟩
  rw [a₂, b₂]; exact l.isLim_map_ultrapower j

theorem exists_twisted (T : Legs.Tower C.N) : ∃ (N : Lin) (_ : Tensor N) (_ : Complete N) (_ : IsRich N) (i : SitedFieldEmbedding T.K N),
    Twisted (F := 𝓜.v.toGround) τ.hom (i.compPartialFieldEmb (Descent.atLegs 𝓜 T.legs)) (fun i => (𝓜.sym (φ i)).frame) t e c := by
  obtain ⟨𝔊', ⟨j⟩, ⟨k⟩⟩ := apt.joinable T.absolute
  have aut (s) : (𝔰.functions.scaling (𝔰.Fr s)).aut = .refl _ := DFunLike.ext _ _ (𝔰.functions.aut_Fr s)
  have comm (s i T) (m : T ∈ 𝓜.v.frames) := (sym_mul m (φ i) (𝔰.Fr s)).trans
    ((congrArg (fun x => (𝓜.sym x).frame T) (𝔰.functions.Fr_comm s (φ i)).symm).trans (sym_mul m (𝔰.Fr s) (φ i)).symm)
  obtain ⟨i, eq⟩ := exists_tower_emb T (j := k.emb) (ξ := 𝔊'.leg C.N) ⟨𝔊'.keepsRanks_leg_farTests (j.keepsRanks apt.keeps),
    fun _ _ _ n => (𝔊'.leg_neutral _ n).trans (k.emb_base n).symm⟩ (Model.tendsto_leg τ.γ) ((tendsto_real_remote _).comp Model.tendsto_log)
  have adic := Absolute.Valued.adic_of_valued j.isScalingEmbedding₂
  refine ⟨_, _, _, _, i, (((twisted_of_adic apt moves int h adic).limit int (hyperfilter ℕ) (fun n => 𝓜.sym (𝔰.Fr ![.log (n + 1), 0])) (fun _ => aut _)
    fun _ => comm _).limit int (hyperfilter ℕ) (fun n => 𝓜.sym (𝔰.Fr ![0, .log (n + 1)])) (fun _ => aut _) fun _ => comm _).congr fun m => ?_⟩
  obtain ⟨A, rfl⟩ := 𝔰.const.range_apply.1 (𝓜.const_eq.le m)
  have sym (φ) (A : E.Sub Unit) : (𝓜.sym φ).emb (𝔰.const A) = 𝔰.const (𝔰.base φ.1.1 A) :=
    (𝓜.sym_emb φ (𝓜.const_eq.ge (𝔰.const.range_self A))).trans (𝔰.act_const ..)
  rw [SitedFieldEmbedding.compPartialFieldEmb_apply, Descent.atLegs_const, eq]
  refine congrArg (ulim (ι := Unit) _) (funext fun b => congrArg (ulim (ι := Unit) _) (funext fun a => ?_))
  simp only [PartialFieldEmb.comp_apply]
  have (B : (LegField C.N).Sub Unit) : HasLim fun i : ℕ => 𝔊.leg C.N (Legs.germ B (τ.γ * C.Z.real (.log (i + 1)))) :=
    HasLim.of_imp (ι := Unit) (K := fun _ => O.L) (fun i : ℕ => Legs.germ B (τ.γ * C.Z.real (.log (i + 1)))) fun _ _ => (𝔊.leg C.N).on (Legs.germ_mem ..)
  rw [sym, sym]
  refine (𝔰.const.transfer_apply ((j.emb.upow _).comp τ.const)).trans ?_
  rw [SitedFieldEmbedding.comp_apply, τ.reduces _ _ (fun _ => Legs.germ_mem ..) (Legs.tends_germ _ (Model.tendsto_leg _))]
  simp [𝔰.incl_base, show ∀ B : O.L.Sub Unit, j.emb (𝔊.leg C.N B) = 𝔊'.leg C.N B from fun _ => j.map_hat _]

end SteinbergForms.Definite.Wang.FrameExtension
