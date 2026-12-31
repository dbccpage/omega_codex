import Gln.GaussianModel.SteinbergForms.Canonical.LimitComparison.Defs
import Gln.GaussianModel.SteinbergForms.Canonical.CoveringMap.WidthPullback
import Gln.GaussianModel.SteinbergForms.Canonical.CoveringMap.ChowWeights

noncomputable section
namespace SteinbergForms
open GaussianFoundations GaussianFoundations.Galois Maass RankTwoForms Filter Topology Filling Cover Sections Canonical
variable [SteinbergRankThree.Datum] {n : ℕ} [n.AtLeastTwo] {G : DimGroup} {Φ Γ : Type} [Group Φ] [TopologicalSpace Φ] [Group Γ] {E Fn K : Lin} [Tensor E] [Complete E] [Tensor Fn]
  [Complete Fn] [Tensor K] [ValuedField K] {𝓕 : Functions G Φ E Fn} {𝓜 : 𝓕.Framed} {Y : Fibre n K} {T : Y.Toric Γ} {j : SitedFieldEmbedding E K} {W W' : Width →L[ℝ] Width}

theorem Cover.Framed.le_of_kernels {P Q : Type} [MulAction G P] [MulAction G Q] {V : Variety K G P} {V' : Variety K G Q} {pt pt' N N'} (F : Framed Y V pt)
    (F' : Framed Y V' pt') (a : ∀ w, F.width (W w) = w) (b : ∀ w, F'.width (W' w) = w) (m : N ∈ V.frames) (m' : N' ∈ V'.frames) (d : Disjoint Y.sites N.sites)
    (d' : Disjoint Y.sites N'.sites) (space : N.space = N'.space) (h : ∃ᶠ ψ in G.thin ×ˢ G.thin, ∀ y, N.K (pt y) ψ.1 = N'.K (pt' y) ψ.2) : W N.width ≤ W' N'.width := by
  have lim (W : Width →L[ℝ] Width) (w) (c : ℝ) : Tendsto (fun ψ : Cell G => W (w + c • ψ.peak)) G.thin (𝓝 (W w)) :=
    ((by fun_prop : Continuous fun x => W (w + c • x)).tendsto' 0 _ (by simp)).comp Cell.tendsto_peak_thin
  refine le_of_tendsto_of_tendsto_of_frequently ((lim W _ (-V.bound)).comp tendsto_fst) ((lim W' _ V'.bound).comp tendsto_snd)
    ((h.and_eventually ((V.thin_fits m).prod_mk ((V'.thin_fits m').and Cell.thin_ne_zero))).mono fun ψ ⟨e, f, f', ne⟩ => le_of_volume (n := n) ?_)
  filter_upwards [eventually_ge_atTop (W N.width), eventually_ge_atTop (W' N'.width)] with w l l'
  have x := (F.excess_std a (F.algebraic m) d ⟨V.subset_full m, f.small, f.wide⟩ l).1
  have y := (F'.excess_std b (F'.algebraic m') d' ⟨V'.subset_full m', f'.small, f'.wide⟩ l').2
  obtain ⟨o⟩ := Y.gauss.mean.nonempty
  have area : N.unit * ψ.1.area = N'.unit * ψ.2.area := by rw [← V.exc_K f (pt o), ← V'.exc_K f' (pt' o), space, e]
  simp only [mixed, space, e, area] at x y
  simpa [sub_eq_add_neg] using le_of_mul_le_mul_right (x.trans y) (mul_pos Y.unit_pos (mul_pos N'.unit_pos (Cell.area_pos.2 ne)))

theorem Sections.Covering.Pulls.exists_scale {P : Type} [MulAction G P] {S : Variety Fn G P} {v : S.Var} {c : Covering v Y} (h : c.Pulls W) :
    ∃ (σ : Equiv.Perm (Fin 2)) (c : Width), c.Pos ∧ ∀ w, W w = fun k => c k * w (σ k) := h.framed.elim (·.pull_eq)

@[irreducible] def Functions.Point.twist (σ : 𝓕.Point j) (s : Φ) : 𝓕.Point (j.comp (𝓕.base s)) := .of (σ.emb.comp (𝓕.act s)) (by simp)

omit [SteinbergRankThree.Datum] [Complete Fn] [ValuedField K] in
@[simp] theorem Functions.Point.emb_twist (σ : 𝓕.Point j) (s) : (σ.twist s).emb = σ.emb.comp (𝓕.act s) := by rw [twist]; exact emb_of _ (by simp)

namespace Cover.ToModel
variable (φ : ToModel T 𝓜 j) (s : Φ)

@[simps pt] def twist : ToModel T 𝓜 (j.comp (𝓕.base s)) where
  pt y := (φ.pt y).twist s
  act := (𝓕.scaling s).aut.symm.toMonoidHom.comp φ.act
  onto := (𝓕.scaling s).aut.symm.surjective.comp φ.onto
  isMap := ⟨fun X => by simpa using φ.isMap.near (𝓕.act s X), fun b r g => (φ.isMap.move b r g).mono fun _ e => SitedFieldEmbedding.ext fun _ _ X => by
    simp [e, 𝓕.act_translate]; erw [ContinuousMulEquiv.apply_symm_apply]⟩
  scales m ψ := by
    have e (t) (X : Fn.Sub Unit) : 𝓕.act s (𝓕.act (𝓕.Fr t) X) = 𝓕.act (𝓕.Fr t) (𝓕.act s X) := by simp only [← Action.mul_apply, 𝓕.Fr_comm]
    simp only [Functions.Point.emb_twist, SitedFieldEmbedding.comp_apply, e, 𝓜.act_K s m]
    exact φ.scales (𝓜.v.subset ((𝓜.sym s).mem (𝓜.frames_eq.ge m))) _
  kills := φ.kills

end Cover.ToModel

namespace Canonical
variable [𝓜.S.Generating]

variable (𝓜 T W) in
structure Mapping where
  {j : SitedFieldEmbedding E K}
  φ : ToModel T 𝓜 j
  σ : 𝓕.Point j
  ergodic : T.Ergodic
  flags : T.Flags
  pulls : (covering φ ergodic σ).Pulls W
  wide : (covering φ ergodic σ).Wide

namespace Mapping
variable (f : Mapping 𝓜 T W)

abbrev cover := covering f.φ f.ergodic f.σ

abbrev map (y : Y.Pt) : SitedFieldEmbedding Fn K := (f.φ.pt y).emb

theorem map_const {ι : Type} [Finite ι] (y) {X : Fn.Sub ι} (c : 𝓜.v.const X) : f.map y X = f.cover.hom.emb X := 𝓜.agree _ f.σ c

variable [IsRich Fn]

@[simp] theorem emb_onField {ι : Type} [Finite ι] (y) (X : Fn.Sub ι) : f.cover.φ.emb y (onField f.cover.hom X) = f.map y X := by
  refine (congrArg _ ?_).trans (f.φ.emb_mapped f.σ y X)
  exact SitedFieldEmbedding.ext_adjoin ((onField f.cover.hom).after (.id _) fun _ _ _ => 𝓜.field_eq.ge trivial) _ (fun _ => onField_const _)
    (fun ⟨⟨_, m⟩, ψ⟩ => (onField_K _ m ψ).trans (𝓜.frame_K f.σ (𝓜.v.subset m) ..)) (𝓜.field_eq.ge trivial)

omit [IsRich Fn] in
theorem sup_parts {B} (m : B ∈ 𝓜.v.frames) (ψ) {rel} (c : 𝓜.v.const rel) (y) :
    Finset.univ.sup (f.cover.parts B ψ rel · y) = f.map y (B.space ⊓ rel ⊔ B.K 𝓜.v.pt ψ) := by
  rw [show (Finset.univ : Finset (Option Unit)) = {none, some ()} from rfl, Finset.sup_insert, Finset.sup_singleton, Hom.map_sup]
  exact congrArg₂ _ (𝓜.agree f.σ _ (Class.inf _ (𝓜.v.const_space m) c)) (𝓜.frame_K f.σ (𝓜.v.subset m) ..)

theorem exists_weight {I : Type} {K : I → Lin} [∀ i, Tensor (K i)] [∀ i, ValuedField (K i)] {Y : ∀ i, Fibre n (K i)} {T : ∀ i, (Y i).Toric Γ} (f : ∀ i, Mapping 𝓜 (T i) W)
    (X : Fn.Sub Unit) {ε} (p : 0 < ε) : ∃ w > 0, ∀ i, (T i).Spanned w ε ((f i).map · X) :=
  ((eventually_gt_atTop 0).and ((spanning_emb (f · |>.pulls) (𝓜.field_eq.ge (X := X) trivial)).eventually p)).exists.imp fun _ => .imp_right fun h i =>
    Frames.List.Spanned.toric (by simpa only [emb_onField] using h i) (Fibre.Toric.approx_of_spanned ((f i).φ.isMap.near X))

variable [𝓜.S.Smooth] (dim : G.m + 1 = n) (dense : ∃ᶠ x in 𝓜.S.generic, ∃ g : G, g • 𝓜.v.pt = x) (s : Φ)

omit [IsRich Fn] [𝓜.S.Smooth] in
theorem wide_twist (σ) : (covering (f.φ.twist s) f.ergodic σ).Wide := fun k h => f.wide k fun _ m => by
  obtain ⟨X, -, rfl⟩ := (𝓜.field_var f.σ).le m
  have e (y) : ((f.φ.twist s).mapped σ).emb y (σ.emb (𝓕.act s⁻¹ X)) = (f.φ.mapped f.σ).emb y (f.σ.emb X) := by rw [ToModel.emb_mapped, ToModel.emb_mapped]; simp
  have := (id h : ((f.φ.twist s).mapped σ).Collapses k) _ ((𝓜.field_var σ).ge (σ.emb.range_self (𝓕.act s⁻¹ X)))
  simp only [e] at this; exact this

include dim dense in
theorem pulls_twist (σ) : (covering (f.φ.twist s) f.ergodic σ).Pulls (W.comp (.mul ℝ _ (𝓕.scaling s).scale)) := by
  have : (covering (f.φ.twist s) f.ergodic σ).V.Smooth := (𝓜.like σ).smooth
  obtain ⟨W', p⟩ := (covering (f.φ.twist s) f.ergodic σ).exists_pulls f.flags dim rfl (𝓜.dense_inr σ σ dense) (f.wide_twist s σ)
  suffices W.comp (.mul ℝ _ (𝓕.scaling s).scale) = W' from this ▸ p
  obtain ⟨⟨F, a⟩, F', b⟩ := And.intro f.pulls.framed p.framed
  refine ext_wide fun w l => ?_
  obtain ⟨N, m, rfl, d⟩ := 𝓜.S.exists_frame_off (w := w) Y.countable (one_pos.trans_le <| l ·)
  replace d := d.symm
  have k := 𝓜.frames_eq.ge m
  have m' := 𝓜.v.subset ((𝓜.sym s).mem k)
  have d' := ((𝓜.sym s).sites_eq k).symm ▸ d
  have space : (𝓜.frame f.σ ((𝓜.sym s).frame N)).space = (𝓜.frame σ N).space := by
    obtain ⟨X, -, e⟩ := 𝓜.const_eq.le (𝓜.v.const_space k)
    simp only [Functions.Framed.frame_space, ← (𝓜.sym s).map_space k, 𝓜.sym_emb s (𝓜.v.const_space k)]; simp [← e]
  have same (ψ y) : (𝓜.frame f.σ ((𝓜.sym s).frame N)).K (.inr (f.φ.pt y)) ((𝓕.scaling s).app ψ) = (𝓜.frame σ N).K (.inr ((f.φ.twist s).pt y)) ψ := by
    simp [𝓜.frame_K _ m, 𝓜.frame_K _ m', 𝓜.act_K s m]
  have t := (𝓕.scaling s).tendsto_app_thin
  exact (congrArg W ((𝓜.sym s).width_eq k).symm).trans <| (F.le_of_kernels F' a b ⟨_, m', rfl⟩ ⟨_, m, rfl⟩ d' d space ((t.prodMk tendsto_id).frequently (.of_forall same))).antisymm
    (F'.le_of_kernels F b a ⟨_, m, rfl⟩ ⟨_, m', rfl⟩ d d' space.symm ((tendsto_id.prodMk t).frequently (.of_forall (same · · |>.symm))))

abbrev twist : Mapping 𝓜 T (W.comp (.mul ℝ _ (𝓕.scaling s).scale)) :=
  ⟨f.φ.twist s, f.σ.twist s, f.ergodic, f.flags, f.pulls_twist dim dense s _, f.wide_twist s _⟩

end Mapping
end Canonical
end SteinbergForms
