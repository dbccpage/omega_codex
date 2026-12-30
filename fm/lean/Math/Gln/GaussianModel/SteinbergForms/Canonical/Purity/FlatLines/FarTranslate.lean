import Gln.GaussianModel.SteinbergForms.Canonical.Purity.FlatLines.Lines
import Gln.GaussianModel.SteinbergForms.Canonical.Purity.FlatLines.Tiles
import Gln.GaussianModel.SteinbergForms.Canonical.CoveringMap.ChartsOnLimitFibres
import Gln.GaussianModel.SteinbergForms.Cycles.LineBundles
import Gln.GaussianModel.SteinbergForms.Model.AbstractVariety
import Gln.GaussianModel.SteinbergRankThree.Frames.Inclusions.Mixtures
import Gln.GaussianModel.SteinbergRankThree.Frames.Inclusions.Ranks

namespace SteinbergForms.Canonical.Folding.Flats
open GaussianFoundations GaussianFoundations.Galois Maass RankTwoForms ValuedField Lin.Sub Filling Filter Topology PairedFactors Finset

variable {Ω : Lin} [Tensor Ω] [Complete Ω] [IsRich Ω] {G : DimGroup} {P ι κ : Type} [Finite ι] [Finite κ] [MulAction G P] {S : Variety Ω G P} {v : S.Var} {O : Set G}
  {U : Set Site} {B Z : Ω.Sub Unit} {T : SteinbergForms.Frame Ω G P} {ψ χ : Cell G} {w : Width} {b τ η : ℝ}
set_option linter.unusedSectionVars false

variable (v) in
def IsNearlyTwigSubquotient (O : Set G) (U : Set Site) (B : Ω.Sub Unit) (w : Width) (b τ η : ℝ) : Prop := ∃ (T χ d : _) (κ : Type) (_ : Finite κ) (f : Ω.Map Unit κ),
  T ∈ v.frames ∧ S.Fits T χ ∧ (T.sites ⊆ U ∧ On U f.graph ∧ On U B) ∧ v.const f.graph ∧ f.range ≤ T.space.pow κ ∧ exc (f.preimage ((T.K v.pt (χ.lower d)).pow κ)) B ≤ η ∧
    0 < d ∧ χ.supp ⊆ O ∧ T.width + S.bound • χ.peak ≤ w ∧ (∀ i, S.bound * χ.peak i ≤ τ) ∧ Nat.card κ * (T.unit * χ.area) ≤ b

theorem IsNearlyTwigSubquotient.perm (h : IsNearlyTwigSubquotient v O U B w b τ η) (σ : Equiv.Perm Site) : IsNearlyTwigSubquotient v O (σ '' U) (perm σ B) w b τ η := by
  obtain ⟨T, χ, d, κ, _, f, m, fit, ⟨s, o, oB⟩, c, l, near, rest⟩ := h
  refine ⟨T.move σ, χ, d, κ, ‹_›, (GaussianFoundations.perm σ).onMap f, v.move_mem m σ, ⟨S.move_mem fit.1 σ, fit.2, fit.3⟩, ⟨Set.image_mono s, ?_, On.image oB σ⟩, ?_,
    by simpa using (GaussianFoundations.perm σ).mono l, by rw [← (GaussianFoundations.perm σ).excess_hom_eq] at near; simpa [-Emb.excess_hom_eq] using near, rest⟩ <;> rw [← Hom.map_graph]
  exacts [On.image o σ, v.const.perm_mem σ c]

theorem exists_untranslate [S.Smooth] (swaps : v.const.Swaps v.field) (m : T ∈ v.frames) (fit : S.Fits T χ) (z : χ ≠ 0) (p : 0 < η) (u : G) :
    ∃ f : Ω.Map Unit Unit, v.const f.graph ∧ f.image T.space ≤ T.space ∧ exc (T.space ⊓ f.preimage (T.K v.pt χ)) (T.K v.pt (u • χ)) ≤ η := by
  have pos := mul_pos T.unit_pos (Cell.area_pos.2 z); have := T.rk_pos
  have fit' : S.Fits (T.translate u) χ := ⟨S.translate_mem fit.1 u, fit.2, fit.3⟩
  have a := S.exc_K fit v.pt; have b : exc T.space (T.K v.pt (u • χ)) = T.unit * _ := S.exc_K fit' v.pt
  generalize T.unit * χ.area = r at pos a b
  have into := SteinbergRankThree.into_of_nearIso (ε := η / r / 3) v.rich (SteinbergForms.Twigs.nearIso v (v.translate_mem m u) m rfl (fun _ : Unit => χ) (fun _ => fit')
    (ε := η / 3 / rk T.space) (by positivity)) () (by simp) (by simp) (a ▸ pos) (by simp only [Frame.translate_space, Frame.translate_K, b]; exact le_of_eq (by field_simp))
  obtain ⟨f, c, -, l, d⟩ := into.exists_map v.rich swaps (v.over_pad (v.translate_mem m u) fit' z) (v.over_pad m fit z) (b.trans a.symm) (δ := η / r)
    (by linarith [div_pos p pos]) Set.countable_empty (by simp)
  simp only [Frame.translate_space, Frame.translate_K, b, div_mul_cancel₀ _ pos.ne', inf_eq_right.2 (T.K_le ..)] at d
  exact ⟨f, c, l, (excess_le_dist₂ ..).trans ((dist_comm ..).trans_le d)⟩

theorem Tiled.twiggy [S.Smooth] (h : Tiled O ψ) (swaps : v.const.Swaps v.field) (m : T ∈ v.frames) (cZ : v.const Z) (c : IsCompl T.space Z) (small : O ⊆ S.nhd) (z : ψ ≠ 0)
    (wide : ∀ i, S.bound * ψ.peak i ≤ T.width i ∧ T.width i + S.bound * ψ.peak i ≤ w i ∧ S.bound * ψ.peak i ≤ τ) (p : 0 < η) :
    ∀ᶠ U in Site.large, IsNearlyTwigSubquotient v O U (T.K v.pt ψ ⊔ Z) w (T.unit * ψ.area) τ η := by
  obtain ⟨α, _, u, χ, s, peak, area, cover⟩ := h
  replace peak (i) := mul_le_mul_of_nonneg_left (peak i) (zero_le_one.trans S.one_le_bound)
  have fit : S.Fits T χ := ⟨v.subset m, s.trans small, fun i => (peak i).trans (wide i).1⟩
  obtain ⟨e, pe, le⟩ := exists_pos_mul_lt p (Fintype.card α * 2)
  choose f const image near using fun a => exists_untranslate swaps m fit
    (fun e => by obtain ⟨_, _, k⟩ := Cell.ne_zero.1 z; simpa [e] using cover k) pe (u a)
  obtain ⟨d, pd, low⟩ := (T.eventually_K_lower χ pe).exists_gt
  let F := (Lin.Map.tuple f).comp (projAlong c)
  have range : (projAlong c).image ⊤ = T.space := by simp [image_projAlong]
  have mem (x) : projAlong c x ∈ T.space := range.le (Lin.Map.mem_image.2 ⟨x, trivial, rfl⟩)
  filter_upwards [Site.eventually_subset T.countable, eventually_on F.graph, eventually_on (T.K v.pt ψ ⊔ Z)] with U a b o
  refine ⟨T, χ, d, _, inferInstance, F, m, fit, ⟨a, b, o⟩, (Class.HasMap.tuple const).comp (hasMap_projAlong c (v.const_space m) cZ),
    Lin.Map.image_le_iff.2 fun x _ => Lin.Map.mem_preimage.2 <| Lin.Sub.mem_pow.2 fun a => image a.1 (Lin.Map.mem_image.2 ⟨_, mem x, rfl⟩), ?_, pd, s,
    fun i => (add_le_add le_rfl (peak i)).trans (wide i).2.1, fun i => (peak i).trans (wide i).2.2, by have := T.unit_pos; grw [← area]; simp [mul_left_comm]⟩
  have k := (exc_finsetInf_le_sum₂ univ _ _).trans (sum_le_sum fun a _ => near a)
  replace k := ((projAlong c).excess_preimage_le₄ _ _).trans k
  refine (excess_triangle₄ _ (F.preimage ((T.K v.pt χ).pow _)) _).trans ((add_le_add (F.excess_preimage_le₄ ..) ((excess_mono₃ (fun x h => ?_) fun x h => ?_).trans k)).trans ?_)
  · simpa [F, mem, Lin.Sub.mem_pow, Unique.forall_iff] using! h
  · simpa using add_mem (le_sup_left (b := Z) (T.K_anti v.pt cover ((T.K_finsetSup ..).ge (Lin.Sub.mem_inf.2 ⟨mem x, Lin.Map.mem_preimage.1 h⟩))))
      (le_sup_right (a := T.K v.pt ψ) (sub_projAlong_mem c x))
  grw [excess_pow, excess_le_dist₂, low, ← le]; simp; linarith

variable [SteinbergRankThree.Datum] {n : ℕ} [n.AtLeastTwo]

variable (v) in
structure Shows {K : Lin} [Tensor K] [ValuedField K] {Y : Fibre n K} (X : Target Y) (val : Y.Pt → Galois.Point Ω K) : Prop where
  approx (B : Ω.Sub Unit) : HodgeMetricFramesVote.Approx Y {Y.gauss.mean} (val · B)
  lined : ∀ O ∈ 𝓝 1, ∃ O' ∈ 𝓝 1, ∀ {U B w b τ η}, U.Countable → Disjoint Y.sites U → IsNearlyTwigSubquotient v O' U B w b τ η → Lined X O U (val · B) w b τ η

theorem mean_relImage {K : Lin} [Tensor K] [ValuedField K] {Q : Type} {μ : Weight Q} [μ.IsMean] {val : Q → Galois.Point Ω K}
    (h : ∀ {ι κ : Type} [Finite ι] [Finite κ] (f : GaussianFoundations.Mat ι κ) (B), rk (B.map f) ≤ μ fun y => rk ((val y B).map f)) (R : Ω.Sub (ι ⊕ κ)) (A) :
    (μ fun y => dist ((val y R).relImage (val y A)) (val y (R.relImage A))) ≤ 0 := by
  have e {K : Lin} (R : K.Sub (ι ⊕ κ)) (A) : R.relImage A = (R ⊓ A.prod ⊤).map .snd := by simp [relImage, Lin.Sub.prod, inf_comm]
  have a := h .snd (R ⊓ A.prod ⊤)
  have b := h (.fst + .snd) (R.prod (A.prod ⊤))
  have top (y) : (val y A).prod ⊤ = val y (A.prod (⊤ : Ω.Sub κ)) := by simp
  simp only [e, top]
  generalize A.prod (⊤ : Ω.Sub κ) = A at a b
  simp only [Lax.map_prod, ← Lin.Sub.sup_eq_map] at b
  refine (μ.mono (g := fun y => rk (R ⊔ A) - rk (val y R ⊔ val y A) + (rk ((R ⊓ A).map .snd) - rk ((val y (R ⊓ A)).map .snd))) fun y => ?_).trans
    (by rw [Weight.map_add, Weight.map_sub, Weight.map_sub, mean_const, mean_const]; linarith)
  have key {R A I : K.Sub (ι ⊕ κ)} {B} (i : I ≤ R ⊓ A) (m : I.map .snd ≤ B) : dist ((R ⊓ A).map .snd) B ≤ rk R + rk A - rk (R ⊔ A) - rk I + (rk B - rk (I.map .snd)) := by
    have c := Generate.excess_image_le₂ (.ofMat .snd) (R ⊓ A) (B := I) (Z := B) (by simpa using m)
    have d := excess_mono₃ (le_refl B) (show I.map .snd ≤ (R ⊓ A).map .snd by gcongr)
    rw [Lin.Map.image_ofMat, excess_of_ge₂ i] at c; rw [excess_of_ge₂ m] at d
    rw [dist_eq_excess_add_excess]; linarith [rk_sup_add_inf R A]
  refine (key ((val y).inf_le R A) ((val y).map_le (R ⊓ A) .snd)).trans ?_
  simp only [(val y).rk_eq]; linarith only [rk_sup_add_inf R A]

theorem lined_of_stalk {K : Lin} [Tensor K] [ValuedField K] {Y : Fibre n K} {X : Target Y} {N χ O B d} {f : K.Map Unit κ} (fit : X.V.Fits N χ) (cU : U.Countable)
    (off : Disjoint Y.sites U) (sub : N.sites ⊆ U) (o : On U f.graph) (fam : Fam Y U B) (expr : IsExpr X B) (range : f.range ≤ N.space.pow κ)
    (h : 0 < d ∧ χ.supp ⊆ O ∧ N.width + X.V.bound • χ.peak ≤ w ∧ (∀ i, X.V.bound * χ.peak i ≤ τ) ∧ Nat.card κ * (N.unit * χ.area) ≤ b)
    (near : (Y.gauss.mean fun y => exc (f.preimage ((N.K (X.pt y) (χ.lower d)).pow κ)) (B y)) ≤ η) : Lined X O U B w b τ η := by
  obtain ⟨pos, small, width, peak, rank⟩ := h
  let A (y) := f.preimage ((N.K (X.pt y) (χ.lower d)).pow κ)
  have e (X : K.Sub Unit) : (Lin.Sub.pi fun _ : κ => X).comap (.pull Prod.fst) = X.pow κ := by ext; simp [Lin.Sub.mem_pow]
  have : IsExpr X A := fun _ p => ⟨κ, inferInstance, fun _ => N, fun _ => χ.lower d, f.graph.relSymm.relComp (relOfMat (.pull Prod.fst)).relSymm, fun _ => X.lower fit d, by
    simpa only [relImage_relComp, relImage_relSymm, relPreimage_relOfMat, Stalk.block, e, A, Lin.Map.preimage, dist_self, mean_const] using p.le⟩
  exact ⟨fun y => A y ⊔ B y, {
    L := ![N], χ := ![χ], d, sites := N.sites, E := ⊤, f, countable := cU, fits := by simpa, apart := Subsingleton.pairwise, pos, on := by simp
    fam := .sup (((((X.fam (X.lower fit d) (off.mono_right sub)).mono sub).pow.comap _).inf (.const o off)).map _) fam
    subset := sub, on_f := o, on_E := Class.top _, width_le := by simpa, peak_le := by simpa using peak, rk_le := by simpa
    range_le := by simpa, le y := by simp [A] }, rfl, by simpa, this.sup expr, fun _ => le_sup_right, by simpa only [excess_sup_self₆]⟩

variable {I : Type} {𝒰 : Ultrafilter I} {K : I → Lin} [∀ i, Tensor (K i)] [∀ i, ValuedField (K i)] {M : I → ℝ} {V : ValuedProd 𝒰 K M} {𝒴 : Sequence n V}
  {Ψ : Width →L[ℝ] Width} (c : 𝒴.Coverings v Ψ) {L : 𝒴.Limit} (val : L.Pt → Galois.Point Ω V.K) (j : PartialFieldEmb v.const V.K)

structure Faithful : Prop where
  field : v.field = ⊤
  eq (x) (B : Ω.Sub Unit) : val x B = c.val L x B
  const (x) {ι : Type} [Finite ι] {B : Ω.Sub ι} : v.const B → val x B = j B
  rank {ι κ : Type} [Finite ι] [Finite κ] (f : GaussianFoundations.Mat ι κ) (B) : rk (B.map f) ≤ L.gauss.mean fun y => rk ((val y B).map f)

namespace Faithful
variable {c val j} (h : Faithful c val j)
include h

theorem exists_stalk (m : T ∈ v.frames) (fit : S.Fits T ψ) : ∃ N, (c.maps.target L).V.Fits N ψ ∧ N.width = T.width ∧ N.unit = T.unit ∧ N.sites = T.sites ∧
    N.space = j T.space ∧ ∀ x β, N.K x β = val x (T.K v.pt β) := by
  have mem (i) := (c.map i).var.subset ((c.map i).hom.mem m)
  obtain ⟨N, l, width, unit, sites⟩ := c.maps.exists_isLim L (T := fun i => (c.map i).hom.frame T) (w := T.width) (r := T.unit) T.countable fun i =>
    ⟨(c.map i).V.subset_full (mem i), (c.pulls i).framed.choose.algebraic (mem i), by simpa using (c.map i).hom.width_eq m, by simpa using (c.map i).hom.unit_eq m,
      ((c.map i).hom.sites_eq m).le⟩
  have e (x β) : N.K x β = val x (T.K v.pt β) := (l.K x β).symm.trans <| by
    simp only [h.eq, Sequence.Coverings.val, SteinbergForms.Sections.onField_K _ m, (c.map _).φ.emb_K ((c.map _).φ.generic _) ((c.map _).hom.mem m)]
  obtain ⟨x⟩ := L.gauss.mean.nonempty
  exact ⟨N, ⟨⟨_, l⟩, fit.2, width ▸ fit.3⟩, width, unit, sites, by simpa only [Frame.K_zero, l.space, h.const x (v.const_space m)] using (l.K x 0).trans (e x 0), e⟩

theorem isExpr (B) : IsExpr (c.maps.target L) (val · B) := fun ε p => by
  obtain ⟨k, T, ψ, R, m, r, d⟩ := v.exists_expr_fits (show v.field B from h.field ▸ trivial) univ_mem p
  choose N fit _ _ _ _ e using fun i => h.exists_stalk (m i).1 (m i).2.1
  refine ⟨_, inferInstance, N, ψ, j R, fit, le_trans ?_ (add_le_of_nonpos_of_le (mean_relImage h.rank R (Frame.block T ψ v.pt)) (mean_const L.gauss.mean ε).le)⟩
  rw [← Weight.map_add]; refine Weight.mono _ fun y => ?_
  grw [← d, ← (val y).dist_le B, ← dist_triangle_right, h.const y r]
  simp only [Stalk.block, Frame.block, Lax.map_pi, e]; rfl

set_option maxHeartbeats 400000 in
theorem shows : Shows v (c.maps.target L) val := by
  have approx (B : Ω.Sub Unit) : HodgeMetricFramesVote.Approx L.toFibre {L.gauss.mean} (val · B) := by simpa only [h.eq] using c.approx L (A := B) (h.field ▸ trivial)
  refine ⟨approx, fun O o => ⟨O, o, ?_⟩⟩
  rintro U B w b τ η cU off ⟨T, χ, d, κ, _, f, m, fit, ⟨s, o, oB⟩, const, range, near, rest⟩
  obtain ⟨N, fit, ew, eu, es, space, e⟩ := h.exists_stalk m fit
  have graph := j.toPartialRankEmbedding.graph_onMap (f := f) const
  replace const : v.const.HasMap f := const
  refine lined_of_stalk (d := d) (f := j.onMap f) fit cU off (es.trans_le s) (graph ▸ j.on const o) ⟨(approx B).reads cU off (val · |>.on oB), (val · |>.on oB)⟩ (h.isExpr B)
    ?_ (by rw [ew, eu]; exact rest) (le_trans ?_ (add_le_of_nonpos_of_le (mean_relImage h.rank f.graph.relSymm ((T.K v.pt (χ.lower d)).pow κ)) (mean_const L.gauss.mean η).le))
  · simpa [space, v.const_space m, const] using j.mono (const.image (Class.top _)) (Class.pow _ (v.const_space m)) range
  rw [← Weight.map_add]; refine Weight.mono _ fun y => ?_
  grw [← near, ← (val y).excess_spec_le, ← excess_le_dist₂, h.const y (B := f.graph.relSymm) (Class.relSymm _ const), j.map_relSymm const, ← graph]
  simp only [relImage_relSymm, Lax.map_pow, e, Lin.Map.preimage]; with_reducible exact excess_triangle₄ _ _ _

end SteinbergForms.Canonical.Folding.Flats.Faithful
