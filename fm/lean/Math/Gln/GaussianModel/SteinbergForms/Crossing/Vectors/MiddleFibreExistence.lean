import Gln.GaussianModel.SteinbergForms.Crossing.Vectors.NullSetChange
import Gln.GaussianModel.SteinbergForms.Crossing.Fibres.WidthPullback

noncomputable section
namespace SteinbergForms.Canonical.FilledFibreOverMultiple
open GaussianFoundations GaussianFoundations.Galois Maass RankTwoForms Filter Topology SteinbergForms.Filling Crossing Crossing.Fibres

variable [Datum] [SteinbergRankThree.Datum] {O : SteinbergRankThree.Origin} [Sheaves O.L] [Places O.L] {C : TrueCover O} [C.Large] {E E' Fn : Lin} [Tensor E] [Complete E] [IsRich E] [Tensor E']
  [Complete E'] [IsRich E'] [Tensor Fn] [Complete Fn] [IsRich Fn] {𝔰 : Scope C E} {Φ : Type} [Group Φ] [TopologicalSpace Φ] {𝓕 : Functions 𝔾c Φ E' Fn} {𝓜₀ : SteinbergForms.Model 𝔰}
  {𝓜 : 𝓕.Framed} [𝓜.S.Generating] [𝓜.S.Smooth] {e : 𝔾c → ℝ} {B : SteinbergForms.Descent.Basis 𝓜₀ e} {X : Base 𝓜₀ 𝓜 B.toTower} {q : Quot C} {S : O.Stretch} {𝒲 : Ultrafilter ℕ} {𝔊 : GroundField S 𝒲}
  {G : AtPrime B.toTower q 𝔊} {γ : C.Z} {z : (Full D)ˣ} {j : ℕ} {𝔪 : 𝔰.Marks} (A : FilledFibreOverMultiple X G γ z j 𝔪) {W : Crossing.Spread B 𝓜}

theorem gridded : Gridded B A.whole := by
  obtain ⟨b, g, eq⟩ := (A.b.twist (g := 1) (map_one _)).exists_grid
  have emb (r) {ι : Type} [Finite ι] (Y : B.K.Sub ι) : g.emb r Y = g.fibre r (A.b.emb Y) := by simp [eq]
  have const {ι : Type} [Finite ι] (Y : B.K₁.Sub ι) : A.whole (B.second.const Y) = A.P.diag (G.j (B.first.act γ Y)) :=
    (congrArg (A.b.emb ·) (B.second.act_const ..)).trans (A.b.const Y)
  have same (r) {ι : Type} [Finite ι] (Y : B.K₁.Sub ι) : g.fibre r (A.whole (B.second.const Y)) = g.fibre 0 (A.whole (B.second.const Y)) := by rw [const, g.ground, g.ground]
  have scalars (r) : (g.fibre r).comp (A.whole.comp B.scalars) = (g.fibre 0).comp (A.whole.comp B.scalars) := SitedFieldEmbedding.ext fun _ _ _ => same ..
  refine ⟨_, Model.exists_copies B (c := A.whole.comp B.scalars) (fun θ p _ _ _ _ f Y => ?_) g.scales scalars ?_ (fun r => ?_) ⟨same, fun n => ?_, ?_, fun r _ _ Y U z m u => ?_⟩⟩
  · simp only [SitedFieldEmbedding.comp_apply, B.first.act_const] at const ⊢
    rw [const, B.first.act_const, (A.P.V.isScalingEmbedding₂ one_pos).test_eq _ _ p, mul_one]; exact G.trivialValuation p f Y
  · have h : Reduction.Valuation.HasConstants A.whole.toPoint B.scalars.range := ⟨B.scalars.rich_range, fun _ => B.top_le_fieldPart_scalars trivial,
      fun _ _ _ _ _ _ => (A.whole.rk_eq _).ge.trans_eq (congrArg rk (Hom.map_sup ..))⟩
    rintro _ _ _ ⟨Y, -, rfl⟩
    exact auxiliaryOperator_mono (h.emb.range_le.2 (by rintro _ _ _ ⟨Y, -, rfl⟩; exact ⟨Y, trivial, rfl⟩)) (h.value_mem_overfield Y)
  · let F := (Absolute.Flat.slowField ((g.fibre r).comp (A.whole.comp B.scalars)).range).preimage ((g.fibre r).comp A.whole)
    have slow (ξ : PartialFieldEmb C.N.field B.K) (e : ∀ {ι : Type} [Finite ι] {Y : O.L.Sub ι}, Neutral Y → ξ Y = B.scalars (B.first.base Y)) (ι : Type) [Finite ι] (Y : O.L.Sub ι)
        (m : C.N.field Y) : F (ξ Y) := Absolute.Flat.slowField_point (k := ((g.fibre r).comp (A.whole.comp B.scalars)).range)
      (x := (((g.fibre r).comp A.whole).compPartialFieldEmb ξ).toPPoint) (σ := ((g.fibre r).comp (A.whole.comp B.scalars)).compPartialFieldEmb B.first.base)
        ⟨C.N.act.constants_le, fun n => congrArg ((g.fibre r).comp A.whole ·) (e n)⟩ (PartialFieldEmb.range_le _ |>.2 fun _ _ Y _ => ⟨B.first.base Y, trivial, rfl⟩) m
    have fst : ⊤ ≤ F.preimage B.second.const := B.first.generate.ge.trans (sup_le (by rintro _ _ _ ⟨Y, -, rfl⟩; exact Absolute.Flat.le_slowField ⟨Y, trivial, rfl⟩)
      (B.first.old.range_le.2 (slow (B.second.const.compPartialFieldEmb B.first.old) (congrArg (B.second.const ·) <| B.first.eq_const_base ·))))
    have all : ⊤ ≤ F := B.second.generate.ge.trans (sup_le (by rintro _ _ _ ⟨Y, -, rfl⟩; exact fst trivial)
      (B.second.old.range_le.2 (slow _ fun n => by rw [B.second.eq_const_base n]; exact congrArg (B.second.const ·) (by simpa only [B.point n] using B.first.eq_const_base n))))
    rintro _ _ _ ⟨Y, -, rfl⟩
    rw [← scalars r]; exact all (X := Y) trivial
  · exact congrArg (g.fibre 0 <| A.whole <| B.second.const ·) (B.first.eq_const_base n)
  · exact SteinbergForms.Legs.genericOver_of_emb B.first (((g.fibre 0).comp A.whole).comp B.second.const) fun _ _ _ _ => rfl
  have t (z) := g.generic r (C.N.act.mem z m) (Y := U) (by
    refine (show ⨆ i < r, (((g.fibre i).comp A.whole).compPartialFieldEmb B.legs.snd).range ≤ _ from le_sup_of_le_right (iSup₂_mono fun i _ => le_sup_of_le_right ?_)) u
    exact PartialFieldEmb.range_le _ |>.2 fun _ _ _ _ => ⟨_, trivial, emb ..⟩)
  have k (z) := tendsto_nhds_unique (t z) (((t 1).comp (tendsto_mul_remote z 1)).congr fun w => by
    simp only [Function.comp, mul_one, C.N.act.one_apply m, C.N.act.mul_apply z w m])
  simp only [SitedFieldEmbedding.compPartialFieldEmb_apply, emb] at k
  have e {Y : O.L.Sub _} (m) := congrArg (fun Z => rk (g.fibre r (A.b.emb Z) ⊓ U)) (B.second.act_original ((γ * G.z * γ⁻¹) ^ j) (X := Y) m)
  exact (e (C.N.act.mem z m)).trans (.trans (by rw [← C.N.act.mul_apply _ _ m]; exact (k _).trans (k _).symm) (e m).symm)

theorem slowKernels {u} (φ : Cover.ToModel A.Y.toric 𝓜 u) (s : Φ) (h : ∀ y, (φ.pt y).emb = (A.map y).comp (𝓕.act s)) : Local.Slow.Kernels (Y := A.Y) φ :=
  Local.Slow.kernels _ fun F m ψ => by
    obtain ⟨F, k, rfl⟩ := X.ext.frames_eq.le m
    have e (w) : X.L.proj s * A.σ⁻¹ * 𝔰.Fr w * A.σ = 𝔰.Fr w * X.L.proj s := by
      rw [← show 𝔰.Fr w * (X.L.proj s * A.σ⁻¹) = _ * 𝔰.Fr w from 𝔰.functions.Fr_comm w _]; simp [mul_assoc]
    have := A.input.slow A.dense A.cheap (𝔰.act (X.L.proj s * A.σ⁻¹) (F.K 𝓜₀.v.pt ψ))
    simp only [SitedFieldEmbedding.comp_apply, ← Action.mul_apply, ← mul_assoc, e] at this
    simp only [h, SitedFieldEmbedding.comp_apply, ← X.ext.pt_generic, X.ext.K_eq k, ← X.ext.emb_act, X.ext.Fr_eq, X.L.proj_Fr]
    simpa only [Action.mul_apply] using! this

def middle [HasRationals A.P.V.K] (u : W.u = X.u) (tubular : Cover.Points.Tubular A.Y {0, 1})
    (atom : ∀ u (φ : Cover.ToModel A.Y.toric 𝓜 u), Continuous φ.act → Local.Slow.Kernels (Y := A.Y) φ → Filling.FilledFibreOverMultiple.HasAtom φ := by
      exact fun _ => SteinbergForms.Filling.FilledFibreOverMultiple.hasAtom _) : W.Middle A.Y :=
  letI f : Canonical.Mapping 𝓜 A.Y.toric _ := ⟨A.toModel, A.point, A.input.ergodic, A.flags, A.exists_pulls.choose_spec, A.wide⟩
  { f, tubular, whole := A.whole, const := u ▸ A.emb_eq, grid := A.gridded, dense := X.dense
    act w := congrArg Full.toGc (G.c.𝔭.removed.sl.injective (by
      have := G.c.𝔭.sl.apply_symm_apply (Cover.Points.flip w)
      exact (G.c.sl_lift w).trans (Prod.ext (congrArg Prod.fst this).symm (funext fun _ => (congrArg Prod.snd this).symm))))
    atom φ s c h := atom _ φ c (A.slowKernels φ s fun y => A.emb_toModel y ▸ h y)
    separates := by
      have a := atom _ A.toModel Filling.FilledFibreOverMultiple.continuous_toModel (A.slowKernels _ 1 fun y => by rw [A.emb_toModel]; ext1; simp)
      obtain ⟨c, D, i, good, points, e, -⟩ := A.gridded
      exact fun {_} => A.separates tubular a (f.lined X.dense rfl (a _) good points (by
        change A.emb.range ≤ D; rw [show A.emb = A.whole.comp X.u from A.emb_eq, ← e]; rintro _ _ _ ⟨Y, -, rfl⟩; exact D.incl_mem _)) }

@[simp] theorem map_middle [HasRationals A.P.V.K] (u : W.u = X.u) (t) {a} : (A.middle u t a).f.map = A.map := funext A.emb_toModel

end SteinbergForms.Canonical.FilledFibreOverMultiple
