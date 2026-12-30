import Gln.GaussianModel.SteinbergForms.AbsoluteConstants.FlatFields.ValuedApproximation
import Gln.GaussianModel.RankTwo.Foundations.ValuedLimits.Main
import Gln.GaussianModel.RankTwo.Foundations.ValuedLimits.Ultrapower
import Gln.GaussianModel.RankTwo.SecondReduction.Eigenvalues.PointExtension

noncomputable section

namespace SteinbergForms.Lifting.Field
open GaussianFoundations GaussianFoundations.Galois Maass RankTwoForms ValuedField Filter Topology SteinbergForms.Absolute

variable {k E E' K K' : Lin} [Tensor k] [Tensor E] [Complete E] [Tensor E'] [Complete E'] [Tensor K] [ValuedField K] [Tensor K'] [ValuedField K']

abbrev Limits (f : SitedFieldEmbedding E K) := ValuedLimit (hyperfilter ℕ) (fun _ => E) fun _ θ _ _ _ _ m X => test θ m (f X)

theorem rank_map_eq_of_test_eq {ι κ : Type} [Finite ι] [Finite κ] {m : Mat ι κ} {X : K.Sub ι} {Y : K'.Sub ι} (h : ∀ θ > 0, test θ m X = test θ m Y) : rk (X.map m) = rk (Y.map m) :=
  tendsto_nhds_unique_of_eventuallyEq (tendsto_test_atTop ..) (tendsto_test_atTop ..) ((eventually_gt_atTop 0).mono h)

theorem exists_embedding_of_test_eq (f : SitedFieldEmbedding E K) (x : Point E K') (h : ∀ {ι κ : Type} [Finite ι] [Finite κ] (m : Mat ι κ) X, ∀ θ > 0, test θ m (x X) = test θ m (f X)) :
    ∃ u : SitedFieldEmbedding E K', ∀ {ι : Type} [Finite ι] (X : E.Sub ι), u X = x X :=
  ⟨x.toSitedFieldEmbedding fun _ _ X Y => by rw [Lin.Sub.sup_eq_map, Lin.Sub.sup_eq_map, ← Lax.map_prod, rank_map_eq_of_test_eq (h _ _), ← Hom.map_map, Emb.rk_eq], fun _ => rfl⟩

namespace Limits
variable {f : SitedFieldEmbedding E K} {f' : SitedFieldEmbedding E' K'} (V : Limits f) (V' : Limits f')

theorem exists_diag : ∃ d : SitedFieldEmbedding E V.K, (∀ {ι : Type} [Finite ι] (X : E.Sub ι), d X = V.lim fun _ => X) ∧
    ∀ {ι κ : Type} [Finite ι] [Finite κ] (m : Mat ι κ) X, ∀ θ > 0, test θ m (d X) = test θ m (f X) := by
  have h {ι κ : Type} [Finite ι] [Finite κ] (m : Mat ι κ) X θ (p : θ > 0) := tendsto_nhds_unique (V.tendsto_test m (fun _ => X) p) tendsto_const_nhds
  obtain ⟨d, e⟩ := exists_embedding_of_test_eq f (V.point.comp (udiag _ E).toPoint) h
  exact ⟨d, e, fun m X => e X ▸ h m X⟩

theorem exists_map (σ : SitedFieldEmbedding E E') (h : ∀ {ι κ : Type} [Finite ι] [Finite κ] (m : Mat ι κ) X, ∀ θ > 0, test θ m (f' (σ X)) = test θ m (f X)) :
    ∃ u : SitedFieldEmbedding V.K V'.K, IsScalingEmbedding u 1 ∧ ∀ {ι : Type} [Finite ι] (X : ℕ → E.Sub ι), u (V.lim X) = V'.lim fun i => σ (X i) := by
  let y := V'.point.comp (SitedFieldEmbedding.uprod _ fun _ => σ).toPoint
  have e {ι : Type} [Finite ι] (X : ℕ → E.Sub ι) : y (ulim _ X) = V'.lim fun i => σ (X i) := congrArg (V'.point ·) (by simp)
  have k {ι κ : Type} [Finite ι] [Finite κ] (m : Mat ι κ) X θ (p : θ > 0) : test θ m (y X) = test θ m (V.point X) := by
    obtain ⟨X, _, rfl⟩ := exists_ultralimit_eq X
    exact e X ▸ tendsto_nhds_unique ((V'.tendsto_test m _ p).congr fun _ => h m _ θ p) (V.tendsto_test m X p)
  obtain ⟨z, eq⟩ := exists_point_factor V.point y V.surjective fun _ _ _ _ m X => (rank_map_eq_of_test_eq (k m X)).le
  replace k {ι κ : Type} [Finite ι] [Finite κ] (m : Mat ι κ) X θ (p : θ > 0) : test θ m (z X) = test θ m X := by obtain ⟨X, rfl⟩ := V.surjective X; rw [eq, k m X θ p]
  obtain ⟨u, q⟩ := exists_embedding_of_test_eq (.id _) z k
  exact ⟨u, ⟨one_pos, fun m X p => by rw [q, k m X _ p, mul_one]⟩, fun X => (q _).trans ((eq _).trans (e X))⟩

end Limits

theorem exists_onMap {K : Lin} [Tensor K] (f : SitedFieldEmbedding E K) {ι κ : Type} [Finite ι] [Finite κ] {a : K.Map ι κ} : f.range a.graph → ∃ b, f.onMap b = a := fun ⟨X, _, e⟩ =>
  ⟨.ofGraph X (f.eq_iff.1 (by simp [show f X = _ from e])) (f.eq_iff.1 (by simp [show f X = _ from e])), Lin.Map.graph_injective (by rw [← Hom.map_graph, Lin.Map.graph_ofGraph]; exact e)⟩

variable [Complete k] [IsRich k]

structure Tame (c : SitedFieldEmbedding k E) (f : SitedFieldEmbedding E K) : Prop where
  trivialValuation : IsTrivialValuationOn (f.comp c)
  imitable : Imitable (f.comp c) f.range
  old {ι : Type} [Finite ι] (X : E.Sub ι) : old c.range X
  scalar (s : ℝ) : f.range (scalarMap s : K.Map Unit Unit).graph

theorem Limits.of_prevaluation {f : SitedFieldEmbedding E K} (v : Prevaluation E) (h : ∀ {ι κ : Type} [Finite ι] [Finite κ] (m : Mat ι κ) X, ∀ θ > 0, v.test θ m X = test θ m (f X)) :
    Nonempty (Limits f) :=
  let ⟨V, _⟩ := ValuedLimit.exists_of_prevaluations (hyperfilter ℕ) (fun _ => E) (θ := 1) (fun _ => v) (by simp)
  ⟨V.K, V.point, V.surjective, fun m X _ _ p => by simpa [h m _ _ p] using V.tendsto_test m X p⟩

instance : Nonempty (Limits (.id K)) := Limits.of_prevaluation (.of K) fun _ _ _ p => Prevaluation.test_of _ _ p

namespace Tame
variable {c : SitedFieldEmbedding k E} {f : SitedFieldEmbedding E K} (t : Tame c f)
include t

open Maass.Adic Maass.Reduction.ValuationRanks.Valuations in
theorem nonempty : Nonempty (Limits f) := by
  let v := Prevaluation.of K
  let φ := RankTwoForms.Eigen.mapScalars f
  have val x : (Scalars.val (φ x)).graph = f (Scalars.val x).graph := by simp [φ, RankTwoForms.Eigen.val_mapScalars]
  have ex s : ∃ x, φ x = v.power s := by
    obtain ⟨a, e⟩ := exists_onMap f (t.scalar s)
    exact ⟨⟨a, f.on_iff.1 (by simp [e])⟩, Subtype.ext e⟩
  choose x e using ex
  have poles' y : pol (v.point.comp f.toPoint).toSpec (Scalars.val y) = pol v.point.toSpec (Scalars.val (φ y)) := by rw [pol, pol, val]; rfl
  refine Limits.of_prevaluation ⟨v.Ω, v.point.comp f.toPoint, c.range, ⟨c.rich_range, t.old, ?_⟩, x, fun s z => v.ne_zero s (by simp [← e, z]),
    fun s t => by simpa [poles', e] using v.mul_le s t, fun s t => by simpa [poles', e] using v.le_mul s t, fun p => .trans (by rw [← e, val]; rfl) (v.zero p)⟩
      fun m X θ p => .trans (intervalIntegral.integral_congr fun s _ => ?_) (Prevaluation.test_of _ _ p)
  · rintro ι _ _ _ ⟨X, -, rfl⟩ ⟨Y, -, rfl⟩
    have := red_map_of_test (θ := 1) (f := .fst + .snd) (X := f.comp c (X.prod Y)) (by rw [t.trivialValuation one_pos, ← Hom.map_map, Emb.rk_eq])
    simp only [Lax.map_prod, ← Lin.Sub.sup_eq_map] at this
    exact ((congrArg rk this).symm.trans ((red.rk_eq _).trans ((congrArg rk (f.map_sup ..)).symm.trans (f.rk_eq _)))).ge
  refine congrArg (fun X => rk (poles v.point.toSpec X)) (?_ : f _ = _)
  simp [v, ← e, ← map_inv₀, smul_def, Maass.Reduction.ValuationRanks.Valuations.onMap_diag, φ, RankTwoForms.Eigen.val_mapScalars]

theorem flat (V : Limits f) {d : SitedFieldEmbedding E V.K} (e : ∀ {ι : Type} [Finite ι] (X : E.Sub ι), d X = V.lim fun _ => X) : ValuedFlat (d.comp c) ⊤ := by
  obtain ⟨W⟩ : Nonempty (Limits (.id K)) := inferInstance
  obtain ⟨u, s, q⟩ := V.exists_map W f fun _ _ _ _ => rfl
  refine ((Imitable.limit (j := u.comp (d.comp c)) (C := u.range) (fun _ => t.imitable) W.point (c := 1) (by simp) (fun _ p _ _ _ _ m X _ => by simpa using W.tendsto_test m X p)
    (fun _ _ X => ⟨u.range_self _, ((congrArg (u ·) (e _)).trans (q _)).symm⟩) ?_).comap u one_pos (fun _ p _ _ _ _ m X => by simpa using s.test_eq m X p)
      (fun _ _ _ => ⟨trivial, rfl⟩) fun _ _ _ _ => u.range_self _).flat
  rintro ι _ _ ⟨X, -, rfl⟩
  obtain ⟨X, _, rfl⟩ := V.exists_lim X
  exact ⟨_, ⟨_, inferInstance, fun i => f.range_self (X i), rfl⟩, (q X).symm⟩

end Tame
end SteinbergForms.Lifting.Field
