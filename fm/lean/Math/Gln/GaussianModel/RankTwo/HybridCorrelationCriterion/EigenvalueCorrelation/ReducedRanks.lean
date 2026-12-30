import Gln.GaussianModel.RankTwo.Arithmetic.Assembly.ReducedMeans
import Gln.GaussianModel.RankTwo.Arithmetic.Assembly.Points
import Gln.GaussianModel.MaassForms.RichFields.IteratedUltraproduct

noncomputable section
namespace RankTwoForms.Hybrid.EigenvalueCorrelation
open GaussianFoundations GaussianFoundations.Galois GaussianFoundations.Places Maass Arithmetic.ArithmeticSynthesis Filter Topology

structure Ranks (K : Lin) [Tensor K] where
  val {ι κ : Type} [Finite ι] [Finite κ] : Mat ι κ → K.Sub ι → ℝ → ℝ
  dist_le {ι κ : Type} [Finite ι] [Finite κ] (f : Mat ι κ) (X Y r) : dist (val f X r) (val f Y r) ≤ dist X Y
  abs_le {ι κ : Type} [Finite ι] [Finite κ] (f : Mat ι κ) (X r) : |val f X r| ≤ Nat.card κ
  mono {ι κ : Type} [Finite ι] [Finite κ] (f : Mat ι κ) (X) : Monotone (val f X)

variable {I J ι κ : Type} [Finite ι] [Finite κ] {K K' : I → Lin} [∀ i, Tensor (K i)] [∀ i, Tensor (K' i)] {A B Ω : Lin} [Tensor A] [Tensor B] [Tensor Ω]

def Below (x : Point A B) (y : Point A Ω) : Prop := ∀ ⦃ι κ : Type⦄ [Finite ι] [Finite κ] (f : Mat ι κ) (X : A.Sub ι), rk ((x X).map f) ≤ rk ((y X).map f)

namespace Ranks

theorem ext {m n : Ranks A} (h : ∀ {ι κ : Type} [Finite ι] [Finite κ] (f : Mat ι κ) (X r), m.val f X r = n.val f X r) : m = n := by
  cases m; cases n; congr; ext; apply h

@[simps] def comap (m : Ranks B) (σ : SitedFieldEmbedding A B) : Ranks A where
  val f X := m.val f (σ X)
  dist_le _ _ _ _ := (m.dist_le ..).trans_eq (σ.dist_eq ..)
  abs_le _ _ := m.abs_le _ _
  mono _ _ := m.mono _ _

theorem comap_comap (m : Ranks Ω) (τ : SitedFieldEmbedding B Ω) (σ : SitedFieldEmbedding A B) : (m.comap τ).comap σ = m.comap (τ.comp σ) := rfl

variable (𝒱 : Ultrafilter I) (m : ∀ i, Ranks (K i))

theorem exists_limit : ∃ n : Ranks (FieldUltraproduct 𝒱 K), ∀ {ι κ : Type} [Finite ι] [Finite κ] (f : Mat ι κ) (X) [HasLim X] (r),
    Tendsto (fun i => (m i).val f (X i) r) 𝒱 (𝓝 (n.val f (ulim 𝒱 X) r)) := by
  have (ι κ : Type) [Finite ι] [Finite κ] (f : Mat ι κ) (Y r) : ∃ c, ∀ (X) [HasLim X], ulim 𝒱 X = Y → Tendsto (fun i => (m i).val f (X i) r) 𝒱 (𝓝 c) := by
    obtain ⟨Y, _, rfl⟩ := exists_ultralimit_eq Y
    obtain ⟨c, -, t⟩ := exists_tendsto (𝒰 := 𝒱) (.of_forall fun i => _root_.abs_le.1 ((m i).abs_le f (Y i) r))
    exact ⟨c, fun X _ e => t.congr_dist (squeeze_zero (fun _ => dist_nonneg) (fun i => (m i).dist_le ..) (by simpa only [e, dist_self] using tendsto_dist_ultralimit 𝒱 Y X))⟩
  choose c t using this
  refine ⟨⟨c _ _, fun f X Y r => ?_, fun f X r => ?_, fun f X r s l => ?_⟩, fun f X _ r => t _ _ f _ r X rfl⟩ <;> obtain ⟨X, _, rfl⟩ := exists_ultralimit_eq X
  · obtain ⟨Y, _, rfl⟩ := exists_ultralimit_eq Y
    exact le_of_tendsto_of_tendsto' ((t _ _ f _ r X rfl).dist (t _ _ f _ r Y rfl)) (tendsto_dist_ultralimit ..) fun i => (m i).dist_le ..
  · exact le_of_tendsto' (t _ _ f _ r X rfl).abs fun i => (m i).abs_le ..
  · exact le_of_tendsto_of_tendsto' (t _ _ f _ r X rfl) (t _ _ f _ s X rfl) fun i => (m i).mono _ _ l

def limit : Ranks (FieldUltraproduct 𝒱 K) := (exists_limit 𝒱 m).choose

theorem tendsto (f : Mat ι κ) (X) [HasLim X] (r) : Tendsto (fun i => (m i).val f (X i) r) 𝒱 (𝓝 ((limit 𝒱 m).val f (ulim 𝒱 X) r)) :=
  (exists_limit 𝒱 m).choose_spec ..

theorem comap_uprod (σ : ∀ i, SitedFieldEmbedding (K' i) (K i)) : (limit 𝒱 m).comap (.uprod 𝒱 σ) = limit 𝒱 fun i => (m i).comap (σ i) := ext fun f X r => by
  obtain ⟨X, _, rfl⟩ := exists_ultralimit_eq X
  rw [comap_val, SitedFieldEmbedding.uprod_ultralimit]
  exact tendsto_nhds_unique (tendsto ..) (tendsto 𝒱 (fun i => (m i).comap (σ i)) f X r)

theorem comap_reindex {𝒰 : Ultrafilter J} {u} (t : Tendsto u 𝒰.toFilter 𝒱.toFilter) : (limit 𝒰 fun j => m (u j)).comap (FieldUltraproduct.reindex K t) = limit 𝒱 m :=
  ext fun f X r => by
    obtain ⟨X, _, rfl⟩ := exists_ultralimit_eq X
    have := HasLim.comp X u
    rw [comap_val, FieldUltraproduct.reindex_ultralimit]
    exact tendsto_nhds_unique (tendsto ..) ((tendsto 𝒱 m f X r).comp t)

theorem comap_iterate (𝒳 : I → Ultrafilter J) (m : I × J → Ranks A) :
    (limit 𝒱 fun i => limit (𝒳 i) fun j => m (i, j)).comap (FieldUltraproduct.iterate 𝒱 𝒳 fun _ _ => A) = limit _ m := ext fun f X r => by
  obtain ⟨X, _, rfl⟩ := exists_ultralimit_eq X
  have := HasLim.inner (M := fun _ _ => A) X; have := HasLim.outer (M := fun _ _ => A) 𝒳 X
  rw [comap_val, FieldUltraproduct.iterate_ultralimit]
  exact tendsto_nhds_unique (tendsto_uiter (fun i => tendsto (𝒳 i) (fun j => m (i, j)) f (X ⟨i, ·⟩) r) (tendsto ..)) (tendsto _ m f X r)

theorem comap_flatten [Complete A] (𝒳 : I → Ultrafilter J) (m : I × J → Ranks A) :
    (limit _ m).comap (FieldUltraproduct.flatten 𝒱 𝒳 fun _ _ => A) = limit 𝒱 fun i => limit (𝒳 i) fun j => m (i, j) :=
  ext fun _ _ _ => by simp [← comap_iterate]

def Has (m : Ranks A) (x : Point A B) : Prop := ∀ ⦃ι κ : Type⦄ [Finite ι] [Finite κ] (f : Mat ι κ) (X), Tendsto (m.val f X) atBot (𝓝 (rk ((x X).map f)))

variable {𝒱 m}

theorem Has.comap {m : Ranks B} {x : Point B Ω} (h : m.Has x) (σ : SitedFieldEmbedding A B) : (m.comap σ).Has (x.after σ) := fun _ _ _ _ f X => h f (σ X)

theorem Has.same {m : Ranks A} {x : Point A B} {y : Point A Ω} (h : m.Has x) (k : m.Has y) : HaveEqualRanks x y :=
  fun _ _ _ _ f X => tendsto_nhds_unique (k f X) (h f X)

theorem Has.below {x : ∀ i, Point (K i) (K' i)} {y : Point _ Ω} (k : (limit 𝒱 m).Has y) (h : ∀ i, (m i).Has (x i)) : Below (.uprod 𝒱 x) y := by
  intro _ _ _ _ f X
  obtain ⟨X, _, rfl⟩ := exists_ultralimit_eq X
  rw [Point.uprod_ultralimit, ← ultralimit_map₂]
  exact ge_of_tendsto' (k f _) fun r => le_of_tendsto_of_tendsto' (tendsto_rk_ultralimit ..) (tendsto ..) fun i => ((m i).mono f _).le_of_tendsto (h i f _) r

variable {L : Lin} [World L] [Sheaves L] [Places L]

@[simps] def place (v : L.Place) (a : ℝ) : Ranks L where
  val f X r := meanAt v (r.exp * |a|) f X
  dist_le _ _ _ _ := dist_meanAt ..
  abs_le _ _ _ := abs_meanAt ..
  mono f X _ _ _ := intervalIntegral.integral_mono_on zero_le_one (integrable_rkAt ..) (integrable_rkAt ..) fun _ m => Remote.monotone_rkAt v f X (by have := m.1; gcongr)

theorem has_limit {v a} {x : Point (FieldUltrapower 𝒱 L) Ω} (r : Remote.IsReduction v a (𝓝[>] 0) x) (p : ∀ᶠ i in 𝒱, 0 ≤ a i) :
    (limit 𝒱 fun i => place (v i) (a i)).Has x := fun _ _ _ _ f X => by
  obtain ⟨X, _, rfl⟩ := exists_ultralimit_eq X
  have := tendsto_means r p tendsto_id f X (m := fun q => meanAt (v q.2) (q.1 * a q.2) f (X q.2)) (by simp +contextual)
  rw [Metric.nhds_basis_closedBall.tendsto_right_iff] at this ⊢
  refine fun ε e => (Real.tendsto_exp_atBot_nhdsGT.eventually (eventually_curry_iff.1 (this ε e))).mono fun r h => ?_
  exact Metric.isClosed_closedBall.mem_of_tendsto (tendsto ..) ((h.and p).mono fun i h => by simpa only [place_val, abs_of_nonneg h.2] using h.1)

end Ranks
end RankTwoForms.Hybrid.EigenvalueCorrelation
