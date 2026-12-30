import Gln.GaussianModel.RankTwo.HybridCorrelationCriterion.EigenvalueCorrelation.IndependentPoints.GenericConstantPoints
import Gln.GaussianModel.RankTwo.HybridCorrelationCriterion.EigenvalueCorrelation.Defs

noncomputable section
namespace RankTwoForms.Hybrid.EigenvalueCorrelation.Copies
open GaussianFoundations GaussianFoundations.Galois Maass SubField

variable {K F E B : Lin} [Tensor K] [Complete K] [Tensor F] [Complete F] [Tensor E] [Complete E] [Tensor B] [Complete B]

theorem independents {k : SubField E} (r : k.Rich) (s : k.Swaps ⊤) {φ : ℕ → SitedFieldEmbedding E B} (same : ∀ i, k ≤ .equalizer (φ 0) (φ i)) {n}
    (view : ∀ j < n, View k φ j) (e : SitedFieldEmbedding K F) (u : SitedFieldEmbedding F E) (l : k ≤ (u.comp e).range) : Nonempty (IndependentCopies e n) := by
  let A₀ := ⨆ i, ((φ i).comp (u.comp e)).range; let A := ⨆ i, ((φ i).comp u).range
  have le : A₀ ≤ A := iSup_mono fun i => (SitedFieldEmbedding.range_le _).2 fun _ _ X => SitedFieldEmbedding.range_self _ (e X)
  have lo : k.image (φ 0) ≤ A₀ := (gc _ _ _).2 (l.trans ((SitedFieldEmbedding.range_le _).2 fun _ _ X => mem_iSup 0 (SitedFieldEmbedding.range_self _ X)))
  have hi : A ≤ old (k.image (φ 0)) := iSup_le fun i => (SitedFieldEmbedding.range_le _).2 fun _ _ X =>
    r.compatible_with_map ((φ i).toPartialFieldEmb ⊤) le_top (fun _ _ c h => ⟨c, h, same i h⟩) trivial (le_baseConstants_of_swaps s trivial)
  have := ((r.image _).hasPackingsAndSwaps_of_le_of_le lo (le.trans hi)).isRich_lin; have := ((r.image _).hasPackingsAndSwaps_of_le_of_le (lo.trans le) hi).isRich_lin
  refine ⟨A₀.lin, A.lin, inclusion le, fun i => ((φ i).comp (u.comp e)).codRestrict A₀ fun _ _ X => mem_iSup i (SitedFieldEmbedding.range_self _ X),
    fun i => ((φ i).comp u).codRestrict A fun _ _ X => mem_iSup i (SitedFieldEmbedding.range_self _ X),
    fun i => SitedFieldEmbedding.ext fun _ _ _ => A.incl.eq_iff.1 (by simp), fun j lt => ?_⟩
  obtain ⟨J, 𝒲, σ, v⟩ := view j lt
  have other {i} (ne : i ≠ j) {ι : Type} [Finite ι] (X : E.Sub ι) : ((u.comp e).upow 𝒲).range (σ (φ i X)) :=
    (SitedFieldEmbedding.range_uprod _).ge (ultrapower_mono l ((v X).2 i ne))
  have low : A₀ ≤ ((u.comp e).upow 𝒲).range.preimage σ := iSup_le fun i => (SitedFieldEmbedding.range_le _).2 fun _ _ X =>
    (eq_or_ne i j).elim (fun h => ⟨udiag _ _ X, trivial, by simp [h, (v _).1]⟩) (other · _)
  have high : A ≤ (u.upow 𝒲).range.preimage σ := iSup_le fun i => (SitedFieldEmbedding.range_le _).2 fun _ _ X =>
    (eq_or_ne i j).elim (fun h => ⟨udiag _ _ X, trivial, by simp [h, (v _).1]⟩) fun ne =>
      have ⟨Y, _, h⟩ := other ne (u X); ⟨e.upow 𝒲 Y, trivial, by simpa [SitedFieldEmbedding.uprod_comp] using h⟩
  obtain ⟨σ₀, h₀⟩ := SitedFieldEmbedding.exists_lift _ (σ.comp A₀.incl) fun _ _ X => low (A₀.incl_mem X)
  obtain ⟨σ₁, h₁⟩ := SitedFieldEmbedding.exists_lift _ (σ.comp A.incl) fun _ _ X => high (A.incl_mem X)
  simp only [SitedFieldEmbedding.uprod_comp, SitedFieldEmbedding.comp_apply] at h₀
  refine ⟨J, 𝒲, σ₀, σ₁, SitedFieldEmbedding.ext fun _ _ _ => (u.upow 𝒲).eq_iff.1 (by simp [h₀, h₁]),
    SitedFieldEmbedding.ext fun _ _ _ => (u.upow 𝒲).eq_iff.1 (by simp [h₁, (v _).1]), fun i _ ne => ?_⟩
  obtain ⟨τ, h⟩ := SitedFieldEmbedding.exists_lift _ (σ.comp ((φ i).comp u)) fun _ _ X => other ne (u X)
  exact ⟨τ, SitedFieldEmbedding.ext fun _ _ X => (u.upow 𝒲).eq_iff.1 (by simpa [h₁, SitedFieldEmbedding.uprod_comp] using (h X).symm)⟩

instance independence : Independence := by
  refine ⟨fun {L K F} _ _ _ _ _ _ _ _ Θ C I 𝒰 _ e u n lo hi => ?_⟩
  have := (Integers.rich (le_refl (Integers.constants L))).isRich_lin
  obtain ⟨B, _, _, β, φ, view, const, -⟩ := Movable.exists_views (movable C) n
  obtain ⟨v, h⟩ := (C.field.incl.upow 𝒰).exists_lift u fun _ _ X => by rw [SitedFieldEmbedding.range_uprod, range_incl]; exact hi (u.range_self X)
  refine independents ((SitedFieldEmbedding.rich_range _).upow 𝒰) (((swaps C).upow 𝒰).mono le_rfl (by simp)) (fun i => ?_) (fun j l => (view j l).upow 𝒰) e v ?_ <;>
    refine (SitedFieldEmbedding.range_uprod _).ge.trans ((SitedFieldEmbedding.range_le _).2 fun _ _ c => ?_) <;> obtain ⟨c, _, rfl⟩ := exists_ultralimit_eq c
  · simp [const]
  · obtain ⟨X, -, x⟩ := lo (uprod_ultralimit (.of_forall fun i => incl_mem _ (c i)))
    exact ⟨X, trivial, (C.field.incl.upow 𝒰).eq_iff.1 (by simpa [h] using x)⟩

end RankTwoForms.Hybrid.EigenvalueCorrelation.Copies
