import Gln.GaussianModel.RankTwo.HybridCorrelationCriterion.EigenvalueCorrelation.Defs
import Gln.GaussianModel.RankTwo.HybridCorrelationCriterion.EigenvalueCorrelation.LosTheorem.ClosedSubspace
import Gln.GaussianModel.RankTwo.HybridCorrelationCriterion.EigenvalueCorrelation.LosTheorem.SubsheafTerms

noncomputable section
namespace RankTwoForms.Hybrid.EigenvalueCorrelation.LosTheorem
open GaussianFoundations GaussianFoundations.Galois Maass Descent Surf Filter Topology
open scoped RealInnerProductSpace

variable {Ω : Lin} [Tensor Ω] [Complete Ω] {S : GenericSurface Ω} {I : Type} (𝒰 : Ultrafilter I) {A B M : I → Coeff S}

@[irreducible] def terms (A : I → Coeff S) : S.surf.Terms (fun i => (A i).f) (fun i => (A i).surf) (uprod 𝒰 A).surf :=
  (nonempty_terms (fun _ => S.surf.isChange _) (S.surf.isChange _)).some

variable [Unbounded (𝒰 : Filter I)]

def pairs (A : I → Coeff S) : Set ((uprod 𝒰 A).surf.Prim × ∀ i, (A i).surf.Prim) :=
  {p | ∃ Y Z, Tends (terms 𝒰 A) Y Z ∧ p = (((uprod 𝒰 A).surf.cls (sys ⊤ Z)).2, fun i => ((A i).surf.cls (sys ⊤ (Y i))).2)}

theorem dense_pairs (A : I → Coeff S) (V) : V ∈ ((Submodule.span ℝ (pairs 𝒰 A)).map (.fst ℝ _ _)).topologicalClosure := by
  induction V using Prim.induction with
  | closed => exact isClosed_closure
  | add _ _ a b => exact add_mem a b
  | smul t _ a => exact Submodule.smul_mem _ t a
  | of X =>
    by_cases x : (uprod 𝒰 A).surf.Fixed X
    swap
    · rw [cls_of_not x]; exact zero_mem _
    obtain ⟨N, Y, rfl⟩ := X.exists_rep
    obtain ⟨n, y, p, -⟩ := fixed_sys.1 x
    rw [← Submodule.smul_mem_iff _ p.ne', ← Prod.smul_snd, ← poles_kernel n y, poles_eq_chern]
    refine Submodule.smul_mem _ _ ?_
    by_cases z : (uprod 𝒰 A).surf.Fixed (sys ⊤ (N ⊓ Y))
    · exact (exists_tends (terms 𝒰 A) z).elim fun _ h => subset_closure ⟨_, Submodule.subset_span ⟨_, _, h, rfl⟩, rfl⟩
    · rw [cls_of_not z]; exact zero_mem _

variable {𝒰}

theorem tendsto_pairs (f : ∀ i, (A i).Hom (M i)) (g : ∀ i, (B i).Hom (M i)) {p q} (a : p ∈ pairs 𝒰 A) (b : q ∈ pairs 𝒰 B) :
    Tendsto (fun i => ⟪(f i).prim (p.2 i), (g i).prim (q.2 i)⟫) 𝒰 (𝓝 ⟪(umap 𝒰 f).prim p.1, (umap 𝒰 g).prim q.1⟫) := by
  obtain ⟨_, _, a, rfl⟩ := a
  obtain ⟨_, _, b, rfl⟩ := b
  obtain ⟨_, _, a, x, x'⟩ := a.map (terms 𝒰 M) (fun i => (f i).comm) (umap 𝒰 f).ground.change fun i => (f i).ground.change
  obtain ⟨_, _, b, y, y'⟩ := b.map (terms 𝒰 M) (fun i => (g i).comm) (umap 𝒰 g).ground.change fun i => (g i).ground.change
  exact ((a.inner b).congr' ((x'.and y').mono fun _ h => (congrArg₂ _ h.1 h.2).symm)).trans_eq (congrArg _ (congrArg₂ _ x y).symm)

theorem tendsto_norm {p} (m : p ∈ Submodule.span ℝ (pairs 𝒰 A)) : Tendsto (fun i => ‖p.2 i‖) 𝒰 (𝓝 ‖p.1‖) := by
  simpa only [LinearIsometry.inner_map_map, ← norm_eq_sqrt_real_inner] using
    (tendsto_span m fun _ b => tendsto_span m fun _ a => tendsto_pairs (fun i => (A i).id) (fun i => (A i).id) a b).sqrt

instance : EigenvalueCorrelation.Terms where
  out S I 𝒰 _ := by
    choose t le near using fun A : I → Coeff S => exists_near (dense_pairs 𝒰 A) fun _ => tendsto_norm
    exact ⟨t, le, fun f g V W => (near _ W).tendsto (.of_forall fun i => (LinearIsometry.norm_map ..).trans_le (le _ V i)) fun _ b =>
      (near _ V).tendsto (((tendsto_norm (Submodule.subset_span b)).eventually_le_const (lt_add_one _)).mono fun _ => (LinearIsometry.norm_map ..).trans_le)
        fun _ a => tendsto_pairs f g a b⟩

end RankTwoForms.Hybrid.EigenvalueCorrelation.LosTheorem
