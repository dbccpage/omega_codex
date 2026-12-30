import Gln.GaussianModel.RankTwo.Algebraicity.Blinding.PointClass
import Gln.GaussianModel.RankTwo.Algebraicity.Blinding.Matrices
import Gln.GaussianModel.MaassForms.RemoteFields.Conjugates.Basic
import Gln.GaussianModel.Foundations.Nullstellensatz.Corollaries

namespace SteinbergRankThree.Descent
open GaussianFoundations GaussianFoundations.Galois GaussianFoundations.Nullstellensatz Maass RankTwoForms.Algebraicity₂.BlindNearClassOrthogonality Filter

variable {K N C : Lin} [Tensor K] [Tensor N] [Tensor C] [Complete C] [IsRich C] {I : Type} (𝒰 : Ultrafilter I)

theorem separablyClosed_ultrapower [Unbounded (𝒰 : Filter I)] (cl : SeparablyClosed C) : SeparablyClosed (FieldUltrapower 𝒰 C) :=
  theorem89Closed 𝒰 _ (fun _ => rich_top) _ (FieldUltraproduct.ultra 𝒰 fun _ => C) fun _ => cl

variable (K) in
theorem flatExt_udiag : FlatExt (udiag 𝒰 K) := .diagonal _

theorem exists_amalgam [Complete N] {j : SitedFieldEmbedding K N} (flat : FlatExt j) (d : SitedFieldEmbedding K C) :
    ∃ (E : Lin) (_ : Tensor E) (_ : Complete E) (_ : IsRich E) (l : SitedFieldEmbedding N E) (r : SitedFieldEmbedding C E), l.comp j = r.comp d ∧ FlatExt r := by
  obtain ⟨R, c, r⟩ := exists_infinite_sites
  obtain ⟨I, 𝒰, _, ⟨e⟩⟩ := Remote.exists_imitation flat c r
  obtain ⟨a, comm, -⟩ := e.exists_fEmb
  let A := (MatrixExtension.map (d.upow 𝒰)).comp a
  obtain ⟨t, s, -⟩ := exists_support (μ := (label A (.id _)).law) isClosed_univ (by simp)
  obtain ⟨⟨Ω, m⟩, σ, rfl, rel⟩ := isPoint s
  have o : m.range ⊔ σ.range ≤ old m.range := sup_le le_baseConstantPart <| σ.range_le.2 fun _ _ X => exchangeable_of_dist_turn_perm_lt fun k ε e => by
    obtain ⟨Θ, p, s⟩ := RankTwoForms.Algebraicity₂.BlindNearClassOrthogonality.exists_swap (A X) k
    refine ⟨_, m.range_self Θ, ?_⟩
    have h : turn (m Θ) (σ X) ≤ σ (perm k X) := (rel _ X).2 Θ _ p (s.trans (A.map_perm ..).symm)
    rw [eq_of_le_of_rk_le h (by simp [← turnEmb_apply (p.hom m.toHom)])]; simpa
  have := (m.rich_range.hasPackingsAndSwaps_of_le_of_le le_sup_left o).isRich_lin
  obtain ⟨E, _, _, _, i, h⟩ : ∃ (E : Lin) (_ : Tensor E) (_ : Complete E) (_ : IsRich E) (i : SitedFieldEmbedding E Ω), i.range = m.range ⊔ σ.range :=
    ⟨_, _, _, this, SubField.incl _, SubField.range_incl _⟩
  obtain ⟨l, a⟩ := i.exists_lift σ fun _ _ X => h ▸ SubField.sup_right (σ.range_self X)
  obtain ⟨r, b⟩ := i.exists_lift m fun _ _ X => h ▸ SubField.sup_left (m.range_self X)
  obtain rfl : i.comp r = m := SitedFieldEmbedding.ext fun _ _ => b
  refine ⟨E, _, ‹_›, ‹_›, l, r.comp (udiag 𝒰 C), SitedFieldEmbedding.ext fun _ _ X => i.eq_iff.1 ((a _).trans ((rel _ _).1 _ ?_)), (flatExt_udiag _ 𝒰).trans ?_⟩
  · exact (congrArg (MatrixExtension.map (d.upow 𝒰) ·) (fEmb_congr comm X)).trans (by simp; rfl)
  exact Flat.generated (σ := i) (B := .ofEmb σ.toEmb)
    (.of_mem fun _ c o => support_flat IsRich.out (FlatExt.refl _).flatExt_scalar_comp c (by simpa using o) (isModule A _) s)
    fun _ X => by rw [Family.field_ofEmb]; exact h.le (i.range_self X)

variable (C) in
theorem exists_closure : ∃ (M : Lin) (_ : Tensor M) (_ : Complete M) (_ : IsRich M) (m : SitedFieldEmbedding C M), 
    IsClosure m.range ⊤ ∧ (FlatExt m ∧ HasNoNewConstants m) ∧ SeparablyClosed M := by
  obtain ⟨Ω, _, _, j, N, h⟩ := Galois.exists_closure (K := (⊤ : SubField C)) rich_top
  have := Remote.isRich_of_isClosure h j.rich_range
  obtain ⟨m, e⟩ := N.incl.exists_lift j fun _ _ X => N.range_incl.symm ▸ h.1.le (j.range_self X)
  obtain rfl : N.incl.comp m = j := SitedFieldEmbedding.ext fun _ _ => e
  have c : IsClosure m.range ⊤ := .of_image (j := N.incl) (by rwa [show SubField.image N.incl ⊤ = N from N.range_incl, SitedFieldEmbedding.range, SubField.image_image]) m.rich_range
  have f := ((lemma55 C rich_top ⟨_, m⟩).2.2 ⟨_, .id _⟩).2.2 c.1.isGalois
  exact ⟨_, _, _, this, m, c, ⟨f.1, f.2⟩, Remote.separablyClosed (Remote.isClosure_lin h (SitedFieldEmbedding.rich_range _))⟩

end SteinbergRankThree.Descent
