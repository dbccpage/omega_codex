import Gln.GaussianModel.MaassForms.RichFields.Basic
import Gln.GaussianModel.Foundations.Nullstellensatz.Constants.BaseConstants

namespace Maass
open GaussianFoundations GaussianFoundations.Galois Lin.Sub Equiv Set
export GaussianFoundations.Nullstellensatz.Constants (old le_baseConstantPart auxiliary_comparison swaps_baseConstants le_baseConstants_of_swaps)

variable {K Ω : Lin} {ι κ : Type} [Finite ι] [Finite κ] {α β : Type*} {S T A : Set Site}

theorem exists_perm_disjoint (cS : S.Countable) (cT : T.Countable) (cA : A.Countable) (d : Disjoint A S) :
    ∃ g : Perm Site, (∀ s ∈ S, g s = s) ∧ Disjoint A (g '' T) := by
  obtain ⟨g, f, h⟩ := exists_copy cS (cT.mono sdiff_subset) cA (disjoint_sdiff_right (t := T))
  refine ⟨g, f, disjoint_right.2 ?_⟩
  rintro _ ⟨s, t, rfl⟩
  by_cases m : s ∈ S
  · rw [f s m]; exact disjoint_right.1 d m
  · exact disjoint_right.1 h ⟨s, ⟨t, m⟩, rfl⟩

section
variable [Sited Ω]

theorem exists_perm_fresh (cS : S.Countable) (cA : A.Countable) (Y : Ω.Sub ι) :
    ∃ (g : Perm Site) (T : Set Site), (∀ s ∈ S, g s = s) ∧ T.Countable ∧ Disjoint S T ∧ Disjoint A T ∧ On (S ∪ T) (perm g Y) := by
  obtain ⟨T, c, d, o⟩ := exists_on_union S Y
  obtain ⟨g, f, h⟩ := exists_copy cS c (cS.union cA) d
  exact ⟨g, _, f, c.image g, (disjoint_union_left.1 h).1, (disjoint_union_left.1 h).2, On.copy o f⟩

theorem exists_perm_off_family [Countable α] [Countable β] {ι : α → Type} {κ : β → Type} [∀ a, Finite (ι a)] [∀ b, Finite (κ b)]
    (cA : A.Countable) {X : ∀ a, Ω.Sub (ι a)} (o : ∀ a, On Aᶜ (X a)) (Y : ∀ b, Ω.Sub (κ b)) :
    ∃ g : Perm Site, (∀ a, perm g (X a) = X a) ∧ ∀ b, On Aᶜ (perm g (Y b)) := by
  obtain ⟨S, l, cS, x⟩ := On.exists_countable_family o
  obtain ⟨T, cT, y⟩ := exists_on_family Y
  obtain ⟨g, f, d⟩ := exists_perm_disjoint cS cT cA (subset_compl_iff_disjoint_left.1 l)
  exact ⟨g, fun a => On.fixed (x a) f, fun b => On.compl (On.image (y b) g) d⟩

theorem exists_perm_off (cA : A.Countable) {X : Ω.Sub ι} (o : On Aᶜ X) (Y : Ω.Sub κ) : ∃ g : Perm Site, perm g X = X ∧ On Aᶜ (perm g Y) := by
  simpa using exists_perm_off_family cA (fun _ : Unit => o) fun _ : Unit => Y

theorem rich_top [IsRich Ω] : (⊤ : SubField Ω).Rich := IsRich.out

end

variable [Tensor K] [Tensor Ω] {k F : SubField Ω} {X : Ω.Sub ι} {t : ℝ}

@[simp] theorem auxiliaryOperator_top : old ⊤ X := le_baseConstantPart trivial
theorem auxiliaryOperator_mono (l : k ≤ F) : old k ≤ old F := auxiliary_comparison (l.trans le_baseConstantPart)

theorem _root_.GaussianFoundations.Galois.SubField.copious (k : SubField Ω) : k.toClass.IsCopyClosedClass := ⟨k.closed, k.perm_mem⟩

theorem _root_.GaussianFoundations.Galois.SitedFieldEmbedding.rich_range [Complete K] [IsRich K] (j : SitedFieldEmbedding K Ω) : j.range.Rich := rich_top.image j

end Maass

namespace GaussianFoundations.Galois.SubField.Rich
open Maass Lin.Sub
variable {Ω : Lin} [Tensor Ω] {ι : Type} [Finite ι] {k F : SubField Ω} {N' N : Ω.Sub ι} {t : ℝ} (h : k.Rich)
include h

theorem ample : k.toClass.Ample := ⟨k.copious, h.packings⟩

theorem hasPackingsAndSwaps_of_le_of_le (l : k ≤ F) (o : F ≤ old k) : F.Rich := ⟨h.packings.mono l, (swaps_baseConstants h.swaps).mono l o⟩

theorem swaps_iff_le_exchangeable : k.Swaps F ↔ F ≤ old k := ⟨le_baseConstants_of_swaps, (swaps_baseConstants h.swaps).mono le_rfl⟩

variable [Complete Ω]

theorem isRich_lin : IsRich k.lin := ⟨.of_image k.incl (by rwa [← SitedFieldEmbedding.range, range_incl])⟩

theorem exists_between (n' : k N') (n : k N) (l : N' ≤ N) (lo : rk N' ≤ t) (hi : t ≤ rk N) : ∃ C, k C ∧ N' ≤ C ∧ C ≤ N ∧ rk C = t := by
  obtain ⟨S, c, o', o⟩ := Site.exists_large ((eventually_on N').and (eventually_on N))
  obtain ⟨Q, q, f, r⟩ := h.ample.exists_rk c (t := (t - rk N') / (rk N - rk N')) (div_nonneg (by linarith) (by linarith))
    (div_le_one_of_le₀ (by linarith) (by linarith))
  refine ⟨N' ⊔ N ⊓ Q.pow ι, by in_class, le_sup_left, sup_le l inf_le_left, ?_⟩
  rw [rk_sup_inf_pow (On.indep_compl o f) (On.indep_compl o' f) l, r, div_mul_cancel_of_imp fun _ => by linarith]; ring

end GaussianFoundations.Galois.SubField.Rich
