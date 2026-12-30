import Gln.GaussianModel.SteinbergRankThree.Picard.Nets.Stars.Defs

noncomputable section

namespace SteinbergRankThree

open GaussianFoundations Maass RankTwoForms Half Lam Upper Function
open scoped NNReal

variable [Datum] {σ : Scale} {K : Lin} [Tensor K] [ValuedField K] [AdicField σ K] (L : Label K Hs Γ G) {W : Set ℝ} {S : Set Site}

namespace Lam.Label

theorem dim_canonical_le {w : ℝ} (p : 0 < w) : dim (L.sections (canonical w)) ≤ .ofReal (L.cellUnit * (rate * w) ^ 2) := by
  have d : Apart fun _ : Unit => L := Subsingleton.pairwise
  have h := dim_star_le (Label.pi _ d) (o := ()) (p := 0) (.pi fun _ => keeps_metric w) (fun _ => p) (fun _ => .zero) (by simp)
  rw [dim_map_eq fun s m z => (mem_sections.1 m).1.symm.trans
    (along_eq_zero (δ := 1) (t := 0) ((Submodule.Quotient.mk_eq_zero _).1 z) .nil (by simp) .univ (by simp))] at h
  have k (s) : Separate (fun _ : Unit => L) fun _ => s := ⟨fun _ => .univ, Subsingleton.pairwise, fun _ => ⟨le_top, fun z => (s z).exists_on.choose_spec.2.mono le_top⟩⟩
  have e (s z) : d.tensor (fun _ => s) z = s (z ()) := by simp [d.tensor_apply (k s), Bop.prod]
  let Φ : L.Fun →ₗ[(Bop K)ᵐᵒᵖ] (Label.pi _ d).Fun := ⟨⟨fun s => d.tensor fun _ => s, fun _ _ => by ext1; simp [e]⟩, fun _ _ => by ext1; simp [e]⟩
  rw [← dim_map_eq (f := Φ) fun s _ o => Jets.Fun.ext fun z => (e s fun _ => z).symm.trans (DFunLike.congr_fun o _)]
  refine ((dim_mono ?_).trans h).trans (by simp [Cuts.cellUnit, mul_div_assoc])
  exact Submodule.map_le_iff_le_comap.2 fun s m => d.tensor_mem_sections (k s) fun _ => m

include L in
theorem exists_sources (B : ℝ) : ∃ L : Label K Hs Γ G, ∀ w ∈ Set.Ioc 0 B, Nonempty (L.Source (canonical w)) := by
  have := L.cellUnit_pos; have := rate_pos
  obtain ⟨e, r, -⟩ := L.exists_part (c := (L.cellUnit * (rate * B) ^ 2 ⊔ 1)⁻¹) (by positivity) (inv_le_one_of_one_le₀ le_sup_right) Set.countable_empty
  refine ⟨L.shrink e, fun w ⟨p, l⟩ => ((L.shrink e).exists_source _ (((L.shrink e).dim_canonical_le p).trans ?_) Set.countable_empty).nonempty⟩
  rw [ENNReal.ofReal_le_one, show (L.shrink e).cellUnit = e.op.rank * L.cellUnit by simp [Cuts.cellUnit]; ring, r, mul_assoc, inv_mul_le_one₀ (by positivity)]
  exact le_sup_of_le_left (by gcongr)

end Lam.Label

include L in
theorem Picard.exists_roots (ι : Type) [Fintype ι] (c : W.Countable) (b : BddAbove W) (k : S.Countable) :
    ∃ R : Roots K ι, (∀ a, Disjoint S (R.sites a)) ∧ ∀ w : ι → ℝ, (∀ a, 0 < w a) → (∀ a, w a ∈ W) → ∃ A : R.At, A.w = w := by
  classical
  obtain ⟨B, b⟩ := b
  obtain ⟨L, h⟩ := L.exists_sources B
  have := (c.mono (Set.inter_subset_left (t := .Ioi 0))).to_subtype
  have T (w : ↥(W ∩ .Ioi 0)) := (h w ⟨w.2.2, b w.2.1⟩).some
  let U := L.allSites ∪ ⋃ w, (T w).sites
  have u : U.Countable := L.countable_allSites.union (Set.countable_iUnion fun w => (T w).countable)
  have this (F : Finset ι) : ∃ g : ι → Equiv.Perm Site, ∀ a ∈ F, Disjoint S (g a '' U) ∧ ∀ b ∈ F, a ≠ b → Disjoint (g a '' U) (g b '' U) := by
    clear_value U
    induction F using Finset.induction with
    | empty => simp
    | insert a F n ih =>
      obtain ⟨g, h⟩ := ih
      obtain ⟨x, d⟩ := Site.exists_disjoint u (k.union (Set.countable_iUnion fun a => u.image (g a)))
      rw [Set.disjoint_union_left, Set.disjoint_iUnion_left] at d
      have := fun b => (d.2 b).symm
      exact ⟨fun b => if b = a then x else g b, fun b m => ⟨by grind, fun c o n => by dsimp only; split_ifs <;> simp_all⟩⟩
  obtain ⟨g, d⟩ := this .univ
  simp only [Finset.mem_univ, true_imp_iff] at d
  refine ⟨⟨fun a => L.copy (g a), fun a => g a '' U, fun _ => u.image _, fun a => (d a).2, fun a b n => ((d a).2 b n).mono ?_ ?_⟩, fun a => (d a).1,
    fun w p m => ⟨⟨w, p, fun a => (T ⟨w a, m a, p a⟩).copy (g a), fun a => Set.image_mono fun _ s => .inr (Set.mem_iUnion_of_mem _ s)⟩, rfl⟩⟩
    <;> exact (L.allSites_copy _).le.trans (Set.image_mono Set.subset_union_left)

end SteinbergRankThree
