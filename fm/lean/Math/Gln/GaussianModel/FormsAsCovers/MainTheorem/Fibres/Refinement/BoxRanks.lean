import Gln.GaussianModel.FormsAsCovers.MainTheorem.Fibres.Refinement.BoxSums
import Gln.GaussianModel.FormsAsCovers.PresentedModules.Model.TotalModule

set_option backward.isDefEq.respectTransparency false

noncomputable section
namespace FormsAsCovers.Summit.Fibres.Finer
open CategoryTheory Limits RamanujanBound RamanujanBound.Axes Filter Transport Finset Robustness.Ranks

attribute [local instance] Abelian.hasFiniteBiproducts

section
variable {G B S : Type} [AddCommGroup G] [DecidableEq G] [Ring B] [SetLike S B] [AddSubgroupClass S B] {𝒜 : G → S} [GradedRing 𝒜] {r : ℕ}
  {𝔸 : Axes 𝒜 r} {R : Type} [Ring R] [BigLength R] {y : Axes.Form 𝒜} {M V : GrMod 𝒜 (GenericFibreTheory.Rational.Spaces R)}

theorem exists_quot (y) (M : GrMod 𝒜 (GenericFibreTheory.Rational.Spaces R)) : ∃ V, IsQuot y M V := by
  let f : (GrMod.twistF 𝒜 _ (-y.g)).obj M ⟶ M := GrMod.homMk (fun c => M.act (c + -y.g) c y.x) fun c d s m =>
    (M.act_comp (by simpa) _ _).trans (.trans (congrArg _ (y.central s)) (M.act_comp' m _ _).symm)
  refine ⟨cokernel f, cokernel.π f, fun c => ?_⟩
  have e := (ShortComplex.exact_cokernel f).map (GrMod.eval 𝒜 _ c)
  have : Epi ((cokernel.π f).app c) := (GrMod.eval 𝒜 _ c).map_epi _
  rw [sub_eq_add_neg]
  exact ⟨GrMod.congr_app (cokernel.condition f) c, this, e, ((exact_iff_len _).1 e).trans (congrArg _ (rank_of_epi ((cokernel.π f).app c)))⟩

variable {α β : Type} [Fintype α] [Fintype β] (a : α → G) (b : β → G) (s : α → β → B)

theorem IsQuot.mrank_eq [DecidableEq β] : IsQuot y M V → mrank a b s V + ∑ j, rank (M.act (b j - y.g) (b j) y.x) =
    mrank (Sum.elim a (b · - y.g)) b (Sum.elim s fun i j => if i = j then y.x else 0) M := by
  rintro ⟨p, k⟩
  choose zero epi _ sum using k
  let T := biproduct.matrix fun i j => M.act (Sum.elim a (b · - y.g) i) (b j) (Sum.elim s (fun i j => if i = j then y.x else 0) i j)
  let P := biproduct.map fun j => p.app (b j); let N := biproduct.matrix fun i j => M.act (a i) (b j) (s i j)
  let Z (i) := M.obj (Sum.elim a (b · - y.g) i)
  have e₀ : N ≫ P = biproduct.map (fun i => p.app (a i)) ≫ biproduct.matrix fun i j => V.act (a i) (b j) (s i j) :=
    biproduct.hom_ext' _ _ fun i => biproduct.hom_ext _ _ fun j => by simp [N, P]
  have e₁ : biproduct.desc (fun i => biproduct.ι Z (.inl i)) ≫ T ≫ P = N ≫ P := biproduct.hom_ext' _ _ fun i => by simp [T, N, Z]
  have e₂ : biproduct.desc (f := Z) (Sum.rec (biproduct.ι fun i => M.obj (a i)) fun _ => 0) ≫ N ≫ P = T ≫ P := biproduct.hom_ext' _ _ fun i => by
    rw [biproduct.ι_desc_assoc]
    obtain i | i := i
    · simp [T, N, Z]
    refine biproduct.hom_ext _ _ fun j => ?_
    obtain rfl | n := eq_or_ne i j
    exacts [by simp [T, P, Z, -GrMod.Hom.comm, zero], by simp [T, P, Z, n, AddMonoidHom.map_zero]]
  have e₃ : biproduct.desc (fun j => biproduct.ι Z (.inr j)) ≫ T = biproduct.map fun j => M.act (b j - y.g) (b j) y.x :=
    biproduct.hom_ext' _ _ fun i => biproduct.hom_ext _ _ fun j => by obtain rfl | n := eq_or_ne i j; exacts [by simp [T, Z], by simp [T, Z, n, AddMonoidHom.map_zero]]
  have h₁ := rank_frobenius (biproduct.desc fun j => biproduct.ι Z (.inr j)) T P; have h₂ := rank_sylvester T P
  rw [reassoc_of% e₃, e₃, show biproduct.map _ ≫ P = 0 from biproduct.hom_ext _ _ fun j => by simp [P, -GrMod.Hom.comm, zero], RamanujanBound.rank_zero, rank_biproduct_map] at h₁
  rw [len_biproduct, sum_congr rfl fun j _ => sum (b j), sum_add_distrib, rank_of_epi P, len_biproduct] at h₂
  have : rank (T ≫ P) = mrank a b s V := ((e₂ ▸ rank_comp_le_right .. :).antisymm (e₁ ▸ rank_comp_le_right .. :)).trans ((congrArg rank e₀).trans (rank_epi_comp ..))
  change _ = rank T; linarith

theorem mrank_biprod : mrank a b s (M ⊞ V) = mrank a b s M + mrank a b s V := by
  let F {α : Type} [Fintype α] (a : α → G) := Language.Model.total 𝒜 a (GenericFibreTheory.Rational.Spaces R)
  have x := preservesBinaryBiproducts_of_preservesBiproducts (F a); have y := preservesBinaryBiproducts_of_preservesBiproducts (F b)
  let τ (M : GrMod 𝒜 (GenericFibreTheory.Rational.Spaces R)) : (F a).obj M ⟶ (F b).obj M := biproduct.matrix fun i j => M.act (a i) (b j) (s i j)
  have nat {M V} (f : M ⟶ V) : (F a).map f ≫ τ V = τ M ≫ (F b).map f := biproduct.hom_ext' _ _ fun i => biproduct.hom_ext _ _ fun j => by simp [F, τ, Language.Model.total]
  have e : ((F a).mapBiprod M V).inv ≫ τ _ = biprod.map (τ M) (τ V) ≫ ((F b).mapBiprod M V).inv := biprod.hom_ext' _ _ (by simp [Functor.mapBiprod_inv, nat]) (by simp [Functor.mapBiprod_inv, nat])
  exact ((rank_epi_comp ..).symm.trans ((congrArg rank e).trans (rank_comp_mono ..))).trans (rank_biprod_map ..)

theorem mrank_total (V : ℕ → GrMod 𝒜 (GenericFibreTheory.Rational.Spaces R)) (n) : mrank a b s (total' V n) = ∑ j ∈ range (n + 1), mrank a b s (V j) := by
  induction n with
  | zero => simp [total']
  | succ n ih => rw [total', mrank_biprod, ih, ← sum_range_succ]

end

theorem exists_dom {G B S : Type} [AddCommGroup G] [DecidableEq G] [Module ℝ G] [Ring B] [SetLike S B] [AddSubgroupClass S B] {𝒜 : G → S} [GradedRing 𝒜] {r} {𝔸 : Axes 𝒜 r}
    {A : Language.Rich 𝔸} {h} (am : IsAmple A h) (g) : ∃ b : ℝ, Dom A (b • h) g := by
  obtain ⟨⟨c, c0, n⟩, x, x0, -, d⟩ := And.intro am ((eventually_ge_atTop 0).and (eventually_dom A g)).exists
  exact ⟨x / c, by simpa [smul_sub, smul_smul, c0.ne'] using d.add (dom_smul (.refl n) (abs_zero.trans_le (div_nonneg x0 c0.le)))⟩

end FormsAsCovers.Summit.Fibres.Finer
