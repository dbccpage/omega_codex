import Gln.GaussianModel.SteinbergRankThree.LineBundles.Product.TestIdeals.WideSheaves
import Gln.GaussianModel.SteinbergRankThree.LineBundles.Product.Multiplicativity

noncomputable section
namespace SteinbergRankThree.Bundles.Twist.Stage
open GaussianFoundations Maass RankTwoForms Half Lam Equiv Function

variable [Datum] [TatePeriod] {σ : Scale} {K : Lin} [Tensor K] [ValuedField K] [AdicField σ K] {I J I₁ I₂ A B A₁ A₂ : Type} {τ : Twist K} {Z : τ.Stage I}
  {Z' : τ.Stage J} {Z₁ : τ.Stage I₁} {Z₂ : τ.Stage I₂}

@[reducible] def part (Z : τ.Stage I) (u : J ↪ I) : τ.Stage J := ⟨fun a => Z.copy (u a), fun _ _ n => Z.apart (u.injective.ne n)⟩

namespace Row

variable (R : Z.Row A)

@[reducible] def part (u : J ↪ I) (e : B ↪ A) (active : J → B) : (Z.part u).Row B :=
  ⟨fun b => R.label (e b), active, fun _ _ n => R.apart (e.injective.ne n), fun _ => (R.avoid _).mono_left (Set.iUnion_subset fun _ => Z.image_copy_siteSet_subset_sites _)⟩

theorem pairwise : Pairwise (Disjoint on Sum.elim (fun a => (R.label a).allSites) fun a => Z.copy a '' τ.sitesWithIsogeny)
  | .inl _, .inl _, n => R.apart (ne_of_apply_ne Sum.inl n)
  | .inl _, .inr _, _ => ((R.avoid _).mono_left (Z.image_copy_siteSet_subset_sites _)).symm
  | .inr _, .inl _, _ => (R.avoid _).mono_left (Z.image_copy_siteSet_subset_sites _)
  | .inr _, .inr _, n => Z.apart (ne_of_apply_ne Sum.inr n)

variable [τ.Sound] [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J] [Fintype I₁] [DecidableEq I₁] [Fintype I₂] [DecidableEq I₂] [Fintype A]
  [DecidableEq A] [Fintype A₁] [DecidableEq A₁] [Fintype A₂] [DecidableEq A₂] (f : RealForm) (ε : I → ℤˣ) {w w' : A → ℝ} {r : Sheaf σ A}

def number (h : r.Wide w) : ℝ := f.number ε (R.toOver.pieces (h.isGood (I × Fin 2))).mod

theorem number_copy (R' : Z'.Row A) (ε : J → ℤˣ) (u : I ≃ J) {g} (c : ∀ a, IsCopy .id g (R.label a) (R'.label a)) (e : ∀ a, R'.active (u a) = R.active a)
    (h : r.Wide w) (h' : r.Wide w') (ew : w' = w) : R'.number f ε h' = R.number f (ε ∘ u) h := by
  subst ew
  obtain ⟨k, m⟩ := exists_perm_copies (S := Sum.elim (fun a => (R.label a).allSites) fun _ : I => τ.sitesWithIsogeny) (p := Sum.elim 1 Z.copy)
    (q := Sum.elim (fun _ => g) (Z'.copy ∘ u)) (Sum.forall.2 ⟨fun a => (R.label a).countable.union (Finset.countable_toSet _), fun _ => τ.countable_siteSet⟩)
    (fun a b n => by cases a <;> cases b <;> simpa [onFun] using R.pairwise n)
    fun a b n => by cases a <;> cases b <;> simpa [onFun, (c _).allSites] using R'.pairwise (((Equiv.refl A).sumCongr u).injective.ne n)
  let v := u.prodCongr (.refl (Fin 2))
  exact Over.number_copy (X := R'.toOver) (X₁ := R.toOver) f ε (IsCopy.pt (g := k) (.refl A) v R.apart_all R'.apart_all (fun a => (c a).congr fun s o => (m (.inl a) s o).symm)
    fun b => .copies _ fun s o => m (.inr b.1) s (τ.torus_subset b.2 o)) u
    ⟨fun z => ProductGroup.ext (fun a => congrArg (ProductGroup.x z) (e a)) fun _ => rfl, fun z => Pt.ext (fun a => congrArg (Pt.x z) (e a)) fun _ => rfl,
      fun z => Tr.ext (fun a => congrArg (Tr.x z) (e a)) fun _ => rfl⟩ (fun a s o => m (.inr a) s (τ.sites_subset o)) (h.isGood _) (h.isGood _) (R'.slow _) (R.slow _)
    (Cocycle.ext (funext₃ fun γ i z => by rw [Sheaf.cocycle_apply, ← v.prod_comp]; rfl)) (funext₃ fun i g z => by rw [Sheaf.weight_apply, ← v.prod_comp]; rfl)

theorem number_mul (R₁ : Z₁.Row A₁) (R₂ : Z₂.Row A₂) (u : I₁ ⊕ I₂ ≃ I) (e : A₁ ⊕ A₂ ≃ A) (l : ∀ a, R.label (e a) = a.elim R₁.label R₂.label)
    (c : ∀ a, R.active (u a) = e (a.map R₁.active R₂.active)) {r₁ : Sheaf σ A₁} {r₂ : Sheaf σ A₂} (h : r.Wide w) (h₁ : r₁.Wide fun a => w (e (.inl a)))
    (h₂ : r₂.Wide fun a => w (e (.inr a))) (er : r = r₁.along (fun a => e (.inl a)) * r₂.along fun a => e (.inr a)) :
    R.number f ε h = R₁.number f (fun a => ε (u (.inl a))) h₁ * R₂.number f (fun a => ε (u (.inr a))) h₂ := by
  let S₁ := R.part (Embedding.inl.trans u.toEmbedding) (Embedding.inl.trans e.toEmbedding) R₁.active
  let S₂ := R.part (Embedding.inr.trans u.toEmbedding) (Embedding.inr.trans e.toEmbedding) R₂.active
  let v := (sumProdDistrib I₁ I₂ (Fin 2)).symm.trans (u.prodCongr (.refl _))
  have same {L L' : Label K Hs Γ G} (e : L' = L) : IsCopy .id 1 L L' := e ▸ .refl _
  refine (Over.number_mul (X := R.toOver) (X₁ := S₁.toOver) (X₂ := S₂.toOver) f ε
    (isProduct_factors e v R.apart_all S₁.apart_all S₂.apart_all (fun _ => rfl) (fun _ => rfl) (fun _ => rfl) fun _ => rfl) u ?_ ?_ (fun _ => rfl)
    (fun _ => rfl) (h.isGood _) (h₁.isGood _) (h₂.isGood _) (R.slow _) (S₁.slow _) (S₂.slow _)
    (Cocycle.ext (funext₃ fun γ i z => ?j)) (funext₃ fun i g z => ?ρ)).trans (congrArg₂ _
      (R₁.number_copy f S₁ _ (.refl _) (fun a => same (l (.inl a))) (fun _ => rfl) h₁ h₁ rfl)
      (R₂.number_copy f S₂ _ (.refl _) (fun a => same (l (.inr a))) (fun _ => rfl) h₂ h₂ rfl))
  case j => rw [Sheaf.cocycle_apply, ← e.prod_comp, ← v.prod_comp, Fintype.prod_sum_type, Fintype.prod_sum_type, mul_mul_mul_comm]; rfl
  case ρ =>
    rw [Sheaf.weight_apply, ← e.prod_comp, ← v.prod_comp, Fintype.prod_sum_type, Fintype.prod_sum_type, er]
    exact (congrArg (· * _) (mul_mul_mul_comm ..)).trans (mul_mul_mul_comm ..)
  all_goals exact ⟨fun z => ProductGroup.ext (fun _ => congrArg (ProductGroup.x z) (c _)) fun _ => rfl, fun z => Pt.ext (fun _ => congrArg (Pt.x z) (c _)) fun _ => rfl,
    fun z => Tr.ext (fun _ => congrArg (Tr.x z) (c _)) fun _ => rfl⟩

end Row
end SteinbergRankThree.Bundles.Twist.Stage
