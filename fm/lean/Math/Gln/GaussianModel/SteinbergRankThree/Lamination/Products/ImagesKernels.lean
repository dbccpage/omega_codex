import Gln.GaussianModel.SteinbergRankThree.Lamination.Products.OperatorProduct
import Gln.GaussianModel.SteinbergRankThree.Adic.SupportDisjointness
import Gln.GaussianModel.MaassForms.RichFields.CompleteLattice

namespace SteinbergRankThree.Bop

open GaussianFoundations Maass RankTwoForms Function Lin.Sub

variable {K : Lin} [Tensor K] [ValuedField K] {ι : Type} {S : ι → Set Site} {U V : Set Site} {x y : Bop K}

private theorem pow_unit (Q : K.Sub Unit) : Q.pow Unit = Q := by ext; simp

theorem On.on_range (o : x.On U) : On U x.val.range := by sites

theorem On.on_ker (o : x.On U) : On U x.val.ker := by sites

theorem On.range_mul (o : x.On U) (p : y.On V) (d : Disjoint U V) : (x * y).val.range = x.val.range ⊓ y.val.range := by
  have l (x y : Bop K) : (x * y).val.range ≤ x.val.range := fun v => by simpa using fun w e => ⟨_, e⟩
  refine eq_of_le_of_rk_le (le_inf (l ..) (o.commute p d ▸ l ..)) ?_
  exact ((GaussianFoundations.On.indep o.on_range p.on_range d).rk_inf.trans (o.rank_mul p d).symm).le

theorem On.ker_mul (o : x.On U) (p : y.On V) (d : Disjoint U V) : (x * y).val.ker = x.val.ker ⊔ y.val.ker := by
  have l (x y : Bop K) : y.val.ker ≤ (x * y).val.ker := fun v => by simp +contextual
  have r (x : Bop K) : rk x.val.ker = 1 - x.rank := eq_sub_of_add_eq (x.val.rk_ker_add_range.trans (by simp))
  refine (eq_of_le_of_rk_le (sup_le (o.commute p d ▸ l ..) (l ..)) ?_).symm
  simp only [(GaussianFoundations.On.indep o.on_ker p.on_ker d).rk_sup, r, o.rank_mul p d, sub_sub_cancel, le_rfl]

variable (d : Pairwise fun a b => Disjoint (S a) (S b))

include d

private theorem off {F : Finset ι} {a} (n : a ∉ F) : Disjoint (S a) (⋃ a ∈ F, S a) := Set.disjoint_iUnion₂_right.2 fun b m => d (by grind)

theorem range_prod {x : ι → Bop K} (o : ∀ a, (x a).On (S a)) (F) : (prod F x).val.range = ⨅ a ∈ F, (x a).val.range := by
  classical
  induction F using Finset.induction with
  | empty => ext; simp
  | insert a F n h => rw [prod_insert d o n, (o a).range_mul (on_prod o) (off d n), h, Finset.iInf_insert]

theorem iInf_ker_prod {P : ι → Type} [∀ a, Nonempty (P a)] {x : ∀ a, P a → Bop K} (o : ∀ a z, (x a z).On (S a)) (F) :
    ⨅ z : ∀ a, P a, (prod F fun a => x a (z a)).val.ker = ⨆ a ∈ F, ⨅ z, (x a z).val.ker := by
  classical
  induction F using Finset.induction with
  | empty => ext; simp
  | insert a F n h =>
    have p (z : ∀ a, P a) := on_prod (F := F) fun a => o a (z a)
    have e (z : ∀ a, P a) := iInf_sup_pow fun y => GaussianFoundations.On.indep (o a y).on_ker (p z).on_ker (off d n)
    have f := iInf_sup_pow fun z => GaussianFoundations.On.indep (p z).on_ker (on_iInf fun y => (o a y).on_ker) (off d n).symm
    simp only [pow_unit] at e f
    rw [Finset.iSup_insert, ← h, sup_comm, f]
    simp only [sup_comm _ (iInf _), e, fun z : ∀ a, P a => prod_insert d (fun a => o a (z a)) n, (o a _).ker_mul (p _) (off d n)]
    refine le_antisymm (le_iInf₂ fun z y => iInf_le_of_le (update z a y) ?_) (le_iInf fun z => iInf_le_of_le z (iInf_le_of_le (z a) le_rfl))
    rw [update_self, prod_congr fun b m => congrArg (x b) (update_of_ne (by grind) y z)]

theorem _root_.SteinbergRankThree.Lam.iInf_inf_iSup {E N : ι → K.Sub Unit} (o : ∀ a, On (S a) (E a)) (p : ∀ a, On (S a) (N a)) (F : Finset ι) :
    (⨅ a ∈ F, E a) ⊓ ⨆ a ∈ F, E a ⊓ N a = (⨅ a ∈ F, E a) ⊓ ⨆ a ∈ F, N a := by
  classical
  induction F using Finset.induction with
  | empty => simp
  | insert a F n h =>
    have k {X : ι → K.Sub Unit} (o : ∀ a, On (S a) (X a)) (b) (m : b ∈ F) : On (S a)ᶜ (X b) := GaussianFoundations.On.mono (o b) (d (by grind)).subset_compl_right
    have e {X Y Z : K.Sub Unit} (i : Indep X Z) (j : Indep Y Z) : X ⊓ (X ⊓ Y ⊔ Z) = X ⊓ (Y ⊔ Z) := by
      rw [← pow_unit Z, inf_sup_pow i j, ← inf_assoc, inf_sup_self]
    have f {X : ι → K.Sub Unit} (q : ∀ a, On (S a) (X a)) := e (GaussianFoundations.On.indep_compl (p a) (on_iInf fun b => on_iInf (k o b))).symm
      (GaussianFoundations.On.indep_compl (p a) (on_iSup fun b => on_iSup (k q b))).symm
    have q (a) := (On _).inf (o a) (p a)
    have r := on_iSup fun b => on_iSup (k q b)
    simp only [Finset.iInf_insert, Finset.iSup_insert]
    rw [inf_right_comm, e (GaussianFoundations.On.indep_compl (o a) r) (GaussianFoundations.On.indep_compl (p a) r), inf_right_comm, inf_assoc, inf_assoc, sup_comm, ← f q, h, f p, sup_comm]

end SteinbergRankThree.Bop
