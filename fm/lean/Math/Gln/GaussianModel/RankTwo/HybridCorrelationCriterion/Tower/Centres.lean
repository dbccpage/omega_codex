import Gln.GaussianModel.RankTwo.HybridCorrelationCriterion.ProductOfSurfaces.SeveralSurfaces
import Gln.GaussianModel.MaassForms.RichFields.IteratedUltraproduct

noncomputable section
namespace RankTwoForms.Hybrid
open GaussianFoundations GaussianFoundations.Galois Maass Filter

variable {n q : ℕ}

variable (n) in
def nestedTupleUltrafilter : ∀ q : ℕ, Ultrafilter (Fin q → Fin n → ℕ)
  | 0 => pure Fin.elim0
  | q + 1 => (uiter (Fun.tuples n) fun _ => nestedTupleUltrafilter q).map fun p => Fin.snoc (α := fun _ => Fin n → ℕ) p.2 p.1

theorem eventually_spots {P : (Fin (q + 1) → Fin n → ℕ) → Prop} :
    (∀ᶠ x in nestedTupleUltrafilter n (q + 1), P x) ↔ ∀ᶠ t in Fun.tuples n, ∀ᶠ x in nestedTupleUltrafilter n q, P (Fin.snoc (α := fun _ => Fin n → ℕ) x t) := eventually_uiter

theorem tendsto_nestedTupleUltrafilter (a : Fin q) : Tendsto (· a) (nestedTupleUltrafilter n q : Filter (Fin q → Fin n → ℕ)) (Fun.tuples n : Filter _) := by
  induction q with
  | zero => exact a.elim0
  | succ q h =>
    refine tendsto_iff_eventually.2 fun P m => eventually_spots.2 ?_
    induction a using Fin.lastCases with
    | last => simpa
    | cast a => simpa using (h a).eventually m

theorem tendsto_nestedTupleUltrafilter_split : Tendsto (fun x => (x (.last q), Fin.init x)) (nestedTupleUltrafilter n (q + 1) : Filter (Fin (q + 1) → Fin n → ℕ))
    (uiter (Fun.tuples n) fun _ => nestedTupleUltrafilter n q : Filter _) := tendsto_iff_eventually.2 fun P m => eventually_spots.2 (by simpa using m)

namespace Multi
variable (A : Multi) {B : Multi}

abbrev gen (n : ℕ) : Multi := A.upow (Fun.tuples n)

def centre (n q) (a : Fin q) : (A.gen n).Hom (A.upow (nestedTupleUltrafilter n q)) :=
  ⟨FieldUltraproduct.reindex (fun _ => A.k) (tendsto_nestedTupleUltrafilter a), fun j => ((A.diag _).change j).cancel ((A.diag _).change j) (SitedFieldEmbedding.ext fun _ _ _ => FieldUltraproduct.reindex_ultrapowerDiagonal ..)⟩

def step (n q) : ((A.upow (nestedTupleUltrafilter n q)).gen n).Hom (A.upow (nestedTupleUltrafilter n (q + 1))) :=
  ⟨(FieldUltraproduct.reindex (fun _ => A.k) tendsto_nestedTupleUltrafilter_split).comp (FieldUltraproduct.flatten _ _ fun _ _ => A.k),
    fun j => ((((A.upow _).diag _).comp (A.diag _)).change j).cancel ((A.diag _).change j) <|
      SitedFieldEmbedding.ext fun _ _ X => (congrArg _ (FieldUltraproduct.flatten_ultralimit fun _ _ => X)).trans (FieldUltraproduct.reindex_ultralimit ..)⟩

theorem centre_emb_ultralimit {ι : Type} [Finite ι] (a : Fin q) (X : (Fin n → ℕ) → A.k.Sub ι) : (A.centre n q a).emb (ulim _ X) = ulim _ fun x => X (x a) :=
  FieldUltraproduct.reindex_ultralimit _ (tendsto_nestedTupleUltrafilter a) X

theorem step_ultralimit {ι : Type} [Finite ι] (X : (Fin n → ℕ) → (Fin q → Fin n → ℕ) → A.k.Sub ι) :
    (A.step n q).emb (ulim _ fun t => ulim _ (X t)) = ulim _ fun x => X (x (.last q)) (Fin.init x) :=
  (congrArg _ (FieldUltraproduct.flatten_ultralimit X)).trans (FieldUltraproduct.reindex_ultralimit ..)

@[simp] theorem centre_diag (a : Fin q) : (A.centre n q a).comp (A.diag _) = A.diag _ := Hom.ext (SitedFieldEmbedding.ext fun _ _ X => A.centre_emb_ultralimit a fun _ => X)

theorem step_diag : (A.step n q).comp (((A.upow _).diag _).comp (A.diag _)) = A.diag _ := Hom.ext (SitedFieldEmbedding.ext fun _ _ X => A.step_ultralimit fun _ _ => X)

theorem centre_comp_ultrapower (g : A.Hom B) (a : Fin q) : (B.centre n q a).comp (g.upow _) = (g.upow _).comp (A.centre n q a) := Hom.ext <| SitedFieldEmbedding.ext fun _ _ X => by
  obtain ⟨X, _, rfl⟩ := exists_ultralimit_eq X
  change (B.centre n q a).emb (g.emb.upow _ _) = g.emb.upow _ ((A.centre n q a).emb _)
  simp [centre_emb_ultralimit]

theorem centre_last : A.centre n _ (.last q) = (A.step n q).comp ((A.diag _).upow _) := Hom.ext <| SitedFieldEmbedding.ext fun _ _ X => by
  obtain ⟨X, _, rfl⟩ := exists_ultralimit_eq X
  exact (A.centre_emb_ultralimit _ X).trans ((A.step_ultralimit fun t _ => X t).symm.trans congr((A.step n q).emb $(SitedFieldEmbedding.uprod_ultralimit (fun _ => udiag (nestedTupleUltrafilter n q) A.k) X)).symm)

theorem centre_castSucc (a : Fin q) : A.centre n _ a.castSucc = (A.step n q).comp (((A.upow _).diag _).comp (A.centre n q a)) := Hom.ext <| SitedFieldEmbedding.ext fun _ _ X => by
  obtain ⟨X, _, rfl⟩ := exists_ultralimit_eq X
  exact (A.centre_emb_ultralimit _ X).trans ((A.step_ultralimit fun _ x => X (x a)).symm.trans congr((A.step n q).emb (udiag _ _ $(A.centre_emb_ultralimit a X))).symm)

end Multi
end RankTwoForms.Hybrid
