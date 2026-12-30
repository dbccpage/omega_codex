import Gln.Reciprocity.LocalLanglands.GodementJacquet.Propositions
import Gln.Reciprocity.LocalLanglands.GodementJacquet.KroneckerProduct
import Gln.Reciprocity.LocalLanglands.CuspidalSupport.JacquetShalikaBound

open NumberField Filter Matrix MeasureTheory
open scoped Classical

noncomputable section
namespace LocalLanglandsTheory
open AutomorphicRepresentationsGL WeilDeligneTheory SymmetricPowerDeduction.Loc
open AutomorphicComparison (Rp GLv)
open CharactersWithLocalConditions (Fld)
open AutomorphicTensorProduct (CF Isob)
open CharactersWithLocalConditions (Gal)

namespace Product
variable {k : Fld}

def entry {s : ℕ} (n : Fin s → ℕ) (i : Fin s) : LGroup k (fun _ => k) n →* unitaryGroup (Fin (n i)) ℂ where
  toFun a := a.left i ((1 : Gal k) : Emb k k)
  map_one' := rfl
  map_mul' a b := congrArg (fun e : Emb k k => a.left i ((1 : Gal k) : Emb k k) * b.left i e) ((subsingleton_quotient (Gal k)).elim _ _)

theorem exists_finiteParameterCharacter_eq_mul [NumberField k] (F : Functoriality) (f : Fin 2 → Isob k) (u : ∀ i, AutomorphicTensorProduct.Unit (f i)) : ∃ Y : Isob k, AutomorphicTensorProduct.Unit Y ∧
    AutomorphicTensorProduct.rank Y = AutomorphicTensorProduct.rank (f 0) * AutomorphicTensorProduct.rank (f 1) ∧
    ∀ P : Ideal (𝓞 Qb), P.IsMaximal → ∀ σ ∈ WW k P, ∀ c, finiteParameterCharacter Y P σ c = finiteParameterCharacter (f 0) P σ c * finiteParameterCharacter (f 1) P σ c := by
  have c (i : Fin 2) : Continuous fun a : Dual k (fun _ => k) (fun i => AutomorphicTensorProduct.rank (f i)) × Gal k => a.1 i ((1 : Gal k) : Emb k k) :=
    (continuous_apply _).comp ((continuous_apply i).comp continuous_fst)
  obtain ⟨Y, unit, rank, fin, -⟩ := F k 2 (fun _ => k) f (fun i => ⟨le_rfl, u i⟩) _
    ((kron _ _).comp ((entry (fun i => AutomorphicTensorProduct.rank (f i)) 0).prod (entry (fun i => AutomorphicTensorProduct.rank (f i)) 1))) (continuous_kron.comp ((c 0).prodMk (c 1)))
  refine ⟨Y, unit, rank, fun P hP σ hσ z => ?_⟩
  obtain ⟨l, hl⟩ := fin P hP
  obtain ⟨right, left, e⟩ := hl (⟨σ, hσ⟩, z)
  have mem : σ ∈ Gal k := (show ((l (⟨σ, hσ⟩, z)).right : GQ) = σ from right) ▸ (l (⟨σ, hσ⟩, z)).right.2
  have t (i : Fin 2) : ((l (⟨σ, hσ⟩, z)).left i ((1 : Gal k) : Emb k k)).val.trace = finiteParameterCharacter (f i) P σ z := by
    have := left i 1 (by simpa only [OneMemClass.coe_one, inv_one, one_mul, mul_one] using mem)
    simpa only [OneMemClass.coe_one, inv_one, one_mul, mul_one, one_smul] using this
  exact e.symm.trans ((trace_kron _).trans (congrArg₂ (· * ·) (t 0) (t 1)))

end Product

theorem j_product (tensor : J_tensor) (h : LocalGlobal) (D : Datum) (hD : D.IsLanglands) : J_product := fun k _ π π' u u' => by
  obtain ⟨-, corr, cons⟩ := h.2 D hD
  have unit {τ : CF k} (w : τ.f.Unitary) : AutomorphicTensorProduct.Unit {τ} := fun _ m => Multiset.mem_singleton.1 m ▸ w
  obtain ⟨Y, uY, rank, tr⟩ := Product.exists_finiteParameterCharacter_eq_mul cons.functoriality ![{π}, {π'}] (Fin.forall_fin_two.2 ⟨unit u, unit u'⟩)
  refine ⟨Y, uY, by simpa [AutomorphicTensorProduct.rank] using rank, fun v => ?_⟩
  have bounded {A : Isob k} (w : AutomorphicTensorProduct.Unit A) : ∀ a ∈ finiteParameter (ptV k v) A, a.2 = 0 :=
    (Small.at_pt (ptV k v) A).2.2 ((corr k).1 A w).choose_spec.2.temperedFin
  have at' (A : Isob k) : finiteParameterCharacter A (ptV k v).P = boundedParameterCharacter (ptV k v) (finiteParameter (ptV k v) A) := (Small.at_pt (ptV k v) A).2.1
  have single (τ : CF k) : finiteParameter (ptV k v) {τ} = τ.f.par (ptV k v) := Multiset.singleton_bind _ _
  rw [← single, ← single]
  refine tensor (ptV k v) _ _ _ (bounded (unit u)) (bounded (unit u')) (bounded uY) fun σ hσ c => ?_
  exact (congrFun₂ (at' Y) σ c).symm.trans ((tr _ (ptV k v).max σ hσ c).trans (congrArg₂ (· * ·) (congrFun₂ (at' {π}) σ c) (congrFun₂ (at' {π'}) σ c)))

end LocalLanglandsTheory
