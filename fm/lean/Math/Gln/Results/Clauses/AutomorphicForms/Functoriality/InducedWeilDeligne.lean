import Gln.Results.Clauses.AutomorphicForms.Functoriality.Steps
import Gln.Results.Clauses.AutomorphicForms.Functoriality.PropertiesStatement
import Gln.Results.Clauses.AutomorphicForms.IsobaricReciprocity.SemisimpleDecomposition
import Gln.Results.Clauses.AutomorphicForms.IsobaricReciprocity.BrauerNesbitt
import Gln.Reciprocity.RegularWeight.PadicGroups.LocalLanglands.InductionAndRestriction
import Gln.Functoriality.SmallRank.GaloisRepresentations.WeilDeligne.LFactorSpecial
import Gln.Functoriality.SmallRank.AutomorphicForms.CMFields.GlobalInduction

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open NumberField Matrix

noncomputable section
namespace MainClauses.ArithmeticGeometry.FunctorialOperations
open AutomorphicRepresentationsGL WeilDeligneTheory SymmetricPowerDeduction.Loc

namespace Induced

variable {r k : ℕ} {d : Fin k → ℕ} (D : IsobaricReciprocityDirectSums.Split ℂ r d)

def blocks : (∀ i, LocalLanglandsTheory.Mat (d i)) →ₐ[ℂ] LocalLanglandsTheory.Mat r := .ofLinearMap
  { toFun M := ∑ i, D.s i * M i * D.p i
    map_add' M M' := by simp only [Pi.add_apply, Matrix.mul_add, Matrix.add_mul, Finset.sum_add_distrib]
    map_smul' c M := by simp only [Pi.smul_apply, Matrix.mul_smul, Matrix.smul_mul, Finset.smul_sum, RingHom.id_apply] }
  ((Finset.sum_congr rfl fun i _ => congrArg (· * D.p i) (Matrix.mul_one _)).trans D.sum)
  fun M M' => by
    change ∑ i, D.s i * (M i * M' i) * D.p i = (∑ i, D.s i * M i * D.p i) * ∑ i, D.s i * M' i * D.p i
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← Matrix.mul_assoc (∑ i, _), ← Matrix.mul_assoc (∑ i, _), (IsobaricReciprocityDirectSums.SemiLin.on_sum D M i).2, Matrix.mul_assoc (D.s i) (M i)]

variable {x : Pt}

def sum (V : ∀ i, ComplexWeilDeligne x (d i)) : ComplexWeilDeligne x r where
  ρ := (blocks D).toMonoidHom.comp (MonoidHom.pi fun i => (V i).ρ)
  N := blocks D fun i => (V i).N
  smooth := by
    choose N f h using fun i => (V i).smooth
    obtain ⟨M, g, -, a⟩ := exists_big N f
    exact ⟨M, g, fun w i j => (congrArg (blocks D) (funext fun l => h l w i (a l j))).trans (map_one _)⟩
  nil := by
    choose a h using fun i => (V i).nil
    exact IsNilpotent.map ⟨∑ i, a i, funext fun i => pow_eq_zero_of_le (Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)) (h i)⟩ (blocks D)
  rel w := by
    change blocks D _ * _ = _ • (_ * blocks D _)
    rw [← map_mul, ← map_mul, ← map_smul]
    exact congrArg (blocks D) (funext fun i => (V i).rel w)

theorem wd_sum (V : ∀ i, ComplexWeilDeligne x (d i)) : D.WD (sum D V) V := ⟨IsobaricReciprocityDirectSums.SemiLin.on_sum D _, fun w => IsobaricReciprocityDirectSums.SemiLin.on_sum D fun i => (V i).ρ w⟩

variable {y : Fin k → Pt} {s : Fin k → LocalLanglandsTheory.GQ} {n m : ℕ} {V : ∀ i, ComplexWeilDeligne (y i) n}

theorem exists_sum (o : ∀ i, Ov x (y i) (s i)) (f : ∀ i, (V i).IsFrobeniusSemisimple) : ∃ (U : ComplexWeilDeligne x (∑ i, (y i).W.relIndex (WW x.k (y i).P) * n)) (j : Fin k → _), U.IsFrobeniusSemisimple ∧
    (∀ i, WeilDeligneDictionary.IsWeilDeligneIntertwiner x (y i) (s i) (V i) U (j i)) ∧ ⨆ i, ⨆ w, LinearMap.range (U.ρ w * j i).mulVecLin = ⊤ := by
  choose U j a b c using fun i => WeilDeligneDictionary.inducedWeilDeligneExistence_holds x (y i) (s i) n (V i) (o i) (f i)
  obtain ⟨D⟩ := IsobaricReciprocityDirectSums.SemiLin.nonempty_split (E := ℂ) (n := fun i => (y i).W.relIndex (WW x.k (y i).P) * n) rfl
  have e := wd_sum D U
  have t (i) (w) : (sum D U).ρ w * (D.s i * j i) = D.s i * ((U i).ρ w * j i) := by
    rw [← Matrix.mul_assoc, (e.2 w i).2, Matrix.mul_assoc]
  refine ⟨sum D U, fun i => D.s i * j i, IsobaricReciprocityDirectSums.frobeniusSemisimpleDirectSum_holds x ℂ _ _ _ D _ U e a, fun i => ⟨?_, fun w' w h => ?_⟩, eq_top_iff.2 fun v _ => ?_⟩
  · rw [← Matrix.mul_assoc, (e.1 i).2, Matrix.mul_assoc, (b i).1, Matrix.mul_assoc]
  · rw [t, (b i).2 w' w h, Matrix.mul_assoc]
  · rw [← IsobaricReciprocityDirectSums.SemiLin.sum_mulVec_eq D v]
    refine Submodule.sum_mem _ fun i _ => Submodule.mem_iSup_of_mem i ?_
    simp only [t, mulVecLin_mul (D.s i), LinearMap.range_comp, ← Submodule.map_iSup, c i]
    exact ⟨_, Submodule.mem_top, rfl⟩

theorem of_par (o : ∀ i, Ov x (y i) (s i)) (f : ∀ i, (V i).IsFrobeniusSemisimple) {U : ComplexWeilDeligne x m} (u : U.IsFrobeniusSemisimple) (p : U.par = ∑ i, indP x (y i) (s i) (V i).par) :
    m = ∑ i, (y i).W.relIndex (WW x.k (y i).P) * n ∧ ∃ j : Fin k → Matrix (Fin m) (Fin n) ℂ,
      (∀ i, WeilDeligneDictionary.IsWeilDeligneIntertwiner x (y i) (s i) (V i) U (j i)) ∧ ⨆ i, ⨆ w, LinearMap.range (U.ρ w * j i).mulVecLin = ⊤ := by
  obtain ⟨U', j, a, b, c⟩ := exists_sum o f
  have q := (WeilDeligneDictionary.indPar x _ y s n _ V U' j (fun i => ⟨o i, b i⟩) rfl c).trans p.symm
  obtain rfl : m = _ := (P.par_dim U).symm.trans ((congrArg _ q.symm).trans (P.par_dim U'))
  obtain ⟨X, hN, hρ⟩ := (P.parFacts.inj x _ U' U).2 a u q
  have t (i) (w) : U.ρ w * (X.val * j i) = X.val * (U'.ρ w * j i) := by
    rw [← Matrix.mul_assoc, ← hρ, Matrix.mul_assoc]
  refine ⟨rfl, fun i => X.val * j i, fun i => ⟨?_, fun w' w h => ?_⟩, eq_top_iff.2 fun v _ => ?_⟩
  · rw [← Matrix.mul_assoc, ← hN, Matrix.mul_assoc, (b i).1, Matrix.mul_assoc]
  · rw [t, (b i).2 w' w h, Matrix.mul_assoc]
  · simp only [t, mulVecLin_mul X.val, LinearMap.range_comp, ← Submodule.map_iSup, c]
    exact ⟨X⁻¹.val *ᵥ v, Submodule.mem_top, by rw [mulVecLin_apply, mulVec_mulVec, X.mul_inv, one_mulVec]⟩

end Induced

theorem inducedWeilDeligne (W : St_wd) (I : Transfer.Induction) (J : ForPairs Induction) : ForPairs InducedWeilDeligne := by
  intro F _ i ℓ n _ σ ρ A C k _ c h res hr m τ ind v U V hV hU
  obtain ⟨-, cor, par, -⟩ := ((J F i ℓ n σ ρ A C k c h).2 res hr).2 m τ ind
  obtain ⟨B, hB, -⟩ := (I k F h A).1
  let e := (finite_placeLiesOver h v).toFinset.equivFin.symm
  have sum {M : Type} [AddCommMonoid M] (g : AutomorphicTensorProduct.Pl F → M) : ∑ w ∈ (finite_placeLiesOver h v).toFinset, g w = ∑ a, g (e a) :=
    (Finset.sum_coe_sort _ g).symm.trans (e.sum_comp fun a => g a).symm
  have ov (a) : PlaceLiesOver₆ h v (e a) := (finite_placeLiesOver h v).mem_toFinset.1 (e a).2
  have inj : Function.Injective fun a => (e a).1 := Subtype.val_injective.comp e.injective
  obtain ⟨dim, j, map, span⟩ := Induced.of_par (V := fun a => V (e a)) (fun a => AutomorphicRepresentationsGL.CM.liesOver_point_of_placeLiesOver (ov a)) (fun a => ((C.weilDeligne _).2 _ (hV _)).1)
    ((((cor B).2 hB).weilDeligne v).2 U hU).1 ((par v U V hV hU).trans (sum _))
  refine ⟨dim.trans ((Finset.sum_congr rfl fun a _ => mul_comm _ _).trans (sum fun w => n * (ptV F w).W.relIndex (WW k (ptV F w).P)).symm), Function.extend (fun a => (e a).1) j 0, fun w o => ?_,
    top_le_iff.1 (span.ge.trans (iSup_le fun a => le_iSup₂_of_le (e a).1 (ov a) (by rw [inj.extend_apply])))⟩
  obtain ⟨a, rfl⟩ : ∃ a, (e a).1 = w := ⟨e.symm ⟨w, (finite_placeLiesOver h v).mem_toFinset.2 o⟩, congrArg Subtype.val (e.apply_symm_apply _)⟩
  obtain ⟨T, t, -⟩ := W.restriction _ _ _ _ U (AutomorphicRepresentationsGL.CM.liesOver_point_of_placeLiesOver o)
  rw [inj.extend_apply]
  refine ⟨T, t, t.2 ▸ (map a).1, fun g => ?_⟩
  obtain ⟨g', a', b'⟩ := t.1 g
  rw [b']
  exact (map a).2 g g' (by rw [a']; group)

end MainClauses.ArithmeticGeometry.FunctorialOperations
