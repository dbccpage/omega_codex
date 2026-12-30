import Gln.GaussianModel.FormsAsCovers.MainTheorem.Fibres.Refinement.BoxSums
import Gln.GaussianModel.FormsAsCovers.MainTheorem.FarBound.Local.Line.DefectRanks

set_option backward.isDefEq.respectTransparency false

noncomputable section
namespace FormsAsCovers.Summit.Fibres.Finer
open CategoryTheory Limits RamanujanBound RamanujanBound.Axes Filter Topology Transport Finset Robustness.Ranks Generic
open Rate.Fast (HasRows)
open scoped NNReal ENNReal

attribute [local instance] Abelian.hasFiniteBiproducts

@[nolint unusedArguments] def RescaledLength (_ : ℝ≥0) (R : Type) := R

variable {G B S : Type} [AddCommGroup G] [DecidableEq G] [Ring B] [SetLike S B] [AddSubgroupClass S B] {𝒜 : G → S} [GradedRing 𝒜] {r : ℕ}
  {𝔸 : Axes 𝒜 r} {R : Type} [Ring R] [BigLength R] (c : ℝ≥0)

instance : Ring (RescaledLength c R) := ‹Ring R›
instance [Algebra ℚ R] : Algebra ℚ (RescaledLength c R) := ‹Algebra ℚ R›

instance : BigLength (RescaledLength c R) where
  elen M := c * elen (R := R) M
  elength_zero z := (congrArg _ (BigLength.elength_zero (R := R) z)).trans (mul_zero _)
  elength_add S e := (congrArg _ (BigLength.elength_add (R := R) S e)).trans (mul_add ..)
  elength_le_iSup_fg M := (mul_le_mul_right (BigLength.elength_le_iSup_fg (R := R) M) _).trans_eq (by simp only [ENNReal.mul_iSup]; rfl)
  elength_pi_le M := (mul_le_mul_right (BigLength.elength_pi_le (R := R) M) _).trans_eq ENNReal.tsum_mul_left.symm
  elength_le_iSup_quot M N a b := (mul_le_mul_right (BigLength.elength_le_iSup_quot (R := R) M N a b) _).trans_eq (ENNReal.mul_iSup ..)
  elength_limOne_le M f := (mul_le_mul_right (BigLength.elength_limOne_le (R := R) M f) _).trans_eq ENNReal.tsum_mul_left.symm

variable {V : GrMod 𝒜 (ModuleCat.{0} R)} (fin : HasRows V) {α β : Type} [Fintype α] [Fintype β] (a : α → G) (b : β → G) (s : α → β → B)

def mapMatrix {C D : Type*} [Category C] [Abelian C] [Category D] [Abelian D] (F : C ⥤ D) [F.Additive] {X : α → C} {Y : β → C} (f : ∀ i j, X i ⟶ Y j) :
    Arrow.mk (F.map (biproduct.matrix f)) ≅ Arrow.mk (biproduct.matrix fun i j => F.map (f i j)) := Arrow.isoMk (F.mapBiproduct X) (F.mapBiproduct Y) <| .symm <|
  (Iso.inv_comp_eq _).1 (biproduct.hom_ext' _ _ fun i => biproduct.hom_ext _ _ fun j => by simp [Functor.mapBiproduct_hom, Functor.mapBiproduct_inv, ← Functor.map_comp, Function.comp_def])

theorem mrank_spaces : mrank a b s (Generic.spaces fin) = (Grand.ParametrisedFamilies.gauge R (matrix V a b s).range ⊥).toReal :=
  (Language.Thick.rank_eq_erank _ (biproduct.matrix fun i j => V.act (a i) (b j) (s i j))
    (mapMatrix (GenericFibreTheory.Rational.isFinite R).ι (fun i j => (Generic.spaces fin).act (a i) (b j) (s i j)) ≪≫ (mapMatrix (GenericFibreTheory.Rational.toQuot R) fun i j => V.act (a i) (b j) (s i j)).symm)).trans
      (congrArg _ (erank_matrix ..))

variable (V) in
def weigh : GrMod 𝒜 (ModuleCat.{0} (RescaledLength c R)) := V

include fin in
theorem hasRows_weigh : HasRows (weigh c V) := fun a => ENNReal.mul_ne_top ENNReal.coe_ne_top (fin a)

variable (Y X : Generic.Part V)

def reweighted : GrMod 𝒜 (GenericFibreTheory.Rational.Spaces (RescaledLength c R)) := Generic.Part.sp (V := weigh c V) Y X (hasRows_weigh c fin)

theorem mrank_reweighted : mrank a b s (reweighted c fin Y X) = c * mrank a b s (Y.sp X fin) :=
  (mrank_spaces ..).trans ((ENNReal.toReal_mul (a := c) (b := Grand.ParametrisedFamilies.gauge R (matrix (Y.mod X) a b s).range ⊥)).trans (congrArg _ (mrank_spaces ..).symm))

theorem len_reweighted (a) : len ((reweighted c fin Y X).obj a) = c * (Grand.ParametrisedFamilies.gauge R (Y.row a) (X.row a)).toReal :=
  (Generic.Part.len_subquotient_eq ..).trans (ENNReal.toReal_mul (a := c) (b := Grand.ParametrisedFamilies.gauge R (Y.row a) (X.row a)))

theorem rank_reweighted (a b s) : rank ((reweighted c fin Y X).act a b s) = c * rank ((Y.sp X fin).act a b s) := by
  simpa only [mrank_unit] using mrank_reweighted c fin (fun _ : Unit => a) (fun _ : Unit => b) (fun _ _ => s) Y X

theorem defect_weightedDivisor (a) : koszulHomologyLength₃ 𝔸 (reweighted c fin Y X) a = c * koszulHomologyLength₃ 𝔸 (Y.sp X fin) a := by
  have key (p q a b) : Far.Line.deltaRank 𝔸 (reweighted c fin Y X) p q a b = c * Far.Line.deltaRank 𝔸 (Y.sp X fin) p q a b := mrank_reweighted c fin (fun _ => a) (fun _ => b) ..
  simp only [Far.Line.flaw_eq_sum_ranks, key, len_reweighted, Generic.Part.len_subquotient_eq, mul_sum]
  exact sum_congr rfl fun _ _ => by ring

end FormsAsCovers.Summit.Fibres.Finer
