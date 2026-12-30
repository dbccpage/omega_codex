import Gln.Results.AllFields.Lifts.Reduction
import Gln.Results.AllFields.Lifts.ModelLemmas
import Gln.Results.Clauses.NumberFields.ReciprocityModels.Main

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open NumberField Filter Matrix Complex

noncomputable section
namespace SectionsAndComplements.Close.FunctorialLifts
open MainClauses.ArithmeticGeometry MainClauses.ArithmeticGeometry.Model
open CharactersWithLocalConditions (Fld)
open AutomorphicRepresentation (Fam)
open AutomorphicTensorProduct (Isob)

namespace Lifts
variable {ε : LocalCorrespondence.EpsilonFactorFunction} {rec : LocalCorrespondence.Rec} {k : Fld} [NumberField k] {F : Type} [Field F] [NumberField F] {σ : k ≃+* F} {n m : ℕ} {ψ : Fam F n} {A Y : Isob k} (p : Forms rec σ)
include p

theorem exists_has (rk : AutomorphicTensorProduct.rank Y = m) : ∃ χ : Fam F m, Has σ χ Y := rk ▸ p.exist Y

theorem one_of {P : Fam F m → Prop} (rk : AutomorphicTensorProduct.rank Y = m) (h : ∀ χ, P χ ↔ Has σ χ Y) : One P :=
  (exists_has p rk).imp fun χ c χ' => (h χ').trans ((p.unique _ χ Y c).2.1 χ')

theorem single (a : Has σ ψ A) (x : ℝ) : Isobaric rec ψ {x} ↔ AutomorphicTensorProduct.Unit (A.map (normTwist (-x : ℝ))) := by
  refine ((p.isobaric n ψ).1 {x}).2.trans ⟨fun ⟨B, b, u⟩ π mem => ?_, fun u => ⟨A, a, fun π mem => ⟨x, rfl, u _ (Multiset.mem_map_of_mem _ mem)⟩⟩⟩
  obtain rfl := (p.unique n ψ A a).2.2.1 B b
  obtain ⟨π', mem', rfl⟩ := Multiset.mem_map.1 mem
  obtain ⟨y, e, w⟩ := u π' mem'
  exact (show y = x from e) ▸ w

theorem unit (a : Has σ ψ A) : Isobaric rec ψ {0} ↔ AutomorphicTensorProduct.Unit A :=
  (p.isobaric n ψ).2.2.trans ⟨fun ⟨B, b, u⟩ => (p.unique n ψ A a).2.2.1 B b ▸ u, fun u => ⟨A, a, u⟩⟩

theorem lift_has (M : Models ε rec F) {r : GL (Fin n) ℂ →* GL (Fin m) ℂ} (alg : FunctorialOperations.IsAlgebraic r) (a : Has σ ψ A) (y : FunctorialOperations.IsLift r A Y) (χ) : IsLift r ψ χ ↔ Has σ χ Y :=
  ((M k σ n ψ A a).lift m r χ alg).trans ⟨fun ⟨_, c, y'⟩ => (Side.lifts k n m r A alg (p.unique n ψ A a).1).2.2.2.1.unique y' y ▸ c, fun c => ⟨Y, c, y⟩⟩

theorem tensor_has {ψ' : Fam F m} {B : Isob k} (f : LocalFactors ε σ ψ A) (a : Has σ ψ A) (b : Has σ ψ' B) (y : FunctorialOperations.IsProduct A B Y) (χ) : ψ.IsTensorFamily ψ' χ ↔ Has σ χ Y := by
  have t (χ) (c : Has σ χ Y) : ψ.IsTensorFamily ψ' χ := (f.tensor m ψ' B χ Y b c).2 ⟨y.fin, y.real, y.complex⟩
  refine ⟨fun x => ?_, t χ⟩
  obtain ⟨χ₀, c⟩ := exists_has p (m := n * m) (((((exactOperations.2.2.2.1 k A).1 B).2 Y).2 y).1.trans (congrArg₂ (· * ·) (p.unique n ψ A a).1 (p.unique m ψ' B b).1))
  exact ((p.unique _ χ₀ Y c).2.1 χ).2 ((inputs.relations F).1 n m ψ ψ ψ' ψ' χ₀ χ (((p.unique n ψ A a).2.1 ψ).1 a) (((p.unique m ψ' B b).2.1 ψ').1 b) (t χ₀ c) x)
end Lifts
open Lifts

theorem a_lifts (M : A_models) : A_lifts := fun x ε rec L F _ _ n m r ψ alg iso => by
  have D := (models.2.2.2.2 x ε rec L).1
  have FL := exactLiftsMore.2.2.2.2.2.1
  have MF := M x ε rec L F
  obtain ⟨k, _, ⟨σ⟩⟩ := inputs.models.1 F
  have p := (D k F σ).1
  have lf (n) (ψ : Fam F n) (A) (a : Has σ ψ A) := ((D k F σ).2.2 n ψ A a).1
  obtain ⟨A, a⟩ := (p.isobaric n ψ).2.1.1 iso
  have rk := (p.unique n ψ A a).1
  obtain ⟨-, -, -, ⟨Y, y, one⟩, l⟩ := Side.lifts k n m r A alg rk
  obtain ⟨i, du, d₁, d₂, cp, tn, -⟩ := FL k n m r A Y alg rk y
  have h := lift_has p MF alg a y
  have ex {n m} {r : GL (Fin n) ℂ →* GL (Fin m) ℂ} {A} (alg : FunctorialOperations.IsAlgebraic r) (rk : AutomorphicTensorProduct.rank A = n) := (Side.lifts k n m r A alg rk).2.2.2.1.exists
  refine ⟨one_of p ((l Y).2 y).1 h, (lift_has p MF (r := .id _) SatoTateMaximalCompact.ZariskiClosure.entry_mem a i ψ).2 a, fun χ => ⟨(h χ).trans ⟨fun c => ⟨(p.isobaric m χ).2.1.2 ⟨Y, c⟩, _, _,
    ((MF k σ n ψ A a).frobenius _).2 (.of_forall fun _ => rfl), ((MF k σ m χ Y c).frobenius _).2 (.of_forall fun _ => rfl), (eventually_equiv (AutomorphicRepresentationsGL.plE σ) _).2 ((l Y).1.1 y)⟩,
    fun ⟨j, b, b', f, f', w⟩ => ?_⟩, fun c => ?_⟩⟩
  · obtain ⟨Z, z⟩ := (p.isobaric m χ).2.1.1 j
    refine one Z ((l Z).1.2 ((eventually_equiv (AutomorphicRepresentationsGL.plE σ) _).1 ?_)) ▸ z
    filter_upwards [((MF k σ n ψ A a).frobenius _).1 f, ((MF k σ m χ Z z).frobenius _).1 f', w] with v e e' w
    rwa [← e, ← e']
  have lift := c
  replace c := (h χ).1 c
  refine ⟨fun u => (unit p c).2 (((l Y).2 y).2 ((unit p a).1 u)).1, fun x d deg => ⟨fun u => (single p c _).2 ?_, fun ψ' χ' t => ?_⟩,
    fun χ' => ⟨(lift_has p MF du a d₁ χ').trans ((lf m χ Y c).dual χ').symm, fun ψ' d => (lift_has p MF alg (((lf n ψ A a).dual ψ').1 d) d₂ χ').trans ((lf m χ Y c).dual χ').symm⟩,
    fun l' r' Z alg' => ?_, fun m' r' χ' t Z alg' c' e => ?_, fun ι _ d t φ b e => ?_, fun K _ _ _ ψ' Z res => ?_⟩
  · have := (((Side.lifts k n m r _ alg ((FunctorialOperations.rank_twist ..).trans rk)).2.2.2.2 _).2 (Side.lift_twist alg rk y (-x) deg)).2 ((single p a x).1 u)
    rw [← mul_neg]
    exact this.1
  · exact (lift_has p MF alg (((MF k σ n ψ A a).twist x ψ').1 t) (Side.lift_twist alg rk y x deg) χ').trans ((MF k σ m χ Y c).twist _ χ').symm
  · obtain ⟨W, w⟩ := ex alg' ((l Y).2 y).1
    exact (lift_has p MF (cp l' r' alg').1 a (((cp l' r' alg').2 W).1 w) Z).trans (lift_has p MF alg' c w Z).symm
  · obtain ⟨Y', y'⟩ := ex alg' rk
    obtain ⟨al, q⟩ := (tn m' r' Y' alg' y').2.2.1 t e
    obtain ⟨W, w⟩ := ex al rk
    exact (lift_has p MF al a w Z).trans (tensor_has p (lf m χ Y c) c ((lift_has p MF alg' a y' χ').1 c') ((q W).1 w) Z).symm
  · choose B hB using fun i => ex (b i).1 rk
    exact ((MF k σ m χ Y c).sum ι d φ B fun i => (lift_has p MF (b i).1 a (hB i) _).1 (b i).2).1.2 (Side.lift_sum alg rk y (fun i => ⟨(b i).1, hB i⟩) e)
  · obtain ⟨f, k', _, _, le, s, σ', cm⟩ := inputs.models.2.1 F K
    have p := (D f F s).1
    have q := (D k' K σ').1
    obtain ⟨A, a⟩ := (p.isobaric n ψ).2.1.1 iso
    obtain ⟨Y, c, y⟩ := ((MF f s n ψ A a).lift m r χ alg).1 lift
    obtain ⟨B, b, -, -, hb⟩ := res_has inputs cm p q a
    obtain ⟨W, w, -, -, hw⟩ := res_has inputs cm p q c
    exact (lift_has q (M x ε rec L K) alg (hb ψ' res) (((FL f n m r A Y alg (p.unique n ψ A a).1 y).2.2.2.2.2.2 k' le B W b).2 w) Z).trans ⟨fun z => res_of inputs cm c z w, hw Z⟩

end SectionsAndComplements.Close.FunctorialLifts
