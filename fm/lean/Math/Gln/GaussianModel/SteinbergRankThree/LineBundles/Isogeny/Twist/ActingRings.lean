import Gln.GaussianModel.SteinbergRankThree.LineBundles.Isogeny.Twist.Defs
noncomputable section
namespace SteinbergRankThree.Isogeny
open GaussianFoundations Maass RankTwoForms Half Lam Bundles MulOpposite
variable [Datum] {σ : Scale} {K : Lin} [Tensor K] [ValuedField K] {B J P : Type} [Leaf P] {S : Set Site} {a b : Bop K}

variable (K S) in
def integralOperatorsOn : Subring (Bop K) where
  carrier := {a | a.On S ∧ ‖a‖ ≤ 1}
  zero_mem' := by simp
  one_mem' := by simp
  neg_mem' h := ⟨h.1.neg, by simpa using h.2⟩
  add_mem' {a b} h k := ⟨h.1.add k.1, (UnitBallSubring₆ K).add_mem (x := op a) (y := op b) h.2 k.2⟩
  mul_mem' {a b} h k := ⟨h.1.mul k.1, (UnitBallSubring₆ K).mul_mem (x := op b) (y := op a) k.2 h.2⟩

variable [AdicField σ K]

variable (K S) in
def constOn : Cl →+* integralOperatorsOn K S := (algebraMap Cl _).codRestrict _ fun c =>
  ⟨on_scalarOp .., by simpa [Algebra.smul_def] using Bop.norm_smul_le c (1 : Bop K)⟩

variable (L : Jets K P)

@[simps] def leftOn (o : Disjoint S L.chart.sites) : integralOperatorsOn K S →+* L.End where
  toFun a := L.left a.1
  map_one' := Jets.left_one
  map_zero' := Jets.left_zero
  map_mul' a b := (Jets.Off.of_on a.2.1 o).left_mul (.of_on b.2.1 o)
  map_add' a b := (Jets.Off.of_on a.2.1 o).left_add (.of_on b.2.1 o)

theorem left_scalar (o : a.On ∅) (s : L.Fun) : L.left a s = op a • s :=
  Jets.Fun.ext fun z => ((Jets.Off.of_on o (by simp)).left_apply s z).trans (o.central _)

theorem commute_left_scalar (o : a.On ∅) (Φ : L.End) : Commute Φ (L.left a) := LinearMap.ext fun s => by simp [left_scalar L o]

theorem left_const (y : P → Clˣ) (c : Cl) : L.left (algebraMap Cl _ c) = L.fineMul y fun _ => c :=
  LinearMap.ext fun s => (left_scalar L (on_scalarOp ..) s).trans (Jets.fine_const c s).symm

variable [Tate]

def gaussPoint : Pt (gaussians Clˣ) :=
  ⟨⟨_, (Tate.isSystem.theta 0).isGaussian⟩, ⟨_, (Tate.isSystem.theta 1).isGaussian⟩, ⟨_, Tate.isTheta.isGaussian⟩⟩

theorem gaussPoint_lies : gaussPoint.Lies (algebraMap Cl _ Tate.t) := Subtype.ext (funext Tate.uniformises.lies)

theorem finePoint_x (y : P → Clˣ) : (finePoint L y).x = fun k => L.fineMul y fun w => (Tate.point w).x k := by ext k : 1; fin_cases k <;> rfl

namespace TwistData₂
variable (D : TwistData₂ K B J) (b : B)

def lift (l : D.sites (.inl b) ⊆ S) : Coeffs (integralOperatorsOn K S) :=
  have m {a} (h : a ∈ (D.u b).entries) : a ∈ integralOperatorsOn K S := ⟨(D.on_u b a h).mono l, D.norm_u b a h⟩
  ⟨fun k => ⟨(D.u b).η k, m (.inl (.inl (.inl ⟨k, rfl⟩)))⟩, fun k => ⟨(D.u b).η' k, m (.inl (.inl (.inr ⟨k, rfl⟩)))⟩,
    .of fun i j => ⟨(D.u b).x i j, m (.inl (.inr ⟨(i, j), rfl⟩))⟩, .of fun i j => ⟨(D.u b).y i j, m (.inr ⟨(i, j), rfl⟩)⟩⟩

theorem isIsogeny_lift (l) : (D.lift b l).IsIsogeny (constOn K S Tate.t) := .of_map (integralOperatorsOn K S).subtype_injective (D.isIsogeny b)

end TwistData₂
end SteinbergRankThree.Isogeny
