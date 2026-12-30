import Gln.GaussianModel.RankTwo.Points.FarLegs
import Gln.GaussianModel.RankTwo.Points.Line.Defs
import Gln.GaussianModel.RankTwo.Lattices.Defs
import Mathlib.RingTheory.RootsOfUnity.AlgebraicallyClosed

noncomputable section
namespace RankTwoForms.Points
open GaussianFoundations GaussianFoundations.Galois Maass Planes Filter Topology ValuedField Finset
open Lattices hiding move
open GaussianFoundations.Motives (Qbar)
open scoped MatrixGroups

section
variable (p : RayPrime) {X : Sort*}

def farLine (g : G) : Lattices.Lat := (g * hop p.leg⁻¹ : G)

def farOmega (i j : Fin 2) : Qbar := datum.emb (omegaMat (-p.cls) i j)

open Classical in
def farShift (α : Qbar) : FldInt := if farOmega p 0 0 = farOmega p 1 0 * α then 1 else 0

def farMat (α : Qbar) : G := hop p.leg⁻¹ * ofInt (.slide (farShift p α))

def farDir (α : Qbar) : Qbar := (farOmega p 1 1 * α - farOmega p 0 1) /
  (farOmega p 0 0 - farOmega p 1 0 * α - intEmb (auxMu * farShift p α) * (farOmega p 1 1 * α - farOmega p 0 1))

abbrev onFar (A : G → Qbar → X) (g : G) (α : Qbar) : X := A (g * farMat p α) (farDir p α)

def ofLine (B : G) (z : Qbar) : G × Qbar := (B * (hop p.leg⁻¹)⁻¹, (farOmega p 0 0 * z + farOmega p 0 1) / (farOmega p 1 0 * z + farOmega p 1 1))

def gaussRoot (p : ℕ) : Qbar := (HasEnoughRootsOfUnity.exists_primitiveRoot Qbar (p ^ p + 1)).choose

abbrev gaussAt (g : G) (k : ℕ) : G × Qbar := ofLine p (basis (farLine p g)) (gaussRoot p ^ k)

def OnRow (α : Qbar) : Prop := ∃ m u : FldInt, u ∉ p.asIdeal ∧ α = intEmb p.gen * intEmb m / intEmb u

theorem OnRow.int (m) : OnRow p (intEmb p.gen * intEmb m) := ⟨m, 1, Ideal.one_notMem _, by simp⟩

theorem OnRow.zero : OnRow p 0 := by simpa using OnRow.int p 0

@[simp] theorem farLine_ofLine (B z) : farLine p (ofLine p B z).1 = B := by simp [farLine, ofLine]

@[simp] theorem mk_mul_farMat (g α) : ((g * farMat p α : G) : Lattices.Lat) = farLine p g := QuotientGroup.eq.2 (by simp [farMat, mul_assoc, -ofInt_slide])

variable [h : p.Principal]

theorem map_leg_inv_eq_dil : hop p.leg⁻¹ = dil p.leg⁻¹ := hop_eq_dilation_of_class_eq_zero (neg_eq_zero.2 h.cls_eq)
theorem farLine_eq (g) : farLine p g = (g * dil p.leg⁻¹ : G) := by rw [farLine, map_leg_inv_eq_dil]
@[simp] theorem farOmega_eq (i j) : farOmega p i j = if i = j then 1 else 0 := by fin_cases i <;> fin_cases j <;> simp [farOmega, h.cls_eq]
@[simp] theorem farShift_eq (α) : farShift p α = 0 := by simp [farShift]
@[simp] theorem farMat_eq (α) : farMat p α = dil p.leg⁻¹ := by simp [farMat, map_leg_inv_eq_dil]
@[simp] theorem farDir_eq (α) : farDir p α = α := by simp [farDir]
theorem onFar_eq (A : G → Qbar → X) (g) : onFar p A g = A (g * dil p.leg⁻¹) := funext fun _ => by simp [onFar]
theorem ofLine_eq (B z) : ofLine p B z = (B * dil p.leg, z) := by simp [ofLine, map_leg_inv_eq_dil, dil_inv]

end

namespace Rows
variable {τ : Scale} {L : Lin} [World L] (W : AllFields τ L) {I ι : Type} [Finite ι] (l : Filter I) (p : I → ℕ)

structure IsFormula (A : I → G → Qbar → L.Sub ι) : Prop where
  on : ∃ S : Set Site, S.Countable ∧ ∀ i B z, On S (A i B z)
  holder : ∃ C, ∀ i v B z, dist (A i (v * B) z) (A i B z) ≤ C * √(Lattices.move v)
  basis : ∀ᶠ i in l, ∀ B (γ : IntMat) (α α' : Qbar), (intEmb (γ 1 0) * α + intEmb (γ 1 1)) * α' = intEmb (γ 0 0) * α + intEmb (γ 0 1) →
    A i (B * ofInt γ) α = A i B α'
  rational : ∀ᶠ s : ℝ in atTop, ∃ n, ∀ᶠ i in l, ∀ B, Line.IsRational W s⁻¹ (s * p i) n (A i B)

def TiltLe (A : I → G → Qbar → L.Sub ι) (Λ d : ℝ) : Prop :=
  ∀ B, ∀ᶠ i in l, ∀ᶠ ζ : ℕ in atTop, tiltHt (Λ * (p i * Real.log ζ)) (A i B ζ) ≤ d * (p i * Real.log ζ)

end Rows

namespace Far
variable {τ : Scale} {L : Lin} [World L] [Sheaves L] [Places L] {W : AllFields τ L} (F : Far W) {ι : Type} [Finite ι]

def index : Weight (F.I → ℕ) := .ulim F.𝒰 fun i => slopes (F.p i)

instance : F.index.IsMean := inferInstanceAs (Weight.ulim _ _).IsMean

def gaussPt (g : F.I → G) (k : F.I → ℕ) : F.Pt := fun i => gaussAt (F.p i) (g i) (k i)

theorem gaussPt_eq [F.Principal] (g k) : F.gaussPt g k = fun i => (basis (farLine (F.p i) (g i)) * dil (F.p i).leg, gaussRoot (F.p i) ^ k i) :=
  funext fun _ => ofLine_eq ..

def gauss : Weight F.Pt := (F.w.prod F.index).map fun a => F.gaussPt (fun i => (a.1 i).1) a.2

instance : F.gauss.IsMean := inferInstanceAs (Weight.map _ _).IsMean

def valueOf (A : F.I → G → Qbar → L.Sub ι) (z : F.Pt) : F.K.Sub ι := F.limit.lim fun i => onFar (F.p i) (A i) (z i).1 (z i).2

theorem valueOf_eq [F.Principal] (A : F.I → G → Qbar → L.Sub ι) (z) : F.valueOf A z = F.limit.lim fun i => A i ((z i).1 * dil (F.p i).leg⁻¹) (z i).2 := by
  simp [valueOf, onFar]

def Algebraic (l : Filter F.Pt) (B : F.Pt → F.K.Sub ι) (d : ℝ) : Prop :=
  ∀ Λ > 0, ∀ δ > 0, ∃ A, Rows.IsFormula W F.𝒰 (F.p ·) A ∧ Rows.TiltLe F.𝒰 (F.p ·) A Λ (d + δ) ∧ ∀ᶠ z in l, dist (B z) (F.valueOf A z) ≤ δ

def IsRandomRow {Ω : Type} (w : Weight Ω) (g : Ω → F.I → G) : Prop :=
  ∀ f : F.I → Lattices.Lat × Lattices.Lat → ℝ, (∀ i, Measurable (f i)) → ∀ C, (∀ i x, |f i x| ≤ C) →
    Tendsto (fun i => (∫ Λ, ∑ j, f i (Λ, neighbourLattice₂ (F.p i) Λ j)) / ((F.p i : ℕ) + 1)) F.𝒰
      (𝓝 (w fun ω => ultrafilterLimitMean F.𝒰 fun i => f i (farLine (F.p i) (g ω i), g ω i)))

structure Row (l : Filter F.Pt) (Ω α : Type) where
  mean : Weight Ω
  [isMean : mean.IsMean]
  basis : Ω → F.I → G
  dir : Ω → α → F.I → Qbar
  random : F.IsRandomRow mean basis
  onRow (a) : ∀ᶠ ω in mean.ae, ∀ᶠ i in F.𝒰, OnRow (F.p i) (dir ω a i)
  mem (a) : Tendsto (fun ω i => (basis ω i, dir ω a i)) mean.ae l
  gauss : Tendsto (fun x => F.gaussPt (basis x.1) x.2) (mean.prod F.index).ae l

attribute [instance] Row.isMean

def explicit {Q : Width τ} (Φ : Frame W Q) (κ : Type) [Finite κ] (ε : ℝ) (c : F.I → Qbar) : F.K.Sub κ := F.limit.lim fun i => (Φ.jet κ (c i) ε).ker

variable {F} in
def Row.van {l Ω α} [Fintype α] (ρ : F.Row l Ω α) {Q : Width τ} (Φ : Frame W Q) (κ : Type) [Finite κ] (ε : ℝ) (B : F.Pt → F.K.Sub Unit) (Θ : ℝ) (ω : Ω) :
    F.K.Mod κ := univ.inf fun a => ball Θ ⊔ sub (F.explicit Φ κ ε (ρ.dir ω a) ⊔ (B fun i => (ρ.basis ω i, ρ.dir ω a i)).pow κ)

def Bezout (l : Filter F.Pt) (B : F.Pt → F.K.Sub Unit) (d : ℝ) : Prop :=
  ∀ Θ > 0, ∀ (M : ℝ), ∀ η > 0, ∀ k ≥ 0, ∀ Y ≤ ball 0, ∀ Z ≤ ball 0, twist k Y ≤ Z → ∃ T : Set Site, T.Countable ∧ ∃ e > 0,
    ∀ {Q : Width τ} [Q.Linear] (Φ : Frame W Q), Disjoint Φ.sites T → ∀ (κ : Type) [Finite κ], Θ + 1 ≤ Nat.card κ * Q.scale → ∀ ε > 0, ε * Q.scale ≤ e →
    ∀ {Ω α} [Fintype α] (ρ : F.Row l Ω α), Fintype.card α * (ε * Q.scale) ≤ M → (ρ.mean fun ω => F.index fun n =>
      (Q.scale * len (Y.pow κ) (Z.pow κ ⊔ ρ.van Φ κ ε B Θ ω) - Θ * len Y (Z ⊔ sub (B (F.gaussPt (ρ.basis ω) n))))⁺) ≤ k * d + η

end Far
end RankTwoForms.Points
