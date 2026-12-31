import Gln.GaussianModel.RankTwo.Points.Grid.Defs
import Gln.GaussianModel.RankTwo.Lattices.RandomPoints
import Gln.GaussianModel.RankTwo.SecondReduction.LeafDensity.SlopeAction

noncomputable section
namespace RankTwoForms.Integers.Dense
open GaussianFoundations GaussianFoundations.Galois Maass Lattices Planes Points Filter Topology MeasureTheory
open ValuedField hiding move
open GaussianFoundations.Motives (Qbar)
open scoped MatrixGroups

structure Small (δ : ℝ) (e : G → ℝ) : Prop where
  measurable : Measurable e
  bdd : Bdd e
  nonneg (g) : 0 ≤ e g
  le : ∀ᶠ R in atTop, ∫ g, e g ∂boxLaw 0 R 1 ≤ δ

def rowOf (g : G) : Fld := (coord g 0 1 : Fld) / (coord g 1 1 : Fld)

def columnOf (g : G) (k : ℕ) : Fld := ((coord g 0 0 : Fld) + auxMu * k * (coord g 0 1 : Fld)) / ((coord g 1 0 : Fld) + auxMu * k * (coord g 1 1 : Fld))

def HasResidue (p : RayPrime) (z : Qbar) (r : ZMod p) : Prop := ∃ a b, p.residue b ≠ 0 ∧ z * intEmb b = intEmb a ∧ r * p.residue b = p.residue a

def residue (p : RayPrime) (z : Qbar) : ZMod p := Classical.epsilon (HasResidue p z)

def Equivalent (p : RayPrime) (z z' : G × Qbar) : Prop := ∃ γ : IntMat, (far p z).B = (far p z').B * ofInt γ ∧
  (intEmb (γ 1 0) * z.2 + intEmb (γ 1 1)) * z'.2 = intEmb (γ 0 0) * z.2 + intEmb (γ 0 1)

variable {τ : Scale} {L : Lin} [World L] [Sheaves L] [Places L] {W : AllFields τ L} (F : Far W) {α : Type}

def plain (Y : Rules W) [Fintype α] (p : α → Equiv.Perm Site) (m : α → Member) (z : F.Pt) : F.K.Sub Unit :=
  Finset.univ.sup fun a => perm (p a) (F.value Y z (m a))

@[ext] structure Slope where
  val : F.I → Qbar
  integral : ∀ᶠ i in F.𝒰, ∃ r, HasResidue (F.p i) (val i) r

theorem eventually_residue_ne {n : FldInt} (h : n ≠ 0) : ∀ᶠ i in F.𝒰, (F.p i).residue n ≠ 0 := (F.tendsto.eventually_gt_atTop (intNorm n)).mono fun i l e =>
  Nat.not_dvd_of_pos_of_lt (Nat.pos_of_ne_zero (by simpa using h)) l ((F.p i).natCast_mem.1 (Ideal.mem_of_dvd _ (Ideal.mem_span_singleton.1 (Ideal.absNorm_mem _)) ((F.p i).mem_ideal.2 e)))

theorem hasResidue_div {p : RayPrime} (a) {b} (h : p.residue b ≠ 0) : HasResidue p (datum.emb ((a : FldInt) / (b : FldInt))) (p.residue a / p.residue b) :=
  ⟨a, b, h, (map_mul datum.emb ..).symm.trans (congrArg _ (div_mul_cancel₀ _ (by contrapose! h; simp_all))), div_mul_cancel₀ _ h⟩

namespace Slope
variable {F}

@[simps] def ofNat (y : F.I → ℕ) : Slope F := ⟨fun i => y i, .of_forall fun i => ⟨y i, y i, 1, by simp⟩⟩

@[simps] def ofRat (a : Fld) : Slope F := ⟨fun _ => datum.emb a, by
  obtain ⟨a, b, n, rfl⟩ := IsFractionRing.div_surjective FldInt a
  exact (eventually_residue_ne F (nonZeroDivisors.ne_zero n)).mono fun _ h => ⟨_, hasResidue_div a h⟩⟩

def res (y : Slope F) (i : F.I) : ZMod (F.p i) := residue (F.p i) (y.val i)

def Apart (x y : Slope F) : Prop := ∀ᶠ i in F.𝒰, x.res i ≠ y.res i

end Slope

variable {F}

def cross (b : G) (y x : Slope F) : F.Pt := fun i =>
  (b * ofInt (.upper ((y.res i).val : FldInt) * .fricke), intEmb (F.p i).gen / (intEmb auxMu * (((y.res i).val : Qbar) - x.val i)))

variable (F) in
abbrev low (M : ℕ) : F.I → ℝ := fun _ => M

variable (F) in
abbrev high (M : ℕ) : F.I → ℝ := fun i => (F.p i : ℕ) * M

variable (Λ : Levels W)

def van (l : F.I → ℝ) (n : ℕ) (Θ : ℝ) (B : Slope F → F.K.Sub Unit) (S : Finset (Slope F)) : F.K.Mod Unit :=
  S.inf fun c => ball Θ ⊔ sub (Grid.zeros F Λ l (fun i => c.val i) n ⊔ B c)

def total (l : F.I → ℝ) (n : ℕ) (Θ v : ℝ) (B : Slope F → F.K.Sub Unit) (S : Finset (Slope F)) : ℝ := len (lat (Grid.polys F Λ l v)) (van Λ l n Θ B S)

open Classical in
def sampled {n} (y : Fin n → F.I → ℕ) : Finset (Slope F) := Finset.univ.image fun j => .ofNat (y j)

variable (A : F.Pt → F.K.Sub Unit) (σ : ℝ)

structure IsKernel : Prop where
  congr {z z' : F.Pt} : (∀ᶠ i in F.𝒰, Equivalent (F.p i) (z i) (z' i)) → A z = A z'
  near : ∀ η > 0, ∃ δ > 0, ∀ (v : F.I → G) (z : F.Pt), (∀ᶠ i in F.𝒰, move (v i) ≤ δ) → dist (A fun i => (v i * (z i).1, (z i).2)) (A z) ≤ η

def RowBezout (M n : ℕ) (Θ : ℝ) (b : G) (y : Slope F) (e : ℝ) : Prop := ∀ S : Finset (Slope F), S.card ≤ 2 * n →
  (S : Set (Slope F)).Pairwise Slope.Apart → (∀ x ∈ S, x.Apart y) → ∀ v ∈ Set.Icc (0 : ℝ) 1, total Λ (low F M) n Θ v (fun x => A (cross b y x)) S ≤ σ * Θ * v + e

def LongRows : Prop := ∀ Θ > 0, ∀ δ > 0, ∀ᶠ M in atTop, ∀ᶠ n in atTop, ∃ e, Small δ e ∧
  ∀ g, coord g 1 1 ≠ 0 → RowBezout Λ A σ M n Θ (basis g) (.ofRat (rowOf g)) (e g)

def RandomRows : Prop := ∀ Θ > 0, ∀ δ > 0, ∀ᶠ M in atTop, ∀ᶠ n in atTop, ∃ e : Lattices.Lat → (F.I → ℕ) → ℝ, (∀ l, Bdd (e l)) ∧
  (Small δ fun g => F.slope (e g)) ∧ ∀ l y, RowBezout Λ A σ M n Θ (basis l) (.ofNat y) (e l y)

def LongColumns : Prop := ∀ k : ℕ, ∀ Θ > 0, ∀ δ > 0, ∀ᶠ M in atTop, ∀ᶠ n in atTop, ∃ e, Small δ e ∧
  ∀ g, coord g 1 1 ≠ 0 → coord g 1 0 + auxMu * k * coord g 1 1 ≠ 0 →
    let B (y) := A (cross (basis g) y (.ofRat (columnOf g k)))
    (F.slope.pow n fun y => total Λ (high F M) n Θ (1 / 2) B (sampled y)) ≤ σ * Θ / 2 + e g ∧
    (n * F.slope.pow n fun y => len (lat (Grid.polys F Λ (high F M) (3 / 4)) ⊓ van Λ (high F M) n Θ B (sampled y))
      (van Λ (high F M) n Θ B {.ofRat (rowOf g)})) ≤ e g

open Classical in
def rowsOf (T : Finset G) : Finset (Slope F) := T.image fun g => .ofRat (rowOf g)

open Classical in
def Mixed : Prop := ∀ Θ > 0, ∀ δ > 0, ∀ᶠ M in atTop, ∀ᶠ n in atTop, ∃ e, Small δ e ∧ ∀ (l : Lattices.Lat) (T : Finset G), (∀ g ∈ T, ↑g = l) → T.card = n →
  (F.slope.pow (2 * n) fun y => F.slope fun x =>
    total Λ (high F M) (2 * n) Θ (1 / 2) (fun c => A (cross (basis l) c (.ofNat x))) (sampled y ∪ rowsOf T)) ≤ σ * Θ / 2 + (∑ g ∈ T, e g) / n

end RankTwoForms.Integers.Dense
