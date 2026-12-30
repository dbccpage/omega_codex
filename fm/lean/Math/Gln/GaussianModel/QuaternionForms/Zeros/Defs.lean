import Gln.GaussianModel.QuaternionForms.Spectral.Points.Defs
import Gln.GaussianModel.QuaternionForms.Length.Defs
import Gln.GaussianModel.QuaternionForms.Rings.PowerSeries.Main
import Gln.GaussianModel.QuaternionForms.Rings.Action.Defs

noncomputable section
namespace QuaternionForms
open GaussianFoundations.Laurent Set Function Filter Topology MeasureTheory
open scoped ENNReal NNReal PowerSeries

variable {k A E B B' B'' R R' R'' ι ι' κ : Type} [OpField k] [NRing A] [VField E] [NRing B] [NRing B'] [NRing B''] [NRing R] [NRing R'] [NRing R'']
  [Fintype ι] [Fintype ι'] [Fintype κ]

variable (E) in
def Pt.ground : Pt (𝒪 E) := (NHom.id (𝒪 E)).pt

class Pt.IsAnchored (y : Pt B) : Prop where
  out : Pt.Anchored {y}

def Precedes (a b : E) : Prop := ∀ s, rks s a = 1 ∨ rks s b = 0

structure IsVariable (n : ℝ≥0) (f : k⟦X⟧) : Prop where
  dvd : ∃ m, f ∣ PowerSeries.X ^ m
  nilpotent : ∃ m, PowerSeries.X ∣ f ^ m
  corank : Rk.along (PowerSeries.C (R := k)) ⊤ (img f) = n

structure IsParam (ρ : Act A k⟦X⟧) (t : Pt A → ℝ≥0∞) (n : ℝ≥0) (ξ : A) : Prop where
  isVariable : ∃ g : 𝔖, g • ξ ⫫ ρ ∧ IsVariable n (ρ (g • ξ))
  len (x : Pt A) : x.len ξ = n * t x

variable (k A) in
structure Line where
  act : Act A k⟦X⟧
  [unital : act.Unital]
  depth : Pt A → ℝ≥0∞
  exists_divisor : ∃ (ξ : ℕ → A) (n : ℕ → ℝ≥0), Tendsto n atTop (𝓝 1) ∧ ∀ j, IsParam act depth (n j) (ξ j) ∧
    ξ j ⫫ act ∧ ξ j ⫫ ξ (j + 1) ∧ act (ξ j) ∣ act (ξ (j + 1)) ∧ ∀ x : Pt A, Precedes (x (ξ j)) (x (ξ (j + 1)))

attribute [instance] Line.unital

variable (B R ι) in
structure Variety where
  alg : B →ᵣ R
  hasConst_base : HasConst B
  serves : alg.Serves
  act : Act R (MvPowerSeries ι B)
  [unital : act.Unital]
  act_alg {c : B} : c ⫫ act → act (alg c) = .C c
  (k A : ι → Type)
  [field : ∀ i, OpField (k i)]
  [ring : ∀ i, NRing (A i)]
  line (i) : Line (k i) (A i)
  const (i) : k i →ᵣ B
  incl (i) : A i →ᵣ R
  act_incl : ∃ (g : ι → 𝔖) (z : Frame), (Pairwise fun i j => g i • (line i).act ⫫ g j • (line j).act) ∧
    ∀ i a, a ⫫ z → act (incl i a) = Series.inVar i ((const i).series ((g i • (line i).act) a))

attribute [instance] Variety.unital Variety.field Variety.ring

structure IsProper (U : Set (Pt R)) (t : Pt R → ℝ≥0∞) (n : ℝ≥0) (ψ : Pt R → ℝ≥0∞) : Prop where
  pos : 0 < n
  out : ∃ ε > (0 : ℝ≥0), ∃ u, IsPot U u ∧ ∀ x ∈ U, ψ x = min (n * t x) (ε + u x)

namespace Variety

variable (Z : Variety B R ι) (y : Pt B)

def depth (i : ι) (x : Pt R) : ℝ≥0∞ := (Z.line i).depth (x.comap (Z.incl i))

def spaces (K : Set (Pt B)) : Set (Pt R) := {x | x.comap Z.alg ∈ K ∧ ∀ i, 0 < Z.depth i x}

def space : Set (Pt R) := Z.spaces {y}

theorem mem_space {Z : Variety B R ι} {y x} : x ∈ Z.space y ↔ x.comap Z.alg = y ∧ ∀ i, 0 < Z.depth i x := .rfl

abbrev Proper (i : ι) (n : ℝ≥0) (ψ : Pt R → ℝ≥0∞) : Prop := IsProper (Z.space y) (Z.depth i) n ψ

def Param (i : ι) (n : ℝ≥0) (ξ : R) : Prop := ∃ a, IsParam (Z.line i).act (Z.line i).depth n a ∧ Z.incl i a = ξ

protected def Divides (a b : R) : Prop := ∃ g h : 𝔖, g • a ⫫ h • b ∧ g • a ⫫ Z.act ∧ h • b ⫫ Z.act ∧
  ∀ (E : Type) [VField E] (φ : B →ᵣ 𝒪 E), φ.pt = y → ∀ n : ℕ, ∃ c, ∀ d : ι →₀ ℕ, d.degree < n →
    (n : ℝ) ≤ v (MvPowerSeries.coeff d (φ.series (Z.act (h • b)) - φ.series (Z.act (g • a)) * c) : 𝒪 E).val

structure IsDivisor (b : ℕ → R) : Prop where
  divides (n) : Z.Divides y (b n) (b (n + 1))
  precedes (n) : ∀ x ∈ Z.space y, Precedes (x (b n)) (x (b (n + 1)))

inductive Coord : (Pt R → ℝ≥0∞) → Prop
  | divisor {b} : Z.IsDivisor y b → Coord fun x => ⨆ n, x.len (b n)
  | add {f h} : Coord f → Coord h → Coord fun x => f x + h x
  | const_mul {h} : Coord h → ∀ c : ℝ≥0, Coord fun x => c * h x
  | congr {f h} : Coord f → EqOn f h (Z.space y) → Coord h

def length (φ : B →ᵣ 𝒪 E) (s : Set R) : ℝ≥0∞ :=
  Len.along (MvPowerSeries.C (σ := ι) (R := 𝒪 E)) ⊤ (⨆ a ∈ s, img (φ.series (Z.act a)))

def Monic (K : Set (Pt B)) (i : ι) (n : ℝ≥0) (a : R) : Prop :=
  ∃ ξ ϖ c, Z.Param i n ξ ∧ (∃ ε > (0 : ℝ), ∀ y ∈ K, ε ≤ v (y ϖ)) ∧ a = ξ + Z.alg ϖ * c

structure IsCommon (a : ι → R) (μ : Measure (Pt R)) : Prop where
  regular : μ.Regular
  comap : ∀ᵐ x ∂μ, x.comap Z.alg = y
  len (g : ι → 𝔖) {b : R} : (Pairwise fun i j => g i • a i ⫫ g j • a j) → (∀ i, g i • a i ⫫ Z.act) → (∀ i, b ⫫ g i • a i) → b ⫫ Z.act →
    ∫⁻ x, x.len b ∂μ = Z.length y.hom (insert b (range fun i => g i • a i))

open Classical in
def common (a : ι → R) : Measure (Pt R) := if h : ∃ μ, Z.IsCommon y a μ then h.choose else 0

def pairing (ψ : ι → Pt R → ℝ≥0∞) (u : Pt R → ℝ≥0∞) : ℝ≥0∞ :=
  ⨆ (a : ι → R) (c : ι → ℝ≥0) (_ : ∀ i, (∃ n, Z.Monic {y} i n (a i)) ∧ ∀ x ∈ Z.space y, c i * x.len (a i) ≤ ψ i x),
    (∏ i, c i : ℝ≥0) * ∫⁻ x, u x ∂Z.common y a

open Classical in
def zeros (ψ : ι → Pt R → ℝ≥0∞) : Measure (Pt R) :=
  if h : ∃ μ : Measure (Pt R), μ.Regular ∧ ∀ u, IsPot (Z.space y) u → ∫⁻ x, u x ∂μ = Z.pairing y ψ u then h.choose else 0

def gauss (s : ι → ℝ≥0) : Measure (Pt R) := Z.zeros y fun i x => min (Z.depth i x) (s i)

instance regular_common (a) : (Z.common y a).Regular := by
  unfold common; split_ifs with h
  exacts [h.choose_spec.1, inferInstance]

instance regular_zeros (ψ) : (Z.zeros y ψ).Regular := by
  unfold zeros; split_ifs with h
  exacts [h.choose_spec.1, inferInstance]

instance regular_gauss (s) : (Z.gauss y s).Regular := Z.regular_zeros y _

@[ext] structure Hom (P : Variety B' R' ι') where
  base : B →ᵣ B'
  ring : R →ᵣ R'
  line : ι ↪ ι'
  ring_alg (c) : ring (Z.alg c) = P.alg (base c)
  param {i n ξ} : P.Param (line i) n ξ ↔ ∃ a, Z.Param i n a ∧ ring a = ξ
  act_ring : ∃ (g : 𝔖) (z : Frame), ∀ a, a ⫫ z → P.act (ring a) = Series.rename line (base.series ((g • Z.act) a))
  apart {l n ξ a} : l ∉ range line → P.Param l n ξ → a ⫫ ξ → a ⫫ P.act → ξ ⫫ P.act → P.act (ring a) ⫫ P.act ξ

variable {Z} in
structure Hom.Indep {Y : Variety B'' R'' κ} {P : Variety B' R' ι'} (π : Z.Hom P) (σ : Y.Hom P) : Prop where
  line (i j) : π.line i ≠ σ.line j
  act : ∃ ρ τ, (P.act.comp π.ring.toAct).Agrees ρ ∧ (P.act.comp σ.ring.toAct).Agrees τ ∧ ρ ⫫ τ

structure IsProduct {J : Type} {B R ι : J → Type} [∀ j, NRing (B j)] [∀ j, NRing (R j)] [∀ j, Fintype (ι j)] {Z : ∀ j, Variety (B j) (R j) (ι j)}
    {P : Variety B' R' ι'} (π : ∀ j, (Z j).Hom P) : Prop where
  indep : Pairwise fun i j => (π i).Indep (π j)
  line (l) : ∃ j i, (π j).line i = l

structure IsTower (W : Variety R R' κ) (P : Variety B R' ι') (e : κ ⊕ ι ≃ ι') : Prop where
  alg (c) : P.alg c = W.alg (Z.alg c)
  param_inl {j n ξ} : W.Param j n ξ → P.Param (e (.inl j)) n ξ
  param_inr {i n ξ} : Z.Param i n ξ → P.Param (e (.inr i)) n (W.alg ξ)
  act : ∃ (g h : 𝔖) (z : Frame), g • Z.act ⫫ h • W.act ∧
    ∀ a, a ⫫ z → P.act a = Series.rename e.toEmbedding (Series.uncurry ((g • Z.act).series ((h • W.act) a)))

structure IsPower (T : Line k A) (c : k →ᵣ B) (x : ι → A →ᵣ R) : Prop where
  param {i n ξ} : Z.Param i n ξ ↔ ∃ a, IsParam T.act T.depth n a ∧ x i a = ξ
  act : ∃ (g : ι → 𝔖) (z : Frame), (Pairwise fun i j => g i • T.act ⫫ g j • T.act) ∧
    ∀ i a, a ⫫ z → Z.act (x i a) = Series.inVar i (c.series ((g i • T.act) a))
  generate : Z.alg.range ⊔ ⨆ i, (x i).range = ⊤

end Variety
end QuaternionForms
