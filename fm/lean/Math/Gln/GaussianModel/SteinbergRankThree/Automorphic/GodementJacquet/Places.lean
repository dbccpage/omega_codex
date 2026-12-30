import Gln.GaussianModel.SteinbergRankThree.ArithmeticGroup.ReducedNorm
import Gln.GaussianModel.SteinbergRankThree.ArithmeticGroup.AdelesAwayFromPrime
import Gln.GaussianModel.SteinbergRankThree.ArithmeticGroup.Places.PadicCompletion
import Gln.GaussianModel.RankTwo.Automorphic.Measure.Poisson.StandardCharacter

noncomputable section

namespace SteinbergRankThree.Analysis.Standard

open NumberField GaussianFoundations.Ideles Filter Topology
open MeasureTheory hiding integral
open Complex (I)

def byOne {A B : Type} [Ring A] [Ring B] (f : A →ₙ+* B) : A →* B where
  toFun a := 1 + f (a - 1)
  map_one' := by simp
  map_mul' a b := by simp only [mul_add, add_mul, one_mul, mul_one, ← map_mul, add_assoc, ← map_add]; congr 2; noncomm_ring

theorem byOne_apply {A B : Type} [Ring A] [Ring B] (f : A →ₙ+* B) (a) : byOne f a = 1 + f (a - 1) := rfl

abbrev Char (K : Type) [NormedField K] := Kˣ →ₜ* Circle

section
variable {K : Type} [NormedField K] (χ : Char K)

def twist (t : ℝ) : Char K where
  toFun a := χ a * Circle.exp (t * Real.log ‖a.1‖)
  map_one' := by simp
  map_mul' a b := by simp [Real.log_mul, mul_add, mul_mul_mul_comm]
  continuous_toFun := χ.continuous.mul (Circle.exp.continuous.comp (continuous_const.mul (Units.continuous_val.norm.log (by simp))))

theorem twist_apply (t a) : twist χ t a = χ a * Circle.exp (t * Real.log ‖a.1‖) := rfl

theorem coe_twist (t : ℝ) (a) : (twist χ t a : ℂ) = χ a * (‖a.1‖ : ℂ) ^ (t * I) := by
  rw [twist_apply, Complex.cpow_def_of_ne_zero (by simp), ← Complex.ofReal_log (norm_nonneg _), Circle.coe_mul, Circle.coe_exp]
  push_cast; ring_nf

@[simp] theorem twist_zero : twist χ 0 = χ := by ext1; simp [twist_apply]
@[simp] theorem twist_twist (t u) : twist (twist χ t) u = twist χ (t + u) := by ext1; simp [twist_apply, add_mul, mul_assoc]

end

variable [Datum]

section
variable {R : Type} [CommRing R] [Algebra E R] [TopologicalSpace R] [IsTopologicalRing R] [LocallyCompactSpace R] [T2Space R]

def det : (Alg R)ˣ →* Rˣ := Units.map reducedNorm₂

@[simp] theorem val_det (g : (Alg R)ˣ) : (det g).1 = reducedNorm₂ g.1 := rfl
@[fun_prop] theorem continuous_det : Continuous (det (R := R)) := Units.continuous_map continuous_reducedNorm₂

scoped instance algVolume : MeasureSpace (Alg R) := ⟨Measure.addHaar⟩
scoped instance : (volume : Measure (Alg R)).IsAddHaarMeasure := inferInstanceAs (Measure.addHaar (G := Alg R)).IsAddHaarMeasure
scoped instance (priority := high) unitsBorel : MeasurableSpace (Alg R)ˣ := borel _
scoped instance (priority := high) : BorelSpace (Alg R)ˣ := ⟨rfl⟩

scoped instance [SecondCountableTopology R] : SecondCountableTopology (Alg R)ˣ :=
  have := (MulOpposite.opHomeomorph (M := Alg R)).symm.secondCountableTopology
  Units.isEmbedding_embedProduct.secondCountableTopology

scoped instance unitsVolume : MeasureSpace (Alg R)ˣ := ⟨Measure.haar⟩
scoped instance : (volume : Measure (Alg R)ˣ).IsHaarMeasure := inferInstanceAs (Measure.haar (G := (Alg R)ˣ)).IsHaarMeasure

def transform (e : AddChar R Circle) (Φ : Alg R → ℂ) (ξ : Alg R) : ℂ := ∫ x, Φ x * e (trd (x * ξ))

variable {K : Type} [NormedField K] [ProperSpace K] [Algebra E K]

def weight (χ : Char K) (s : ℂ) (g : (Alg K)ˣ) : ℂ := χ (det g) * (‖reducedNorm₂ g.1‖ : ℂ) ^ s

def direct (χ : Char K) (s : ℂ) (Φ : Alg K → ℂ) (g : (Alg K)ˣ) : ℂ := Φ g * weight χ (s + 1) g

def dual (e : AddChar K Circle) (χ : Char K) (s : ℂ) (Φ : Alg K → ℂ) (g : (Alg K)ˣ) : ℂ := transform e Φ g⁻¹.1 * weight χ (s - 2) g

end

structure Local where
  K : Type
  [field : NormedField K]
  [proper : ProperSpace K]
  [algebra : Algebra E K]
  single : K →ₙ+* Adele E
  continuous_single : Continuous single
  Smooth : ((Fin 9 → K) → ℂ) → Prop

attribute [instance] Local.field Local.algebra Local.proper

abbrev Global := Class E →ₜ* Circle

namespace Local

variable (p : Local)

abbrev G := (Alg p.K)ˣ

def e : AddChar p.K Circle := Automorphic.Tate.psi.compAddMonoidHom p.single.toAddMonoidHom

def unit : p.Kˣ →* Idele E := Units.map (byOne p.single)

theorem e_apply (a) : p.e a = Automorphic.Tate.psi (p.single a) := rfl
@[fun_prop] theorem continuous_e : Continuous p.e := Automorphic.Tate.continuous_psi.comp p.continuous_single

@[fun_prop] theorem continuous_unit : Continuous p.unit :=
  Units.continuous_map (continuous_const.add (p.continuous_single.comp (continuous_sub_right 1)))

def comp (χ : Global) : Char p.K :=
  χ.comp ⟨(QuotientGroup.mk' _).comp p.unit, QuotientGroup.continuous_mk.comp p.continuous_unit⟩

theorem comp_apply (χ a) : p.comp χ a = χ (p.unit a) := rfl

structure IsTest (Φ : Alg p.K → ℂ) : Prop where
  smooth : p.Smooth fun y => Φ (Alg.coords.symm y)
  continuous : Continuous Φ
  compact : HasCompactSupport Φ
  isUnit : ∀ x ∈ tsupport Φ, IsUnit x

open Classical in
abbrev prime (v : Place E) : Local where
  K := v.adicCompletion E
  single :=
    { toFun := adeleAt v
      map_zero' := Prod.ext rfl (RestrictedProduct.single_zero _ _)
      map_add' _ _ := Prod.ext (add_zero _).symm (RestrictedProduct.single_add _ _ _ _)
      map_mul' a b := Prod.ext (mul_zero _).symm (Subtype.ext (Pi.single_mul (α := fun w : Place E => w.adicCompletion E) v a b)) }
  continuous_single := by
    refine continuous_const.prodMk ?_
    have l : cofinite ≤ 𝓟 ({v}ᶜ : Set (Place E)) := by simp
    let f (a : v.adicCompletion E) : RestrictedProduct (fun w : Place E => w.adicCompletion E) (fun w => w.adicCompletionIntegers E) (𝓟 {v}ᶜ) :=
      ⟨Pi.single v a, fun w (n : w ≠ v) => by simp [n]⟩
    exact (RestrictedProduct.continuous_inclusion l).comp (f := f) (RestrictedProduct.continuous_rng_of_principal.2 (_root_.continuous_single v))
  Smooth := IsLocallyConstant

open Classical in
abbrev real (w : InfinitePlace E) : Local where
  K := ℝ
  algebra := (InfinitePlace.embedding_of_isReal (IsTotallyReal.isReal w)).toAlgebra
  single :=
    { toFun a := withArch (Pi.single ⟨w, IsTotallyReal.isReal w⟩ a, 0) 0
      map_zero' := Adele.ext (by simp) (by simp)
      map_add' _ _ := Adele.ext (by simp [Pi.single_add]) (by simp)
      map_mul' _ _ := Adele.ext (by simp [Pi.single_mul]) (by simp) }
  continuous_single := continuous_withArch ((_root_.continuous_single (A := fun _ => ℝ) _).prodMk continuous_const) continuous_const
  Smooth := ContDiff ℝ (⊤ : ℕ∞)

end Local

abbrev Spot := Place E ⊕ InfinitePlace E

abbrev loc : Spot → Local
  | .inl v => .prime v
  | .inr w => .real w

def placesWithInfinite (S : Finset (Place E)) : Finset Spot := S.disjSum .univ

def depth (v : Place E) (χ : Char (v.adicCompletion E)) : ℕ :=
  sInf {n | ∀ u, ‖u.1‖ = 1 → ‖u.1 - 1‖ ≤ (pnorm v : ℝ)⁻¹ ^ n → χ u = 1}

open Classical in
def conductor (S : Finset (Place E)) (χ : Global) : ℕ := ∏ᶠ v, if v ∈ S then 1 else pnorm v ^ depth v ((Local.prime v).comp χ)

def value (χ : Global) (v : Place E) : ℂ := if depth v ((Local.prime v).comp χ) = 0 then χ (primeClass v) else 0

abbrev AdelicAlgebra := Alg (Adele E)

def rational : Dˣ →* AdelicAlgebraˣ := Units.map (Alg.of _).toMonoidHom

def size : AdelicAlgebraˣ →* ℝ := inorm.comp det

theorem size_pos (g) : 0 < size g := inorm_pos _
@[fun_prop] theorem continuous_size : Continuous size := continuous_inorm.comp continuous_det

def zeta (Φ : AdelicAlgebra → ℂ) (φ : AdelicAlgebraˣ → ℂ) (s : ℂ) : ℂ := ∫ g : AdelicAlgebraˣ, Φ g * φ g * (size g : ℂ) ^ (s + 1)

end SteinbergRankThree.Analysis.Standard
