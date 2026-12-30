import Gln.Results.Clauses.RuledForms.IndexInequality
import Gln.GaussianModel.Foundations.Ideles.Defs
import Gln.GaussianModel.Foundations.Zeros.Energy
import Gln.GaussianModel.Foundations.LinearAlgebra.Lattice
import Gln.GaussianModel.AllRanks.RestrictionOfScalars.Defs
import Gln.GaussianModel.AllRanks.RestrictionOfScalars.Adeles
import Gln.GaussianModel.AllRanks.Toric.ConvexPolytopes
import Gln.GaussianModel.AllRanks.Toric.MonomialModules

noncomputable section

open NumberField IsDedekindDomain MeasureTheory Set
open scoped NumberField.AdeleRing
open GaussianFoundations (RankLattice)
open GaussianFoundations.Ideles (inorm primeClass level U)
open Grand (Val IsPolytope IsToric Numbers)
open Grand.Toric (lin seg Monomials)

namespace MainClauses.RuledForms

section Energy

variable {Z : GaussianFoundations.Flow} (𝓔 : GaussianFoundations.Zeros.Energy Z)

def polarForm (A B : Z → ℝ) : ℝ := 𝓔.E (A + B) - 𝓔.E A - 𝓔.E B

def graphPairing (A B : Z → ℝ) : ℝ := 𝓔.len 0 A B

def IsQuadratic : Prop :=
  ∀ A B C, 𝓔.Fin A → 𝓔.Fin B → 𝓔.Fin C → 𝓔.len A B C = 𝓔.len 0 B C

end Energy

variable {F : Type} [Field F] [NumberField F]

variable (F) in
abbrev Class : Type := GaussianFoundations.Ideles.Class F

namespace Class

def mk (a : 𝔸[F]ˣ) : Class F := QuotientGroup.mk a

def rep (h : Class F) : 𝔸[F]ˣ := Quotient.out h

def module (h : Class F) : ℝ := Real.exp (-GaussianFoundations.Ideles.pos h)

open Classical in
def ofLocal (v : Place F) (u : v.Completion) : Class F :=
  if hu : u = 0 then 1 else mk (v.idele (Units.mk0 u hu))

def IsRapid (f : Class F → ℝ) : Prop :=
  ∀ A : ℕ, ∃ c : ℝ, ∀ h, |f h| ≤ c * min h.module h.module⁻¹ ^ A

def HasFiniteLevel (f : Class F → ℝ) : Prop :=
  ∃ N : ℕ, N ≠ 0 ∧ ∀ u ∈ U F N, ∀ h, f (h * u) = f h

end Class

variable (F) in
abbrev LevelClass (N : ℕ) [NeZero N] : Type := Class F ⧸ U F N

def theta (φ : 𝔸[F] → ℝ) (h : Class F) : ℝ := thetaSum φ h.rep

def ZerothMoment (ψ : Class F → ℝ) : ℝ := ∫ h, ψ h

def ModuleMoment (ψ : Class F → ℝ) : ℝ := ∫ h : Class F, ψ h * h.module

variable (F) in
inductive Point : Type
  | graph (h : Class F)
  | fibre (v : Place F)
  | cofibre (v : Place F)
  | corner (v w : Place F) (hvw : v ≠ w) (s : ℝ) (hs : 0 < s)
  | crossing (v : Place F) (h : Class F) (γ : v.Completion) (κ : ℝ) (hκ : 0 < κ)

def crossingSlope (v : Place F) (h : Class F) (γ : v.Completion) (κ : ℝ) : ℝ :=
  v.kernel γ κ 0 / h.module

open Classical in
def Point.z (v : Place F) : Point F → ℝ
  | .graph _ => 0
  | .fibre w => if w = v then 1 else 0
  | .cofibre _ => 0
  | .corner w _ _ _ _ => if w = v then 1 else 0
  | .crossing w _ _ _ _ => if w = v then 1 else 0

open Classical in
def Point.dualFibreCoeff (v : Place F) : Point F → ℝ
  | .graph _ => 0
  | .fibre _ => 0
  | .cofibre w => if w = v then 1 else 0
  | .corner _ w _ s _ => if w = v then s else 0
  | .crossing w h γ κ _ => if w = v then crossingSlope w h γ κ else 0

variable (F) in
structure Data where
  ψ : Class F → ℝ
  a : Place F → ℝ
  a' : Place F → ℝ

namespace Data

def of (D : Point F → ℝ) : Data F :=
  ⟨fun h => D (.graph h), fun v => D (.fibre v), fun v => D (.cofibre v)⟩

def firstDegreeOfValues (d : Data F) : ℝ := ZerothMoment d.ψ + ∑ᶠ v, d.a v

def secondDegreeOfValues (d : Data F) : ℝ := ModuleMoment d.ψ + ∑ᶠ v, d.a' v

def extend (d : Data F) : Point F → ℝ
  | .graph h => d.ψ h
  | .fibre v => d.a v
  | .cofibre v => d.a' v
  | .corner v w _ s _ => d.a v + s * d.a' w
  | .crossing v h γ κ _ =>
    d.a v + crossingSlope v h γ κ * d.a' v
      + ∫ u, d.ψ (h * Class.ofLocal v u) * v.kernel γ κ u ∂v.localAdditiveHaarMeasure

def nodeValueOfValues (d : Data F) (v : HeightOneSpectrum (𝓞 F)) (h : Class F) : ℝ :=
  d.a (.fin v) + d.a' (.fin v) / h.module
    + Real.log (resCard v) * ∑' j : ℤ, min 1 (resCard v ^ (-j)) * d.ψ (h * primeClass v ^ j)

def edge (d : Data F) (v : HeightOneSpectrum (𝓞 F)) (h : Class F) (r : ℝ) : ℝ :=
  (1 - r) * d.nodeValueOfValues v h + r * d.nodeValueOfValues v (h * primeClass v)

def tooth (d : Data F) (v : HeightOneSpectrum (𝓞 F)) (h : Class F) (s : ℝ) : ℝ :=
  d.nodeValueOfValues v h + s * d.ψ h

def comb (d : Data F) (v : HeightOneSpectrum (𝓞 F)) (h : Class F) : ModelComb → ℝ
  | .node i => d.nodeValueOfValues v (h * primeClass v ^ i)
  | .edge i r _ => d.edge v (h * primeClass v ^ i) r
  | .tooth i s _ => d.tooth v (h * primeClass v ^ i) s

end Data

def CombBundle (N : ℕ) [NeZero N] (v : PrimeTo F N) : Type :=
  Quot fun x y : LevelClass F N × ModelComb =>
    ∃ n : ℤ, x.1 = y.1 * (QuotientGroup.mk (primeClass v.1) : LevelClass F N) ^ n
      ∧ y.2 = ModelComb.shift n x.2

def CombBundle.pullback {N : ℕ} [NeZero N] {v : PrimeTo F N} (f : CombBundle N v → ℝ)
    (h : Class F) (p : ModelComb) : ℝ :=
  f (Quot.mk _ (QuotientGroup.mk h, p))

structure Descends (N : ℕ) [NeZero N] (v : PrimeTo F N) (f : Class F → ModelComb → ℝ) : Prop where
  level : ∀ u ∈ U F N, ∀ h p, f (h * u) p = f h p
  shift : ∀ (n : ℤ) h p, f (h * primeClass v.1 ^ n) p = f h (ModelComb.shift n p)

def Descends.descend {N : ℕ} [NeZero N] {v : PrimeTo F N} {f : Class F → ModelComb → ℝ}
    (hf : Descends N v f) : CombBundle N v → ℝ :=
  Quot.lift
    (fun x : LevelClass F N × ModelComb => Quotient.liftOn' x.1 (fun h => f h x.2) fun a b hab => by
      have := hf.level _ (QuotientGroup.leftRel_apply.1 hab) a x.2
      rw [mul_inv_cancel_left] at this
      exact this.symm)
    (by
      rintro ⟨x, p⟩ ⟨y, p'⟩ ⟨n, h₁, h₂⟩
      obtain ⟨y, rfl⟩ := QuotientGroup.mk_surjective y
      dsimp only at h₁ h₂
      rw [← QuotientGroup.mk_zpow, ← QuotientGroup.mk_mul] at h₁
      subst h₁ h₂
      exact hf.shift n y p)

def combSlope (v : HeightOneSpectrum (𝓞 F)) (h : Class F) : ModelComb → ℝ
  | .node i => 1 / Class.module (h * primeClass v ^ i)
  | .edge i r _ => (1 + r * (resCard v - 1)) / Class.module (h * primeClass v ^ i)
  | .tooth i _ _ => 1 / Class.module (h * primeClass v ^ i)

def combWeight (v : HeightOneSpectrum (𝓞 F)) (h : Class F) (p : ModelComb) (j : ℤ) : ℝ :=
  Real.log (resCard v) * min 1 (combSlope v h p * Class.module (h * primeClass v ^ j))
    + match p with
      | .tooth i s _ => if i = j then s else 0
      | _ => 0

def combPotential (v : HeightOneSpectrum (𝓞 F)) (ψ : Class F → ℝ) (h : Class F) (p : ModelComb) : ℝ :=
  ∑' j : ℤ, combWeight v h p j * ψ (h * primeClass v ^ j)

def edgeDensity (f g : Class F → ModelComb → ℝ) (h : Class F) (r : ℝ) : ℝ :=
  deriv (fun r => f h (ModelComb.edgePt 0 r)) r * deriv (fun r => g h (ModelComb.edgePt 0 r)) r

def toothDensity (f g : Class F → ModelComb → ℝ) (h : Class F) (s : ℝ) : ℝ :=
  deriv (fun s => f h (ModelComb.toothPoint 0 s)) s * deriv (fun s => g h (ModelComb.toothPoint 0 s)) s

def dirichlet (v : HeightOneSpectrum (𝓞 F)) (f g : Class F → ModelComb → ℝ) : ℝ :=
  (Real.log (resCard v))⁻¹ * ∫ h : Class F, h.module *
    ((resCard v - 1)⁻¹ * (∫ r in Ioo (0 : ℝ) 1, edgeDensity f g h r)
      + Real.log (resCard v) * ∫ s in Ioi (0 : ℝ), toothDensity f g h s)

def DirichletIntegrable (f g : Class F → ModelComb → ℝ) : Prop :=
  Integrable (fun x : Class F × ℝ => x.1.module * edgeDensity f g x.1 x.2)
      ((volume : Measure (Class F)).prod (volume.restrict (Ioo 0 1)))
    ∧ Integrable (fun x : Class F × ℝ => x.1.module * toothDensity f g x.1 x.2)
      ((volume : Measure (Class F)).prod (volume.restrict (Ioi 0)))

structure IsCombRegular (f : Class F → ModelComb → ℝ) : Prop where
  piecewiseAffine : ∀ h, ModelComb.IsPiecewiseAffine (f h)
  continuous_edge : ∀ i, Continuous fun x : Class F × ℝ => f x.1 (ModelComb.edgePt i x.2)
  continuous_tooth : ∀ i, Continuous fun x : Class F × ℝ => f x.1 (ModelComb.toothPoint i x.2)

structure DirichletDomain (N : ℕ) [NeZero N] (v : PrimeTo F N) (f g : Class F → ModelComb → ℝ) :
    Prop where
  descends : Descends N v f ∧ Descends N v g
  regular : IsCombRegular f ∧ IsCombRegular g
  integrable : DirichletIntegrable f g

def CombBundle.dirichlet {N : ℕ} [NeZero N] {v : PrimeTo F N} (f g : CombBundle N v → ℝ) : ℝ :=
  MainClauses.RuledForms.dirichlet v.1 (CombBundle.pullback f) (CombBundle.pullback g)

def crossingTerm (v : HeightOneSpectrum (𝓞 F)) (ψ₁ ψ₂ : Class F → ℝ) : ℝ :=
  Real.log (resCard v) * ∑' j : {j : ℤ // j ≠ 0}, min 1 (resCard v ^ (-j.1))
    * ∫ h : Class F, ψ₁ h * ψ₂ (h * primeClass v ^ j.1) * h.module

def weilLocal (v : Place F) (f : Class F → ℝ) : ℝ := v.weilTerm fun u => f (Class.ofLocal v u)

variable (F) in
def crossingMeasure : Measure (Class F) :=
  Measure.sum fun v : Place F =>
    (v.multiplicativeHaarMeasure.withDensity fun σ => ENNReal.ofReal (v.module (1 - σ))⁻¹).map (Class.ofLocal v)

def weilPairing (ψ₁ ψ₂ : Class F → ℝ) : ℝ :=
  ∑' v : Place F, weilLocal v fun u => ∫ h : Class F, ψ₁ (h * u) * ψ₂ h * h.module

def weilForm (ψ₁ ψ₂ : Class F → ℝ) : ℝ := ZerothMoment ψ₁ * ModuleMoment ψ₂ + ModuleMoment ψ₁ * ZerothMoment ψ₂ - weilPairing ψ₁ ψ₂

def excess (D : Point F → ℝ) : Point F → ℝ := fun p => (Data.of D).extend p - D p

def onLeaf (e : Point F → ℝ) (v : Place F) (h : Class F) (γ : v.Completion) (κ : ℝ) : ℝ :=
  if hκ : 0 < κ then e (.crossing v h γ κ hκ) else 0

def onCorner (e : Point F → ℝ) (c : {c : Place F × Place F // c.1 ≠ c.2}) (s : ℝ) : ℝ :=
  if hs : 0 < s then e (.corner c.1.1 c.1.2 c.2 s hs) else 0

def localEnergy (v : Place F) (e₁ e₂ : Point F → ℝ) : ℝ :=
  (Real.log v.period)⁻¹ * ∫ h in {h : Class F | 1 ≤ h.module ∧ h.module < v.period},
    h.module * v.leafEnergy (onLeaf e₁ v h) (onLeaf e₂ v h)

def energy (D₁ D₂ : Point F → ℝ) : ℝ :=
  (∑' v : Place F, localEnergy v (excess D₁) (excess D₂))
    + ∑' c : {c : Place F × Place F // c.1 ≠ c.2},
      ∫ s in Ioi (0 : ℝ), deriv (onCorner (excess D₁) c) s * deriv (onCorner (excess D₂) c) s

def pairing (D₁ D₂ : Point F → ℝ) : ℝ :=
  (Data.of D₁).firstDegreeOfValues * (Data.of D₂).secondDegreeOfValues + (Data.of D₁).secondDegreeOfValues * (Data.of D₂).firstDegreeOfValues
    - weilForm (Data.of D₁).ψ (Data.of D₂).ψ - energy D₁ D₂

section Toric

variable {V : Type} [AddCommGroup V]

open Classical in
def toVal (g : V → ℝ) : Val V :=
  if hg : ∀ φ φ', g (φ + φ') = g φ + g φ' then AddMonoidHom.mk' g hg else 0

def IsPolytopeIn (E : Set V) (P : Val V → ℝ) : Prop :=
  ∃ (s : Finset V) (hs : s.Nonempty), ↑s ⊆ E ∧ P = fun G : Val V => s.sup' hs G

def IsToricIn (E : Set V) (D : Val V → ℝ) : Prop :=
  ∃ P P', IsPolytopeIn E P ∧ IsPolytopeIn E P' ∧ D = P - P'

def AgreeOnToric (T T' : (Val V → ℝ) → (Val V → ℝ) → ℝ) : Prop :=
  ∀ D D', IsToric D → IsToric D' → T D D' = T' D D'

end Toric

variable (F) in
structure Exponents (V : Type) [AddCommGroup V] where
  toFun : V → 𝔸[F] → ℝ
  mirror : V →+ V
  act : 𝔸[F]ˣ → V →+ V

namespace Exponents

variable {V : Type} [AddCommGroup V] (X : Exponents F V)

def θ (φ : V) : Class F → ℝ := theta (X.toFun φ)

def graphFibreValuesOfTheta (φ : V) : Data F :=
  ⟨X.θ φ, fun v => fibreIntegral v (X.toFun φ), fun v => fibreIntegral v (X.toFun (X.mirror φ))⟩

def point (p : Point F) : Val V := toVal fun φ => (X.graphFibreValuesOfTheta φ).extend p

def surface : Set (Val V) := range X.point

def crossings (v : Place F) : Set (Val V) :=
  {G | ∃ h γ κ hκ, G = X.point (.crossing v h γ κ hκ)}

def levelPart (N : ℕ) [NeZero N] : Set V := {φ | ∀ a ∈ level F N, X.act a φ = φ}

def ToricAt (N : ℕ) [NeZero N] : Type := {D : Val V → ℝ // IsToricIn (X.levelPart N) D}

def restrict (D : Val V → ℝ) : Point F → ℝ := fun p => D (X.point p)

def toric : Set (Point F → ℝ) := X.restrict '' {D | IsToric D}

def toricLevel (N : ℕ) [NeZero N] : Set (Point F → ℝ) :=
  X.restrict '' {D | IsToricIn (X.levelPart N) D}

def graphData (N : ℕ) [NeZero N] : Set (Class F → ℝ) :=
  (fun D => (Data.of D).ψ) '' X.toricLevel N

def firstDegreeOfFunction (D : Val V → ℝ) : ℝ := (Data.of (X.restrict D)).firstDegreeOfValues

def secondDegreeOfFunction (D : Val V → ℝ) : ℝ := (Data.of (X.restrict D)).secondDegreeOfValues

def pull (a : 𝔸[F]ˣ) (D : Val V → ℝ) : Val V → ℝ :=
  fun G => D (G.comp (X.act a))

def swap (D : Val V → ℝ) : Val V → ℝ :=
  fun G => D (G.comp X.mirror)

structure IsIntersectionForm (T : (Val V → ℝ) → (Val V → ℝ) → ℝ) : Prop where
  symm : ∀ D D', IsToric D → IsToric D' → T D D' = T D' D
  add : ∀ D₁ D₂ D', IsToric D₁ → IsToric D₂ → IsToric D' → T (D₁ + D₂) D' = T D₁ D' + T D₂ D'
  unit : ∀ φ D, IsToric D → T (lin φ) D = 0
  disjoint : ∀ D D', IsToric D → IsToric D' → (∀ G ∈ X.surface, D G * D' G = 0) → T D D' = 0
  nonneg : ∀ D P, IsToric D → IsPolytope P → (∀ G ∈ X.surface, 0 ≤ D G) → 0 ≤ T D P

def IsEquivariant (T : (Val V → ℝ) → (Val V → ℝ) → ℝ) : Prop :=
  ∀ a D D', IsToric D → IsToric D' → T (X.pull a D) (X.pull a D') = (inorm a)⁻¹ * T D D'

structure Square where
  T : (Val V → ℝ) → (Val V → ℝ) → ℝ
  isIntersectionForm : X.IsIntersectionForm T
  isEquivariant : X.IsEquivariant T
  ne_zero : ∃ D D', IsToric D ∧ IsToric D' ∧ T D D' ≠ 0

def IsPositive (Y : Numbers V 2) : Prop :=
  ∀ D P, IsToric D → IsPolytope P → (∀ G ∈ X.surface, 0 ≤ D G) →
    0 ≤ Y.num (Grand.Chow.of D * Grand.Chow.of P)

structure NumbersSquare where
  Y : Numbers V 2
  isPositive : X.IsPositive Y
  isEquivariant : X.IsEquivariant fun D D' => Y.num (Grand.Chow.of D * Grand.Chow.of D')
  exists_pos : ∃ Q, IsPolytope Q ∧ 0 < Y.num (Grand.Chow.of Q * Grand.Chow.of Q)

def IsRuling (v : Place F) (Z : Val V → ℝ) : Prop := IsToric Z ∧ X.restrict Z = Point.z v

def IsToricExtensionOfDualFibreCoeff (v : Place F) (Z' : Val V → ℝ) : Prop := IsToric Z' ∧ X.restrict Z' = Point.dualFibreCoeff v

def HasRulings : Prop := ∀ v, (∃ Z, X.IsRuling v Z) ∧ ∃ Z', X.IsToricExtensionOfDualFibreCoeff v Z'

def IsNormalisedForm (T : (Val V → ℝ) → (Val V → ℝ) → ℝ) : Prop :=
  X.HasRulings ∧ ∀ v w Z Z', X.IsRuling v Z → X.IsToricExtensionOfDualFibreCoeff w Z' → T Z Z' = 1

def IndexForm (T : (Val V → ℝ) → (Val V → ℝ) → ℝ) : Prop :=
  X.HasRulings ∧ ∀ v w Z Z', X.IsRuling v Z → X.IsToricExtensionOfDualFibreCoeff w Z' →
    ∀ D, IsToric D → T Z Z' * T D D ≤ 2 * (T D Z' * T D Z)

structure RuledStructure (T : (Val V → ℝ) → (Val V → ℝ) → ℝ) (v w : Place F) where
  space : Submodule ℝ (Point F → ℝ)
  space_eq : (space : Set (Point F → ℝ)) = X.toric
  form : RuledForm space
  c : ℝ
  c_pos : 0 < c
  z_eq : (form.z : Point F → ℝ) = Point.z v
  z'_eq : (form.z' : Point F → ℝ) = Point.dualFibreCoeff w
  T_eq : ∀ D D' (d d' : space), IsToric D → IsToric D' → (d : Point F → ℝ) = X.restrict D →
    (d' : Point F → ℝ) = X.restrict D' → T D D' = c * form.T d d'

variable {X}

def Square.IsNormalised (S : X.Square) : Prop := X.IsNormalisedForm S.T

def Square.Index (S : X.Square) : Prop := X.IndexForm S.T

def Square.RuledIndex (S : X.Square) : Prop :=
  ∀ v w, ∃ R : X.RuledStructure S.T v w, R.form.Index

def NumbersSquare.T (S : X.NumbersSquare) (D D' : Val V → ℝ) : ℝ :=
  S.Y.num (Grand.Chow.of D * Grand.Chow.of D')

def NumbersSquare.IsNormalised (S : X.NumbersSquare) : Prop := X.IsNormalisedForm S.T

def NumbersSquare.Index (S : X.NumbersSquare) : Prop := X.IndexForm S.T

def NumbersSquare.toSquare (S : X.NumbersSquare) (hT : X.IsIntersectionForm S.T) : X.Square where
  T := S.T
  isIntersectionForm := hT
  isEquivariant := S.isEquivariant
  ne_zero := by
    obtain ⟨Q, hQ, h⟩ := S.exists_pos
    have hQ' : IsToric Q := ⟨Q, lin 0, hQ, Grand.Toric.isPolytope_lin 0, by simp⟩
    exact ⟨Q, Q, hQ', hQ', h.ne'⟩

variable (X)

def closedPairing (D₁ D₂ : Val V → ℝ) : ℝ := pairing (X.restrict D₁) (X.restrict D₂)

def combPoint {N : ℕ} [NeZero N] (v : PrimeTo F N) (h : Class F) (p : ModelComb) : Val V :=
  toVal fun φ => (X.graphFibreValuesOfTheta φ).comb v.1 h p

def leaf (N : ℕ) [NeZero N] (v : PrimeTo F N) (h : Class F) : Set (X.levelPart N → ℝ) :=
  range fun (p : ModelComb) (φ : X.levelPart N) => X.combPoint v h p φ

def trunk (N : ℕ) [NeZero N] (v : PrimeTo F N) (h : Class F) : Set (X.levelPart N → ℝ) :=
  (fun (p : ModelComb) (φ : X.levelPart N) => X.combPoint v h p φ) '' ModelComb.trunk

def onComb {N : ℕ} [NeZero N] (v : PrimeTo F N) (D : X.ToricAt N) (h : Class F) (p : ModelComb) : ℝ :=
  D.1 (X.combPoint v h p)

def onBundle {N : ℕ} [NeZero N] (v : PrimeTo F N) (D : X.ToricAt N)
    (hD : Descends N v (X.onComb v D)) : CombBundle N v → ℝ :=
  hD.descend

def sumAbsTheta (s : Finset V) (h : Class F) : ℝ := ∑ φ ∈ s, |X.θ φ h|

def IsSlowUnit (s : Set V) (φ' : V) : Prop :=
  φ' ∈ X.levelPart 1 ∧ ∀ τ : ℝ, 0 < τ → ∃ R : ℝ, ∀ h : Class F,
    R ≤ max h.module h.module⁻¹ → 0 < X.θ φ' h ∧ ∀ φ ∈ s, |X.θ φ h| ≤ τ * X.θ φ' h

structure DominatingPolytopeData (N : ℕ) [NeZero N] (s : Finset V) where
  first : V
  middle : Finset V
  last : V
  first_slow : X.IsSlowUnit ∅ first
  middle_level : ↑middle ⊆ X.levelPart N
  no_common_zero : ∀ h, X.θ first h ≤ 0 → ∃ φ ∈ middle, X.θ φ h ≠ 0
  last_slow : X.IsSlowUnit (insert first (↑s ∪ ↑middle)) last

variable {X} in
def DominatingPolytopeData.E {N : ℕ} [NeZero N] {s : Finset V} (B : X.DominatingPolytopeData N s) : Val V → ℝ :=
  fun G => |G B.first| + ∑ φ ∈ B.middle, |G φ| + |G B.last|

variable {X} in
open Classical in
def DominatingPolytopeData.IsLarge {N : ℕ} [NeZero N] {s : Finset V} (B : X.DominatingPolytopeData N s) (τ C₀ : ℝ)
    (v : PrimeTo F N) : Prop :=
  ∀ (h : Class F) (p : ModelComb),
    (Real.sqrt (resCard v.1))⁻¹ ≤ h.module → h.module < Real.sqrt (resCard v.1) →
    let R : ℝ := ∑' j : {j : ℤ // j ≠ 0},
      combWeight v.1 h p j.1 * X.θ B.last (h * primeClass v.1 ^ j.1)
    (∑' j : {j : ℤ // j ≠ 0}, combWeight v.1 h p j.1
        * X.sumAbsTheta (insert B.first (s ∪ B.middle)) (h * primeClass v.1 ^ j.1)) ≤ τ * R
      ∧ R ≤ C₀ * B.E (X.combPoint v h p)

structure IsNearBound (s : Finset V) (D : Val V → ℝ) (v : Place F) (M : ℝ) : Prop where
  unit : ∀ φ ∈ s, ∀ h γ κ, 0 < κ →
    |(∫ u, X.θ φ (h * Class.ofLocal v u) * v.kernel γ κ u ∂v.localAdditiveHaarMeasure)
        - v.nearLength γ κ * X.θ φ (h * Class.ofLocal v γ)| ≤ M * min 1 (crossingSlope v h γ κ)
  graph : ∀ h γ κ hκ,
    |X.restrict D (.crossing v h γ κ hκ)
        - v.nearLength γ κ * X.restrict D (.graph (h * Class.ofLocal v γ))|
      ≤ M * (1 + crossingSlope v h γ κ)
  fibre : ∀ h γ κ hκ,
    |X.restrict D (.crossing v h γ κ hκ) - X.restrict D (.fibre v)|
      ≤ M * crossingSlope v h γ κ + M * v.nearLength γ κ * X.sumAbsTheta s (h * Class.ofLocal v γ)
  fibres : ∀ φ ∈ s, 2 * |(X.graphFibreValuesOfTheta φ).a v| ≤ M ∧ 2 * |(X.graphFibreValuesOfTheta φ).a' v| ≤ M

structure PreBand (N : ℕ) [NeZero N] where
  K : Set (LevelClass F N)
  s : Finset V
  D : Val V → ℝ
  B : X.DominatingPolytopeData N s
  ε : ℝ
  S : Finset (Place F)
  M : ℝ
  K_compact : IsCompact K
  K_nhds : K ∈ nhds (1 : LevelClass F N)
  s_level : ↑s ⊆ X.levelPart N
  D_toric : IsToricIn (↑s) D
  D_nonneg : ∀ G ∈ X.surface, 0 ≤ D G
  carried : ∀ h, X.restrict D (.graph h) ≠ 0 → (QuotientGroup.mk h : LevelClass F N) ∈ K
  ε_pos : 0 < ε
  datum_ne_zero : ∃ h, ε * X.restrict B.E (.graph h) < X.restrict D (.graph h)
  S_level : ∀ v : Place F, Place.DividesLevel N v → v ∈ S
  S_card : 2 ≤ S.card
  S_fibres : ∀ v ∉ S, ∀ φ, (φ ∈ s ∨ φ ∈ B.middle ∨ φ = B.first ∨ φ = B.last) →
    (X.graphFibreValuesOfTheta φ).a v = 0 ∧ (X.graphFibreValuesOfTheta φ).a' v = 0

variable {X} in
def PreBand.bandPositivePart {N : ℕ} [NeZero N] (b : X.PreBand N) : Point F → ℝ := fun p =>
  max (X.restrict b.D p - b.ε * X.restrict b.B.E p
    - b.M * ∑ v ∈ b.S, (Point.z v p + Point.dualFibreCoeff v p)) 0

structure Band (N : ℕ) [NeZero N] extends X.PreBand N where
  τ : ℝ
  C₀ : ℝ
  τ_pos : 0 < τ
  small : 4 * τ * C₀ ≤ ε
  S_large : ∀ v : PrimeTo F N, Place.fin v.1 ∉ S → B.IsLarge τ C₀ v
  M_bound : ∀ v ∈ S, X.IsNearBound s D v M
  D₀ : X.ToricAt N
  D₀_eq : X.restrict D₀.1 = toPreBand.bandPositivePart

section Model

variable (α : Type*) [Lattice α] [OrderBot α] [RankLattice α]

structure Model where
  M : Monomials V α 2
  S : X.Square
  normalised : S.IsNormalised
  rk_Γ : ∀ P, IsPolytope P → RankLattice.rk (M.Γ P) = S.T P P / 2

variable {X α}

def Model.sections (𝓜 : X.Model α) (P : Val V → ℝ) {k : ℕ} (φ : Fin k → V) : α :=
  (Finset.univ : Finset (Finset (Fin k))).inf' Finset.univ_nonempty
    fun I => 𝓜.M.Γ (P - lin (∑ j ∈ I, φ j))

open Classical in
def Model.H0 (𝓜 : X.Model α) (D : Val V → ℝ) : α :=
  if h : ∃ x : (Val V → ℝ) × Σ k : ℕ, Fin k → V,
      IsPolytope x.1 ∧ D = x.1 - ∑ j, seg (x.2.2 j) then
    𝓜.sections h.choose.1 h.choose.2.2
  else ⊥

def Model.rankGlobalSections (𝓜 : X.Model α) (D : Val V → ℝ) : ℝ := RankLattice.rk (𝓜.H0 D)

end Model

end Exponents

variable (F)

abbrev ExponentSpace : Type := Grand.Exponent (1 * Module.finrank ℚ F)

def exponents : Exponents F (ExponentSpace F) :=
  letI : Grand.HasField (1 * Module.finrank ℚ F) := Grand.HasField.of F 1 one_pos
  { toFun := fun φ x => φ (Grand.adelicCoordinates (1 * Module.finrank ℚ F) fun _ => x)
    mirror := (Grand.Exponent.exponentFieldMirror (n := 1 * Module.finrank ℚ F)).toAddMonoidHom
    act := fun a => DistribSMul.toAddMonoidHom (ExponentSpace F)
      (Grand.ideleGL (1 * Module.finrank ℚ F) a)⁻¹ }

abbrev surface : Set (Val (ExponentSpace F)) := (exponents F).surface

abbrev Square : Type := (exponents F).Square

abbrev NumbersSquare : Type := (exponents F).NumbersSquare

variable {F} in
def numbersOfRankOne (Y : Numbers (ExponentSpace F)
    (2 * @Grand.HasField.frank _ (Grand.HasField.of F 1 one_pos))) : Numbers (ExponentSpace F) 2 :=
  Y

end MainClauses.RuledForms
