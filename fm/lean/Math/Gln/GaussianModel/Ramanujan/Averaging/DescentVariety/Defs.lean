import Gln.GaussianModel.Ramanujan.Averaging.Edge.Defs
import Gln.GaussianModel.Ramanujan.Cycles.Hypersurface.Families
import Gln.GaussianModel.Ramanujan.Variety.Dimension.GenericFibre
import Gln.GaussianModel.Ramanujan.Variety.Lefschetz.Basic
import Gln.GaussianModel.Ramanujan.Sheaf.Saturation

namespace RamanujanBound.Average

open CategoryTheory Variety

noncomputable section

variable {k : Type} [Field k] {P : Variety k}

@[simps] def family (B : P.Params) : P.Family B.τ :=
  ⟨fun v => B.deg (B.block v), fun v => B.lead (B.block v), B.eqn, fun _ => B.lead_mem _, B.eqn_mem,
    fun _ x h => (B.free x _ h).imp fun _ e => ⟨congrArg B.lead e.1, e.2⟩⟩

def horizontal (B : P.Params) (I : Ideal P.A) : Set P.Point := {z ∈ P.zeros I | (family B).Horizontal z}

structure Roots (B : P.Params) where
  Q : Variety k
  [projective : Q.Projective]
  π : Map Q P
  [linear : π.Linear]
  [affine : π.Affine]
  flat : π.FlatOn .univ
  polarises {h} : P.Polarises h → Q.Polarises (π.deg h)
  s : ℕ
  L : Fin s → Q.System (Fin 2)
  e : Fin s ≃ B.τ
  deg_eq (v : B.τ) : π.deg (B.deg (B.block v)) = ∑ᶠ (i) (_ : B.block (e i) = B.block v), (L i).deg
  sym : B.τ → MvPolynomial (Fin s) k
  independent : AlgebraicIndependent k sym
  constantCoeff (v : B.τ) : (sym v).constantCoeff = 0
  generic_iff (w : Q.Point) : Generic L w ↔ (family B).Horizontal (π.pt w)
  lead_eq (v : B.τ) : π.ring (B.lead (B.block v)) = ∏ᶠ (i) (_ : B.block (e i) = B.block v), (L i).val 0
  retract : Q.G →+ P.G
  retract_deg (g : P.G) : retract (π.deg g) = g
  first : Fin s → P.A
  first_mem (i) : first i ∈ P.deg (retract (L i).deg)
  first_dvd (i) : first i ∣ B.lead (B.block (e i))
  degrees : AddSubgroup.closure (.range π.deg ∪ .range fun i => (L i).deg) = ⊤
  generate : Subring.closure (.range π.ring ∪ .range fun p : Fin s × Fin 2 => (L p.1).val p.2) = ⊤
  lift {S : Type} [CommRing S] (φ : P.A →+* S) (a : Fin s → S) :
    (∀ v, φ (B.eqn v) = (sym v).eval₂ (φ.comp (algebraMap k _)) a * φ (B.lead (B.block v))) →
    ∃ ψ : Q.A →+* S, (∀ x, ψ (π.ring x) = φ x) ∧ ∀ i, ψ ((L i).val 0) = φ (first i) ∧ ψ ((L i).val 1) = a i * φ (first i)

attribute [instance] Roots.projective Roots.linear Roots.affine

structure Graph (T : Set P.Point) (n : ℕ) where
  deg : P.G
  den : P.Form
  num : Fin n → P.A
  den_ne : den.val ∉ P.torsion P.A
  num_mem (j) : num j ∈ P.deg (den.deg + deg)
  regular (j) : ∀ z ∈ T, num j ∈ z.near (Ideal.span {den.val})
  unit : ∀ z ∈ T, den.val ∈ z.near (Ideal.span (.range num))

def Graph.ideal {T : Set P.Point} {n : ℕ} (G : Graph T n) : Ideal (P.prod (space k (Fin n))).A :=
  (P.prod _).core (Ideal.comap (Algebra.TensorProduct.productMap (.id k P.A) (MvPolynomial.aeval G.num)) (P.torsion P.A))

namespace Roots

variable {B : P.Params} (R : Roots B) (n : ℕ)

abbrev stage : Variety k := R.Q.prod (space k (Fin n))

abbrev toBase : Map (R.stage n) P := R.π.comp (R.Q.fst _)

abbrev toProd : Map (R.stage n) (P.prod (space k (Fin n))) := (R.toBase n).pair (R.Q.snd _)

abbrev lines (i : Fin R.s) : (R.stage n).System (Fin 2) := (R.L i).pullback (R.Q.fst _)

section
variable {n} {C : Type*} [Category C] [Preadditive C]

abbrev res (M : (R.stage n).Sheaf C) : P.Sheaf C := M.restrict (R.toBase n).deg (R.toBase n).ring fun _ _ => (R.toBase n).map_mem

abbrev stageRestrictionFunctor : (R.stage n).Sheaf C ⥤ P.Sheaf C := GrMod.restrictF C (R.toBase n).deg (R.toBase n).ring fun _ _ => (R.toBase n).map_mem

variable {T : Set P.Point} (G : Graph T n)

def δ : (R.stage n).G →+ P.G := R.retract.coprod (zmultiplesHom _ G.deg)

theorem δ_mk (b : R.Q.G) (m : ℤ) : R.δ G (b, m) = R.retract b + m • G.deg := rfl

theorem δ_deg (g : P.G) : R.δ G ((R.toBase n).deg g) = g := (R.δ_mk G (R.π.deg g) 0).trans (by simp [R.retract_deg])

end

variable {n} in
structure Lies {T : Set P.Point} (G : Graph T n) (M : Type) [AddCommGroup M] [Module (R.stage n).A M] : Prop where
  kills : ∀ a ∈ G.ideal, ∀ m : M, (R.toProd n).ring a • m = 0
  saturated : (R.stage n).SaturatedOn ((R.toBase n).pt ⁻¹' T) M

end Roots

end

end RamanujanBound.Average
