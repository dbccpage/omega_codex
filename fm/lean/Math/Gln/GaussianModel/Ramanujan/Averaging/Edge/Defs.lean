import Gln.GaussianModel.Ramanujan.Variety.Constructions
import Gln.GaussianModel.Ramanujan.Sheaf.Abelian

namespace RamanujanBound.Average

open CategoryTheory Variety Polynomial

variable {k : Type} [Field k] {X : Variety k} {s : ℕ} {K : Type} [Field K] {C : Type*} [Category C] [Abelian C] [Linear K C]

def Generic (L : Fin s → X.System (Fin 2)) (z : X.Point) : Prop :=
  ∀ q : (spaces k (Prod.fst : Fin s × Fin 2 → _)).Form, MvPolynomial.aeval (fun p => (L p.1).val p.2) q.val ∈ z.ideal → q.val = 0

def FiniteOver (L : Fin s → X.System (Fin 2)) (I : Ideal X.A) : Prop := IsAntichain (· ≤ ·) {z ∈ X.zeros I | Generic L z}

def UnitOn (L : Fin s → X.System (Fin 2)) (I : Ideal X.A) (x : X.A) : Prop := ∀ z ∈ X.zeros I, Generic L z → x ∉ z.ideal

structure IsJets (L : Fin s → X.System (Fin 2)) (I : Ideal X.A) (J : GrMod X.deg C) : Prop where
  kills (a b) : ∀ x ∈ I, J.act a b x = 0
  isIso {a b x} : x ∈ X.deg (b - a) → UnitOn L I x → IsIso (J.act a b x)

structure Frac (L : Fin s → X.System (Fin 2)) (I : Ideal X.A) (b : X.G) where
  deg : X.G
  num : X.A
  den : X.A
  num_mem : num ∈ X.deg (deg - b)
  den_mem : den ∈ X.deg deg
  unit : UnitOn L I den

noncomputable def IsJets.frac {L : Fin s → X.System (Fin 2)} {I : Ideal X.A} {J : GrMod X.deg C} (h : IsJets L I J) {b : X.G} (f : Frac L I b) :
    J.obj b ⟶ J.obj 0 :=
  haveI := h.isIso (a := 0) (b := f.deg) (by simpa using f.den_mem) f.unit
  J.act b f.deg f.num ≫ inv (J.act 0 f.deg f.den)

def IsCoord (l : X.System (Fin 2)) (M : GrMod X.deg C) {b : X.G} (t : M.obj b ⟶ M.obj b) : Prop :=
  t ≫ M.act b (b + l.deg) (l.val 0) = M.act b (b + l.deg) (l.val 1)

def OnRoots (l : X.System (Fin 2)) (q : K[X]) (M : GrMod X.deg C) : Prop :=
  ∀ b, IsIso (M.act b (b + l.deg) (l.val 0)) ∧ ∃ t : End (M.obj b), IsCoord l M t ∧ aeval t q = 0

variable (K) in
def Scalar [Algebra k K] (M : GrMod X.deg C) : Prop := ∀ b (c : k), M.act b b (algebraMap k X.A c) = algebraMap k K c • 𝟙 _

structure IsRelation {N : Type} {W U U' V : C} (p : W ⟶ U) (p' : W ⟶ U') (f : N → (U ⟶ V)) (f' : N → (U' ⟶ V)) : Prop where
  eq (n) : p ≫ f n = p' ≫ f' n
  ext {T : C} (g : T ⟶ W) : g ≫ p = 0 → g ≫ p' = 0 → g = 0
  lift {T : C} (e : T ⟶ U) (e' : T ⟶ U') : (∀ n, e ≫ f n = e' ≫ f' n) → ∃ g : T ⟶ W, g ≫ p = e ∧ g ≫ p' = e'

end RamanujanBound.Average
