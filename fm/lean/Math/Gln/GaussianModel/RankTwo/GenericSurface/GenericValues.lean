import Gln.GaussianModel.RankTwo.GenericSurface.Defs
import Gln.GaussianModel.RankTwo.Planes.Defs

noncomputable section
namespace RankTwoForms
open GaussianFoundations GaussianFoundations.Galois Maass Lattices Planes Filter Topology

@[simps B s w α] def Member.problem (m : Member) (P : Problem) : Problem := .on P.sheet (m.g * P.B) (m.leg 0 * P.s) (m.leg 1 * P.w) P.α

@[simp] theorem Member.problem_sheet (m : Member) (P) : (m.problem P).sheet = P.sheet := rfl
theorem Member.problem_mk (m : Member) (B s w α) : m.problem ⟨B, s, w, α⟩ = ⟨m.g * B, m.leg 0 * s, m.leg 1 * w, α⟩ := rfl

def farLegs : Filter (Leg × Leg) := comap (fun l => (l.1 : ℝ) / l.2) atTop

def genericLegs : Filter (Leg × Leg) := farLegs ⊔ map Prod.swap farLegs

@[simps] def onLine (B : G) (l : Leg × Leg) (ζ : ℕ) : Problem := ⟨B * upper (ζ : Adele), l.1, l.2, 0⟩

def genericLimit (B : G) : Filter Problem := farLegs.bind fun l => map (onLine B l) atTop

@[ext] structure Anchor where
  g : G
  sheet : Cls

instance : Coe G Anchor := ⟨(⟨·, 0⟩)⟩
instance : Inhabited Anchor := ⟨1, 0⟩

@[simps] def Anchor.mirror (x : Anchor) : Anchor := ⟨x.g * fricke, -x.sheet⟩

abbrev Letter := Option Anchor × Member

variable {Ω : Lin} [Tensor Ω] {τ : Scale} {L : Lin} [World L] {W : AllFields τ L}

def Members.letter (S : Members Ω) (x : Letter) : Ω.Sub Unit := x.1.elim S.member (fun a m => S.value a.g m a.sheet) x.2

def Letter.problem (P : Problem) (x : Letter) : Problem := x.2.problem (x.1.elim P fun a => .ofPoint a.g P.s P.w a.sheet)

def Planes.Rules.member (Y : Rules W) (P : Problem) (m : Member) : L.Sub Unit := Y.val (m.problem P)

def Planes.Rules.letter (Y : Rules W) (P : Problem) (x : Letter) : L.Sub Unit := Y.val (x.problem P)

structure Members.Realises (S : Members Ω) (Y : Coordinate W) where
  sites_eq : S.sites = Y.sites
  base : SubField Ω
  emb : PartialFieldEmb base L
  neutral {ι : Type} [Finite ι] {X : Ω.Sub ι} : base X → Neutral (emb X)
  packings : base.HasPackings
  swaps : base.Swaps ⊤
  separable : ∃ (I : Type) (_ : Countable I) (s : I → Type) (_ : ∀ i, Finite (s i)) (A : ∀ i, Ω.Sub (s i)), base = .gen A
  const_eq : S.const = base.adjoin fun x : Anchor × Member => S.value x.1.g x.2 x.1.sheet
  generate : base.adjoin S.letter = ⊤
  act_base {ι : Type} [Finite ι] (m) {X : Ω.Sub ι} : base X → S.act m X = X
  mirror_base {ι : Type} [Finite ι] {X : Ω.Sub ι} : base X → S.mirror X = X
  fixed : TendsToType genericLegs (fun _ => emb) (fun l (x : Anchor × Member) => Y.member (.ofPoint x.1.g l.1 l.2 x.1.sheet) x.2)
    fun x => S.value x.1.g x.2 x.1.sheet
  moving (B) : TendsToType (genericLimit B) (fun _ => emb) Y.letter S.letter

namespace Members.Realises
variable {S : Members Ω} {Y : Coordinate W} (R : S.Realises Y) {ι : Type} [Finite ι]

variable (ι) in
abbrev Expr := GaussianFoundations.Expr R.base.toClass (fun _ : Equiv.Perm Site × Letter => Unit) ι

def generic (e : R.Expr ι) : Ω.Sub ι := e.eval (.id _) (allCopies S.letter)

def eval (e : R.Expr ι) (P : Problem) : L.Sub ι := e.eval R.emb.toPHom (allCopies (Y.letter P))

def HasDegree (X : Ω.Sub ι) (d : ℝ) : Prop := ∀ ε > 0, ∀ᶠ Λ in atTop, ∀ (e : R.Expr ι) (B), ∀ᶠ l in farLegs, ∀ᶠ ζ : ℕ in atTop,
  |tiltHt (Λ * (l.1 * Real.log ζ)) (R.eval e (onLine B l ζ)) / (l.1 * Real.log ζ) - d| ≤ ε + Λ * dist X (R.generic e)

end Members.Realises

structure Presurface.Realises (S : Presurface Ω) (Y : Coordinate W) extends toMembers : S.toMembers.Realises Y where
  ex_generic (m : Member) : ∀ ε > 0, ∀ᶠ n in atTop, ∀ᶠ l in genericLegs, Y.ex (m.problem (.ofPoint (S.generic n) l.1 l.2)) ≤ ε
  degree {ι : Type} [Finite ι] {X : Ω.Sub ι} : S.Formula X → toMembers.HasDegree X (ht (S.line.emb X))

end RankTwoForms
