import Gln.Reciprocity.FontaineMazur.FineMarks.PureTraceLattice
import Gln.Reciprocity.FontaineMazur.FineMarks.LevelHomomorphisms

noncomputable section

open Real NumberField FontaineMazurTheory.Traces FontaineMazurTheory.Boxes

namespace FontaineMazurTheory.Fine

variable {Γ : Type} [Group Γ] {B : Base} {W : FrobeniusSetting Γ} {M A A' Ω : Type} [AddCommGroup M] [Module B.Adic M]
  [Module.Finite B.Adic M] [AddCommGroup A] [Finite A] [AddCommGroup A'] [Finite A'] [Finite Ω] [Nonempty Ω]

def pole {P : Points} (β : P.Pairing) (x : P.Point (A × A')) : ℝ := β.pair (P.noise Prod.fst) x

def lineNoiseFibrePoint (P : Points) (k n : ℕ) (ψ : M) (l : M →ₗ[B.Adic] B.Adic) : P.Point (B.Level M n) :=
  P.noise fun f => f - B.along n ψ (B.mul 1 k n (B.shift n k (B.atLevel n l f)))

def graphNoiseFibrePoint (P : Points) (k : ℕ) (ψ : M) (l : M →ₗ[B.Adic] B.Adic) (h : B.Digits k → A) :
    P.Point (B.Level M k × A) :=
  P.noise fun x => x - (B.along k ψ (B.atLevel k l x.1), h (B.atLevel k l x.1))

namespace Member

variable (T : Member B W) (S : W.Stage) (k : ℕ) (X : ℝ)

def lower (z : ℕ → Γ → S.Point Ω) : S.Point Ω :=
  S.barycentre (fun p v => T.elementNoiseWeight (S.frob v) • z p (S.frob v)) 1 1 X

theorem isBarycentre_lower {X : ℝ} (pos : 0 < X) (z : ℕ → Γ → S.Point Ω) :
    S.IsBarycentre (window 1 X) X (fun p v => T.elementNoiseWeight (S.frob v) • z p (S.frob v)) (T.lower S X z) := by
  unfold lower
  simpa only [one_mul] using S.isBarycentre _ 1 one_pos pos

def fibrePointNoiseBox : S.Point (T.Reg (2 * k)) :=
  T.lower S X fun _ φ => lineNoiseFibrePoint S.toPoints k (2 * k) (T.ρ φ T.vec) (T.coord φ)

def graph (h : ℕ → Γ → B.Digits k → A) : S.Point (T.Reg k × A) :=
  T.lower S X fun p φ => graphNoiseFibrePoint S.toPoints k (T.ρ φ T.vec) (T.coord φ) (h p φ)

def twist : S.Point (T.Reg k × T.Reg k) :=
  T.graph S k X fun p φ a =>
    B.along k (T.ρ φ T.vec) (T.χ φ ^ T.w • B.mul ((⌈X ^ T.w⌉₊ / p ^ T.w : ℝ) • 1) k k a)

def dualForm : S.Point (T.Reg k × B.Digits k) :=
  T.graph S k X fun _ φ a => B.mul ((√X ^ T.w / ⌈X ^ T.w⌉₊) • B.emb (T.dualTrace φ)) k k (T.χ φ⁻¹ ^ T.w • a)

def formSlope (p : ℕ) (φ : Γ) : B.Space := (√X ^ T.w / p ^ T.w) • B.emb (T.dualTrace φ)

def valueForm : S.Point (T.Reg k × B.Digits k) := T.graph S k X fun p φ => B.mul (T.formSlope X p φ) k k

end Member

end FontaineMazurTheory.Fine
