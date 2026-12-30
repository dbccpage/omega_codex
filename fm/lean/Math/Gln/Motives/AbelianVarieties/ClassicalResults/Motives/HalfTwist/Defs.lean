import Gln.Motives.AbelianVarieties.ClassicalResults.ModuliSpaces.SiegelFamily.Defs
import Gln.Results.Clauses.AbelianVarieties.Statements.GaloisSteps

set_option autoImplicit false

noncomputable section
namespace AbelianMotives.ClassicalResults₂.HalfTwist₂
open ShtukaTheory.Abelian Matrix Complex Filter Topology NumberField
open SiegelFamily (sym siegel classicalThetaSeries pos)
open MainClauses.AbelianCuspForms (part)
open scoped Real

abbrev Mx (g : ℕ) (R : Type) := Matrix (HomologyBasisIndex g) (HomologyBasisIndex g) R
abbrev rat (R : Type) [Field R] {m n : Type} (f : Matrix m n ℚ) : Matrix m n R := f.map (↑)
abbrev Sp (g : ℕ) (R : Type) [CommRing R] := symplecticGroup (Fin g) R

structure Pol {n : Type} [Fintype n] [DecidableEq n] (ψ j : Matrix n n ℝ) : Prop where
  sq : j * j = -1
  alt : ψᵀ = -ψ
  inv : jᵀ * ψ * j = ψ
  pos (a) : a ≠ 0 → 0 < a ⬝ᵥ ψ *ᵥ j *ᵥ a

variable {g : ℕ}

def cx (τ : sym g) : Mx g ℝ :=
  let X : Matrix (Fin g) (Fin g) ℝ := .of fun i j => (τ.1 i j).re
  let Y : Matrix (Fin g) (Fin g) ℝ := .of fun i j => (τ.1 i j).im
  fromBlocks (Y⁻¹ * X) Y⁻¹ (-Y - X * Y⁻¹ * X) (-(X * Y⁻¹))

def Rel (s : Mx g ℝ) (τ τ' : sym g) : Prop := cx τ' * s = s * cx τ

def SiegelSpaceComplexStructures : Prop := ∀ g : ℕ, (∀ τ ∈ siegel g, (∀ a, pos τ (cx τ *ᵥ a) = I • pos τ a) ∧ Pol (J (Fin g) ℝ) (cx τ)) ∧
  (∀ j, Pol (J (Fin g) ℝ) j → ∃! τ, τ ∈ siegel g ∧ cx τ = j) ∧ ContinuousOn cx (siegel g) ∧
  ∀ s ∈ Sp g ℝ, ∃ f : sym g → sym g, AnalyticOnNhd ℂ f (siegel g) ∧ ∀ τ ∈ siegel g, f τ ∈ siegel g ∧ Rel s τ (f τ)

def StSympQ : Prop := ∀ (n : Type) [Fintype n] [DecidableEq n] (ψ : Matrix n n ℚ), ψᵀ = -ψ → ψ.det ≠ 0 →
  ∃ (g : ℕ) (b : Matrix (HomologyBasisIndex g) n ℚ) (b' : Matrix n (HomologyBasisIndex g) ℚ), b * b' = 1 ∧ b' * b = 1 ∧ bᵀ * J (Fin g) ℚ * b = ψ

structure Datum (g : ℕ) where
  τ₀ : sym g
  mem : τ₀ ∈ siegel g
  𝒜 : Submodule ℚ (Mx g ℚ)
  star : ∀ f ∈ 𝒜, J (Fin g) ℚ * fᵀ * J (Fin g) ℚ ∈ 𝒜
  lie : ∀ f ∈ 𝒜, cx τ₀ * rat ℝ f - rat ℝ f * cx τ₀ ∈ Submodule.span ℝ (rat ℝ '' (𝒜 : Set (Mx g ℚ)))
  aniso (a : HomologyBasisIndex g → ℚ) : a ≠ 0 → ∃ f ∈ 𝒜, a ⬝ᵥ J (Fin g) ℚ *ᵥ f *ᵥ a ≠ 0

namespace Datum
variable (D : Datum g)

def X : Set (sym g) := {τ | τ ∈ siegel g ∧ ∀ f ∈ D.𝒜, Commute (cx τ * cx D.τ₀) (rat ℝ f)}

def Γ : Subgroup (Sp g ℤ) where
  carrier := {s | (∃ w, s.1 = 1 + 8 • w) ∧ ∀ f ∈ D.𝒜, Commute (intMat ℚ s.1) f}
  one_mem' := ⟨⟨0, by simp⟩, fun f _ => by
    rw [show intMat ℚ (1 : Sp g ℤ).1 = 1 from Matrix.map_one _ Int.cast_zero Int.cast_one]; exact .one_left _⟩
  mul_mem' := by
    rintro a b ⟨⟨w, hw⟩, h⟩ ⟨⟨w', hw'⟩, h'⟩
    refine ⟨⟨w + w' + 8 • (w * w'), ?_⟩, fun f hf => ?_⟩
    · rw [Submonoid.coe_mul, hw, hw']; simp only [add_mul, mul_add, one_mul, mul_one, smul_add, smul_mul_assoc, mul_smul_comm]; abel
    · rw [show intMat ℚ (a * b).1 = intMat ℚ a.1 * intMat ℚ b.1 from Matrix.map_mul (f := Int.castRingHom ℚ)]
      exact (h f hf).mul_left (h' f hf)
  inv_mem' := by
    rintro a ⟨⟨w, hw⟩, h⟩
    have e : (a⁻¹).1 * a.1 = 1 := congrArg Subtype.val (inv_mul_cancel a)
    have e' : a.1 * (a⁻¹).1 = 1 := congrArg Subtype.val (mul_inv_cancel a)
    have c (x y : Mx g ℤ) (h : x * y = 1) : intMat ℚ x * intMat ℚ y = 1 :=
      (Matrix.map_mul (f := Int.castRingHom ℚ)).symm.trans (by rw [h]; exact Matrix.map_one _ (map_zero _) (map_one _))
    refine ⟨⟨-((a⁻¹).1 * w), ?_⟩, fun f hf => ?_⟩
    · generalize (a⁻¹).1 = x at e
      rw [hw, mul_add, mul_one, mul_smul_comm] at e
      rw [smul_neg, ← e]; abel
    · exact Commute.units_inv_left (u := ⟨_, _, c _ _ e', c _ _ e⟩) (h f hf)

structure Chart where
  n : ℕ
  B : Set (Fin n → ℂ)
  κ : (Fin n → ℂ) → sym g
  κ' : sym g → Fin n → ℂ
  isOpen : IsOpen B
  convex : Convex ℝ B
  analytic : AnalyticOnNhd ℂ κ B
  analytic' : AnalyticOnNhd ℂ κ' (siegel g)
  bij : Set.BijOn κ B D.X
  left : Set.LeftInvOn κ' κ B
end Datum

def StStable : Prop := ∀ (g : ℕ) (D : Datum g), D.τ₀ ∈ D.X ∧
  (∀ s ∈ Sp g ℝ, (∀ f ∈ D.𝒜, Commute s (rat ℝ f)) → ∀ τ ∈ D.X, ∀ τ' ∈ siegel g, Rel s τ τ' → τ' ∈ D.X) ∧
  ∀ τ ∈ D.X, cx τ * cx D.τ₀ ∈ Sp g ℝ ∧ ∀ f ∈ D.𝒜, cx τ * rat ℝ f * cx τ = cx D.τ₀ * rat ℝ f * cx D.τ₀

def StChart : Prop := ∀ (g : ℕ) (D : Datum g), Nonempty D.Chart

def StMahlerS : Prop := ∀ (g : ℕ) (ε : ℝ), 0 < ε → ∃ K : Set (sym g), IsCompact K ∧ K ⊆ siegel g ∧ ∀ τ ∈ siegel g,
  (∀ a : HomologyBasisIndex g → ℤ, a ≠ 0 → ε ≤ (fun i => (a i : ℝ)) ⬝ᵥ J (Fin g) ℝ *ᵥ cx τ *ᵥ fun i => (a i : ℝ)) →
  ∃ s ∈ Sp g ℤ, ∃ τ' ∈ K, Rel (intMat ℝ s) τ' τ

def StCocompact : Prop := ∀ (g : ℕ) (D : Datum g), ∃ K : Set (sym g), IsCompact K ∧ K ⊆ D.X ∧
  ∀ τ ∈ D.X, ∃ γ ∈ D.Γ, ∃ τ' ∈ K, Rel (intMat ℝ γ.1) τ' τ

def StFixed : Prop := ∀ (g : ℕ) (D : Datum g) (Γ' : Subgroup D.Γ) (c : Mx g ℝ), Γ'.FiniteIndex →
  (∀ γ ∈ Γ', Commute (intMat ℝ γ.1.1) c) → ∀ τ ∈ D.X, Commute (cx τ * cx D.τ₀) c

def quad (τ : sym g) (a : HomologyBasisIndex g → ℝ) : ℂ := ∑ i, a (.inl i) * pos τ a i

def th (τ : sym g) (a : HomologyBasisIndex g → ℝ) : ℂ := exp (π * I * quad τ a) * classicalThetaSeries 1 (fun _ => 0) τ (pos τ a)

def P (τ : sym g) (a : HomologyBasisIndex g → ℝ) (c : Fin g → Fin 4) : ℂ := exp (4 * π * I * quad τ a) * classicalThetaSeries 4 c τ (pos τ a)

def half (η : HomologyBasisIndex g → Fin 2) : HomologyBasisIndex g → ℝ := fun i => ((η i : ℕ) : ℝ) / 2

def StQuasi : Prop := ∀ (g : ℕ) (a : HomologyBasisIndex g → ℝ), AnalyticOnNhd ℂ (th · a) (siegel g) ∧ ∀ τ ∈ siegel g, ∀ n : HomologyBasisIndex g → ℤ,
  th τ (a + fun i => (n i : ℝ)) = exp (π * I * ∑ i, ((n (.inl i) * n (.inr i) : ℤ) + a (.inl i) * n (.inr i) - n (.inl i) * a (.inr i) : ℂ)) * th τ a

def StComb : Prop := ∀ g : ℕ, (∀ a c, ∃ k : (HomologyBasisIndex g → Fin 2) → ℂ, ∀ τ ∈ siegel g, P τ a c = ∑ η, k η * th τ (2 • a + half η)) ∧
  ∀ s ∈ Sp g ℤ, (∃ w, s = 1 + 8 • w) → ∀ τ ∈ siegel g, ∀ τ' ∈ siegel g, ∀ c : ℂ, (∀ a, th τ' (intMat ℝ s *ᵥ a) = c * th τ a) →
    ∀ a, P τ' (intMat ℝ s *ᵥ a) = c • P τ a

def StMove : Prop := ∀ g : ℕ, ∀ s ∈ Sp g ℤ, (∃ w, s = 1 + 8 • w) → ∀ τ ∈ siegel g, ∀ τ' ∈ siegel g, Rel (intMat ℝ s) τ τ' →
  ∃ c : ℂ, c ≠ 0 ∧ ∀ a, th τ' (intMat ℝ s *ᵥ a) = c * th τ a

def StFour : Prop := ∀ (g : ℕ) (a : HomologyBasisIndex g → ℝ), ∃ k : (Fin 4 → HomologyBasisIndex g → Fin 2) → ℂ, ∀ τ ∈ siegel g,
  th τ a ^ 4 = ∑ η, k η * (th τ (2 • a + half (η 0)) * th τ (half (η 1)) * th τ (half (η 2)) * th τ (half (η 3)))

def LefschetzLevelFourInjective : Prop := ∀ (g : ℕ), ∀ τ ∈ siegel g, ∀ a b, Same (P τ a) (P τ b) ↔ ∀ i, ∃ k : ℤ, a i - b i = k

def StGeneral : Prop := ∀ (n : ℕ) (B : Set (Fin n → ℂ)) (ι : Type) [Countable ι] (f : ι → (Fin n → ℂ) → ℂ), IsOpen B → IsPreconnected B →
  B.Nonempty → (∀ i, AnalyticOnNhd ℂ (f i) B) → ∃ x ∈ B, ∀ i, f i x = 0 → ∀ y ∈ B, f i y = 0

def StDim : Prop := ∀ (n : ℕ) (B K : Set (Fin n → ℂ)) (ν : (Fin n → ℂ) → ℝ), IsOpen B → IsCompact K → K ⊆ B → ContinuousOn ν B →
  (∀ x ∈ B, 0 < ν x) → ∃ C : ℕ, ∀ (k : ℕ) (ι : Type) [Fintype ι] (F : ι → (Fin n → ℂ) → ℂ), (∀ i, AnalyticOnNhd ℂ (F i) B) →
    (∀ x ∈ B, ∃ x' ∈ K, ∃ c : ℂ, ν x = ‖c‖ * ν x' ∧ ∀ i, F i x = c ^ k * F i x') → C * (k + 1) ^ n < Fintype.card ι →
    ∃ a : ι → ℂ, a ≠ 0 ∧ ∀ x ∈ B, ∑ i, a i * F i x = 0

def Imm {n : ℕ} {ι : Type} (θ : ι → (Fin n → ℂ) → ℂ) (x : Fin n → ℂ) : Prop :=
  ∀ v (l : ℂ), (∀ i, fderiv ℂ (θ i) x v = l * θ i x) → v = 0

def StDegree : Prop := ∀ (n : ℕ) (B K : Set (Fin n → ℂ)) (ι : Type) [Fintype ι] (θ : ι → (Fin n → ℂ) → ℂ)
  (𝓡 : (Fin n → ℂ) → (Fin n → ℂ) → ℂ → Prop), IsOpen B → IsCompact K → K ⊆ B → (∀ i, AnalyticOnNhd ℂ (θ i) B) →
  (∀ x ∈ B, ∃ i, θ i x ≠ 0) → (∃ x ∈ B, Imm θ x) → (∀ x ∈ B, ∃ x' ∈ K, ∃ c, 𝓡 x x' c) → (∀ x x' c, 𝓡 x x' c → ∀ i, θ i x = c * θ i x') →
  ∃ C : ℕ, ∀ (e : ℕ) (G H : (Fin n → ℂ) → ℂ), AnalyticOnNhd ℂ G B → AnalyticOnNhd ℂ H B →
    (∀ x x' c, 𝓡 x x' c → G x = c ^ e * G x' ∧ H x = c ^ e * H x') →
    ∃ (k : ℕ) (q : Fin (C + 1) → MvPolynomial ι ℂ), (∀ i, (q i).IsHomogeneous k) ∧ (∃ i, ∃ x ∈ B, (q i).eval (θ · x) ≠ 0) ∧
      ∀ x ∈ B, ∑ i, (q i).eval (θ · x) * G x ^ (i : ℕ) * H x ^ (C - i) = 0

def ThetaNullImmersion : Prop := ∀ (g : ℕ) (D : Datum g) (C : D.Chart), (∀ τ ∈ siegel g, ∃ η, th τ (half η) ≠ 0) ∧
  ∃ x ∈ C.B, Imm (fun η x => th (C.κ x) (half η)) x

structure Sys (D : Datum g) extends D.Chart where
  act : D.Γ → (Fin n → ℂ) → Fin n → ℂ
  c : D.Γ → (Fin n → ℂ) → ℂ
  maps (γ) : Set.MapsTo (act γ) B B
  an (γ) : AnalyticOnNhd ℂ (act γ) B
  one : ∀ x ∈ B, act 1 x = x
  mul (γ γ') : ∀ x ∈ B, act (γ * γ') x = act γ (act γ' x)
  ne (γ) : ∀ x ∈ B, c γ x ≠ 0
  move (γ a) : ∀ x ∈ B, th (κ (act γ x)) (intMat ℝ γ.1.1 *ᵥ a) = c γ x * th (κ x) a
  moveP (γ a) : ∀ x ∈ B, P (κ (act γ x)) (intMat ℝ γ.1.1 *ᵥ a) = c γ x • P (κ x) a
  null (γ η) : ∀ x ∈ B, th (κ (act γ x)) (half η) = c γ x * th (κ x) (half η)
  degree : ∃ C : ℕ, ∀ (e : ℕ) (G H : (Fin n → ℂ) → ℂ), AnalyticOnNhd ℂ G B → AnalyticOnNhd ℂ H B →
    (∀ γ, ∀ x ∈ B, G (act γ x) = c γ x ^ e * G x ∧ H (act γ x) = c γ x ^ e * H x) →
    ∃ (k : ℕ) (q : Fin (C + 1) → MvPolynomial (HomologyBasisIndex g → Fin 2) ℂ), (∀ i, (q i).IsHomogeneous k) ∧
      (∃ i, ∃ x ∈ B, (q i).eval (fun η => th (κ x) (half η)) ≠ 0) ∧
      ∀ x ∈ B, ∑ i, (q i).eval (fun η => th (κ x) (half η)) * G x ^ (i : ℕ) * H x ^ (C - i) = 0

def StSys : Prop := ∀ (g : ℕ) (D : Datum g), Nonempty (Sys D)

abbrev DyadicVector (g : ℕ) := ℕ × (HomologyBasisIndex g → ℤ)
def vec (R : Type) [Field R] (a : DyadicVector g) : HomologyBasisIndex g → R := fun i => a.2 i / 2 ^ a.1

structure Fld (D : Datum g) where
  L : Type
  [field : Field L]
  [algebra : Algebra ℂ L]
  act : D.Γ →* (L ≃ₐ[ℂ] L)
  R : Subalgebra ℂ L
  Q : DyadicVector g → (Fin g → Fin 4) → R
  s : Finset L
  sub : ∀ x ∈ s, x ∈ R
  fixed (γ) : ∀ x ∈ s, act γ x = x
  integral : ∀ x ∈ R, IsIntegral (Algebra.adjoin ℂ (s : Set L)) x
  frac (x : L) : ∃ a ∈ R, ∃ b ∈ R, x = a / b
  move (γ j a c) : act γ (Q (j, a) c) = Q (j, γ.1.1 *ᵥ a) c
  special : ∃ (ev : R →ₐ[ℂ] ℂ) (k : ℂ), k ≠ 0 ∧ ∀ a c, ev (Q a c) = k * P D.τ₀ (vec ℝ a) c
  general : ∃ τ ∈ siegel g, ∃ (ev : R →ₐ[ℂ] ℂ) (k : ℂ), k ≠ 0 ∧ (∀ a c, ev (Q a c) = k * P τ (vec ℝ a) c) ∧
    Set.InjOn ev (Subring.closure (Set.range (Function.uncurry Q)))
  degree : ∃ C : ℕ, ∀ x : L, (∀ γ, act γ x = x) → ∃ p : Polynomial (Algebra.adjoin ℂ (s : Set L)), p ≠ 0 ∧ p.natDegree ≤ C ∧
    Polynomial.aeval x p = 0

attribute [instance] Fld.field Fld.algebra

def StFld : Prop := ∀ (g : ℕ) (D : Datum g), Sys D → Nonempty (Fld D)

def fix {C : Type} [Field C] (c : Set C) : Subgroup (RingAut C) := fixingSubgroup (RingAut C) c

def Large {C : Type} [Field C] (H : Subgroup (RingAut C)) : Prop := ∃ c : Finset C, H.relIndex (fix (c : Set C)) ≠ 0

def StLarge : Prop := ∀ (C : Type) [Field C], (∀ c : Finset C, Large (fix (c : Set C))) ∧
  (∀ H H' : Subgroup (RingAut C), Large H → Large H' → Large (H ⊓ H')) ∧
  ∀ (H : Subgroup (RingAut C)) (c c' : Set C), c ⊆ c' → H.relIndex (fix c) ≠ 0 → H.relIndex (fix c') ≠ 0

def intCl (C : Type) {Ω : Type} [Field C] [Field Ω] [Algebra C Ω] (s : Finset Ω) : Subalgebra C Ω :=
  (integralClosure (Algebra.adjoin C (s : Set Ω)) Ω).restrictScalars C

structure Lifts {C Ω : Type} [Field C] [Field Ω] [Algebra C Ω] {s : Finset Ω} (φ : intCl C s →ₐ[C] C) (σ : RingAut C)
    (σ' : RingAut Ω) : Prop where
  fixes : σ' ∈ fix (s : Set Ω)
  const (x) : σ' (algebraMap C Ω x) = algebraMap C Ω (σ x)
  comm (x : intCl C s) : ∃ y : intCl C s, y.1 = σ' x.1 ∧ φ y = σ (φ x)

def StSpec : Prop := ∀ (C Ω : Type) [Field C] [CharZero C] [IsAlgClosed C] [Field Ω] [IsAlgClosed Ω] [Algebra C Ω] (s : Finset Ω),
  Nonempty (intCl C s →ₐ[C] C) ∧
  (∀ (R : Subalgebra C Ω) (le : R ≤ intCl C s) (ev : R →ₐ[C] C), (s : Set Ω) ⊆ R → ∃ φ : intCl C s →ₐ[C] C, φ.comp (Subalgebra.inclusion le) = ev) ∧
  ∀ (φ : intCl C s →ₐ[C] C) (c : Finset Ω) (G : Subgroup (RingAut Ω)), (∀ x ∈ c, IsAlgebraic (Algebra.adjoin C (s : Set Ω)) x) →
    G.relIndex (fix (c : Set Ω)) ≠ 0 → ∃ H : Subgroup (RingAut C), Large H ∧ ∀ σ ∈ H, ∃ σ' ∈ G, Lifts φ σ σ'

def StIso : Prop := (∀ (Ω : Type) [Field Ω] [IsAlgClosed Ω] [Algebra ℂ Ω] (s : Finset Ω) (R : Type) [CommRing R] [Countable R]
    (i : R →+* Ω) (ev : R →+* ℂ), (∀ x : Ω, IsAlgebraic (Algebra.adjoin ℂ (s : Set Ω)) x) → Function.Injective i → Function.Injective ev →
    ∃ Φ : Ω ≃+* ℂ, ∀ x, Φ (i x) = ev x) ∧
  ∀ (F : Subfield ℂ) [Countable F] (x : ℂ), (∀ c : RingAut ℂ, (∀ a ∈ F, c a = a) → c x = x) → x ∈ F

abbrev up (u : GL (HomologyBasisIndex g) ℤ_[2]) : Mx g ℚ_[2] := u.1.map (↑)

def Acts {Ω ι : Type} [Field Ω] (Q : DyadicVector g → ι → Ω) (σ : RingAut Ω) (u : GL (HomologyBasisIndex g) ℤ_[2]) : Prop :=
  ∀ a b, ‖up u *ᵥ vec ℚ_[2] a - vec ℚ_[2] b‖ ≤ 1 → Same (σ ∘ Q a) (Q b)

def Sharp {Ω ι : Type} [Field Ω] (Q : DyadicVector g → ι → Ω) : Prop := ∀ a b, Same (Q a) (Q b) ↔ ∀ i, ∃ k : ℤ, vec ℚ a i - vec ℚ b i = k

def StActs : Prop := ∀ (g : ℕ) (Ω ι : Type) [Field Ω] (Q : DyadicVector g → ι → Ω), Sharp Q →
  (∃ (G : Subgroup (RingAut Ω)) (ρ : G →* GL (HomologyBasisIndex g) ℤ_[2]), ∀ σ u, Acts Q σ u ↔ ∃ h : σ ∈ G, ρ ⟨σ, h⟩ = u) ∧
  (∀ (σ : RingAut Ω) (γ : Sp g ℤ), (∀ j a, Same (σ ∘ Q (j, a)) (Q (j, γ.1 *ᵥ a))) → ∃ u, Acts Q σ u ∧ up u = intMat ℚ_[2] γ.1) ∧
  ∀ σ u (f : Mx g ℚ), Acts Q σ u → (∀ (j : ℕ) (t : Finset (HomologyBasisIndex g → ℤ)), ∃ γ : Mx g ℤ, Commute (intMat ℚ γ) f ∧
    ∀ a ∈ t, Same (σ ∘ Q (j, a)) (Q (j, γ *ᵥ a))) → Commute (up u) (rat ℚ_[2] f)

def StLimit : Prop := ∀ (g : ℕ) (D : Datum g) (F : Fld D), ∃ t : Finset F.L, ∀ (Ω : Type) [Field Ω] [Algebra F.L Ω] (δ : F.L →+* Ω),
  (∀ z : ℂ, δ (algebraMap ℂ F.L z) = algebraMap F.L Ω (algebraMap ℂ F.L z)) → (∀ x ∈ t, δ x = algebraMap F.L Ω x) →
  ∀ w : Finset F.L, ∃ γ, ∀ x ∈ w, δ x = algebraMap F.L Ω (F.act γ x)

abbrev tors (τ : sym g) (a : DyadicVector g) := P τ (vec ℝ a)

def Normal : Prop := ∀ g : ℕ, ∀ τ ∈ siegel g, ∃ c : Finset ℂ, ∀ σ ∈ fix (c : Set ℂ), ∃ u, Acts (tors τ) σ u

def DelignePrincipleBCompactBase : Prop := ∀ (g : ℕ) (D : Datum g), ∃ H : Subgroup (RingAut ℂ), Large H ∧ ∀ σ ∈ H, ∀ u, Acts (tors D.τ₀) σ u →
  ∃ Γ' : Subgroup D.Γ, Γ'.FiniteIndex ∧ ∀ f ∈ D.𝒜, ∀ γ ∈ Γ', Commute (intMat ℚ_[2] γ.1.1) (up u⁻¹ * rat ℚ_[2] f * up u)

abbrev SquareMatrix₁₄ (N : ℕ) (R : Type) := Matrix (Fin N) (Fin N) R

def complexTrace₂ {n : Type} [Fintype n] (j : Matrix n n ℝ) (m : Matrix n n ℚ) : ℂ := ((m.trace : ℂ) - I * ((j * rat ℝ m).trace : ℝ)) / 2

section
variable {F : Type} [Field F] [NumberField F] {N : ℕ}

def sig (z : F →ₐ[ℚ] SquareMatrix₁₄ N ℚ) (j : SquareMatrix₁₄ N ℝ) (φ : F →+* ℂ) : ℕ :=
  Module.finrank ℂ ↥(part z φ ⊓ Module.End.eigenspace (toLin' (j.map ((↑) : ℝ → ℂ))) I)

structure Action (z : F →ₐ[ℚ] SquareMatrix₁₄ N ℚ) (ψ : SquareMatrix₁₄ N ℚ) (j : SquareMatrix₁₄ N ℝ) : Prop where
  pol : Pol (rat ℝ ψ) j
  comm (a) : Commute j (rat ℝ (z a))

structure Herm [IsCMField F] (z : F →ₐ[ℚ] SquareMatrix₁₄ N ℚ) (ψ : SquareMatrix₁₄ N ℚ) (j : SquareMatrix₁₄ N ℝ) : Prop extends Action z ψ j where
  adj (a) : (z a)ᵀ * ψ = ψ * z (IsCMField.complexConj F a)

structure Twisted [IsCMField F] (z : F →ₐ[ℚ] SquareMatrix₁₄ N ℚ) (ψ ψ' : SquareMatrix₁₄ N ℚ) (j j' : SquareMatrix₁₄ N ℝ) : Prop where
  herm : Herm z ψ j
  herm' : Herm z ψ' j'
  form : ∃ δ, ψ' = ψ * z δ
  sub : j' - j ∈ Submodule.span ℝ (Set.range fun a => rat ℝ (z a))
  along (j₁) : Action z ψ j₁ → ∃ j₁', Action z ψ' j₁' ∧ j₁' * j' = j₁ * j
  cases : j' = j ∨ ∀ x : Fin N → ℚ, x ≠ 0 → ∃ a, x ⬝ᵥ ψ *ᵥ z a *ᵥ x ≠ 0
end

def StSig : Prop := ∀ (F : Type) [Field F] [NumberField F] (N : ℕ) (z : F →ₐ[ℚ] SquareMatrix₁₄ N ℚ) (ψ j), Action z ψ j →
  (∀ a, complexTrace₂ j (z a) = ∑ φ : F →+* ℂ, sig z j φ * φ a) ∧
  ∀ φ, (sig z j φ + sig z j (ComplexEmbedding.conjugate φ)) * Module.finrank ℚ F = N

def StInduce : Prop := ∀ (E F : Type) [Field E] [NumberField E] [Field F] [NumberField F] (i : E →+* F) (M : ℕ) (y : E →ₐ[ℚ] SquareMatrix₁₄ M ℚ) (ψ₀ j₀),
  Action y ψ₀ j₀ → ∃ (N : ℕ) (z : F →ₐ[ℚ] SquareMatrix₁₄ N ℚ) (ψ : SquareMatrix₁₄ N ℚ) (j : SquareMatrix₁₄ N ℝ) (ι : Matrix (Fin N) (Fin M) ℚ), Action z ψ j ∧
    rat ℝ ι * j₀ = j * rat ℝ ι ∧ N * Module.finrank ℚ E = M * Module.finrank ℚ F ∧ (∀ φ, sig z j φ = sig y j₀ (φ.comp i)) ∧
    ∀ (k : Type) [Field k] [CharZero k] [IsAlgClosed k] (l : F →+* k), ∃ p ∈ Submodule.span k (Set.range fun a => rat k (z a)),
      Set.BijOn (p * rat k ι).mulVec (part y (l.comp i)) (part z l)

def StAverage : Prop := ∀ (F : Type) [Field F] [NumberField F] [IsCMField F] (N : ℕ) (z : F →ₐ[ℚ] SquareMatrix₁₄ N ℚ) (ψ j),
  Action z ψ j → ∃ ψ₁, Herm z ψ₁ j

def StTwist : Prop := ∀ (F : Type) [Field F] [NumberField F] [IsCMField F] (N : ℕ) (z : F →ₐ[ℚ] SquareMatrix₁₄ N ℚ) (ψ j) (S : Set (F →+* ℂ)),
  Herm z ψ j → (∀ φ ∈ S, sig z j φ = 0) → ∃ ψ' j', Twisted z ψ ψ' j j' ∧ ∀ φ,
    (φ ∈ S ∨ ComplexEmbedding.conjugate φ ∈ S → sig z j' φ = sig z j (ComplexEmbedding.conjugate φ)) ∧
    (φ ∉ S → ComplexEmbedding.conjugate φ ∉ S → sig z j' φ = sig z j φ)

def StDatum : Prop := ∀ (F : Type) [Field F] [NumberField F] [IsCMField F] (N : ℕ) (z : F →ₐ[ℚ] SquareMatrix₁₄ N ℚ) (ψ ψ' j j'),
  Twisted z ψ ψ' j j' → j' ≠ j → ∃ (g : ℕ) (D : Datum g) (i : Fin 2 → Matrix (HomologyBasisIndex g) (Fin N) ℚ) (p : Fin 2 → Matrix (Fin N) (HomologyBasisIndex g) ℚ),
    (∀ a b, p a * i b = if a = b then 1 else 0) ∧ ∑ a, i a * p a = 1 ∧ rat ℝ (i 0) * j = cx D.τ₀ * rat ℝ (i 0) ∧
    rat ℝ (i 1) * j' = cx D.τ₀ * rat ℝ (i 1) ∧ (∀ a b, i a * p b ∈ D.𝒜) ∧
    ∀ j₁, Action z ψ j₁ → ∃ τ ∈ D.X, cx τ * cx D.τ₀ = ∑ a, rat ℝ (i a) * (j₁ * j) * rat ℝ (p a)

def StScalar : Prop := ∀ (F : Type) [Field F] [NumberField F] [IsCMField F] (N : ℕ) (z : F →ₐ[ℚ] SquareMatrix₁₄ N ℚ) (ψ j) (c : SquareMatrix₁₄ N ℚ),
  Herm z ψ j → (∀ d : SquareMatrix₁₄ N ℚ, (∀ a, Commute d (z a)) → Commute j (rat ℝ d) → Commute c d) →
  (∀ j₁, Action z ψ j₁ → Commute (j₁ * j) (rat ℝ c)) → c ∈ Set.range z

def StSpan : Prop := ∀ (k : Type) [Field k] [CharZero k] (N : ℕ) (S : Set (SquareMatrix₁₄ N ℚ)) (w : SquareMatrix₁₄ N k), (∀ d ∈ S, Commute w (rat k d)) →
  w ∈ Submodule.span k (rat k '' {c | ∀ d ∈ S, Commute c d})

def StPairAlg : Prop := ∀ (F E : Subfield ℂ) [NumberField F] [NumberField E] (N n d d' : ℕ) (D : Subalgebra ℚ (SquareMatrix₁₄ N ℚ)) (μ : SquareMatrix₁₄ N ℚ →ₗ[ℚ] ℂ)
  (z : F →ₐ[ℚ] SquareMatrix₁₄ N ℚ) (w : E →ₙ+* SquareMatrix₁₄ N ℚ) (r : (F →+* ℂ) → ℕ) (m : (E →+* ℂ) → ℕ)
  (A : Fin d ⊕ Fin d' → Matrix (Fin N) (Fin n) ℂ) (B : Fin d ⊕ Fin d' → Matrix (Fin n) (Fin N) ℂ), 0 < n → 0 < d → 0 < d' →
  (∀ x ∈ D, ∀ y ∈ D, μ (x * y) = μ (y * x)) → (∀ a, z a ∈ D) → (∀ a, w a ∈ D) → (∀ a, ∀ y ∈ D, w a * y * w 1 = w 1 * y * w a) →
  (∀ a, μ (z a) = ∑ φ : F →+* ℂ, (d * r φ : ℕ) * φ a) → (∀ a, μ (w a) = ∑ φ : E →+* ℂ, m φ * φ a) →
  (∀ k, B k * A k = 1) → (∀ k l, A k * B l ∈ Submodule.span ℂ (rat ℂ '' (D : Set (SquareMatrix₁₄ N ℚ)))) →
  (∀ k (a : F), rat ℂ (z a) * A (.inl k) = (a : ℂ) • A (.inl k)) → (∀ k (a : E), rat ℂ (w a) * A (.inr k) = (a : ℂ) • A (.inr k)) →
  ∑ k, A (.inl k) * B (.inl k) ∈ Submodule.span ℂ (Set.range fun a => rat ℂ (z a)) →
  ∑ k, A (.inr k) * B (.inr k) ∈ Submodule.span ℂ (Set.range fun a => rat ℂ (w a)) →
  (∀ k l, k ≠ l → B (.inl k) * A (.inl l) = 0) → (∀ k l, k ≠ l → B (.inr k) * A (.inr l) = 0) →
  ∃ le : E ≤ F, ∀ φ, m (φ.comp (Subfield.inclusion le)) = d' * r φ

end AbelianMotives.ClassicalResults₂.HalfTwist₂
