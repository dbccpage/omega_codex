import Gln.Motives.AbelianVarieties.ClassicalResults.Heights.CanonicalThetaHeight.Defs
import Gln.Motives.AbelianVarieties.ClassicalResults.AbelianVarieties.Algebraisation.Defs
import Gln.Motives.AbelianVarieties.ClassicalResults.Assembly.MainTheorems.SecondHypotheses

set_option autoImplicit false

noncomputable section
namespace AbelianMotives.ClassicalResults₂.PeriodTheorem
open ShtukaTheory.Abelian Matrix
open AppellHumbert₂ (E Period lat Theta Principal)
open SiegelFamily (Frame Frames Pts chg)
open CanonicalThetaHeight (CanonicalThetaHeightLE shift val)
open VersalFamily (sp AV Fibre Unif)
open MainClauses.AbelianCuspForms (IsBaseChange AbelianScheme GaloisGroup)
open scoped Real

abbrev Fld := IntermediateField ℚ ℂ
abbrev Aut := ℂ ≃+* ℂ
abbrev Mx (g : ℕ) (R : Type) := Matrix (HomologyBasisIndex g) (HomologyBasisIndex g) R

variable {g n d : ℕ}

def Fix (k : Fld) (σ : Aut) : Prop := ∀ a ∈ k, σ a = a

def fr (Ω : Period g) (N : ℕ) (a : HomologyBasisIndex g → ℤ) : E g := Ω fun i => (a i : ℝ) / N

def IsHom (Ω Ω' : Period g) (f : Mx g ℤ) (L : E g →L[ℂ] E g) : Prop := ∀ a, L (Ω a) = Ω' (intMat ℝ f *ᵥ a)

def ends (Ω : Period g) : Set (Mx g ℤ) := {f | ∃ L, IsHom Ω Ω f L}

def Long (Ω : Period g) (X : ℝ) : Prop := 0 ≤ X ∧ ∀ a ≠ 0, (‖lat Ω a‖ ^ 2)⁻¹ ≤ X

def IsGaloisConjugatePoint (F : Frame g n d) (σ : Aut) (w w' : E g) : Prop := Same (σ ∘ F.θ w) (F.θ w')

def Acts (F : Frame g n d) (σ : Aut) (N : ℕ) (u : Mx g ℤ) : Prop := ∀ a, IsGaloisConjugatePoint F σ (fr F.Ω N a) (fr F.Ω N (u *ᵥ a))

def IsLim (F : Frame g n d) (σ : Aut) {ℓ : ℕ} [Fact ℓ.Prime] (ρ : Mx g ℤ_[ℓ]) : Prop :=
  ∀ (m : ℕ) (u : Mx g ℤ), Acts F σ (ℓ ^ m) u → ∃ w, ρ = intMat ℤ_[ℓ] u + ℓ ^ m • w

structure Over (k : Fld) (F : Frame g n d) : Prop where
  two : 2 ≤ d
  card : n + 1 = d ^ g
  hilb : ∃ D, ∀ e, D ≤ e → F.Hilb e
  ex {σ} : Fix k σ → ∀ w, ∃ w', IsGaloisConjugatePoint F σ w w'
  add {σ v v' w w'} : Fix k σ → IsGaloisConjugatePoint F σ v v' → IsGaloisConjugatePoint F σ w w' → IsGaloisConjugatePoint F σ (v + w) (v' + w')
  nor {σ f L} : Fix k σ → IsHom F.Ω F.Ω f L → ∃ f' L', IsHom F.Ω F.Ω f' L' ∧ ∀ w w', IsGaloisConjugatePoint F σ w w' → IsGaloisConjugatePoint F σ (L w) (L' w')

def All (p : ∀ {g n d : ℕ}, Fld → Frame g n d → Prop) : Prop :=
  ∀ (g n d : ℕ) (k : Fld) (F : Frame g n d), Over k F → p k F

section
variable {ι : Type} [Fintype ι] [DecidableEq ι] {ℓ : ℕ} [Fact ℓ.Prime]

abbrev toQ (ρ : Matrix ι ι ℤ_[ℓ]) : Matrix ι ι ℚ_[ℓ] := ρ.map (↑)

def Near (T : Set (Matrix ι ι ℤ_[ℓ])) (b : ℕ) : Prop := ∀ (j : ℕ) (u : Matrix ι ι ℤ_[ℓ]),
  (∀ ρ ∈ T, ∃ w, ρ * u - u * ρ = ℓ ^ j • w) → ∃ w, ∀ ρ ∈ T, Commute ρ (b • u + ℓ ^ j • w)

structure Three (T : Set (Matrix ι ι ℤ_[ℓ])) (D : Set (Matrix ι ι ℤ)) (b : ℕ) : Prop where
  near : Near T b
  tate (v : Matrix ι ι ℚ_[ℓ]) : (∀ ρ ∈ T, Commute (toQ ρ) v) → v ∈ Submodule.span ℚ_[ℓ] (intMat ℚ_[ℓ] '' D)
  nondeg : ∀ x ∈ Submodule.span ℚ_[ℓ] (toQ '' T), (∀ y ∈ Submodule.span ℚ_[ℓ] (toQ '' T), (x * y).trace = 0) → x = 0

structure Core (U : ℕ → Set (Matrix ι ι ℤ)) (c : ι × ι → Matrix ι ι ℤ) : Prop where
  mem (N) (i) : 0 < N → c i ∈ AddSubgroup.closure (U N)
  nondeg : ∀ x ∈ Submodule.span ℚ (Set.range fun i => intMat ℚ (c i)),
    (∀ y ∈ Submodule.span ℚ (Set.range fun i => intMat ℚ (c i)), (x * y).trace = 0) → x = 0
  cong : ∃ e, 0 < e ∧ ∀ N, 0 < N → ∀ u ∈ U (e * N), ∃ m : Matrix ι ι ℤ,
    intMat ℚ (u + N • m) ∈ Submodule.span ℚ (Set.range fun i => intMat ℚ (c i))
end

def LInverse : Prop := ∀ (α β : Type) [Fintype α] [Fintype β], ∃ c : ℕ, ∀ (A : Matrix α β ℤ) (Y : ℝ), 0 ≤ Y → (∀ i j, (|A i j| : ℝ) ≤ Y) →
  ∃ (b : ℕ) (B : Matrix β α ℤ), 0 < b ∧ (b : ℝ) ≤ (Y + 2) ^ c ∧ A * B * A = b • A

def AdicTheoremsOfGaloisSpan : Prop := ∀ (ι : Type) [Fintype ι] [DecidableEq ι], ∃ κ : ℕ, ∀ (Γ : Type) (R : Γ → ℕ → Matrix ι ι ℤ → Prop)
  (c : ι × ι → Matrix ι ι ℤ) (Y : ℝ), 0 ≤ Y → (∀ p i j, (|c p i j| : ℝ) ≤ Y) → Core (fun N => {u | ∃ σ, R σ N u}) c →
  (∀ σ N, 0 < N → ∃ u, R σ N u) → (∀ σ N N' u, 0 < N' → N ∣ N' → R σ N' u → R σ N u) →
  ∃ b : ℕ, 0 < b ∧ (b : ℝ) ≤ (Y + 2) ^ κ ∧ ∀ (ℓ : ℕ) [Fact ℓ.Prime] (r : Γ → Matrix ι ι ℤ_[ℓ]),
    (∀ σ m u, R σ (ℓ ^ m) u → ∃ w, r σ = intMat ℤ_[ℓ] u + ℓ ^ m • w) → Three (Set.range r) {f | ∀ p, Commute (c p) f} b

def SemisimpleOfTraceFormNondegenerate : Prop := ∀ (k G V : Type) [Field k] [CharZero k] [Group G] [AddCommGroup V] [Module k V] [FiniteDimensional k V]
  (ρ : Representation k G V) (H : Subgroup G), H.FiniteIndex → (∀ x ∈ Submodule.span k (ρ '' H),
    (∀ y ∈ Submodule.span k (ρ '' H), LinearMap.trace k V (x * y) = 0) → x = 0) → ρ.IsSemisimpleRepresentation

def NumberFieldFixingAutomorphisms : Prop := ∀ (K L : Type) [Field K] [NumberField K] [Field L] [Algebra K L] [IsAlgClosure K L] (κ : L →+* ℂ),
  (∀ s : L ≃+* L, ∃ σ : Aut, ∀ a, σ (κ a) = κ (s a)) ∧
  (∃ k : Fld, FiniteDimensional ℚ k ∧ Module.finrank ℚ k = Module.finrank ℚ K ∧ ∀ z, z ∈ k ↔ ∃ a : K, z = κ (algebraMap K L a)) ∧
  ∀ k : Fld, FiniteDimensional ℚ k → (∀ a : K, κ (algebraMap K L a) ∈ k) →
    (∀ σ, Fix k σ → ∃ s : Gal(L/K), ∀ a, σ (κ a) = κ (s a)) ∧ ∃ H : Subgroup Gal(L/K),
      H.index * Module.finrank ℚ K = Module.finrank ℚ k ∧ ∀ s, s ∈ H ↔ ∃ σ, Fix k σ ∧ ∀ a, σ (κ a) = κ (s a)

def LShort : Prop := ∀ g : ℕ, ∃ c : ℕ, ∀ Ω : Period g, (∃ X, Long Ω X) ∧ ∀ X, Principal Ω → Long Ω X →
  ∃ N : Mx g ℤ, N.det ≠ 0 ∧ ∀ j, ‖lat Ω fun i => N i j‖ ≤ (X + 2) ^ c

def LReduce : Prop := ∀ g : ℕ, ∃ c : ℕ, ∀ (Ω : Period g) (N : Mx g ℤ) (Y : ℝ), Principal Ω → 0 ≤ Y → N.det ≠ 0 →
  (∀ j, ‖lat Ω fun i => N i j‖ ≤ Y) → ∃ T : Mx g ℤ, IsUnit T ∧ SiegelFamily.Std (chg Ω T) ∧ ∀ j, ‖lat Ω fun i => T i j‖ ≤ (Y + 2) ^ c

def LatticeBasisChange : Prop := All fun {g n d} k F => ∀ T T' : Mx g ℤ, T' * T = 1 → ∃ F₁ : Frame g n d, Over k F₁ ∧ (∀ a, F₁.Ω a = chg F.Ω T a) ∧
  (∀ b, CanonicalThetaHeightLE F.Ω b → CanonicalThetaHeightLE F₁.Ω b) ∧ ∀ (ℓ : ℕ) [Fact ℓ.Prime], (∀ σ (ρ : Mx g ℤ_[ℓ]), IsLim F σ ρ → IsLim F₁ σ (intMat _ T' * ρ * intMat _ T)) ∧
    ∀ (Γ : Type) (r : Γ → Mx g ℤ_[ℓ]) b, Three (Set.range fun σ => intMat _ T' * r σ * intMat _ T) (ends F₁.Ω) b → Three (Set.range r) (ends F.Ω) b

def TorsionTateModuleGaloisAction : Prop := All fun {g _ _} k F => (∀ v w, Same (F.θ v) (F.θ w) ↔ ∃ a, v = w + lat F.Ω a) ∧
  (∀ σ N, Fix k σ → 0 < N → ∃ u, Acts F σ N u) ∧ (∀ N, Acts F 1 N 1) ∧
  (∀ σ N u u', 0 < N → Acts F σ N u → (Acts F σ N u' ↔ ∀ i j, (N : ℤ) ∣ (u - u') i j)) ∧
  (∀ σ N N' u, 0 < N' → N ∣ N' → Acts F σ N' u → Acts F σ N u) ∧
  (∀ σ τ N u v, Acts F σ N u → Acts F τ N v → Acts F (σ * τ) N (u * v)) ∧
  (∀ σ, Fix k σ → ∀ f ∈ ends F.Ω, ∃ f' ∈ ends F.Ω, ∀ N u, 0 < N → Acts F σ N u → ∀ i j, (N : ℤ) ∣ (u * f - f' * u) i j) ∧
  ∀ (ℓ : ℕ) [Fact ℓ.Prime] σ, Fix k σ → ∃! ρ : Mx g ℤ_[ℓ], IsLim F σ ρ

def ConjAt (F : Frame g n d) (σ : Aut) (m : ℕ) : Prop := ∃ (t : E g → E g) (c : E g → ℂ), (∀ w, IsGaloisConjugatePoint F σ w (t w) ∧ c w ≠ 0) ∧
  (∀ f, Theta F.Ω ((m : ℂ) • 1) 1 f → ∃ f', Theta F.Ω ((m : ℂ) • 1) 1 f' ∧ ∀ w, σ (f w) = c w * f' (t w)) ∧
  ∀ f', Theta F.Ω ((m : ℂ) • 1) 1 f' → ∃ f, Theta F.Ω ((m : ℂ) • 1) 1 f ∧ ∀ w, σ (f w) = c w * f' (t w)

def LConj : Prop := All fun k F => ∀ σ, Fix k σ → ∃ m₀, 0 < m₀ ∧ ∀ m, 0 < m → m₀ ∣ m → ConjAt F σ m

def LGroup : Prop := All fun {g _ _} k F => ∀ σ, Fix k σ → ∃ m₀, 0 < m₀ ∧ ∀ m, 0 < m → m₀ ∣ m → ∀ u, Acts F σ m u →
  ∀ f, Theta F.Ω ((m : ℂ) • 1) 1 f → f ≠ 0 → ∃ f', Theta F.Ω ((m : ℂ) • 1) 1 f' ∧ f' ≠ 0 ∧
    (∀ (a : HomologyBasisIndex g → ℤ) (ε : ℂ), shift m (fr F.Ω m (2 • a)) f = ε • f → shift m (fr F.Ω m (2 • u *ᵥ a)) f' = σ ε • f') ∧
    (∀ a : HomologyBasisIndex g → ℤ, σ (shift m (fr F.Ω m (2 • a)) f 0) = shift m (fr F.Ω m (2 • u *ᵥ a)) f' 0) ∧
    ∀ a b : HomologyBasisIndex g → ℤ, σ (Complex.exp (4 * π * Complex.I * (inner ℂ (lat F.Ω a) (lat F.Ω b)).im / m)) =
      Complex.exp (4 * π * Complex.I * (inner ℂ (lat F.Ω (u *ᵥ a)) (lat F.Ω (u *ᵥ b))).im / m)

def LValues : Prop := All fun {g _ _} k F => ∀ χ φ σ (N : ℕ), (∀ a, χ a ^ 2 = 1) → φ ≠ 0 → Theta F.Ω 1 χ φ → Fix k σ → 0 < N →
  ∃ u, Acts F σ N u ∧ (∃ (κ : ℂ) (e : HomologyBasisIndex g → ℤ), ∀ a : HomologyBasisIndex g → ℤ, σ (val F.Ω 1 φ fun i => a i / N) =
      κ * val F.Ω 1 (shift 1 (fr F.Ω 2 e) φ) fun i => (u *ᵥ a) i / N) ∧
    ∀ a b : HomologyBasisIndex g → ℤ, σ (Complex.exp (π * Complex.I * (inner ℂ (fr F.Ω N a) (fr F.Ω N b)).im)) =
      Complex.exp (π * Complex.I * (inner ℂ (fr F.Ω N (u *ᵥ a)) (fr F.Ω N (u *ᵥ b))).im)

def HTorus : Prop := ∀ g d : ℕ, ∃ c : ℕ, ∀ (n : ℕ) (k : Fld) (F : Frame g n d) (X : ℝ), FiniteDimensional ℚ k → Over k F → Long F.Ω X →
  ∃ (k' : Fld) (b : ℕ), k ≤ k' ∧ FiniteDimensional ℚ k' ∧ Module.finrank ℚ k' ≤ c * Module.finrank ℚ k ∧ 0 < b ∧
    (∀ h, CanonicalThetaHeightLE F.Ω h → (b : ℝ) ≤ (Module.finrank ℚ k + h + X + 2) ^ c) ∧
    ∀ (ℓ : ℕ) [Fact ℓ.Prime] (r : {σ // Fix k' σ} → Mx g ℤ_[ℓ]), (∀ σ, IsLim F σ.1 (r σ)) → Three (Set.range r) (ends F.Ω) b

open CategoryTheory AlgebraicGeometry MonObj

def MemberDefinedOverCoordinateField : Prop := SiegelFamily.AllL fun {_ _ _ _ X} Φ => ∀ (z : Pts X) (k : Fld), (∀ i, z.1 i ∈ k) → Over k (Φ.fr z)

def HMasser : Prop := ∀ W : VersalFamily.Witness 2 3, (∀ g, 0 < g → Basic' (W.family g) ∧ (W.family g).HasCurves) → MasserWustholz W

def SSpread : Prop := ∀ (k R : Type) [Field k] [IsAlgClosed k] [CommRing R] (κ : k →+* ℂ) (A : AV k) (B : AV ℂ) (pr : B.X.left ⟶ A.X.left)
  (𝒳 : AbelianScheme R) (φ : R →+* ℂ) (s : Finset ℂ) (F : Fibre 𝒳 φ) (Φ : B.X ⟶ F.B.X), IsBaseChange κ A.X B.X pr → IsCommMonObj 𝒳.X →
  (∀ r, φ r ∈ Subring.closure (Set.range κ ∪ s)) → IsMonHom Φ → ∃ h : R →+* k, (∀ r a, φ r = κ a → h r = a) ∧
    ∀ F₀ : Fibre 𝒳 h, ∃ Φ₀ : A.X ⟶ F₀.B.X, IsMonHom Φ₀ ∧ ∀ (P : A.Pt) (P' : B.Pt) (N : ℕ), 0 < N → P ^ N = 1 →
      P'.left ≫ pr = sp κ ≫ P.left → (P ≫ Φ₀ = 1 → P' ≫ Φ = 1) ∧ (φ = κ.comp h → F.pt (P' ≫ Φ) = sp κ ≫ F₀.pt (P ≫ Φ₀))

def SPolar : Prop := ∀ (g : ℕ) (B : AV ℂ), SmoothOfRelativeDimension g B.X.hom →
  ∃ (u : Unif B g) (Ω : Period g) (f : Mx g ℤ) (L : E g →L[ℂ] E g), Principal Ω ∧ f.det ≠ 0 ∧ IsHom u.period Ω f L

def IsogenousToEmbeddedPrincipalTorus : Prop := ∀ (K : Type) [Field K] [NumberField K] (κ : AlgebraicClosure K →+* ℂ) (g : ℕ) (A : AV K) (B : AV ℂ)
  (pr : B.X.left ⟶ A.X.left), IsBaseChange (κ.comp (algebraMap K _)) A.X B.X pr → SmoothOfRelativeDimension g B.X.hom →
  ∃ (u : Unif B g) (n : ℕ) (F : Frame g n 3) (k : Fld) (f : Mx g ℤ) (L : E g →L[ℂ] E g), FiniteDimensional ℚ k ∧
    (∀ a : K, κ (algebraMap K _ a) ∈ k) ∧ Over k F ∧ f.det ≠ 0 ∧ IsHom u.period F.Ω f L ∧ ∀ σ w w', Fix k σ →
      (u.e (.ofAdd w')).left ≫ pr = sp (σ : ℂ →+* ℂ) ≫ (u.e (.ofAdd w)).left ≫ pr → IsGaloisConjugatePoint F σ (L w) (L w')

def Bar : Prop := ∀ (K : Type) [Field K] [NumberField K] (A : AV K) (ℓ : ℕ) [Fact ℓ.Prime] (n : ℕ)
  (ρ : Representation ℚ_[ℓ] (GaloisGroup K) (Fin n → ℚ_[ℓ])) (S : MainClauses.AbelianCuspForms.TateModule A ρ) (A' : AV (AlgebraicClosure K))
  (pr : A'.X.left ⟶ A.X.left), IsBaseChange (algebraMap K _) A.X A'.X pr → ∃ H : Subgroup (GaloisGroup K), H.FiniteIndex ∧
    (∀ x ∈ Submodule.span ℚ_[ℓ] (ρ '' H), (∀ y ∈ Submodule.span ℚ_[ℓ] (ρ '' H), LinearMap.trace ℚ_[ℓ] _ (x * y) = 0) → x = 0) ∧
    ∀ v, (∀ σ ∈ H, Commute (ρ σ) v) → v ∈ Submodule.span ℚ_[ℓ] {f : Module.End ℚ_[ℓ] (Fin n → ℚ_[ℓ]) | ∃ φ : A'.X ⟶ A'.X, IsMonHom φ ∧
      ∀ a (y : A'.Pt), y.left ≫ pr = (S.point a).left → (y ≫ φ).left ≫ pr = (S.point (f a)).left}

def AlgebraicClosureFaltingsOfTori : Prop := HTorus → LShort → TorsionTateModuleGaloisAction → NumberFieldFixingAutomorphisms → IsogenousToEmbeddedPrincipalTorus → SSpread → Bar

def FaltingsTheoremsDescent : Prop := SemisimpleOfTraceFormNondegenerate → Bar → MainClauses.AbelianCuspForms.Faltings

end AbelianMotives.ClassicalResults₂.PeriodTheorem
