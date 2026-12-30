import Gln.Motives.AbelianVarieties.ClassicalResults.Families.Properties.Defs
import Gln.Motives.AbelianVarieties.ClassicalResults.AbelianVarieties.AppellHumbert.AnalyticStatements

noncomputable section
namespace AbelianMotives.ClassicalResults₂.SiegelFamily
open ShtukaTheory.Abelian Matrix Complex Filter Topology MvPolynomial
open AppellHumbert₂ (E Period lat Theta Principal)
open scoped Real

def sym (g : ℕ) : Submodule ℂ (Fin g → Fin g → ℂ) where
  carrier := {τ | ∀ i j, τ i j = τ j i}
  add_mem' ha hb i j := by simp [ha i j, hb i j]
  zero_mem' _ _ := rfl
  smul_mem' c _ h i j := by simp [h i j]

def siegel (g : ℕ) : Set (sym g) := {τ | ∀ a : Fin g → ℝ, a ≠ 0 → 0 < ∑ i, ∑ j, a i * (τ.1 i j).im * a j}

abbrev Par (g n d : ℕ) := sym g × (Fin g → ℂ) × (Fin (n + 1) → (Fin g → Fin d) → ℂ)

variable {g n d : ℕ}

def classicalThetaSeries (d : ℕ) (c : Fin g → Fin d) (τ : sym g) (z : Fin g → ℂ) : ℂ := ∑' ν : Fin g → ℤ,
  exp (π * I * d * ∑ i, ∑ j, (ν i + ((c i : ℕ) : ℂ) / d) * τ.1 i j * (ν j + ((c j : ℕ) : ℂ) / d) +
    2 * π * I * d * ∑ i, (ν i + ((c i : ℕ) : ℂ) / d) * z i)

structure IsClassicalThetaFunction (d : ℕ) (τ : sym g) (u : Fin g → ℂ) (f : (Fin g → ℂ) → ℂ) : Prop where
  diff : Differentiable ℂ f
  one (j z) : f (z + Pi.single j 1) = f z
  tau (j z) : f (z + τ.1 j) = exp (-(π * I * d * τ.1 j j) - 2 * π * I * d * (z j + u j)) * f z

def pos (τ : sym g) (a : HomologyBasisIndex g → ℝ) : Fin g → ℂ := fun i => ∑ j, τ.1 i j * a (.inl j) + a (.inr i)

def ProjectiveMapComplex (m : Par g n d) (z : Fin g → ℂ) : Fin (n + 1) → ℂ := fun i => ∑ c, m.2.2 i c * classicalThetaSeries d c m.1 (z + m.2.1)

def Pt (m : Par g n d) (a : HomologyBasisIndex g → ℝ) : Fin (n + 1) → ℂ := ProjectiveMapComplex m (pos m.1 a)

def dom (g n d : ℕ) : Set (Par g n d) := {m | m.1 ∈ siegel g}

def Good (m : Par g n d) : Prop := m.1 ∈ siegel g ∧ LinearIndependent ℂ m.2.2

def Std (A : (HomologyBasisIndex g → ℝ) → E g) : Prop := ∀ a b, (inner ℂ (A a) (A b)).im = a ⬝ᵥ J (Fin g) ℝ *ᵥ b

def HasPeriod (A : (HomologyBasisIndex g → ℝ) → E g) (τ : sym g) : Prop := Std A ∧ ∃ L : (Fin g → ℂ) ≃L[ℂ] E g, ∀ a, A a = L (pos τ a)

def chg (Ω : Period g) (T : Matrix (HomologyBasisIndex g) (HomologyBasisIndex g) ℤ) (a : HomologyBasisIndex g → ℝ) : E g := Ω (intMat ℝ T *ᵥ a)

structure Frame (g n d : ℕ) where
  Ω : Period g
  χ : (HomologyBasisIndex g → ℤ) → ℂ
  θ : E g → Fin (n + 1) → ℂ
  principal : Principal Ω
  norm (a) : ‖χ a‖ = 1
  theta (i) : Theta Ω ((d : ℂ) • 1) χ fun z => θ z i
  ne (z) : θ z ≠ 0
  indep : LinearIndependent ℂ fun i z => θ z i
  inj (a b) : Same (θ (Ω a)) (θ (Ω b)) → ∀ i, ∃ k : ℤ, a i - b i = k
  projectiveImmersion₂ (z v) (c : ℂ) : fderiv ℂ θ z v = c • θ z → v = 0

namespace Frame
variable (F : Frame g n d)

def Realises (m : Par g n d) (T : Matrix (HomologyBasisIndex g) (HomologyBasisIndex g) ℤ) : Prop :=
  Good m ∧ IsUnit T ∧ HasPeriod (chg F.Ω T) m.1 ∧ ∀ a, Same (Pt m a) (F.θ (chg F.Ω T a))

def van (e : ℕ) : Submodule ℂ (MvPolynomial (Fin (n + 1)) ℂ) :=
  homogeneousSubmodule _ ℂ e ⊓ (vanishingIdeal ℂ (Set.range F.θ)).restrictScalars ℂ

def Hilb (e : ℕ) : Prop :=
  Module.finrank ℂ (homogeneousSubmodule (Fin (n + 1)) ℂ e) = Module.finrank ℂ (F.van e) + (e * d) ^ g

def nrm (z : E g) : ℝ := ‖F.θ z‖ * Real.exp (-(π * d * ‖z‖ ^ 2 / 2))

def tors (N : ℕ) (a : HomologyBasisIndex g → ℤ) : Fin (n + 1) → ℂ := F.θ (F.Ω fun i => a i / N)

def Equal (F' : Frame g n d) : Prop :=
  (∀ w, ∃ w', Same (F.θ w) (F'.θ w')) ∧ (∀ w', ∃ w, Same (F'.θ w') (F.θ w)) ∧ Same (F.θ 0) (F'.θ 0)
end Frame

def ProjectiveTendsto {ι : Type} (P : ℕ → ι → ℂ) (Q : ι → ℂ) : Prop := Q ≠ 0 ∧ ∃ c : ℕ → ℂ, Tendsto (fun k => c k • P k) atTop (𝓝 Q)

abbrev spec {m : ℕ} {O : Type} [CommRing O] [Algebra ℚ O] (x : Fin m → O)
    (G : MvPolynomial (Fin (n + 1)) (MvPolynomial (Fin m) ℚ)) : MvPolynomial (Fin (n + 1)) O := MvPolynomial.map (aeval x).toRingHom G

def FreePiece {O : Type} [CommRing O] (I : Ideal (MvPolynomial (Fin (n + 1)) O)) (e r : ℕ) : Prop :=
  ∃ ev : homogeneousSubmodule (Fin (n + 1)) O e →ₗ[O] Fin r → O, Function.Surjective ev ∧ ∀ p, ev p = 0 ↔ p.1 ∈ I

section
variable {ℓ : ℕ} [Fact ℓ.Prime] (X : Family ℓ g)

abbrev Pts := {z : Fin X.m → ℂ // X.IsPointOfBase z}

structure Frames (d : ℕ) where
  card : X.n + 1 = d ^ g
  two : 2 ≤ d
  fr : Pts X → Frame g X.n d
  period (z) : (fr z).Ω = X.period z
  theta (z : Pts X) (w) : Same (X.theta z w) ((fr z).θ w)

variable {X} (Φ : Frames X d)

structure Equations where
  D : ℕ
  two : 2 ≤ D
  s : ℕ
  eqs : Fin s → MvPolynomial (Fin (X.n + 1)) (MvPolynomial (Fin X.m) ℚ)
  homog (j) : (eqs j).IsHomogeneous D
  span (z : Pts X) : (Φ.fr z).van D = .span ℂ (Set.range fun j => spec z.1 (eqs j))
  points (z : Pts X) (P) : P ≠ 0 → (∀ j, eval P (spec z.1 (eqs j)) = 0) → ∃ w, Same P ((Φ.fr z).θ w)
  hilb (z e) : D ≤ e → (Φ.fr z).Hilb e
  gen (z) : (Φ.fr z).van (D + 1) ≤ homogeneousSubmodule _ ℂ 1 * (Φ.fr z).van D
  t : ℕ
  org : Fin t → MvPolynomial (Fin (X.n + 1)) (MvPolynomial (Fin X.m) ℚ)
  origin (z : Pts X) (P) : P ≠ 0 → ((∀ j, eval P (spec z.1 (org j)) = 0) ↔ Same P ((Φ.fr z).θ 0))
  deform (O : Type) [CommRing O] [IsDomain O] [IsLocalRing O] [Algebra ℚ O] (ρ : O →+* ℂ) [IsLocalHom ρ]
    (S : Set (MvPolynomial (Fin (X.n + 1)) O)) (ε : Fin (X.n + 1) → O) (z : Pts X) : Function.Surjective ρ →
    (∀ p ∈ S, p.IsHomogeneous D ∧ eval ε p = 0) → FreePiece (.span S) D ((D * d) ^ g) →
    FreePiece (.span S) (D + 1) (((D + 1) * d) ^ g) → (Φ.fr z).van D = .span ℂ (MvPolynomial.map ρ '' S) →
    Same (ρ ∘ ε) ((Φ.fr z).θ 0) → ∃ x : Fin X.m → O, (∀ f ∈ X.base, aeval x f = 0) ∧ ρ ∘ x = z.1 ∧
      (∀ j, spec x (eqs j) ∈ Ideal.span S) ∧ ∀ j, eval ε (spec x (org j)) = 0

structure Fibres where
  k : ℕ
  r : ℕ
  f : Fin r → MvPolynomial (Fin (k + 1)) ℤ
  e : Fin (k + 1) ⊕ Fin r ≃ Fin X.m
  rel (z : Pts X) : ∑ i, z.1 (e (.inr i)) * aeval (z.1 ∘ e ∘ .inl) (f i) = 1
  move (z : Pts X) (c : ℂ) (y : Fin r → ℂ) : c ≠ 0 → ∑ i, y i * aeval (c • z.1 ∘ e ∘ .inl) (f i) = 1 →
    ∃ z' : Pts X, z'.1 ∘ e = Sum.elim (c • z.1 ∘ e ∘ .inl) y ∧ (Φ.fr z).Equal (Φ.fr z')
  unique (z z' : Pts X) : (Φ.fr z).Equal (Φ.fr z') → Same (z.1 ∘ e ∘ .inl) (z'.1 ∘ e ∘ .inl)

def graph : Set ((Fin X.m → ℂ) × (Fin 3 → Fin (X.n + 1) → ℂ)) := {p | ∃ (z : Pts X) (a b : E g), p.1 = z ∧
  Same (p.2 0) ((Φ.fr z).θ a) ∧ Same (p.2 1) ((Φ.fr z).θ b) ∧ Same (p.2 2) ((Φ.fr z).θ (a + b))}

def AddClosed : Prop := ∀ p ∈ closure (graph Φ), (∀ i, p.2 i ≠ 0) → p ∈ graph Φ

structure Torsion (N : ℕ) where
  κ : ℕ
  J : Ideal (MvPolynomial (Fin X.m ⊕ Fin κ) ℚ)
  w : Pts X → (HomologyBasisIndex g → ℤ) → Fin κ → ℂ
  mem (z : Pts X) (a) : ∀ G ∈ J, aeval (Sum.elim z.1 (w z a)) G = 0
  integral (k) : ∃ Q : Polynomial (MvPolynomial (Fin X.m) ℚ), Q.Monic ∧
    ∀ (z : Pts X) a, Q.eval₂ (aeval z.1).toRingHom (w z a k) = 0
  unram (z : Pts X) (a) (v : Fin κ → ℂ) :
    (∀ G ∈ J, ∑ k, aeval (Sum.elim z.1 (w z a)) (pderiv (.inr k) G) * v k = 0) → v = 0
  ofPoint (k i) : ∃ (e : ℕ) (G : MvPolynomial (Fin (X.n + 1)) (MvPolynomial (Fin X.m) ℚ)), G.IsHomogeneous e ∧
    ∀ (z : Pts X) a, w z a k * (Φ.fr z).tors N a i ^ e = eval ((Φ.fr z).tors N a) (spec z.1 G)
  toPoint : ∃ (r : ℕ) (p : Fin r → Fin (X.n + 1) → MvPolynomial (Fin X.m ⊕ Fin κ) ℚ), ∀ (z : Pts X) a,
    (∀ j, ∃ c : ℂ, (fun i => aeval (Sum.elim z.1 (w z a)) (p j i)) = c • (Φ.fr z).tors N a) ∧
    ∃ j i, aeval (Sum.elim z.1 (w z a)) (p j i) ≠ 0

variable (X) in
structure Model (d : ℕ) extends Frames X d where
  radical : X.base.IsRadical
  eqns : Equations toFrames
  fib : Fibres toFrames
  add : AddClosed toFrames
  tor (j : ℕ) : Torsion toFrames (ℓ ^ j)

def Model.level (M : Model X d) (j : ℕ) {ι : Type} (v : ι → HomologyBasisIndex g → ℤ) : Set (Fin X.m ⊕ ι × Fin (M.tor j).κ → ℂ) :=
  {p | ∃ (z : Pts X) (m : Par g X.n d) (T : Matrix (HomologyBasisIndex g) (HomologyBasisIndex g) ℤ), (M.fr z).Realises m T ∧
    p = Sum.elim z.1 fun q => (M.tor j).w z (T *ᵥ v q.1) q.2}
end

def Chart {m : ℕ} (I : Ideal (MvPolynomial (Fin m) ℚ)) (z : Fin m → ℂ) : Prop :=
  ∃ (V : Type) (_ : NormedAddCommGroup V) (_ : NormedSpace ℂ V) (_ : FiniteDimensional ℂ V) (Ψ : V → Fin m → ℂ) (v : V),
    AnalyticAt ℂ Ψ v ∧ Ψ v = z ∧ Function.Injective (fderiv ℂ Ψ v) ∧ (∀ᶠ u in 𝓝 v, Ψ u ∈ zeroLocus ℂ I) ∧
    𝓝[zeroLocus ℂ I] z ≤ Filter.map Ψ (𝓝 v)

def Proj {m : ℕ} (I : Ideal (MvPolynomial (Fin m) ℚ)) (z : Fin m → ℂ) : Prop :=
  ∃ (e : ℕ) (t : Fin e → MvPolynomial (Fin m) ℚ), Function.Injective ((Ideal.Quotient.mkₐ ℚ I).comp (aeval t)) ∧
    ((Ideal.Quotient.mkₐ ℚ I).comp (aeval t)).toRingHom.IsIntegral ∧
    ∃ U ∈ 𝓝[zeroLocus ℂ I] z, Set.InjOn (fun x : Fin m → ℂ => fun i => aeval x (t i)) U

def AppellHumbertInputs : Prop := AppellHumbert₂.StOsgood ∧ AppellHumbert₂.StLog ∧ AppellHumbert₂.StLiouville ∧ AppellHumbert₂.StSemi ∧ AppellHumbert₂.StSymplectic ∧ AppellHumbert₂.StFourier ∧ AppellHumbert₂.StCount

def StSeries : Prop := ∀ g : ℕ, IsOpen (siegel g) ∧ Convex ℝ (siegel g) ∧ ∀ (d : ℕ) (c : Fin g → Fin d), 0 < d →
  AnalyticOnNhd ℂ (fun p : sym g × (Fin g → ℂ) => classicalThetaSeries d c p.1 p.2) {p | p.1 ∈ siegel g} ∧
  ∀ τ ∈ siegel g, Function.Bijective (pos τ) ∧ ∀ u, IsClassicalThetaFunction d τ u fun z => classicalThetaSeries d c τ (z + u)

def StBasis : Prop := ∀ (g d : ℕ) (τ : sym g) (u : Fin g → ℂ), 0 < d → τ ∈ siegel g →
  (LinearIndependent ℂ fun (c : Fin g → Fin d) z => classicalThetaSeries d c τ (z + u)) ∧
  ∀ f, IsClassicalThetaFunction d τ u f → ∃ k : (Fin g → Fin d) → ℂ, ∀ z, f z = ∑ c, k c * classicalThetaSeries d c τ (z + u)

def StNoBase : Prop := ∀ (g n d : ℕ) (m : Par g n d), 2 ≤ d → n + 1 = d ^ g → Good m → ∀ z, ProjectiveMapComplex m z ≠ 0

def StPeriod : Prop := ∀ g : ℕ, (∃ per : ((HomologyBasisIndex g → ℝ) →L[ℝ] E g) → sym g, ∀ A : (HomologyBasisIndex g → ℝ) →L[ℝ] E g, Std A →
    per A ∈ siegel g ∧ HasPeriod A (per A) ∧ ContinuousWithinAt per {B | Std B} A ∧ ∀ τ, HasPeriod A τ → τ = per A) ∧
  ∀ (τ : sym g) (L : (Fin g → ℂ) →L[ℂ] E g), τ ∈ siegel g → (Std (fun a => L (pos τ a)) ↔
    ∀ (z : Fin g → ℂ) (j), inner ℂ (L fun i => (τ.1 i j).im) (L z) = z j)

def StRealise : Prop := ∀ (g n d : ℕ) (F : Frame g n d) (T : Matrix (HomologyBasisIndex g) (HomologyBasisIndex g) ℤ), 0 < d → IsUnit T → Std (chg F.Ω T) →
  ∃ (m : Par g n d) (b : HomologyBasisIndex g → ℝ), F.Realises m T ∧ ‖b‖ ≤ 1 ∧ m.2.1 = pos m.1 b ∧ ∀ a, F.nrm (chg F.Ω T a) =
    ‖Pt m a‖ * Real.exp (-(π * d * ∑ i, ∑ j, (a + b) (.inl i) * (m.1.1 i j).im * (a + b) (.inl j)))

def StLift : Prop := ∀ (g n d : ℕ) (F : Frame g n d) (τ : sym g) (P : (Fin g → ℂ) → Fin (n + 1) → ℂ),
  Function.Bijective (pos τ) → Differentiable ℂ P → (∀ (a : HomologyBasisIndex g → ℤ) z, Same (P (z + pos τ fun i => a i)) (P z)) →
  (∀ z, ∃ w, Same (P z) (F.θ w)) → Same (P 0) (F.θ 0) → ∃ L : (Fin g → ℂ) →L[ℂ] E g, ∀ z, Same (P z) (F.θ (L z))

def StHom : Prop := ∀ (g n d : ℕ) (F : Frame g n d) (m : Par g n d), 0 < d → Good m → (∀ a, ∃ w, Same (Pt m a) (F.θ w)) →
  Same (Pt m 0) (F.θ 0) → ∃ T, F.Realises m T

def StTransport : Prop := ∀ (g n d : ℕ) (F : Frame g n d) (m m' : Par g n d) (T T'), 2 ≤ d → n + 1 = d ^ g → F.Realises m T →
  F.Realises m' T' → ∃ (Ψ : Par g n d → Par g n d) (s : Matrix (HomologyBasisIndex g) (HomologyBasisIndex g) ℤ), ContinuousAt Ψ m' ∧ Ψ m' = m ∧
    ∀ᶠ μ in 𝓝 m', Good (Ψ μ) ∧ ∀ a, Same (Pt (Ψ μ) a) (Pt μ (intMat ℝ s *ᵥ a))

def StRigid : Prop := ∀ (g n d q : ℕ) (m v : Par g n d), 2 ≤ d → 2 ≤ q → n + 1 = d ^ g → Good m →
  (∀ (j : ℕ) (a : HomologyBasisIndex g → ℤ), ∃ c : ℂ, fderiv ℂ (fun μ => Pt μ fun i => a i / q ^ j) m v = c • Pt m fun i => a i / q ^ j) →
  ∃ c : ℂ, v = (0, 0, c • m.2.2)

def StConn : Prop := ∀ (V : Type) [NormedAddCommGroup V] [NormedSpace ℂ V] (U : Set V) (h : V → ℂ), IsOpen U →
  IsPreconnected U → AnalyticOnNhd ℂ h U → IsPreconnected (U ∩ {v | h v ≠ 0})

def StOnto : Prop := ∀ (g n d e : ℕ) (F : Frame g n d) (f : E g → ℂ), 0 < d → 0 < e → F.Hilb e →
  Theta F.Ω (((e * d : ℕ) : ℂ) • 1) (F.χ ^ e) f → ∃ Q : MvPolynomial (Fin (n + 1)) ℂ, Q.IsHomogeneous e ∧ ∀ z, f z = eval (F.θ z) Q

def StShort : Prop := ∀ (g n d : ℕ) (C : ℝ), 0 < d → ∃ ε : ℝ, 0 < ε ∧ ∀ F : Frame g n d, (∀ z w, F.nrm z ≤ C * F.nrm w) →
  ∀ a ≠ 0, ε ≤ ‖lat F.Ω a‖

def StMahler : Prop := ∀ (g : ℕ) (Ω : ℕ → Period g) (ε : ℝ), 0 < ε → (∀ k, Principal (Ω k)) → (∀ k, ∀ a ≠ 0, ε ≤ ‖lat (Ω k) a‖) →
  ∃ (φ : ℕ → ℕ) (T : ℕ → Matrix (HomologyBasisIndex g) (HomologyBasisIndex g) ℤ) (A : ℕ → (HomologyBasisIndex g → ℝ) →L[ℝ] E g) (B : (HomologyBasisIndex g → ℝ) →L[ℝ] E g), StrictMono φ ∧
    (∀ k, IsUnit (T k) ∧ Std (A k) ∧ ⇑(A k) = chg (Ω (φ k)) (T k)) ∧ Std B ∧ Tendsto A atTop (𝓝 B)

def SymplecticStrongApproximation : Prop := ∀ (ℓ g j : ℕ) [Fact ℓ.Prime], ∀ s ∈ symplecticGroup (Fin g) ℤ_[ℓ],
  ∃ σ ∈ symplecticGroup (Fin g) ℤ, ∃ w, intMat ℤ_[ℓ] σ = s + ℓ ^ j • w

def StProj : Prop := ∀ (m : ℕ) (I : Ideal (MvPolynomial (Fin m) ℚ)) (z : Fin m → ℂ), I.IsPrime → Chart I z → Proj I z

def StEtale : Prop := ∀ (m : ℕ) (I : Ideal (MvPolynomial (Fin m) ℚ)), I.IsPrime → (∀ z ∈ zeroLocus ℂ I, Proj I z) →
  Algebra.Smooth ℚ (MvPolynomial (Fin m) ℚ ⧸ I)

def StRadical : Prop := ∀ (m : ℕ) (I : Ideal (MvPolynomial (Fin m) ℚ)) (e : Qbar →+* ℂ) (G : MvPolynomial (Fin m) Qbar),
  I.IsRadical → (G ∈ I.map (MvPolynomial.map (algebraMap ℚ Qbar)) ↔ ∀ z ∈ zeroLocus ℂ I, eval₂ e z G = 0)

def All (p : ∀ {ℓ : ℕ} [Fact ℓ.Prime] {g d : ℕ} {X : Family ℓ g}, Model X d → Prop) : Prop :=
  ∀ (ℓ : ℕ) [Fact ℓ.Prime] (g d : ℕ) (X : Family ℓ g) (M : Model X d), p M

def StTorsion : Prop := All fun {ℓ _ g _ X} M => ∀ (z : ℕ → Pts X) (y : Pts X) (j : ℕ) (a : HomologyBasisIndex g → ℤ), Tendsto z atTop (𝓝 y) →
  ∃ b : ℕ → HomologyBasisIndex g → ℤ, ProjectiveTendsto (fun k => (M.fr (z k)).tors (ℓ ^ j) (b k)) ((M.fr y).tors (ℓ ^ j) a)

def LocallyUniformMetricComparison : Prop := All fun {_ _ _ _ X} M => ∀ (z : ℕ → Pts X) (y : Pts X), Tendsto z atTop (𝓝 y) →
  ∃ C : ℝ, ∀ᶠ k in atTop, ∀ v w, (M.fr (z k)).nrm v ≤ C * (M.fr (z k)).nrm w

def StLimit : Prop := All fun {_ _ g d X} M => ∀ (z : ℕ → Pts X) (y : Pts X) (m : Par g X.n d) (T), Tendsto z atTop (𝓝 y) →
  (M.fr y).Realises m T → ∃ (φ : ℕ → ℕ) (μ : ℕ → Par g X.n d), StrictMono φ ∧ Tendsto μ atTop (𝓝 m) ∧
    ∀ k, ∃ T', (M.fr (z (φ k))).Realises (μ k) T'

def StDeform : Prop := All fun {_ _ g d X} M => ∀ (z : Pts X) (m : Par g X.n d) (T), (M.fr z).Realises m T →
  ∃ (h : Par g X.n d → ℂ) (x : Par g X.n d → Fin X.m → ℂ), AnalyticOnNhd ℂ h (dom g X.n d) ∧ h m ≠ 0 ∧ x m = z ∧
    AnalyticOnNhd ℂ x (dom g X.n d ∩ {μ | h μ ≠ 0}) ∧
    ∀ μ ∈ dom g X.n d, h μ ≠ 0 → ∃ (z' : Pts X) (T' : _), x μ = z' ∧ (M.fr z').Realises μ T'

def StStill : Prop := All fun {ℓ _ g d X} M => ∀ (μ : ℂ → Par g X.n d) (x : ℂ → Fin X.m → ℂ), AnalyticAt ℂ μ 0 → AnalyticAt ℂ x 0 →
  (∀ᶠ t in 𝓝 0, ∃ (z : Pts X) (T : _), x t = z ∧ (M.fr z).Realises (μ t) T) → deriv x 0 = 0 → ∀ (j : ℕ) (a : HomologyBasisIndex g → ℤ),
    ∃ c : ℂ, fderiv ℂ (fun ν => Pt ν fun i => a i / ℓ ^ j) (μ 0) (deriv μ 0) = c • Pt (μ 0) fun i => a i / ℓ ^ j

def StChart : Prop := All fun {_ _ _ _ X} _ => ∀ z : Pts X, Chart X.base z

def StPrime : Prop := All fun {_ _ g _ X} M => Nonempty (Pts X) → ∀ (j : ℕ) (ι : Type) [Finite ι] (v : ι → HomologyBasisIndex g → ℤ),
  (vanishingIdeal ℂ (M.level j v)).IsPrime

def StSmooth : Prop := All fun {_ _ _ _ X} _ => Algebra.Smooth ℚ (MvPolynomial (Fin X.m) ℚ ⧸ X.base)

def StLevel : Prop := ∀ (ℓ : ℕ) [Fact ℓ.Prime] (X : ∀ g, Family ℓ g) (g d : ℕ), 0 < g → Model (X g) d →
  Nonempty (Pts (X g)) → Basic' (X g) → Pairing' X → Family.Level (X g)

def StNonempty : Prop := ∀ (ℓ : ℕ) [Fact ℓ.Prime] (X : ∀ g, Family ℓ g),
  (∀ {p v P} (e : Qbar →+* ℂ), IsPrimeOver p v → Ordinary p P → ∃ j : Polynomial ℝ, P.map (Int.castRingHom ℝ) ∣ j ^ 2 + 1 ∧
    ∀ g, 0 < g → (X g).p₀ ≤ p → ∀ D : DeligneModule g p P j, ∃ x f, (X g).IsLift D v e x f) → ∀ g, 0 < g → Nonempty (Pts (X g))

end AbelianMotives.ClassicalResults₂.SiegelFamily
