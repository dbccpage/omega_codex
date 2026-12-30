import Gln.Motives.Shtukas.AbelianVarieties.Statement.Curves
import Gln.Motives.Shtukas.AbelianVarieties.Statement.WeilPairingRiemannForm

noncomputable section
namespace AbelianMotives.ClassicalResults₂
open ShtukaTheory.Abelian Matrix Polynomial Filter
open scoped BigOperators ComplexConjugate

section
variable {ℓ : ℕ} [Fact ℓ.Prime] {g : ℕ} (X : Family ℓ g)

structure Basic' : Prop where
  smooth : Algebra.Smooth ℚ (MvPolynomial (Fin X.m) ℚ ⧸ X.base)
  gal_torsion {x} (σ : GalQ) (a) : X.IsPointOfBase x →
    Same (σ ∘ X.torsion x a) (X.torsion (σ ∘ x) ((X.gal σ x).map (↑) *ᵥ a))
  red_torsion {p v x y} (a b) : IsPrimeOver p v → X.p₀ ≤ p → X.IsPointOfBase x → X.IsPointOfBase y → Near v x y →
    (HaveSameReduction v (X.torsion x a) (X.torsion y b) ↔ ‖(X.red v x y).map (↑) *ᵥ a - b‖ ≤ 1)
  red_pairing {p v x y} : IsPrimeOver p v → X.p₀ ≤ p → X.IsPointOfBase x → X.IsPointOfBase y → Near v x y →
    X.red v x y ∈ symplecticGroup (Fin g) ℤ_[ℓ]
  principal {z} : X.IsPointOfBase z → ∃ ψ : Matrix (HomologyBasisIndex g) (HomologyBasisIndex g) ℤ, ψ.det = 1 ∧
    ∀ a b, (inner ℂ (X.period z a) (X.period z b)).im = a ⬝ᵥ intMat ℝ ψ *ᵥ b
  theta_same {z} (a b) : X.IsPointOfBase z →
    (Same (X.theta z (X.period z a)) (X.theta z (X.period z b)) ↔ ∀ i, ∃ k : ℤ, a i - b i = k)
  theta_conj {z} : X.IsPointOfBase z → ∃ S : Matrix (HomologyBasisIndex g) (HomologyBasisIndex g) ℤ, ∀ a,
    ‖X.period (conj ∘ z) (intMat ℝ S *ᵥ a)‖ = ‖X.period z a‖ ∧
    Same (conj ∘ X.theta z (X.period z a)) (X.theta (conj ∘ z) (X.period (conj ∘ z) (intMat ℝ S *ᵥ a)))
  betti_torsion {x} (e : Qbar →+* ℂ) (a : HomologyBasisIndex g → ℤ) (j : ℕ) : X.IsPointOfBase x →
    Same (e ∘ X.torsion x ((X.betti x e).map (↑) *ᵥ fun i => a i / ℓ ^ j))
      (X.theta (e ∘ x) (X.period (e ∘ x) fun i => a i / ℓ ^ j))

structure Arithmetic' : Prop where
  weil {p v x f σ} : IsPrimeOver p v → X.p₀ ≤ p → X.IsPointOfBase x → (∀ i, v (x i) ≤ 1) → IsFrob v (p ^ f) σ → σ ∘ x = x →
    Module.End.IsSemisimple (toLin' ((X.gal σ x).map ((↑) : ℤ_[ℓ] → ℚ_[ℓ]))) ∧
    ∃ P : ℤ[X], (X.gal σ x).charpoly = P.map (Int.castRingHom _) ∧ ∀ z : ℂ, aeval z P = 0 → ‖z‖ ^ 2 = p ^ f
  masserWustholz : ∃ C : ℕ, ∀ (K : IntermediateField ℚ Qbar) [FiniteDimensional ℚ K] (x), X.IsPointOfBase x → (∀ i, x i ∈ K) →
    ∃ b : ℕ, 0 < b ∧ b ≤ C * (Module.finrank ℚ K * height x) ^ C ∧ ∀ (j : ℕ) (u : Matrix (HomologyBasisIndex g) (HomologyBasisIndex g) ℤ_[ℓ]),
      (∀ σ ∈ K.fixingSubgroup, ∃ w, X.gal σ x * u - u * X.gal σ x = ℓ ^ j • w) →
      ∃ w, ∀ σ ∈ K.fixingSubgroup, Commute (X.gal σ x) (b • u + ℓ ^ j • w)

def Family.Level : Prop :=
  ∀ j : ℕ, ∃ (k : ℕ) (Y : Ideal (MvPolynomial (Fin X.m ⊕ Fin k) Qbar))
    (pt : (Fin X.m → Qbar) → Matrix (HomologyBasisIndex g) (HomologyBasisIndex g) ℤ_[ℓ] → Fin k → Qbar), Y.IsPrime ∧
    Y.comap (MvPolynomial.rename Sum.inl : MvPolynomial (Fin X.m) Qbar →ₐ[Qbar] _).toRingHom =
      X.base.map (MvPolynomial.map (algebraMap ℚ Qbar)) ∧
    ((Ideal.Quotient.mk Y).comp
      (MvPolynomial.rename Sum.inl : MvPolynomial (Fin X.m) Qbar →ₐ[Qbar] _).toRingHom).IsIntegral ∧
    ∀ x : Fin X.m → Qbar, X.IsPointOfBase x → ∀ s ∈ symplecticGroup (Fin g) ℤ_[ℓ],
      (∀ F ∈ Y, MvPolynomial.aeval (Sum.elim x (pt x s)) F = 0) ∧
      ∀ τ : GalQ, τ ∘ x = x → τ ∘ pt x 1 = pt x s → ∃ w, X.gal τ x = s + ℓ ^ j • w

def Family.Irreducible : Prop := (X.base.map (MvPolynomial.map (algebraMap ℚ Qbar))).IsPrime

def Family.GalPairing : Prop := ∀ {x : Fin X.m → Qbar} (σ : GalQ), X.IsPointOfBase x →
  (X.gal σ x)ᵀ * J (Fin g) ℤ_[ℓ] * X.gal σ x = (cyclotomicCharacter Qbar ℓ σ.toRingEquiv : ℤ_[ℓ]) • J (Fin g) ℤ_[ℓ]

def Family.Monodromy : Prop :=
  ∀ (K : IntermediateField ℚ Qbar) [FiniteDimensional ℚ K] (j : ℕ) {f : MvPolynomial (Fin X.m) ℚ}, f ∉ X.base →
    ∃ x : Fin X.m → Qbar, X.IsPointOfBase x ∧ MvPolynomial.aeval x f ≠ 0 ∧ ∀ s ∈ symplecticGroup (Fin g) ℤ_[ℓ],
      ∃ σ ∈ K.fixingSubgroup, σ ∘ x = x ∧ ∃ w, X.gal σ x = s + ℓ ^ j • w

end

section
variable {ℓ : ℕ} [Fact ℓ.Prime] (X : ∀ g : ℕ, Family ℓ g)

def Pairing' : Prop :=
  ∃ c : (Qbar →+* ℂ) → ℤ_[ℓ],
    (∀ (e : Qbar →+* ℂ) (σ : GalQ), c e = (cyclotomicCharacter Qbar ℓ σ.toRingEquiv : ℤ_[ℓ]) * c (e.comp σ)) ∧
    ∀ {g : ℕ} {x : Fin (X g).m → Qbar} (e : Qbar →+* ℂ) {ψ : Matrix (HomologyBasisIndex g) (HomologyBasisIndex g) ℤ}, 0 < g → (X g).IsPointOfBase x →
      (∀ a b, (inner ℂ ((X g).period (e ∘ x) a) ((X g).period (e ∘ x) b)).im = a ⬝ᵥ intMat ℝ ψ *ᵥ b) →
      ((X g).betti x e)ᵀ * J (Fin g) ℤ_[ℓ] * (X g).betti x e = c e • intMat ℤ_[ℓ] ψ

def Rigid' : Prop :=
  ∀ {g g' : ℕ} {x : Fin (X g).m → Qbar} {y : Fin (X g').m → Qbar} {c : ℝ} {u : Matrix (HomologyBasisIndex g') (HomologyBasisIndex g) ℤ_[ℓ]}
    (e e' : Qbar →+* ℂ), 0 < g → 0 < g' → (X g).IsPointOfBase x → (X g').IsPointOfBase y →
    (X g).IsHomAt (X g') x y e c u → ∃ c', (X g).IsHomAt (X g') x y e' c' u

def Rigid : Prop :=
  ∀ {g g' : ℕ} {x : Fin (X g).m → Qbar} {y : Fin (X g').m → Qbar} {c : ℝ} {u : Matrix (HomologyBasisIndex g') (HomologyBasisIndex g) ℤ_[ℓ]}
    (e e' : Qbar →+* ℂ), 0 < g → 0 < g' → (X g).IsPointOfBase x → (X g').IsPointOfBase y →
    (X g).IsHomAt (X g') x y e c u → (X g).IsHomAt (X g') x y e' c u

end

variable (ℓ : ℕ) [Fact ℓ.Prime]

structure Moduli' where
  family (g : ℕ) : Family ℓ g
  basic {g} : 0 < g → Basic' (family g)
  level {g} : 0 < g → Family.Level (family g)
  arithmetic {g} : 0 < g → Arithmetic' (family g)
  rigid : Rigid' family
  pairing : Pairing' family
  algebraic {g} (K : Type) [Field K] [NumberField K] [Algebra K Qbar] {x : Fin (family g).m → K} :
    0 < g → (family g).IsPointOfBase x → ∃ (A : AbelianVariety K) (ρ : Representation ℚ_[ℓ] Gal(Qbar/K) (HomologyBasisIndex g → ℚ_[ℓ])),
      Nonempty (TateModule A ρ) ∧ ∀ (σ : Gal(Qbar/K)) (τ : GalQ), (∀ a, σ a = τ a) →
        ρ σ = toLin' (((family g).gal τ (algebraMap K Qbar ∘ x)).map ((↑) : ℤ_[ℓ] → ℚ_[ℓ]))
  bound (g p : ℕ) : ℝ
  tsimerman (g : ℕ) {ε : ℝ} : 0 < ε → ∀ᶠ p : ℕ in atTop, bound g p ≤ (p : ℝ) ^ ε
  deligne {p v P} (e : Qbar →+* ℂ) : IsPrimeOver p v → Ordinary p P →
    ∃ j : ℝ[X], P.map (Int.castRingHom ℝ) ∣ j ^ 2 + 1 ∧ ∀ g, 0 < g → (family g).p₀ ≤ p →
      ∀ D : DeligneModule g p P j, ∃ x f, (family g).IsLift D v e x f ∧ height x ≤ bound g p

def Moduli'.HasCurves {ℓ : ℕ} [Fact ℓ.Prime] (M : Moduli' ℓ) : Prop := ∀ g, 0 < g → (M.family g).HasCurves

def LGalPairing : Prop :=
  ∀ (X : ∀ g : ℕ, Family ℓ g) (g : ℕ), 0 < g → Basic' (X g) → Pairing' X → Family.GalPairing (X g)

def LRigid : Prop :=
  ∀ X : ∀ g : ℕ, Family ℓ g, (∀ g, 0 < g → Basic' (X g)) → Pairing' X → Rigid' X → Rigid X

def LMonodromy : Prop :=
  ∀ (g : ℕ) (X : Family ℓ g), Family.Level X → Family.Irreducible X ∧ Family.Monodromy X

end AbelianMotives.ClassicalResults₂
