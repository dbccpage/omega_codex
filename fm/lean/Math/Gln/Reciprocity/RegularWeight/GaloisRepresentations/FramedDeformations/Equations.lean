import Gln.Reciprocity.RegularWeight.GaloisRepresentations.FramedDeformations.TangentSpaces
import Gln.Functoriality.SmallRank.GaloisRepresentations.LocalLiftingRings.Statement
import Gln.Functoriality.SmallRank.GaloisRepresentations.LocalLiftingRings.UniversalProperty
import Gln.Functoriality.SmallRank.GaloisRepresentations.AutomorphyLifting.PrimeTrichotomy
import Gln.Functoriality.SmallRank.GaloisCohomology.GreenbergWiles.CoinducedModule
import Gln.Functoriality.SmallRank.GaloisCohomology.GreenbergWiles.SplittingField
section

open scoped Matrix Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing PolarisedDeformation IsLocalRing NumberField

noncomputable section
namespace FramedDeformation.FramedLiftEquations
variable {l : ℕ} [Fact l.Prime] {E : Cf l} {m q k : ℕ}

abbrev FramedLiftCoordinateIndex (D : GlobalLiftingData l E m) (q k : ℕ) : Type :=
  (Gal D.F × (Fin m ⊕ Fin m) × (Fin m ⊕ Fin m)) ⊕ (FramedPlace D.F D.T × (Fin m ⊕ Fin m) × (Fin m ⊕ Fin m)) ⊕
    (Fin q × Fin k)

section
variable {D : GlobalLiftingData l E m} {B : Type}
def rX [One B] [Zero B] (x : FramedLiftCoordinateIndex D q k → B) (g : G) : BlockMatrix₃ m B :=
  if hg : g ∈ Gal D.F then Matrix.of fun i j => x (Sum.inl (⟨g, hg⟩, i, j)) else 1
def aX (x : FramedLiftCoordinateIndex D q k → B) (v : FramedPlace D.F D.T) : BlockMatrix₃ m B := Matrix.of fun i j => x (Sum.inr (Sum.inl (v, i, j)))
def eX (x : FramedLiftCoordinateIndex D q k → B) (i : Fin q) (b : Fin k) : B := x (Sum.inr (Sum.inr (i, b)))

theorem rX_apply_of_mem [One B] [Zero B] (x : FramedLiftCoordinateIndex D q k → B) {g : G} (hg : g ∈ Gal D.F) (i j) :
    rX x g i j = x (Sum.inl (⟨g, hg⟩, i, j)) := by simp [rX, hg]

theorem rX_map_ringHom {B' : Type} [CommRing B] [CommRing B'] (f : B →+* B') (x : FramedLiftCoordinateIndex D q k → B) (g : G) :
    (rX x g).map f = rX (fun i => f (x i)) g := by
  unfold rX; split_ifs <;> ext i j <;> simp [Matrix.one_apply, apply_ite f]
theorem framingMatrix_map {B' : Type} (f : B → B') (x : FramedLiftCoordinateIndex D q k → B) (v) :
    (aX x v).map f = aX (fun i => f (x i)) v := by ext i j; rfl
end

def ent {ι κ B : Type} (M : Matrix ι κ B) : Set B := Set.range fun p : ι × κ => M p.1 p.2

theorem ent_sub {ι κ B : Type} [Zero B] (M : Matrix ι κ B) : ent M ⊆ {0} ↔ M = 0 := by
  constructor
  · intro h; ext i j; exact h ⟨(i, j), rfl⟩
  · rintro rfl _ ⟨p, rfl⟩; rfl
theorem ent_map {ι κ B B' : Type} (M : Matrix ι κ B) (f : B → B') : ent (M.map f) = f '' ent M := by
  unfold ent; rw [← Set.range_comp]; rfl

def FramedLiftEquations₂ (D : GlobalLiftingData l E m) (ex : Fin k → ℕ) (Q : TaylorWilesPrimes q) {B : Type} [CommRing B] [Algebra (OE E) B]
    (r : G → BlockMatrix₃ m B) (α : FramedPlace D.F D.T → BlockMatrix₃ m B) (η : Fin q → Fin k → B) : Set B :=
  (⋃ (g : G) (h : G) (_ : g ∈ Gal D.F ∧ h ∈ Gal D.F), ent (r (g * h) - r g * r h)) ∪ ent (r 1 - 1) ∪
  (⋃ (g : G) (_ : g ∈ Gal D.F ∧ g ∈ Gal D.L), ent (r g).toBlocks₁₂ ∪ ent (r g).toBlocks₂₁) ∪
  (⋃ (g : G) (_ : g ∈ Gal D.F ∧ g ∉ Gal D.L), ent (r g).toBlocks₁₁ ∪ ent (r g).toBlocks₂₂) ∪
  (⋃ (g : G) (_ : D.pol ∧ g ∈ Gal D.F),
    ent (r g * SplitSymmetricForm m B * (r g)ᵀ - algebraMap (OE E) B (D.a g) • SplitSymmetricForm m B)) ∪
  (⋃ (P : Ideal Zb) (g : G) (_ : P.IsMaximal ∧ GreenbergWilesCohomology.Out D.F D.T P ∧ (∀ i, ¬ Same D.F (Q.P i) P) ∧
    g ∈ Ine P ⊓ Gal D.F), ent (r g - 1)) ∪
  (⋃ v, ent (α v).toBlocks₁₂ ∪ ent (α v).toBlocks₂₁) ∪
  (⋃ (v) (_ : D.pol), ent (α v * SplitSymmetricForm m B * (α v)ᵀ - SplitSymmetricForm m B)) ∪
  (⋃ i, ent ((r (Q.τ i)).toBlocks₁₁ - (1 + ∑ b, η i b • (r (Q.φ i)).toBlocks₁₁ ^ ex b))) ∪
  (⋃ (i) (_ : ¬ D.pol), ent ((r (Q.τ i)).toBlocks₂₂ - 1))

section
variable {B B' : Type} [CommRing B] [CommRing B'] [Algebra (OE E) B] [Algebra (OE E) B'] (f : B →ₐ[OE E] B')
theorem mp_mul {ι : Type} [Fintype ι] [DecidableEq ι] (M N : Matrix ι ι B) :
    (M * N).map f = M.map f * N.map f := by ext i j; simp [Matrix.mul_apply, map_sum]
theorem mp_one {ι : Type} [DecidableEq ι] : (1 : Matrix ι ι B).map f = 1 := by
  ext i j; simp [Matrix.one_apply, apply_ite f]
theorem mp_pow {ι : Type} [Fintype ι] [DecidableEq ι] (M : Matrix ι ι B) (n : ℕ) :
    (M ^ n).map f = M.map f ^ n := by
  induction n with
  | zero => simp [mp_one]
  | succ n ih => rw [pow_succ, pow_succ, mp_mul, ih]
theorem mp_sub {ι κ : Type} (M N : Matrix ι κ B) : (M - N).map f = M.map f - N.map f := by ext i j; simp
theorem mp_add {ι κ : Type} (M N : Matrix ι κ B) : (M + N).map f = M.map f + N.map f := by ext i j; simp
theorem mp_smul {ι κ : Type} (c : B) (M : Matrix ι κ B) : (c • M).map f = f c • M.map f := by
  ext i j; simp
theorem mp_sum {ι κ β : Type} (s : Finset β) (M : β → Matrix ι κ B) :
    (∑ b ∈ s, M b).map f = ∑ b ∈ s, (M b).map f := by ext i j; simp [Matrix.sum_apply]
theorem mp_J : (SplitSymmetricForm m B).map f = SplitSymmetricForm m B' := by
  ext (i | i) (j | j) <;> simp [SplitSymmetricForm, Matrix.one_apply, apply_ite f]
theorem mp_T {ι κ : Type} (M : Matrix ι κ B) : Mᵀ.map f = (M.map f)ᵀ := by ext i j; rfl
theorem map_toBlocks11 (M : BlockMatrix₃ m B) : M.toBlocks₁₁.map f = (M.map f).toBlocks₁₁ := rfl
theorem map_toBlocks12 (M : BlockMatrix₃ m B) : M.toBlocks₁₂.map f = (M.map f).toBlocks₁₂ := rfl
theorem map_toBlocks21 (M : BlockMatrix₃ m B) : M.toBlocks₂₁.map f = (M.map f).toBlocks₂₁ := rfl
theorem map_toBlocks22 (M : BlockMatrix₃ m B) : M.toBlocks₂₂.map f = (M.map f).toBlocks₂₂ := rfl

theorem framedLiftEquations_map (D : GlobalLiftingData l E m) (ex : Fin k → ℕ) (Q : TaylorWilesPrimes q) (r : G → BlockMatrix₃ m B) (α : FramedPlace D.F D.T → BlockMatrix₃ m B)
    (η : Fin q → Fin k → B) : FramedLiftEquations₂ D ex Q (fun g => (r g).map f) (fun v => (α v).map f)
      (fun i b => f (η i b)) = f '' FramedLiftEquations₂ D ex Q r α η := by
  simp only [FramedLiftEquations₂, Set.image_union, Set.image_iUnion, ← ent_map, mp_sub, mp_mul, mp_one, map_toBlocks11, map_toBlocks12,
    map_toBlocks21, map_toBlocks22, mp_smul, mp_J, mp_T, mp_add, mp_sum, mp_pow, AlgHom.commutes]
end

theorem framedLiftEquations_iff {D : GlobalLiftingData l E m} {ex : Fin k → ℕ} {Q : TaylorWilesPrimes q} {B : Type} [CommRing B] [Algebra (OE E) B]
    (r : G → BlockMatrix₃ m B) (α : FramedPlace D.F D.T → BlockMatrix₃ m B) (η : Fin q → Fin k → B) :
    FramedLiftEquations₂ D ex Q r α η ⊆ {0} ↔ IsBlockInducedHom D.pol D.L (Gal D.F) (fun g => algebraMap _ B (D.a g)) r ∧
      UnrO D.F D.T Q.P r ∧ (∀ v, IsIdentityComponentMultiplierOne D.pol (α v)) ∧ TaylorWilesRelation D.pol ex Q r η := by
  simp only [FramedLiftEquations₂, Set.union_subset_iff, Set.iUnion_subset_iff, ent_sub, sub_eq_zero]
  constructor
  · rintro ⟨⟨⟨⟨⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩, h7⟩, h8⟩, h9⟩, h10⟩
    exact ⟨⟨fun a ha b hb => h1 a b ⟨ha, hb⟩, h2, fun g hg hL => h3 g ⟨hg, hL⟩,
      fun g hg hL => h4 g ⟨hg, hL⟩, fun hp g hg => h5 g ⟨hp, hg⟩⟩,
      fun P hP hO hS g hg => h6 P g ⟨hP, hO, hS, hg⟩, fun v => ⟨(h7 v).1, (h7 v).2, h8 v⟩,
      fun i => ⟨h9 i, h10 i⟩⟩
  · rintro ⟨⟨h1, h2, h3, h4, h5⟩, h6, h7, h8⟩
    exact ⟨⟨⟨⟨⟨⟨⟨⟨⟨fun a b h => h1 a h.1 b h.2, h2⟩, fun g h => h3 g h.1 h.2⟩, fun g h => h4 g h.1 h.2⟩,
      fun g h => h5 h.1 g h.2⟩, fun P g h => h6 P h.1 h.2.1 h.2.2.1 g h.2.2.2⟩,
      fun v => ⟨(h7 v).1, (h7 v).2.1⟩⟩, fun v => (h7 v).2.2⟩, fun i => (h8 i).1⟩, fun i => (h8 i).2⟩

end FramedDeformation.FramedLiftEquations
end
end
section

open scoped Matrix Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing PolarisedDeformation IsLocalRing NumberField

noncomputable section
namespace FramedDeformation.UniversalLiftStatements

def Cls : Prop := ∀ (l : ℕ) [Fact l.Prime] (E : Cf l) (m : ℕ) (D : GlobalLiftingData l E m) (A : CompleteNoetherianLocalAlgebra E)
  (r : G → BlockMatrix₃ m A.R) (α : FramedPlace D.F D.T → BlockMatrix₃ m A.R), D.Ok → IsContinuousLift D.pol D.L D.a D.R' (Gal D.F) A r →
  (∀ v, IsIdentityComponentMultiplierOne D.pol (α v) ∧ ∀ i j, (α v - 1) i j ∈ maximalIdeal A.R) →
  ∃ f : D.R₀.R →ₐ[OE E] A.R, GlobalPatchedRing.ClassifiesLocalLifts D r α f

def Gen : Prop := ∀ (l : ℕ) [Fact l.Prime] (E : Cf l) (m q k : ℕ) (D : GlobalLiftingData l E m) (ex : Fin k → ℕ)
  (Q : TaylorWilesPrimes q) (R : CompleteNoetherianLocalAlgebra E) (r : G → BlockMatrix₃ m R.R) (α : FramedPlace D.F D.T → BlockMatrix₃ m R.R) (η : Fin q → Fin k → R.R),
  D.Ok → (∀ i, Q.τ i ∈ Gal D.F) → (∀ i, Q.φ i ∈ Gal D.F) → GlobalPatchedRing.IsUniversalFramedLift D ex Q R r α η → ∀ (x : R.R) (K : ℕ),
    ∃ y ∈ Algebra.adjoin (OE E) (GlobalPatchedRing.FramedLiftCoords D r α η), x - y ∈ maximalIdeal R.R ^ K

def Seed : Prop := ∀ (l : ℕ) [Fact l.Prime] (E : Cf l) (m q k n : ℕ) (D : GlobalLiftingData l E m) (ex : Fin k → ℕ)
  (Q : TaylorWilesPrimes q) (hD : D.Ok), Q.Ok l n D.F D.L D.T →
  GlobalPatchedRing.IsFramedLift D ex Q (integersCompleteLocal E hD.fd) D.R' (fun _ => 1) (fun _ _ => 0)

def FramedTangentLiftBound : Prop := ∀ (l : ℕ) [Fact l.Prime] (E : Cf l) (m q k : ℕ) (D : GlobalLiftingData l E m) (ex : Fin k → ℕ),
  D.Ok → ∃ h : ℕ, ∀ (n : ℕ) (Q : TaylorWilesPrimes q), Q.Ok l n D.F D.L D.T → ∀ A : CompleteNoetherianLocalAlgebra E,
    maximalIdeal A.R ^ 2 = ⊥ → lam A = ⊥ → Nat.card A.R = Nat.card (rs E).range ^ 2 →
    let S := {p : (Gal D.F → BlockMatrix₃ m A.R) × (FramedPlace D.F D.T → BlockMatrix₃ m A.R) × (Fin q → Fin k → A.R) |
      GlobalPatchedRing.IsFramedLift D ex Q A (fun g => if hg : g ∈ Gal D.F then p.1 ⟨g, hg⟩ else 1) p.2.1 p.2.2}
    S.Finite ∧ S.ncard ≤ Nat.card (rs E).range ^ h

end FramedDeformation.UniversalLiftStatements
end
end
section

open scoped Matrix Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing PolarisedDeformation IsLocalRing NumberField

noncomputable section
namespace FramedDeformation.UniversalLiftExistence
open FramedLiftEquations
variable {l : ℕ} [Fact l.Prime] {E : Cf l} {m q k : ℕ}

def c0 (D : GlobalLiftingData l E m) (q k : ℕ) : FramedLiftCoordinateIndex D q k → OE E :=
  Sum.elim (fun p => D.R' p.1 p.2.1 p.2.2) (Sum.elim (fun p => (1 : BlockMatrix₃ m (OE E)) p.2.1 p.2.2) fun _ => 0)
def FramedLiftPolynomialEquations (D : GlobalLiftingData l E m) (ex : Fin k → ℕ) (Q : TaylorWilesPrimes q) : Set (MvPolynomial (FramedLiftCoordinateIndex D q k) (OE E)) :=
  FramedLiftEquations₂ D ex Q (rX MvPolynomial.X) (aX MvPolynomial.X) (eX MvPolynomial.X)
abbrev FiniteExtensionOfRat : Type := {N : Fld // FiniteDimensional ℚ N}
def FramedContinuityEquations (D : GlobalLiftingData l E m) (q k : ℕ) (N : FiniteExtensionOfRat) : Set (MvPolynomial (FramedLiftCoordinateIndex D q k) (OE E)) :=
  ⋃ (g : G) (_ : g ∈ Gal D.F ∧ g ∈ Gal N.1), ent (rX MvPolynomial.X g - 1)

section
variable {D : GlobalLiftingData l E m} {B : Type} [CommRing B] [Algebra (OE E) B] (x : FramedLiftCoordinateIndex D q k → B)

theorem rX_X_aeval (g : G) : (rX (MvPolynomial.X (R := OE E)) g).map (MvPolynomial.aeval x) = rX x g := by
  have := rX_map_ringHom (MvPolynomial.aeval (R := OE E) x).toRingHom MvPolynomial.X g
  simpa using this
theorem framingMatrix_aeval (v : FramedPlace D.F D.T) : (aX (MvPolynomial.X (R := OE E)) v).map (MvPolynomial.aeval x) = aX x v := by
  ext i j; simp [aX]

theorem aeval_framedLiftPolynomialEquations_iff (ex : Fin k → ℕ) (Q : TaylorWilesPrimes q) : (∀ p ∈ FramedLiftPolynomialEquations D ex Q, MvPolynomial.aeval x p = 0) ↔
    FramedLiftEquations₂ D ex Q (rX x) (aX x) (eX x) ⊆ {0} := by
  have h := framedLiftEquations_map (MvPolynomial.aeval x) D ex Q (rX MvPolynomial.X) (aX MvPolynomial.X) (eX MvPolynomial.X)
  simp only [rX_X_aeval, framingMatrix_aeval] at h
  have h2 : (fun i b => MvPolynomial.aeval x (eX (MvPolynomial.X (R := OE E)) i b)) = eX x := by
    funext i b; simp [eX]
  rw [h2] at h
  rw [h, Set.image_subset_iff]
  exact ⟨fun h' p hp => h' p hp, fun h' p hp => h' hp⟩

theorem aeval_framedContinuityEquations_mem_iff (N : FiniteExtensionOfRat) (I : Ideal B) : (∀ p ∈ FramedContinuityEquations D q k N, MvPolynomial.aeval x p ∈ I) ↔
    ∀ g ∈ Gal D.F, g ∈ Gal N.1 → ∀ i j, (rX x g - 1) i j ∈ I := by
  have e : ∀ g, ∀ i j, MvPolynomial.aeval x ((rX (MvPolynomial.X (R := OE E)) g - 1) i j) = (rX x g - 1) i j :=
    fun g i j => by
      rw [← rX_X_aeval x g, ← mp_one (MvPolynomial.aeval (R := OE E) x), ← mp_sub]; rfl
  simp only [FramedContinuityEquations, Set.mem_iUnion, ent, Set.mem_range]
  constructor
  · intro h g hg hN i j
    rw [← e]; exact h _ ⟨g, ⟨hg, hN⟩, (i, j), rfl⟩
  · rintro h _ ⟨g, ⟨hg, hN⟩, ⟨i, j⟩, rfl⟩
    rw [e]; exact h g hg hN i j
end

section
variable {D : GlobalLiftingData l E m} (A : CompleteNoetherianLocalAlgebra E) (x : FramedLiftCoordinateIndex D q k → A.R)

theorem c0_iff : (∀ i, x i - algebraMap _ _ (c0 D q k i) ∈ maximalIdeal A.R) ↔
    (∀ g ∈ Gal D.F, ∀ i j, rX x g i j - algebraMap _ A.R (D.R' g i j) ∈ maximalIdeal A.R) ∧
    (∀ v i j, (aX x v - 1) i j ∈ maximalIdeal A.R) ∧ ∀ i b, eX x i b ∈ maximalIdeal A.R := by
  constructor
  · intro h
    refine ⟨fun g hg i j => by rw [rX_apply_of_mem x hg]; exact h _, fun v i j => ?_, fun i b => by
      simpa [eX, c0] using h (Sum.inr (Sum.inr (i, b)))⟩
    have := h (Sum.inr (Sum.inl (v, i, j)))
    by_cases e : i = j <;> simpa [aX, c0, Matrix.one_apply, e] using this
  · rintro ⟨h1, h2, h3⟩ (⟨g, i, j⟩ | ⟨v, i, j⟩ | ⟨i, b⟩)
    · have := h1 g g.2 i j
      rwa [rX_apply_of_mem x g.2] at this
    · have := h2 v i j
      by_cases e : i = j <;> simpa [aX, c0, Matrix.one_apply, e] using this
    · simpa [eX, c0] using h3 i b

theorem sol_iff (ex : Fin k → ℕ) (Q : TaylorWilesPrimes q) : x ∈ Sol (c0 D q k) (FramedLiftPolynomialEquations D ex Q) (FramedContinuityEquations D q k) A ↔
    GlobalPatchedRing.IsFramedLift D ex Q A (rX x) (aX x) (eX x) := by
  constructor
  · rintro ⟨hc, he, hk⟩
    obtain ⟨h1, h2, h3⟩ := (c0_iff A x).1 hc
    obtain ⟨gh, unr, gz, tw⟩ := (framedLiftEquations_iff _ _ _).1 ((aeval_framedLiftPolynomialEquations_iff x ex Q).1 he)
    exact ⟨⟨gh, fun K => (hk K).elim fun N hN => ⟨N.1, N.2, (aeval_framedContinuityEquations_mem_iff x N _).1 hN⟩, h1⟩, unr,
      fun v => ⟨gz v, h2 v⟩, h3, tw⟩
  · rintro ⟨⟨gh, cont, h1⟩, unr, gz, h3, tw⟩
    refine ⟨(c0_iff A x).2 ⟨h1, fun v => (gz v).2, h3⟩,
      (aeval_framedLiftPolynomialEquations_iff x ex Q).2 ((framedLiftEquations_iff _ _ _).2 ⟨gh, unr, fun v => (gz v).1, tw⟩), fun K => ?_⟩
    obtain ⟨N, hN, h⟩ := cont K
    exact ⟨⟨N, hN⟩, (aeval_framedContinuityEquations_mem_iff x ⟨N, hN⟩ _).2 h⟩
end

theorem isFramedLift_congr {D : GlobalLiftingData l E m} {ex : Fin k → ℕ} {Q : TaylorWilesPrimes q} {A : CompleteNoetherianLocalAlgebra E} {r r' : G → BlockMatrix₃ m A.R}
    {α : FramedPlace D.F D.T → BlockMatrix₃ m A.R} {η : Fin q → Fin k → A.R} (hτ : ∀ i, Q.τ i ∈ Gal D.F)
    (hφ : ∀ i, Q.φ i ∈ Gal D.F) (h : ∀ g ∈ Gal D.F, r g = r' g) :
    GlobalPatchedRing.IsFramedLift D ex Q A r α η → GlobalPatchedRing.IsFramedLift D ex Q A r' α η := by
  rintro ⟨⟨⟨hom, one, ev, od, orth⟩, cont, red⟩, unr, gz, eta, tw⟩
  exact ⟨⟨⟨fun a ha b hb => by rw [← h _ (mul_mem ha hb), ← h a ha, ← h b hb]; exact hom a ha b hb,
    by rw [← h 1 (one_mem _)]; exact one, fun g hg hL => by rw [← h g hg]; exact ev g hg hL,
    fun g hg hL => by rw [← h g hg]; exact od g hg hL, fun hp g hg => by rw [← h g hg]; exact orth hp g hg⟩,
    fun K => (cont K).imp fun N hN => ⟨hN.1, fun g hg hg' i j => by rw [← h g hg]; exact hN.2 g hg hg' i j⟩,
    fun g hg i j => by rw [← h g hg]; exact red g hg i j⟩,
    fun P hP hO hS g hg => by rw [← h g (Subgroup.mem_inf.1 hg).2]; exact unr P hP hO hS g hg, gz, eta,
    fun i => by rw [← h _ (hτ i), ← h _ (hφ i)]; exact tw i⟩

def yOf {D : GlobalLiftingData l E m} {B : Type} (r : G → BlockMatrix₃ m B) (α : FramedPlace D.F D.T → BlockMatrix₃ m B) (η : Fin q → Fin k → B) :
    FramedLiftCoordinateIndex D q k → B :=
  Sum.elim (fun p => r p.1 p.2.1 p.2.2) (Sum.elim (fun p => α p.1 p.2.1 p.2.2) fun p => η p.1 p.2)

theorem prop_iff {D : GlobalLiftingData l E m} {R A : CompleteNoetherianLocalAlgebra E} (x : FramedLiftCoordinateIndex D q k → R.R) (r : G → BlockMatrix₃ m A.R)
    (α : FramedPlace D.F D.T → BlockMatrix₃ m A.R) (η : Fin q → Fin k → A.R) (f : R.R →ₐ[OE E] A.R) :
    ((∀ g ∈ Gal D.F, (rX x g).map f = r g) ∧ (∀ v, (aX x v).map f = α v) ∧ ∀ i b, f (eX x i b) = η i b) ↔
      ∀ i, f (x i) = yOf (D := D) r α η i := by
  constructor
  · rintro ⟨h1, h2, h3⟩ (⟨g, i, j⟩ | ⟨v, i, j⟩ | ⟨i, b⟩)
    · have := congrArg (fun M => M i j) (h1 g g.2)
      simpa [Matrix.map_apply, rX_apply_of_mem x g.2, yOf] using this
    · exact congrArg (fun M => M i j) (h2 v)
    · exact h3 i b
  · intro h
    refine ⟨fun g hg => ?_, fun v => ?_, fun i b => h _⟩
    · ext i j; simp [Matrix.map_apply, rX_apply_of_mem x hg, h, yOf]
    · ext i j; exact h _

theorem existsUniversalFramedLift_of (hR : T.Repr) (hC : UniversalLiftStatements.Cls) (hG : UniversalLiftStatements.Gen) (hS : UniversalLiftStatements.Seed) (hB : UniversalLiftStatements.FramedTangentLiftBound) :
    GlobalPatchedRing.ExistsUniversalFramedLift := by
  intro l _ E m q k D ex hD
  obtain ⟨h, hh⟩ := hB l E m q k D ex hD
  refine ⟨h, fun n Q hQ => ?_⟩
  have hτ : ∀ i, Q.τ i ∈ Gal D.F := fun i => (Subgroup.mem_inf.1 (hQ.tame i).1).2
  have hφ : ∀ i, Q.φ i ∈ Gal D.F := fun i => (hQ.frob i).1
  have : Nonempty FiniteExtensionOfRat := ⟨⟨⊥, inferInstance⟩⟩
  have hdir : ∀ N N' : FiniteExtensionOfRat, ∃ N'', FramedContinuityEquations D q k N'' ⊆ FramedContinuityEquations D q k N ∩ FramedContinuityEquations D q k N' := fun N N' => by
    haveI := N.2; haveI := N'.2
    refine ⟨⟨N.1 ⊔ N'.1, inferInstance⟩, fun p hp => ?_⟩
    simp only [FramedContinuityEquations, Set.mem_iUnion, Set.mem_inter_iff] at hp ⊢
    obtain ⟨g, ⟨hg, hN⟩, hp⟩ := hp
    exact ⟨⟨g, ⟨hg, IntermediateField.fixingSubgroup_antitone le_sup_left hN⟩, hp⟩,
      ⟨g, ⟨hg, IntermediateField.fixingSubgroup_antitone le_sup_right hN⟩, hp⟩⟩
  have hne : ∃ A : CompleteNoetherianLocalAlgebra E, (Sol (c0 D q k) (FramedLiftPolynomialEquations D ex Q) (FramedContinuityEquations D q k) A).Nonempty := by
    refine ⟨integersCompleteLocal E hD.fd, c0 D q k, (sol_iff _ _ ex Q).2 ?_⟩
    have h1 := hS l E m q k n D ex Q hD hQ
    have e1 : aX (D := D) (show FramedLiftCoordinateIndex D q k → (integersCompleteLocal E hD.fd).R from c0 D q k) = fun _ => 1 := by
      funext v; ext i j; simp [aX, c0]; rfl
    have e2 : eX (D := D) (show FramedLiftCoordinateIndex D q k → (integersCompleteLocal E hD.fd).R from c0 D q k) = fun _ _ => 0 := by
      funext i b; rfl
    rw [e1, e2]
    exact isFramedLift_congr hτ hφ (fun g hg => Matrix.ext fun i j => by simp only [rX, dif_pos hg]; rfl) h1
  have hbd : ∀ A : CompleteNoetherianLocalAlgebra E, maximalIdeal A.R ^ 2 = ⊥ → lam A = ⊥ → Nat.card A.R = Nat.card (rs E).range ^ 2 →
      (Sol (c0 D q k) (FramedLiftPolynomialEquations D ex Q) (FramedContinuityEquations D q k) A).Finite ∧
      (Sol (c0 D q k) (FramedLiftPolynomialEquations D ex Q) (FramedContinuityEquations D q k) A).ncard ≤ Nat.card (rs E).range ^ h := by
    intro A h1 h2 h3
    have H := hh n Q hQ A h1 h2 h3
    dsimp only at H
    let Φ : (FramedLiftCoordinateIndex D q k → A.R) → (Gal D.F → BlockMatrix₃ m A.R) × (FramedPlace D.F D.T → BlockMatrix₃ m A.R) × (Fin q → Fin k → A.R) :=
      fun x => (fun g => Matrix.of fun i j => x (Sum.inl (g, i, j)), aX x, eX x)
    have hΦ : Function.Injective Φ := by
      intro x y hxy
      funext i
      rcases i with ⟨g, i, j⟩ | ⟨v, i, j⟩ | ⟨i, b⟩
      · exact congrArg (fun p => p.1 g i j) hxy
      · exact congrArg (fun p => p.2.1 v i j) hxy
      · exact congrArg (fun p => p.2.2 i b) hxy
    have hsub : Φ '' Sol (c0 D q k) (FramedLiftPolynomialEquations D ex Q) (FramedContinuityEquations D q k) A ⊆ {p | GlobalPatchedRing.IsFramedLift D ex Q A
        (fun g => if hg : g ∈ Gal D.F then p.1 ⟨g, hg⟩ else 1) p.2.1 p.2.2} := by
      rintro _ ⟨x, hx, rfl⟩
      exact (sol_iff A x ex Q).1 hx
    refine ⟨Set.Finite.of_finite_image (H.1.subset hsub) hΦ.injOn, ?_⟩
    rw [← Set.ncard_image_of_injective _ hΦ]
    exact (Set.ncard_le_ncard hsub H.1).trans H.2
  obtain ⟨R, x, t, hx, hmax, huniv⟩ := hR l E (FramedLiftCoordinateIndex D q k) FiniteExtensionOfRat (c0 D q k) (FramedLiftPolynomialEquations D ex Q) (FramedContinuityEquations D q k) h hD.fd hdir hne hbd
  have hP : GlobalPatchedRing.IsFramedLift D ex Q R (rX x) (aX x) (eX x) := (sol_iff R x ex Q).1 hx
  have hglb : GlobalPatchedRing.IsUniversalFramedLift D ex Q R (rX x) (aX x) (eX x) := by
    refine ⟨hP, fun A r' α' η' hA => ?_⟩
    have hy : GlobalPatchedRing.IsFramedLift D ex Q A (rX (yOf (D := D) r' α' η')) (aX (yOf (D := D) r' α' η'))
        (eX (yOf (D := D) r' α' η')) :=
      isFramedLift_congr hτ hφ (fun g hg => by ext i j; rw [rX_apply_of_mem _ hg]; rfl) hA
    obtain ⟨f, hf1, hf2⟩ := huniv A _ ((sol_iff A _ ex Q).2 hy)
    exact ⟨f, (prop_iff x r' α' η' f).2 hf1, fun f' hf' => hf2 f' ((prop_iff x r' α' η' f').1 hf')⟩
  obtain ⟨f, hf⟩ := hC l E m D R (rX x) (aX x) hD hP.lift hP.gz
  exact ⟨R, rX x, aX x, eX x, t, f, hglb, hf, hmax, hG l E m q k D ex Q R _ _ _ hD hτ hφ hglb⟩

end FramedDeformation.UniversalLiftExistence
end
end
section

open scoped Matrix Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing PolarisedDeformation IsLocalRing NumberField

noncomputable section
namespace FramedDeformation.BlockDiagonalInverseLemmas
variable {m : ℕ} {A : Type} [CommRing A]

theorem mulL (I : Ideal A) {ι : Type} [Fintype ι] {X : Matrix ι ι A} (h : ∀ i j, X i j ∈ I)
    (M : Matrix ι ι A) (i j : ι) : (X * M) i j ∈ I := by
  simp only [Matrix.mul_apply]; exact Ideal.sum_mem _ fun c _ => Ideal.mul_mem_right _ _ (h i c)
theorem mulR (I : Ideal A) {ι : Type} [Fintype ι] (M : Matrix ι ι A) {X : Matrix ι ι A}
    (h : ∀ i j, X i j ∈ I) (i j : ι) : (M * X) i j ∈ I := by
  simp only [Matrix.mul_apply]; exact Ideal.sum_mem _ fun c _ => Ideal.mul_mem_left _ _ (h c j)

theorem det_unit [IsLocalRing A] {ι : Type} [Fintype ι] [DecidableEq ι] (X : Matrix ι ι A)
    (h : ∀ i j, (X - 1) i j ∈ maximalIdeal A) : IsUnit X.det := by
  have h1 : (residue A).mapMatrix X = 1 := by
    ext i j
    have := (residue_eq_zero_iff _).2 (h i j)
    rw [Matrix.sub_apply, map_sub, sub_eq_zero] at this
    simpa [Matrix.one_apply, apply_ite (residue A)] using this
  have h2 : residue A X.det = 1 := by rw [RingHom.map_det, h1, Matrix.det_one]
  by_contra hu
  have h3 := (residue_eq_zero_iff _).2 ((mem_maximalIdeal _).2 hu)
  rw [h2] at h3; exact one_ne_zero h3

def bd (a d : Matrix (Fin m) (Fin m) A) : BlockMatrix₃ m A := Matrix.fromBlocks a 0 0 d
theorem bd_eq (M : BlockMatrix₃ m A) (h12 : M.toBlocks₁₂ = 0) (h21 : M.toBlocks₂₁ = 0) :
    M = bd M.toBlocks₁₁ M.toBlocks₂₂ := by
  conv_lhs => rw [← Matrix.fromBlocks_toBlocks M, h12, h21]
  rfl
theorem bd_conj (a d a' d' : Matrix (Fin m) (Fin m) A) (M : BlockMatrix₃ m A) : bd a d * M * bd a' d' =
    Matrix.fromBlocks (a * M.toBlocks₁₁ * a') (a * M.toBlocks₁₂ * d') (d * M.toBlocks₂₁ * a')
      (d * M.toBlocks₂₂ * d') := by
  conv_lhs => rw [← Matrix.fromBlocks_toBlocks M]
  simp [bd, Matrix.fromBlocks_multiply]

theorem decompositionGroup_le_gal₅ {F : Fld} {T : Finset (Ideal Zb)} (c : InfinitePlace F → Gal F) (v : FramedPlace F T) :
    dgp F T c v ≤ Gal F := by
  cases v with
  | inl P => intro g hg; exact hg.2
  | inr w => exact (Subgroup.zpowers_le (G := G)).2 (c w).2

theorem inv_ex [IsLocalRing A] (α : BlockMatrix₃ m A) (h12 : α.toBlocks₁₂ = 0) (h21 : α.toBlocks₂₁ = 0)
    (h1 : ∀ i j, (α - 1) i j ∈ maximalIdeal A) : ∃ β : BlockMatrix₃ m A, α * β = 1 ∧ β * α = 1 ∧
      β.toBlocks₁₂ = 0 ∧ β.toBlocks₂₁ = 0 := by
  have ha := det_unit α.toBlocks₁₁ fun i j => by simpa [Matrix.toBlocks₁₁, Matrix.one_apply] using h1 (Sum.inl i) (Sum.inl j)
  have hd := det_unit α.toBlocks₂₂ fun i j => by simpa [Matrix.toBlocks₂₂, Matrix.one_apply] using h1 (Sum.inr i) (Sum.inr j)
  refine ⟨bd α.toBlocks₁₁⁻¹ α.toBlocks₂₂⁻¹, ?_, ?_, by simp [bd], by simp [bd]⟩
  · conv_lhs => rw [bd_eq α h12 h21]
    simp [bd, Matrix.fromBlocks_multiply, Matrix.mul_nonsing_inv _ ha, Matrix.mul_nonsing_inv _ hd]
  · conv_lhs => rw [bd_eq α h12 h21]
    simp [bd, Matrix.fromBlocks_multiply, Matrix.nonsing_inv_mul _ ha, Matrix.nonsing_inv_mul _ hd]

end FramedDeformation.BlockDiagonalInverseLemmas
end
end
section

open scoped Matrix Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing PolarisedDeformation IsLocalRing NumberField

noncomputable section
namespace FramedDeformation.FramedLiftClassifyingMap
open BlockDiagonalInverseLemmas
variable {l : ℕ} [Fact l.Prime] {E : Cf l} {m : ℕ}

theorem lft_conj_of_blockDiagonal {pol : Prop} {L : Fld} {a : G → OE E} {r₀ : G → BlockMatrix₃ m (OE E)} {H H' : Subgroup G}
    (hH : H ≤ H') {A : CompleteNoetherianLocalAlgebra E} {r : G → BlockMatrix₃ m A.R} (hl : IsContinuousLift pol L a r₀ H' A r) (α β : BlockMatrix₃ m A.R)
    (hαβ : α * β = 1) (hβα : β * α = 1) (hz : IsIdentityComponentMultiplierOne pol α) (hβ : β.toBlocks₁₂ = 0 ∧ β.toBlocks₂₁ = 0)
    (h1 : ∀ i j, (α - 1) i j ∈ maximalIdeal A.R) : IsContinuousLift pol L a r₀ H A (fun g => α * r g * β) := by
  have hβ1 : ∀ i j, (β - 1) i j ∈ maximalIdeal A.R := by
    have e : β - 1 = β * (-(α - 1)) := by rw [Matrix.mul_neg, Matrix.mul_sub, hβα, Matrix.mul_one, neg_sub]
    intro i j; rw [e]; exact mulR _ β (fun i j => by simpa using neg_mem (h1 i j)) i j
  refine ⟨⟨fun x hx y hy => ?_, ?_, fun g hg hL => ?_, fun g hg hL => ?_, fun hp g hg => ?_⟩,
    fun K => ?_, fun g hg i j => ?_⟩
  · rw [hl.gh.hom x (hH hx) y (hH hy)]; simp only [Matrix.mul_assoc]
    rw [← Matrix.mul_assoc β α, hβα, Matrix.one_mul]
  · rw [hl.gh.one, Matrix.mul_one, hαβ]
  · obtain ⟨h12, h21⟩ := hl.gh.ev g (hH hg) hL
    rw [bd_eq α hz.1 hz.2.1, bd_eq β hβ.1 hβ.2, bd_conj]
    simp [h12, h21]
  · obtain ⟨h11, h22⟩ := hl.gh.od g (hH hg) hL
    rw [bd_eq α hz.1 hz.2.1, bd_eq β hβ.1 hβ.2, bd_conj]
    simp [h11, h22]
  · have hJ := hz.2.2 hp
    have hβJ : β * SplitSymmetricForm m A.R * βᵀ = SplitSymmetricForm m A.R := by
      calc β * SplitSymmetricForm m A.R * βᵀ = β * (α * SplitSymmetricForm m A.R * αᵀ) * βᵀ := by rw [hJ]
        _ = (β * α) * SplitSymmetricForm m A.R * (β * α)ᵀ := by rw [Matrix.transpose_mul]; simp only [Matrix.mul_assoc]
        _ = SplitSymmetricForm m A.R := by rw [hβα]; simp
    have ho := hl.gh.orth hp g (hH hg)
    calc α * r g * β * SplitSymmetricForm m A.R * (α * r g * β)ᵀ
        = α * r g * (β * SplitSymmetricForm m A.R * βᵀ) * (r g)ᵀ * αᵀ := by
          simp only [Matrix.transpose_mul, Matrix.mul_assoc]
      _ = α * (r g * SplitSymmetricForm m A.R * (r g)ᵀ) * αᵀ := by rw [hβJ]; simp only [Matrix.mul_assoc]
      _ = α * ((algebraMap _ A.R (a g)) • SplitSymmetricForm m A.R) * αᵀ := by rw [ho]
      _ = (algebraMap _ A.R (a g)) • (α * SplitSymmetricForm m A.R * αᵀ) := by
          rw [Matrix.mul_smul, Matrix.smul_mul]
      _ = _ := by rw [hJ]
  · obtain ⟨N, hN, h⟩ := hl.cont K
    refine ⟨N, hN, fun g hg hgN i j => ?_⟩
    have e : α * r g * β - 1 = α * (r g - 1) * β := by
      rw [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_one, hαβ]
    have := mulL _ (mulR _ α (h g (hH hg) hgN)) β i j
    rwa [← congrArg (fun M : BlockMatrix₃ m A.R => M i j) e] at this
  · have e : α * r g * β = r g + ((α - 1) * r g * β + r g * (β - 1)) := by
      rw [Matrix.sub_mul, Matrix.sub_mul, Matrix.one_mul, Matrix.mul_sub, Matrix.mul_one]; abel
    rw [congrArg (fun M : BlockMatrix₃ m A.R => M i j) e, Matrix.add_apply, Matrix.add_apply]
    have := add_mem (hl.red g (hH hg) i j) (add_mem (mulL _ (mulL _ h1 (r g)) β i j) (mulR _ (r g) hβ1 i j))
    convert this using 1; ring

theorem cls_holds : UniversalLiftStatements.Cls := by
  intro l _ E m D A r α hD hl hα
  have hinv := fun v => inv_ex (α v) (hα v).1.1 (hα v).1.2.1 (hα v).2
  choose β hαβ hβα h12 h21 using hinv
  obtain ⟨f, hf, -⟩ := hD.locR.2 A (fun v g => α v * r g * β v) fun v =>
    lft_conj_of_blockDiagonal (decompositionGroup_le_gal₅ D.c v) hl (α v) (β v) (hαβ v) (hβα v) (hα v).1 ⟨h12 v, h21 v⟩ (hα v).2
  exact ⟨f, fun v g hg => by rw [hf v g hg]; simp only [Matrix.mul_assoc, hβα, Matrix.mul_one]⟩

end FramedDeformation.FramedLiftClassifyingMap
end
end
section

open scoped Matrix Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing PolarisedDeformation IsLocalRing NumberField

noncomputable section
namespace FramedDeformation.FramedLiftFunctoriality
open FramedLiftEquations
variable {l : ℕ} [Fact l.Prime] {E : Cf l} {m q k : ℕ}

theorem isFramedLift_iff {D : GlobalLiftingData l E m} {ex : Fin k → ℕ} {Q : TaylorWilesPrimes q} {A : CompleteNoetherianLocalAlgebra E} (r : G → BlockMatrix₃ m A.R)
    (α : FramedPlace D.F D.T → BlockMatrix₃ m A.R) (η : Fin q → Fin k → A.R) : GlobalPatchedRing.IsFramedLift D ex Q A r α η ↔
    FramedLiftEquations₂ D ex Q r α η ⊆ {0} ∧ (∀ K : ℕ, ∃ N : Fld, FiniteDimensional ℚ N ∧
      ∀ g ∈ Gal D.F, g ∈ Gal N → ∀ i j, (r g - 1) i j ∈ maximalIdeal A.R ^ K) ∧
    (∀ g ∈ Gal D.F, ∀ i j, r g i j - algebraMap _ A.R (D.R' g i j) ∈ maximalIdeal A.R) ∧
    (∀ v i j, (α v - 1) i j ∈ maximalIdeal A.R) ∧ ∀ i b, η i b ∈ maximalIdeal A.R := by
  rw [framedLiftEquations_iff]
  constructor
  · rintro ⟨⟨gh, cont, red⟩, unr, gz, eta, tw⟩
    exact ⟨⟨gh, unr, fun v => (gz v).1, tw⟩, cont, red, fun v => (gz v).2, eta⟩
  · rintro ⟨⟨gh, unr, gz, tw⟩, cont, red, h1, eta⟩
    exact ⟨⟨gh, cont, red⟩, unr, fun v => ⟨gz v, h1 v⟩, eta, tw⟩

theorem pow_map {A B : CompleteNoetherianLocalAlgebra E} (f : A.R →ₐ[OE E] B.R) (K : ℕ) {x : A.R} (h : x ∈ maximalIdeal A.R ^ K) :
    f x ∈ maximalIdeal B.R ^ K :=
  Ideal.le_comap_pow f K (Ideal.pow_right_mono (J := (maximalIdeal B.R).comap f) (fun _ => LocalLiftingRing.A.map_max f) K h)

theorem isFramedLift_map {D : GlobalLiftingData l E m} {ex : Fin k → ℕ} {Q : TaylorWilesPrimes q} {A B : CompleteNoetherianLocalAlgebra E} (f : A.R →ₐ[OE E] B.R)
    {r : G → BlockMatrix₃ m A.R} {α : FramedPlace D.F D.T → BlockMatrix₃ m A.R} {η : Fin q → Fin k → A.R}
    (h : GlobalPatchedRing.IsFramedLift D ex Q A r α η) :
    GlobalPatchedRing.IsFramedLift D ex Q B (fun g => (r g).map f) (fun v => (α v).map f) (fun i b => f (η i b)) := by
  rw [isFramedLift_iff] at h ⊢
  obtain ⟨he, hc, hr, ha, hη⟩ := h
  refine ⟨?_, fun K => (hc K).imp fun N hN => ⟨hN.1, fun g hg hgN i j => ?_⟩, fun g hg i j => ?_,
    fun v i j => ?_, fun i b => LocalLiftingRing.A.map_max f (hη i b)⟩
  · rw [framedLiftEquations_map]; rintro _ ⟨y, hy, rfl⟩; rw [Set.mem_singleton_iff.1 (he hy), map_zero]; rfl
  · rw [← mp_one f, ← mp_sub]; exact pow_map f K (hN.2 g hg hgN i j)
  · simpa using LocalLiftingRing.A.map_max f (hr g hg i j)
  · rw [← mp_one f, ← mp_sub]; exact LocalLiftingRing.A.map_max f (ha v i j)

theorem smf {H : Subgroup G} {Q : Type} [Monoid Q] {f : G → Q} (h : Sm H f) (hf : IsHom H f) :
    (f '' H).Finite := by
  obtain ⟨K, fd, hK⟩ := h
  have : Finite (G ⧸ Gal K) := Subgroup.quotient_finite_of_isOpen _ (isOpen_Gal K)
  refine (Set.finite_range fun q : G ⧸ Gal K =>
    if h : ∃ g ∈ H, (g : G ⧸ Gal K) = q then f h.choose else 1).subset ?_
  rintro _ ⟨g, hg, rfl⟩
  have h : ∃ g' ∈ H, (g' : G ⧸ Gal K) = (g : G ⧸ Gal K) := ⟨g, hg, rfl⟩
  refine ⟨g, (dif_pos h).trans ?_⟩
  have h1 := H.mul_mem (H.inv_mem h.choose_spec.1) hg
  have h2 := hf _ h.choose_spec.1 _ h1
  rw [hK _ h1 (QuotientGroup.eq.1 h.choose_spec.2), mul_one, mul_inv_cancel_left] at h2
  exact h2.symm

end FramedDeformation.FramedLiftFunctoriality
end
end
section

open scoped Matrix Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing PolarisedDeformation IsLocalRing NumberField

noncomputable section
namespace FramedDeformation.FramedLiftCoordGeneration
open FramedLiftEquations FramedLiftFunctoriality
variable {l : ℕ} [Fact l.Prime] {E : Cf l} {m q k : ℕ}

theorem finite_image_framedLiftCoords {D : GlobalLiftingData l E m} {ex : Fin k → ℕ} {Q : TaylorWilesPrimes q} {R : CompleteNoetherianLocalAlgebra E} {r : G → BlockMatrix₃ m R.R}
    {α : FramedPlace D.F D.T → BlockMatrix₃ m R.R} {η : Fin q → Fin k → R.R} (hD : D.Ok) (hP : GlobalPatchedRing.IsFramedLift D ex Q R r α η)
    (K' : ℕ) : ((Ideal.Quotient.mkₐ (OE E) (maximalIdeal R.R ^ K')) '' GlobalPatchedRing.FramedLiftCoords D r α η).Finite := by
  haveI : FiniteDimensional ℚ D.F := hD.cm.tr.1
  haveI : NumberField D.F := ⟨⟩
  set π := Ideal.Quotient.mkₐ (OE E) (maximalIdeal R.R ^ K')
  let f : G → BlockMatrix₃ m (R.R ⧸ maximalIdeal R.R ^ K') := fun g => (r g).map π
  have hf : IsHom (Gal D.F) f := fun a ha b hb => by
    simp only [f]; rw [hP.lift.gh.hom a ha b hb, mp_mul]
  have hs : Sm (Gal D.F) f := by
    obtain ⟨N, hN, h⟩ := hP.lift.cont K'
    refine ⟨N, hN, fun g hg hgN => Matrix.ext fun i j => ?_⟩
    have e : π (r g i j) = π ((1 : BlockMatrix₃ m R.R) i j) := Ideal.Quotient.eq.2 (h g hg hgN i j)
    simp only [f, Matrix.map_apply]; rw [e]; simp [Matrix.one_apply, apply_ite π]
  have h1 := smf hs hf
  refine (((h1.biUnion fun M _ => Set.finite_range fun p : (Fin m ⊕ Fin m) × (Fin m ⊕ Fin m) => M p.1 p.2).union
    (Set.finite_range fun p : FramedPlace D.F D.T × (Fin m ⊕ Fin m) × (Fin m ⊕ Fin m) => π (α p.1 p.2.1 p.2.2))).union
    (Set.finite_range fun p : Fin q × Fin k => π (η p.1 p.2))).subset ?_
  rintro _ ⟨x, hx, rfl⟩
  rcases hx with ⟨g, hg, i, j, rfl⟩ | ⟨v, i, j, rfl⟩ | ⟨i, b, rfl⟩
  · exact Or.inl (Or.inl (Set.mem_biUnion ⟨g, hg, rfl⟩ ⟨(i, j), rfl⟩))
  · exact Or.inl (Or.inr ⟨(v, i, j), rfl⟩)
  · exact Or.inr ⟨(i, b), rfl⟩

theorem gen_holds : UniversalLiftStatements.Gen := by
  intro l _ E m q k D ex Q R r α η hD hτ hφ hG x K
  rcases K with _ | K
  · exact ⟨0, zero_mem _, by simp⟩
  have hIle : maximalIdeal R.R ^ (K + 1) ≤ maximalIdeal R.R := Ideal.pow_le_self K.succ_ne_zero
  let Q' := LocalLiftingRing.A.quotientCompleteLocal R _ hIle
  let π : R.R →ₐ[OE E] Q'.R := Ideal.Quotient.mkₐ (OE E) (maximalIdeal R.R ^ (K + 1))
  have hP := hG.1
  let rq : G → BlockMatrix₃ m Q'.R := fun g => if g ∈ Gal D.F then (r g).map π else 1
  have hPq : GlobalPatchedRing.IsFramedLift D ex Q Q' rq (fun v => (α v).map π) (fun i b => π (η i b)) :=
    UniversalLiftExistence.isFramedLift_congr hτ hφ (fun g hg => by simp [rq, hg]) (isFramedLift_map π hP)
  have hQN : maximalIdeal Q'.R ^ (K + 1) = ⊥ := by
    rw [LocalLiftingRing.A.quot_max R _ hIle]; exact LocalLiftingRing.A.map_mk_pow (maximalIdeal R.R) (K + 1)
  let B' := Algebra.adjoin (OE E) (π '' GlobalPatchedRing.FramedLiftCoords D r α η)
  have hfin : (π '' GlobalPatchedRing.FramedLiftCoords D r α η).Finite := finite_image_framedLiftCoords hD hP (K + 1)
  have : Algebra.FiniteType (OE E) B' := ⟨(Subalgebra.fg_top _).2 ⟨hfin.toFinset, by rw [Set.Finite.coe_toFinset]⟩⟩
  have := noethO hD.fd
  have : IsNoetherianRing B' := Algebra.FiniteType.isNoetherianRing (OE E) B'
  have hN' : ((maximalIdeal Q'.R).comap B'.val) ^ (K + 1) = ⊥ := eq_bot_iff.2 fun b hb => by
    have := Ideal.le_comap_pow _ _ hb
    rw [hQN] at this
    exact Subtype.ext this
  have lam' : ∀ o : OE E, ‖(o : Ql l)‖ < 1 → algebraMap _ B' o ∈ (maximalIdeal Q'.R).comap B'.val :=
    fun o ho => Q'.lam o ho
  have res' : ∀ b : B', ∃ o : OE E, b - algebraMap _ B' o ∈ (maximalIdeal Q'.R).comap B'.val :=
    fun b => (Q'.res b.1).imp fun o ho => ho
  let C := LocalLiftingRing.A.artinianCompleteLocal hN' lam' res'
  have hCmax : maximalIdeal C.R = (maximalIdeal Q'.R).comap B'.val := LocalLiftingRing.A.artinianCompleteLocal_max hN' lam' res'
  have memS : ∀ y ∈ GlobalPatchedRing.FramedLiftCoords D r α η, π y ∈ B' := fun y hy => Algebra.subset_adjoin ⟨y, hy, rfl⟩
  let r' : G → BlockMatrix₃ m C.R := fun g => if hg : g ∈ Gal D.F then
    Matrix.of fun i j => ⟨π (r g i j), memS _ (Or.inl ⟨g, hg, i, j, rfl⟩)⟩ else 1
  let α' : FramedPlace D.F D.T → BlockMatrix₃ m C.R := fun v =>
    Matrix.of fun i j => ⟨π (α v i j), memS _ (Or.inr (Or.inl ⟨v, i, j, rfl⟩))⟩
  let η' : Fin q → Fin k → C.R := fun i b => ⟨π (η i b), memS _ (Or.inr (Or.inr ⟨i, b, rfl⟩))⟩
  let ι : C.R →ₐ[OE E] Q'.R := B'.val
  have hinj : Function.Injective ι := Subtype.val_injective
  have hr' : ∀ g, (r' g).map ι = rq g := by
    intro g
    by_cases hg : g ∈ Gal D.F
    · ext i j; simp only [Matrix.map_apply, r', rq, dif_pos hg, if_pos hg]; rfl
    · simp only [r', rq, hg, dif_neg, if_false, not_false_eq_true]; exact mp_one ι
  have hα' : ∀ v, (α' v).map ι = (α v).map π := fun v => by ext i j; rfl
  obtain ⟨he, -, hr, ha, hη⟩ := (isFramedLift_iff _ _ _).1 hPq
  have hPC : GlobalPatchedRing.IsFramedLift D ex Q C r' α' η' := by
    rw [isFramedLift_iff]
    refine ⟨fun y hy => ?_, fun K' => ?_, fun g hg i j => ?_, fun v i j => ?_, fun i b => ?_⟩
    · have h1 : ι y ∈ FramedLiftEquations₂ D ex Q rq (fun v => (α v).map π) (fun i b => π (η i b)) := by
        have e := framedLiftEquations_map ι D ex Q r' α' η'
        simp only [hr', hα'] at e
        rw [show (fun g => rq g) = rq from rfl] at e
        rw [show (fun i b => π (η i b)) = fun i b => ι (η' i b) from rfl, e]
        exact ⟨y, hy, rfl⟩
      exact hinj ((he h1).trans (map_zero ι).symm)
    · obtain ⟨N, hN, h⟩ := hP.lift.cont (K + 1)
      refine ⟨N, hN, fun g hg hgN i j => ?_⟩
      have e1 : ι ((r' g - 1) i j) = π ((r g - 1) i j) := by
        have := congrArg (fun M : BlockMatrix₃ m Q'.R => M i j) (hr' g)
        simp only [rq, if_pos hg] at this
        simp only [Matrix.sub_apply, map_sub, Matrix.one_apply]
        have e2 := this
        simp only [Matrix.map_apply] at e2
        rw [e2]; split_ifs <;> simp
      have e3 : (r' g - 1) i j = 0 := hinj (by
        rw [e1, map_zero]; exact Ideal.Quotient.eq_zero_iff_mem.2 (h g hg hgN i j))
      rw [e3]; exact zero_mem _
    · rw [hCmax]
      have := congrArg (fun M : BlockMatrix₃ m Q'.R => M i j) (hr' g)
      simp only [rq, if_pos hg, Matrix.map_apply] at this
      have h2 := hr g hg i j
      simp only [rq, if_pos hg, Matrix.map_apply] at h2
      change ι (r' g i j - algebraMap _ C.R (D.R' g i j)) ∈ maximalIdeal Q'.R
      rw [map_sub, AlgHom.commutes, this]; exact h2
    · rw [hCmax]
      change ι ((α' v - 1) i j) ∈ maximalIdeal Q'.R
      have e : ι ((α' v - 1) i j) = ((α v).map π - 1) i j := by
        rw [← hα' v, ← mp_one ι, ← mp_sub]; rfl
      rw [e]; exact ha v i j
    · rw [hCmax]; exact hη i b
  obtain ⟨f1, hf1, -⟩ := hG.2 C r' α' η' hPC
  obtain ⟨f2, -, hu⟩ := hG.2 Q' rq (fun v => (α v).map π) (fun i b => π (η i b)) hPq
  have e1 : ι.comp f1 = f2 := hu _ ⟨fun g hg => by rw [← hr' g, ← hf1.1 g hg]; ext i j; rfl,
    fun v => by rw [← hα' v, ← hf1.2.1 v]; ext i j; rfl, fun i b => by
      change ι (f1 (η i b)) = ι (η' i b); rw [hf1.2.2 i b]⟩
  have e2 : π = f2 := hu _ ⟨fun g hg => by simp [rq, hg], fun v => rfl, fun i b => rfl⟩
  have hx : π x ∈ (Algebra.adjoin (OE E) (GlobalPatchedRing.FramedLiftCoords D r α η)).map π := by
    rw [AlgHom.map_adjoin]
    have : π x = ι (f1 x) := by rw [e2, ← e1]; rfl
    rw [this]; exact (f1 x).2
  obtain ⟨y, hy, hxy⟩ := hx
  exact ⟨y, hy, Ideal.Quotient.eq.1 hxy.symm⟩

end FramedDeformation.FramedLiftCoordGeneration
end
end
section

open scoped Matrix Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing PolarisedDeformation IsLocalRing NumberField

noncomputable section
namespace FramedDeformation.FramedLiftBasePoint
variable {m : ℕ} {B : Type} [CommRing B]

theorem one_toBlocks11 : (1 : BlockMatrix₃ m B).toBlocks₁₁ = 1 := by ext i j; simp [Matrix.toBlocks₁₁, Matrix.one_apply]
theorem one_toBlocks22 : (1 : BlockMatrix₃ m B).toBlocks₂₂ = 1 := by ext i j; simp [Matrix.toBlocks₂₂, Matrix.one_apply]
theorem one_toBlocks12 : (1 : BlockMatrix₃ m B).toBlocks₁₂ = 0 := by ext i j; simp [Matrix.toBlocks₁₂, Matrix.one_apply]
theorem one_toBlocks21 : (1 : BlockMatrix₃ m B).toBlocks₂₁ = 0 := by ext i j; simp [Matrix.toBlocks₂₁, Matrix.one_apply]

theorem seed_holds : UniversalLiftStatements.Seed := by
  intro l _ E m q k n D ex Q hD hQ
  obtain ⟨ϖ, h0, h1, -⟩ := unif hD.fd
  have hmax : ∀ (K : ℕ) (o : OE E), ‖(o : Ql l)‖ ≤ ‖(ϖ : Ql l)‖ ^ K → o ∈ maximalIdeal (OE E) ^ K := by
    intro K o ho
    have hd : ϖ ^ K ∣ o := dvd_of_norm (by simpa using pow_ne_zero K h0) (by simpa using ho)
    obtain ⟨c, rfl⟩ := hd
    exact Ideal.mul_mem_right _ _ (Ideal.pow_mem_pow (mem_lam.2 h1) K)
  have hR := hD.lift
  have hT : TaylorWilesRelation D.pol ex Q D.R' (fun _ _ => (0 : OE E)) := fun i => by
    have e : D.R' (Q.τ i) = 1 := hD.unr (Q.P i) (hQ.max i) (hQ.out i) (fun j => j.elim0) _ (hQ.tame i).1
    exact ⟨by simp [e, one_toBlocks11], fun _ => by simp [e, one_toBlocks22]⟩
  have hZ : IsIdentityComponentMultiplierOne D.pol (1 : BlockMatrix₃ m (OE E)) := ⟨one_toBlocks12, one_toBlocks21, fun _ => by simp⟩
  have hred : ∀ g ∈ Gal D.F, ∀ i j, D.R' g i j - algebraMap (OE E) (OE E) (D.R' g i j) ∈ maximalIdeal (OE E) :=
    fun g _ i j => by simp
  have h1m : ∀ i j, ((1 : BlockMatrix₃ m (OE E)) - 1) i j ∈ maximalIdeal (OE E) := fun i j => by simp
  have hgh : IsBlockInducedHom D.pol D.L (Gal D.F) (fun g => algebraMap (OE E) (OE E) (D.a g)) D.R' := by
    simpa using hR.gh
  exact ⟨⟨hgh, fun K => by
    obtain ⟨N, hN, h⟩ := hR.cont (‖(ϖ : Ql l)‖ ^ K) (pow_pos (norm_pos_iff.2 h0) K)
    exact ⟨N, hN, fun g hg hgN i j => hmax K _ (h g hg hgN i j)⟩, hred⟩,
    fun P hP hO _ g hg => hD.unr P hP hO (fun i => i.elim0) g hg, fun _ => ⟨hZ, h1m⟩,
    fun _ _ => zero_mem (maximalIdeal (OE E)), hT⟩

end FramedDeformation.FramedLiftBasePoint
end
end
section

open scoped Matrix Classical Pointwise
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing PolarisedDeformation IsLocalRing NumberField

noncomputable section
namespace FramedDeformation.GeneratorBoundStatements

def Tau : Prop := ∀ (l : ℕ) [Fact l.Prime] (E : Cf l) (m q k n : ℕ) (D : GlobalLiftingData l E m) (ex : Fin k → ℕ)
  (Q : TaylorWilesPrimes q) (A : CompleteNoetherianLocalAlgebra E) (r r' : G → BlockMatrix₃ m A.R) (α α' : FramedPlace D.F D.T → BlockMatrix₃ m A.R) (η : Fin q → Fin k → A.R),
  D.Ok → Q.Ok l n D.F D.L D.T → maximalIdeal A.R ^ 2 = ⊥ → GlobalPatchedRing.IsFramedLift D ex Q A r α η → GlobalPatchedRing.IsFramedLift D ex Q A r' α' η →
  ∀ i, r (Q.τ i) = r' (Q.τ i)

def LiftsAgreeOnInertia : Prop := ∀ (l : ℕ) [Fact l.Prime] (E : Cf l) (m : ℕ) (D : GlobalLiftingData l E m) (A : CompleteNoetherianLocalAlgebra E)
  (r r' : G → BlockMatrix₃ m A.R) (P : Ideal Zb) (τ : G), D.Ok → maximalIdeal A.R ^ 2 = ⊥ → lam A = ⊥ →
  IsContinuousLift D.pol D.L D.a D.R' (Gal D.F) A r → IsContinuousLift D.pol D.L D.a D.R' (Gal D.F) A r' → P.IsMaximal →
  GreenbergWilesCohomology.Out D.F D.T P → TameGen l D.F P τ → r τ = r' τ → ∀ g ∈ Ine P ⊓ Gal D.F, r g = r' g

def Conj : Prop := ∀ (l : ℕ) [Fact l.Prime] (E : Cf l) (m : ℕ) (D : GlobalLiftingData l E m) (A : CompleteNoetherianLocalAlgebra E)
  (r r' : G → BlockMatrix₃ m A.R) (P : Ideal Zb), maximalIdeal A.R ^ 2 = ⊥ →
  IsContinuousLift D.pol D.L D.a D.R' (Gal D.F) A r → IsContinuousLift D.pol D.L D.a D.R' (Gal D.F) A r' →
  (∀ g ∈ Ine P ⊓ Gal D.F, D.R' g = 1) → (∀ g ∈ Ine P ⊓ Gal D.F, r g = r' g) →
  ∀ σ ∈ Gal D.F, ∀ g ∈ Ine (σ • P) ⊓ Gal D.F, r g = r' g

def HomCnt : Prop := ∀ (l : ℕ) [Fact l.Prime] (K : Fld) (B : Finset ℕ), FiniteDimensional ℚ K → ∃ h : ℕ,
  ∀ (M : Type) [AddCommGroup M] [Finite M], (∀ x : M, l • x = 0) →
  let S := {f : Gal K → M | (∀ g h, f (g * h) = f g + f h) ∧
    (∃ N : Fld, FiniteDimensional ℚ N ∧ ∀ g : Gal K, (g : G) ∈ Gal N → f g = 0) ∧
    ∀ P : Ideal Zb, P.IsMaximal → AutomorphyLiftingStatement.Off B P → ∀ g : Gal K, (g : G) ∈ Ine P → f g = 0}
  S.Finite ∧ S.ncard ≤ Nat.card M ^ h

def Cnt : Prop := ∀ (l : ℕ) [Fact l.Prime] (E : Cf l) (m : ℕ) (D : GlobalLiftingData l E m), D.Ok → ∃ h : ℕ,
  ∀ (A : CompleteNoetherianLocalAlgebra E) (r₀ : G → BlockMatrix₃ m A.R), maximalIdeal A.R ^ 2 = ⊥ → lam A = ⊥ →
    Nat.card A.R = Nat.card (rs E).range ^ 2 → IsContinuousLift D.pol D.L D.a D.R' (Gal D.F) A r₀ →
    let S := {p : Gal D.F → BlockMatrix₃ m A.R |
      IsContinuousLift D.pol D.L D.a D.R' (Gal D.F) A (fun g => if hg : g ∈ Gal D.F then p ⟨g, hg⟩ else 1) ∧
      ∀ P : Ideal Zb, P.IsMaximal → GreenbergWilesCohomology.Out D.F D.T P → ∀ g : Gal D.F, (g : G) ∈ Ine P → p g = r₀ g}
    S.Finite ∧ S.ncard ≤ Nat.card (rs E).range ^ h

end FramedDeformation.GeneratorBoundStatements
end
end
section

open scoped Matrix Classical Pointwise
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing PolarisedDeformation IsLocalRing NumberField

noncomputable section
namespace FramedDeformation.GeneratorBoundProof

variable {l : ℕ} [Fact l.Prime] {E : Cf l} {m q k : ℕ}

theorem agree (hTau : GeneratorBoundStatements.Tau) (hIne : GeneratorBoundStatements.LiftsAgreeOnInertia) (hCj : GeneratorBoundStatements.Conj) {D : GlobalLiftingData l E m}
    {ex : Fin k → ℕ} {Q : TaylorWilesPrimes q} {n : ℕ} {A : CompleteNoetherianLocalAlgebra E} (hD : D.Ok) (hQ : Q.Ok l n D.F D.L D.T)
    (h2 : maximalIdeal A.R ^ 2 = ⊥) (hl : lam A = ⊥) {r r' : G → BlockMatrix₃ m A.R}
    {α α' : FramedPlace D.F D.T → BlockMatrix₃ m A.R} {η : Fin q → Fin k → A.R} (hp : GlobalPatchedRing.IsFramedLift D ex Q A r α η)
    (hp' : GlobalPatchedRing.IsFramedLift D ex Q A r' α' η) :
    ∀ P : Ideal Zb, P.IsMaximal → GreenbergWilesCohomology.Out D.F D.T P → ∀ g ∈ Ine P ⊓ Gal D.F, r g = r' g := by
  intro P hP hO g hg
  by_cases hs : ∃ i, Same D.F (Q.P i) P
  · obtain ⟨i, σ, hσ, rfl⟩ := hs
    have hτ := hTau l E m q k n D ex Q A r r' α α' η hD hQ h2 hp hp' i
    have hI := hIne l E m D A r r' (Q.P i) (Q.τ i) hD h2 hl hp.lift hp'.lift (hQ.max i) (hQ.out i)
      (hQ.tame i) hτ
    exact hCj l E m D A r r' (Q.P i) h2 hp.lift hp'.lift
      (fun g hg => hD.unr _ (hQ.max i) (hQ.out i) (fun j => j.elim0) g hg) hI σ hσ g hg
  · simp only [not_exists] at hs
    rw [hp.unr P hP hO hs g hg, hp'.unr P hP hO hs g hg]

theorem framedTangentLiftBound_of_liftsAgreeOnInertia (hTau : GeneratorBoundStatements.Tau) (hIne : GeneratorBoundStatements.LiftsAgreeOnInertia) (hCj : GeneratorBoundStatements.Conj) (hCnt : GeneratorBoundStatements.Cnt) :
    UniversalLiftStatements.FramedTangentLiftBound := by
  intro l _ E m q k D ex hD
  obtain ⟨h₀, hc⟩ := hCnt l E m D hD
  haveI : FiniteDimensional ℚ D.F := hD.cm.tr.1
  haveI : NumberField D.F := {}
  refine ⟨2 * (Nat.card (FramedPlace D.F D.T) * ((m + m) * (m + m)) + q * k) + h₀, ?_⟩
  intro n Q hQ A h2 hl hcard S
  haveI : Finite (rs E).range := (oEx l E hD.fd).1
  have hF0 : Nat.card (rs E).range ≠ 0 := Nat.card_ne_zero.2 ⟨inferInstance, inferInstance⟩
  haveI : Finite A.R := Nat.finite_of_card_ne_zero (by rw [hcard]; exact pow_ne_zero _ hF0)
  have fib : ∀ y : (FramedPlace D.F D.T → BlockMatrix₃ m A.R) × (Fin q → Fin k → A.R),
      {p | p ∈ S ∧ p.2 = y}.Finite ∧ {p | p ∈ S ∧ p.2 = y}.ncard ≤ Nat.card (rs E).range ^ h₀ := by
    intro y
    by_cases hne : ∃ p₀ ∈ S, p₀.2 = y
    · obtain ⟨p₀, hp₀, e₀⟩ := hne
      obtain ⟨hfin, hle⟩ := hc A _ h2 hl hcard hp₀.lift
      have hsub : {p | p ∈ S ∧ p.2 = y} ⊆ (fun x => (x, y)) '' {p : Gal D.F → BlockMatrix₃ m A.R |
          IsContinuousLift D.pol D.L D.a D.R' (Gal D.F) A (fun g => if hg : g ∈ Gal D.F then p ⟨g, hg⟩ else 1) ∧
          ∀ P : Ideal Zb, P.IsMaximal → GreenbergWilesCohomology.Out D.F D.T P → ∀ g : Gal D.F, (g : G) ∈ Ine P →
            p g = (fun g => if hg : g ∈ Gal D.F then p₀.1 ⟨g, hg⟩ else 1) g} := by
        rintro p ⟨hp, e⟩
        refine ⟨p.1, ⟨hp.lift, fun P hP hO g hg => ?_⟩, ?_⟩
        · have hp' : GlobalPatchedRing.IsFramedLift D ex Q A (fun g => if hg : g ∈ Gal D.F then p₀.1 ⟨g, hg⟩ else 1) p₀.2.1 p.2.2 := by rw [e, ← e₀]; exact hp₀
          have := agree hTau hIne hCj hD hQ h2 hl hp hp' P hP hO g ⟨hg, g.2⟩
          simpa [dif_pos g.2] using this
        · rw [← e]
      refine ⟨(hfin.image _).subset hsub, (Set.ncard_le_ncard hsub (hfin.image _)).trans
        ((Set.ncard_image_le hfin).trans hle)⟩
    · have : {p | p ∈ S ∧ p.2 = y} = ∅ := by
        ext p; simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_and]
        exact fun hp e => hne ⟨p, hp, e⟩
      rw [this]; exact ⟨Set.finite_empty, by simp⟩
  have hSU : S = ⋃ y, {p | p ∈ S ∧ p.2 = y} := by
    ext p; simp
  have hSf : S.Finite := by rw [hSU]; exact Set.finite_iUnion fun y => (fib y).1
  refine ⟨hSf, ?_⟩
  have exists_place_above₆ : ∀ y ∈ hSf.toFinset.image Prod.snd,
      (hSf.toFinset.filter fun x => x.2 = y).card ≤ Nat.card (rs E).range ^ h₀ := by
    intro y _
    rw [← Set.ncard_coe_finset]
    convert (fib y).2 using 2
    ext p; simp
  have h1 := Finset.card_le_mul_card_image hSf.toFinset _ exists_place_above₆
  haveI := Fintype.ofFinite ((FramedPlace D.F D.T → BlockMatrix₃ m A.R) × (Fin q → Fin k → A.R))
  have h3 : (hSf.toFinset.image Prod.snd).card ≤
      Nat.card ((FramedPlace D.F D.T → BlockMatrix₃ m A.R) × (Fin q → Fin k → A.R)) := by
    rw [Nat.card_eq_fintype_card]; exact Finset.card_le_univ _
  have hM : Nat.card (BlockMatrix₃ m A.R) = Nat.card A.R ^ ((m + m) * (m + m)) := by
    show Nat.card (Fin m ⊕ Fin m → Fin m ⊕ Fin m → A.R) = _
    rw [Nat.card_fun, Nat.card_fun, Nat.card_sum, Nat.card_fin, ← pow_mul, mul_comm]
  have hY : Nat.card ((FramedPlace D.F D.T → BlockMatrix₃ m A.R) × (Fin q → Fin k → A.R)) =
      Nat.card (rs E).range ^ (2 * (Nat.card (FramedPlace D.F D.T) * ((m + m) * (m + m)) + q * k)) := by
    rw [Nat.card_prod, Nat.card_fun, Nat.card_fun, Nat.card_fun, Nat.card_fin, Nat.card_fin, hM, hcard]
    ring
  rw [Set.ncard_eq_toFinset_card S hSf, pow_add, mul_comm (Nat.card (rs E).range ^ _)]
  exact h1.trans (Nat.mul_le_mul_left _ (h3.trans hY.le))

end FramedDeformation.GeneratorBoundProof
end
end
section

open scoped Matrix Classical Pointwise
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing PolarisedDeformation IsLocalRing NumberField

noncomputable section
namespace FramedDeformation.TameGeneratorCongruence

theorem pow_cong {A n : Type} [CommRing A] [Fintype n] [DecidableEq n] (I : Ideal A) (X X' : Matrix n n A)
    (h : ∀ i j, X i j - X' i j ∈ I) (e : ℕ) : ∀ i j, (X ^ e) i j - (X' ^ e) i j ∈ I := by
  have hm : X.map (Ideal.Quotient.mk I) = X'.map (Ideal.Quotient.mk I) := by
    ext i j; exact Ideal.Quotient.eq.2 (h i j)
  intro i j
  rw [← Ideal.Quotient.eq]
  have := congrArg (fun M => M ^ e) hm
  simp only [← Matrix.map_pow] at this
  exact congrFun (congrFun this i) j

theorem sq0 {A : Type} [CommRing A] [IsLocalRing A] (h2 : maximalIdeal A ^ 2 = ⊥) {x y : A}
    (hx : x ∈ maximalIdeal A) (hy : y ∈ maximalIdeal A) : x * y = 0 := by
  have : x * y ∈ maximalIdeal A ^ 2 := by rw [pow_two]; exact Ideal.mul_mem_mul hx hy
  rw [h2] at this; exact (Submodule.mem_bot _).1 this

variable {l : ℕ} [Fact l.Prime] {E : Cf l} {m : ℕ}

theorem cong {pol : Prop} {L : Fld} {a : G → OE E} {R' : G → BlockMatrix₃ m (OE E)} {H : Subgroup G} {A : CompleteNoetherianLocalAlgebra E}
    {r r' : G → BlockMatrix₃ m A.R} (h : IsContinuousLift pol L a R' H A r) (h' : IsContinuousLift pol L a R' H A r') {g : G} (hg : g ∈ H) :
    ∀ i j, r g i j - r' g i j ∈ maximalIdeal A.R := fun i j => by
  have := Ideal.sub_mem _ (h.red g hg i j) (h'.red g hg i j)
  rwa [sub_sub_sub_cancel_right] at this

theorem diag_form {A : Type} [CommRing A] (M : BlockMatrix₃ m A) (h : M.toBlocks₁₂ = 0 ∧ M.toBlocks₂₁ = 0) :
    M = Matrix.fromBlocks M.toBlocks₁₁ 0 0 M.toBlocks₂₂ := by
  conv_lhs => rw [← Matrix.fromBlocks_toBlocks M, h.1, h.2]

theorem orth_diag {A : Type} [CommRing A] (X Y : Matrix (Fin m) (Fin m) A) (c : A)
    (h : Matrix.fromBlocks X 0 0 Y * SplitSymmetricForm m A * (Matrix.fromBlocks X 0 0 Y)ᵀ = c • SplitSymmetricForm m A) :
    X * Yᵀ = c • 1 := by
  have := congrArg Matrix.toBlocks₁₂ h
  simpa [SplitSymmetricForm, Matrix.fromBlocks_transpose, Matrix.fromBlocks_multiply, Matrix.fromBlocks_smul] using this

theorem inv_diag {A : Type} [CommRing A] (X Y X' Y' : Matrix (Fin m) (Fin m) A)
    (h : Matrix.fromBlocks X 0 0 Y * Matrix.fromBlocks X' 0 0 Y' = 1) : X' * X = 1 := by
  have := congrArg Matrix.toBlocks₁₁ h
  rw [← Matrix.fromBlocks_one] at this
  simp only [Matrix.fromBlocks_multiply, Matrix.toBlocks_fromBlocks₁₁] at this
  simp only [Matrix.mul_zero, add_zero] at this
  exact mul_eq_one_comm.1 this

theorem tau_holds : GeneratorBoundStatements.Tau := by
  intro l _ E m q k n D ex Q A r r' α α' η hD hQ h2 hp hp' i
  have hτ := (hQ.tame i).1
  have hτF : Q.τ i ∈ Gal D.F := (Subgroup.mem_inf.1 hτ).2
  have hτL : Q.τ i ∈ Gal D.L := hD.cm.unr _ (hQ.max i) hτ
  have hφ : Q.φ i ∈ Gal D.F := (hQ.frob i).1
  have b11 : (r (Q.τ i)).toBlocks₁₁ = (r' (Q.τ i)).toBlocks₁₁ := by
    rw [(hp.tw i).1, (hp'.tw i).1]
    congr 1
    refine Finset.sum_congr rfl fun b _ => ?_
    ext x y
    have hc := pow_cong (maximalIdeal A.R) _ _
      (fun x y => cong hp.lift hp'.lift hφ (Sum.inl x) (Sum.inl y)) (ex b) x y
    simp only [Matrix.smul_apply, smul_eq_mul]
    rw [← sub_eq_zero, ← mul_sub]
    exact sq0 h2 (hp.eta i b) hc
  have hev := hp.lift.gh.ev _ hτF hτL
  have hev' := hp'.lift.gh.ev _ hτF hτL
  have b22 : (r (Q.τ i)).toBlocks₂₂ = (r' (Q.τ i)).toBlocks₂₂ := by
    by_cases polarization_condition : D.pol
    · have o := hp.lift.gh.orth polarization_condition _ hτF
      have o' := hp'.lift.gh.orth polarization_condition _ hτF
      rw [diag_form _ hev] at o
      rw [diag_form _ hev'] at o'
      have e := orth_diag _ _ _ o
      have e' := orth_diag _ _ _ o'
      rw [← b11, ← e] at e'
      have hinv : Q.τ i * (Q.τ i)⁻¹ = 1 := mul_inv_cancel _
      have hi := hp.lift.gh.hom _ hτF _ (inv_mem hτF)
      rw [hinv, hp.lift.gh.one, diag_form _ hev,
        diag_form _ (hp.lift.gh.ev _ (inv_mem hτF) (inv_mem hτL))] at hi
      have hX := inv_diag _ _ _ _ hi.symm
      have : ((r (Q.τ i)).toBlocks₂₂)ᵀ = ((r' (Q.τ i)).toBlocks₂₂)ᵀ := by
        have := congrArg (fun M => (r (Q.τ i)⁻¹).toBlocks₁₁ * M) e'
        simpa only [← Matrix.mul_assoc, hX, Matrix.one_mul] using this.symm
      exact Matrix.transpose_inj.1 this
    · rw [(hp.tw i).2 polarization_condition, (hp'.tw i).2 polarization_condition]
  rw [diag_form _ hev, diag_form _ hev', b11, b22]

end FramedDeformation.TameGeneratorCongruence
end
end
section

open scoped Matrix Classical Pointwise
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing PolarisedDeformation IsLocalRing NumberField

noncomputable section
namespace FramedDeformation.LiftConjugationAgreement

theorem mulZ {A ι : Type} [CommRing A] [IsLocalRing A] [Fintype ι] (h2 : maximalIdeal A ^ 2 = ⊥)
    {Y X : Matrix ι ι A} (hY : ∀ i j, Y i j ∈ maximalIdeal A) (hX : ∀ i j, X i j ∈ maximalIdeal A) :
    Y * X = 0 := by
  ext i j
  rw [Matrix.mul_apply]
  exact Finset.sum_eq_zero fun x _ => TameGeneratorCongruence.sq0 h2 (hY i x) (hX x j)

theorem conj_holds : GeneratorBoundStatements.Conj := by
  intro l _ E m D A r r' P h2 hr hr' hR hI σ hσ g hg
  obtain ⟨hgI, hgF⟩ := Subgroup.mem_inf.1 hg
  have hhI : σ⁻¹ * g * σ ∈ Ine P := by
    intro x
    have : g • σ • x - σ • x ∈ σ • P := hgI (σ • x)
    rw [Ideal.mem_pointwise_smul_iff_inv_smul_mem] at this
    show _ ∈ P
    simpa only [mul_smul, smul_sub, inv_smul_smul] using this
  have hhF : σ⁻¹ * g * σ ∈ Gal D.F := mul_mem (mul_mem (inv_mem hσ) hgF) hσ
  have hge : g = σ * (σ⁻¹ * g * σ) * σ⁻¹ := by group
  have ex : ∀ s : G → BlockMatrix₃ m A.R, IsContinuousLift D.pol D.L D.a D.R' (Gal D.F) A s →
      s g = s σ * s (σ⁻¹ * g * σ) * s σ⁻¹ := fun s hs => by
    rw [hge, hs.gh.hom _ (mul_mem hσ hhF) _ (inv_mem hσ), hs.gh.hom _ hσ _ hhF]
    congr 2 <;> group
  have inv : ∀ s : G → BlockMatrix₃ m A.R, IsContinuousLift D.pol D.L D.a D.R' (Gal D.F) A s → s σ * s σ⁻¹ = 1 :=
    fun s hs => by rw [← hs.gh.hom _ hσ _ (inv_mem hσ), mul_inv_cancel, hs.gh.one]
  rw [ex r hr, ex r' hr', ← hI _ ⟨hhI, hhF⟩]
  obtain ⟨X, hXd⟩ : ∃ X : BlockMatrix₃ m A.R, r (σ⁻¹ * g * σ) = 1 + X := ⟨r (σ⁻¹ * g * σ) - 1, by abel⟩
  have hX : ∀ i j, X i j ∈ maximalIdeal A.R := fun i j => by
    have := hr.red _ hhF i j
    rw [hR _ ⟨hhI, hhF⟩, hXd] at this
    simp only [Matrix.add_apply] at this
    rw [Matrix.one_apply, Matrix.one_apply] at this
    split_ifs at this <;> simpa using this
  have hc := TameGeneratorCongruence.cong hr hr' hσ
  have hc' := TameGeneratorCongruence.cong hr hr' (inv_mem hσ)
  have e1 : r σ * X = r' σ * X := by
    rw [← sub_eq_zero, ← Matrix.sub_mul]; exact mulZ h2 (fun i j => by simpa using hc i j) hX
  have e2 : X * r σ⁻¹ = X * r' σ⁻¹ := by
    rw [← sub_eq_zero, ← Matrix.mul_sub]; exact mulZ h2 hX (fun i j => by simpa using hc' i j)
  rw [hXd, Matrix.mul_add, Matrix.add_mul, Matrix.mul_one, Matrix.mul_add, Matrix.add_mul, Matrix.mul_one,
    inv r hr, inv r' hr', e1, Matrix.mul_assoc, Matrix.mul_assoc, e2]

end FramedDeformation.LiftConjugationAgreement
end
end
section

open scoped Matrix Classical Pointwise
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing PolarisedDeformation IsLocalRing NumberField

noncomputable section
namespace FramedDeformation.InertiaAgreementProof

theorem pow_one_add {M : Type} [Ring M] (X : M) (hX : X * X = 0) (n : ℕ) : (1 + X) ^ n = 1 + n • X := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ, ih, add_mul, one_mul, mul_add, mul_one, smul_mul_assoc, hX, smul_zero, add_zero,
      succ_nsmul]
    abel

variable {l : ℕ} [Fact l.Prime] {E : Cf l} {m : ℕ}

theorem l_zero {A : CompleteNoetherianLocalAlgebra E} (hl : lam A = ⊥) : (l : A.R) = 0 := by
  have : algebraMap (OE E) A.R (l : OE E) ∈ lam A :=
    Ideal.subset_span ⟨l, by simpa using LocalLiftingRing.norm_l (l := l), rfl⟩
  rw [hl] at this; simpa using this

def liftUnit {pol : Prop} {L : Fld} {a : G → OE E} {R' : G → BlockMatrix₃ m (OE E)} {H : Subgroup G} {A : CompleteNoetherianLocalAlgebra E}
    {r : G → BlockMatrix₃ m A.R} (hr : IsContinuousLift pol L a R' H A r) (g : G) (hg : g ∈ H) : (BlockMatrix₃ m A.R)ˣ where
  val := r g
  inv := r g⁻¹
  val_inv := by rw [← hr.gh.hom _ hg _ (inv_mem hg), mul_inv_cancel, hr.gh.one]
  inv_val := by rw [← hr.gh.hom _ (inv_mem hg) _ hg, inv_mul_cancel, hr.gh.one]

theorem ineq_holds : GeneratorBoundStatements.LiftsAgreeOnInertia := by
  intro l _ E m D A r r' P τ hD h2 hl hr hr' hP hO hT hτ
  let f : G → (BlockMatrix₃ m A.R)ˣ × (BlockMatrix₃ m A.R)ˣ := fun g =>
    if hg : g ∈ Gal D.F then (liftUnit hr g hg, liftUnit hr' g hg) else 1
  have fv : ∀ g (hg : g ∈ Gal D.F), f g = (liftUnit hr g hg, liftUnit hr' g hg) := fun g hg => dif_pos hg
  have hsm : LocalLiftingRing.Sm (Ine P ⊓ Gal D.F) f := by
    obtain ⟨N, hN, hNr⟩ := hr.cont 2
    obtain ⟨N', hN', hNr'⟩ := hr'.cont 2
    haveI := hN; haveI := hN'
    refine ⟨N ⊔ N', inferInstance, fun g hg hgN => ?_⟩
    have hg' := (Subgroup.mem_inf.1 hg).2
    obtain ⟨h1, h1'⟩ := mem_Gal_sup.1 hgN
    rw [fv _ hg']
    have e : ∀ s : BlockMatrix₃ m A.R, (∀ i j, (s - 1) i j ∈ maximalIdeal A.R ^ 2) → s = 1 := fun s hs => by
      ext i j; have := hs i j; rw [h2] at this; exact sub_eq_zero.1 ((Submodule.mem_bot _).1 this)
    exact Prod.ext (Units.ext (e _ (hNr g hg' h1))) (Units.ext (e _ (hNr' g hg' h1')))
  have key : ∀ s : G → BlockMatrix₃ m A.R, IsContinuousLift D.pol D.L D.a D.R' (Gal D.F) A s → ∀ g ∈ Ine P ⊓ Gal D.F,
      s g ^ l = 1 := fun s hs g hg => by
    obtain ⟨X, hXd⟩ : ∃ X : BlockMatrix₃ m A.R, s g = 1 + X := ⟨s g - 1, by abel⟩
    have hX : ∀ i j, X i j ∈ maximalIdeal A.R := fun i j => by
      have := hs.red _ (Subgroup.mem_inf.1 hg).2 i j
      rw [hD.unr P hP hO (fun j => j.elim0) g hg, hXd] at this
      simp only [Matrix.add_apply] at this
      rw [Matrix.one_apply, Matrix.one_apply] at this
      split_ifs at this <;> simpa using this
    rw [hXd, pow_one_add X (LiftConjugationAgreement.mulZ h2 hX hX)]
    have : l • X = 0 := by ext i j; simp [l_zero hl]
    rw [this, add_zero]
  have htor : ∀ g ∈ Ine P ⊓ Gal D.F, ∃ a : ℕ, f g ^ l ^ a = 1 := fun g hg => by
    refine ⟨1, ?_⟩
    rw [pow_one, fv _ (Subgroup.mem_inf.1 hg).2]
    refine Prod.ext (Units.ext ?_) (Units.ext ?_)
    · simp only [Prod.pow_fst, Units.val_pow_eq_pow_val, Prod.fst_one, Units.val_one]
      exact key r hr g hg
    · simp only [Prod.pow_snd, Units.val_pow_eq_pow_val, Prod.snd_one, Units.val_one]
      exact key r' hr' g hg
  intro g hg
  have hτF := (Subgroup.mem_inf.1 hT.1).2
  have hg' := (Subgroup.mem_inf.1 hg).2
  obtain ⟨z, hz⟩ := Subgroup.mem_zpowers_iff.1 (hT.2 _ f (fun a ha b hb => by
    have ha' := (Subgroup.mem_inf.1 ha).2
    have hb' := (Subgroup.mem_inf.1 hb).2
    rw [fv _ (mul_mem ha' hb'), fv _ ha', fv _ hb']
    exact Prod.ext (Units.ext (hr.gh.hom _ ha' _ hb')) (Units.ext (hr'.gh.hom _ ha' _ hb')))
    hsm htor g hg)
  rw [fv _ hg', fv _ hτF] at hz
  have e : liftUnit hr τ hτF = liftUnit hr' τ hτF := Units.ext hτ
  have h1 := congrArg (MonoidHom.fst _ _) hz
  have h1' := congrArg (MonoidHom.snd _ _) hz
  rw [map_zpow] at h1 h1'
  simp only [MonoidHom.coe_fst, MonoidHom.coe_snd] at h1 h1'
  rw [e] at h1
  exact congrArg Units.val (h1.symm.trans h1')

end FramedDeformation.InertiaAgreementProof
end
end
section

open scoped Matrix Classical Pointwise
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing PolarisedDeformation IsLocalRing NumberField

noncomputable section
namespace FramedDeformation.GeneratorBoundStatements

theorem basisEx (l : ℕ) [Fact l.Prime] (M : Type) [AddCommGroup M] [Finite M] (hM : ∀ x : M, l • x = 0) :
    ∃ e : ℕ, Nonempty (M ≃+ (Fin e → ZMod l)) ∧ Nat.card M = l ^ e := by
  have k : ∀ [Module (ZMod l) M], ∃ e : ℕ, Nonempty (M ≃+ (Fin e → ZMod l)) ∧ Nat.card M = l ^ e := by
    intro _
    have : Module.Finite (ZMod l) M := .of_finite
    exact ⟨_, ⟨(Module.finBasis (ZMod l) M).equivFun.toAddEquiv⟩, by
      rw [Module.natCard_eq_pow_finrank (K := ZMod l), Nat.card_zmod]⟩
  exact @k (AddCommGroup.zmodModule hM)

theorem homCnt_holds : HomCnt := fun l _ K B hK => by
  have fin1 := GreenbergWilesCohomology.finHom K B (ZMod l) hK
  set S1 := {f : Gal K → ZMod l | (∀ g h, f (g * h) = f g + f h) ∧
    (∃ N : Fld, FiniteDimensional ℚ N ∧ ∀ g : Gal K, (g : G) ∈ Gal N → f g = 0) ∧
    ∀ P : Ideal Zb, P.IsMaximal → AutomorphyLiftingStatement.Off B P → ∀ g : Gal K, (g : G) ∈ Ine P → f g = 0} with hS1
  refine ⟨S1.ncard, fun M _ _ hM => ?_⟩
  intro S
  obtain ⟨e, ⟨b⟩, h2⟩ := basisEx l M hM
  have : Finite S1 := fin1
  let Φ : S → (Fin e → S1) := fun f i => ⟨fun g => b (f.1 g) i,
    fun g h => by simp [f.2.1], f.2.2.1.imp fun N hN => ⟨hN.1, fun g hg => by simp [hN.2 g hg]⟩,
    fun P hP ho g hg => by simp [f.2.2.2 P hP ho g hg]⟩
  have inj : Function.Injective Φ := fun f f' e => Subtype.ext (funext fun g => b.injective
    (funext fun i => congrFun (congrArg Subtype.val (congrFun e i)) g))
  have : Finite S := .of_injective Φ inj
  refine ⟨Set.toFinite _, ?_⟩
  have h1 := Nat.card_le_card_of_injective Φ inj
  rw [Nat.card_fun, Nat.card_eq_fintype_card (α := Fin _), Fintype.card_fin] at h1
  rw [h2, ← pow_mul, mul_comm, pow_mul]
  refine h1.trans (Nat.pow_le_pow_left ?_ _)
  exact (Nat.lt_pow_self (Fact.out : l.Prime).one_lt).le

theorem sq0 {A κ : Type} [CommRing A] [IsLocalRing A] [Fintype κ] (h : maximalIdeal A ^ 2 = ⊥)
    {X Y : Matrix κ κ A} (hX : ∀ i j, X i j ∈ maximalIdeal A) (hY : ∀ i j, Y i j ∈ maximalIdeal A) : X * Y = 0 := by
  ext i j
  rw [Matrix.mul_apply]
  refine Finset.sum_eq_zero fun k _ => ?_
  have := Ideal.mul_mem_mul (hX i k) (hY k j)
  rwa [← pow_two, h] at this

theorem cnt_holds : Cnt := fun l _ E m D hD => by
  have fF := hD.cm.tr.1
  obtain ⟨N, hN, hR⟩ := hD.lift.cont (1 / 2) (by norm_num)
  let K : Fld := N ⊔ D.F
  have fK : FiniteDimensional ℚ K := inferInstance
  have hKF : D.F ≤ K := le_sup_right
  have hle : Gal K ≤ Gal D.F := Gal_anti hKF
  obtain ⟨B, hB⟩ : ∃ B : Finset ℕ, ∀ P : Ideal Zb, AutomorphyLiftingStatement.Off B P → GreenbergWilesCohomology.Out D.F D.T P :=
    PolarisedDeformation.GreenbergWilesCohomology.U.ex_B D.F D.T hD.reps.1
  obtain ⟨h₀, H0⟩ := homCnt_holds l K B fK
  obtain ⟨hn, hn0⟩ := relfinrank_eq hKF
  let Q := Gal D.F ⧸ (Gal K).subgroupOf (Gal D.F)
  have fQ : Finite Q := Nat.finite_of_card_ne_zero (by rw [hn] at hn0; exact hn0)
  refine ⟨2 * ((m + m) * (m + m)) * (h₀ + Nat.card Q), fun A r₀ h2 hl hc h0 => ?_⟩
  intro S
  have fk : Finite (rs E).range := (LocalLiftingRing.oEx l E hD.fd).1
  have fA : Finite A.R := Nat.finite_of_card_ne_zero (by rw [hc]; exact pow_ne_zero _ Nat.card_pos.ne')
  have sm : ∀ o : OE E, ‖(o : Ql l)‖ < 1 → algebraMap _ A.R o = 0 := fun o ho => by
    rw [← Ideal.mem_bot, ← hl]; exact Ideal.subset_span ⟨o, ho, rfl⟩
  have l0 : ∀ x : BlockMatrix₃ m A.R, l • x = 0 := fun x => by
    have : (l : A.R) = 0 := by simpa using sm _ norm_natCast_coefficientRing_lt_one
    rw [← Nat.cast_smul_eq_nsmul A.R, this, zero_smul]
  obtain ⟨f0, c0⟩ := H0 (BlockMatrix₃ m A.R) l0
  set S0 := {f : Gal K → BlockMatrix₃ m A.R | (∀ g h, f (g * h) = f g + f h) ∧
    (∃ N : Fld, FiniteDimensional ℚ N ∧ ∀ g : Gal K, (g : G) ∈ Gal N → f g = 0) ∧
    ∀ P : Ideal Zb, P.IsMaximal → AutomorphyLiftingStatement.Off B P → ∀ g : Gal K, (g : G) ∈ Ine P → f g = 0} with hS0
  have add : ∀ r : G → BlockMatrix₃ m A.R, IsContinuousLift D.pol D.L D.a D.R' (Gal D.F) A r →
      (∀ g h : Gal K, r (g * h) - 1 = (r g - 1) + (r h - 1)) ∧
      ∃ N : Fld, FiniteDimensional ℚ N ∧ ∀ g ∈ Gal D.F, g ∈ Gal N → r g = 1 := fun r hr => by
    have mem : ∀ g : Gal K, ∀ i j, (r g - 1) i j ∈ maximalIdeal A.R := fun g i j => by
      have a1 := hr.red g (hle g.2) i j
      have a2 := sm _ ((hR g (hle g.2) (Gal_anti le_sup_left g.2) i j).trans_lt (by norm_num))
      rw [Matrix.sub_apply, map_sub, sub_eq_zero] at a2
      rw [a2] at a1
      simpa [Matrix.one_apply, apply_ite (algebraMap (OE E) A.R)] using a1
    refine ⟨fun g h => ?_, (hr.cont 2).imp fun N hN => ⟨hN.1, fun g hg hgN => sub_eq_zero.1 ?_⟩⟩
    · have := sq0 h2 (mem g) (mem h)
      rw [hr.gh.hom _ (hle g.2) _ (hle h.2), ← sub_eq_zero, ← this]
      noncomm_ring
    · ext i j
      simpa [h2] using hN.2 g hg hgN i j
  let ex : (Gal D.F → BlockMatrix₃ m A.R) → G → BlockMatrix₃ m A.R := fun p g => if hg : g ∈ Gal D.F then p ⟨g, hg⟩ else 1
  have hex : ∀ p (g : Gal D.F), ex p g = p g := fun p g => dif_pos g.2
  let Φ : S → S0 × (Q → BlockMatrix₃ m A.R) := fun p => (⟨fun g => (ex p.1 g - 1) - (r₀ g - 1), fun g h => by
      have a1 : ex p.1 (g * h) - 1 = ex p.1 g - 1 + (ex p.1 h - 1) := (add _ p.2.1).1 g h
      change ex p.1 (g * h) - 1 - (r₀ (g * h) - 1) = ex p.1 g - 1 - (r₀ g - 1) + (ex p.1 h - 1 - (r₀ h - 1))
      rw [a1, (add _ h0).1]; abel, by
      obtain ⟨N1, f1, k1⟩ := (add _ p.2.1).2
      obtain ⟨N2, f2, k2⟩ := (add _ h0).2
      refine ⟨N1 ⊔ N2, inferInstance, fun g hg => ?_⟩
      change ex p.1 g - 1 - (r₀ g - 1) = 0
      rw [show ex p.1 g = 1 from k1 g (hle g.2) (Gal_anti le_sup_left hg), k2 g (hle g.2) (Gal_anti le_sup_right hg),
        sub_self], fun P hP ho g hg => by
      change ex p.1 g - 1 - (r₀ g - 1) = 0
      rw [hex p.1 ⟨g, hle g.2⟩, p.2.2 P hP (hB P ho) ⟨g, hle g.2⟩ hg, sub_self]⟩, fun c => p.1 c.out)
  have inj : Function.Injective Φ := fun p p' e => Subtype.ext (funext fun g => by
    have hq : (QuotientGroup.mk g : Q).out⁻¹ * g ∈ (Gal K).subgroupOf (Gal D.F) :=
      QuotientGroup.eq.1 (QuotientGroup.out_eq' _)
    have e1 : p.1 (QuotientGroup.mk g : Q).out = p'.1 (QuotientGroup.mk g : Q).out :=
      congrFun (congrArg Prod.snd e) _
    have e2 := congrFun (congrArg (fun x => x.1.1) e) ⟨_, Subgroup.mem_subgroupOf.1 hq⟩
    have e3 : ex p.1 ((QuotientGroup.mk g : Q).out⁻¹ * g : Gal D.F) =
        ex p'.1 ((QuotientGroup.mk g : Q).out⁻¹ * g : Gal D.F) := sub_left_injective (sub_left_injective e2)
    have k : ∀ p : S, p.1 g = p.1 (QuotientGroup.mk g : Q).out *
        ex p.1 ((QuotientGroup.mk g : Q).out⁻¹ * g : Gal D.F) := fun p => by
      have := p.2.1.gh.hom _ (QuotientGroup.mk g : Q).out.2 _ ((QuotientGroup.mk g : Q).out⁻¹ * g).2
      rw [← Subgroup.coe_mul, mul_inv_cancel_left] at this
      rw [← hex p.1 g, ← hex p.1 (QuotientGroup.mk g : Q).out]; exact this
    rw [k p, k p', e1, e3])
  have : Finite S0 := f0
  have : Finite S := .of_injective Φ inj
  refine ⟨Set.toFinite _, (Nat.card_le_card_of_injective Φ inj).trans ?_⟩
  have cM : Nat.card (BlockMatrix₃ m A.R) = Nat.card (rs E).range ^ (2 * ((m + m) * (m + m))) := by
    change Nat.card (Fin m ⊕ Fin m → Fin m ⊕ Fin m → A.R) = _
    rw [Nat.card_fun, Nat.card_fun, hc, ← pow_mul, ← pow_mul]
    simp
  rw [Nat.card_prod, Nat.card_fun, pow_mul, ← cM, pow_add]
  exact Nat.mul_le_mul_right _ c0
end FramedDeformation.GeneratorBoundStatements
end
end
section

namespace FramedDeformation.GeneratorBoundStatements

theorem tau_holds : Tau := TameGeneratorCongruence.tau_holds
theorem liftsAgreeOnInertia_holds : LiftsAgreeOnInertia := InertiaAgreementProof.ineq_holds
theorem conj_holds : Conj := LiftConjugationAgreement.conj_holds

end FramedDeformation.GeneratorBoundStatements

theorem FramedDeformation.UniversalLiftStatements.framedTangentLiftBound_holds : FramedDeformation.UniversalLiftStatements.FramedTangentLiftBound :=
  FramedDeformation.GeneratorBoundProof.framedTangentLiftBound_of_liftsAgreeOnInertia FramedDeformation.GeneratorBoundStatements.tau_holds FramedDeformation.GeneratorBoundStatements.liftsAgreeOnInertia_holds FramedDeformation.GeneratorBoundStatements.conj_holds FramedDeformation.GeneratorBoundStatements.cnt_holds

end
section

theorem FramedDeformation.GlobalPatchedRing.existsUniversalFramedLift_holds (h : FramedDeformation.T.Repr) : FramedDeformation.GlobalPatchedRing.ExistsUniversalFramedLift :=
  FramedDeformation.UniversalLiftExistence.existsUniversalFramedLift_of h FramedDeformation.FramedLiftClassifyingMap.cls_holds FramedDeformation.FramedLiftCoordGeneration.gen_holds FramedDeformation.FramedLiftBasePoint.seed_holds FramedDeformation.UniversalLiftStatements.framedTangentLiftBound_holds

end
section

open scoped Matrix Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing PolarisedDeformation IsLocalRing Polynomial Matrix

noncomputable section
namespace FramedDeformation.PseudoRepRealisationStatements

def gx {K Δ : Type} [CommRing K] [Group Δ] {m : ℕ} (T : Δ → K) (h : Δ) (q : K[X]) (γ γ' : Fin m → Δ)
    (g : Δ) : Matrix (Fin m) (Fin m) K :=
  Matrix.of fun j i => ∑ k ∈ Finset.range m, q.coeff k * T (γ' j * g * γ i * h ^ k)
def gt {K Δ : Type} [CommRing K] [Group Δ] {m : ℕ} (t : Δ → Matrix (Fin m) (Fin m) K) (h : Δ) (q : K[X])
    (γ γ' : Fin m → Δ) (g : Δ) : Matrix (Fin m) (Fin m) K :=
  gx (fun δ => (t δ).trace) h q γ γ' g
def vm {K Δ : Type} [CommRing K] {m : ℕ} (t : Δ → Matrix (Fin m) (Fin m) K) (γ : Fin m → Δ)
    (y : Fin m → K) : Matrix (Fin m) (Fin m) K := Matrix.of fun a i => (t (γ i) *ᵥ y) a

def PtZero : Prop := ∀ (l : ℕ) [Fact l.Prime] (E : Cf l) (B : CompleteNoetherianLocalAlgebra E) (_z : OPt B) (g b : B.R),
  FiniteDimensional ℚ_[l] E → IsDomain B.R → g ≠ 0 → (∀ w : Pt B, w g ≠ 0 → w b = 0) → b = 0
def Val : Prop := ∀ (l : ℕ) [Fact l.Prime] (E : Cf l) (ϖ : OE E), FiniteDimensional ℚ_[l] E → Unif ϖ →
  ϖ ≠ 0 ∧ ∀ d : OE E, d ≠ 0 → ∃ (f : ℕ) (v : OE E), IsUnit v ∧ d = ϖ ^ f * v
def EigenProductRankOne : Prop := ∀ (K : Type) [Field K] (m : ℕ) (A : Matrix (Fin m) (Fin m) K) (μ : Fin m → K)
  (j₀ : Fin m), Function.Injective μ → A.charpoly = ∏ i, (X - C (μ i)) →
  ∃ x u : Fin m → K, x ≠ 0 ∧ u ≠ 0 ∧ aeval A (∏ i ∈ Finset.univ.erase j₀, (X - C (μ i))) = vecMulVec x u
def HankelHenselCharpolyQuotient : Prop := ∀ (l : ℕ) [Fact l.Prime] (E : Cf l) (m : ℕ) (ϖ : OE E) (A₀ : Matrix (Fin m) (Fin m) (OE E))
  (μ : Fin m → OE E) (i₀ : Fin m), FiniteDimensional ℚ_[l] E → Unif ϖ → 0 < m → Function.Injective μ →
  A₀.charpoly = ∏ i, (X - C (μ i)) → ∃ c : ℕ, ∀ (B : CompleteNoetherianLocalAlgebra E) (z : OPt B) (p : ℕ → B.R) (M : ℕ), c ≤ M →
    IsDomain B.R → (∀ k, z (p k) = (A₀ ^ k).trace ∧ p k - algebraMap _ _ (A₀ ^ k).trace ∈ spanAlgebraMapPow ϖ M B.R) →
    ∃ q : B.R[X], q.natDegree < m ∧
      q.map (z : B.R →+* OE E) = ∏ i ∈ Finset.univ.erase i₀, (X - C (μ i)) ∧
      (∀ k, q.coeff k - algebraMap _ _ ((∏ i ∈ Finset.univ.erase i₀, (X - C (μ i))).coeff k) ∈
        spanAlgebraMapPow ϖ (M - c) B.R) ∧
      ∀ (w : Pt B) (A : Matrix (Fin m) (Fin m) (Ql l)), (∀ k, (A ^ k).trace = w (p k)) →
        ∃ x u : Fin m → Ql l, aeval A (q.map (w : B.R →+* Ql l)) = vecMulVec x u
def InvertiblePairingChoice : Prop := ∀ (l : ℕ) [Fact l.Prime] (E : Cf l) (m : ℕ) (Δ : Type) [Group Δ]
  (s : Δ → Matrix (Fin m) (Fin m) (OE E)) (x u : Fin m → Ql l), FramedDeformation.GlobalPatchedRing.Spans s → x ≠ 0 → u ≠ 0 →
  ∃ γ γ' : Fin m → Δ, (Matrix.of fun j i => ((s (γ' j)).map ((↑) : OE E → Ql l) *
    (s (γ i)).map ((↑) : OE E → Ql l) * vecMulVec x u).trace).det ≠ 0
def PtId : Prop := ∀ (K : Type) [CommRing K] (m : ℕ) (Δ : Type) [Group Δ] (t : Δ → Matrix (Fin m) (Fin m) K)
  (h : Δ) (q : K[X]) (γ γ' : Fin m → Δ) (y u : Fin m → K) (c : K), FramedDeformation.GlobalPatchedRing.IsMatrixMonoidHom t → q.natDegree < m →
  aeval (t h) q = vecMulVec (c • y) u →
  (∀ g g', gt t h q γ γ' g * adjugate (gt t h q γ γ' 1) * gt t h q γ γ' g' =
    (gt t h q γ γ' 1).det • gt t h q γ γ' (g * g')) ∧
  (∀ g, (adjugate (gt t h q γ γ' 1) * gt t h q γ γ' g).trace = (gt t h q γ γ' 1).det * (t g).trace) ∧
  (∀ g, vm t γ y * adjugate (gt t h q γ γ' 1) * gt t h q γ γ' g * adjugate (vm t γ y) =
    ((vm t γ y).det * (gt t h q γ γ' 1).det) • t g) ∧
  (∃ r, (gt t h q γ γ' 1).det = (vm t γ y).det * r) ∧
  ∀ g, gt t h q γ γ' g = Matrix.of fun j i => (t (γ' j) * t g * t (γ i) * vecMulVec (c • y) u).trace
def Glue : Prop := ∀ (l : ℕ) [Fact l.Prime] (E : Cf l) (m : ℕ) (ϖ : OE E) (Δ : Type) [Group Δ]
  (s : Δ → Matrix (Fin m) (Fin m) (OE E)) (B : CompleteNoetherianLocalAlgebra E) (z : OPt B) (X : Δ → B.R)
  (G : Δ → Matrix (Fin m) (Fin m) B.R) (Gs : Δ → Matrix (Fin m) (Fin m) (OE E))
  (V : Matrix (Fin m) (Fin m) (OE E)) (K f : ℕ) (v : OE E),
  FiniteDimensional ℚ_[l] E → Unif ϖ → ϖ ≠ 0 → IsDomain B.R → FramedDeformation.GlobalPatchedRing.IsMatrixMonoidHom s → f < K → IsUnit v →
  (∀ g g', G g * adjugate (G 1) * G g' = (G 1).det • G (g * g')) →
  (∀ g, (adjugate (G 1) * G g).trace = (G 1).det * X g) →
  (∀ g, (G g).map z = Gs g) →
  (∀ g, FramedDeformation.GlobalPatchedRing.Cng (algebraMap _ B.R ϖ ^ K) (G g) ((Gs g).map (algebraMap _ _))) →
  (∀ g, V * adjugate (Gs 1) * Gs g * adjugate V = (V.det * (Gs 1).det) • s g) →
  V.det * (Gs 1).det = ϖ ^ f * v →
  ∃ ρ : Δ → Matrix (Fin m) (Fin m) B.R, FramedDeformation.GlobalPatchedRing.IsMatrixMonoidHom ρ ∧ ∀ γ, (ρ γ).map z = s γ ∧ (ρ γ).trace = X γ ∧
    FramedDeformation.GlobalPatchedRing.Cng (algebraMap _ B.R ϖ ^ (K - f)) (ρ γ) ((s γ).map (algebraMap _ _))

end FramedDeformation.PseudoRepRealisationStatements
end
end
section

open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing PolarisedDeformation IsLocalRing

namespace FramedDeformation.PseudoRepZeroAtPoints

theorem ptZero : FramedDeformation.PseudoRepRealisationStatements.PtZero := by
  intro l _ E B z g b fd hd hg hb
  by_contra hb0
  have hl : (l : B.R) ≠ 0 := by
    intro h0
    have h1 := congrArg (fun r => ((z r : OE E) : Ql l)) h0
    simp only [map_natCast, map_zero] at h1
    exact (Fact.out : l.Prime).ne_zero (by simpa using h1)
  have hp : (⊥ : Ideal B.R).IsPrime := Ideal.isPrime_bot
  obtain ⟨w, -, hw⟩ := (LocalLiftingRing.dens l E B fd).1 ⊥ hp (by simpa using hl) (b * g)
    (by simpa using mul_ne_zero hb0 hg)
  rw [map_mul] at hw
  exact (mul_ne_zero_iff.1 hw).1 (hb w (mul_ne_zero_iff.1 hw).2)

end FramedDeformation.PseudoRepZeroAtPoints
end
section

open scoped Matrix
open Polynomial Matrix FramedDeformation.PseudoRepRealisationStatements

namespace FramedDeformation.PseudoRepIdentityAtPoints

theorem hom_map_pow₂ {K Δ : Type} [CommRing K] [Group Δ] {m : ℕ} {t : Δ → Matrix (Fin m) (Fin m) K}
    (ht : FramedDeformation.GlobalPatchedRing.IsMatrixMonoidHom t) (h : Δ) : ∀ k : ℕ, t (h ^ k) = t h ^ k
  | 0 => by simp [ht.2]
  | k + 1 => by rw [pow_succ, ht.1, hom_map_pow₂ ht h k, pow_succ]

theorem trace_mul_vecMulVec {K : Type} [CommRing K] {m : ℕ} (A : Matrix (Fin m) (Fin m) K) (x u : Fin m → K) :
    (A * vecMulVec x u).trace = u ⬝ᵥ (A *ᵥ x) := by
  simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, vecMulVec_apply, dotProduct, Matrix.mulVec,
    Finset.mul_sum]
  exact Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => by ring

theorem ent {K : Type} [CommRing K] {m : ℕ} (P M Q : Matrix (Fin m) (Fin m) K) (x u : Fin m → K) :
    (P * M * Q * vecMulVec x u).trace = (u ᵥ* P) ⬝ᵥ (M *ᵥ (Q *ᵥ x)) := by
  rw [trace_mul_vecMulVec, Matrix.mul_assoc P M Q, ← mulVec_mulVec x P (M * Q), dotProduct_mulVec, mulVec_mulVec]

theorem mul_mul_apply_eq_dotProduct {K : Type} [CommRing K] {m : ℕ} (W M V : Matrix (Fin m) (Fin m) K) (j i : Fin m) :
    (W * M * V) j i = (fun a => W j a) ⬝ᵥ (M *ᵥ fun b => V b i) := by
  rw [Matrix.mul_assoc, Matrix.mul_apply']
  congr 1

theorem core1 {K : Type} [CommRing K] {m : ℕ} (W P Q V : Matrix (Fin m) (Fin m) K) :
    W * P * V * (adjugate V * adjugate W) * (W * Q * V) = (W.det * V.det) • (W * (P * Q) * V) := by
  simp only [Matrix.mul_assoc]
  rw [← Matrix.mul_assoc (adjugate W) W, adjugate_mul, ← Matrix.mul_assoc V (adjugate V), mul_adjugate]
  simp only [Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul, smul_smul]


theorem core2 {K : Type} [CommRing K] {m : ℕ} (W P V : Matrix (Fin m) (Fin m) K) :
    (adjugate V * adjugate W * (W * P * V)).trace = W.det * V.det * P.trace := by
  simp only [Matrix.mul_assoc]
  rw [← Matrix.mul_assoc (adjugate W) W, adjugate_mul, Matrix.smul_mul, Matrix.one_mul, Matrix.mul_smul,
    Matrix.trace_smul, ← Matrix.mul_assoc, Matrix.trace_mul_comm, ← Matrix.mul_assoc, mul_adjugate,
    Matrix.smul_mul, Matrix.one_mul, Matrix.trace_smul, smul_eq_mul, smul_eq_mul]
  ring

theorem mul_adjugate_mul_adjugate_eq_det_smul {K : Type} [CommRing K] {m : ℕ} (W P V : Matrix (Fin m) (Fin m) K) :
    V * (adjugate V * adjugate W) * (W * P * V) * adjugate V = (V.det * W.det * V.det) • P := by
  simp only [Matrix.mul_assoc]
  rw [← Matrix.mul_assoc (adjugate W) W, adjugate_mul, ← Matrix.mul_assoc V (adjugate V), mul_adjugate]
  simp only [Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul, Matrix.mul_one, smul_smul]


theorem ptId : PtId := by
  intro K _ m Δ _ t h q γ γ' y u c ht hq hE
  have key : ∀ g, gt t h q γ γ' g =
      Matrix.of fun j i => (t (γ' j) * t g * t (γ i) * aeval (t h) q).trace := by
    intro g; ext j i
    simp only [gt, gx, Matrix.of_apply]
    rw [aeval_eq_sum_range' hq, Finset.mul_sum, Matrix.trace_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [Matrix.mul_smul, Matrix.trace_smul, smul_eq_mul, ht.1, ht.1, ht.1, hom_map_pow₂ ht]
  set W : Matrix (Fin m) (Fin m) K := Matrix.of fun j a => (u ᵥ* t (γ' j)) a
  have hG : ∀ g, gt t h q γ γ' g = c • (W * t g * vm t γ y) := by
    intro g; rw [key, hE]; ext j i
    simp only [Matrix.of_apply, Matrix.smul_apply, smul_eq_mul]
    rw [ent, mul_mul_apply_eq_dotProduct, Matrix.mulVec_smul, Matrix.mulVec_smul, dotProduct_smul, smul_eq_mul]
    rfl
  have h1 : gt t h q γ γ' 1 = c • (W * vm t γ y) := by rw [hG, ht.2, Matrix.mul_one]
  rcases m with _ | n
  · exact ⟨fun _ _ => Subsingleton.elim _ _, fun _ => by simp [Matrix.trace],
      fun _ => Subsingleton.elim _ _, ⟨1, by simp⟩, fun g => by rw [key, hE]⟩
  refine ⟨fun a b => ?_, fun a => ?_, fun a => ?_, ⟨c ^ (n + 1) * W.det, ?_⟩, fun g => by rw [key, hE]⟩
  · rw [hG a, hG b, hG (a * b), h1, ht.1, adjugate_smul, adjugate_mul_distrib, Matrix.det_smul, det_mul,
      Fintype.card_fin]
    simp only [Matrix.smul_mul, Matrix.mul_smul, smul_smul, add_tsub_cancel_right]
    rw [core1, smul_smul]; congr 1; ring
  · rw [hG a, h1, adjugate_smul, adjugate_mul_distrib, Matrix.det_smul, det_mul, Fintype.card_fin]
    simp only [Matrix.smul_mul, Matrix.mul_smul, smul_smul, Matrix.trace_smul, smul_eq_mul,
      add_tsub_cancel_right]
    rw [core2]; ring
  · rw [hG a, h1, adjugate_smul, adjugate_mul_distrib, Matrix.det_smul, det_mul, Fintype.card_fin]
    simp only [Matrix.smul_mul, Matrix.mul_smul, smul_smul, add_tsub_cancel_right]
    rw [mul_adjugate_mul_adjugate_eq_det_smul, smul_smul]; congr 1; ring
  · rw [h1, Matrix.det_smul, det_mul, Fintype.card_fin]; ring

end FramedDeformation.PseudoRepIdentityAtPoints
end
section

open scoped Matrix Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing PolarisedDeformation IsLocalRing Polynomial Matrix

noncomputable section
namespace FramedDeformation.HankelCharpolyStatements

def hk {K : Type} [CommRing K] {m : ℕ} (A : Matrix (Fin m) (Fin m) K) : Matrix (Fin m) (Fin m) K :=
  Matrix.of fun i j => (A ^ (i.1 + j.1)).trace

def HankelCharpolyFromTraces : Prop := ∀ (l : ℕ) [Fact l.Prime] (E : Cf l) (m : ℕ) (ϖ : OE E) (A₀ : Matrix (Fin m) (Fin m) (OE E))
  (μ : Fin m → OE E), FiniteDimensional ℚ_[l] E → Unif ϖ → 0 < m → Function.Injective μ →
  A₀.charpoly = ∏ i, (X - C (μ i)) → ∃ c : ℕ, ∀ (B : CompleteNoetherianLocalAlgebra E) (z : OPt B) (p : ℕ → B.R) (M : ℕ), c ≤ M →
    IsDomain B.R → (∀ k, z (p k) = (A₀ ^ k).trace ∧ p k - algebraMap _ _ (A₀ ^ k).trace ∈ spanAlgebraMapPow ϖ M B.R) →
    ∃ χ : B.R[X], χ.Monic ∧ χ.natDegree = m ∧ χ.map (z : B.R →+* OE E) = A₀.charpoly ∧
      (∀ k, χ.coeff k - algebraMap _ _ (A₀.charpoly.coeff k) ∈ spanAlgebraMapPow ϖ (M - c) B.R) ∧
      ∀ (w : Pt B) (A : Matrix (Fin m) (Fin m) (Ql l)), (∀ k, (A ^ k).trace = w (p k)) →
        χ.map (w : B.R →+* Ql l) = A.charpoly ∧ (hk A).det ≠ 0
def Spl : Prop := ∀ (K : Type) [Field K] [IsAlgClosed K] (m : ℕ) (A : Matrix (Fin m) (Fin m) K),
  (hk A).det ≠ 0 → ∃ t : Fin m → K, Function.Injective t ∧ A.charpoly = ∏ i, (X - C (t i))
def HenselUniformiserPower : Prop := ∀ (l : ℕ) [Fact l.Prime] (E : Cf l) (ϖ : OE E) (B : CompleteNoetherianLocalAlgebra E) (χ : B.R[X]) (τ₀ u : B.R) (e K : ℕ),
  FiniteDimensional ℚ_[l] E → Unif ϖ → IsDomain B.R → IsUnit u → 2 * e < K →
  χ.eval τ₀ ∈ spanAlgebraMapPow ϖ K B.R → χ.derivative.eval τ₀ = algebraMap _ B.R ϖ ^ e * u →
  ∃ τ, χ.IsRoot τ ∧ τ - τ₀ ∈ spanAlgebraMapPow ϖ (K - e) B.R

end FramedDeformation.HankelCharpolyStatements
end
end
