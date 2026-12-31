import Gln.Functoriality.SmallRank.EtaleCohomology.HeckeOperatorsOnStrata.Localisation
import Gln.Functoriality.SmallRank.EtaleCohomology.ProperBaseChange.Main
section
open CategoryTheory Limits AlgebraicGeometry EtaleCohomologyTheory IsLocalRing
noncomputable section
namespace NearbyCycles
structure TraitValuation (O : Type) [CommRing O] where
  v : O → ℝ
  mul : ∀ a b, a ≠ 0 → b ≠ 0 → v (a * b) = v a + v b
  dvd : ∀ a b, a ≠ 0 → b ≠ 0 → (a ∣ b ↔ v a ≤ v b)
  sur : ∀ r : ℚ, 0 ≤ r → ∃ a, a ≠ 0 ∧ v a = r
structure IntegralModel₂ (O K : Type) [CommRing O] [Field K] [Algebra O K] where
  M : SmallScheme₂
  f : M ⟶ Sp O
  [qs : IsQuasiCompactSeparated M]
  [lft : LocallyOfFiniteType f]
  G : SmallScheme₂
  g : G ⟶ M
  fG : G ⟶ Sp K
  sq : IsPullback g fG f (specMapOfRingHom₂ (algebraMap O K))
  dense : Dense (Set.range g)
attribute [instance] IntegralModel₂.qs IntegralModel₂.lft
variable {O K : Type} [CommRing O] [Field K] [Algebra O K] [Trait O K]
namespace IntegralModel₂
variable (A : IntegralModel₂ O K)
def Pt : Type := {y : Sp O ⟶ A.M // y ≫ A.f = 𝟙 _}
def SpecialFibrePoints₂ : Type := {x : Sp (ResidueField O) ⟶ A.M // x ≫ A.f = specMapOfRingHom₂ (residue O)}
variable {A}
def SpecialFibrePoints₂.pt (x : A.SpecialFibrePoints₂) : A.M := x.1 (closedPoint _)
def Pt.red (y : A.Pt) : A.SpecialFibrePoints₂ := ⟨specMapOfRingHom₂ (residue O) ≫ y.1, by rw [Category.assoc, y.2, Category.comp_id]⟩
def Pt.map {B : IntegralModel₂ O K} (y : A.Pt) (a : A.M ⟶ B.M) (h : a ≫ B.f = A.f) : B.Pt :=
  ⟨y.1 ≫ a, by rw [Category.assoc, h, y.2]⟩
def SpecialFibrePoints₂.map {B : IntegralModel₂ O K} (x : A.SpecialFibrePoints₂) (a : A.M ⟶ B.M) (h : a ≫ B.f = A.f) : B.SpecialFibrePoints₂ :=
  ⟨x.1 ≫ a, by rw [Category.assoc, h, x.2]⟩
variable (A)
def QP : Prop := ∃ (Xb : SmallScheme₂) (fb : Xb ⟶ Sp O) (m : A.M ⟶ Xb), IsProj fb ∧ m ≫ fb = A.f ∧ LocallyQuasiFinite m
def cst (W : A.M.Opens) (a : O) : Γ(A.M, W) := A.f.appLE ⊤ W le_top ((Scheme.ΓSpecIso (.of O)).inv a)
variable {A}
def Pt.ev (y : A.Pt) {W : A.M.Opens} (h : ⊤ ≤ y.1 ⁻¹ᵁ W) (s : Γ(A.M, W)) : O :=
  (Scheme.ΓSpecIso (.of O)).hom (y.1.appLE W ⊤ h s)
end IntegralModel₂
open IntegralModel₂
abbrev rsF {X : SmallScheme₂} {W W' : X.Opens} (h : W' ≤ W) (s : Γ(X, W)) : Γ(X, W') := X.presheaf.map (homOfLE h).op s
structure ModelCorrespondence (A' A : IntegralModel₂ O K) where
  C : IntegralModel₂ O K
  c₁ : C.M ⟶ A'.M
  c₂ : C.M ⟶ A.M
  o₁ : c₁ ≫ A'.f = C.f
  o₂ : c₂ ≫ A.f = C.f
  [fin : IsFinite (pullback.lift c₁ c₂ (o₁.trans o₂.symm))]
  [pr₁ : IsProper c₁]
  [pr₂ : IsProper c₂]
  d₁ : C.G ⟶ A'.G
  d₂ : C.G ⟶ A.G
  w₁ : d₁ ≫ A'.g = C.g ≫ c₁
  w₂ : d₂ ≫ A.g = C.g ≫ c₂
  [fin₁ : IsFinite d₁]
  [et₁ : Etale d₁]
  [fin₂ : IsFinite d₂]
  [et₂ : Etale d₂]
attribute [instance] ModelCorrespondence.fin ModelCorrespondence.pr₁ ModelCorrespondence.pr₂ ModelCorrespondence.fin₁ ModelCorrespondence.et₁ ModelCorrespondence.fin₂ ModelCorrespondence.et₂
namespace ModelCorrespondence
variable {A' A : IntegralModel₂ O K} (γ : ModelCorrespondence A' A)
def Rel (y' : A'.Pt) (y : A.Pt) : Prop := ∃ z : γ.C.Pt, z.map γ.c₁ γ.o₁ = y' ∧ z.map γ.c₂ γ.o₂ = y
def hk : (A.Pt →₀ ℤ) →ₗ[ℤ] (A'.Pt →₀ ℤ) := Finsupp.linearCombination ℤ fun y =>
  ∑ᶠ z : {z : γ.C.Pt // z.map γ.c₂ γ.o₂ = y}, Finsupp.single (z.1.map γ.c₁ γ.o₁) 1
def kh : (A'.Pt →₀ ℤ) →ₗ[ℤ] (A.Pt →₀ ℤ) := Finsupp.linearCombination ℤ fun y =>
  ∑ᶠ z : {z : γ.C.Pt // z.map γ.c₁ γ.o₁ = y}, Finsupp.single (z.1.map γ.c₂ γ.o₂) 1
def Red (L' : Set A'.M) (L : Set A.M) (ρ : A.SpecialFibrePoints₂ → A'.SpecialFibrePoints₂ →₀ ℤ) : Prop :=
  ∀ y : A.Pt, y.red.pt ∈ L → (∀ x', x'.pt ∈ L' → ρ y.red x' = (γ.hk (Finsupp.single y 1)).mapDomain Pt.red x') ∧
    ∀ x', x'.pt ∉ L' → ρ y.red x' = 0
def Der (L' : Set A'.M) (L : Set A.M) (ρ : A'.SpecialFibrePoints₂ → A.SpecialFibrePoints₂ →₀ ℤ) : Prop :=
  ∀ y : A'.Pt, y.red.pt ∈ L' → (∀ x, x.pt ∈ L → ρ y.red x = (γ.kh (Finsupp.single y 1)).mapDomain Pt.red x) ∧
    ∀ x, x.pt ∉ L → ρ y.red x = 0
end ModelCorrespondence
structure Cov (A' A : IntegralModel₂ O K) where
  π : A'.M ⟶ A.M
  ov : π ≫ A.f = A'.f
  [pr : IsProper π]
  d : A'.G ⟶ A.G
  w : d ≫ A.g = A'.g ≫ π
  [fin : IsFinite d]
  [et : Etale d]
attribute [instance] Cov.pr Cov.fin Cov.et
structure DegreeFunctions (ν : TraitValuation O) (A : IntegralModel₂ O K) (J : Type) where
  I : Type
  U : I → A.M.Opens
  aff : ∀ a, IsAffineOpen (U a)
  cov : ∀ x, ∃ a, x ∈ U a
  δ : ∀ a, J → Γ(A.M, U a)
  ass : ∀ a b j, Associated (rsF (inf_le_left : U a ⊓ U b ≤ _) (δ a j)) (rsF inf_le_right (δ b j))
  dv : ∀ a j, ∃ t : O, t ≠ 0 ∧ δ a j ∣ A.cst (U a) t
  deg : J → A.Pt → ℝ
  deg_eq : ∀ a j (y : A.Pt) (h : ⊤ ≤ y.1 ⁻¹ᵁ U a), deg j y = ν.v (y.ev h (δ a j))
structure DegreeFunctions.Lim {ν : TraitValuation O} {A : IntegralModel₂ O K} {J : Type} (Δ : DegreeFunctions ν A J) (n : ℕ) (d : J → ℕ) (Y : A.M.Opens) : Prop where
  sm : SmoothOfRelativeDimension n (Y.ι ≫ A.f)
  gen : Set.range A.g ⊆ Y
  mem : ∀ y : A.Pt, y.red.pt ∈ Y ↔ ∀ j, Δ.deg j y = d j
  ass : ∀ a j (t : O), t ≠ 0 → ν.v t = d j →
    Associated (rsF (inf_le_left : Δ.U a ⊓ Y ≤ _) (Δ.δ a j)) (A.cst _ t)
abbrev lin {α β : Type} (ρ : α → β →₀ ℤ) : (α →₀ ℤ) →ₗ[ℤ] (β →₀ ℤ) := Finsupp.linearCombination ℤ ρ
structure DegreeSwap (ν : TraitValuation O) (n q : ℕ) {J Gn : Type} [DecidableEq J] (X : IntegralModel₂ O K) (Δ : DegreeFunctions ν X J) (U : Gn → ModelCorrespondence X X)
    (st : J → Gn) (Y : (J → ℕ) → X.M.Opens) (Q : MvPolynomial Gn ℤ) (d : J → ℕ) (i : J) where
  XP : IntegralModel₂ O K
  qp : XP.QP
  p : Cov X XP
  ΔP : DegreeFunctions ν XP {j // j ≠ i}
  deg_p : ∀ j (y : X.Pt), ΔP.deg j (y.map p.π p.ov) = Δ.deg j.1 y
  hi : ∀ y : X.Pt, (∀ j, j ≠ i → Δ.deg j y ≤ d j) → Δ.deg i y ≤ d i + 1
  lo : ∀ (y : X.Pt) (c : ℝ), 0 < c → (∀ j, j ≠ i → (d j : ℝ) - c < Δ.deg j y) → (d i : ℝ) - c < Δ.deg i y
  UP : Option {g // g ≠ st i} → ModelCorrespondence XP XP
  mono : ∀ g j y' y, (UP g).Rel y' y → ΔP.deg j y ≤ ΔP.deg j y'
  comm : ∀ g g', (UP g).hk ∘ₗ (UP g').hk = (UP g').hk ∘ₗ (UP g).hk
  p_comm : ∀ g (y : X.Pt), ((U g.1).hk (Finsupp.single y 1)).mapDomain (fun y => y.map p.π p.ov) =
    (UP (some g)).hk (Finsupp.single (y.map p.π p.ov) 1)
  YP : XP.M.Opens
  lim : ΔP.Lim n (fun j => d j.1) YP
  Z : Set XP.M
  clZ : IsClosed Z
  Zs : Disjoint Z (Set.range XP.g)
  Z_iff : ∀ y : X.Pt, (y.map p.π p.ov).red.pt ∈ YP →
    ((y.map p.π p.ov).red.pt ∉ Z ↔ Δ.deg i y = d i ∨ Δ.deg i y = d i + 1)
  Z_st : ∀ g y' y, (UP g).Rel y' y → y'.red.pt ∈ YP → y.red.pt ∈ YP → (y'.red.pt ∈ Z ↔ y.red.pt ∈ Z)
  keep : ∀ (g : {g // g ≠ st i}) y' y, (U g.1).Rel y' y → (y'.map p.π p.ov).red.pt ∈ YP → (y.map p.π p.ov).red.pt ∈ YP →
    Δ.deg i y' = d i + 1 → Δ.deg i y = d i + 1
  Z_loc : ∀ x : XP.SpecialFibrePoints₂, x.pt ∈ YP → x.pt ∈ Z → ∃ (W : XP.M.Opens) (h : Γ(XP.M, W)), x.pt ∈ W ∧
    (∀ x' : XP.SpecialFibrePoints₂, x'.pt ∈ W → (x'.pt ∈ Z ↔ x'.pt ∉ XP.M.basicOpen h)) ∧
    ∃ (ξ : Sp (DualNumber (ResidueField O)) ⟶ XP.M) (hξ : ⊤ ≤ ξ ⁻¹ᵁ W),
      ξ ≫ XP.f = specMapOfRingHom₂ ((algebraMap _ _).comp (residue O)) ∧
      specMapOfRingHom₂ (TrivSqZeroExt.fstHom (ResidueField O) _ _).toRingHom ≫ ξ = x.1 ∧ ξ.appLE W ⊤ hξ h ≠ 0
  bij : ∀ (ε : Bool) (x : XP.SpecialFibrePoints₂), x.pt ∈ YP → x.pt ∉ Z →
    ∃! x' : X.SpecialFibrePoints₂, x'.pt ∈ Y (fun j => d j + if ε ∧ j = i then 1 else 0) ∧ x'.map p.π p.ov = x
  g₁ : {g // g ≠ st i}
  g₂ : {g // g ≠ st i}
  ρ : Option {g // g ≠ st i} → XP.SpecialFibrePoints₂ → XP.SpecialFibrePoints₂ →₀ ℤ
  σ : Option {g // g ≠ st i} → XP.SpecialFibrePoints₂ → XP.SpecialFibrePoints₂ →₀ ℤ
  hρ : ∀ g, g = none ∨ g = some g₁ ∨ g = some g₂ → (UP g).Red YP YP (ρ g) ∧ (UP g).Der YP YP (σ g)
  c : ℤ
  Z_ρ : ∀ x : XP.SpecialFibrePoints₂, x.pt ∈ YP → x.pt ∈ Z → lin (ρ none) (ρ none x) = c • lin (ρ (some g₁)) (ρ (some g₂) x)
  Z_σ : ∀ x : XP.SpecialFibrePoints₂, x.pt ∈ YP → x.pt ∈ Z → lin (σ none) (σ none x) = c • lin (σ (some g₂)) (σ (some g₁) x)
  ρU : Bool → X.SpecialFibrePoints₂ → X.SpecialFibrePoints₂ →₀ ℤ
  ρS : Bool → XP.SpecialFibrePoints₂ → XP.SpecialFibrePoints₂ →₀ ℤ
  hρU : ∀ ε : Bool, (U (st i)).Red (Y fun j => d j + if ε ∧ j = i then 1 else 0)
    (Y fun j => d j + if ε ∧ j = i then 1 else 0) (ρU ε)
  hρS : ∀ (ε : Bool) (x : X.SpecialFibrePoints₂), x.pt ∈ Y (fun j => d j + if ε ∧ j = i then 1 else 0) →
    ρS ε (x.map p.π p.ov) = (ρU ε x).mapDomain fun x => x.map p.π p.ov
  a : Bool → ℤ
  b : Bool → ℕ
  rel : ∀ (ε : Bool) (x : XP.SpecialFibrePoints₂), x.pt ∈ YP → x.pt ∉ Z →
    lin (ρ none) (ρS ε x) = lin (ρS ε) (ρ none x) ∧
    lin (ρ none) (ρS ε x) = a ε • lin (ρS ε) (ρS ε x) + ((q : ℤ) ^ b ε) • lin (ρ (some g₁)) (ρ (some g₂) x)
  QP : MvPolynomial (Option {g // g ≠ st i}) ℤ
  alg : ∀ (ε : Bool) (R : Type 1) [CommRing R] (u : Gn → Rˣ) (t : R), IsUnit (q : R) →
    (u (st i) : R) * t = (a ε : R) * (u (st i) : R) ^ 2 + (q : R) ^ b ε * ((u g₁.1 : R) * u g₂.1) →
    Associated (MvPolynomial.aeval (fun g : Option {g // g ≠ st i} => g.elim t fun g => (u g.1 : R)) QP)
      (MvPolynomial.aeval (fun g => (u g : R)) Q) ∧
    t ^ 2 - (c : R) * ((u g₁.1 : R) * u g₂.1) ∣ MvPolynomial.aeval (fun g => (u g : R)) Q
structure Sys (ν : TraitValuation O) (n q B r : ℕ) where
  X : IntegralModel₂ O K
  qp : X.QP
  J : Type
  [finJ : Fintype J]
  [decJ : DecidableEq J]
  Gn : Type
  [finG : Fintype Gn]
  Δ : DegreeFunctions ν X J
  U : Gn → ModelCorrespondence X X
  st : J → Gn
  st_inj : Function.Injective st
  mono : ∀ g j y' y, (U g).Rel y' y → Δ.deg j y ≤ Δ.deg j y'
  strict : ∀ j y' y, (U (st j)).Rel y' y → Δ.deg j y' = Δ.deg j y → ∃ m : ℕ, Δ.deg j y = m
  comm : ∀ g g', (U g).hk ∘ₗ (U g').hk = (U g').hk ∘ₗ (U g).hk
  Cl : Finset (J → ℕ)
  card : Cl.card ≤ B
  rounding₂ : ∀ (y : X.Pt) (d : J → ℕ), (∀ j, (d j : ℝ) - 1 / 2 < Δ.deg j y ∧ Δ.deg j y ≤ d j + 1 / 2) → d ∈ Cl
  Y : (J → ℕ) → X.M.Opens
  lim : ∀ d ∈ Cl, Δ.Lim n d (Y d)
  Q : MvPolynomial Gn ℤ
  d₀ : J → ℕ
  lo₀ : ∀ (y : X.Pt) j, (d₀ j : ℝ) ≤ Δ.deg j y
  rk : (J → ℕ) → ℕ
  rk_le : ∀ d ∈ Cl, rk d ≤ r
  swp : ∀ d' ∈ Cl, d' ≠ d₀ → ∃ d ∈ Cl, ∃ i, d' = (fun j => d j + if j = i then 1 else 0) ∧ rk d < rk d' ∧
    Nonempty (DegreeSwap ν n q X Δ U st Y Q d i)
attribute [instance] Sys.finJ Sys.decJ Sys.finG
def ExtensionByZeroVanishingBelow (Λ : Type) [CommRing Λ] (n : ℕ) (A : IntegralModel₂ O K) (Y : A.M.Opens) : Prop :=
  ∀ ⦃As : SmallScheme₂⦄ (i : As ⟶ A.M) (fs : As ⟶ Sp (ResidueField O)), IsPullback i fs A.f (specMapOfRingHom₂ (residue O)) →
  ∀ ⦃Jx : D Λ As⦄ (ι : DerivedArrowOver (𝟙 As) 0 (done Λ As) Jx), IsSub (i ⁻¹' (Y : Set A.M)ᶜ) ι →
  ∀ b : ℤ, b < n → Subsingleton (EtaleHypercohomology Jx b)
def SpecialFibreRestrictionInjective (Λ : Type) [CommRing Λ] (A : IntegralModel₂ O K) : Prop :=
  ∀ ⦃As : SmallScheme₂⦄ (i : As ⟶ A.M) (fs : As ⟶ Sp (ResidueField O)), IsPullback i fs A.f (specMapOfRingHom₂ (residue O)) →
  ∀ b : ℤ, Function.Injective (puL Λ i b)
def LiftP (O K : Type) [CommRing O] [Field K] [Algebra O K] [Trait O K] : Prop :=
  ∀ (A : IntegralModel₂ O K) (x : A.SpecialFibrePoints₂) (U : A.M.Opens), Dense (U : Set A.M) →
    ∃ y : A.Pt, y.red = x ∧ (specMapOfRingHom₂ (algebraMap O K) ≫ y.1) (closedPoint K) ∈ U
def AbstractVanishing (Λ : Type) [CommRing Λ] (l : ℕ) : Prop := ∀ (O K : Type) [CommRing O] [Field K] [CharZero K] [Algebra O K]
  [Trait O K] (ν : TraitValuation O) (n q B r : ℕ) (S : Sys (K := K) ν n q B r) (A : IntegralModel₂ O K) (p : Cov S.X A),
  IsUnit (l : O) → ¬ l ∣ q → LiftP O K → A.QP → SmoothOfRelativeDimension n A.f → SpecialFibreRestrictionInjective Λ A → ExtensionByZeroVanishingBelow Λ n S.X (S.Y S.d₀) →
  ∀ b : ℤ, b < n → ∀ (R : Type 1) [CommRing R] (ρ : R →+* Module.End Λ (EtaleHypercohomology (done Λ S.X.G) b)) (t : S.Gn → R),
  (∀ g, MiddleDegreeVanishing.IsHecke Λ (S.U g).d₁ (S.U g).d₂ b (ρ (t g))) →
  ∀ ⦃P : D Λ A.G⦄ (φ : DerivedArrowOver p.d 0 (done Λ S.X.G) P) (hφ : φ.IsPush) (τ : DerivedArrowOver (𝟙 A.G) 0 (done Λ A.G) P), IsTr φ τ →
  ∀ z, ∃ m : ℕ, trL hφ τ b (ρ ((∏ g, t g) ^ m * MvPolynomial.aeval t S.Q ^ (2 * r * B)) z) = 0
end NearbyCycles
end
end
section
open CategoryTheory Limits AlgebraicGeometry EtaleCohomologyTheory IsLocalRing
noncomputable section
namespace NearbyCycles
open IntegralModel₂ MiddleDegreeVanishing
variable {Λ : Type} [CommRing Λ] {X Y : SmallScheme₂}
theorem exists_isPush_of_bounded (f : X ⟶ Y) (K : D Λ X) : ∃ (L : D Λ Y) (φ : DerivedArrowOver f 0 K L), Bdd K → φ.IsPush := by
  by_cases h : Bdd K
  · obtain ⟨a, ha⟩ := h
    obtain ⟨L, φ, -, hφ⟩ := DerivedArrowOver.exists_push f K a
    exact ⟨L, φ, fun _ => hφ⟩
  · exact ⟨done Λ Y, 0, fun h' => absurd h' h⟩
def chosenDerivedPush (f : X ⟶ Y) (K : D Λ X) : D Λ Y := (exists_isPush_of_bounded f K).choose
def derivedPushArrow (f : X ⟶ Y) (K : D Λ X) : DerivedArrowOver f 0 K (chosenDerivedPush f K) := (exists_isPush_of_bounded f K).choose_spec.choose
theorem derivedPushArrow_push (f : X ⟶ Y) {K : D Λ X} (h : Bdd K) : (derivedPushArrow f K).IsPush := (exists_isPush_of_bounded f K).choose_spec.choose_spec h
def pairUnivClosed (E : Set X) (hE : IsClosed E) : ClosedPair X := ⟨Set.univ, E, isClosed_univ, hE⟩
structure TruncationPiece (X : SmallScheme₂) where
  F : Set X
  cF : IsClosed F
  Y : X.Opens
  dj : Disjoint F (Y : Set X)
  t : ClosedPair X
namespace TruncationPiece
variable (s : TruncationPiece X) (K : D Λ X)
def inn : D Λ s.Y := (derivedEtalePullback Λ s.Y.ι).obj (LocalisedObject s.t K)
def mid : D Λ X := chosenDerivedPush s.Y.ι (s.inn K)
def ob : D Λ X := LocalisedObject (pairUnivClosed s.F s.cF) (s.mid K)
def out : DerivedArrowOver (𝟙 X) 0 (s.mid K) (s.ob K) :=
  Classical.epsilon fun a => (lc (pairUnivClosed s.F s.cF) (s.mid K)).ρ.comp a (𝟙 X) 0 = (lc (pairUnivClosed s.F s.cF) (s.mid K)).ι
def res : DerivedArrowOver s.Y.ι 0 (s.inn K) (s.ob K) := (derivedPushArrow s.Y.ι (s.inn K)).comp (s.out K) s.Y.ι 0
def pre (g : Y ⟶ X) (s : TruncationPiece X) : TruncationPiece Y where
  F := g.base ⁻¹' s.F
  cF := s.cF.preimage g.base.hom.continuous
  Y := g ⁻¹ᵁ s.Y
  dj := s.dj.preimage g.base
  t := s.t.pre g
def TruncationPieceLeOver (s' : TruncationPiece Y) (g : Y ⟶ X) (s : TruncationPiece X) : Prop := ∀ y : Y,
  (y ∈ s'.F → g y ∈ s.F) ∧ (y ∈ s'.Y → g y ∉ s.F → g y ∈ s.Y ∧ (y ∈ s'.t.T → g y ∈ s.t.T) ∧ (y ∈ s'.t.T' → g y ∈ s.t.T'))
def IsLo {s' : TruncationPiece Y} {g : Y ⟶ X} {s : TruncationPiece X} {m : ℤ} {K' : D Λ Y} {K : D Λ X} (φ : DerivedArrowOver g m K' K)
    (ψ : DerivedArrowOver g m (s'.ob K') (s.ob K)) : Prop :=
  ∀ ⦃V : SmallScheme₂⦄ (v' : V ⟶ s'.Y) (v : V ⟶ s.Y) [IsOpenImmersion v'] (hv : v ≫ s.Y.ι = (v' ≫ s'.Y.ι) ≫ g)
    (h : (s'.t.pre (v' ≫ s'.Y.ι)).ClosedPairMapsTo (v ≫ s.Y.ι) s.t)
    (a' : DerivedArrowOver v' 0 (LocalisedObject (s'.t.pre (v' ≫ s'.Y.ι)) ((derivedEtalePullback Λ (v' ≫ s'.Y.ι)).obj K')) (s'.inn K'))
    (a : DerivedArrowOver v m (LocalisedObject (s'.t.pre (v' ≫ s'.Y.ι)) ((derivedEtalePullback Λ (v' ≫ s'.Y.ι)).obj K')) (s.inn K)),
    a'.comp (DerivedArrowOver.cartesianArrow s'.Y.ι (LocalisedObject s'.t K')) (v' ≫ s'.Y.ι) 0 =
      lo (s' := s'.t.pre (v' ≫ s'.Y.ι)) (s := s'.t) ⟨subset_rfl, subset_rfl⟩ (DerivedArrowOver.cartesianArrow (v' ≫ s'.Y.ι) K') →
    a.comp (DerivedArrowOver.cartesianArrow s.Y.ι (LocalisedObject s.t K)) (v ≫ s.Y.ι) m =
      lo h ((DerivedArrowOver.cartesianArrow (v' ≫ s'.Y.ι) K').comp φ (v ≫ s.Y.ι) m hv.symm) →
    (a'.comp (s'.res K') (v' ≫ s'.Y.ι) 0).comp ψ (v ≫ s.Y.ι) m hv.symm = a.comp (s.res K) (v ≫ s.Y.ι) m
def lo (s' : TruncationPiece Y) {g : Y ⟶ X} (s : TruncationPiece X) {m : ℤ} {K' : D Λ Y} {K : D Λ X} (φ : DerivedArrowOver g m K' K) :
    DerivedArrowOver g m (s'.ob K') (s.ob K) := Classical.epsilon fun ψ => IsLo φ ψ
end TruncationPiece
variable {O K : Type} [CommRing O] [Field K] [Algebra O K] [Trait O K]
variable (Λ) in
def IntegralModel₂.Ψ (A : IntegralModel₂ O K) : D Λ A.M := chosenDerivedPush A.g (done Λ A.G)
variable (Λ) in
def IntegralModel₂.φΨ (A : IntegralModel₂ O K) : DerivedArrowOver A.g 0 (done Λ A.G) (A.Ψ Λ) := derivedPushArrow A.g (done Λ A.G)
variable (Λ) in
def psi {A' A : IntegralModel₂ O K} (a : A'.M ⟶ A.M) (d : A'.G ⟶ A.G) (w : d ≫ A.g = A'.g ≫ a) : DerivedArrowOver a 0 (A'.Ψ Λ) (A.Ψ Λ) :=
  Classical.epsilon fun ψ => (A'.φΨ Λ).comp ψ (A'.g ≫ a) 0 = (DerivedArrowOver.u d).comp (A.φΨ Λ) (A'.g ≫ a) 0 w
variable (Λ) in
def IntegralModel₂.HasProperBaseChange (A : IntegralModel₂ O K) : Prop := ∀ ⦃S Γ : SmallScheme₂⦄ [IsQuasiCompactSeparated S] (h : S ⟶ Sp O) (c₁ : Γ ⟶ A.M) (c₂ : Γ ⟶ S) (w : c₁ ≫ A.f = c₂ ≫ h),
  IsClosedImmersion (pullback.lift c₁ c₂ w) → IsProper c₂ → UniversalPushforwardBaseChange Λ c₂
def IntegralModel₂.Pt.gen {A : IntegralModel₂ O K} (y : A.Pt) : Sp K ⟶ A.G :=
  A.sq.lift (specMapOfRingHom₂ (algebraMap O K) ≫ y.1) (𝟙 _) (by rw [Category.assoc, y.2]; simp)
variable (Λ) in
abbrev HS (A : IntegralModel₂ O K) (s : TruncationPiece A.M) (b : ℤ) : Type 1 := EtaleHypercohomology (s.ob (A.Ψ Λ)) b
structure WeightedCorrespondence (A' A : IntegralModel₂ O K) where
  C : IntegralModel₂ O K
  c₁ : C.M ⟶ A'.M
  c₂ : C.M ⟶ A.M
  o₁ : c₁ ≫ A'.f = C.f
  o₂ : c₂ ≫ A.f = C.f
  [cl : IsClosedImmersion (pullback.lift c₁ c₂ (o₁.trans o₂.symm))]
  [pr₁ : IsProper c₁]
  [pr₂ : IsProper c₂]
  d₁ : C.G ⟶ A'.G
  d₂ : C.G ⟶ A.G
  w₁ : d₁ ≫ A'.g = C.g ≫ c₁
  w₂ : d₂ ≫ A.g = C.g ≫ c₂
  E : SmallScheme₂
  e : E ⟶ C.G
  [sur : Surjective e]
  [fin₁ : IsFinite (e ≫ d₁)]
  [et₁ : Etale (e ≫ d₁)]
  [fin₂ : IsFinite (e ≫ d₂)]
  [et₂ : Etale (e ≫ d₂)]
  w : LocallyConstant E ℤ
attribute [instance] WeightedCorrespondence.cl WeightedCorrespondence.pr₁ WeightedCorrespondence.pr₂ WeightedCorrespondence.sur WeightedCorrespondence.fin₁ WeightedCorrespondence.et₁ WeightedCorrespondence.fin₂ WeightedCorrespondence.et₂
namespace WeightedCorrespondence
variable {A' A : IntegralModel₂ O K} (γ : WeightedCorrespondence A' A)
def Rel (y' : A'.Pt) (y : A.Pt) : Prop := ∃ z : γ.C.Pt, z.map γ.c₁ γ.o₁ = y' ∧ z.map γ.c₂ γ.o₂ = y
def wt (z : γ.C.Pt) : ℤ := ∑ᶠ x : {x : Sp K ⟶ γ.E // x ≫ γ.e = z.gen}, γ.w (x.1 (closedPoint K))
def hk : (A.Pt →₀ ℤ) →ₗ[ℤ] (A'.Pt →₀ ℤ) := Finsupp.linearCombination ℤ fun y =>
  ∑ᶠ z : {z : γ.C.Pt // z.map γ.c₂ γ.o₂ = y}, Finsupp.single (z.1.map γ.c₁ γ.o₁) (γ.wt z.1)
def kh : (A'.Pt →₀ ℤ) →ₗ[ℤ] (A.Pt →₀ ℤ) := Finsupp.linearCombination ℤ fun y =>
  ∑ᶠ z : {z : γ.C.Pt // z.map γ.c₁ γ.o₁ = y}, Finsupp.single (z.1.map γ.c₂ γ.o₂) (γ.wt z.1)
def flip : WeightedCorrespondence A A' where
  C := γ.C
  c₁ := γ.c₂
  c₂ := γ.c₁
  o₁ := γ.o₂
  o₂ := γ.o₁
  cl := by
    have e : pullback.lift γ.c₂ γ.c₁ (γ.o₂.trans γ.o₁.symm) =
        pullback.lift γ.c₁ γ.c₂ (γ.o₁.trans γ.o₂.symm) ≫ (pullbackSymmetry _ _).hom := by
      apply pullback.hom_ext
      · rw [Category.assoc, pullbackSymmetry_hom_comp_fst, pullback.lift_fst, pullback.lift_snd]
      · rw [Category.assoc, pullbackSymmetry_hom_comp_snd, pullback.lift_fst, pullback.lift_snd]
    rw [e]; infer_instance
  d₁ := γ.d₂
  d₂ := γ.d₁
  w₁ := γ.w₂
  w₂ := γ.w₁
  E := γ.E
  e := γ.e
  w := γ.w
def Adm (s' : TruncationPiece A'.M) (s : TruncationPiece A.M) : Prop := (s.pre γ.c₂).TruncationPieceLeOver γ.c₁ s'
variable (Λ)
def weightClass : EtaleHypercohomology (done Λ γ.E) 0 := (lcEquiv γ.E (ModuleCat.of Λ Λ)).symm (γ.w.map (Int.cast : ℤ → Λ))
def IsWeightedTrace (τ : DerivedArrowOver (𝟙 A.G) 0 (done Λ A.G) (chosenDerivedPush γ.d₂ (done Λ γ.C.G))) : Prop :=
  ∃ (P : D Λ A.G) (φ : DerivedArrowOver (γ.e ≫ γ.d₂) 0 (done Λ γ.E) P) (τE : DerivedArrowOver (𝟙 A.G) 0 (done Λ A.G) P)
    (η : DerivedArrowOver (𝟙 A.G) 0 P (chosenDerivedPush γ.d₂ (done Λ γ.C.G))), φ.IsPush ∧ IsTr φ τE ∧
    φ.comp η (γ.e ≫ γ.d₂) 0 = ((γ.weightClass Λ).comp (DerivedArrowOver.u γ.e) γ.e 0).comp (derivedPushArrow γ.d₂ _) (γ.e ≫ γ.d₂) 0 ∧
    τ = τE.comp η (𝟙 A.G) 0
def trG : DerivedArrowOver (𝟙 A.G) 0 (done Λ A.G) (chosenDerivedPush γ.d₂ (done Λ γ.C.G)) := Classical.epsilon (γ.IsWeightedTrace Λ)
abbrev PP : D Λ A.M := chosenDerivedPush γ.c₂ (γ.C.Ψ Λ)
def tr : DerivedArrowOver (𝟙 A.M) 0 (A.Ψ Λ) (γ.PP Λ) := Classical.epsilon fun τ => ∃ χ : DerivedArrowOver A.g 0 (chosenDerivedPush γ.d₂ (done Λ γ.C.G)) (γ.PP Λ),
  (derivedPushArrow γ.d₂ _).comp χ (γ.C.g ≫ γ.c₂) 0 γ.w₂ = (γ.C.φΨ Λ).comp (derivedPushArrow γ.c₂ _) (γ.C.g ≫ γ.c₂) 0 ∧
  (A.φΨ Λ).comp τ A.g 0 = (γ.trG Λ).comp χ A.g 0
def IsOp (s' : TruncationPiece A'.M) (s : TruncationPiece A.M) (b : ℤ) (y : HS Λ A' s' b) (z : HS Λ A s b) : Prop :=
  ∃ w : EtaleHypercohomology (s.ob (γ.PP Λ)) b, (TruncationPiece.lo (s.pre γ.c₂) s (derivedPushArrow γ.c₂ (γ.C.Ψ Λ))).act w b =
    (TruncationPiece.lo (s.pre γ.c₂) s' (psi Λ γ.c₁ γ.d₁ γ.w₁)).act y b ∧ (TruncationPiece.lo s s (γ.tr Λ)).act w b = z
def op (s' : TruncationPiece A'.M) (s : TruncationPiece A.M) (b : ℤ) : HS Λ A' s' b →ₗ[Λ] HS Λ A s b :=
  Classical.epsilon fun T => ∀ y, γ.IsOp Λ s' s b y (T y)
end WeightedCorrespondence
variable (Λ) in
def dgo (A : IntegralModel₂ O K) (s' s : TruncationPiece A.M) (b : ℤ) : HS Λ A s' b →ₗ[Λ] HS Λ A s b :=
  (TruncationPiece.lo s s' (DerivedArrowOver.id (A.Ψ Λ))).actLinearMap b b
structure ModelModification (Λ : Type) [CommRing Λ] (A : IntegralModel₂ O K) where
  B : IntegralModel₂ O K
  a : B.M ⟶ A.M
  ov : a ≫ A.f = B.f
  [pr : IsProper a]
  pbc : UniversalPushforwardBaseChange Λ a
  d : B.G ⟶ A.G
  w : d ≫ A.g = B.g ≫ a
  [iso : IsIso d]
attribute [instance] ModelModification.pr ModelModification.iso
def IntegralModel₂.sp (A : IntegralModel₂ O K) : Set A.M := (Set.range A.g)ᶜ
def ModelModification.Rep {A : IntegralModel₂ O K} (μ : ModelModification Λ A) (T : Set μ.B.M) (S : Set A.Pt) : Prop :=
  IsClosed T ∧ T ⊆ μ.B.sp ∧ ∀ y : μ.B.Pt, y.red.pt ∈ T ↔ y.map μ.a μ.ov ∈ S
def ModelModification.refl (Λ : Type) [CommRing Λ] (A : IntegralModel₂ O K) : ModelModification Λ A where
  B := A
  a := 𝟙 _
  ov := Category.id_comp _
  pbc := universalPushforwardBaseChange_integral _
  d := 𝟙 _
  w := by simp
structure ModelModification.Over {A : IntegralModel₂ O K} (μ' μ : ModelModification Λ A) where
  r : μ'.B.M ⟶ μ.B.M
  w : r ≫ μ.a = μ'.a
  pbc : UniversalPushforwardBaseChange Λ r
  d : μ'.B.G ⟶ μ.B.G
  wd : d ≫ μ.B.g = μ'.B.g ≫ r
def ModelModification.Over.pul {A : IntegralModel₂ O K} {μ' μ : ModelModification Λ A} (o : μ'.Over μ) (s : TruncationPiece μ.B.M) (s' : TruncationPiece μ'.B.M) (b : ℤ) :
    HS Λ μ.B s b →ₗ[Λ] HS Λ μ'.B s' b := (TruncationPiece.lo s' s (psi Λ o.r o.d o.wd)).actLinearMap b b
def ModelModification.Cut {A : IntegralModel₂ O K} (μ : ModelModification Λ A) {ν : TraitValuation O} {J : Type} (Δ : DegreeFunctions ν A J) (j : J) (r : ℚ) : Prop :=
  ∀ x : μ.B.M, ∃ (V : μ.B.M.Opens) (a : Δ.I) (h : V ≤ μ.a ⁻¹ᵁ Δ.U a) (t : O), x ∈ V ∧ t ≠ 0 ∧ ν.v t = r ∧
    (μ.B.cst V t ∣ μ.a.appLE (Δ.U a) V h (Δ.δ a j) ∨ μ.a.appLE (Δ.U a) V h (Δ.δ a j) ∣ μ.B.cst V t)
def ModelModification.Fine {A : IntegralModel₂ O K} (μ : ModelModification Λ A) {ν : TraitValuation O} {J : Type} (Δ : DegreeFunctions ν A J) : Prop :=
  ∀ (n : ℕ) (d : J → ℕ) (Y : A.M.Opens), Δ.Lim n d Y → IsIso (μ.a ∣_ Y)
def TruncationPiece.all (X : SmallScheme₂) : TruncationPiece X := ⟨∅, isClosed_empty, ⊤, Set.empty_disjoint _, ClosedPair.univ X⟩
def TruncationPiece.cut (t : ClosedPair X) : TruncationPiece X := ⟨∅, isClosed_empty, ⊤, Set.empty_disjoint _, t⟩
def TruncationPiece.L (s : TruncationPiece X) : Set X := (s.Y : Set X) ∩ (s.t.T \ s.t.T')
theorem IntegralModel₂.isClosed_sp₂ (A : IntegralModel₂ O K) : IsClosed A.sp := by
  have := (inferInstance : Trait O K).op
  have : IsOpenImmersion A.g := MorphismProperty.of_isPullback (P := @IsOpenImmersion) A.sq.flip inferInstance
  exact A.g.isOpenEmbedding.isOpen_range.isClosed_compl
def IsPullPushOperator (Λ : Type) [CommRing Λ] {C X' X : SmallScheme₂} (d₁ : C ⟶ X') (d₂ : C ⟶ X) (b : ℤ)
    (T : EtaleHypercohomology (done Λ X') b →ₗ[Λ] EtaleHypercohomology (done Λ X) b) : Prop :=
  ∃ (P : D Λ X) (φ : DerivedArrowOver d₂ 0 (done Λ C) P) (hφ : φ.IsPush) (τ : DerivedArrowOver (𝟙 X) 0 (done Λ X) P),
    IsTr φ τ ∧ T = trL hφ τ b ∘ₗ puL Λ d₁ b
end NearbyCycles
end
end
section
open CategoryTheory Limits AlgebraicGeometry EtaleCohomologyTheory IsLocalRing
noncomputable section
namespace NearbyCycles
open IntegralModel₂ MiddleDegreeVanishing
structure TruncationPiece.IsPieceTriple {X : SmallScheme₂} (s₁ s₂ s₃ : TruncationPiece X) : Prop where
  F₁ : s₁.F = s₂.F
  F₃ : s₃.F = s₂.F
  Y₁ : s₁.Y = s₂.Y
  Y₃ : s₃.Y = s₂.Y
  a : s₁.t.T = s₂.t.T
  b : s₃.t.T' = s₂.t.T'
  c : s₃.t.T = s₁.t.T'
  le₁ : ∀ y ∈ s₂.Y, y ∈ s₂.t.T' → y ∈ s₁.t.T'
  le₂ : ∀ y ∈ s₂.Y, y ∈ s₁.t.T' → y ∈ s₂.t.T
variable (Λ : Type) [CommRing Λ]
structure PieceCalculus : Prop where
  bdd : ∀ {X : SmallScheme₂} (s : TruncationPiece X) {K : D Λ X} (a : ℤ), K.IsGE a → (s.ob K).IsGE a ∧ (s.inn K).IsGE a ∧ (s.mid K).IsGE a
  out : ∀ {X : SmallScheme₂} (s : TruncationPiece X) (K : D Λ X), IsSub s.F (s.out K)
  res : ∀ {X : SmallScheme₂} (s : TruncationPiece X) {K : D Λ X}, Bdd K → (s.res K).IsCartesianOfDegree
  adj : ∀ {X Y : SmallScheme₂} (s' : TruncationPiece Y) (g : Y ⟶ X) (m : ℤ) {K' : D Λ Y} (M : D Λ X), Bdd K' → VanOn ((derivedEtalePullback Λ g).obj M) s'.F →
    Function.Bijective fun ψ : DerivedArrowOver g m (s'.ob K') M => (s'.res K').comp ψ (s'.Y.ι ≫ g) m
  isLo : ∀ {X Y : SmallScheme₂} {s' : TruncationPiece Y} {g : Y ⟶ X} {s : TruncationPiece X} {m : ℤ} {K' : D Λ Y} {K : D Λ X} (φ : DerivedArrowOver g m K' K),
    s'.TruncationPieceLeOver g s → Bdd K' → Bdd K → ∀ ψ, TruncationPiece.IsLo φ ψ ↔ ψ = TruncationPiece.lo s' s φ
  le_comp : ∀ {X Y Z : SmallScheme₂} {s'' : TruncationPiece Z} {s' : TruncationPiece Y} {s : TruncationPiece X} {g : Z ⟶ Y} {g' : Y ⟶ X},
    s''.TruncationPieceLeOver g s' → s'.TruncationPieceLeOver g' s → s''.TruncationPieceLeOver (g ≫ g') s
  comp : ∀ {X Y Z : SmallScheme₂} {s'' : TruncationPiece Z} {s' : TruncationPiece Y} {s : TruncationPiece X} {g : Z ⟶ Y} {g' : Y ⟶ X} (gg : Z ⟶ X) (hg : g ≫ g' = gg)
    {m m' n : ℤ} (hn : m + m' = n) {K'' : D Λ Z} {K' : D Λ Y} {K : D Λ X} (φ : DerivedArrowOver g m K'' K') (ψ : DerivedArrowOver g' m' K' K),
    s''.TruncationPieceLeOver g s' → s'.TruncationPieceLeOver g' s → Bdd K'' → Bdd K' → Bdd K →
    (TruncationPiece.lo s'' s' φ).comp (TruncationPiece.lo s' s ψ) gg n = TruncationPiece.lo s'' s (φ.comp ψ gg n)
  id : ∀ {X : SmallScheme₂} (s : TruncationPiece X) {K : D Λ X}, Bdd K → TruncationPiece.lo s s (DerivedArrowOver.id K) = DerivedArrowOver.id _
  lin : ∀ {X Y : SmallScheme₂} {s' : TruncationPiece Y} {g : Y ⟶ X} {s : TruncationPiece X} {m : ℤ} {K' : D Λ Y} {K : D Λ X} (a b : Λ) (φ ψ : DerivedArrowOver g m K' K),
    s'.TruncationPieceLeOver g s → Bdd K' → Bdd K → TruncationPiece.lo s' s (a • φ + b • ψ) = a • TruncationPiece.lo s' s φ + b • TruncationPiece.lo s' s ψ
  push : ∀ {X Y : SmallScheme₂} [IsQuasiCompactSeparated X] [IsQuasiCompactSeparated Y] {g : Y ⟶ X} (s : TruncationPiece X) {m : ℤ} {K' : D Λ Y} {K : D Λ X} (φ : DerivedArrowOver g m K' K),
    UniversalPushforwardBaseChange Λ g → Bdd K' → φ.IsPush → (TruncationPiece.lo (s.pre g) s φ).IsPush
  cartesianEtale : ∀ {X Y : SmallScheme₂} {g : Y ⟶ X} [Etale g] (s : TruncationPiece X) {m : ℤ} {K' : D Λ Y} {K : D Λ X} (φ : DerivedArrowOver g m K' K),
    Bdd K → φ.IsCartesianOfDegree → (TruncationPiece.lo (s.pre g) s φ).IsCartesianOfDegree
  zero : ∀ {X Y V : SmallScheme₂} {s' : TruncationPiece Y} {g : Y ⟶ X} {s : TruncationPiece X} {m : ℤ} {K' : D Λ Y} {K : D Λ X} (φ : DerivedArrowOver g m K' K)
    (v : V ⟶ Y) [IsOpenImmersion v], s'.TruncationPieceLeOver g s → Bdd K' → Bdd K → (s'.Y : Set Y) ∩ s'.t.T ⊆ Set.range v →
    (DerivedArrowOver.cartesianArrow v K').comp φ (v ≫ g) m = 0 → TruncationPiece.lo s' s φ = 0
  tri : ∀ {X : SmallScheme₂} {s₁ s₂ s₃ : TruncationPiece X} {K : D Λ X}, TruncationPiece.IsPieceTriple s₁ s₂ s₃ → Bdd K →
    ∃ c, IsDist (TruncationPiece.lo s₂ s₁ (DerivedArrowOver.id K)) (TruncationPiece.lo s₃ s₂ (DerivedArrowOver.id K)) c
  nat : ∀ {X Y : SmallScheme₂} {g : Y ⟶ X} {s₁ s₂ s₃ : TruncationPiece X} {s₁' s₂' s₃' : TruncationPiece Y} {K : D Λ X} {K' : D Λ Y} (φ : DerivedArrowOver g 0 K' K) (c c'),
    TruncationPiece.IsPieceTriple s₁ s₂ s₃ → TruncationPiece.IsPieceTriple s₁' s₂' s₃' → s₁'.TruncationPieceLeOver g s₁ → s₂'.TruncationPieceLeOver g s₂ → s₃'.TruncationPieceLeOver g s₃ → Bdd K' → Bdd K →
    IsDist (TruncationPiece.lo s₂ s₁ (DerivedArrowOver.id K)) (TruncationPiece.lo s₃ s₂ (DerivedArrowOver.id K)) c → IsDist (TruncationPiece.lo s₂' s₁' (DerivedArrowOver.id K')) (TruncationPiece.lo s₃' s₂' (DerivedArrowOver.id K')) c' →
    c'.comp (TruncationPiece.lo s₃' s₃ φ) g 1 = (TruncationPiece.lo s₁' s₁ φ).comp c g 1
  isoL : ∀ {X : SmallScheme₂} {s' s : TruncationPiece X} {K : D Λ X} (S : Set X), s'.TruncationPieceLeOver (𝟙 X) s → Bdd K → s'.F = s.F → s'.Y = s.Y →
    VanOn K Sᶜ → s'.L ∩ S = s.L ∩ S → (TruncationPiece.lo s' s (DerivedArrowOver.id K)).IsCartesianOfDegree
  isoF : ∀ {X : SmallScheme₂} (s : TruncationPiece X) (t : ClosedPair X) {K : D Λ X}, Bdd K → (s.Y : Set X) = s.Fᶜ → t.T = s.t.T → t.T' = s.t.T' ∪ s.F →
    (TruncationPiece.cut t).TruncationPieceLeOver (𝟙 X) s ∧ (TruncationPiece.lo (TruncationPiece.cut t) s (DerivedArrowOver.id K)).IsCartesianOfDegree
  isoY : ∀ {X : SmallScheme₂} {s' s : TruncationPiece X} {K : D Λ X}, s'.TruncationPieceLeOver (𝟙 X) s → Bdd K → s'.F = s.F → s'.Y ≤ s.Y →
    (s.Y : Set X) ∩ s.t.T ⊆ s'.Y → s'.L = s.L → (TruncationPiece.lo s' s (DerivedArrowOver.id K)).IsCartesianOfDegree
  cut : ∀ {X : SmallScheme₂} (t : ClosedPair X) {K : D Λ X}, Bdd K → ∃ e : DerivedArrowOver (𝟙 X) 0 ((TruncationPiece.cut t).ob K) (LocalisedObject t K), e.IsCartesianOfDegree ∧
    ((TruncationPiece.cut t).res K).comp e (TruncationPiece.cut t).Y.ι 0 = DerivedArrowOver.cartesianArrow _ _
def ForallTraits (l : ℕ) (P : ∀ (O K : Type) [CommRing O] [Field K] [Algebra O K] [Trait O K], Prop) : Prop :=
  ∀ (O K : Type) [CommRing O] [Field K] [CharZero K] [Algebra O K] [Trait O K], IsUnit (l : O) → LiftP O K → P O K
variable (l : ℕ)
def ModelProperties : Prop := ForallTraits l fun O K _ _ _ _ =>
  (∀ A : IntegralModel₂ O K, TopologicalSpace.NoetherianSpace A.M ∧ IsQuasiCompactSeparated A.G ∧ (A.Ψ Λ).IsGE 0 ∧ (A.φΨ Λ).IsPush ∧
    (∀ x : A.SpecialFibrePoints₂, x.pt ∈ A.sp ∧ IsClosed ({x.pt} : Set A.M)) ∧ Function.Injective (SpecialFibrePoints₂.pt : A.SpecialFibrePoints₂ → A.M) ∧
    Function.Injective (Pt.gen : A.Pt → _) ∧
    (∀ (U : A.M.Opens) (y : A.Pt), y.red.pt ∈ U ↔ ⊤ ≤ y.1 ⁻¹ᵁ U) ∧
    ∀ (T : Set A.M), IsLocallyClosed T → T ⊆ A.sp → T.Nonempty → ∃ y : A.Pt, y.red.pt ∈ T) ∧
  (∀ A : IntegralModel₂ O K, A.QP → A.HasProperBaseChange Λ) ∧
  (∀ (A : IntegralModel₂ O K) (μ : ModelModification Λ A), (A.HasProperBaseChange Λ → μ.B.HasProperBaseChange Λ) ∧ Function.Bijective (fun y : μ.B.Pt => y.map μ.a μ.ov) ∧
    (psi Λ μ.a μ.d μ.w).IsPush) ∧
  (∀ (A' A : IntegralModel₂ O K) (a : A'.M ⟶ A.M) (d : A'.G ⟶ A.G) (w : d ≫ A.g = A'.g ≫ a),
    (A'.φΨ Λ).comp (psi Λ a d w) (A'.g ≫ a) 0 = (DerivedArrowOver.u d).comp (A.φΨ Λ) (A'.g ≫ a) 0 w ∧
    (a ≫ A.f = A'.f → IsPullback A'.g d a A.g ∧ a ⁻¹' A.sp = A'.sp)) ∧
  ∀ (A : IntegralModel₂ O K) ⦃V : SmallScheme₂⦄ (v : V ⟶ A.M) [IsOpenImmersion v] [Smooth (v ≫ A.f)] (η : DerivedArrowOver (𝟙 A.M) 0 (A.Ψ Λ) (done Λ A.M)),
    (A.φΨ Λ).comp η A.g 0 = DerivedArrowOver.u A.g → ((DerivedArrowOver.cartesianArrow v (A.Ψ Λ)).comp η v 0).IsCartesianOfDegree
def GcEx : Prop := ForallTraits l fun O K _ _ _ _ =>
  (∀ (A' A : IntegralModel₂ O K) (γ : ModelCorrespondence A' A) (μ' : ModelModification Λ A') (μ : ModelModification Λ A), ∃ G : WeightedCorrespondence μ'.B μ.B,
    (∀ y' y, G.Rel y' y ↔ γ.Rel (y'.map μ'.a μ'.ov) (y.map μ.a μ.ov)) ∧
    (∀ y, (G.hk (Finsupp.single y 1)).mapDomain (fun y => y.map μ'.a μ'.ov) = γ.hk (Finsupp.single (y.map μ.a μ.ov) 1)) ∧
    (∀ y, (G.kh (Finsupp.single y 1)).mapDomain (fun y => y.map μ.a μ.ov) = γ.kh (Finsupp.single (y.map μ'.a μ'.ov) 1)) ∧
    (∀ x, G.w x = 1) ∧ ∃ e : G.E ≅ γ.C.G, G.e ≫ G.d₁ ≫ μ'.d = e.hom ≫ γ.d₁ ∧ G.e ≫ G.d₂ ≫ μ.d = e.hom ≫ γ.d₂) ∧
  (∀ (A' A : IntegralModel₂ O K) (p : Cov A' A), ∃ γ : ModelCorrespondence A A', (∀ y y', γ.Rel y y' ↔ y'.map p.π p.ov = y) ∧
    (∀ y', γ.hk (Finsupp.single y' 1) = Finsupp.single (y'.map p.π p.ov) 1) ∧
    ∃ e : γ.C.G ≅ A'.G, γ.d₁ = e.hom ≫ p.d ∧ γ.d₂ = e.hom) ∧
  (∀ (A' A : IntegralModel₂ O K) (γ : WeightedCorrespondence A' A) (s' : TruncationPiece A'.M) (s : TruncationPiece A.M), s.F ⊆ A.sp → s'.F ⊆ A'.sp → A'.spᶜ ⊆ s'.Y →
    s.t.T ⊆ A.sp → s.t.T' ⊆ A.sp →
    (∀ y' y, γ.Rel y' y → (y.red.pt ∈ s.F → y'.red.pt ∈ s'.F) ∧ (y.red.pt ∈ s.Y → y'.red.pt ∉ s'.F →
      y'.red.pt ∈ s'.Y ∧ (y.red.pt ∈ s.t.T → y'.red.pt ∈ s'.t.T) ∧ (y.red.pt ∈ s.t.T' → y'.red.pt ∈ s'.t.T'))) →
    γ.Adm s' s) ∧
  ∀ (A' A : IntegralModel₂ O K) (γ : WeightedCorrespondence A' A), (∀ y, {z : γ.C.Pt | z.map γ.c₂ γ.o₂ = y}.Finite) ∧
    (∀ y y', γ.hk (Finsupp.single y 1) y' = γ.kh (Finsupp.single y' 1) y) ∧
    (∀ y y', γ.hk (Finsupp.single y 1) y' ≠ 0 → γ.Rel y' y) ∧ γ.flip.hk = γ.kh
def OpDef : Prop := ForallTraits l fun O K _ _ _ _ => ∀ (A' A : IntegralModel₂ O K) (γ : WeightedCorrespondence A' A), A'.HasProperBaseChange Λ → UniversalPushforwardBaseChange Λ γ.c₂ ∧ γ.IsWeightedTrace Λ (γ.trG Λ) ∧
  (∃ χ : DerivedArrowOver A.g 0 (chosenDerivedPush γ.d₂ (done Λ γ.C.G)) (γ.PP Λ), χ.IsPush ∧
    (derivedPushArrow γ.d₂ _).comp χ (γ.C.g ≫ γ.c₂) 0 γ.w₂ = (γ.C.φΨ Λ).comp (derivedPushArrow γ.c₂ _) (γ.C.g ≫ γ.c₂) 0 ∧
    (A.φΨ Λ).comp (γ.tr Λ) A.g 0 = (γ.trG Λ).comp χ A.g 0) ∧
  (∀ x : Sp K ⟶ A.G, x ≫ A.fG = 𝟙 _ → IsWt (derivedPushArrow γ.d₂ (done Λ γ.C.G)) (γ.trG Λ) x fun z =>
    ((∑ᶠ x' : {x' : Sp K ⟶ γ.E // x' ≫ γ.e = z}, γ.w (x'.1 (closedPoint K)) : ℤ) : Λ)) ∧
  ∀ s' s, γ.Adm s' s → ∀ b y z, γ.IsOp Λ s' s b y z ↔ z = γ.op Λ s' s b y
def OpComp : Prop := ForallTraits l fun O K _ _ _ _ => ∀ (A'' A' A : IntegralModel₂ O K) (γ' : WeightedCorrespondence A'' A') (γ : WeightedCorrespondence A' A), A''.HasProperBaseChange Λ → A'.HasProperBaseChange Λ →
  ∃ δ : WeightedCorrespondence A'' A, (∀ y'' y, δ.Rel y'' y ↔ ∃ y', γ'.Rel y'' y' ∧ γ.Rel y' y) ∧ δ.hk = γ'.hk ∘ₗ γ.hk ∧
    (∀ z : δ.C.M, ∃ (z' : γ'.C.M) (z₀ : γ.C.M), γ'.c₁ z' = δ.c₁ z ∧ γ'.c₂ z' = γ.c₁ z₀ ∧ γ.c₂ z₀ = δ.c₂ z) ∧
    ∀ s'' s' s, γ'.Adm s'' s' → γ.Adm s' s → δ.Adm s'' s ∧ ∀ b, δ.op Λ s'' s b = γ.op Λ s' s b ∘ₗ γ'.op Λ s'' s' b
def OpLin : Prop := ForallTraits l fun O K _ _ _ _ => ∀ (A' A : IntegralModel₂ O K) (γ γ' : WeightedCorrespondence A' A) (a a' : ℤ), A'.HasProperBaseChange Λ →
  ∃ δ : WeightedCorrespondence A' A, (∀ y' y, δ.Rel y' y ↔ γ.Rel y' y ∨ γ'.Rel y' y) ∧ δ.hk = a • γ.hk + a' • γ'.hk ∧
    ∀ s' s, γ.Adm s' s → γ'.Adm s' s → δ.Adm s' s ∧ ∀ b, δ.op Λ s' s b = a • γ.op Λ s' s b + a' • γ'.op Λ s' s b
def OpZero : Prop := ForallTraits l fun O K _ _ _ _ => ∀ (A' A : IntegralModel₂ O K) (γ : WeightedCorrespondence A' A), A'.HasProperBaseChange Λ → γ.hk = 0 →
  ∀ s' s, γ.Adm s' s → s.t.T ⊆ A.sp → ∀ b, γ.op Λ s' s b = 0
def OperatorDiagonal : Prop := ForallTraits l fun O K _ _ _ _ =>
  (∀ A : IntegralModel₂ O K, ∃ δ : WeightedCorrespondence A A, (∀ y' y, δ.Rel y' y ↔ y' = y) ∧ δ.hk = LinearMap.id ∧
    ∀ s' s, (δ.Adm s' s ↔ s.TruncationPieceLeOver (𝟙 _) s') ∧ (s.TruncationPieceLeOver (𝟙 _) s' → ∀ b, δ.op Λ s' s b = dgo Λ A s' s b)) ∧
  (∀ (A' A : IntegralModel₂ O K) (γ : WeightedCorrespondence A' A), A'.HasProperBaseChange Λ → ∀ s₁' s' s s₁, s'.TruncationPieceLeOver (𝟙 _) s₁' → γ.Adm s' s → s₁.TruncationPieceLeOver (𝟙 _) s →
    γ.Adm s₁' s₁ ∧ ∀ b, γ.op Λ s₁' s₁ b = dgo Λ A s s₁ b ∘ₗ γ.op Λ s' s b ∘ₗ dgo Λ A' s₁' s' b) ∧
  ∃ del : ∀ (A : IntegralModel₂ O K) (s₃ s₁ : TruncationPiece A.M) (b : ℤ), HS Λ A s₃ b →ₗ[Λ] HS Λ A s₁ (b + 1),
    (∀ A s₁ s₂ s₃, TruncationPiece.IsPieceTriple s₁ s₂ s₃ → ∀ b, Function.Exact (dgo Λ A s₁ s₂ b) (dgo Λ A s₂ s₃ b) ∧
      Function.Exact (dgo Λ A s₂ s₃ b) (del A s₃ s₁ b) ∧ Function.Exact (del A s₃ s₁ b) (dgo Λ A s₁ s₂ (b + 1))) ∧
    ∀ (A' A : IntegralModel₂ O K) (γ : WeightedCorrespondence A' A), A'.HasProperBaseChange Λ → ∀ s₁' s₂' s₃' s₁ s₂ s₃, TruncationPiece.IsPieceTriple s₁' s₂' s₃' → TruncationPiece.IsPieceTriple s₁ s₂ s₃ →
      γ.Adm s₁' s₁ → γ.Adm s₂' s₂ → γ.Adm s₃' s₃ → ∀ b,
      del A s₃ s₁ b ∘ₗ γ.op Λ s₃' s₃ b = γ.op Λ s₁' s₁ (b + 1) ∘ₗ del A' s₃' s₁' b
def spP {O K : Type} [CommRing O] [Field K] [Algebra O K] [Trait O K] (A : IntegralModel₂ O K) : ClosedPair A.M := ClosedPair.cl A.sp A.isClosed_sp₂
def OpGen : Prop := ForallTraits l fun O K _ _ _ _ =>
  (∃ e : ∀ (A : IntegralModel₂ O K) (b : ℤ), EtaleHypercohomology (done Λ A.G) b ≃ₗ[Λ] HS Λ A (TruncationPiece.all _) b,
    ∀ (A' A : IntegralModel₂ O K) (γ : WeightedCorrespondence A' A), A'.HasProperBaseChange Λ → (∀ x, γ.w x = 1) → γ.Adm (TruncationPiece.all _) (TruncationPiece.all _) ∧
      ∀ b T, IsPullPushOperator Λ (γ.e ≫ γ.d₁) (γ.e ≫ γ.d₂) b T → ∀ z, γ.op Λ (TruncationPiece.all _) (TruncationPiece.all _) b (e A' b z) = e A b (T z)) ∧
  (∀ (A : IntegralModel₂ O K) [Smooth A.f], SpecialFibreRestrictionInjective Λ A → ∀ b, Function.Injective (dgo Λ A (TruncationPiece.all _) (TruncationPiece.cut (spP A)) b)) ∧
  ∀ (A : IntegralModel₂ O K) (n : ℕ) (s : TruncationPiece A.M) [Smooth (s.Y.ι ≫ A.f)], A.spᶜ ⊆ s.Y → s.F = (s.Y : Set A.M)ᶜ → s.t = spP A →
    ExtensionByZeroVanishingBelow Λ n A s.Y → ∀ b : ℤ, b < n → Subsingleton (HS Λ A s b)
def GenEq : Prop := ∀ (K : Type) [Field K] [IsAlgClosed K] ⦃X' X : SmallScheme₂⦄ [IsQuasiCompactSeparated X'] [IsQuasiCompactSeparated X] (f' : X' ⟶ Sp K) (f : X ⟶ Sp K)
  [LocallyOfFiniteType f'] [LocallyOfFiniteType f],
  (∀ ⦃C : SmallScheme₂⦄ (d₁ : C ⟶ X') (d₂ : C ⟶ X) [IsFinite d₂] [Etale d₂] (b : ℤ), ∃! T, IsPullPushOperator Λ d₁ d₂ b T) ∧
  (∀ ⦃X'' C C' C'' : SmallScheme₂⦄ (d₁ : C ⟶ X') (d₂ : C ⟶ X) (d₁' : C' ⟶ X'') (d₂' : C' ⟶ X') [IsFinite d₂] [Etale d₂] [IsFinite d₂']
    [Etale d₂'] (q' : C'' ⟶ C') (q : C'' ⟶ C), IsPullback q' q d₂' d₁ → ∀ b T T', IsPullPushOperator Λ d₁ d₂ b T → IsPullPushOperator Λ d₁' d₂' b T' →
    IsPullPushOperator Λ (q' ≫ d₁') (q ≫ d₂) b (T ∘ₗ T')) ∧
  ∀ (ι : Type) [Fintype ι] (C : ι → SmallScheme₂) (d₁ : ∀ i, C i ⟶ X') (d₂ : ∀ i, C i ⟶ X) [∀ i, IsFinite (d₂ i)] [∀ i, Etale (d₂ i)]
    (a : ι → ℤ), (∀ i, d₁ i ≫ f' = d₂ i ≫ f) → (∀ (x' : Sp K ⟶ X') (x : Sp K ⟶ X), x ≫ f = 𝟙 _ →
      ∑ i, a i * (Nat.card {z : Sp K ⟶ C i // z ≫ d₁ i = x' ∧ z ≫ d₂ i = x} : ℤ) = 0) →
    ∀ (b : ℤ) (T : ι → EtaleHypercohomology (done Λ X') b →ₗ[Λ] EtaleHypercohomology (done Λ X) b), (∀ i, IsPullPushOperator Λ (d₁ i) (d₂ i) b (T i)) → ∑ i, a i • T i = 0
end NearbyCycles
end
end
section
open CategoryTheory Limits AlgebraicGeometry EtaleCohomologyTheory IsLocalRing
noncomputable section
namespace NearbyCycles
def UniformAbstractVanishing (Λ : Type) [CommRing Λ] (l : ℕ) : Prop := ∀ (O K : Type) [CommRing O] [Field K] [CharZero K] [Algebra O K]
  [Trait O K] (ν : TraitValuation O) (n q B r : ℕ) (S : Sys (K := K) ν n q B r) (A : IntegralModel₂ O K) (p : Cov S.X A),
  IsUnit (l : O) → ¬ l ∣ q → LiftP O K → A.QP → SmoothOfRelativeDimension n A.f → SpecialFibreRestrictionInjective Λ A → ExtensionByZeroVanishingBelow Λ n S.X (S.Y S.d₀) →
  ∀ b : ℤ, b < n → ∀ (R : Type 1) [CommRing R] (ρ : R →+* Module.End Λ (EtaleHypercohomology (done Λ S.X.G) b)) (t : S.Gn → R),
  (∀ g, MiddleDegreeVanishing.IsHecke Λ (S.U g).d₁ (S.U g).d₂ b (ρ (t g))) →
  ∀ ⦃P : D Λ A.G⦄ (φ : DerivedArrowOver p.d 0 (done Λ S.X.G) P) (hφ : φ.IsPush) (τ : DerivedArrowOver (𝟙 A.G) 0 (done Λ A.G) P), IsTr φ τ →
  ∀ z, ∃ m : ℕ, ∀ f : MvPolynomial S.Gn ℤ,
    trL hφ τ b (ρ (MvPolynomial.aeval t f * (∏ g, t g) ^ m * MvPolynomial.aeval t S.Q ^ (2 * r * B)) z) = 0
end NearbyCycles
end
end
section
open CategoryTheory Limits AlgebraicGeometry EtaleCohomologyTheory IsLocalRing
noncomputable section
namespace NearbyCycles
open IntegralModel₂ MiddleDegreeVanishing
variable (Λ : Type) [CommRing Λ]
structure PieceBoundedness : Prop where
  bdd : ∀ {X : SmallScheme₂} (s : TruncationPiece X) {K : D Λ X} (a : ℤ), K.IsGE a → (s.ob K).IsGE a ∧ (s.inn K).IsGE a ∧ (s.mid K).IsGE a
  out : ∀ {X : SmallScheme₂} (s : TruncationPiece X) (K : D Λ X), IsSub s.F (s.out K)
  res : ∀ {X : SmallScheme₂} (s : TruncationPiece X) {K : D Λ X}, Bdd K → (s.res K).IsCartesianOfDegree
  adj : ∀ {X Y : SmallScheme₂} (s' : TruncationPiece Y) (g : Y ⟶ X) (m : ℤ) {K' : D Λ Y} (M : D Λ X), Bdd K' → VanOn ((derivedEtalePullback Λ g).obj M) s'.F →
    Function.Bijective fun ψ : DerivedArrowOver g m (s'.ob K') M => (s'.res K').comp ψ (s'.Y.ι ≫ g) m
  le_comp : ∀ {X Y Z : SmallScheme₂} {s'' : TruncationPiece Z} {s' : TruncationPiece Y} {s : TruncationPiece X} {g : Z ⟶ Y} {g' : Y ⟶ X},
    s''.TruncationPieceLeOver g s' → s'.TruncationPieceLeOver g' s → s''.TruncationPieceLeOver (g ≫ g') s
  cut : ∀ {X : SmallScheme₂} (t : ClosedPair X) {K : D Λ X}, Bdd K → ∃ e : DerivedArrowOver (𝟙 X) 0 ((TruncationPiece.cut t).ob K) (LocalisedObject t K), e.IsCartesianOfDegree ∧
    ((TruncationPiece.cut t).res K).comp e (TruncationPiece.cut t).Y.ι 0 = DerivedArrowOver.cartesianArrow _ _
structure PieceMapLinearity : Prop where
  isLo : ∀ {X Y : SmallScheme₂} {s' : TruncationPiece Y} {g : Y ⟶ X} {s : TruncationPiece X} {m : ℤ} {K' : D Λ Y} {K : D Λ X} (φ : DerivedArrowOver g m K' K),
    s'.TruncationPieceLeOver g s → Bdd K' → Bdd K → ∀ ψ, TruncationPiece.IsLo φ ψ ↔ ψ = TruncationPiece.lo s' s φ
  comp : ∀ {X Y Z : SmallScheme₂} {s'' : TruncationPiece Z} {s' : TruncationPiece Y} {s : TruncationPiece X} {g : Z ⟶ Y} {g' : Y ⟶ X} (gg : Z ⟶ X) (hg : g ≫ g' = gg)
    {m m' n : ℤ} (hn : m + m' = n) {K'' : D Λ Z} {K' : D Λ Y} {K : D Λ X} (φ : DerivedArrowOver g m K'' K') (ψ : DerivedArrowOver g' m' K' K),
    s''.TruncationPieceLeOver g s' → s'.TruncationPieceLeOver g' s → Bdd K'' → Bdd K' → Bdd K →
    (TruncationPiece.lo s'' s' φ).comp (TruncationPiece.lo s' s ψ) gg n = TruncationPiece.lo s'' s (φ.comp ψ gg n)
  id : ∀ {X : SmallScheme₂} (s : TruncationPiece X) {K : D Λ X}, Bdd K → TruncationPiece.lo s s (DerivedArrowOver.id K) = DerivedArrowOver.id _
  lin : ∀ {X Y : SmallScheme₂} {s' : TruncationPiece Y} {g : Y ⟶ X} {s : TruncationPiece X} {m : ℤ} {K' : D Λ Y} {K : D Λ X} (a b : Λ) (φ ψ : DerivedArrowOver g m K' K),
    s'.TruncationPieceLeOver g s → Bdd K' → Bdd K → TruncationPiece.lo s' s (a • φ + b • ψ) = a • TruncationPiece.lo s' s φ + b • TruncationPiece.lo s' s ψ
  zero : ∀ {X Y V : SmallScheme₂} {s' : TruncationPiece Y} {g : Y ⟶ X} {s : TruncationPiece X} {m : ℤ} {K' : D Λ Y} {K : D Λ X} (φ : DerivedArrowOver g m K' K)
    (v : V ⟶ Y) [IsOpenImmersion v], s'.TruncationPieceLeOver g s → Bdd K' → Bdd K → (s'.Y : Set Y) ∩ s'.t.T ⊆ Set.range v →
    (DerivedArrowOver.cartesianArrow v K').comp φ (v ≫ g) m = 0 → TruncationPiece.lo s' s φ = 0
structure PiecePushforward : Prop where
  push : ∀ {X Y : SmallScheme₂} [IsQuasiCompactSeparated X] [IsQuasiCompactSeparated Y] {g : Y ⟶ X} (s : TruncationPiece X) {m : ℤ} {K' : D Λ Y} {K : D Λ X} (φ : DerivedArrowOver g m K' K),
    UniversalPushforwardBaseChange Λ g → Bdd K' → φ.IsPush → (TruncationPiece.lo (s.pre g) s φ).IsPush
  cartesianEtalePushforward : ∀ {X Y : SmallScheme₂} {g : Y ⟶ X} [Etale g] (s : TruncationPiece X) {m : ℤ} {K' : D Λ Y} {K : D Λ X} (φ : DerivedArrowOver g m K' K),
    Bdd K → φ.IsCartesianOfDegree → (TruncationPiece.lo (s.pre g) s φ).IsCartesianOfDegree
  isoL : ∀ {X : SmallScheme₂} {s' s : TruncationPiece X} {K : D Λ X} (S : Set X), s'.TruncationPieceLeOver (𝟙 X) s → Bdd K → s'.F = s.F → s'.Y = s.Y →
    VanOn K Sᶜ → s'.L ∩ S = s.L ∩ S → (TruncationPiece.lo s' s (DerivedArrowOver.id K)).IsCartesianOfDegree
  isoF : ∀ {X : SmallScheme₂} (s : TruncationPiece X) (t : ClosedPair X) {K : D Λ X}, Bdd K → (s.Y : Set X) = s.Fᶜ → t.T = s.t.T → t.T' = s.t.T' ∪ s.F →
    (TruncationPiece.cut t).TruncationPieceLeOver (𝟙 X) s ∧ (TruncationPiece.lo (TruncationPiece.cut t) s (DerivedArrowOver.id K)).IsCartesianOfDegree
  isoY : ∀ {X : SmallScheme₂} {s' s : TruncationPiece X} {K : D Λ X}, s'.TruncationPieceLeOver (𝟙 X) s → Bdd K → s'.F = s.F → s'.Y ≤ s.Y →
    (s.Y : Set X) ∩ s.t.T ⊆ s'.Y → s'.L = s.L → (TruncationPiece.lo s' s (DerivedArrowOver.id K)).IsCartesianOfDegree
structure PieceTriangleData : Prop where
  tri : ∀ {X : SmallScheme₂} {s₁ s₂ s₃ : TruncationPiece X} {K : D Λ X}, TruncationPiece.IsPieceTriple s₁ s₂ s₃ → Bdd K →
    ∃ c, IsDist (TruncationPiece.lo s₂ s₁ (DerivedArrowOver.id K)) (TruncationPiece.lo s₃ s₂ (DerivedArrowOver.id K)) c
  nat : ∀ {X Y : SmallScheme₂} {g : Y ⟶ X} {s₁ s₂ s₃ : TruncationPiece X} {s₁' s₂' s₃' : TruncationPiece Y} {K : D Λ X} {K' : D Λ Y} (φ : DerivedArrowOver g 0 K' K) (c c'),
    TruncationPiece.IsPieceTriple s₁ s₂ s₃ → TruncationPiece.IsPieceTriple s₁' s₂' s₃' → s₁'.TruncationPieceLeOver g s₁ → s₂'.TruncationPieceLeOver g s₂ → s₃'.TruncationPieceLeOver g s₃ → Bdd K' → Bdd K →
    IsDist (TruncationPiece.lo s₂ s₁ (DerivedArrowOver.id K)) (TruncationPiece.lo s₃ s₂ (DerivedArrowOver.id K)) c → IsDist (TruncationPiece.lo s₂' s₁' (DerivedArrowOver.id K')) (TruncationPiece.lo s₃' s₂' (DerivedArrowOver.id K')) c' →
    c'.comp (TruncationPiece.lo s₃' s₃ φ) g 1 = (TruncationPiece.lo s₁' s₁ φ).comp c g 1
theorem pieceCalculus_of (a : PieceBoundedness Λ) (b : PieceMapLinearity Λ) (c : PiecePushforward Λ) (d : PieceTriangleData Λ) : PieceCalculus Λ :=
  ⟨a.bdd, a.out, a.res, a.adj, b.isLo, a.le_comp, b.comp, b.id, b.lin, c.push, c.cartesianEtalePushforward, b.zero, d.tri, d.nat, c.isoL, c.isoF,
    c.isoY, a.cut⟩
def TrVal : Prop := ∀ (O K : Type) [CommRing O] [Field K] [Algebra O K] [Trait O K], LiftP O K →
  (∀ a b : O, a ∣ b ∨ b ∣ a) ∧ ¬ IsField O
def PointLiftingOverAlgebraicNumbers : Prop := ∀ (O K : Type) [CommRing O] [Field K] [CharZero K] [Algebra.IsAlgebraic ℚ K] [Algebra O K] [Trait O K],
  ¬ IsField O → LiftP O K
variable (l : ℕ)
def ModelBasicProperties : Prop := ForallTraits l fun O K _ _ _ _ =>
  (∀ A : IntegralModel₂ O K, TopologicalSpace.NoetherianSpace A.M ∧ IsQuasiCompactSeparated A.G ∧ (A.Ψ Λ).IsGE 0 ∧ (A.φΨ Λ).IsPush ∧
    (∀ x : A.SpecialFibrePoints₂, x.pt ∈ A.sp ∧ IsClosed ({x.pt} : Set A.M)) ∧ Function.Injective (SpecialFibrePoints₂.pt : A.SpecialFibrePoints₂ → A.M) ∧
    Function.Injective (Pt.gen : A.Pt → _) ∧
    (∀ (U : A.M.Opens) (y : A.Pt), y.red.pt ∈ U ↔ ⊤ ≤ y.1 ⁻¹ᵁ U) ∧
    ∀ (T : Set A.M), IsLocallyClosed T → T ⊆ A.sp → T.Nonempty → ∃ y : A.Pt, y.red.pt ∈ T) ∧
  (∀ (A' A : IntegralModel₂ O K) (a : A'.M ⟶ A.M) (d : A'.G ⟶ A.G) (w : d ≫ A.g = A'.g ≫ a),
    (A'.φΨ Λ).comp (psi Λ a d w) (A'.g ≫ a) 0 = (DerivedArrowOver.u d).comp (A.φΨ Λ) (A'.g ≫ a) 0 w ∧
    (a ≫ A.f = A'.f → IsPullback A'.g d a A.g ∧ a ⁻¹' A.sp = A'.sp)) ∧
  (∀ (A : IntegralModel₂ O K) ⦃V : SmallScheme₂⦄ (v : V ⟶ A.M) [IsOpenImmersion v] [Smooth (v ≫ A.f)] (η : DerivedArrowOver (𝟙 A.M) 0 (A.Ψ Λ) (done Λ A.M)),
    (A.φΨ Λ).comp η A.g 0 = DerivedArrowOver.u A.g → ((DerivedArrowOver.cartesianArrow v (A.Ψ Λ)).comp η v 0).IsCartesianOfDegree) ∧
  ∀ (A' A : IntegralModel₂ O K) (a : A'.M ⟶ A.M) [IsProper a] (h : a ≫ A.f = A'.f) (y : A.Pt) (x : Sp K ⟶ A'.G),
    x ≫ A'.g ≫ a = y.gen ≫ A.g → ∃! z : A'.Pt, z.gen = x ∧ z.map a h = y
def MdB : Prop := ForallTraits l fun O K _ _ _ _ => (∀ A : IntegralModel₂ O K, A.QP → A.HasProperBaseChange Λ) ∧
  ∀ (A : IntegralModel₂ O K) (μ : ModelModification Λ A), (A.HasProperBaseChange Λ → μ.B.HasProperBaseChange Λ) ∧ Function.Bijective (fun y : μ.B.Pt => y.map μ.a μ.ov) ∧
    (psi Λ μ.a μ.d μ.w).IsPush
theorem mdApi_of (a : ModelBasicProperties Λ l) (b : MdB Λ l) : ModelProperties Λ l := fun O K _ _ _ _ _ h h' =>
  ⟨(a O K h h').1, (b O K h h').1, (b O K h h').2, (a O K h h').2.1, (a O K h h').2.2.1⟩
def ImgEx : Prop := ForallTraits l fun O K _ _ _ _ => ∀ (A' A : IntegralModel₂ O K) ⦃B E : SmallScheme₂⦄ (a₁ : B ⟶ A'.M) (a₂ : B ⟶ A.M) [IsProper a₁]
  [IsProper a₂] (k : E ⟶ B) (e₁ : E ⟶ A'.G) (e₂ : E ⟶ A.G) [IsFinite e₁] [Etale e₁] [IsFinite e₂] [Etale e₂]
  (w : LocallyConstant E ℤ), a₁ ≫ A'.f = a₂ ≫ A.f → e₁ ≫ A'.g = k ≫ a₁ → e₂ ≫ A.g = k ≫ a₂ →
  ∃ (γ : WeightedCorrespondence A' A) (ε : γ.E ≅ E), γ.e ≫ γ.d₁ = ε.hom ≫ e₁ ∧ γ.e ≫ γ.d₂ = ε.hom ≫ e₂ ∧ (∀ x, γ.w x = w (ε.hom x)) ∧
    ∀ z : γ.C.M, ∃ z' : B, a₁ z' = γ.c₁ z ∧ a₂ z' = γ.c₂ z
def GcPt : Prop := ForallTraits l fun O K _ _ _ _ => ∀ (A' A : IntegralModel₂ O K) (γ : WeightedCorrespondence A' A), IsFinite γ.d₁ ∧ IsFinite γ.d₂ ∧ IsFinite γ.e ∧
  IsQuasiCompactSeparated γ.E ∧ (∀ y' y, γ.Rel y' y ↔ ∃ x : Sp K ⟶ γ.E, x ≫ γ.e ≫ γ.d₁ = y'.gen ∧ x ≫ γ.e ≫ γ.d₂ = y.gen) ∧
  (∀ (y : A.Pt), {x : Sp K ⟶ γ.E | x ≫ γ.e ≫ γ.d₂ = y.gen}.Finite ∧
    ∀ x : Sp K ⟶ γ.E, x ≫ γ.e ≫ γ.d₂ = y.gen → ∃! y' : A'.Pt, x ≫ γ.e ≫ γ.d₁ = y'.gen) ∧
  ∀ y' y, γ.hk (Finsupp.single y 1) y' =
    ∑ᶠ x : {x : Sp K ⟶ γ.E // x ≫ γ.e ≫ γ.d₁ = y'.gen ∧ x ≫ γ.e ≫ γ.d₂ = y.gen}, γ.w (x.1 (closedPoint K))
variable {Λ}
structure CorrespondenceZigzag {X' X : SmallScheme₂} (K' : D Λ X') (K : D Λ X) where
  C : SmallScheme₂
  [qs : IsQuasiCompactSeparated C]
  a₁ : C ⟶ X'
  a₂ : C ⟶ X
  pbc : UniversalPushforwardBaseChange Λ a₂
  Q : D Λ C
  bdd : Bdd Q
  α : DerivedArrowOver a₁ 0 Q K'
  P : D Λ X
  φ : DerivedArrowOver a₂ 0 Q P
  hφ : φ.IsPush
  τ : DerivedArrowOver (𝟙 X) 0 K P
attribute [instance] CorrespondenceZigzag.qs
namespace CorrespondenceZigzag
variable {X' X : SmallScheme₂} {K' : D Λ X'} {K : D Λ X} (ζ : CorrespondenceZigzag K' K)
def Adm (s' : TruncationPiece X') (s : TruncationPiece X) : Prop := (s.pre ζ.a₂).TruncationPieceLeOver ζ.a₁ s'
def IsOp (s' : TruncationPiece X') (s : TruncationPiece X) (b : ℤ) (y : EtaleHypercohomology (s'.ob K') b) (z : EtaleHypercohomology (s.ob K) b) : Prop :=
  ∃ w : EtaleHypercohomology (s.ob ζ.P) b, (TruncationPiece.lo (s.pre ζ.a₂) s ζ.φ).act w b = (TruncationPiece.lo (s.pre ζ.a₂) s' ζ.α).act y b ∧
    (TruncationPiece.lo s s ζ.τ).act w b = z
end CorrespondenceZigzag
def CorrespondenceZigzag.Pres {O K : Type} [CommRing O] [Field K] [Algebra O K] [Trait O K] {A' A : IntegralModel₂ O K} (ζ : CorrespondenceZigzag (A'.Ψ Λ) (A.Ψ Λ))
    (γ : WeightedCorrespondence A' A) : Prop :=
  ζ.a₁ ≫ A'.f = ζ.a₂ ≫ A.f ∧ ∃ (k : γ.E ⟶ ζ.C) (h₁ : k ≫ ζ.a₁ = (γ.e ≫ γ.d₁) ≫ A'.g) (h₂ : k ≫ ζ.a₂ = (γ.e ≫ γ.d₂) ≫ A.g)
    (κ : DerivedArrowOver k 0 (done Λ γ.E) ζ.Q) (P : D Λ A.G) (φ : DerivedArrowOver (γ.e ≫ γ.d₂) 0 (done Λ γ.E) P) (τE : DerivedArrowOver (𝟙 A.G) 0 (done Λ A.G) P)
    (η : DerivedArrowOver A.g 0 P ζ.P), κ.comp ζ.α (k ≫ ζ.a₁) 0 = (DerivedArrowOver.u (γ.e ≫ γ.d₁)).comp (A'.φΨ Λ) (k ≫ ζ.a₁) 0 h₁.symm ∧
    φ.IsPush ∧ IsTr φ τE ∧ φ.comp η (k ≫ ζ.a₂) 0 h₂.symm = ((γ.weightClass Λ).comp κ k 0).comp ζ.φ (k ≫ ζ.a₂) 0 ∧
    (A.φΨ Λ).comp ζ.τ A.g 0 = τE.comp η A.g 0
variable (Λ)
def ZigzagOperatorLaws : Prop := ∀ ⦃X' X : SmallScheme₂⦄ [IsQuasiCompactSeparated X] (K' : D Λ X') (K : D Λ X), Bdd K' → Bdd K →
  (∀ (ζ : CorrespondenceZigzag K' K) s' s, ζ.Adm s' s → ∀ b, ∃ T : EtaleHypercohomology (s'.ob K') b →ₗ[Λ] EtaleHypercohomology (s.ob K) b, ∀ y z, ζ.IsOp s' s b y z ↔ z = T y) ∧
  ∀ (ζ ζ' : CorrespondenceZigzag K' K) (h : ζ.C ⟶ ζ'.C) (h₁ : h ≫ ζ'.a₁ = ζ.a₁) (h₂ : h ≫ ζ'.a₂ = ζ.a₂) (β : DerivedArrowOver h 0 ζ.Q ζ'.Q)
    (χ : DerivedArrowOver (𝟙 X) 0 ζ.P ζ'.P), β.comp ζ'.α ζ.a₁ 0 = ζ.α → ζ.φ.comp χ ζ.a₂ 0 = β.comp ζ'.φ ζ.a₂ 0 →
    ζ.τ.comp χ (𝟙 X) 0 = ζ'.τ → ∀ s' s, ζ'.Adm s' s → ζ.Adm s' s ∧ ∀ b y z, ζ'.IsOp s' s b y z → ζ.IsOp s' s b y z
def ZigzagComposition : Prop := ∀ ⦃X'' X' X : SmallScheme₂⦄ [IsQuasiCompactSeparated X'] [IsQuasiCompactSeparated X] (K'' : D Λ X'') (K' : D Λ X') (K : D Λ X), Bdd K'' → Bdd K' → Bdd K →
  ∀ (ζ' : CorrespondenceZigzag K'' K') (ζ : CorrespondenceZigzag K' K) (ξ : CorrespondenceZigzag K'' K) (q' : ξ.C ⟶ ζ'.C) (q : ξ.C ⟶ ζ.C) (h₁ : q' ≫ ζ'.a₁ = ξ.a₁)
    (h₂ : q ≫ ζ.a₂ = ξ.a₂) (ψ : DerivedArrowOver q' 0 ξ.Q ζ'.Q) (N : D Λ ζ.C) (χ : DerivedArrowOver ζ.a₁ 0 N ζ'.P) (φ : DerivedArrowOver q 0 ξ.Q N)
    (t : DerivedArrowOver (𝟙 ζ.C) 0 ζ.Q N) (φ₂ : DerivedArrowOver ζ.a₂ 0 N ξ.P) (t₂ : DerivedArrowOver (𝟙 X) 0 ζ.P ξ.P), IsBC φ ζ'.φ ψ χ → φ.IsPush →
    ψ.comp ζ'.α ξ.a₁ 0 = ξ.α → t.comp χ ζ.a₁ 0 = ζ.α.comp ζ'.τ ζ.a₁ 0 → φ.comp φ₂ ξ.a₂ 0 = ξ.φ →
    ζ.φ.comp t₂ ζ.a₂ 0 = t.comp φ₂ ζ.a₂ 0 → ζ.τ.comp t₂ (𝟙 X) 0 = ξ.τ →
    ∀ s'' s' s, ζ'.Adm s'' s' → ζ.Adm s' s → ξ.Adm s'' s ∧
      ∀ b x y z, ζ'.IsOp s'' s' b x y → ζ.IsOp s' s b y z → ξ.IsOp s'' s b x z
def OperatorZigzag : Prop := ForallTraits l fun O K _ _ _ _ => ∀ (A' A : IntegralModel₂ O K) (γ : WeightedCorrespondence A' A) (ζ : CorrespondenceZigzag (A'.Ψ Λ) (A.Ψ Λ)), A'.HasProperBaseChange Λ →
  ζ.Pres γ → ∀ s' s, γ.Adm s' s → ζ.Adm s' s → ∀ b y z, ζ.IsOp s' s b y z ↔ z = γ.op Λ s' s b y
def TraceProperties : Prop :=
  (∀ ⦃C X C' X' : SmallScheme₂⦄ {c : C ⟶ X} {c' : C' ⟶ X'} {g' : C' ⟶ C} {g : X' ⟶ X} {P : D Λ X} {P' : D Λ X'}
    (φ : DerivedArrowOver c 0 (done Λ C) P) (φ' : DerivedArrowOver c' 0 (done Λ C') P') (χ : DerivedArrowOver g 0 P' P) (τ : DerivedArrowOver (𝟙 X) 0 (done Λ X) P)
    (τ' : DerivedArrowOver (𝟙 X') 0 (done Λ X') P'), IsBC φ' φ (DerivedArrowOver.u g') χ → τ'.comp χ g 0 = (DerivedArrowOver.u g).comp τ g 0 → IsTr φ τ → IsTr φ' τ') ∧
  (∀ ⦃C' C X : SmallScheme₂⦄ (c' : C' ⟶ C) (c : C ⟶ X) [IsFinite c'] [Etale c'] [IsFinite c] [Etale c] {P' : D Λ C} {P P'' : D Λ X}
    (φ' : DerivedArrowOver c' 0 (done Λ C') P') (τ' : DerivedArrowOver (𝟙 C) 0 (done Λ C) P') (φ : DerivedArrowOver c 0 (done Λ C) P) (τ : DerivedArrowOver (𝟙 X) 0 (done Λ X) P)
    (ψ : DerivedArrowOver c 0 P' P'') (t : DerivedArrowOver (𝟙 X) 0 P P''), φ'.IsPush → IsTr φ' τ' → φ.IsPush → IsTr φ τ → ψ.IsPush →
    φ.comp t c 0 = τ'.comp ψ c 0 → IsTr (φ'.comp ψ (c' ≫ c) 0) (τ.comp t (𝟙 X) 0)) ∧
  (∀ ⦃C₁ C₂ C X : SmallScheme₂⦄ (i₁ : C₁ ⟶ C) (i₂ : C₂ ⟶ C) [IsOpenImmersion i₁] [IsOpenImmersion i₂] (c : C ⟶ X) [IsFinite c] [Etale c]
    {P₁ P₂ P : D Λ X} (φ₁ : DerivedArrowOver (i₁ ≫ c) 0 (done Λ C₁) P₁) (φ₂ : DerivedArrowOver (i₂ ≫ c) 0 (done Λ C₂) P₂) (φ : DerivedArrowOver c 0 (done Λ C) P)
    (τ₁ τ₂ τ) (r₁ : DerivedArrowOver (𝟙 X) 0 P₁ P) (r₂ : DerivedArrowOver (𝟙 X) 0 P₂ P), IsCompl (Set.range i₁) (Set.range i₂) → φ₁.IsPush → φ₂.IsPush →
    φ.IsPush → IsTr φ₁ τ₁ → IsTr φ₂ τ₂ → IsTr φ τ → φ₁.comp r₁ (i₁ ≫ c) 0 = (DerivedArrowOver.u i₁).comp φ (i₁ ≫ c) 0 →
    φ₂.comp r₂ (i₂ ≫ c) 0 = (DerivedArrowOver.u i₂).comp φ (i₂ ≫ c) 0 → τ = τ₁.comp r₁ (𝟙 X) 0 + τ₂.comp r₂ (𝟙 X) 0) ∧
  ∀ ⦃C X : SmallScheme₂⦄ (c : C ⟶ X) [IsIso c] {P : D Λ X} (φ : DerivedArrowOver c 0 (done Λ C) P) (τ : DerivedArrowOver (𝟙 X) 0 (done Λ X) P),
    φ.IsPush → (IsTr φ τ ↔ (DerivedArrowOver.u c).comp τ c 0 = φ)
end NearbyCycles
end
end
section
open CategoryTheory Limits AlgebraicGeometry EtaleCohomologyTheory IsLocalRing
noncomputable section
namespace NearbyCycles
open IntegralModel₂ MiddleDegreeVanishing
variable (Λ : Type) [CommRing Λ] (l : ℕ)
def ModEx : Prop := ForallTraits l fun O K _ _ _ _ => ∀ (ν : TraitValuation O) (A : IntegralModel₂ O K) (J : Type) (Δ : DegreeFunctions ν A J),
  (∀ (μ : ModelModification Λ A) (S : Finset (J × ℚ)), (∀ x ∈ S, 0 ≤ x.2) → ∃ (μ' : ModelModification Λ A) (_ : μ'.Over μ), (∀ x ∈ S, μ'.Cut Δ x.1 x.2) ∧
    (μ.Fine Δ → μ'.Fine Δ)) ∧
  (∀ (μ' μ : ModelModification Λ A) (o : μ'.Over μ), IsProper o.r ∧ IsIso o.d ∧ (∀ j r, μ.Cut Δ j r → μ'.Cut Δ j r) ∧
    (∀ T S, μ.Rep T S → μ'.Rep (o.r ⁻¹' T) S) ∧ (∀ (μ'' : ModelModification Λ A) (o' : μ''.Over μ'), ∃ o'' : μ''.Over μ, o''.r = o'.r ≫ o.r ∧
      ∀ s s' s'', s'.TruncationPieceLeOver o.r s → s''.TruncationPieceLeOver o'.r s' → ∀ b, o''.pul s s'' b = o'.pul s' s'' b ∘ₗ o.pul s s' b) ∧
    (∀ s b, Function.Bijective (o.pul s (s.pre o.r) b)) ∧
    ∃ γ : WeightedCorrespondence μ.B μ'.B, (∀ y y', γ.Rel y y' ↔ y.map μ.a μ.ov = y'.map μ'.a μ'.ov) ∧
      (∀ y y', y.map μ.a μ.ov = y'.map μ'.a μ'.ov → γ.hk (Finsupp.single y' 1) = Finsupp.single y 1) ∧
      ∀ s s', (γ.Adm s s' ↔ s'.TruncationPieceLeOver o.r s) ∧ (s'.TruncationPieceLeOver o.r s → ∀ b, γ.op Λ s s' b = o.pul s s' b)) ∧
  (∀ (μ : ModelModification Λ A) j r, μ.Cut Δ j r → (∃ T, μ.Rep T {y | (r : ℝ) < Δ.deg j y}) ∧ ∃ T, μ.Rep T {y | Δ.deg j y < r}) ∧
  (∀ (μ : ModelModification Λ A), (∃ o : μ.Over μ, o.r = 𝟙 _ ∧ ∀ s s' b, o.pul s s' b = dgo Λ μ.B s s' b) ∧
    ∀ μ₁ : ModelModification Λ A, ∃ μ' : ModelModification Λ A, Nonempty (μ'.Over μ) ∧ Nonempty (μ'.Over μ₁) ∧ (μ.Fine Δ → μ₁.Fine Δ → μ'.Fine Δ)) ∧
  (ModelModification.refl Λ A).Fine Δ ∧ (∀ j y, 0 ≤ Δ.deg j y) ∧
  ∀ (A₀ : IntegralModel₂ O K) (p : Cov A A₀) (μ₀ : ModelModification Λ A₀) (μ : ModelModification Λ A), ∃ (μ' : ModelModification Λ A) (_ : μ'.Over μ) (p' : Cov μ'.B μ₀.B),
    p'.π ≫ μ₀.a = μ'.a ≫ p.π ∧ ∀ (Y : A.M.Opens) (Y₀ : A₀.M.Opens), Y ≤ p.π ⁻¹ᵁ Y₀ → IsIso (μ₀.a ∣_ Y₀) →
      IsIso (μ.a ∣_ Y) → IsIso (μ'.a ∣_ Y)
def UniformStrictGrowth : Prop := ForallTraits l fun O K _ _ _ _ => ∀ (ν : TraitValuation O) (A : IntegralModel₂ O K) (J : Type) (Δ : DegreeFunctions ν A J) (γ : ModelCorrespondence A A) (j : J)
  (a b : ℚ), 0 ≤ a → (∀ y' y, γ.Rel y' y → (a : ℝ) ≤ Δ.deg j y → Δ.deg j y ≤ b → Δ.deg j y < Δ.deg j y') →
  ∃ ε : ℝ, 0 < ε ∧ ∀ y' y, γ.Rel y' y → (a : ℝ) ≤ Δ.deg j y → Δ.deg j y ≤ b → Δ.deg j y + ε ≤ Δ.deg j y'
def TruncationPiece.wt {X : SmallScheme₂} (s : TruncationPiece X) (t : ClosedPair X) : TruncationPiece X := ⟨s.F, s.cF, s.Y, s.dj, t⟩
def PzV : Prop := ForallTraits l fun O K _ _ _ _ => ∀ (ν : TraitValuation O) (A : IntegralModel₂ O K) (n : ℕ) [SmoothOfRelativeDimension n A.fG]
  (J : Type) (Δ : DegreeFunctions ν A J) (j : J) (r : ℚ) (μ : ModelModification Λ A) (W : Set μ.B.M), μ.Cut Δ j r →
  μ.Rep W {y | (r : ℝ) < Δ.deg j y} → ∃ e₀ : ℚ, 0 < e₀ ∧ ∀ (μ' : ModelModification Λ A) (o : μ'.Over μ) (e : ℚ) (T : Set μ'.B.M)
  (hT : μ'.Rep T {y | (r : ℝ) + e < Δ.deg j y}), e ≤ e₀ → ∀ (s : TruncationPiece μ.B.M), s.t.T ⊆ W → ∀ b,
  dgo Λ μ'.B ((s.pre o.r).wt ⟨(s.t.pre o.r).T, (s.t.pre o.r).T' ∪ T, (s.t.pre o.r).cT, (s.t.pre o.r).cT'.union hT.1⟩)
    (s.pre o.r) b = 0
def ModificationLimitVanishing : Prop := ForallTraits l fun O K _ _ _ _ => ∀ (ν : TraitValuation O) (A : IntegralModel₂ O K) (J : Type) (Δ : DegreeFunctions ν A J) (S : Finset J)
  (d : J → ℚ) (μ : ModelModification Λ A) (s s₀ : TruncationPiece μ.B.M), (∀ j ∈ S, μ.Cut Δ j (d j)) → μ.B.spᶜ ⊆ s₀.Y → s₀.F = s.F → s₀.Y ≤ s.Y →
  s₀.t = spP μ.B → (∀ y : μ.B.Pt, y.red.pt ∈ s.Y → (∀ j ∈ S, Δ.deg j (y.map μ.a μ.ov) ≤ d j) ∧
    (y.red.pt ∈ s₀.Y ↔ ∀ j ∈ S, Δ.deg j (y.map μ.a μ.ov) = d j)) → ∀ b : ℤ,
  (∀ z : HS Λ μ.B s₀ b, ∃ c₀ : ℚ, 0 < c₀ ∧ ∀ (μ' : ModelModification Λ A) (o : μ'.Over μ) (c : ℚ) (T : Set μ'.B.M)
    (hT : μ'.Rep T {y | ∀ j ∈ S, (d j : ℝ) - c < Δ.deg j y}), 0 < c → c ≤ c₀ →
    o.pul s₀ (s₀.pre o.r) b z ∈ Set.range (dgo Λ μ'.B ((s.pre o.r).wt (ClosedPair.cl T hT.1)) (s₀.pre o.r) b)) ∧
  ∀ (c₁ : ℚ), 0 < c₁ → s.t.T' = ∅ → μ.Rep s.t.T {y | ∀ j ∈ S, (d j : ℝ) - c₁ < Δ.deg j y} →
    ∀ x : HS Λ μ.B s b, dgo Λ μ.B s s₀ b x = 0 → ∃ c₀ : ℚ, 0 < c₀ ∧ ∀ (μ' : ModelModification Λ A) (o : μ'.Over μ) (c : ℚ)
    (T : Set μ'.B.M) (hT : μ'.Rep T {y | ∀ j ∈ S, (d j : ℝ) - c < Δ.deg j y}), 0 < c → c ≤ c₀ →
    o.pul s ((s.pre o.r).wt (ClosedPair.cl T hT.1)) b x = 0
section
variable {O K : Type} [CommRing O] [Field K] [Algebra O K] [Trait O K]
def IsSmoothLocusPiece (A : IntegralModel₂ O K) (s : TruncationPiece A.M) : Prop := s.F ⊆ A.sp ∧ A.spᶜ ⊆ s.Y ∧ s.t.T ⊆ A.sp ∧
  ∃ Y₀ : A.M.Opens, Smooth (Y₀.ι ≫ A.f) ∧ s.L ⊆ Y₀
def WeightedCorrespondence.HasFiniteTargets {A' A : IntegralModel₂ O K} (γ : WeightedCorrespondence A' A) (L' : Set A'.M) (L : Set A.M) : Prop := ∀ x : A.SpecialFibrePoints₂, x.pt ∈ L →
  {x' : A'.SpecialFibrePoints₂ | x'.pt ∈ L' ∧ ∃ y' y, γ.Rel y' y ∧ y'.red = x' ∧ y.red = x}.Finite
def DivLoc (A : IntegralModel₂ O K) (Y : A.M.Opens) (Z : Set A.M) : Prop :=
  ∀ x : A.SpecialFibrePoints₂, x.pt ∈ Y → x.pt ∈ Z → ∃ (W : A.M.Opens) (h : Γ(A.M, W)), x.pt ∈ W ∧
    (∀ x' : A.SpecialFibrePoints₂, x'.pt ∈ W → (x'.pt ∈ Z ↔ x'.pt ∉ A.M.basicOpen h)) ∧
    ∃ (ξ : Sp (DualNumber (ResidueField O)) ⟶ A.M) (hξ : ⊤ ≤ ξ ⁻¹ᵁ W),
      ξ ≫ A.f = specMapOfRingHom₂ ((algebraMap _ _).comp (residue O)) ∧
      specMapOfRingHom₂ (TrivSqZeroExt.fstHom (ResidueField O) _ _).toRingHom ≫ ξ = x.1 ∧ ξ.appLE W ⊤ hξ h ≠ 0
end
def LimitOperatorReducedCount : Prop := ForallTraits l fun O K _ _ _ _ =>
  ∃ Rl : ∀ (A' A : IntegralModel₂ O K) (s' : TruncationPiece A'.M) (s : TruncationPiece A.M), (∀ b, HS Λ A' s' b →ₗ[Λ] HS Λ A s b) → (A.SpecialFibrePoints₂ → A'.SpecialFibrePoints₂ →₀ ℤ) → Prop,
  (∀ A' A (γ : WeightedCorrespondence A' A) s' s ρ, A'.HasProperBaseChange Λ → IsSmoothLocusPiece A' s' → IsSmoothLocusPiece A s → γ.Adm s' s → γ.HasFiniteTargets s'.L s.Y →
    (∀ y : A.Pt, y.red.pt ∈ s.L → ∀ x' : A'.SpecialFibrePoints₂, x'.pt ∈ s'.L → ρ y.red x' = (γ.hk (Finsupp.single y 1)).mapDomain Pt.red x') →
    Rl A' A s' s (γ.op Λ s' s) ρ) ∧
  (∀ A'' A' A s'' s' s T' T ρ' ρ, A''.HasProperBaseChange Λ → A'.HasProperBaseChange Λ → Rl A'' A' s'' s' T' ρ' → Rl A' A s' s T ρ →
    (∀ x : A.SpecialFibrePoints₂, x.pt ∈ s.L → ∀ x' : A'.SpecialFibrePoints₂, x'.pt ∉ s'.L → ρ x x' = 0) →
    Rl A'' A s'' s (fun b => T b ∘ₗ T' b) fun x => lin ρ' (ρ x)) ∧
  (∀ A' A s' s T₁ T₂ ρ₁ ρ₂ (a₁ a₂ : ℤ), A'.HasProperBaseChange Λ → Rl A' A s' s T₁ ρ₁ → Rl A' A s' s T₂ ρ₂ →
    Rl A' A s' s (fun b => a₁ • T₁ b + a₂ • T₂ b) fun x => a₁ • ρ₁ x + a₂ • ρ₂ x) ∧
  (∀ A' A s' s T ρ, Rl A' A s' s T ρ → (∀ x : A.SpecialFibrePoints₂, x.pt ∈ s.L → ∀ x' : A'.SpecialFibrePoints₂, x'.pt ∈ s'.L → ρ x x' = 0) → ∀ b, T b = 0) ∧
  ∀ (B A : IntegralModel₂ O K) (p : Cov B A) (γ : WeightedCorrespondence A B) (s : TruncationPiece A.M) (s' : TruncationPiece B.M) (β : A.SpecialFibrePoints₂ → B.SpecialFibrePoints₂), A.HasProperBaseChange Λ → B.HasProperBaseChange Λ →
    IsSmoothLocusPiece A s → IsSmoothLocusPiece B s' → (∀ y y', γ.Rel y y' ↔ y'.map p.π p.ov = y) →
    (∀ y', γ.hk (Finsupp.single y' 1) = Finsupp.single (y'.map p.π p.ov) 1) → s'.TruncationPieceLeOver p.π s → s'.F = p.π ⁻¹' s.F →
    s'.Y ≤ p.π ⁻¹ᵁ s.Y → (s'.Y = p.π ⁻¹ᵁ s.Y ∨ p.π ⁻¹' s.Y ∩ closure s'.L ⊆ s'.L) →
    (∀ x' : B.SpecialFibrePoints₂, x'.pt ∈ s'.L → (x'.map p.π p.ov).pt ∈ s.L ∧ β (x'.map p.π p.ov) = x') →
    (∀ x : A.SpecialFibrePoints₂, x.pt ∈ s.L → (β x).pt ∈ s'.L ∧ (β x).map p.π p.ov = x) →
    ∃ T : ∀ b, HS Λ B s' b →ₗ[Λ] HS Λ A s b, (∀ b, T b ∘ₗ γ.op Λ s s' b = LinearMap.id ∧ γ.op Λ s s' b ∘ₗ T b = LinearMap.id) ∧
      Rl B A s' s T fun x => Finsupp.single (β x) 1
def ShK : Prop := ForallTraits l fun O K _ _ _ _ => ∀ (A : IntegralModel₂ O K) (γ : WeightedCorrespondence A A) (n : ℕ) (s s' : TruncationPiece A.M) (Z : Set A.M)
  [SmoothOfRelativeDimension n (s.Y.ι ≫ A.f)], A.HasProperBaseChange Λ → IsClosed Z → Z ⊆ A.sp → DivLoc A s.Y Z → s.F ⊆ A.sp → A.spᶜ ⊆ s.Y →
  s.t = spP A → s'.t = spP A → s'.F = s.F → (s'.Y : Set A.M) = (s.Y : Set A.M) \ Z → γ.Adm s s → γ.Adm s' s' →
  γ.HasFiniteTargets s.Y s.Y → γ.flip.HasFiniteTargets s.Y s.Y →
  (∀ y' y, γ.Rel y' y → y'.red.pt ∈ s.Y → y.red.pt ∈ s.Y → (y'.red.pt ∈ Z ↔ y.red.pt ∈ Z)) →
  (∀ y' : A.Pt, y'.red.pt ∈ s.Y → y'.red.pt ∈ Z → ∀ x : A.SpecialFibrePoints₂, x.pt ∈ s.Y →
    (γ.kh (Finsupp.single y' 1)).mapDomain Pt.red x = 0) →
  ∀ b z, γ.op Λ s' s' b z ∈ Set.range (dgo Λ A s s' b)
end NearbyCycles
end
end
section
open CategoryTheory Limits AlgebraicGeometry EtaleCohomologyTheory IsLocalRing
noncomputable section
namespace NearbyCycles
open IntegralModel₂ MiddleDegreeVanishing
variable (Λ : Type) [CommRing Λ] (l : ℕ)
def LimitOperatorReducedCountVariant : Prop := ForallTraits l fun O K _ _ _ _ =>
  ∃ Rl : ∀ (A' A : IntegralModel₂ O K) (s' : TruncationPiece A'.M) (s : TruncationPiece A.M), (∀ b, HS Λ A' s' b →ₗ[Λ] HS Λ A s b) → (A.SpecialFibrePoints₂ → A'.SpecialFibrePoints₂ →₀ ℤ) → Prop,
  (∀ A' A (γ : WeightedCorrespondence A' A) s' s ρ, A'.HasProperBaseChange Λ → IsSmoothLocusPiece A' s' → IsSmoothLocusPiece A s → γ.Adm s' s → γ.HasFiniteTargets s'.L s.Y →
    (∀ y : A.Pt, y.red.pt ∈ s.L → ∀ x' : A'.SpecialFibrePoints₂, x'.pt ∈ s'.L → ρ y.red x' = (γ.hk (Finsupp.single y 1)).mapDomain Pt.red x') →
    Rl A' A s' s (γ.op Λ s' s) ρ) ∧
  (∀ A'' A' A s'' s' s T' T ρ' ρ, A''.HasProperBaseChange Λ → A'.HasProperBaseChange Λ → Rl A'' A' s'' s' T' ρ' → Rl A' A s' s T ρ →
    (∀ x : A.SpecialFibrePoints₂, x.pt ∈ s.L → ∀ x' : A'.SpecialFibrePoints₂, x'.pt ∉ s'.L → ρ x x' = 0) →
    Rl A'' A s'' s (fun b => T b ∘ₗ T' b) fun x => lin ρ' (ρ x)) ∧
  (∀ A' A s' s T₁ T₂ ρ₁ ρ₂ (a₁ a₂ : ℤ), A'.HasProperBaseChange Λ → Rl A' A s' s T₁ ρ₁ → Rl A' A s' s T₂ ρ₂ →
    Rl A' A s' s (fun b => a₁ • T₁ b + a₂ • T₂ b) fun x => a₁ • ρ₁ x + a₂ • ρ₂ x) ∧
  (∀ A' A s' s T ρ, Rl A' A s' s T ρ → (∀ x : A.SpecialFibrePoints₂, x.pt ∈ s.L → ∀ x' : A'.SpecialFibrePoints₂, x'.pt ∈ s'.L → ρ x x' = 0) → ∀ b, T b = 0) ∧
  ∀ (B A : IntegralModel₂ O K) (p : Cov B A) (γ : WeightedCorrespondence A B) (s : TruncationPiece A.M) (s' : TruncationPiece B.M) (β : A.SpecialFibrePoints₂ → B.SpecialFibrePoints₂), A.HasProperBaseChange Λ → B.HasProperBaseChange Λ →
    IsSmoothLocusPiece A s → IsSmoothLocusPiece B s' → (∀ y y', γ.Rel y y' ↔ y'.map p.π p.ov = y) →
    (∀ y', γ.hk (Finsupp.single y' 1) = Finsupp.single (y'.map p.π p.ov) 1) → s'.TruncationPieceLeOver p.π s → γ.Adm s s' → s'.F = p.π ⁻¹' s.F →
    s'.Y ≤ p.π ⁻¹ᵁ s.Y → (s'.Y = p.π ⁻¹ᵁ s.Y ∨ p.π ⁻¹' s.Y ∩ closure s'.L ⊆ s'.L) →
    (∀ x' : B.SpecialFibrePoints₂, x'.pt ∈ s'.L → (x'.map p.π p.ov).pt ∈ s.L ∧ β (x'.map p.π p.ov) = x') →
    (∀ x : A.SpecialFibrePoints₂, x.pt ∈ s.L → (β x).pt ∈ s'.L ∧ (β x).map p.π p.ov = x) →
    ∃ T : ∀ b, HS Λ B s' b →ₗ[Λ] HS Λ A s b, (∀ b, T b ∘ₗ γ.op Λ s s' b = LinearMap.id ∧ γ.op Λ s s' b ∘ₗ T b = LinearMap.id) ∧
      Rl B A s' s T fun x => Finsupp.single (β x) 1
end NearbyCycles
end
end
section
open CategoryTheory Limits AlgebraicGeometry EtaleCohomologyTheory IsLocalRing
noncomputable section
namespace NearbyCycles
open IntegralModel₂ MiddleDegreeVanishing
structure NearbyCycleOperatorFacts (Λ : Type) [CommRing Λ] (l : ℕ) : Prop where
  pc : PieceCalculus Λ
  md : ModelProperties Λ l
  gc : GcEx Λ l
  od : OpDef Λ l
  operatorComposition : OpComp Λ l
  ol : OpLin Λ l
  oz : OpZero Λ l
  og : OperatorDiagonal Λ l
  gn : OpGen Λ l
  mo : ModEx Λ l
  um : UniformStrictGrowth l
  pz : PzV Λ l
  kl : ModificationLimitVanishing Λ l
  rl : LimitOperatorReducedCountVariant Λ l
  sh : ShK Λ l
structure AbstractPiece (P : Type) where
  F : Set P
  N : Set P
  T : Set P
  T' : Set P
  le : F ⊆ N
namespace AbstractPiece
variable {P P' : Type}
def L (a : AbstractPiece P) : Set P := a.Nᶜ ∩ (a.T \ a.T')
def Adm (R : P' → P → Prop) (a' : AbstractPiece P') (a : AbstractPiece P) : Prop := ∀ y' y, R y' y → (y ∈ a.F → y' ∈ a'.F) ∧
  (y ∉ a.N → y' ∉ a'.F → y' ∉ a'.N ∧ (y ∈ a.T → y' ∈ a'.T) ∧ (y ∈ a.T' → y' ∈ a'.T'))
def HasPieceMap (a' a : AbstractPiece P) : Prop := Adm Eq a' a
structure IsAbstractPieceTriple (a₁ a₂ a₃ : AbstractPiece P) : Prop where
  F₁ : a₁.F = a₂.F
  F₃ : a₃.F = a₂.F
  N₁ : a₁.N = a₂.N
  N₃ : a₃.N = a₂.N
  a : a₁.T = a₂.T
  b : a₃.T' = a₂.T'
  c : a₃.T = a₁.T'
  le₁ : a₂.T' ⊆ a₁.T'
  le₂ : a₁.T' ⊆ a₂.T
def cut (T T' : Set P) : AbstractPiece P := ⟨∅, ∅, T, T', subset_rfl⟩
end AbstractPiece
variable {Λ : Type} [CommRing Λ] {O K : Type} [CommRing O] [Field K] [Algebra O K] [Trait O K]
def ModelModification.Reps {A : IntegralModel₂ O K} (μ : ModelModification Λ A) (s : TruncationPiece μ.B.M) (a : AbstractPiece A.Pt) : Prop :=
  μ.Rep s.F a.F ∧ μ.Rep (s.Y : Set μ.B.M)ᶜ a.N ∧ μ.Rep s.t.T a.T ∧ μ.Rep s.t.T' a.T'
def IsLift {A' A : IntegralModel₂ O K} (γ : ModelCorrespondence A' A) (μ' : ModelModification Λ A') (μ : ModelModification Λ A) (G : WeightedCorrespondence μ'.B μ.B) : Prop :=
  (∀ y' y, G.Rel y' y ↔ γ.Rel (y'.map μ'.a μ'.ov) (y.map μ.a μ.ov)) ∧
  (∀ y, (G.hk (Finsupp.single y 1)).mapDomain (fun y => y.map μ'.a μ'.ov) = γ.hk (Finsupp.single (y.map μ.a μ.ov) 1)) ∧
  ∀ y, (G.kh (Finsupp.single y 1)).mapDomain (fun y => y.map μ.a μ.ov) = γ.kh (Finsupp.single (y.map μ'.a μ'.ov) 1)
def IsAct {A : IntegralModel₂ O K} {I : Type} (U : I → ModelCorrespondence A A) (μ : ModelModification Λ A) (s : TruncationPiece μ.B.M) (b : ℤ)
    (ρ : MvPolynomial I ℤ →+* Module.End Λ (HS Λ μ.B s b)) : Prop :=
  ∀ g G, IsLift (U g) μ μ G → ρ (MvPolynomial.X g) = G.op Λ s s b
def KillsAfterInverting {R M : Type*} [CommRing R] [AddCommGroup M] [Module Λ M] (ρ : R →+* Module.End Λ M) (u f : R) : Prop :=
  ∀ z, ∃ m : ℕ, ρ (u ^ m * f) z = 0
variable (Λ) in
def KlA {A : IntegralModel₂ O K} {I : Type} (U : I → ModelCorrespondence A A) (u f : MvPolynomial I ℤ) (a : AbstractPiece A.Pt) (b : ℤ) : Prop :=
  ∀ (μ : ModelModification Λ A) s ρ, μ.Reps s a → IsAct U μ s b ρ → KillsAfterInverting ρ u f
inductive IsCuttable {ν : TraitValuation O} {A : IntegralModel₂ O K} {J : Type} (Δ : DegreeFunctions ν A J) : Set A.Pt → Prop
  | up (j : J) (r : ℚ) : IsCuttable Δ {y | (r : ℝ) < Δ.deg j y}
  | dn (j : J) (r : ℚ) : IsCuttable Δ {y | Δ.deg j y < r}
  | emp : IsCuttable Δ ∅
  | all : IsCuttable Δ Set.univ
  | sup {S S'} : IsCuttable Δ S → IsCuttable Δ S' → IsCuttable Δ (S ∪ S')
  | inf {S S'} : IsCuttable Δ S → IsCuttable Δ S' → IsCuttable Δ (S ∩ S')
def AbstractPiece.IsCuttablePiece {ν : TraitValuation O} {A : IntegralModel₂ O K} {J : Type} (Δ : DegreeFunctions ν A J) (a : AbstractPiece A.Pt) : Prop :=
  IsCuttable Δ a.F ∧ IsCuttable Δ a.N ∧ IsCuttable Δ a.T ∧ IsCuttable Δ a.T'
structure Fam (Λ : Type) [CommRing Λ] {A : IntegralModel₂ O K} {I : Type} (U : I → ModelCorrespondence A A) : Prop where
  pb : A.HasProperBaseChange Λ
  comm : ∀ g g', (U g).hk ∘ₗ (U g').hk = (U g').hk ∘ₗ (U g).hk
def AbstractPiece.IsStablePiece {A : IntegralModel₂ O K} {I : Type} (U : I → ModelCorrespondence A A) (a : AbstractPiece A.Pt) : Prop := ∀ g, AbstractPiece.Adm (U g).Rel a a
variable (Λ) (l : ℕ)
def StA1 : Prop := ForallTraits l fun O K _ _ _ _ => ∀ (A : IntegralModel₂ O K),
  (∀ (ν : TraitValuation O) (J : Type) (Δ : DegreeFunctions ν A J) (μ : ModelModification Λ A) (𝒮 : Finset (Set A.Pt)), (∀ S ∈ 𝒮, IsCuttable Δ S) →
    ∃ (μ' : ModelModification Λ A) (_ : μ'.Over μ), (μ.Fine Δ → μ'.Fine Δ) ∧ ∀ S ∈ 𝒮, ∃ T, μ'.Rep T S) ∧
  (∀ (μ : ModelModification Λ A) (a : AbstractPiece A.Pt), (∃ T, μ.Rep T a.F) → (∃ T, μ.Rep T a.N) → (∃ T, μ.Rep T a.T) → (∃ T, μ.Rep T a.T') →
    ∃ s, μ.Reps s a) ∧
  (∀ (μ : ModelModification Λ A) T T' S S', μ.Rep T S → μ.Rep T' S' → (T ⊆ T' ↔ S ⊆ S') ∧ μ.Rep (T ∪ T') (S ∪ S') ∧ μ.Rep (T ∩ T') (S ∩ S')) ∧
  (∀ μ : ModelModification Λ A, μ.Rep ∅ ∅ ∧ μ.Rep μ.B.sp Set.univ) ∧
  (∀ (μ : ModelModification Λ A) s s' a, μ.Reps s a → μ.Reps s' a → s = s') ∧
  (∀ (μ' μ : ModelModification Λ A) (o : μ'.Over μ) s a, μ.Reps s a → μ'.Reps (s.pre o.r) a) ∧
  (∀ (μ' μ : ModelModification Λ A) (o : μ'.Over μ) s s' a a', μ.Reps s a → μ'.Reps s' a' → a.HasPieceMap a' → s'.TruncationPieceLeOver o.r s) ∧
  (∀ (μ : ModelModification Λ A) s₁ s₂ s₃ a₁ a₂ a₃, μ.Reps s₁ a₁ → μ.Reps s₂ a₂ → μ.Reps s₃ a₃ → AbstractPiece.IsAbstractPieceTriple a₁ a₂ a₃ → TruncationPiece.IsPieceTriple s₁ s₂ s₃) ∧
  (∀ (A' : IntegralModel₂ O K) (μ' : ModelModification Λ A') (μ : ModelModification Λ A) (G : WeightedCorrespondence μ'.B μ.B) s' s a' a, μ'.Reps s' a' → μ.Reps s a →
    (∀ R : A'.Pt → A.Pt → Prop, (∀ y' y, G.Rel y' y → R (y'.map μ'.a μ'.ov) (y.map μ.a μ.ov)) → AbstractPiece.Adm R a' a → G.Adm s' s)) ∧
  ∀ (I : Type) (U : I → ModelCorrespondence A A), Fam Λ U →
    (∀ (μ : ModelModification Λ A) s a b, μ.Reps s a → a.IsStablePiece U → ∃! ρ, IsAct U μ s b ρ) ∧
    (∀ (μ' μ : ModelModification Λ A) (o : μ'.Over μ) s s' a a' b ρ ρ', μ.Reps s a → μ'.Reps s' a' → a.HasPieceMap a' → a.IsStablePiece U → a'.IsStablePiece U →
      IsAct U μ s b ρ → IsAct U μ' s' b ρ' → ∀ f z, o.pul s s' b (ρ f z) = ρ' f (o.pul s s' b z)) ∧
    (∀ (μ : ModelModification Λ A) s a b ρ u f, μ.Reps s a → a.IsStablePiece U → IsAct U μ s b ρ → KillsAfterInverting ρ u f → KlA Λ U u f a b) ∧
    ∀ (μ : ModelModification Λ A) (w : List I), ∃ G : WeightedCorrespondence μ.B μ.B,
      (∀ y' y, G.Rel y' y → w.foldr (fun g (R : A.Pt → A.Pt → Prop) y' y => ∃ m, R y' m ∧ (U g).Rel m y) Eq
        (y'.map μ.a μ.ov) (y.map μ.a μ.ov)) ∧
      ∀ s a b ρ, μ.Reps s a → a.IsStablePiece U → IsAct U μ s b ρ → G.Adm s s ∧ G.op Λ s s b = ρ (w.map MvPolynomial.X).prod
def AnnihilationTransfer : Prop := ForallTraits l fun O K _ _ _ _ => ∀ (A : IntegralModel₂ O K) (I : Type) (U : I → ModelCorrespondence A A), Fam Λ U →
  ∀ (u f g : MvPolynomial I ℤ) (b : ℤ),
  (∀ a₁ a₂ a₃ : AbstractPiece A.Pt, AbstractPiece.IsAbstractPieceTriple a₁ a₂ a₃ → a₁.IsStablePiece U → a₂.IsStablePiece U → a₃.IsStablePiece U →
    (∃ (μ : ModelModification Λ A) (s₁ s₂ s₃ : TruncationPiece μ.B.M), μ.Reps s₁ a₁ ∧ μ.Reps s₂ a₂ ∧ μ.Reps s₃ a₃) →
    (KlA Λ U u f a₁ b → KlA Λ U u g a₃ b → KlA Λ U u (f * g) a₂ b) ∧
    (KlA Λ U u g a₃ (b - 1) → ∀ (μ : ModelModification Λ A) s₁ s₂ ρ, μ.Reps s₁ a₁ → μ.Reps s₂ a₂ → IsAct U μ s₁ b ρ →
      ∀ z, dgo Λ μ.B s₁ s₂ b z = 0 → ∃ m : ℕ, ρ (u ^ m * g) z = 0)) ∧
  (∀ a a' : AbstractPiece A.Pt, a.HasPieceMap a' → (a'.F = a.F ∧ a'.N = a.N ∧ a'.L = a.L) ∨
      (a.N = a.F ∧ a'.F = ∅ ∧ a'.N = ∅ ∧ a'.T = a.T ∧ a'.T' = a.T' ∪ a.F) ∨
      (a'.F = a.F ∧ a.N ⊆ a'.N ∧ a.Nᶜ ∩ a.T ⊆ a'.Nᶜ ∧ a'.L = a.L) →
    (∀ (μ : ModelModification Λ A) s s', μ.Reps s a → μ.Reps s' a' → Function.Bijective (dgo Λ μ.B s s' b)) ∧
    (a.IsStablePiece U → a'.IsStablePiece U → (∃ (μ : ModelModification Λ A) (s s' : TruncationPiece μ.B.M), μ.Reps s a ∧ μ.Reps s' a') →
      (KlA Λ U u f a b ↔ KlA Λ U u f a' b))) ∧
  ∀ a : AbstractPiece A.Pt, KlA Λ U u f a b → KlA Λ U u (f * g) a b
section
variable {ν : TraitValuation O} {n q B r : ℕ} (S : Sys (K := K) ν n q B r)
def Sys.u : MvPolynomial S.Gn ℤ := ∏ g, MvPolynomial.X g
def Sys.low (d : S.J → ℕ) (c : ℚ) : Set S.X.Pt := {y | ∀ j, (d j : ℝ) - c < S.Δ.deg j y}
def Sys.upp (d : S.J → ℕ) (e : ℚ) : Set S.X.Pt := {y | ∃ j, (d j : ℝ) + e < S.Δ.deg j y}
def Sys.thickCell (d : S.J → ℕ) : AbstractPiece S.X.Pt := AbstractPiece.cut (S.low d (1 / 2)) (S.low d (1 / 2) ∩ S.upp d (1 / 2))
def Sys.col (d : S.J → ℕ) (c : ℚ) : AbstractPiece S.X.Pt := ⟨S.upp d 0, S.upp d 0, S.low d c, ∅, subset_rfl⟩
def Sys.cell₃ (d : S.J → ℕ) : AbstractPiece S.X.Pt := ⟨S.upp d 0, {y | ∃ j, S.Δ.deg j y ≠ d j}, Set.univ, ∅,
  fun _ ⟨j, h⟩ => ⟨j, by rw [Rat.cast_zero, add_zero] at h; exact h.ne'⟩⟩
def Sys.starShriekPiece (d : S.J → ℕ) (i : S.J) : AbstractPiece S.X.Pt := ⟨{y | ∃ j, j ≠ i ∧ (d j : ℝ) < S.Δ.deg j y},
  {y | ∃ j, j ≠ i ∧ S.Δ.deg j y ≠ d j}, Set.univ, {y | (d i : ℝ) < S.Δ.deg i y}, fun _ ⟨j, h, h'⟩ => ⟨j, h, h'.ne'⟩⟩
end
def ForallSmoothGenericSystems (P : ∀ (O K : Type) [CommRing O] [Field K] [Algebra O K] [Trait O K] (ν : TraitValuation O) (n q B r : ℕ),
    Sys (K := K) ν n q B r → Prop) : Prop := ForallTraits l fun O K _ _ _ _ => ∀ (ν : TraitValuation O) (n q B r : ℕ)
  (S : Sys (K := K) ν n q B r), SmoothOfRelativeDimension n S.X.fG → ¬ l ∣ q → P O K ν n q B r S
def CollarNilpotence : Prop := ForallSmoothGenericSystems l fun _ _ _ _ _ _ _ _ _ _ _ S => ∀ (a : AbstractPiece S.X.Pt) (j : S.J) (m : ℕ) (e : ℚ), e < 1 → a.IsCuttablePiece S.Δ →
  a.IsStablePiece S.U → a.T ⊆ {y | (m : ℝ) < S.Δ.deg j y} → a.T ∩ {y | (m : ℝ) + e < S.Δ.deg j y} ⊆ a.T' → ∀ b, KlA Λ S.U S.u 1 a b
def LimitCellToThickCell : Prop := ForallSmoothGenericSystems l fun _ _ _ _ _ _ _ _ _ _ _ S => ∀ (d : S.J → ℕ) (f : MvPolynomial S.Gn ℤ) (b : ℤ),
  (∀ c : ℚ, 0 < c → c < 1 → KlA Λ S.U S.u f (S.cell₃ d) b → KlA Λ S.U S.u f (S.col d c) b) ∧
  (KlA Λ S.U S.u f (S.col d (1 / 2)) b → KlA Λ S.U S.u f (S.thickCell d) b)
def AnnihilationFiltration : Prop := ForallSmoothGenericSystems l fun _ _ _ _ _ _ _ _ _ B _ S => ∀ (f : MvPolynomial S.Gn ℤ) (b : ℤ),
  (∀ d ∈ S.Cl, KlA Λ S.U S.u f (S.thickCell d) b) → KlA Λ S.U S.u (f ^ B) (AbstractPiece.cut Set.univ ∅) b
def CornerAnnihilation : Prop := ForallSmoothGenericSystems l fun _ _ _ _ _ _ _ _ _ _ _ S => ∀ (d : S.J → ℕ) (i : S.J) (f : MvPolynomial S.Gn ℤ) (b : ℤ),
  (∀ (y : S.X.Pt) (c : ℝ), 0 < c → (∀ j, j ≠ i → (d j : ℝ) - c < S.Δ.deg j y) → (d i : ℝ) - c < S.Δ.deg i y) →
  KlA Λ S.U S.u f (S.cell₃ d) b → KlA Λ S.U S.u f (S.starShriekPiece d i) b
def SwapAlgebra : Prop := ∀ (Gn : Type) [Fintype Gn] [DecidableEq Gn] (i : Gn) (g₁ g₂ : {g // g ≠ i}) (q e : ℕ) (a c : ℤ)
  (Q : MvPolynomial Gn ℤ) (QP : MvPolynomial (Option {g // g ≠ i}) ℤ),
  (∀ (R : Type 1) [CommRing R] (u : Gn → Rˣ) (t : R), IsUnit (q : R) →
    (u i : R) * t = (a : R) * (u i : R) ^ 2 + (q : R) ^ e * ((u g₁.1 : R) * u g₂.1) →
    Associated (MvPolynomial.aeval (fun g : Option {g // g ≠ i} => g.elim t fun g => (u g.1 : R)) QP)
      (MvPolynomial.aeval (fun g => (u g : R)) Q) ∧
    t ^ 2 - (c : R) * ((u g₁.1 : R) * u g₂.1) ∣ MvPolynomial.aeval (fun g => (u g : R)) Q) →
  IsUnit (q : Λ) → ∀ (M : Type 1) [AddCommGroup M] [Module Λ M] (ρ : MvPolynomial Gn ℤ →+* Module.End Λ M)
  (ρP : MvPolynomial (Option {g // g ≠ i}) ℤ →+* Module.End Λ M),
  (∀ g, ρP (MvPolynomial.X (some g)) = ρ (MvPolynomial.X g.1)) →
  ρ (MvPolynomial.X i) * ρP (MvPolynomial.X none) = ρP (MvPolynomial.X none) * ρ (MvPolynomial.X i) →
  ρ (MvPolynomial.X i) * ρP (MvPolynomial.X none) =
    ρ (MvPolynomial.C a * MvPolynomial.X i ^ 2 + (q : MvPolynomial Gn ℤ) ^ e * (MvPolynomial.X g₁.1 * MvPolynomial.X g₂.1)) →
  ∀ N : ℕ, (KillsAfterInverting ρ (∏ g, MvPolynomial.X g) (Q ^ N) → KillsAfterInverting ρP (∏ g, MvPolynomial.X (some g)) (QP ^ N)) ∧
    (KillsAfterInverting ρP (∏ g, MvPolynomial.X (some g)) (QP ^ N * (MvPolynomial.X none ^ 2 -
      MvPolynomial.C c * (MvPolynomial.X (some g₁) * MvPolynomial.X (some g₂))) ^ 2) → KillsAfterInverting ρ (∏ g, MvPolynomial.X g) (Q ^ (N + 2)))
def SwapAnnihilation : Prop := ForallSmoothGenericSystems l fun _ _ _ _ _ _ ν n q _ _ S => ∀ (d : S.J → ℕ) (i : S.J), d ∈ S.Cl →
  (fun j => d j + if j = i then 1 else 0) ∈ S.Cl → DegreeSwap ν n q S.X S.Δ S.U S.st S.Y S.Q d i → ∀ (N : ℕ) (b : ℤ),
  KlA Λ S.U S.u (S.Q ^ N) (S.starShriekPiece d i) b → KlA Λ S.U S.u (S.Q ^ (N + 2)) (S.cell₃ fun j => d j + if j = i then 1 else 0) b
def UniformVanishingAssembly : Prop := LimitCellToThickCell Λ l → AnnihilationFiltration Λ l → CornerAnnihilation Λ l → SwapAnnihilation Λ l → UniformAbstractVanishing Λ l
end NearbyCycles
end
end
section
open CategoryTheory Limits AlgebraicGeometry EtaleCohomologyTheory IsLocalRing
noncomputable section
namespace NearbyCycles
open IntegralModel₂ MiddleDegreeVanishing
section
variable {O K : Type} [CommRing O] [Field K] [Algebra O K] [Trait O K] {ν : TraitValuation O} {n q : ℕ} {J Gn : Type} [DecidableEq J]
  {X : IntegralModel₂ O K} {Δ : DegreeFunctions ν X J} {U : Gn → ModelCorrespondence X X} {st : J → Gn} {Y : (J → ℕ) → X.M.Opens} {Q : MvPolynomial Gn ℤ}
  {d : J → ℕ} {i : J} (w : DegreeSwap ν n q X Δ U st Y Q d i)
def DegreeSwap.tF : Set w.XP.Pt := {y | ∃ j, (d j.1 : ℝ) < w.ΔP.deg j y}
def DegreeSwap.tN : Set w.XP.Pt := {y | ∃ j, w.ΔP.deg j y ≠ d j.1}
def DegreeSwap.pointsReducingIntoZ : Set w.XP.Pt := {y | y.red.pt ∈ w.Z}
theorem DegreeSwap.tF_subset_tN : w.tF ⊆ w.tN := fun _ ⟨j, h⟩ => ⟨j, h.ne'⟩
def DegreeSwap.pm : AbstractPiece w.XP.Pt := ⟨w.tF, w.tN, Set.univ, w.pointsReducingIntoZ, w.tF_subset_tN⟩
def DegreeSwap.pP : AbstractPiece w.XP.Pt := ⟨w.tF, w.tN, Set.univ, ∅, w.tF_subset_tN⟩
def DegreeSwap.pZ : AbstractPiece w.XP.Pt := ⟨w.tF, w.tN, w.pointsReducingIntoZ, ∅, w.tF_subset_tN⟩
def DegreeSwap.pe : AbstractPiece w.XP.Pt := ⟨w.tF, w.tN ∪ w.pointsReducingIntoZ, Set.univ, ∅, w.tF_subset_tN.trans Set.subset_union_left⟩
open Classical in
def DegreeSwap.uP [Fintype Gn] (_w : DegreeSwap ν n q X Δ U st Y Q d i) : MvPolynomial (Option {g // g ≠ st i}) ℤ :=
  ∏ g, MvPolynomial.X (some g)
def DegreeSwap.QuadraticRelationPoly : MvPolynomial (Option {g // g ≠ st i}) ℤ :=
  MvPolynomial.X none ^ 2 - MvPolynomial.C w.c * (MvPolynomial.X (some w.g₁) * MvPolynomial.X (some w.g₂))
end
variable (Λ : Type) [CommRing Λ] (l : ℕ)
def ForallSwaps (P : ∀ (O K : Type) [CommRing O] [Field K] [Algebra O K] [Trait O K] (ν : TraitValuation O) (n q B r : ℕ)
    (S : Sys (K := K) ν n q B r) (d : S.J → ℕ) (i : S.J), DegreeSwap ν n q S.X S.Δ S.U S.st S.Y S.Q d i → Prop) : Prop :=
  ForallSmoothGenericSystems l fun O K _ _ _ _ ν n q B r S => ∀ (d : S.J → ℕ) (i : S.J), d ∈ S.Cl →
    (fun j => d j + if j = i then 1 else 0) ∈ S.Cl → ∀ w, P O K ν n q B r S d i w
def SwapAnnihilationFromCorner : Prop := ForallSwaps l fun _ _ _ _ _ _ _ _ _ _ _ S d i w => ∀ (N : ℕ) (b : ℤ),
  KlA Λ S.U S.u (S.Q ^ N) (S.starShriekPiece d i) b → KlA Λ w.UP w.uP (w.QP ^ N) w.pm b
def SwapAnnihilationFirstStep : Prop := ForallSwaps l fun _ _ _ _ _ _ _ _ _ _ _ _ _ _ w => ∀ f (b : ℤ),
  KlA Λ w.UP w.uP f w.pm b → KlA Λ w.UP w.uP (f * w.QuadraticRelationPoly) w.pP b
def SwapAnnihilationSecondStep : Prop := ForallSwaps l fun _ _ _ _ _ _ _ _ _ _ _ _ _ _ w => ∀ f (b : ℤ),
  KlA Λ w.UP w.uP f w.pP b → KlA Λ w.UP w.uP (f * w.QuadraticRelationPoly) w.pe b
def SwapAnnihilationReturn : Prop := ForallSwaps l fun _ _ _ _ _ _ _ _ _ _ _ S d i w => ∀ (N : ℕ) (b : ℤ),
  KlA Λ w.UP w.uP (w.QP ^ N * w.QuadraticRelationPoly ^ 2) w.pe b →
  KlA Λ S.U S.u (S.Q ^ (N + 2)) (S.cell₃ fun j => d j + if j = i then 1 else 0) b
theorem swapAnnihilation_of_steps (h₁ : SwapAnnihilationFromCorner Λ l) (h₂ : SwapAnnihilationFirstStep Λ l) (h₃ : SwapAnnihilationSecondStep Λ l) (h₄ : SwapAnnihilationReturn Λ l) : SwapAnnihilation Λ l := by
  intro O K _ _ _ _ _ hl hL ν n q B r S hs hq d i hd hd' w N b h
  refine h₄ O K hl hL ν n q B r S hs hq d i hd hd' w N b ?_
  rw [pow_two, ← mul_assoc]
  exact h₃ O K hl hL ν n q B r S hs hq d i hd hd' w _ b (h₂ O K hl hL ν n q B r S hs hq d i hd hd' w _ b
    (h₁ O K hl hL ν n q B r S hs hq d i hd hd' w N b h))
end NearbyCycles
end
end
section
open CategoryTheory Limits AlgebraicGeometry EtaleCohomologyTheory IsLocalRing Polynomial
noncomputable section
namespace NearbyCycles
namespace AffineModelSection
variable {O K : Type} [CommRing O] [Field K] [Algebra O K] [Trait O K]

theorem dense_of_bot {R : Type} [CommRing R] [IsDomain R] (S : Set (Sp R))
    (h : (⟨⊥, Ideal.isPrime_bot⟩ : PrimeSpectrum R) ∈ S) : Dense S := by
  intro p
  have hs : (⟨⊥, Ideal.isPrime_bot⟩ : PrimeSpectrum R) ⤳ (p : PrimeSpectrum R) :=
    (PrimeSpectrum.le_iff_specializes _ _).1 bot_le
  exact closure_mono (Set.singleton_subset_iff.2 h) hs.mem_closure

variable (K) in
def affineModel₂ (R : Type) [CommRing R] [IsDomain R] [Algebra O R] [Algebra.FiniteType O R]
    (hi : Function.Injective (algebraMap O R)) : IntegralModel₂ O K where
  M := Sp R
  f := specMapOfRingHom₂ (algebraMap O R)
  lft := by
    rw [specMapOfRingHom₂, HasRingHomProperty.Spec_iff (P := @LocallyOfFiniteType)]
    exact RingHom.finiteType_algebraMap.2 inferInstance
  G := pullback (specMapOfRingHom₂ (algebraMap O R)) (specMapOfRingHom₂ (algebraMap O K))
  g := pullback.fst _ _
  fG := pullback.snd _ _
  sq := IsPullback.of_hasPullback _ _
  dense := by
    rw [Scheme.Pullback.range_fst]
    apply dense_of_bot
    refine ⟨(⟨⊥, Ideal.isPrime_bot⟩ : PrimeSpectrum K), ?_⟩
    apply PrimeSpectrum.ext
    change Ideal.comap (algebraMap O K) ⊥ = Ideal.comap (algebraMap O R) ⊥
    have := Trait.fr (O := O) (K := K)
    rw [Ideal.comap_bot_of_injective _ (IsFractionRing.injective O K), Ideal.comap_bot_of_injective _ hi]


variable (O) in
abbrev relsOf (x : K) : Ideal O[X] := RingHom.ker (aeval (R := O) x).toRingHom

variable (O) in
abbrev ringAdj (x : K) : Type := O[X] ⧸ relsOf O x

theorem algebraMap_ringAdj_injective (x : K) : Function.Injective (algebraMap O (ringAdj O x)) := by
  have := Trait.fr (O := O) (K := K)
  rw [injective_iff_map_eq_zero]
  intro c hc
  change Ideal.Quotient.mk _ (Polynomial.C c) = 0 at hc
  rw [Ideal.Quotient.eq_zero_iff_mem, RingHom.mem_ker] at hc
  apply IsFractionRing.injective O K
  simpa using hc

instance (x : K) : IsDomain (ringAdj O x) := by
  have : (relsOf O x).IsPrime := RingHom.ker_isPrime _
  exact Ideal.Quotient.isDomain _

instance (x : K) : Algebra.FiniteType O (ringAdj O x) :=
  Algebra.FiniteType.of_surjective (Ideal.Quotient.mkₐ O _) (Ideal.Quotient.mkₐ_surjective O _)

theorem kPoint (x : K) (h : ∀ p ∈ relsOf O x, Polynomial.map (residue O) p ≠ 1) :
    ∃ φ : ringAdj O x →+* ResidueField O, φ.comp (algebraMap O (ringAdj O x)) = residue O := by
  have := Trait.cl' (O := O) (K := K)
  set J := Ideal.map (mapRingHom (residue O)) (relsOf O x) with hJ
  have hsur : Function.Surjective (mapRingHom (residue O)) := Polynomial.map_surjective _ residue_surjective
  have hJt : J ≠ ⊤ := by
    intro e
    have h1 : (1 : (ResidueField O)[X]) ∈ J := e ▸ Submodule.mem_top
    obtain ⟨p, hp, hp1⟩ := (Ideal.mem_map_iff_of_surjective _ hsur).1 h1
    exact h p hp hp1
  set q := Submodule.IsPrincipal.generator J
  have hq : J = Ideal.span {q} := (Ideal.span_singleton_generator J).symm
  obtain ⟨c, hc⟩ : ∃ c, q.IsRoot c := by
    by_cases h0 : q = 0
    · exact ⟨0, by rw [h0]; simp⟩
    · apply IsAlgClosed.exists_root q
      intro hd
      apply hJt
      rw [hq, Ideal.span_singleton_eq_top]
      exact Polynomial.isUnit_iff_degree_eq_zero.2 hd
  have hker : ∀ p ∈ relsOf O x, eval₂RingHom (residue O) c p = 0 := by
    intro p hp
    have hm : mapRingHom (residue O) p ∈ J := Ideal.mem_map_of_mem _ hp
    rw [hq, Ideal.mem_span_singleton] at hm
    change eval₂ (residue O) c p = 0
    rw [← Polynomial.eval_map]
    exact Polynomial.eval_eq_zero_of_dvd_of_eval_eq_zero hm hc
  refine ⟨Ideal.Quotient.lift (relsOf O x) (eval₂RingHom (residue O) c) hker, ?_⟩
  · ext a
    change (Ideal.Quotient.lift (relsOf O x) (eval₂RingHom (residue O) c) hker) (Ideal.Quotient.mk (relsOf O x) (Polynomial.C a)) = _
    rw [Ideal.Quotient.lift_mk]
    simp


theorem relations_ne_one_or_inv (x : K) : (∀ p ∈ relsOf O x, Polynomial.map (residue O) p ≠ 1) ∨
    (∀ p ∈ relsOf O x⁻¹, Polynomial.map (residue O) p ≠ 1) := by
  obtain ⟨V, hV, hloc⟩ := IsLocalRing.exists_factor_valuationRing (algebraMap O K)
  have key : ∀ y : K, y ∈ V → ∀ p ∈ relsOf O y, Polynomial.map (residue O) p ≠ 1 := by
    intro y hy p hp h1
    set φ := (algebraMap O K).codRestrict V.toSubring hV
    have hc : V.subtype.comp φ = algebraMap O K := by ext; rfl
    have e1 : V.subtype (eval₂ φ ⟨y, hy⟩ p) = 0 := by
      rw [Polynomial.hom_eval₂, hc]
      rw [RingHom.mem_ker] at hp
      simpa [Polynomial.aeval_def] using hp
    have e0 : eval₂ φ ⟨y, hy⟩ p = 0 := Subtype.ext e1
    have e2 := congrArg (residue V) e0
    rw [Polynomial.hom_eval₂, ← IsLocalRing.ResidueField.map_comp_residue, ← Polynomial.eval₂_map, h1, eval₂_one,
      map_zero] at e2
    exact one_ne_zero e2
  rcases V.mem_or_inv_mem x with hx | hx
  · exact Or.inl (key x hx)
  · exact Or.inr (key x⁻¹ hx)

theorem sect {R : Type} [CommRing R] [Algebra O R] (y : Sp O ⟶ Sp R) (hy : y ≫ specMapOfRingHom₂ (algebraMap O R) = 𝟙 _) :
    ∃ ψ : CommRingCat.of R ⟶ CommRingCat.of O, Spec.map ψ = y ∧ ψ.hom.comp (algebraMap O R) = RingHom.id O := by
  refine ⟨Spec.preimage y, Spec.map_preimage _, ?_⟩
  have hs : CommRingCat.ofHom (algebraMap O R) ≫ Spec.preimage y = 𝟙 _ := by
    apply Spec.map_injective
    rw [Spec.map_comp, Spec.map_preimage, Spec.map_id]
    exact hy
  rw [← CommRingCat.hom_ofHom (algebraMap O R), ← CommRingCat.hom_comp, hs, CommRingCat.hom_id]

theorem retr (hL : LiftP O K) (x : K) (h : ∀ p ∈ relsOf O x, Polynomial.map (residue O) p ≠ 1) :
    ∃ r : O, ∀ p ∈ relsOf O x, eval r p = 0 := by
  obtain ⟨φ, hφ⟩ := kPoint x h
  have hx : specMapOfRingHom₂ φ ≫ (affineModel₂ K (ringAdj O x) (algebraMap_ringAdj_injective x)).f = specMapOfRingHom₂ (residue O) := by
    change specMapOfRingHom₂ φ ≫ specMapOfRingHom₂ (algebraMap O (ringAdj O x)) = _
    rw [specMapOfRingHom₂, specMapOfRingHom₂, ← Spec.map_comp, ← CommRingCat.ofHom_comp, hφ]
  obtain ⟨y, -, -⟩ := hL (affineModel₂ K (ringAdj O x) (algebraMap_ringAdj_injective x)) ⟨specMapOfRingHom₂ φ, hx⟩ ⊤ (by simp)
  obtain ⟨ψ, -, hψ⟩ := sect (R := ringAdj O x) y.1 y.2
  refine ⟨ψ.hom (Ideal.Quotient.mk _ X), fun p hp => ?_⟩
  have e : ψ.hom (Ideal.Quotient.mk (relsOf O x) p) = 0 := by rw [Ideal.Quotient.eq_zero_iff_mem.2 hp, map_zero]
  have e2 : Ideal.Quotient.mk (relsOf O x) p =
      eval₂ ((Ideal.Quotient.mk (relsOf O x)).comp C) (Ideal.Quotient.mk (relsOf O x) X) p := by
    conv_lhs => rw [← Polynomial.eval₂_C_X (p := p)]
    rw [Polynomial.hom_eval₂]
  rw [e2, Polynomial.hom_eval₂] at e
  have e3 : ψ.hom.comp ((Ideal.Quotient.mk (relsOf O x)).comp C) = RingHom.id O := hψ
  rw [e3] at e
  exact e


end AffineModelSection

open AffineModelSection in
theorem trVal : TrVal := by
  intro O K _ _ _ _ hL
  have := Trait.fr (O := O) (K := K)
  have := Trait.dom (O := O) (K := K)
  refine ⟨fun a b => ?_, fun hF => ?_⟩
  · by_cases ha : a = 0
    · exact Or.inr (ha ▸ dvd_zero b)
    by_cases hb : b = 0
    · exact Or.inl (hb ▸ dvd_zero a)
    have ha' : algebraMap O K a ≠ 0 := (map_ne_zero_iff _ (IsFractionRing.injective O K)).2 ha
    have hb' : algebraMap O K b ≠ 0 := (map_ne_zero_iff _ (IsFractionRing.injective O K)).2 hb
    rcases relations_ne_one_or_inv (O := O) (algebraMap O K b / algebraMap O K a) with h | h
    · obtain ⟨r, hr⟩ := retr hL _ h
      have hp : C a * X - C b ∈ relsOf O (algebraMap O K b / algebraMap O K a) := by
        rw [RingHom.mem_ker]
        simp only [AlgHom.toRingHom_eq_coe, RingHom.coe_coe, map_sub, map_mul, aeval_C, aeval_X]
        rw [mul_div_cancel₀ _ ha', sub_self]
      have e := hr _ hp
      simp only [eval_sub, eval_mul, eval_C, eval_X] at e
      exact Or.inl ⟨r, (sub_eq_zero.1 e).symm⟩
    · obtain ⟨r, hr⟩ := retr hL _ h
      have hp : C b * X - C a ∈ relsOf O (algebraMap O K b / algebraMap O K a)⁻¹ := by
        rw [RingHom.mem_ker]
        simp only [AlgHom.toRingHom_eq_coe, RingHom.coe_coe, map_sub, map_mul, aeval_C, aeval_X]
        rw [inv_div, mul_div_cancel₀ _ hb', sub_self]
      have e := hr _ hp
      simp only [eval_sub, eval_mul, eval_C, eval_X] at e
      exact Or.inr ⟨r, (sub_eq_zero.1 e).symm⟩
  · have hi : Function.Injective (algebraMap O O[X]) := Polynomial.C_injective
    set φ : O[X] →+* ResidueField O := eval₂RingHom (residue O) 0
    have hx : specMapOfRingHom₂ φ ≫ (affineModel₂ K O[X] hi).f = specMapOfRingHom₂ (residue O) := by
      change specMapOfRingHom₂ φ ≫ specMapOfRingHom₂ (algebraMap O O[X]) = _
      rw [specMapOfRingHom₂, specMapOfRingHom₂, ← Spec.map_comp, ← CommRingCat.ofHom_comp]
      congr 2
      ext a
      simp [φ]
    have hU : Dense ((PrimeSpectrum.basicOpen (X : O[X]) : Set (PrimeSpectrum O[X]))) :=
      dense_of_bot _ ((PrimeSpectrum.mem_basicOpen _ _).2 (by rw [Ideal.mem_bot]; exact X_ne_zero))
    obtain ⟨y, hy1, hy2⟩ := hL (affineModel₂ K O[X] hi) ⟨specMapOfRingHom₂ φ, hx⟩ (PrimeSpectrum.basicOpen (X : O[X])) hU
    obtain ⟨ψ, hψ, -⟩ := sect (R := O[X]) y.1 y.2
    have h1 : specMapOfRingHom₂ (residue O) ≫ Spec.map ψ = specMapOfRingHom₂ φ := by
      rw [hψ]
      exact congrArg Subtype.val hy1
    have h2 : (residue O).comp ψ.hom = φ := by
      have := Spec.map_injective (by rw [Spec.map_comp]; exact h1 : Spec.map (ψ ≫ CommRingCat.ofHom (residue O)) =
        Spec.map (CommRingCat.ofHom φ))
      rw [← CommRingCat.hom_ofHom (residue O), ← CommRingCat.hom_comp, this, CommRingCat.hom_ofHom]
    have h3 : ψ.hom X = 0 := by
      have e : residue O (ψ.hom X) = 0 := by
        rw [← RingHom.comp_apply, h2]
        simp [φ]
      rw [residue_eq_zero_iff, (IsLocalRing.isField_iff_maximalIdeal_eq).1 hF, Ideal.mem_bot] at e
      exact e
    have e : (specMapOfRingHom₂ (algebraMap O K) ≫ y.1) (closedPoint K) =
        PrimeSpectrum.comap (ψ ≫ CommRingCat.ofHom (algebraMap O K)).hom (closedPoint K) := by
      rw [← hψ]
      rfl
    have hy3 : PrimeSpectrum.comap (ψ ≫ CommRingCat.ofHom (algebraMap O K)).hom (closedPoint K) ∈
        (PrimeSpectrum.basicOpen (X : O[X]) : Set (PrimeSpectrum O[X])) := e ▸ hy2
    apply (PrimeSpectrum.mem_basicOpen _ _).1 hy3
    rw [PrimeSpectrum.comap_asIdeal, Ideal.mem_comap, CommRingCat.hom_comp, RingHom.comp_apply, h3, map_zero]
    exact Ideal.zero_mem _

end NearbyCycles
end
end
section
open CategoryTheory Limits AlgebraicGeometry EtaleCohomologyTheory IsLocalRing
noncomputable section
namespace NearbyCycles
namespace ModelValuativeCriterion
open IntegralModel₂
variable {O K : Type} [CommRing O] [Field K] [Algebra O K] [Trait O K]

theorem valuationRing_of_pointLifting [IsDomain O] (hL : LiftP O K) : ValuationRing O := by
  exact ValuationRing.iff_dvd_total.2 ⟨(trVal O K hL).1⟩

theorem not_isField_of_pointLifting (hL : LiftP O K) : ¬ IsField O := (trVal O K hL).2

theorem gen_fst {A : IntegralModel₂ O K} (y : A.Pt) : y.gen ≫ A.g = specMapOfRingHom₂ (algebraMap O K) ≫ y.1 := A.sq.lift_fst _ _ _

theorem gen_snd {A : IntegralModel₂ O K} (y : A.Pt) : y.gen ≫ A.fG = 𝟙 _ := A.sq.lift_snd _ _ _

theorem specMap_residue_comp_closedPoint {R : Type} [CommRing R] [IsLocalRing R] {X : SmallScheme₂} (t : Sp R ⟶ X) :
    (specMapOfRingHom₂ (residue R) ≫ t) (closedPoint (ResidueField R)) = t (closedPoint R) := by
  show t (PrimeSpectrum.comap (residue R) (closedPoint _)) = _
  rw [comap_closedPoint]

theorem red_pt {A : IntegralModel₂ O K} (y : A.Pt) : y.red.pt = y.1 (closedPoint O) := specMap_residue_comp_closedPoint y.1

theorem red_mem {A : IntegralModel₂ O K} (U : A.M.Opens) (y : A.Pt) : y.red.pt ∈ U ↔ ⊤ ≤ y.1 ⁻¹ᵁ U := by
  rw [red_pt]
  constructor
  · intro h
    exact (IsLocalRing.closed_point_mem_iff.mp h).ge
  · intro h
    exact h (Set.mem_univ (closedPoint O))


def valSq [IsDomain O] [ValuationRing O] [IsFractionRing O K] {X Y : SmallScheme₂} (t : X ⟶ Y) (i₁ : Sp K ⟶ X)
    (i₂ : Sp O ⟶ Y) (w : i₁ ≫ t = specMapOfRingHom₂ (algebraMap O K) ≫ i₂) : ValuativeCommSq t where
  R := O
  K := K
  i₁ := i₁
  i₂ := i₂
  commSq := ⟨w⟩

theorem gen_inj (hL : LiftP O K) (A : IntegralModel₂ O K) : Function.Injective (Pt.gen : A.Pt → _) := by
  have := Trait.dom (O := O) (K := K)
  have := Trait.fr (O := O) (K := K)
  have := valuationRing_of_pointLifting hL
  intro y₁ y₂ h
  have e₁ : specMapOfRingHom₂ (algebraMap O K) ≫ y₁.1 = y₁.gen ≫ A.g := (gen_fst y₁).symm
  have e₂ : specMapOfRingHom₂ (algebraMap O K) ≫ y₂.1 = y₁.gen ≫ A.g := by rw [h]; exact (gen_fst y₂).symm
  let S := valSq (terminal.from A.M) (y₁.gen ≫ A.g) (terminal.from (Sp O)) (terminal.hom_ext _ _)
  have hU := IsSeparated.valuativeCriterion (terminal.from A.M) S
  let l₁ : S.commSq.LiftStruct := ⟨y₁.1, e₁, terminal.hom_ext _ _⟩
  let l₂ : S.commSq.LiftStruct := ⟨y₂.1, e₂, terminal.hom_ext _ _⟩
  exact Subtype.ext (congrArg CommSq.LiftStruct.l (Subsingleton.elim l₁ l₂))

theorem valuative_criterion_model (hL : LiftP O K) (A' A : IntegralModel₂ O K) (a : A'.M ⟶ A.M) [IsProper a] (h : a ≫ A.f = A'.f) (y : A.Pt)
    (x : Sp K ⟶ A'.G) (hx : x ≫ A'.g ≫ a = y.gen ≫ A.g) : ∃! z : A'.Pt, z.gen = x ∧ z.map a h = y := by
  have := Trait.dom (O := O) (K := K)
  have := Trait.fr (O := O) (K := K)
  have := valuationRing_of_pointLifting hL
  have := (inferInstance : Trait O K).op
  have hxf : x ≫ A'.fG = 𝟙 _ := by
    have e1 : (x ≫ A'.g ≫ a) ≫ A.f = (y.gen ≫ A.g) ≫ A.f := by rw [hx]
    simp only [Category.assoc, h, A'.sq.w, A.sq.w] at e1
    rw [← Category.assoc y.gen, gen_snd, Category.id_comp] at e1
    rw [← cancel_mono (specMapOfRingHom₂ (algebraMap O K)), Category.assoc, e1, Category.id_comp]
  have w : (x ≫ A'.g) ≫ a = specMapOfRingHom₂ (algebraMap O K) ≫ y.1 := by rw [Category.assoc, hx, gen_fst]
  let S := valSq a (x ≫ A'.g) y.1 w
  have hE : ValuativeCriterion.Existence a := by
    have : UniversallyClosed a := inferInstance
    rw [UniversallyClosed.eq_valuativeCriterion] at this
    exact this.1
  have hU := IsSeparated.valuativeCriterion a S
  obtain ⟨l⟩ := (hE S).exists_lift
  have hz : l.l ≫ A'.f = 𝟙 _ := by rw [← h, ← Category.assoc, l.fac_right]; exact y.2
  have gen_eq : ∀ z : A'.Pt, specMapOfRingHom₂ (algebraMap O K) ≫ z.1 = x ≫ A'.g → z.gen = x := by
    intro z hz'
    apply A'.sq.hom_ext
    · rw [gen_fst, hz']
    · rw [gen_snd, hxf]
  refine ⟨⟨l.l, hz⟩, ⟨gen_eq ⟨l.l, hz⟩ l.fac_left, Subtype.ext l.fac_right⟩, ?_⟩
  rintro z ⟨h1, h2⟩
  let l₂ : S.commSq.LiftStruct := ⟨z.1, (gen_fst z).symm.trans (by rw [h1]; rfl), congrArg Subtype.val h2⟩
  exact Subtype.ext (congrArg CommSq.LiftStruct.l (Subsingleton.elim l₂ l))

theorem residuePoint_mem_specialFibre (hL : LiftP O K) {A : IntegralModel₂ O K} (x : A.SpecialFibrePoints₂) : x.pt ∈ A.sp := by
  have := Trait.fr (O := O) (K := K)
  rintro ⟨z, hz⟩
  apply not_isField_of_pointLifting hL
  have e1 : A.f x.pt = closedPoint O := by
    have := congrArg (fun m => m (closedPoint (ResidueField O))) x.2
    exact this.trans (comap_closedPoint (residue O))
  have e2 : A.f (A.g z) = specMapOfRingHom₂ (algebraMap O K) (A.fG z) := by
    rw [← Scheme.Hom.comp_apply, A.sq.w, Scheme.Hom.comp_apply]
  have e4 := e2.symm.trans ((congrArg A.f hz).trans e1)
  apply (IsLocalRing.isField_iff_maximalIdeal_eq).2
  have e3 := congrArg PrimeSpectrum.asIdeal e4
  change Ideal.comap (algebraMap O K) (A.fG z).asIdeal = maximalIdeal O at e3
  have : (A.fG z).asIdeal.IsPrime := (A.fG z).2
  rw [← e3, Ideal.eq_bot_of_prime (A.fG z).asIdeal, Ideal.comap_bot_of_injective _ (IsFractionRing.injective O K)]

end ModelValuativeCriterion
end NearbyCycles
end
end
