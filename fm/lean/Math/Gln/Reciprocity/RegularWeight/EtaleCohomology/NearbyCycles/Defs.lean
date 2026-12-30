import Gln.Functoriality.SmallRank.EtaleCohomology.Duality.DualityCalculus
import Gln.Functoriality.SmallRank.EtaleCohomology.Duality.ConstructibleSheavesPerfectPairings
import Gln.Functoriality.SmallRank.EtaleCohomology.BlowupTowers.Hypothesis
import Gln.Functoriality.SmallRank.EtaleCohomology.Lefschetz.Defs
import Gln.Functoriality.SmallRank.EtaleCohomology.CohomologicalDimension.DirectedUnion
import Gln.Functoriality.SmallRank.EtaleCohomology.Lefschetz.Specialization
import Gln.Functoriality.SmallRank.EtaleCohomology.ProperBaseChange.Main
section
open CategoryTheory Limits AlgebraicGeometry EtaleCohomologyTheory EtaleDuality IsLocalRing
noncomputable section
namespace NearbyCycles
variable {Λ : Type} [Field Λ]
structure NearbyCyclesData {G W S : SmallScheme₂} (g : G ⟶ W) (s : S ⟶ W) (B : D Λ G) where
  B₁ : D Λ W
  φ : DerivedArrowOver g 0 B B₁
  hφ : φ.IsPush
  B₀ : D Λ S
  χ : DerivedArrowOver s 0 B₀ B₁
  hχ : χ.IsCartesianOfDegree
structure NP (T : DerivedTensorData Λ) {G W S : SmallScheme₂} (g : G ⟶ W) (s : S ⟶ W) {ω E B : D Λ G} (π : DerivedArrowOver (𝟙 G) 0 ω (T.ten E B)) where
  o : NearbyCyclesData g s ω
  e : NearbyCyclesData g s E
  b : NearbyCyclesData g s B
  π₁ : DerivedArrowOver (𝟙 W) 0 o.B₁ (T.ten e.B₁ b.B₁)
  ov₁ : T.PairingLiesOver π π₁ o.φ e.φ b.φ
  π₀ : DerivedArrowOver (𝟙 S) 0 o.B₀ (T.ten e.B₀ b.B₀)
  ov₀ : T.PairingLiesOver π₀ π₁ o.χ e.χ b.χ
structure Tow (l : ℕ) {G' G : SmallScheme₂} (ν : G' ⟶ G) where
  I : Type
  [cat : SmallCategory I]
  [cof : IsCofiltered I]
  F : I ⥤ Over G
  π : (Functor.const I).obj (Over.mk ν) ⟶ F
  lim : Nonempty (IsLimit (Cone.mk _ π))
  et : ∀ i, EtP l (F.obj i).hom Set.univ
  et' : ∀ ⦃i j⦄ (a : i ⟶ j), EtP l (F.map a).left Set.univ
attribute [instance] Tow.cat Tow.cof
def Fac {S X : SmallScheme₂} (γ : S ⟶ X) : Prop := ∃ (W V : SmallScheme₂) (a : S ⟶ W) (b : W ⟶ V) (c : V ⟶ X), a ≫ b ≫ c = γ ∧
  IsIntegralHom a ∧ UniversallyInjective a ∧ Surjective a ∧ IsProEt b ∧ IsAffine V ∧ IsOpenImmersion c
structure Fib (O K : Type) [CommRing O] [IsLocalRing O] [Field K] [Algebra O K] {X : SmallScheme₂} (f : X ⟶ Sp O) where
  G : SmallScheme₂
  g : G ⟶ X
  fG : G ⟶ Sp K
  sqG : IsPullback g fG f (specMapOfRingHom₂ (algebraMap O K))
  S : SmallScheme₂
  i : S ⟶ X
  fS : S ⟶ Sp (ResidueField O)
  sqS : IsPullback i fS f (specMapOfRingHom₂ (residue O))
structure GaussPointFibre (l N : ℕ) (O' K' : Type) [CommRing O'] [IsLocalRing O'] [Field K'] [Algebra O' K'] {O K : Type} [CommRing O]
    [IsLocalRing O] [Field K] [Algebra O K] {X : SmallScheme₂} {f : X ⟶ Sp O} (Φ : Fib O K f) where
  A : SmallScheme₂
  f' : A ⟶ Sp O'
  t' : Fin (N - 1) → Γ(A, ⊤)
  aff : IsAff f' t'
  Φ' : Fib O' K' f'
  W : SmallScheme₂
  V : SmallScheme₂
  [affW : IsAffine W]
  [affV : IsAffine V]
  ν : A ⟶ W
  [int : IsIntegralHom ν]
  b : W ⟶ V
  pro : IsProEt b
  c : V ⟶ X
  [op : IsOpenImmersion c]
  G : SmallScheme₂
  g : G ⟶ W
  h : G ⟶ Φ.G
  sq : IsPullback g h (b ≫ c) Φ.g
  [affG : IsAffine G]
  νG : Φ'.G ⟶ G
  w : νG ≫ g = Φ'.g ≫ ν
  tow : Tow l νG
  facG : Fac (νG ≫ h)
  γ : Φ'.S ⟶ Φ.S
  wγ : γ ≫ Φ.i = Φ'.i ≫ ν ≫ b ≫ c
  facS : Fac γ
  uni : ∀ (y : GPt Φ'.S) (z : Sp y.Ω ⟶ A), z ≫ ν = y.x ≫ Φ'.i ≫ ν → z = y.x ≫ Φ'.i
attribute [instance] GaussPointFibre.affW GaussPointFibre.affV GaussPointFibre.int GaussPointFibre.op GaussPointFibre.affG
def ForallValuationTraits (l : ℕ) (P : ∀ (O K : Type) [CommRing O] [Field K] [Algebra O K] [Trait O K], Prop) : Prop :=
  ∀ (O K : Type) [CommRing O] [Field K] [CharZero K] [Algebra O K] [Trait O K], IsUnit (l : O) → PreValuationRing O → ¬ IsField O → P O K
def GaussAlg (l : ℕ) : Prop := l.Prime → ForallValuationTraits l fun O _ _ _ _ _ => ∃ (R O' K' : Type) (_ : CommRing R) (_ : IsDomain R) (_ : SH R)
  (_ : CommRing O') (_ : Field K') (_ : CharZero K') (_ : Algebra O' K') (_ : Trait O' K') (s : Polynomial O →+* R) (n : R →+* O')
  (L : Subfield K'), PreValuationRing O' ∧ ¬ IsField O' ∧ IsProEt (specMapOfRingHom₂ s) ∧ (maximalIdeal R).comap s = (maximalIdeal O).map Polynomial.C ∧
  Function.Injective s ∧ Function.Injective n ∧ n.IsIntegral ∧
  (∀ a : O, a ≠ 0 → a ∈ maximalIdeal O → ∀ x : K', x ∈ L ↔ ∃ (r : R) (m : ℕ),
    x * algebraMap O' K' (n (s (Polynomial.C a))) ^ m = algebraMap O' K' (n r)) ∧
  (maximalIdeal O').comap n = maximalIdeal R ∧
  (∀ x : K', ∃ q : Polynomial (Polynomial O), q ≠ 0 ∧ q.eval₂ ((algebraMap O' K').comp (n.comp s)) x = 0) ∧
  Algebra.IsAlgebraic L K' ∧ ∀ M : IntermediateField L K', FiniteDimensional L M → ¬ l ∣ Module.finrank L M
def ProjectiveChartGeometry (l : ℕ) : Prop := ForallValuationTraits l fun O K _ _ _ _ => ∀ N : ℕ,
  (∀ ⦃A : SmallScheme₂⦄ (f : A ⟶ Sp O) (t : Fin N → Γ(A, ⊤)), IsAff f t →
    ∃ j : A ⟶ PP O N, IsOpenImmersion j ∧ j ≫ ProjSpace.π O N = f) ∧
  SmoothOfRelativeDimension N (ProjSpace.π O N) ∧ IsQuasiCompactSeparated (PP O N) ∧
  ∀ Φ : Fib O K (ProjSpace.π O N), ∃ (O' K' : Type) (_ : CommRing O') (_ : Field K') (_ : CharZero K') (_ : Algebra O' K')
    (_ : Trait O' K') (ι : Type) (_ : Finite ι) (σ : ι → GaussPointFibre l N O' K' Φ), IsUnit (l : O') ∧ PreValuationRing O' ∧ ¬ IsField O' ∧ (N = 0 → IsEmpty ι) ∧
    ∀ x : Φ.S, ¬ IsClosed ({x} : Set Φ.S) → ∃ i, x ∈ Set.range (σ i).γ
variable (Λ) (l : ℕ)
def GlC : Prop := ∀ (κ : Type) [Field κ] [IsAlgClosed κ], (l : κ) ≠ 0 → ∀ ⦃X : SmallScheme₂⦄ (f : X ⟶ Sp κ) (N : ℕ), Good Λ N f → IsProj f →
  ∀ (ι : Type) [Finite ι] (P : ι → SmallScheme₂) (γ : ∀ i, P i ⟶ X), (∀ i, Fac (γ i)) →
  (∀ x : X, ¬ IsClosed ({x} : Set X) → ∃ i, x ∈ Set.range (γ i)) → ∀ E : D Λ X, Bdd E →
  (∀ i, IsConstructibleComplex ((derivedEtalePullback Λ (γ i)).obj E)) → (∀ m, Finite (EtaleHypercohomology E m)) → (∃ M, ∀ m, M < m → Subsingleton (EtaleHypercohomology E m)) → IsConstructibleComplex E
def GlD : Prop := ∀ (T : DerivedTensorData Λ) (κ : Type) [Field κ] [IsAlgClosed κ], (l : κ) ≠ 0 → ∀ ⦃X : SmallScheme₂⦄ (f : X ⟶ Sp κ) (N : ℕ),
  Good Λ N f → IsProj f → ∀ (ι : Type) [Finite ι] (P : ι → SmallScheme₂) (γ : ∀ i, P i ⟶ X), (∀ i, Fac (γ i)) →
  (∀ x : X, ¬ IsClosed ({x} : Set X) → ∃ i, x ∈ Set.range (γ i)) → ∀ ⦃ω E B : D Λ X⦄ (π : DerivedArrowOver (𝟙 X) 0 ω (T.ten E B))
  (u : DerivedArrowOver (𝟙 X) 0 ω (done Λ X)), u.IsCartesianOfDegree → IsConstructibleComplex E → IsConstructibleComplex B →
  (∀ i π', T.PairingLiesOver π' π (DerivedArrowOver.cartesianArrow (γ i) ω) (DerivedArrowOver.cartesianArrow (γ i) E) (DerivedArrowOver.cartesianArrow (γ i) B) → T.IsDual π') →
  (∀ m x, T.toHom π m x = 0 → x = 0) → (∀ m, Nat.card (EtaleHypercohomology E m) = Nat.card (EtaleHypercohomology B (2 * N - m))) → T.IsDual π
def IntegralMapPullbackInvariance : Prop := ∀ ⦃A W S : SmallScheme₂⦄ (ν : A ⟶ W) [IsIntegralHom ν] (s' : S ⟶ A),
  (∀ (y : GPt S) (z : Sp y.Ω ⟶ A), z ≫ ν = y.x ≫ s' ≫ ν → z = y.x ≫ s') →
  ∀ ⦃K' : D Λ A⦄ ⦃K : D Λ W⦄ (φ : DerivedArrowOver ν 0 K' K), Bdd K' → φ.IsPush → ((DerivedArrowOver.cartesianArrow s' K').comp φ (s' ≫ ν) 0).IsCartesianOfDegree
def NearbyCyclesData.Can {G' G W S : SmallScheme₂} {ν : G' ⟶ G} {g : G ⟶ W} {s : S ⟶ W} {B' : D Λ G'} {B : D Λ G} (x' : NearbyCyclesData (ν ≫ g) s B') (x : NearbyCyclesData g s B)
    (a : DerivedArrowOver ν 0 B' B) (κ : DerivedArrowOver (𝟙 S) 0 x'.B₀ x.B₀) : Prop := ∃ κ₁ : DerivedArrowOver (𝟙 W) 0 x'.B₁ x.B₁,
  x'.φ.comp κ₁ (ν ≫ g) 0 = a.comp x.φ (ν ≫ g) 0 ∧ κ.comp x.χ s 0 = x'.χ.comp κ₁ s 0
def PrimeToEllCoveringRetraction₂ : Prop := ∀ (T : DerivedTensorData Λ) ⦃G' G W S : SmallScheme₂⦄ (ν : G' ⟶ G) (g : G ⟶ W) (s : S ⟶ W), EtP l ν Set.univ →
  (∀ ⦃B' : D Λ G'⦄ ⦃B : D Λ G⦄ (a : DerivedArrowOver ν 0 B' B) (x' : NearbyCyclesData (ν ≫ g) s B') (x : NearbyCyclesData g s B) (κ), a.IsCartesianOfDegree → Bdd B →
    NearbyCyclesData.Can Λ x' x a κ → ∃ r : DerivedArrowOver (𝟙 S) 0 x.B₀ x'.B₀, r.comp κ (𝟙 S) 0 = DerivedArrowOver.id _) ∧
  ∀ ⦃ω E B : D Λ G⦄ ⦃ω' E' B' : D Λ G'⦄ (π : DerivedArrowOver (𝟙 G) 0 ω (T.ten E B)) (π' : DerivedArrowOver (𝟙 G') 0 ω' (T.ten E' B'))
    (w : DerivedArrowOver ν 0 ω' ω) (e : DerivedArrowOver ν 0 E' E) (b : DerivedArrowOver ν 0 B' B) (x' : NP T (ν ≫ g) s π') (x : NP T g s π) (κ),
    w.IsCartesianOfDegree → e.IsCartesianOfDegree → b.IsCartesianOfDegree → Bdd ω → Bd E → Bd B → T.PairingLiesOver π' π w e b → NearbyCyclesData.Can Λ x'.o x.o w κ → κ.IsCartesianOfDegree →
    T.IsDual x'.π₀ → T.IsDual x.π₀
def ConstructibleLimitFiniteLevel : Prop := ∀ ⦃G' G W S : SmallScheme₂⦄ [IsQuasiCompactSeparated G] [IsQuasiCompactSeparated W] [IsQuasiCompactSeparated S] [IsNoetherian S] (ν : G' ⟶ G) (g : G ⟶ W) (s : S ⟶ W) (τ : Tow l ν)
  ⦃B' : D Λ G'⦄ ⦃B : D Λ G⦄ (a : DerivedArrowOver ν 0 B' B), a.IsCartesianOfDegree → Bdd B → ∀ x' : NearbyCyclesData (ν ≫ g) s B', IsConstructibleComplex x'.B₀ →
  ∃ i, ∀ ⦃j⦄ (_ : j ⟶ i) (x : NearbyCyclesData ((τ.F.obj j).hom ≫ g) s ((derivedEtalePullback Λ (τ.F.obj j).hom).obj B))
    (x'' : NearbyCyclesData ((τ.π.app j).left ≫ (τ.F.obj j).hom ≫ g) s B') (a' : DerivedArrowOver (τ.π.app j).left 0 B' ((derivedEtalePullback Λ (τ.F.obj j).hom).obj B)) (κ),
    a'.IsCartesianOfDegree → NearbyCyclesData.Can Λ x'' x a' κ → κ.IsCartesianOfDegree
def TowerDescentConstructibleDual : Prop := ∀ (T : DerivedTensorData Λ) ⦃G' G W S : SmallScheme₂⦄ [IsQuasiCompactSeparated G] [IsQuasiCompactSeparated W] [IsQuasiCompactSeparated S] [IsNoetherian S] (ν : G' ⟶ G) (g : G ⟶ W) (s : S ⟶ W),
  Nonempty (Tow l ν) →
  (∀ ⦃B' : D Λ G'⦄ ⦃B : D Λ G⦄ (a : DerivedArrowOver ν 0 B' B) (x' : NearbyCyclesData (ν ≫ g) s B') (x : NearbyCyclesData g s B), a.IsCartesianOfDegree → Bdd B →
    IsConstructibleComplex x'.B₀ → IsConstructibleComplex x.B₀) ∧
  ∀ ⦃ω E B : D Λ G⦄ ⦃ω' E' B' : D Λ G'⦄ (π : DerivedArrowOver (𝟙 G) 0 ω (T.ten E B)) (π' : DerivedArrowOver (𝟙 G') 0 ω' (T.ten E' B'))
    (w : DerivedArrowOver ν 0 ω' ω) (e : DerivedArrowOver ν 0 E' E) (b : DerivedArrowOver ν 0 B' B) (x' : NP T (ν ≫ g) s π') (x : NP T g s π) (κ),
    w.IsCartesianOfDegree → e.IsCartesianOfDegree → b.IsCartesianOfDegree → Bdd ω → Bd E → Bd B → T.PairingLiesOver π' π w e b → NearbyCyclesData.Can Λ x'.o x.o w κ → κ.IsCartesianOfDegree →
    IsConstructibleComplex x'.o.B₀ → IsConstructibleComplex x'.e.B₀ → IsConstructibleComplex x'.b.B₀ → T.IsDual x'.π₀ → T.IsDual x.π₀
def SmoothLocalAcyclicity : Prop := ForallValuationTraits l fun O K _ _ _ _ => ∀ ⦃X : SmallScheme₂⦄ [IsQuasiCompactSeparated X] (f : X ⟶ Sp O) [Smooth f] (Φ : Fib O K f),
  (DerivedArrowOver.u Φ.g : DerivedArrowOver Φ.g 0 (done Λ Φ.G) (done Λ X)).IsPush
def NearbyCyclesConstructible : Prop := ∀ N : ℕ, ForallValuationTraits l fun O K _ _ _ _ => ∀ ⦃A : SmallScheme₂⦄ (f : A ⟶ Sp O) (t : Fin N → Γ(A, ⊤)), IsAff f t →
  ∀ (Φ : Fib O K f) (B : D Λ Φ.G) (x : NearbyCyclesData Φ.g Φ.i B), IsConstructibleComplex B → IsConstructibleComplex x.B₀
def NearbyCyclesCommuteDuality : Prop := ∀ (T : DerivedTensorData Λ) (N : ℕ), ForallValuationTraits l fun O K _ _ _ _ => ∀ ⦃A : SmallScheme₂⦄ (f : A ⟶ Sp O) (t : Fin N → Γ(A, ⊤)),
  IsAff f t → ∀ (Φ : Fib O K f) ⦃E B : D Λ Φ.G⦄ (π : DerivedArrowOver (𝟙 Φ.G) 0 (done Λ Φ.G) (T.ten E B)) (x : NP T Φ.g Φ.i π),
  IsConstructibleComplex E → IsConstructibleComplex B → T.IsDual π → T.IsDual x.π₀
def NearbyCyclesSelfDualOnModel : Prop := ∀ (T : DerivedTensorData Λ), ForallValuationTraits l fun O K _ _ _ _ => ∀ ⦃X : SmallScheme₂⦄ [IsAffine X] (f : X ⟶ Sp O) [LocallyOfFiniteType f]
  (Φ : Fib O K f) (n : ℕ) [SmoothOfRelativeDimension n Φ.fG] (x : NP T Φ.g Φ.i (T.un (done Λ Φ.G))),
  IsConstructibleComplex x.b.B₀ ∧ IsConstructibleComplex x.e.B₀ ∧ ∃ (ω : D Λ Φ.S) (tr : DerivedArrowOver (𝟙 Φ.S) 0 ω x.o.B₀), Bdd ω ∧ T.Bid ω ∧
    T.IsDual (tr.comp x.π₀ (𝟙 Φ.S) 0)
end NearbyCycles
end
end
section
open CategoryTheory Limits AlgebraicGeometry Opposite EtaleCohomologyTheory EtaleDuality
noncomputable section
namespace NearbyCycles
namespace EtaleTowerBaseChange

def liftEquiv {T S T' S' Z : SmallScheme₂} {a : T' ⟶ T} {g' : T' ⟶ S'} {g : T ⟶ S} {b : S' ⟶ S}
    (sq : IsPullback a g' g b) (x : Z ⟶ S') :
    {z : Z ⟶ T' // z ≫ g' = x} ≃ {w : Z ⟶ T // w ≫ g = x ≫ b} where
  toFun z := ⟨z.1 ≫ a, by rw [Category.assoc, sq.w, ← Category.assoc, z.2]⟩
  invFun w := ⟨sq.lift w.1 x w.2, sq.lift_snd _ _ _⟩
  left_inv z := Subtype.ext (sq.hom_ext (by simp) (by simp [z.2]))
  right_inv w := Subtype.ext (sq.lift_fst _ _ _)

theorem etale_of_top {X Y : SmallScheme₂} (f : X ⟶ Y) (h : Etale (f ∣_ ⊤)) : Etale f :=
  haveI : IsZariskiLocalAtTarget @Etale := HasRingHomProperty.instIsZariskiLocalAtTarget (P := @Etale) (Q := RingHom.Etale)
  IsZariskiLocalAtTarget.of_iSup_eq_top (P := @Etale) (fun _ : Unit => ⊤) (by simp) fun _ => h

theorem primeToEllEtale_baseChange {l : ℕ} {T S T' S' : SmallScheme₂} {a : T' ⟶ T} {g' : T' ⟶ S'} {g : T ⟶ S} {b : S' ⟶ S}
    (sq : IsPullback a g' g b) (h : EtP l g Set.univ) : EtP l g' Set.univ := by
  obtain ⟨h1, h2⟩ := h
  have hE : Etale g := etale_of_top g (h2 ⊤ rfl).1
  have hE' : Etale g' := MorphismProperty.IsStableUnderBaseChange.of_isPullback (P := @Etale) sq hE
  refine ⟨MorphismProperty.IsStableUnderBaseChange.of_isPullback (P := @IsFinite) sq h1, fun W _ => ⟨inferInstance, fun y _ => ?_⟩⟩
  rw [Nat.card_congr (liftEquiv sq y.x)]
  exact (h2 ⊤ rfl).2 (y.map b) trivial

theorem primeToEllEtale_overPullback_map {l : ℕ} {S S' : SmallScheme₂} (b : S' ⟶ S) {X Y : Over S} (f : X ⟶ Y) (h : EtP l f.left Set.univ) :
    EtP l ((Over.pullback b).map f).left Set.univ := by
  refine primeToEllEtale_baseChange (g := f.left) (a := pullback.fst X.hom b) (b := pullback.fst Y.hom b) ?_ h
  refine IsPullback.of_bot (v₂₁ := pullback.snd Y.hom b) (v₂₂ := Y.hom) (h₃₁ := b) ?_ ?_ (IsPullback.of_hasPullback _ _)
  · have e1 : ((Over.pullback b).map f).left ≫ pullback.snd Y.hom b = pullback.snd X.hom b := by
      simp only [Over.pullback_map_left]; exact pullback.lift_snd _ _ _
    have e2 : f.left ≫ Y.hom = X.hom := Over.w f
    rw [e1, e2]
    exact IsPullback.of_hasPullback _ _
  · simp only [Over.pullback_map_left]; exact (pullback.lift_fst _ _ _).symm

theorem nonempty_tower_baseChange {l : ℕ} {T S T' S' : SmallScheme₂} {s : T ⟶ S} (h : Nonempty (Tow l s)) {s' : T' ⟶ S'} {a : T' ⟶ T}
    {b : S' ⟶ S} (sq : IsPullback a s' s b) : Nonempty (Tow l s') := by
  obtain ⟨τ⟩ := h
  obtain ⟨hl⟩ := τ.lim
  let P : Over S ⥤ Over S' := Over.pullback b
  have hP : IsLimit (P.mapCone (Cone.mk _ τ.π)) := isLimitOfPreserves P hl
  let e : Over.mk s' ≅ P.obj (Over.mk s) :=
    Over.isoMk sq.isoPullback (by simp [P])
  let π' : (Functor.const τ.I).obj (Over.mk s') ⟶ τ.F ⋙ P := (Functor.const τ.I).map e.hom ≫ (P.mapCone (Cone.mk _ τ.π)).π
  refine ⟨⟨τ.I, τ.F ⋙ P, π', ⟨hP.ofIsoLimit (Cone.ext e.symm (fun j => by simp [π']))⟩, fun i => ?_, fun i j a => ?_⟩⟩
  · exact primeToEllEtale_baseChange (IsPullback.of_hasPullback (τ.F.obj i).hom b) (τ.et i)
  · exact primeToEllEtale_overPullback_map b (τ.F.map a) (τ.et' a)

end EtaleTowerBaseChange
end NearbyCycles
end
end
section
open CategoryTheory Limits AlgebraicGeometry Opposite EtaleCohomologyTheory EtaleDuality
noncomputable section
namespace NearbyCycles
namespace EtaleTowerOfField

theorem spm_preimage_hom {A B : Type} [CommRing A] [CommRing B] (f : Sp A ⟶ Sp B) : specMapOfRingHom₂ (Spec.preimage f).hom = f := by
  show Spec.map (CommRingCat.ofHom (Spec.preimage f).hom) = f
  rw [CommRingCat.ofHom_hom, Spec.map_preimage]

theorem eq_of_specMap_eq₂ {A B : Type} [CommRing A] [CommRing B] {f g : A →+* B} (h : specMapOfRingHom₂ f = specMapOfRingHom₂ g) : f = g :=
  congrArg CommRingCat.Hom.hom (Spec.map_injective h)

theorem specMap_comp_eq_comp {A B C : Type} [CommRing A] [CommRing B] [CommRing C] (f : A →+* B) (g : B →+* C) :
    specMapOfRingHom₂ (g.comp f) = specMapOfRingHom₂ g ≫ specMapOfRingHom₂ f := by
  rw [← Spec.map_comp]; rfl

def ptEquiv {F E Ω : Type} [CommRing F] [CommRing E] [CommRing Ω] (f : F →+* E) (ψ : F →+* Ω) :
    {z : Sp Ω ⟶ Sp E // z ≫ specMapOfRingHom₂ f = specMapOfRingHom₂ ψ} ≃ {φ : E →+* Ω // φ.comp f = ψ} where
  toFun z := ⟨(Spec.preimage z.1).hom, eq_of_specMap_eq₂ (by rw [specMap_comp_eq_comp, spm_preimage_hom, z.2])⟩
  invFun φ := ⟨specMapOfRingHom₂ φ.1, by rw [← specMap_comp_eq_comp, φ.2]⟩
  left_inv z := Subtype.ext (spm_preimage_hom _)
  right_inv φ := Subtype.ext (by
    show (Spec.preimage (Spec.map (CommRingCat.ofHom φ.1))).hom = φ.1
    rw [Spec.preimage_map]; rfl)

def algEquiv' {F E Ω : Type} [CommRing F] [CommRing E] [CommRing Ω] [Algebra F E] (ψ : F →+* Ω) :
    {φ : E →+* Ω // φ.comp (algebraMap F E) = ψ} ≃ @AlgHom F E Ω _ _ _ _ ψ.toAlgebra :=
  letI := ψ.toAlgebra
  { toFun := fun φ => AlgHom.mk φ.1 (fun r => RingHom.congr_fun φ.2 r)
    invFun := fun g => ⟨g.toRingHom, RingHom.ext g.commutes⟩
    left_inv := fun _ => rfl
    right_inv := fun _ => rfl }

theorem primeToEllEtale_of_not_dvd_finrank {l : ℕ} {F E : Type} [Field F] [CommRing E] [CharZero F] [Algebra F E] (hE : IsField E)
    (hfin : Module.Finite F E) (hd : ¬ l ∣ Module.finrank F E) : EtP l (specMapOfRingHom₂ (algebraMap F E)) Set.univ := by
  let _ := hE.toField
  have : Algebra.IsSeparable F E := inferInstance
  have hE : Etale (specMapOfRingHom₂ (algebraMap F E)) := by
    rw [HasRingHomProperty.Spec_iff (P := @Etale)]
    show RingHom.Etale (algebraMap F E)
    rw [RingHom.etale_algebraMap]
    have := Algebra.FormallyEtale.of_isSeparable F E
    have : Algebra.FinitePresentation F E := Algebra.FinitePresentation.of_finiteType.1 inferInstance
    exact {}
  refine ⟨(IsFinite.SpecMap_iff _).2 (RingHom.finite_algebraMap.2 hfin), fun W _ => ⟨inferInstance, fun y _ => ?_⟩⟩
  set ψ := (Spec.preimage y.x).hom
  have hy : y.x = specMapOfRingHom₂ ψ := (spm_preimage_hom _).symm
  have e1 : Nat.card {z : Sp y.Ω ⟶ Sp E // z ≫ specMapOfRingHom₂ (algebraMap F E) = y.x} =
      Nat.card {z : Sp y.Ω ⟶ Sp E // z ≫ specMapOfRingHom₂ (algebraMap F E) = specMapOfRingHom₂ ψ} := by rw [← hy]
  rw [e1, Nat.card_congr ((ptEquiv _ ψ).trans (algEquiv' ψ))]
  let _ := ψ.toAlgebra
  rw [← Field.finSepDegree_eq_of_isAlgClosed, Field.finSepDegree_eq_finrank_of_isSeparable]
  exact hd

section
variable {K' : Type} [Field K'] [CharZero K'] (L : Subfield K')

abbrev FiniteSubextension := {M : IntermediateField L K' // FiniteDimensional L M}

instance dir_FSub : IsDirected (FiniteSubextension L) (· ≤ ·) :=
  ⟨fun a b => by
    have := a.2
    have := b.2
    exact ⟨⟨a.1 ⊔ b.1, inferInstance⟩, le_sup_left (a := a.1), le_sup_right (a := a.1)⟩⟩

instance ne_FSub : Nonempty (FiniteSubextension L) := ⟨⟨⊥, inferInstance⟩⟩

def subextensionSubalgebra (M : FiniteSubextension L) : Subalgebra L K' := M.1.toSubalgebra

theorem subextensionSubalgebra_mono : Monotone (subextensionSubalgebra L) := fun _ _ h _ hx => h hx

theorem htop (aL : Algebra.IsAlgebraic L K') (b : K') : ∃ i, b ∈ subextensionSubalgebra L i :=
  ⟨⟨IntermediateField.adjoin L {b}, IntermediateField.adjoin.finiteDimensional
    (Algebra.IsAlgebraic.isAlgebraic b).isIntegral⟩, IntermediateField.mem_adjoin_simple_self L b⟩

theorem primeToEllEtale_inclusion {l : ℕ} (deg : ∀ M : IntermediateField L K', FiniteDimensional L M → ¬ l ∣ Module.finrank L M)
    {M M' : FiniteSubextension L} (h : subextensionSubalgebra L M ≤ subextensionSubalgebra L M') : EtP l (specMapOfRingHom₂ (Subalgebra.inclusion h).toRingHom) Set.univ := by
  have hF : IsField (subextensionSubalgebra L M) := Field.toIsField (↥M.1)
  have hF' : IsField (subextensionSubalgebra L M') := Field.toIsField (↥M'.1)
  let _ := hF.toField
  have : CharZero (subextensionSubalgebra L M) := inferInstance
  let _ : Algebra (subextensionSubalgebra L M) (subextensionSubalgebra L M') := (Subalgebra.inclusion h).toRingHom.toAlgebra
  have : IsScalarTower L (subextensionSubalgebra L M) (subextensionSubalgebra L M') := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
  have h1 : FiniteDimensional L (subextensionSubalgebra L M') := M'.2
  have h0 : FiniteDimensional L (subextensionSubalgebra L M) := M.2
  have hfin : Module.Finite (subextensionSubalgebra L M) (subextensionSubalgebra L M') := Module.Finite.of_restrictScalars_finite L _ _
  have hm := Module.finrank_mul_finrank L (subextensionSubalgebra L M) (subextensionSubalgebra L M')
  refine primeToEllEtale_of_not_dvd_finrank hF' hfin fun hd => deg _ M'.2 ?_
  have h2 : l ∣ Module.finrank L (subextensionSubalgebra L M') := hm ▸ Dvd.dvd.mul_left hd _
  exact h2

theorem tow_field {l : ℕ} (aL : Algebra.IsAlgebraic L K')
    (deg : ∀ M : IntermediateField L K', FiniteDimensional L M → ¬ l ∣ Module.finrank L M) :
    Nonempty (Tow l (specMapOfRingHom₂ (algebraMap L K'))) := by
  obtain ⟨hc⟩ := dir_isLimit (S := subextensionSubalgebra L) (hS := subextensionSubalgebra_mono L) (htop L aL)
  refine ⟨⟨(FiniteSubextension L)ᵒᵖ, dir_F (subextensionSubalgebra L) (subextensionSubalgebra_mono L), (dir_c (subextensionSubalgebra L) (subextensionSubalgebra_mono L)).π, ⟨hc⟩, fun i => ?_,
    fun i j a => primeToEllEtale_inclusion L deg _⟩⟩
  have hF : IsField (subextensionSubalgebra L i.unop) := Field.toIsField (↥i.unop.1)
  have h1 : FiniteDimensional L (subextensionSubalgebra L i.unop) := i.unop.2
  exact primeToEllEtale_of_not_dvd_finrank hF h1 (deg _ i.unop.2)

end
end EtaleTowerOfField
end NearbyCycles
end
end
section
open CategoryTheory Limits AlgebraicGeometry EtaleCohomologyTheory EtaleDuality
noncomputable section
namespace NearbyCycles
theorem smoothLocalAcyclicity₂ (Λ : Type) [Field Λ] (l : ℕ) [Coef Λ l 1] : SmoothLocalAcyclicity Λ l := by
  intro O K _ _ _ _ _ hl _ _ X _ f _ Φ
  have hb := smooth_baseChange_along (Λ := Λ) (k := 1) (inv_of_isUnit hl) (specMapOfRingHom₂ (algebraMap O K)) f
  refine hb (DerivedArrowOver.u Φ.g) (DerivedArrowOver.u (specMapOfRingHom₂ (algebraMap O K))) (DerivedArrowOver.u Φ.fG) (DerivedArrowOver.u f)
    ⟨Φ.sqG.flip, DerivedArrowOver.cst_isCartesianOfDegree _, DerivedArrowOver.cst_isCartesianOfDegree _, ?_⟩ (bounded_single₂ _) isPush_u_spm_algebraMap_of_trait
  exact (DerivedArrowOver.cst_comp _ _).trans (DerivedArrowOver.cst_comp _ _).symm
end NearbyCycles
end
end
section
open CategoryTheory Limits AlgebraicGeometry EtaleCohomologyTheory EtaleDuality IsLocalRing
noncomputable section
namespace NearbyCycles
variable (Λ : Type) [Field Λ] (l : ℕ)
def NearbyCyclesConstructibleInDim (N : ℕ) : Prop := ForallValuationTraits l fun O K _ _ _ _ => ∀ ⦃A : SmallScheme₂⦄ (f : A ⟶ Sp O) (t : Fin N → Γ(A, ⊤)), IsAff f t →
  ∀ (Φ : Fib O K f) (B : D Λ Φ.G) (x : NearbyCyclesData Φ.g Φ.i B), IsConstructibleComplex B → IsConstructibleComplex x.B₀
def ProjectiveNearbyConstructible (N : ℕ) : Prop := ForallValuationTraits l fun O K _ _ _ _ => ∀ (Φ : Fib O K (ProjSpace.π O N)) (B : D Λ Φ.G)
  (x : NearbyCyclesData Φ.g Φ.i B), IsConstructibleComplex B → IsConstructibleComplex x.B₀
theorem ncCons_of (hR : ∀ N, ProjectiveNearbyConstructible Λ l N → NearbyCyclesConstructibleInDim Λ l N) (hP : ∀ N, (∀ M < N, NearbyCyclesConstructibleInDim Λ l M) → ProjectiveNearbyConstructible Λ l N) :
    NearbyCyclesConstructible Λ l := by
  intro N
  induction N using Nat.strong_induction_on with
  | _ N ih => exact hR N (hP N ih)
end NearbyCycles
end
end
section
open CategoryTheory Limits AlgebraicGeometry EtaleCohomologyTheory EtaleDuality IsLocalRing
noncomputable section
namespace NearbyCycles
namespace NearbyCycleDualityReduction
variable (Λ : Type) [Field Λ] (l : ℕ)
def NearbyCyclesDualityAffineDim (N : ℕ) : Prop := ∀ (T : DerivedTensorData Λ), ForallValuationTraits l fun O K _ _ _ _ => ∀ ⦃A : SmallScheme₂⦄ (f : A ⟶ Sp O) (t : Fin N → Γ(A, ⊤)),
  IsAff f t → ∀ (Φ : Fib O K f) ⦃E B : D Λ Φ.G⦄ (π : DerivedArrowOver (𝟙 Φ.G) 0 (done Λ Φ.G) (T.ten E B)) (x : NP T Φ.g Φ.i π),
  IsConstructibleComplex E → IsConstructibleComplex B → T.IsDual π → T.IsDual x.π₀
def NearbyCyclesDualityProjective (N : ℕ) : Prop := ∀ (T : DerivedTensorData Λ), ForallValuationTraits l fun O K _ _ _ _ => ∀ (Φ : Fib O K (ProjSpace.π O N))
  ⦃E B : D Λ Φ.G⦄ (π : DerivedArrowOver (𝟙 Φ.G) 0 (done Λ Φ.G) (T.ten E B)) (x : NP T Φ.g Φ.i π),
  IsConstructibleComplex E → IsConstructibleComplex B → T.IsDual π → T.IsDual x.π₀
theorem ncDual_of_at (h : ∀ N, NearbyCyclesDualityAffineDim Λ l N) : NearbyCyclesCommuteDuality Λ l := fun T N => h N T
theorem ncDual_of_steps (hA : ∀ N, NearbyCyclesDualityProjective Λ l N → NearbyCyclesDualityAffineDim Λ l N)
    (hP : ∀ N, (∀ m, m < N → NearbyCyclesDualityAffineDim Λ l m) → NearbyCyclesDualityProjective Λ l N) : NearbyCyclesCommuteDuality Λ l := by
  apply ncDual_of_at
  intro N
  induction N using Nat.strong_induction_on with
  | _ N ih => exact hA N (hP N ih)
end NearbyCycleDualityReduction
end NearbyCycles
end
end
