import Gln.Reciprocity.RegularWeight.EtaleCohomology.NearbyCycles.GeometricPointStalks
import Gln.Functoriality.SmallRank.EtaleCohomology.Limits.AbelianGroupSystems
import Gln.Functoriality.SmallRank.EtaleCohomology.Foundations.LongExactSequence
import Gln.Functoriality.SmallRank.EtaleCohomology.Foundations.EtaleSheaves
import Gln.Reciprocity.RegularWeight.HomologicalAlgebra.DirectSystems.FiveLemma
import Gln.Functoriality.SmallRank.EtaleCohomology.BettiComparison.FinitePushforwardStalks
import Gln.Functoriality.SmallRank.EtaleCohomology.PoincareDuality.OffDiagonal
import Gln.Functoriality.SmallRank.EtaleCohomology.Pushforward.FiniteMorphisms
import Gln.Functoriality.SmallRank.EtaleCohomology.Foundations.Frobenius
import Gln.Functoriality.SmallRank.EtaleCohomology.Foundations.ProjectiveObjects
import Gln.Functoriality.SmallRank.EtaleCohomology.PoincareDuality.Defs
import Gln.Functoriality.SmallRank.EtaleCohomology.Limits.ProetaleBaseChange
import Gln.Reciprocity.RegularWeight.EtaleCohomology.NearbyCycleOperators.ModelsAndPoints
import Gln.Functoriality.SmallRank.EtaleCohomology.ArtinVanishing.UniversalHomeomorphism
import Gln.Functoriality.SmallRank.EtaleCohomology.Pushforward.MayerVietorisSquare
section
open CategoryTheory Limits AlgebraicGeometry EtaleCohomologyTheory IsLocalRing
noncomputable section
namespace NearbyCycles
open IntegralModel₂ MiddleDegreeVanishing
section
variable {Λ : Type} [CommRing Λ]
def cohomologyMapOfSquare {X' X T' T : SmallScheme₂} {f : X' ⟶ X} {m : ℤ} {K' : D Λ X'} {K : D Λ X} (φ : DerivedArrowOver f m K' K) (a' : T' ⟶ X') (a : T ⟶ X)
    (ζ : T' ⟶ T) (h : ζ ≫ a = a' ≫ f) (n k : ℤ) (hk : m + n = k) : PullbackHypercohomologyAlong K a n →ₗ[Λ] PullbackHypercohomologyAlong K' a' k :=
  (Classical.epsilon fun χ : DerivedArrowOver ζ m ((derivedEtalePullback Λ a').obj K') ((derivedEtalePullback Λ a).obj K) =>
    χ.comp (DerivedArrowOver.cartesianArrow a K) (a' ≫ f) m h = (DerivedArrowOver.cartesianArrow a' K').comp φ (a' ≫ f) m).actLinearMap n k hk
variable (Λ) in
structure SquareMapLaws : Prop where
  spec : ∀ {X' X T' T : SmallScheme₂} {f : X' ⟶ X} {m : ℤ} {K' : D Λ X'} {K : D Λ X} (φ : DerivedArrowOver f m K' K) (a' : T' ⟶ X') (a : T ⟶ X)
    (ζ : T' ⟶ T) (h : ζ ≫ a = a' ≫ f) (χ : DerivedArrowOver ζ m ((derivedEtalePullback Λ a').obj K') ((derivedEtalePullback Λ a).obj K)),
    χ.comp (DerivedArrowOver.cartesianArrow a K) (a' ≫ f) m h = (DerivedArrowOver.cartesianArrow a' K').comp φ (a' ≫ f) m → ∀ n k hk, cohomologyMapOfSquare φ a' a ζ h n k hk = χ.actLinearMap n k hk
  comp : ∀ {X'' X' X T'' T' T : SmallScheme₂} {f' : X'' ⟶ X'} {f : X' ⟶ X} {ff : X'' ⟶ X} (hf : f' ≫ f = ff) {m' m mm : ℤ}
    (hm : m' + m = mm) {K'' : D Λ X''} {K' : D Λ X'} {K : D Λ X} (φ' : DerivedArrowOver f' m' K'' K') (φ : DerivedArrowOver f m K' K) (a'' : T'' ⟶ X'')
    (a' : T' ⟶ X') (a : T ⟶ X) (ζ' : T'' ⟶ T') (ζ : T' ⟶ T) (ζζ : T'' ⟶ T) (h' : ζ' ≫ a' = a'' ≫ f') (h : ζ ≫ a = a' ≫ f)
    (hh : ζζ ≫ a = a'' ≫ ff), ζ' ≫ ζ = ζζ → ∀ n k j hk hj hjj y,
    cohomologyMapOfSquare φ' a'' a' ζ' h' k j hj (cohomologyMapOfSquare φ a' a ζ h n k hk y) = cohomologyMapOfSquare (φ'.comp φ ff mm) a'' a ζζ hh n j hjj y
  bij : ∀ {X' X T' T : SmallScheme₂} {f : X' ⟶ X} {K' : D Λ X'} {K : D Λ X} (φ : DerivedArrowOver f 0 K' K) (a' : T' ⟶ X') (a : T ⟶ X) (ζ : T' ⟶ T)
    (sq : IsPullback a' ζ f a), BCAlong Λ f a → Bdd K' → φ.IsPush → ∀ n, Function.Bijective (cohomologyMapOfSquare φ a' a ζ sq.w.symm n n (zero_add n))
  iso : ∀ {X T : SmallScheme₂} {K' K : D Λ X} (φ : DerivedArrowOver (𝟙 X) 0 K' K) (a : T ⟶ X), φ.IsCartesianOfDegree →
    ∀ n, Function.Bijective (cohomologyMapOfSquare φ a a (𝟙 T) (by simp) n n (zero_add n))
  auxTermNine : ∀ {X T : SmallScheme₂} {K' K : D Λ X} (φ : DerivedArrowOver (𝟙 X) 0 K' K) (a : T ⟶ X) n y,
    cohomologyMapOfSquare φ a a (𝟙 T) (by simp) n n (zero_add n) y = (auxTermNine Λ φ a).act y n
  ex : ∀ {X T : SmallScheme₂} {K₁ K₂ K₃ : D Λ X} (R : Tri K₁ K₂ K₃) (a : T ⟶ X) (n k : ℤ) (hk : 1 + n = k),
    Function.Exact (cohomologyMapOfSquare R.a a a (𝟙 T) (by simp) n n (zero_add n)) (cohomologyMapOfSquare R.b a a (𝟙 T) (by simp) n n (zero_add n)) ∧
    Function.Exact (cohomologyMapOfSquare R.b a a (𝟙 T) (by simp) n n (zero_add n)) (cohomologyMapOfSquare R.c a a (𝟙 T) (by simp) n k hk) ∧
    Function.Exact (cohomologyMapOfSquare R.c a a (𝟙 T) (by simp) n k hk) (cohomologyMapOfSquare R.a a a (𝟙 T) (by simp) k k (zero_add k))
variable {O K : Type} [CommRing O] [Field K] [Algebra O K] [Trait O K]
  {ν : TraitValuation O} {A : IntegralModel₂ O K} {J : Type} {Δ : DegreeFunctions ν A J} {S : Finset J} {d : J → ℚ} {μ : ModelModification Λ A} (tw : ModificationTower ν Δ S d μ)
def ModificationTower.ζ {T : SmallScheme₂} (g : T ⟶ μ.B.M) (m m' : ℕ) (h : m ≤ m') : pullback (tw.os m').r g ⟶ pullback (tw.os m).r g :=
  pullback.lift (pullback.fst _ _ ≫ (tw.st m m' h).r) (pullback.snd _ _)
    (by rw [Category.assoc, tw.st_r, pullback.condition])
def ModificationTower.SystemArrowsExist (p : ∀ m, TruncationPiece (tw.μs m).B.M) (p₀ : TruncationPiece μ.B.M) : Prop :=
  (∀ m m' (h : m ≤ m'), (p m').TruncationPieceLeOver (tw.st m m' h).r (p m)) ∧ ∀ m, (p₀.pre (tw.os m).r).TruncationPieceLeOver (𝟙 _) (p m)
def ModificationTower.IsPieceColimit (p : ∀ m, TruncationPiece (tw.μs m).B.M) (p₀ : TruncationPiece μ.B.M) {T : SmallScheme₂} (g : T ⟶ μ.B.M) : Prop := ∀ n : ℤ,
  (∀ z : PullbackHypercohomologyAlong (p₀.ob (μ.B.Ψ Λ)) g n, ∃ m, ∃ y : PullbackHypercohomologyAlong ((p m).ob ((tw.μs m).B.Ψ Λ)) (pullback.fst (tw.os m).r g) n,
    cohomologyMapOfSquare (TruncationPiece.lo (p₀.pre (tw.os m).r) (p m) (DerivedArrowOver.id _)) (pullback.fst (tw.os m).r g) _ (𝟙 _) (by simp) n n (zero_add n) y =
    cohomologyMapOfSquare (TruncationPiece.lo (p₀.pre (tw.os m).r) p₀ (psi Λ (tw.os m).r (tw.os m).d (tw.os m).wd)) (pullback.fst (tw.os m).r g) g
      (pullback.snd _ _) pullback.condition.symm n n (zero_add n) z) ∧
  ∀ m (y : PullbackHypercohomologyAlong ((p m).ob ((tw.μs m).B.Ψ Λ)) (pullback.fst (tw.os m).r g) n),
    cohomologyMapOfSquare (TruncationPiece.lo (p₀.pre (tw.os m).r) (p m) (DerivedArrowOver.id _)) (pullback.fst (tw.os m).r g) _ (𝟙 _) (by simp) n n (zero_add n) y = 0 →
    ∃ m', ∃ h : m ≤ m', cohomologyMapOfSquare (TruncationPiece.lo (p m') (p m) (psi Λ (tw.st m m' h).r (tw.st m m' h).d (tw.st m m' h).wd))
      (pullback.fst (tw.os m').r g) (pullback.fst (tw.os m).r g) (tw.ζ g m m' h) (pullback.lift_fst _ _ _) n n (zero_add n) y = 0
def ModificationTower.IsLowDegreeLocus (N : ∀ m, Set (tw.μs m).B.M) : Prop :=
  ∀ m, (tw.μs m).Rep (N m) {y | ∃ j ∈ S, Δ.deg j y < (d j : ℝ) - tw.cs m}
def ModificationTower.Q {N : ∀ m, Set (tw.μs m).B.M} (hN : tw.IsLowDegreeLocus N) (s : TruncationPiece μ.B.M) (t : ∀ B : IntegralModel₂ O K, ClosedPair B.M) (m : ℕ) :
    TruncationPiece (tw.μs m).B.M where
  F := (s.pre (tw.os m).r).F
  cF := (s.pre (tw.os m).r).cF
  Y := (s.pre (tw.os m).r).Y ⊓ ⟨(N m)ᶜ, (hN m).1.isOpen_compl⟩
  dj := (s.pre (tw.os m).r).dj.mono_right Set.inter_subset_left
  t := t _
def genericFibrePair (B : IntegralModel₂ O K) : ClosedPair B.M := pairUnivClosed B.sp B.isClosed_sp₂
def univPairOfModel (B : IntegralModel₂ O K) : ClosedPair B.M := ClosedPair.univ _
end
variable (Λ : Type) [CommRing Λ] (l : ℕ)
def ForallModificationTowers (P : ∀ (O K : Type) [CommRing O] [Field K] [Algebra O K] [Trait O K] (ν : TraitValuation O) (A : IntegralModel₂ O K) (J : Type)
    (Δ : DegreeFunctions ν A J) (S : Finset J) (d : J → ℚ) (μ : ModelModification Λ A), TruncationPiece μ.B.M → TruncationPiece μ.B.M → ModificationTower ν Δ S d μ → Prop) : Prop :=
  ForallTraits l fun O K _ _ _ _ => ∀ (ν : TraitValuation O) (A : IntegralModel₂ O K) (J : Type) (Δ : DegreeFunctions ν A J) (S : Finset J)
  (d : J → ℚ) (μ : ModelModification Λ A) (s s₀ : TruncationPiece μ.B.M), (∀ j ∈ S, μ.Cut Δ j (d j)) → μ.B.spᶜ ⊆ s₀.Y → s₀.F = s.F → s₀.Y ≤ s.Y →
  s₀.t = spP μ.B → (∀ y : μ.B.Pt, y.red.pt ∈ s.Y → (∀ j ∈ S, Δ.deg j (y.map μ.a μ.ov) ≤ d j) ∧
    (y.red.pt ∈ s₀.Y ↔ ∀ j ∈ S, Δ.deg j (y.map μ.a μ.ov) = d j)) → ∀ tw : ModificationTower ν Δ S d μ, P O K ν A J Δ S d μ s s₀ tw
def KzA : Prop := ForallModificationTowers Λ l fun _ _ _ _ _ _ _ _ _ _ _ _ μ s s₀ tw => ∀ ⦃T : SmallScheme₂⦄ [IsQuasiCompactSeparated T] (g : T ⟶ μ.B.M), IsProEt g →
  tw.IsPieceColimit (tw.P s) s₀ g → IsCohomologyColimitAt Λ (tw.W s) (s₀.ob (μ.B.Ψ Λ)) (tw.ρ s) (tw.β s s₀) g
def KzB : Prop := ForallModificationTowers Λ l fun _ _ _ _ _ _ _ _ _ _ _ _ μ s s₀ tw => (∃ N, tw.IsLowDegreeLocus N) ∧ ∀ N (hN : tw.IsLowDegreeLocus N),
  (tw.SystemArrowsExist (tw.Q hN s spP) s₀ ∧ tw.SystemArrowsExist (tw.Q hN s genericFibrePair) (s₀.wt (genericFibrePair _)) ∧ tw.SystemArrowsExist (tw.Q hN s univPairOfModel) (s₀.wt (univPairOfModel _))) ∧
  ∀ ⦃T : SmallScheme₂⦄ (g : T ⟶ μ.B.M), tw.IsPieceColimit (tw.Q hN s spP) s₀ g → tw.IsPieceColimit (tw.P s) s₀ g
def KzC : Prop := ForallModificationTowers Λ l fun _ _ _ _ _ _ _ _ _ _ _ _ μ s s₀ tw => ∀ N (hN : tw.IsLowDegreeLocus N) ⦃T : SmallScheme₂⦄ [IsQuasiCompactSeparated T] (g : T ⟶ μ.B.M),
  IsProEt g → tw.SystemArrowsExist (tw.Q hN s spP) s₀ → tw.SystemArrowsExist (tw.Q hN s genericFibrePair) (s₀.wt (genericFibrePair _)) → tw.SystemArrowsExist (tw.Q hN s univPairOfModel) (s₀.wt (univPairOfModel _)) →
  tw.IsPieceColimit (tw.Q hN s genericFibrePair) (s₀.wt (genericFibrePair _)) g → tw.IsPieceColimit (tw.Q hN s univPairOfModel) (s₀.wt (univPairOfModel _)) g → tw.IsPieceColimit (tw.Q hN s spP) s₀ g
def KzD : Prop := ForallModificationTowers Λ l fun _ _ _ _ _ _ _ _ _ _ _ _ μ s s₀ tw => ∀ N (hN : tw.IsLowDegreeLocus N) ⦃T : SmallScheme₂⦄ [IsQuasiCompactSeparated T] (g : T ⟶ μ.B.M),
  IsProEt g → tw.SystemArrowsExist (tw.Q hN s univPairOfModel) (s₀.wt (univPairOfModel _)) → tw.IsPieceColimit (tw.Q hN s univPairOfModel) (s₀.wt (univPairOfModel _)) g
def KzE : Prop := ForallModificationTowers Λ l fun O _ _ _ _ _ ν _ J Δ S d μ s s₀ tw => ∀ N (hN : tw.IsLowDegreeLocus N) (W : μ.B.M.Opens) (hW : IsAffineOpen W),
  W ≤ s.Y → ∀ (a : J → Δ.I) (hWa : ∀ j ∈ S, W ≤ μ.a ⁻¹ᵁ Δ.U (a j)) (t : J → O) (σ : J → Γ(μ.B.M, W)), (∀ j ∈ S, t j ≠ 0) →
  (∀ j ∈ S, ν.v (t j) = d j) →
  (∀ j (hj : j ∈ S), μ.a.appLE (Δ.U (a j)) W (hWa j hj) (Δ.δ (a j) j) * σ j = μ.B.cst W (t j)) →
  (∀ z ∈ W, (z ∈ s₀.Y ↔ z ∈ μ.B.M.basicOpen (∏ j ∈ S, σ j))) →
  (∀ (m : ℕ) (t' : O), t' ≠ 0 → ν.v t' = tw.cs m → (∀ j ∈ S, d j = 0 ∨ tw.cs m ≤ d j) →
    ∀ (k : ℕ) (ι : Fin k ≃ {j // j ∈ S ∧ d j ≠ 0}), TorsionFreeQuotientAlgebra.ChartAt tw m W hW σ t' k ι) →
  ∀ (R : Type) [CommRing R] (g : Sp R ⟶ μ.B.M), IsProEt g → Set.range g ⊆ W →
  tw.SystemArrowsExist (tw.Q hN s genericFibrePair) (s₀.wt (genericFibrePair _)) → tw.IsPieceColimit (tw.Q hN s genericFibrePair) (s₀.wt (genericFibrePair _)) g
theorem strictStalkColimitOfCharts_of (a : KzA Λ l) (b : KzB Λ l) (c : KzC Λ l) (e : KzD Λ l) (f : KzE Λ l) : StrictStalkColimitOfCharts Λ l := by
  intro O K _ _ _ _ _ hl hL ν A J Δ S d μ s s₀ hc hsp hF hYY ht hpt tw x _ W hW hxW hWY a' hWa t σ h1 h2 h3 h4 h5 R _ _ g r hg hx _
  obtain ⟨⟨N, hN⟩, hb⟩ := b O K hl hL ν A J Δ S d μ s s₀ hc hsp hF hYY ht hpt tw
  obtain ⟨⟨s1, s2, s3⟩, hb⟩ := hb N hN
  have hr : Set.range g ⊆ W := by
    rintro _ ⟨p, rfl⟩
    have e1 : g (closedPoint R) = x.pt := by
      have : x.pt = g (specMapOfRingHom₂ (r.comp (residue R)) (closedPoint x.Ω)) := by
        rw [GPt.pt, ← hx]; rfl
      rw [this]; congr 1
      have : IsLocalHom (r.comp (residue R)) := ⟨fun u hu => by
        by_contra h
        have h0 : residue R u = 0 := (residue_eq_zero_iff u).2 h
        rw [RingHom.comp_apply, h0, map_zero] at hu
        exact not_isUnit_zero hu⟩
      exact (IsLocalRing.comap_closedPoint (r.comp (residue R))).symm
    exact ((IsLocalRing.specializes_closedPoint p).map g.continuous).mem_open W.isOpen (e1 ▸ hxW)
  exact a O K hl hL ν A J Δ S d μ s s₀ hc hsp hF hYY ht hpt tw g hg (hb g
    (c O K hl hL ν A J Δ S d μ s s₀ hc hsp hF hYY ht hpt tw N hN g hg s1 s2 s3
      (f O K hl hL ν A J Δ S d μ s s₀ hc hsp hF hYY ht hpt tw N hN W hW hWY a' hWa t σ h1 h2 h3 h4 h5 R g hg hr s2)
      (e O K hl hL ν A J Δ S d μ s s₀ hc hsp hF hYY ht hpt tw N hN g hg s3)))
end NearbyCycles
end
end
section
open CategoryTheory Limits AlgebraicGeometry EtaleCohomologyTheory
noncomputable section
namespace NearbyCycles
namespace CohomologyMapOverSquare
variable {Λ : Type} [CommRing Λ]

theorem fgMove {X Y₁ Y₂ Z : SmallScheme₂} {f₁ : X ⟶ Y₁} {g₁ : Y₁ ⟶ Z} {f₂ : X ⟶ Y₂} {g₂ : Y₂ ⟶ Z}
    {n₁ m₁ n₂ m₂ k : ℤ} {K : D Λ X} {L₁ : D Λ Y₁} {L₂ : D Λ Y₂} {M : D Λ Z} (φ₁ : DerivedArrowOver f₁ n₁ K L₁)
    (ψ₁ : DerivedArrowOver g₁ m₁ L₁ M) (φ₂ : DerivedArrowOver f₂ n₂ K L₂) (ψ₂ : DerivedArrowOver g₂ m₂ L₂ M) {fg fg' : X ⟶ Z} (e : fg = fg')
    (h₁ : f₁ ≫ g₁ = fg) (h₂ : f₂ ≫ g₂ = fg) (h₁' : f₁ ≫ g₁ = fg') (h₂' : f₂ ≫ g₂ = fg')
    (hk₁ : n₁ + m₁ = k) (hk₂ : n₂ + m₂ = k)
    (H : φ₁.comp ψ₁ fg k h₁ hk₁ = φ₂.comp ψ₂ fg k h₂ hk₂) :
    φ₁.comp ψ₁ fg' k h₁' hk₁ = φ₂.comp ψ₂ fg' k h₂' hk₂ := by
  subst e; exact H

theorem exChi {X' X T' T : SmallScheme₂} {f : X' ⟶ X} {m : ℤ} {K' : D Λ X'} {K : D Λ X} (φ : DerivedArrowOver f m K' K)
    (a' : T' ⟶ X') (a : T ⟶ X) (ζ : T' ⟶ T) (h : ζ ≫ a = a' ≫ f) :
    ∃ χ : DerivedArrowOver ζ m ((derivedEtalePullback Λ a').obj K') ((derivedEtalePullback Λ a).obj K),
      χ.comp (DerivedArrowOver.cartesianArrow a K) (a' ≫ f) m h = (DerivedArrowOver.cartesianArrow a' K').comp φ (a' ≫ f) m :=
  ((DerivedArrowOver.cart_isCartesianOfDegree a K).bij ζ (a' ≫ f) h m m (add_zero m) _).2 _

theorem cohomologyMapOfSquare_eq {X' X T' T : SmallScheme₂} {f : X' ⟶ X} {m : ℤ} {K' : D Λ X'} {K : D Λ X} (φ : DerivedArrowOver f m K' K)
    (a' : T' ⟶ X') (a : T ⟶ X) (ζ : T' ⟶ T) (h : ζ ≫ a = a' ≫ f)
    (χ : DerivedArrowOver ζ m ((derivedEtalePullback Λ a').obj K') ((derivedEtalePullback Λ a).obj K))
    (hχ : χ.comp (DerivedArrowOver.cartesianArrow a K) (a' ≫ f) m h = (DerivedArrowOver.cartesianArrow a' K').comp φ (a' ≫ f) m) (n k : ℤ) (hk : m + n = k) :
    cohomologyMapOfSquare φ a' a ζ h n k hk = χ.actLinearMap n k hk := by
  have hs := Classical.epsilon_spec (p := fun χ : DerivedArrowOver ζ m ((derivedEtalePullback Λ a').obj K') ((derivedEtalePullback Λ a).obj K) =>
    χ.comp (DerivedArrowOver.cartesianArrow a K) (a' ≫ f) m h = (DerivedArrowOver.cartesianArrow a' K').comp φ (a' ≫ f) m) ⟨χ, hχ⟩
  have e := comp_cartesian_cancel₂ h (hs.trans hχ.symm)
  unfold cohomologyMapOfSquare
  rw [e]

theorem cohomologyMapOfSquare_id_eq_actL {X T : SmallScheme₂} {m : ℤ} {K' K : D Λ X} (φ : DerivedArrowOver (𝟙 X) m K' K) (a : T ⟶ X)
    (h : 𝟙 T ≫ a = a ≫ 𝟙 X) (n k : ℤ) (hk : m + n = k) :
    cohomologyMapOfSquare φ a a (𝟙 T) h n k hk = (pl φ a a (Category.comp_id a)).actLinearMap n k hk := by
  apply cohomologyMapOfSquare_eq
  exact fgMove _ _ _ _ (Category.comp_id a).symm (by simp) (Category.comp_id a) _ _ _ _
    (pl_comp_cart φ a a (Category.comp_id a))

theorem cohomologyMapOfSquare_id_apply {X T : SmallScheme₂} {m : ℤ} {K' K : D Λ X} (φ : DerivedArrowOver (𝟙 X) m K' K) (a : T ⟶ X)
    (h : 𝟙 T ≫ a = a ≫ 𝟙 X) (n k : ℤ) (hk : m + n = k) (y) :
    cohomologyMapOfSquare φ a a (𝟙 T) h n k hk y = (pl φ a a (Category.comp_id a)).comp y (𝟙 T) k := by
  rw [cohomologyMapOfSquare_id_eq_actL]
  exact DerivedArrowOver.act_id_map _ y hk

theorem cohomologyMapOfSquare_comp {X'' X' X T'' T' T : SmallScheme₂} {f' : X'' ⟶ X'} {f : X' ⟶ X} {ff : X'' ⟶ X} (hf : f' ≫ f = ff) {m' m mm : ℤ}
    (hm : m' + m = mm) {K'' : D Λ X''} {K' : D Λ X'} {K : D Λ X} (φ' : DerivedArrowOver f' m' K'' K') (φ : DerivedArrowOver f m K' K) (a'' : T'' ⟶ X'')
    (a' : T' ⟶ X') (a : T ⟶ X) (ζ' : T'' ⟶ T') (ζ : T' ⟶ T) (ζζ : T'' ⟶ T) (h' : ζ' ≫ a' = a'' ≫ f') (h : ζ ≫ a = a' ≫ f)
    (hh : ζζ ≫ a = a'' ≫ ff) (hz : ζ' ≫ ζ = ζζ) (n k j : ℤ) (hk : m + n = k) (hj : m' + k = j) (hjj : mm + n = j) (y) :
    cohomologyMapOfSquare φ' a'' a' ζ' h' k j hj (cohomologyMapOfSquare φ a' a ζ h n k hk y) = cohomologyMapOfSquare (φ'.comp φ ff mm hf hm) a'' a ζζ hh n j hjj y := by
  obtain ⟨χ, hχ⟩ := exChi φ a' a ζ h
  obtain ⟨χ', hχ'⟩ := exChi φ' a'' a' ζ' h'
  have h₃ : (a'' ≫ f') ≫ f = a'' ≫ ff := by rw [Category.assoc, hf]
  rw [cohomologyMapOfSquare_eq φ a' a ζ h χ hχ, cohomologyMapOfSquare_eq φ' a'' a' ζ' h' χ' hχ',
    cohomologyMapOfSquare_eq (φ'.comp φ ff mm hf hm) a'' a ζζ hh (χ'.comp χ ζζ mm hz hm)]
  · exact DerivedArrowOver.act_act χ' χ y hz hk hj hm
  · rw [DerivedArrowOver.comp_assoc χ' χ (DerivedArrowOver.cartesianArrow a K) hz h hh hm (add_zero m) (add_zero mm), hχ,
      ← DerivedArrowOver.comp_assoc χ' (DerivedArrowOver.cartesianArrow a' K') φ h' rfl h₃ (add_zero m') (zero_add m) hm, hχ',
      DerivedArrowOver.comp_assoc (DerivedArrowOver.cartesianArrow a'' K'') φ' φ rfl hf h₃ (zero_add m') hm hm]

theorem triEx {X : SmallScheme₂} {K₁ K₂ K₃ : D Λ X} (R : Tri K₁ K₂ K₃) (n k : ℤ) (hk : 1 + n = k) :
    Function.Exact (fun c : EtaleHypercohomology K₁ n => R.a.comp c (𝟙 X) n) (fun c : EtaleHypercohomology K₂ n => R.b.comp c (𝟙 X) n) ∧
    Function.Exact (fun c : EtaleHypercohomology K₂ n => R.b.comp c (𝟙 X) n) (fun c : EtaleHypercohomology K₃ n => R.c.comp c (𝟙 X) k) ∧
    Function.Exact (fun c : EtaleHypercohomology K₃ n => R.c.comp c (𝟙 X) k) (fun c : EtaleHypercohomology K₁ k => R.a.comp c (𝟙 X) k) := by
  have i := Category.comp_id (𝟙 X)
  refine ⟨fun x => ⟨fun hx => ?_, ?_⟩, fun x => ⟨fun hx => ?_, ?_⟩, fun x => ⟨fun hx => ?_, ?_⟩⟩
  · exact R.ex₂ n (done Λ X) x hx
  · rintro ⟨y, rfl⟩
    show R.b.comp (R.a.comp y (𝟙 X) n) (𝟙 X) n = 0
    rw [← DerivedArrowOver.comp_assoc R.b R.a y i i i (add_zero 0) (zero_add n) (zero_add n), Tri.b_a, DerivedArrowOver.zero_comp]
  · exact R.ex₃ n k hk (done Λ X) x hx
  · rintro ⟨y, rfl⟩
    show R.c.comp (R.b.comp y (𝟙 X) n) (𝟙 X) k = 0
    rw [← DerivedArrowOver.comp_assoc R.c R.b y i i i (add_zero 1) (zero_add n) hk, Tri.c_b, DerivedArrowOver.zero_comp]
  · exact R.ex₁ n k hk (done Λ X) x hx
  · rintro ⟨y, rfl⟩
    show R.a.comp (R.c.comp y (𝟙 X) k) (𝟙 X) k = 0
    rw [← DerivedArrowOver.comp_assoc R.a R.c y i i i (zero_add 1) hk hk, Tri.a_c, DerivedArrowOver.zero_comp]

theorem arrow_pullback_eq {X T : SmallScheme₂} {K' K : D Λ X} (φ : DerivedArrowOver (𝟙 X) 0 K' K) (a : T ⟶ X) :
    auxTermNine Λ φ a = pl φ a a (Category.comp_id a) := by
  have hs := Classical.epsilon_spec (p := fun β : DerivedArrowOver (𝟙 T) 0 ((derivedEtalePullback Λ a).obj K') ((derivedEtalePullback Λ a).obj K) =>
    β.comp (DerivedArrowOver.cartesianArrow a K) a 0 = (DerivedArrowOver.cartesianArrow a K').comp φ a 0) ⟨_, pl_comp_cart φ a a (Category.comp_id a)⟩
  exact comp_cartesian_cancel₂ (Category.id_comp a) (hs.trans (pl_comp_cart φ a a _).symm)

end CohomologyMapOverSquare

theorem upApi (Λ : Type) [CommRing Λ] : SquareMapLaws Λ where
  spec φ a' a ζ h χ hχ n k hk := CohomologyMapOverSquare.cohomologyMapOfSquare_eq φ a' a ζ h χ hχ n k hk
  comp := by
    intro _ _ _ _ _ _ _ _ _ hf _ _ _ hm _ _ _ φ' φ a'' a' a ζ' ζ ζζ h' h hh hz n k j hk hj hjj y
    exact CohomologyMapOverSquare.cohomologyMapOfSquare_comp hf hm φ' φ a'' a' a ζ' ζ ζζ h' h hh hz n k j hk hj hjj y
  bij := by
    intro X' X T' T f K' K φ a' a ζ sq hbc hB hP n
    obtain ⟨χ, hχ⟩ := CohomologyMapOverSquare.exChi φ a' a ζ sq.w.symm
    rw [CohomologyMapOverSquare.cohomologyMapOfSquare_eq φ a' a ζ sq.w.symm χ hχ]
    have hp : χ.IsPush := hbc χ φ (DerivedArrowOver.cartesianArrow a' K') (DerivedArrowOver.cartesianArrow a K) ⟨sq, DerivedArrowOver.cart_isCartesianOfDegree _ _, DerivedArrowOver.cart_isCartesianOfDegree _ _, hχ⟩ hB hP
    exact hp.acyc n n (zero_add n)
  iso := by
    intro X T K' K φ a hφ n
    rw [CohomologyMapOverSquare.cohomologyMapOfSquare_id_eq_actL]
    exact acyc_of_isCartesianOfDegree (pl_isCartesianOfDegree hφ a a _) n n (zero_add n)
  auxTermNine := by
    intro X T K' K φ a n y
    rw [CohomologyMapOverSquare.cohomologyMapOfSquare_id_eq_actL, CohomologyMapOverSquare.arrow_pullback_eq]
    rfl
  ex := by
    intro X T K₁ K₂ K₃ R a n k hk
    have E : ∀ {m : ℤ} {A B : D Λ X} (φ : DerivedArrowOver (𝟙 X) m A B) (h : 𝟙 T ≫ a = a ≫ 𝟙 X) (p q : ℤ) (hpq : m + p = q),
        ⇑(cohomologyMapOfSquare φ a a (𝟙 T) h p q hpq) = fun c => (pl φ a a (Category.comp_id a)).comp c (𝟙 T) q :=
      fun φ h p q hpq => funext (CohomologyMapOverSquare.cohomologyMapOfSquare_id_apply φ a h p q hpq)
    simp only [E]
    exact CohomologyMapOverSquare.triEx ⟨pl R.a a a _, pl R.b a a _, pl R.c a a _, Base.To.isDist_pl_triangle R a⟩ n k hk

end NearbyCycles
end
end
section
open CategoryTheory Limits AlgebraicGeometry EtaleCohomologyTheory IsLocalRing
noncomputable section
namespace NearbyCycles
open IntegralModel₂ MiddleDegreeVanishing
namespace InterleavedSystems
section abs
variable {Λ : Type} [CommRing Λ] {A C B H : ℕ → Type*} [∀ m, AddCommGroup (A m)] [∀ m, Module Λ (A m)]
  [∀ m, AddCommGroup (C m)] [∀ m, Module Λ (C m)] [∀ m, AddCommGroup (B m)] [∀ m, Module Λ (B m)]
  [∀ m, AddCommGroup (H m)] [∀ m, Module Λ (H m)] {Z : Type*} [AddCommGroup Z] [Module Λ Z]
theorem colimit_of_interleaved (e : ∀ m, A m →ₗ[Λ] B m) (f : ∀ m, C m →ₗ[Λ] B m) (zz : ∀ m, Z →ₗ[Λ] B m)
    (tA : ∀ m m', m ≤ m' → A m →ₗ[Λ] A m') (tC : ∀ m m', m ≤ m' → C m →ₗ[Λ] C m')
    (bt : ∀ m m', m ≤ m' → B m →ₗ[Λ] B m') (i : ∀ m, A m →ₗ[Λ] H m) (w : ∀ m, C m →ₗ[Λ] H m)
    (e' : ∀ m, H m →ₗ[Λ] B m) (v : ∀ m m', m ≤ m' → A m →ₗ[Λ] C m') (good : ℕ → ℕ → Prop)
    (hi : ∀ m, Function.Bijective (i m)) (he : ∀ m y, e' m (i m y) = e m y) (hf : ∀ m y, e' m (w m y) = f m y)
    (hg : ∀ m, ∃ m' : ℕ, ∃ _ : m ≤ m', good m m')
    (h2 : ∀ m m' (h : m ≤ m'), good m m' → ∀ y, f m' (v m m' h y) = bt m m' h (e m y))
    (h3 : ∀ m m' m'' (h : m ≤ m') (h' : m' ≤ m''), good m m' → ∀ y,
      w m'' (tC m' m'' h' (v m m' h y)) = i m'' (tA m m'' (h.trans h') y))
    (hs : ∀ z, ∃ m, ∃ y, f m y = zz m z) (hj : ∀ m y, f m y = 0 → ∃ m', ∃ h : m ≤ m', tC m m' h y = 0) :
    (∀ z, ∃ m, ∃ y, e m y = zz m z) ∧ ∀ m y, e m y = 0 → ∃ m', ∃ h : m ≤ m', tA m m' h y = 0 := by
  refine ⟨fun z => ?_, fun m y hy => ?_⟩
  · obtain ⟨m, y, hy⟩ := hs z
    obtain ⟨x, hx⟩ := (hi m).2 (w m y)
    exact ⟨m, x, by rw [← he, hx, hf, hy]⟩
  · obtain ⟨m', h, hgd⟩ := hg m
    have h0 : f m' (v m m' h y) = 0 := by rw [h2 m m' h hgd, hy, map_zero]
    obtain ⟨m'', h', hz⟩ := hj m' _ h0
    refine ⟨m'', h.trans h', (hi m'').1 ?_⟩
    rw [← h3 m m' m'' h h' hgd, hz, map_zero, map_zero]
end abs
section pts
variable {Λ : Type} [CommRing Λ] {O K : Type} [CommRing O] [Field K] [Algebra O K] [Trait O K]
  {ν : TraitValuation O} {A : IntegralModel₂ O K} {J : Type} {Δ : DegreeFunctions ν A J} {S : Finset J} {d : J → ℚ} {μ : ModelModification Λ A}
  (tw : ModificationTower ν Δ S d μ)
theorem n_ex (hnn : ∀ j y, 0 ≤ Δ.deg j y)
    (hcut : ∀ (μ' : ModelModification Λ A) j (r : ℚ), μ'.Cut Δ j r → ∃ T, μ'.Rep T {y | Δ.deg j y < r}) : ∃ N, tw.IsLowDegreeLocus N := by
  have hT : ∀ m j, ∃ T, (tw.μs m).Rep T {y | j ∈ S ∧ Δ.deg j y < (d j : ℝ) - tw.cs m} := by
    intro m j
    by_cases hj : j ∈ S ∧ 0 ≤ d j - tw.cs m
    · obtain ⟨T, h1, h2, h3⟩ := hcut _ j _ (tw.cut m j hj.1 hj.2)
      refine ⟨T, h1, h2, fun y => ?_⟩
      rw [h3 y]
      simp only [Set.mem_ofPred_eq, hj.1, true_and]
      push_cast; rfl
    · refine ⟨∅, isClosed_empty, Set.empty_subset _, fun y => ?_⟩
      simp only [Set.mem_empty_iff_false, Set.mem_ofPred_eq, false_iff, not_and, not_lt]
      intro hS
      have h0 : d j - tw.cs m < 0 := by
        by_contra hc; exact hj ⟨hS, not_lt.1 hc⟩
      have h1 : ((d j : ℝ) - tw.cs m) < 0 := by exact_mod_cast h0
      linarith [hnn j (y.map (tw.μs m).a (tw.μs m).ov)]
  choose T hT using hT
  refine ⟨fun m => ⋃ j ∈ S, T m j, fun m => ⟨?_, ?_, fun y => ?_⟩⟩
  · exact S.finite_toSet.isClosed_biUnion fun j _ => (hT m j).1
  · exact Set.iUnion₂_subset fun j _ => (hT m j).2.1
  · simp only [Set.mem_iUnion, Set.mem_ofPred_eq, exists_prop]
    constructor
    · rintro ⟨j, hj, hy⟩
      exact ⟨j, hj, (((hT m j).2.2 y).1 hy).2⟩
    · rintro ⟨j, hj, hy⟩
      exact ⟨j, hj, ((hT m j).2.2 y).2 ⟨hj, hy⟩⟩
variable {tw} {N : ∀ m, Set (tw.μs m).B.M} (hN : tw.IsLowDegreeLocus N)
include hN
theorem tower_locus_inter_eq_empty {m : ℕ} (hpc : ∀ (T : Set (tw.μs m).B.M), IsLocallyClosed T → T ⊆ (tw.μs m).B.sp → T.Nonempty →
      ∃ y : (tw.μs m).B.Pt, y.red.pt ∈ T) : tw.Ts m ∩ N m = ∅ := by
  refine Set.subset_empty_iff.1 (NearbyCycleTower.subset_closed_of_reductions_mem hpc ((tw.rep m).1.inter (hN m).1).isLocallyClosed
    (fun _ h => (tw.rep m).2.1 h.1) isClosed_empty fun y hy => ?_)
  obtain ⟨j, hj, h1⟩ := ((hN m).2.2 y).1 hy.2
  exact absurd (((tw.rep m).2.2 y).1 hy.1 j hj) (not_lt.2 h1.le)
theorem s0_n {m : ℕ} (hpc : ∀ (T : Set (tw.μs m).B.M), IsLocallyClosed T → T ⊆ (tw.μs m).B.sp → T.Nonempty →
      ∃ y : (tw.μs m).B.Pt, y.red.pt ∈ T) (s s₀ : TruncationPiece μ.B.M) (hYY : s₀.Y ≤ s.Y)
    (hpt : ∀ y : μ.B.Pt, y.red.pt ∈ s.Y → (∀ j ∈ S, Δ.deg j (y.map μ.a μ.ov) ≤ d j) ∧
      (y.red.pt ∈ s₀.Y ↔ ∀ j ∈ S, Δ.deg j (y.map μ.a μ.ov) = d j)) :
    ((tw.os m).r ⁻¹ᵁ s₀.Y : Set (tw.μs m).B.M) ∩ N m = ∅ := by
  refine Set.subset_empty_iff.1 (NearbyCycleTower.subset_closed_of_reductions_mem hpc (((tw.os m).r ⁻¹ᵁ s₀.Y).isOpen.isLocallyClosed.inter
    (hN m).1.isLocallyClosed) (fun _ h => (hN m).2.1 h.2) isClosed_empty fun y hy => ?_)
  have hz := NearbyCycleTower.red_map y (tw.os m).r (NearbyCycleTower.over_r_comp_f (tw.os m))
  have h1 : (y.map (tw.os m).r (NearbyCycleTower.over_r_comp_f (tw.os m))).red.pt ∈ s₀.Y := by rw [hz]; exact hy.1
  have h2 := ((hpt _ (hYY h1)).2).1 h1
  rw [NearbyCycleTower.map_map y (tw.os m).r (NearbyCycleTower.over_r_comp_f (tw.os m)) μ.a μ.ov (tw.μs m).a (tw.os m).w (tw.μs m).ov] at h2
  obtain ⟨j, hj, h3⟩ := ((hN m).2.2 y).1 hy.2
  rw [h2 j hj] at h3
  have : (0 : ℝ) < (tw.cs m : ℝ) := by exact_mod_cast tw.pos m
  exact absurd h3 (by linarith)
theorem n_mono {m m' : ℕ} (h : m ≤ m') (hpc : ∀ (T : Set (tw.μs m').B.M), IsLocallyClosed T →
      T ⊆ (tw.μs m').B.sp → T.Nonempty → ∃ y : (tw.μs m').B.Pt, y.red.pt ∈ T)
    (hrep : ∀ (T : Set (tw.μs m).B.M) (S' : Set A.Pt), (tw.μs m).Rep T S' →
      (tw.μs m').Rep ((tw.st m m' h).r ⁻¹' T) S') : (tw.st m m' h).r ⁻¹' N m ⊆ N m' := by
  have hR := hrep _ _ (hN m)
  refine NearbyCycleTower.subset_closed_of_reductions_mem hpc hR.1.isLocallyClosed hR.2.1 (hN m').1 fun y hy => ?_
  obtain ⟨j, hj, h1⟩ := (hR.2.2 y).1 hy
  have h3 : (tw.cs m' : ℝ) ≤ tw.cs m := by exact_mod_cast tw.anti h
  exact ((hN m').2.2 y).2 ⟨j, hj, lt_of_lt_of_le h1 (sub_le_sub_left h3 _)⟩
theorem off_n {m m' : ℕ} (h : m ≤ m') (hc : tw.cs m' < tw.cs m) (hpc : ∀ (T : Set (tw.μs m').B.M), IsLocallyClosed T →
      T ⊆ (tw.μs m').B.sp → T.Nonempty → ∃ y : (tw.μs m').B.Pt, y.red.pt ∈ T)
    (hrep : ∀ (T : Set (tw.μs m).B.M) (S' : Set A.Pt), (tw.μs m).Rep T S' →
      (tw.μs m').Rep ((tw.st m m' h).r ⁻¹' T) S') :
    (N m')ᶜ ∩ (tw.μs m').B.sp ⊆ (tw.st m m' h).r ⁻¹' tw.Ts m := by
  have hR := hrep _ _ (tw.rep m)
  refine NearbyCycleTower.subset_closed_of_reductions_mem hpc ((hN m').1.isOpen_compl.isLocallyClosed.inter (tw.μs m').B.isClosed_sp₂.isLocallyClosed)
    (fun _ h => h.2) hR.1 fun y hy => ?_
  refine (hR.2.2 y).2 fun j hj => ?_
  have h1 : ¬ Δ.deg j (y.map (tw.μs m').a (tw.μs m').ov) < (d j : ℝ) - tw.cs m' :=
    fun h1 => hy.1 (((hN m').2.2 y).2 ⟨j, hj, h1⟩)
  have h3 : (tw.cs m' : ℝ) < tw.cs m := by exact_mod_cast hc
  show (d j : ℝ) - tw.cs m < _
  linarith [not_lt.1 h1]
end pts
end InterleavedSystems
end NearbyCycles
end
end
section
open CategoryTheory Limits AlgebraicGeometry EtaleCohomologyTheory IsLocalRing
noncomputable section
namespace NearbyCycles
open IntegralModel₂ MiddleDegreeVanishing
namespace ComplementPieceIso
variable {Λ : Type} [CommRing Λ] {O K : Type} [CommRing O] [Field K] [Algebra O K] [Trait O K]
  {ν : TraitValuation O} {A : IntegralModel₂ O K} {J : Type} {Δ : DegreeFunctions ν A J} {S : Finset J} {d : J → ℚ} {μ : ModelModification Λ A}
  {tw : ModificationTower ν Δ S d μ} {N : ∀ m, Set (tw.μs m).B.M}
def rOff (hN : tw.IsLowDegreeLocus N) (s : TruncationPiece μ.B.M) (m : ℕ) : TruncationPiece (tw.μs m).B.M :=
  (tw.Q hN s spP m).wt (ClosedPair.cl (tw.Ts m) (tw.rep m).1)
section sy
variable (hN : tw.IsLowDegreeLocus N)
  (hpc : ∀ m (T : Set (tw.μs m).B.M), IsLocallyClosed T → T ⊆ (tw.μs m).B.sp → T.Nonempty →
      ∃ y : (tw.μs m).B.Pt, y.red.pt ∈ T)
  (hrep : ∀ m m' (h : m ≤ m') (T : Set (tw.μs m).B.M) (S' : Set A.Pt), (tw.μs m).Rep T S' →
      (tw.μs m').Rep ((tw.st m m' h).r ⁻¹' T) S')
  (s s₀ : TruncationPiece μ.B.M) (hYY : s₀.Y ≤ s.Y)
  (hpt : ∀ y : μ.B.Pt, y.red.pt ∈ s.Y → (∀ j ∈ S, Δ.deg j (y.map μ.a μ.ov) ≤ d j) ∧
      (y.red.pt ∈ s₀.Y ↔ ∀ j ∈ S, Δ.deg j (y.map μ.a μ.ov) = d j))
include hN hpc hrep hYY hpt
theorem cut_pieces_form_system (p₀ : TruncationPiece μ.B.M) (t : ∀ B : IntegralModel₂ O K, ClosedPair B.M) (hF : p₀.F = s.F) (hY : p₀.Y = s₀.Y)
    (ht : ∀ m m' (h : m ≤ m') (y : (tw.μs m').B.M), (y ∈ (t _).T → (tw.st m m' h).r y ∈ (t _).T) ∧
      (y ∈ (t _).T' → (tw.st m m' h).r y ∈ (t _).T'))
    (ht0 : ∀ m (y : (tw.μs m).B.M), (y ∈ (p₀.t.pre (tw.os m).r).T → y ∈ (t _).T) ∧
      (y ∈ (p₀.t.pre (tw.os m).r).T' → y ∈ (t _).T')) : tw.SystemArrowsExist (tw.Q hN s t) p₀ := by
  constructor
  · intro m m' h y
    refine ⟨fun h1 => ?_, fun h1 _ => ⟨⟨?_, fun h2 => ?_⟩, (ht m m' h y).1, (ht m m' h y).2⟩⟩
    · show (tw.os m).r ((tw.st m m' h).r y) ∈ s.F
      rw [NearbyCycleTower.st_pt]; exact h1
    · show (tw.os m).r ((tw.st m m' h).r y) ∈ s.Y
      rw [NearbyCycleTower.st_pt]; exact h1.1
    · exact h1.2 (InterleavedSystems.n_mono hN h (hpc m') (hrep m m' h) h2)
  · intro m y
    refine ⟨fun h1 => ?_, fun h1 _ => ⟨⟨?_, fun h2 => ?_⟩, (ht0 m y).1, (ht0 m y).2⟩⟩
    · show y ∈ (tw.os m).r ⁻¹' s.F
      rw [← hF]; exact h1
    · show (tw.os m).r y ∈ s.Y
      have : (tw.os m).r y ∈ s₀.Y := hY ▸ h1
      exact hYY this
    · have h3 : y ∈ ((tw.os m).r ⁻¹ᵁ s₀.Y : Set (tw.μs m).B.M) ∩ N m := ⟨hY ▸ h1, h2⟩
      rw [InterleavedSystems.s0_n hN (hpc m) s s₀ hYY hpt] at h3
      exact h3
end sy
section le
variable (hN : tw.IsLowDegreeLocus N) (s : TruncationPiece μ.B.M)
include hN
theorem offPiece_le_towerPiece (m : ℕ) : (rOff hN s m).TruncationPieceLeOver (𝟙 _) (tw.P s m) := fun _ => ⟨id, fun h1 _ => ⟨h1.1, id, id⟩⟩
theorem offPiece_le_cutPiece (m : ℕ) : (rOff hN s m).TruncationPieceLeOver (𝟙 _) (tw.Q hN s spP m) :=
  fun _ => ⟨id, fun h1 _ => ⟨h1, fun h => (tw.rep m).2.1 h, id⟩⟩
theorem pullback_piece_le_of_le {m : ℕ} (hpc : ∀ (T : Set (tw.μs m).B.M), IsLocallyClosed T → T ⊆ (tw.μs m).B.sp → T.Nonempty →
      ∃ y : (tw.μs m).B.Pt, y.red.pt ∈ T) (s₀ : TruncationPiece μ.B.M) (hYY : s₀.Y ≤ s.Y)
    (hpt : ∀ y : μ.B.Pt, y.red.pt ∈ s.Y → (∀ j ∈ S, Δ.deg j (y.map μ.a μ.ov) ≤ d j) ∧
      (y.red.pt ∈ s₀.Y ↔ ∀ j ∈ S, Δ.deg j (y.map μ.a μ.ov) = d j))
    (le0 : (s₀.pre (tw.os m).r).TruncationPieceLeOver (𝟙 _) (tw.P s m)) : (s₀.pre (tw.os m).r).TruncationPieceLeOver (𝟙 _) (rOff hN s m) := by
  intro y
  refine ⟨(le0 y).1, fun h1 h2 => ⟨⟨((le0 y).2 h1 h2).1, fun h3 => ?_⟩, ((le0 y).2 h1 h2).2.1, ((le0 y).2 h1 h2).2.2⟩⟩
  have h4 : y ∈ ((tw.os m).r ⁻¹ᵁ s₀.Y : Set (tw.μs m).B.M) ∩ N m := ⟨h1, h3⟩
  rw [InterleavedSystems.s0_n hN hpc s s₀ hYY hpt] at h4
  exact h4
theorem cutPiece_le_towerPiece {m m' : ℕ} (h : m ≤ m') (hc : tw.cs m' < tw.cs m) (hpc : ∀ (T : Set (tw.μs m').B.M), IsLocallyClosed T →
      T ⊆ (tw.μs m').B.sp → T.Nonempty → ∃ y : (tw.μs m').B.Pt, y.red.pt ∈ T)
    (hrep : ∀ (T : Set (tw.μs m).B.M) (S' : Set A.Pt), (tw.μs m).Rep T S' →
      (tw.μs m').Rep ((tw.st m m' h).r ⁻¹' T) S') : (tw.Q hN s spP m').TruncationPieceLeOver (tw.st m m' h).r (tw.P s m) := by
  intro y
  refine ⟨fun h1 => ?_, fun h1 _ => ⟨?_, fun h2 => ?_, fun h2 => absurd (show y ∈ (∅ : Set _) from h2) (by simp)⟩⟩
  · show (tw.os m).r ((tw.st m m' h).r y) ∈ s.F
    rw [NearbyCycleTower.st_pt]; exact h1
  · show (tw.os m).r ((tw.st m m' h).r y) ∈ s.Y
    rw [NearbyCycleTower.st_pt]; exact h1.1
  · exact InterleavedSystems.off_n hN h hc hpc hrep ⟨h1.2, h2⟩
theorem r_iso (hP : PieceCalculus Λ) {m : ℕ} (hpc : ∀ (T : Set (tw.μs m).B.M), IsLocallyClosed T → T ⊆ (tw.μs m).B.sp →
      T.Nonempty → ∃ y : (tw.μs m).B.Pt, y.red.pt ∈ T) {L : D Λ (tw.μs m).B.M} (hL : Bdd L) :
    (TruncationPiece.lo (rOff hN s m) (tw.P s m) (DerivedArrowOver.id L)).IsCartesianOfDegree := by
  have hd : ∀ y, y ∈ tw.Ts m → y ∉ N m := fun y h1 h2 => by
    have h4 : y ∈ tw.Ts m ∩ N m := ⟨h1, h2⟩
    rw [InterleavedSystems.tower_locus_inter_eq_empty hN hpc] at h4
    exact h4
  refine hP.isoY (offPiece_le_towerPiece hN s m) hL rfl inf_le_left (fun y hy => ⟨hy.1, hd y hy.2⟩) ?_
  ext y
  constructor
  · rintro ⟨h1, h2⟩; exact ⟨h1.1, h2⟩
  · rintro ⟨h1, h2⟩; exact ⟨⟨h1, hd y h2.1⟩, h2⟩
end le
end ComplementPieceIso
end NearbyCycles
end
end
section
open CategoryTheory Limits AlgebraicGeometry EtaleCohomologyTheory IsLocalRing
noncomputable section
namespace NearbyCycles
open IntegralModel₂ MiddleDegreeVanishing
namespace TowerPieceColimit
section
variable {Λ : Type} [CommRing Λ]
theorem upTwo (hU : SquareMapLaws Λ) (hP : PieceCalculus Λ) {X'' X' X T'' T' T : SmallScheme₂} {s'' : TruncationPiece X''} {s' : TruncationPiece X'} {s : TruncationPiece X}
    {g' : X'' ⟶ X'} {g : X' ⟶ X} (gg : X'' ⟶ X) (hg : g' ≫ g = gg) {K'' : D Λ X''} {K' : D Λ X'} {K : D Λ X}
    (φ' : DerivedArrowOver g' 0 K'' K') (φ : DerivedArrowOver g 0 K' K) (l1 : s''.TruncationPieceLeOver g' s') (l2 : s'.TruncationPieceLeOver g s) (b1 : Bdd K'') (b2 : Bdd K')
    (b3 : Bdd K) {a'' : T'' ⟶ X''} {a' : T' ⟶ X'} {a : T ⟶ X} {ζ' : T'' ⟶ T'} {ζ : T' ⟶ T} {ζζ : T'' ⟶ T}
    (h' : ζ' ≫ a' = a'' ≫ g') (h : ζ ≫ a = a' ≫ g) (hz : ζ' ≫ ζ = ζζ) (n : ℤ) (y : PullbackHypercohomologyAlong (s.ob K) a n) :
    cohomologyMapOfSquare (TruncationPiece.lo s'' s' φ') a'' a' ζ' h' n n (zero_add n) (cohomologyMapOfSquare (TruncationPiece.lo s' s φ) a' a ζ h n n (zero_add n) y) =
      cohomologyMapOfSquare (TruncationPiece.lo s'' s (φ'.comp φ gg 0)) a'' a ζζ
        (by rw [← hz, Category.assoc, h, ← Category.assoc, h', Category.assoc, hg]) n n (zero_add n) y := by
  rw [hU.comp hg (add_zero 0) _ _ a'' a' a ζ' ζ ζζ h' h
      (by rw [← hz, Category.assoc, h, ← Category.assoc, h', Category.assoc, hg]) hz n n n (zero_add n) (zero_add n)
      (zero_add n),
    hP.comp gg hg (add_zero 0) φ' φ l1 l2 b1 b2 b3]
end
section tw
variable {Λ : Type} [CommRing Λ] {O K : Type} [CommRing O] [Field K] [Algebra O K] [Trait O K]
  {ν : TraitValuation O} {A : IntegralModel₂ O K} {J : Type} {Δ : DegreeFunctions ν A J} {S : Finset J} {d : J → ℚ} {μ : ModelModification Λ A}
  (tw : ModificationTower ν Δ S d μ)
theorem zeta_comp {T : SmallScheme₂} (g : T ⟶ μ.B.M) {m m' m'' : ℕ} (h : m ≤ m') (h' : m' ≤ m'') :
    tw.ζ g m' m'' h' ≫ tw.ζ g m m' h = tw.ζ g m m'' (h.trans h') := by
  apply pullback.hom_ext
  · simp only [ModificationTower.ζ, Category.assoc, pullback.lift_fst, pullback.lift_fst_assoc]
    rw [tw.st_comp]
  · simp only [ModificationTower.ζ, Category.assoc]
    rw [pullback.lift_snd, pullback.lift_snd, pullback.lift_snd]
theorem zeta_fst {T : SmallScheme₂} (g : T ⟶ μ.B.M) {m m' : ℕ} (h : m ≤ m') :
    tw.ζ g m m' h ≫ pullback.fst (tw.os m).r g = pullback.fst (tw.os m').r g ≫ (tw.st m m' h).r :=
  pullback.lift_fst _ _ _
theorem good_ex (m : ℕ) : ∃ m' : ℕ, ∃ _ : m ≤ m', tw.cs m' < tw.cs m := by
  obtain ⟨m', hm'⟩ := tw.lim (tw.cs m) (tw.pos m)
  refine ⟨m', ?_, hm'⟩
  by_contra hc
  exact absurd (tw.anti (le_of_lt (not_le.1 hc))) (not_le.2 hm')
variable {tw} {N : ∀ m, Set (tw.μs m).B.M} (hN : tw.IsLowDegreeLocus N) (hU : SquareMapLaws Λ) (H : NearbyCycleTower.TwHyp Λ A)
  (hpc : ∀ m (T : Set (tw.μs m).B.M), IsLocallyClosed T → T ⊆ (tw.μs m).B.sp → T.Nonempty →
      ∃ y : (tw.μs m).B.Pt, y.red.pt ∈ T)
  (hrep : ∀ m m' (h : m ≤ m') (T : Set (tw.μs m).B.M) (S' : Set A.Pt), (tw.μs m).Rep T S' →
      (tw.μs m').Rep ((tw.st m m' h).r ⁻¹' T) S')
  (s s₀ : TruncationPiece μ.B.M) (hYY : s₀.Y ≤ s.Y)
  (hpt : ∀ y : μ.B.Pt, y.red.pt ∈ s.Y → (∀ j ∈ S, Δ.deg j (y.map μ.a μ.ov) ≤ d j) ∧
      (y.red.pt ∈ s₀.Y ↔ ∀ j ∈ S, Δ.deg j (y.map μ.a μ.ov) = d j))
  (le0 : ∀ m, (s₀.pre (tw.os m).r).TruncationPieceLeOver (𝟙 _) (tw.P s m))
  (leP : ∀ m m' (h : m ≤ m'), (tw.P s m').TruncationPieceLeOver (tw.st m m' h).r (tw.P s m))
  (syQ : tw.SystemArrowsExist (tw.Q hN s spP) s₀) {T : SmallScheme₂} (g : T ⟶ μ.B.M) (n : ℤ)
include hN hU H hpc hrep hYY hpt le0 leP syQ
theorem ci_P (hQ : tw.IsPieceColimit (tw.Q hN s spP) s₀ g) : tw.IsPieceColimit (tw.P s) s₀ g := by
  intro n
  have hb : ∀ B : IntegralModel₂ O K, Bdd (B.Ψ Λ) := NearbyCycleTower.bddPsi H
  have hP := H.pc
  refine InterleavedSystems.colimit_of_interleaved (Λ := Λ)
    (fun m => cohomologyMapOfSquare (TruncationPiece.lo (s₀.pre (tw.os m).r) (tw.P s m) (DerivedArrowOver.id ((tw.μs m).B.Ψ Λ)))
      (pullback.fst (tw.os m).r g) (pullback.fst (tw.os m).r g) (𝟙 _) (by simp) n n (zero_add n))
    (fun m => cohomologyMapOfSquare (TruncationPiece.lo (s₀.pre (tw.os m).r) (tw.Q hN s spP m) (DerivedArrowOver.id ((tw.μs m).B.Ψ Λ)))
      (pullback.fst (tw.os m).r g) (pullback.fst (tw.os m).r g) (𝟙 _) (by simp) n n (zero_add n))
    (fun m => cohomologyMapOfSquare (TruncationPiece.lo (s₀.pre (tw.os m).r) s₀ (psi Λ (tw.os m).r (tw.os m).d (tw.os m).wd))
      (pullback.fst (tw.os m).r g) g (pullback.snd _ _) pullback.condition.symm n n (zero_add n))
    (fun m m' h => cohomologyMapOfSquare (TruncationPiece.lo (tw.P s m') (tw.P s m) (psi Λ (tw.st m m' h).r (tw.st m m' h).d (tw.st m m' h).wd))
      (pullback.fst (tw.os m').r g) (pullback.fst (tw.os m).r g) (tw.ζ g m m' h) (zeta_fst tw g h) n n
      (zero_add n))
    (fun m m' h => cohomologyMapOfSquare (TruncationPiece.lo (tw.Q hN s spP m') (tw.Q hN s spP m)
        (psi Λ (tw.st m m' h).r (tw.st m m' h).d (tw.st m m' h).wd))
      (pullback.fst (tw.os m').r g) (pullback.fst (tw.os m).r g) (tw.ζ g m m' h) (zeta_fst tw g h) n n
      (zero_add n))
    (fun m m' h => cohomologyMapOfSquare (TruncationPiece.lo (s₀.pre (tw.os m').r) (s₀.pre (tw.os m).r)
        (psi Λ (tw.st m m' h).r (tw.st m m' h).d (tw.st m m' h).wd))
      (pullback.fst (tw.os m').r g) (pullback.fst (tw.os m).r g) (tw.ζ g m m' h) (zeta_fst tw g h) n n
      (zero_add n))
    (fun m => cohomologyMapOfSquare (TruncationPiece.lo (ComplementPieceIso.rOff hN s m) (tw.P s m) (DerivedArrowOver.id ((tw.μs m).B.Ψ Λ)))
      (pullback.fst (tw.os m).r g) (pullback.fst (tw.os m).r g) (𝟙 _) (by simp) n n (zero_add n))
    (fun m => cohomologyMapOfSquare (TruncationPiece.lo (ComplementPieceIso.rOff hN s m) (tw.Q hN s spP m) (DerivedArrowOver.id ((tw.μs m).B.Ψ Λ)))
      (pullback.fst (tw.os m).r g) (pullback.fst (tw.os m).r g) (𝟙 _) (by simp) n n (zero_add n))
    (fun m => cohomologyMapOfSquare (TruncationPiece.lo (s₀.pre (tw.os m).r) (ComplementPieceIso.rOff hN s m) (DerivedArrowOver.id ((tw.μs m).B.Ψ Λ)))
      (pullback.fst (tw.os m).r g) (pullback.fst (tw.os m).r g) (𝟙 _) (by simp) n n (zero_add n))
    (fun m m' h => cohomologyMapOfSquare (TruncationPiece.lo (tw.Q hN s spP m') (tw.P s m)
        (psi Λ (tw.st m m' h).r (tw.st m m' h).d (tw.st m m' h).wd))
      (pullback.fst (tw.os m').r g) (pullback.fst (tw.os m).r g) (tw.ζ g m m' h) (zeta_fst tw g h) n n
      (zero_add n))
    (fun m m' => tw.cs m' < tw.cs m)
    (fun m => hU.iso _ _ (ComplementPieceIso.r_iso hN s hP (hpc m) (hb _)) n)
    (fun m y => ?_) (fun m y => ?_) (good_ex tw) (fun m m' h hc y => ?_) (fun m m' m'' h h' hc y => ?_)
    (hQ n).1 (hQ n).2
  · rw [upTwo hU hP _ (Category.id_comp _) _ _ (ComplementPieceIso.pullback_piece_le_of_le hN s (hpc m) s₀ hYY hpt (le0 m)) (ComplementPieceIso.offPiece_le_towerPiece hN s m)
      (hb _) (hb _) (hb _) _ _ (Category.id_comp _), DerivedArrowOver.id_comp]
  · rw [upTwo hU hP _ (Category.id_comp _) _ _ (ComplementPieceIso.pullback_piece_le_of_le hN s (hpc m) s₀ hYY hpt (le0 m)) (ComplementPieceIso.offPiece_le_cutPiece hN s m)
      (hb _) (hb _) (hb _) _ _ (Category.id_comp _), DerivedArrowOver.id_comp]
  · rw [upTwo hU hP _ (Category.id_comp _) _ _ (syQ.2 m') (ComplementPieceIso.cutPiece_le_towerPiece hN s h hc (hpc m') (hrep m m' h))
        (hb _) (hb _) (hb _) _ _ (Category.id_comp _),
      upTwo hU hP _ (Category.comp_id _) _ _ (NearbyCycleTower.le_pre_pre _ _ _ (NearbyCycleTower.st_pt tw h) s₀) (le0 m)
        (hb _) (hb _) (hb _) _ _ (Category.comp_id _),
      DerivedArrowOver.id_comp, DerivedArrowOver.comp_id]
  · have lQP : (tw.Q hN s spP m'').TruncationPieceLeOver (tw.st m m'' (h.trans h')).r (tw.P s m) := by
      rw [← tw.st_comp m m' m'' h h']
      exact hP.le_comp (syQ.1 m' m'' h') (ComplementPieceIso.cutPiece_le_towerPiece hN s h hc (hpc m') (hrep m m' h))
    rw [upTwo hU hP (tw.st m m'' (h.trans h')).r (tw.st_comp m m' m'' h h') _ _ (syQ.1 m' m'' h')
        (ComplementPieceIso.cutPiece_le_towerPiece hN s h hc (hpc m') (hrep m m' h)) (hb _) (hb _) (hb _) _ _ (zeta_comp tw g h h'),
      NearbyCycleTower.psi_comp H.ps _ _ _ _ _ _ _ (tw.st_comp m m' m'' h h')
        (by rw [NearbyCycleTower.d_step tw h h']; exact (tw.st m m'' _).wd),
      NearbyCycleTower.psi_congr _ (NearbyCycleTower.d_step tw h h') _ (tw.st m m'' (h.trans h')).wd,
      upTwo hU hP _ (Category.id_comp _) _ _ (ComplementPieceIso.offPiece_le_cutPiece hN s m'') lQP (hb _) (hb _) (hb _) _ _ (Category.id_comp _),
      upTwo hU hP _ (Category.id_comp _) _ _ (ComplementPieceIso.offPiece_le_towerPiece hN s m'') (leP m m'' (h.trans h'))
        (hb _) (hb _) (hb _) _ _ (Category.id_comp _), DerivedArrowOver.id_comp]
end tw
end TowerPieceColimit
end NearbyCycles
end
end
section
open CategoryTheory Limits AlgebraicGeometry EtaleCohomologyTheory IsLocalRing
noncomputable section
namespace NearbyCycles
open IntegralModel₂ MiddleDegreeVanishing
variable (Λ : Type) [CommRing Λ] (l : ℕ)
theorem kzB (hU : SquareMapLaws Λ) (hP : PieceCalculus Λ) (hM : ModelProperties Λ l) (hO : ModificationOverProperties Λ l) : KzB Λ l := by
  intro O K _ _ _ _ _ hl hL ν A J Δ S d μ s s₀ hc hsp hF hYY ht hpt tw
  have H := NearbyCycleTower.twHyp_of_properties hP hM hO hl hL Δ
  have hpc : ∀ m (T : Set (tw.μs m).B.M), IsLocallyClosed T → T ⊆ (tw.μs m).B.sp → T.Nonempty →
      ∃ y : (tw.μs m).B.Pt, y.red.pt ∈ T := fun m => ((hM O K hl hL).1 _).2.2.2.2.2.2.2.2
  have hrep : ∀ m m' (h : m ≤ m') (T : Set (tw.μs m).B.M) (S' : Set A.Pt), (tw.μs m).Rep T S' →
      (tw.μs m').Rep ((tw.st m m' h).r ⁻¹' T) S' :=
    fun m m' h T S' hR => ((hO O K hl hL ν A J Δ).1 _ _ (tw.st m m' h)).2.2.2.1 T S' hR
  have hspS : ∀ m m' (h : m ≤ m'), (tw.st m m' h).r ⁻¹' (tw.μs m).B.sp = (tw.μs m').B.sp := fun m m' h =>
    (((hM O K hl hL).2.2.2.1 _ _ (tw.st m m' h).r (tw.st m m' h).d (tw.st m m' h).wd).2 (NearbyCycleTower.over_r_comp_f _)).2
  have hsp0 : ∀ m, (tw.os m).r ⁻¹' μ.B.sp = (tw.μs m).B.sp := fun m =>
    (((hM O K hl hL).2.2.2.1 _ _ (tw.os m).r (tw.os m).d (tw.os m).wd).2 (NearbyCycleTower.over_r_comp_f _)).2
  have stsp : ∀ m m' (h : m ≤ m') (y : (tw.μs m').B.M), y ∈ (tw.μs m').B.sp → (tw.st m m' h).r y ∈ (tw.μs m).B.sp :=
    fun m m' h y hy => by rw [← hspS m m' h] at hy; exact hy
  have ossp : ∀ m (y : (tw.μs m).B.M), (tw.os m).r y ∈ μ.B.sp → y ∈ (tw.μs m).B.sp :=
    fun m y hy => by rw [← hsp0 m]; exact hy
  refine ⟨InterleavedSystems.n_ex tw (hO O K hl hL ν A J Δ).2.2.2.2.1 (fun μ' j r h => ((hO O K hl hL ν A J Δ).2.1 μ' j r h).2),
    fun N hN => ?_⟩
  have sy1 : tw.SystemArrowsExist (tw.Q hN s spP) s₀ := by
    refine ComplementPieceIso.cut_pieces_form_system hN hpc hrep s s₀ hYY hpt s₀ spP hF rfl
      (fun m m' h y => ⟨stsp m m' h y, fun hy => absurd (show y ∈ (∅ : Set _) from hy) (by simp)⟩)
      (fun m y => ⟨fun hy => ?_, fun hy => ?_⟩)
    · have h1 : y ∈ (s₀.t.pre (tw.os m).r).T := hy
      rw [ht] at h1
      exact ossp m y h1
    · have h1 : y ∈ (s₀.t.pre (tw.os m).r).T' := hy
      rw [ht] at h1
      exact absurd (show y ∈ (∅ : Set _) from h1) (by simp)
  have sy2 : tw.SystemArrowsExist (tw.Q hN s genericFibrePair) (s₀.wt (genericFibrePair _)) :=
    ComplementPieceIso.cut_pieces_form_system hN hpc hrep s s₀ hYY hpt _ genericFibrePair hF rfl
      (fun m m' h y => ⟨fun _ => Set.mem_univ _, stsp m m' h y⟩)
      (fun m y => ⟨fun _ => Set.mem_univ _, ossp m y⟩)
  have sy3 : tw.SystemArrowsExist (tw.Q hN s univPairOfModel) (s₀.wt (univPairOfModel _)) :=
    ComplementPieceIso.cut_pieces_form_system hN hpc hrep s s₀ hYY hpt _ univPairOfModel hF rfl
      (fun m m' h y => ⟨fun _ => Set.mem_univ _, fun hy => absurd (show y ∈ (∅ : Set _) from hy) (by simp)⟩)
      (fun m y => ⟨fun _ => Set.mem_univ _, fun hy => absurd (show (tw.os m).r y ∈ (∅ : Set _) from hy) (by simp)⟩)
  exact ⟨⟨sy1, sy2, sy3⟩, fun T g hQ => TowerPieceColimit.ci_P hN hU H hpc hrep s s₀ hYY hpt
    (NearbyCycleTower.pre_le_tower_piece hM hl hL tw s s₀ hF hYY ht hpt) (NearbyCycleTower.tower_piece_le hM hO hl hL tw s) sy1 g hQ⟩
end NearbyCycles
end
end
section
open CategoryTheory Limits AlgebraicGeometry EtaleCohomologyTheory IsLocalRing
noncomputable section
namespace NearbyCycles
open IntegralModel₂ MiddleDegreeVanishing
namespace LimitBaseChangeCohomology
open NatDirectSystemFiveLemma NearbyCycleTower
section
variable {Λ : Type} [CommRing Λ]
theorem squareMap_comp (hU : SquareMapLaws Λ) {X'' X' X T'' T' T : SmallScheme₂} {f' : X'' ⟶ X'} {f : X' ⟶ X} (ff : X'' ⟶ X)
    (hf : f' ≫ f = ff) {m' m : ℤ} (mm : ℤ) (hm : m' + m = mm) {K'' : D Λ X''} {K' : D Λ X'} {K : D Λ X}
    (φ' : DerivedArrowOver f' m' K'' K') (φ : DerivedArrowOver f m K' K) {a'' : T'' ⟶ X''} {a' : T' ⟶ X'} {a : T ⟶ X}
    {ζ' : T'' ⟶ T'} {ζ : T' ⟶ T} (ζζ : T'' ⟶ T) (h' : ζ' ≫ a' = a'' ≫ f') (h : ζ ≫ a = a' ≫ f)
    (hh : ζζ ≫ a = a'' ≫ ff) (hζ : ζ' ≫ ζ = ζζ) {n k j : ℤ} (hk : m + n = k) (hj : m' + k = j) (y : PullbackHypercohomologyAlong K a n) :
    cohomologyMapOfSquare φ' a'' a' ζ' h' k j hj (cohomologyMapOfSquare φ a' a ζ h n k hk y) = cohomologyMapOfSquare (φ'.comp φ ff mm) a'' a ζζ hh n j (by omega) y :=
  hU.comp hf hm φ' φ a'' a' a ζ' ζ ζζ h' h hh hζ n k j hk hj _ y
end
section
variable {Λ : Type} [CommRing Λ] {O K : Type} [CommRing O] [Field K] [Algebra O K] [Trait O K]
  {ν : TraitValuation O} {A : IntegralModel₂ O K} {J : Type} {Δ : DegreeFunctions ν A J} {S : Finset J} {d : J → ℚ} {μ : ModelModification Λ A}
  (tw : ModificationTower ν Δ S d μ) {T : SmallScheme₂} (g : T ⟶ μ.B.M)
theorem transition_comp_fst {m m' : ℕ} (h : m ≤ m') :
    tw.ζ g m m' h ≫ pullback.fst (tw.os m).r g = pullback.fst (tw.os m').r g ≫ (tw.st m m' h).r :=
  pullback.lift_fst _ _ _
theorem transition_comp_snd {m m' : ℕ} (h : m ≤ m') : tw.ζ g m m' h ≫ pullback.snd (tw.os m).r g = pullback.snd (tw.os m').r g :=
  pullback.lift_snd _ _ _
theorem zeta_comp {m m' m'' : ℕ} (h : m ≤ m') (h' : m' ≤ m'') :
    tw.ζ g m' m'' h' ≫ tw.ζ g m m' h = tw.ζ g m m'' (h.trans h') := by
  refine pullback.hom_ext ?_ ?_
  · rw [Category.assoc, transition_comp_fst, ← Category.assoc, transition_comp_fst, Category.assoc, tw.st_comp, transition_comp_fst]
  · rw [Category.assoc, transition_comp_snd, transition_comp_snd, transition_comp_snd]
def cohomologyTransition (p : ∀ m, TruncationPiece (tw.μs m).B.M) (n : ℤ) (m m' : ℕ) (h : m ≤ m') :
    PullbackHypercohomologyAlong ((p m).ob ((tw.μs m).B.Ψ Λ)) (pullback.fst (tw.os m).r g) n →ₗ[Λ]
      PullbackHypercohomologyAlong ((p m').ob ((tw.μs m').B.Ψ Λ)) (pullback.fst (tw.os m').r g) n :=
  cohomologyMapOfSquare (TruncationPiece.lo (p m') (p m) (psi Λ (tw.st m m' h).r (tw.st m m' h).d (tw.st m m' h).wd))
    (pullback.fst (tw.os m').r g) (pullback.fst (tw.os m).r g) (tw.ζ g m m' h) (transition_comp_fst tw g h) n n (zero_add n)
def limitComparison (p : ∀ m, TruncationPiece (tw.μs m).B.M) (p₀ : TruncationPiece μ.B.M) (n : ℤ) (m : ℕ) :
    PullbackHypercohomologyAlong ((p m).ob ((tw.μs m).B.Ψ Λ)) (pullback.fst (tw.os m).r g) n →ₗ[Λ]
      PullbackHypercohomologyAlong ((p₀.pre (tw.os m).r).ob ((tw.μs m).B.Ψ Λ)) (pullback.fst (tw.os m).r g) n :=
  cohomologyMapOfSquare (TruncationPiece.lo (p₀.pre (tw.os m).r) (p m) (DerivedArrowOver.id _)) (pullback.fst (tw.os m).r g) _ (𝟙 _) (by simp) n n (zero_add n)
def limitBaseChange (p₀ : TruncationPiece μ.B.M) (n : ℤ) (m : ℕ) :
    PullbackHypercohomologyAlong (p₀.ob (μ.B.Ψ Λ)) g n →ₗ[Λ] PullbackHypercohomologyAlong ((p₀.pre (tw.os m).r).ob ((tw.μs m).B.Ψ Λ)) (pullback.fst (tw.os m).r g) n :=
  cohomologyMapOfSquare (TruncationPiece.lo (p₀.pre (tw.os m).r) p₀ (psi Λ (tw.os m).r (tw.os m).d (tw.os m).wd)) (pullback.fst (tw.os m).r g) g
    (pullback.snd _ _) pullback.condition.symm n n (zero_add n)
theorem limitBaseChange_bijective (hU : SquareMapLaws Λ) (H : TwHyp Λ A) (hg : IsProEt g) (p₀ : TruncationPiece μ.B.M) (n : ℤ) (m : ℕ) :
    Function.Bijective (limitBaseChange tw g p₀ n m) :=
  hU.bij _ _ _ _ (IsPullback.of_hasPullback _ _) (bcAlong_of_isProEt (Λ := Λ) _ _ hg) (bdd_piece_nearbyCycles H _ _) (lo_pre_psi_isPush tw p₀ H m) n
def limitBaseChangeEquiv (hU : SquareMapLaws Λ) (H : TwHyp Λ A) (hg : IsProEt g) (p₀ : TruncationPiece μ.B.M) (n : ℤ) (m : ℕ) :
    PullbackHypercohomologyAlong (p₀.ob (μ.B.Ψ Λ)) g n ≃ₗ[Λ] PullbackHypercohomologyAlong ((p₀.pre (tw.os m).r).ob ((tw.μs m).B.Ψ Λ)) (pullback.fst (tw.os m).r g) n :=
  LinearEquiv.ofBijective (limitBaseChange tw g p₀ n m) (limitBaseChange_bijective tw g hU H hg p₀ n m)
end
end LimitBaseChangeCohomology
end NearbyCycles
end
end
section
open CategoryTheory Limits AlgebraicGeometry EtaleCohomologyTheory IsLocalRing
noncomputable section
namespace NearbyCycles
open IntegralModel₂ MiddleDegreeVanishing
namespace CohomologyTransitionSystem
open NatDirectSystemFiveLemma NearbyCycleTower LimitBaseChangeCohomology
section
variable {Λ : Type} [CommRing Λ] {O K : Type} [CommRing O] [Field K] [Algebra O K] [Trait O K]
  {ν : TraitValuation O} {A : IntegralModel₂ O K} {J : Type} {Δ : DegreeFunctions ν A J} {S : Finset J} {d : J → ℚ} {μ : ModelModification Λ A}
  (tw : ModificationTower ν Δ S d μ) {T : SmallScheme₂} (g : T ⟶ μ.B.M) (hU : SquareMapLaws Λ) (H : TwHyp Λ A)
  (p : ∀ m, TruncationPiece (tw.μs m).B.M) (p₀ : TruncationPiece μ.B.M)
include hU H
theorem cohomologyTransition_comp (hle : ∀ m m' (h : m ≤ m'), (p m').TruncationPieceLeOver (tw.st m m' h).r (p m)) (n : ℤ) (m m' m'' : ℕ)
    (h : m ≤ m') (h' : m' ≤ m'') (x) :
    cohomologyTransition tw g p n m' m'' h' (cohomologyTransition tw g p n m m' h x) = cohomologyTransition tw g p n m m'' (h.trans h') x := by
  unfold cohomologyTransition
  rw [squareMap_comp hU _ (tw.st_comp m m' m'' h h') 0 (add_zero 0) _ _ (tw.ζ g m m'' (h.trans h')) _ _ (transition_comp_fst tw g _)
      (zeta_comp tw g h h'),
    H.pc.comp (tw.st m m'' (h.trans h')).r (tw.st_comp m m' m'' h h') (add_zero 0) _ _ (hle m' m'' h') (hle m m' h)
      (bddPsi H _) (bddPsi H _) (bddPsi H _),
    NearbyCycleTower.psi_comp H.ps _ _ _ _ _ _ _ (tw.st_comp m m' m'' h h')
      (by rw [d_step tw h h']; exact (tw.st m m'' _).wd),
    psi_congr _ (d_step tw h h') _ (tw.st m m'' (h.trans h')).wd]
theorem limitComparison_cohomologyTransition (hle : ∀ m m' (h : m ≤ m'), (p m').TruncationPieceLeOver (tw.st m m' h).r (p m))
    (hle0 : ∀ m, (p₀.pre (tw.os m).r).TruncationPieceLeOver (𝟙 _) (p m)) (n : ℤ) (m m' : ℕ) (h : m ≤ m') (x) :
    limitComparison tw g p p₀ n m' (cohomologyTransition tw g p n m m' h x) =
      cohomologyMapOfSquare (TruncationPiece.lo (p₀.pre (tw.os m').r) (p₀.pre (tw.os m).r) (psi Λ (tw.st m m' h).r (tw.st m m' h).d (tw.st m m' h).wd))
        (pullback.fst (tw.os m').r g) (pullback.fst (tw.os m).r g) (tw.ζ g m m' h) (transition_comp_fst tw g h) n n (zero_add n)
        (limitComparison tw g p p₀ n m x) := by
  have hpp : (p₀.pre (tw.os m').r).TruncationPieceLeOver (tw.st m m' h).r (p₀.pre (tw.os m).r) :=
    NearbyCycleTower.le_pre_pre _ _ _ (NearbyCycleTower.st_pt tw h) p₀
  unfold limitComparison cohomologyTransition
  rw [squareMap_comp hU _ (Category.id_comp _) 0 (add_zero 0) _ _ (tw.ζ g m m' h) _ _ (transition_comp_fst tw g _) (Category.id_comp _),
    squareMap_comp hU _ (Category.comp_id _) 0 (add_zero 0) _ _ (tw.ζ g m m' h) _ _ (transition_comp_fst tw g _) (Category.comp_id _),
    H.pc.comp (tw.st m m' h).r (Category.id_comp _) (add_zero 0) _ _ (hle0 m') (hle m m' h)
      (bddPsi H _) (bddPsi H _) (bddPsi H _),
    H.pc.comp (tw.st m m' h).r (Category.comp_id _) (add_zero 0) _ _ hpp (hle0 m)
      (bddPsi H _) (bddPsi H _) (bddPsi H _), DerivedArrowOver.id_comp, DerivedArrowOver.comp_id]
theorem limitBaseChange_step (n : ℤ) (m m' : ℕ) (h : m ≤ m') (y) :
    limitBaseChange tw g p₀ n m' y =
      cohomologyMapOfSquare (TruncationPiece.lo (p₀.pre (tw.os m').r) (p₀.pre (tw.os m).r) (psi Λ (tw.st m m' h).r (tw.st m m' h).d (tw.st m m' h).wd))
        (pullback.fst (tw.os m').r g) (pullback.fst (tw.os m).r g) (tw.ζ g m m' h) (transition_comp_fst tw g h) n n (zero_add n)
        (limitBaseChange tw g p₀ n m y) := by
  have hpp : (p₀.pre (tw.os m').r).TruncationPieceLeOver (tw.st m m' h).r (p₀.pre (tw.os m).r) :=
    NearbyCycleTower.le_pre_pre _ _ _ (NearbyCycleTower.st_pt tw h) p₀
  unfold limitBaseChange
  rw [squareMap_comp hU _ (tw.st_r m m' h) 0 (add_zero 0) _ _ (pullback.snd _ _) _ _ pullback.condition.symm (transition_comp_snd tw g h),
    H.pc.comp (tw.os m').r (tw.st_r m m' h) (add_zero 0) _ _ hpp (NearbyCycleTower.le_pre _ p₀)
      (bddPsi H _) (bddPsi H _) (bddPsi H _), ← psi_step tw H h]
end

section
variable {Λ : Type} [CommRing Λ] {O K : Type} [CommRing O] [Field K] [Algebra O K] [Trait O K]
  {ν : TraitValuation O} {A : IntegralModel₂ O K} {J : Type} {Δ : DegreeFunctions ν A J} {S : Finset J} {d : J → ℚ} {μ : ModelModification Λ A}
  (tw : ModificationTower ν Δ S d μ) {T : SmallScheme₂} (g : T ⟶ μ.B.M) (hU : SquareMapLaws Λ) (H : TwHyp Λ A)
  (p : ∀ m, TruncationPiece (tw.μs m).B.M) (p₀ : TruncationPiece μ.B.M) (hg : IsProEt g) (hS : tw.SystemArrowsExist p p₀)
def sysP (n : ℤ) : NatDirectSystemCocone.{1} Λ where
  X m := PullbackHypercohomologyAlong ((p m).ob ((tw.μs m).B.Ψ Λ)) (pullback.fst (tw.os m).r g) n
  Y := PullbackHypercohomologyAlong (p₀.ob (μ.B.Ψ Λ)) g n
  t := cohomologyTransition tw g p n
  β m := (limitBaseChangeEquiv tw g hU H hg p₀ n m).symm.toLinearMap ∘ₗ limitComparison tw g p p₀ n m
  tc := cohomologyTransition_comp tw g hU H p hS.1 n
  βt m m' h x := by
    simp only [LinearMap.comp_apply, LinearEquiv.coe_coe]
    rw [LinearEquiv.symm_apply_eq, limitComparison_cohomologyTransition tw g hU H p p₀ hS.1 hS.2]
    show _ = limitBaseChange tw g p₀ n m' _
    rw [limitBaseChange_step tw g hU H p₀ n m m' h]
    congr 1
    exact ((limitBaseChangeEquiv tw g hU H hg p₀ n m).apply_symm_apply _).symm
theorem ci_iff : tw.IsPieceColimit p p₀ g ↔ ∀ n, (sysP tw g hU H p p₀ hg hS n).ColimitSurjective ∧ (sysP tw g hU H p p₀ hg hS n).ColimitInjective := by
  apply forall_congr'; intro n
  apply and_congr
  · apply forall_congr'; intro z; apply exists_congr; intro m; apply exists_congr; intro y
    show _ ↔ (limitBaseChangeEquiv tw g hU H hg p₀ n m).symm (limitComparison tw g p p₀ n m y) = z
    rw [LinearEquiv.symm_apply_eq]
    exact Iff.rfl
  · apply forall_congr'; intro m; apply forall_congr'; intro y
    show _ ↔ ((limitBaseChangeEquiv tw g hU H hg p₀ n m).symm (limitComparison tw g p p₀ n m y) = 0 → _)
    rw [LinearEquiv.map_eq_zero_iff]
    exact Iff.rfl
end
end CohomologyTransitionSystem
end NearbyCycles
end
end
section
open CategoryTheory Limits AlgebraicGeometry EtaleCohomologyTheory IsLocalRing
noncomputable section
namespace NearbyCycles
open IntegralModel₂ MiddleDegreeVanishing
namespace ComparisonSystemHom
open NatDirectSystemFiveLemma NearbyCycleTower LimitBaseChangeCohomology CohomologyTransitionSystem
theorem id_comp_eq_comp_id {X Y : SmallScheme₂} (a : X ⟶ Y) : 𝟙 X ≫ a = a ≫ 𝟙 Y := by simp
section
variable {Λ : Type} [CommRing Λ] {O K : Type} [CommRing O] [Field K] [Algebra O K] [Trait O K]
  {ν : TraitValuation O} {A : IntegralModel₂ O K} {J : Type} {Δ : DegreeFunctions ν A J} {S : Finset J} {d : J → ℚ} {μ : ModelModification Λ A}
  (tw : ModificationTower ν Δ S d μ) {T : SmallScheme₂} (g : T ⟶ μ.B.M) (hU : SquareMapLaws Λ) (H : TwHyp Λ A)
  {p p' : ∀ m, TruncationPiece (tw.μs m).B.M} {p₀ p₀' : TruncationPiece μ.B.M} {k n n' : ℤ} (hk : k + n = n')
  (c : ∀ m, DerivedArrowOver (𝟙 _) k ((p' m).ob ((tw.μs m).B.Ψ Λ)) ((p m).ob ((tw.μs m).B.Ψ Λ)))
  (c₀ : DerivedArrowOver (𝟙 _) k (p₀'.ob (μ.B.Ψ Λ)) (p₀.ob (μ.B.Ψ Λ)))
  (cb : ∀ m, DerivedArrowOver (𝟙 _) k ((p₀'.pre (tw.os m).r).ob ((tw.μs m).B.Ψ Λ)) ((p₀.pre (tw.os m).r).ob ((tw.μs m).B.Ψ Λ)))
include hU
theorem limitComparison_hom (m : ℕ) (Nid : (cb m).comp (TruncationPiece.lo (p₀.pre (tw.os m).r) (p m) (DerivedArrowOver.id _)) (𝟙 _) k =
      (TruncationPiece.lo (p₀'.pre (tw.os m).r) (p' m) (DerivedArrowOver.id _)).comp (c m) (𝟙 _) k) (x) :
    limitComparison tw g p' p₀' n' m (cohomologyMapOfSquare (c m) (pullback.fst (tw.os m).r g) _ (𝟙 _) (id_comp_eq_comp_id _) n n' hk x) =
      cohomologyMapOfSquare (cb m) (pullback.fst (tw.os m).r g) _ (𝟙 _) (id_comp_eq_comp_id _) n n' hk (limitComparison tw g p p₀ n m x) := by
  unfold limitComparison
  rw [squareMap_comp hU (𝟙 _) (Category.id_comp _) k (zero_add k) _ _ (𝟙 _) _ _ (id_comp_eq_comp_id _) (Category.id_comp _),
    squareMap_comp hU (𝟙 _) (Category.id_comp _) k (add_zero k) _ _ (𝟙 _) _ _ (id_comp_eq_comp_id _) (Category.id_comp _), Nid]
theorem limitBaseChange_cohomologyMapOfSquare (m : ℕ) (Nps : (cb m).comp (TruncationPiece.lo (p₀.pre (tw.os m).r) p₀ (psi Λ (tw.os m).r (tw.os m).d (tw.os m).wd))
      (tw.os m).r k = (TruncationPiece.lo (p₀'.pre (tw.os m).r) p₀' (psi Λ (tw.os m).r (tw.os m).d (tw.os m).wd)).comp c₀ (tw.os m).r k)
    (y) : limitBaseChange tw g p₀' n' m (cohomologyMapOfSquare c₀ g g (𝟙 _) (id_comp_eq_comp_id _) n n' hk y) =
      cohomologyMapOfSquare (cb m) (pullback.fst (tw.os m).r g) _ (𝟙 _) (id_comp_eq_comp_id _) n n' hk (limitBaseChange tw g p₀ n m y) := by
  unfold limitBaseChange
  rw [squareMap_comp hU _ (Category.comp_id _) k (zero_add k) _ _ (pullback.snd _ _) _ _ pullback.condition.symm
      (Category.comp_id _),
    squareMap_comp hU _ (Category.id_comp _) k (add_zero k) _ _ (pullback.snd _ _) _ _ pullback.condition.symm
      (Category.id_comp _), Nps]
theorem cohomologyMapOfSquare_cohomologyTransition (Nst : ∀ m m' (h : m ≤ m'), (c m').comp (TruncationPiece.lo (p m') (p m)
      (psi Λ (tw.st m m' h).r (tw.st m m' h).d (tw.st m m' h).wd)) (tw.st m m' h).r k =
      (TruncationPiece.lo (p' m') (p' m) (psi Λ (tw.st m m' h).r (tw.st m m' h).d (tw.st m m' h).wd)).comp (c m) (tw.st m m' h).r k)
    (m m' : ℕ) (h : m ≤ m') (x : PullbackHypercohomologyAlong ((p m).ob ((tw.μs m).B.Ψ Λ)) (pullback.fst (tw.os m).r g) n) :
    cohomologyMapOfSquare (c m') (pullback.fst (tw.os m').r g) _ (𝟙 _) (id_comp_eq_comp_id _) n n' hk (cohomologyTransition tw g p n m m' h x) =
      cohomologyTransition tw g p' n' m m' h (cohomologyMapOfSquare (c m) (pullback.fst (tw.os m).r g) _ (𝟙 _) (id_comp_eq_comp_id _) n n' hk x) := by
  unfold cohomologyTransition
  rw [squareMap_comp hU _ (Category.id_comp _) k (add_zero k) _ _ (tw.ζ g m m' h) _ _ (transition_comp_fst tw g h) (Category.id_comp _),
    squareMap_comp hU _ (Category.comp_id _) k (zero_add k) _ _ (tw.ζ g m m' h) _ _ (transition_comp_fst tw g h) (Category.comp_id _), Nst]
theorem cohomologyMapOfSquare_limitComparison (hg : IsProEt g) (Nid : ∀ m, (cb m).comp (TruncationPiece.lo (p₀.pre (tw.os m).r) (p m) (DerivedArrowOver.id _)) (𝟙 _) k =
      (TruncationPiece.lo (p₀'.pre (tw.os m).r) (p' m) (DerivedArrowOver.id _)).comp (c m) (𝟙 _) k)
    (Nps : ∀ m, (cb m).comp (TruncationPiece.lo (p₀.pre (tw.os m).r) p₀ (psi Λ (tw.os m).r (tw.os m).d (tw.os m).wd))
      (tw.os m).r k = (TruncationPiece.lo (p₀'.pre (tw.os m).r) p₀' (psi Λ (tw.os m).r (tw.os m).d (tw.os m).wd)).comp c₀ (tw.os m).r k)
    (m : ℕ) (x : PullbackHypercohomologyAlong ((p m).ob ((tw.μs m).B.Ψ Λ)) (pullback.fst (tw.os m).r g) n) :
    (limitBaseChangeEquiv tw g hU H hg p₀' n' m).symm (limitComparison tw g p' p₀' n' m (cohomologyMapOfSquare (c m) (pullback.fst (tw.os m).r g) _ (𝟙 _) (id_comp_eq_comp_id _)
      n n' hk x)) = cohomologyMapOfSquare c₀ g g (𝟙 _) (id_comp_eq_comp_id _) n n' hk ((limitBaseChangeEquiv tw g hU H hg p₀ n m).symm (limitComparison tw g p p₀ n m x)) := by
  rw [LinearEquiv.symm_apply_eq, limitComparison_hom tw g hU hk c cb m (Nid m)]
  show _ = limitBaseChange tw g p₀' n' m _
  rw [limitBaseChange_cohomologyMapOfSquare tw g hU hk c₀ cb m (Nps m)]
  congr 1
  exact ((limitBaseChangeEquiv tw g hU H hg p₀ n m).apply_symm_apply _).symm
def towerCohomologySystemHom (hg : IsProEt g) (hS : tw.SystemArrowsExist p p₀) (hS' : tw.SystemArrowsExist p' p₀')
    (Nst : ∀ m m' (h : m ≤ m'), (c m').comp (TruncationPiece.lo (p m') (p m)
      (psi Λ (tw.st m m' h).r (tw.st m m' h).d (tw.st m m' h).wd)) (tw.st m m' h).r k =
      (TruncationPiece.lo (p' m') (p' m) (psi Λ (tw.st m m' h).r (tw.st m m' h).d (tw.st m m' h).wd)).comp (c m) (tw.st m m' h).r k)
    (Nid : ∀ m, (cb m).comp (TruncationPiece.lo (p₀.pre (tw.os m).r) (p m) (DerivedArrowOver.id _)) (𝟙 _) k =
      (TruncationPiece.lo (p₀'.pre (tw.os m).r) (p' m) (DerivedArrowOver.id _)).comp (c m) (𝟙 _) k)
    (Nps : ∀ m, (cb m).comp (TruncationPiece.lo (p₀.pre (tw.os m).r) p₀ (psi Λ (tw.os m).r (tw.os m).d (tw.os m).wd))
      (tw.os m).r k = (TruncationPiece.lo (p₀'.pre (tw.os m).r) p₀' (psi Λ (tw.os m).r (tw.os m).d (tw.os m).wd)).comp c₀ (tw.os m).r k) :
    NHom (sysP tw g hU H p p₀ hg hS n) (sysP tw g hU H p' p₀' hg hS' n') where
  f m := cohomologyMapOfSquare (c m) (pullback.fst (tw.os m).r g) _ (𝟙 _) (id_comp_eq_comp_id _) n n' hk
  f₀ := cohomologyMapOfSquare c₀ g g (𝟙 _) (id_comp_eq_comp_id _) n n' hk
  ft m m' h x := cohomologyMapOfSquare_cohomologyTransition tw g hU hk c Nst m m' h x
  fβ m x := cohomologyMapOfSquare_limitComparison tw g hU H hk c c₀ cb hg Nid Nps m x
end
end ComparisonSystemHom
end NearbyCycles
end
end
section
open CategoryTheory Limits AlgebraicGeometry EtaleCohomologyTheory IsLocalRing
noncomputable section
namespace NearbyCycles
open IntegralModel₂ MiddleDegreeVanishing
namespace TriangleFiveLemma
open NatDirectSystemFiveLemma NearbyCycleTower LimitBaseChangeCohomology CohomologyTransitionSystem ComparisonSystemHom
section
variable {X Y : SmallScheme₂}
theorem truncationPiece_le_id_of_subset {s' s : TruncationPiece X} (hF : ∀ y, y ∈ s'.F → y ∈ s.F)
    (hY : ∀ y ∈ s'.Y, y ∉ s.F → y ∈ s.Y ∧ (y ∈ s'.t.T → y ∈ s.t.T) ∧ (y ∈ s'.t.T' → y ∈ s.t.T')) :
    s'.TruncationPieceLeOver (𝟙 X) s := fun y => ⟨hF y, hY y⟩
theorem le_and_le_of_triple {s₁ s₂ s₃ : TruncationPiece X} (h : TruncationPiece.IsPieceTriple s₁ s₂ s₃) : s₂.TruncationPieceLeOver (𝟙 X) s₁ ∧ s₃.TruncationPieceLeOver (𝟙 X) s₂ := by
  refine ⟨truncationPiece_le_id_of_subset (fun y hy => h.F₁ ▸ hy) (fun y hy _ => ⟨h.Y₁ ▸ hy, fun ht => h.a ▸ ht, fun ht => h.le₁ y hy ht⟩),
    truncationPiece_le_id_of_subset (fun y hy => h.F₃ ▸ hy) (fun y hy _ => ⟨h.Y₃ ▸ hy, fun ht => h.le₂ y (h.Y₃ ▸ hy) (h.c ▸ ht),
      fun ht => h.b ▸ ht⟩)⟩
theorem triple_preimage {s₁ s₂ s₃ : TruncationPiece X} (h : TruncationPiece.IsPieceTriple s₁ s₂ s₃) (f : Y ⟶ X) :
    TruncationPiece.IsPieceTriple (s₁.pre f) (s₂.pre f) (s₃.pre f) where
  F₁ := by show f.base ⁻¹' s₁.F = f.base ⁻¹' s₂.F; rw [h.F₁]
  F₃ := by show f.base ⁻¹' s₃.F = f.base ⁻¹' s₂.F; rw [h.F₃]
  Y₁ := by show f ⁻¹ᵁ s₁.Y = f ⁻¹ᵁ s₂.Y; rw [h.Y₁]
  Y₃ := by show f ⁻¹ᵁ s₃.Y = f ⁻¹ᵁ s₂.Y; rw [h.Y₃]
  a := by show f.base ⁻¹' s₁.t.T = f.base ⁻¹' s₂.t.T; rw [h.a]
  b := by show f.base ⁻¹' s₃.t.T' = f.base ⁻¹' s₂.t.T'; rw [h.b]
  c := by show f.base ⁻¹' s₃.t.T = f.base ⁻¹' s₁.t.T'; rw [h.c]
  le₁ := fun y hy ht => h.le₁ (f y) hy ht
  le₂ := fun y hy ht => h.le₂ (f y) hy ht
end
section
variable {Λ : Type} [CommRing Λ] {O K : Type} [CommRing O] [Field K] [Algebra O K] [Trait O K]
  {ν : TraitValuation O} {A : IntegralModel₂ O K} {J : Type} {Δ : DegreeFunctions ν A J} {S : Finset J} {d : J → ℚ} {μ : ModelModification Λ A}
  (tw : ModificationTower ν Δ S d μ) (H : TwHyp Λ A) {p p' : ∀ m, TruncationPiece (tw.μs m).B.M} {p₀ p₀' : TruncationPiece μ.B.M}
include H
theorem inducedArrow_transition_comm_id (hS : tw.SystemArrowsExist p p₀) (hS' : tw.SystemArrowsExist p' p₀') (hle : ∀ m, (p' m).TruncationPieceLeOver (𝟙 _) (p m)) (m m' : ℕ) (h : m ≤ m') :
    (TruncationPiece.lo (p' m') (p m') (DerivedArrowOver.id ((tw.μs m').B.Ψ Λ))).comp (TruncationPiece.lo (p m') (p m)
      (psi Λ (tw.st m m' h).r (tw.st m m' h).d (tw.st m m' h).wd)) (tw.st m m' h).r 0 =
      (TruncationPiece.lo (p' m') (p' m) (psi Λ (tw.st m m' h).r (tw.st m m' h).d (tw.st m m' h).wd)).comp
        (TruncationPiece.lo (p' m) (p m) (DerivedArrowOver.id _)) (tw.st m m' h).r 0 := by
  rw [H.pc.comp (tw.st m m' h).r (Category.id_comp _) (add_zero 0) _ _ (hle m') (hS.1 m m' h)
      (bddPsi H _) (bddPsi H _) (bddPsi H _),
    H.pc.comp (tw.st m m' h).r (Category.comp_id _) (add_zero 0) _ _ (hS'.1 m m' h) (hle m)
      (bddPsi H _) (bddPsi H _) (bddPsi H _), DerivedArrowOver.id_comp, DerivedArrowOver.comp_id]
theorem inducedArrow_id_comm_id (hS : tw.SystemArrowsExist p p₀) (hS' : tw.SystemArrowsExist p' p₀') (hle : ∀ m, (p' m).TruncationPieceLeOver (𝟙 _) (p m))
    (hpre : ∀ m, (p₀'.pre (tw.os m).r).TruncationPieceLeOver (𝟙 _) (p₀.pre (tw.os m).r)) (m : ℕ) :
    (TruncationPiece.lo (p₀'.pre (tw.os m).r) (p₀.pre (tw.os m).r) (DerivedArrowOver.id ((tw.μs m).B.Ψ Λ))).comp
      (TruncationPiece.lo (p₀.pre (tw.os m).r) (p m) (DerivedArrowOver.id _)) (𝟙 _) 0 =
      (TruncationPiece.lo (p₀'.pre (tw.os m).r) (p' m) (DerivedArrowOver.id _)).comp (TruncationPiece.lo (p' m) (p m) (DerivedArrowOver.id _)) (𝟙 _) 0 := by
  rw [H.pc.comp (𝟙 _) (Category.id_comp _) (add_zero 0) _ _ (hpre m) (hS.2 m) (bddPsi H _) (bddPsi H _) (bddPsi H _),
    H.pc.comp (𝟙 _) (Category.id_comp _) (add_zero 0) _ _ (hS'.2 m) (hle m) (bddPsi H _) (bddPsi H _) (bddPsi H _)]
theorem inducedArrow_toBase_comm_id (hl0 : p₀'.TruncationPieceLeOver (𝟙 _) p₀) (hpre : ∀ m, (p₀'.pre (tw.os m).r).TruncationPieceLeOver (𝟙 _) (p₀.pre (tw.os m).r)) (m : ℕ) :
    (TruncationPiece.lo (p₀'.pre (tw.os m).r) (p₀.pre (tw.os m).r) (DerivedArrowOver.id ((tw.μs m).B.Ψ Λ))).comp
      (TruncationPiece.lo (p₀.pre (tw.os m).r) p₀ (psi Λ (tw.os m).r (tw.os m).d (tw.os m).wd)) (tw.os m).r 0 =
      (TruncationPiece.lo (p₀'.pre (tw.os m).r) p₀' (psi Λ (tw.os m).r (tw.os m).d (tw.os m).wd)).comp
        (TruncationPiece.lo p₀' p₀ (DerivedArrowOver.id _)) (tw.os m).r 0 := by
  rw [H.pc.comp (tw.os m).r (Category.id_comp _) (add_zero 0) _ _ (hpre m) (NearbyCycleTower.le_pre _ p₀)
      (bddPsi H _) (bddPsi H _) (bddPsi H _),
    H.pc.comp (tw.os m).r (Category.comp_id _) (add_zero 0) _ _ (NearbyCycleTower.le_pre _ p₀') hl0
      (bddPsi H _) (bddPsi H _) (bddPsi H _), DerivedArrowOver.id_comp, DerivedArrowOver.comp_id]
end

section
variable {Λ : Type} [CommRing Λ] {O K : Type} [CommRing O] [Field K] [Algebra O K] [Trait O K]
  {ν : TraitValuation O} {A : IntegralModel₂ O K} {J : Type} {Δ : DegreeFunctions ν A J} {S : Finset J} {d : J → ℚ} {μ : ModelModification Λ A}
theorem five_tri (tw : ModificationTower ν Δ S d μ) {T : SmallScheme₂} (g : T ⟶ μ.B.M) (hU : SquareMapLaws Λ) (H : TwHyp Λ A) (hg : IsProEt g)
    {pg pa ps : ∀ m, TruncationPiece (tw.μs m).B.M} {g0 a0 s0 : TruncationPiece μ.B.M} (hSg : tw.SystemArrowsExist pg g0) (hSa : tw.SystemArrowsExist pa a0)
    (hSs : tw.SystemArrowsExist ps s0) (hTl : ∀ m, TruncationPiece.IsPieceTriple (pg m) (pa m) (ps m)) (hT0 : TruncationPiece.IsPieceTriple g0 a0 s0)
    (cg : tw.IsPieceColimit pg g0 g) (ca : tw.IsPieceColimit pa a0 g) : tw.IsPieceColimit ps s0 g := by
  have hTp : ∀ m, TruncationPiece.IsPieceTriple (g0.pre (tw.os m).r) (a0.pre (tw.os m).r) (s0.pre (tw.os m).r) := fun m => triple_preimage hT0 _
  have CG := (ci_iff tw g hU H pg g0 hg hSg).1 cg
  have CA := (ci_iff tw g hU H pa a0 hg hSa).1 ca
  have tL := fun m => H.pc.tri (hTl m) (bddPsi H (tw.μs m).B)
  have t0 := H.pc.tri hT0 (bddPsi H μ.B)
  have tP := fun m => H.pc.tri (hTp m) (bddPsi H (tw.μs m).B)
  refine (ci_iff tw g hU H ps s0 hg hSs).2 (fun n => ?_)
  let F1 := fun n : ℤ => towerCohomologySystemHom tw g hU H (zero_add n) (fun m => TruncationPiece.lo (pa m) (pg m) (DerivedArrowOver.id _)) (TruncationPiece.lo a0 g0 (DerivedArrowOver.id _))
    (fun m => TruncationPiece.lo (a0.pre (tw.os m).r) (g0.pre (tw.os m).r) (DerivedArrowOver.id _)) hg hSg hSa
    (inducedArrow_transition_comm_id tw H hSg hSa (fun m => (le_and_le_of_triple (hTl m)).1))
    (inducedArrow_id_comm_id tw H hSg hSa (fun m => (le_and_le_of_triple (hTl m)).1) (fun m => (le_and_le_of_triple (hTp m)).1))
    (inducedArrow_toBase_comm_id tw H (le_and_le_of_triple hT0).1 (fun m => (le_and_le_of_triple (hTp m)).1))
  let F2 := towerCohomologySystemHom tw g hU H (zero_add n) (fun m => TruncationPiece.lo (ps m) (pa m) (DerivedArrowOver.id _)) (TruncationPiece.lo s0 a0 (DerivedArrowOver.id _))
    (fun m => TruncationPiece.lo (s0.pre (tw.os m).r) (a0.pre (tw.os m).r) (DerivedArrowOver.id _)) hg hSa hSs
    (inducedArrow_transition_comm_id tw H hSa hSs (fun m => (le_and_le_of_triple (hTl m)).2))
    (inducedArrow_id_comm_id tw H hSa hSs (fun m => (le_and_le_of_triple (hTl m)).2) (fun m => (le_and_le_of_triple (hTp m)).2))
    (inducedArrow_toBase_comm_id tw H (le_and_le_of_triple hT0).2 (fun m => (le_and_le_of_triple (hTp m)).2))
  let F3 := towerCohomologySystemHom tw g hU H (show (1 : ℤ) + n = n + 1 by ring) (fun m => (tL m).choose) t0.choose (fun m => (tP m).choose)
    hg hSs hSg
    (fun m m' h => H.pc.nat (psi Λ (tw.st m m' h).r (tw.st m m' h).d (tw.st m m' h).wd) _ _ (hTl m) (hTl m')
      (hSg.1 m m' h) (hSa.1 m m' h) (hSs.1 m m' h) (bddPsi H _) (bddPsi H _) (tL m).choose_spec (tL m').choose_spec)
    (fun m => H.pc.nat (DerivedArrowOver.id _) _ _ (hTl m) (hTp m) (hSg.2 m) (hSa.2 m) (hSs.2 m) (bddPsi H _) (bddPsi H _)
      (tL m).choose_spec (tP m).choose_spec)
    (fun m => H.pc.nat (psi Λ (tw.os m).r (tw.os m).d (tw.os m).wd) _ _ hT0 (hTp m) (NearbyCycleTower.le_pre _ g0)
      (NearbyCycleTower.le_pre _ a0) (NearbyCycleTower.le_pre _ s0) (bddPsi H _) (bddPsi H _) t0.choose_spec (tP m).choose_spec)
  have exL := fun m => hU.ex (⟨_, _, (tL m).choose, (tL m).choose_spec⟩ : Tri _ _ _) (pullback.fst (tw.os m).r g) n (n + 1)
    (show (1 : ℤ) + n = n + 1 by ring)
  have ex0 := hU.ex (⟨_, _, t0.choose, t0.choose_spec⟩ : Tri _ _ _) g n (n + 1) (show (1 : ℤ) + n = n + 1 by ring)
  exact ⟨five_lemma_surjective F2 F3 (F1 (n + 1)) (fun m => (exL m).2.2) ex0.2.1 ex0.2.2 (CA n).1 (CG (n + 1)).1 (CA (n + 1)).2,
    five_lemma_injective (F1 n) F2 F3 (fun m => (exL m).1) (fun m => (exL m).2.1) ex0.1 (CG n).1 (CA n).2 (CG (n + 1)).2⟩
end
end TriangleFiveLemma
section
variable (Λ : Type) [CommRing Λ] (l : ℕ)
theorem kzC (hU : SquareMapLaws Λ) (hP : PieceCalculus Λ) (hM : ModelProperties Λ l) (hO : ModificationOverProperties Λ l) : KzC Λ l := by
  intro O K _ _ _ _ _ hl hL ν A J Δ S d μ s s₀ hc hsp hF hYY ht hpt tw N hN T _ g hg s1 s2 s3 cg ca
  refine TriangleFiveLemma.five_tri tw g hU (NearbyCycleTower.twHyp_of_properties hP hM hO hl hL Δ) hg s2 s3 s1 (fun m => ?_) ?_ cg ca
  · exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, fun _ _ h => False.elim h, fun _ _ _ => trivial⟩
  · refine ⟨rfl, rfl, rfl, rfl, rfl, ?_, ?_, fun _ _ h => False.elim h, fun _ _ _ => trivial⟩
    · show s₀.t.T' = ∅
      rw [ht]; rfl
    · show s₀.t.T = μ.B.sp
      rw [ht]; rfl
end
end NearbyCycles
end
end
section
open CategoryTheory Limits AlgebraicGeometry EtaleCohomologyTheory IsLocalRing
noncomputable section
namespace NearbyCycles
namespace CartesianLocalisationUniv
open MiddleDegreeVanishing
variable {Λ : Type} [CommRing Λ]

theorem isCartesianOfDegree_comp_congr₂ {X Y Z : SmallScheme₂} {f : X ⟶ Y} {g : Y ⟶ Z} {n m k : ℤ} {K : D Λ X} {L : D Λ Y} {M : D Λ Z}
    (φ : DerivedArrowOver f n K L) (ψ : DerivedArrowOver g m L M) {fg fg' : X ⟶ Z} (e : fg = fg') (h : f ≫ g = fg) (h' : f ≫ g = fg')
    (hk : n + m = k) : (φ.comp ψ fg k h hk).IsCartesianOfDegree → (φ.comp ψ fg' k h' hk).IsCartesianOfDegree := by
  subst e; exact id

theorem exists_isCartesianOfDegree_cutObject_univ {X : SmallScheme₂} (t : ClosedPair X) (ht : t = ClosedPair.univ X) (K : D Λ X) :
    ∃ e : DerivedArrowOver (𝟙 X) 0 (LocalisedObject t K) K, e.IsCartesianOfDegree := by
  subst ht
  have hρ : (lc (ClosedPair.univ X) K).ρ.IsCartesianOfDegree := by
    refine DerivedArrowOver.isCartesianOfDegree_of_small _ fun x _ => ?_
    exact isCartesianOfDegree_comp_congr₂ _ _ (Category.comp_id _).symm _ _ _ ((lc (ClosedPair.univ X) K).hρ.2 x (Set.mem_univ _))
  have hι : (lc (ClosedPair.univ X) K).ι.IsCartesianOfDegree := by
    refine DerivedArrowOver.isCartesianOfDegree_of_small _ fun x _ => ?_
    exact isCartesianOfDegree_comp_congr₂ _ _ (Category.comp_id _).symm _ _ _ ((lc (ClosedPair.univ X) K).hι.2 x (by simp [ClosedPair.univ]))
  obtain ⟨α, hα⟩ := (hι.bij (𝟙 X) (𝟙 X) (Category.id_comp _) 0 0 (add_zero 0) (lc (ClosedPair.univ X) K).J).2
    (DerivedArrowOver.id (lc (ClosedPair.univ X) K).J)
  have hα' : α.IsCartesianOfDegree := DerivedArrowOver.IsCartesianOfDegree.of_comp (Category.id_comp _) (add_zero 0)
    (by simp only at hα; rw [hα]; exact DerivedArrowOver.id_isCartesianOfDegree _) hι
  exact ⟨α.comp (lc (ClosedPair.univ X) K).ρ (𝟙 X) 0, hα'.comp hρ (Category.id_comp _) (add_zero 0)⟩

theorem cut_arrow_isCartesianOfDegree {X Y : SmallScheme₂} {g : Y ⟶ X} {t' : ClosedPair Y} {t : ClosedPair X} (ht : t' = t.pre g) (h : t'.ClosedPairMapsTo g t) {m : ℤ}
    {K' : D Λ Y} {K : D Λ X} (φ : DerivedArrowOver g m K' K) (hφ : φ.IsCartesianOfDegree) : (MiddleDegreeVanishing.lo h φ).IsCartesianOfDegree := by
  subst ht
  exact (MiddleDegreeVanishing.localisedArrowFunctoriality_full Λ).2.2.2.1 t φ hφ

end CartesianLocalisationUniv
end NearbyCycles
end
end
section
open CategoryTheory Limits AlgebraicGeometry EtaleCohomologyTheory IsLocalRing
noncomputable section
namespace NearbyCycles
namespace CartesianArrowCriterion
open MiddleDegreeVanishing CartesianLocalisationUniv
variable {Λ : Type} [CommRing Λ]

theorem key_isCartesianOfDegree_lo (hP : PieceCalculus Λ) {X G : SmallScheme₂} (g : G ⟶ X) {Ψ : D Λ X} (φΨ : DerivedArrowOver g 0 (done Λ G) Ψ) (hφ : φΨ.IsPush)
    (hΨ : Bdd Ψ) (s' s : TruncationPiece X) (hle : s'.TruncationPieceLeOver (𝟙 X) s) (hF : s'.F = s.F) (ht' : s'.t = ClosedPair.univ X)
    (ht : s.t = ClosedPair.univ X) (hg : Set.range g ⊆ (s'.Y : Set X)) : (TruncationPiece.lo s' s (DerivedArrowOver.id Ψ)).IsCartesianOfDegree := by
  obtain ⟨nΨ, hnΨ⟩ := id hΨ
  have hY : s'.Y ≤ s.Y := by
    intro y hy
    have hn : y ∉ s.F := fun h => Set.disjoint_left.1 s'.dj (hF ▸ h) hy
    simpa using ((hle y).2 hy (by simpa using hn)).1
  have hg₁ : Set.range g ⊆ (s.Y : Set X) := hg.trans hY
  have H₀ : Set.range g ⊆ Set.range s'.Y.ι := by rw [Scheme.Opens.range_ι]; exact hg
  have H₁ : Set.range g ⊆ Set.range s.Y.ι := by rw [Scheme.Opens.range_ι]; exact hg₁
  have hincl : X.homOfLE hY ≫ s.Y.ι = s'.Y.ι := Scheme.homOfLE_ι X hY
  have hv : X.homOfLE hY ≫ s.Y.ι = (𝟙 _ ≫ s'.Y.ι) ≫ 𝟙 X := by rw [hincl]; simp
  have hpr : (s'.t.pre (𝟙 _ ≫ s'.Y.ι)).ClosedPairMapsTo (X.homOfLE hY ≫ s.Y.ι) s.t := by
    rw [ht', ht]; exact ⟨fun _ _ => Set.mem_univ _, fun _ hx => by simp [ClosedPair.pre, ClosedPair.univ] at hx⟩
  obtain ⟨a', ha'⟩ := ((DerivedArrowOver.cart_isCartesianOfDegree s'.Y.ι (LocalisedObject s'.t Ψ)).bij (𝟙 _) (𝟙 _ ≫ s'.Y.ι) rfl 0 0 (add_zero 0)
    (LocalisedObject (s'.t.pre (𝟙 _ ≫ s'.Y.ι)) ((derivedEtalePullback Λ (𝟙 _ ≫ s'.Y.ι)).obj Ψ))).2
    (MiddleDegreeVanishing.lo (s' := s'.t.pre (𝟙 _ ≫ s'.Y.ι)) (s := s'.t) ⟨subset_rfl, subset_rfl⟩ (DerivedArrowOver.cartesianArrow (𝟙 _ ≫ s'.Y.ι) Ψ))
  obtain ⟨a, ha⟩ := ((DerivedArrowOver.cart_isCartesianOfDegree s.Y.ι (LocalisedObject s.t Ψ)).bij (X.homOfLE hY) (X.homOfLE hY ≫ s.Y.ι) rfl 0 0
    (add_zero 0) (LocalisedObject (s'.t.pre (𝟙 _ ≫ s'.Y.ι)) ((derivedEtalePullback Λ (𝟙 _ ≫ s'.Y.ι)).obj Ψ))).2
    (MiddleDegreeVanishing.lo hpr ((DerivedArrowOver.cartesianArrow (𝟙 _ ≫ s'.Y.ι) Ψ).comp (DerivedArrowOver.id Ψ) (X.homOfLE hY ≫ s.Y.ι) 0 hv.symm))
  simp only at ha' ha
  have hL : TruncationPiece.IsLo (DerivedArrowOver.id Ψ) (TruncationPiece.lo s' s (DerivedArrowOver.id Ψ)) := (hP.isLo (DerivedArrowOver.id Ψ) hle hΨ hΨ _).2 rfl
  have E := hL (𝟙 _) (X.homOfLE hY) hv hpr a' a ha' ha
  have ha'c : a'.IsCartesianOfDegree := DerivedArrowOver.IsCartesianOfDegree.of_comp rfl (add_zero 0)
    (by rw [ha']; exact cut_arrow_isCartesianOfDegree rfl _ _ (DerivedArrowOver.cart_isCartesianOfDegree _ _)) (DerivedArrowOver.cart_isCartesianOfDegree _ _)
  have hac : a.IsCartesianOfDegree := DerivedArrowOver.IsCartesianOfDegree.of_comp rfl (add_zero 0)
    (by
      rw [ha]
      refine cut_arrow_isCartesianOfDegree (t := s.t) ?_ _ _ ((DerivedArrowOver.cart_isCartesianOfDegree _ _).comp (DerivedArrowOver.id_isCartesianOfDegree _) _ _)
      rw [ht', ht, hincl]; simp [ClosedPair.pre, ClosedPair.univ]) (DerivedArrowOver.cart_isCartesianOfDegree _ _)
  obtain ⟨e, he⟩ := exists_isCartesianOfDegree_cutObject_univ s.t ht Ψ
  obtain ⟨c₁, hc₁d⟩ : ∃ c₁ : DerivedArrowOver s.Y.ι 0 (s.inn Ψ) Ψ, c₁ = (DerivedArrowOver.cartesianArrow s.Y.ι (LocalisedObject s.t Ψ)).comp e s.Y.ι 0 := ⟨_, rfl⟩
  have hc₁ : c₁.IsCartesianOfDegree := by rw [hc₁d]; exact (DerivedArrowOver.cart_isCartesianOfDegree _ _).comp he _ _
  obtain ⟨b₀, hb₀d⟩ : ∃ b₀ : DerivedArrowOver s'.Y.ι 0 _ Ψ, b₀ = a.comp c₁ s'.Y.ι 0 hincl := ⟨_, rfl⟩
  have hb₀ : b₀.IsCartesianOfDegree := by rw [hb₀d]; exact hac.comp hc₁ _ _
  have hbd : Bdd (done Λ G) := bounded_single₂ _
  obtain ⟨l₀, hl₀⟩ := exists_isBC (IsOpenImmersion.isPullback_lift_id g s'.Y.ι H₀).flip φΨ
    (DerivedArrowOver.cartesianArrow (𝟙 G) (done Λ G)) b₀ (DerivedArrowOver.cart_isCartesianOfDegree _ _) hb₀
  have pl₀ : l₀.IsPush := baseChangeAlong_etale g s'.Y.ι l₀ φΨ _ _ hl₀ hbd hφ
  obtain ⟨l₁, hl₁⟩ := exists_isBC (IsOpenImmersion.isPullback_lift_id g s.Y.ι H₁).flip φΨ
    (DerivedArrowOver.cartesianArrow (𝟙 G) (done Λ G)) c₁ (DerivedArrowOver.cart_isCartesianOfDegree _ _) hc₁
  have pl₁ : l₁.IsPush := baseChangeAlong_etale g s.Y.ι l₁ φΨ _ _ hl₁ hbd hφ
  have hgg : IsOpenImmersion.lift s'.Y.ι g H₀ ≫ X.homOfLE hY = IsOpenImmersion.lift s.Y.ι g H₁ := by
    rw [← cancel_mono s.Y.ι, Category.assoc, hincl, IsOpenImmersion.lift_fac, IsOpenImmersion.lift_fac]
  have e01 : l₀.comp a _ 0 hgg = l₁ := by
    exact hc₁.cancel (α := l₀.comp a _ 0 hgg) (α' := l₁) (by
      have t1 := congrArg DerivedArrowOver.ce hl₀.w
      have t2 := congrArg DerivedArrowOver.ce hl₁.w
      simp only [hb₀d, DerivedArrowOver.comp_ce] at t1 t2
      have q1 := DerivedArrowOver.comp_ce a c₁ hincl (add_zero 0)
      have q2 := DerivedArrowOver.comp_ce l₀ a hgg (add_zero 0)
      erw [q1] at t1
      erw [q2, Category.assoc, t1, t2])
  have hinn' : Bdd (s'.inn Ψ) := ⟨nΨ, (hP.bdd s' nΨ hnΨ).2.1⟩
  have hinn : Bdd (s.inn Ψ) := ⟨nΨ, (hP.bdd s nΨ hnΨ).2.1⟩
  obtain ⟨Φ, hΦd⟩ : ∃ Φ : DerivedArrowOver s'.Y.ι 0 _ (s.mid Ψ), Φ = a.comp (derivedPushArrow s.Y.ι (s.inn Ψ)) s'.Y.ι 0 hincl :=
    ⟨_, rfl⟩
  have hΦ : Φ.IsPush := by
    have h1 : (l₁.comp (derivedPushArrow s.Y.ι (s.inn Ψ)) g 0 (IsOpenImmersion.lift_fac _ _ _)).IsPush :=
      pl₁.comp (derivedPushArrow_push _ hinn) _ _
    have e2 : l₀.comp Φ g 0 (IsOpenImmersion.lift_fac _ _ _) =
        l₁.comp (derivedPushArrow s.Y.ι (s.inn Ψ)) g 0 (IsOpenImmersion.lift_fac _ _ _) := by
      apply DerivedArrowOver.eq_of_ce_eq
      have q1 := DerivedArrowOver.comp_ce l₀ Φ (IsOpenImmersion.lift_fac s'.Y.ι g H₀) (add_zero 0)
      have q2 := DerivedArrowOver.comp_ce l₁ (derivedPushArrow s.Y.ι (s.inn Ψ)) (IsOpenImmersion.lift_fac s.Y.ι g H₁) (add_zero 0)
      have q3 := DerivedArrowOver.comp_ce a (derivedPushArrow s.Y.ι (s.inn Ψ)) hincl (add_zero 0)
      have q4 := congrArg DerivedArrowOver.ce e01
      have q5 := DerivedArrowOver.comp_ce l₀ a hgg (add_zero 0)
      erw [q1, q2, hΦd, q3, ← Category.assoc, ← q5, q4]
      all_goals rfl
    exact DerivedArrowOver.IsPush.of_comp _ _ (by rw [e2]; exact h1) pl₀
  obtain ⟨Φ', hΦ'd⟩ : ∃ Φ' : DerivedArrowOver s'.Y.ι 0 _ (s'.mid Ψ),
      Φ' = a'.comp (derivedPushArrow s'.Y.ι (s'.inn Ψ)) s'.Y.ι 0 (Category.id_comp _) := ⟨_, rfl⟩
  have hΦ' : Φ'.IsPush := by
    rw [hΦ'd]; exact ((DerivedArrowOver.isPush_iff_isCartesianOfDegree a').2 ha'c).comp (derivedPushArrow_push _ hinn') _ _
  obtain ⟨χ, hχ⟩ := (hΦ'.bij (𝟙 X) s'.Y.ι (Category.comp_id _) 0 0 (add_zero 0) (s.mid Ψ)).2 Φ
  simp only at hχ
  have hχc : χ.IsCartesianOfDegree := (DerivedArrowOver.isPush_iff_isCartesianOfDegree χ).1 (DerivedArrowOver.IsPush.of_comp _ _ (by rw [hχ]; exact hΦ) hΦ')
  have w : (s'.out Ψ).comp (TruncationPiece.lo s' s (DerivedArrowOver.id Ψ)) (𝟙 X) 0 = χ.comp (s.out Ψ) (𝟙 X) 0 := by
    apply (hΦ'.bij (𝟙 X) (X.homOfLE hY ≫ s.Y.ι) (by rw [hincl]; simp) 0 0 (add_zero 0) (s.ob Ψ)).1
    simp only
    apply DerivedArrowOver.eq_of_ce_eq
    have q1 := congrArg DerivedArrowOver.ce E
    have q2 := congrArg DerivedArrowOver.ce hχ
    simp only [TruncationPiece.res, hΦ'd, hΦd] at q1 q2 ⊢
    repeat erw [DerivedArrowOver.comp_ce] at q1
    repeat erw [DerivedArrowOver.comp_ce] at q2
    repeat erw [DerivedArrowOver.comp_ce]
    have q3 := congrArg (· ≫ (s.out Ψ).ce) q2
    simp only [Category.assoc] at q1 q3 ⊢
    exact q1.trans q3.symm
  have hs' : IsSub (⇑(𝟙 X) ⁻¹' s.F) (s'.out Ψ) := by
    have := hP.out s' Ψ
    rw [hF] at this
    simpa using this
  exact IsSub.lift_isCartesianOfDegree χ hs' (hP.out s Ψ) hχc w

end CartesianArrowCriterion
end NearbyCycles
end
end
section
open CategoryTheory Limits AlgebraicGeometry EtaleCohomologyTheory IsLocalRing
noncomputable section
namespace NearbyCycles
open IntegralModel₂ MiddleDegreeVanishing

theorem kzD (Λ : Type) [CommRing Λ] {l : ℕ} (hU : SquareMapLaws Λ) (hP : PieceCalculus Λ) (hM : ModelProperties Λ l) : KzD Λ l := by
  intro O K _ _ _ _ _ hl hL ν A J Δ S d μ s s₀ hc hsp hF hYY ht hpt tw N hN T _ g _ hSy
  have cart : ∀ m, (TruncationPiece.lo ((s₀.wt (univPairOfModel _)).pre (tw.os m).r) (tw.Q hN s univPairOfModel m)
      (DerivedArrowOver.id ((tw.μs m).B.Ψ Λ))).IsCartesianOfDegree := by
    intro m
    have hg' : Set.range (tw.μs m).B.g ⊆ (((s₀.wt (univPairOfModel _)).pre (tw.os m).r).Y : Set _) := by
      rintro _ ⟨x, rfl⟩
      have e := (((hM O K hl hL).2.2.2.1 _ _ (tw.os m).r (tw.os m).d (tw.os m).wd).2 (NearbyCycleTower.over_r_comp_f _)).2
      apply hsp
      intro hx
      have h2 : (tw.μs m).B.g x ∈ ⇑(tw.os m).r ⁻¹' μ.B.sp := hx
      rw [e] at h2
      exact h2 ⟨x, rfl⟩
    exact CartesianArrowCriterion.key_isCartesianOfDegree_lo hP (tw.μs m).B.g ((tw.μs m).B.φΨ Λ) (((hM O K hl hL).1 _).2.2.2.1)
      ⟨0, ((hM O K hl hL).1 _).2.2.1⟩ _ _ (hSy.2 m) (by simp only [ModificationTower.Q, TruncationPiece.pre, TruncationPiece.wt, hF]) rfl rfl hg'
  intro n
  refine ⟨fun z => ⟨0, (hU.iso _ _ (cart 0) n).2 _⟩, fun m y hy => ?_⟩
  have h0 : y = 0 := (hU.iso _ _ (cart m) n).1 (hy.trans (map_zero _).symm)
  subst h0
  exact ⟨m, le_rfl, map_zero _⟩

end NearbyCycles
end
end
section
open CategoryTheory Limits AlgebraicGeometry EtaleCohomologyTheory IsLocalRing
noncomputable section
namespace NearbyCycles
open IntegralModel₂ MiddleDegreeVanishing
section
variable {Λ : Type} [CommRing Λ] {O K : Type} [CommRing O] [Field K] [Algebra O K] [Trait O K]
variable (Λ) in
def IntegralModel₂.GenericExtensionByZero (B : IntegralModel₂ O K) : D Λ B.M := LocalisedObject (genericFibrePair B) (B.Ψ Λ)
variable {ν : TraitValuation O} {A : IntegralModel₂ O K} {J : Type} {Δ : DegreeFunctions ν A J} {S : Finset J} {d : J → ℚ} {μ : ModelModification Λ A} (tw : ModificationTower ν Δ S d μ)
structure ModificationTower.OpenTowerSchemes (Y : ∀ m, (tw.μs m).B.M.Opens) (Y₀ : μ.B.M.Opens) {T : SmallScheme₂} (g : T ⟶ μ.B.M) where
  U : ℕ → SmallScheme₂
  u : ∀ m, U m ⟶ pullback (tw.os m).r g
  [op : ∀ m, IsOpenImmersion (u m)]
  rg : ∀ m, Set.range (u m) = pullback.fst (tw.os m).r g ⁻¹' (Y m : Set (tw.μs m).B.M)
  U₀ : SmallScheme₂
  u₀ : U₀ ⟶ T
  [op₀ : IsOpenImmersion u₀]
  rg₀ : Set.range u₀ = g ⁻¹' (Y₀ : Set μ.B.M)
  U₁ : ℕ → SmallScheme₂
  i : ∀ m, U₁ m ⟶ U m
  q : ∀ m, U₁ m ⟶ U₀
  sq : ∀ m, IsPullback (i m ≫ u m) (q m) (pullback.snd (tw.os m).r g) u₀
  ξ : ∀ m m', m ≤ m' → (U m' ⟶ U m)
  wξ : ∀ m m' (h : m ≤ m'), ξ m m' h ≫ u m = u m' ≫ tw.ζ g m m' h
attribute [instance] ModificationTower.OpenTowerSchemes.op ModificationTower.OpenTowerSchemes.op₀
variable {tw} {Y : ∀ m, (tw.μs m).B.M.Opens} {Y₀ : μ.B.M.Opens} {T : SmallScheme₂} {g : T ⟶ μ.B.M} (x : tw.OpenTowerSchemes Y Y₀ g)
abbrev ModificationTower.OpenTowerSchemes.a (m : ℕ) : x.U m ⟶ T := x.u m ≫ pullback.snd (tw.os m).r g
theorem ModificationTower.OpenTowerSchemes.wi (m : ℕ) : x.i m ≫ x.a m = x.q m ≫ x.u₀ := by rw [← (x.sq m).w, Category.assoc]
theorem ModificationTower.OpenTowerSchemes.wa (m m' : ℕ) (h : m ≤ m') : x.ξ m m' h ≫ x.a m = x.a m' := by
  rw [← Category.assoc, x.wξ, Category.assoc, ModificationTower.ζ, pullback.lift_snd]
def ModificationTower.OpenTowerSchemes.RestrictionColimit (L : D Λ T) : Prop := ∀ n : ℤ,
  (∀ z : PullbackHypercohomologyAlong L x.u₀ n, ∃ m, ∃ y : PullbackHypercohomologyAlong L (x.a m) n,
    y.res (x.i m) (x.q m ≫ x.u₀) (x.wi m) = z.res (x.q m) (x.q m ≫ x.u₀) rfl) ∧
  ∀ m (y : PullbackHypercohomologyAlong L (x.a m) n), y.res (x.i m) (x.q m ≫ x.u₀) (x.wi m) = 0 →
    ∃ m', ∃ h : m ≤ m', y.res (x.ξ m m' h) (x.a m') (x.wa m m' h) = 0
end
variable (Λ : Type) [CommRing Λ] (l : ℕ)
def KzG : Prop := ForallModificationTowers Λ l fun _ _ _ _ _ _ _ _ _ _ _ _ μ s s₀ tw => ∀ N (hN : tw.IsLowDegreeLocus N) ⦃T : SmallScheme₂⦄ [IsQuasiCompactSeparated T] (g : T ⟶ μ.B.M),
  IsProEt g → Set.range g ⊆ s.Y → tw.SystemArrowsExist (tw.Q hN s genericFibrePair) (s₀.wt (genericFibrePair _)) →
  Nonempty (tw.OpenTowerSchemes (fun m => (tw.Q hN s genericFibrePair m).Y) s₀.Y g) ∧
  ∀ x : tw.OpenTowerSchemes (fun m => (tw.Q hN s genericFibrePair m).Y) s₀.Y g, x.RestrictionColimit ((derivedEtalePullback Λ g).obj (μ.B.GenericExtensionByZero Λ)) → tw.IsPieceColimit (tw.Q hN s genericFibrePair) (s₀.wt (genericFibrePair _)) g
def KzL : Prop := ∀ ⦃T : SmallScheme₂⦄ (L : D Λ T) (Z : Set T), VanOn L Z →
  (∀ ⦃U V : SmallScheme₂⦄ (c : U ⟶ V) [IsClosedImmersion c] (b : V ⟶ T) (a : U ⟶ T) (h : c ≫ b = a), b ⁻¹' Zᶜ ⊆ Set.range c →
    ∀ n, Function.Bijective fun y : PullbackHypercohomologyAlong L b n => y.res c a h) ∧
  ∀ ⦃U V G : SmallScheme₂⦄ (f₁ f₂ : U ⟶ V) (b : V ⟶ T) [IsSeparated b] (a : U ⟶ T) (h₁ : f₁ ≫ b = a) (h₂ : f₂ ≫ b = a) (e : G ⟶ U),
    e ≫ f₁ = e ≫ f₂ → a ⁻¹' Zᶜ ⊆ Set.range e → ∀ n (y : PullbackHypercohomologyAlong L b n), y.res f₁ a h₁ = y.res f₂ a h₂
def KzH : Prop := ForallModificationTowers Λ l fun O _ _ _ _ _ ν _ J Δ S d μ s s₀ tw => ∀ N (hN : tw.IsLowDegreeLocus N) (W : μ.B.M.Opens) (hW : IsAffineOpen W),
  W ≤ s.Y → ∀ (a : J → Δ.I) (hWa : ∀ j ∈ S, W ≤ μ.a ⁻¹ᵁ Δ.U (a j)) (t : J → O) (σ : J → Γ(μ.B.M, W)), (∀ j ∈ S, t j ≠ 0) →
  (∀ j ∈ S, ν.v (t j) = d j) →
  (∀ j (hj : j ∈ S), μ.a.appLE (Δ.U (a j)) W (hWa j hj) (Δ.δ (a j) j) * σ j = μ.B.cst W (t j)) →
  (∀ z ∈ W, (z ∈ s₀.Y ↔ z ∈ μ.B.M.basicOpen (∏ j ∈ S, σ j))) →
  (∀ (m : ℕ) (t' : O), t' ≠ 0 → ν.v t' = tw.cs m → (∀ j ∈ S, d j = 0 ∨ tw.cs m ≤ d j) →
    ∀ (k : ℕ) (ι : Fin k ≃ {j // j ∈ S ∧ d j ≠ 0}), TorsionFreeQuotientAlgebra.ChartAt tw m W hW σ t' k ι) →
  ∀ (R : Type) [CommRing R] (g : Sp R ⟶ μ.B.M), Set.range g ⊆ W →
  ∀ x : tw.OpenTowerSchemes (fun m => (tw.Q hN s genericFibrePair m).Y) s₀.Y g, ∃ (_ : Algebra O R) (k : ℕ) (s' : Fin k → R),
    g ≫ μ.B.f = specMapOfRingHom₂ (algebraMap O R) ∧ (∀ i, ∃ t₀ : O, t₀ ≠ 0 ∧ s' i ∣ algebraMap O R t₀) ∧
    Set.range x.u₀ = (PrimeSpectrum.basicOpen (∏ i, s' i) : Set (PrimeSpectrum R)) ∧
    ∀ (m : ℕ) (t' : O), t' ≠ 0 → ν.v t' = tw.cs m → (∀ j ∈ S, d j = 0 ∨ tw.cs m ≤ d j) →
      IsClosedImmersion (x.q m) ∧ (x.u₀ ≫ g) ⁻¹' μ.B.spᶜ ⊆ Set.range (x.q m) ∧
      ∃ c : x.U m ⟶ Sp (NaiveChartFamily R s' t'), IsClosedImmersion c ∧ c ≫ specMapOfRingHom₂ (algebraMap R _) = x.a m ∧
        (specMapOfRingHom₂ (algebraMap R (NaiveChartFamily R s' t')) ≫ g) ⁻¹' μ.B.spᶜ ⊆ Set.range c
def ChartSystemAssembly : Prop := KzG Λ l → KzL Λ → KzH Λ l → NaiveChartFamilyLocalProperty Λ l → KzE Λ l
end NearbyCycles
end
end
section
open CategoryTheory Limits AlgebraicGeometry EtaleCohomologyTheory
noncomputable section
namespace NearbyCycles
namespace RestrictionBijective
variable {Λ : Type} [CommRing Λ]
theorem res_bij {T : SmallScheme₂} (L : D Λ T) (Z : Set T) (hL : VanOn L Z) {U V : SmallScheme₂} (c : U ⟶ V) [IsClosedImmersion c]
    (b : V ⟶ T) (a : U ⟶ T) (h : c ≫ b = a) (hc : b ⁻¹' Zᶜ ⊆ Set.range c) (n : ℤ) :
    Function.Bijective fun y : PullbackHypercohomologyAlong L b n => y.res c a h := by
  have hv : VanOn ((derivedEtalePullback Λ b).obj L) (b ⁻¹' Z) := VanOn.pull (DerivedArrowOver.cart_isCartesianOfDegree b L) hL
  have hv' : VanOn ((derivedEtalePullback Λ b).obj L) (Set.range c)ᶜ := by
    intro x hx
    refine hv x ?_
    by_contra hz
    exact hx (hc hz)
  have hp : (DerivedArrowOver.tr L c b a h).IsPush := (DerivedArrowOver.tr_isCartesianOfDegree L c b a h).isPush_closed hv'
  exact hp.acyc n n (zero_add n)
end RestrictionBijective
theorem kzL (Λ : Type) [CommRing Λ] : KzL Λ := by
  intro T L Z hL
  refine ⟨fun U V c _ b a h hc n => RestrictionBijective.res_bij L Z hL c b a h hc n, ?_⟩
  intro U V G f₁ f₂ b _ a h₁ h₂ e he hZ n y
  have w : f₁ ≫ b = f₂ ≫ b := h₁.trans h₂.symm
  let c := pullback.snd (pullback.diagonal b) (pullback.lift f₁ f₂ w)
  have hc1 : c ≫ f₁ = c ≫ f₂ := by
    have e1 : c ≫ pullback.lift f₁ f₂ w = pullback.fst _ _ ≫ pullback.diagonal b := pullback.condition.symm
    have k1 := congrArg (· ≫ pullback.fst b b) e1
    have k2 := congrArg (· ≫ pullback.snd b b) e1
    simp only [Category.assoc, pullback.lift_fst, pullback.lift_snd, pullback.diagonal_fst, pullback.diagonal_snd] at k1 k2
    exact k1.trans k2.symm
  have hr : a ⁻¹' Zᶜ ⊆ Set.range c := by
    refine hZ.trans ?_
    rintro _ ⟨g, rfl⟩
    have hh : (e ≫ f₁) ≫ pullback.diagonal b = e ≫ pullback.lift f₁ f₂ w := by
      apply pullback.hom_ext
      · simp only [Category.assoc, pullback.diagonal_fst, Category.comp_id, pullback.lift_fst]
      · simp only [Category.assoc, pullback.diagonal_snd, Category.comp_id, pullback.lift_snd, he]
    refine ⟨pullback.lift (e ≫ f₁) e hh g, ?_⟩
    exact (congrArg (fun φ : G ⟶ U => φ g) (pullback.lift_snd (e ≫ f₁) e hh) : _)
  have H := (RestrictionBijective.res_bij L Z hL c a (c ≫ a) rfl hr n).1
  apply H
  dsimp only
  rw [PullbackHypercohomologyAlong.res_res, PullbackHypercohomologyAlong.res_res]
  congr 1
end NearbyCycles
end
end
section
open CategoryTheory Limits AlgebraicGeometry EtaleCohomologyTheory
noncomputable section
namespace NearbyCycles
namespace SquareMapBijective
variable {Λ : Type} [CommRing Λ]
theorem act_bij_id {T : SmallScheme₂} {K' K : D Λ T} (χ : DerivedArrowOver (𝟙 T) 0 K' K) (hχ : χ.IsCartesianOfDegree) (n : ℤ) :
    Function.Bijective fun c : EtaleHypercohomology K n => χ.act c n :=
  ((DerivedArrowOver.isPush_iff_isCartesianOfDegree χ).2 hχ).acyc n n (zero_add n)
theorem cohomologyMapOfSquare_bijective_of_cartesian {X' X T : SmallScheme₂} {f : X' ⟶ X} {K' : D Λ X'} {K : D Λ X} (φ : DerivedArrowOver f 0 K' K) (hφ : φ.IsCartesianOfDegree)
    (a' : T ⟶ X') (a : T ⟶ X) (h : 𝟙 T ≫ a = a' ≫ f) (n : ℤ) :
    Function.Bijective (cohomologyMapOfSquare φ a' a (𝟙 T) h n n (zero_add n)) := by
  obtain ⟨χ, hχ⟩ := CohomologyMapOverSquare.exChi φ a' a (𝟙 T) h
  rw [CohomologyMapOverSquare.cohomologyMapOfSquare_eq φ a' a (𝟙 T) h χ hχ]
  have hc : χ.IsCartesianOfDegree := by
    refine DerivedArrowOver.IsCartesianOfDegree.of_comp h (add_zero 0) ?_ (DerivedArrowOver.cart_isCartesianOfDegree a K)
    rw [hχ]
    exact (DerivedArrowOver.cart_isCartesianOfDegree a' K').comp hφ rfl (add_zero 0)
  exact act_bij_id χ hc n
theorem exists_cartesian_factor {W X : SmallScheme₂} {e : W ⟶ X} {P₁ P₂ : D Λ W} {K : D Λ X} (c₁ : DerivedArrowOver e 0 P₁ K) (c₂ : DerivedArrowOver e 0 P₂ K)
    (h₁ : c₁.IsCartesianOfDegree) (h₂ : c₂.IsCartesianOfDegree) : ∃ δ : DerivedArrowOver (𝟙 W) 0 P₂ P₁, δ.IsCartesianOfDegree ∧ δ.comp c₁ e 0 (Category.id_comp e) = c₂ := by
  obtain ⟨δ, hδ⟩ := (h₁.bij (𝟙 W) e (Category.id_comp e) 0 0 (add_zero 0) P₂).2 c₂
  simp only at hδ
  refine ⟨δ, DerivedArrowOver.IsCartesianOfDegree.of_comp (Category.id_comp e) (add_zero 0) ?_ h₁, hδ⟩
  exact hδ ▸ h₂

theorem cohomologyMapOfSquare_bij_sub {X T : SmallScheme₂} {K J : D Λ X} {F : Set X} {ι : DerivedArrowOver (𝟙 X) 0 K J} (hs : IsSub F ι) (a : T ⟶ X)
    (ha : ∀ t, a t ∉ F) (hh : 𝟙 T ≫ a = a ≫ 𝟙 X) (n : ℤ) :
    Function.Bijective (cohomologyMapOfSquare ι a a (𝟙 T) hh n n (zero_add n)) := by
  obtain ⟨χ, hχ⟩ := CohomologyMapOverSquare.exChi ι a a (𝟙 T) hh
  rw [CohomologyMapOverSquare.cohomologyMapOfSquare_eq ι a a (𝟙 T) hh χ hχ]
  refine act_bij_id χ ?_ n
  refine DerivedArrowOver.isCartesianOfDegree_of_small χ (fun x _ => ?_)
  have e1 : (x.x ≫ 𝟙 T) ≫ a = x.x ≫ a := by simp
  refine DerivedArrowOver.IsCartesianOfDegree.of_comp (ψ := DerivedArrowOver.cartesianArrow a J) e1 (add_zero 0) ?_ (DerivedArrowOver.cart_isCartesianOfDegree a J)
  rw [DerivedArrowOver.comp_assoc (DerivedArrowOver.cartesianArrow x.x ((derivedEtalePullback Λ a).obj K)) χ (DerivedArrowOver.cartesianArrow a J) rfl hh e1 (add_zero 0) (add_zero 0) (add_zero 0), hχ,
    ← DerivedArrowOver.comp_assoc (DerivedArrowOver.cartesianArrow x.x ((derivedEtalePullback Λ a).obj K)) (DerivedArrowOver.cartesianArrow a K) ι rfl rfl (by simp) (add_zero 0) (add_zero 0)
      (add_zero 0)]
  obtain ⟨δ, hδ, hδe⟩ := exists_cartesian_factor (DerivedArrowOver.cartesianArrow (x.x ≫ a) K)
    ((DerivedArrowOver.cartesianArrow x.x ((derivedEtalePullback Λ a).obj K)).comp (DerivedArrowOver.cartesianArrow a K) (x.x ≫ a) 0 rfl (add_zero 0))
    (DerivedArrowOver.cart_isCartesianOfDegree _ _) ((DerivedArrowOver.cart_isCartesianOfDegree _ _).comp (DerivedArrowOver.cart_isCartesianOfDegree _ _) rfl (add_zero 0))
  rw [← hδe, DerivedArrowOver.comp_assoc δ (DerivedArrowOver.cartesianArrow (x.x ≫ a) K) ι (Category.id_comp _) (Category.comp_id _) (by simp)
    (add_zero 0) (add_zero 0) (add_zero 0)]
  refine hδ.comp ?_ _ _
  have hx : (x.map a).pt ∉ F := by
    exact fun h => ha x.pt h
  exact hs.2 (x.map a) hx

theorem theta_bij (hU : SquareMapLaws Λ) (hP : PieceCalculus Λ) {X P U : SmallScheme₂} [IsQuasiCompactSeparated X] (p : TruncationPiece X) [IsQuasiCompactSeparated (p.Y : SmallScheme₂)] {K : D Λ X}
    (hK : Bdd K) (a : P ⟶ X) (ha : IsProEt a) (hF : ∀ t, a t ∉ p.F) (u : U ⟶ P) (v : U ⟶ p.Y)
    (sq : IsPullback v u p.Y.ι a) (n : ℤ) :
    Function.Bijective (cohomologyMapOfSquare (p.res K) v a u sq.w.symm n n (zero_add n)) := by
  obtain ⟨b, hb⟩ := hK
  have hI : Bdd (p.inn K) := ⟨b, (hP.bdd p b hb).2.1⟩
  have e : cohomologyMapOfSquare (p.res K) v a u sq.w.symm n n (zero_add n) =
      (cohomologyMapOfSquare (derivedPushArrow p.Y.ι (p.inn K)) v a u sq.w.symm n n (zero_add n)).comp
        (cohomologyMapOfSquare (p.out K) a a (𝟙 P) (by simp) n n (zero_add n)) := by
    ext y
    exact (CohomologyMapOverSquare.cohomologyMapOfSquare_comp (Category.comp_id _) (add_zero 0) (derivedPushArrow p.Y.ι (p.inn K)) (p.out K) v a a u (𝟙 P) u
      sq.w.symm (by simp) sq.w.symm (Category.comp_id u) n n n (zero_add n) (zero_add n) (zero_add n) y).symm
  rw [e]
  exact (hU.bij _ v a u sq (bcAlong_of_isProEt p.Y.ι a ha) hI (derivedPushArrow_push _ hI) n).comp
    (cohomologyMapOfSquare_bij_sub (hP.out p K) a hF (by simp) n)
end SquareMapBijective
end NearbyCycles
end
end
section
open CategoryTheory Limits AlgebraicGeometry EtaleCohomologyTheory IsLocalRing
noncomputable section
namespace NearbyCycles
open IntegralModel₂ MiddleDegreeVanishing
namespace NearbyCyclesCartesian
variable {Λ : Type} [CommRing Λ]
theorem isCartesian_comp_of_isCartesian_comp {W X Y : SmallScheme₂} {e : W ⟶ X} {f : X ⟶ Y} {ef : W ⟶ Y} (hef : e ≫ f = ef) {P₁ P₂ : D Λ W}
    {K : D Λ X} {L : D Λ Y} (c₁ : DerivedArrowOver e 0 P₁ K) (c₂ : DerivedArrowOver e 0 P₂ K) (h₁ : c₁.IsCartesianOfDegree) (h₂ : c₂.IsCartesianOfDegree)
    (ψ : DerivedArrowOver f 0 K L) (h : (c₁.comp ψ ef 0 hef).IsCartesianOfDegree) : (c₂.comp ψ ef 0 hef).IsCartesianOfDegree := by
  obtain ⟨δ, hδ, rfl⟩ := SquareMapBijective.exists_cartesian_factor c₁ c₂ h₁ h₂
  rw [DerivedArrowOver.comp_assoc δ c₁ ψ (Category.id_comp e) hef (by simp [hef]) (add_zero 0) (add_zero 0) (add_zero 0)]
  exact hδ.comp h (by simp) (add_zero 0)
variable {O K : Type} [CommRing O] [Field K] [Algebra O K] [Trait O K]
theorem isCartesian_cart_comp_psi (hA : NearbyCycleTower.NearbyCycleProperties Λ O K) {A' A : IntegralModel₂ O K} (r : A'.M ⟶ A.M) (d : A'.G ⟶ A.G) [IsIso d]
    (w : d ≫ A.g = A'.g ≫ r) {Ω : Type} [Field Ω] (e : Sp Ω ⟶ A'.M) (y : Sp Ω ⟶ A'.G) (hy : y ≫ A'.g = e) :
    ((DerivedArrowOver.cartesianArrow e (A'.Ψ Λ)).comp (psi Λ r d w) (e ≫ r) 0).IsCartesianOfDegree := by
  subst hy
  have := (inferInstance : Trait O K).op
  have hb : ∀ B : IntegralModel₂ O K, (B.φΨ Λ).IsCartesianOfDegree := fun B => by
    have : IsOpenImmersion B.g := MorphismProperty.of_isPullback B.sq.flip inferInstance
    exact (hA.push B).isCartesianOfDegree_open (bounded_single₂ _)
  refine isCartesian_comp_of_isCartesian_comp rfl ((DerivedArrowOver.cartesianArrow y (done Λ A'.G)).comp (A'.φΨ Λ) (y ≫ A'.g) 0 rfl) _
    ((DerivedArrowOver.cart_isCartesianOfDegree _ _).comp (hb A') rfl (add_zero 0)) (DerivedArrowOver.cart_isCartesianOfDegree _ _) _ ?_
  rw [DerivedArrowOver.comp_assoc (DerivedArrowOver.cartesianArrow y (done Λ A'.G)) (A'.φΨ Λ) (psi Λ r d w) rfl rfl rfl
    (add_zero 0) (add_zero 0) (add_zero 0), hA.eq A' A r d w]
  exact (DerivedArrowOver.cart_isCartesianOfDegree _ _).comp ((DerivedArrowOver.cst_isCartesianOfDegree _).comp (hb A) w (add_zero 0)) (Category.assoc _ _ _).symm (add_zero 0)

theorem isCartesian_comp_congr_path {X Y Z : SmallScheme₂} {f : X ⟶ Y} {g : Y ⟶ Z} {K : D Λ X} {L : D Λ Y} {M : D Λ Z} (φ : DerivedArrowOver f 0 K L)
    (ψ : DerivedArrowOver g 0 L M) {fg fg' : X ⟶ Z} (e : fg = fg') (h : f ≫ g = fg) (h' : f ≫ g = fg')
    (H : (φ.comp ψ fg 0 h).IsCartesianOfDegree) : (φ.comp ψ fg' 0 h').IsCartesianOfDegree := by
  subst e; exact H
theorem isCartesian_of_isRes_univ {X : SmallScheme₂} {K P : D Λ X} {ρ : DerivedArrowOver (𝟙 X) 0 P K} (h : IsRes Set.univ ρ) : ρ.IsCartesianOfDegree :=
  DerivedArrowOver.isCartesianOfDegree_of_small ρ fun z _ => isCartesian_comp_congr_path _ _ (Category.comp_id _).symm _ _ (h.2 z trivial)
theorem genericFibre_arrow_isCartesianOfDegree (hA : NearbyCycleTower.NearbyCycleProperties Λ O K) {A' A : IntegralModel₂ O K} (r : A'.M ⟶ A.M) (d : A'.G ⟶ A.G) [IsIso d]
    (w : d ≫ A.g = A'.g ≫ r) (hsp : ∀ x, r x ∈ A.sp ↔ x ∈ A'.sp) (t' : ClosedPair A'.M) (hT : t'.T = Set.univ)
    (hT' : t'.T' = A'.sp) (hle : t'.ClosedPairMapsTo r (genericFibrePair A)) : (lo hle (psi Λ r d w)).IsCartesianOfDegree := by
  obtain ⟨ψ₁, h1, h2⟩ := lo_spec hle (psi Λ r d w)
  have hρ' : (lc t' (A'.Ψ Λ)).ρ.IsCartesianOfDegree := isCartesian_of_isRes_univ (hT ▸ (lc t' (A'.Ψ Λ)).hρ)
  have hρ : (lc (genericFibrePair A) (A.Ψ Λ)).ρ.IsCartesianOfDegree := isCartesian_of_isRes_univ (lc (genericFibrePair A) (A.Ψ Λ)).hρ
  refine DerivedArrowOver.isCartesianOfDegree_of_small _ fun z _ => ?_
  by_cases hz : z.pt ∈ A'.sp
  · refine DerivedArrowOver.isCartesianOfDegree_of_isZero3e _ ((lc t' (A'.Ψ Λ)).hι.1 z (hT' ▸ hz)) ?_
    exact (lc (genericFibrePair A) (A.Ψ Λ)).hι.1 (z.map r) ((hsp z.pt).2 hz)
  · have := (inferInstance : Trait O K).op
    have : IsOpenImmersion A'.g := MorphismProperty.of_isPullback A'.sq.flip inferInstance
    have hsub : Set.range z.x ⊆ Set.range A'.g := by
      rintro _ ⟨p, rfl⟩
      have hp : p = closedPoint z.Ω := Subsingleton.elim _ _
      subst hp
      simpa [IntegralModel₂.sp, GPt.pt] using hz
    have hy := IsOpenImmersion.lift_fac A'.g z.x hsub
    have hpsi := isCartesian_cart_comp_psi hA r d w z.x _ hy
    have hQρ : (((DerivedArrowOver.cartesianArrow z.x (lc t' (A'.Ψ Λ)).P).comp ψ₁ (z.x ≫ r) 0 rfl).comp (lc (genericFibrePair A) (A.Ψ Λ)).ρ
        (z.x ≫ r) 0 (Category.comp_id _)).IsCartesianOfDegree := by
      rw [DerivedArrowOver.comp_assoc (DerivedArrowOver.cartesianArrow z.x (lc t' (A'.Ψ Λ)).P) ψ₁ (lc (genericFibrePair A) (A.Ψ Λ)).ρ rfl (Category.comp_id r)
        (Category.comp_id _) (add_zero 0) (add_zero 0) (add_zero 0), h1,
        ← DerivedArrowOver.comp_assoc (DerivedArrowOver.cartesianArrow z.x (lc t' (A'.Ψ Λ)).P) (lc t' (A'.Ψ Λ)).ρ (psi Λ r d w) (Category.comp_id z.x)
          (Category.id_comp r) rfl (add_zero 0) (add_zero 0) (add_zero 0)]
      exact isCartesian_comp_of_isCartesian_comp rfl (DerivedArrowOver.cartesianArrow z.x (A'.Ψ Λ)) _ (DerivedArrowOver.cart_isCartesianOfDegree _ _)
        ((DerivedArrowOver.cart_isCartesianOfDegree _ _).comp hρ' (Category.comp_id _) (add_zero 0)) _ hpsi
    have hQ := DerivedArrowOver.IsCartesianOfDegree.of_comp (Category.comp_id _) (add_zero 0) hQρ hρ
    have hnr : (z.map r).pt ∉ (genericFibrePair A).T' := fun h => hz ((hsp z.pt).1 h)
    have hQι := isCartesian_comp_of_isCartesian_comp (Category.comp_id (z.x ≫ r)) (DerivedArrowOver.cartesianArrow (z.x ≫ r) (lc (genericFibrePair A) (A.Ψ Λ)).P) _
      (DerivedArrowOver.cart_isCartesianOfDegree _ _) hQ (lc (genericFibrePair A) (A.Ψ Λ)).ι ((lc (genericFibrePair A) (A.Ψ Λ)).hι.2 (z.map r) hnr)
    have hz' : z.pt ∉ t'.T' := hT' ▸ hz
    have h2' : (lc t' (A'.Ψ Λ)).ι.comp (lo hle (psi Λ r d w)) r 0 (Category.id_comp r) =
        ψ₁.comp ((lc (genericFibrePair A) (A.Ψ Λ)).ι : DerivedArrowOver (𝟙 A.M) 0 _ (LocalisedObject (genericFibrePair A) (A.Ψ Λ))) r 0 (Category.comp_id r) := h2
    refine isCartesian_comp_of_isCartesian_comp rfl ((DerivedArrowOver.cartesianArrow z.x (lc t' (A'.Ψ Λ)).P).comp (lc t' (A'.Ψ Λ)).ι z.x 0 (Category.comp_id _)) _
      ((lc t' (A'.Ψ Λ)).hι.2 z hz') (DerivedArrowOver.cart_isCartesianOfDegree _ _) _ ?_
    rw [DerivedArrowOver.comp_assoc (DerivedArrowOver.cartesianArrow z.x (lc t' (A'.Ψ Λ)).P) (lc t' (A'.Ψ Λ)).ι (lo hle (psi Λ r d w)) (Category.comp_id z.x)
      (Category.id_comp r) rfl (add_zero 0) (add_zero 0) (add_zero 0), h2']
    rw [DerivedArrowOver.comp_assoc (DerivedArrowOver.cartesianArrow z.x (lc t' (A'.Ψ Λ)).P) ψ₁ (lc (genericFibrePair A) (A.Ψ Λ)).ι rfl (Category.comp_id r)
        (Category.comp_id _) (add_zero 0) (add_zero 0) (add_zero 0)] at hQι
    exact hQι
end NearbyCyclesCartesian
end NearbyCycles
end
end
