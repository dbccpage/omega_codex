import Gln.Reciprocity.RegularWeight.PadicHodgeTheory.SemistablePeriods.Defs
import Gln.Reciprocity.RegularWeight.GaloisRepresentations.TorsionLimits.LocalStatements
section

open scoped Matrix
open PadicHodge Polynomial

namespace SemistableCompatibility
noncomputable section
variable {p : ℕ} [Fact p.Prime]
namespace T
variable (p)
def IdentL : Prop := ∀ (m m' f : ℕ) (H : Subgroup (Γ p)) (ρ : LRep p m) (ρ' : LRep p m') (R : LRep p (m + m'))
  (a : Fin (m + m' + 1) → Qp p), IsSum H ρ ρ' R → IsSemistableWithWeilDeligneFlag H f R a → (∀ i, a i ≠ 0) →
  (∀ r' N', IsWeilDeligneRepOf H ρ' r' N' → ∀ g ∈ H, Deg g 0 f → ∀ i : Fin m,
    ¬ (r' g).charpoly.IsRoot (a (Fin.castLE (by omega) i.succ) / a (Fin.castLE (by omega) i.castSucc))) →
  IsSemistableWithWeilDeligneFlag H f ρ fun i : Fin (m + 1) => a (Fin.castLE (by omega) i)
end T
def HasWeilDeligneFlag (H : Subgroup (Γ p)) (f : ℕ) {n : ℕ} (ρ : LRep p n) (m : ℕ) (a : ℕ → Qp p) : Prop :=
  ∀ r N, IsWeilDeligneRepOf H ρ r N → ∃ Y : GL (Fin n) (Qp p),
    (∀ g ∈ H, Deg g 0 0 → ∀ (i j : Fin n), (j : ℕ) < m → (Y⁻¹.val * r g * Y.val) i j = if i = j then 1 else 0) ∧
    (∀ g ∈ H, Deg g 0 f → ∀ (i j : Fin n), (j : ℕ) < m →
      ((j < i → (Y⁻¹.val * r g * Y.val) i j = 0) ∧ a j * (Y⁻¹.val * r g * Y.val) j j = a (j + 1))) ∧
    ∀ (i j : Fin n), (j : ℕ) < m → j ≤ i → (Y⁻¹.val * N * Y.val) i j = 0
namespace T
variable (p)
def PartialFlagLimitUpTo : Prop := ∀ (n m f b : ℕ) (H : Subgroup (Γ p)) (ρ : LRep p n) (ρs : ℕ → LRep p n)
  (A : ℕ → Matrix (Fin n) (Fin n) (Qp p)) (α : ℕ → Fin n → Qp p) (M : ℕ → Γ p → Multiset ℤ)
  (ψ : ℕ → ℕ → Γ p → (Qp p)ˣ) (κ : ℕ → ℕ → Qp p) (k : ℕ → ℕ → Γ p → ℤ) (a : ℕ → Qp p),
  m ≤ n → IsOpen (H : Set (Γ p)) → 0 < f → ExD H f → DeR H ρ → IsIntegralRepOn H ρ →
  (∀ t, Crys H (ρs t) ∧ IsIntegralRepOn H (ρs t)) →
  (∀ ε > (0 : ℝ), ∀ᶠ t in Filter.atTop, ∀ g ∈ H, ∀ s u, ‖(ρs t g).val s u - (ρ g).val s u‖ ≤ ε) →
  (∀ t γ, HasHT H (ρs t) γ (M t γ)) → (∀ t, EichlerShimuraIwahori.HasFrobeniusMatrix H (ρs t) f (A t)) →
  (∀ t, (A t).charpoly = ∏ l, (X - C (α t l))) → (∀ t, Function.Injective (α t)) →
  (∀ t i, i ≤ m → Crys H (ch1 (ψ t i)) ∧ ∀ γ, HasHT H (ch1 (ψ t i)) γ {k t i γ}) →
  (∀ t i, i ≤ m → EichlerShimuraIwahori.HasFrobeniusMatrix H (ch1 (ψ t i)) f (Matrix.scalar _ (κ t i))) → (∀ t i, i ≤ m → κ t i ≠ 0) →
  (∀ t i γ, i ≤ m → k t i γ ≤ lowSum (M t γ) i + b) →
  (∀ ε > (0 : ℝ), ∀ᶠ t in Filter.atTop, ∀ i ≤ m, ∀ g ∈ H, ‖((ψ t i g : (Qp p)ˣ) : Qp p) - 1‖ ≤ ε) →
  (∀ i ≤ m, a i ≠ 0) →
  (∀ i ≤ m, Filter.Tendsto (fun t => (∏ l ∈ Finset.univ.filter (fun l : Fin n => (l : ℕ) < i), α t l) / κ t i)
    Filter.atTop (nhds (a i))) →
  HasWeilDeligneFlag H f ρ m a
def IdentLm : Prop := ∀ (m m' f : ℕ) (H : Subgroup (Γ p)) (ρ : LRep p m) (ρ' : LRep p m') (R : LRep p (m + m'))
  (a : ℕ → Qp p), IsSum H ρ ρ' R → SSt H ρ → SSt H ρ' → HasWeilDeligneFlag H f R m a → (∀ i ≤ m, a i ≠ 0) →
  (∀ r' N', IsWeilDeligneRepOf H ρ' r' N' → ∀ g ∈ H, Deg g 0 f → ∀ i < m, ¬ (r' g).charpoly.IsRoot (a (i + 1) / a i)) →
  IsSemistableWithWeilDeligneFlag H f ρ fun i : Fin (m + 1) => a i
def IdFin : Prop := ∀ (E : PadicCoeffField p) [FiniteDimensional ℚ_[p] E] (H : Subgroup (Γ p)) (f m m' : ℕ) (T : Finset (Γ p))
  (π : Γ p → Qp p), PeriodModule.Big H E → Classicality.EmbeddingRepresentatives H f T π → ∃ M₀ > 0, ∀ (ρ : Γ p → Matrix (Fin m) (Fin m) (OE E))
  (ρ' : Γ p → Matrix (Fin m') (Fin m') (OE E)) (x : LRep p m) (x' : LRep p m') (A : ℕ → Qp p),
  PeriodModule.Rp H ρ → PeriodModule.Rp H ρ' → (∀ g ∈ H, (x g).val = (ρ g).map (OE E).val) → (∀ g ∈ H, (x' g).val = (ρ' g).map (OE E).val) →
  SSt H x → SSt H x' → A 0 = 1 → (∀ i ≤ m, A i ≠ 0) →
  ∃ Z : Finset ℤ, ∀ j ∉ Z, ∀ (M : ℕ) (w s : Γ p → Fin (m + m') → ℤ), M₀ ∣ M →
    (∀ δ δ', Classicality.SameFixedFieldEmbedding H δ δ' → w δ = w δ' ∧ s δ = s δ') →
    Classicality.LimPts H f T π m M (fun h => (Matrix.reindex finSumFinEquiv finSumFinEquiv
      (Matrix.fromBlocks (ρ h) 0 0 (PeriodModule.cyclotomicTwist₂ j ρ' h))).map (OE E).val) w s A →
    IsSemistableWithWeilDeligneFlag H f x fun i : Fin (m + 1) => A i
end T
end
end SemistableCompatibility
end
section

open scoped TensorProduct Matrix Kronecker
open PadicHodge PadicHodge.Z BreuilKisin

namespace SemistableCompatibility
noncomputable section
variable {p : ℕ} [Fact p.Prime]
section
variable {A : Type} [CommRing A] [Algebra ℤ_[p] A]
def IsSmoothMatrix {n n' : ℕ} (M : Matrix (Fin n) (Fin n') (BmaxPlusWithCoefficients p A)) : Prop := ∀ i j, Smooth (fun g => (mσ A g).B) (M i j)
def IsSmoothlyIsomorphicPhiN {n : ℕ} (A0 N A0' N' : Matrix (Fin n) (Fin n) (BmaxPlusWithCoefficients p A)) : Prop :=
  ∃ c : GL (Fin n) (BmaxPlusWithCoefficients p A), IsSmoothMatrix c.val ∧ c.val * A0' = A0 * c.val.map (fB A) ∧ c.val * N' = N * c.val
def reindexKroneckerOne {R : Type} [CommRing R] {n a m : ℕ} (e : Fin n × Fin a ≃ Fin m) (M : Matrix (Fin n) (Fin n) R) :
    Matrix (Fin m) (Fin m) R := Matrix.reindex e e (M ⊗ₖ (1 : Matrix (Fin a) (Fin a) R))
end
def tensorProductWeights₂ {E : PadicCoeffField p} {n n' : ℕ} (lam : Sg E → Fin n → ℕ) (lam' : Sg E → Fin n' → ℕ) : Sg E → Fin (n * n') → ℕ :=
  fun σ i => lam σ (finProdFinEquiv.symm i).1 + lam' σ (finProdFinEquiv.symm i).2
structure Eps (E : PadicCoeffField p) [FiniteDimensional ℚ_[p] E] (F : ℕ) [NeZero F] (ε : ZMod F → AinfWithCoefficients p (OE E)) : Prop where
  idem : CompleteOrthogonalIdempotents ε
  phi : ∀ ψ, (mφ p _).R (ε ψ) = ε (ψ + 1)
  pi : ∀ ψ, (mπ p _).R (ε ψ) = ε ψ
  sm : ∀ ψ, Smooth (fun g => (mσ _ g).R) (ε ψ)
  ne : ∀ ψ (a : OE E), ε ψ * aR p _ a = 0 → a = 0
  dR : ∃ cl : Sg E → ZMod F, ∀ ψ, coeffAinfToBdRPlus p _ (ε ψ) = ∑ σ, if cl σ = ψ then eS E σ else 0

namespace T
variable (p)
structure AttachedDatumLaws : Prop where
  left : ∀ (E E' : PadicCoeffField p) [FiniteDimensional ℚ_[p] E] (h : E ≤ E') (n : ℕ) (lam : Sg E → Fin n → ℕ)
    (δ : Dat lam (inc h)) N J ρ ρ', IsAttachedWithMonodromy J δ N ρ → OrbitConnected J ρ' ρ → IsAttachedWithMonodromy J δ N ρ'
  congr : ∀ (E E' : PadicCoeffField p) [FiniteDimensional ℚ_[p] E] (h : E ≤ E') (n : ℕ) (lam : Sg E → Fin n → ℕ)
    (δ δ' : Dat lam (inc h)) N J ρ, δ'.A0 = δ.A0 → δ'.γ = δ.γ → IsAttachedWithMonodromy J δ N ρ → IsAttachedWithMonodromy J δ' N ρ
  gal : ∀ (E E' : PadicCoeffField p) [FiniteDimensional ℚ_[p] E] (h : E ≤ E') (n : ℕ) (lam : Sg E → Fin n → ℕ)
    (δ : Dat lam (inc h)) N J H ρ, GalN δ N H ρ → IsAttachedWithMonodromy J δ N (toL ρ)
  ex : ∀ (E E' : PadicCoeffField p) [FiniteDimensional ℚ_[p] E] (h : E ≤ E') (n : ℕ) (lam : Sg E → Fin n → ℕ)
    (δ : Dat lam (inc h)) N J, FiniteDimensional ℚ_[p] E' → IsMon δ N → TyN J N → ∃ ρ, IsAttachedWithMonodromy J δ N ρ
  uq : ∀ (E E' : PadicCoeffField p) [FiniteDimensional ℚ_[p] E] (h : E ≤ E') (n : ℕ) (lam : Sg E → Fin n → ℕ)
    (δ : Dat lam (inc h)) N J ρ ρ', FiniteDimensional ℚ_[p] E' → TyN J N → IsAttachedWithMonodromy J δ N ρ → IsAttachedWithMonodromy J δ N ρ' →
    OrbitConnected J ρ ρ'
  fam : ∀ (E : PadicCoeffField p) [FiniteDimensional ℚ_[p] E] (n : ℕ) (lam : Sg E → Fin n → ℕ) (A : Type)
    [CommRing A] [Algebra ℤ_[p] A] (S : Dom E A) (δ : Dat lam S.o) N J (x y : S.X)
    (δx : Dat lam (inc (S.le x))) (δy : Dat lam (inc (S.le y))), IsMon δ N → TyN J N → Over (S.pt x) δ δx →
    Over (S.pt y) δ δy → ∀ ρ, IsAttachedWithMonodromy J δx (N.map (mx (S.pt x)).B) ρ → IsAttachedWithMonodromy J δy (N.map (mx (S.pt y)).B) ρ
  ext : ∀ (E E' E'' : PadicCoeffField p) [FiniteDimensional ℚ_[p] E] (h : E ≤ E') (h' : E' ≤ E'') (n : ℕ)
    (lam : Sg E → Fin n → ℕ) (δ : Dat lam (inc h)) (δ' : Dat lam (inc (h.trans h'))) N J,
    FiniteDimensional ℚ_[p] E'' → IsMon δ N → TyN J N → Over (inc h') δ δ' →
    ∀ ρ, IsAttachedWithMonodromy J δ N ρ ↔ IsAttachedWithMonodromy J δ' (N.map (mx (inc h')).B) ρ
  real : ∀ (E E' : PadicCoeffField p) [FiniteDimensional ℚ_[p] E] (h : E ≤ E') (n : ℕ) (lam : Sg E → Fin n → ℕ)
    (δ : Dat lam (inc h)) N J ρ, FiniteDimensional ℚ_[p] E' → TyN J N → IsAttachedWithMonodromy J δ N ρ →
    ∃ H, SSt H ρ ∧ TyL J H ρ ∧ IsIntegralRepOn H ρ ∧ ∀ γ : Γ p,
      HasHT H ρ γ (Finset.univ.val.map fun l => (lam ((γ⁻¹ : Γ p).toAlgHom.comp E.val) l : ℤ))
structure MonodromyTypeBasicLaws : Prop where
  map : ∀ (E : PadicCoeffField p) [FiniteDimensional ℚ_[p] E] (n : ℕ) (lam : Sg E → Fin n → ℕ) (A A' : Type) [CommRing A]
    [Algebra ℤ_[p] A] [CommRing A'] [Algebra ℤ_[p] A'] (o : OE E →ₐ[ℤ_[p]] A) (o' : OE E →ₐ[ℤ_[p]] A')
    (x : A →ₐ[ℤ_[p]] A') (δ : Dat lam o) (δ' : Dat lam o') N, δ'.A0.val = δ.A0.val.map (mx x).B → IsMon δ N →
    IsMon δ' (N.map (mx x).B)
  tymap : ∀ (n : ℕ) (A A' : Type) [CommRing A] [Algebra ℤ_[p] A] [CommRing A'] [Algebra ℤ_[p] A']
    (x : A →ₐ[ℤ_[p]] A') J (N : Matrix (Fin n) (Fin n) (BmaxPlusWithCoefficients p A)), TyN J N → TyN J (N.map (mx x).B)
  typeRank : ∀ (n : ℕ) (A : Type) [CommRing A] [Algebra ℤ_[p] A] (J J' : Matrix (Fin n) (Fin n) ℤ)
    (N : Matrix (Fin n) (Fin n) (BmaxPlusWithCoefficients p A)), IsNilpotent J → (∀ i, rkJ J i = rkJ J' i) → TyN J N → TyN J' N
  tykro : ∀ (n n' : ℕ) (A : Type) [CommRing A] [Algebra ℤ_[p] A] J J' (N : Matrix (Fin n) (Fin n) (BmaxPlusWithCoefficients p A))
    (N' : Matrix (Fin n') (Fin n') (BmaxPlusWithCoefficients p A)), TyN J N → TyN J' N' →
    TyN (reindexedKronecker₂ J 1 + reindexedKronecker₂ 1 J') (reindexedKronecker₂ N 1 + reindexedKronecker₂ 1 N')
  tycpy : ∀ (n a m : ℕ) (e : Fin n × Fin a ≃ Fin m) (A : Type) [CommRing A] [Algebra ℤ_[p] A] J
    (N : Matrix (Fin n) (Fin n) (BmaxPlusWithCoefficients p A)), TyN J N → TyN (reindexKroneckerOne e J) (reindexKroneckerOne e N)
  rkl : ∀ (n n' : ℕ) (J : Matrix (Fin n) (Fin n) ℤ) i,
    rkJ (reindexedKronecker₂ J (1 : Matrix (Fin n') (Fin n') ℤ)) i = n' * rkJ J i
  rankRightBlock : ∀ (n n' : ℕ) (J : Matrix (Fin n') (Fin n') ℤ) i,
    rkJ (reindexedKronecker₂ (1 : Matrix (Fin n) (Fin n) ℤ) J) i = n * rkJ J i
  rkc : ∀ (n a m : ℕ) (e : Fin n × Fin a ≃ Fin m) (J : Matrix (Fin n) (Fin n) ℤ) i, rkJ (reindexKroneckerOne e J) i = a * rkJ J i
  nil : ∀ (n : ℕ) (J : Matrix (Fin n) (Fin n) ℤ), IsNilpotent J ↔ ∃ i, rkJ J i = 0
structure OrbitConnectedTensorTwistLaws : Prop where
  tens : ∀ n n' J J' (H : Subgroup (Γ p)) (σ : LRep p n) (ρ ρ' : LRep p n') τ τ', SSt H σ → IsIntegralRepOn H σ →
    TyL J H σ → IsTensorOn Set.univ σ ρ τ → IsTensorOn Set.univ σ ρ' τ' → OrbitConnected J' ρ ρ' →
    OrbitConnected (reindexedKronecker₂ J 1 + reindexedKronecker₂ 1 J') τ τ'
  tyw : ∀ n J (H : Subgroup (Γ p)) (ρ : LRep p n) (c : ℤ), TyL J H ρ → TyL J H (twL c ρ)
  tw : ∀ n J (ρ ρ' : LRep p n) (c : ℤ), OrbitConnected J ρ ρ' → OrbitConnected J (twL c ρ) (twL c ρ')
def StartN : Prop := ∀ (n h : ℕ) (H : Subgroup (Γ p)) (ρ : LRep p n) J, SWt H ρ (Set.Icc 0 h) → IsIntegralRepOn H ρ →
  TyL J H ρ → ∃ (E : PadicCoeffField p) (_ : FiniteDimensional ℚ_[p] E) (lam : Sg E → Fin n → ℕ)
    (δ : Dat lam (inc (le_refl E))) (N : _), IsMon δ N ∧ TyN J N ∧ IsAttachedWithMonodromy J δ N ρ
def Reb : Prop := ∀ (E E₁ E' : PadicCoeffField p) [FiniteDimensional ℚ_[p] E] [FiniteDimensional ℚ_[p] E₁] (h : E ≤ E₁)
  (h' : E₁ ≤ E') (n : ℕ) (lam : Sg E → Fin n → ℕ) (δ : Dat lam (inc (h.trans h'))),
  FiniteDimensional ℚ_[p] E' →
  ∃ δ' : Dat (fun σ : Sg E₁ => lam (σ.comp (IntermediateField.inclusion h))) (inc h'),
    δ'.A0 = δ.A0 ∧ δ'.γ = δ.γ ∧ ∀ N J ρ, IsAttachedWithMonodromy J δ N ρ → IsAttachedWithMonodromy J δ' N ρ
structure DatumTensorProducts : Prop where
  ex : ∀ (E : PadicCoeffField p) [FiniteDimensional ℚ_[p] E] (n n' : ℕ) (lam : Sg E → Fin n → ℕ) (lam' : Sg E → Fin n' → ℕ)
    (A : Type) [CommRing A] [Algebra ℤ_[p] A] (o : OE E →ₐ[ℤ_[p]] A) (δ : Dat lam o) (δ' : Dat lam' o),
    Coef p A → ∃ d : Dat (tensorProductWeights₂ lam lam') o, d.A0.val = reindexedKronecker₂ δ.A0.val δ'.A0.val ∧ d.γ.val = reindexedKronecker₂ δ.γ.val δ'.γ.val
  mon : ∀ (E : PadicCoeffField p) [FiniteDimensional ℚ_[p] E] (n n' : ℕ) (lam : Sg E → Fin n → ℕ) (lam' : Sg E → Fin n' → ℕ)
    (A : Type) [CommRing A] [Algebra ℤ_[p] A] (o : OE E →ₐ[ℤ_[p]] A) (δ : Dat lam o) (δ' : Dat lam' o)
    (d : Dat (tensorProductWeights₂ lam lam') o) N N', d.A0.val = reindexedKronecker₂ δ.A0.val δ'.A0.val → IsMon δ N → IsMon δ' N' →
    IsMon d (reindexedKronecker₂ N 1 + reindexedKronecker₂ 1 N')
  attachedTensor₂ : ∀ (E E' : PadicCoeffField p) [FiniteDimensional ℚ_[p] E] (h : E ≤ E') (n n' : ℕ) (lam : Sg E → Fin n → ℕ)
    (lam' : Sg E → Fin n' → ℕ) (δ : Dat lam (inc h)) (δ' : Dat lam' (inc h)) (d : Dat (tensorProductWeights₂ lam lam') (inc h))
    N N' J J' ρ ρ' τ, FiniteDimensional ℚ_[p] E' → d.A0.val = reindexedKronecker₂ δ.A0.val δ'.A0.val →
    d.γ.val = reindexedKronecker₂ δ.γ.val δ'.γ.val → TyN J N → TyN J' N' → IsAttachedWithMonodromy J δ N ρ → IsAttachedWithMonodromy J' δ' N' ρ' →
    IsTensorOn Set.univ ρ ρ' τ → IsAttachedWithMonodromy (reindexedKronecker₂ J 1 + reindexedKronecker₂ 1 J') d (reindexedKronecker₂ N 1 + reindexedKronecker₂ 1 N') τ
def Move : Prop := ∀ (E E' : PadicCoeffField p) [FiniteDimensional ℚ_[p] E] (h : E ≤ E') (n : ℕ) (lam : Sg E → Fin n → ℕ)
  (δ : Dat lam (inc h)) N N' J ρ, FiniteDimensional ℚ_[p] E' → IsMon δ N' → TyN J N' →
  IsSmoothlyIsomorphicPhiN δ.A0.val N δ.A0.val N' → (IsAttachedWithMonodromy J δ N ρ ↔ IsAttachedWithMonodromy J δ N' ρ)
structure KroneckerSwaps : Prop where
  one : ∀ (A : Type) [CommRing A] [Algebra ℤ_[p] A] (n a m n' : ℕ) (e : Fin n × Fin a ≃ Fin m)
    (A₁ N₁ : Matrix (Fin n) (Fin n) (BmaxPlusWithCoefficients p A)) (AC NC : Matrix (Fin m) (Fin m) (BmaxPlusWithCoefficients p A))
    (A₃ : Matrix (Fin n') (Fin n') (BmaxPlusWithCoefficients p A)) (k : BmaxPlusWithCoefficients p A), IsSmoothlyIsomorphicPhiN AC NC (k • reindexKroneckerOne e A₁) (reindexKroneckerOne e N₁) →
    IsSmoothlyIsomorphicPhiN (reindexedKronecker₂ (reindexedKronecker₂ A₁ AC) A₃) (reindexedKronecker₂ (reindexedKronecker₂ 1 NC) 1) (reindexedKronecker₂ (reindexedKronecker₂ A₁ AC) A₃) (reindexedKronecker₂ (reindexedKronecker₂ N₁ 1) 1)
  two : ∀ (A : Type) [CommRing A] [Algebra ℤ_[p] A] (n b m n' : ℕ) (e : Fin n' × Fin b ≃ Fin m)
    (A₁ : Matrix (Fin n) (Fin n) (BmaxPlusWithCoefficients p A)) (AC NC : Matrix (Fin m) (Fin m) (BmaxPlusWithCoefficients p A))
    (A₃ N₃ : Matrix (Fin n') (Fin n') (BmaxPlusWithCoefficients p A)) (k : BmaxPlusWithCoefficients p A), IsSmoothlyIsomorphicPhiN AC NC (k • reindexKroneckerOne e A₃) (reindexKroneckerOne e N₃) →
    IsSmoothlyIsomorphicPhiN (reindexedKronecker₂ (reindexedKronecker₂ A₁ AC) A₃) (reindexedKronecker₂ (reindexedKronecker₂ 1 NC) 1) (reindexedKronecker₂ (reindexedKronecker₂ A₁ AC) A₃) (reindexedKronecker₂ 1 N₃)
def SmoothElementsInWittProduct : Prop := ∀ (E : PadicCoeffField p) [FiniteDimensional ℚ_[p] E] (S : Finset (BmaxPlusWithCoefficients p (OE E))) (F₀ : ℕ), 0 < F₀ →
  (∀ s ∈ S, Smooth (fun g => (mσ _ g).B) s) →
  ∃ (E₁ : PadicCoeffField p) (h : E ≤ E₁) (F : ℕ) (_ : NeZero F), FiniteDimensional ℚ_[p] E₁ ∧ F₀ ∣ F ∧
    ∀ (E' : PadicCoeffField p) [FiniteDimensional ℚ_[p] E'] (h' : E₁ ≤ E'), ∃ ε : ZMod F → AinfWithCoefficients p (OE E'), Eps E' F ε ∧
      ∀ s ∈ S, ∃ (k : ℕ) (a : ZMod F → OE E₁), (p : BmaxPlusWithCoefficients p (OE E')) ^ k * (mx (inc (h.trans h'))).B s =
        ∑ ψ, rB p _ (ε ψ) * aB _ (inc h' (a ψ))
def PhiNPairNormalForm : Prop := ∀ (m F : ℕ) (J : Matrix (Fin m) (Fin m) ℤ), IsNilpotent J →
  ∃ (N₀ : Matrix (Fin m) (Fin m) ℤ) (blk lev : Fin m → ℕ), (∀ i, rkJ N₀ i = rkJ J i) ∧
    (∀ i j, N₀ i j ≠ 0 → blk i = blk j ∧ lev j = lev i + 1) ∧
    ∀ (Φ : GL (Fin m) (Qp p)) (N : Matrix (Fin m) (Fin m) (Qp p)), (∀ i, (N ^ i).rank = rkJ J i) →
      N * Φ.val = (p : Qp p) ^ F • (Φ.val * N) →
      ∃ (Y : GL (Fin m) (Qp p)) (β : ℕ → (Qp p)ˣ) (c : (Qp p)ˣ) (η : Matrix (Fin m) (Fin m) (Qp p)),
        (∀ i j, ‖η i j‖ ≤ ‖(p : Qp p)‖) ∧ η * N₀.map (Int.castRingHom _) = N₀.map (Int.castRingHom _) * η ∧
        Φ.val * Y.val = Y.val * (Matrix.diagonal (fun i => (β (blk i) : Qp p) * ((p : Qp p) ^ F) ^ lev i) * (1 + η)) ∧
        N * Y.val = Y.val * ((c : Qp p) • N₀.map (Int.castRingHom _))
def ExplicitBreuilKisinFargues : Prop := ∀ (E : PadicCoeffField p) [FiniteDimensional ℚ_[p] E] (F F' : ℕ) [NeZero F] (ε : ZMod F → AinfWithCoefficients p (OE E))
  (A : Type) [CommRing A] [Algebra ℤ_[p] A] (o : OE E →ₐ[ℤ_[p]] A) (m g : ℕ) (α β : ℕ → A)
  (U : Matrix (Fin m) (Fin m) A), Eps E F ε → Coef p A → F = 2 * F' → m ≤ F' + 1 → 0 < m → 0 < g →
  (∀ i ≤ m, α i * β i = (p : A) ^ (2 * g) ∧ (p : A) ∣ α i ∧ (p : A) ∣ β i) →
  β 0 = (p : A) ^ g → α m = (p : A) ^ g → (∀ i j, (p : A) ∣ (U - 1) i j) →
  ∃ (lam : Sg E → Fin m → ℕ) (δ : Dat lam o) (a b : ZMod F → Matrix (Fin m) (Fin m) A) (k : ℕ),
    (∀ σ, Finset.univ.val.map (lam σ) = Finset.univ.val.map fun i : Fin m => i.val * (2 * g)) ∧
    δ.A0.val = ∑ ψ, rB p A ((mx o).R (ε ψ)) • (a ψ).map (aB A) ∧
    (∀ ψ, a ψ * b ψ = (p : A) ^ k • (1 : Matrix _ _ _)) ∧
    (p : A) ^ (2 * g) • (List.ofFn fun t : Fin F => a (-(t.val : ZMod F))).prod =
      (p : A) ^ ((m - 1) * (2 * g) * F') • (Matrix.diagonal (fun i : Fin m => α (i.val + 1) * β i.val) * U)
def Tri : Prop := ∀ (E : PadicCoeffField p) [FiniteDimensional ℚ_[p] E] (m : ℕ) (J : Matrix (Fin m) (Fin m) ℤ)
  (A₀ A₁ : GL (Fin m) (BmaxPlusWithCoefficients p (OE E))) (N N' : Matrix (Fin m) (Fin m) (BmaxPlusWithCoefficients p (OE E))), 0 < m → IsNilpotent J →
  IsSmoothMatrix A₀.val → IsSmoothMatrix A₁.val → IsSmoothMatrix N → IsSmoothMatrix N' →
  N * A₀.val = (p : BmaxPlusWithCoefficients p (OE E)) • (A₀.val * N.map (fB _)) →
  N' * A₁.val = (p : BmaxPlusWithCoefficients p (OE E)) • (A₁.val * N'.map (fB _)) → TyN J N → TyN J N' →
  ∃ (E' : PadicCoeffField p) (_ : FiniteDimensional ℚ_[p] E') (le : E ≤ E') (A : Type) (_ : CommRing A)
    (_ : Algebra ℤ_[p] A) (S : Dom E' A) (G₀ : ℕ), ∀ G, G₀ ≤ G → Even G →
    ∃ (lam : Sg E' → Fin m → ℕ) (δ : Dat lam S.o) (NC : Matrix (Fin m) (Fin m) (BmaxPlusWithCoefficients p A))
      (k₀ : BmaxPlusWithCoefficients p (OE (S.fld S.x0))) (k₁ : BmaxPlusWithCoefficients p (OE (S.fld S.x1))),
      (∀ σ, Finset.univ.val.map (lam σ) = Finset.univ.val.map fun i : Fin m => i.val * G) ∧
      IsMon δ NC ∧ TyN J NC ∧
      IsSmoothlyIsomorphicPhiN (δ.A0.val.map (mx (S.pt S.x0)).B) (NC.map (mx (S.pt S.x0)).B)
        (k₀ • A₀.val.map (mx (inc (le.trans (S.le S.x0)))).B) (N.map (mx (inc (le.trans (S.le S.x0)))).B) ∧
      IsSmoothlyIsomorphicPhiN (δ.A0.val.map (mx (S.pt S.x1)).B) (NC.map (mx (S.pt S.x1)).B)
        (k₁ • A₁.val.map (mx (inc (le.trans (S.le S.x1)))).B) (N'.map (mx (inc (le.trans (S.le S.x1)))).B)
end T
end
end SemistableCompatibility
end
section

open scoped Matrix Kronecker
open Matrix

namespace SemistableCompatibility
namespace KroneckerProductRank
section ring
variable {R : Type} [CommRing R] {n n' : ℕ}

theorem kro_apply_finProdFinEquiv (M : Matrix (Fin n) (Fin n) R) (M' : Matrix (Fin n') (Fin n') R) (i j : Fin (n * n')) :
    reindexedKronecker₂ M M' i j = M (finProdFinEquiv.symm i).1 (finProdFinEquiv.symm j).1 *
      M' (finProdFinEquiv.symm i).2 (finProdFinEquiv.symm j).2 := rfl

theorem kronecker_mul_kronecker₃ (A B : Matrix (Fin n) (Fin n) R) (C D : Matrix (Fin n') (Fin n') R) :
    reindexedKronecker₂ A C * reindexedKronecker₂ B D = reindexedKronecker₂ (A * B) (C * D) := by
  simp only [reindexedKronecker₂, reindex_apply, submatrix_mul_equiv, mul_kronecker_mul]

theorem kronecker_one_one : reindexedKronecker₂ (1 : Matrix (Fin n) (Fin n) R) (1 : Matrix (Fin n') (Fin n') R) = 1 := by
  simp only [reindexedKronecker₂, reindex_apply, one_kronecker_one, submatrix_one_equiv]

theorem kronecker_zero_right₂ (A : Matrix (Fin n) (Fin n) R) : reindexedKronecker₂ A (0 : Matrix (Fin n') (Fin n') R) = 0 := by
  simp only [reindexedKronecker₂, reindex_apply, kronecker_zero, submatrix_zero]; rfl

theorem kronecker_map {S : Type} [CommRing S] (f : R →+* S) (M : Matrix (Fin n) (Fin n) R)
    (M' : Matrix (Fin n') (Fin n') R) : (reindexedKronecker₂ M M').map f = reindexedKronecker₂ (M.map f) (M'.map f) := by
  ext i j; simp [kro_apply_finProdFinEquiv]

theorem kronecker_one_right_pow (A : Matrix (Fin n) (Fin n) R) (i : ℕ) :
    reindexedKronecker₂ A (1 : Matrix (Fin n') (Fin n') R) ^ i = reindexedKronecker₂ (A ^ i) 1 := by
  induction i with
  | zero => simp [kronecker_one_one]
  | succ i ih => rw [pow_succ, ih, kronecker_mul_kronecker₃, mul_one, pow_succ]

theorem kronecker_one_left_pow (A : Matrix (Fin n') (Fin n') R) (i : ℕ) :
    reindexedKronecker₂ (1 : Matrix (Fin n) (Fin n) R) A ^ i = reindexedKronecker₂ 1 (A ^ i) := by
  induction i with
  | zero => simp [kronecker_one_one]
  | succ i ih => rw [pow_succ, ih, kronecker_mul_kronecker₃, mul_one, pow_succ]

def kroneckerUnit (a : GL (Fin n) R) (b : GL (Fin n') R) : GL (Fin (n * n')) R :=
  ⟨reindexedKronecker₂ a.val b.val, reindexedKronecker₂ a⁻¹.val b⁻¹.val, by rw [kronecker_mul_kronecker₃, Units.mul_inv, Units.mul_inv, kronecker_one_one],
    by rw [kronecker_mul_kronecker₃, Units.inv_mul, Units.inv_mul, kronecker_one_one]⟩

theorem kroU_val_eq_kro (a : GL (Fin n) R) (b : GL (Fin n') R) : (kroneckerUnit a b).val = reindexedKronecker₂ a.val b.val := rfl

theorem kroU_inv_val (a : GL (Fin n) R) (b : GL (Fin n') R) : (kroneckerUnit a b)⁻¹.val = reindexedKronecker₂ a⁻¹.val b⁻¹.val := rfl
end ring

section field
variable {F : Type} [Field F] [DecidableEq F] {n a : ℕ}

omit [DecidableEq F] in
theorem card_fst (P : Fin n → Prop) [DecidablePred P] :
    Fintype.card {x : Fin n × Fin a // P x.1} = a * Fintype.card {i // P i} := by
  rw [Fintype.card_congr (⟨fun x => (⟨x.1.1, x.2⟩, x.1.2), fun y => ⟨(y.1.1, y.2), y.1.2⟩,
    fun _ => rfl, fun _ => rfl⟩ : {x : Fin n × Fin a // P x.1} ≃ {i // P i} × Fin a),
    Fintype.card_prod, Fintype.card_fin, mul_comm]

omit [DecidableEq F] in
theorem card_snd (P : Fin n → Prop) [DecidablePred P] :
    Fintype.card {x : Fin a × Fin n // P x.2} = a * Fintype.card {i // P i} := by
  rw [Fintype.card_congr (⟨fun x => (x.1.1, ⟨x.1.2, x.2⟩), fun y => ⟨(y.1, y.2.1), y.2.2⟩,
    fun _ => rfl, fun _ => rfl⟩ : {x : Fin a × Fin n // P x.2} ≃ Fin a × {i // P i}),
    Fintype.card_prod, Fintype.card_fin]

omit [DecidableEq F] in
theorem diag_form (M : Matrix (Fin n) (Fin n) F) : ∃ (V U : Matrix (Fin n) (Fin n) F) (d : Fin n → F),
    IsUnit V.det ∧ IsUnit U.det ∧ V * M * U = diagonal d := by
  obtain ⟨V, U, e, hV, hU, h⟩ := exists_rank_normal_form M
  rw [← diagonal_one, ← diagonal_zero, fromBlocks_diagonal, submatrix_diagonal_equiv] at h
  exact ⟨V, U, _, (isUnit_iff_isUnit_det _).1 hV, (isUnit_iff_isUnit_det _).1 hU, h⟩

theorem rank_kron_one (M : Matrix (Fin n) (Fin n) F) :
    (M ⊗ₖ (1 : Matrix (Fin a) (Fin a) F)).rank = a * M.rank := by
  obtain ⟨V, U, d, hV, hU, h⟩ := diag_form M
  have e1 : M.rank = (diagonal d).rank := by
    rw [← h, rank_mul_eq_left_of_isUnit_det _ _ hU, rank_mul_eq_right_of_isUnit_det _ _ hV]
  have k1 : IsUnit (V ⊗ₖ (1 : Matrix (Fin a) (Fin a) F)).det := by
    rw [det_kronecker, det_one, one_pow, mul_one]; exact hV.pow _
  have k2 : IsUnit (U ⊗ₖ (1 : Matrix (Fin a) (Fin a) F)).det := by
    rw [det_kronecker, det_one, one_pow, mul_one]; exact hU.pow _
  have e2 : (V ⊗ₖ (1 : Matrix (Fin a) (Fin a) F)) * (M ⊗ₖ 1) * (U ⊗ₖ 1) = diagonal d ⊗ₖ diagonal 1 := by
    rw [← mul_kronecker_mul, ← mul_kronecker_mul, h, mul_one, mul_one]; rfl
  have e3 := congrArg Matrix.rank e2
  rw [rank_mul_eq_left_of_isUnit_det _ _ k2, rank_mul_eq_right_of_isUnit_det _ _ k1,
    diagonal_kronecker_diagonal, rank_diagonal] at e3
  rw [e3, e1, rank_diagonal]
  convert card_fst (a := a) (fun i => d i ≠ 0) using 3; simp

theorem rank_one_kron (M : Matrix (Fin n) (Fin n) F) :
    ((1 : Matrix (Fin a) (Fin a) F) ⊗ₖ M).rank = a * M.rank := by
  obtain ⟨V, U, d, hV, hU, h⟩ := diag_form M
  have e1 : M.rank = (diagonal d).rank := by
    rw [← h, rank_mul_eq_left_of_isUnit_det _ _ hU, rank_mul_eq_right_of_isUnit_det _ _ hV]
  have k1 : IsUnit ((1 : Matrix (Fin a) (Fin a) F) ⊗ₖ V).det := by
    rw [det_kronecker, det_one, one_pow, one_mul]; exact hV.pow _
  have k2 : IsUnit ((1 : Matrix (Fin a) (Fin a) F) ⊗ₖ U).det := by
    rw [det_kronecker, det_one, one_pow, one_mul]; exact hU.pow _
  have e2 : ((1 : Matrix (Fin a) (Fin a) F) ⊗ₖ V) * (1 ⊗ₖ M) * (1 ⊗ₖ U) = diagonal 1 ⊗ₖ diagonal d := by
    rw [← mul_kronecker_mul, ← mul_kronecker_mul, h, mul_one, mul_one]; rfl
  have e3 := congrArg Matrix.rank e2
  rw [rank_mul_eq_left_of_isUnit_det _ _ k2, rank_mul_eq_right_of_isUnit_det _ _ k1,
    diagonal_kronecker_diagonal, rank_diagonal] at e3
  rw [e3, e1, rank_diagonal]
  convert card_snd (a := a) (fun i => d i ≠ 0) using 3; simp
end field
end KroneckerProductRank
end SemistableCompatibility
end
section

open scoped Matrix
open PadicHodge

namespace SemistableCompatibility
namespace RestrictedTypeWeight
noncomputable section
variable {p : ℕ} [Fact p.Prime] {n : ℕ}

theorem res1 (hL : PadicHodge.T.HodgeTateDeRhamProperties p) {H H' : Subgroup (Γ p)} {ρ ρ' : LRep p n} (X : GL (Fin n) (Qp p))
    (ho : IsOpen (H' : Set (Γ p))) (hle : H' ≤ H) (e : ∀ g ∈ H', ρ' g = X * ρ g * X⁻¹) :
    (SSt H ρ → SSt H' ρ') ∧ (DeR H ρ → DeR H' ρ') ∧ (∀ J, TyL J H ρ → TyL J H' ρ') ∧
    (IsHodgeTateLocal H ρ → IsHodgeTateLocal H' ρ' ∧ ∀ γ M, HasHT H ρ γ M ↔ HasHT H' ρ' γ M) := by
  have R := hL.res n H H' ρ ρ' X 1 ho (by simpa using fun g hg => hle hg) (by simpa using e)
  refine ⟨R.2.1, R.2.2.1, fun J ⟨r, hr⟩ => ⟨_, R.2.2.2.2 r _ hr⟩, fun h => ⟨(R.2.2.2.1 h).1, fun γ M => ?_⟩⟩
  simpa using (R.2.2.2.1 h).2 γ M

theorem localConditions_restrict_subgroup (hL : PadicHodge.T.HodgeTateDeRhamProperties p) {H H' : Subgroup (Γ p)} {ρ : LRep p n}
    (ho : IsOpen (H' : Set (Γ p))) (hle : H' ≤ H) :
    (SSt H ρ → SSt H' ρ) ∧ (DeR H ρ → DeR H' ρ) ∧ (∀ J, TyL J H ρ → TyL J H' ρ) ∧
    (IsHodgeTateLocal H ρ → IsHodgeTateLocal H' ρ ∧ ∀ γ M, HasHT H ρ γ M ↔ HasHT H' ρ γ M) :=
  res1 hL 1 ho hle fun g _ => by simp

theorem isHodgeTateLocal_of_semistable (hL : PadicHodge.T.HodgeTateDeRhamProperties p) (hN : T.SemistableRepLaws p) {H : Subgroup (Γ p)} {ρ : LRep p n} (h : SSt H ρ) :
    IsHodgeTateLocal H ρ := hL.hodgeTateOfDeRham _ _ _ (hN.dR _ _ _ h)

theorem ht_iff {H : Subgroup (Γ p)} {a b : LRep p n} {γ : Γ p} {M₀ : Multiset ℤ} (ha : HasHT H a γ M₀)
    (hb : HasHT H b γ M₀) (M : Multiset ℤ) : HasHT H a γ M ↔ HasHT H b γ M :=
  ⟨fun h i => (h i).trans ((ha i).symm.trans (hb i)), fun h i => (h i).trans ((hb i).symm.trans (ha i))⟩

theorem int_of_near {A : Matrix (Fin n) (Fin n) (Qp p)} {i j : Fin n} (h : ‖(A - 1) i j‖ ≤ ‖(p : Qp p)‖) :
    ‖A i j‖ ≤ 1 := by
  have e : A i j = (A - 1) i j + (1 : Matrix (Fin n) (Fin n) (Qp p)) i j := by simp
  rw [e]
  refine (IsUltrametricDist.norm_add_le_max _ _).trans (max_le (h.trans (IsUltrametricDist.norm_natCast_le_one _ _)) ?_)
  rw [Matrix.one_apply]; split_ifs <;> simp

theorem symm (hL : PadicHodge.T.HodgeTateDeRhamProperties p) {J : Matrix (Fin n) (Fin n) ℤ} {ρ ρ' : LRep p n} (h : OrbitConnected J ρ ρ') :
    OrbitConnected J ρ' ρ := by
  induction h with
  | refl => exact .refl
  | tail _ h ih =>
  refine .head ?_ ih
  rcases h with (⟨H, X, h1, h0, h2, h3, h4⟩ | ⟨H, X, 𝒜, r, M, x, y, h1, h2, h3, h4, h5, h6, h7, h8⟩)
  · have R := res1 hL X h1.1.1 le_rfl h4
    exact .inl ⟨H, X⁻¹, R.1 h1, R.2.2.1 _ h0, h3, h2, fun g hg => by rw [h4 g hg]; group⟩
  · exact .inr ⟨H, X, 𝒜, r, M, y, x, h1, h2, h3, h4, h5, h6, h8, h7⟩

theorem semistable_and_type_zero_of_crystalline (hN : T.SemistableRepLaws p) (hW : PadicHodge.T.WeilDeligneProperties p) (hD : T.WeilDeligneLaws p) {H : Subgroup (Γ p)} {ρ : LRep p n}
    (h : Crys H ρ) : SSt H ρ ∧ TyL 0 H ρ := by
  have s := hN.cris n H ρ h
  obtain ⟨r, J, hr⟩ := hD.ex n H H ρ h.1 le_rfl s
  have e : J.map (Int.castRingHom (Qp p)) = 0 := (hW.cris n H ρ r _ hr).1.1 ⟨H, le_rfl, h⟩
  refine ⟨s, r, ?_⟩
  rw [Matrix.map_zero _ (map_zero _)]
  rwa [e] at hr

theorem cris (hN : T.SemistableRepLaws p) (hW : PadicHodge.T.WeilDeligneProperties p) (hD : T.WeilDeligneLaws p) {ρ ρ' : LRep p n} (h : Rel ρ ρ') :
    OrbitConnected 0 ρ ρ' := by
  induction h with
  | refl => exact .refl
  | tail _ h ih =>
  refine ih.tail ?_
  rcases h with (⟨H, X, h1, h2, h3, h4⟩ | ⟨H, X, 𝒜, r, M, x, y, h1, h2, h3, h4, h5, h6, h7, h8⟩)
  · obtain ⟨s, t⟩ := semistable_and_type_zero_of_crystalline hN hW hD h1
    exact .inl ⟨H, X, s, t, h2, h3, h4⟩
  · exact .inr ⟨H, X, 𝒜, r, M, x, y, h1, h2, h3, h4, h5, fun z => ⟨(semistable_and_type_zero_of_crystalline hN hW hD (h6 z).1).1,
      (semistable_and_type_zero_of_crystalline hN hW hD (h6 z).1).2, (h6 z).2.1, (h6 z).2.2⟩, h7, h8⟩

theorem monodromyType_congr_of_rank_eq (hD : T.WeilDeligneLaws p) {J J' : Matrix (Fin n) (Fin n) ℤ} (hJ : IsNilpotent J)
    (hr : ∀ i, rkJ J i = rkJ J' i) {H : Subgroup (Γ p)} {ρ : LRep p n} (h : TyL J H ρ) : TyL J' H ρ := by
  obtain ⟨r, hr0⟩ := h
  have j := hD.jordanForm (Qp p) n (J.map (Int.castRingHom _)) (J'.map (Int.castRingHom _))
    (hJ.map (RingHom.mapMatrix (Int.castRingHom (Qp p))))
  obtain ⟨Y, hY⟩ := j.2.1 fun i => by rw [(j.2.2 J).2 i, (j.2.2 J').2 i, hr]
  have := hD.conj n H ρ r _ Y⁻¹ hr0
  have key : (Y⁻¹⁻¹ : GL (Fin n) (Qp p)).val * J.map (Int.castRingHom (Qp p)) * (Y⁻¹ : GL (Fin n) (Qp p)).val =
      J'.map (Int.castRingHom (Qp p)) := by
    rw [inv_inv, ← hY]
    simp [Matrix.mul_assoc]
  rw [key] at this
  exact ⟨_, this⟩

theorem relTy (hD : T.WeilDeligneLaws p) {J J' : Matrix (Fin n) (Fin n) ℤ} {ρ ρ' : LRep p n} (hJ : IsNilpotent J)
    (hr : ∀ i, rkJ J i = rkJ J' i) (h : OrbitConnected J ρ ρ') : OrbitConnected J' ρ ρ' := by
  induction h with
  | refl => exact .refl
  | tail _ h ih =>
  refine ih.tail ?_
  rcases h with (⟨H, X, h1, h0, h2, h3, h4⟩ | ⟨H, X, 𝒜, r, M, x, y, h1, h2, h3, h4, h5, h6, h7, h8⟩)
  · exact .inl ⟨H, X, h1, monodromyType_congr_of_rank_eq hD hJ hr h0, h2, h3, h4⟩
  · exact .inr ⟨H, X, 𝒜, r, M, x, y, h1, h2, h3, h4, h5, fun z => ⟨(h6 z).1, monodromyType_congr_of_rank_eq hD hJ hr (h6 z).2.1,
      (h6 z).2.2⟩, h7, h8⟩

theorem relWt (hL : PadicHodge.T.HodgeTateDeRhamProperties p) (hN : T.SemistableRepLaws p) {J : Matrix (Fin n) (Fin n) ℤ} {ρ ρ' : LRep p n}
    {H : Subgroup (Γ p)} (s : SSt H ρ) (t : TyL J H ρ) (i : IsIntegralRepOn H ρ) (h : OrbitConnected J ρ ρ') :
    ∃ H' ≤ H, SSt H' ρ' ∧ TyL J H' ρ' ∧ IsIntegralRepOn H' ρ' ∧ ∀ γ M, HasHT H' ρ γ M ↔ HasHT H' ρ' γ M := by
  induction h with
  | refl => exact ⟨H, le_rfl, s, t, i, fun _ _ => Iff.rfl⟩
  | @tail b c _ h ih =>
  obtain ⟨H', le, s', t', i', w⟩ := ih
  have hρ : IsHodgeTateLocal H' ρ := isHodgeTateLocal_of_semistable hL hN ((localConditions_restrict_subgroup hL s'.1.1 le).1 s)
  rcases h with (⟨H₀, X, h1, h0, h2, h3, h4⟩ | ⟨H₀, X, 𝒜, r, M₀, x, y, h1, h2, h3, h4, h5, h6, rfl, rfl⟩)
  · have ho : IsOpen ((H' ⊓ H₀ : Subgroup (Γ p)) : Set (Γ p)) := s'.1.1.inter h1.1.1
    have R := res1 hL X ho inf_le_left fun g hg => h4 g hg.2
    have R2 := localConditions_restrict_subgroup (ρ := ρ) hL ho inf_le_left
    refine ⟨H' ⊓ H₀, inf_le_left.trans le, R.1 s', R.2.2.1 _ t', fun g hg => h3 g hg.2, fun γ M => ?_⟩
    rw [← (R2.2.2.2 hρ).2, w, (R.2.2.2 (isHodgeTateLocal_of_semistable hL hN s')).2]
  · have ho : IsOpen ((H' ⊓ H₀ : Subgroup (Γ p)) : Set (Γ p)) := s'.1.1.inter (h6 x).1.1.1
    have R := localConditions_restrict_subgroup (ρ := r x) hL ho inf_le_left
    have Rx := localConditions_restrict_subgroup (ρ := r x) hL ho inf_le_right
    have Ry := localConditions_restrict_subgroup (ρ := r y) hL ho inf_le_right
    have R2 := localConditions_restrict_subgroup (ρ := ρ) hL ho inf_le_left
    refine ⟨H' ⊓ H₀, inf_le_left.trans le, Ry.1 (h6 y).1, Ry.2.2.1 _ (h6 y).2.1,
      fun g hg i j => int_of_near (h4 y g hg.2 i j), fun γ M => ?_⟩
    have ex := (Rx.2.2.2 (isHodgeTateLocal_of_semistable hL hN (h6 x).1)).2 γ _ |>.1 ((h6 x).2.2.2 γ)
    have ey := (Ry.2.2.2 (isHodgeTateLocal_of_semistable hL hN (h6 y).1)).2 γ _ |>.1 ((h6 y).2.2.2 γ)
    rw [← (R2.2.2.2 hρ).2, w, (R.2.2.2 (isHodgeTateLocal_of_semistable hL hN s')).2]
    exact ht_iff ex ey M
end
end RestrictedTypeWeight
end SemistableCompatibility
end
section

open scoped Matrix Kronecker Topology
open PadicHodge

namespace SemistableCompatibility
namespace TensorRepresentationFamily
noncomputable section
variable {p : ℕ} [Fact p.Prime] {n n' : ℕ}
open KroneckerProductRank RestrictedTypeWeight

def tensorRepRight (ρ : LRep p n) (σ : LRep p n') : LRep p (n * n') := fun g => kroneckerUnit (ρ g) (σ g)

theorem tR_val (ρ : LRep p n) (σ : LRep p n') (g : Γ p) : (tensorRepRight ρ σ g).val = reindexedKronecker₂ (ρ g).val (σ g).val := rfl

theorem eq_tR {ρ : LRep p n} {σ : LRep p n'} {τ : LRep p (n * n')} (h : IsTensorOn Set.univ ρ σ τ) : τ = tensorRepRight ρ σ :=
  funext fun g => Units.ext (h g trivial)

theorem map_J2 {R : Type} [CommRing R] (J : Matrix (Fin n) (Fin n) ℤ) (J' : Matrix (Fin n') (Fin n') ℤ) :
    (reindexedKronecker₂ J 1 + reindexedKronecker₂ 1 J').map (Int.castRingHom R) =
      reindexedKronecker₂ (J.map (Int.castRingHom R)) 1 + reindexedKronecker₂ 1 (J'.map (Int.castRingHom R)) := by
  rw [Matrix.map_add _ (map_add _), kronecker_map, kronecker_map, Matrix.map_one _ (map_zero _) (map_one _),
    Matrix.map_one _ (map_zero _) (map_one _)]

theorem one_apply_le {m : ℕ} (a b : Fin m) : ‖(1 : Matrix (Fin m) (Fin m) (Qp p)) a b‖ ≤ 1 := by
  rw [Matrix.one_apply]; split_ifs <;> simp

theorem kronecker_sub_one_apply (A : Matrix (Fin n) (Fin n) (Qp p)) (B : Matrix (Fin n') (Fin n') (Qp p)) (i j : Fin (n * n')) :
    (reindexedKronecker₂ A B - 1) i j = (A - 1) (finProdFinEquiv.symm i).1 (finProdFinEquiv.symm j).1 *
        B (finProdFinEquiv.symm i).2 (finProdFinEquiv.symm j).2 +
      (1 : Matrix (Fin n) (Fin n) (Qp p)) (finProdFinEquiv.symm i).1 (finProdFinEquiv.symm j).1 *
        (B - 1) (finProdFinEquiv.symm i).2 (finProdFinEquiv.symm j).2 := by
  have e : (1 : Matrix (Fin (n * n')) (Fin (n * n')) (Qp p)) i j = reindexedKronecker₂ 1 1 i j := by rw [kronecker_one_one]
  rw [Matrix.sub_apply, e, kro_apply_finProdFinEquiv, kro_apply_finProdFinEquiv, Matrix.sub_apply, Matrix.sub_apply]; ring

theorem norm_kro_sub_one_le {A : Matrix (Fin n) (Fin n) (Qp p)} {B : Matrix (Fin n') (Fin n') (Qp p)} {ε : ℝ}
    (hA : ∀ a b, ‖(A - 1) a b‖ ≤ ε) (hB : ∀ a b, ‖B a b‖ ≤ 1) (hB1 : ∀ a b, ‖(B - 1) a b‖ ≤ ε)
    (i j : Fin (n * n')) : ‖(reindexedKronecker₂ A B - 1) i j‖ ≤ ε := by
  have hε : 0 ≤ ε := (norm_nonneg _).trans (hA (finProdFinEquiv.symm i).1 (finProdFinEquiv.symm j).1)
  rw [kronecker_sub_one_apply]
  refine (IsUltrametricDist.norm_add_le_max _ _).trans (max_le ?_ ?_) <;> rw [norm_mul]
  · simpa using mul_le_mul (hA _ _) (hB _ _) (norm_nonneg _) hε
  · simpa using mul_le_mul (one_apply_le (p := p) _ _) (hB1 _ _) (norm_nonneg _) zero_le_one

theorem norm_kro_le_one {A : Matrix (Fin n) (Fin n) (Qp p)} {B : Matrix (Fin n') (Fin n') (Qp p)}
    (hA : ∀ a b, ‖A a b‖ ≤ 1) (hB : ∀ a b, ‖B a b‖ ≤ 1) (i j : Fin (n * n')) : ‖reindexedKronecker₂ A B i j‖ ≤ 1 := by
  rw [kro_apply_finProdFinEquiv, norm_mul]; exact mul_le_one₀ (hA _ _) (norm_nonneg _) (hB _ _)

theorem coe_mul_smul (a b : Qp p) : (((a * b : Qp p)) : ℂ_[p]) = b • (a : ℂ_[p]) := by
  rw [Algebra.smul_def, UniformSpace.Completion.algebraMap_def, UniformSpace.Completion.coe_mul, mul_comm]; rfl

theorem near_one {H : Subgroup (Γ p)} {σ : LRep p n} (h : IsRepL H σ) (ε : ℝ) (hε : 0 < ε) :
    ∃ U : Subgroup (Γ p), IsOpen (U : Set (Γ p)) ∧ ∀ g ∈ U, g ∈ H → ∀ i j, ‖((σ g).val - 1) i j‖ ≤ ε := by
  have h1 : σ 1 = 1 := by
    have := h.2.1 1 H.one_mem 1 H.one_mem
    rw [one_mul] at this
    exact mul_eq_left.1 this.symm
  have hc : ContinuousAt (fun g => (σ g).val) 1 := h.2.2.continuousAt (h.1.mem_nhds H.one_mem)
  have ev : ∀ᶠ g in 𝓝 (1 : Γ p), ∀ i j, ‖((σ g).val - 1) i j‖ ≤ ε := by
    refine Filter.eventually_all.2 fun i => Filter.eventually_all.2 fun j => ?_
    have t := ((continuous_id.matrix_elem i j).tendsto _).comp hc
    rw [Function.comp_def] at t
    filter_upwards [Metric.tendsto_nhds.1 t ε hε] with g hg
    rw [h1, dist_eq_norm] at hg
    exact (le_of_lt (by simpa using hg))
  obtain ⟨K, hK, h3⟩ := (krullTopology_mem_nhds_one_iff _ _ _).1 ev
  exact ⟨K.fixingSubgroup, K.fixingSubgroup_isOpen, fun g hg _ => h3 hg⟩

theorem semistable_and_type_tensorRepRight (hL : PadicHodge.T.HodgeTateDeRhamProperties p) (hN : T.SemistableRepLaws p) (hD : T.WeilDeligneLaws p) {J : Matrix (Fin n) (Fin n) ℤ}
    {J' : Matrix (Fin n') (Fin n') ℤ} {K H : Subgroup (Γ p)} (ho : IsOpen (K : Set (Γ p))) (le : K ≤ H)
    {σ : LRep p n'} (s : SSt H σ) (tσ : TyL J' H σ) {a : LRep p n} (sa : SSt K a) (ta : TyL J K a) :
    SSt K (tensorRepRight a σ) ∧ TyL (reindexedKronecker₂ J 1 + reindexedKronecker₂ 1 J') K (tensorRepRight a σ) := by
  have sK := (localConditions_restrict_subgroup hL ho le).1 s
  obtain ⟨r, hr⟩ := ta
  obtain ⟨r', hr'⟩ := (localConditions_restrict_subgroup hL ho le).2.2.1 _ tσ
  refine ⟨hN.tens n n' K a σ _ (fun g _ => rfl) sa sK, fun g => reindexedKronecker₂ (r g) (r' g), ?_⟩
  rw [map_J2]
  exact hD.tens n n' K a σ _ r _ r' _ (fun g _ => rfl) hr hr'

theorem conj_r (hL : PadicHodge.T.HodgeTateDeRhamProperties p) (hN : T.SemistableRepLaws p) (hD : T.WeilDeligneLaws p) {J : Matrix (Fin n) (Fin n) ℤ}
    {J' : Matrix (Fin n') (Fin n') ℤ} {H : Subgroup (Γ p)} {σ : LRep p n'} (s : SSt H σ) (iσ : IsIntegralRepOn H σ)
    (tσ : TyL J' H σ) {a b : LRep p n} (h : AreLatticesInSemistableOfType J a b) :
    AreLatticesInSemistableOfType (reindexedKronecker₂ J 1 + reindexedKronecker₂ 1 J') (tensorRepRight a σ) (tensorRepRight b σ) := by
  obtain ⟨H₀, Y, h1, h0, h2, h3, h4⟩ := h
  have ho : IsOpen ((H₀ ⊓ H : Subgroup (Γ p)) : Set (Γ p)) := h1.1.1.inter s.1.1
  have R := localConditions_restrict_subgroup (ρ := a) hL ho inf_le_left
  obtain ⟨s1, t1⟩ := semistable_and_type_tensorRepRight hL hN hD ho inf_le_right s tσ (R.1 h1) (R.2.2.1 _ h0)
  refine ⟨H₀ ⊓ H, kroneckerUnit Y 1, s1, t1, fun g hg i j => norm_kro_le_one (h2 g hg.1) (iσ g hg.2) i j,
    fun g hg i j => norm_kro_le_one (h3 g hg.1) (iσ g hg.2) i j, fun g hg => Units.ext ?_⟩
  simp only [tR_val, Units.val_mul, kroU_val_eq_kro, kroU_inv_val, h4 g hg.1, kronecker_mul_kronecker₃, inv_one, Units.val_one,
    Matrix.mul_one, Matrix.one_mul]

theorem fam_r (hL : PadicHodge.T.HodgeTateDeRhamProperties p) (hN : T.SemistableRepLaws p) (hD : T.WeilDeligneLaws p) {J : Matrix (Fin n) (Fin n) ℤ}
    {J' : Matrix (Fin n') (Fin n') ℤ} {H : Subgroup (Γ p)} {σ : LRep p n'} (s : SSt H σ) (iσ : IsIntegralRepOn H σ)
    (tσ : TyL J' H σ) {a b : LRep p n} (h : AreInIrreducibleFamilyOfType J a b) :
    AreInIrreducibleFamilyOfType (reindexedKronecker₂ J 1 + reindexedKronecker₂ 1 J') (tensorRepRight a σ) (tensorRepRight b σ) := by
  obtain ⟨H₀, X, 𝒜, r, M, x, y, h1, h2, h3, h4, h5, h6, h7, h8⟩ := h
  have hp : (0 : ℝ) < ‖(p : Qp p)‖ := norm_pos_iff.2 (by exact_mod_cast (Fact.out : p.Prime).ne_zero)
  obtain ⟨U, u1, u2⟩ := near_one s.1 _ hp
  have ho : IsOpen ((H₀ ⊓ H ⊓ U : Subgroup (Γ p)) : Set (Γ p)) := ((h6 x).1.1.1.inter s.1.1).inter u1
  have kH₀ : H₀ ⊓ H ⊓ U ≤ H₀ := inf_le_left.trans inf_le_left
  have kH : H₀ ⊓ H ⊓ U ≤ H := inf_le_left.trans inf_le_right
  have sK := (localConditions_restrict_subgroup hL ho kH).1 s
  choose Mσ _ hMσ using (isHodgeTateLocal_of_semistable hL hN sK).2
  refine ⟨H₀ ⊓ H ⊓ U, X, 𝒜, fun z => tensorRepRight (r z) σ, fun γ => (M γ).bind fun c => (Mσ γ).map (c + ·), x, y,
    h1, h2, fun g hg i j => ?_, fun z g hg i j => ?_, fun ε hε => ?_, fun z => ?_,
    congrArg (fun w => tensorRepRight w σ) h7, congrArg (fun w => tensorRepRight w σ) h8⟩
  · convert 𝒜.smul_mem (h3 g (kH₀ hg) (finProdFinEquiv.symm i).1 (finProdFinEquiv.symm j).1)
      ((σ g).val (finProdFinEquiv.symm i).2 (finProdFinEquiv.symm j).2) using 1
    funext z
    rw [Pi.smul_apply, ← coe_mul_smul]; rfl
  · exact norm_kro_sub_one_le (h4 z g (kH₀ hg)) (iσ g (kH hg)) (u2 g hg.2 (kH hg)) i j
  · obtain ⟨V, v1, v2⟩ := h5 ε hε
    obtain ⟨V', w1, w2⟩ := near_one s.1 ε hε
    exact ⟨V ⊓ V', v1.inter w1, fun g hg hgK z i j =>
      norm_kro_sub_one_le (v2 g hg.1 (kH₀ hgK) z) (iσ g (kH hgK)) (w2 g hg.2 (kH hgK)) i j⟩
  · have Rz := localConditions_restrict_subgroup (ρ := r z) hL ho kH₀
    obtain ⟨s1, t1⟩ := semistable_and_type_tensorRepRight hL hN hD ho kH s tσ (Rz.1 (h6 z).1) (Rz.2.2.1 _ (h6 z).2.1)
    have hz := isHodgeTateLocal_of_semistable hL hN (Rz.1 (h6 z).1)
    refine ⟨s1, t1, hN.dR _ _ _ s1, fun γ => ?_⟩
    exact ((hL.tens n n' _ (r z) σ _ (fun g _ => rfl)).2.2 hz (isHodgeTateLocal_of_semistable hL hN sK)).2 γ _ _
      ((Rz.2.2.2 (isHodgeTateLocal_of_semistable hL hN (h6 z).1)).2 γ _ |>.1 ((h6 z).2.2.2 γ)) (hMσ γ)

theorem tens (hL : PadicHodge.T.HodgeTateDeRhamProperties p) (hN : T.SemistableRepLaws p) (hD : T.WeilDeligneLaws p) {J : Matrix (Fin n) (Fin n) ℤ}
    {J' : Matrix (Fin n') (Fin n') ℤ} {H : Subgroup (Γ p)} {ρ ρ' : LRep p n} {σ : LRep p n'}
    {τ τ' : LRep p (n * n')} (s : SSt H σ) (iσ : IsIntegralRepOn H σ) (tσ : TyL J' H σ) (e : IsTensorOn Set.univ ρ σ τ)
    (e' : IsTensorOn Set.univ ρ' σ τ') (h : OrbitConnected J ρ ρ') : OrbitConnected (reindexedKronecker₂ J 1 + reindexedKronecker₂ 1 J') τ τ' := by
  rw [eq_tR e, eq_tR e']
  clear e e'
  induction h with
  | refl => exact .refl
  | tail _ h ih =>
    exact ih.tail (h.elim (fun h => .inl (conj_r hL hN hD s iσ tσ h)) fun h => .inr (fam_r hL hN hD s iσ tσ h))
end
end TensorRepresentationFamily
end SemistableCompatibility
end
