import Gln.Reciprocity.AllWeights.PadicHodgeTheory.DeRhamComparison.LatticeTensorWeights
import Gln.Reciprocity.AllWeights.PadicHodgeTheory.DeRhamComparison.StableFreeLattice
import Gln.Reciprocity.AllWeights.EtaleCohomology.WeightMonodromy.FinitenessContinuity

set_option maxHeartbeats 200000

noncomputable section

open AlgebraicGeometry CategoryTheory UnitarySimilitudeShimura

universe u

namespace ReciprocityAllWeights.EtaleCohomologyOfVarieties.DeRhamComparison.SimpleWeightsOverQp

variable {p : ℕ} [Fact p.Prime] {X Y Z : Scheme.{0}}

theorem transport (e : Y ≅ Z) {Γ : Type} (s : Γ → (Y ⟶ Y)) (t : Γ → (Z ⟶ Z)) (h : ∀ g, s g ≫ e.hom = e.hom ≫ t g) {i r : ℕ}
    (x : Fin r → EtaleCohomologyTheory.IntegralAdicCohomology p Y i) (li : LinearIndependent ℤ_[p] x) (ρ : Γ → Matrix (Fin r) (Fin r) ℤ_[p])
    (hx : ∀ g l, integralCohomologyPullback p (s g) i (x l) = ∑ a, ρ g a l • x a) :
    ∃ y : Fin r → EtaleCohomologyTheory.IntegralAdicCohomology p Z i, LinearIndependent ℤ_[p] y ∧ ∀ g l, integralCohomologyPullback p (t g) i (y l) = ∑ a, ρ g a l • y a := by
  have back : Function.LeftInverse (integralCohomologyPullback p e.hom i) (integralCohomologyPullback p e.inv i) := fun z => by
    rw [← LinearMap.comp_apply, ← integralCohomologyPullback_comp, e.hom_inv_id, integralCohomologyPullback_id, LinearMap.id_apply]
  refine ⟨fun l => integralCohomologyPullback p e.inv i (x l), li.map' (integralCohomologyPullback p e.inv i) (LinearMap.ker_eq_bot.2 back.injective), fun g l => ?_⟩
  have c : t g ≫ e.inv = e.inv ≫ s g := by
    rw [Iso.comp_inv_eq, Category.assoc, h, e.inv_hom_id_assoc]
  rw [← LinearMap.comp_apply, ← integralCohomologyPullback_comp, c, integralCohomologyPullback_comp, LinearMap.comp_apply, hx, map_sum]
  exact Finset.sum_congr rfl fun a _ => map_smul _ _ _

section

variable {A K Ω : Type} [CommRing A] [Field K] [Field Ω] [Algebra K Ω]

variable (p Ω) in
def galAct (f : X ⟶ Spec (.of K)) (i : ℕ) : Gal(Ω/K) →* Module.End ℤ_[p] (EtaleCohomologyTheory.IntegralAdicCohomology p (bc f (algebraMap K Ω)) i) where
  toFun g := integralCohomologyPullback p (galMap f (algebraMap K Ω) (g : Ω →+* Ω)) i
  map_one' := by
    have e : galMap f (algebraMap K Ω) ((1 : Gal(Ω/K)) : Ω →+* Ω) = 𝟙 _ :=
      (galMap_eq_along (Finite.fix 1)).trans (along_id (RingHom.id_comp _))
    exact (congrArg (fun c => integralCohomologyPullback p c i) e).trans (integralCohomologyPullback_id i)
  map_mul' g h := by
    have e : galMap f (algebraMap K Ω) ((g * h : Gal(Ω/K)) : Ω →+* Ω) =
        galMap f (algebraMap K Ω) (g : Ω →+* Ω) ≫ galMap f (algebraMap K Ω) (h : Ω →+* Ω) := by
      rw [galMap_eq_along (Finite.fix g), galMap_eq_along (Finite.fix h), galMap_eq_along (Finite.fix (g * h))]
      exact along_comp (Finite.fix h) (Finite.fix g) (Finite.fix (g * h))
    exact (congrArg (fun c => integralCohomologyPullback p c i) e).trans (integralCohomologyPullback_comp _ _ i)

theorem galAct_apply (f : X ⟶ Spec (.of K)) (i : ℕ) (g : Gal(Ω/K)) :
    galAct p Ω f i g = integralCohomologyPullback p (galMap f (algebraMap K Ω) (g : Ω →+* Ω)) i := rfl

variable (p) in
theorem exists_basis [IsAlgClosed Ω] [CharZero Ω] [Algebra.IsAlgebraic K Ω] {f : X ⟶ Spec (.of K)} {d : ℕ} (hf : SP d f)
    {f₀ : Y ⟶ Spec (.of A)} {j : X ⟶ Y} {a : A →+* K} (square : IsPullback j f f₀ (spectrumMap₂ a)) {φ : A →+* Ω}
    (comp : (algebraMap K Ω).comp a = φ) (i : ℕ) :
    ∃ (r : ℕ) (ρ : Gal(Ω/K) →* Matrix (Fin r) (Fin r) ℤ_[p]) (b : Module.Basis (Fin r) ℚ_[p] ((EtaleCohomologyTheory.W p).H (bc f (algebraMap K Ω)) i))
      (x : Fin r → EtaleCohomologyTheory.IntegralAdicCohomology p (bc f₀ φ) i), Continuous ρ ∧
      (∀ g : Gal(Ω/K), LinearMap.toMatrix b b ((EtaleCohomologyTheory.W p).pull (galMap f (algebraMap K Ω) (g : Ω →+* Ω)) i) =
        (ρ g).map (algebraMap ℤ_[p] ℚ_[p])) ∧ LinearIndependent ℤ_[p] x ∧
      ∀ (g : Gal(Ω/K)) l, integralCohomologyPullback p (galMap f₀ φ (g : Ω →+* Ω)) i (x l) = ∑ c, ρ g c l • x c := by
  have := (allFin (ℓ := p) hf (algebraMap K Ω)).fg i
  obtain ⟨r, x, ρ, b, li, cont, hx, hb⟩ := exists_lattice (galAct p Ω f i) fun n => by
    obtain ⟨S, hS⟩ := exists_level (ℓ := p) (L := K) hf (algebraMap K Ω) (fun z => ⟨z, rfl⟩) i n
    filter_upwards [eventually_fixes (K := K) S] with g hg t
    rw [galAct_apply, galMap_eq_along (Finite.fix g)]
    exact hS g hg _ t
  obtain ⟨e, he⟩ := exists_iso square comp
  obtain ⟨y, ly, hy⟩ := transport e (fun g : Gal(Ω/K) => galMap f (algebraMap K Ω) (g : Ω →+* Ω))
    (fun g : Gal(Ω/K) => galMap f₀ φ (g : Ω →+* Ω)) (fun g => by
      have h' : (g : Ω →+* Ω).comp φ = φ := by rw [← comp, ← RingHom.comp_assoc, Finite.fix g]
      rw [galMap_eq_along (Finite.fix g), galMap_eq_along h']
      exact he _ _ _) x li ρ hx
  exact ⟨r, ρ, b, y, cont, hb, ly, hy⟩

end

theorem hasWeights_lat {Γ A : Type} [CommRing A] [Algebra ℤ_[p] A] {S : Setting p Γ A} {s : Finset ℤ} {N : ℕ → SemilinearOperatorModule.{u} S}
    (h : HasWeights s N) {i r : ℕ} (t : Γ → (Y ⟶ Y)) (ρ : Γ → Matrix (Fin r) (Fin r) ℤ_[p]) (k : ℕ) (x : Fin r → EtaleCohomologyTheory.IntegralAdicCohomology p Y i)
    (hx : ∀ g l, integralCohomologyPullback p (t g) i (x l) = ∑ c, ρ g c l • x c) (α : ∀ n, EtaleCohomologyTheory.TorsionEtaleCohomology p Y n i → (N n).X)
    (add : ∀ n y z, α n (y + z) = α n y + α n z) (smul : ∀ n (c : ℤ_[p]) y, α n (c • y) = algebraMap ℤ_[p] A c • α n y)
    (act : ∀ n g y, (N n).act g (α n y) = α n (EtaleCohomologyTheory.ConstantSheafCohomology.pull (t g) (EtaleCohomologyTheory.Zn p n) i y))
    (kill : ∀ n, ∀ a ∈ S.J k n, ∀ y : (N n).X, a • y = 0)
    (inj : ∃ e : ℕ, ∀ (n : ℕ) (b : Fin r → A), ∑ l, b l • α n ((x l).1 n) = 0 → ∀ l, (p : A) ^ e * b l ∈ S.J k n) :
    HasWeights s (S.lat ρ k) := by
  refine h.lat ρ k (fun n l => α n ((x l).1 n)) kill (fun n g l => ?_) inj
  let β : EtaleCohomologyTheory.IntegralAdicCohomology p Y i →ₛₗ[algebraMap ℤ_[p] A] (N n).X :=
    { toFun y := α n (y.1 n)
      map_add' y z := add n _ _
      map_smul' c y := smul n c _ }
  refine (act n g _).trans ((congrArg (α n) (Functor.integralCohomologyPullback_apply (t g) i n (x l)).symm).trans ?_)
  refine (congrArg β (hx g l)).trans ((map_sum β _ _).trans ?_)
  exact Finset.sum_congr rfl fun c _ => β.map_smulₛₗ _ _

end ReciprocityAllWeights.EtaleCohomologyOfVarieties.DeRhamComparison.SimpleWeightsOverQp
