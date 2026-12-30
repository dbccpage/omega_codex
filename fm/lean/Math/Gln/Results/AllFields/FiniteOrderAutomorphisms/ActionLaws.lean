import Gln.Results.AllFields.FiniteOrderAutomorphisms.Statement
import Gln.Results.AllFields.OpenVarieties.Models
import Gln.Results.Clauses.EtaleCohomology.Mixed.ExtTransport

set_option autoImplicit false

noncomputable section

open AlgebraicGeometry CategoryTheory Limits UnitarySimilitudeShimura

namespace MainClauses.ArithmeticGeometry.FiniteType

open Mixed (Tower RelativeEtaleCohomology₂)
open Mixed.Tr (limMap_apply)

namespace Action

section

variable {G : Type} {ℓ : ℕ} [Fact ℓ.Prime] (A : Tower G ℓ) {u v w : ∀ n, A.M n →ₗ[ℤ_[ℓ]] A.M n}

theorem spaceMap_one (h : ∀ n x, u n x = x) : A.spaceMap A u = LinearMap.id := by
  have : A.limMap A u = LinearMap.id := LinearMap.ext fun x => Subtype.ext (funext fun n =>
    (limMap_apply ℓ A A u (fun n m r y => by rw [h, h]) x n).trans (h n _))
  rw [Tower.spaceMap, this]
  exact LinearMap.baseChange_id

theorem spaceMap_mul (hu : ∀ n m (r : m ≤ n) x, A.red r (u n x) = u m (A.red r x)) (hv : ∀ n m (r : m ≤ n) x, A.red r (v n x) = v m (A.red r x))
    (h : ∀ n x, w n x = u n (v n x)) : A.spaceMap A w = A.spaceMap A u ∘ₗ A.spaceMap A v := by
  have : A.limMap A w = A.limMap A u ∘ₗ A.limMap A v := LinearMap.ext fun x => Subtype.ext (funext fun n =>
    (limMap_apply ℓ A A w (fun n m r y => by rw [h, h, hu, hv]) x n).trans ((h n _).trans
      ((limMap_apply ℓ A A u hu _ n).trans (congrArg (u n) (limMap_apply ℓ A A v hv x n))).symm))
  rw [Tower.spaceMap, this]
  exact LinearMap.baseChange_comp _ _

end

variable {F : Type} [Field F] {X : Scheme.{0}} (f : X ⟶ Spec (.of F)) (U : X.Opens) (ℓ : ℕ) [Fact ℓ.Prime] (i : ℕ)

abbrev fibre : Scheme.{0} := bc f (algebraMap F (AlgebraicClosure F))

abbrev fibreOpen : (fibre f).Opens := (pullback.fst f _ : fibre f ⟶ X) ⁻¹ᵁ U

abbrev gal (g : Gal(AlgebraicClosure F/F)) : fibre f ⟶ fibre f := galMap f (algebraMap F (AlgebraicClosure F)) (g : AlgebraicClosure F →+* AlgebraicClosure F)

variable {f}

abbrev map (e : End (Over.mk f)) : fibre f ⟶ fibre f := bcMap (f := f) (f' := f) _ e.left (Over.w e)

def level (a : fibre f ⟶ fibre f) (n : ℕ) : (tower f U ℓ i).M n →ₗ[ℤ_[ℓ]] (tower f U ℓ i).M n := RelativeEtaleCohomology₂.pull a (fibreOpen f U) (fibreOpen f U) (EtaleCohomologyTheory.Zn ℓ n) i

def pull (a : fibre f ⟶ fibre f) : Module.End ℚ_[ℓ] (cohomology f U ℓ i).V := (tower f U ℓ i).spaceMap _ (level U ℓ i a)

theorem pullBack_eq (e : End (Over.mk f)) : pullBack U ℓ i e = pull U ℓ i (map e) := rfl

theorem act_eq (g) : (cohomology f U ℓ i).act g = pull U ℓ i (gal f g) := rfl

theorem pull_id : pull U ℓ i (𝟙 (fibre f)) = 1 := spaceMap_one _ fun n x => (Mixed.hrs Mixed.subs ℤ_[ℓ]).pull_id _ (EtaleCohomologyTheory.Zn ℓ n) i x

theorem gal_le (g) : gal f g ⁻¹ᵁ fibreOpen f U ≤ fibreOpen f U := Move.le (Move.gal_fst f g) U

variable {U}

theorem map_le {e : End (Over.mk f)} (h : (show X ⟶ X from e.left) ⁻¹ᵁ U ≤ U) : map e ⁻¹ᵁ fibreOpen f U ≤ fibreOpen f U :=
  (Move.le (ShimuraTowerCohomology.bcMap_fst (f := f) (f' := f) e.left (Over.w e)) U).trans fun _ hx => h hx

variable {a b : fibre f ⟶ fibre f}

theorem red (ha : a ⁻¹ᵁ fibreOpen f U ≤ fibreOpen f U) (n m) (r : m ≤ n) (x) : (tower f U ℓ i).red r (level U ℓ i a n x) = level U ℓ i a m ((tower f U ℓ i).red r x) :=
  ((Mixed.hrs Mixed.subs ℤ_[ℓ]).pull_map a _ _ (EtaleCohomologyTheory.Zn.r r) i x ha).symm

theorem pull_comp (ha : a ⁻¹ᵁ fibreOpen f U ≤ fibreOpen f U) (hb : b ⁻¹ᵁ fibreOpen f U ≤ fibreOpen f U) : pull U ℓ i (a ≫ b) = pull U ℓ i a * pull U ℓ i b :=
  spaceMap_mul _ (red ℓ i ha) (red ℓ i hb) fun n x => (Mixed.hrs Mixed.subs ℤ_[ℓ]).pull_comp b a _ _ _ (EtaleCohomologyTheory.Zn ℓ n) i x hb ha

end Action

open FiniteType.Action

variable {F : Type} [Field F] {X : Scheme.{0}} {f : X ⟶ Spec (.of F)} {U : X.Opens} (ℓ : ℕ) [Fact ℓ.Prime] (i : ℕ) {e e' : End (Over.mk f)}

theorem pullBack_one : pullBack U ℓ i (1 : End (Over.mk f)) = 1 :=
  (congrArg (pull U ℓ i) (ShimuraTowerCohomology.bcMap_id (f := f) (Category.id_comp f))).trans (pull_id U ℓ i)

theorem pullBack_mul (h : (show X ⟶ X from e.left) ⁻¹ᵁ U ≤ U) (h' : (show X ⟶ X from e'.left) ⁻¹ᵁ U ≤ U) :
    pullBack U ℓ i (e * e') = pullBack U ℓ i e' * pullBack U ℓ i e :=
  (congrArg (pull U ℓ i) (ShimuraTowerCohomology.bcMap_comp (f := f) (f' := f) (f'' := f) e'.left e.left (Over.w e') (Over.w e) (Over.w (e * e'))).symm).trans
    (pull_comp ℓ i (map_le h') (map_le h))

theorem limMap_levelPullBack (h : (show X ⟶ X from e.left) ⁻¹ᵁ U ≤ U) (x n) :
    ((tower f U ℓ i).limMap _ (levelPullBack U ℓ i e) x).1 n = levelPullBack U ℓ i e n (x.1 n) :=
  limMap_apply ℓ _ _ _ (red ℓ i (map_le h)) x n

theorem gal_map (e : End (Over.mk f)) (g) : gal f g ≫ map e = map e ≫ gal f g := ShimuraTowerCohomology.galMap_bcMap _ (RingHom.ext g.commutes) _ _

theorem pullBack_commute (h : (show X ⟶ X from e.left) ⁻¹ᵁ U ≤ U) (g) : Commute (pullBack U ℓ i e) ((cohomology f U ℓ i).act g) := by
  rw [pullBack_eq, act_eq]
  exact (pull_comp ℓ i (map_le h) (gal_le U g)).symm.trans ((congrArg (pull U ℓ i) (gal_map e g).symm).trans (pull_comp ℓ i (gal_le U g) (map_le h)))

theorem act_one : (cohomology f U ℓ i).act 1 = 1 := (congrArg (pull U ℓ i) (ShimuraTowerCohomology.galMap_id (f := f))).trans (pull_id U ℓ i)

theorem act_mul (g g') : (cohomology f U ℓ i).act (g * g') = (cohomology f U ℓ i).act g * (cohomology f U ℓ i).act g' :=
  (congrArg (pull U ℓ i) (ShimuraTowerCohomology.galMap_comp (f := f) (g : AlgebraicClosure F →+* AlgebraicClosure F) (g' : AlgebraicClosure F →+* AlgebraicClosure F)
    (RingHom.ext g.commutes) (RingHom.ext g'.commutes))).trans (pull_comp ℓ i (gal_le U g) (gal_le U g'))

theorem act_pow (g) : ∀ r : ℕ, (cohomology f U ℓ i).act (g ^ r) = (cohomology f U ℓ i).act g ^ r
  | 0 => by rw [pow_zero, pow_zero, act_one]
  | r + 1 => by rw [pow_succ, pow_succ, act_mul, act_pow g r]

end MainClauses.ArithmeticGeometry.FiniteType
