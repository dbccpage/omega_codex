import Gln.Results.Clauses.Motives.Projectors.Steps
import Gln.Results.Clauses.Motives.Projectors.NewtonIdentities
import Gln.Functoriality.SmallRank.EtaleCohomology.WeilCohomology.ModuleBaseChange
import Gln.Functoriality.SmallRank.EtaleCohomology.ShimuraTower.SmoothProjectiveBaseChange

set_option autoImplicit false

noncomputable section

open Matrix Module TensorProduct

namespace MainClauses.ArithmeticGeometry.Projector.Image

section

variable {G K W : Type} [Group G] [Field K] [AddCommGroup W] [Module K W] {r n : ℕ} {B : Basis (Fin r) K W} {ρ : G →* GL (Fin r) K}
  {γ : G → End K W} {u : End K W} {ι : (Fin n → K) →ₗ[K] W} {T : G →* GL (Fin n) K}

theorem exists_retraction (idem : IsIdempotentElem u) (inj : Function.Injective ι) (range : ι.range = LinearMap.range u) :
    ∃ π : W →ₗ[K] Fin n → K, (∀ x, π (ι x) = x) ∧ ∀ y, ι (π y) = u y := by
  obtain ⟨σ, hσ⟩ := ι.exists_leftInverse_of_injective (LinearMap.ker_eq_bot.2 inj)
  have left (x) : σ (ι x) = x := LinearMap.congr_fun hσ x
  refine ⟨σ ∘ₗ u, fun x => ?_, fun y => ?_⟩
  · obtain ⟨y, e⟩ := range.le (LinearMap.mem_range_self ι x)
    have twice : u (u y) = u y := LinearMap.congr_fun idem.eq y
    rw [LinearMap.comp_apply, ← e, twice, e, left]
  · obtain ⟨x, e⟩ := range.ge (LinearMap.mem_range_self u y)
    rw [LinearMap.comp_apply, ← e, left]

theorem exists_image (h : ∀ g, (ρ g).val = LinearMap.toMatrix B B (γ g)) (comm : ∀ g, Commute u (γ g)) (idem : IsIdempotentElem u) :
    ∃ (n : ℕ) (T : G →* GL (Fin n) K) (ι : (Fin n → K) →ₗ[K] W), Function.Injective ι ∧ ι.range = LinearMap.range u ∧
      ∀ g x, ι ((T g).val *ᵥ x) = γ g (ι x) := by
  have := Module.Finite.of_basis B
  obtain ⟨n, ι, inj, range⟩ : ∃ (n : ℕ) (ι : (Fin n → K) →ₗ[K] W), Function.Injective ι ∧ ι.range = LinearMap.range u :=
    ⟨_, (LinearMap.range u).subtype ∘ₗ (finBasis K (LinearMap.range u)).equivFun.symm.toLinearMap,
      (Submodule.injective_subtype _).comp (LinearEquiv.injective _),
      by rw [LinearMap.range_comp_of_range_eq_top _ (LinearEquiv.range _), Submodule.range_subtype]⟩
  obtain ⟨π, left, right⟩ := exists_retraction idem inj range
  have key (g x) : ι (π (γ g (ι x))) = γ g (ι x) := by
    rw [right, ← End.mul_apply, (comm g).eq, End.mul_apply, ← right, left]
  have one : γ 1 = 1 := (LinearMap.toMatrix B B).injective (by rw [← h, map_one, Units.val_one, LinearMap.toMatrix_one])
  have mul (g g') : γ (g * g') = γ g * γ g' :=
    (LinearMap.toMatrix B B).injective (by rw [LinearMap.toMatrix_mul, ← h, ← h, ← h, map_mul, Units.val_mul])
  let M : G →* Matrix (Fin n) (Fin n) K :=
    { toFun g := LinearMap.toMatrix' (π ∘ₗ γ g ∘ₗ ι)
      map_one' := by
        rw [← LinearMap.toMatrix'_one]
        exact congrArg _ (LinearMap.ext fun x => by simp [one, left])
      map_mul' g g' := by
        rw [← LinearMap.toMatrix'_mul]
        exact congrArg _ (LinearMap.ext fun x => by simp [mul, key]) }
  exact ⟨n, M.toHomUnits, ι, inj, range, fun g x => (congrArg ι (LinearMap.toMatrix'_mulVec _ x)).trans (key g x)⟩

theorem isSubquotient (h : ∀ g, (ρ g).val = LinearMap.toMatrix B B (γ g)) (inj : Function.Injective ι)
    (equiv : ∀ g x, ι ((T g).val *ᵥ x) = γ g (ι x)) : IsSubquotient T ρ := by
  obtain ⟨σ, hσ⟩ := (B.equivFun.toLinearMap ∘ₗ ι).exists_leftInverse_of_injective (LinearMap.ker_eq_bot.2 (B.equivFun.injective.comp inj))
  have left (x) : σ ((B.equivFun.toLinearMap ∘ₗ ι) x) = x := LinearMap.congr_fun hσ x
  refine ⟨(B.equivFun.toLinearMap ∘ₗ ι).range, σ, by rw [← LinearMap.range_comp, hσ, LinearMap.range_id], ?_⟩
  rintro g _ ⟨x, rfl⟩
  have e : (ρ g).val *ᵥ (B.equivFun.toLinearMap ∘ₗ ι) x = (B.equivFun.toLinearMap ∘ₗ ι) ((T g).val *ᵥ x) := by
    rw [LinearMap.comp_apply, LinearMap.comp_apply, equiv, h]
    exact LinearMap.toMatrix_mulVec_repr B B _ _
  rw [e, left, left]
  exact ⟨⟨_, rfl⟩, rfl⟩

theorem trace_pow [Module.Finite K W] (idem : IsIdempotentElem u) (inj : Function.Injective ι) (range : ι.range = LinearMap.range u)
    {A : Matrix (Fin n) (Fin n) K} {a : End K W} (equiv : ∀ x, ι (A *ᵥ x) = a (ι x)) (s : ℕ) :
    (A ^ s).trace = LinearMap.trace K W (u * a ^ s) := by
  obtain ⟨π, left, right⟩ := exists_retraction idem inj range
  have pow (x) : ι (A ^ s *ᵥ x) = (a ^ s) (ι x) := by
    induction s with
    | zero => simp
    | succ s ih => rw [pow_succ', pow_succ', ← Matrix.mulVec_mulVec, equiv, ih, End.mul_apply]
  have e : (A ^ s).toLin' = (π ∘ₗ a ^ s) ∘ₗ ι := LinearMap.ext fun x => by
    rw [LinearMap.comp_apply, LinearMap.comp_apply, ← pow, left, Matrix.toLin'_apply]
  rw [← Matrix.trace_toLin'_eq, e, LinearMap.trace_comp_comm']
  exact congrArg _ (LinearMap.ext fun y => right _)

end

section

variable {F K E V : Type} {I : Type*} [Field F] [Field K] [Algebra F K] [Field E] [AddCommGroup V] [Module F V] (u : I → End F V) (j : E →+* K)

theorem commute_sum (p : I →₀ E) {a : End F V} (comm : ∀ c, Commute (u c) a) :
    Commute (p.sum fun c x => j x • (u c).baseChange K : End K (K ⊗[F] V)) (a.baseChange K) :=
  Commute.sum_left _ _ _ fun c _ => ((comm c).map (End.baseChangeHom F K V)).smul_left _

theorem trace_sum [Module.Finite F V] (p : I →₀ E) (a : End F V) (s : ℕ) :
    LinearMap.trace K _ ((p.sum fun c x => j x • (u c).baseChange K : End K (K ⊗[F] V)) * a.baseChange K ^ s) =
      p.sum fun c x => j x * algebraMap F K (LinearMap.trace F _ (u c * a ^ s)) := by
  rw [Finsupp.sum_mul, map_finsuppSum]
  refine Finsupp.sum_congr fun c _ => ?_
  rw [smul_mul_assoc, map_smul, ← LinearMap.baseChange_pow, ← LinearMap.baseChange_mul, LinearMap.trace_baseChange, smul_eq_mul]

theorem sum_mul [Monoid I] (anti : ∀ c c', u (c * c') = u c' * u c) (p q : MonoidAlgebra E I) :
    ((p * q).coeff.sum fun c x => j x • (u c).baseChange K : End K (K ⊗[F] V)) =
      (q.coeff.sum fun c x => j x • (u c).baseChange K) * p.coeff.sum fun c x => j x • (u c).baseChange K := by
  have add (p q : MonoidAlgebra E I) : ((p + q).coeff.sum fun c x => j x • (u c).baseChange K : End K (K ⊗[F] V)) =
      (p.coeff.sum fun c x => j x • (u c).baseChange K) + q.coeff.sum fun c x => j x • (u c).baseChange K :=
    Finsupp.sum_add_index' (fun c => by rw [map_zero, zero_smul]) fun c x y => by rw [map_add, add_smul]
  have single (c x) : ((MonoidAlgebra.single c x).coeff.sum fun c x => j x • (u c).baseChange K : End K (K ⊗[F] V)) =
      j x • (u c).baseChange K := Finsupp.sum_single_index (by rw [map_zero, zero_smul])
  induction p using MonoidAlgebra.induction_linear with
  | zero => simp
  | add p p' a b => rw [add_mul, add, add, a, b, mul_add]
  | single c x =>
    induction q using MonoidAlgebra.induction_linear with
    | zero => simp
    | add q q' a b => rw [mul_add, add, add, a, b, add_mul]
    | single c' x' =>
      rw [MonoidAlgebra.single_mul_single, single, single, single, anti, LinearMap.baseChange_mul, smul_mul_smul_comm, map_mul, mul_comm (j x)]

end

section

variable {ℓ r : ℕ} [Fact ℓ.Prime] {G E : Type} {I : Type*} [Group G] [Field E] {V : ModuleCat.{0} ℚ_[ℓ]}

theorem image {ρ : G →* GL (Fin r) (PadicAlgCl ℓ)} (γ : G → End ℚ_[ℓ] V) (u : I → End ℚ_[ℓ] V) (p : I →₀ E) (j : E →+* PadicAlgCl ℓ)
    (coh : ∃ b : Basis (Fin r) ℚ_[ℓ] V, ∀ g, (ρ g).val = (LinearMap.toMatrix b b (γ g)).map (algebraMap ℚ_[ℓ] (PadicAlgCl ℓ)))
    (comm : ∀ c g, Commute (u c) (γ g)) (U : End (PadicAlgCl ℓ) (PadicAlgCl ℓ ⊗[ℚ_[ℓ]] V))
    (eq : U = p.sum fun c a => j a • (u c).baseChange (PadicAlgCl ℓ)) (idem : IsIdempotentElem U) :
    (∃ (n : ℕ) (T : G →* GL (Fin n) (PadicAlgCl ℓ)) (ι : (Fin n → PadicAlgCl ℓ) →ₗ[PadicAlgCl ℓ] PadicAlgCl ℓ ⊗[ℚ_[ℓ]] V),
      Function.Injective ι ∧ ι.range = LinearMap.range U ∧ ∀ g x, ι ((T g).val *ᵥ x) = (γ g).baseChange (PadicAlgCl ℓ) (ι x)) ∧
    ∀ (n : ℕ) (T : G →* GL (Fin n) (PadicAlgCl ℓ)), (∃ ι : (Fin n → PadicAlgCl ℓ) →ₗ[PadicAlgCl ℓ] PadicAlgCl ℓ ⊗[ℚ_[ℓ]] V,
      Function.Injective ι ∧ ι.range = LinearMap.range U ∧ ∀ g x, ι ((T g).val *ᵥ x) = (γ g).baseChange (PadicAlgCl ℓ) (ι x)) →
      IsSubquotient T ρ ∧ ∀ g (s : ℕ), ((T g).val ^ s).trace =
        p.sum fun c a => j a * algebraMap ℚ_[ℓ] (PadicAlgCl ℓ) (LinearMap.trace ℚ_[ℓ] _ (u c * γ g ^ s)) := by
  obtain ⟨b, hb⟩ := coh
  subst eq
  have := Module.Finite.of_basis b
  have h (g) : (ρ g).val = LinearMap.toMatrix (Algebra.TensorProduct.basis (PadicAlgCl ℓ) b) (Algebra.TensorProduct.basis (PadicAlgCl ℓ) b)
      ((γ g).baseChange (PadicAlgCl ℓ)) := (hb g).trans (LinearMap.toMatrix_baseChange _ _ b b).symm
  exact ⟨exists_image h (fun g => commute_sum u j p fun c => comm c g) idem, fun n T ⟨ι, inj, range, equiv⟩ =>
    ⟨isSubquotient h inj equiv, fun g s => (trace_pow idem inj range (equiv g) s).trans (trace_sum u j p _ s)⟩⟩

theorem isIdempotentElem [Monoid I] (u : I → End ℚ_[ℓ] V) (anti : ∀ c c', u (c * c') = u c' * u c) (p : MonoidAlgebra E I)
    (j : E →+* PadicAlgCl ℓ) (idem : IsIdempotentElem p) : IsIdempotentElem (M := End (PadicAlgCl ℓ) (PadicAlgCl ℓ ⊗[ℚ_[ℓ]] V))
      (p.coeff.sum fun c a => j a • (u c).baseChange (PadicAlgCl ℓ)) := by
  rw [IsIdempotentElem, ← sum_mul u j anti, idem.eq]

end

open AlgebraicGeometry CategoryTheory in
theorem pullBack_mul {k : CharactersWithLocalConditions.Fld} {X : Scheme.{0}} {f : X ⟶ Spec (.of k)} (ℓ : ℕ) [Fact ℓ.Prime] (i : ℕ) (e e' : CategoryTheory.End (Over.mk f)) :
    pullBack ℓ i (e * e') = pullBack ℓ i e' * pullBack ℓ i e :=
  (congrArg ((EtaleCohomologyTheory.W ℓ).pull · i) (UnitarySimilitudeShimura.ShimuraTowerCohomology.bcMap_comp (f := f) (f' := f) (f'' := f) e'.left e.left (Over.w e') (Over.w e) (Over.w (e * e'))).symm).trans
    (EtaleCohomologyTheory.W_pull_comp _ _ i)

end MainClauses.ArithmeticGeometry.Projector.Image

namespace MainClauses.ArithmeticGeometry.Projector

theorem st_image : St_image :=
  ⟨fun _ _ f ℓ _ i _ _ _ _ _ u p j coh comm idem => Image.image (galois f ℓ i) u p j coh comm (combination u p j) rfl idem,
    fun _ _ _ ℓ _ i _ _ p j idem => Image.isIdempotentElem (pullBack ℓ i) (Image.pullBack_mul ℓ i) p j idem, Image.exists_charpoly⟩

end MainClauses.ArithmeticGeometry.Projector
