import Gln.Results.Clauses.Motives.CorrespondenceRing.ChowStatement
import Gln.Results.Clauses.Motives.CorrespondenceRing.OperatorFamilies

set_option autoImplicit false

noncomputable section

open NumberField AlgebraicGeometry CategoryTheory TensorProduct ReciprocityAllWeights.EtaleCohomologyOfVarieties

namespace MainClauses.ArithmeticGeometry.Chow

namespace Ring

structure Place (E : Type) [Field E] where
  ℓ : ℕ
  [prime : Fact ℓ.Prime]
  j : E →+* PadicAlgCl ℓ

attribute [instance] Place.prime

theorem baseChange_sum {F K E V : Type} {I : Type*} [Field F] [CharZero F] [Field K] [Algebra F K] [Field E] [CharZero E] [AddCommGroup V] [Module F V] (u : I → Module.End F V) (j : E →+* K)
    (p : I →₀ ℚ) : (p.sum fun z q => (q : F) • u z).baseChange K = (p.mapRange (Rat.cast : ℚ → E) Rat.cast_zero).sum fun c a => j a • (u c).baseChange K := by
  rw [Finsupp.sum_mapRange_index fun _ => by rw [map_zero, zero_smul]]
  refine (map_finsuppSum (LinearMap.baseChangeHom F K V V) _ _).trans (Finsupp.sum_congr fun c _ => ?_)
  rw [map_smul, LinearMap.baseChangeHom_apply, map_ratCast, ← algebraMap_smul K, map_ratCast]

section

variable {I : Type*} {V : ∀ (ℓ : ℕ) [Fact ℓ.Prime], Type} [∀ (ℓ : ℕ) [Fact ℓ.Prime], AddCommGroup (V ℓ)] [∀ (ℓ : ℕ) [Fact ℓ.Prime], Module ℚ_[ℓ] (V ℓ)]
  (a : ∀ (ℓ : ℕ) [Fact ℓ.Prime], I → Module.End ℚ_[ℓ] (V ℓ))

structure System : Prop where
  finite (ℓ : ℕ) [Fact ℓ.Prime] : Module.Finite ℚ_[ℓ] (V ℓ)
  one : ∃ c, ∀ (ℓ : ℕ) [Fact ℓ.Prime], a ℓ c = 1
  mul (c c') : ∃ p : I →₀ ℚ, ∀ (ℓ : ℕ) [Fact ℓ.Prime], a ℓ c * a ℓ c' = p.sum fun z q => (q : ℚ_[ℓ]) • a ℓ z
  rational (c) : ∃ r : ℚ, ∀ (ℓ : ℕ) [Fact ℓ.Prime], LinearMap.trace ℚ_[ℓ] _ (a ℓ c) = r

variable {a} (S : System @a) (E : Type) [Field E] [CharZero E]

include S

theorem System.data : Data (T := Place E) (K := fun t => PadicAlgCl t.ℓ) (W := fun t => PadicAlgCl t.ℓ ⊗[ℚ_[t.ℓ]] V t.ℓ) (fun t => t.j)
      fun t c => (a t.ℓ c).baseChange (PadicAlgCl t.ℓ) where
  one := by
    obtain ⟨c, e⟩ := S.one
    exact ⟨c, fun t => by rw [e, LinearMap.baseChange_one]⟩
  mul c c' := by
    obtain ⟨p, e⟩ := S.mul c c'
    exact ⟨p.mapRange (Rat.cast : ℚ → E) Rat.cast_zero, fun t => by
      rw [← LinearMap.baseChange_mul, e]
      exact baseChange_sum _ t.j p⟩
  rational c := by
    obtain ⟨r, e⟩ := S.rational c
    refine ⟨r, fun t => ?_⟩
    have := S.finite t.ℓ
    rw [LinearMap.trace_baseChange, e, map_ratCast, map_ratCast]

variable {E} (u : ∀ (_ : I →₀ E) (ℓ : ℕ) [Fact ℓ.Prime], (E →+* PadicAlgCl ℓ) → Module.End (PadicAlgCl ℓ) (PadicAlgCl ℓ ⊗[ℚ_[ℓ]] V ℓ))
  (hu : ∀ (p : I →₀ E) (ℓ : ℕ) [Fact ℓ.Prime] (j : E →+* PadicAlgCl ℓ), u p ℓ j = p.sum fun c x => j x • (a ℓ c).baseChange (PadicAlgCl ℓ))

include hu

theorem System.polynomial (p : I →₀ E) : ∃ Q : Polynomial E, ∀ (ℓ : ℕ) [Fact ℓ.Prime] (j : E →+* PadicAlgCl ℓ), ∃ _ : Module.Finite ℚ_[ℓ] (V ℓ),
    (u p ℓ j).charpoly = Q.map j := by
  have (t : Place E) := S.finite t.ℓ
  obtain ⟨Q, hQ⟩ := (S.data E).polynomial p
  exact ⟨Q, fun ℓ _ j => ⟨S.finite ℓ, by rw [hu]; exact hQ ⟨ℓ, j⟩⟩⟩

variable (N : ∀ (ℓ : ℕ) [Fact ℓ.Prime], Module.End (PadicAlgCl ℓ) (PadicAlgCl ℓ ⊗[ℚ_[ℓ]] V ℓ) → Prop)
  (hN : ∀ (ℓ : ℕ) [Fact ℓ.Prime] x, N ℓ x ↔ ∀ c, LinearMap.trace (PadicAlgCl ℓ) _ (x * (a ℓ c).baseChange (PadicAlgCl ℓ)) = 0)

include hN

theorem System.lifting (p : I →₀ E) (ℓ₀ : ℕ) [Fact ℓ₀.Prime] (j₀ : E →+* PadicAlgCl ℓ₀) :
    (N ℓ₀ (u p ℓ₀ j₀) → ∀ (ℓ : ℕ) [Fact ℓ.Prime] (j), N ℓ (u p ℓ j) ∧ IsNilpotent (u p ℓ j)) ∧
    (N ℓ₀ (u p ℓ₀ j₀ ^ 2 - u p ℓ₀ j₀) → ∃ p' : I →₀ E,
      ∀ (ℓ : ℕ) [Fact ℓ.Prime] (j), IsIdempotentElem (u p' ℓ j) ∧ N ℓ (u p' ℓ j - u p ℓ j) ∧ (IsIdempotentElem (u p ℓ j) → u p' ℓ j = u p ℓ j)) := by
  have (t : Place E) := S.finite t.ℓ
  simp only [hN, hu]
  exact ⟨fun h ℓ _ j => (S.data E).trivial p ⟨ℓ₀, j₀⟩ h ⟨ℓ, j⟩, fun h => ((S.data E).lift p ⟨ℓ₀, j₀⟩ h).imp fun _ h' ℓ _ j => h' ⟨ℓ, j⟩⟩

end

variable {k : CharactersWithLocalConditions.Fld} {X : Scheme.{0}} {f : X ⟶ Spec (.of k)} {d : ℕ}

theorem pullBack_one (ℓ : ℕ) [Fact ℓ.Prime] (i : ℕ) : Projector.pullBack ℓ i (1 : End (Over.mk f)) = 1 :=
  (congrArg ((EtaleCohomologyTheory.W ℓ).pull · i) (UnitarySimilitudeShimura.ShimuraTowerCohomology.bcMap_id (Category.id_comp f))).trans (EtaleCohomologyTheory.W_pull_id _ i)

set_option maxHeartbeats 2000000 in
attribute [local irreducible] EtaleCohomologyTheory.W Correspondence.act Projector.pullBack in
theorem system (res : Result) (comp : Composition) [NumberField k] (hX : IsVariety d f) (i : ℕ) :
    System (V := fun ℓ _ => Projector.Cohomology f ℓ i) fun ℓ _ (c : Correspondence d f) => c.act ℓ i := by
  obtain ⟨h, e⟩ := (res.2.2.2.1.2 k X f d).2 hX 1
  have tr (c) := (res.2.2.2.2.1 k X f d hX c i).1
  refine ⟨fun ℓ _ => ?_, ⟨_, fun ℓ _ => (e ℓ i).trans (pullBack_one ℓ i)⟩, fun c c' => (comp k X f d hX c c').imp fun _ h ℓ _ => h ℓ i,
    fun c => (tr c).imp fun _ h ℓ _ => (h ℓ).2.2⟩
  obtain ⟨r, hr⟩ := tr ⟨X, f, 𝟙 X, 𝟙 X, Category.id_comp f, Category.id_comp f, h⟩
  exact (hr ℓ).1

end Ring

attribute [local irreducible] EtaleCohomologyTheory.W Correspondence.act

set_option maxHeartbeats 2000000 in
theorem polynomials_of (res : Result) (comp : Composition) : Polynomials := fun _ _ _ _ _ hX _ _ _ p i =>
  (Ring.system res comp hX i).polynomial (fun q ℓ _ => Projector.combination (Correspondence.act ℓ i) q) (fun _ _ _ _ => rfl) p

set_option maxHeartbeats 2000000 in
theorem lifting_of (res : Result) (comp : Composition) : Lifting := by
  intro k _ X f d hX E _ _ p i ℓ₀ _ j₀
  have key := (Ring.system res comp hX i).lifting (fun q ℓ _ => Projector.combination (Correspondence.act ℓ i) q) (fun _ _ _ _ => rfl)
    (fun _ _ x => IsNumericallyTrivial d x) (fun _ _ _ => Iff.rfl) p ℓ₀ j₀
  exact And.intro key.1 fun h => (key.2 h).imp fun p' h' => And.intro h' fun m => res.2.2.2.2.2 k X f d hX E p' i m ⟨ℓ₀, inferInstance, j₀, (h' ℓ₀ j₀).1⟩

end MainClauses.ArithmeticGeometry.Chow
