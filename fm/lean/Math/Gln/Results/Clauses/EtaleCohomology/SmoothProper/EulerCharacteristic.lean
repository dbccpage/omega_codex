import Gln.Results.Clauses.EtaleCohomology.SmoothProper.EulerCharacteristicSteps
import Gln.Reciprocity.AllWeights.EtaleCohomology.WeightMonodromy.FinitenessContinuity

set_option autoImplicit false

noncomputable section

open AlgebraicGeometry CategoryTheory Function Filter TensorProduct MainClauses.ArithmeticGeometry.Mixed

namespace MainClauses.ArithmeticGeometry.Proper

namespace Euler

section

variable {R A B C : Type} [Ring R] [AddCommGroup A] [AddCommGroup B] [AddCommGroup C] [Module R A] [Module R B] [Module R C] {u : A →ₗ[R] B} {v : B →ₗ[R] C}

theorem finite_mid (e : Exact u v) (_ : Finite A) (_ : Finite C) : Finite B :=
  v.toAddMonoidHom.finite_iff_finite_ker_range.2 ⟨((Set.finite_range u).subset fun x hx => (e x).1 hx).to_subtype, inferInstance⟩

theorem subsingleton_mid (e : Exact u v) (_ : Subsingleton A) (_ : Subsingleton C) : Subsingleton B :=
  subsingleton_of_forall_eq 0 fun x => by
    obtain ⟨y, rfl⟩ := (e x).1 (Subsingleton.elim _ _)
    rw [Subsingleton.elim y 0, map_zero]

theorem fg_mid [IsNoetherianRing R] (e : Exact u v) (_ : Module.Finite R A) (_ : Module.Finite R C) : Module.Finite R B :=
  have := isNoetherian_of_range_eq_ker u v e.linearMap_ker_eq.symm
  inferInstance

end

theorem euler_iso {G K : Type} [Field K] {A B : ℕ → OperatorSpace G K} (e : ∀ i, (A i).Iso (B i)) (n g) : euler A n g = euler B n g :=
  Finset.sum_congr rfl fun i _ => by
    obtain ⟨e, h⟩ := e i
    rw [← LinearMap.trace_conj' ((A i).act g) e]
    exact congrArg (_ * LinearMap.trace K _ ·) (LinearMap.ext fun x => (h g (e.symm x)).trans (congrArg ((B i).act g) (e.apply_symm_apply x)))

section

variable {G : Type} {ℓ : ℕ} [Fact ℓ.Prime] {A B C : ℕ → Tower G ℓ} {χ ψ : ℕ → G → ℚ_[ℓ]}

structure Good (A : ℕ → Tower G ℓ) (χ : ℕ → G → ℚ_[ℓ]) : Prop where
  finite (i) : (A i).IsFinite
  fg (i) : Module.Finite ℚ_[ℓ] (A i).space.V
  zero : ∀ᶠ n in atTop, Subsingleton (A n).space.V
  eq : ∀ᶠ n in atTop, ∀ g, euler (fun i => (A i).space) n g = χ n g

def IsLongExactSequenceOfTowers (A B C : ℕ → Tower G ℓ) : Prop := ∃ (a : ∀ m n, (A m).M n →ₗ[ℤ_[ℓ]] (B m).M n) (b : ∀ m n, (B m).M n →ₗ[ℤ_[ℓ]] (C m).M n)
  (δ : ∀ m n, (C m).M n →ₗ[ℤ_[ℓ]] (A (m + 1)).M n), (∀ m, (A m).IsHom _ (a m)) ∧ (∀ m, (B m).IsHom _ (b m)) ∧ (∀ n, Injective (a 0 n)) ∧
    ∀ m, (C m).IsHom _ (δ m) ∧ ∀ n, Exact (a m n) (b m n) ∧ Exact (b m n) (δ m n) ∧ Exact (δ m n) (a (m + 1) n)

theorem space_zero {A : Tower G ℓ} (_ : ∀ n, Subsingleton (A.M n)) : Subsingleton A.space.V :=
  inferInstanceAs (Subsingleton (ℚ_[ℓ] ⊗[ℤ_[ℓ]] A.lim))

theorem Good.bot (h : ∀ i n, Subsingleton ((A i).M n)) : Good A fun _ _ => 0 :=
  have := fun i => space_zero (h i)
  ⟨fun _ _ => inferInstance, fun _ => inferInstance, .of_forall this, .of_forall fun _ g => Finset.sum_eq_zero fun i _ => by
    rw [Subsingleton.elim ((A i).space.act g) 0, map_zero, mul_zero]⟩

variable (T : St_Tow G ℓ)
include T

theorem Good.iso (e : ∀ i, (A i).Iso (B i)) (h : Good B χ) : Good A χ where
  finite i n := (e i).elim fun u hu => have := h.finite i n; .of_injective (u n) (hu.2 n).1
  fg i := (T.iso (e i)).1.elim fun u _ => have := h.fg i; .equiv u.symm
  zero := h.zero.mono fun n _ => (T.iso (e n)).1.elim fun u _ => u.injective.subsingleton
  eq := h.eq.mono fun n hn g => (euler_iso (fun i => (T.iso (e i)).1) n g).trans (hn g)

theorem IsLongExactSequenceOfTowers.space (s : IsLongExactSequenceOfTowers A B C) (hA : ∀ i, (A i).IsFinite) (hB : ∀ i, (B i).IsFinite) (hC : ∀ i, (C i).IsFinite) :
    ∃ (a : ∀ m, (A m).space.V →ₗ[ℚ_[ℓ]] (B m).space.V) (b : ∀ m, (B m).space.V →ₗ[ℚ_[ℓ]] (C m).space.V) (δ : ∀ m, (C m).space.V →ₗ[ℚ_[ℓ]] (A (m + 1)).space.V),
      Injective (a 0) ∧ ∀ m, OperatorSpace.IsMap _ _ (a m) ∧ OperatorSpace.IsMap _ _ (b m) ∧ OperatorSpace.IsMap _ _ (δ m) ∧ Exact (a m) (b m) ∧ Exact (b m) (δ m) ∧ Exact (δ m) (a (m + 1)) := by
  obtain ⟨_, _, _, a, b, inj, h⟩ := s
  exact ⟨_, _, _, T.inj (a 0) inj, fun m => ⟨T.map (a m), T.map (b m), T.map (h m).1, T.exact (a m) (b m) (hA _) fun n => ((h m).2 n).1,
    T.exact (b m) (h m).1 (hB _) fun n => ((h m).2 n).2.1, T.exact (h m).1 (a (m + 1)) (hC _) fun n => ((h m).2 n).2.2⟩⟩

theorem Good.mid (add : St_Additive) (s : IsLongExactSequenceOfTowers A B C) (hA : Good A χ) (hC : Good C ψ) : Good B fun n g => χ n g + ψ n g := by
  have fin (i) : (B i).IsFinite := fun n => by
    obtain ⟨_, _, _, -, -, -, h⟩ := s
    exact finite_mid ((h i).2 n).1 (hA.finite i n) (hC.finite i n)
  obtain ⟨a, b, δ, inj, h⟩ := s.space T hA.finite fin hC.finite
  have fg (i) := fg_mid (h i).2.2.2.1 (hA.fg i) (hC.fg i)
  refine ⟨fin, fg, (hA.zero.and hC.zero).mono fun n z => subsingleton_mid (h n).2.2.2.1 z.1 z.2, ?_⟩
  filter_upwards [hA.zero, hA.eq, hC.eq] with n z e e' g
  rw [← e, ← e']
  exact @add _ _ _ _ _ _ hA.fg fg hC.fg a b δ inj h n z g

theorem Good.left (add : St_Additive) (s : IsLongExactSequenceOfTowers A B C) (hB : Good B χ) (hC : Good C ψ) : Good A fun n g => χ n g - ψ n g := by
  have fin (i) : (A i).IsFinite := fun n => by
    obtain ⟨_, _, _, -, -, inj, h⟩ := s
    rcases i with _ | i
    · have := hB.finite 0 n
      exact .of_injective _ (inj n)
    · exact finite_mid ((h i).2 n).2.2 (hC.finite i n) (hB.finite _ n)
  obtain ⟨a, b, δ, inj, h⟩ := s.space T fin hB.finite hC.finite
  have fg : ∀ i, Module.Finite ℚ_[ℓ] (A i).space.V
    | 0 => have := hB.fg 0; .of_injective _ inj
    | i + 1 => fg_mid (h i).2.2.2.2.2 (hC.fg i) (hB.fg _)
  have zero : ∀ᶠ n in atTop, Subsingleton (A n).space.V := by
    obtain ⟨N, z⟩ := eventually_atTop.1 (hB.zero.and hC.zero)
    refine eventually_atTop.2 ⟨N + 1, fun n hn => ?_⟩
    obtain ⟨n, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
    exact subsingleton_mid (h n).2.2.2.2.2 (z n (by omega)).2 (z _ (by omega)).1
  refine ⟨fin, fg, zero, ?_⟩
  filter_upwards [zero, hB.eq, hC.eq] with n z e e' g
  rw [← e, ← e']
  exact eq_sub_of_add_eq (@add _ _ _ _ _ _ fg hB.fg hC.fg a b δ inj h n z g).symm

end

theorem pull_bijective {Λ : Type} [CommRing Λ] (H : RelativeCohomologyLaws Λ) {X Y : Scheme.{0}} (γ : Y ⟶ X) [IsIso γ] (M : ModuleCat.{0} Λ) (i : ℕ) :
    Bijective (RelativeEtaleCohomology₂.pull γ ⊤ ⊤ M i) :=
  bijective_iff_has_inverse.2 ⟨RelativeEtaleCohomology₂.pull (inv γ) ⊤ ⊤ M i, fun x => by rw [← H.pull_comp _ _ _ _ _ _ _ _ le_top le_top, IsIso.inv_hom_id, H.pull_id],
    fun x => by rw [← H.pull_comp _ _ _ _ _ _ _ _ le_top le_top, IsIso.hom_inv_id, H.pull_id]⟩

variable {k : CharactersWithLocalConditions.Fld} {ℓ : ℕ} [Fact ℓ.Prime] {X Z : Scheme.{0}}

variable (ℓ) in
def virtualEulerChar (L : List (Variety k × ℤ)) (n : ℕ) (g : Gal(CharactersWithLocalConditions.Qb/k)) : ℚ_[ℓ] := (L.map fun t => (t.2 : ℚ_[ℓ]) * euler (cohomology t.1.g ℓ) n g).sum

theorem virtualEulerChar_append (L L' : List (Variety k × ℤ)) : virtualEulerChar ℓ (L ++ L') = fun n g => virtualEulerChar ℓ L n g + virtualEulerChar ℓ L' n g := by
  funext n g
  rw [virtualEulerChar, virtualEulerChar, virtualEulerChar, List.map_append, List.sum_append]

theorem virtualEulerChar_append_neg (L L' : List (Variety k × ℤ)) : virtualEulerChar ℓ (L ++ L'.map fun t => (t.1, -t.2)) = fun n g => virtualEulerChar ℓ L n g - virtualEulerChar ℓ L' n g := by
  rw [virtualEulerChar_append]
  funext n g
  rw [sub_eq_add_neg, virtualEulerChar, virtualEulerChar, virtualEulerChar, List.sum_neg, List.map_map, List.map_map]
  congr 3
  funext t
  simp only [comp_apply, Int.cast_neg, neg_mul]

variable (R : St_Rel k ℓ)
include R

theorem isLES_relTower_of_isTriple (f : X ⟶ Spec (.of k)) {i : Z ⟶ X} {V' V W} (t : IsTriple i V' V W) : IsLongExactSequenceOfTowers (relTower f V' ℓ) (relTower f V ℓ) (relTower (i ≫ f) W ℓ) :=
  (R.longExactSequence₃ f i V' V W t).elim fun δ h => ⟨_, _, δ, fun m => R.pull (𝟙 _) (Category.id_comp f) V' V m fun _ hx => (t.2.1.le hx).1,
    fun m => R.pull i rfl V W m t.2.2.ge, h⟩

theorem variety (Y : Variety k) : Good (etaleCohomologyTower Y.g ℓ) (virtualEulerChar ℓ [(Y, 1)]) where
  finite i := (R.variety Y i).1
  fg i := by
    obtain ⟨_, _, b, -⟩ := ReciprocityAllWeights.EtaleCohomologyOfVarieties.exists_isCohomology ℓ CharactersWithLocalConditions.Qb Y.variety.sp i
    obtain ⟨e, -⟩ := (R.top Y.g i).2
    have : Module.Finite ℚ_[ℓ] (cohomology Y.g ℓ i).V := .of_basis b
    exact .equiv e.symm
  zero := (eventually_gt_atTop (2 * Y.d)).mono fun n hn => space_zero ((R.variety Y n).2.2 hn)
  eq := .of_forall fun n g => (euler_iso (fun i => (R.top Y.g i).2) n g).trans (by
    rw [virtualEulerChar, List.map_singleton, List.sum_singleton, Int.cast_one, one_mul])

end Euler

open Euler in
theorem eulerCharacteristic (add : St_Additive) (T : TowerLimitLaws) (R : St_Rels) (H : RelativeCohomologyLawsAllRings) (exc : ExcisionOverField) (dev : St_Devissage) : St_Euler := by
  intro k _ X f _
  have hf : IsSeparatedOfFiniteType f := ⟨inferInstance, inferInstance, inferInstance⟩
  obtain ⟨⟨d, hd⟩, dev⟩ := dev k f hf
  obtain ⟨L, h⟩ := dev True (fun _ _ f U => ∃ L, ∀ (ℓ : ℕ) [Fact ℓ.Prime], Good (relTower f U ℓ) (virtualEulerChar ℓ L))
    { bot := fun _ _ => ⟨[], fun ℓ _ => .bot fun i _ => (H _).bot _ _ i rfl⟩
      mono := fun _ _ _ => id
      mid := fun f _ _ _ _ _ t ⟨L, h⟩ ⟨L', h'⟩ => ⟨_, fun ℓ _ => virtualEulerChar_append (ℓ := ℓ) L L' ▸ (h ℓ).mid (T _ ℓ) add (isLES_relTower_of_isTriple (R k ℓ) f t) (h' ℓ)⟩
      left := fun f _ _ _ _ _ t ⟨L', h'⟩ ⟨L, h⟩ => ⟨_, fun ℓ _ => virtualEulerChar_append_neg (ℓ := ℓ) L L' ▸ (h ℓ).left (T _ ℓ) add (isLES_relTower_of_isTriple (R k ℓ) f t) (h' ℓ)⟩
      exc := fun f π V hf _ p e ⟨L, h⟩ => ⟨L, fun ℓ _ => (h ℓ).iso (T _ ℓ) fun i => ⟨_, (R k ℓ).pull π rfl V _ i le_rfl, exc k ℓ f π V hf.1 p e i⟩⟩
      base := fun Y _ j _ hj => ⟨_, fun ℓ _ => (variety (R k ℓ) Y).iso (T _ ℓ) fun i =>
        have := hj trivial
        have := ((R k ℓ).preimage (f := Y.g) j rfl ⊤).2.1.isIso_snd_of_isIso
        (T _ ℓ).trans ((T _ ℓ).symm ⟨_, (R k ℓ).pull j rfl ⊤ ⊤ i le_top, fun _ => pull_bijective (H _) _ _ i⟩) ((R k ℓ).top Y.g i).1⟩ }
    ⟨hf, fun _ => inferInstance⟩ d ⊤ ((topologicalKrullDim_subspace_le X (⊤ : X.Opens)).trans hd)
  exact ⟨L, fun ℓ _ => (h ℓ).eq.mono fun n e g => (euler_iso (fun i => ((R k ℓ).top f i).2) n g).symm.trans
    ((euler_iso (fun i => ((T _ ℓ).iso ((R k ℓ).top f i).1).1) n g).symm.trans (e g))⟩

end MainClauses.ArithmeticGeometry.Proper
