import Gln.Reciprocity.FontaineMazur.Automorphy.HasseWeil.SerreGammaFactor.HodgeTate.Defs
import Gln.Reciprocity.FontaineMazur.Comparison.HodgeTate.Reformulation

open Matrix Topology Filter TensorProduct
open FontaineMazurTheory.Checks.NonnegWeightExamples (completedAction)
open scoped FontaineMazurTheory.Checks.NonnegWeightExamples

noncomputable section

namespace FontaineMazurTheory.Checks.SerreFactorWeights

variable {F : Type} [Field F] [NumberField F] {ℓ r : ℕ} [Fact ℓ.Prime] {ρ : Gal(AlgebraicClosure F/F) →* GL (Fin r) (PadicAlgCl ℓ)}
  {e : AlgebraicClosure F →+* PadicAlgCl ℓ} {h h' : Multiset ℕ} {g : Gal(PadicAlgCl ℓ/ℚ_[ℓ])} {σ : Gal(AlgebraicClosure F/F)}

theorem completionMap_eq (g : Gal(PadicAlgCl ℓ/ℚ_[ℓ])) (z : ℂ_[ℓ]) : UniformSpace.Completion.map g z = completedAction g z := rfl

theorem completionMap_iff (f : ℂ_[ℓ] → ℂ_[ℓ]) :
    f = UniformSpace.Completion.map g ↔ Continuous f ∧ ∀ x : PadicAlgCl ℓ, f x = (g x : PadicAlgCl ℓ) :=
  ⟨fun eq => eq ▸ ⟨UniformSpace.Completion.continuous_map, NonnegWeightExamples.smul_coe g⟩, fun ⟨cont, eq⟩ =>
    UniformSpace.Completion.ext cont UniformSpace.Completion.continuous_map fun x => (eq x).trans (NonnegWeightExamples.smul_coe g x).symm⟩

def cyclo (g : Gal(PadicAlgCl ℓ/ℚ_[ℓ])) : ℂ_[ℓ] := algebraMap ℚ_[ℓ] ℂ_[ℓ] (cyclotomicCharacter (PadicAlgCl ℓ) ℓ g.toRingEquiv).val

theorem cyclo_ne_zero (g : Gal(PadicAlgCl ℓ/ℚ_[ℓ])) : cyclo g ≠ 0 := (_root_.map_ne_zero _).2 (PadicInt.coe_ne_zero.2 (Units.ne_zero _))

theorem cyclo_mul (g u : Gal(PadicAlgCl ℓ/ℚ_[ℓ])) : cyclo (g * u) = cyclo g * cyclo u := by
  unfold cyclo
  rw [show (g * u).toRingEquiv = g.toRingEquiv * u.toRingEquiv from rfl, map_mul, Units.val_mul, PadicInt.coe_mul, map_mul]

theorem cyclo_eq (comm : ∀ y, e (σ y) = g (e y)) : cyclo g = algebraMap ℚ_[ℓ] ℂ_[ℓ] (TateTwistExamples.chi F ℓ σ).val := by
  refine congrArg (fun u : ℤ_[ℓ] => algebraMap ℚ_[ℓ] ℂ_[ℓ] u) (PadicInt.ext_of_toZModPow.1 fun n => ?_)
  obtain ⟨ζ, hζ⟩ := HasEnoughRootsOfUnity.exists_primitiveRoot (AlgebraicClosure F) (ℓ ^ n)
  have prim := hζ.map_of_injective e.injective
  refine ZMod.val_injective _ (prim.pow_inj (ZMod.val_lt _) (ZMod.val_lt _) ?_)
  rw [← cyclotomicCharacter.spec ℓ g.toRingEquiv _ prim.pow_eq_one, ← map_pow e]
  exact (comm ζ).symm.trans (congrArg e (cyclotomicCharacter.spec ℓ σ.toRingEquiv _ hζ.pow_eq_one))

variable (e) in
theorem eventually_restricts : ∀ᶠ g : Gal(PadicAlgCl ℓ/ℚ_[ℓ]) in 𝓝 1, ∃ σ : Gal(AlgebraicClosure F/F), ∀ y, e (σ y) = g (e y) :=
  mem_of_superset ((DeRhamExamples.localField e).fixingSubgroup_isOpen.mem_nhds (one_mem _)) fun g => (DeRhamExamples.exists_restriction_iff e g).2

theorem tate_near_one (e : AlgebraicClosure F →+* PadicAlgCl ℓ) {n : ℤ} {z : ℂ_[ℓ]} (ne : z ≠ 0)
    (near : ∀ᶠ g : Gal(PadicAlgCl ℓ/ℚ_[ℓ]) in 𝓝 1, cyclo g ^ n * completedAction g z = z) : n = 0 := by
  classical
  let act (g : Gal(PadicAlgCl ℓ/ℚ_[ℓ])) (y : ℂ_[ℓ]) := cyclo g ^ n * completedAction g y
  have mul (g u y) : act (g * u) y = act g (act u y) := by
    have fixed : completedAction g (cyclo u) = cyclo u := (completedAction g).commutes _
    have comp : completedAction (g * u) y = completedAction g (completedAction u y) := mul_smul g u y
    simp only [act, map_mul, map_zpow₀, fixed, comp, cyclo_mul, mul_zpow, mul_assoc]
  have const : IsLocallyConstant (act · z) := (IsLocallyConstant.iff_eventually_eq _).2 fun g => by
    rw [← map_mul_left_nhds_one g, eventually_map]
    exact near.mono fun u eq => (mul g u z).trans (congrArg (act g) eq)
  obtain ⟨O, hO⟩ := const.range_finite.exists_finset
  have inj (g) : Function.Injective (act g) :=
    (mul_right_injective₀ (zpow_ne_zero n (cyclo_ne_zero g))).comp (completedAction g).toRingHom.injective
  have image (g) : O.image (act g) = O := Finset.eq_of_subset_of_card_le (Finset.image_subset_iff.2 fun y mem => by
    obtain ⟨u, rfl⟩ := (hO y).1 mem
    exact (hO _).2 ⟨g * u, mul g u z⟩) (Finset.card_image_of_injective O (inj g)).ge
  have card : (O.card : ℤ) ≠ 0 := Nat.cast_ne_zero.2 (Finset.card_ne_zero_of_mem ((hO _).2 ⟨1, rfl⟩))
  by_contra zero
  refine Finset.prod_ne_zero_iff.2 (fun y mem => ?_) (NonnegWeightExamples.tate e (mul_ne_zero zero card) (∏ y ∈ O, y) fun g => ?_)
  · obtain ⟨u, rfl⟩ := (hO y).1 mem
    exact mul_ne_zero (zpow_ne_zero n (cyclo_ne_zero u)) ((_root_.map_ne_zero _).2 ne)
  · conv_rhs => rw [← image g.1, Finset.prod_image (inj g.1).injOn]
    rw [map_zpow₀, ← cyclo_eq (DeRhamExamples.restrict_spec e g), Finset.prod_mul_distrib, Finset.prod_const, map_prod, _root_.zpow_mul, zpow_natCast]

variable (ρ e) in
def weightVectors (n : ℤ) : Set (Fin r → ℂ_[ℓ]) :=
  {v | ∀ᶠ g : Gal(PadicAlgCl ℓ/ℚ_[ℓ]) in 𝓝 1, ∀ σ : Gal(AlgebraicClosure F/F), (∀ y, e (σ y) = g (e y)) →
    cyclo g ^ n • ((ρ σ).val.map (algebraMap _ ℂ_[ℓ]) *ᵥ fun i => completedAction g (v i)) = v}

theorem repr_semilinear {k C : Type} [Field k] [Field C] [Algebra k C] (x : Module.Basis (Fin r) C (Fin r → C)) (τ : C →ₐ[k] C)
    {M : Matrix (Fin r) (Fin r) C} {c : Fin r → C} (eq : ∀ j, M *ᵥ (fun i => τ (x j i)) = c j • x j) {d : C} {v : Fin r → C}
    (fixed : d • (M *ᵥ fun i => τ (v i)) = v) (j) : d * c j * τ (x.repr v j) = x.repr v j := by
  have sum : (fun i => τ (v i)) = ∑ j, τ (x.repr v j) • fun i => τ (x j i) := by
    ext i
    conv_lhs => rw [← x.sum_repr v]
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, map_sum, map_mul]
  simp only [sum, mulVec_sum, mulVec_smul, eq, Finset.smul_sum, smul_smul] at fixed
  conv_rhs => rw [← fixed, x.repr_sum_self]
  ring

theorem weights_count (H : HasTateWeights ρ e h) (n : ℤ) :
    Module.finrank ℂ_[ℓ] (Submodule.span ℂ_[ℓ] (weightVectors ρ e n)) = (h.map (Nat.cast : ℕ → ℤ)).count n := by
  obtain ⟨x, a, rfl, near⟩ := H
  change ∀ᶠ g : Gal(PadicAlgCl ℓ/ℚ_[ℓ]) in 𝓝 1, ∃ σ : Gal(AlgebraicClosure F/F), (∀ y, e (σ y) = g (e y)) ∧ ∀ j,
    (ρ σ).val.map (algebraMap _ ℂ_[ℓ]) *ᵥ (fun i => completedAction g (x j i)) = (cyclo g)⁻¹ ^ a j • x j at near
  have span : Submodule.span ℂ_[ℓ] (weightVectors ρ e n) = Submodule.span ℂ_[ℓ] (Set.range (x ∘ (Subtype.val : {j // n = a j} → Fin r))) := by
    rw [Set.range_comp, Subtype.range_coe_subtype]
    refine le_antisymm (Submodule.span_le.2 fun v mem => x.mem_span_image.2 fun j ne => ?_) (Submodule.span_mono ?_)
    · refine sub_eq_zero.1 (tate_near_one e (Finsupp.mem_support_iff.1 ne) ((near.and mem).mono fun g ⟨⟨σ, comm, eq⟩, fixed⟩ => ?_))
      rw [zpow_sub₀ (cyclo_ne_zero g), zpow_natCast, div_eq_mul_inv, ← inv_pow]
      exact repr_semilinear x _ eq (fixed σ comm) j
    · rintro _ ⟨j, rfl, rfl⟩
      refine near.mono fun g ⟨σ, comm, eq⟩ σ' comm' => ?_
      obtain rfl : σ = σ' := AlgEquiv.ext fun y => e.injective ((comm y).trans (comm' y).symm)
      rw [eq, smul_smul, zpow_natCast, ← mul_pow, mul_inv_cancel₀ (cyclo_ne_zero g), one_pow, one_smul]
  rw [span, finrank_span_eq_card (x.linearIndependent.comp _ Subtype.val_injective), Multiset.map_map, Multiset.count_map, Fintype.card_subtype]
  rfl

theorem weights_unique (H : HasTateWeights ρ e h) (H' : HasTateWeights ρ e h') : h = h' :=
  Multiset.map_injective (Nat.cast_injective (R := ℤ)) (Multiset.ext' fun n => (weights_count H n).symm.trans (weights_count H' n))

theorem total_eq_sum (H : HasTotalWeights ρ h) {k : (F →+* PadicAlgCl ℓ) → Multiset ℕ}
    (all : ∀ e, HasTateWeights ρ e (k (e.comp (algebraMap F _)))) : h = ∑ τ, k τ := by
  obtain ⟨k', all', rfl⟩ := H
  refine Finset.sum_congr rfl fun τ _ => ?_
  obtain ⟨e, rfl⟩ : ∃ e : AlgebraicClosure F →+* PadicAlgCl ℓ, e.comp (algebraMap F _) = τ := by
    let := τ.toAlgebra
    exact ⟨_, (IsAlgClosed.lift : AlgebraicClosure F →ₐ[F] PadicAlgCl ℓ).comp_algebraMap⟩
  exact weights_unique (all' e) (all e)

theorem total_unique (H : HasTotalWeights ρ h) (H' : HasTotalWeights ρ h') : h = h' := by
  obtain ⟨k, all, rfl⟩ := H'
  exact total_eq_sum H all

theorem total_eq (H : HasTotalWeights ρ h) {k : Multiset ℕ} (all : ∀ e, HasTateWeights ρ e k) : h = Module.finrank ℚ F • k := by
  rw [total_eq_sum H (k := fun _ => k) all, Finset.sum_const, Finset.card_univ, NumberField.Embeddings.card]

theorem weights_diagonal (a : Fin r → ℕ)
    (diag : ∀ σ, (ρ σ).val = diagonal fun i => (algebraMap ℚ_[ℓ] (PadicAlgCl ℓ) (TateTwistExamples.chi F ℓ σ).val)⁻¹ ^ a i) (e) :
    HasTateWeights ρ e (Finset.univ.val.map a) := by
  refine ⟨Pi.basisFun _ _, a, rfl, (eventually_restricts e).mono fun g ⟨σ, comm⟩ => ⟨σ, comm, fun j => funext fun i => ?_⟩⟩
  rw [← cyclo, cyclo_eq comm, diag, diagonal_map (map_zero _), mulVec_diagonal, completionMap_eq, map_pow, map_inv₀,
    ← IsScalarTower.algebraMap_apply, Pi.smul_apply, Pi.basisFun_apply, smul_eq_mul]
  obtain rfl | ne := eq_or_ne i j
  · rw [Pi.single_eq_same, map_one]
  · rw [Pi.single_eq_of_ne ne, map_zero, mul_zero, mul_zero]

theorem weights_tate (k : ℕ) (e) : HasTateWeights (TateTwistExamples.tate F ℓ k) e {k} :=
  weights_diagonal (fun _ => k) (fun σ => congrArg diagonal <| funext fun _ => by
    change (algebraMap ℚ_[ℓ] (PadicAlgCl ℓ)).comp PadicInt.Coe.ringHom ((TateTwistExamples.chi F ℓ σ ^ k)⁻¹).val = _
    rw [map_units_inv, Units.val_pow_eq_pow_val, map_pow, inv_pow]
    rfl) e

theorem deRham_tate (k : ℕ) : IsDeRham (TateTwistExamples.tate F ℓ k) := (HodgeTateExamples.tate_example k).2.2.1

theorem exists_eigenbasis {k C I : Type} [Field k] [Field C] [Algebra k C] [Fintype I] (f : C ⊗[k] (Fin r → k) ≃ₗ[C] (I → C)) :
    ∃ (x : Module.Basis (Fin r) C (Fin r → C)) (n : Fin r ≃ I), ∀ (τ : C →ₐ[k] C) (M : Matrix (Fin r) (Fin r) k) (c : I → C),
      (∀ t i, f (TensorProduct.map τ.toLinearMap M.mulVecLin t) i = c i * τ (f t i)) →
      ∀ j, M.map (algebraMap k C) *ᵥ (fun i => τ (x j i)) = c (n j) • x j := by
  classical
  let p := piScalarRight k C C (Fin r)
  let b := (Pi.basisFun C I).map (f.symm.trans p)
  let n := (Pi.basisFun C (Fin r)).indexEquiv b
  refine ⟨b.reindex n.symm, n, fun τ M c eq j => ?_⟩
  have key (t) : M.map (algebraMap k C) *ᵥ (fun i => τ (p t i)) = p (TensorProduct.map τ.toLinearMap M.mulVecLin t) := by
    induction t with
    | zero => ext; simp [mulVec]
    | tmul z v => ext i; simp [p, mulVec, dotProduct, Algebra.smul_def, Finset.sum_mul, mul_assoc]
    | add s t hs ht => simp only [map_add, ← hs, ← ht, ← mulVec_add, Pi.add_apply]; rfl
  have vector : b.reindex n.symm j = p (f.symm (Pi.single (n j) 1)) := by simp [b]
  rw [vector, key, ← p.map_smul]
  refine congrArg p (f.injective (funext fun i => ?_))
  obtain rfl | ne := eq_or_ne i (n j)
  · simp [eq]
  · simp [eq, ne]

theorem weights_of_faltings {I : Type} [Fintype I] (V : Gal(AlgebraicClosure F/F) →* GL (Fin r) ℚ_[ℓ]) (a : I → ℕ)
    (f : ℂ_[ℓ] ⊗[ℚ_[ℓ]] (Fin r → ℚ_[ℓ]) ≃ₗ[ℂ_[ℓ]] (I → ℂ_[ℓ]))
    (equivariant : ∀ (g : Gal(PadicAlgCl ℓ/ℚ_[ℓ])) (σ : Gal(AlgebraicClosure F/F)), (∀ y, e (σ y) = g (e y)) → ∀ t i,
      f (TensorProduct.map (completedAction g).toLinearMap (V σ).val.mulVecLin t) i = (cyclo g)⁻¹ ^ a i * completedAction g (f t i)) :
    HasTateWeights ((GeneralLinearGroup.map (algebraMap ℚ_[ℓ] (PadicAlgCl ℓ))).comp V) e (Finset.univ.val.map a) := by
  obtain ⟨x, n, eigen⟩ := exists_eigenbasis f
  refine ⟨x, a ∘ n, by rw [← Multiset.map_map, Multiset.map_univ_val_equiv], ?_⟩
  refine (eventually_restricts e).mono fun g ⟨σ, comm⟩ => ⟨σ, comm, fun j => ?_⟩
  have matrix : ((GeneralLinearGroup.map (algebraMap ℚ_[ℓ] (PadicAlgCl ℓ))).comp V σ).val.map (algebraMap _ ℂ_[ℓ]) =
      (V σ).val.map (algebraMap ℚ_[ℓ] ℂ_[ℓ]) := Matrix.ext fun i k => (IsScalarTower.algebraMap_apply ℚ_[ℓ] (PadicAlgCl ℓ) ℂ_[ℓ] ((V σ).val i k)).symm
  rw [← cyclo, matrix]
  simp only [completionMap_eq, Function.comp_apply]
  exact eigen (completedAction g) (V σ).val (fun i => (cyclo g)⁻¹ ^ a i) (equivariant g σ comm) j

end FontaineMazurTheory.Checks.SerreFactorWeights
