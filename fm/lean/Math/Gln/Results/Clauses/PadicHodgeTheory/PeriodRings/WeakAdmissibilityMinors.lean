import Mathlib

set_option autoImplicit false

open Matrix Module Submodule

namespace MainClauses.ArithmeticGeometry.Ring.WeakA

variable {R L V κ ι : Type} [CommRing R] [Field L] [AddCommGroup V] [Module L V] [Fintype κ] [DecidableEq κ]

omit [DecidableEq κ] in
theorem exists_mul (T : Subring R) {κ' : Type} (y : Matrix κ' ι R) (z : Matrix κ ι R) (h : ∀ k, y k ∈ span T (Set.range z)) :
    ∃ C : Matrix κ' κ T, y = C.map T.subtype * z := by
  choose C hC using fun k => (mem_span_range_iff_exists_fun T).1 (h k)
  refine ⟨C, ?_⟩
  ext k x
  rw [← hC k, Finset.sum_apply, mul_apply]
  rfl

theorem minor_span (T : Subring R) (y z : Matrix κ ι R) (h : ∀ k, y k ∈ span T (Set.range z)) (r : κ → ι) :
    ∃ c ∈ T, (y.submatrix id r).det = c * (z.submatrix id r).det := by
  obtain ⟨C, rfl⟩ := exists_mul T y z h
  refine ⟨C.det, C.det.2, ?_⟩
  have : (C.map T.subtype * z).submatrix id r = C.map T.subtype * z.submatrix id r := rfl
  rw [this, det_mul]
  exact congrArg (· * _) (T.subtype.map_det C).symm

theorem minor_ne [Fintype ι] [Nontrivial R] (z : Matrix κ ι R) (Q : Matrix ι κ R) (h : z * Q = 1) :
    ∃ r : κ → ι, (z.submatrix id r).det ≠ 0 := by
  classical
  by_contra! H
  have e : (z * Q)ᵀ = fun k => ∑ i, Q i k • zᵀ i := by
    ext k l; simp [mul_apply, Finset.sum_apply, mul_comm]
  have : (z * Q)ᵀ.det = 0 := by
    rw [e]
    refine ((detRowAlternating (R := R) (n := κ)).toMultilinearMap.map_sum _).trans (Finset.sum_eq_zero fun r _ => ?_)
    rw [MultilinearMap.map_smul_univ]
    have : (detRowAlternating (R := R) (n := κ)).toMultilinearMap (fun k => zᵀ (r k)) = 0 := (det_transpose _).trans (H r)
    rw [this, smul_zero]
  simp [h] at this

theorem der_det (D : R →+ R) (hD : ∀ x y, D (x * y) = x * D y + y * D x) (Y A : Matrix κ κ R) (h : Y.map D = A * Y) :
    D Y.det = A.trace * Y.det := by
  have h1 : D 1 = 0 := by simpa using hD 1 1
  let f : R →+* DualNumber R :=
    { toFun := fun x => .inl x + .inr (D x)
      map_one' := by simp [h1]
      map_zero' := by simp
      map_mul' := fun x y => by ext <;> simp [hD, mul_comm]
      map_add' := fun x y => by ext <;> simp }
  have e : Y.map f = (1 + (DualNumber.eps : DualNumber R) • A.map (algebraMap _ _)) * Y.map (algebraMap R _) := by
    rw [Matrix.add_mul, Matrix.one_mul, Matrix.smul_mul, ← Matrix.map_mul, ← h]
    ext i j <;> simp [f, TrivSqZeroExt.algebraMap_eq_inl]
  have e2 := f.map_det Y
  rw [RingHom.mapMatrix_apply, e, det_mul, det_one_add_smul, DualNumber.eps_pow_two, mul_zero, add_zero,
    ← AddMonoidHom.map_trace, ← RingHom.mapMatrix_apply, ← RingHom.map_det] at e2
  simpa [f, TrivSqZeroExt.algebraMap_eq_inl, mul_comm] using congrArg TrivSqZeroExt.snd e2

theorem select [Finite ι] (T : Subring R) (f : L →+* R) (U : Subfield L) (hU : ∀ a ∈ U, f a ∈ T) (W : Submodule T (ι → R))
    (G : Set (ι → R)) (hG : ∀ v ∈ G, v ∈ W) (β b : ι → L) (hβ : ∀ x, β x ∈ U) (hb : ∀ x, b x ∈ U)
    (e : ∀ x x', β x = β x' → b x = b x') (st : ∀ v ∈ G, (fun x => f (β x) * v x) ∈ G) (v) (hv : v ∈ G) :
    (fun x => f (b x) * v x) ∈ W := by
  classical
  have := Fintype.ofFinite ι
  let β' : ι → U := fun x => ⟨β x, hβ x⟩
  have h1 : ∀ P : Polynomial U, (fun x => f (P.eval (β' x) : U) * v x) ∈ W := fun P => by
    induction P using Polynomial.induction_on' with
    | add P Q h h' => convert W.add_mem h h' using 1; ext x; simp [add_mul]
    | monomial k c =>
      have : (fun x => f (β x) ^ k * v x) ∈ G := by
        induction k with
        | zero => simpa using hv
        | succ k ih => convert st _ ih using 1; ext x; ring
      convert W.smul_mem ⟨f c, hU _ c.2⟩ (hG _ this) using 1
      ext x; simp [β', Subring.smul_def, mul_assoc]
  let r : U → U := fun u => if h : ∃ x, β' x = u then ⟨b h.choose, hb _⟩ else 0
  convert h1 (Lagrange.interpolate (Finset.univ.image β') id r) using 4 with x
  have := Lagrange.eval_interpolate_at_node (s := Finset.univ.image β') (v := id) r (Set.injOn_id _) (i := β' x) (by simp)
  have hx : ∃ x', β' x' = β' x := ⟨x, rfl⟩
  rw [id] at this
  rw [this]
  simp only [r, dif_pos hx]
  exact e _ _ (congrArg Subtype.val hx.choose_spec).symm

theorem adapted (M : Submodule L V) [FiniteDimensional L M] (F : ℤ → Submodule L V) (hF : Antitone F) (h1 : ∀ x, ∃ i, x ∈ F i)
    (h0 : ∀ x, (∀ i, x ∈ F i) → x = 0) (hκ : Fintype.card κ = finrank L M) :
    ∃ (z : κ → V) (a : κ → ℤ), (∀ k, z k ∈ M ⊓ F (a k)) ∧ (∀ j, M ⊓ F j ≤ span L (z '' {k | j ≤ a k})) ∧
      ∑ k, a k = ∑ᶠ i : ℤ, i * ((finrank L ↥(M ⊓ F i) - finrank L ↥(M ⊓ F (i + 1)) : ℕ) : ℤ) := by
  classical
  set G : ℤ → Submodule L V := fun i => M ⊓ F i with hG
  have an : Antitone G := fun i j h => inf_le_inf_left _ (hF h)
  have fd : ∀ i, FiniteDimensional L (G i) := fun i => finiteDimensional_of_le inf_le_left
  let J : ℤ → ℕ := fun i => finrank L (G i) - finrank L (G (i + 1))
  have ex : ∀ f : ℤ → ℕ, ∃ i, ∀ j, f i ≤ f j := fun f => by
    have h : ∃ d, ∃ i, f i = d := ⟨_, 0, rfl⟩
    obtain ⟨i, hi⟩ := Nat.find_spec h
    exact ⟨i, fun j => hi ▸ Nat.find_min' h ⟨j, rfl⟩⟩
  obtain ⟨hi, hhi⟩ := ex fun i => finrank L (G i)
  obtain ⟨lo', hlo⟩ := ex fun i => finrank L M - finrank L (G i)
  have top : ∀ j, hi ≤ j → G j = ⊥ := fun j hj => eq_bot_iff.2 fun x hx => h0 x fun i => by
    have := eq_of_le_of_finrank_le (an (le_max_left hi i)) (hhi _)
    exact (an (le_max_right hi i) (this ▸ an hj hx)).2
  have bot' : ∀ j, j ≤ lo' → G j = M := fun j hj => le_antisymm inf_le_left fun x hx => by
    obtain ⟨i, hx'⟩ := h1 x
    have h2 := hlo (min lo' i)
    have h3 : finrank L (G (min lo' i)) ≤ finrank L M := finrank_mono inf_le_left
    have h4 : finrank L (G lo') ≤ finrank L M := finrank_mono inf_le_left
    have := eq_of_le_of_finrank_le (an (min_le_left lo' i)) (by omega)
    exact an hj (this ▸ an (min_le_right lo' i) ⟨hx, hx'⟩)
  obtain ⟨lo, lh, bot⟩ : ∃ lo, lo ≤ hi ∧ ∀ j, j ≤ lo → G j = M :=
    ⟨min lo' hi, min_le_right _ _, fun j hj => bot' j (hj.trans (min_le_left _ _))⟩
  have st : ∀ i, ∃ v : Fin (J i) → V, G (i + 1) ⊔ span L (Set.range v) = G i := fun i => by
    obtain ⟨C, c1, c2⟩ := IsModularLattice.exists_disjoint_and_sup_eq (an (by omega : i ≤ i + 1))
    have : FiniteDimensional L C := finiteDimensional_of_le (le_sup_right.trans c2.le)
    have e := finrank_sup_add_finrank_inf_eq (G (i + 1)) C
    rw [c2, c1.eq_bot, finrank_bot] at e
    let b := finBasisOfFinrankEq L C (n := J i) (by simp only [J]; omega)
    refine ⟨C.subtype ∘ b, ?_⟩
    rw [Set.range_comp, ← map_span, b.span_eq, map_subtype_top, c2]
  choose v hv using st
  have cd : ∀ j, j ≤ hi → ∑ i ∈ Finset.Ico j hi, J i = finrank L (G j) := fun j hj => by
    induction j, hj using Int.le_induction_down with
    | base => rw [top hi le_rfl]; simp
    | pred j hj ih =>
      have : Finset.Ico (j - 1) hi = insert (j - 1) (Finset.Ico j hi) := by ext; simp; omega
      have h2 : finrank L (G j) ≤ finrank L (G (j - 1)) := finrank_mono (an (by omega))
      rw [this, Finset.sum_insert (by simp), ih]
      simp only [J]; rw [sub_add_cancel]; omega
  let e : κ ≃ Σ i : Finset.Ico lo hi, Fin (J i) := Fintype.equivOfCardEq (by
    rw [hκ, Fintype.card_sigma, ← bot lo le_rfl, ← cd lo lh, ← Finset.sum_coe_sort]; simp)
  refine ⟨fun k => v _ (e k).2, fun k => (e k).1, fun k => (hv _).le (mem_sup_right (subset_span ⟨_, rfl⟩)), fun j => ?_, ?_⟩
  · rcases le_total j hi with hj | hj
    · induction j, hj using Int.le_induction_down with
      | base => exact (top hi le_rfl).le.trans bot_le
      | pred j hj ih =>
        have ih' := ih.trans (span_mono (Set.image_mono
          (show {k | j ≤ ((e k).1 : ℤ)} ⊆ {k | j - 1 ≤ ((e k).1 : ℤ)} from fun k hk => by simp at hk ⊢; omega)))
        by_cases hl : j ≤ lo
        · exact ((bot (j - 1) (by omega)).trans (bot j hl).symm).le.trans ih'
        · refine (hv (j - 1)).ge.trans (sup_le (by rwa [sub_add_cancel]) (span_mono ?_))
          rintro _ ⟨q, rfl⟩
          obtain ⟨k, hk⟩ := e.surjective ⟨⟨j - 1, by simp; omega⟩, q⟩
          refine ⟨k, by simp [hk], ?_⟩
          exact congrArg (fun x : Σ i : Finset.Ico lo hi, Fin (J i) => v _ x.2) hk
    · exact (top j hj).le.trans bot_le
  · rw [e.sum_comp fun x => (x.1 : ℤ), Fintype.sum_sigma, finsum_eq_sum_of_support_subset (s := Finset.Ico lo hi),
      ← Finset.sum_coe_sort (Finset.Ico lo hi)]
    · simp [mul_comm, J, G]
    · intro i h
      by_contra hn
      apply h
      change i * (J i : ℤ) = 0
      have : J i = 0 := by
        simp only [Finset.coe_Ico, Set.mem_Ico] at hn
        simp only [J]
        by_cases hl : i < lo
        · rw [bot i (by omega), bot (i + 1) (by omega), Nat.sub_self]
        · rw [top i (by omega)]; simp
      simp [this]

theorem right_inv [Fintype ι] (z : κ → V) (hz : LinearIndependent L z) (w : ι → V) (h : ∀ k, z k ∈ span L (Set.range w)) :
    ∃ (P : Matrix κ ι L) (Q : Matrix ι κ L), (∀ k, z k = ∑ i, P k i • w i) ∧ P * Q = 1 := by
  choose P hP using fun k => (mem_span_range_iff_exists_fun L).1 (h k)
  obtain ⟨π, hπ⟩ := (Fintype.linearCombination L z).exists_leftInverse_of_injective
    (LinearMap.ker_eq_bot.2 hz.fintypeLinearCombination_injective)
  refine ⟨Matrix.of P, Matrix.of fun i => π (w i), fun k => (hP k).symm, ?_⟩
  ext k l
  have := congrFun (LinearMap.congr_fun hπ (Pi.single k 1)) l
  rw [LinearMap.comp_apply, Fintype.linearCombination_apply_single, one_smul, ← hP k] at this
  simpa [mul_apply, one_apply, Pi.single_apply, eq_comm, Finset.sum_apply] using this

theorem primitive {F : Type} [Field F] [Algebra F L] [IsGalois F L] (K : IntermediateField F L) [FiniteDimensional F K] :
    ∃ α ∈ K, ∀ g h : L ≃ₐ[F] L, g α = h α → g⁻¹ * h ∈ K.fixingSubgroup := by
  obtain ⟨α, hα⟩ := Field.exists_primitive_element F K
  refine ⟨α, α.2, fun g h e => (IntermediateField.mem_fixingSubgroup_iff _ _).2 fun x hx => ?_⟩
  have : (g.toAlgHom.comp K.val) = h.toAlgHom.comp K.val :=
    (Field.primitive_element_iff_algHom_eq_of_eval' F L (fun x => by
      rw [IntermediateField.minpoly_eq]; exact Normal.splits inferInstance _) α).1 hα e
  have := AlgHom.congr_fun this ⟨x, hx⟩
  change g x = h x at this
  simp [← this]

theorem cosets {F : Type} [Field F] [Algebra F L] [IsGalois F L] (K₀ K : IntermediateField F L) (le : K₀ ≤ K)
    [FiniteDimensional F K] : ∃ (f e : ℕ) (g : Fin f × Fin e → L ≃ₐ[F] L), f = finrank F K₀ ∧ e * f = finrank F K ∧
      (∃ α ∈ K, Function.Injective fun j => g j α) ∧ ∃ α ∈ K₀, ∀ j j', g j α = g j' α ↔ j.1 = j'.1 := by
  have : FiniteDimensional F K₀ := FiniteDimensional.of_injective (IntermediateField.inclusion le).toLinearMap
    (IntermediateField.inclusion_injective le)
  have e0 := K₀.finrank_eq_fixingSubgroup_index
  have e1 := (Subgroup.relIndex_mul_index (IntermediateField.fixingSubgroup_le le)).trans K.finrank_eq_fixingSubgroup_index.symm
  have p1 : 0 < finrank F K := finrank_pos
  let u := (Nat.equivFinOfCardPos (α := _ ⧸ K₀.fixingSubgroup) (fun h => by rw [Subgroup.index, h] at e1; omega)).symm
  let w := (Nat.equivFinOfCardPos (α := _ ⧸ K.fixingSubgroup.subgroupOf K₀.fixingSubgroup)
    (fun h => by rw [Subgroup.relIndex, Subgroup.index, h] at e1; omega)).symm
  obtain ⟨α, a1, a2⟩ := primitive K
  obtain ⟨β, b1, b2⟩ := primitive K₀
  have k : ∀ i s i' s', ((u i).out * (w s).out.1)⁻¹ * ((u i').out * (w s').out.1) ∈ K₀.fixingSubgroup → i = i' := fun i s i' s' h => by
    apply u.injective
    rw [← (u i).out_eq', ← (u i').out_eq']
    refine QuotientGroup.eq.2 ?_
    convert mul_mem (mul_mem (w s).out.2 h) (inv_mem (w s').out.2) using 1
    group
  refine ⟨_, _, fun j => (u j.1).out * (w j.2).out.1, e0.symm, e1, ⟨α, a1, ?_⟩, β, b1, fun j j' => ⟨fun h => k _ _ _ _ (b2 _ _ h), fun h => ?_⟩⟩
  · rintro ⟨i, s⟩ ⟨i', s'⟩ h
    have h2 := a2 _ _ h
    obtain rfl := k _ _ _ _ (IntermediateField.fixingSubgroup_le le h2)
    refine Prod.ext rfl (w.injective ?_)
    rw [← (w s).out_eq', ← (w s').out_eq']
    refine QuotientGroup.eq.2 (Subgroup.mem_subgroupOf.2 ?_)
    convert h2 using 1
    simp [mul_assoc]
  · simp only [AlgEquiv.mul_apply, h, (IntermediateField.mem_fixingSubgroup_iff _ _).1 (Subtype.prop _) β b1]

end MainClauses.ArithmeticGeometry.Ring.WeakA
