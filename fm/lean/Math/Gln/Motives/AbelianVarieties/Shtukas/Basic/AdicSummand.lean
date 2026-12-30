import Gln.Motives.AbelianVarieties.Shtukas.Basic.AdicFactors

noncomputable section
namespace ShtukaTheory.Adic
open Function Module Matrix

theorem exists_echelon_of_domain {A κ : Type} [CommRing A] [IsDomain A] [IsPrincipalIdealRing A] [Fintype κ] {r : ℕ}
    (x : κ → Fin r → A) : ∃ P Q : Matrix (Fin r) (Fin r) A, Q * P = 1 ∧ ∀ k (i : Fin r), Fintype.card κ ≤ i → (P *ᵥ x k) i = 0 := by
  let s := Pi.basisFun A (Fin r)
  obtain ⟨n, S⟩ := (Submodule.span A (Set.range x)).smithNormalForm s
  have hn : n ≤ Fintype.card κ := by simpa [Set.finrank, finrank_eq_card_basis S.bN] using finrank_range_le_card (R := A) x
  have hr : n ≤ r := by simpa using Fintype.card_le_of_embedding S.f
  obtain ⟨σ, hσ⟩ := Equiv.Perm.exists_extending_pair S.f (Fin.castLE hr) S.f.injective (Fin.castLE_injective hr)
  let b := S.bM.reindex σ
  refine ⟨b.toMatrix s, s.toMatrix b, Basis.toMatrix_mul_toMatrix_flip _ _, fun k i hi => ?_⟩
  refine (congrFun (s.toMatrix_mulVec_repr b (x k)) i).trans ?_
  rw [Basis.repr_reindex_apply]
  refine S.repr_eq_zero_of_notMem_range ⟨x k, Submodule.subset_span ⟨k, rfl⟩⟩ fun ⟨j, e⟩ => ?_
  rw [Equiv.eq_symm_apply, hσ] at e
  subst e
  exact (hn.trans hi).not_gt j.2

variable {R M κ : Type} [CommRing R] [Adic R] [AddCommGroup M] [Module R M] [Fintype κ] {r : ℕ}

theorem exists_echelon (x : κ → Fin r → R) :
    ∃ P Q : Matrix (Fin r) (Fin r) R, Q * P = 1 ∧ ∀ k (i : Fin r), Fintype.card κ ≤ i → (P *ᵥ x k) i = 0 := by
  choose P Q h z using fun ℓ : Factor R => exists_echelon_of_domain fun k i => proj R ℓ.dvd (x k i)
  choose P' hP using fun i j => exists_proj_eq fun ℓ => P ℓ i j
  choose Q' hQ using fun i j => exists_proj_eq fun ℓ => Q ℓ i j
  refine ⟨of P', of Q', Matrix.ext fun i j => ext_proj fun ℓ => ?_, fun k i hi => ext_proj fun ℓ => ?_⟩
  · simpa [mul_apply, one_apply, hP, hQ] using congr($(h ℓ) i j)
  · simpa [mulVec, dotProduct, hP] using z ℓ k i hi

variable (R) [Module.Free R M] [Module.Finite R M]

theorem exists_basis_repr_eq_zero (x : κ → M) :
    ∃ b : Basis (Fin (finrank R M)) R M, ∀ k (i : Fin _), Fintype.card κ ≤ i → b.repr (x k) i = 0 := by
  let e := (finBasis R M).equivFun
  obtain ⟨P, Q, h, z⟩ := exists_echelon fun k => e (x k)
  exact ⟨.ofEquivFun (e ≪≫ₗ toLin'OfInv h (mul_eq_one_comm.1 h)), z⟩

theorem exists_summand (x : κ → M) : ∃ N N' : Submodule R M, IsCompl N N' ∧ Module.Free R N ∧ Module.Free R N' ∧
    finrank R N = min (finrank R M) (Fintype.card κ) ∧ ∀ k, x k ∈ N := by
  obtain ⟨b, h⟩ := exists_basis_repr_eq_zero R x
  let s : Set (Fin (finrank R M)) := {i | i < Fintype.card κ}
  have B (s : Set (Fin (finrank R M))) : Basis s R (Submodule.span R (b '' s)) :=
    (Basis.span (b.linearIndependent.comp _ Subtype.val_injective)).map (.ofEq _ _ (by rw [Set.image_eq_range]; rfl))
  refine ⟨_, _, b.linearIndependent.isCompl_span_image b.span_eq (isCompl_compl (x := s)), .of_basis (B _), .of_basis (B _), ?_,
    fun k => b.mem_span_image.2 fun i hi => not_le.1 fun le => Finsupp.mem_support_iff.1 hi (h k i le)⟩
  rw [finrank_eq_card_basis (B s), Fintype.card_subtype]
  exact Fin.card_filter_val_lt

variable {R}

theorem free_of_isCompl {N N' : Submodule R M} [Module.Free R N] (h : IsCompl N N') : Module.Free R N' := by
  let b := finBasis R N
  obtain ⟨S, S', c, _, _, e, m⟩ := exists_summand R fun k => (b k : M)
  have le : N ≤ S := by
    rw [← Submodule.comap_subtype_eq_top, eq_top_iff, ← b.span_eq, Submodule.span_le]
    exact Set.range_subset_iff.2 m
  obtain ⟨j, hj⟩ := (finrank_le_iff_exists_linearMap (R := R) (M := S) (M' := N)).1 (by simp [e])
  have inj := OrzechProperty.injective_of_surjective_of_injective j (N.projectionOnto N' h ∘ₗ S.subtype) hj
    fun y => ⟨⟨y, le y.2⟩, by simp⟩
  obtain rfl : N = S := le.antisymm fun y hy => by
    have := @inj ⟨y, hy⟩ ⟨_, le (N.projectionOnto N' h y).2⟩ (Submodule.projectionOnto_apply_left h _).symm
    rw [Subtype.mk.inj this]
    exact Subtype.prop _
  exact .of_equiv ((N.quotientEquivOfIsCompl S' c).symm ≪≫ₗ N.quotientEquivOfIsCompl N' h)

theorem free_quotient {N N' : Submodule R M} [Module.Free R N] (h : IsCompl N N') : Module.Free R (M ⧸ N) :=
  have := free_of_isCompl h
  .of_equiv (N.quotientEquivOfIsCompl N' h).symm

theorem finrank_add_of_isCompl {N N' : Submodule R M} [Module.Free R N] (h : IsCompl N N') :
    finrank R N + finrank R N' = finrank R M := by
  have := free_of_isCompl h
  rw [← finrank_prod, (N.prodEquivOfIsCompl N' h).finrank_eq]

theorem exists_basis_sum {N N' : Submodule R M} (h : IsCompl N N') (b : Basis κ R N) :
    ∃ c : Basis (κ ⊕ Fin (finrank R M - Fintype.card κ)) R M, ∀ k, c (.inl k) = b k := by
  have := Module.Free.of_basis b
  have := free_of_isCompl h
  refine ⟨(b.prod (finBasisOfFinrankEq R N' ?_)).map (N.prodEquivOfIsCompl N' h), by simp⟩
  rw [← finrank_add_of_isCompl h, finrank_eq_card_basis b, Nat.add_sub_cancel_left]

theorem exists_basis_option {g : M} (f : M →ₗ[R] R) (h : f g = 1) :
    ∃ c : Basis (Option (Fin (finrank R M - 1))) R M, c none = g := by
  let e := LinearEquiv.ofLeftInverse (f := .toSpanSingleton R M g) (g := f) fun r => by simp [h]
  obtain ⟨c, hc⟩ := exists_basis_sum (LinearMap.isCompl_of_proj (f := e.toLinearMap ∘ₗ f) e.apply_symm_apply)
    ((Basis.singleton Unit R).map e)
  exact ⟨c.reindex ((Equiv.sumComm _ _).trans (Equiv.optionEquivSumPUnit _).symm),
    (Basis.reindex_apply _ _ _).trans ((hc ()).trans (by simp [e]))⟩

end ShtukaTheory.Adic
