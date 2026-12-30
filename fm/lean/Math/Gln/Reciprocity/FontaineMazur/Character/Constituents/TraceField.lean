import Gln.Reciprocity.FontaineMazur.Character.Constituents.BoundedRank
import Gln.Reciprocity.FontaineMazur.Character.Lattice.ScaledTrace
import Gln.Reciprocity.FontaineMazur.Boxes.Trace.Lattice

open FontaineMazurTheory.Boxes

namespace FontaineMazurTheory.Character

variable {Ω : Type} [Field Ω] [CharZero Ω] [IsGalois ℚ Ω] {ℓ : ℕ} [Fact ℓ.Prime] {bad : Finset ℕ}
  {H : Subgroup Gal(Ω/ℚ)} {w : ℕ} {τ τ' : Gal(Ω/ℚ) → PadicAlgCl ℓ}

theorem IsPureTrace.finite_image_pow (h : IsPureTrace bad H w τ) (q j : ℕ) :
    ((fun φ => τ (φ ^ j)) '' {φ | IsGoodFrobenius bad q φ}).Finite := by
  rcases Set.eq_empty_or_nonempty {φ : Gal(Ω/ℚ) | IsGoodFrobenius bad q φ} with e | ⟨φ, hφ⟩
  · simp [e]
  have := H.quotient_finite_of_isOpen h.isOpen
  have := inertiaOutside_normal (Ω := Ω) (bad := bad)
  refine (Set.finite_range fun x : _ ⧸ H => τ (x.out⁻¹ * φ ^ j * x.out)).subset ?_
  rintro _ ⟨φ', hφ', rfl⟩
  obtain ⟨γ, σ, hσ, rfl⟩ := IsGoodFrobenius.exists_eq hφ hφ'
  obtain ⟨k, hk⟩ := QuotientGroup.mk_out_eq_mul H γ
  have mem : ((γ⁻¹ * φ * γ) ^ j)⁻¹ * (γ⁻¹ * φ * γ * σ) ^ j ∈ inertiaOutside Ω bad := by
    rw [← QuotientGroup.eq, QuotientGroup.mk_pow, QuotientGroup.mk_pow, QuotientGroup.mk_mul_of_mem _ hσ]
  have pow := conj_pow (i := j) (a := γ⁻¹) (b := φ)
  have eq := h.unramified _ mem ((γ⁻¹ * φ * γ) ^ j)
  rw [inv_inv] at pow
  rw [mul_inv_cancel_left, pow, ← h.isTrace.conj k k.2 (γ⁻¹ * φ ^ j * γ)] at eq
  exact ⟨γ, by simpa [hk, mul_assoc] using eq.symm⟩

theorem IsPureTrace.adic_norm_le (h : IsPureTrace bad H w τ) (g) : ‖τ g‖ ≤ 1 :=
  (dense_goodFrobenius Ω bad).induction (P := fun g => ‖τ g‖ ≤ 1)
    (fun φ ⟨_, hφ⟩ => Adic.norm_integer_le (.id _) ⟨τ φ, pow_one φ ▸ h.isIntegral hφ 1⟩)
    (isClosed_le h.continuous.norm continuous_const) g

variable {B : AdicBase ℓ} {W : FrobeniusSetting Gal(Ω/ℚ)} {T : Trace W B.toBase} {c : B.E}

theorem AdicBase.IsScaled.exists_summand_form (scaled : B.IsScaled bad H w τ c T.τ) (sum : IsSummand H τ' τ) :
    ∃ l : T.rep.M →ₛₗ[B.toCl] PadicAlgCl ℓ, (∀ f, ‖l f‖ ≤ 1) ∧ ∀ g, l (T.rep.ρ g T.vec) = τ' g⁻¹ := by
  have (f) (hf : f ∈ translates fun g => τ g⁻¹) : ∃ l : T.rep.M →ₛₗ[B.toCl] PadicAlgCl ℓ, ∀ g, l (T.rep.ρ g T.vec) = f g := by
    induction hf using Submodule.span_induction with
    | mem _ h =>
      obtain ⟨x, rfl⟩ := h
      exact ⟨(B.j c)⁻¹ • B.toCl.toSemilinearMap.comp (T.eval x⁻¹), fun g => by simp [scaled.toCl_apply, scaled.ne_zero]⟩
    | zero => exact ⟨0, by simp⟩
    | add _ _ _ _ h h' => exact h.elim fun l h => h'.elim fun l' h' => ⟨l + l', by simp [h, h']⟩
    | smul a _ _ h => exact h.elim fun l h => ⟨a • l, by simp [h]⟩
  obtain ⟨l, hl⟩ := this (fun g => τ' g⁻¹) (IsSummand.mem_translates ⟨sum.left.dual, sum.right.dual⟩)
  refine ⟨l, fun f => ?_, hl⟩
  induction T.span_vec.ge (Submodule.mem_top (x := f)) using Submodule.span_induction with
  | mem _ h =>
    obtain ⟨g, rfl⟩ := h
    exact hl g ▸ (scaled.isArithmetic.toIsPureTrace.of_isSummand sum).adic_norm_le _
  | zero => simp
  | add _ _ _ _ h h' => exact map_add l .. ▸ (IsUltrametricDist.norm_add_le_max ..).trans (max_le h h')
  | smul a _ _ h => rw [l.map_smulₛₗ, norm_smul]; exact mul_le_one₀ (B.norm_le_one a) (norm_nonneg _) h

theorem AdicBase.IsScaled.isArithmetic_summand (scaled : B.IsScaled bad H w τ c T.τ)
    (frob : ∀ p φ, W.IsFrob p φ ↔ IsGoodFrobenius bad p φ) (stages : ∀ n, ∃ S : W.Stage, S.level ≤ T.rep.kernel n)
    (sum : IsSummand H τ' τ) : IsArithmetic bad H w τ' := by
  have pure := scaled.isArithmetic.toIsPureTrace.of_isSummand sum
  obtain ⟨l, bound, hl⟩ := scaled.exists_summand_form sum
  have key := exists_card_le (T.isIntegral _) (T.isBalanced T.isBasis_marked) stages (T.isIntegralVector _) bound
  simp only [hl, inv_inv, frob] at key
  obtain ⟨m, hm⟩ := key pure.finite_image_pow
  obtain ⟨b, sub, span, independent⟩ :=
    exists_linearIndependent ℚ {x | ∃ (q j : ℕ) (φ : _), IsGoodFrobenius bad q φ ∧ τ' (φ ^ j) = x}
  choose q j φ good eq using fun x : b => sub x.2
  have : Finite b := by
    by_contra! infinite
    let e := (Fin.valEmbedding (n := m + 1)).trans (Infinite.natEmbedding b)
    simpa using hm _ (q <| e ·) (j <| e ·) (φ <| e ·) (fun _ => good _) (fun _ => pure.isIntegral (good _) _)
      (by simp only [eq]; exact (independent.comp e e.injective).restrict_scalars' ℤ)
  refine ⟨pure, .adjoin ℚ b, IntermediateField.finiteDimensional_adjoin fun x hx => ?_, fun hφ i => ?_⟩
  · obtain ⟨_, i, _, hφ, rfl⟩ := sub hx
    exact (pure.isIntegral hφ i).tower_top
  · exact IntermediateField.algebra_adjoin_le_adjoin ℚ b
      (Algebra.span_le_adjoin ℚ b (span.ge (Submodule.subset_span ⟨_, i, _, hφ, rfl⟩)))

end FontaineMazurTheory.Character
