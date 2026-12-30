import Gln.Motives.AbelianVarieties.ClassicalResults.Curves.DivisionTower.Defs

noncomputable section
namespace AbelianMotives.ClassicalResults₂.Curves
open ShtukaTheory.Abelian Matrix Polynomial Real

theorem exists_algHom_of_isIntegral {k R : Type} [Field k] [IsAlgClosed k] [CommRing R] [Algebra k R] (t : R)
    (h : (aeval (R := k) t).toRingHom.IsIntegral) (m : Ideal R) [m.IsMaximal] :
    ∃ χ : R →ₐ[k] k, ∀ x ∈ m, χ x = 0 := by
  let := Ideal.Quotient.field m
  let s := Ideal.Quotient.mkₐ k m t
  have int : (aeval (R := k) s).toRingHom.IsIntegral := by
    have : (aeval (R := k) s).toRingHom = (Ideal.Quotient.mk m).comp (aeval (R := k) t).toRingHom :=
      RingHom.ext fun P => aeval_algHom_apply (Ideal.Quotient.mkₐ k m) t P
    rw [this]
    exact h.trans _ _ (RingHom.isIntegral_of_surjective _ Ideal.Quotient.mk_surjective)
  have alg : IsAlgebraic k s := by
    by_contra tr
    let := (aeval (R := k) s).toRingHom.toAlgebra
    have : Algebra.IsIntegral k[X] (R ⧸ m) := ⟨int⟩
    exact Polynomial.not_isField k (isField_of_isIntegral_of_isField (R := k[X]) (S := R ⧸ m)
      (transcendental_iff_injective.1 tr) (Field.toIsField _))
  obtain ⟨c, hc⟩ := minpoly.mem_range_of_degree_eq_one k s
    (IsAlgClosed.degree_eq_one_of_irreducible k (minpoly.irreducible alg.isIntegral))
  have : (aeval (R := k) s).toRingHom = (algebraMap k (R ⧸ m)).comp (evalRingHom c) :=
    RingHom.ext fun P => by rw [← hc]; exact aeval_algebraMap_apply_eq_algebraMap_eval c P
  rw [this] at int
  have : Algebra.IsIntegral k (R ⧸ m) := ⟨RingHom.IsIntegral.tower_top _ _ int⟩
  refine ⟨(IsAlgClosed.lift : (R ⧸ m) →ₐ[k] k).comp (Ideal.Quotient.mkₐ k m), fun x hx => ?_⟩
  rw [AlgHom.comp_apply, Ideal.Quotient.mkₐ_eq_mk, Ideal.Quotient.eq_zero_iff_mem.2 hx, map_zero]

variable {ℓ : ℕ} [Fact ℓ.Prime] {g r : ℕ}

theorem exists_fixed {C : Tower ℓ g r} {d δ} (G : Generic' C d δ) (int : Integral C) (j : ℕ) (a)
    (h : ¬ ∃ (n : ℕ) (f u : Fin n → C.level j), ∑ i, (C.deck a (f i) - f i) * u i = 1) :
    ∃ χ : C.level j →ₐ[Qbar] Qbar, ∀ f : C.level j, χ ⟨_, G.deck_mem a f.2⟩ = χ f := by
  let D (f : C.level j) : C.level j := ⟨_, G.deck_mem a f.2⟩ - f
  have ne : Ideal.span (Set.range D) ≠ ⊤ := fun e => h <| by
    obtain ⟨n, u, s, hs⟩ := Submodule.mem_span_set'.1 ((Ideal.eq_top_iff_one _).1 e)
    choose f hf using fun i => (s i).2
    refine ⟨n, f, u, ?_⟩
    have := congrArg (C.level j).val hs
    simpa [← hf, D, mul_comm] using this
  obtain ⟨m, hm, le⟩ := Ideal.exists_le_maximal _ ne
  obtain ⟨χ, hχ⟩ := exists_algHom_of_isIntegral (k := Qbar) (⟨C.t, G.t_mem⟩ : C.level j) (fun f => by
    obtain ⟨P, mon, e⟩ := int f
    refine ⟨P, mon, Subtype.val_injective ?_⟩
    have := hom_eval₂ P (aeval (R := Qbar) (⟨C.t, G.t_mem⟩ : C.level j)).toRingHom (C.level j).val.toRingHom f
    refine this.trans (Eq.trans ?_ e)
    congr 1
    exact RingHom.ext fun Q => (aeval_algHom_apply (C.level j).val _ Q).symm) m
  exact ⟨χ, fun f => by rw [← sub_eq_zero, ← map_sub]; exact hχ _ (le (Ideal.subset_span ⟨f, rfl⟩))⟩

theorem exists_int_of_isUnit {B : Matrix (HomologyBasisIndex g) (HomologyBasisIndex g) ℤ_[ℓ]} (h : IsUnit B) (j : ℕ) (a : HomologyBasisIndex g → ℤ_[ℓ]) :
    ∃ (a' : HomologyBasisIndex g → ℤ) (c : HomologyBasisIndex g → ℤ_[ℓ]), a = (B *ᵥ fun i => a' i) + ℓ ^ j • c := by
  obtain ⟨B', e⟩ := h.exists_right_inv
  choose c hc using fun i => Ideal.mem_span_singleton.1 (PadicInt.appr_spec j ((B' *ᵥ a) i))
  refine ⟨fun i => ((B' *ᵥ a) i).appr j, B *ᵥ c, ?_⟩
  rw [← mulVec_smul, ← mulVec_add]
  conv_lhs => rw [← one_mulVec a, ← e, ← mulVec_mulVec]
  congr 1
  funext i
  simp [← hc]

theorem lFree (ℓ g r : ℕ) [Fact ℓ.Prime] : DivisionTowerFreeness ℓ g r := by
  intro tr C d δ e period betti T G int ⟨ψ, det, hψ⟩ unit nz pt j a ha
  by_contra h
  obtain ⟨χ, hχ⟩ := exists_fixed G int j a h
  obtain ⟨z, hz, ez⟩ := pt j (e.comp χ.toRingHom) fun c => congrArg e (χ.commutes c)
  obtain ⟨a', c, rfl⟩ := exists_int_of_isUnit unit j a
  obtain ⟨mem, add⟩ := T.point_add a' z hz
  have fix (f : C.level j) : T.point (z + period fun i => a' i) f = T.point z f := by
    have : T.point z (C.deck _ f) = T.point z f := (ez ⟨_, G.deck_mem _ f.2⟩).symm.trans ((congrArg e (hχ f)).trans (ez f))
    rw [add, ← this, ← G.deck_deck, Tower.mem_level.1 f.2]
  have N0 : ℓ ^ j ≠ 0 := NeZero.ne _
  have dvd (b : HomologyBasisIndex g → ℤ) : ((ℓ ^ j : ℕ) : ℤ) ∣ a' ⬝ᵥ ψ *ᵥ b := by
    obtain ⟨i, hi⟩ := nz (z + period fun i => b i / (6 * (ℓ ^ j : ℕ)))
    obtain ⟨th, sh⟩ := tr period ψ hψ (ℓ ^ j) b _ _ N0 (T.isTheta i) (T.isTheta none)
    obtain ⟨n, co, f, -, hf⟩ := T.algebraic th
    have s := sh a' z
    rw [hf _ mem, Finset.sum_congr rfl fun i _ => congrArg _ (fix (f i)), ← hf z hz, eq_comm,
      mul_eq_right₀ (div_ne_zero (mul_ne_zero (Complex.exp_ne_zero _) hi) (T.θ_ne nz z hz)),
      Complex.exp_eq_one_iff] at s
    obtain ⟨k, hk⟩ := s
    refine ⟨k, ?_⟩
    rw [div_eq_iff (Nat.cast_ne_zero.2 N0)] at hk
    have : ((a' ⬝ᵥ ψ *ᵥ b : ℤ) : ℂ) = (ℓ ^ j : ℕ) * k :=
      mul_left_cancel₀ Complex.two_pi_I_ne_zero (by rw [hk]; ring)
    exact_mod_cast this
  have (i : HomologyBasisIndex g) : ((ℓ ^ j : ℕ) : ℤ) ∣ a' i := by
    have := dvd (ψ.adjugate *ᵥ Pi.single i 1)
    rwa [mulVec_mulVec, mul_adjugate, det, one_smul, one_mulVec, dotProduct_single, mul_one] at this
  choose b hb using this
  refine ha ((betti *ᵥ fun i => b i) + c) ?_
  rw [smul_add, ← mulVec_smul]
  congr 2
  funext i
  simp [hb]

end AbelianMotives.ClassicalResults₂.Curves
