import Gln.Reciprocity.FontaineMazur.Character.Trace.Basic

noncomputable section

open Module Polynomial FontaineMazurTheory.Character

namespace FontaineMazurTheory.DeRham.Purity

variable {k m n : Type} [Field k] [Fintype m] [DecidableEq m] [Fintype n] [DecidableEq n]

theorem trace_eq_or_exists {A : Type} [Ring A] [Algebra k A] [Nonempty m] [Nonempty n]
    {π : A →ₐ[k] Matrix m m k} {σ : A →ₐ[k] Matrix n n k} (hπ : Function.Surjective π)
    (hσ : Function.Surjective σ) : (∀ x, (π x).trace = (σ x).trace) ∨ ∃ x, π x = 1 ∧ σ x = 0 := by
  by_cases h : ∀ x, σ x = 0 → π x = 0
  · let e := Ideal.quotientKerAlgEquivOfSurjective hσ
    let φ := (Ideal.Quotient.liftₐ (RingHom.ker σ) π h).comp e.symm.toAlgHom
    have eq (x) : φ (σ x) = π x :=
      congrArg (Ideal.Quotient.liftₐ (RingHom.ker σ) π h) (e.symm_apply_apply (Ideal.Quotient.mk _ x))
    refine .inl fun x => eq x ▸ Matrix.trace_map (AlgEquiv.ofBijective φ ⟨φ.toRingHom.injective, ?_⟩) (σ x)
    exact hπ.forall.2 fun y => ⟨_, eq y⟩
  · push Not at h
    obtain ⟨x, zero, ne⟩ := h
    let I : TwoSidedIdeal (Matrix m m k) := .mk' {a | ∃ x, π x = a ∧ σ x = 0} ⟨0, by simp⟩
      (by rintro _ _ ⟨x, rfl, hx⟩ ⟨y, rfl, hy⟩; exact ⟨x + y, by simp [hx, hy]⟩)
      (by rintro _ ⟨x, rfl, hx⟩; exact ⟨-x, by simp [hx]⟩)
      (by rintro a _ ⟨x, rfl, hx⟩; obtain ⟨a, rfl⟩ := hπ a; exact ⟨a * x, by simp [hx]⟩)
      (by rintro _ a ⟨x, rfl, hx⟩; obtain ⟨a, rfl⟩ := hπ a; exact ⟨x * a, by simp [hx]⟩)
    have mem (a) : a ∈ I ↔ ∃ x, π x = a ∧ σ x = 0 := TwoSidedIdeal.mem_mk' ..
    exact .inr ((mem 1).1 (IsSimpleRing.one_mem_of_ne_zero_mem I ne ((mem _).2 ⟨x, rfl, zero⟩)))

theorem isNilpotent_of_trace_pow [CharZero k] [IsAlgClosed k] {B : Matrix n n k}
    (h : ∀ i : ℕ, (B ^ (i + 1)).trace = 0) : IsNilpotent B := by
  have roots : B.charpoly.roots = .replicate (Fintype.card n) 0 := Linear.eq_of_powerSums fun i => by
    rw [← Linear.trace_pow]
    cases i <;> simp [h]
  have := B.aeval_self_charpoly
  rw [(IsAlgClosed.splits _).eq_prod_roots_of_monic B.charpoly_monic, roots] at this
  exact ⟨Fintype.card n, by simpa using this⟩

section Monoid

variable {Γ : Type} [Monoid Γ] (ρ : Γ →* Matrix m m k)

abbrev action : MonoidAlgebra k Γ →ₐ[k] Matrix m m k := MonoidAlgebra.lift k _ _ ρ

def separated : AddSubmonoid (Γ → k) where
  carrier := {f | ∃ (x : MonoidAlgebra k Γ) (F : Dual k (MonoidAlgebra k Γ)), action ρ x = 1 ∧
    (∀ g, F (.of k Γ g) = f g) ∧ ∀ a b, F (a * x * b) = 0}
  zero_mem' := ⟨1, 0, by simp⟩
  add_mem' := by
    rintro f f' ⟨x, F, one, eq, zero⟩ ⟨x', F', one', eq', zero'⟩
    refine ⟨x * x', F + F', by rw [map_mul, one, one', one_mul], fun g => congrArg₂ (· + ·) (eq g) (eq' g),
      fun a b => ?_⟩
    simpa [mul_assoc] using congrArg₂ (· + ·) (zero a (x' * b)) (zero' (a * x) b)

variable {ρ} {σ : Γ →* Matrix n n k}

theorem action_surjective (h : Submodule.span k (Set.range ρ) = ⊤) : Function.Surjective (action ρ) :=
  (LinearMap.range_eq_top (f := (action ρ).toLinearMap)).1 <| top_le_iff.1 <| h.ge.trans <|
    Submodule.span_le.2 <| Set.range_subset_iff.2 fun g => ⟨.of k Γ g, by simp⟩

theorem trace_eq_or_separated [Nonempty m] [Nonempty n] (hρ : Submodule.span k (Set.range ρ) = ⊤)
    (hσ : Submodule.span k (Set.range σ) = ⊤) :
    (∀ g, (ρ g).trace = (σ g).trace) ∨ (fun g => (σ g).trace) ∈ separated ρ :=
  (trace_eq_or_exists (action_surjective hρ) (action_surjective hσ)).imp
    (fun h g => by simpa using h (.of k Γ g)) fun ⟨x, one, zero⟩ =>
      ⟨x, Matrix.traceLinearMap n k k ∘ₗ (action σ).toLinearMap, one, by simp, by simp [zero]⟩

theorem trace_notMem_separated [CharZero k] [IsAlgClosed k] [Nonempty m] (L : Dual k (Matrix n n k))
    (h : ∀ g, (ρ g).trace = L (σ g)) : (fun g => (σ g).trace) ∉ separated ρ := by
  rintro ⟨x, F, one, eq, zero⟩
  have all (y) : F y = (action σ y).trace ∧ (action ρ y).trace = L (action σ y) := by
    induction y using MonoidAlgebra.induction_on
    · exact ⟨by simpa using eq _, by simpa using h _⟩
    all_goals simp [*]
  obtain ⟨N, nil⟩ := isNilpotent_of_trace_pow (B := action σ x) fun i => by
    rw [← map_pow, ← (all _).1, ← zero (x ^ i) 1, mul_one, pow_succ]
  simpa [one, nil] using (all (x ^ N)).2

end Monoid

variable [CharZero k] [IsAlgClosed k] {G ι : Type} [Group G] {H : Subgroup G} {τ τ' : G → k}

def IsCoefficientOn (H : Subgroup G) (τ : G → k) (M : G →* Matrix n n k) : Prop :=
  ∃ L : Dual k (Matrix n n k), ∀ g ∈ H, τ g = L (M g)

variable {M : G →* Matrix n n k}

theorem IsCoefficientOn.of_isSummand (h : IsCoefficientOn H τ M) (sum : IsSummand H τ' τ) :
    IsCoefficientOn H τ' M := by
  obtain ⟨L, eq⟩ := h
  refine Submodule.span_induction (p := fun f _ => IsCoefficientOn H f M) ?_ ⟨0, by simp⟩ ?_ ?_ sum.mem_translates
  · rintro _ ⟨a, rfl⟩
    by_cases ha : a ∈ H
    · exact ⟨L ∘ₗ .mulLeft k (M a), fun g hg => by simpa using eq _ (mul_mem ha hg)⟩
    · exact ⟨0, fun g hg => sum.isTrace.zero _ (mt (H.mul_mem_cancel_right hg).1 ha)⟩
  · rintro f f' - - ⟨L, eq⟩ ⟨L', eq'⟩
    exact ⟨L + L', fun g hg => by simp [eq g hg, eq' g hg]⟩
  · rintro c f - ⟨L, eq⟩
    exact ⟨c • L, fun g hg => by simp [eq g hg]⟩

theorem IsCoefficientOn.exists_isSummand (h : IsCoefficientOn H τ M) (irr : IsIrreducibleTrace H τ)
    {s : Finset ι} {T : ι → G → k} (hT : ∀ i, IsTrace H (T i)) (sum : ∀ g ∈ H, (M g).trace = ∑ i ∈ s, T i g) :
    ∃ i, IsSummand H τ (T i) := by
  obtain ⟨L, hL⟩ := h
  obtain ⟨r, pos, ρ, span, eq⟩ := irr.exists_rep
  have : Nonempty (Fin r) := ⟨⟨0, pos⟩⟩
  by_contra! none
  refine trace_notMem_separated (ρ := ρ) (σ := M.comp H.subtype) L (fun g => (eq g).symm.trans (hL g g.2)) ?_
  suffices ∀ i ∈ s, (fun g : H => T i g) ∈ separated ρ by
    convert sum_mem this using 1
    ext g; simpa using sum g g.2
  intro i _
  obtain ⟨N, χ, hχ, total⟩ := (hT i).exists_eq_sum
  suffices ∀ j ∈ Finset.univ, (fun g : H => χ j g) ∈ separated ρ by
    convert sum_mem this using 1
    ext g; simp [total]
  intro j _
  obtain ⟨r', pos', σ, span', eq'⟩ := (hχ j).1.exists_rep
  have : Nonempty (Fin r') := ⟨⟨0, pos'⟩⟩
  simp only [eq']
  refine (trace_eq_or_separated span span').resolve_left fun same => none i ?_
  convert (hχ j).2 using 1
  ext g
  by_cases hg : g ∈ H
  · rw [eq ⟨g, hg⟩, eq' ⟨g, hg⟩, same]
  · rw [irr.zero g hg, (hχ j).1.zero g hg]

end FontaineMazurTheory.DeRham.Purity
