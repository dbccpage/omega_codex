import Gln.Reciprocity.FontaineMazur.Character.Lattice.ScaledTrace
import Gln.Reciprocity.FontaineMazur.Boxes.Trace.Lattice
import Gln.Reciprocity.FontaineMazur.FineMarks.Mark.WeilPolynomials

noncomputable section

open NumberField Polynomial FontaineMazurTheory.Boxes

namespace FontaineMazurTheory.Character

variable {Ω : Type} [Field Ω] [CharZero Ω] {ℓ : ℕ} [Fact ℓ.Prime] {bad : Finset ℕ} {H : Subgroup Gal(Ω/ℚ)} {w : ℕ}
  {τ : Gal(Ω/ℚ) → PadicAlgCl ℓ} {W : FrobeniusSetting Gal(Ω/ℚ)}

variable (bad H w τ) in
structure AdicBase.IsTraceOf (B : AdicBase ℓ) (c : B.E) (T : Boxes.Trace W B.toBase) : Prop extends
    B.IsScaled bad H w τ c T.τ where
  good : ∀ {p φ}, W.IsFrob p φ → IsGoodFrobenius bad p φ
  w_eq : T.w = w
  isTate : IsTate (B.toCl.toMonoidHom.comp T.χ)
  degree_eq : ind H τ 1 = T.degree
  map_poly : ∀ {p φ}, IsGoodFrobenius bad p φ →
    (T.poly p).map (B.j.comp (algebraMap _ _)) = ((eigenvalues (ind H τ) φ).map (X - C ·)).prod

namespace AdicBase.IsTraceOf

variable {B : AdicBase ℓ} {c : B.E} {T : Boxes.Trace W B.toBase} (h : B.IsTraceOf bad H w τ c T)
include h

theorem inertia_le_level (n : ℕ) : inertiaOutside Ω bad ≤ T.level n := fun σ hσ => by
  have one : T.χ σ = 1 := B.toCl_injective <| by
    simpa using (h.isTate.isArithmetic.mono (Finset.singleton_subset_iff.2 h.isArithmetic.ell_mem)).unramified σ hσ 1
  exact T.exists_mem_level.choose_spec n σ (by simp [one]) fun x y => by simp [h.unramified hσ]

theorem level_one_le : T.level 1 ≤ H := fun k hk => by
  obtain ⟨g, unit⟩ := T.primitive
  have zero {x} (hx : x ∉ H) : T.τ x = 0 :=
    B.toCl_injective (by simp [h.toCl_apply, h.isArithmetic.isTrace.zero x hx])
  refine (H.mul_mem_cancel_left (not_imp_comm.1 zero unit.ne_zero)).1 (by_contra fun out => ?_)
  exact B.norm_gen_lt.ne (B.isUnit_iff.1 (isUnit_of_dvd_unit (by simpa [zero out] using T.dvd_τ_sub hk g 1) unit))

theorem conj {k : Gal(Ω/ℚ)} (hk : k ∈ H) (g : Gal(Ω/ℚ)) : T.τ (k⁻¹ * g * k) = T.τ g :=
  B.toCl_injective (by rw [h.toCl_apply, h.toCl_apply, h.isArithmetic.isTrace.conj k hk])

theorem emb_value_pow {σ : PadicAlgCl ℓ →+* ℂ} {ι} (emb : B.embedding ι = σ.comp B.j) {p φ} (hφ : W.IsFrob p φ) (i : ℕ) :
    B.emb (T.value (φ ^ i)) ι = σ (B.j c) * σ (τ (φ ^ i)) := by
  rw [B.emb_apply, emb, ← map_mul, ← h.toCl_apply, ← (T.value_pow_spec hφ i).1, toCl_algebraMap, RingHom.comp_apply]

variable [IsGalois ℚ Ω]

theorem isOpen_level (n : ℕ) : IsOpen (T.level n : Set Gal(Ω/ℚ)) := by
  obtain ⟨d, hd⟩ := T.exists_mem_level
  refine Subgroup.isOpen_of_mem_nhds _ (g := 1) ?_
  filter_upwards [B.eventually_dvd_sub h.continuous (n + d),
    B.eventually_dvd_sub (f := T.χ) h.isTate.isArithmetic.continuous n] with k hτ hχ
  exact hd n k (by simpa using hχ 1 1) hτ

theorem rank_eq : T.rep.rank = Module.finrank (PadicAlgCl ℓ) (translates τ) := h.finrank_span

end AdicBase.IsTraceOf

variable [IsGalois ℚ Ω] [IsAlgClosed Ω]

theorem AdicBase.IsScaled.exists_isTraceOf {B : AdicBase ℓ} {c f} (h : B.IsScaled bad H w τ c f) (W : FrobeniusSetting Gal(Ω/ℚ))
    (good : ∀ {p φ}, W.IsFrob p φ → IsGoodFrobenius bad p φ) :
    ∃ T : Boxes.Trace W B.toBase, B.IsTraceOf bad H w τ c T := by
  have ha := h.isArithmetic
  have := ha.finiteIndex
  have := ha.isTrace.finiteDimensional
  obtain ⟨χ₀, tate⟩ := exists_isTate Ω ℓ
  obtain ⟨χ, hχ⟩ := B.exists_tate tate
  obtain ⟨C, one_le, hC⟩ := h.pure
  choose P hP using h.polynomial
  obtain ⟨r, hr, -⟩ := ha.induce.isTrace.exists_rank
  obtain ⟨s, hs⟩ := exists_finset_determining (translates τ)
  have weil {p φ} (hφ : W.IsFrob p φ) := Fine.isWeil_of_map_eq ha.induce.toIsPureTrace hr (good hφ) (hP p φ (good hφ))
  exact ⟨{
    τ := f, χ, w, bound := C, degree := r, poly := P
    determined := ⟨s, fun m mem zero => B.toClFun_injective <| by
      rw [map_zero]
      exact hs _ (h.span_translates.le (Submodule.subset_span ⟨m, mem, rfl⟩)) fun x hx => by simp [zero x hx]⟩
    primitive := h.exists_isUnit
    χ_frob hφ := B.toCl_injective <| by
      rw [hχ, map_natCast, tate.apply ((good hφ).anti (Finset.singleton_subset_iff.2 ha.ell_mem))]
    bound_pos := one_pos.trans_le one_le
    exists_value hφ i := (hC (good hφ) i).1
    exists_dualValue hφ i := (hC (good hφ) i).2
    monic hφ := (weil hφ).monic
    natDegree_poly hφ := (weil hφ).natDegree_eq
    pure hφ σ z root := (weil hφ).norm_eq σ z ((mem_roots ((weil hφ).monic.map _).ne_zero).2 (by rwa [IsRoot, eval_map]))
    kills hφ := (weil hφ).natDegree_eq ▸ h.cayleyHamilton (hP _ _ (good hφ)) },
    h, good, rfl, by rwa [show B.toCl.toMonoidHom.comp χ = χ₀ from MonoidHom.ext hχ], hr, hP _ _⟩

theorem IsArithmetic.exists_isTraceOf (h : IsArithmetic bad H w τ) (ne : τ ≠ 0) (σ : PadicAlgCl ℓ →+* ℂ)
    (E₀ : IntermediateField ℚ (PadicAlgCl ℓ)) [FiniteDimensional ℚ E₀] {θ : ℝ} (hθ : θ < 1) (W : FrobeniusSetting Gal(Ω/ℚ))
    (good : ∀ {p φ}, W.IsFrob p φ → IsGoodFrobenius bad p φ) :
    ∃ (B : AdicBase ℓ) (ι : InfinitePlace B.E) (c : B.E) (T : Boxes.Trace W B.toBase), B.IsTraceOf bad H w τ c T ∧
      B.embedding ι = σ.comp B.j ∧ (E₀ : Set _) ⊆ Set.range B.j ∧ θ * B.unit < 2 * Real.log ‖B.radix ι‖ := by
  obtain ⟨E₁, _, hE⟩ := h.exists_isScaled ne
  obtain ⟨B, ι, sub, emb, large⟩ := exists_adicBase (E₀ ⊔ E₁) σ hθ
  obtain ⟨c, f, scaled⟩ := hE B fun _ hx => sub (le_sup_right (a := E₀) hx)
  obtain ⟨T, hT⟩ := scaled.exists_isTraceOf W good
  exact ⟨B, ι, c, T, hT, emb, fun _ hx => sub (le_sup_left (b := E₁) hx), large⟩

end FontaineMazurTheory.Character
