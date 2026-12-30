import Gln.GaussianModel.Foundations.SlidingFunctions.Systems.Calculus

noncomputable section
namespace QuaternionForms.Modular
open GaussianFoundations.SlidingFunctions GaussianFoundations.SlidingFunctions.Systems Filter Matrix
open GaussianFoundations.Motives (IsFrobenius InInertia)

variable {r : ℕ}

theorem exists_piece {H : Subgroup GalQ} (π : H →* Matrix (Fin r) (Fin r) ℂ) {x : Fin r → ℂ} (nx : x ≠ 0) :
    ∃ u ∈ pieces H (char π), ∀ a, (∀ g, alg π a *ᵥ π g *ᵥ x = 0) → Systems.shift a u = 0 := by
  let V := Submodule.span ℂ (Set.range fun g => π g *ᵥ x)
  obtain ⟨W, c⟩ := V.exists_isCompl
  obtain ⟨P, m, f, -⟩ := exists_projection c
  have eq {A B : Matrix (Fin r) (Fin r) ℂ} (h : ∀ g, A *ᵥ π g *ᵥ x = B *ᵥ π g *ᵥ x) : A * P = B * P := ext_iff_mulVec.2 fun y => by
    simpa using LinearMap.eqOn_span (f := A.mulVecLin) (g := B.mulVecLin) (Set.forall_mem_range.2 h) (m y)
  replace f (g) : P *ᵥ π g *ᵥ x = π g *ᵥ x := f _ (Submodule.subset_span ⟨g, rfl⟩)
  have s (g) : P * π g * P = π g * P := eq fun g' => by simpa [mul_assoc] using f (g * g')
  have i : P * P = P := by simpa using s 1
  obtain ⟨d, ρ, a, z⟩ := exists_corner π i fun g g' => by have := s g'; simp only [mul_assoc] at this ⊢; rw [this]
  obtain ⟨_, ρ', b, -⟩ := exists_corner π (P := 1 - P) (by simp [mul_sub, sub_mul, i]) fun g g' => by
    rw [show (1 - P) * π g * (1 - P) = (1 - P) * π g by simp [mul_sub, sub_mul, s]]
  obtain ⟨u, k⟩ := (isChar_char ρ).exists_mem (by rw [char_one]; simpa using fun e => nx (by simpa [z e] using (f 1).symm))
  refine ⟨u, ?_, fun c h => (isChar_char ρ).shift_eq_zero ?_ ((isChar_char ρ).mem_translates k)⟩
  · rw [show char π = char ρ + char ρ' by simp [a, b], (isChar_char ρ).pieces_add (isChar_char ρ')]; exact Multiset.mem_add.2 (.inl k)
  · rw [a, shift_entry, eq (B := 0) (by simpa using h)]; simp

variable {ℓ : ℕ} [Fact ℓ.Prime]

theorem exists_motive {ρ : GalQ →* Matrix (Fin r) (Fin r) ℚ_[ℓ]} (c : Continuous ρ) {x : Fin r → ℂ} (nx : x ≠ 0) {a : ℕ → ℂ} {C : ℕ}
    (h : ∀ᶠ p : ℕ in atTop, p.Prime → (∀ g, InInertia p g → ρ g = 1) ∧ ∃ T : Matrix (Fin r) (Fin r) ℤ, |T.trace| ≤ p ^ C ∧
      T.map (↑) *ᵥ x = a p • x ∧ ∀ g, IsFrobenius p g → p + ρ g * ρ g = T.map ((↑) : ℤ → ℚ_[ℓ]) * ρ g) :
    ∃ (S : System ⊥ ℓ) (ι : ℚ_[ℓ] →+* ℂ) (U : Motive S ι),
      ∀ᶠ 𝔮 in cofinite, ∀ σ, IsFrobAt 𝔮 σ → ∀ z ∈ (U.ρ σ).charpoly.roots, z ^ 2 - a (normOf 𝔮) * z + normOf 𝔮 = 0 := by
  obtain ⟨ι⟩ : Nonempty (ℚ_[ℓ] →+* ℂ) := inferInstance
  let H := (⊥ : IntermediateField ℚ Qbar).fixingSubgroup
  have all (g) : g ∈ H := by simp [H]
  let f (g) := (ρ g).trace
  have cf : IsChar H f := isChar_of (ρ ·.1) (by simp) (by simp) (by simp [all]) fun _ => rfl
  have cd := cf.dual.twist (cycloHom ℓ)
  have co : Continuous (f + ⇑(cycloHom ℓ) * dual f) := c.matrix_trace.add (continuous_cycloHom.mul (c.matrix_trace.comp continuous_inv))
  have rel {p : ℕ} {g T} (e : p + ρ g * ρ g = T * ρ g) : ρ g + p • ρ g⁻¹ = T := by
    simpa [add_mul, mul_assoc, ← map_mul, add_comm] using congrArg (· * ρ g⁻¹) e
  have h' := h.and (eventually_ne_atTop ℓ)
  obtain ⟨S, e⟩ := (isSystem_iff (ι := ι) (H := H) |>.2 ⟨_, ⟨IntermediateField.fixingSubgroup_isOpen _, cf.add cd, co, h'.mono fun p k q =>
    have g : IsGood ℓ f p := ⟨q, k.2, (inertia_le_kernel c.matrix_trace).2 fun g i _ => by simp [(k.1 q).1 g i]⟩
    g.add ((isGood_cycloHom q k.2).mul g.dual), C, usual_of_eventually (h'.mono fun p k q g i => by
      obtain ⟨T, b, -, e⟩ := (k.1 q).2
      refine ⟨_, ?_, b⟩
      have := congrArg trace (rel (e g i))
      rw [trace_add, trace_smul] at this
      simpa [f, dual, cycloHom_frob q k.2 i.mod, trace] using this)⟩, rfl⟩).exists_system (k := ⊥) rfl
  let π : H →* Matrix (Fin r) (Fin r) ℂ := ι.mapMatrix.toMonoidHom.comp (ρ.comp H.subtype)
  obtain ⟨u, m, k⟩ := exists_piece π nx
  obtain ⟨U, rfl⟩ := (Links.mem_pieces (S := S) (ι := ι) (u := u)).1 <| by
    rw [e, map_add, ← show char π = along ι f from char_eq (by simp [all]) (by simp [π, f, trace]), (isChar_char π).pieces_add (f' := along ι _) (cd.map ι)]
    exact Multiset.mem_add.2 (.inl m)
  refine ⟨S, ι, U, (tendsto_primeOf.eventually h).mono fun 𝔮 h σ s z m => ?_⟩
  have := Calculus.ideals ⊥
  have q : (primeOf 𝔮).Prime := Ideals.prime_primeOf 𝔮
  have n : normOf 𝔮 = primeOf 𝔮 := by
    have := (Finset.single_le_sum (f := degOf) (by simp) ((Ideals.mem_idealsOver (𝔭 := 𝔮)).2 rfl)).trans (Ideals.sum_degOf_le _)
    rw [Ideals.normOf_eq, (this.trans IntermediateField.finrank_bot.le).antisymm (Ideals.degOf_pos 𝔮), pow_one]
  obtain ⟨T, -, ev, fr⟩ := (h q).2
  replace fr {σ : H} (s : IsFrobAt 𝔮 σ) : π σ + primeOf 𝔮 • π σ⁻¹ = T.map (↑) := by
    obtain ⟨𝔓, i, o, e⟩ := s
    have := congrArg ι.mapMatrix (rel (fr σ ⟨𝔓, i, by simpa using (Ideal.mem_of_liesOver 𝔓 𝔮.asIdeal _).1 ((Ideals.natCast_mem q).2 rfl), n ▸ e⟩))
    rw [map_add, map_nsmul] at this
    exact this.trans (by ext; simp)
  let Q : Polynomial ℂ := .X ^ 2 - a (primeOf 𝔮) • .X + primeOf 𝔮
  have zero := isSemisimple_iff.1 U.irreducible.semisimple (Q.aeval (.single σ 1)) ((shift_char _ _).symm.trans (k _ fun g => by
    have := congrArg (π (σ * g) *ᵥ ·) (fr (Ideals.isFrobAt_conj s g⁻¹) ▸ ev)
    rw [mulVec_mulVec, mul_add, mul_smul_comm, ← map_mul, ← map_mul, show σ * g * (g⁻¹ * σ * g⁻¹⁻¹) = σ * σ * g by group,
      show σ * g * (g⁻¹ * σ * g⁻¹⁻¹)⁻¹ = g by group, ← sub_eq_zero, mulVec_smul, ← smul_mulVec, ← sub_mulVec] at this
    rw [← Polynomial.aeval_algHom_apply, alg_single, one_smul, mulVec_mulVec, ← this]
    congr 1; simp [Q, add_mul, sub_mul, sq]; abel))
  rw [← Polynomial.aeval_algHom_apply, alg_single, one_smul] at zero
  have : NeZero U.d := ⟨U.irreducible.1.ne'⟩
  have := spectrum.subset_polynomial_aeval _ Q ⟨z, mem_spectrum_iff_isRoot_charpoly.2 (Polynomial.isRoot_of_mem_roots m), rfl⟩
  rw [zero] at this
  simpa [Q, n] using this

end QuaternionForms.Modular
