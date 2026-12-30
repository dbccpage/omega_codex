import Gln.Reciprocity.FontaineMazur.Local.Monodromy.TameInertia
import Gln.Reciprocity.FontaineMazur.Local.Monodromy.Logarithm
import Gln.Reciprocity.FontaineMazur.Character.Galois.Eigenvalues

open Filter Topology Matrix
open IsNilpotent (exp)
open scoped Matrix.Norms.Elementwise

namespace FontaineMazurTheory.Local.Monodromy

variable {n : Type} [Fintype n]

section Norms

variable {k : Type} [NormedField k] [IsUltrametricDist k] (X Y : Matrix n n k) {g : Matrix n n k}

theorem norm_add_le' {c : ℝ} {X Y : Matrix n n k} (hX : ‖X‖ ≤ c) (hY : ‖Y‖ ≤ c) : ‖X + Y‖ ≤ c :=
  (norm_le_iff ((norm_nonneg _).trans hX)).2 fun _ _ => (IsUltrametricDist.norm_add_le_max _ _).trans
    (max_le ((norm_entry_le_entrywise_sup_norm X).trans hX) ((norm_entry_le_entrywise_sup_norm Y).trans hY))

theorem norm_mul_le' : ‖X * Y‖ ≤ ‖X‖ * ‖Y‖ :=
  (norm_le_iff (by positivity)).2 fun i j => IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg (by positivity)
    fun l _ => norm_mul_le_of_le (norm_entry_le_entrywise_sup_norm X) (norm_entry_le_entrywise_sup_norm Y)

theorem norm_mulVec_le (v : n → k) : ‖X *ᵥ v‖ ≤ ‖X‖ * ‖v‖ :=
  (pi_norm_le_iff_of_nonneg (by positivity)).2 fun i => IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg
    (by positivity) fun l _ => norm_mul_le_of_le (norm_entry_le_entrywise_sup_norm X) (norm_le_pi_norm v l)

variable [DecidableEq n]

theorem norm_mul_le_of_near (h : ‖g - 1‖ ≤ 1) : ‖X * g‖ ≤ ‖X‖ := by
  simpa [mul_sub] using norm_add_le' ((norm_mul_le' X (g - 1)).trans (mul_le_of_le_one_right (norm_nonneg _) h)) le_rfl

theorem norm_sub_one_le (h : ‖g - 1‖ < 1) {m : ℕ} (hm : ‖(m : k)‖ = 1) : ‖g - 1‖ ≤ ‖g ^ m - 1‖ := by
  have near (m : ℕ) : ‖g ^ m - 1 - (m : k) • (g - 1)‖ ≤ ‖g - 1‖ * ‖g - 1‖ := by
    induction m with
    | zero => simp; positivity
    | succ m ih =>
      have : ‖(m : k) • ((g - 1) * (g - 1))‖ ≤ ‖g - 1‖ * ‖g - 1‖ := by
        grw [norm_smul, IsUltrametricDist.norm_natCast_le_one, one_mul, norm_mul_le']
      convert norm_add_le' ((norm_mul_le_of_near _ h.le).trans ih) this using 2
      simp only [pow_succ, sub_mul, mul_sub, one_mul, mul_one, smul_mul_assoc, Nat.cast_succ]
      module
  have := norm_add_le' (le_max_left ‖g ^ m - 1‖ _) (le_max_of_le_right ((norm_sub_rev ..).trans_le (near m)))
  rw [add_sub_cancel, norm_smul, hm, one_mul, le_max_iff] at this
  rcases this with h' | h'
  · exact h'
  · nlinarith [norm_nonneg (g - 1), norm_nonneg (g ^ m - 1)]

theorem norm_sub_one_le_of_mem_spectrum {α : k} (h : α ∈ spectrum k g) : ‖α - 1‖ ≤ ‖g - 1‖ := by
  rw [← spectrum_toLin', ← Module.End.hasEigenvalue_iff_mem_spectrum] at h
  obtain ⟨v, hv⟩ := h.exists_hasEigenvector
  refine le_of_mul_le_mul_right ?_ (norm_pos_iff.2 hv.2)
  rw [← norm_smul, sub_smul, ← hv.apply_eq_smul]
  refine (congrArg norm ?_).trans_le (norm_mulVec_le (g - 1) v)
  exact ((Matrix.sub_mulVec g 1 v).trans (by simp)).symm

end Norms

variable [DecidableEq n] {ℓ q Q : ℕ} [hℓ : Fact ℓ.Prime]

theorem norm_natCast_eq (m : ℕ) : ‖(m : PadicAlgCl ℓ)‖ = ‖(m : ℚ_[ℓ])‖ := by
  rw [← map_natCast (algebraMap ℚ_[ℓ] (PadicAlgCl ℓ)), norm_algebraMap']

theorem norm_ell_lt_one : ‖(ℓ : PadicAlgCl ℓ)‖ < 1 := (norm_natCast_eq ℓ).trans_lt Padic.norm_p_lt_one

theorem norm_ell_pos : 0 < ‖(ℓ : PadicAlgCl ℓ)‖ := by simpa using hℓ.out.ne_zero

theorem isNilpotent_sub_one {g : Matrix n n (PadicAlgCl ℓ)} (near : ‖g - 1‖ < ‖(ℓ : PadicAlgCl ℓ)‖) (hQ : 2 ≤ Q)
    (eq : spectrum (PadicAlgCl ℓ) (g ^ Q) = spectrum _ g) : IsNilpotent (g - 1) := by
  have one : ∀ α ∈ g.charpoly.roots, α = 1 := fun α hα => by
    replace hα := mem_spectrum_iff_isRoot_charpoly.2 (Polynomial.isRoot_of_mem_roots hα)
    have lt := (norm_sub_one_le_of_mem_spectrum hα).trans_lt near
    have ne : α ≠ 0 := by rintro rfl; simpa using lt.trans norm_ell_lt_one
    have mem (j : ℕ) : α ^ Q ^ j ∈ spectrum _ g := by
      induction j with
      | zero => simpa using hα
      | succ j ih => rw [pow_succ, pow_mul, ← eq]; exact spectrum.pow_mem_pow _ _ ih
    obtain ⟨a, b, ab, same⟩ := g.finite_spectrum.exists_lt_map_eq_of_forall_mem mem
    obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_lt (Nat.pow_lt_pow_right hQ ab)
    rw [hd, add_assoc, pow_add, left_eq_mul₀ (pow_ne_zero _ ne)] at same
    exact Character.isNeat_of_norm_sub_one_lt (Z := {α, 1}) (by simp [lt, hℓ.out.ne_zero]) α (by simp) 1 (by simp)
      _ d.succ_pos (by simpa using same)
  have := g.aeval_self_charpoly
  rw [(IsAlgClosed.splits _).eq_prod_roots_of_monic g.charpoly_monic, Multiset.eq_replicate_of_mem one] at this
  exact ⟨g.charpoly.roots.card, by simpa using this⟩

variable {A : Type} [Group A] [TopologicalSpace A] [IsTopologicalGroup A] [CompactSpace A]
  [TotallyDisconnectedSpace A] {I : Subgroup A} {σ : A}

structure IsMonodromy (I : Subgroup A) (σ : A) (Q : ℕ) (ρ : A →* Matrix n n (PadicAlgCl ℓ))
    (N : Matrix n n (PadicAlgCl ℓ)) : Prop where
  isNilpotent : IsNilpotent N
  eventually : ∀ᶠ τ in 𝓝 1, τ ∈ I → ∃ c : PadicAlgCl ℓ, ρ τ = exp (c • N)
  conj : ρ σ * N * ρ σ⁻¹ = (Q : PadicAlgCl ℓ) • N

theorem IsInertia.exists_isMonodromy (h : IsInertia q I σ Q) (coprime : ℓ.Coprime q) (hQ : 2 ≤ Q)
    (ρ : A →* Matrix n n (PadicAlgCl ℓ)) (hρ : Continuous ρ) :
    ∃ N, IsMonodromy I σ Q ρ N ∧ ∃ τ ∈ I, ρ τ = exp N := by
  have isOpen (ε : ℝ) : IsOpen {g | ‖ρ g - 1‖ < ε} := isOpen_lt (hρ.sub continuous_const).norm continuous_const
  obtain ⟨U, hU⟩ := ProfiniteGrp.exist_openNormalSubgroup_sub_open_nhds_of_one (isOpen ‖(ℓ : PadicAlgCl ℓ)‖)
    (by simpa using hℓ.out.ne_zero)
  have lt {g} (hg : g ∈ U) : ‖ρ g - 1‖ < 1 := lt_trans (hU hg) norm_ell_lt_one
  have tame (ε) (hε : 0 < ε) : ∃ (C : Type) (_ : Group C) (_ : Finite C) (_ : IsCyclic C) (θ : I →* C),
      (∀ a b : I, a.1 ∈ U → b.1 ∈ U → θ a = θ b → dist (ρ a) (ρ b) < ε) ∧
        ∀ τ τ' : I, τ' * σ = σ * τ → θ τ' = θ τ ^ Q := by
    obtain ⟨C, _, _, _, θ, ker, conj⟩ := h.exists_character _ ((isOpen ε).mem_nhds (by simpa using hε))
    refine ⟨C, _, ‹_›, ‹_›, θ, fun a b ha hb eq => ?_, conj⟩
    obtain ⟨j, hj⟩ := ker (a * b⁻¹) (by simp [eq])
    calc _ = ‖(ρ (a * b.1⁻¹) - 1) * ρ b‖ := by rw [sub_mul, ← map_mul, inv_mul_cancel_right, one_mul, dist_eq_norm]
      _ ≤ _ := norm_mul_le_of_near _ (lt hb).le
      _ ≤ _ := norm_sub_one_le (m := q ^ j) (lt (mul_mem ha (inv_mem hb)))
        (by rw [norm_natCast_eq, Padic.norm_natCast_eq_one_iff]; exact coprime.pow_right j)
      _ < ε := by rw [← map_pow]; exact hj
  have rel (τ : I) (hτ : τ.1 ∈ U) : ρ σ * ρ τ * ρ σ⁻¹ = ρ τ ^ Q := eq_of_forall_dist_le fun ε hε => by
    obtain ⟨C, _, _, _, θ, near, conj⟩ := tame ε hε
    simpa using (near ⟨_, h.conj_mem τ τ.2⟩ (τ ^ Q) (U.isNormal'.conj_mem _ hτ σ) (pow_mem hτ Q)
      (by rw [map_pow]; exact conj _ _ (by simp))).le
  obtain ⟨log, cont, hlog⟩ := exists_log (PadicAlgCl ℓ) n
  have unip (τ : I) (hτ : τ.1 ∈ U) : IsNilpotent (log (ρ τ)) ∧ exp (log (ρ τ)) = ρ τ := by
    obtain ⟨N, nil, eq⟩ := exists_exp_eq (isNilpotent_sub_one (g := ρ τ) (hU hτ) hQ
      (by rw [← rel τ hτ]; exact spectrum.units_conjugate (u := ρ.toHomUnits σ)))
    rw [← eq, hlog N nil]
    exact ⟨nil, rfl⟩
  have log_pow (τ : I) (hτ : τ.1 ∈ U) (m : ℕ) : log (ρ τ ^ m) = (m : PadicAlgCl ℓ) • log (ρ τ) := by
    rw [Nat.cast_smul_eq_nsmul, ← hlog _ ((unip τ hτ).1.smul m), exp_nsmul (unip τ hτ).1, (unip τ hτ).2]
  have minor (a b : I) (ha : a.1 ∈ U) (hb : b.1 ∈ U) (i j) : log (ρ a) i j • log (ρ b) = log (ρ b) i j • log (ρ a) := by
    have closed : IsClosed {p : _ × _ | log p.1 i j • log p.2 = log p.2 i j • log p.1} :=
      isClosed_eq ((cont.fst'.matrix_elem i j).smul cont.snd') ((cont.snd'.matrix_elem i j).smul cont.fst')
    refine closed.closure_subset (a := (ρ a, ρ b)) (Metric.mem_closure_iff.2 fun ε hε => ?_)
    obtain ⟨C, _, _, _, θ, near, -⟩ := tame ε hε
    obtain ⟨⟨_, τ, hτ, rfl⟩, gen⟩ := IsCyclic.exists_monoid_generator (α := (U.toSubgroup.subgroupOf I).map θ)
    have each (a : I) (ha : a.1 ∈ U) : ∃ m : ℕ, dist (ρ a) (ρ τ ^ m) < ε := (gen ⟨_, a, ha, rfl⟩).imp fun m hm => by
      simpa using near a (τ ^ m) ha (pow_mem (show τ.1 ∈ U from hτ) m) (by simpa using congrArg Subtype.val hm.symm)
    obtain ⟨m, hm⟩ := each a ha
    obtain ⟨m', hm'⟩ := each b hb
    refine ⟨(ρ τ ^ m, ρ τ ^ m'), ?_, max_lt hm hm'⟩
    simp only [Set.mem_setOf_eq, log_pow τ hτ, Matrix.smul_apply, smul_eq_mul]
    module
  obtain ⟨τ, hτ, line⟩ : ∃ τ : I, τ.1 ∈ U ∧ ∀ a : I, a.1 ∈ U → ∃ c : PadicAlgCl ℓ, log (ρ a) = c • log (ρ τ) := by
    by_cases! zero : ∀ a : I, a.1 ∈ U → ∀ i j, log (ρ a) i j = 0
    · exact ⟨1, one_mem U, fun a ha => ⟨0, by ext; simp [zero a ha]⟩⟩
    · obtain ⟨τ, hτ, i, j, ne⟩ := zero
      exact ⟨τ, hτ, fun a ha => ⟨_, by rw [mul_smul, ← minor τ a hτ ha i j, inv_smul_smul₀ ne]⟩⟩
  obtain ⟨nil, eq⟩ := unip τ hτ
  refine ⟨_, ⟨nil, ?_, ?_⟩, τ, τ.2, eq.symm⟩
  · filter_upwards [U.isOpen.mem_nhds (one_mem U)] with a ha mem
    exact (line ⟨a, mem⟩ ha).imp fun c hc => by rw [← hc, (unip ⟨a, mem⟩ ha).2]
  · let e := MulSemiringAction.toRingHom _ (Matrix n n (PadicAlgCl ℓ)) (ConjAct.toConjAct (ρ.toHomUnits σ))
    have := hlog _ (nil.map e)
    rw [← nil.map_exp e, eq] at this
    rw [← log_pow τ hτ, ← rel τ hτ]
    exact this.symm

end FontaineMazurTheory.Local.Monodromy
