import Gln.Reciprocity.AllWeights.PadicHodgeTheory.LocalGlobalCompatibility.UnramifiedDescent

noncomputable section

open PeriodRingTheory Matrix Filter Topology FontaineMazurTheory.Local.Parameters.AtEll FontaineMazurTheory.Automorphy.CMFields.Above

namespace ReciprocityAllWeights.LocalGlobalCompatibility.Descent

variable {ℓ : ℕ} [Fact ℓ.Prime] {n : Type} [Fintype n] [DecidableEq n]

local notation "𝕜" => PadicAlgCl ℓ
local notation "𝔹" => PeriodRing ℓ

variable {ρ : GalK ℚ_[ℓ] → Matrix n n (PadicAlgCl ℓ)} {A : Matrix n n (PeriodRing ℓ)}
  {Γ : Subgroup (GalK ℚ_[ℓ])} (one : ρ 1 = 1) (mul : ∀ g ∈ Γ, ∀ h ∈ Γ, ρ (g * h) = ρ g * ρ h)

include one mul in
theorem exists_invariant' {I f Φ} (G : Generates Γ I f Φ) (smooth : ∀ᶠ g in 𝓝 1, g ∈ Γ ∧ Fixes ρ g A) (unr : ∀ g ∈ I, Fixes ρ g A) :
    ∃ T : Matrix n n 𝔹, (∀ g ∈ Γ, Fixes ρ g T) ∧ ∃ ε ∈ constants ℓ, value ℓ ε = 1 ∧ ε • T = ε • A := by
  obtain ⟨m, -, hm⟩ := exists_pow_mem (fixing one mul A) smooth Φ
  obtain ⟨η, mem, val, split⟩ := exists_splitting (ℓ := ℓ) (Nat.mul_pos G.pos m.succ_pos)
  obtain ⟨u, hu⟩ : ∃ u : ℕ → Matrix n n 𝔹, ∀ k, u k = op ρ (Φ ^ k) (η • A) := ⟨_, fun _ => rfl⟩
  have first : u 0 = η • A := by rw [hu, pow_zero, op_one one]
  have shift (k) : op ρ Φ (u k) = u (k + 1) := by rw [hu, hu, op_op mul G.mem (pow_mem G.mem k), pow_succ']
  have step (k) {g} (h : Φ⁻¹ * g * Φ ∈ fixing one mul (u k)) : g ∈ fixing one mul (u (k + 1)) := by
    have m : g ∈ Γ := (mul_mem_cancel_left (inv_mem G.mem)).1 ((mul_mem_cancel_right G.mem).1 h.1)
    refine ⟨m, ?_⟩
    rw [← shift]
    conv_rhs => rw [← h.2]
    rw [op_op mul m G.mem, op_op mul G.mem h.1, mul_assoc, mul_inv_cancel_left]
  have near (k) : ∀ᶠ g in 𝓝 1, g ∈ fixing one mul (u k) := by
    induction k with
    | zero => exact (smooth.and mem).mono fun g h => ⟨h.1.1, by rw [first, op_smul, h.2, show op ρ g A = A from h.1.2]⟩
    | succ k ih => exact ((tendsto_conj Φ).eventually ih).mono fun g => step k
  have inertia (k) : ∀ g ∈ I, g ∈ fixing one mul (u k) := by
    induction k with
    | zero => exact fun g h => ⟨(G.inertia g h).1, by
        rw [first, op_smul, ← weil_zero, (G.inertia g h).2.1.constant mem, show op ρ g A = A from unr g h]⟩
    | succ k ih => exact fun g h => step k (ih _ (G.inertia g h).2.2)
  have sum {g} (h : ∀ k ∈ Finset.range (m + 1), g ∈ fixing one mul (u k)) : g ∈ fixing one mul (∑ k ∈ Finset.range (m + 1), u k) :=
    ⟨(h 0 (by simp)).1, by rw [map_sum]; exact Finset.sum_congr rfl fun k e => (h k e).2⟩
  have close : ∀ᶠ g in 𝓝 1, ∀ k ∈ Finset.range (m + 1), act g (act (Φ ^ k) η) = act (Φ ^ k) η :=
    (eventually_all_finset _).2 fun k _ => act_mem mem _
  obtain ⟨ε, fixes, val', scalar⟩ := exists_idempotent (ℓ := ℓ) close
  refine ⟨∑ k ∈ Finset.range (m + 1), u k, fun g h => (G.le (fixing one mul _) (((eventually_all_finset _).2 fun k _ => near k).mono fun _ => sum)
    ⟨G.mem, ?_⟩ (fun g h => sum fun k _ => inertia k g h) h).2, ε, fixed_le close fixes, val', ?_⟩
  · rw [map_sum, Finset.sum_congr rfl fun k _ => shift k, Finset.sum_range_succ, Finset.sum_range_succ' u, first, hu (m + 1), op_smul, hm,
      (split _ _ (isWeil_pow G.weil (m + 1))).1 dvd_rfl]
  · have each (k) (lt : k ∈ Finset.range (m + 1)) : ε • u k = value ℓ (act (Φ ^ k) η) • ε • op ρ (Φ ^ k) A := by
      rw [hu, op_smul, smul_smul, mul_comm, scalar _ fun g h => h k lt, smul_assoc]
    rw [Finset.smul_sum, Finset.sum_congr rfl each, Finset.sum_eq_single_of_mem 0 (by simp) fun k lt ne => ?_]
    · rw [pow_zero, op_one one, FontaineMazurTheory.Local.Parameters.AtEll.act_one, AlgHom.one_apply, val, one_smul]
    · rw [(split _ _ (isWeil_pow G.weil k)).2 fun d => ne (Nat.eq_zero_of_dvd_of_lt (Nat.dvd_of_mul_dvd_mul_left G.pos d) (Finset.mem_range.1 lt)),
        zero_smul]

include one mul in
theorem span_eq_top' {I f Φ I' f' Φ'} (G : Generates Γ I f Φ) (G' : Generates (ℓ := ℓ) ⊤ I' f' Φ') (F : Frame ρ)
    (smooth : ∀ᶠ g in 𝓝 1, g ∈ Γ ∧ Fixes ρ g A) (unr : ∀ g ∈ I, Fixes ρ g A)
    (free : ∀ η ∈ constants ℓ, value ℓ η = 1 → ∀ y : n → 𝕜, η • (A * up (replicateCol Unit y)) = 0 → y = 0) :
    Submodule.span 𝔹 {d : n → 𝔹 | ∀ g, g ∈ Γ → weilAction ρ 0 g d = d} = ⊤ := by
  obtain ⟨ε, mem, val, B, inv⟩ := exists_right_inverse F (smooth.mono fun _ h => h.2) free
  obtain ⟨T, fixes, η, mem', val', eq⟩ := exists_invariant' one mul G smooth unr
  have prod : T * (η • B) = (η * ε) • (1 : Matrix n n 𝔹) := by rw [Matrix.mul_smul, ← Matrix.smul_mul, eq, Matrix.smul_mul, inv, smul_smul]
  refine eq_top_iff.2 fun y _ => ?_
  generalize hS : Submodule.span 𝔹 {d : n → 𝔹 | ∀ g, g ∈ Γ → weilAction ρ 0 g d = d} = S
  suffices (1 : 𝔹) ∈ S.comap (LinearMap.toSpanSingleton 𝔹 _ y) by simpa using this
  refine eq_top G' (mul_mem mem' mem) (by rw [value_mul mem' mem, val, val', one_mul]) fun j => ?_
  have same : frob ℓ ^ j = weil j 1 := by rw [weil, FontaineMazurTheory.Local.Parameters.AtEll.act_one, one_mul]
  have e := congrArg (fun Z : Matrix n n 𝔹 => Z.map (weil j 1) *ᵥ y) prod
  simp only [map_mul_alg, map_smul_alg (weil j 1) (η * ε), Matrix.map_one (weil j (1 : GalK ℚ_[ℓ])) (map_zero _) (map_one _), smul_mulVec, one_mulVec,
    ← mulVec_mulVec] at e
  rw [Submodule.mem_comap, LinearMap.toSpanSingleton_apply, same, ← e, ← hS]
  refine Submodule.span_mono ?_ ((range_mulVecLin (T.map (weil j 1))).le ⟨_, rfl⟩)
  rintro _ ⟨b, rfl⟩
  refine fun g h => funext fun a => ?_
  · rw [weilAction_apply]
    refine .trans ?_ (congrArg (weil j 1) (congrFun₂ (fixes g h) a b))
    rw [mul_apply, map_sum]
    refine Finset.sum_congr rfl fun c _ => ?_
    change ρ g a c • weil 0 g (weil j 1 (T c b)) = weil j 1 (algebraMap _ _ (ρ g a c) * act g (T c b))
    rw [← Algebra.smul_def, map_smul, weil_zero, act_weil, inv_one, one_mul, mul_one]

end ReciprocityAllWeights.LocalGlobalCompatibility.Descent
