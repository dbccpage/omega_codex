import Gln.Reciprocity.AllWeights.GaloisRepresentations.FrobeniusSemisimplicity.Defs

noncomputable section

open Filter Topology Matrix MeasureTheory FontaineMazurTheory FontaineMazurTheory.Character FontaineMazurTheory.Local FontaineMazurTheory.Local.Parameters FontaineMazurTheory.Local.Parameters.AtEll

namespace ReciprocityAllWeights.FrobeniusSemisimplicity₂

variable {Ω : Type} [Field Ω] [CharZero Ω] [IsGalois ℚ Ω] [IsAlgClosed Ω] {ℓ r w : ℕ} [hℓ : Fact ℓ.Prime] {p : Nat.Primes} {𝔓 : PrimeAbove Ω p}
  {R : Gal(Ω/ℚ) →* Matrix (Fin r) (Fin r) (PadicAlgCl ℓ)} {σ : PadicAlgCl ℓ →+* ℂ}

local notation "𝕜" => PadicAlgCl ℓ

variable [Inputs.EllipticCurves] {𝔔 : ∀ p, PrimeAbove Ω p} {𝒮 : Set (Parameter 𝔔)} {W : WeilDeligne (𝔔 p) (PadicAlgCl ℓ) (Fin r)} {β : ℕ}

omit [IsGalois ℚ Ω] [IsAlgClosed Ω] [Inputs.EllipticCurves] in
theorem eventually_traceOn_eq (P : Parameter 𝔔) (p : Nat.Primes) : ∀ᶠ k in atTop, P.traceOn p k = P.trace p := by
  filter_upwards [(P.finite p).finite_toSet.eventually_all.2 fun a _ => eventually_ge_atTop (a.power + 1)] with k le
  exact funext₂ fun j φ => congrArg Multiset.sum (Multiset.map_congr rfl fun a mem => by
    simp only [Block.traceOn, min_self, min_eq_right (le a mem)])

omit [IsGalois ℚ Ω] [IsAlgClosed Ω] [Inputs.EllipticCurves] in
theorem trace_eq_of_traceOn {P : Parameter 𝔔} {j φ} (nil : ∀ᶠ k in atTop, W.N ^ k = 0)
    (traces : ∀ k, ∃ keeps : ∀ v ∈ LinearMap.ker (W.N ^ k).mulVecLin, (W.act j φ).mulVecLin v ∈ LinearMap.ker (W.N ^ k).mulVecLin,
      P.traceOn p k j φ = σ (LinearMap.trace _ _ ((W.act j φ).mulVecLin.restrict keeps)) / (√(p : ℕ) : ℝ) ^ (j * w)) :
    P.trace p j φ = normalise σ w W.trace j φ := by
  obtain ⟨k, whole, zero⟩ := ((eventually_traceOn_eq P p).and nil).exists
  obtain ⟨keeps, e⟩ := traces k
  have all (y) : y ∈ LinearMap.ker (W.N ^ k).mulVecLin := by simp [zero]
  have whole' : LinearMap.trace 𝕜 _ ((W.act j φ).mulVecLin.restrict keeps) = (W.act j φ).trace :=
    (LinearMap.trace_restrict_eq_of_forall_mem _ _ (fun _ => all _) keeps).trans (Matrix.trace_toLin'_eq (W.act j φ))
  rw [← whole, e, whole']
  rfl

omit [IsAlgClosed Ω] [Inputs.EllipticCurves] in
open Classical FontaineMazurTheory.Local.Parameters.Count in
theorem count_eq_of_mean {P : Parameter 𝔔} (bounded : P.IsBounded (1 / 2)) {t : ℕ → (𝔔 p).group → ℂ}
    (eq : ∀ j φ, 0 < j → HasDegree j φ → P.trace p j φ = t j φ) {M : Multiset ℂ}
    (mean : ∀ j > 0, ∫ φ, t j φ ∂(𝔔 p).measure j = (M.map (· ^ j)).sum) {ω : ℂ} (ne : ω ≠ 0) (one : ‖ω‖ = 1) :
    M.count ω = M.count (ω / (p : ℕ)) + (P.roots p).count ω := by
  have left : Count.primitive t ne = M.count ω - M.count (ω / (p : ℕ)) := by
    rw [Count.primitive, Count.coeff_congr ne (v := Count.powers M - fun j => ((p : ℕ) : ℂ) ^ j * Count.powers M j)
      fun j pos => by rw [mean j pos, one_sub_mul]; rfl, map_sub, coeff_powers, coeff_mul_powers ne (Nat.cast_ne_zero.2 p.2.ne_zero)]
    simp
  have out : ω ∉ (P.roots p).map fun β => ((p : ℕ) : ℂ) / starRingEnd ℂ β := fun m => by
    obtain ⟨β, root, rfl⟩ := Multiset.mem_map.1 m
    rw [norm_div, Complex.norm_natCast, Complex.norm_conj] at one
    exact ((bounded.norm_root root).trans_le (Real.rpow_le_self_of_one_le (mod_cast p.2.one_le) (by norm_num))).ne' (eq_of_div_eq_one one)
  have right : Count.primitive t ne = (P.roots p).count ω := by
    rw [Count.primitive, Count.coeff_congr ne
        (v := Count.powers (P.roots p) - Count.powers ((P.roots p).map fun β => ((p : ℕ) : ℂ) / starRingEnd ℂ β)),
      map_sub, coeff_powers, coeff_powers, Multiset.count_eq_zero.2 out]
    · simp
    intro j pos
    rw [← PrimeAbove.integral_congr fun φ => eq j φ pos, bounded.mul_integral_trace p pos]
    simp [Count.powers, Parameter.powerSum]
  rw [left, sub_eq_iff_eq_add'] at right
  exact_mod_cast right

theorem BelongsTo.trace_eq (hW : BelongsTo R W) (c : IsComplete σ 𝒮) (h : IsSimple w R) {P} (b : Belongs σ 𝒮 w (fun g => (R g).trace) P)
    {j φ} (pos : 0 < j) (deg : HasDegree j φ) : P.trace p j φ = normalise σ w W.trace j φ := by
  obtain ⟨bad, ar⟩ := h.arithmetic
  obtain ⟨ne, act, monodromy, -⟩ | ⟨a, E, B, rfl⟩ := hW
  · obtain ⟨-, traces⟩ := (WeilDeligne.restriction (𝔔 p) ne σ).traceOn_eq c ar trivial b W (by simp)
      (fun _ _ _ _ => by rw [WeilDeligne.trace, act]; rfl) fun j φ pos deg => by
        refine ⟨0, ?_⟩
        simpa only [act, inv_inv, pow_zero, one_smul, mul_zero, add_zero] using
          (WeilDeligne.setting (𝔔 p) ne).hasBounds (i := .id _) (σ := φ.val⁻¹) (w := w) .id pos.ne' deg
            ⟨bad, _, by rwa [MonoidHom.range_eq_top.2 Function.surjective_id], fun _ => rfl⟩ (monodromy j φ pos deg)
    obtain ⟨n, zero⟩ := (monodromy j φ pos deg).isNilpotent
    exact trace_eq_of_traceOn ((eventually_ge_atTop n).mono fun _ le => pow_eq_zero_of_le le zero) fun k => traces k j φ pos deg
  · obtain ⟨F⟩ := a.nonempty_frame E.e
    obtain ⟨-, traces⟩ := (E.functor σ).traceOn_eq c ar a.mem b (B.weilDeligne E) (by simp)
      (fun _ _ _ deg => (a.localTrace_eq F (E.isWeil deg)).trans (B.trace_mat F (E.isWeil deg)).symm)
      fun j φ pos deg => by rw [E.eq]; exact B.exists_hasBounds a ar pos (E.isWeil deg)
    exact trace_eq_of_traceOn (W := B.weilDeligne E) (FontaineMazurTheory.Automorphy.CMFields.Above.eventually_pow_eq_zero B) fun k => traces k j φ pos deg

open Classical in
theorem BelongsTo.exists_hasMultiplicity (hW : BelongsTo R W) (c : IsComplete σ 𝒮) (h : IsSimple (2 * β) R) {P}
    (b : Belongs σ 𝒮 (2 * β) (fun g => (R g).trace) P) : ∃ μ, (P.roots p).count 1 ≤ μ ∧ W.HasMultiplicity (((p : ℕ) : 𝕜) ^ β) μ := by
  obtain ⟨M, mean, mult⟩ := W.exists_multiset σ (2 * β)
  have count := count_eq_of_mean (c.toIsSystem.isBounded b.mem) (fun _ _ pos deg => hW.trace_eq c h b pos deg) mean one_ne_zero norm_one
  by_cases m : (1 : ℂ) ∈ M
  · obtain ⟨α, μ, value, has, le⟩ := mult 1 m one_ne_zero
    have same : α = ((p : ℕ) : 𝕜) ^ β := σ.injective <| by
      rw [value, mul_one, pow_mul, ← Complex.ofReal_pow, Real.sq_sqrt (Nat.cast_nonneg _), map_pow, map_natCast, Complex.ofReal_natCast]
    exact ⟨μ, by omega, same ▸ has⟩
  · rw [Multiset.count_eq_zero.2 m] at count
    exact ⟨0, by omega, 0, Fin.elim0, linearIndependent_empty_type, fun i => i.elim0⟩

end ReciprocityAllWeights.FrobeniusSemisimplicity₂
