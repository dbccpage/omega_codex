import Gln.GaussianModel.SteinbergForms.Theta.ManySolutions.RatioInduction

noncomputable section
namespace SteinbergForms.Theta
open Abelian Many Filter Topology
open GaussianFoundations (Lin World)
open Maass (Scale AllFields)
open GaussianFoundations.Motives.Readings.Values (Uniform)
open Real (log)

theorem exists_grid {V β : Type} [AddCommGroup V] [Module ℚ V] [Fintype β] (Λ : Submodule ℤ V) [Λ.IsLattice ℚ] (e : Module.finrank ℚ V = Fintype.card β) (q : ℕ) [NeZero q] :
    ∃ a : (β → ZMod q) → V, IsGrid q Λ a := by
  let b : Module.Basis β ℤ Λ := (Module.Free.chooseBasis ℤ Λ).reindex (Fintype.equivOfCardEq
    ((Module.finrank_eq_card_basis ((Module.Free.chooseBasis ℤ Λ).extendOfIsLattice ℚ)).symm.trans e))
  obtain ⟨f, ef⟩ : ∃ f : (β → ℤ) →ₗ[ℤ] V, ∀ k, q • f k = b.equivFun.symm k :=
    ⟨(q : ℚ)⁻¹ • Λ.subtype ∘ₗ b.equivFun.symm.toLinearMap, fun _ => (Nat.cast_smul_eq_nsmul ℚ ..).symm.trans (smul_inv_smul₀ (NeZero.ne _) _)⟩
  have := IsAddTorsionFree.of_module_rat V
  have inj := nsmul_right_injective (M := V) (NeZero.ne q)
  have mem (k) : f k ∈ Λ ↔ ∀ i, (k i : ZMod q) = 0 := by
    refine ⟨fun m i => ?_, fun h => ?_⟩
    · rw [← b.equivFun.eq_symm_apply.1 (Subtype.ext (ef k) : q • (⟨_, m⟩ : Λ) = _)]; simp only [map_nsmul]; simp
    · choose c h using fun i => (ZMod.intCast_zmod_eq_zero_iff_dvd ..).1 (h i)
      rw [show k = q • c from funext h, map_nsmul, ef]; exact Subtype.mem _
  refine ⟨fun x => f fun i => (x i).val, fun x y => ?_, fun x m => funext (by simpa using (mem _).1 m), fun x => ef _ ▸ Subtype.mem _, fun v m => ⟨fun i => b.equivFun ⟨_, m⟩ i, ?_⟩⟩
  · rw [← map_add, ← map_sub, mem]; simp
  · conv => rhs; rhs; rw [← inj ((ef _).trans (congrArg Subtype.val (b.equivFun.symm_apply_apply ⟨_, m⟩)))]
    rw [← map_sub, mem]; simp

variable {τ : Scale} {L : Lin} [World L] [GaussianFoundations.Motives.HasReadings L] {ϱ η σ : ℝ}

variable (L) in
theorem Many.eventually_marks (β : Type) [Fintype β] [DecidableEq β] [Nontrivial β] (r : 0 < ϱ) (p : 0 < η) : ∃ c > 0, ∀ δ > 0, ∀ᶠ q : ℕ in atTop, ∀ [NeZero q],
    ∃ Y : (β → ZMod q) → L.Sub Unit, Balanced Y ϱ δ ∧ Tilts β Y (log q ^ 7) c η := by
  refine (exists_marks L β r p).imp fun c => .imp_right fun h δ p => ?_
  obtain ⟨J, h⟩ := h δ p
  obtain ⟨k, h⟩ := (h.and ((tendsto_add_atTop_nat 1).eventually ((((isLittleO_pow_const_const_pow_of_one_lt (R := ℝ) 7 one_lt_two).const_mul_left
    (log (2 ^ (J + 1)) ^ 7)).bound one_half_pos)))).exists_forall_of_atTop
  have two : 1 < 2 ^ (J + 1) := by simp
  filter_upwards [eventually_ge_atTop ((2 ^ (J + 1)) ^ k)] with q big _
  obtain ⟨h, small⟩ := h _ (Nat.le_log_of_pow_le two big)
  obtain ⟨Y, bal, tilts⟩ := h q (le_trans (by rw [pow_mul]; gcongr <;> simp) (Nat.pow_log_le_self (2 ^ (J + 1)) (NeZero.ne q)))
  obtain ⟨i, j, ne⟩ := exists_pair_ne β
  let χ : (β → ZMod q) →+ ZMod q × ZMod q := (Pi.evalAddMonoidHom _ i).prod (Pi.evalAddMonoidHom _ j)
  refine ⟨_, bal.comp (χ := χ) (Uniform.fst.comp (.equiv ((Equiv.funSplitAt i _).trans (((Equiv.refl _).prodCongr (Equiv.funSplitAt ⟨j, ne.symm⟩ _)).trans (Equiv.prodAssoc ..).symm)))),
    fun a u => (tilts (χ a) (χ ∘ u)).imp fun Z => .imp_right fun h k l => ?_⟩
  simp only [map_add, map_sum, map_zsmul]
  refine h k fun i => (l i).trans ?_
  have := NeZero.pos q
  grw [← Real.le_norm_self, ← mul_pow, mul_comm, ← Real.log_pow] at small
  refine le_trans ?_ (small.trans_eq (by simp [pow_succ' (2 : ℝ)]))
  gcongr; exact mod_cast (Nat.lt_pow_succ_log_self two q).le

variable [Datum] (W : AllFields τ L) [HasAdic W] (O : Submodule ℤ D) [O.IsLattice ℚ]

theorem many_solutions (pσ : 0 < σ) (r : 0 < ϱ) : ∃ s > 0, ∀ δ > 0, ∀ p₁ : ℕ, ∀ᶠ q : ℕ in atTop, ∀ [NeZero q], (∀ p, p.Prime → p ∣ q → p ≤ p₁) →
    ∃ Y : (Fin (2 * Fintype.card Ix) → ZMod q) → L.Sub Unit, Balanced Y ϱ δ ∧
      ∀ x : Far, x.Stable O → x.toPol.size = σ → x.l ≤ 1 → ∀ a, IsGrid q x.Λ a → s ≤ x.toPol.solutions W (q ^ 2) 1 a Y := by
  obtain ⟨N, pN, R, int, reduce, C, next⟩ := exists_next O
  obtain ⟨η, pη, start⟩ := holds_start W O pN pσ int
  have : Nontrivial (Fin (2 * Fintype.card Ix)) := Fin.nontrivial_iff_two_le.2 (Nat.le_mul_of_pos_right 2 Fintype.card_pos)
  obtain ⟨c, pc, marks⟩ := eventually_marks L (Fin (2 * Fintype.card Ix)) r pη
  refine ⟨c / 4 - c / 8, by linarith, fun δ pδ p₁ => ?_⟩
  obtain ⟨E, pE, step⟩ := holds_step W pN pσ int next p₁
  have cast := tendsto_natCast_atTop_atTop (R := ℝ)
  filter_upwards [marks δ pδ, (Real.tendsto_log_atTop.comp cast).eventually ((start c pc).and <| (eventually_forall_ge_atTop.2 step).and <|
    (eventually_ge_atTop 2).and (eventually_ge_atTop (8 * E / c))), cast.eventually (Real.isLittleO_pow_log_id_atTop (n := 7)).eventuallyLE]
    with q marks ⟨start, step, (two : 2 ≤ log q), (big : _ ≤ log q)⟩ short _ small
  obtain ⟨Y, bal, tilts⟩ := marks
  have pq := NeZero.pos q
  have mono {m m' T} (h : Holds W O Y N q σ m T R) (l : m' ≤ m) : Holds W O Y N q σ m' T R := fun x a b c d e f => l.trans (h x a b c d e f)
  have all (k : ℕ) : ∃ T ≥ log q + k, Holds W O Y N q σ (c / 4 + 2 * E / T) T R := by
    induction k with
    | zero =>
      refine ⟨log q, by simp, mono (start le_rfl ((Real.le_norm_self _).trans (short.trans_eq (Real.norm_natCast q))) ?_ bal.1 tilts) (by field_simp at big ⊢; linarith)⟩
      rw [Fintype.card_pi_const, ZMod.card, pow_mul]
    | succ k ih =>
      obtain ⟨T, l, h⟩ := ih
      have := k.cast_nonneg (α := ℝ)
      have : 2 ≤ T := by linarith
      exact ⟨_, by push_cast; nlinarith, mono (step T (show log q ≤ T by linarith) pq small (by linarith) bal.1 h) (by field_simp; nlinarith)⟩
  refine ⟨Y, bal, fun x stable size l => ?_⟩
  obtain ⟨z, red, iso⟩ := reduce x stable
  refine iso.solves pq (solves_of_holds next pq bal.1 (frequently_atTop.2 fun t => ?_) (size ▸ red) (iso.l ▸ l) (by positivity))
  obtain ⟨T, l, h⟩ := all ⌈t⌉₊
  have : 0 < T := lt_of_lt_of_le (by positivity) l
  exact ⟨T, by linarith [Nat.le_ceil t], mono h (le_add_of_nonneg_right (by positivity))⟩

end SteinbergForms.Theta
