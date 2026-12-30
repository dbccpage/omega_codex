import Gln.PadicHodgeTheory.PeriodRings.ResidueFieldInertia
import Gln.PadicHodgeTheory.PeriodRings.TraceOneElements

open WittVector
noncomputable section
namespace PeriodRingTheory

variable (p : ℕ) [Fact p.Prime] {O K : Type} [CommRing O] [IsDomain O]
  [IsDiscreteValuationRing O] [IsAdicComplete (IsLocalRing.maximalIdeal O) O]
  [Field K] [CharZero K] [Algebra O K] [IsFractionRing O K]
  [CharP (IsLocalRing.ResidueField O) p] [PerfectField (IsLocalRing.ResidueField O)]
  (j : ℚ_[p] →+* CompletedAlgebraicClosure O K) (hj : ∀ x, ‖x‖ ≤ 1 → ‖j x‖ ≤ 1)
include hj

theorem norm_map_le {x : ℚ_[p]} {n : ℕ} (hx : ‖x‖ ≤ ‖(p : ℚ_[p])‖ ^ n) :
    ‖j x‖ ≤ ‖(p : CompletedAlgebraicClosure O K)‖ ^ n := by
  have h0 := norm_p_pos p (CompletedAlgebraicClosure O K)
  have := hj (x / p ^ n) (by
    rw [norm_div, norm_pow]
    exact div_le_one_of_le₀ hx (by positivity))
  rwa [map_div₀, map_pow, map_natCast, norm_div, norm_pow, div_le_one (by positivity)] at this

theorem sen_of_coord {d κ : Type} [Fintype d] [DecidableEq d] [Fintype κ] (H : Subgroup (GalK K))
    (hH : IsClosed (H : Set (GalK K))) (hI : ∀ᶠ g in nhds 1, g ∈ inertia O K → g ∈ H)
    (r : H →* Matrix d d (CompletedAlgebraicClosure O K))
    (hr : ∀ n, ∀ᶠ g in nhds (1 : H), Bd (r g - 1) (‖(p : CompletedAlgebraicClosure O K)‖ ^ n)) (M : Matrix d d (CompletedAlgebraicClosure O K))
    (hM : M.det ≠ 0) (h : ∀ g : H, r g * M.map (g • ·) = M) (ℓ : κ → Matrix d d (CompletedAlgebraicClosure O K) →+ CompletedAlgebraicClosure O K)
    (hg : ∀ e (g : H) X, ℓ e (X.map (g • ·)) = g • ℓ e X)
    (hℓ : ∀ e X α, 0 < α → Bd X α → ‖ℓ e X‖ ≤ α)
    (hdet : ∀ g α, 0 < α → (∀ e, ‖ℓ e (r g - 1)‖ ≤ α) → Bd (r g - 1) α)
    (hq : ∀ g e, ∃ x, j x = ℓ e (r g - 1)) :
    ∃ U : Subgroup (GalK K), IsOpen (U : Set (GalK K)) ∧
      ∀ g : H, g.1 ∈ U → g.1 ∈ inertia O K → r g = 1 := by
  have hp : ‖(p : CompletedAlgebraicClosure O K)‖ < 1 := IsC.norm_p (R := AlgClosureIntegers O K)
  have h0 := norm_p_pos p (CompletedAlgebraicClosure O K)
  have hiso (g : H) (x : CompletedAlgebraicClosure O K) : ‖g • x‖ = ‖x‖ := norm_gal g.1 x
  have : IsIsometricSMul H (CompletedAlgebraicClosure O K) := ⟨fun g => Isometry.of_dist_eq fun x y => by
    rw [dist_eq_norm, dist_eq_norm, ← smul_sub, hiso]⟩
  have : CompactSpace H := isCompact_iff_compactSpace.1 hH.isCompact
  have hj' {x : ℚ_[p]} (hx : ‖j x‖ ≤ 1) : ‖x‖ ≤ 1 := not_lt.1 fun hlt => by
    have h1 : ‖x⁻¹‖ ≤ ‖(p : ℚ_[p])‖ ^ 1 := by
      simpa using (Padic.norm_le_pow_iff_norm_lt_pow_add_one x⁻¹ (-1)).2
        (by simpa using inv_lt_one_of_one_lt₀ hlt)
    have h2 : 0 < ‖j x‖ := by simpa using one_pos.trans hlt
    have := (norm_map_le p j hj h1).trans_lt (by simpa using hp)
    rw [map_inv₀, norm_inv, inv_lt_one₀ h2] at this
    linarith
  have hopen (n) : IsOpen (level p hp r n : Set H) := Subgroup.isOpen_of_mem_nhds _
    ((hr n).and ((continuous_inv.tendsto' 1 1 inv_one).eventually (hr n)))
  have hopen' (n) : ∃ U : Subgroup (GalK K), IsOpen (U : Set (GalK K)) ∧
      ∀ g ∈ U ⊓ inertia O K, ∃ h : g ∈ H, ⟨g, h⟩ ∈ level p hp r n := by
    obtain ⟨V, hV, h⟩ := (mem_nhds_subtype _ _ _).1 ((hopen n).mem_nhds (one_mem _))
    obtain ⟨E, _, hE⟩ := (krullTopology_mem_nhds_one_iff _ _ _).1 (Filter.inter_mem hV hI)
    exact ⟨_, E.fixingSubgroup_isOpen, fun g hg => ⟨(hE hg.1).2 hg.2, h (hE hg.1).1⟩⟩
  have hfi (n) : (level p hp r n).FiniteIndex :=
    have := (level p hp r n).quotient_finite_of_isOpen (hopen n)
    Subgroup.finiteIndex_of_finite_quotient
  obtain ⟨c, hc, hax⟩ := ax p O K
  have hax' (A : Subgroup H) (x : CompletedAlgebraicClosure O K) (s : ℝ) (hs : 0 < s) (h : ∀ g ∈ A, ‖g • x - x‖ ≤ s) :
      ∃ w : CompletedAlgebraicClosure O K, (∀ g ∈ A, g • w = w) ∧ ‖x - w‖ ≤ c * s := by
    obtain ⟨y, hy, hy'⟩ := hax (A.map H.subtype) x s hs (by rintro _ ⟨g, hg, rfl⟩; exact h g hg)
    exact ⟨_, fun g hg => (smul_toCompletion g.1 y).trans (congrArg _ (hy ⟨g, g, hg, rfl⟩)), hy'⟩
  have hle (n) : level p hp r (n + 1) ≤ level p hp r n := fun g hg =>
    have := pow_le_pow_of_le_one h0.le hp.le n.le_succ
    ⟨hg.1.mono this, hg.2.mono this⟩
  obtain ⟨n₀, hn₀⟩ := sen_tower hp hax' hc (level p hp r) hle (exists_periods hp hax' hc r
    (M.mul_nonsing_inv hM.isUnit) h ℓ hg hℓ hdet fun g e n k hx => by
      obtain ⟨x, hxe⟩ := hq g e
      have h1 : ‖x / p ^ n‖ ≤ 1 := hj' (by
        rwa [map_div₀, map_pow, map_natCast, norm_div, norm_pow, div_le_one (by positivity), hxe])
      let u : ℤ_[p] := ⟨_, h1⟩
      have h2 : ‖x / p ^ n - u.appr k‖ ≤ _ :=
        (PadicInt.norm_le_pow_iff_mem_span_pow _ k).2 (PadicInt.appr_spec k u)
      exact ⟨u.appr k, by
        simpa [hxe] using norm_map_le p j hj (n := k) (h2.trans_eq (by simp))⟩)
    fun n => by
    obtain ⟨U, hU, h⟩ := hopen' n
    obtain ⟨π, -, π0, hs1, hs⟩ := exists_unif (p := p) (O := O) U hU
    have hs0 := norm_pos_iff.2 ((map_ne_zero (toC O K)).2 π0)
    refine ⟨_, (one_lt_inv₀ hs0).2 hs1, fun x hx hlt => ?_⟩
    rcases eq_or_ne x 0 with rfl | x0
    · simp
    obtain ⟨m, hm⟩ := hs x x0 fun g hg => (h g hg).elim fun _ => hx _
    rw [hm, ← zpow_neg_one, zpow_lt_zpow_iff_right_of_lt_one₀ hs0 hs1] at hlt
    exact hm ▸ zpow_le_one₀ hs0 hs1.le (by omega)
  obtain ⟨U, hU, h⟩ := hopen' n₀
  refine ⟨U, hU, fun g hg hI => ?_⟩
  obtain ⟨_, hg⟩ := h g ⟨hg, hI⟩
  have hall (n) (hn : n₀ ≤ n) : g ∈ level p hp r n :=
    Nat.le_induction hg (fun n hn ih => hn₀ n hn g ih hI) n hn
  ext a b
  have : ‖(r g - 1) a b‖ ≤ 0 := ge_of_tendsto (tendsto_pow_atTop_nhds_zero_of_lt_one h0.le hp)
    (Filter.eventually_atTop.2 ⟨n₀, fun n hn => (hall n hn).1 a b⟩)
  simpa [sub_eq_zero] using this

omit hj in
theorem sen {d : ℕ} (j : ℚ_[p] →+* CompletedAlgebraicClosure O K) (hj : ∀ x, ‖x‖ ≤ 1 → ‖j x‖ ≤ 1)
    (H : Subgroup (GalK K)) (hH : IsClosed (H : Set (GalK K)))
    (hI : ∀ᶠ g in nhds 1, g ∈ inertia O K → g ∈ H)
    (ρ : H →* GL (Fin d) ℚ_[p]) (hρ : Continuous ρ) (M : Matrix (Fin d) (Fin d) (CompletedAlgebraicClosure O K))
    (hM : M.det ≠ 0)
    (h : ∀ g : H, (ρ g : Matrix (Fin d) (Fin d) ℚ_[p]).map j * M.map ((g : GalK K) • ·) = M) :
    ∃ U : Subgroup (GalK K), IsOpen (U : Set (GalK K)) ∧
      ∀ g : H, g.1 ∈ U → g.1 ∈ inertia O K → ρ g = 1 := by
  have hp0 : (p : ℚ_[p]) ≠ 0 := Nat.cast_ne_zero.2 (Fact.out : p.Prime).ne_zero
  let r : H →* Matrix (Fin d) (Fin d) (CompletedAlgebraicClosure O K) :=
    j.mapMatrix.toMonoidHom.comp ((Units.coeHom _).comp ρ)
  have hr (g a b) : (r g - 1) a b = j (((ρ g).1 - 1) a b) := by
    simp [r, Matrix.one_apply, apply_ite j]
  have hc (n) : ∀ᶠ g in nhds (1 : H), Bd (r g - 1) (‖(p : CompletedAlgebraicClosure O K)‖ ^ n) := by
    refine Filter.eventually_all.2 fun a => Filter.eventually_all.2 fun b => ?_
    have hc : Continuous fun g => ‖((ρ g).1 - 1) a b‖ :=
      (((Units.continuous_val.comp hρ).sub continuous_const).matrix_elem a b).norm
    filter_upwards [hc.continuousAt.eventually_lt (continuousAt_const (y := ‖(p : ℚ_[p])‖ ^ n))
      (by simpa using pow_pos (norm_pos_iff.2 hp0) n)] with g hg
    exact hr g a b ▸ norm_map_le p j hj hg.le
  obtain ⟨U, hU, h1⟩ := sen_of_coord p j hj H hH hI r hc M hM h
    (fun e : Fin d × Fin d => Matrix.entryAddMonoidHom _ e.1 e.2) (fun _ _ _ => rfl)
    (fun e _ _ _ h => h e.1 e.2) (fun _ _ _ h a b => h (a, b)) fun g e => ⟨_, (hr g e.1 e.2).symm⟩
  refine ⟨U, hU, fun g hg hI => Units.ext (Matrix.ext fun a b => j.injective ?_)⟩
  simpa [h1 g hg hI, sub_eq_zero] using (hr g a b).symm

end PeriodRingTheory
