import Gln.PadicHodgeTheory.PeriodRings.Tilt

open WittVector NNReal Filter Topology Polynomial
noncomputable section
namespace PeriodRingTheory

theorem exists_valued_field {P : Type} [CommRing P] (w : Valuation P ℝ≥0) :
    ∃ (F : Type) (_ : Field F) (v : Valuation F ℝ≥0) (g : P →+* F), (∀ x, v (g x) = w x) ∧
      ∀ s, ∃ x y, g y ≠ 0 ∧ g x / g y = s := by
  let D := P ⧸ w.supp
  have le : nonZeroDivisors D ≤ (w.onQuot le_rfl).supp.primeCompl := fun x hx h =>
    nonZeroDivisors.ne_zero hx (by simpa [w.supp_quot_supp] using h)
  refine ⟨FractionRing D, inferInstance, (w.onQuot le_rfl).extendToLocalization le _,
    (algebraMap D _).comp (Ideal.Quotient.mk _),
    fun x => Valuation.extendToLocalization_apply_map_apply _ le _ _, fun s => ?_⟩
  obtain ⟨x, y, hy, e⟩ := IsFractionRing.div_surjective (A := D) s
  obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective x
  obtain ⟨y, rfl⟩ := Ideal.Quotient.mk_surjective y
  exact ⟨x, y, IsFractionRing.to_map_ne_zero_of_mem_nonZeroDivisors (R := D) hy, e⟩

variable (p : ℕ) [Fact p.Prime] (R : Type) [CommRing R] [Fact (¬ IsUnit (p : R))]
  (C : Type) [NormedField C] [IsUltrametricDist C] [CompleteSpace C] [IsAlgClosed C] [CharZero C]
  [Algebra R C] [IsC p R C]

theorem exists_ultralimit_valuation : ∃ w : Valuation (ℕ → PreTilt R p) ℝ≥0,
    ∀ x, Tendsto (fun n => ‖sharp p R C (x n)‖₊) (hyperfilter ℕ) (𝓝 (w x)) := by
  choose w _ hw using fun x : ℕ → PreTilt R p =>
    (isCompact_Icc (a := (0 : ℝ≥0)) (b := 1)).ultrafilter_le_nhds
      ((hyperfilter ℕ).map fun n => ‖sharp p R C (x n)‖₊)
      (le_principal_iff.2 (mem_map.2 (univ_mem' fun n => ⟨zero_le, norm_sharp_le (x n)⟩)))
  replace hw : ∀ x, Tendsto (fun n => ‖sharp p R C (x n)‖₊) (hyperfilter ℕ) (𝓝 (w x)) := hw
  refine ⟨{ toFun := w
            map_zero' := tendsto_nhds_unique (hw 0) (by simp [sharp_zero])
            map_one' := tendsto_nhds_unique (hw 1) (by simp)
            map_mul' := fun x y => tendsto_nhds_unique (hw _) (by simpa using (hw x).mul (hw y))
            map_add_le_max' := fun x y => le_of_tendsto_of_tendsto' (hw _) ((hw x).max (hw y))
              fun n => ?_ }, hw⟩
  exact_mod_cast norm_sharp_add_le (x n) (y n)

theorem exists_ultralimit : ∃ (F S : Type) (_ : Field F) (_ : CommRing S) (_ : Algebra S F)
    (_ : CharP S p) (_ : PerfectRing S p) (v : Valuation F ℝ≥0) (_ : v.Integers S)
    (k : Type) (_ : Field k) (_ : IsAlgClosed k) (_ : CharP k p) (r : S →+* k)
    (f : (ℕ → PreTilt R p) →+* S), Function.Surjective r ∧
      (∀ s, r s = 0 ↔ v (algebraMap _ _ s) < 1) ∧
      (∀ x, Tendsto (fun n => ‖sharp p R C (x n)‖₊) (hyperfilter ℕ) (𝓝 (v (algebraMap _ _ (f x))))) ∧
      ∀ s : S, v (algebraMap _ _ s) < 1 → ∃ x, (∀ n, ‖sharp p R C (x n)‖ < 1) ∧ f x = s := by
  classical
  obtain ⟨w, hw⟩ := exists_ultralimit_valuation p R C
  obtain ⟨F, _, v, g, hg, hF⟩ := exists_valued_field w
  let S := v.valuationSubring
  have hv : v.Integers S := Valuation.valuationSubring.integers v
  let f : (ℕ → PreTilt R p) →+* S := g.codRestrict S fun x => show v _ ≤ 1 from
    (hg x).trans_le (le_of_tendsto' (hw x) fun n => norm_sharp_le (x n))
  have small : ∀ s : S, v s < 1 → ∃ x, (∀ n, ‖sharp p R C (x n)‖ < 1) ∧ f x = s := fun s hs => by
    obtain ⟨x, y, hy0, e⟩ := hF s
    rw [← e, map_div₀, div_lt_one₀ (v.pos_iff.2 hy0), hg, hg] at hs
    have key : ∀ n, ∃ z, ‖sharp p R C z‖ < 1 ∧
        (‖sharp p R C (x n)‖₊ < ‖sharp p R C (y n)‖₊ → x n = y n * z) := fun n => by
      by_cases h : ‖sharp p R C (x n)‖₊ < ‖sharp p R C (y n)‖₊
      · obtain ⟨z, hz⟩ := dvd_of_norm_sharp_le (C := C) (x := x n) (y := y n) h.le
        refine ⟨z, ?_, fun _ => hz⟩
        rw [hz, map_mul, nnnorm_mul] at h
        exact_mod_cast lt_one_of_mul_lt_right h
      · exact ⟨0, by simp [sharp_zero], fun h' => (h h').elim⟩
    choose z hz hxz using key
    refine ⟨z, hz, Subtype.ext ?_⟩
    have h0 : w (x - y * z) = 0 := tendsto_nhds_unique (hw _) (tendsto_const_nhds.congr' (by
      filter_upwards [(hw x).eventually_lt (hw y) hs] with n hn
      simp [hxz n hn, sharp_zero]))
    rw [← hg, v.zero_iff, map_sub, map_mul, sub_eq_zero] at h0
    rw [← e, h0, mul_div_cancel_left₀ _ hy0]
    rfl
  have root : ∀ Q : S[X], Q.Monic → 0 < Q.natDegree → ∃ s, Q.IsRoot s := fun Q hQ hd => by
    obtain ⟨ϖ, hϖ⟩ := exists_sharp (p := p) (R := R) (p : C) (IsC.norm_p R).le
    let c : S := f fun _ => ϖ
    have hc : v c = ‖(p : C)‖₊ := (hg _).trans (tendsto_nhds_unique (hw _) (by simp [hϖ]))
    have hc0 : (c : F) ≠ 0 := v.pos_iff.1 (hc ▸ norm_p_pos p C)
    obtain ⟨P, hP, hdP, hPm⟩ := lifts_and_natDegree_eq_and_monic (f := f)
      ((lifts_iff_coeff_lifts _).2 fun i => by
        rw [coeff_scaleRoots]
        rcases lt_trichotomy i Q.natDegree with hi | rfl | hi
        · refine (small _ ?_).imp fun _ => And.right
          rw [MulMemClass.coe_mul, SubmonoidClass.coe_pow, map_mul, map_pow, hc]
          exact mul_lt_one_of_nonneg_of_lt_one_right (Q.coeff i).2 zero_le
            (pow_lt_one₀ zero_le (by exact_mod_cast IsC.norm_p R) (by omega))
        · exact ⟨1, by simp [hQ.coeff_natDegree]⟩
        · exact ⟨0, by simp [coeff_eq_zero_of_natDegree_lt hi]⟩) ((monic_scaleRoots_iff c).2 hQ)
    have := isDomain_tilt (p := p) (R := R) C
    choose y hy using fun n => exists_root_tilt C (P.map (Pi.evalRingHom _ n)) (hPm.map _) (by
      rwa [hPm.natDegree_map, hdP, natDegree_scaleRoots])
    have h1 : P.eval y = 0 := funext fun n => by
      have := hy n
      rw [IsRoot, eval_map] at this
      exact (eval₂_hom (Pi.evalRingHom _ n) y).symm.trans this
    have h2 : aeval ((f y : F) / c) Q = 0 := by
      have h3 := scaleRoots_eval₂_mul (p := Q) (algebraMap S F) ((f y : F) / c) c
      rw [show algebraMap S F c = c from rfl, mul_div_cancel₀ _ hc0, ← hP,
        show (f y : F) = algebraMap S F (f y) from rfl, eval₂_hom, eval_map, eval₂_hom, h1] at h3
      exact (mul_eq_zero.1 (by simpa [aeval_def] using h3.symm)).resolve_left (pow_ne_zero _ hc0)
    exact ⟨⟨_, hv.mem_of_integral ⟨Q, hQ, h2⟩⟩, Subtype.ext ((eval₂_hom (algebraMap S F) _).symm.trans h2)⟩
  have : CharP S p := (CharP.charP_iff_prime_eq_zero Fact.out).2 (by
    rw [← map_natCast f, CharP.cast_eq_zero, map_zero])
  have : PerfectRing S p := .ofSurjective _ _ fun s => by
    obtain ⟨t, ht⟩ := root (X ^ p - Polynomial.C s) (monic_X_pow_sub_C _ (Fact.out : p.Prime).ne_zero)
      (by simpa using (Fact.out : p.Prime).pos)
    exact ⟨t, by simpa [sub_eq_zero, frobenius_def] using ht⟩
  have : CharP (IsLocalRing.ResidueField S) p := (CharP.charP_iff_prime_eq_zero Fact.out).2 (by
    rw [← map_natCast (IsLocalRing.residue S), CharP.cast_eq_zero, map_zero])
  have : IsAlgClosed (IsLocalRing.ResidueField S) := .of_exists_root _ fun q hq hirr => by
    obtain ⟨Q, rfl, hd, hQ⟩ := lifts_and_natDegree_eq_and_monic
      (mem_lifts_of_surjective (IsLocalRing.residue_surjective (R := S)) q) hq
    obtain ⟨s, hs⟩ := root Q hQ (hd ▸ hirr.natDegree_pos)
    exact ⟨_, hs.map⟩
  refine ⟨F, S, _, _, _, ‹_›, ‹_›, v, hv, _, _, ‹_›, ‹_›, IsLocalRing.residue S, f,
    IsLocalRing.residue_surjective, fun s => ?_, fun x => (hg x).symm ▸ hw x, small⟩
  rw [IsLocalRing.residue_eq_zero_iff, Valuation.mem_maximalIdeal_iff]
  rfl

end PeriodRingTheory
