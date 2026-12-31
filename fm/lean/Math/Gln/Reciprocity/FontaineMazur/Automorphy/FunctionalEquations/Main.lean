import Gln.Reciprocity.FontaineMazur.Automorphy.Completion.Systems
import Gln.Reciprocity.FontaineMazur.Automorphy.Completion.LocalTerms
import Gln.Reciprocity.FontaineMazur.Automorphy.Twists.Hypothesis
import Gln.Reciprocity.FontaineMazur.Automorphy.FunctionalEquations.Global
import Gln.Functoriality.SmallRank.AutomorphicForms.ClozelConjugation.ConjugateSelfDualWeight

open NumberField Filter Topology

namespace FontaineMazurTheory.Automorphy.Completion

open Character Character.Euler Traces.Galois

variable {E : CharactersWithLocalConditions.Fld} [NumberField E] [IsCMField E] {M p c r : ℕ} {τ₀ τ : AutomorphicRepresentationsGL.Cusp E (Fin (2 * r + 1))} {t : Place E → Fin (2 * r + 1) → ℂ}

namespace Equations

theorem level_ne_zero (bad : AreBadPrimes E M p) : M * p ≠ 0 := (Nat.mul_pos bad.pos bad.prime.pos).ne'

theorem mem_dividing_level (bad : AreBadPrimes E M p) {v : Place E} : v ∈ dividing E (M * p) ↔ v.residueChar ∣ M ∨ v.residueChar = p := by
  rw [mem_dividing (level_ne_zero bad), v.residueChar_prime.dvd_mul, Nat.prime_dvd_prime_iff_eq v.residueChar_prime bad.prime]

theorem sum_dividing_level (bad : AreBadPrimes E M p) (f : Place E → ℝ) :
    ∑ v ∈ dividing E (M * p), f v = ∑ v ∈ dividing E M, f v + ∑ v ∈ primesAbove E {p}, f v := by
  classical
  rw [← Finset.sum_union (s₁ := dividing E M) (s₂ := primesAbove E {p})
    (Finset.disjoint_left.2 fun v h h' => bad.not_dvd (mem_primesAbove_singleton.1 h' ▸ (mem_dividing bad.pos.ne').1 h))]
  congr 1; ext v
  rw [mem_dividing_level bad, Finset.mem_union, mem_dividing bad.pos.ne', mem_primesAbove_singleton]

theorem unram_off (bad : AreBadPrimes E M p) {v : Place E} (hv : v ∉ dividing E (M * p)) : SymplecticTransfer.Unram v (AutomorphicTensorProduct.ψv v) :=
  unram fun h => hv ((mem_dividing_level bad).2 (.inl (h.trans bad.discr_dvd)))

theorem sat_twist (bad : AreBadPrimes E M p) (h : IsTwist M p c τ₀ τ t) : RankinSelbergTheory.Sat τ (dividing E (M * p)) t :=
  fun v hv => h.satake v fun k => hv ((mem_dividing (level_ne_zero bad)).2 ((natCast_mem_iff v _).1 k))

theorem hasSatake_twist (bad : AreBadPrimes E M p) (h : IsTwist M p c τ₀ τ t) (v : Place E) (hv : v ∉ dividing E (M * p)) :
    HasSatake v τ (ofFn t v) := ⟨_, sat_twist bad h v hv, rfl⟩

theorem localComponentClass_eq_of_isTwist (bad : AreBadPrimes E M p) (h : IsTwist M p c τ₀ τ t) {v : Place E} (hv : v ∈ dividing E M) : AutomorphicTensorProduct.localComponentClass τ v = AutomorphicTensorProduct.localComponentClass τ₀ v :=
  LocalHarmonicAnalysis.ClassTwistDual.class_eq_of_iso (h.iso v ((natCast_mem_iff v M).2 ((mem_dividing bad.pos.ne').1 hv)))

theorem sum_exponent_le (bad : AreBadPrimes E M p) (h : IsTwist M p c τ₀ τ t) :
    ∑ v ∈ primesAbove E {p}, (factor v τ (trivialForm E)).2 * Real.log (SymplecticTransfer.qv v) ≤ Module.finrank ℚ E * c * Real.log p := by
  grw [← sum_residueDegree_le (F := E) bad.prime, Nat.cast_sum, Finset.sum_mul, Finset.sum_mul]
  refine Finset.sum_le_sum fun v hv => ?_
  rw [mem_primesAbove_singleton] at hv
  obtain ⟨Pd, a, ne, data⟩ := exists_standard_factor v τ (by omega)
  obtain ⟨C, k, le, eq⟩ := h.conductor v ((natCast_mem_iff v p).2 hv.dvd) _ _ _ _ (BaseChangeAndInduction.good_chr (x := WeilDeligneTheory.ptV E v) (χ := 1) continuous_const)
    (fun _ y => one_smul ℂ y) data
  rw [exponent_unique ne eq, residueCard_eq_pow_residueDegree₄, Real.log_pow, hv]
  grw [le]
  push_cast; linarith

end Equations

open Equations

theorem isCuspidal_of_isTwist (bad : AreBadPrimes E M p) (h : IsTwist M p c τ₀ τ t) : IsCuspidal t := by
  obtain ⟨⟨n, _, φ, cusp⟩, (rfl : n = 2 * r + 1), sat, -⟩ := RamanujanSelberg.up E ⟨⟨_, τ⟩, Nat.succ_pos _, h.unitary⟩
  exact ⟨φ, cusp, ((dividing E (M * p)).eventually_cofinite_notMem.mono (hasSatake_twist bad h)).mono fun v k =>
    Eq.subst (motive := RamanujanSelberg.Sat v φ) k.eq (sat v k.sph)⟩

theorem exists_standard_phase (bad : AreBadPrimes E M p) (hr : 0 < r) (h₀ : IsTwist M p c τ₀ τ₀ t) :
    ∃ (θ : ℝ → ℝ) (C : ℝ), ∀ c τ t, IsTwist M p c τ₀ τ t → ObeysRiemann (ofFn t) →
      ∃ (Z : System E) (κ : ℝ), IsBounded (2 * r + 1) Z ∧ (∀ w, w.residueChar ≠ p → Z w = away M (ofFn t) w) ∧
        κ ≤ Module.finrank ℚ E * c * Real.log p + C ∧ EulerPhase (fieldSums Z) fun y => θ y - κ / 2 := by
  have hn : 0 < 2 * r + 1 := by omega
  have u' : (trivialForm E).Unitary := BaseChangeAndInduction.Ar.one_unitary
  obtain ⟨a, b, gam⟩ := RankinSelbergTheory.Main.fe E _ 1 τ₀ _ hn one_pos h₀.unitary u'
  refine ⟨fun y => (phase a y - phase b y) / 2 + ∑ v ∈ dividing E M, phase (AutomorphicRepresentationsGL.evq v (factor v τ₀ (trivialForm E)).1) y,
    ∑ v ∈ dividing E M, (factor v τ₀ (trivialForm E)).2 * Real.log (SymplecticTransfer.qv v), fun c τ t h rh => ?_⟩
  have sat := hasSatake_twist bad h
  have same {v} (hv : v ∈ dividing E M) : factor v τ (trivialForm E) = factor v τ₀ (trivialForm E) := factor_congr (localComponentClass_eq_of_isTwist bad h hv) rfl
  have all (v) : ∃ Y, Y.card ≤ 2 * r + 1 ∧ HasRoots (factor v τ (trivialForm E)).1 Y ∧ (v ∉ dividing E (M * p) → Y = ofFn t v) := by
    by_cases hv : v ∈ dividing E (M * p)
    · exact (exists_hasRoots (factor_eval_zero hn one_pos v)).imp fun Y k =>
        ⟨k.1.trans ((natDegree_factor_le hn one_pos).trans (mul_one _).le), k.2, (absurd hv ·)⟩
    · exact ⟨_, (sat v hv).card.le, (sat v hv).standard hn, fun _ => rfl⟩
  choose Z card roots eq using all
  have bounded := IsBounded.away (Z := Z)
    ⟨card, fun v => norm_le_one hn h.unitary ((Finset.eventually_cofinite_notMem _).mono sat) rh (roots v)⟩ M
  have e := eulerPhase_of_gam (S := dividing E M) hn one_pos h.unitary u'
    (gam _ _ h.unitary u' (RankinSelbergTheory.Main.h2 E _ _ _ h₀.unitary h.unitary fun φ => (h.inf_eq φ).symm) (BaseChangeAndInduction.SupportCharacterSeparation.same_self _))
    ⟨⟨_, bounded⟩, fun v hv => if_pos ((mem_dividing bad.pos.ne').1 hv), fun v hv => by simpa [away, ← mem_dividing bad.pos.ne', hv] using roots v⟩
    fun v hv => (sat v hv).exponent_eq_zero (hasSatake_trivial v) hn one_pos (unram_off bad hv)
  simp +contextual only [sum_dividing_level bad, same] at e
  exact ⟨_, _, bounded, fun v hv => ite_congr rfl (fun _ => rfl) fun k => eq v (by simp [mem_dividing_level bad, hv, k]),
    (add_comm ..).trans_le (add_le_add (sum_exponent_le bad h) le_rfl), e⟩

theorem exists_pair_phase (bad : AreBadPrimes E M p) (hr : 0 < r) (h₀ : IsTwist M p c τ₀ τ₀ t) :
    ∃ θ : ℝ → ℝ, ∀ c τ t c' τ' t', IsTwist M p c τ₀ τ t → IsTwist M p c' τ₀ τ' t' →
      IsBounded (2 * r + 1) (away (M * p) (ofFn t)) → IsBounded (2 * r + 1) (away (M * p) (ofFn t')) →
      ∃ θ', θ' - θ ∈ periodic {p} ∧
        EulerPhase (fieldSums (product (away (M * p) (ofFn t)) (conjugate (away (M * p) (ofFn t'))))) θ' := by
  have hn : 0 < 2 * r + 1 := by omega
  have u₀ := RankinSelbergTheory.EqualRankIntegral.dual_unit h₀.unitary
  obtain ⟨a, b, gam⟩ := RankinSelbergTheory.Main.fe E _ _ τ₀ τ₀.dual hn hn h₀.unitary u₀
  refine ⟨fun y => (phase a y - phase b y) / 2 + ∑ v ∈ dividing E M, phase (AutomorphicRepresentationsGL.evq v (factor v τ₀ τ₀.dual).1) y,
    fun c τ t c' τ' t' h h' bounded bounded' => ?_⟩
  have u' := RankinSelbergTheory.EqualRankIntegral.dual_unit h'.unitary
  have sat := hasSatake_twist bad h
  have sat' (v) := hasSatake_dual (v := v) hn h'.unitary (sat_twist bad h')
  have dual (π : AutomorphicRepresentationsGL.Cusp E (Fin (2 * r + 1))) (v) := (BaseChangeAndInduction.Main.glob E _ π v hn).2.2.2.2.2.1
  have same {v} (hv : v ∈ dividing E M) : factor v τ τ'.dual = factor v τ₀ τ₀.dual :=
    factor_congr (localComponentClass_eq_of_isTwist bad h hv) (by rw [dual, dual, localComponentClass_eq_of_isTwist bad h' hv])
  refine ⟨_, ?_, eulerPhase_of_gam (S := dividing E (M * p)) hn hn h.unitary u'
    (gam _ _ h.unitary u' (RankinSelbergTheory.Main.h2 E _ _ _ h₀.unitary h.unitary fun φ => (h.inf_eq φ).symm)
      (RankinSelbergTheory.Main.h2 E _ _ _ u₀ u' fun φ => by simp only [UnitaryBaseChange.UClW.inf_dual LocalCoefficients.locInf, h'.inf_eq]))
    ⟨⟨_, bounded.product bounded'.conjugate⟩, fun v hv => by simp [product, away, ← mem_dividing (level_ne_zero bad), hv], fun v hv => by
      simpa only [product, conjugate, away, if_neg (mt (mem_dividing (level_ne_zero bad)).2 hv)] using (sat v hv).hasRoots (sat' v hv) hn hn⟩
    fun v hv => (sat v hv).exponent_eq_zero (sat' v hv) hn hn (unram_off bad hv)⟩
  generalize ∑ v ∈ dividing E (M * p), (factor v τ τ'.dual).2 * Real.log (SymplecticTransfer.qv v) = κ
  have const : (fun _ => κ / 2) ∈ periodic {p} := Submodule.subset_span ⟨p, rfl, bad.prime, fun _ => rfl⟩
  refine Eq.subst (motive := (· ∈ periodic {p})) (funext fun y => ?_) (sub_mem (sum_mem fun v hv =>
    phase_mem_periodic (T := {p}) (v := v) (mem_primesAbove_singleton.1 hv) (factor v τ τ'.dual).1) const)
  simp +contextual only [Pi.sub_apply, Finset.sum_apply, sum_dividing_level bad, same]
  ring

end FontaineMazurTheory.Automorphy.Completion
