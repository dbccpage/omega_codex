import Gln.Functoriality.SmallRank.Adeles.AdelicGroups.LocalField
import Gln.Functoriality.SmallRank.Statements.AutomorphyLifting.GaloisModel
import Gln.Functoriality.SmallRank.HomologicalAlgebra.ArithmeticGroupCohomology.Defs
import Mathlib
section
open NumberField
open AdelicSymplecticBasics (Pl Fv)
open AutomorphyLiftingStatement (Ql Ol)
set_option linter.unusedSectionVars false
noncomputable section
namespace AutomorphicCohomology.RamificationPadicEstimate
variable {F : Type} [Field F] [NumberField F]

theorem not_mem_pow (w : Pl F) (p : ℕ) [hp : Fact p.Prime] (hw : (p : 𝓞 F) ∈ w.asIdeal) :
    (p : 𝓞 F) ∉ w.asIdeal ^ (Module.finrank ℚ F + 1) := by
  intro hmem
  let I : Ideal ℤ := Ideal.span {(p : ℤ)}
  have hI : I.IsMaximal := Int.ideal_span_isMaximal_of_prime p
  have : w.asIdeal.LiesOver I := by
    refine ⟨hI.eq_of_le (inferInstance : (w.asIdeal.under ℤ).IsPrime).ne_top ?_⟩
    rw [Ideal.span_le, Set.singleton_subset_iff]
    show algebraMap ℤ (𝓞 F) (p : ℤ) ∈ w.asIdeal
    simpa using hw
  have he := Ideal.ramificationIdx_le_finrank (R := ℤ) (S := 𝓞 F) (K := ℚ) (L := F) (p := I) (P := w.asIdeal)
  have hmap : Ideal.map (algebraMap ℤ (𝓞 F)) I ≤ w.asIdeal ^ (Module.finrank ℚ F + 1) := by
    rw [Ideal.map_span, Set.image_singleton, Ideal.span_le, Set.singleton_subset_iff]
    simpa using hmem
  have hbdd : BddAbove {n | Ideal.map (algebraMap ℤ (𝓞 F)) I ≤ w.asIdeal ^ n} := by
    by_contra hb
    rw [not_bddAbove_iff] at hb
    have h0 : Ideal.map (algebraMap ℤ (𝓞 F)) I ≤ ⨅ n : ℕ, w.asIdeal ^ n := le_iInf fun n => by
      obtain ⟨k, hk, hnk⟩ := hb n
      exact hk.trans (Ideal.pow_le_pow_right hnk.le)
    rw [Ideal.iInf_pow_eq_bot_of_isDomain w.asIdeal w.isPrime.ne_top] at h0
    have h1 : (p : 𝓞 F) ∈ (⊥ : Ideal (𝓞 F)) := h0 (by
      rw [Ideal.map_span]; exact Ideal.subset_span ⟨(p : ℤ), rfl, by simp⟩)
    rw [Ideal.mem_bot] at h1
    exact hp.out.ne_zero (by exact_mod_cast h1)
  have h3 := le_csSup hbdd hmap
  have h4 : Ideal.ramificationIdx' I w.asIdeal = sSup {n | Ideal.map (algebraMap ℤ (𝓞 F)) I ≤ w.asIdeal ^ n} := rfl
  omega

theorem norm_p_ge (w : Pl F) (p : ℕ) [hp : Fact p.Prime] (hw : (p : 𝓞 F) ∈ w.asIdeal) :
    SymplecticTransfer.qv w ^ (-(Module.finrank ℚ F : ℤ)) ≤ ‖(p : Fv F w)‖ := by
  have hv : Valued.v (p : Fv F w) = w.intValuation (p : 𝓞 F) := by
    have := w.valuedAdicCompletion_eq_valuation (K := F) (p : 𝓞 F)
    rw [IsDedekindDomain.HeightOneSpectrum.valuation_of_algebraMap] at this
    simpa using this
  have p0 : (p : 𝓞 F) ≠ 0 := by exact_mod_cast hp.out.ne_zero
  have hne := w.intValuation_ne_zero _ p0
  have hlt : ¬ w.intValuation (p : 𝓞 F) ≤ WithZero.exp (-((Module.finrank ℚ F + 1 : ℕ) : ℤ)) := fun h =>
    not_mem_pow w p hw ((w.intValuation_le_pow_iff_mem _ _).1 h)
  rw [← WithZero.exp_log hne, WithZero.exp_le_exp, not_le] at hlt
  rw [SymplecticTransfer.norm_of_val w (hv.trans (WithZero.exp_log hne).symm)]
  exact zpow_le_zpow_right₀ (SymplecticTransfer.one_lt_residueCard₇ w).le (by push_cast at hlt; omega)

theorem ext_le (w : Pl F) (p : ℕ) [hp : Fact p.Prime] (hw : (p : 𝓞 F) ∈ w.asIdeal) (φ : Fv F w →+* Ql p)
    (hφ : ∀ x, Valued.v x ≤ 1 ↔ ‖φ x‖ ≤ 1) (k m : ℕ) (hm : k * Module.finrank ℚ F ≤ m) (y : Fv F w)
    (hy : ‖y‖ ≤ (SymplecticTransfer.qv w)⁻¹ ^ m) : ‖φ y‖ ≤ ‖(p : Ql p)‖ ^ k := by
  have hq := SymplecticTransfer.one_lt_residueCard₇ w
  have hP := norm_p_ge w p hw
  have hp0 : (p : Fv F w) ≠ 0 := fun h => by
    rw [h, norm_zero] at hP; exact (not_le.2 (zpow_pos (SymplecticTransfer.residueCard_pos₃ w) _)) hP
  have h1 : ‖y / (p : Fv F w) ^ k‖ ≤ 1 := by
    rw [norm_div, norm_pow, div_le_one (pow_pos (norm_pos_iff.2 hp0) k)]
    calc ‖y‖ ≤ (SymplecticTransfer.qv w)⁻¹ ^ m := hy
      _ ≤ (SymplecticTransfer.qv w)⁻¹ ^ (k * Module.finrank ℚ F) :=
          pow_le_pow_of_le_one (by positivity) (inv_le_one_of_one_le₀ hq.le) hm
      _ = (SymplecticTransfer.qv w ^ (-(Module.finrank ℚ F : ℤ))) ^ k := by
          rw [zpow_neg, zpow_natCast, ← inv_pow, ← pow_mul, mul_comm]
      _ ≤ ‖(p : Fv F w)‖ ^ k := pow_le_pow_left₀ (by positivity) hP k
  have h2 : Valued.v (y / (p : Fv F w) ^ k) ≤ 1 := by
    have := (SymplecticTransfer.mem_int_iff (v := w) _).2 h1
    exact (IsDedekindDomain.HeightOneSpectrum.mem_adicCompletionIntegers (R := 𝓞 F) (K := F) (v := w)).1 this
  have h3 := (hφ _).1 h2
  have pq : (p : Ql p) ≠ 0 := by exact_mod_cast hp.out.ne_zero
  rwa [map_div₀, map_pow, map_natCast, norm_div, norm_pow,
    div_le_one (pow_pos (norm_pos_iff.2 pq) k)] at h3

theorem mem_padicIntegers_iff (p : ℕ) [Fact p.Prime] (x : Ql p) : x ∈ Ol p ↔ ‖x‖ ≤ 1 := by
  rw [Valuation.mem_valuationSubring_iff, PadicAlgCl.valuation_def, ← NNReal.coe_le_coe]
  simp

theorem exists_integral_congr_of_norm_sub_le (p : ℕ) [hp : Fact p.Prime] (z : Ql p) (δ : Ol p) (k : ℕ) (hz : ‖z - δ‖ ≤ ‖(p : Ql p)‖ ^ k) :
    ∃ x : Ol p, (x : Ql p) = z ∧ x - δ ∈ Ideal.span {(p : Ol p) ^ k} := by
  have hp1 : ‖(p : Ql p)‖ ≤ 1 := (mem_padicIntegers_iff p _).1 (natCast_mem (Ol p) p)
  have pq : (p : Ql p) ≠ 0 := by exact_mod_cast hp.out.ne_zero
  have hd : z - δ ∈ Ol p := (mem_padicIntegers_iff p _).2 (hz.trans (pow_le_one₀ (norm_nonneg _) hp1))
  have hz' : z ∈ Ol p := by simpa using add_mem hd δ.2
  refine ⟨⟨z, hz'⟩, rfl, Ideal.mem_span_singleton'.2 ⟨⟨(z - δ) / (p : Ql p) ^ k, (mem_padicIntegers_iff p _).2 ?_⟩, ?_⟩⟩
  · rw [norm_div, norm_pow, div_le_one (pow_pos (norm_pos_iff.2 pq) k)]; exact hz
  · apply Subtype.ext
    push_cast
    field_simp

end AutomorphicCohomology.RamificationPadicEstimate
end
end
section
set_option linter.unusedSectionVars false
noncomputable section
namespace AutomorphicCohomology
namespace QuotientByGenerators
open ArithmeticGroupCohomology
variable {𝒢 : Type} [Group 𝒢] (K : Subgroup 𝒢)
def gen (R : Type) [CommRing R] (k : 𝒢) : MonoidAlgebra R 𝒢 := MonoidAlgebra.single k 1 - MonoidAlgebra.single 1 1
def quo (R : Type) [CommRing R] (x : MonoidAlgebra R 𝒢) : MonoidAlgebra R (𝒢 ⧸ K) :=
  MonoidAlgebra.mapDomain (QuotientGroup.mk : 𝒢 → 𝒢 ⧸ K) x
variable {K}
theorem gen_mem {R : Type} [CommRing R] {k : 𝒢} (hk : k ∈ K) : gen R k ∈ (Level.triv R K).ideal :=
  Ideal.subset_span ⟨⟨k, hk⟩, rfl⟩
theorem quo_sub {R : Type} [CommRing R] (x y : MonoidAlgebra R 𝒢) : quo K R (x - y) + quo K R y = quo K R x := by
  unfold quo
  rw [← MonoidAlgebra.mapDomain_add, sub_add_cancel]
theorem quo_gen {R : Type} [CommRing R] {k : 𝒢} (hk : k ∈ K) (a : MonoidAlgebra R 𝒢) : quo K R (a * gen R k) = 0 := by
  induction a using MonoidAlgebra.induction_linear with
  | zero => simp [quo]
  | add x y hx hy => rw [add_mul]; unfold quo at *; rw [MonoidAlgebra.mapDomain_add, hx, hy, add_zero]
  | single g c =>
    have e : quo K R (MonoidAlgebra.single (g * k) c) = quo K R (MonoidAlgebra.single g c) := by
      unfold quo
      rw [MonoidAlgebra.mapDomain_single, MonoidAlgebra.mapDomain_single, QuotientGroup.eq.2]
      simpa using hk
    have := quo_sub (K := K) (MonoidAlgebra.single (g * k) c) (MonoidAlgebra.single g c)
    rw [e] at this
    have h2 : MonoidAlgebra.single g c * gen R k = MonoidAlgebra.single (g * k) c - MonoidAlgebra.single g c := by
      simp [gen, mul_sub, MonoidAlgebra.single_mul_single]
    rw [h2]
    exact (add_eq_right).1 this
theorem quo_of_mem {R : Type} [CommRing R] {x : MonoidAlgebra R 𝒢} (hx : x ∈ (Level.triv R K).ideal) : quo K R x = 0 := by
  suffices h : ∀ a, quo K R (a * x) = 0 by simpa using h 1
  induction hx using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨k, rfl⟩ := hx
    exact fun a => quo_gen k.2 a
  | zero => intro a; simp [quo]
  | add x y _ _ hx hy => intro a; rw [mul_add]; unfold quo at *; rw [MonoidAlgebra.mapDomain_add, hx, hy, add_zero]
  | smul b x _ hx => intro a; rw [smul_eq_mul, ← mul_assoc]; exact hx _
end QuotientByGenerators
end AutomorphicCohomology
end
end
section
set_option linter.unusedSectionVars false
noncomputable section
namespace AutomorphicCohomology
namespace QuotientSectionReflection
open ArithmeticGroupCohomology QuotientByGenerators
variable {𝒢 : Type} [Group 𝒢] {K : Subgroup 𝒢}
theorem sec_sub {R : Type} [CommRing R] (x : MonoidAlgebra R 𝒢) :
    x - MonoidAlgebra.mapDomain Quotient.out (quo K R x) ∈ (Level.triv R K).ideal := by
  induction x using MonoidAlgebra.induction_linear with
  | zero => simp [quo]
  | add x y hx hy =>
    unfold quo at *
    rw [MonoidAlgebra.mapDomain_add, MonoidAlgebra.mapDomain_add, add_sub_add_comm]
    exact add_mem hx hy
  | single h c =>
    unfold quo
    rw [MonoidAlgebra.mapDomain_single, MonoidAlgebra.mapDomain_single]
    obtain ⟨k, hk⟩ := QuotientGroup.mk_out_eq_mul K h
    have m := (Level.triv R K).ideal.mul_mem_left (MonoidAlgebra.single h c) (gen_mem (R := R) k.2)
    have e : MonoidAlgebra.single h c * gen R k.1 = -(MonoidAlgebra.single h c - MonoidAlgebra.single (h * k.1) c) := by
      simp [gen, mul_sub, MonoidAlgebra.single_mul_single]
    rw [e, neg_mem_iff] at m
    convert m using 3
theorem mem_of_quo {R : Type} [CommRing R] {x : MonoidAlgebra R 𝒢} (h : quo K R x = 0) : x ∈ (Level.triv R K).ideal := by
  have := sec_sub (K := K) x
  rwa [h, MonoidAlgebra.mapDomain_zero, sub_zero] at this
theorem mem_iff {R : Type} [CommRing R] {x : MonoidAlgebra R 𝒢} : x ∈ (Level.triv R K).ideal ↔ quo K R x = 0 :=
  ⟨quo_of_mem, mem_of_quo⟩
theorem quo_map {R S : Type} [CommRing R] [CommRing S] (f : R →+* S) (x : MonoidAlgebra R 𝒢) :
    quo K S (MonoidAlgebra.mapRingHom 𝒢 f x) = MonoidAlgebra.map (f : R →+ S) (quo K R x) := by
  rw [← MonoidAlgebra.coeff_inj]
  show (MonoidAlgebra.mapDomain QuotientGroup.mk (MonoidAlgebra.map (f : R →+ S) x)).coeff = _
  simp only [quo, MonoidAlgebra.coeff_mapDomain, MonoidAlgebra.coeff_map]
  exact Finsupp.mapDomain_mapRange _ _ _ _ (map_add f)
theorem map_eq_zero {M R S : Type} [CommRing R] [CommRing S] (f : R →+* S) (hf : Function.Injective f)
    {x : MonoidAlgebra R M} (h : MonoidAlgebra.map (f : R →+ S) x = 0) : x = 0 := by
  rw [← MonoidAlgebra.coeff_inj] at h ⊢
  have h' : Finsupp.mapRange f (map_zero f) x.coeff = Finsupp.mapRange f (map_zero f) (0 : M →₀ R) := by
    rw [Finsupp.mapRange_zero]; exact h
  exact Finsupp.mapRange_injective f (map_zero f) hf h'
theorem refl (Λ Λ' : Type) [CommRing Λ] [CommRing Λ'] [CharZero Λ'] {w : MonoidAlgebra ℤ 𝒢}
    (h : MonoidAlgebra.mapRingHom 𝒢 (Int.castRingHom Λ') w ∈ (Level.triv Λ' K).ideal) :
    MonoidAlgebra.mapRingHom 𝒢 (Int.castRingHom Λ) w ∈ (Level.triv Λ K).ideal := by
  rw [mem_iff, quo_map] at h ⊢
  rw [map_eq_zero (Int.castRingHom Λ') (fun a b e => Int.cast_injective e) h]
  exact MonoidAlgebra.map_zero _
end QuotientSectionReflection
end AutomorphicCohomology
end
end
section
open Polynomial
noncomputable section
namespace AutomorphicCohomology
namespace TwistsSeparateBlocksProof

variable {K : Type} [Field K]

theorem charpoly_smul_eq {n : ℕ} (A : Matrix (Fin n) (Fin n) K) {c : K} (hc : c ≠ 0) :
    (c • A).charpoly = C (c ^ n) * A.charpoly.comp (C c⁻¹ * X) := by
  classical
  simp_rw [Matrix.charpoly, Matrix.det_apply, Polynomial.sum_comp, Polynomial.smul_comp,
    Polynomial.prod_comp, Finset.mul_sum, mul_smul_comm]
  congr! with σ _
  rw [show c ^ n = ∏ _i : Fin n, c by simp, map_prod, ← Finset.prod_mul_distrib]
  congr! with i _
  by_cases hi : σ i = i
  · simp only [Matrix.charmatrix_apply, hi, Matrix.smul_apply, smul_eq_mul, Matrix.diagonal_apply_eq]
    rw [sub_comp, X_comp, C_comp, mul_sub, ← mul_assoc, ← C_mul, mul_inv_cancel₀ hc, C_1, one_mul, C_mul]
  · simp only [Matrix.charmatrix_apply, Matrix.smul_apply, smul_eq_mul, Matrix.diagonal_apply_ne _ hi, zero_sub,
      neg_comp, C_comp, mul_neg, ← C_mul]

theorem roots_charpoly_smul {n : ℕ} (A : Matrix (Fin n) (Fin n) K) {c : K} (hc : c ≠ 0) :
    (c • A).charpoly.roots = A.charpoly.roots.map (c * ·) := by
  rw [charpoly_smul_eq A hc, roots_C_mul _ (pow_ne_zero _ hc)]
  have h := roots_comp_C_mul_X_add_C A.charpoly c⁻¹ 0 (isUnit_iff_ne_zero.mpr (inv_ne_zero hc))
  simp only [map_zero, add_zero, sub_zero] at h
  rw [h]
  congr 1
  funext x
  simp [Ring.inverse_eq_inv']

theorem zpow_inj_of_not_root {s : K} (hs : s ≠ 0) (hr : ∀ e : ℕ, 0 < e → s ^ e ≠ 1) {i j : ℤ}
    (h : s ^ i = s ^ j) : i = j := by
  have h1 : s ^ (i - j) = 1 := by rw [zpow_sub₀ hs, h, div_self (zpow_ne_zero _ hs)]
  rcases Int.eq_nat_or_neg (i - j) with ⟨m, hm | hm⟩
  · rcases Nat.eq_zero_or_pos m with h0 | h0
    · omega
    · rw [hm, zpow_natCast] at h1; exact absurd h1 (hr m h0)
  · rcases Nat.eq_zero_or_pos m with h0 | h0
    · omega
    · rw [hm, zpow_neg, zpow_natCast, inv_eq_one] at h1; exact absurd h1 (hr m h0)

theorem pair_unique {s x μ : K} (hs : s ≠ 0) (hr : ∀ e : ℕ, 0 < e → s ^ e ≠ 1) (hx : x ≠ 0) {i j : ℤ}
    (hi : x * s ^ i = s ^ (-i) * μ) (hj : x * s ^ j = s ^ (-j) * μ) : i = j := by
  have key : ∀ k : ℤ, x * s ^ k = s ^ (-k) * μ → μ = x * s ^ (k + k) := by
    intro k hk
    rw [zpow_add₀ hs, ← mul_assoc, hk, mul_comm (s ^ (-k)) μ, mul_assoc, ← zpow_add₀ hs, neg_add_cancel,
      zpow_zero, mul_one]
  have := (key i hi).symm.trans (key j hj)
  have h2 := zpow_inj_of_not_root hs hr (mul_left_cancel₀ hx this)
  omega

theorem exists_good {s : K} (hs : s ≠ 0) (hr : ∀ e : ℕ, 0 < e → s ^ e ≠ 1) (α β : Multiset K)
    (h0 : (0 : K) ∉ α) (Z : Finset ℤ) (hZ : α.card * β.card < Z.card) :
    ∃ j ∈ Z, ∀ x ∈ α, ∀ μ ∈ β, x * s ^ j ≠ s ^ (-j) * μ := by
  classical
  by_contra hcon
  push Not at hcon
  have hsub : Z ⊆ (α.toFinset ×ˢ β.toFinset).biUnion
      (fun p => Z.filter (fun j => p.1 * s ^ j = s ^ (-j) * p.2)) := by
    intro j hj
    obtain ⟨x, hx, μ, hμ, he⟩ := hcon j hj
    simp only [Finset.mem_biUnion, Finset.mem_product, Multiset.mem_toFinset, Finset.mem_filter]
    exact ⟨(x, μ), ⟨hx, hμ⟩, hj, he⟩
  have hcard := (Finset.card_le_card hsub).trans Finset.card_biUnion_le
  have hle : ∀ p ∈ α.toFinset ×ˢ β.toFinset,
      (Z.filter (fun j => p.1 * s ^ j = s ^ (-j) * p.2)).card ≤ 1 := by
    intro p hp
    rw [Finset.card_le_one]
    intro i hi j hj
    simp only [Finset.mem_filter] at hi hj
    have hx : p.1 ≠ 0 := by
      rintro h
      rw [Finset.mem_product, Multiset.mem_toFinset] at hp
      exact h0 (h ▸ hp.1)
    exact pair_unique hs hr hx hi.2 hj.2
  have h3 := hcard.trans (Finset.sum_le_card_nsmul _ _ 1 hle)
  simp only [smul_eq_mul, mul_one, Finset.card_product] at h3
  have h4 := Nat.mul_le_mul (Multiset.toFinset_card_le α) (Multiset.toFinset_card_le β)
  omega

theorem le_of_le_add_disj {M P Q : Multiset K} (h : M ≤ P + Q) (hd : ∀ a ∈ M, a ∉ Q) : M ≤ P := by
  classical
  rw [Multiset.le_iff_count] at h ⊢
  intro a
  have h1 := h a
  rw [Multiset.count_add] at h1
  by_cases ha : a ∈ M
  · rw [Multiset.count_eq_zero.mpr (hd a ha), add_zero] at h1; exact h1
  · rw [Multiset.count_eq_zero.mpr ha]; exact Nat.zero_le _

theorem sep {s : K} (hs : s ≠ 0) (hr : ∀ e : ℕ, 0 < e → s ^ e ≠ 1) (α RA RB : Multiset K)
    (h0 : (0 : K) ∉ α) (hα : α.card = RA.card) (Z : Finset ℤ) (hZ : α.card * RB.card < Z.card)
    (h : ∀ j ∈ Z, α.map (fun x => x * s ^ j) ≤ RA.map (s ^ j * ·) + RB.map (s ^ (-j) * ·)) : α = RA := by
  obtain ⟨j, hj, hg⟩ := exists_good hs hr α RB h0 Z hZ
  have e : α.map (fun x => x * s ^ j) = α.map (s ^ j * ·) := Multiset.map_congr rfl (fun x _ => mul_comm _ _)
  have h1 : α.map (s ^ j * ·) ≤ RA.map (s ^ j * ·) := by
    have h5 := h j hj
    rw [e] at h5
    apply le_of_le_add_disj h5
    intro a ha hb
    obtain ⟨x, hx, rfl⟩ := Multiset.mem_map.mp ha
    obtain ⟨μ, hμ, he⟩ := Multiset.mem_map.mp hb
    exact hg x hx μ hμ (by rw [mul_comm]; exact he.symm)
  have h2 : α.map (s ^ j * ·) = RA.map (s ^ j * ·) :=
    Multiset.eq_of_le_of_card_le h1 (by simp [hα])
  exact Multiset.map_injective (mul_right_injective₀ (zpow_ne_zero j hs)) h2

theorem twistsSeparateBlocks_main {K : Type} [Field K] [IsAlgClosed K] (n : ℕ) (A B : Matrix (Fin n) (Fin n) K) (s : K)
    (α : Multiset K) (Z : Finset ℤ) (hs : s ≠ 0) (hr : ∀ e : ℕ, 0 < e → s ^ e ≠ 1) (hcard : α.card = n)
    (h0 : (0 : K) ∉ α) (hZ : n ^ 2 < Z.card)
    (hdiv : ∀ j ∈ Z, (α.map fun x => X - C (x * s ^ j)).prod ∣
      ((s ^ j) • A).charpoly * ((s ^ (-j)) • B).charpoly) :
    A.charpoly = (α.map fun x => X - C x).prod := by
  have hRA : A.charpoly.roots.card = n := by
    rw [IsAlgClosed.card_roots_eq_natDegree, Matrix.charpoly_natDegree_eq_dim, Fintype.card_fin]
  have hRB : B.charpoly.roots.card = n := by
    rw [IsAlgClosed.card_roots_eq_natDegree, Matrix.charpoly_natDegree_eq_dim, Fintype.card_fin]
  have key : α = A.charpoly.roots := by
    apply sep hs hr α _ B.charpoly.roots h0 (by rw [hcard, hRA]) Z (by rw [hcard, hRB, ← pow_two]; exact hZ)
    intro j hj
    have hne : ((s ^ j) • A).charpoly * ((s ^ (-j)) • B).charpoly ≠ 0 :=
      ((Matrix.charpoly_monic _).mul (Matrix.charpoly_monic _)).ne_zero
    have e : (α.map fun x => X - C (x * s ^ j)) = ((α.map fun x => x * s ^ j).map fun a => X - C a) := by
      rw [Multiset.map_map]; rfl
    have h6 := (Multiset.prod_X_sub_C_dvd_iff_le_roots hne _).mp (e ▸ hdiv j hj)
    rwa [roots_mul hne, roots_charpoly_smul _ (zpow_ne_zero _ hs), roots_charpoly_smul _ (zpow_ne_zero _ hs)] at h6
  rw [key]
  exact (prod_multiset_X_sub_C_of_monic_of_roots_card_eq (Matrix.charpoly_monic A)
    (by rw [hRA, Matrix.charpoly_natDegree_eq_dim, Fintype.card_fin])).symm

end TwistsSeparateBlocksProof
end AutomorphicCohomology
end
end
