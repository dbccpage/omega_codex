import Gln.GaussianModel.SteinbergRankThree.ConstantExtension.Statement

noncomputable section
namespace SteinbergRankThree.Constants
open GaussianFoundations GaussianFoundations.Galois GaussianFoundations.Integers GaussianFoundations.Probe Filter NumberField Module
open GaussianFoundations.Ideles (Place pnorm)
open Maass.Legs (Factors primesAbove mem_primesAbove exists_pnorm_eq_pow logb_pnorm_mem eventually_primesAbove)

variable {L L' : Lin} [World L] [World L'] {M : SubField L} {j : PartialFieldEmb M L'} {F : Type} [Field F] [NumberField F]

namespace Carries
variable {U V : L.Div} {V' : L'.Div}

theorem smul (h : Carries j V V') {s : ℝ} (p : 0 < s) : Carries j (s • V) (s • V') := fun _ _ x y a b t q => by
  simpa only [smul_smul, mul_assoc] using h x y a b _ (mul_pos q p)

theorem sum {α : Type} {s : Finset α} {V : α → L.Div} {V' : α → L'.Div} (h : ∀ a ∈ s, Carries j (V a) (V' a)) (p : ∀ a ∈ s, 0 ≤ V a ∧ 0 ≤ V' a)
    (d : (s : Set α).Pairwise fun a b => V a ⊓ V b = 0 ∧ V' a ⊓ V' b = 0) : Carries j (∑ a ∈ s, V a) (∑ a ∈ s, V' a) := fun X Y x y a b t q => by
  have r : 0 ≤ 2 * t := by positivity
  rw [Finset.smul_sum, Finset.smul_sum, lenDist, lenDist,
    mul_distAt_sum _ _ (fun a m => smul_nonneg r (p a m).1) (d.imp fun _ _ k => smul_inf_smul r r k.1),
    mul_distAt_sum _ _ (fun a m => smul_nonneg q.le (p a m).2) (d.imp fun _ _ k => smul_inf_smul q.le q.le k.2)]
  exact Finset.sum_le_sum fun i m => h i m x y a b t q

theorem congr (h : Carries j V V') (u : 0 ≤ U) (v : 0 ≤ V) (null : ddeg |U - V| = 0) : Carries j U V' := fun X Y x y a b t q => by
  have r : 0 ≤ 2 * t := by positivity
  have e : ddeg ((2 * t) • U) = ddeg ((2 * t) • (U + |U - V|)) := by simp [null]
  refine (h x y a b t q).trans ?_
  rw [lenDist, lenDist, distAt_congr (smul_nonneg r u) (smul_le_smul_of_nonneg_left (le_add_of_nonneg_right (abs_nonneg _)) r) e, e]
  exact mul_distAt_mono (smul_nonneg r v) (smul_le_smul_of_nonneg_left (sub_le_iff_le_add'.1 (abs_sub_comm U V ▸ le_abs_self _)) r) X Y

theorem distAt_le (h : Carries j V V') (d : ddeg V = 1) (d' : ddeg V' = 1) {X Y : L.Sub Unit} (x : M X) (y : M Y) (a : Bdl X) (b : Bdl Y) {t : ℝ} (p : 0 < t) :
    distAt (t • V') (j X) (j Y) ≤ 2 * distAt ((2 * t) • V) X Y := le_of_mul_le_mul_left (by
  have := h x y a b t p
  simp only [lenDist, map_smul, d, d', smul_eq_mul] at this; linarith) p

end Carries

namespace Codes
variable {p q : Nat.Primes} {𝔭 : Place F} {div : Place F → L.Div}

theorem eq_of_above (h : 𝔭 ∈ primesAbove F p) (k : 𝔭 ∈ primesAbove F q) : p = q := by
  obtain ⟨f, a, -, e⟩ := exists_pnorm_eq_pow (mem_primesAbove.1 h)
  obtain ⟨g, -, -, e'⟩ := exists_pnorm_eq_pow (mem_primesAbove.1 k)
  exact Subtype.ext (Nat.prime_eq_prime_of_dvd_pow p.2 q.2 (e' ▸ e ▸ dvd_pow_self _ a.ne'))

theorem logb_pos (m : 𝔭 ∈ primesAbove F p) : 0 < Real.logb p (pnorm 𝔭) := one_pos.trans_le (logb_pnorm_mem m).1

variable (F p) in
def total : ℝ := ∑ 𝔭 ∈ primesAbove F p, Real.logb p (pnorm 𝔭)

theorem total_pos : 0 < total F p := by
  obtain ⟨I, max, le⟩ := Ideal.exists_le_maximal (.span {(p.1 : 𝓞 F)}) fun e => by
    have := Ideal.absNorm_eq_one_iff.2 e
    rw [Ideal.absNorm_span_natCast, RingOfIntegers.rank] at this
    exact (Nat.one_lt_pow finrank_pos.ne' p.2.one_lt).ne' this
  have m := le (Ideal.mem_span_singleton_self _)
  exact Finset.sum_pos (fun _ => logb_pos) ⟨⟨I, max.isPrime, fun e => by simp [e, p.2.ne_zero] at m⟩, mem_primesAbove.2 m⟩

theorem degree_pos : (0 : ℝ) < finrank ℚ F := mod_cast finrank_pos

variable (D : PrimeDivisors L' (Option (Place F)))

def primes : PrimeDivisors L' Nat.Primes :=
  have w (p : Nat.Primes) (𝔭 : Place F) : 0 ≤ Real.logb p (pnorm 𝔭) / total F p :=
    div_nonneg (div_nonneg (Real.log_natCast_nonneg _) (Real.log_natCast_nonneg _)) total_pos.le
  have n p 𝔭 := smul_nonneg (w p 𝔭) (D.div_nonneg (some 𝔭))
  { div p := ∑ 𝔭 ∈ primesAbove F p, (Real.logb p (pnorm 𝔭) / total F p) • D.div (some 𝔭)
    div_nonneg p := Finset.sum_nonneg fun 𝔭 _ => n p 𝔭
    divisorDegree_div p := by simp only [map_sum, map_smul, D.divisorDegree_div, smul_eq_mul, mul_one, ← Finset.sum_div]; exact div_self total_pos.ne'
    div_inf ne := sum_inf_sum (n _) (n _) fun _ a _ b => smul_inf_smul (w ..) (w ..) (D.div_inf fun e => ne (eq_of_above a (Option.some.inj e ▸ b))) }

def factor (𝔭 : Place F) : L'.Div := (finrank ℚ F : ℝ)⁻¹ • D.div (some 𝔭)

theorem factors {P} (f : Factors P div) : Factors (primes D) (factor D) where
  nonneg _ := smul_nonneg (by positivity) (D.div_nonneg _)
  divisorDegree_div _ := by simp [factor, D.divisorDegree_div]
  div_inf ne := smul_inf_smul (by positivity) (by positivity) (D.div_inf (by simpa))
  sum := f.sum_logb.mono fun p (e : total F p = _) => by
    rw [finsum_cond_eq_sum_of_cond_iff (t := primesAbove F p) _ fun _ => mem_primesAbove.symm]
    simp [primes, factor, e, smul_smul, div_eq_mul_inv]

variable {D} (h : ∀ᶠ 𝔭 in cofinite, Carries j ((finrank ℚ F : ℝ) • div 𝔭) (D.div (some 𝔭)))
include h

theorem carries {P} (f : Factors P div) : ∀ᶠ p in cofinite, Carries j (P.div p) ((primes D).div p) := by
  filter_upwards [eventually_primesAbove.2 h, f.sum_logb, f.eventually_ddeg_abs_sub_eq_zero] with p h (e : total F p = _) null
  have w {𝔭} (m : 𝔭 ∈ primesAbove F p) := div_pos (logb_pos m) (total_pos (F := F) (p := p))
  have n 𝔭 (m : 𝔭 ∈ primesAbove F p) := smul_nonneg (logb_pos m).le (f.nonneg 𝔭)
  refine .congr (.sum (fun 𝔭 m => ?_) (fun 𝔭 m => ⟨n 𝔭 m, smul_nonneg (w m).le (D.div_nonneg _)⟩) fun _ a _ b ne =>
    ⟨smul_inf_smul (logb_pos a).le (logb_pos b).le (f.div_inf ne), smul_inf_smul (w a).le (w b).le (D.div_inf (by simpa))⟩)
    (P.div_nonneg p) (Finset.sum_nonneg n) null
  simpa only [e, smul_smul, div_mul_cancel₀ _ (degree_pos (F := F)).ne'] using (h 𝔭 m).smul (w m)

variable (keeps : KeepsHeights j)
include keeps

theorem exists_theta {Θ : Integers.Theta L} (f : Factors Θ.primes div) (m : ∀ t, M (Θ.A t)) :
    ∃ Θ' : Integers.Theta L', (∀ t, Θ'.A t = j (Θ.A t)) ∧ Θ'.primes = primes D := by
  obtain ⟨B, b⟩ := Θ.ht_le
  obtain ⟨C, c⟩ := Θ.congruent
  refine ⟨⟨primes D, fun t => j (Θ.A t), ?_, ⟨B, fun t => (keeps (m t) (b t).1).imp_right (·.trans_le (b t).2)⟩, ⟨4 * C, fun s pos => ?_⟩, ?_⟩,
    fun _ => rfl, rfl⟩
  · simpa only [Metric.uniformContinuous_iff, j.dist_eq (m _) (m _)] using Θ.uniformContinuous
  · filter_upwards [c (2 * s) (by positivity), carries h f] with p c k t n l
    have := log_prime_pos p
    refine (k.distAt_le (Θ.primes.divisorDegree_div p) ((primes D).divisorDegree_div p) (m _) (m _) (b _).1 (b _).1 (by positivity)).trans ?_
    simp only [← mul_assoc]; linarith [c t n l]
  · simpa only [Ne, j.eq_iff (m _) (m _)] using Θ.exists_ne

theorem exists_code {n} (C : RayClassTheory.IdeleCode div n) (m : ∀ d, M (C.A d)) : ∃ C' : RayClassTheory.IdeleCode (factor D) n, ∀ d, C'.A d = j (C.A d) := by
  obtain ⟨ne, level, uniform, bdl, ⟨B, b⟩, K, c⟩ := C.isTheta
  refine ⟨⟨D, fun _ => (smul_inv_smul₀ degree_pos.ne' _).symm, C.level, fun d => j (C.A d), ⟨ne, fun u k z => by rw [level u k z], ?_,
    fun z => (keeps (m z) (bdl z)).1, ⟨B, fun z => (keeps (m z) (bdl z)).2.trans_le (b z)⟩, 4 * K, fun s pos => ?_⟩,
    fun u k => C.faithful u fun z => (j.eq_iff (m _) (m _)).1 (k z)⟩, fun _ => rfl⟩
  · simpa only [j.dist_eq (m _) (m _)] using uniform
  filter_upwards [c (2 * s) (by positivity), h] with 𝔭 c k z n
  have : 0 < Real.log (pnorm 𝔭) := Real.log_pos (mod_cast Ideles.one_lt_pnorm 𝔭)
  refine (k.distAt_le (C.div_eq 𝔭 ▸ C.D.divisorDegree_div _) (D.divisorDegree_div _) (m _) (m _) (bdl _) (bdl _) (by positivity)).trans ?_
  simp only [← mul_assoc, ← C.div_eq]; linarith [c z n]

end Codes
end SteinbergRankThree.Constants
