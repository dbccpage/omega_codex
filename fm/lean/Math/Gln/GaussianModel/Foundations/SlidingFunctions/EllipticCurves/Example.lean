import Gln.GaussianModel.Foundations.SlidingFunctions.EllipticCurves.Transfer
import Gln.GaussianModel.Foundations.SlidingFunctions.EllipticCurves.Haar

noncomputable section
namespace GaussianFoundations.SlidingFunctions.Elliptic
open NumberField IsDedekindDomain Filter Topology MeasureTheory Real EllipticCurves WeierstrassCurve

def first (R : Type) [CommRing R] : WeierstrassCurve R := ⟨0, 0, 0, 1, 1⟩

theorem first_Δ (R : Type) [CommRing R] : (first R).Δ = -(496 : ℕ) := by norm_num [first, Δ, b₂, b₄, b₆]

theorem first_map {R S : Type} [CommRing R] [CommRing S] (f : R →+* S) : (first R).map f = first S := by ext <;> simp [first]

instance : (first ℚ).IsElliptic := ⟨by simp [first_Δ]⟩

def solutions (p : ℕ) : ℕ := Nat.card {P : ZMod p × ZMod p // P.2 ^ 2 = P.1 ^ 3 + P.1 + 1}

theorem some_solutions : solutions 2 = 2 ∧ solutions 5 = 8 ∧ solutions 7 = 4 ∧ solutions 31 = 32 := by
  simp only [solutions, Nat.card_eq_fintype_card]; decide +kernel

def toPrime : HeightOneSpectrum (𝓞 ℚ) ≃ Nat.Primes := Rat.HeightOneSpectrum.primesEquiv

theorem first_at {𝔭} {p : ℕ} (h : toPrime 𝔭 = p) :
    𝔭.asIdeal.absNorm = p ∧ (¬p ∣ 496 → IsGood (first ℚ) 𝔭 ∧ trace (first ℚ) 𝔭 = p - solutions p) := by
  have e : 𝓞 ℚ ⧸ 𝔭.asIdeal ≃+* ZMod p := by
    subst h
    have := Fact.mk (Rat.HeightOneSpectrum.primesEquiv 𝔭).2
    exact (exists_residue 𝔭).choose.trans <| (IsLocalRing.ResidueField.mapEquiv
      (Rat.HeightOneSpectrum.adicCompletionIntegers.padicIntEquiv 𝔭).toRingEquiv).trans PadicInt.residueField
  have n : 𝔭.asIdeal.absNorm = p := (Nat.card_congr e.toEquiv).trans (Nat.card_zmod _)
  refine ⟨n, fun d => (of_model (W := first _) ⟨fun m => d ?_, 1, by rw [one_smul]; exact first_map _⟩).imp_right fun t => ?_⟩
  · have := congrArg e (Ideal.Quotient.eq_zero_iff_mem.2 m)
    simpa only [first_Δ, map_neg, map_natCast, map_zero, neg_eq_zero, ZMod.natCast_eq_zero_iff] using this
  · rw [t, n, ← count_equiv _ e, first_map, first_map]
    simp [Motives.Series.count, solutions, Affine.equation_iff, first]

theorem twoFields : HasTwoFields (first ℚ) := by
  obtain ⟨𝔭, h⟩ := toPrime.surjective ⟨5, Nat.prime_five⟩
  obtain ⟨𝔮, h'⟩ := toPrime.surjective ⟨7, Nat.prime_seven⟩
  obtain ⟨n, g⟩ := first_at (p := 5) (congrArg Subtype.val h)
  obtain ⟨n', g'⟩ := first_at (p := 7) (congrArg Subtype.val h')
  exact ⟨𝔭, 𝔮, by simp only [n, n', g (by decide), g' (by decide), some_solutions]; norm_num⟩

def firstAngle (p : ℕ) : ℝ := arccos ((p - solutions p) / (2 * √p))

theorem first_cos {p : ℕ} (hp : p.Prime) : solutions p = p - 2 * √p * cos (firstAngle p) := by
  have le : (p - solutions p : ℤ) ^ 2 ≤ 4 * p := by
    by_cases d : p ∣ 2 ^ 4 * 31
    · obtain rfl | rfl : p = 2 ∨ p = 31 := (hp.dvd_mul.1 d).imp (Nat.prime_eq_prime_of_dvd_pow hp Nat.prime_two)
        (Nat.prime_dvd_prime_iff_eq hp (by norm_num)).1
      all_goals simp [some_solutions]
    obtain ⟨𝔭, h⟩ := toPrime.surjective ⟨p, hp⟩
    obtain ⟨n, g⟩ := first_at (p := p) (congrArg Subtype.val h)
    simpa only [n, g d] using trace_sq_le (g d).1
  have pos : 0 < 2 * √p := by have := hp.pos; positivity
  have := abs_le_of_sq_le_sq' (a := (p - solutions p : ℝ)) (by rw [mul_pow, sq_sqrt (by simp)]; exact mod_cast le) pos.le
  rw [firstAngle, cos_arccos ((le_div_iff₀ pos).2 (by linarith)) ((div_le_one pos).2 this.2), mul_div_cancel₀ _ pos.ne', sub_sub_cancel]

theorem first_law (h : HasLaw (first ℚ) semicircle) {s} (null : semicircle (frontier s) = 0) :
    Tendsto (fun x : ℕ => ({p | p ≤ x ∧ p.Prime ∧ firstAngle p ∈ s}.ncard / {p | p ≤ x ∧ p.Prime}.ncard : ℝ)) atTop (𝓝 (semicircle.real s)) := by
  classical
  have := toPrime.infinite_iff.2 inferInstance
  have inj := Nat.Primes.coe_nat_injective.comp toPrime.injective
  let T (x) := (finite_norm_le (K := ℚ) x).toFinset
  have mono : Monotone T := fun x y l 𝔭 => by simpa [T] using (le_trans · l)
  have count (x) (Q : ℕ → Prop) : {p | p ≤ x ∧ p.Prime ∧ Q p}.ncard = ((T x).filter fun 𝔭 => Q (toPrime 𝔭)).card := by
    rw [← Finset.card_image_of_injective _ inj, ← Set.ncard_coe_finset]
    refine congrArg _ (Set.ext fun p => ?_)
    simp only [Finset.mem_coe, Finset.mem_image, Finset.mem_filter, T, Set.Finite.mem_toFinset, Set.mem_ofPred_eq, (first_at rfl).1,
      toPrime.symm.surjective.exists, Function.comp, Equiv.apply_symm_apply]
    exact ⟨fun h => ⟨⟨p, h.2.1⟩, ⟨h.1, h.2.2⟩, rfl⟩, fun ⟨q, h, e⟩ => e ▸ ⟨h.1, q.2, h.2⟩⟩
  refine ((mean_restrict (mono.tendsto_atTop_finset fun 𝔭 => ⟨𝔭.asIdeal.absNorm, by simp [T]⟩) (G := IsGood (first ℚ))
    (f := fun 𝔭 => if firstAngle (toPrime 𝔭) ∈ s then 1 else 0) (g := fun 𝔭 => if angle (first ℚ) 𝔭 ∈ s then 1 else 0) ?_).2
    ((h.sets s null).congr fun x => ?_)).congr fun x => ?_
  · filter_upwards [(Nat.cofinite_eq_atTop ▸ inj.tendsto_cofinite).eventually_gt_atTop 496] with 𝔭 l
    obtain ⟨n, g⟩ := first_at (𝔭 := 𝔭) rfl
    obtain ⟨g, t⟩ := g (Nat.not_dvd_of_pos_of_lt (by decide) l)
    exact ⟨g, if_congr (by simp [EllipticCurves.angle, firstAngle, n, t]) rfl rfl⟩
  · rw [Finset.sum_boole, ← Set.ncard_coe_finset, ← Set.ncard_coe_finset]
    congr 3 <;> simp [T, and_assoc]
  · have := count x fun _ => True
    simp only [and_true] at this
    rw [count, this]; simp

theorem firstExample_of (h : Holds (first ℚ)) : FirstExample where
  curve := ⟨inferInstanceAs (first ℚ).IsElliptic, twoFields⟩
  angles := ⟨firstAngle, fun _ p => ⟨⟨arccos_nonneg _, arccos_le_pi _⟩, first_cos p⟩, fun _ _ a l b =>
    (semicircle_Icc a l b).2 ▸ first_law (h.generic twoFields).law (semicircle_Icc a l b).1⟩
  haar := by
    intro _ _
    obtain ⟨ν, i, m⟩ := exists_haar
    have := m.isProbability
    have := moments_semicircle.isProbability
    have fin (x) := (finite_norm_le x).subset (t := {𝔭 | 𝔭.asIdeal.absNorm ≤ x ∧ IsGood (first ℚ) 𝔭}) fun _ => And.left
    have law := (h.generic twoFields).law.functions
    simp only [finsum_mem_eq_finite_toFinset_sum _ (fin _), Set.ncard_eq_toFinset_card _ (fin _)] at law
    exact ⟨ν, i, ext_of_forall_integral_eq_of_IsFiniteMeasure fun f => tendsto_nhds_unique (weyl m.ae (fun _ => ⟨arccos_nonneg _, arccos_le_pi _⟩)
      (fun n => by rw [m.integral, ← moments_semicircle.integral]; exact law _ (by fun_prop)) f.continuous) (law f f.continuous)⟩

end GaussianFoundations.SlidingFunctions.Elliptic
