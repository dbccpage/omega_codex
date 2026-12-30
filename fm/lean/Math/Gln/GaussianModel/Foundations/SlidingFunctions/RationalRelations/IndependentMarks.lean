import Gln.GaussianModel.Foundations.SlidingFunctions.Averages.Basic

namespace GaussianFoundations.SlidingFunctions.Relations
open GaussianFoundations.Flag GaussianFoundations.Motives MeasureTheory Set
open Integers (PrimePlace placesOver)
variable {L : Lin} [World L] [Sheaves L] [Places L] [Averaging L] {D : PrimeDivisors L Nat.Primes} {J : Type} [Fintype J]

theorem crowd {p : J → Nat.Primes} {U : J → Set L.Place} {h : J → ℝ} {m : J → L.Place → L.SubspaceFlag} {ϱ Y} {y : J → L.SubspaceFlag} {S δ ε : ℝ} (inj : p.Injective)
    (meas : ∀ j, MeasurableSet (U j)) (load : ∀ j, h j * (placesOver D (p j)).real (U j) = 1) (bdd : ∀ j, BddFlags (m j)) (stair : IsOrthogonalStaircase ϱ y)
    (const : ∀ j v, (m j v).In (Neutral ·))
    (near : ∀ j, ∀ v ∈ U j, d2 (ϱ + m j v) (ϱ + y j) ≤ δ) (S0 : 0 < S) (ε0 : 0 ≤ ε) (low : height Y ≤ .ofReal (ε * S))
    (resp : ∀ j, ∫⁻ v, .ofReal (1 - response v (h j * S * D.ord (p j) v) (m j v) Y) ∂placesOver D (p j) ≤ .ofReal ε) :
    Fintype.card J - ε * ∑ j, h j ≤ (√(Fintype.card J) + δ * Fintype.card J) * ‖Y‖ + ε := by
  classical
  have h0 (j) : 0 < h j := pos_of_mul_pos_left (load j ▸ one_pos) measureReal_nonneg
  let w := (Finsupp.equivFunOnFinite.symm h).embDomain ⟨p, inj⟩
  have hw (j) : w (p j) = h j := Finsupp.embDomain_apply_self ⟨p, inj⟩ _ j
  have w0 (q) : 0 ≤ w q := by
    by_cases e : q ∈ range p
    · obtain ⟨j, rfl⟩ := e; exact hw j ▸ (h0 j).le
    · exact (Finsupp.embDomain_of_notMem_range _ _ _ e).ge
  have sum {f : PrimePlace L → ℝ} (b : BddReal f) : ∫ ω, f ω ∂loads D w = ∑ j, h j * ∫ v, f (p j, v) ∂placesOver D (p j) := by
    rw [integral_loads w0 subset_rfl b.integrable, Finsupp.support_embDomain, Finset.sum_map]
    exact Finset.sum_congr (by ext; simp [(h0 _).ne']) fun j _ => by rw [← hw]; rfl
  let V (j) : Set (PrimePlace L) := {p j} ×ˢ U j
  have mV (j) : MeasurableSet (V j) := (measurableSet_singleton _).prod (meas j)
  let κ : PrimePlace L → ℝ := (⋃ j, V j).indicator 1
  have bκ : BddReal κ := (BddReal.const 1).indicator (.iUnion mV)
  have hκ (j v) : κ (p j, v) = (U j).indicator 1 v := by simp [κ, V, indicator, inj.eq_iff]
  let μ (ω : PrimePlace L) : L.SubspaceFlag := p.extend m 0 ω.1 ω.2
  have hμ (j v) : μ (p j, v) = m j v := congrFun (inj.extend_apply ..) v
  have cμ (ω) : (μ ω).In (Neutral ·) := by
    simp only [μ, Function.extend_def]; split_ifs; exacts [const _ _, stair.flat.choose_spec.1.neutral stair.flat.choose_spec.1.zero]
  have bμ : BddFlags μ := by
    choose B l using fun j => (bdd j).bounded
    obtain ⟨C, c⟩ := (finite_range B).bddAbove
    have (q : Nat.Primes) : SqMeasurable (μ ⟨q, ·⟩) ∧ ∀ v, ‖μ (q, v)‖ ≤ max C 0 := by
      by_cases e : ∃ j, p j = q
      · obtain ⟨j, rfl⟩ := e; simp only [hμ]; exact ⟨(bdd j).1, fun v => le_max_of_le_left ((l j v).trans (c ⟨j, rfl⟩))⟩
      · simpa [μ, Function.extend_apply' _ _ _ e] using .const _
    exact ⟨.choice (y := fun q (ω : PrimePlace L) => μ (q, ω.2)) (fun q => (this q).1.comp measurable_snd) measurable_fst, _, fun ω => (this ω.1).2 ω.2⟩
  have b := Loaded.bessel (D := D) (s := S) (δ := δ) ⟨w0, S0, bμ⟩ bκ (indicator_nonneg (by simp)) cμ stair mV
    (fun ω n => mem_iUnion.1 (mem_of_indicator_ne_zero n)) (by rintro j ⟨_, v⟩ ⟨rfl, u⟩; exact hμ j v ▸ near j v u) (ne_top_of_le_ne_top (by simp) low)
  have one (j) : ∫ ω in V j, κ ω ∂loads D w = 1 := by
    rw [← integral_indicator (mV j), sum (bκ.indicator (mV j)), Finset.sum_eq_single j (by simp +contextual [V, inj.eq_iff]) (by simp), ← load j,
      ← integral_indicator_one (meas j)]
    congr 2 with v; simp +contextual [V, indicator, hκ]
  rw [sum (by unfold markOrder; fun_prop), sum bκ] at b
  simp only [one, hκ, hμ, integral_indicator_one (meas _), load, one_pow, Finset.sum_const, nsmul_one, Finset.card_univ] at b
  refine le_trans ?_ (b.trans (add_le_add_right ((div_le_iff₀ S0).2 (ENNReal.toReal_le_of_le_ofReal (by positivity) low)) _))
  refine le_trans (b := ∑ j, (1 - ε * h j)) (by simp [Finset.mul_sum]) (Finset.sum_le_sum fun j _ => ?_)
  have := bdd j
  have i : BddReal ((U j).indicator (1 : L.Place → ℝ)) := (BddReal.const 1).indicator (meas j)
  rw [← load j, mul_comm ε, ← mul_sub, ← integral_indicator_one (meas j)]
  refine mul_le_mul_of_nonneg_left (sub_le_comm.1 ?_) (h0 j).le
  simp only [markOrder, hw, mul_comm S]
  rw [← integral_sub i.integrable (BddReal.integrable (by fun_prop)), integral_eq_lintegral_pos_part_sub_lintegral_neg_part (BddReal.integrable (by fun_prop))]
  refine (sub_le_self _ (by simp)).trans (ENNReal.toReal_le_of_le_ofReal ε0 ((lintegral_mono fun v => ?_).trans (resp j)))
  by_cases u : v ∈ U j <;> simp [u]

end GaussianFoundations.SlidingFunctions.Relations
