import Gln.GaussianModel.RankTwo.Square.Interpolation.MarkedPolynomials
import Gln.GaussianModel.MaassForms.RichFields.MixtureHeight

namespace RankTwoForms.Square
open GaussianFoundations GaussianFoundations.Galois GaussianFoundations.Integers Lin.Sub Filter Topology MeasureTheory Set Real

variable {L : Lin} [World L] [Sheaves L] [Places L] {ι : Type} [Finite ι] {Θ : Integers.Theta L} {Q : Square Θ} [Q.Crossings] [Q.Division]
  {P : SubField L} {A : Posn → L.Sub ι} {ε H : ℝ} (f : Q.IsFn P A) (F : Q.Factor) (field : Θ.field ≤ P) (o : ∀ t, On F.sitesᶜ (A t))
  (e : 0 < ε) (card : ε * (Nat.card ι + 2) ≤ 1) (pos : 0 < H) (first : ∀ᶠ t in Posn.atBot, Low P (ε ^ 18 / 12) H (A t))
  (second : ∃ᶠ t in Posn.atTop, Low P (ε ^ 18 / 12) (ε ^ 18 / 12 * F.width * exp t.1) (A t))
include f field o e card pos first second

theorem IsFn.interpolate_off : ∃ Λ ≥ 0, ∀ᶠ s in Posn.atBot, ∃ U, P U ∧ Bdl U ∧ ht U ≤ (1 + ε) * H ∧ grk A - ε ≤ rk U ∧ F.Follows ε U A ∧
    ∀ χ φ, Profile χ → Profile φ → mass χ + mass φ ≤ ε ^ 9 * F.width →
      |F.width * exc (U ⊓ (F.K χ).pow ι) ((F.K (χ + φ)).pow ι) - grk A * mass φ| ≤ ε / 2 * mass φ + Nat.card ι * mass ((Prod.fst ⁻¹' Ioo s.1 (s.1 + Λ)).indicator φ) := by
  have v := F.width_pos
  have c : (0 : ℝ) ≤ Nat.card ι := by simp
  have half : ε ≤ 1 / 2 := by nlinarith
  have power (a b : ℕ) : ε ^ (a + b) ≤ ε ^ a * (1 / 2) ^ b := by rw [pow_add]; gcongr
  have e₉ : 0 < ε ^ 9 := by positivity
  have rank : grk A ∈ Icc 0 (Nat.card ι : ℝ) := isClosed_Icc.mem_of_tendsto f.tendsto_rk (.of_forall fun _ => ⟨rk_nonneg _, rk_le_card _⟩)
  obtain ⟨n, ℓ, h, l, p, all, follows⟩ := f.exists_marks F o e₉ (by linarith [power 0 9]) (by rw [← pow_mul]; exact second)
  have side := sideOf_pos l
  refine ⟨n * sideOf ℓ, by positivity, ?_⟩
  filter_upwards [follows.filter_mono Posn.atBot_le_cocompact, F.eventually_low_marks first o l.le p.le n (ε := ε ^ 9 * F.width * H) (by positivity),
    ((Finset.range n).eventually_all.2 fun j _ => (f.tendsto_rk.comp (tendsto_add_cocompact (rowAt ℓ j))).eventually_const_le
      (sub_lt_self _ (half_pos e₉))).filter_mono Posn.atBot_le_cocompact] with s follows ⟨B, b, low⟩ large
  specialize follows B fun j m => ⟨(b j m).2.1, by grw [excess_le_dist₂, (b j m).2.2, ← pow_mul]⟩
  have marks j (m : j ∈ Finset.range n) : Profile (strip (s + rowAt ℓ j) ℓ h) ∧ On F.sitesᶜ (B j) := ⟨by profile, (b j (Finset.mem_range.1 m)).2.1⟩
  have lt : (1 - ε ^ 9) * F.width < F.width := by nlinarith
  obtain ⟨w', w₁, w₂⟩ := exists_between lt
  have slope u w (l : u ≤ w) (k : w ≤ (1 - ε ^ 9) * F.width) := f.count_sub_le F marks o (follows w' w₂) l (k.trans_lt w₁) w₂.le
  have many := F.le_rk_marks (n := n) (B := B) (r := grk A - ε ^ 9) l.le p.le (fun j => s + rowAt ℓ j) (fun j m => ⟨(b j m).2.1, by
    have := large j (Finset.mem_range.2 m); dsimp at this
    linarith [(b j m).2.2, (abs_le.1 (abs_rk_sub_le (B j) (A (s + rowAt ℓ j)))).1, power 9 9]⟩) ⟨mul_nonneg (by linarith [power 0 9]) v.le, lt.le⟩
  have linear w (m : w ∈ Icc 0 ((1 - ε ^ 9 - ε ^ 3) * F.width + ε ^ 3 * F.width)) :
      |F.count (.range n) (fun j => strip (s + rowAt ℓ j) ℓ h) B w - grk A * w| ≤ 2 * ε ^ 8 * F.width := by
    have a := slope 0 w m.1 (by linarith [m.2]); have b := slope w _ (by linarith [m.2]) le_rfl
    rw [F.count_of_nonpos le_rfl] at a; rw [all, ← Factor.count] at many
    refine abs_le.2 ⟨?_, ?_⟩
    · linear_combination b + many + ε ^ 9 * (m.1 + 2 * F.width * rank.1 + 2 * v.le) + 2 * ε ^ 8 * F.width * card
    · linear_combination a + ε ^ 9 * (m.2 + lt.le + 3 * v.le) + 4 * F.width * power 8 1
  have room : ε ^ 9 * F.width + ε ^ 3 * F.width ≤ (1 - ε ^ 9 - ε ^ 3) * F.width := by rw [← add_mul]; gcongr; linarith [power 0 9, power 0 3]
  refine ⟨_, F.marked_mem field fun j m => (b j (Finset.mem_range.1 m)).1, (low ((1 - ε ^ 9 - ε ^ 3) * F.width)).1, le_of_mul_le_mul_left ?_ v,
    le_of_mul_le_mul_left ?_ v, (follows _ (by nlinarith [pow_pos e 3])).weaken (by linarith [power 1 8]), fun χ φ => ?_⟩
  · grw [(low _).2, all]; linear_combination F.width * H * (by linarith [power 1 8] : 2 * ε ^ 9 ≤ ε)
  · rw [← Factor.count]
    linear_combination (abs_le.1 (linear _ ⟨le_trans (by positivity) room, le_add_of_nonneg_right (by positivity)⟩)).1 +
      F.width * ((ε ^ 8 + ε ^ 2) * (card + ε * rank.2 + 2 * e.le) + (by linarith [power 1 7, power 1 1] : 3 * ε ^ 8 + ε ^ 2 ≤ ε))
  refine Interpolation.abs_layer_le F marks (measurable_fst measurableSet_Ioo) (fun j m σ => not_imp_comm.1 fun z => ?_) rank linear (by positivity) (by positivity)
    (by linarith) room (by
      linear_combination F.width * (ε ^ 8 * (card + 2 * e.le) + (by linarith [power 4 4, pow_pos e 4] : 5 * ε ^ 8 ≤ ε ^ 4 / 2)))
  have : (j + 1 : ℝ) ≤ n := mod_cast Finset.mem_range.1 m
  have z := mem_of_strip z; simp only [Prod.fst_add, rowAt_fst] at z
  constructor <;> nlinarith only [z, this, side, j.cast_nonneg (α := ℝ)]

theorem IsFn.interpolate : ∃ U, P U ∧ Bdl U ∧ ht U ≤ (1 + ε) * H ∧ grk A - ε ≤ rk U ∧ F.Uniform (ε ^ 9 * F.width) ε (grk A) U ∧ F.Follows ε U A := by
  obtain ⟨Λ, l, all⟩ := f.interpolate_off F field o e card pos first second
  obtain ⟨s, all⟩ := Posn.eventually_atBot.1 all
  obtain ⟨N, N₀, many⟩ := ((eventually_gt_atTop 0).and ((tendsto_const_div_atTop_nhds_zero_nat (Nat.card ι : ℝ)).eventually_le_const (half_pos e))).exists
  choose U mem b low rank follows layers using fun k : Fin N => all (s - k.1 * Λ, 0) (sub_le_self _ (by positivity))
  obtain ⟨S, c, on⟩ := f.sites
  choose T c' on' using fun k => exists_on (U k)
  obtain ⟨R, weight, n, off⟩ := Maass.exists_neutral_partition (L := L) (p := fun _ : Fin N => (N : ℝ)⁻¹) (by simp) (by simp [N₀.ne'])
    ((c.union F.countable).union (countable_iUnion c'))
  have u k : R.Off (U k) := off.off_compl (On.inr (On.mono (on' k) (subset_iUnion T k)))
  have K φ : R.Off ((F.K φ).pow ι) := R.Off.pow (off.off_compl (On.inl (On.inr (F.on_K φ))))
  refine ⟨R.mix U, Maass.Partition.In.mix (P := P.toClass) (fun k => field (constants_le_fieldOf _ (n k))) mem, n.bdl_mixture b,
    (n.ht_mix b u).trans_le (R.mean_le fun k _ => low k), (R.le_mean fun k _ => rank k).trans (R.rk_mix u).ge, fun χ φ p q light => ?_, ?_⟩
  · have sum : ∑ k : Fin N, mass ((Prod.fst ⁻¹' Ioo (s - k.1 * Λ) (s - k.1 * Λ + Λ)).indicator φ) ≤ mass φ := by
      simp only [mass, integral_indicator (measurable_fst measurableSet_Ioo)]
      rw [← integral_iUnion_fintype (fun _ => measurable_fst measurableSet_Ioo) ((pairwise_disjoint_on _).2 fun j k m => Set.disjoint_left.2 fun σ x y => by
        have : (j.1 + 1 : ℝ) ≤ k.1 := mod_cast m
        nlinarith [x.1, y.2]) fun _ => q.integrable.integrableOn]
      exact setIntegral_le_integral q.integrable (.of_forall q.nonneg)
    have := q.mass_nonneg
    rw [← R.mix_inf_const U (K χ), R.excess_mix_left (fun k => R.Off.inf (u k) (K χ)) (K _), ← R.mean_const (grk A * mass φ), Finset.mul_sum,
      ← Finset.sum_sub_distrib]
    grw [Finset.abs_sum_le_sum_abs]
    simp only [mul_left_comm F.width, ← mul_sub, abs_mul, abs_of_nonneg (rk_nonneg _)]
    refine (R.mean_le_mean fun k _ => layers k χ φ p q light).trans ?_
    simp only [mul_add, Finset.sum_add_distrib, R.mean_const]; simp only [weight, ← Finset.mul_sum]
    grw [sum]; linear_combination mass φ * many
  · refine (eventually_all.2 follows).mono fun φ h => (eventually_all.2 h).mono fun t h => le_of_eq_of_le ?_ (R.mean_le fun k _ => h k)
    simp only [Factor.jets, R.excess_mix_left u (R.Off.sup (off.off_compl (On.inl (On.inl (on t)))) (K _)), Finset.mul_sum, Finset.sum_div]
    congr! 1; ring

omit f field o e card pos first second

instance interpolation : Q.Interpolation := by
  refine ⟨22, fun ι _ P A H₁ H₂ ε F field f costs pos e card wide o => ?_⟩
  have v := F.width_pos
  have half : ε ≤ 1 / 2 := by nlinarith [(Nat.card ι).cast_nonneg (α := ℝ)]
  have power (a b : ℕ) : ε ^ (a + b) ≤ ε ^ a * (1 / 2) ^ b := by rw [pow_add]; gcongr
  obtain ⟨η, p, η₁, η₂, η₃⟩ := ((eventually_le_nhds pos).and ((eventually_le_nhds (by positivity : 0 < ε ^ 18 / 12)).and
    (eventually_le_nhds (by positivity : 0 < ε ^ 18 / 48 * F.width)))).exists_gt
  have weaken {h h' t} (l : h ≤ h') : Low P η h (A t) → Low P (ε ^ 18 / 12) h' (A t) := fun ⟨B, m, b, d, k⟩ => ⟨B, m, b, d.trans η₂, k.trans l⟩
  obtain ⟨U, m, b, low, rank, layers, follows⟩ := f.interpolate (H := 2 * H₁) F field o e card (by positivity) ((costs η p).1.mono fun _ => weaken (by linarith))
    ((costs η p).2.mono fun _ => weaken (by gcongr; linear_combination wide + η₃ + F.width * power 18 4)).frequently
  refine ⟨U, m, b, ?_, rank, fun χ φ p q l => layers χ φ p q (l.trans (by gcongr ?_ * _; linarith [power 9 13, pow_pos e 9])), follows⟩
  grw [low, power 0 22]; nlinarith only [half, pos]

end RankTwoForms.Square
