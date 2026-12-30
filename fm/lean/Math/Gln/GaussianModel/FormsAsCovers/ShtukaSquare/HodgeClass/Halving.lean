import Gln.GaussianModel.FormsAsCovers.ShtukaSquare.HodgeClass.GaussianDivisor
import Gln.GaussianModel.AllRanks.RestrictionOfScalars.LocalComponents

noncomputable section
namespace FormsAsCovers.Blur.Hodge
open Grand Chain 𝔸 Filter Finset MeasureTheory
open Matrix hiding vec
variable {n q a : ℕ} {w δ : ℝ}

theorem exists_markov (p : 0 < w) (d : 0 < δ) : ∃ ε > (0 : ℝ), ∀ {I : Type} [Fintype I] [DecidableEq I] {f : I → ℝ} {bad : Finset I} {H : ℝ}, (∀ i, 0 ≤ f i) → 0 ≤ H →
    #bad ≤ ε * Fintype.card I → ∑ i ∈ badᶜ, f i ≤ ε * Fintype.card I * H → #{i | w * H < f i} ≤ δ * Fintype.card I := by
  refine ⟨δ * w / (1 + w), by positivity, fun {I _ _ f bad H} pos h a b => ?_⟩
  have k : (#{i ∈ badᶜ | w * H < f i} : ℝ) ≤ δ * w / (1 + w) * Fintype.card I / w := by
    obtain e | e := eq_empty_or_nonempty {i ∈ badᶜ | w * H < f i}
    · rw [e, card_empty, Nat.cast_zero]; positivity
    have := (sum_lt_sum_of_nonempty e fun i m => (mem_filter.1 m).2).trans_le ((sum_le_sum_of_subset_of_nonneg (filter_subset ..) fun i _ _ => pos i).trans b)
    rw [sum_const, nsmul_eq_mul, ← mul_assoc] at this
    exact (le_div_iff₀ p).2 (lt_of_mul_lt_mul_right this h).le
  grw [card_le_card (t := bad ∪ {i ∈ badᶜ | w * H < f i}) fun i m => by by_cases k : i ∈ bad <;> simp [k, (mem_filter.1 m).2], card_union_le, Nat.cast_add, a, k]
  exact le_of_eq (by field_simp; ring)

theorem IsProper.divisor_term_eq {c : Chain n} (h : IsProper c) (a j) : divisor c (term n a j) =
    factor n a * ((2 ^ j : ℝ) ^ a)⁻¹ * (((2 ^ j : ℝ) ^ n)⁻¹ * divisor c (widen (2 ^ j) (bell n)) + divisor c (widen (2 ^ j)⁻¹ (bell n))) := by
  rw [term, mirror_spread (by positivity), mirror_bell, h.divisor_smul, h.divisor_add, spread, h.divisor_smul]

theorem HasHeight.act {c : Chain n} (h : HasHeight a c) (g : GL (Fin n) 𝔸) : HasHeight a (g • c) := ((exists_height_smul_le a g).choose_spec c h).1

variable [HasField n]

variable (n) in
theorem eventually_card_le (two : 2 ≤ frank n) (p : 0 < w) (d : 0 < δ) : ∀ᶠ q in atTop, ∀ [Fact q.Prime] (ι : Fld n →+* ℚ_[q]) (a) (c : Chain n),
    HasHeight a c → c.IsFixed → c.anomaly q = 0 → c.mirror.anomaly q = 0 → #{i | w * height a c < height a (neighbour ι i • c)} ≤ δ * Fintype.card (Index n q) := by
  obtain ⟨ε, e, markov⟩ := exists_markov p d
  filter_upwards [eventually_sum_le n two e] with q k _ ι a c h f z z'
  obtain ⟨bad, few, k⟩ := k ι c h.1 f z z'
  refine markov (fun _ => height_nonneg ..) (height_nonneg ..) few (hasSum_le (fun j => ?_) (hasSum_sum fun i _ => (h.act _).summable.hasSum) (h.summable.hasSum.mul_left _))
  have := factor_nonneg (n := n) (a := a)
  simp only [(h.smul _).divisor_term_eq, h.divisor_term_eq, ← Finset.mul_sum, sum_add_distrib]
  grw [k (2 ^ j) (by positivity), k (2 ^ j)⁻¹ (by positivity)]; exact le_of_eq (by ring)

theorem exists_of_card_le {I α : Type} [Fintype I] [Nonempty I] [Fintype α] {f : α → I → ℝ} {H : α → ℝ}
    (h : ∀ j, #{i | H j < f j i} ≤ (Fintype.card α + 1 : ℝ)⁻¹ * Fintype.card I) : ∃ i, ∀ j, f j i ≤ H j := by
  classical
  by_contra! k
  have a : (Fintype.card I : ℝ) ≤ ∑ j, (#{i | H j < f j i} : ℝ) := mod_cast (card_le_card (s := univ) fun i _ => by simpa using k i).trans card_biUnion_le
  refine (a.trans (sum_le_sum fun j _ => h j)).not_gt ?_
  rw [sum_const, nsmul_eq_mul, ← mul_assoc]
  exact mul_lt_of_lt_one_left (by positivity) ((div_lt_one (by positivity)).2 (by simp))

variable (n) in
theorem eventually_divisor_le (two : 2 ≤ frank n) (p : 0 < w) : ∀ᶠ q in atTop, ∀ [Fact q.Prime] (ι : Fld n →+* ℚ_[q]) (c : Chain n), IsProper c → c.IsFixed →
    c.anomaly q = 0 → c.mirror.anomaly q = 0 → ∀ R > 0, ∃ i, divisor (neighbour ι i • c) (widen R (bell n)) ≤ w * divisor c (widen R (bell n)) := by
  obtain ⟨ε, e, markov⟩ := exists_markov (δ := (Fintype.card Unit + 1 : ℝ)⁻¹) p (by positivity)
  filter_upwards [eventually_sum_le n two e] with q k _ ι c h f z z' R r
  obtain ⟨bad, few, k⟩ := k ι c h f z z'
  have t := (isTheta_bell (n := n)).widen r
  exact (exists_of_card_le fun _ : Unit => markov (fun _ => t.divisor_nonneg _) (t.divisor_nonneg c) few (k R r)).imp fun _ h => h ()

theorem det_of_unipotent {κ R : Type} [Fintype κ] [DecidableEq κ] [CommRing R] [IsReduced R] {M : Matrix κ κ R} (h : IsNilpotent (1 - M)) : M.det = 1 := by
  simpa [eval_charpoly, sub_eq_zero] using ((isNilpotent_charpoly_sub_pow_of_isNilpotent h).map (Polynomial.evalRingHom 1)).eq_zero

theorem exists_special [Fact q.Prime] (ι : Fld n →+* ℚ_[q]) (i) :
    ∃ g, resGL n g = neighbour ι i ∧ g.det = 1 ∧ RamanujanBound.Cusp.compArch g = 1 ∧ ∀ v, ↑q ∉ v.asIdeal → RamanujanBound.Cusp.comp v g = 1 := by
  obtain ⟨g, e⟩ := exists_restrictScalarsGL_eq (embed_mem ι (shear _ _ (wall_ray 0 i.1 i.2)))
  have : IsReduced (GaussianFoundations.Ideles.Adele (Fld n)) := ⟨fun x h => Prod.ext (funext fun w => ((h.map (RingHom.fst _ _)).map (Pi.evalRingHom _ w)).eq_zero)
    (DFunLike.ext _ _ fun v => (h.map (GaussianFoundations.Ideles.ev v)).eq_zero)⟩
  refine ⟨g, e, Units.ext (det_of_unipotent ⟨2, resMat_injective n (ext_iff_mulVec.2 fun x => ?_)⟩), realGL_restrictScalarsGL_eq_one.1 (by simp [e]), fun v o => ?_⟩
  · have k (x) : (1 - (resGL n g).1) *ᵥ x = -lift ι (((q : ℚ_[q])⁻¹ * (wall 0 i.1 i.2 ⬝ᵥ part ι x)) • ray 0 i.1) := by simp [e, sub_mulVec, embed_mulVec, shear_mulVec]
    rw [map_pow, map_sub, map_one, ← val_restrictScalarsGL, sq, ← mulVec_mulVec, k, k]; simp
  obtain ⟨p, m⟩ := exists_prime_mem v
  rw [← map_one (RamanujanBound.Cusp.comp v)]
  exact (ev_restrictScalarsGL_eq (p := p)).1 (by rw [e, ev_embed ι _ fun e => o (e ▸ m)]; simp) v m

end FormsAsCovers.Blur.Hodge
