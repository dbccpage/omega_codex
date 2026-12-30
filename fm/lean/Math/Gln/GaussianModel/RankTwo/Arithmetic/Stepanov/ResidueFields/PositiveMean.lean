import Gln.GaussianModel.RankTwo.Arithmetic.Stepanov.ResidueFields.Embedding

noncomputable section
namespace RankTwoForms.Arithmetic.Legs
open GaussianFoundations GaussianFoundations.Galois GaussianFoundations.Places GaussianFoundations.Integers Maass Stepanov Filter Topology MeasureTheory Real
open Remote (meetAt)

variable (Λ : Legs) {L : Lin} [World L] [Sheaves L] [Places L] {Θ : Integers.Theta L} (Q : Square Θ) [Q.Crossings]

section
variable (Y Z : ℕ → L.Sub Unit) {b h : ℝ}

abbrev meet (h : ℝ) (y : ℕ × PrimePlace L) : ℝ := meetAt y.2.2 (h * (Λ.D y.1 * Q.unit y.2)) (Y y.1) (Z y.1)

def meanMeet : ℝ := sInf {b | ∀ h > 0, ∀ᶠ n in Λ.𝒰, ∫ x, Λ.meet Q Y Z h (n, x) ∂weights Q (Λ.σ n).1 ≤ b}

variable {Λ Q Y Z}

theorem meet_anti {y h'} (d : 0 ≤ Λ.D y.1) (l : h ≤ h') : Λ.meet Q Y Z h' y ≤ Λ.meet Q Y Z h y :=
  Remote.antitone_meetAt _ _ _ (mul_le_mul_of_nonneg_right l (mul_nonneg d (Square.Crossings.unit_nonneg _)))

theorem meet_le_one {y} : Λ.meet Q Y Z h y ≤ 1 := (Remote.meetAt_le_card ..).trans (by simp)

theorem integrable_meet {n σ} : Integrable (fun x => Λ.meet Q Y Z h (n, x)) (weights Q σ) :=
  have : Measurable Q.unit := measurable_from_prod_countable_right Square.Crossings.measurable_unit
  have m := measurable_snd.meetAt (Y n) (Z n) ((this.const_mul (Λ.D n)).const_mul h)
  .of_mem_Icc 0 1 m.aemeasurable (.of_forall fun _ => ⟨by simp, meet_le_one⟩)

theorem meanMeet_le (l : ∀ h > 0, ∀ᶠ n in Λ.𝒰, ∫ x, Λ.meet Q Y Z h (n, x) ∂weights Q (Λ.σ n).1 ≤ b) : Λ.meanMeet Q Y Z ≤ b :=
  csInf_le ⟨0, fun _ h => let ⟨_, l⟩ := (h 1 one_pos).exists; (integral_nonneg fun _ => by simp).trans l⟩ l

theorem eventually_of_meanMeet (l : Λ.meanMeet Q Y Z < b) (p : 0 < h) : ∀ᶠ n in Λ.𝒰, ∫ x, Λ.meet Q Y Z h (n, x) ∂weights Q (Λ.σ n).1 ≤ b := by
  refine (exists_lt_of_csInf_lt ?_ l).elim fun a ⟨m, l⟩ => (m h p).mono fun _ k => k.trans l.le
  exact ⟨2, fun h _ => (((tendsto_weights Q).comp Λ.tendsto_norms).eventually_le_const one_lt_two).mono fun n l =>
    (integral_mono integrable_meet (integrable_const 1) fun _ => meet_le_one).trans (by simpa using l)⟩

end

variable {Λ Q} {ℓ θ : ℝ} {t w : ℕ → ℝ} {𝒱 : Ultrafilter (ℕ × PrimePlace L)} {G : Set (ℕ × PrimePlace L)} {s : Finset ℕ} {Y Z : ℕ → ℕ → L.Sub Unit}
  [HasCopies L]

theorem exists_thickness (n : 0 ≤ w) (g : ∀ y ∈ G, 0 ≤ Λ.D y.1 ∧ (Λ.σ y.1).1 - log y.2.1 ∈ Set.Icc 0 2) {c} (p : 0 < c)
    (k : ∀ 𝒲 (R : Λ.Reduction Q 𝒲), G ∈ 𝒲 → θ < ∑ i ∈ s, w i * rk (R.red (ulim Λ.𝒰 (Y i)) ⊓ R.red (ulim Λ.𝒰 (Z i)))) :
    ∃ h > 0, ∀ᶠ n in Λ.𝒰, window Θ.primes ℓ (t n) {x | (n, x) ∈ G ∧ ∑ i ∈ s, w i * Λ.meet Q (Y i) (Z i) h (n, x) < θ} < c := by
  by_contra! bad
  let B h := {y ∈ G | ∑ i ∈ s, w i * Λ.meet Q (Y i) (Z i) h y < θ}
  have mono : Monotone B := fun h h' l y m =>
    ⟨m.1, (Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (meet_anti (g y m.1).1 l) (n i)).trans_lt m.2⟩
  have basis : IsBasis (0 < ·) B := ⟨⟨1, one_pos⟩, fun a b => ⟨_, lt_min a b, mono.map_inf_le _ _⟩⟩
  obtain ⟨𝒲, l, H⟩ := exists_weight_bound₂ (Λ := Λ) (μ := fun n => window Θ.primes ℓ (t n)) (l := basis.filter) fun S m => by
    obtain ⟨h, q, l⟩ := basis.hasBasis.mem_iff.1 m
    exact ⟨c, p, (bad h q).mono fun n k => k.trans (measure_mono fun x m => l m)⟩
  have mem {h} (q : 0 < h) : ∀ᶠ y in 𝒲, y ∈ B h := l (basis.hasBasis.mem_of_mem q)
  obtain ⟨R⟩ := Random.nonempty_reduction Q ⟨H, (mem one_pos).mono fun y m => (g y m.1).2⟩
  have lt := k 𝒲 R ((mem one_pos).mono fun y m => m.1)
  simp only [R.reduction_ultralimit] at lt
  obtain ⟨h, e, q⟩ := ((eventually_curry_iff.1 ((tendsto_finsetSum s fun i _ =>
    (R.isReduction.tendsto_meetAt (fun y => Y i y.1) fun y => Z i y.1).const_mul (w i)).eventually_const_lt lt)).and eventually_mem_nhdsWithin).exists
  obtain ⟨y, a, b⟩ := (e.and (mem q)).exists
  exact a.not_gt b.2

theorem Random.exists_share_mem (H : Λ.Random Θ ℓ t 𝒱) (g : G ∈ 𝒱) : ∃ a > 0, ∀ (s : Finset ℕ) (Y Z : ℕ → ℕ → L.Sub Unit) (w : ℕ → ℝ) θ, 0 ≤ w →
    (∀ 𝒲 (R : Λ.Reduction Q 𝒲), G ∈ 𝒲 → θ ≤ ∑ i ∈ s, w i * rk (R.red (ulim Λ.𝒰 (Y i)) ⊓ R.red (ulim Λ.𝒰 (Z i)))) →
      a * θ ≤ ∑ i ∈ s, w i * Λ.meanMeet Q (Y i) (Z i) := by
  let G' := {y ∈ G | 0 ≤ Λ.D y.1 ∧ (Λ.σ y.1).1 - log y.2.1 ∈ Set.Icc 0 2}
  obtain ⟨c, p, large⟩ := H.heavy G' (inter_mem g (((Λ.tendsto.comp H.heavy.tendsto).eventually_ge_atTop 0).and H.placed))
  obtain ⟨a, pos, share⟩ := Stepanov.exists_share Q ℓ (ENNReal.half_pos p.ne')
  refine ⟨a, pos, fun s Y Z w θ n k => (le_div_iff₀' pos).1 (le_of_forall_lt_imp_le_of_dense fun θ' lt => (le_div_iff₀' pos).2 ?_)⟩
  obtain ⟨h, q, few⟩ := exists_thickness (ℓ := ℓ) (t := t) (G := G') n (fun _ m => m.2) (ENNReal.half_pos p.ne')
    fun 𝒲 R m => lt.trans_le (k 𝒲 R (mem_of_superset m fun _ m => m.1))
  refine ge_of_tendsto (x := 𝓝[>] 0) (f := fun ε => ∑ i ∈ s, w i * (Λ.meanMeet Q (Y i) (Z i) + ε))
    (tendsto_nhdsWithin_of_tendsto_nhds (Continuous.tendsto' (by fun_prop) _ _ (by simp))) (eventually_mem_nhdsWithin.mono fun ε e => ?_)
  obtain ⟨m, ⟨⟨large, few⟩, share⟩, le⟩ := (((large.and few).and (Λ.tendsto_norms.eventually share)).and
    (s.eventually_all.2 fun i _ => eventually_of_meanMeet (lt_add_of_pos_right (Λ.meanMeet Q (Y i) (Z i)) e) q)).exists
  let f x := ∑ i ∈ s, w i * Λ.meet Q (Y i) (Z i) h (m, x)
  have nonneg : 0 ≤ f := fun x => Finset.sum_nonneg fun i _ => mul_nonneg (n i) (by simp)
  refine le_trans (b := ∫ x, f x ∂weights Q (Λ.σ m).1) ?_ ?_
  · obtain z | z := le_total θ' 0
    · exact (mul_nonpos_of_nonneg_of_nonpos pos.le z).trans (integral_nonneg nonneg)
    grw [← mul_meas_ge_le_integral_of_nonneg (.of_forall nonneg) (integrable_finsetSum _ fun _ _ => integrable_meet.const_mul _) θ',
      ← share (t m), mul_comm]
    refine not_lt.1 fun l => ((ENNReal.add_lt_add l few).trans_eq c.add_halves).not_ge (large.trans ((measure_mono fun x m => ?_).trans (measure_union_le ..)))
    exact (le_or_gt θ' (f x)).imp (⟨·, m.2.2⟩) (⟨m, ·⟩)
  · rw [integral_finsetSum _ fun _ _ => integrable_meet.const_mul _]
    exact Finset.sum_le_sum fun i m => (integral_const_mul ..).trans_le (mul_le_mul_of_nonneg_left (le i m) (n i))

omit [HasCopies L] in
theorem Random.exists_good (H : Λ.Random Θ ℓ t 𝒱) (R : Λ.Reduction Q 𝒱) {Y Z : (FieldUltrapower Λ.𝒰 L).Sub Unit} (l : θ < rk (R.red Y ⊓ R.red Z)) :
    ∃ G ∈ 𝒱, ∀ 𝒲 (R' : Λ.Reduction Q 𝒲), G ∈ 𝒲 → θ ≤ rk (R'.red Y ⊓ R'.red Z) := by
  obtain ⟨⟨Y, -, rfl⟩, Z, -, rfl⟩ := And.intro (exists_ultralimit_eq Y) (exists_ultralimit_eq Z)
  simp only [Reduction.reduction_ultralimit] at l ⊢
  obtain ⟨h, e, p⟩ := ((R.isReduction.lt_meetAt l).and eventually_mem_nhdsWithin).exists
  refine ⟨_, e.and ((Λ.tendsto.comp H.heavy.tendsto).eventually_ge_atTop 0), fun 𝒲 R' g => R'.isReduction.le_rk_inf (Eventually.frequently ?_)⟩
  filter_upwards [Ioc_mem_nhdsGT p] with h' m using mem_of_superset g fun y k => k.1.le.trans (meet_anti k.2 m.2)

end RankTwoForms.Arithmetic.Legs
