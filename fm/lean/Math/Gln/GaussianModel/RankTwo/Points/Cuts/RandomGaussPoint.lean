import Gln.GaussianModel.RankTwo.Points.Cuts.ShortDirections.Defs
import Gln.GaussianModel.RankTwo.Points.Rows.LongestModule
import Gln.GaussianModel.RankTwo.Points.Rows.LengthLimits
import Gln.GaussianModel.RankTwo.Points.Rows.RandomRowLaw

namespace RankTwoForms.Points.Knives
open GaussianFoundations Maass Planes Filter Topology Finset Rows
open GaussianFoundations.Motives (Qbar)
variable {τ : Scale} {L : Lin} [World L] [Sheaves L] [Places L] {W : AllFields τ L} {p : RayPrime} {z : Qbar}

theorem powers_inv_sub (h : z ^ (p.1 ^ p.1 + 1) = 1) (n : ℤ) (e : ℕ) (ne : z ^ e ≠ 1)
    (unit : ∑ i ∈ range (p.1 ^ p.1 + 1), ((n : ZMod p) ^ e) ^ i ≠ 0) : Distinct (IntegralAtPrime W p) z n := by
  obtain ⟨u, hu⟩ : ∃ u, u = ∑ i ∈ range (p.1 ^ p.1 + 1), (n ^ e) ^ i := ⟨_, rfl⟩
  have d : ¬((p : ℕ) : ℤ) ∣ u := fun k => unit (by simpa [hu] using (ZMod.intCast_zmod_eq_zero_iff_dvd ..).2 k)
  have u0 : (u : Qbar) ≠ 0 := mod_cast fun k : u = 0 => d (k ▸ dvd_zero _)
  let x : integralClosure ℤ Qbar := ⟨z, .of_pow (Nat.succ_pos _) (h ▸ isIntegral_one)⟩
  obtain ⟨y, hy⟩ : x - n ∣ ∑ i ∈ range (p.1 ^ p.1 + 1), (x ^ (e * i) - (n : integralClosure ℤ Qbar) ^ (e * i)) := dvd_sum fun i _ => sub_dvd_pow_sub_pow ..
  have zero : ∑ i ∈ range (p.1 ^ p.1 + 1), (z ^ e) ^ i = 0 := by rw [geom_sum_eq ne, pow_right_comm, h]; simp
  have k : -(u : Qbar) = (z - n) * y := by simpa [x, pow_mul, zero, hu] using congr(($hy : Qbar))
  have inv : (z - n) * (-y * (u : Qbar)⁻¹) = 1 := by field_simp; linear_combination k
  exact ⟨sub_ne_zero.1 (left_ne_zero_of_mul_eq_one inv), inv_eq_of_mul_eq_one_right inv ▸ (Powers.of_isIntegral (IsIntegral.neg y.2)).mul (powers_inv d)⟩

theorem distinct_int (h : z ^ (p.1 ^ p.1 + 1) = 1) (ne : z ^ 2 ≠ 1) (n : ℤ) : Distinct (IntegralAtPrime W p) z n := by
  have := Fact.mk p.2
  by_cases k : (n : ZMod p) ^ 2 = 1
  · exact powers_inv_sub h n 2 ne (by simp [k, p.2.ne_zero])
  refine powers_inv_sub h n 1 (fun e => ne (by simp_all)) fun e => k ?_
  have := geom_sum_mul (n : ZMod p) (p.1 ^ p.1 + 1)
  rw [pow_one] at e; rw [e, pow_succ, ZMod.pow_card_pow] at this; linear_combination -this

theorem index_ae (F : Far W) {bad : ℕ → F.I → Qbar → Prop} (C : ℕ)
    (h : ∀ j, ∀ᶠ i in F.𝒰, ∀ U : Finset Qbar, Spread W (F.p i) ((↑) : U → Qbar) → (∀ z ∈ U, bad j i z) → #U ≤ C * F.p i) :
    ∀ᶠ k in F.index.ae, ∀ j, ∀ᶠ i in F.𝒰, ¬bad j i (gaussRoot (F.p i) ^ k i) := by
  classical
  let U j i : Finset Qbar := {z ∈ Polynomial.nthRootsFinset ((F.p i).1 ^ (F.p i).1 + 1) 1 | z ^ 2 ≠ 1 ∧ bad j i z}
  have mem {j i z} : z ∈ U j i ↔ z ^ ((F.p i).1 ^ (F.p i).1 + 1) = 1 ∧ z ^ 2 ≠ 1 ∧ bad j i z := by simp [U]
  have small (j) : ∀ᶠ i in F.𝒰, #(U j i) ≤ C * F.p i := by
    filter_upwards [h j, F.eventually_lies] with i h lies
    have s := Depth.spread_roots (D := ⟨F.p i, F.v i, 1, lies, one_pos⟩) (U := U j i)
      (fun d => (F.p i).2.not_dvd_one ((Nat.dvd_add_right (dvd_pow_self _ (F.p i).2.ne_zero)).1 d)) fun _ m => (mem.1 m).1
    exact h _ ⟨fun z => s.powers z z.2, fun a b n => s.distinct a.2 b.2 (Subtype.coe_ne_coe.2 n),
      fun z => distinct_int (mem.1 z.2).1 (mem.1 z.2).2.1⟩ fun _ m => (mem.1 m).2.2
  let T i := {j ∈ range (Nat.sqrt (F.p i)) | #(U j i) ≤ C * F.p i}.biUnion fun j => insert 1 (insert (-1) (U j i))
  have root : Tendsto (fun i => Nat.sqrt (F.p i)) F.𝒰 atTop := tendsto_atTop.2 fun n => (F.tendsto.eventually_ge_atTop _).mono fun _ => Nat.le_sqrt.2
  have ae : ∀ᶠ k in F.index.ae, ∀ᶠ i in F.𝒰, gaussRoot (F.p i) ^ k i ∉ T i := by
    refine (Weight.ae_ulim_iff_tendsto_prob_zero (p := fun i k => gaussRoot (F.p i) ^ k ∉ T i) _).2 <| squeeze_zero (fun _ => Weight.prob_nonneg ..) (fun i => ?_) <|
      (tendsto_const_div_atTop_nhds_zero_nat (C + 2 : ℝ)).comp root
    have pos := (F.p i).2.pos
    have card : #(T i) ≤ Nat.sqrt (F.p i) * ((C + 2) * F.p i) := by
      refine (card_biUnion_le_card_mul _ _ _ fun j m => ?_).trans (Nat.mul_le_mul_right _ ((card_filter_le ..).trans (card_range _).le))
      grw [card_insert_le, card_insert_le, (mem_filter.1 m).2]; linarith
    simp only [not_not]
    refine (slopes_prob_le (p := F.p i) (c := (gaussRoot (F.p i) ^ ·)) (fun a l b k => (gaussRoot_spec _).pow_inj (Nat.lt_succ_of_lt l) (Nat.lt_succ_of_lt k)) _).trans ?_
    refine (div_le_div_iff₀ (by positivity) (mod_cast Nat.sqrt_pos.2 pos)).2 ?_
    norm_cast; grw [card, mul_right_comm, Nat.sqrt_le]; apply le_of_eq; ring
  filter_upwards [ae] with k ae j
  filter_upwards [ae, small j, root.eventually_gt_atTop j] with i out small lt b
  refine out (mem_biUnion.2 ⟨j, by simp [small, lt], ?_⟩)
  simp only [mem_insert, mem, pow_right_comm _ (k i) (_ ^ _ + 1), (gaussRoot_spec _).pow_eq_one, one_pow, ne_eq, sq_eq_one_iff]; tauto

end RankTwoForms.Points.Knives
