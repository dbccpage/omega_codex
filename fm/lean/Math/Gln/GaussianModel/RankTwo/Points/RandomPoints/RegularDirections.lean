import Gln.GaussianModel.RankTwo.Points.RandomPoints.LocalExcess
import Gln.GaussianModel.RankTwo.Points.RandomPoints.Defs
import Gln.GaussianModel.RankTwo.Points.RandomPoints.DyadicLegs

noncomputable section
namespace RankTwoForms.Points
open GaussianFoundations Maass Lattices Planes Filter Topology Finset Real MeasureTheory
open GaussianFoundations.Motives (Qbar)
open scoped Nat MatrixGroups
variable {τ : Scale} {L : Lin} [World L] {W : AllFields τ L} {p : RayPrime} {θ h c : ℝ} {s w : Leg} {P J j : ℕ}

def dyadicLaw (P : ℕ) : Weight RayPrime := .ofFinset (dyadic P) fun p => log p / classDeg / P

instance : (dyadicLaw P).IsFinite := by unfold dyadicLaw; infer_instance

theorem dyadicLaw_apply (f) : dyadicLaw P f = (∑ p ∈ dyadic P, log p / classDeg * f p) / P := by simp [dyadicLaw, sum_div, div_mul_eq_mul_div]

theorem dyadicMean_eq [Sheaves L] [Places L] (f) : dyadicMean W P f = dyadicLaw P fun p => ∫ v, f p v ∂places W p := (dyadicLaw_apply _).symm

theorem mass_dyadicLaw : (dyadicLaw P).mass ≤ 4 :=
  (dyadicLaw_apply _).trans_le (div_le_of_le_mul₀ P.cast_nonneg zero_le_four (by simpa using sum_dyadic_le P))

theorem dyadicLaw_le_add {f g : RayPrime → ℝ} (o : 0 ≤ c) (l : ∀ p ∈ dyadic P, f p ≤ g p + c) : dyadicLaw P f ≤ dyadicLaw P g + 4 * c := by
  grw [Weight.IsFinite.mono_ae (dyadicLaw P) ((Weight.ae_ofFinset_iff ..).2 fun p m _ => l p m), Weight.map_add, Weight.const, mass_dyadicLaw]

theorem eventually_dyadic {Q : RayPrime → Prop} (k : ∀ᶠ p in cofinite, Q p) : ∀ᶠ P in atTop, ∀ p ∈ dyadic P, Q p :=
  ((eventually_cofinite.1 k).eventually_all.2 fun p _ => eventually_ge_atTop p.1).mono fun _ l p m => by_contra fun n => (l p n).not_gt (mem_dyadic.1 m).1

theorem eventually_prime_ge (J : ℕ) : ∀ᶠ p : RayPrime in cofinite, J ≤ p := RayPrime.tendsto_val.eventually_ge_atTop J

theorem slopes_mod (l : J ≤ p) (f : ℕ → ℝ) : (slopes p fun ζ => f (ζ % p.1 ^ J)) = Weight.uniform (Fin (p.1 ^ J)) (f ·) := by
  have k (N n) : ∑ ζ ∈ range (N * n), f (ζ % N) = n * ∑ ρ ∈ range N, f ρ := by
    induction n with
    | zero => simp
    | succ n k => simpa [Nat.mul_succ, sum_range_add, k, add_mul] using sum_congr rfl fun ρ m => congrArg f (Nat.mod_eq_of_lt (mem_range.1 m))
  obtain ⟨n, e⟩ := pow_dvd_pow p.1 l
  have : n ≠ 0 := right_ne_zero_of_mul (e ▸ pow_ne_zero _ p.2.ne_zero)
  rw [slopes, Weight.map_apply, Weight.uniform_apply, Weight.uniform_apply, ← sum_range fun ζ => f (ζ % p.1 ^ J), ← sum_range, Fintype.card_fin, Fintype.card_fin, e, k]
  push_cast; field_simp

variable (Y : Rules W)

def meanEx (D : Parts W p) (σ : Weight Qbar) (θ : ℝ) (B : G) (s w : Leg) : ℝ := σ fun z => D.mean fun k => Y.ex ⟨B, s, w, z⟩ + Y.defect (θ • D.V k) ⟨B, s, w, z⟩

theorem meanEx_mem (D : Parts W p) (σ : Weight Qbar) [σ.IsMean] {B} : meanEx Y D σ θ B s w ∈ Set.Icc 0 (Y.C + Y.C) :=
  σ.mem_Icc fun _ => D.mean.mem_Icc fun _ => ⟨add_nonneg (Y.ex_nonneg _) (Y.defect_nonneg ..), add_le_add (Y.ex_le _) (Y.defect_le ..)⟩

theorem slopes_localEx_le (D : Parts W p) (σ : Weight Qbar) [σ.IsMean] [σ.IsFinite] (o : 0 < θ) (le : J ≤ p) (l : (w : ℝ) ≤ s) (k : 0 ≤ h)
    (d : θ ≤ h * w * j) (e : j + (⌊(s : ℝ) / w⌋₊ !).factorization p ≤ J) (B)
    (H : ∀ k, ∃ r : Qbar → Fin (p.1 ^ J), (∀ ρ, σ.prob {z | r z = ρ} ≤ (1 + h) / p.1 ^ J) ∧ ∀ᶠ z in σ.ae, Agree W (D.V k) p J z (r z : ℕ)) :
    (slopes p fun ζ => localEx Y p θ ⟨B * upper (ζ : Adele), s, w, 0⟩) ≤ meanEx Y D σ θ B s w + 4 * Y.C * h := by
  have : NeZero p.1 := ⟨p.2.ne_zero⟩
  let E (k z) := Y.ex ⟨B, s, w, z⟩ + Y.defect (θ • D.V k) ⟨B, s, w, z⟩
  have first (ζ : ℕ) : localEx Y p θ ⟨B * upper (ζ : Adele), s, w, 0⟩ ≤ D.mean (E · (ζ % p.1 ^ J : ℕ)) + Y.C * h := by
    have := (congruent_keeps W (γ := .upper ((p.1 ^ J * (ζ / p.1 ^ J) : ℕ) : FldInt))
      (mem_keeps.2 (by simpa using Ideal.mul_mem_right _ _ (Ideal.pow_mem_pow (p.natCast_mem.2 dvd_rfl) J))) l k e (B * upper ((ζ % p.1 ^ J : ℕ) : Adele))).of_le (power_mono d)
    rw [ofInt_upper, mul_assoc, ← upper_add, map_natCast, ← Nat.cast_add, Nat.mod_add_div] at this
    have n := (Near.upper_nat (B := B) (α := 0) l (ζ % p.1 ^ J)).symm
    simp only [zero_add] at n
    exact (localEx_le_add Y o (this.congr n .refl)).trans (add_le_add_left (localEx_le_mean Y D) _)
  have second i : Weight.uniform (Fin (p.1 ^ J)) (fun ρ => E i ρ.1) ≤ σ (E i) + 3 * Y.C * h := by
    obtain ⟨r, a, b⟩ := H i
    have near := Weight.IsFinite.mono_ae σ (f := fun z => E i (r z).1) (g := fun z => E i z + Y.C * h) <| b.mono fun z b =>
      Y.local_le (D.modulus o i) ((b B j l k e).of_le (sub_nonneg.1 (sub_smul _ θ (D.V i) ▸ Places.smul_div_nonneg (sub_nonneg.2 d) (D.moduli.modulus i (mem_univ i)).nonneg)))
    have dom : (σ fun z => 2 * Y.C - E i (r z).1) ≤ (1 + h) * Weight.uniform (Fin (p.1 ^ J)) fun ρ => 2 * Y.C - E i ρ.1 := by
      rw [σ.apply_comp r (2 * Y.C - E i ·.1), Weight.uniform_apply, ← mul_div_assoc, mul_div_right_comm, mul_sum]
      gcongr with ρ
      · unfold E; grw [Y.ex_le, Y.defect_le]; linarith
      · simpa using a ρ
    have pos := Weight.IsFinite.nonneg (.uniform (Fin (p.1 ^ J))) (f := fun ρ => E i ρ.1) fun _ => add_nonneg (Y.ex_nonneg _) (Y.defect_nonneg ..)
    simp only [Weight.map_add, Weight.map_sub, Weight.const, Weight.IsMean.mass_eq] at near dom
    nlinarith
  grw [Weight.IsFinite.mono _ first, Weight.map_add, slopes_mod le fun ρ => D.mean (E · ρ), Weight.IsFinite.comm D.mean, Weight.IsFinite.mono _ second,
    meanEx, Weight.IsFinite.comm D.mean σ, Weight.map_add]
  simp only [Weight.const, Weight.IsMean.mass_eq, E]; linarith

variable (σ : SmallNumbers W)

theorem dyadic_meanEx_fixed : ∃ C > 0, ∀ᶠ P : ℕ in atTop, ∀ (D : ∀ p, Parts W p) B (s w : Leg) θ, 0 < θ → (w : ℝ) ≤ s →
    (dyadicLaw P fun p => meanEx Y (D p) (σ.law P) θ B s w) ≤ 4 * (σ.law P fun z => Y.ex ⟨B, s, w, z⟩) + C * (s / P) * (log (size B) + |log (s / w / P)|) / θ := by
  obtain ⟨C, c, size⟩ := σ.size
  have := Y.C_pos
  refine ⟨Y.C * C, by positivity, size.mono fun P size D B s w θ o l => ?_⟩
  simp only [meanEx, Weight.map_add, Weight.const, Weight.IsMean.mass_eq, one_mul]
  refine add_le_add (mul_le_mul_of_nonneg_right mass_dyadicLaw (Weight.IsFinite.nonneg _ fun _ => Y.ex_nonneg _)) ?_
  rw [Weight.IsFinite.comm]
  refine (Weight.IsFinite.mono_ae _ (size.mono fun z size => ?_)).trans_eq (((σ.law P).const _).trans (by rw [Weight.IsMean.mass_eq, one_mul]))
  have := Y.sum_defect ((dyadic P).sigma fun p => univ (α := (D p).κ)) (fun x => θ • (D x.1).V x.2) (size B s w l) (fun x _ => (D _).modulus o _) <| by
    rintro ⟨p, i⟩ - ⟨p', j⟩ - n
    obtain rfl | n' := eq_or_ne p p'
    · exact (D p).disjoint o (by simp) (by simp) (by simpa using n)
    exact ((inf_le_inf ((D p).le_power o i) ((D p').le_power o j)).trans_eq (power_inf o.le o.le n')).antisymm
      (le_inf ((D _).modulus o _).nonneg ((D _).modulus o _).nonneg)
  simp only [sum_sigma, ← Parts.mul_mean, mul_assoc θ, ← mul_sum, ← le_div_iff₀' o] at this
  grw [dyadicLaw_apply, this]; apply le_of_eq; ring

variable {Y} (H : Scattered Y)
include σ H

theorem dyadic_meanEx : ∃ C > 0, ∀ (m : Member) R, ∀ N > (0 : ℕ), ∀ θ > 0, ∀ᶠ P in atTop, ∀ (D : ∀ p, Parts W p) B, size B ≤ R →
    (dyadicLaw P fun p => meanEx Y (D p) (σ.law P) θ (m.g * B) (m.leg 0 * p.leg) (m.leg 1)) ≤
      C * (N ^ (datum.d + 1) * m.scale 0 * (log (size (m.g * B)) + m.skew) / θ + 1 / N) := by
  obtain ⟨C, c, fixed⟩ := dyadic_meanEx_fixed Y σ
  have := Y.C_pos
  obtain ⟨K, card, _⟩ : ∃ K, Fintype.card (∀ i, Fin (datum.ord i)) = K ∧ (0 : ℝ) ≤ K * C := ⟨_, rfl, by positivity⟩
  refine ⟨9 * (K * C) + (4 * Y.C + 4 * K), by positivity, fun m R N n θ o => ?_⟩
  have a := m.pos 0; have b := m.pos 1; have := m.skew_nonneg
  have e : (0 : ℝ) < 1 / N ^ (datum.d + 2) := by positivity
  obtain ⟨δ, d, ex⟩ := H.ex m R _ e
  have norm (k : LegGroup N) {P : ℕ} (pos : 0 < P) : (k.leg * .real P : Leg) = exp (k.1 / N) * P := by rw [Leg.coe_mul, k.coe_leg, Leg.coe_real (mod_cast pos)]
  have far (k : LegGroup N) : Tendsto (fun P : ℕ => (k.leg * .real P, (1 : Leg))) atTop farLegs :=
    tendsto_comap_iff.2 <| (tendsto_natCast_atTop_atTop.const_mul_atTop (exp_pos (k.1 / N))).congr' <| (eventually_gt_atTop 0).mono fun P pos => by
      simp only [Function.comp, norm k pos, Leg.coe_one, div_one]
  filter_upwards [fixed, eventually_all.2 fun k => (far k).eventually ex, σ.scattered (δ / 3) (by positivity),
    (tendsto_natCast_atTop_atTop.const_mul_atTop a).eventually_ge_atTop (m.scale 1), eventually_gt_atTop 0] with P fixed ex scat big pos D B r
  let E (k : LegGroup N) (p) := meanEx Y (D p) (σ.law P) θ (m.g * B) (m.leg 0 * (k.leg * .real P)) (m.leg 1)
  have half := Problem.half_le_log_size (m.g * B)
  have each (k : LegGroup N) : dyadicLaw P (E k) ≤ 4 * (1 / N ^ (datum.d + 2)) + C * (m.scale 0 * 3) * (3 * (log (size (m.g * B)) + m.skew)) / θ := by
    have one : (k.1 / N : ℝ) ≤ 1 := div_le_one_of_le₀ (mod_cast k.1.2.le) N.cast_nonneg
    have three : exp (k.1 / N) ≤ 3 := by grw [one, exp_one_lt_three]
    refine (fixed D _ _ _ θ o ?_).trans ?_ <;> rw [Leg.coe_mul, norm k pos, m.coe_leg, m.coe_leg]
    · grw [← one_le_exp (by positivity), one_mul, big]
    gcongr 4 * ?_ + C * ?_ * ?_ / _
    · simpa [Member.problem] using ex k (σ.law P) (fun z => by grw [scat, norm k pos, Leg.coe_one, three]; apply le_of_eq; ring) B r
    · grw [three]; apply le_of_eq; field_simp
    · rw [show m.scale 0 * (exp (k.1 / N) * P) / m.scale 1 / P = m.scale 0 / m.scale 1 * exp (k.1 / N) by field_simp, log_mul (by positivity) (exp_ne_zero _), log_exp]
      grw [abs_add_le, abs_of_nonneg (a := (k.1 / N : ℝ)) (by positivity), ← Member.skew]; linarith
  calc
    _ ≤ (dyadicLaw P fun p => ∑ k, E k p) + 4 * (Y.C * (1 / N)) := dyadicLaw_le_add (by positivity) fun p mem => by
      obtain ⟨k, near⟩ := exists_legGroup n mem
      grw [← single_le_sum (f := (E · p)) (fun _ _ => (meanEx_mem ..).1) (mem_univ k)]
      refine (Weight.IsFinite.mono _ fun z => Weight.IsFinite.mono _ fun i => Y.local_le (P := ⟨m.g * B, m.leg 0 * (k.leg * .real P), m.leg 1, z⟩) (h := 1 / N)
        ((D p).modulus o i) (.near ?_)).trans (by simp [E, meanEx])
      refine .of_legs (le_of_eq_of_le ?_ near) (by simp)
      simp only [Leg.log_mul, offset]; congr 1; abel
    _ ≤ 9 * (K * C) * (N ^ (datum.d + 1) * m.scale 0 * (log (size (m.g * B)) + m.skew) / θ) + (4 * Y.C + 4 * K) * (1 / N) := by
      grw [Weight.map_sum, sum_le_sum fun k _ => each k]; apply le_of_eq
      simp only [sum_const, card_univ, Fintype.card_prod, card, Fintype.card_fun, Fintype.card_fin, nsmul_eq_mul]; push_cast; field_simp; ring
    _ ≤ _ := by rw [mul_add (9 * (K * C) + _)]; gcongr ?_ * _ + ?_ * _ <;> linarith [K.cast_nonneg (α := ℝ)]

theorem dyadic_localEx_line : ∃ C > 0, ∀ (m : Member) R, ∀ N > (0 : ℕ), ∀ θ > 0, ∀ᶠ P in atTop, ∀ B, size B ≤ R →
    (dyadicLaw P fun p => slopes p fun ζ => localEx Y p θ (m.problem ⟨B * upper (ζ : Adele), p.leg, 1, 0⟩)) ≤
      C * (N ^ (datum.d + 1) * m.scale 0 * (log (size (m.g * B)) + m.skew) / θ + 1 / N) := by
  obtain ⟨C, c, small⟩ := dyadic_meanEx σ H
  have := Y.C_pos
  refine ⟨C + 16 * Y.C, by positivity, fun m R N n θ o => ?_⟩
  have k : (0 : ℝ) < 1 / N := by positivity
  obtain ⟨J, j, d, deep⟩ := (eventually_depth θ (m.scale 0) k (m.pos 1)).exists
  filter_upwards [small m R N n θ o, σ.parts J _ k, eventually_ge_atTop J, (tendsto_natCast_atTop_atTop.const_mul_atTop (m.pos 0)).eventually_ge_atTop (m.scale 1)]
    with P small parts big ord B r
  have := m.pos 0; have := m.skew_nonneg; have := one_half_pos.trans_le (Problem.half_le_log_size (m.g * B))
  have best (p : RayPrime) : ∃ D : Parts W p, p ∈ dyadic P → (slopes p fun ζ => localEx Y p θ (m.problem ⟨B * upper (ζ : Adele), p.leg, 1, 0⟩)) ≤
      meanEx Y D (σ.law P) θ (m.g * B) (m.leg 0 * p.leg) (m.leg 1) + 4 * Y.C * (1 / N) := by
    by_cases mem : p ∈ dyadic P; swap; exact ⟨.one W p, mem.elim⟩
    rw [mem_dyadic] at mem
    obtain ⟨κ, _, V, mod, sum, H⟩ := parts p mem.1 mem.2
    refine ⟨⟨V, mod, sum⟩, fun _ => ?_⟩
    simpa only [Member.problem_mk, mul_one, mul_assoc m.g] using
      slopes_localEx_le Y ⟨V, mod, sum⟩ _ o (big.trans mem.1.le) (s := m.leg 0 * p.leg) (w := m.leg 1) (by grw [coe_far, m.coe_leg, ord, mem.1.le]) k.le d
        (deep p _ (coe_far ..).le) (m.g * B) H
  choose D le using best
  grw [dyadicLaw_le_add (by positivity) le, small D B r, add_mul C, show 4 * (4 * Y.C * (1 / N)) = 16 * Y.C * (0 + 1 / N) by ring]
  gcongr; positivity

def lineLaw (p : RayPrime) : Weight G := ((Weight.ofMeasure volume).prod (slopes p)).map fun a => basis a.1 * upper (a.2 : Adele)

instance : (lineLaw p).IsMean := inferInstanceAs (Weight.map _ _).IsMean

theorem dyadic_localEx : ∃ C > 0, ∀ (m : Member) (N : ℕ) θ, 0 < N → N ^ (datum.d + 2) * (m.scale 0 * (log (size m.g) + m.skew)) ≤ θ → ∀ᶠ P in atTop,
    (dyadicLaw P fun p => lineLaw p fun B => localEx Y p θ (m.problem ⟨B, p.leg, 1, 0⟩)) ≤ C / N := by
  obtain ⟨C, c, line⟩ := dyadic_localEx_line σ H
  have := Y.C_pos
  have : 0 ≤ ∫ Λ, altitude Λ := integral_nonneg fun _ => (size_pos _).le
  refine ⟨(3 * C + 8 * Y.C) * ((∫ Λ, altitude Λ) + 1), by positivity, fun m N θ n l => ?_⟩
  have a := m.pos 0; have skew := m.skew_nonneg; have half := Problem.half_le_log_size m.g
  have o : 0 < θ := l.trans_lt' (by positivity)
  filter_upwards [line m N N n θ o] with P line
  have each Λ : (dyadicLaw P fun p => slopes p fun ζ => localEx Y p θ (m.problem ⟨basis Λ * upper (ζ : Adele), p.leg, 1, 0⟩)) ≤ (3 * C + 8 * Y.C) / N * min (altitude Λ) N := by
    have two := two_le_altitude Λ
    rcases le_total (altitude Λ) N with low | high
    · have : log (size (m.g * basis Λ)) + m.skew ≤ 2 * altitude Λ * (log (size m.g) + m.skew) := by
        grw [size_mul_le, log_mul (size_pos _).ne' (size_pos _).ne', log_le_sub_one_of_pos (size_pos (basis Λ)), ← altitude]
        exacts [by nlinarith, size_pos _]
      grw [line _ low, min_eq_left low, this, ← l, pow_succ _ (datum.d + 1)]; field_simp; nlinarith
    grw [dyadicLaw_le_add (g := fun _ => 0) (c := 2 * Y.C) (by positivity) fun p _ => Weight.le_const _ fun _ => by simpa using localEx_le Y, min_eq_right high]
    simp [n.ne']; linarith
  refine (Weight.IsFinite.comm ..).ge.trans ?_
  have b : Bdd fun Λ => min (altitude Λ) N := .of_mem fun _ => ⟨le_min (size_pos _).le N.cast_nonneg, min_le_right ..⟩
  have i := b.integrable (μ := volume) (by fun_prop)
  refine (Weight.mono _ each).trans ?_
  grw [Weight.const_mul, Weight.ofMeasure_apply i, integral_mono i integrable_altitude fun _ => min_le_left .., div_mul_eq_mul_div]
  gcongr; linarith

theorem eventually_localEx (m : Member) {ε : ℝ} (e : 0 < ε) : ∀ᶠ θ in atTop, ∀ᶠ P in atTop,
    (dyadicLaw P fun p => lineLaw p fun B => localEx Y p θ (m.problem ⟨B, p.leg, 1, 0⟩)) ≤ ε := by
  obtain ⟨C, -, h⟩ := dyadic_localEx σ H
  obtain ⟨N, n, l⟩ := ((eventually_gt_atTop 0).and ((tendsto_const_div_atTop_nhds_zero_nat C).eventually_le_const e)).exists
  exact (eventually_ge_atTop _).mono fun θ big => (h m N θ n big).mono fun _ => l.trans'

end RankTwoForms.Points
