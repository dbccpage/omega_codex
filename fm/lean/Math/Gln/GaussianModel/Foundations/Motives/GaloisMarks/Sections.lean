import Gln.GaussianModel.Foundations.Motives.GaloisMarks.StripProfiles
import Gln.GaussianModel.Foundations.Motives.GaloisMarks.LatticeExpressions

noncomputable section
namespace GaussianFoundations.Motives.Marks
open GaussianFoundations.Flag MeasureTheory Set Real Filter Topology
open Integers (PrimePlace placesOver window log_prime_pos prime_pos weight_pos)
open Rules (IsOpenProfile mass comass)
open scoped BigOperators
variable {L : Lin} [World L] {X X' R : L.Sub Unit} {H a c τ Ω ξ ξ' : ℝ}

def surplus (y : L.SubspaceFlag) (τ : ℝ) : ℝ := ∫ x, max (x - τ) 0 ∂y.law

theorem surplus_sub (y : L.SubspaceFlag) (τ) (p : 0 ≤ c) : c * rk (y (τ + c)) ≤ surplus y τ - surplus y (τ + c) ∧ surplus y τ - surplus y (τ + c) ≤ c * rk (y τ) := by
  have l : τ ≤ τ + c := by linarith
  have i : IntervalIntegrable (fun t => rk (y t)) volume τ (τ + c) := Antitone.intervalIntegrable fun _ _ l => rk_mono (y.step_le l)
  rw [surplus, surplus, ← (integral_above y _).2, ← (integral_above y _).2, intervalIntegral.integral_Ioi_sub_Ioi (integral_above y _).1 l]
  exact ⟨by simpa using intervalIntegral.integral_mono_on l intervalIntegrable_const i fun _ h => rk_mono (y.step_le h.2),
    by simpa using intervalIntegral.integral_mono_on l i intervalIntegrable_const fun _ h => rk_mono (y.step_le h.1)⟩

theorem trimmed_bot : Trimmed H (⊥ : L.Sub Unit) := ⟨Bdl.bot, fun _ l => by simp [le_bot_iff.1 l]⟩

theorem trimmed_sup (h : Trimmed H X) (k : Trimmed H X') : Trimmed H (X ⊔ X') := ⟨Bdl.sup h.bdl k.bdl, fun {Y} b l => by
  have x := k.ht_sub_ht_inf_le_mul_exc b; have y := h.ht_sub_ht_inf_le_mul_exc (Bdl.sup k.bdl b)
  have u := ht_sup_add_inf k.bdl b; have v := ht_sup_add_inf h.bdl (Bdl.sup k.bdl b)
  simp only [exc, ← sup_assoc, sup_eq_left.2 l] at x y v; linarith⟩

variable [Sheaves L] [Places L] {D : PrimeDivisors L Nat.Primes} {G : Type} [Group G] [Fintype G] {w : ℕ} {Q T : ℝ → L.Sub Unit} {p : Nat.Primes}

namespace Setup
variable (A : Setup D G) (w)

def Zeros (U : Set Nat.Primes) (Ω ξ a : ℝ) (R : L.Sub Unit) : Prop :=
  ∀ g, Vanishes D U ((a - ((w : ℝ) ^ 7)⁻¹ / 2) * exp (ξ - A.t)) R (A.StripKernel w Ω ξ g)

structure IsBand (Q : ℝ → L.Sub Unit) : Prop where
  anti : Antitone Q
  bdl (a : ℝ) : Bdl (Q a)
  ht_le (a : ℝ) : ht (Q a) ≤ w * exp (-A.t)
  on (a : ℝ) : On A.C.sites (Q a)
  band : ∃ ϑ, IsOpenProfile ϑ ∧ mass ϑ = 1 ∧ (∀ z, 0 < ϑ z → A.Z.pos z < -(A.t + 1)) ∧ ∀ a ∈ Ioo (0 : ℝ) w, Q a = A.C.K w (a • ϑ)
  le_rk : ∀ a ∈ Icc (0 : ℝ) w, w - a ≤ w * rk (Q a)
  zeros {Ω ξ : ℝ} : w ^ 5 ≤ Ω → Beyond Ω ξ → ∀ a ∈ Icc (0 : ℝ) w, A.Zeros w {p | ξ + 1 < log p} Ω ξ a (Q a)

structure Below (ξ₀ τ e : ℝ) (X : L.Sub Unit) : Prop where
  trimmed : Trimmed (w ^ 9 * exp (-A.t)) X
  le {Ω ξ : ℝ} : w ^ 5 ≤ Ω → Beyond Ω ξ → ξ₀ < ξ → 𝔼 g, exc X (A.StripKernel w Ω ξ g ⊔ A.Y ξ g τ) ≤ e * co G w (Ω ^ 2)⁻¹ (Ω ^ 5)⁻¹

namespace BoundsData
variable {A w} [Averages L] [Stepanov L] (h : A.BoundsData w)
include h

omit [Averages L] in
theorem exists_isBand : ∃ Q, A.IsBand w Q := by
  have p := h.pos
  obtain ⟨Q, a, b, c, d⟩ := Stepanov.exists_zeros A.C (w := w) (A.t + 1) (η := min ((w : ℝ) ^ 8)⁻¹ (w * exp (-A.t))) (by simpa using p) (by positivity)
  refine ⟨Q, a, fun a => (b a).1, fun a => (b a).2.1.trans (min_le_right ..), fun a => (b a).2.2, c, fun a m => (d a m).1, fun {Ω ξ} l f a m g => ?_⟩
  have k := (h.pow 5).mono l
  have := (d a m).2 G _ _ _ g (h.isLocalizedTestProfile_probe k ξ 1 le_rfl (by linarith [k.inv_le 2])) (by linarith [k.far_pos f])
  simp only [mul_one] at this
  refine this.mono (fun q (n : _ < log q) => show _ < log q by linarith) ?_
  grw [min_le_left, ← l]; gcongr ?_ * _
  rw [show 2 * (((w : ℝ) ^ 5) ^ 2)⁻¹ * w = 2 * ((w : ℝ) ^ 9)⁻¹ by field_simp]; linarith [h.inv_gap 7 8, h.inv_gap 7 9, h.inv_le 7]

section
variable (l : w ^ 5 ≤ Ω) (f : Beyond Ω ξ)
include l f

omit [Stepanov L] in
theorem sees' : h.background.Sees (ξ - A.t) ((w : ℝ) ^ 4)⁻¹ (A.probe Ω ξ) (A.load ξ) fun g ω => A.γ (g * (A.F ω)⁻¹) • A.m := by
  simpa only [mul_one] using h.sees ((h.le_pow 5).trans l) f 1 (inv_anti₀ (h.pow 4).pos ((h.pow_le 4 5).trans l)) (by linarith [h.inv_le 4])

omit [Averages L] [Stepanov L] in
theorem slope_le : w ^ 9 * exp (-A.t) ≤ ((w : ℝ) ^ 4)⁻¹ ^ 2 * (∑ g, mass (A.probe Ω ξ g)) * exp (ξ - A.t) := by
  have := h.pos; have k := (h.pow 5).mono l; have := k.pos
  grw [A.sum_mass _ _ (by positivity), sub_eq_add_neg, exp_add, ← show _ ≤ exp ξ from f]; field_simp; grw [← l, ← pow_mul, h.pow_le 17 25]

omit [Averages L] [Stepanov L] in
theorem deep (q : A.IsBand w Q) (z : A.Zeros w {p | log p < ξ} Ω ξ a R) (b : Bdl X) (k : X ≤ R ⊓ Q c) (m : c ∈ Icc (0 : ℝ) w)
    (e : a + c = w - h.background.top + τ) : h.background.Deep (ξ - A.t) ((w : ℝ) ^ 4)⁻¹ (A.probe Ω ξ) (A.load ξ) τ X := fun g => by
  refine (((z g).inf (q.zeros l f c m g) (disjoint_left.2 fun p (a : log p < ξ) (b : _ < log p) => by linarith)).of_le b k).mono
    (fun p hp => by_contra fun n => ?_) ?_
  · have := A.mem_of_load n; obtain (a : log p < ξ) | (b : _ < log p) := hp <;> linarith
  · have := h.pos; rw [← e]; apply le_of_eq; field_simp; ring

omit f [Stepanov L] in
theorem meanAbove_eq (τ) :
    meanAbove (A.probe Ω ξ) (fun g => average D (A.load ξ) (exp (ξ - A.t)) fun ω => A.γ (g * (A.F ω)⁻¹) • A.m) τ = surplus (A.Y ξ 1) τ := by
  have := ((h.pow 5).mono l).pos
  simp only [meanAbove, Y_eq, surplus]; simp only [Y, Aut.law_smul, ← Finset.sum_mul]
  rw [A.sum_mass _ _ (by positivity)]; field_simp

theorem rk_le (k : X ≤ h.background.sections) (d : h.background.Deep (ξ - A.t) ((w : ℝ) ^ 4)⁻¹ (A.probe Ω ξ) (A.load ξ) τ X)
    (t : ht X ≤ w ^ 9 * exp (-A.t)) : w * rk X ≤ surplus (A.Y ξ 1) τ + 100 * ((w : ℝ) ^ 4)⁻¹ * w :=
  h.meanAbove_eq l τ ▸ Stepanov.rk_le (h.sees' l f) k d <| t.trans <| (h.slope_le l f).trans <| by
    have := (h.sees' l f).probe.mass_pos; gcongr; nlinarith [h.inv_le 4]

variable (q : A.IsBand w Q) (z : A.Zeros w {p | log p < ξ} Ω ξ a R) (n : Neutral R) (r : w * rk R = w - a) (m : a ∈ Icc (0 : ℝ) (w / 2))
include q z n r m

omit [Averages L] [Stepanov L] in
theorem isChain : h.background.IsChain (w ^ 9 * exp (-A.t)) ((w : ℝ) ^ 4)⁻¹ (fun τ => R ⊓ Q (w - h.background.top + τ - a)) ∧
    ∀ τ ∈ Icc (-h.background.top) h.background.top,
      h.background.Deep (ξ - A.t) ((w : ℝ) ^ 4)⁻¹ (A.probe Ω ξ) (A.load ξ) τ (R ⊓ Q (w - h.background.top + τ - a)) := by
  have p := h.pos; have := h.top_mem; have := h.b_le
  have e : ((w : ℝ) ^ 4)⁻¹ ^ 2 * (w ^ 9 * exp (-A.t)) = w * exp (-A.t) := by field_simp
  have mem (τ) (k : τ ∈ Icc (-h.background.top) h.background.top) : w - h.background.top + τ - a ∈ Icc (0 : ℝ) w :=
    ⟨by linarith [k.1, m.2], by linarith [k.2, m.1]⟩
  refine ⟨⟨by positivity, e ▸ h.cost_background_le_mul_exp_neg, fun _ _ _ _ l => inf_le_inf_left _ (q.anti (by linarith)), fun τ _ => ⟨Bdl.inf n.1 (q.bdl _), ?_⟩, fun τ k => ?_⟩,
    fun τ k => h.deep l f q z (Bdl.inf n.1 (q.bdl _)) le_rfl (mem τ k) (by ring)⟩
  · grw [e, inf_comm, ht_inf_neutral (q.bdl _) n, q.ht_le]
  · have := q.le_rk _ (mem τ k)
    generalize Q _ = X at this ⊢
    nlinarith [rk_sup_add_inf R X, rk_le_one (R ⊔ X)]

theorem le_rk (t : τ ∈ Icc (-(4 * A.b)) (4 * A.b)) : surplus (A.Y ξ 1) τ ≤
    w * rk (trim (w ^ 9 * exp (-A.t)) (h.background.sections ⊓ (R ⊓ Q (w - h.background.top + τ - a)))) + 1000 * ((w : ℝ) ^ 4)⁻¹ * w :=
  have c := h.isChain l f q z n r m
  h.meanAbove_eq l τ ▸ Stepanov.le_rk (h.sees' l f) c.1 c.2 (h.slope_le l f) τ ⟨by linarith [t.1, h.top_mem], by linarith [t.2, h.top_mem]⟩

theorem le_expect_excess (t : τ ∈ Icc (-(3 * A.b)) (3 * A.b)) : (rk (A.Y ξ 1 (τ + (w : ℝ)⁻¹)) - (w : ℝ)⁻¹) * co G w (Ω ^ 2)⁻¹ (Ω ^ 5)⁻¹ ≤
    𝔼 g, exc (trim (w ^ 9 * exp (-A.t)) (h.background.sections ⊓ (R ⊓ Q (w - h.background.top + τ - a)))) (A.StripKernel w Ω ξ g) := by
  have c := h.isChain l f q z n r m
  have V := Stepanov.values (h.sees' l f) c.1 c.2 (h.slope_le l f)
  have k := (h.pow 5).mono l; have := k.pos; have := h.pos
  obtain ⟨i, j⟩ := pow_one (w : ℝ) ▸ h.inv_le 1
  set X := fun (τ) => trim (w ^ 9 * exp (-A.t)) (h.background.sections ⊓ (R ⊓ Q (w - h.background.top + τ - a)))
  have b x := Bdl.inf (Stepanov.isSections h.background).bdl (Bdl.inf n.1 (q.bdl x))
  have anti : Antitone X := fun _ _ l => trim_mono (b _) (b _) (inf_le_inf_left _ (inf_le_inf_left _ (q.anti (by linarith)))) _
  have key (g) : (w : ℝ)⁻¹ * (rk (A.Y ξ 1 (τ + (w : ℝ)⁻¹)) * co G w (Ω ^ 2)⁻¹ (Ω ^ 5)⁻¹ - exc (X τ) (A.StripKernel w Ω ξ g)) ≤
      ∫ x in -h.background.top..h.background.top, dist (A.StripKernel w Ω ξ g ⊔ X x) (A.StripKernel w Ω ξ g ⊔ A.Y ξ g x) := by
    have int {a b} : IntervalIntegrable (fun x => dist (A.StripKernel w Ω ξ g ⊔ X x) (A.StripKernel w Ω ξ g ⊔ A.Y ξ g x)) volume a b := by
      simp only [dist_eq_rk]
      refine .sub ?_ ?_ <;> exact Antitone.intervalIntegrable fun _ _ l => by have := anti l; gcongr
    refine le_trans ?_ (intervalIntegral.integral_mono_interval (a := τ) (b := τ + (w : ℝ)⁻¹) (by linarith [t.1, h.top_mem]) (by linarith)
      (by linarith [t.2, h.top_mem, A.one_le]) (.of_forall fun _ => dist_nonneg) int)
    refine le_trans (le_of_eq ?_) (intervalIntegral.integral_mono_on (by linarith) (intervalIntegrable_const
      (c := rk (A.Y ξ g (τ + (w : ℝ)⁻¹)) * co G w (Ω ^ 2)⁻¹ (Ω ^ 5)⁻¹ - exc (X τ) (A.StripKernel w Ω ξ g))) int fun x hx => ?_)
    · rw [intervalIntegral.integral_const, A.rk_Y ξ g]; simp
    have u := (abs_le.1 (abs_rk_sub_le (A.StripKernel w Ω ξ g ⊔ X x) (A.StripKernel w Ω ξ g ⊔ A.Y ξ g x))).1
    have := (h.fits k).co_pos (G := G)
    rw [(On.indep (A.on_K ..) (A.on_Y ξ g x) A.disjoint).rk_sup, A.rk_K _ _ (h.fits k)] at u
    grw [← hx.2, ← anti hx.1, exc, sup_comm, A.rk_K _ _ (h.fits k)]; linarith
  simp only [Y_eq] at V
  replace V := (Finset.sum_le_sum fun g _ => key g).trans V
  rw [A.sum_mass _ _ (by positivity), ← Finset.mul_sum, ← Fintype.card_mul_expect, Finset.expect_sub_distrib, Fintype.expect_const, ← mul_assoc,
    ← le_div_iff₀' (by positivity)] at V
  rw [sub_mul, sub_le_comm]; refine V.trans ?_; unfold co; field_simp; linarith [h.big]

end

omit [Averages L] [Stepanov L] in
theorem zeros_top (k : A.BoundsData Ω) (U ξ) : A.Zeros w U Ω ξ 0 ⊤ := fun _ =>
  .zero Bdl.top (A.bundle_strip_kernel _ _ (h.fits k)) (mul_nonpos_of_nonpos_of_nonneg (by linarith [h.inv_le 7]) (exp_pos _).le)

omit [Fintype G] [Stepanov L] in
theorem exists_clamp (τ) : ∃ σ ∈ Icc (-(3 * A.b)) (3 * A.b), ∀ {Ω ξ : ℝ}, w ^ 5 ≤ Ω → Beyond Ω ξ → ∀ x, |x| ≤ 1 / 2 → ∀ g, A.Y ξ g (τ + x) = A.Y ξ g (σ + x) := by
  have := A.one_le
  refine ⟨max (-(3 * A.b)) (min τ (3 * A.b)), by grind, fun l f x e g => (((h.pow 5).mono l).markingAverage_lawSupportedIn f g).step_eq ?_⟩
  clear * - this e; grind

theorem one_law (f : Beyond (w ^ 5) ξ) (f' : Beyond (w ^ 5) ξ') (τ) : rk (A.Y ξ 1 (τ + (w : ℝ)⁻¹)) ≤ rk (A.Y ξ' 1 τ) + (w : ℝ)⁻¹ := by
  obtain ⟨Q, q⟩ := h.exists_isBand
  obtain ⟨σ, ⟨s, s'⟩, e⟩ := h.exists_clamp τ
  have p := h.pos; have := h.top_mem; have := h.b_le; have := A.one_le
  obtain ⟨i, j⟩ := pow_one (w : ℝ) ▸ h.inv_le 1
  have key {ξ ξ'} (f : Beyond (w ^ 5) ξ) (f' : Beyond (w ^ 5) ξ') (τ) (t : τ ∈ Icc (-(4 * A.b)) (4 * A.b)) :
      surplus (A.Y ξ 1) τ ≤ surplus (A.Y ξ' 1) τ + 1100 * ((w : ℝ) ^ 4)⁻¹ * w := by
    have z := h.zeros_top (h.pow 5)
    have b := Bdl.inf (Stepanov.isSections h.background).bdl (Bdl.inf Bdl.top (q.bdl (w - h.background.top + τ - 0)))
    have x := trimmed_trim b (w ^ 9 * exp (-A.t)); have y := le_inf_iff.1 (trim_le b (w ^ 9 * exp (-A.t)))
    linarith [h.le_rk le_rfl f q (z _ _) Neutral.top (by simp) ⟨le_rfl, by positivity⟩ t,
      h.rk_le (τ := τ) le_rfl f' y.1 (h.deep le_rfl f' q (z _ _) x.bdl y.2 ⟨by linarith [t.1], by linarith [t.2]⟩ (by ring)) (x.ht_le (by positivity))]
  rw [e le_rfl f _ (by rw [abs_of_pos i]; linarith), ← add_zero τ, e le_rfl f' 0 (by simp), add_zero]
  have : ((w : ℝ) ^ 4)⁻¹ * w = ((w : ℝ) ^ 3)⁻¹ := by field_simp
  have k := h.inv_gap 2 3; rw [← inv_pow _ 2] at k
  refine le_of_mul_le_mul_left ?_ i
  linarith [key f f' σ ⟨by linarith, by linarith⟩, key f' f (σ + (w : ℝ)⁻¹) ⟨by linarith, by linarith⟩, surplus_sub (A.Y ξ 1) σ i.le,
    surplus_sub (A.Y ξ' 1) σ i.le, h.inv_le 3]

theorem exists_within (n : Neutral R) (o : On A.C.sites R) (r : w * rk R = w - a) (m : a ∈ Icc (0 : ℝ) (w / 2)) {ξ₀}
    (z : ∀ {Ω ξ : ℝ}, w ^ 5 ≤ Ω → ξ₀ < ξ → A.Zeros w {p | log p < ξ} Ω ξ a R) (τ) :
    ∃ X ≤ R, On (A.C.sites ∪ A.S) X ∧ A.Below w ξ₀ (τ - (w : ℝ)⁻¹) (100 * ((w : ℝ) ^ 4)⁻¹) X ∧
      (∀ ξ > ξ₀, Beyond (w ^ 5) ξ → (rk (A.Y ξ 1 (τ + (w : ℝ)⁻¹)) - (w : ℝ)⁻¹) * cop G w ≤ 𝔼 g, exc X (A.StripKernel w (w ^ 5) ξ g)) ∧
      ∀ ξ > ξ₀, Beyond (w ^ 5) ξ → ∀ c ∈ Icc (w : ℝ)⁻¹ (1 / 2), ∀ K, (Neutral K ∧ A.Zeros w {p | log p < ξ} (w ^ 5) ξ (a + c) K ∨
        a = 0 ∧ ∃ φ, IsOpenProfile φ ∧ mass φ = c ∧ (∀ z, 0 < φ z → 0 ≤ A.Z.pos z + A.t) ∧ K = A.C.K w φ) →
          c * (rk (A.Y ξ 1 (τ + c)) - (w : ℝ)⁻¹) ≤ w * exc X K := by
  obtain ⟨Q, q⟩ := h.exists_isBand
  obtain ⟨σ, ⟨s, s'⟩, e⟩ := h.exists_clamp τ
  have p := h.pos; have := h.top_mem; have := h.b_le; have := A.one_le
  obtain ⟨i, j⟩ := pow_one (w : ℝ) ▸ h.inv_le 1
  have S := Stepanov.isSections h.background
  have cube : ((w : ℝ) ^ 4)⁻¹ * w = ((w : ℝ) ^ 3)⁻¹ := by field_simp
  have low {ξ} (f : Beyond (w ^ 5) ξ) (k : ξ₀ < ξ) := h.le_rk (τ := σ) le_rfl f q (z le_rfl k) n r m ⟨by linarith, by linarith⟩
  have val {ξ} (f : Beyond (w ^ 5) ξ) (k : ξ₀ < ξ) := h.le_expect_excess le_rfl f q (z le_rfl k) n r m ⟨s, s'⟩
  generalize hd : w - h.background.top + σ - a = d at low val
  have : 0 < d ∧ d + 1 ≤ w := ⟨by linarith [m.2], by linarith [m.1]⟩
  have b := Bdl.inf S.bdl (Bdl.inf n.1 (q.bdl d))
  have x := trimmed_trim b (w ^ 9 * exp (-A.t)); obtain ⟨y, y'⟩ := le_inf_iff.1 (trim_le b (w ^ 9 * exp (-A.t)))
  have o := on_trim b ((On _).inf (S.on fun i => A.on i.2) (On.inl ((On _).inf o (q.on d)))) (w ^ 9 * exp (-A.t))
  generalize trim (L := L) _ _ = X at *
  refine ⟨X, y'.trans inf_le_left, o, ⟨x, fun {Ω ξ} l f k => ?_⟩,
    fun ξ k f => e le_rfl f (w : ℝ)⁻¹ (by rw [abs_of_pos i]; linarith) 1 ▸ val f k, fun ξ k f c ⟨c₀, c₁⟩ K cut => ?_⟩
  · have := Stepanov.below (τ := σ) (h.sees' l f) y (h.deep l f q (z l k) x.bdl y' ⟨by linarith, by linarith⟩ (by linarith)) (x.mono (h.slope_le l f))
    have P := ((h.pow 5).mono l).pos
    simp only [Y_eq, cube, sub_eq_add_neg τ, e l f (-(w : ℝ)⁻¹) (by rw [abs_neg, abs_of_pos i]; linarith)] at this ⊢
    rw [A.sum_mass _ _ (by positivity), ← le_div_iff₀' p] at this
    rw [Fintype.expect_eq_sum_div_card, div_le_iff₀ (by positivity)]
    refine le_trans ?_ (this.trans_eq (by unfold co; field_simp))
    gcongr ∑ g, exc _ (_ ⊔ A.Y ξ g ?_); linarith [inv_anti₀ p (h.le_pow 3)]
  suffices w * rk (X ⊓ K) ≤ surplus (A.Y ξ 1) (σ + c) + 100 * ((w : ℝ) ^ 4)⁻¹ * w by
    have g := h.inv_gap 2 3; rw [← inv_pow _ 2] at g
    rw [e le_rfl f c (by rw [abs_of_pos] <;> linarith), excess_eq_rank_sub_rank_inf₂]
    linarith [low f k, (surplus_sub (A.Y ξ 1) σ (i.le.trans c₀)).1, mul_le_mul_of_nonneg_right c₀ i.le, h.inv_le 3]
  obtain ⟨n, z⟩ | ⟨rfl, φ, o, rfl, u, rfl⟩ := cut
  · exact h.rk_le le_rfl f (inf_le_of_left_le y) (h.deep le_rfl f q z (Bdl.inf x.bdl n.1)
      (le_inf inf_le_right (inf_le_of_left_le (y'.trans inf_le_right))) ⟨by linarith, by linarith⟩ (by linarith))
      ((ht_inf_neutral x.bdl n).trans (x.ht_le (by positivity)))
  obtain ⟨ϑ, o', one, v, eq⟩ := q.band
  have v' {d : ℝ} (p : 0 < d) z (k : 0 < (d • ϑ) z) := v z (pos_of_mul_pos_right k p.le)
  have m := mass_sup (o'.smul this.1.le) o fun z a b => by linarith [v' this.1 z a, u z b]
  rw [Rules.mass_smul, one, mul_one] at m
  refine le_trans ?_ (h.rk_le (X := h.background.sections ⊓ Q (d + mass φ)) le_rfl f inf_le_left (h.deep le_rfl f q (h.zeros_top (h.pow 5) _ _)
    (Bdl.inf S.bdl (q.bdl _)) (le_inf le_top inf_le_right) ⟨by linarith, by linarith⟩ (by linarith)) ?_)
  · grw [le_inf y (y'.trans inf_le_right), inf_assoc, eq d ⟨by linarith, by linarith⟩, ← A.C.K_sup (o'.smul this.1.le) o (by linarith),
      eq _ ⟨by linarith, by linarith⟩]
    refine mul_le_mul_of_nonneg_left (Stepanov.rk_free (o'.smul (by linarith)) ((o'.smul this.1.le).sup o)
      (h.free fun z k => .inr (.inr (by linarith [v' (by linarith) z k]))) (h.free fun z k => ?_) (by simp [m, one]) (by linarith)) p.le
    exact (lt_sup_iff.1 k).elim (fun k => .inr (.inr (by linarith [v' this.1 z k]))) fun k => .inl (u z k)
  · grw [ht_inf_le S.bdl (q.bdl _), S.ht_le, h.cost_background_le_mul_exp_neg, q.ht_le, ← h.gap 1 9]; nlinarith [exp_pos (-A.t)]

theorem exists_sections (τ) : ∃ X, On (A.C.sites ∪ A.S) X ∧ A.Below w 0 (τ - (w : ℝ)⁻¹) (w : ℝ)⁻¹ X ∧
    (∀ {ξ}, Beyond (w ^ 5) ξ → (rk (A.Y ξ 1 (τ + (w : ℝ)⁻¹)) - (w : ℝ)⁻¹) * cop G w ≤ 𝔼 g, exc X (A.StripKernel w (w ^ 5) ξ g)) ∧
    ∀ {ξ ℓ e}, Beyond (w ^ 5) ξ → Fits w ℓ e →
    e * ℓ ∈ Icc (w : ℝ)⁻¹ (1 / 2) → (rk (A.Y ξ 1 (τ + e * ℓ)) - (w : ℝ)⁻¹) * co G w ℓ e ≤ 𝔼 g, exc X (A.K w ξ ℓ e g) := by
  have p := h.pos
  obtain ⟨X, -, o, b, v, k⟩ := h.exists_within (ξ₀ := 0) Neutral.top (On _).top (by simp) ⟨le_rfl, by positivity⟩
    (fun l _ => h.zeros_top ((h.pow 5).mono l) _ _) τ
  refine ⟨X, o, ⟨b.1, fun l f k => (b.le l f k).trans ?_⟩, fun f => v _ ((h.pow 5).far_pos f) f, fun {ξ ℓ e} f i m => ?_⟩
  · have := (h.fits ((h.pow 5).mono l)).co_pos (G := G); have := pow_one (w : ℝ) ▸ h.inv_gap 1 4
    gcongr; linarith [h.inv_le 4]
  have P := A.profiles ξ 1 i; simp only [mul_one] at P
  have s := A.sum_mass ξ e i.pos.le
  have pos := (h.pow 5).far_pos f
  have := k ξ pos f _ m _ (.inr ⟨rfl, _, isOpenProfile_sum P.isOpen .univ, (mass_sum P.isOpen _).trans s,
    fun z k => let ⟨g, _, k⟩ := exists_of_sum_pos k; by linarith [(mem_of_constIndicatorProfile_pos k).1.1], (K_sum A.C P.isOpen P.disjoint (s ▸ i.lt)).symm⟩)
  grw [excess_inf_le_sum₇, ← div_le_iff₀' p] at this
  rw [Fintype.expect_eq_sum_div_card, le_div_iff₀ (by positivity)]
  exact le_trans (le_of_eq (by unfold co; field_simp)) this

theorem exists_more (k : A.IsOrbit p w T) (small : log p ≤ w) (τ) {n : ℕ} (hn : n ≤ (w : ℝ) ^ 2 / 2) : ∃ X, A.Below w (log p) (τ - (w : ℝ)⁻¹) (w : ℝ)⁻¹ X ∧
    ∀ ξ > log p, Beyond (w ^ 5) ξ → n / w * (rk (A.Y ξ 1 (τ + (w : ℝ)⁻¹)) - (w : ℝ)⁻¹) ≤ w * exc X (T (n / w)) := by
  have pos := h.pos
  have z {a Ω ξ : ℝ} (m : a ≤ w) (l : w ^ 5 ≤ Ω) (far : log p < ξ) : A.Zeros w {p | log p < ξ} Ω ξ a (T a) := fun g => by
    have i := h.fits ((h.pow 5).mono l)
    refine (Vanishes.of_primes (k.neutral a).1 (A.bundle_strip_kernel _ _ i) {p} (fun _ => (a - (Ω ^ 5)⁻¹ * log p) * exp (ξ - A.t)) fun q e d => ?_).mono (by simpa) ?_
    · exact Finset.mem_singleton.1 e ▸ k.vanishes.mono fun v k => k ξ g i (sub_pos.1 (pos_of_mul_pos_left d (exp_pos _).le)) m
    · have := i.thick
      grw [Finset.sum_singleton, small, ← l]; gcongr; field_simp; linarith [(h.pow 17).big]
  suffices ∃ X, A.Below w (log p) (τ - (w : ℝ)⁻¹) (n * (100 * ((w : ℝ) ^ 4)⁻¹)) X ∧
      ∀ ξ > log p, Beyond (w ^ 5) ξ → n / w * (rk (A.Y ξ 1 (τ + (w : ℝ)⁻¹)) - (w : ℝ)⁻¹) ≤ w * exc X (T (n / w)) from
    this.imp fun X ⟨b, k⟩ => ⟨⟨b.1, fun l f k => (b.le l f k).trans <| by
      have := (h.fits ((h.pow 5).mono l)).co_pos (G := G)
      gcongr; grw [hn]; field_simp; linarith [h.big]⟩, k⟩
  induction n with
  | zero => exact ⟨⊥, ⟨trimmed_bot, by simp [exc]⟩, by simp [exc]⟩
  | succ n ih =>
    push_cast at hn ⊢
    have m : (n + 1) / (w : ℝ) ≤ w / 2 := by grw [hn]; field_simp; rfl
    obtain ⟨i, j⟩ := pow_one (w : ℝ) ▸ h.inv_le 1
    have : 0 ≤ (n / w : ℝ) := by positivity
    rw [add_div, one_div] at m ⊢
    obtain ⟨X, b, x⟩ := ih (by linarith)
    obtain ⟨X', l, -, b', -, x'⟩ := h.exists_within (a := n / w) (k.neutral (n / w)) (k.on _) (by rw [k.rk_eq _ ⟨this, by linarith⟩]; field_simp)
      ⟨this, by linarith⟩ (z (by linarith)) τ
    refine ⟨X ⊔ X', ⟨trimmed_sup b.1 b'.1, fun l f k => ?_⟩, fun ξ far f => ?_⟩
    · grw [Finset.expect_le_expect fun g _ => excess_sup_le₂ X X' _, Finset.expect_add_distrib, b.le l f k, b'.le l f k]; linarith
    have u := x' ξ far f _ ⟨le_rfl, by linarith⟩ _ (.inl ⟨k.neutral _, z (by linarith) le_rfl far⟩)
    have v := x ξ far f
    have le : T (n / w + (w : ℝ)⁻¹) ≤ T (n / w) := k.anti (by linarith)
    generalize T (n / w + (w : ℝ)⁻¹) = U at *; generalize T (n / w) = V at *
    have : exc X V + exc X' U ≤ exc (X ⊔ X') U := by
      grw [excess_mono₃ (le_refl X) (sup_le l le)]; simp [exc, sup_assoc]
    grw [← this]; linarith

end BoundsData
end Setup
end GaussianFoundations.Motives.Marks
