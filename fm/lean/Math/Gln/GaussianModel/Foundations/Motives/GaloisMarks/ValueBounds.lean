import Gln.GaussianModel.Foundations.Motives.GaloisMarks.UniformErrorLevels

noncomputable section
namespace GaussianFoundations.Motives.Marks
open MeasureTheory Set Real Filter Topology
open Integers (PrimePlace placesOver window primesIn log_prime_pos prime_pos weight_pos)
open scoped BigOperators
variable {L : Lin} [World L] [Sheaves L] [Places L] [Locals L] {D : PrimeDivisors L Nat.Primes} {G : Type} [Group G] [Fintype G]
  {w n : ℕ} {a b e d h H ℓ ξ ξ' ξ₀ P M x ε : ℝ} {X : L.Sub Unit} {v : L.Place} {ω : PrimePlace L} {p : Nat.Primes}

theorem exc_redAt_mono₃ (r : RegularPlace v) (p : 0 < a) (l : a ≤ b) (X Y : L.Sub Unit) : exc (redAt v a X) (redAt v a Y) ≤ exc (redAt v b X) (redAt v b Y) := by
  simpa [r.locDist_eq p, r.locDist_eq (p.trans_le l), dist_eq_two_mul_excess] using Integers.monotone_locDist v X Y l

theorem excess_redAt_aut_smul (r : RegularPlace v) (p : 0 < a) (τ : Aut L) (X Y : L.Sub Unit) :
    exc (redAt v a (τ • X)) (redAt v a (τ • Y)) = exc (redAt v a X) (redAt v a Y) := by
  have := Aut.locDist_smul τ v a X Y
  rw [r.locDist_eq p, r.locDist_eq p] at this; simpa [dist_eq_two_mul_excess] using this

theorem Light.hasTotalLengthLeCost_excess_sub {N : L.Sub Unit} (k : Light H N X) : HasTotalLengthLeCost (H * (1 - rk N)) fun v a => exc X N - exc (redAt v a X) (redAt v a N) :=
  (Tracks.hasTotalLengthLeCost_dist_of_tracks k).mono le_rfl fun v _ a _ => by simp [exc, dist_of_le ((redAt v a).sup_le X N)]

theorem cost_lengthBound_expect {f : G → L.Place → ℝ → ℝ} (k : ∀ g, HasTotalLengthLeCost H (f g)) : HasTotalLengthLeCost H fun v a => 𝔼 g, f g v a := by
  simpa [Fintype.expect_eq_sum_div_card, inv_mul_eq_div] using (HasTotalLengthLeCost.sum (s := .univ) fun g _ => k g).const_mul (c := (Fintype.card G : ℝ)⁻¹) (by positivity)

namespace Setup
variable (A : Setup D G)

def value (w : ℕ) (ξ ℓ H : ℝ) (X : L.Sub Unit) : ℝ := (𝔼 g, exc X (A.K w ξ ℓ H g)) / co G w ℓ H

def spill (w : ℕ) (ξ ℓ H τ : ℝ) (X : L.Sub Unit) : ℝ := (𝔼 g, exc X (A.K w ξ ℓ H g ⊔ A.Y ξ g τ)) / co G w ℓ H

def fill (w : ℕ) (ξ ℓ H : ℝ) (X : L.Sub Unit) (v : L.Place) (a : ℝ) : ℝ := (𝔼 g, exc (redAt v a X) (redAt v a (A.K w ξ ℓ H g))) / co G w ℓ H

def gap (h ξ : ℝ) (k : ℕ) (ω : PrimePlace L) : ℝ := flagDist ω.2 (D.thick h (ξ - A.t) ω) (A.Y ξ 1) (A.Y (ξ + k * log ω.1) (A.F ω ^ k))

structure IsGrid (d : ℝ) (n : ℕ) (τ : ℕ → ℝ) : Prop where
  pos : 0 < d
  mem (k : ℕ) : τ k ∈ Icc (-(2 * A.b) - d + k * d) (-(2 * A.b) + k * d)
  long : 4 * A.b ≤ n * d

variable {A}

theorem BoundsData.cost_lengthBound_value_sub_fill (k : A.BoundsData w) (x : Trimmed (w ^ 9 * exp (-A.t)) X) (f : Fits w ℓ H) (l : H ≤ w ^ 2 * ℓ) (p : 0 ≤ ξ) :
    HasTotalLengthLeCost (w ^ 11 * exp (ξ - A.t)) fun v a => A.value w ξ ℓ H X - A.fill w ξ ℓ H X v a := by
  have c := f.co_pos (G := G)
  refine ((cost_lengthBound_expect fun g => A.rk_K ξ g f ▸ (k.light x f l p g).hasTotalLengthLeCost_excess_sub).const_mul (inv_pos.2 c).le).mono (by rw [sub_sub_cancel]; field_simp; rfl) fun v _ a _ => ?_
  rw [Finset.expect_sub_distrib, inv_mul_eq_div, sub_div]; rfl

variable [Averages L]

omit [Fintype G] in
theorem IsGrid.flagDist {τ} (i : A.IsGrid d n τ) (k : A.BoundsData M) (f : Beyond M ξ) (f' : Beyond M ξ') (r : RegularPlace v) (p : 0 < a) (g u) :
    |flagDist v a (A.Y ξ 1) (A.Y ξ' u) - 2 * (d * ∑ j ∈ .range n, exc (redAt v a (A.Y ξ g (τ j))) (redAt v a (A.Y ξ' (g * u) (τ j))))| ≤ 4 * d := by
  have s {ξ} (f : Beyond M ξ) (g) := ((k.markingAverage_lawSupportedIn f g).map (redMap v a)).mono (Icc_subset_Icc_right (by linarith [i.long] : 2 * A.b ≤ -(2 * A.b) + n * d))
  rw [← Aut.flagDist_smul (A.γ g), A.smul_Y, A.smul_Y, mul_one, r.flagDist_eq p]
  exact (rounds_of_mem i.mem _).dist (by simp) (rounds_of_mem i.mem _) i.pos.le (s f _) (s f' _) (by simp [(isSpec_redMap v a).mean])

theorem crossing_step (o : A.Fine ω) (f : Fits w ℓ H) (p : 0 < h) (l : 4 * h ≤ H) (ξ τ X) (k : ℕ) :
    exc (redAt ω.2 (D.thick h (ξ - A.t) ω) (A.Y ξ 1 τ)) (redAt _ _ (A.Y (ξ + k * log ω.1) (A.F ω ^ k) τ)) ≤
      2 * (A.spill w ξ ℓ H τ X + A.spill w (ξ + k * log ω.1) ℓ H τ X + (rk (A.Y ξ 1 τ) - A.fill w ξ ℓ H X ω.2 (D.thick h (ξ - A.t) ω))) := by
  have a := thick_pos o.1 p (ξ - A.t)
  have f' : Fits w ℓ (H / 2) := ⟨f.pos, f.le, by linarith, by linarith [f.thin]⟩
  have cross (g) := ((o.iterate f p (by linarith) ξ g k).le o.regular a).trans <| (redAt _ _).mono <|
    have a : 0 < h / 2 ^ k := by positivity
    have b : h / 2 ^ k ≤ h := div_le_self p.le (one_le_pow₀ one_le_two)
    A.K_le (h' := H / 2) _ _ ⟨f.pos, f.le, by linarith, by linarith [f.thin]⟩ f'.thick.le (by linarith) le_rfl le_rfl
  generalize D.thick h (ξ - A.t) ω = α at *; generalize ξ + k * log ω.1 = ξ' at *; generalize A.F ω ^ k = u at *
  have R {ξ g H} (f : Fits w ℓ H) {Z : (Loc ω.2 α).Sub Unit} (z : On A.S Z) : rk (Z ⊔ redAt _ _ (A.K w ξ ℓ H g)) = 1 - (1 - rk Z) * co G w ℓ H := by
    have := rk_sup_add_inf Z (redAt _ _ (A.K w ξ ℓ H g))
    rw [rk_inf_redAt z (On.compl (A.on_K ..) A.disjoint.symm), Spec.rk_eq, A.rk_K _ _ f] at this; linarith
  have on {ξ g} : On A.S (redAt ω.2 α (A.Y ξ g τ)) := on_redAt (A.on_Y ..)
  have E (ξ g) := (redAt ω.2 α).excess_spec_le X (A.K w ξ ℓ H g ⊔ A.Y ξ g τ)
  simp only [redAt_sup_indep (On.indep (A.on_K ..) (A.on_Y ..) A.disjoint)] at E
  have key (g) : exc (redAt ω.2 α (A.Y ξ 1 τ)) (redAt _ _ (A.Y ξ' u τ)) * co G w ℓ H / 2 ≤ exc X (A.K w ξ ℓ H g ⊔ A.Y ξ g τ) +
      exc X (A.K w ξ' ℓ H (g * u) ⊔ A.Y ξ' (g * u) τ) + (rk (A.Y ξ 1 τ) * co G w ℓ H - exc (redAt ω.2 α X) (redAt _ _ (A.K w ξ ℓ H g))) := by
    have lat (x y y' K K' N : (Loc ω.2 α).Sub Unit) (l : K ≤ N) (l' : K' ≤ N) :
        rk (y ⊔ y' ⊔ N) - rk (y' ⊔ N) ≤ exc x (K ⊔ y) + exc x (K' ⊔ y') + (rk (y ⊔ K) - rk K - exc x K) := by
      have u := excess_triangle₄ y (x ⊔ K) (y' ⊔ N)
      grw [excess_sup_le₂, excess_eq_zero₂.2 (le_sup_of_le_right l), excess_mono₃ (le_refl x) (sup_le (le_sup_of_le_right l') le_sup_left : K' ⊔ y' ≤ y' ⊔ N)] at u
      simp only [exc, sup_assoc, show y ⊔ (x ⊔ K) = x ⊔ (K ⊔ y) by ac_rfl, sup_comm y K] at u ⊢; linarith
    have := lat (redAt _ _ X) (redAt _ _ (A.Y ξ g τ)) (redAt _ _ (A.Y ξ' (g * u) τ)) _ _ _ (cross g)
      ((redAt _ _).mono (A.K_le _ _ f f'.thick.le (by linarith) le_rfl le_rfl))
    grw [R f' ((On _).sup on on), R f' on, R f on, E, E] at this
    simp only [Spec.rk_eq, A.rk_K _ _ f, A.rk_Y ξ g, show co G w ℓ (H / 2) = co G w ℓ H / 2 by unfold co; ring] at this
    rw [← excess_redAt_aut_smul o.regular a (A.γ g), A.smul_step, A.smul_step, mul_one, exc, Spec.rk_eq]; linarith
  have := Finset.le_expect Finset.univ_nonempty fun g _ => key g
  simp only [Finset.expect_add_distrib, Finset.expect_sub_distrib, Fintype.expect_const,
    expect_mul_right fun g => exc X (A.K w ξ' ℓ H g ⊔ A.Y ξ' g τ)] at this
  have c := f.co_pos (G := G)
  unfold spill fill; field_simp; linarith

theorem IsGrid.gap_le {τ} (i : A.IsGrid d n τ) (m : A.BoundsData M) (far : Beyond M ξ) (o : A.Fine ω) (f : Fits w ℓ H) (p : 0 < h) (l : 4 * h ≤ H)
    (X : ℕ → L.Sub Unit) (k : ℕ) : A.gap h ξ k ω ≤ 4 * d + 4 * (d * ∑ j ∈ .range n, (A.spill w ξ ℓ H (τ j) (X j) +
      A.spill w (ξ + k * log ω.1) ℓ H (τ j) (X j) + (rk (A.Y ξ 1 (τ j)) - A.fill w ξ ℓ H (X j) ω.2 (D.thick h (ξ - A.t) ω)))) := by
  have := i.pos; have := log_prime_pos ω.1
  have u := (abs_le.1 (i.flagDist m far (far.mono (ξ' := ξ + k * log ω.1) (le_add_of_nonneg_right (by positivity))) o.regular
    (thick_pos o.1 p (ξ - A.t)) 1 (A.F ω ^ k))).2
  grw [one_mul, Finset.sum_le_sum fun j _ => crossing_step o f p l ξ (τ j) (X j) k, ← Finset.mul_sum] at u
  unfold gap; linarith

namespace Scale
variable [Stepanov L] (c : A.Scale w e) (m : h ∈ Icc e e⁻¹) (f : Beyond (w ^ 5) ξ)
include c m

omit [Averages L] [Stepanov L] [Locals L] [Fintype G] in
theorem const_le (f : Beyond (w ^ 5) P) (k : MeanLE (window D (e ^ 5) P) (x * e ^ 5) fun _ => a) (p : 0 ≤ x) : a ≤ 2 * x := by
  have u := k.integral_le (integrable_const _)
  have := c.gap 5 10
  have v : e ^ 5 / 2 ≤ (window D (e ^ 5) P).real univ := by linarith [c.le.window_mem (c.short m) f]
  obtain n | n := le_total a 0
  · linarith
  · grw [integral_const, smul_eq_mul, ← v] at u; exact le_of_mul_le_mul_left (by linarith) (pow_pos c.pos 5)

include f

theorem mean_leaves (f' : Beyond (w ^ 5) P) (l : ξ₀ ≤ P) (B : Leaves L) {s : ℕ → ℝ} (t : ∀ k, A.Steady w e (B.τ k) (s k))
    (b : ∀ k, A.Below w ξ₀ (B.τ k - (w : ℝ)⁻¹) (w : ℝ)⁻¹ (B.X k)) (o : ∀ k, On A.S (B.z k)) (E : Term (Kind × ℕ)) (n : E.size ≤ 2) :
    MeanLE (window D (e ^ 5) P) (14 * e * e ^ 5) fun ω =>
      𝔼 g, (shares (A.Kb w (e ^ 5) h ξ g) (A.onStrips B w (e ^ 5) h ξ g) E - rk (E.eval (A.atPlace B h ξ g ω))) := by
  have i (g) : Integrable (fun ω => shares (A.Kb w (e ^ 5) h ξ g) (A.onStrips B w (e ^ 5) h ξ g) E - rk (E.eval (A.atPlace B h ξ g ω))) (window D (e ^ 5) P) :=
    (integrable_const _).sub (integrable_rk (meas_eval (A.meas_atPlace B h ξ g) E) (c.short m).thick)
  refine (MeanLE.of (integrable_expect i)).le ?_
  grw [integral_expect i, Finset.expect_le_expect fun _ _ => le_max_left _ 0, c.far_leaves B m f f' l t b o E (by linarith [c.le.big])]
  nlinarith [c.gap 0 6]

theorem value_le {τ s} (t : A.Steady w e τ s) (b : A.Below w ξ₀ (τ - (w : ℝ)⁻¹) (w : ℝ)⁻¹ X) :
    A.value w ξ (e ^ 5 * (1 + e ^ 5)) (h * (1 + e ^ 5)) X ≤ s + 30 * e := by
  obtain ⟨P, f', l⟩ := ((eventually_beyond (w ^ 5)).and (eventually_ge_atTop ξ₀)).exists
  have := c.pos
  suffices A.value w ξ (e ^ 5 * (1 + e ^ 5)) (h * (1 + e ^ 5)) X - (s + e) ≤ 2 * (14 * e) by linarith
  refine c.const_le m f' ((c.mean_leaves m f f' l ⟨fun _ => τ, fun _ => X, ⊤, 0, fun _ => Neutral.top, by simp⟩ (fun _ => t) (fun _ => b) (fun _ => (On _).top)
    (.leaf (.upper, 0)) (by simp)).mono le_rfl (.of_forall fun ω => ?_)) (by positivity)
  simp only [Finset.expect_sub_distrib, shares, Term.eval, onStrips, atPlace, value, exc, Spec.rk_eq, A.rk_K _ _ (c.short m).fits, sub_sub_cancel, ← Finset.expect_div]
  gcongr
  exact Finset.expect_le Finset.univ_nonempty fun g _ => (c.rk_mem t (f.mono (by linarith [log_prime_pos ω.1])) _).2

theorem spill_le {τ s : ℕ → ℝ} {X : ℕ → L.Sub Unit} (i : A.IsGrid d n τ) (t : ∀ j, A.Steady w e (τ j) (s j))
    (b : ∀ j, A.Below w ξ₀ (τ j - (w : ℝ)⁻¹) (w : ℝ)⁻¹ (X j)) (hyp : ∃ᶠ P in atTop, MeanLE (window D (e ^ 5) P) 0 fun ω => A.gap h ξ 1 ω - ε) :
    2 * (d * ∑ j ∈ .range n, A.spill w ξ (e ^ 5 * (1 + e ^ 5)) (h * (1 + e ^ 5)) (τ j) (X j)) - (ε + 4 * d) ≤ 2 * (28 * (n * d) * e) := by
  obtain ⟨P, hyp, f', l⟩ := (hyp.and_eventually ((eventually_beyond (w ^ 5)).and (eventually_ge_atTop ξ₀))).exists
  have := c.pos; have := i.pos; have fit := (c.short m).fits; have := fit.co_pos (G := G)
  refine c.const_le m f' ((((MeanLE.sum (.range n) fun j => c.mean_leaves m f f' l ⟨τ, X, ⊤, 0, fun _ => Neutral.top, by simp⟩ t b (fun _ => (On _).top)
    (.sup (.leaf (.upper, j)) (.leaf (.lower, j))) (by norm_num)).mul (c := 2 * d) (by positivity)).add hyp).mono (by simp; linarith)
    (ae_lies.mono fun ω o => ?_)) (by positivity)
  have far := f.mono (ξ' := ξ + log ω.1) (by linarith [log_prime_pos ω.1])
  have u := Finset.expect_le Finset.univ_nonempty fun g _ =>
    (abs_sub_le_iff.1 (i.flagDist (c.le.pow 5) far f o.regular (thick_pos o (c.short m).thick (ξ - A.t)) (g * A.F ω) (A.F ω)⁻¹)).2
  rw [← Aut.flagDist_smul (A.γ (A.F ω)), flagDist] at u
  simp only [A.smul_Y, mul_one, mul_inv_cancel, mul_inv_cancel_right, Finset.expect_sub_distrib, Fintype.expect_const, ← Finset.mul_expect,
    Finset.expect_sum_comm, Integers.locDist_comm _ _ (A.Y (ξ + log ω.1) _ _)] at u
  rw [Finset.sum_congr rfl (f := fun j => Finset.expect ..) (g := fun j => A.spill w ξ (e ^ 5 * (1 + e ^ 5)) (h * (1 + e ^ 5)) (τ j) (X j) -
    𝔼 g, exc (redAt ω.2 (D.thick h (ξ - A.t) ω) (A.Y (ξ + log ω.1) (g * A.F ω) (τ j))) (redAt _ _ (A.Y ξ g (τ j))))]
  · simp only [Finset.sum_sub_distrib, Setup.gap, flagDist, Nat.cast_one, one_mul, pow_one]; linarith
  intro j _
  rw [spill, Finset.expect_div, ← Finset.expect_sub_distrib]; refine Finset.expect_congr rfl fun g _ => ?_
  simp only [shares, Term.eval, onStrips, atPlace, exc, Spec.rk_eq, ← sup_sup_distrib_right]
  rw [sup_assoc, sup_comm (A.Y ξ g _), (On.indep (A.on_K ..) (A.on_Y ..) A.disjoint).rk_sup, A.rk_K _ _ fit, sub_sub_cancel, Strips.Kb]
  generalize co G w _ _ = μ at *; field_simp; ring

end Scale
end Setup
end GaussianFoundations.Motives.Marks
