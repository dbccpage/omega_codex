import Gln.GaussianModel.FormsAsCovers.MainTheorem.Products.NearlyRegular.FixedStepRegularity

set_option backward.isDefEq.respectTransparency false

namespace FormsAsCovers.Summit.Transport.Frame

open CategoryTheory Limits RamanujanBound RamanujanBound.Axes RamanujanBound.Slicing FormsAsCovers.Language Real Finset GenericFibreTheory.Rational
open FormsAsCovers.Shear (tw)
open Hall.Angles.Ordinary (ideal idealBound good_rotate action h₀ Computes centralSectionMatrices)
open Hall.Angles.Regular (speed speed_nonneg)

theorem isSharp_of_uniform {G B S R : Type} [AddCommGroup G] [DecidableEq G] [Module ℝ G] [Ring B] [SetLike S B] [AddSubgroupClass S B] {𝒜 : G → S} [GradedRing 𝒜] {r : ℕ} [NeZero r]
    {𝔸 𝔸' : Axes 𝒜 r} [Ring R] [Algebra ℚ R] [BigLength R] [Same 𝔸 𝔸'] (A : Rich 𝔸) (A' : Rich 𝔸') {C K T : ℝ} {ρ : ℕ} {h}
    {τ : Stability (A'.divisible.setting R one_pos).D}
    (good : Hall.Angles.Regular.Good τ (ideal r) (idealBound r)) (mass : ∀ X : 𝔸'.Mod R, τ.mass X ≤ C * ‖X‖ ∧ ‖X‖ ≤ C * τ.mass X)
    (narrow : ∀ b (X : 𝔸'.Mod R), Lacks ⟨A', ⟨R⟩⟩ b K X → Side τ (-(2 * (r + 1) * π)) (1 / 10) X b)
    (computes : ∀ θ, |θ| < π / 2 → ∀ ε > 0, ∀ ζ > 0, ∃ V : Hall.Angles.Ordinary.Short.Brief (centralSectionMatrices A'.divisible) ζ (4 * (r + 1)), ∃ N > (0 : ℝ),
      Computes τ θ ε fun X => h₀ ((action A'.divisible R).apply V X) / N) 
    (ample : IsAmple A h) (e : 𝔸'.h = (ρ : ℝ)⁻¹ • h) (big : max K 0 < ρ) (large : (1 ≤ T ∧ speed r (idealBound r) * (2 * ρ) ≤ T) ∧ |C| * scaleCostConstant r (ρ : ℝ)⁻¹ ≤ T ∧ scaleCostConstant r ρ * |C| ≤ T) :
    ∃ z, IsSharp A h T z ((τ.rotate (2 * (r + 1) * π)).comap (switch 𝔸')) := by
  obtain ⟨big, ρ0⟩ := max_lt_iff.1 big
  have v0 := speed_nonneg r (idealBound r)
  obtain ⟨⟨one, fast⟩, l₁, l₂⟩ := large
  have fine := ample.smul (inv_pos.2 ρ0)
  suffices ∃ z, ∑ n, z n = 1 ∧ IsSharp A h T z ((τ.rotate (2 * (r + 1) * π)).comap (switch 𝔸')) from this.imp fun _ => And.right
  refine ⟨_, sum_weights ρ0, ?_⟩
  have dom {a : ℚ} {x : ℝ} (l : |(a : ℝ)| ≤ x * ρ) : Dom A (x • h) (A'.divisible.deg a) := by
    rw [Rich.deg_eq, e, smul_smul]; exact .of_abs ample.nef (by rwa [abs_mul, abs_inv, Nat.abs_cast, mul_inv_le_iff₀ ρ0])
  replace good := good_rotate (s := A'.divisible.setting R one_pos) good (2 * (r + 1) * π)
  rw [Complex.exp_eq_one_iff.2 ⟨r + 1, by push_cast; ring⟩, one_smul] at good
  obtain ⟨up, turns⟩ := turns_of_multiples (σ := (τ.rotate (2 * (r + 1) * π)).comap (switch 𝔸')) A fine v0 fun a p θ X b => by
    have t : (τ.rotate _).Turns _ (tw 𝔸' R (A'.divisible.deg (1 * -a))).obj _ := good.speed (-a)
    rw [one_mul, map_neg, Rich.deg_eq, e, Rat.cast_neg, abs_neg, abs_of_nonneg (by positivity)] at t
    exact (t.below (E := (switch 𝔸').obj X) b).of_iso (switchTw _ X)
  have side b {X : 𝔸.Mod R} (z : ∀ g, Dom A h g → ∀ j ∈ cond b (Set.Ioi (0 : ℤ)) (Set.Iio 0), X.obj.hl g j = 0) :=
    narrow b ((switch 𝔸').obj X) fun a l j n => (Same.homologyLength_large_obj X.obj (A'.divisible.deg a) j).trans (z _ (one_smul ℝ h ▸ dom (by linarith only [l, big])) j n)
  have lo {X} z := Slicing.below.mono (θ := 1 / 10 - 2 * (r + 1) * π) (@side true X z) (by linarith only)
  have hi {X} z := Slicing.above.mono (θ := -(1 / 10) - 2 * (r + 1) * π) (@side false X z) (by linarith only)
  refine ⟨ample, one, Shear.isComplete_comap (switch 𝔸') good.complete, fun X => ?_, fun X => ?_, up,
    fun {δ g} p d => (turns (δ := δ * ρ) (by positivity) (by rwa [mul_smul, smul_inv_smul₀ ρ0.ne'])).mono (by nlinarith only [p, fast]), 
    fun {X} reg => ⟨hi fun _ d j n => reg d j (ne_of_lt n), lo fun _ d j n => reg d j (ne_of_gt n)⟩, fun X => ?_, fun {θ ε ξ} l pos ξ0 => ?_, lo, hi⟩
  · have := FinPart.norm_nonneg ((switch 𝔸').obj X); have := size_nonneg h X
    rw [Stability.mass_comap, Stability.mass_rotate]
    refine (mass _).1.trans (?_ : C * ‖(switch 𝔸').obj X‖ ≤ _)
    grw [le_abs_self C, (size_scale A A' ample ρ0 e X).1, ← mul_assoc, l₁]
  · have := τ.mass_nonneg ((switch 𝔸').obj X)
    grw [Stability.mass_comap, Stability.mass_rotate, (size_scale A A' ample ρ0 e X).2, ← l₂, ← le_abs_self C, mul_assoc]
    exact mul_le_mul_of_nonneg_left (mass _).2 (by positivity)
  · refine (good.Z ((switch 𝔸').obj X)).trans ((charge_eq A' ρ0 _).trans ?_)
    rw [e, smul_inv_smul₀ ρ0.ne']
    simp only [Large.chi, show ∀ a j, ((switch 𝔸').obj X).obj.hl a j = _ from Same.homologyLength_large_obj X.obj]
  obtain ⟨q, q0, lt⟩ := exists_pos_rat_lt (mul_pos ξ0 ρ0)
  obtain ⟨V, N, p, c⟩ := computes θ l ε pos q (mod_cast q0)
  exact nonempty_kernel A A' τ p V c (Set.image_subset_iff.2 fun a ⟨z, l⟩ => dom (by grw [abs_of_nonneg (by positivity), l, lt]))

end FormsAsCovers.Summit.Transport.Frame

namespace FormsAsCovers.Summit.Products.Rough

open CategoryTheory Limits Real Set RamanujanBound RamanujanBound.Slicing Filter Topology FormsAsCovers.Hall.Angles.Regular FormsAsCovers.Hall.Angles.Ordinary
open Transport Transport.Frame Robustness.Ranks RamanujanBound.Axes RamanujanBound.Axes.Large GenericFibreTheory.Rational
open FormsAsCovers.Shear (tw)

set_option maxHeartbeats 800000 in
theorem exists_sharp_smooth (r : ℕ) [NeZero r] : (∀ (i : Case r) (X : i.𝔸.Mod i.c.R), IsZero X) ∨ ∃ steps : List Datum, (∀ d ∈ steps, d.a ≠ d.b) ∧ ∃ w > 0, ∃ n > (0 : ℕ), ∃ T, ∀ i : Case r,
    ∃ τ : Stability (i.𝔸.Mod i.c.R), (∀ m, RegularisesNarrowComplexes i steps w {X | τ.Between (-(1 / 4)) (1 / 4) X ∧ ‖X‖ ≤ m}) ∧
      ∀ {𝔸} [Same 𝔸 i.𝔸] (A : Language.Rich 𝔸) {h}, IsAmple A h → i.𝔸.h = (n : ℝ)⁻¹ • h → ∃ z, IsSharp A h T z (τ.comap (switch i.𝔸)) := by
  obtain ⟨v, std⟩ := Grand.GradedComplexes.exists_standard r 0
  let s : Scale r := ⟨1 / 10, by simp, le_rfl, 0, v + 1⟩
  replace std (i : Case r) := std s v.le_succ i.𝔸 i.A.regular i.c.R
  by_cases moment : 0 < ∑ n, (s.coef n).im * n.1; swap
  · exact .inl fun i X => FinPart.isZero_iff.2 (Large.isZero_iff.2 fun a j => let ⟨M, e, _⟩ := X.obj.exists_module j
      by_contra fun n => moment (moment_pos s ⟨M.obj a, (e a ▸ cohomologyLength_ne_top₂ X.2 a j).lt_top⟩ (e a ▸ n)))
  obtain ⟨K₀, K0, ref⟩ := exists_reference r
  obtain ⟨δ', p', ref⟩ := ref (1 / 10) (by simp)
  obtain ⟨δ, p, less, fixed⟩ := ((eventually_le_nhds p').and (exists_fixed r (θ := 0) (by simpa using pi_pos) ⟨one_pos, le_rfl⟩)).exists_gt
  obtain ⟨e, e0, l⟩ := exists_pos_rat_lt p
  obtain ⟨C, ρ, good, mass, ⟨z, K, Kp, ζ, ζ0, adm, base⟩, computes⟩ := exists_family (s := Case.s (r := r)) (fun i => action i.A.divisible i.c.R) (H := fun _ => h₀)
    (ν := fun i (X : i.𝔸.Mod i.c.R) => ‖X‖) (fun _ => hasKoszul _ _) (fun _ => isLength_h₀ _)
    (fun z K i σ => Centred i z K σ ∧ dist z (charge r 1) < δ ∧ ∃ W ≥ 0, Sees σ e W h₀) fun γ pos a a0 b b0 => by
    obtain ⟨z, near, adm, K, K0, W, W0, h⟩ := exists_base s (by simp [s]) moment std (lt_min pos p) {a, b, e} (by simp [a0, b0, e0])
    rw [lt_min_iff] at near
    exact ⟨z, near.1, adm, K, K0, W, W0, fun i => (h i).imp fun _ ⟨g, k, c, m⟩ => ⟨g, k a (by simp), k b (by simp), ⟨c, near.2, W, W0, k e (by simp)⟩, m⟩⟩
  choose σ centred g close using base
  obtain ⟨centred, near, sees⟩ := (forall_and.1 centred).imp_right forall_and.1
  obtain empty | ⟨⟨c⟩⟩ := isEmpty_or_nonempty (Case r)
  · exact .inl empty.elim
  obtain ⟨ξ, ξ0, _, ref⟩ := ref z ((near c).trans_le less) K Kp
  obtain ⟨steps, ne, fixed⟩ := fixed e ((abs_of_pos (mod_cast e0)).trans_le l.le) z (near c) adm K Kp _ (lt_min ξ0 ζ0)
  have turns (i τ w) (k : ImChain (min ξ ζ) (σ i) z (4 * (r + 1)) τ w) : (ρ i).Turns τ.toSlicing id (1 / 10) := by
    obtain ⟨ρ', good', -, t⟩ := ref _ _ (g i)
    replace t := t τ w (k.mono (min_le_left ..))
    have b : (2 : ℝ) < π := by linarith only [pi_gt_three]
    exact ((Stability.rigid (show (ρ i).Turns ρ'.toSlicing id 2 from ((close i τ w (k.mono (min_le_right ..))).comp t.symm).mono (by norm_num))
      (fun X => by rw [(good i).Z, good'.Z]; simp) b le_rfl (Stability.rigidBound_pos zero_le_two b)).comp t).mono (by norm_num)
  have K0 := (good c).nonneg
  have ideal := good
  generalize idealBound r = K₀ at good K0
  have sides b := side_ideal (σ := σ) (𝓕 := regulars r b) (φ := 1 / 10) (b := b) (fun a _ ⟨K, h⟩ => ⟨K + |(a : ℝ)|, fun c _ k => h c _ k.twist⟩)
    ⟨K, fun c X h => (centred c).2 b X h⟩ g Kp adm (fun v d => by simp [(centred c).1 v d]) good ζ0 close (by simp)
  choose L narrow using fun b => (sides b : ∃ _, _)
  obtain ⟨N, big⟩ := exists_nat_gt (max (max (L true) (L false)) 0)
  have v0 := speed_nonneg r K₀
  obtain ⟨w, w0, slow⟩ := exists_pos_mul_lt (a := (1 / 20 : ℝ)) (by simp) (speed r K₀)
  obtain ⟨T, large⟩ := (((eventually_ge_atTop (1 : ℝ)).and (eventually_ge_atTop (speed r (idealBound r) * (2 * N)))).and
    ((eventually_ge_atTop (|C| * scaleCostConstant r (N : ℝ)⁻¹)).and (eventually_ge_atTop (scaleCostConstant r N * |C|)))).exists
  refine .inr ⟨steps, ne, w, w0, N, mod_cast (max_lt_iff.1 big).2, T, fun i => ?_⟩
  have bound (X : i.𝔸.Mod i.c.R) : (ρ i).mass X ≤ |C| * ‖X‖ ∧ ‖X‖ ≤ |C| * (ρ i).mass X :=
    ⟨(mass i X).1.trans (mul_le_mul_of_nonneg_right (le_abs_self C) (FinPart.norm_nonneg X)), (mass i X).2.trans (mul_le_mul_of_nonneg_right (le_abs_self C) ((ρ i).mass_nonneg X))⟩
  have turn {g} := (turns_of_multiples (σ := ρ i) i.A .polar v0 fun a p θ X b => by
    have t : (ρ i).Turns _ (tw i.𝔸 i.c.R (i.A.divisible.deg (1 * -a))).obj _ := (good i).speed (-a)
    rw [one_mul, map_neg, Language.Rich.deg_eq, Rat.cast_neg, abs_neg, abs_of_nonneg (by positivity)] at t
    exact t.below b).2 (g := g) w0.le
  refine ⟨(ρ i).rotate (2 * (r + 1) * π), fun m S fits ε pos => ?_, fun A _ am e => isSharp_of_uniform (R := i.c.R) A i.A (ideal i) (mass i)
    (fun b X k => narrow b i X fun a l => k a (l.trans (by cases b <;> simp))) (fun θ m ε p ζ q => computes θ m ε p ζ q i) am e big large⟩
  obtain ⟨W, W0, sees⟩ := sees i
  obtain ⟨τ, _, chain, fixed⟩ := fixed i.s (action i.A.divisible i.c.R) h₀ _ W W0 (g i) sees
  obtain ⟨η, η0, small⟩ := exists_pos_mul_lt pos (K₀ * (|C| * (cost r w * m)))
  obtain ⟨V, n, n0, made, fixed⟩ := fixed S fits η η0
  refine ⟨V, n, n0, made, fun X ⟨b, le⟩ a dom => ?_⟩
  have t := turn dom
  replace b := (turns i _ _ chain).between (t.between (show (ρ i).Between (-(1 / 4) - 2 * (r + 1) * π) (1 / 4 - 2 * (r + 1) * π) X from ⟨b.1, b.2⟩))
  have main := fixed (((tw _ _ a).obj X)⟦-(2 * (r + 1) : ℤ)⟧)
    ⟨show τ.above (-(π / 2) + 1 - 0) _ from b.1.shift (-(2 * (r + 1) : ℤ)) (by push_cast; linarith only [pi_gt_three, slow]),
      show τ.below (π / 2 - 1 - 0) _ from b.2.shift (-(2 * (r + 1) : ℤ)) (by push_cast; linarith only [pi_gt_three, slow])⟩
  generalize -(2 * (r + 1) : ℤ) = o at main ⊢
  refine hasSum_le_of_sum_le (hasSum_side ..) fun J => le_trans ?_ ((main.move (-o) J).trans (mul_le_mul_of_nonneg_left ?_ n0.le))
  · refine Finset.sum_le_sum fun j _ => ?_
    by_cases h : j = o; simp [h]
    rw [Set.indicator_of_mem h, ite_eq_right (by omega), sub_zero, h₀_shift]
    refine le_trans (le_of_eq ?_) (le_abs_self _)
    erw [cohomologyLength_congr₂ ((isFin _).ι.mapIso ((action i.A.divisible i.c.R).shift V ((tw _ _ a).obj X) o).some)]
    erw [Frame.homologyLength_shift, neg_add_cancel_right, ← Ordinary.serreQuotientLength_rows V j X a]
    exact len_congr ((GrMod.eval _ _ a).mapIso (Summit.Transport.Frame.coh_apply V j X).some)
  · have k := size_tw (K := w) i.A.mem dom X; have := cost_twist_constant_pos r w
    rw [size_polar, size_polar] at k
    grw [(good i).bound, (ρ i).mass_shift, (bound _).1, k, le, mul_comm, small]

end FormsAsCovers.Summit.Products.Rough
