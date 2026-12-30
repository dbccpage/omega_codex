import Gln.GaussianModel.FormsAsCovers.MainTheorem.Robustness.ExactRegularisation.NarrowStepTransfer
import Gln.GaussianModel.FormsAsCovers.MainTheorem.Robustness.ExactRegularisation.DirectPowers
import Gln.GaussianModel.FormsAsCovers.MainTheorem.Robustness.Ranks.RowFunctor
import Gln.GaussianModel.FormsAsCovers.MainTheorem.Transport.StabilityConditions.FunctorImage

noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSectionVars false
namespace FormsAsCovers.Summit.Robustness.Exact
open CategoryTheory Limits Real Set RamanujanBound RamanujanBound.Slicing Filter Topology FormsAsCovers.Hall.Angles.Regular FormsAsCovers.Hall.Angles.Ordinary
open Products.Spans (Seeds)
open Transport.Frame Robustness.Ranks RamanujanBound.Axes RamanujanBound.Axes.Large GenericFibreTheory.Rational
open Transport hiding Made
open FormsAsCovers.Shear (tw twAdd twZero)
open Language.Thick (coh len_coh)
open FormsAsCovers.Language (Rich)

variable {G B S : Type} [AddCommGroup G] [DecidableEq G] [Ring B] [SetLike S B] [AddSubgroupClass S B] {𝒜 : G → S} [GradedRing 𝒜] {r : ℕ}
  {𝔸 : Axes 𝒜 r} {R : Type} [Ring R] [BigLength R]

structure Step (G : Type) where
  g : G
  (a b : ℕ)

variable (𝒜) in
abbrev line (g : G) := (Mat_.embedding (GenericFibreTheory.Rational.Deg 𝒜)).obj ⟨g⟩

inductive IsTerm : List (Step G) → Ordinary 𝒜 → ℝ → Prop
  | nil : IsTerm [] [] 1
  | cons {l V N s} {x : Arrow _} {n : ℕ} : IsTerm l V N → HasCopies (line 𝒜 0) x.left (n * s.a) → HasCopies (line 𝒜 s.g) x.right (n * s.b) → IsTerm (s :: l) (x :: V) (N * n)

def seeds (𝒮 : Stock) : Seeds 𝒮 where
  Fits _ := True
  P d n A B _ := HasCopies (𝒮.O 0) A (n * d.a) ∧ HasCopies (𝒮.O d.η) B (n * d.b)
  closed _ := ⟨by simp [HasCopies.zero (isZero_zero 𝒮.𝒞)], fun _ h k => by simpa only [add_mul] using And.intro (h.1.add k.1) (h.2.add k.2), fun e f h => ⟨h.1.iso e, h.2.iso f⟩⟩
  seed _ _ := ⟨1, one_pos, 0, (HasCopies.self.pow 1).pow _, (HasCopies.self.pow 1).pow _⟩

variable [Module ℝ G]

abbrev Step.on (h : G) (s : Step ℝ) : Step G := ⟨s.g • h, s.a, s.b⟩

theorem exists_isTerm (A : Rich 𝔸) (l : List Datum) : ∃ c > 0, ∀ V N, Made (seeds (centralSectionMatrices A.divisible)) l V N →
    IsTerm (𝒜 := 𝒜) (l.map fun d => ⟨(d.η : ℝ) • 𝔸.h, d.a, d.b⟩) V (c * N) := by
  induction l with
  | nil => exact ⟨1, one_pos, by rintro _ _ ⟨⟩; rw [one_mul]; exact .nil⟩
  | cons d l ih =>
    obtain ⟨c, pos, ih⟩ := ih
    obtain ⟨η0, b0, -⟩ := d.pos
    refine ⟨c / (d.η * d.b), by positivity, ?_⟩
    rintro _ _ (_ | @⟨_, V, N, _, n, x, made, _, p, q⟩)
    rw [show c / (d.η * d.b) * (N * n * (d.η * d.b)) = c * N * n by field_simp]
    change HasCopies (line 𝒜 (A.divisible.deg _)) .. at p q
    rw [Rich.deg_eq, one_mul] at p q; rw [Rat.cast_zero, zero_smul] at p
    exact (ih _ _ made).cons p q

set_option maxHeartbeats 800000 in
theorem exists_smooth (r : ℕ) [NeZero r] : (∀ (i : Case r) (X : i.𝔸.Mod i.c.R), IsZero X) ∨ ∃ steps : List Datum, (∀ d ∈ steps, d.a ≠ d.b) ∧ ∃ w ∈ Ioc (0 : ℝ) 1,
    (steps.map fun d => (d.η : ℝ)).sum ≤ w / (8 * r + 8) ∧ ∃ C K : ℝ, ∀ i : Case r, ∃ τ : Stability i.s.D, Hall.Angles.Regular.Good τ (ideal r) (idealBound r) ∧
      (∀ X : i.𝔸.Mod i.c.R, τ.mass X ≤ C * ‖X‖ ∧ ‖X‖ ≤ C * τ.mass X) ∧ (∀ b (X : i.𝔸.Mod i.c.R), Lacks i b K X → Side τ (-(2 * (r + 1) * π)) (1 / 10) X b) ∧
      (∀ θ, |θ| < π / 2 → ∀ ε > 0, ∀ ζ > 0, ∃ V : Hall.Angles.Ordinary.Short.Brief (centralSectionMatrices i.A.divisible) ζ (4 * (r + 1)), ∃ N > (0 : ℝ),
        Computes τ θ ε fun X => h₀ ((action i.A.divisible i.c.R).apply V X) / N) ∧
      ∀ m (S : Seeds (centralSectionMatrices i.A.divisible)), (∀ d ∈ steps, S.Fits d) → ∀ ε > 0, ∃ V, ∃ N > (0 : ℝ), Made S steps V N ∧ ∀ X : i.𝔸.Mod i.c.R,
        (τ.rotate (2 * (r + 1) * π)).Between (-(2 * π / 3)) (π / 6) X → ‖X‖ ≤ m → ∀ g, Dom i.A (w • i.𝔸.h) g → side {-(2 * (r + 1) : ℤ)}ᶜ (Ordinary.apply V X) g ≤ N * ε := by
  obtain ⟨v, std⟩ := Grand.GradedComplexes.exists_standard r 0
  let s : Scale r := ⟨1 / 10, by simp, le_rfl, 0, v + 1⟩
  replace std (i : Case r) := std s v.le_succ i.𝔸 i.A.regular i.c.R
  by_cases moment : 0 < ∑ n, (s.coef n).im * n.1; swap
  · exact .inl fun i X => FinPart.isZero_iff.2 (Large.isZero_iff.2 fun a j => let ⟨M, e, _⟩ := X.obj.exists_module j
      by_contra fun n => moment (moment_pos s ⟨M.obj a, (e a ▸ cohomologyLength_ne_top₂ X.2 a j).lt_top⟩ (e a ▸ n)))
  obtain ⟨K₀, K0, ref⟩ := exists_reference r
  obtain ⟨δ', p', ref⟩ := ref (1 / 10) (by simp)
  have v0 := speed_nonneg r (idealBound r)
  obtain ⟨w, w0, slow, w1⟩ := ((small_mul (speed r (idealBound r)) (ε := 1 / 20) (by simp)).and (eventually_le_nhds one_pos)).exists_gt
  obtain ⟨δ, p, less, fixed⟩ := ((eventually_le_nhds p').and 
    (exists_fixed r (θ := π / 4) (β := 1 / 20) (κ := w / (8 * r + 8) / (4 * (r + 1))) (by positivity) (by rw [abs_of_pos] <;> linarith only [pi_pos]) (by norm_num))).exists_gt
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
  obtain ⟨steps, length, ne, fixed⟩ := fixed e ((abs_of_pos (mod_cast e0)).trans_le l.le) z (near c) adm K Kp _ (lt_min ξ0 ζ0)
  have turns (i τ w) (k : ImChain (min ξ ζ) (σ i) z (4 * (r + 1)) τ w) : (ρ i).Turns τ.toSlicing id (1 / 10) := by
    obtain ⟨ρ', good', -, t⟩ := ref _ _ (g i)
    replace t := t τ w (k.mono (min_le_left ..))
    have b : (2 : ℝ) < π := by linarith only [pi_gt_three]
    exact ((Stability.rigid (show (ρ i).Turns ρ'.toSlicing id 2 from ((close i τ w (k.mono (min_le_right ..))).comp t.symm).mono (by norm_num))
      (fun X => by rw [(good i).Z, good'.Z]; simp) b le_rfl (Stability.rigidBound_pos zero_le_two b)).comp t).mono (by norm_num)
  have K0 := (good c).nonneg
  have sides b := side_ideal (σ := σ) (𝓕 := regulars r b) (φ := 1 / 10) (b := b) (fun a _ ⟨K, h⟩ => ⟨K + |(a : ℝ)|, fun c _ k => h c _ k.twist⟩)
    ⟨K, fun c X h => (centred c).2 b X h⟩ g Kp adm (fun v d => by simp [(centred c).1 v d]) good ζ0 close (by simp)
  choose L narrow using fun b => (sides b : ∃ _, _)
  refine .inr ⟨steps, fun d m => (ne d m).2, w, ⟨w0, w1⟩, ?_, C, max (L true) (L false), fun i => ?_⟩
  · grw [List.sum_le_length_nsmul _ (w / (8 * r + 8) / (4 * (r + 1))) (List.forall_mem_map.2 fun d m => (ne d m).1.le)]
    rw [List.length_map, length, nsmul_eq_mul]; push_cast; rw [mul_div_cancel₀ _ (by positivity)]
  have bound (X : i.𝔸.Mod i.c.R) : (ρ i).mass X ≤ |C| * ‖X‖ ∧ ‖X‖ ≤ |C| * (ρ i).mass X :=
    ⟨(mass i X).1.trans (mul_le_mul_of_nonneg_right (le_abs_self C) (FinPart.norm_nonneg X)), (mass i X).2.trans (mul_le_mul_of_nonneg_right (le_abs_self C) ((ρ i).mass_nonneg X))⟩
  refine ⟨ρ i, good i, mass i, fun b X k => narrow b i X fun a l => k a (l.trans (by cases b <;> simp)), fun θ m ε p ζ q => computes θ m ε p ζ q i, fun m S fits ε pos => ?_⟩
  obtain ⟨W, W0, sees⟩ := sees i
  obtain ⟨τ, _, chain, fixed⟩ := fixed i.s (action i.A.divisible i.c.R) h₀ _ W W0 (g i) sees
  obtain ⟨η, η0, small⟩ := exists_pos_mul_lt pos (idealBound r * (|C| * (cost r w * m)))
  obtain ⟨V, n, n0, made, fixed⟩ := fixed S fits η η0
  refine ⟨V, n, n0, made, fun X b le a dom => ?_⟩
  have t := (turns_of_multiples (σ := ρ i) i.A .polar v0 fun a p θ X b => by
    have t : (ρ i).Turns _ (tw i.𝔸 i.c.R (i.A.divisible.deg (1 * -a))).obj _ := (good i).speed (-a)
    rw [one_mul, map_neg, Language.Rich.deg_eq, Rat.cast_neg, abs_neg, abs_of_nonneg (by positivity)] at t
    exact t.below b).2 w0.le dom
  replace b := (turns i _ _ chain).between (t.between (show (ρ i).Between (-(2 * π / 3) - 2 * (r + 1) * π) (π / 6 - 2 * (r + 1) * π) X from ⟨b.1, b.2⟩))
  have main := fixed (((tw _ _ a).obj X)⟦-(2 * (r + 1) : ℤ)⟧)
    ⟨show τ.above (-(π / 2) + 1 / 20 - π / 4) _ from b.1.shift (-(2 * (r + 1) : ℤ)) (by push_cast; linarith only [pi_gt_three, slow]),
      show τ.below (π / 2 - 1 / 20 - π / 4) _ from b.2.shift (-(2 * (r + 1) : ℤ)) (by push_cast; linarith only [pi_gt_three, slow])⟩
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

def IsRegularisingSteps (A : Rich 𝔸) (σ : Stability (𝔸.Mod R)) (l : List (Step G)) (h k : G) : Prop := ∀ m, ∀ ε > 0, ∃ V, ∃ N > 0, IsTerm l V N ∧ ∀ X,
  σ.Between (-(2 * π / 3)) (π / 6) X → size h X ≤ m → ∀ g, Dom A k g → side {-(2 * (r + 1) : ℤ)}ᶜ (V.apply X) g ≤ N * ε

set_option maxHeartbeats 800000 in
theorem exists_steps (r : ℕ) [NeZero r] : ∃ l : List (Step ℝ), (∀ s ∈ l, (0 < s.g ∧ s.a ≠ s.b) ∧ ∃ q : ℚ, q = s.g) ∧ ∃ w ∈ Ioc 0 1, (l.map (·.g)).sum ≤ w / (8 * r + 8) ∧
    ∃ (C : ℝ) (z : Fin (r + 1) → ℂ), (1 ≤ C ∧ ∑ n, z n = 1) ∧ ∀ (i : Case r) (h : i.G), IsAmple i.A h →
    ∃ σ : Stability (i.𝔸.Mod i.c.R), IsSharp i.A h C z σ ∧ IsRegularisingSteps i.A σ (l.map (.on h)) h (w • h) := by
  obtain zero | ⟨steps, ne, w, ⟨w0, w1⟩, short, C, K, main⟩ := exists_smooth r
  · obtain ⟨C, z, one, sum, h⟩ := exists_sharp r
    refine ⟨[], by simp, 1, by simp, by simp; positivity, C, z, ⟨one, sum⟩, fun i _ am => (h i _ am).imp fun _ f => ⟨f, fun _ ε p => ⟨[], 1, one_pos, .nil, fun _ _ _ _ _ => ?_⟩⟩⟩
    rw [side_eq_zero fun j _ => Large.isZero_iff.1 (FinPart.isZero_iff.1 (zero i _)) _ j]; linarith
  obtain ⟨ρ, big⟩ := exists_nat_gt (max K 0)
  obtain ⟨big, ρ0⟩ := max_lt_iff.1 big
  have v0 := speed_nonneg r (idealBound r)
  obtain ⟨T, ⟨one, fast⟩, l₁, l₂⟩ := (((Filter.eventually_ge_atTop (1 : ℝ)).and (Filter.eventually_ge_atTop (speed r (idealBound r) * (2 * ρ)))).and
    ((Filter.eventually_ge_atTop (|C| * scaleCostConstant r (ρ : ℝ)⁻¹)).and (Filter.eventually_ge_atTop (scaleCostConstant r ρ * |C|)))).exists
  refine ⟨steps.map fun d => ⟨d.η * (ρ : ℝ)⁻¹, d.a, d.b⟩, List.forall_mem_map.2 fun d m => 
    ⟨⟨have := d.pos.1; by dsimp; positivity, ne d m⟩, d.η * (ρ : ℚ)⁻¹, by simp⟩, w * (ρ : ℝ)⁻¹,
    ⟨by positivity, mul_inv_le_one_of_le₀ (w1.trans (Nat.one_le_cast.2 (mod_cast ρ0))) ρ0.le⟩,
    by simpa only [List.map_map, Function.comp_def, List.sum_map_mul_right, mul_div_right_comm] using mul_le_mul_of_nonneg_right short (inv_pos.2 ρ0).le, T, weights r ρ,
    ⟨one, sum_weights ρ0⟩, ?_⟩
  rintro @⟨G, B, S, _, _, _, _, _, _, 𝒜, _, 𝔸, A, ⟨R⟩⟩
  dsimp only
  intro h ample
  have fine := ample.smul (inv_pos.2 ρ0)
  obtain ⟨𝔸', A', _, e, nef⟩ : ∃ (𝔸' : Axes 𝒜 r) (A' : Rich 𝔸'), Same 𝔸 𝔸' ∧ 𝔸'.h = (ρ : ℝ)⁻¹ • h ∧ A'.nef = A.nef := ⟨fine.axes, fine.rich, inferInstance, rfl, rfl⟩
  have dom {a : ℚ} {x : ℝ} (l : |(a : ℝ)| ≤ x * ρ) : Dom A (x • h) (A'.divisible.deg a) := by
    rw [Rich.deg_eq, e, smul_smul]; exact .of_abs ample.nef (by rwa [abs_mul, abs_inv, Nat.abs_cast, mul_inv_le_iff₀ ρ0])
  obtain ⟨τ, good, mass, narrow, computes, smooth⟩ : ∃ τ : Stability (A'.divisible.setting R one_pos).D, _ := main ⟨A', ⟨R⟩⟩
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
  refine ⟨_, ⟨ample, one, Shear.isComplete_comap (switch 𝔸') good.complete, fun X => ?_, fun X => ?_, up,
    fun {δ g} p d => (turns (δ := δ * ρ) (by positivity) (by rwa [mul_smul, smul_inv_smul₀ ρ0.ne'])).mono (by nlinarith only [p, fast]), 
    fun {X} reg => ⟨hi fun _ d j n => reg d j (ne_of_lt n), lo fun _ d j n => reg d j (ne_of_gt n)⟩, fun X => ?_, fun {θ ε ξ} l pos ξ0 => ?_, lo, hi⟩, fun m ε pos => ?_⟩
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
  · obtain ⟨q, q0, lt⟩ := exists_pos_rat_lt (mul_pos ξ0 ρ0)
    obtain ⟨V, N, p, c⟩ := computes θ l ε pos q (mod_cast q0)
    exact nonempty_kernel A A' τ p V c (Set.image_subset_iff.2 fun a ⟨z, l⟩ => dom (by grw [abs_of_nonneg (by positivity), l, lt]))
  obtain ⟨c, c0, term⟩ := exists_isTerm A' steps
  obtain ⟨V, N, N0, made, k⟩ := smooth (scaleCostConstant r (ρ : ℝ)⁻¹ * m) (seeds _) (fun _ _ => trivial) _ (mul_pos c0 pos)
  refine ⟨V, c * N, mul_pos c0 N0, by simpa only [List.map_map, Function.comp_def, Step.on, e, smul_smul] using term V N made, fun X b le g d => ?_⟩
  refine le_trans (le_of_eq ?_) ((k ((switch 𝔸').obj X) ⟨b.1, b.2⟩ ((size_scale A A' ample ρ0 e X).1.trans (by gcongr)) g ?_).trans_eq (by ring))
  · exact congrArg ENNReal.toReal (tsum_congr fun j => (homologyLength_apply_switch (𝔸' := 𝔸') V X g j.1).symm)
  · simpa only [Dom, nef, e, smul_smul] using d

end FormsAsCovers.Summit.Robustness.Exact
