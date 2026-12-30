import Gln.GaussianModel.FormsAsCovers.MainTheorem.Transport.StabilityConditions.UniformConstants
import Gln.GaussianModel.FormsAsCovers.MainTheorem.Transport.Modules.AmpleDegreeAxes
import Gln.GaussianModel.FormsAsCovers.MainTheorem.Transport.Modules.Basic
import Gln.GaussianModel.FormsAsCovers.QuantitativeTransport.OrdinaryComplexes.ConeProduct
import Gln.GaussianModel.FormsAsCovers.ShearedStability.ProductOfLines.Equivalence

set_option backward.isDefEq.respectTransparency false

noncomputable section
namespace FormsAsCovers.Summit.Transport.Frame
open CategoryTheory Limits RamanujanBound RamanujanBound.Axes RamanujanBound.Slicing FormsAsCovers.Language Real Finset GenericFibreTheory.Rational
open FormsAsCovers.Shear (tw twAdd twZero)
open FormsAsCovers.Tests.Mods (raises_nsmul lowers_of_raises)

variable {G B S : Type} [AddCommGroup G] [DecidableEq G] [Ring B] [SetLike S B] [AddSubgroupClass S B] {𝒜 : G → S} [GradedRing 𝒜] {r : ℕ}
  {𝔸 𝔸' : Axes 𝒜 r} {R : Type} [Ring R] [BigLength R] {σ : Stability (𝔸.Mod R)} {g h k : G} {θ ε : ℝ} {X : 𝔸.Mod R}

theorem operation_eq (V : Ordinary 𝒜) : (V.operation 𝔸 R).F = (V.operation 𝔸' R).F := by
  induction V with
  | nil => rfl
  | cons x V ih => exact congrArg (_ ⋙ ·) ih

theorem homologyLength_apply_switch [s : Same 𝔸 𝔸'] (V : Ordinary 𝒜) (X : 𝔸.Mod R) (a j) : (V.apply ((switch 𝔸').obj X)).obj.hl a j = (V.apply X).obj.hl a j := by
  rw [Large.cohomologyLength_congr₂ (Rate.Fast.apply_model V X.obj.complexIso).some, ← Hall.Angles.Ordinary.cohomologyLength_Q_obj_eq s.1 s.2, operation_eq (𝔸' := 𝔸')]
  exact Large.cohomologyLength_congr₂ (Rate.Fast.apply_model V ((Same.model 𝔸').on X.obj.complexIso)).some a j

theorem rk_comap (F : 𝔸'.Mod R ⥤ 𝔸.Mod R) [F.CommShift ℤ] [F.IsTriangulated] [F.IsEquivalence] (E) : (σ.comap F).rk θ E = σ.rk θ (F.obj E) := by
  have k (a) : (σ.comap F).proj θ ((σ.comap F).lo a E) = σ.proj θ (σ.lo a (F.obj E)) :=
    have t := (σ.comap F).cuts a E
    have s : σ.Cuts a _ _ _ := ⟨t.1.map F, t.2, t.3⟩
    (σ.proj_additive θ).iso s.loIso.symm
  simp only [Stability.rk_eq_sub, k]

variable [Module ℝ G] (A : Rich 𝔸)

theorem below_of_mild (ample : IsAmple A k) (m : σ.Raises σ.toSlicing (tw 𝔸 R (-k)).obj (π / 8)) (nef : g ∈ A.nef) (b : σ.below θ X) :
    σ.below θ ((tw 𝔸 R g).obj X) := by
  have step {g g' θ} (h : g ∈ A.nef) (e : g + g' = k) (b : σ.below θ X) (k : ∀ i ≤ r, σ.below (θ + 1) ((tw 𝔸 R (i • g')).obj X)) (j : ℕ) :
      σ.below θ ((tw 𝔸 R (j • g)).obj X) := by
    obtain ⟨N, rfl, K⟩ := A.koszul h X
    induction j using Nat.strong_induction_on with | _ j ih =>
    obtain _ | j := j
    · exact b.of_iso (twZero (by simp) _).symm
    refine K.below fun n l => ?_
    obtain c | c := le_or_gt n j
    · obtain ⟨i, rfl⟩ := exists_add_of_le c
      rw [show (n + i + 1) • g - (n + 1) • g = i • g by module]
      exact (ih i (by omega)).mono (le_add_of_nonneg_right (by positivity))
    · obtain ⟨i, rfl⟩ := Nat.exists_eq_add_of_lt c
      refine ((raises_nsmul m (i + 1) (k (i + 1) (by omega))).of_iso (twAdd (by rw [← e]; module) _)).mono ?_
      push_cast; nlinarith [two_le_pi, i.cast_nonneg (α := ℝ), j.cast_nonneg (α := ℝ)]
  obtain ⟨n, g, rfl, h, h'⟩ : ∃ (n : ℕ) (u : G), n • u = g ∧ u ∈ A.nef ∧ k - u ∈ A.nef := by
    obtain ⟨c, p, l⟩ := ample
    obtain ⟨n, q, s⟩ := (A.scale p).exists_small g
    exact ⟨n, _, by rw [← Nat.cast_smul_eq_nsmul ℝ, smul_inv_smul₀ (by positivity)], A.nef.smul_mem (r := (n : ℝ)⁻¹) (by positivity) nef,
      sub_add_sub_cancel k _ _ ▸ add_mem l s⟩
  have ev (X : 𝔸.Mod R) : ∀ᶠ n : ℕ in .atTop, σ.below (θ + n) X :=
    let ⟨t, b⟩ := σ.exists_below X; (tendsto_natCast_atTop_atTop.eventually_ge_atTop (t - θ)).mono fun _ _ => b.mono
  obtain ⟨j, e⟩ := ((Set.finite_Iic r).eventually_all.2 fun i _ => (ev ((tw 𝔸 R (i • g)).obj X)).and (ev ((tw 𝔸 R (i • (k - g))).obj X))).exists
  refine step h (add_sub_cancel ..) b (fun i l => ?_) n
  induction j with
  | zero => exact (e i l).2.mono (by simp)
  | succ n ih =>
    have b := b.mono (le_add_of_nonneg_right n.cast_nonneg)
    rw [Nat.cast_succ, ← add_assoc] at e
    exact ih fun i _ => ⟨step h (add_sub_cancel ..) b (fun i l => (e i l).2) i, step h' (sub_add_cancel ..) b (fun i l => (e i l).1) i⟩

theorem turns_of_multiples (ample : IsAmple A k) {v : ℝ} (v0 : 0 ≤ v) (m : ∀ a : ℚ, 0 ≤ a → σ.Raises σ.toSlicing (tw 𝔸 R (-((a : ℝ) • k))).obj (v * a)) :
    (∀ {g θ X}, g ∈ A.nef → σ.below θ X → σ.below θ ((tw 𝔸 R g).obj X)) ∧
      ∀ {δ : ℝ} {g}, 0 ≤ δ → Dom A (δ • k) g → σ.Turns σ.toSlicing (tw 𝔸 R g).obj (v * (2 * δ)) := by
  obtain ⟨e, e0, l⟩ := exists_pos_mul_lt (a := π / 8) (by positivity) v
  obtain ⟨b, b0, lt⟩ := exists_pos_rat_lt e0
  have up {g θ X} := below_of_mild (σ := σ) (g := g) (θ := θ) (X := X) A (ample.smul (x := b) (mod_cast b0)) ((m b b0.le).mono (by grw [lt, l]))
  refine ⟨up, fun {δ g} p d => ?_⟩
  obtain ⟨a, l, l'⟩ : ∃ a : ℚ, δ ≤ a ∧ a ≤ 2 * δ := by
    obtain rfl | p := p.eq_or_lt
    exacts [⟨0, by simp⟩, (exists_rat_btwn (lt_two_mul_self p)).imp fun _ h => ⟨h.1.le, h.2.le⟩]
  have key {g} (d : Dom A (δ • k) g) : σ.Raises σ.toSlicing (tw 𝔸 R g).obj (v * (2 * δ)) := fun θ X b =>
    ((m a (mod_cast p.trans l) (up (d.of_le ample.nef l).1 b)).of_iso (twAdd (by abel) X)).mono (by grw [l'])
  exact ⟨key d, lowers_of_raises (key d.neg)⟩

def centre (r : ℕ) (θ : ℝ) (n : ℤ) : ℝ := θ + (n - middle r : ℤ) * π

structure Kernel (σ : Stability (𝔸.Mod R)) (θ ε : ℝ) (k : G) where
  V : Ordinary 𝒜
  w : ℝ
  pos : 0 < w
  length : V.length ≤ 4 * (r + 1)
  short : V.IsIn {g | Dom A k g}
  ranks (X : 𝔸.Mod R) (J : Finset ℤ) : ∑ n ∈ J, |w * ((V.apply X).obj.hl 0 n).toReal - σ.rk (centre r θ n) X| ≤ ε * σ.mass X

structure IsSharp (h : G) (C : ℝ) (z : Fin (r + 1) → ℂ) (σ : Stability (𝔸.Mod R)) : Prop where
  ample : IsAmple A h
  one_le : 1 ≤ C
  complete : Shear.IsComplete σ
  mass_le (X : 𝔸.Mod R) : σ.mass X ≤ C * size h X
  le_mass (X : 𝔸.Mod R) : size h X ≤ C * σ.mass X
  up {g : G} {θ : ℝ} {X : 𝔸.Mod R} : g ∈ A.nef → σ.below θ X → σ.below θ ((tw 𝔸 R g).obj X)
  turns {δ : ℝ} {g : G} : 0 ≤ δ → Dom A (δ • h) g → σ.Turns σ.toSlicing (tw 𝔸 R g).obj (C * δ)
  narrow {X : 𝔸.Mod R} : Regular A h X → σ.Between (-(1 / 10)) (1 / 10) X
  charge (X : 𝔸.Mod R) : σ.Z X = ∑ n, z n * X.obj.chi (n.1 • h)
  kernel {θ ε ξ : ℝ} : |θ| < π / 2 → 0 < ε → 0 < ξ → Nonempty (Kernel A σ θ ε (ξ • h))
  of_no_pos {X : 𝔸.Mod R} : (∀ g, Dom A h g → ∀ j > 0, X.obj.hl g j = 0) → σ.below (1 / 10) X
  of_no_neg {X : 𝔸.Mod R} : (∀ g, Dom A h g → ∀ j < 0, X.obj.hl g j = 0) → σ.above (-(1 / 10)) X

section
open Hall.Angles.Ordinary (ideal idealBound good_rotate action h₀ h₀_shift Computes centralSectionMatrices)
open Hall.Angles.Regular (jet speed speed_nonneg)

def weights (r ρ : ℕ) (n : Fin (r + 1)) : ℂ := ideal r (jet r (Lagrange.basis univ (fun n : Fin (r + 1) => (n * ρ : ℝ)) n))

theorem injOn_nodes {ρ : ℕ} (p : (0 : ℝ) < ρ) : Set.InjOn (fun n : Fin (r + 1) => (n * ρ : ℝ)) (univ : Finset (Fin (r + 1))) :=
  fun _ _ _ _ e => Fin.ext (Nat.cast_injective (mul_right_cancel₀ p.ne' e))

theorem sum_weights {ρ : ℕ} (p : (0 : ℝ) < ρ) : ∑ n, weights r ρ n = 1 := by
  simp only [weights]
  rw [← map_sum, ← map_sum, Lagrange.sum_basis (injOn_nodes p) univ_nonempty,
    Angles.points r _ (by simpa using Hall.Angles.Regular.der_jet (r := r) (p := 1) (by simp) 1)]
  simp [Hall.Angles.Regular.jet_apply]

theorem charge_eq {ρ : ℕ} (p : (0 : ℝ) < ρ) (X : 𝔸.Mod R) :
    ideal r ((A.divisible.setting R one_pos).χ X) = ∑ n, weights r ρ n * X.obj.chi (n.1 • (ρ : ℝ) • 𝔸.h) := by
  obtain ⟨deg, val⟩ := (A.divisible.exists_poly X).choose_spec
  have e : (A.divisible.setting R one_pos).χ X = jet r (A.divisible.exists_poly X).choose := congrArg (jet r) (by simp)
  rw [e]; clear e
  generalize (A.divisible.exists_poly X).choose = q at deg val
  rw [Lagrange.eq_interpolate (f := q) (injOn_nodes (r := r) p) (Polynomial.degree_le_natDegree.trans_lt (by rw [card_fin]; exact_mod_cast Nat.lt_succ_of_le deg))]
  simp only [Lagrange.interpolate_apply, map_sum, ← Polynomial.smul_eq_C_mul, map_smul]
  refine sum_congr rfl fun n _ => ?_
  have := val (n * ρ)
  rw [Rich.deg_eq] at this; push_cast at this
  rw [← this, Complex.real_smul, mul_comm, mul_smul, Nat.cast_smul_eq_nsmul, weights]

variable [Same 𝔸 𝔸'] (A' : Rich 𝔸') (τ : Stability (𝔸'.Mod R))

theorem nonempty_kernel {q : ℚ} {N : ℝ} (p : 0 < N) (V : Hall.Angles.Ordinary.Short.Brief (centralSectionMatrices A'.divisible) q (4 * (r + 1)))
    (c : Computes (s := A'.divisible.setting R one_pos) τ θ ε fun X => h₀ ((action A'.divisible R).apply V X) / N)
    (l : A'.divisible.deg '' Set.Icc 0 q ⊆ {g | Dom A k g}) : Nonempty (Kernel A ((τ.rotate (2 * (r + 1) * π)).comap (switch 𝔸')) θ ε k) := by
  obtain ⟨W, length, degrees, iso⟩ := Rate.Fast.exists_brief A'.divisible V
  refine ⟨W, N⁻¹, inv_pos.2 p, length.le, fun x m => ⟨fun i => l ((degrees x m).1 i), fun i => l ((degrees x m).2 i)⟩, fun X J => ?_⟩
  simp only [Stability.mass_comap, Stability.mass_rotate, rk_comap, Language.rk_rotate, ← homologyLength_apply_switch (𝔸' := 𝔸') W X]
  generalize (switch 𝔸').obj X = X
  refine le_of_eq_of_le (sum_congr rfl fun n _ => ?_) (c X J)
  have e : h₀ ((action A'.divisible R).apply V (X⟦n⟧)) = h₀ ((W.apply X)⟦n⟧) := congrArg ENNReal.toReal (Large.cohomologyLength_congr₂ ((isFin _).ι.mapIso
    (((action A'.divisible R).shift V X n).some ≪≫ (shiftFunctor _ n).mapIso (iso R X X (.refl _)).some)) 0 0)
  beta_reduce
  rw [← h₀_shift, ← e, div_eq_inv_mul, show centre r θ n - 2 * (r + 1) * π = θ + n * π by simp only [centre, middle]; push_cast; ring]

include A' in
theorem size_scale (ample : IsAmple A h) {ρ : ℝ} (p : 0 < ρ) (e : 𝔸'.h = ρ⁻¹ • h) (X : 𝔸.Mod R) :
    ‖(switch 𝔸').obj X‖ ≤ scaleCostConstant r ρ⁻¹ * size h X ∧ size h X ≤ scaleCostConstant r ρ * ‖(switch 𝔸').obj X‖ := by
  have hl a j : ((switch 𝔸').obj X).obj.hl a j = ((switch ample.axes).obj X).obj.hl a j := (Same.homologyLength_large_obj X.obj a j).trans (Same.homologyLength_large_obj X.obj a j).symm
  rw [show size h X = ‖(switch ample.axes).obj X‖ from (size_switch X).symm.trans (size_polar (𝔸 := ample.axes) _)]
  exact ⟨norm_le_scale ample.rich.toAmple (inv_pos.2 p).le e _ _ hl,
    norm_le_scale A'.toAmple p.le (by rw [e, smul_inv_smul₀ p.ne', IsAmple.axes_h]) _ _ fun a j => (hl a j).symm⟩

theorem exists_sharp (r : ℕ) [NeZero r] : ∃ (C : ℝ) (z : Fin (r + 1) → ℂ), 1 ≤ C ∧ ∑ n, z n = 1 ∧
    ∀ (i : Case r) (h : i.G), IsAmple i.A h → ∃ σ : Stability (i.𝔸.Mod i.c.R), IsSharp i.A h C z σ := by
  obtain zero | ⟨C, K, main⟩ := exists_uniform r
  · refine ⟨1, Pi.single 0 1, le_rfl, by simp, fun i h ample => ?_⟩
    obtain ⟨⟨σ : Stability (i.𝔸.Mod i.c.R), complete⟩, z⟩ := zero i
    have hl (X : i.𝔸.Mod i.c.R) := Large.isZero_iff.1 (FinPart.isZero_iff.1 (z X))
    have m X := σ.mass_zero (z X)
    have k θ X : σ.rk θ X = 0 := ((σ.rk_le_mass ..).trans (m X).le).antisymm (σ.rk_nonneg ..)
    have s (X : i.𝔸.Mod i.c.R) : size h X = 0 := by simp [size, Thick.len_coh, hl]
    exact ⟨σ, ample, le_rfl, complete, by simp [m, s], by simp [m, s], fun _ _ => .zero (z _), fun _ _ => ⟨fun _ _ _ => .zero (z _), fun _ _ _ => .zero (z _)⟩,
      fun _ => ⟨.zero (z _), .zero (z _)⟩, fun X => by simp [σ.additive.zero (z X), Large.chi, hl, altSum],
      fun _ _ _ => ⟨[], 1, one_pos, Nat.zero_le _, nofun, by simp [m, k, hl]⟩, fun _ => .zero (z _), fun _ => .zero (z _)⟩
  obtain ⟨ρ, big⟩ := exists_nat_gt (max K 0)
  obtain ⟨big, ρ0⟩ := max_lt_iff.1 big
  have v0 := speed_nonneg r (idealBound r)
  obtain ⟨T, ⟨one, fast⟩, l₁, l₂⟩ := (((Filter.eventually_ge_atTop (1 : ℝ)).and (Filter.eventually_ge_atTop (speed r (idealBound r) * (2 * ρ)))).and
    ((Filter.eventually_ge_atTop (|C| * scaleCostConstant r (ρ : ℝ)⁻¹)).and (Filter.eventually_ge_atTop (scaleCostConstant r ρ * |C|)))).exists
  refine ⟨T, _, one, sum_weights ρ0, ?_⟩
  rintro @⟨G, B, S, _, _, _, _, _, _, 𝒜, _, 𝔸, A, ⟨R⟩⟩
  change ∀ h : G, IsAmple A h → ∃ σ : Stability (𝔸.Mod R), IsSharp A h T _ σ
  intro h ample
  have fine := ample.smul (inv_pos.2 ρ0)
  obtain ⟨𝔸', A', _, e⟩ : ∃ (𝔸' : Axes 𝒜 r) (_ : Rich 𝔸'), Same 𝔸 𝔸' ∧ 𝔸'.h = (ρ : ℝ)⁻¹ • h := ⟨fine.axes, fine.rich, inferInstance, rfl⟩
  have dom {a : ℚ} {x : ℝ} (l : |(a : ℝ)| ≤ x * ρ) : Dom A (x • h) (A'.divisible.deg a) := by
    rw [Rich.deg_eq, e, smul_smul]; exact .of_abs ample.nef (by rwa [abs_mul, abs_inv, Nat.abs_cast, mul_inv_le_iff₀ ρ0])
  obtain ⟨τ, good, mass, narrow, computes⟩ : ∃ τ : Stability (A'.divisible.setting R one_pos).D, _ := main ⟨A', ⟨R⟩⟩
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
  refine ⟨_, ample, one, Shear.isComplete_comap (switch 𝔸') good.complete, fun X => ?_, fun X => ?_, up,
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

end

end FormsAsCovers.Summit.Transport.Frame
