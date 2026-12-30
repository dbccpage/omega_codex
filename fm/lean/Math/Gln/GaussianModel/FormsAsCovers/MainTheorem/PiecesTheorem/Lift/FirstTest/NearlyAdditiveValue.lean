import Gln.GaussianModel.FormsAsCovers.MainTheorem.PiecesTheorem.Lift.FirstTest.NarrowSmoothing

set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSectionVars false

noncomputable section

namespace FormsAsCovers.Summit.Prime.Lift.First

open CategoryTheory Limits RamanujanBound RamanujanBound.Axes RamanujanBound.Axes.Large FormsAsCovers.Language Transport Filter Topology Finset GenericFibreTheory.Rational Robustness.Ranks Generic ZeroObject
open Language.Thick (coh)
open Transport.Frame (irreg)
open FormsAsCovers.Shear (tw twAdd)
open Products.Rough (twisting)
open Grand.GradedComplexes (Kills)
open scoped Grand.GradedComplexes

variable {G B S : Type} [AddCommGroup G] [DecidableEq G] [Module ℝ G] [Ring B] [SetLike S B] [AddSubgroupClass S B] {𝒜 : G → S} [GradedRing 𝒜] {r a b c n μ N J : ℕ} [NeZero r]
  {𝔸 : Axes 𝒜 r} {R : Type} [Ring R] [Algebra ℚ R] [BigLength R] {A : Rich 𝔸} {h : G} {X Y Z : 𝔸.Mod R} {κ : Kind 𝒜} {C L x y w : ℝ} {U : Ruler A}

theorem dom_nat (nef : h ∈ A.nef) (l : n ≤ J) : Dom A ((J : ℝ) • h) (n • h) :=
  (Dom.of_abs (x := n) nef (by simpa only [Nat.abs_cast, Nat.cast_le] using l)).congr rfl (Nat.cast_smul_eq_nsmul ..)

theorem size_le_of {η} (nef : h ∈ A.nef) (l : ∀ g, Dom A ((r : ℝ) • h) g → Tests.Mods.row X g ≤ η) : size h X ≤ (r + 1) * η :=
  (size_eq_sum ..).trans_le ((sum_le_card_nsmul _ _ η fun _ m => l _ (dom_nat nef (mem_range_succ_iff.1 m))).trans (by simp))

theorem below_scale (nef : h ∈ A.nef) (one : 1 ≤ L) (k : Frame.Below A (L • h) C 1 X Y) : Frame.Below A h (cost r 1 * C * cost r L) 1 X Y := by
  have := cost_twist_constant_pos r 1; have := cost_twist_constant_pos r L; have := k.nonneg
  have wide := A.nef.smul_mem (zero_le_one.trans one) nef
  have d : Dom A ((1 : ℝ) • L • h) h := by rw [one_smul]; exact Dom.of_le nef (by simpa using Dom.refl nef) one
  refine ⟨one_pos, by positivity, ?_, fun s p q e => ?_⟩
  · grw [size_le wide d, (one_mul _).ge.trans k.size, size_le nef (.refl wide)]; linarith only
  grw [loss_le wide d, (one_mul _).ge.trans (k.loss s p q (mul_smul _ L h ▸ e.of_le nef (le_mul_of_one_le_right p one))), size_le nef (.refl wide), loss_le nef (.refl wide)]; linarith only

variable (κ h) in
structure IsSmoothing (b : ℕ) (F : 𝔸.Mod R → 𝔸.Mod R) : Prop where
  ext {X Y Z : 𝔸.Mod R} : IsExt X Y Z → IsExt (F X) (F Y) (F Z)
  has {X : 𝔸.Mod R} {z} : κ.loose.Has h X → Kills z (𝟙 X.obj) → κ.loose.Has h (F X) ∧ Kills (z ^ b) (𝟙 (F X).obj)

theorem AreSteps.has {P z} (s : AreSteps h c n μ P X Z) (am : IsAmple A h) (pos : 0 < μ) (x : κ.loose.Has h X) (k : Kills z (𝟙 X.obj)) (j : ℕ) :
    κ.loose.Has h ((tw 𝔸 R (j • h)).obj Z) ∧ Kills (z ^ 2 ^ n) (𝟙 ((tw 𝔸 R (j • h)).obj Z).obj) :=
  let U : Ruler A := ⟨κ, h, z, (κ.gauge h · X), cost r (0 + n * c + (j + n * c : ℕ)) * size h X, am, mul_nonneg (cost_twist_constant_pos ..).le (size_nonneg ..), fun _ m => Kind.gauge_nonneg m.1⟩
  have f := Ruler.Fit.made (U := U) (n := n) (c := c) (W := 0) (J := j) ⟨x, fun _ _ => (one_mul _).ge, (pow_one z).symm ▸ k, fun d => (irreg_le_row ..).trans ((row_le am.nef d X).trans (one_mul _).ge)⟩ s pos le_rfl
  ⟨f.has, f.kills⟩

def Ruler.Splits (U : Ruler A) (δ : ℝ) (T : Set (𝔸.Mod R)) (E : 𝔸.Mod R) : Prop := E ∈ T ∧ (∀ X ∈ T, U.κ.loose.Has U.h X ∧ Kills U.z (𝟙 X.obj)) ∧
  ∀ {y : ℕ → Form 𝒜} {d : ℕ → G} {k} (p : 𝔸.Mod R → Prop), (∀ i, (y i).g = d (i + 1) - d i) → (∀ i ≤ k, Dom A (δ • U.h) (d i)) → U.z ∣ ∏ i ∈ range k, y i →
    0 < k → (∀ i < k, ∀ X ∈ T, Kills (y i) (𝟙 X.obj) → p X) → (∀ X ∈ T, ∀ Y ∈ T, ∀ Z ∈ T, IsExt X Y Z → p X → p Z → p Y) → p E

theorem Ruler.Rating.trim {Has : ℝ → 𝔸.Mod R → ℝ → Prop} {p : ℕ → ℝ} (ρ : U.Rating b w C Has) (one : 1 ≤ b) (small : ∀ {x X}, 0 < x → U.Fit b w x X → size U.h X ≤ x * U.η → Has (C * x) X 0)
    (t : IsExt X Y Z ∨ IsExt Z Y X) (pos : 0 < x) (f : U.Fit 1 (w + J) x Y) (v : ∀ j ≤ J, Has x ((tw 𝔸 R (j • U.h)).obj Y) (p j))
    (k : ∀ E ∈ [X, Z], U.κ.loose.Has U.h E ∧ U.κ.Under U.h (x • U.ω) E ∧ Kills U.z (𝟙 E.obj)) (le : size U.h X ≤ x * U.η) :
    letI y := C * (C * (cost r J * ((1 + cost r (w + J)) * x))); U.Fit 1 (w + J) y Z ∧ ∀ j ≤ J, Has y ((tw 𝔸 R (j • U.h)).obj Z) (p j) := by
  have nef := U.ample.nef; have := cost_twist_constant_pos r J; have := cost_twist_constant_pos r (w + J); have := U.nonneg.1; have := one_pos.trans_le ρ.one_le
  have more : x ≤ (1 + cost r (w + J)) * x := le_mul_of_one_le_left pos.le (by linarith)
  have fit (E) (m : E ∈ [X, Z]) (l : ∀ g, irreg E g ≤ irreg Y g + Tests.Mods.row X g) : U.Fit 1 (w + J) ((1 + cost r (w + J)) * x) E :=
    ⟨(k E m).1, (k E m).2.1.mono pos more, (pow_one U.z).symm ▸ (k E m).2.2, fun d => by grw [l, f.irreg d, row_le nef d, le]; linarith only⟩
  have fx := fit X (by simp) fun _ => le_add_of_nonneg_of_le (Frame.irreg_nonneg ..) (irreg_le_row ..)
  have fz := fit Z (by simp) fun g => t.elim (fun t => by simpa only [(isSize_row _).shift] using (irreg_near t.rot g).1) fun t => (irreg_near t g).2
  refine ⟨fz.mono ((le_mul_of_one_le_left (by positivity) (cost_one_le_constant r J)).trans ((le_mul_of_one_le_left (by positivity) ρ.one_le).trans (le_mul_of_one_le_left (by positivity) ρ.one_le)))
    le_rfl le_rfl, fun j o => ?_⟩
  have up {E : 𝔸.Mod R} (f : U.Fit 1 (w + J) ((1 + cost r (w + J)) * x) E) :=
    (f.twist (dom_nat nef o)).mono (le_mul_of_one_le_left (by positivity) ρ.one_le) le_rfl one
  have zero := small (by positivity) ((fx.twist (dom_nat nef o)).mono le_rfl le_rfl one) (by grw [size_tw nef (dom_nat nef o), le, ← more, mul_assoc])
  have fy := up (f.mono more le_rfl le_rfl)
  have val := ρ.mono (y := C * (cost r J * ((1 + cost r (w + J)) * x))) (v j o) (by grw [← ρ.one_le, ← cost_one_le_constant r J]; simpa)
  rw [← sub_zero (p j)]
  obtain t | t := t
  exacts [(ρ.ext (t.map (tw ..)) (by positivity) (up fx) fy (up fz) val).1 zero, (ρ.ext (t.map (tw ..)) (by positivity) (up fz) fy (up fx) val).2 zero]

set_option maxHeartbeats 1600000 in
theorem exists_carry (r : ℕ) [NeZero r] (wide : r ≤ w) (one : 1 ≤ C) : ∃ b > (0 : ℕ), ∃ J : ℕ, ∃ D ≥ (1 : ℝ), ∃ δ > 0,
    ∀ {i : Frame.Case r}, (∃ (K : Type) (_ : GaussianFoundations.Laurent.OpField K) (_ : Algebra ℚ Kᵐᵒᵖ), i.c = ⟨Kᵐᵒᵖ⟩) → letI A := i.A
    ∀ {U : Ruler A} {Has : ℝ → i.𝔸.Mod i.c.R → ℝ → Prop} {X} {p : i.G → ℝ}, Rate.Moves i.𝒜 .univ → (∀ y ∈ U.κ.unit, y.g ∈ A.nef) → Dom A (δ • U.h) U.z.g →
    U.Rating b w C Has → (∀ {x X}, 0 < x → U.Fit b w x X → size U.h X ≤ x * U.η → Has (C * x) X 0) → U.Fit 1 (w + J + J) 1 X →
    (∀ j ≤ J, Has (cost r J) ((tw i.𝔸 _ (j • U.h)).obj X) (p (j • U.h))) → twisting ℝ U.h ((.X - .C 1) ^ (r + 1)) p = 0 →
    IsZero X ∨ ∃ T E, U.Splits δ T E ∧ ∀ s : List _, ∀ ε > 0, ∃ μ > (0 : ℝ), ∃ F v, IsSmoothing U.h U.κ b F ∧ U.Fit b w (D * μ) (F E) ∧ Has (D * μ) (F E) v ∧ μ * |p 0| ≤ D * |v| ∧
      (ε ≤ U.η → size U.h (F E) ≤ D * μ * U.η ∨ ∀ Y ∈ s, Y ∈ T → ∀ g, Dom A (w • U.h) g → irreg (F Y) g ≤ μ * ε) := by
  obtain zero | ⟨c, n, e, a, b, N, C₀, L, L1, smooth⟩ := exists_smoothing r (w + r)
  · exact ⟨1, one_pos, 0, 1, le_rfl, 1, one_pos, by intros; exact .inl (zero ..)⟩
  obtain ⟨C₁, z₁, inverse⟩ := exists_inverse r c n e
  obtain ⟨J, l₁, l₂⟩ := ((eventually_ge_atTop (r + n * c + e)).and (tendsto_natCast_atTop_atTop.eventually_ge_atTop (N * L))).exists
  have := cost_twist_constant_pos r 1; have := cost_twist_constant_pos r L; have cJ := cost_twist_constant_pos r J; have := cost_twist_constant_pos r (w + J + J); have C0 := one_pos.trans_le one
  obtain ⟨γ, g₁, g₂, g₃⟩ := ((eventually_ge_atTop (1 : ℝ)).and ((eventually_ge_atTop (2 * (cost r 1 * C₀ * cost r L) + 1)).and (eventually_ge_atTop (cost r 1 * (C₀ * C₀))))).exists
  let next (x : ℝ) := C * (C * (cost r J * ((1 + cost r (w + J + J)) * (γ * x))))
  obtain ⟨x, x0, eq⟩ : ∃ x > 0, next (next (cost r J)) = x := ⟨_, by positivity, rfl⟩
  obtain ⟨D, d₁, d₂, d₃⟩ := ((eventually_ge_atTop (1 : ℝ)).and ((eventually_ge_atTop C₁).and (eventually_ge_atTop ((r + 1) * ((2 * c * C) ^ n * (cost r J * x) + 1))))).exists
  refine ⟨2 ^ n, by positivity, J, D, d₁, (200 * max C₀ 1)⁻¹, by positivity, ?_⟩
  rintro @⟨G, B, S, _, _, _, _, _, _, 𝒜, _, 𝔸, A, _⟩ ⟨K, _, _, rfl⟩
  dsimp only
  intro U Has X p moves unit tiny ρ small fit val poly
  obtain ⟨σ, win, smooth⟩ := smooth (K := K) moves U.ample
  have nef := U.ample.nef; have L0 := one_pos.trans_le L1; have c0 := one_pos.trans_le win.one_le; have η0 := U.nonneg.1; have r0 := r.cast_nonneg (α := ℝ)
  rw [max_eq_left win.one_le] at tiny ⊢
  let κ : Kind 𝒜 := { U.κ with kill := {U.z} }
  have scale {δ : ℝ} {g} (p : 0 ≤ δ) (d : Dom A (δ • U.h) g) : Dom A (δ • L • U.h) g := mul_smul δ L U.h ▸ d.of_le nef (le_mul_of_one_le_right p L1)
  have narrow : κ.Small A ((2 * C₀)⁻¹ • L • U.h) := ⟨fun _ m => m ▸ scale (by positivity) (tiny.of_le nef (by gcongr; norm_num)), unit⟩
  have iff {E : 𝔸.Mod Kᵐᵒᵖ} : κ.Has (L • U.h) E ↔ U.κ.loose.Has U.h E ∧ Kills U.z (𝟙 E.obj) :=
    ⟨fun k => ⟨inv_smul_smul₀ L0.ne' U.h ▸ has_scale win.ample (inv_pos.2 L0) k.loose, kills_iff.2 (k.kill _ rfl)⟩,
      fun k => has_scale U.ample L0 ⟨k.1.1, fun _ m => m ▸ kills_iff.1 k.2, k.1.3⟩⟩
  let Rates (x) (Y : 𝔸.Mod Kᵐᵒᵖ) := U.Fit 1 (w + J + J) x Y ∧ ∀ j ≤ J, Has x ((tw 𝔸 _ (j • U.h)).obj Y) (p (j • U.h))
  have cut {x Y} (pos : 0 < x) (k : Rates x Y) : Rates (next x) (σ.hi (-(1 / 5)) Y) ∧ Rates (next x) (σ.lo (1 / 5) Y) := by
    have more : x ≤ γ * x := le_mul_of_one_le_left pos.le g₁
    have ends (θ) : ∀ E, E = σ.lo θ Y ∨ E = σ.hi θ Y → U.κ.loose.Has U.h E ∧ U.κ.Under U.h ((γ * x) • U.ω) E ∧ Kills U.z (𝟙 E.obj) := by
      have t := σ.cuts θ Y
      obtain ⟨u, v⟩ := (win.has_cut narrow t (iff.2 ⟨k.1.has, pow_one U.z ▸ k.1.kills⟩)).imp iff.1 iff.1
      have lo : U.κ.Under U.h ((2 * (cost r 1 * C₀ * cost r L) * x) • U.ω) (σ.lo θ Y) := fun δ m => by
        grw [Kind.gauge_below m nef (below_scale nef L1 (win.cut t.1 t.2.mono t.3)), k.1.under δ m]; exact (mul_assoc ..).ge
      rintro _ (rfl | rfl)
      exacts [⟨u.1, lo.mono (by positivity) (by grw [← g₂]; linarith only [pos]), u.2⟩,
        ⟨v.1, (under_le lo k.1.under fun _ m => m.le₃ t.1).mono (by positivity) (by grw [← g₂]; linarith only), v.2⟩]
    have reg (i) (m : i ∈ Icc 1 N) : irreg Y (i • L • U.h) ≤ x * U.η := k.1.irreg <| (Dom.of_abs (x := i * L) nef (by
      grw [abs_of_nonneg (by positivity), (mem_Icc.1 m).2, l₂]; linarith only [wide, r0, J.cast_nonneg (α := ℝ)])).congr rfl (by module)
    have size {E : 𝔸.Mod Kᵐᵒᵖ} (l : σ.mass E ≤ C₀ * (x * U.η)) : size U.h E ≤ γ * x * U.η := by
      grw [size_le win.ample.nef (scale zero_le_one (by simpa using Dom.refl nef)), win.le_mass, l, ← g₃]; linarith only
    have less {x} {E : 𝔸.Mod Kᵐᵒᵖ} (f : U.Fit (2 ^ n) (w + J) x E) : U.Fit (2 ^ n) w x E := f.mono le_rfl (by simp) le_rfl
    have trim {X Z} t := Ruler.Rating.trim (X := X) (Z := Z) (w := w + J) (p := (p <| · • U.h)) { ρ with ext t p x y z := ρ.ext t p (less x) (less y) (less z) } Nat.one_le_two_pow
      (small · <| less ·) t (pos.trans_le more) (k.1.mono more le_rfl le_rfl) fun j o => ρ.mono (k.2 j o) more
    exact ⟨trim (.inl (σ.isExt ..)) (fun E m => ends _ E (by simpa using m)) (size (win.lo_le fun i m => neg_le_irreg.trans (reg i m))),
      trim (.inr (σ.isExt ..)) (fun E m => ends (1 / 5) E (by simpa [or_comm] using m)) (size (win.hi_le fun i m => pos_le_irreg.trans (reg i m)))⟩
  obtain ⟨E, ⟨fit, val⟩, band⟩ : ∃ E, Rates x E ∧ σ.Between (-(1 / 5)) (1 / 5) E := ⟨_, eq ▸ (cut (by positivity) (cut cJ ⟨fit.mono (cost_one_le_constant ..) le_rfl le_rfl, val⟩).1).2,
    (σ.isExt ..).above₁ (σ.above_hi ..) (σ.above_hi ..) (by linarith only [Real.pi_pos]), σ.below_lo ..⟩
  have kills : Kills U.z (𝟙 E.obj) := pow_one U.z ▸ fit.kills
  have has := iff.2 ⟨fit.has, kills⟩
  refine .inr ⟨{Y | κ.Has (L • U.h) Y ∧ σ.Between (-(1 / 4)) (1 / 4) Y}, E, ⟨⟨has, band.above.mono (by norm_num), band.below.mono (by norm_num)⟩, fun _ m => iff.1 m.1,
    fun q deg dom dvd k0 base ext => pieces win narrow deg (fun i o => scale (by positivity) (dom i o)) k0 base
      (fun I E Q t k => ext I (k _ (by simp)) E (k _ (by simp)) Q (k _ (by simp)) t) has band (kills.of_dvd dvd)⟩, fun s ε ε0 => ?_⟩
  obtain ⟨μ, μ0, P, F, o, ext, steps, side⟩ := smooth (E :: s) ε ε0
  let v (j : ℕ) := twisting ℝ U.h P (fun g => p (g + e • U.h)) (j • U.h)
  obtain ⟨j, m, best⟩ := exists_max_image (range (r + 1)) (|v ·|) nonempty_range_add_one
  simp only [mem_range_succ_iff] at m best
  obtain ⟨f, value⟩ := ρ.made (e := 1) (J := r) (p := fun g => p (g + e • U.h)) (steps E) μ0 (mul_pos cJ x0) (mul_one _).le le_rfl (fun j l =>
    have i := (twAdd (𝔸 := 𝔸) (show e • U.h + j • U.h = (j + e) • U.h by module) E).symm
    ⟨((fit.twist (dom_nat nef (by omega))).iso i).mono le_rfl (add_le_add le_rfl (by norm_cast; omega)) le_rfl,
      add_smul j e U.h ▸ ρ.mono (ρ.iso (val _ (by omega)) i) (le_mul_of_one_le_left x0.le (cost_one_le_constant ..))⟩) j m
  have le : (2 * c * C) ^ n * (μ * (cost r J * x)) ≤ D * μ := by grw [← d₃, ← r0]; linarith only [μ.cast_nonneg (α := ℝ)]
  refine ⟨μ, by positivity, fun Y => (tw 𝔸 _ (j • U.h)).obj (F Y), μ * v j, ⟨fun t => (ext t).map _, fun k z => (steps _).has U.ample μ0 (loose_tw U.ample k _) (Tests.Mods.kills_twist_obj.2 z) j⟩,
    f.mono le le_rfl (mul_one _).le, ρ.mono value le, by grw [inverse P (steps E).mem poly best, d₂, abs_mul, Nat.abs_cast, mul_left_comm], fun l => ?_⟩
  replace side (Y) (a b g) (d : Dom A (w • U.h) g) : Robustness.Ranks.side {o}ᶜ ((tw 𝔸 _ (j • U.h)).obj (F Y)) g ≤ μ * ε :=
    le_trans (by simp [Robustness.Ranks.side]) (side Y a b _ (add_smul w r U.h ▸ d.add (dom_nat nef m)))
  obtain rfl | ne := eq_or_ne o 0
  · exact .inr fun Y a b g d => ((Products.Rough.hasSum_irreg ..).unique (hasSum_side ..)).trans_le (side Y (.tail _ a) b.2 g d)
  refine .inl ((size_le_of (η := (2 * c * C) ^ n * (μ * (cost r J * x)) * U.η + μ * U.η) nef fun g d => ?_).trans (by grw [← d₃]; linarith only))
  grw [← f.irreg (d.of_le nef wide), ← l, ← side E (.head _) ⟨band.above.mono (by norm_num), band.below.mono (by norm_num)⟩ g (d.of_le nef wide),
    ← le_hasSum (hasSum_side ..) 0 fun _ _ => Set.indicator_nonneg (fun _ _ => len_nonneg _) _]
  simp [irreg, ne.symm]

end FormsAsCovers.Summit.Prime.Lift.First
