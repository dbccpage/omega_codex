import Gln.GaussianModel.FormsAsCovers.MainTheorem.Products.NearlyRegular.HilbertPolynomial

set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSectionVars false

noncomputable section

namespace FormsAsCovers.Summit.Products.Rough

open CategoryTheory Limits QuaternionForms RamanujanBound RamanujanBound.Axes Finset Filter FormsAsCovers.Summit.Transport
open Summit.Model (dim)
open Summit.Model.Over (Kernels)
open Transport.Frame (rowsOf irreg IsSharp)
open FormsAsCovers.Shear (tw)
open Grand.Limit (Divisors IsConvex)
open Spans (Slide)

variable {P : Type} [Divisors P] {d : ℕ} {X : Summit.Model P d} {Y Y' : X.Over} {H : (convex P).Convex} {M : Y.Mod H} {a c e g h : Deg H} {δ : ℝ}
  {M' : Y.Mod H} {U Z : GradedSubmodules M} {V V' : GradedSubmodules M'} {Γ : Set (Deg H)} {κ ω : ℝ}

structure Step (f : Slide M M' e) (U Z : GradedSubmodules M) (V V' : GradedSubmodules M') (Γ : Set (Deg H)) (δ : ℝ) : Prop where
  le : U ≤ Z ∧ V ≤ V'
  maps (a : Deg H) : (U.1 a).map (f.app a (a + e)) ≤ V.1 _ ∧ (Z.1 a).map (f.app a (a + e)) ≤ V'.1 _
  coker : ∀ a ∈ Γ, ex (V'.1 (a + e)) (V.1 _ ⊔ (Z.1 a).map (f.app a _)) ≤ δ
  size : ∀ a ∈ Γ, ex (Z.1 a) (U.1 a) - ex (V'.1 (a + e)) (V.1 _) ≤ δ

theorem Step.mono {f : Slide M M' e} {Γ' ε} (s : Step f U Z V V' Γ δ) (sub : Γ' ⊆ Γ) (l : δ ≤ ε := by rfl) : Step f U Z V V' Γ' ε :=
  ⟨s.le, s.maps, fun a m => (s.coker a (sub m)).trans l, fun a m => (s.size a (sub m)).trans l⟩

theorem Matches.step [HasLengths M] [HasLengths M'] {f : M ⟶ M'.twist e} (m : Matches f U Z V V' Γ δ) (l : U ≤ Z) (k : V ≤ V') : Step (slide f) U Z V V' Γ δ := by
  refine ⟨⟨l, k⟩, fun a => (slide_app f a).symm ▸ ⟨m.left a, m.right a⟩, fun a i => (slide_app f a).symm ▸ m.coker a i, fun a i => sub_le_iff_le_add'.2 ?_⟩
  exact (ex_triangle ..).trans (add_le_add ((Rk.real_self_inf ..).trans_le ((ex_map ..).ge.trans (ex_mono (m.right a) le_rfl))) (m.ker a i))

theorem Step.of_hom (f : M ⟶ M') (l : U ≤ Z ∧ V ≤ V') (m : GradedSubmodules.map f U ≤ V ∧ GradedSubmodules.map f Z ≤ V')
    (k : ∀ a ∈ Γ, ex (V'.1 a) (V.1 a ⊔ (Z.1 a).map (f.app a).hom) ≤ δ ∧ ex (Z.1 a) (U.1 a) - ex (V'.1 a) (V.1 a) ≤ δ) : Step (.ofHom f) U Z V V' Γ δ := by
  refine ⟨l, fun a => ?_, fun a i => ?_, fun a i => by rw [add_zero]; exact (k a i).2⟩ <;> rw [add_zero, Slide.ofHom_app]
  exacts [⟨m.1 a, m.2 a⟩, (k a i).1]

theorem Step.abs_le [HasLengths M] [HasLengths M'] {f : Slide M M' e} (s : Step f U Z V V' Γ δ) (m : a ∈ Γ) (k : a + e = c) :
    |dm (V'.1 c) - dm (V.1 c) - (dm (Z.1 a) - dm (U.1 a))| ≤ δ := by
  subst k
  rw [← ex_of_le (s.le.1 a), ← ex_of_le (s.le.2 _)]
  exact abs_sub_le_iff.2 ⟨sub_le_iff_le_add.2 ((ex_triangle ..).trans (add_le_add (s.coker a m)
    ((Rk.real_self_sup ..).trans_le ((ex_mono le_rfl (s.maps a).1).trans (ex_map_le ..))))), s.size a m⟩

variable [NeZero d]

def origin (d : ℕ) [NeZero d] (h c : Deg H) : Deg H := (constants d).o • h + (c - h)

def centred (h c : Deg H) (Z : GradedSubmodules M) : Deg H → ℝ := shift (origin d h c) (hilbert h c Z)

theorem centred_eq (am : IsAmple (Y.all.rich H) h) (s : IsSheaf M) (p : IsConvex (c - h).1) (Z : GradedSubmodules M) :
    centred h c Z = ((tw _ _ ((constants d).o • h)).obj (span am (s.toSheaf.twist _ p) (twist Z _)).T.A).obj.chi := by
  ext a; rw [centred, hilbert_eq am s p, chi_twist, shift_apply, shift_apply, shift_apply, show a + origin d h c + (h - c) = a + (constants d).o • h by rw [origin]; module]

structure IsBase (M : Y.Mod H) (h c : Deg H) (κ ω : ℝ) : Prop where
  sheaf : IsSheaf M
  first : IsConvex (c - h).1
  mem : κ ∈ Set.Ioc 0 1
  tame : IsTame h κ ω ((tw _ _ ((constants d).o • h)).obj (sheaf.toSheaf.twist _ first).cx)

theorem IsBase.mono {ω'} (b : IsBase M h c κ ω) (l : ω ≤ ω') : IsBase M h c κ ω' := ⟨b.1, b.2, b.3, b.4.mono l⟩

variable (d) in
theorem exists_base {K : ℝ} (one : 1 ≤ K) : ∃ C ≥ 0, ∀ {P : Type} [Divisors P] {X : Summit.Model P d} {Y : X.Over} {H} {M : Y.Mod H} {h k c : Deg H} {κ ω}, IsSlim M k κ ω →
    IsAmple (Y.all.rich H) k → IsConvex h.1 → IsConvex (c - h).1 → IsConvex (K • k - c).1 → IsBase M h c κ (C * ω) := by
  obtain ⟨B, B0, tame⟩ := exists_tame d one
  obtain ⟨C, C0, change⟩ := exists_change d (K := (constants d).o + 1) (by simp)
  refine ⟨C * B, by positivity, fun {P _ X Y H M h k c κ ω} s am nef p q => ⟨s.1, p, s.mem, ?_⟩⟩
  rw [mul_assoc]
  exact (change (Y := Y) s.mem nef nef (convex_of (convex_nsmul nef (constants d).o)) ((Dom.of_abs (x := (constants d).o) (y := (constants d).o + 1) nef (by simp)).congr rfl (by module))
    (tame (E := s.toSheaf) p s am nef (convex_add p q) (convex_add q nef))).2

abbrev IsBase.span (b : IsBase M h c κ ω) (am : IsAmple (Y.all.rich H) h) (Z : GradedSubmodules M) := Rough.span am (b.1.toSheaf.twist _ b.2) (twist Z _)

set_option maxHeartbeats 1000000 in
theorem IsBase.piece (b : IsBase M h c κ ω) (am : IsAmple (Y.all.rich H) h) {W} (t : IsExt (b.span am U).T.A (b.span am Z).T.A W) (band : Robustness.Ranks.Band (frame am) W) :
    letI V := (tw _ _ ((constants d).o • h)).obj W
    IsPiece (sharp am) ∅ h (constants d).C₀ V ∧ IsTame h κ (4 * |Transport.Frame.cutCostErrorConstant d (constants d).C₀| * ω) V ∧ centred h c Z - centred h c U = V.obj.chi := by
  let τ := tw (Y.all.axes H) Y.Cᵐᵒᵖ ((constants d).o • h)
  have fine := isFine_twist_of_two_le am (D := ∅) (b.1.toSheaf.twist _ b.2) nofun (constants d).two; have := Real.pi_gt_three
  refine ⟨isPiece_of (isSharp_sharp am) areSmall_empty fine ⟨.quot (isPart_span (b.span am Z) ((isSharp_sharp am).narrow fine.1).1).1 (t.map τ)
    (Slicing.below.mono (σ := (sharp am).toSlicing) (b.span am U).T.below (by linarith only [this])), Slicing.above.mono (σ := (sharp am).toSlicing) band.1 (by linarith only [this]),
    Slicing.below.mono (σ := (sharp am).toSlicing) band.2 (by linarith only [this])⟩,
    ((isTame_span am (b.span am U) b.tame).of_le (isTame_span am (b.span am Z) b.tame) fun _ s => s.le₃ (t.map τ)).mono (by linarith only), ?_⟩
  rw [centred_eq am b.1 b.2, centred_eq am b.1 b.2]; exact funext fun a => sub_eq_of_eq_add' (additive_chi a (t.map τ))

set_option maxHeartbeats 4000000 in
variable (d) in
theorem exists_long (K : ℝ) : ∀ᶠ N : ℕ in atTop, ∃ C ≥ 0, ∀ {P : Type} [Divisors P] {X : Summit.Model P d} {Y : X.Over} {H} {M' : Y.Mod H} {h c' : Deg H} {κ ω}, X.IsBig H →
    IsAmple (Y.all.rich H) h → IsBase M' h c' κ ω → ∃ φ : GradedSubmodules M' → ℝ, (∀ {V δ}, IsNear (GradedSubmodules.mod V) h (ray h c' N) δ → |φ V| ≤ C * δ) ∧
    ∀ {M : Y.Mod H} {c e} {f : Slide M M' e} {U Z V V' δ}, c + e = c' → IsBase M h c κ ω → IsNear (GradedSubmodules.mod U) h (ray h c N) δ → IsNear (GradedSubmodules.mod Z) h (ray h c N) δ →
      Step f U Z V V' (ray h c N) δ → IsSmall Y.flat ∅ h K κ (C * δ + (φ V' - φ V)) (C * ω) (centred h c' V' - centred h c' V - (centred h c Z - centred h c U)) := by
  obtain ⟨n, D, D0, near⟩ := exists_rounding d
  obtain ⟨B, B0, cones⟩ := exists_cones d K (constants d).one.1 (constants d).sum (constants d).all
  obtain ⟨u, deg, q, eq⟩ := Transport.Frame.exists_quot d (p := 1) (by simp) (∑ j, ((constants d).z j).re • .X ^ (j.1 + (constants d).o))
  obtain ⟨S, S0, hS⟩ : ∃ S ≥ 0, ∑ j ∈ range (d + 1), |u.coeff j| = S := ⟨_, sum_nonneg fun _ _ => abs_nonneg _, rfl⟩
  have one := zero_le_one.trans (constants d).one.1; have two := zero_le_one.trans (constants d).one.2
  have weigh {x : ℕ → ℝ} {δ} (l : ∀ j ≤ d, |x j| ≤ δ) : |∑ j ∈ range (d + 1), u.coeff j * x j| ≤ S * δ := by
    grw [abs_sum_le_sum_abs, ← hS, sum_mul]; exact sum_le_sum fun j m => by grw [abs_mul, l j (mem_range_succ_iff.1 m)]
  obtain ⟨C, C0, l₁, l₂⟩ := ((eventually_ge_atTop (0 : ℝ)).and ((eventually_ge_atTop (B * (constants d).C₀ * (50 * (S * (2 * D + 1)) + 10 ^ 17 * (D + (constants d).C * (1 + D))))).and
    (eventually_ge_atTop (B * (8 * |Transport.Frame.cutCostErrorConstant d (constants d).C₀|))))).exists
  filter_upwards [eventually_ge_atTop (d + 1 + n + (constants d).b)] with N long
  refine ⟨C, C0, fun {P _ X Y H M' h c' κ ω} big am base => ?_⟩
  have on {c : Deg H} {j N : ℕ} (l : j < N) : j • h + (c - h) ∈ ray h c N := ⟨j - 1, abs_le.2 (by omega), by module⟩
  have rows {M : Y.Mod H} {c Z δ} (b : IsBase M h c κ ω) (r : IsNear (GradedSubmodules.mod Z) h (ray h c N) δ) (j : ℕ) (l : j ≤ d) :
      |hilbert h c Z (j • h + (c - h)) - dm (Z.1 (j • h + (c - h)))| ≤ D * δ := (near am b.1 b.2 (r.mono ray_mono)).2.2 _ (convex_of (convex_nsmul am.cv j))
    (convex_of (convex_smul am.cv (t := d + 2 - j) (sub_nonneg.2 (by norm_cast; omega)))) (r.mono (ray_trans (on (Nat.lt_succ_of_le l))))
  have proj := proj_eq (isSharp_sharp am) deg eq
  let z {M : Y.Mod H} {c} (b : IsBase M h c κ ω) (Z : GradedSubmodules M) := b.span am Z
  refine ⟨fun V => -(B * (constants d).C₀ * (50 * ∑ j ∈ range (d + 1), u.coeff j * (hilbert h c' V (j • h + (c' - h)) - dm (V.1 (j • h + (c' - h)))) +
    10 ^ 17 * (constants d).C * (z base V).escape ((constants d).b • h))), fun {V δ} r => ?_, fun {M c e f U Z V V' δ} eq b left right step => ?_⟩
  · have := base.1.lengths; have := r.nonneg am
    have l : |(z base V).escape ((constants d).b • h)| ≤ D * δ := (abs_of_nonneg (ex_nonneg ..)).trans_le (near am base.1 base.2 (r.mono ray_mono)).2.1
    grw [abs_neg, abs_mul, abs_add_le, abs_mul 50, abs_mul (10 ^ 17 * _), weigh (rows base r), l, abs_of_nonneg (by positivity), abs_of_nonneg (by positivity),
      abs_of_nonneg (by positivity), ← l₁, ← sub_nonneg]
    ring_nf; positivity
  have := base.1.lengths; have := b.1.lengths; have δ0 := left.nonneg am
  have row (a) : a + (c - h) + e = a + (c' - h) := by rw [← eq]; module
  let g : (b.1.toSheaf.twist _ b.2).M ⟶ (base.1.toSheaf.twist _ base.2).M :=
    ⟨fun a => ModuleCat.ofHom (f.app (a + (c - h)) (a + (c' - h))), fun a b x => ModuleCat.hom_ext (LinearMap.ext (f.comm (row a) (row b) x))⟩
  obtain ⟨W, W', T, t₁, t₂, t, b₁, b₂, mass⟩ := exists_step' ((constants d).window (isSharp_sharp am)) (z b U) (z b Z) (z base V) (z base V') g
    ((base.1.toSheaf.twist _ base.2).regular _ (convex_nsmul am.cv _)) (fun _ => step.le.1 _) (fun _ => step.le.2 _)
    (fun a => by have := (step.maps (a + (c - h))).1; rwa [row] at this) fun a => by have := (step.maps (a + (c - h))).2; rwa [row] at this
  let τ := tw (Y.all.axes H) Y.Cᵐᵒᵖ ((constants d).o • h)
  obtain ⟨p₁, s₁, e₁⟩ := b.piece am t₁ b₁
  obtain ⟨p₂, s₂, e₂⟩ := base.piece am t₂ b₂
  have chi : centred h c' V' - centred h c' V - (centred h c Z - centred h c U) = (τ.obj T).obj.chi := by
    rw [e₁, e₂]; exact funext fun a => sub_eq_of_eq_add' (additive_chi a (t.map τ))
  rw [chi]
  refine (cones (Y := Y) big areSmall_empty (isSharp_sharp am) b.mem (t.map τ) p₁ p₂ (s₁.of_le s₂ fun _ s => s.le₃ (t.map τ))).mono ?_ (by have := b.tame.nonneg; grw [← l₂]; linarith only)
  have value (a) : T.obj.chi a = hilbert h c' V' (a + (c' - h)) - hilbert h c' V (a + (c' - h)) - (hilbert h c Z (a + (c - h)) - hilbert h c U (a + (c - h))) := by
    simpa only [centred, origin, τ, chi_twist, shift_apply, Pi.sub_apply, ← add_assoc, sub_add_cancel] using congrFun chi.symm (a - (constants d).o • h)
  have low := weigh (x := fun j => T.obj.chi (j • h) - ((hilbert h c' V' (j • h + (c' - h)) - dm (V'.1 (j • h + (c' - h)))) -
      (hilbert h c' V (j • h + (c' - h)) - dm (V.1 (j • h + (c' - h)))))) (δ := (2 * D + 1) * δ) fun j l => by
    have x := abs_le.1 (rows b left j l); have y := abs_le.1 (rows b right j l); have w := abs_le.1 (step.abs_le (on (j := j) (by omega)) (row _))
    rw [value, abs_le]; constructor <;> linarith only [x, y, w]
  simp only [mul_sub (u.coeff _) (T.obj.chi _), mul_sub (u.coeff _) (_ - _), sum_sub_distrib, ← proj] at low
  have coker := step.coker _ (on (j := (constants d).b) (by omega))
  rw [row] at coker
  have last {s m p x y l k e v v' : ℝ} (h₁ : s ≤ (constants d).C₀ * m) (h₂ : m ≤ -(50 * p) + 10 ^ 17 * (l + (constants d).C * (k + e + v - v')))
      (h₃ : |p - (y - x)| ≤ S * ((2 * D + 1) * δ)) (h₄ : l ≤ D * δ) (h₅ : k ≤ δ) (h₆ : e ≤ D * δ) :
      B * s ≤ C * δ + (-(B * (constants d).C₀ * (50 * y + 10 ^ 17 * (constants d).C * v')) - -(B * (constants d).C₀ * (50 * x + 10 ^ 17 * (constants d).C * v))) := by
    clear * - h₁ h₂ h₃ h₄ h₅ h₆ l₁ δ0 B0 one two
    grw [h₁, h₂, h₄, h₅, h₆, ← l₁]; linarith only [mul_le_mul_of_nonneg_left (abs_le.1 h₃).1 (mul_nonneg B0 one)]
  exact last (by rw [Stability.mass_comap]; exact (isSharp_sharp am).le_mass _) mass low (near am b.1 b.2 (left.mono ray_mono)).1 coker (near am b.1 b.2 (right.mono ray_mono)).2.1

end FormsAsCovers.Summit.Products.Rough
