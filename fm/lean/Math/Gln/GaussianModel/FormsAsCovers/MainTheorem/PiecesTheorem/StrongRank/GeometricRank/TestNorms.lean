import Gln.GaussianModel.FormsAsCovers.MainTheorem.FarBound.TorsionSheavesShort.BoundTransfer
import Gln.GaussianModel.FormsAsCovers.MainTheorem.Robustness.GoodTest.UniformDepth
import Gln.GaussianModel.FormsAsCovers.MainTheorem.Robustness.QuotientComparison.TestFunctional.DirectImageCommutes
import Gln.GaussianModel.FormsAsCovers.MainTheorem.Products.NearlyRegular.Defs
import Gln.GaussianModel.FormsAsCovers.MainTheorem.Fibres.FarTests.DirectImage

set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace FormsAsCovers.Summit.Prime.Strong
open Filter Topology Transport RamanujanBound Robustness.ExactTestTheory
open Grand.Limit (Divisors IsConvex)
open FormsAsCovers.Shear (tw)
open Fibres (derive hilbertTest polars)
open Products.Rough (shift)
open Robustness (theoryOf)
open Robustness.Hodge (thinOf gaugeOf)
open Robustness.Link (Proper)

variable {P P₀ I : Type} [Divisors P] [Divisors P₀] {d d₀ : ℕ} [NeZero d] [NeZero d₀] {X : Summit.Model P d} {X₀ : Summit.Model P₀ d₀} {Y : X.Over} {A H : (convex P).Convex}
  {H₀ : (convex P₀).Convex} {ξ : Tests.Poly P} {R : Type} [Ring R] [BigLength R] {l : Filter I}

omit [NeZero d] in
theorem chi_tw (g) (E : (Y.all.axes H).Mod R) : ((tw _ R g).obj E).obj.chi = shift g E.obj.chi := funext (Frame.chi_shift E g)

theorem shift_shift (a b : Deg H) (F) : shift a (shift b F) = shift (a + b) F := funext fun _ => congrArg F (add_assoc ..)

theorem translate_single (g : Deg H) (c : ℝ) : Fibres.translate H (.single g c) = c • shift g := by ext; simp [Fibres.translate, shift, add_comm]

theorem derive_shift (n ξ) (g : Deg H) (F) : derive H n ξ (shift g F) = shift g (derive H n ξ F) := by
  rw [← one_smul ℝ (shift g), ← translate_single]
  exact LinearMap.congr_fun ((Commute.all ..).map (Fibres.translate H)).eq F

def Stretches (ξ : Tests.Poly P) (A : (convex P).Convex) (ξ' : Tests.Poly P) (A' : (convex P).Convex) : Prop := ∃ s > (0 : ℝ), ξ' = ξ.rename (s • ·) ∧ A'.1 = s • A.1

theorem stretches_self : Stretches ξ A ξ A := ⟨1, one_pos, by simpa only [one_smul] using! (MvPolynomial.rename_id_apply ξ).symm, (one_smul ..).symm⟩

theorem Stretches.vars {ξ' A'} (k : Stretches ξ A ξ' A') (vars : ∀ u ∈ ξ.vars, u ∈ Deg A) : ∀ u ∈ ξ'.vars, u ∈ Deg A' := fun _ m => by
  obtain ⟨s, pos, rfl, eq⟩ := k
  obtain ⟨u, i, rfl⟩ := MvPolynomial.mem_vars_rename _ _ m
  exact Submodule.smul_mem _ s (Fibres.deg_le (((Deg A').smul_mem_iff pos.ne').1 (eq ▸ ((convex P).polar A').2)) (vars u i))

open Fibres in
theorem derive_stretch (π : Deg A →ₗ[ℝ] Deg H) {s : ℝ} (eq : ∀ g, (π g).1 = s • g.1) (C) (m : ∀ u ∈ ξ.vars, u ∈ Deg A) (F) :
    derive A C ξ (F ∘ π) = derive H C (ξ.rename (s • ·)) F ∘ π := by
  let φ := AddMonoidAlgebra.mapDomainAlgHom ℝ ℝ π.toAddMonoidHom
  have one (x) : Fibres.translate A x (F ∘ π) = Fibres.translate H (φ x) F ∘ π := by
    induction x using AddMonoidAlgebra.induction_linear with
    | zero => simp
    | add _ _ a b => simp only [map_add, LinearMap.add_apply, a, b]; rfl
    | single g c => ext; simp [Fibres.translate, φ]
  refine (one _).trans (congrArg (Fibres.translate H · F ∘ π) ?_)
  change φ (MvPolynomial.aeval _ ξ) = MvPolynomial.aeval _ (MvPolynomial.rename _ ξ)
  rw [MvPolynomial.comp_aeval_apply, MvPolynomial.aeval_rename]
  refine MvPolynomial.eval₂Hom_congr' rfl (fun u i _ => (Polynomial.aeval_algHom_apply ..).symm.trans (congrArg (Polynomial.aeval · _) ?_)) rfl
  have a := neg_mem (m u i); have same := (eq ⟨_, a⟩).trans (smul_neg s u)
  have b : -(s • u) ∈ Deg H := Set.mem_of_eq_of_mem same.symm (π _).2
  rw [difference, difference, dite_eq_left a, dite_eq_left b, ← show π ⟨_, a⟩ = ⟨_, b⟩ from Subtype.ext same, map_sub, map_one]; simp [φ]

theorem exists_shifts (n) (vars : ∀ u ∈ ξ.vars, u ∈ Deg A) : ∃ w : Deg A →₀ ℝ, ∀ {H} (π : Deg A →ₗ[ℝ] Deg H) {s : ℝ}, (∀ g, (π g).1 = s • g.1) → ∀ F,
    derive H n (ξ.rename (s • ·)) F = ∑ g ∈ w.support, w g • shift (π g) F := by
  have key (x : AddMonoidAlgebra ℝ (Deg A)) : ∃ w : Deg A →₀ ℝ, ∀ F, Fibres.translate A x F 0 = Finsupp.linearCombination ℝ F w := by
    induction x using AddMonoidAlgebra.induction_linear with
    | zero => exact ⟨0, by simp⟩
    | add _ _ a b => obtain ⟨⟨u, a⟩, v, b⟩ := And.intro a b; exact ⟨u + v, by simp [a, b]⟩
    | single g c => exact ⟨.single g c, by simp [translate_single, shift]⟩
  refine (key _).imp fun w (eq : ∀ F, derive A n ξ F 0 = _) H π s same F => funext fun x => ?_
  have := congrFun (derive_stretch π same n vars (shift x F)) 0
  rw [eq, derive_shift] at this
  simpa [shift, Finsupp.linearCombination_apply, Finsupp.sum, add_comm] using this.symm

abbrev twisted (n : ℕ) (ξ : Tests.Poly P) (g : Deg H) (t : Test H) : Test H := t ∘ₗ derive H n ξ ∘ₗ shift g

omit [NeZero d] in
variable (X) in
theorem exists_twisted (n) (vars : ∀ u ∈ ξ.vars, u ∈ Deg A) (K : ℝ) : ∃ J ≥ (0 : ℝ), ∃ C > 0, ∀ ⦃ξ' A'⦄, Stretches ξ A ξ' A' →
    ∀ {H} {p g : Deg H} {t F a}, IsConvex (p.1 - A'.1) → Dom (X.self.all.rich H) (K • p) g →
    (∀ g, Dom (X.self.all.rich H) (J • p) g → |t (shift g F)| ≤ a) → |twisted n ξ' g t F| ≤ C * a := by
  obtain ⟨w, eq⟩ := exists_shifts n vars
  obtain ⟨J, J0, dom⟩ := ((eventually_ge_atTop 0).and (w.support.eventually_all.2 fun g _ => (IsAmple.polar (A := X.self.all.rich A)).eventually g)).exists
  refine ⟨J + |K|, by positivity, ∑ g ∈ w.support, |w g| + 1, by positivity, fun ξ' A' like {H p g t F a} above small k => ?_⟩
  obtain ⟨s, s0, rfl, eA⟩ := like
  have nef : IsConvex p.1 := (above.add A'.2).congr fun _ => sub_add_cancel ..
  have a0 := (abs_nonneg _).trans (k g (small.of_le nef (by linarith [le_abs_self K])))
  have mem : A.1 ∈ Deg H := ((Deg H).smul_mem_iff s0.ne').1 (eA ▸ Fibres.deg_le (H := ⟨_, nef⟩) p.2 ⟨1, by simpa only [one_smul] using ⟨nef.add A'.2, above⟩⟩)
  rw [twisted, LinearMap.comp_apply, LinearMap.comp_apply, eq (s • Submodule.inclusion (Fibres.deg_le mem)) fun _ => rfl, map_sum, add_one_mul, Finset.sum_mul]
  refine (Finset.abs_sum_le_sum_abs ..).trans (le_add_of_le_of_nonneg (Finset.sum_le_sum fun x m => ?_) a0)
  rw [map_smul, shift_shift, smul_eq_mul, abs_mul]
  have more := (eA ▸ above).const_mul J0
  have first : Dom (X.self.all.rich H) (J • p) ((s • Submodule.inclusion (Fibres.deg_le mem)) x) :=
    ⟨(more.add (IsConvex.const_mul (dom x m).1 s0.le)).congr fun q => show J * (p.1 q - s * A.1 q) + s * (J * A.1 q + x.1 q) = J * p.1 q + s * x.1 q by ring,
      (more.add (IsConvex.const_mul (dom x m).2 s0.le)).congr fun q => show J * (p.1 q - s * A.1 q) + s * (J * A.1 q - x.1 q) = J * p.1 q - s * x.1 q by ring⟩
  exact mul_le_mul_of_nonneg_left (k _ (add_smul J |K| p ▸ first.add (small.of_le nef (le_abs_self K)))) (abs_nonneg _)

omit [NeZero d] in
theorem has_twist [Algebra ℚ R] {B : Type} [Ring B] {F : Tests.Filtration (convex P) d B} [F.IsWhole] [NeZero d] {κ : Robustness.Ranks.Kind (F.deg H)} {p} {E : (F.axes H).Mod R}
    (am : IsAmple (F.rich H) p) (k : κ.Has p E) (g) : κ.Has p ((tw _ R g).obj E) :=
  have loose := Generic.loose_tw am k.loose g
  ⟨loose.thick, fun _ m => Generic.kills_iff.1 (Tests.Mods.kills_twist_obj.2 (Generic.kills_iff.2 (k.kill _ m))), loose.unit⟩

theorem thick_any {p} {E : (Y.all.axes H).Mod R} (am : IsAmple (Y.all.rich H) p) (k : Tendsto (thinOf p · E) (𝓝[>] 0) (𝓝 0)) (q) : Tendsto (thinOf q · E) (𝓝[>] 0) (𝓝 0) := by
  refine (Far.Line.NarrowSectionsNearlyInvertibleOn.of_tendsto am ?_ (fun g n => ?_) k).tendsto_thin ..
  · rintro _ ⟨g, s, m, u, rfl⟩ _ ⟨g', s', m', u', rfl⟩
    exact ⟨g + g', _, Y.all.mul m m', u.mul u', Tests.Filtration.of_mul m m' rfl⟩
  obtain ⟨z, m, u⟩ := Y.exists_central (U := g.1) n
  exact ⟨_, ⟨g, _, m, u, rfl⟩, Tests.Filtration.of_mem ..⟩

theorem belongs_complex [Algebra ℚ R] {ρ} {Y₀ : X₀.Over} (e : Proper Y₀ Y ρ) (dom : H₀.1 ∘ ρ ∈ Deg H) {D₀ D} {E : (Y.all.axes H).Mod R} (k : Belongs D E) (sub : ∀ z ∈ D₀, 0 ≤ z ∧ z ∘ ρ ∈ D) :
    Belongs D₀ (e.cx dom E) := by
  have thick := thick_any .polar k.thick (e.deg dom ((convex P₀).polar H₀))
  refine ⟨squeeze_zero (fun _ => thin_nonneg ..) (fun _ => e.thinOf_directImage_le dom E H₀.2) (by simpa only [mul_zero] using thick.const_mul ((d₀ + 1) * cost d d₀)), ?_, nofun⟩
  rintro _ ⟨z, m, rfl⟩
  exact Generic.kills_iff.1 (e.kills_directImage dom (sub _ m).1 (Generic.kills_iff.2 (k.kill _ ⟨_, (sub _ m).2, rfl⟩)))

variable (X X₀) in
set_option maxHeartbeats 800000 in
theorem exists_linear (n) (vars : ∀ u ∈ ξ.vars, u ∈ Deg A) (K : ℝ) : ∃ C > 0, ∀ ⦃ξ' A'⦄, Stretches ξ A ξ' A' →
    ∀ {ρ} (f : X₀.Hom X (· ∘ ρ)) {H₀ H} (dom : H₀.1 ∘ ρ ∈ Deg H) {q : ℕ → Deg H₀} {p g : ℕ → Deg H} {t₀ D₀ D a}
    {t : ℕ → Test H}, IsLinear X₀ atTop q D₀ t₀ a → 0 ≤ a →
    (∀ i {R : Type} [Ring R] [Algebra ℚ R] [BigLength R] (E : (X.self.all.axes H).Mod R), t₀ i (E.obj.chi ∘ f.isPull.deg dom) = t i E.obj.chi) → (∀ i, IsConvex (q i).1) →
    (∀ i, IsConvex ((p i).1 - (q i).1 ∘ ρ) ∧ IsConvex ((p i).1 - A'.1) ∧ Dom (X.self.all.rich H) (K • p i) (g i)) → (∀ i, ∀ z ∈ D₀ i, 0 ≤ z ∧ z ∘ ρ ∈ D i) →
      IsLinear X atTop p D (fun i => twisted n ξ' (g i) (t i)) (C * a) := by
  obtain ⟨J, J0, C, C0, le⟩ := exists_twisted X n vars K
  have := cost_twist_constant_pos d J; have := cost_twist_constant_pos d 1; have := cost_twist_constant_pos d d₀; have := Proper.price_directImageConstant_pos (d := d₀) (d' := d)
  refine ⟨C * ((d₀ + 1) * cost d d₀ * (cost d 1 * (cost d J * cost d J))), by positivity, fun ξ' A' like {ρ} f H₀ H dom q p g t₀ D₀ D a t ⟨B, B0, k⟩ a0 same cq each kills =>
    ⟨C * B * Proper.price d₀ d * cost d J, by positivity, fun θ o => (k θ o).mono fun i k R _ _ _ E has => ?_⟩⟩
  have nef : IsConvex (p i).1 := ((each i).2.1.add A'.2).congr fun _ => sub_add_cancel ..
  have less : Dom (X.self.all.rich H) (p i) ((Proper.ground f X.self).deg dom (q i)) := (Dom.refl (f.isPull.convex (cq i))).mono (each i).1
  refine (le like (a := a * ((d₀ + 1) * cost d d₀ * (cost d 1 * (cost d J * (cost d J * size (p i) E)))) + B * (Proper.price d₀ d *
    (cost d J * thinOf (p i) θ E + θ * (cost d J * size (p i) E)))) (each i).2.1 (each i).2.2 fun x small => ?_).trans_eq (by unfold gaugeOf; ring)
  replace k := k (belongs_complex (Proper.ground f X.self) dom (has_twist .polar (has_twist .polar has x) 0) (kills i))
  rw [← chi_tw, ← same]
  refine le_of_eq_of_le (congrArg (|t₀ i ·|) (funext fun a => ?_)) (k.trans (add_le_add (mul_le_mul_of_nonneg_left ?_ a0) (mul_le_mul_of_nonneg_left
    ((Proper.gauge_directImage_le _ dom (cq i) nef less (.zero nef) ⟨o.1.le, o.2⟩).trans ?_) B0)))
  · rw [Proper.eulerChar_directImage, Frame.chi_shift _ 0, add_zero]; rfl
  · grw [Proper.size_directImage_le _ dom _ (cq i), Transport.size_le (K := 1) nef ((one_smul ℝ (p i)).symm ▸ less), size_tw (A := X.self.all.rich H) (K := J) nef (.zero small.nef), size_tw nef small E]
  have := o.1; gcongr; exacts [thin_tw nef small _ _ E, size_tw nef small E]

variable (X X₀) in
set_option maxHeartbeats 800000 in
theorem exists_pushed (n) (vars : ∀ u ∈ ξ.vars, u ∈ Deg A) (K : ℝ) : ∃ c > (0 : ℝ), ∃ C > 0, ∀ ⦃ξ' A'⦄, Stretches ξ A ξ' A' →
    ∀ {pull} (f : X₀.Hom X pull) {H₀ H} (dom : pull H₀.1 ∈ Deg H) {q : ℕ → Deg H₀} {p g : ℕ → Deg H}
    {t₀ : ℕ → Test H₀} {t : ℕ → Test H} {D₀ D a}, Deep X₀ atTop (H := fun _ => H₀) t₀ D₀ q a → 0 ≤ a → X.IsBig H →
    (∀ i {Y : X.Over} (E : Y.Cx H), t₀ i (E.obj.chi ∘ f.isPull.deg dom) = t i E.obj.chi) → (∀ i, IsAmple (X₀.self.all.rich H₀) (q i) ∧ IsAmple (X.self.all.rich H) (p i)) →
    (∀ i, IsConvex ((p i).1 - pull (q i)) ∧ IsConvex ((p i).1 - A'.1) ∧ Dom (X.self.all.rich H) (K • p i) (g i)) → (∀ i, (∀ z ∈ D₀ i, pull z ∈ D i) ∧ AreSmall X.self (D i) (c⁻¹ • p i)) →
      Deep X atTop (H := fun _ => H) (fun i => twisted n ξ' (g i) (t i)) D p (C * a) := by
  obtain ⟨J, J0, C, C0, le⟩ := exists_twisted X n vars K
  obtain ⟨c, frames⟩ := exists_frames (d := d) (1 + J)
  have := cost_twist_constant_pos d J; have := cost_twist_constant_pos d 1; have := cost_twist_constant_pos d d₀; have := cost_twist_constant_pos d (1 + J); have c0 := one_pos.trans_le frames.1
  refine ⟨c, c0, c * cost d (1 + J) * (C * ((d₀ + 1) * cost d d₀ * (cost d J * cost d 1))), by positivity, fun ξ' A' like {pull} f H₀ H dom q p g t₀ t D₀ D a deep a0 big same am each kills => ?_⟩
  rw [mul_assoc]
  refine Far.Short.deep_shorter (Far.Short.deep_of_weight (.of_forall fun i => Divisors.smul_mem (by positivity) (am i).2.nef) (by positivity) fun ω lim ε pos => ?_)
    (by linarith only [J0]) frames (fun _ => big) (am · |>.2) (kills · |>.2) (by positivity)
  replace lim : Tendsto ((1 + cost d 1) * ω ·) (𝓝[>] 0) (𝓝 0) := by simpa using lim.const_mul (1 + cost d 1)
  filter_upwards [Far.Short.le_of_deep (ε := ε / (C * ((d₀ + 1) * cost d d₀ * (cost d J * cost d 1)))) deep (Far.Short.tendsto_pushed (d := d₀) (d' := d) lim) (by positivity)]
    with i k Y E m m0 fine mod
  have nef : IsConvex (p i).1 := (am i).2.nef
  have less : Dom (Y.all.rich H) ((1 : ℝ) • (1 + J) • p i) (p i) := (Dom.refl nef).mono ((nef.const_mul J0).congr fun _ => by dsimp; ring)
  refine (le like (a := (a + ε / (C * ((d₀ + 1) * cost d d₀ * (cost d J * cost d 1)))) * ((d₀ + 1) * cost d d₀ * (cost d J * (cost d 1 * m)))) (each i).2.1 (each i).2.2 fun x small => ?_).trans_eq
    (by field_simp)
  replace small : Dom (Y.all.rich H) (J • p i) x := ⟨small.1, small.2⟩
  have good : IsFine (D i) (p i + J • p i) E := by rwa [add_smul, one_smul] at fine
  obtain ⟨F, chi, plain, -, bound⟩ := Far.Short.exists_image (m := cost d J * (cost d 1 * m)) (good.twisted small) ⟨by grw [size_tw nef small E, Transport.size_le
      (Divisors.smul_mem (by positivity) nef) less E, mod.size], fun θ o => by
    have thin := thin_le_thinAt (Y := Y) (E := E) (h := (1 + J) • p i) (g := θ • p i) (x := θ) (Divisors.smul_mem (by positivity) nef) (nef.const_mul o.1.le)
      ((nef.const_mul (mul_nonneg o.1.le J0)).congr fun _ => by dsimp; ring) o.2
    grw [thinAt, thin_tw nef small _ _ E, Transport.thin_le (Divisors.smul_mem (by positivity) nef) less _ _ E, thin, mod.thin θ o]; exact le_of_eq (by ring)⟩ lim f dom (am i).1 (each i).1
  rw [← chi_tw, ← same, ← chi, add_mul]
  exact (k (plain (each i).1 (kills i).1) bound).trans (by grw [bound.size])

variable (X X₀) in
theorem exists_bound_of_tail (n) (vars : ∀ u ∈ ξ.vars, u ∈ Deg A) (K : ℝ) : ∃ c > (0 : ℝ), ∃ C > 0, ∀ ⦃ξ' A'⦄, Stretches ξ A ξ' A' →
    ∀ {pull} (f : X₀.Hom X pull) {H₀ H} (dom : pull H₀.1 ∈ Deg H) {q : ℕ → Deg H₀} {p g : ℕ → Deg H}
    {t₀ : ℕ → Test H₀} {t : ℕ → Test H} {D₀ D a}, Deep X₀ atTop (H := fun _ => H₀) t₀ D₀ q a → 0 ≤ a → X.IsBig H →
    (∀ i {Y : X.Over} (E : Y.Cx H), t₀ i (E.obj.chi ∘ f.isPull.deg dom) = t i E.obj.chi) → (∀ i, IsAmple (X₀.self.all.rich H₀) (q i) ∧ IsAmple (X.self.all.rich H) (p i)) →
    (∀ᶠ i in atTop, IsConvex ((p i).1 - pull (q i)) ∧ IsConvex ((p i).1 - A'.1) ∧ Dom (X.self.all.rich H) (K • p i) (g i)) →
    (∀ᶠ i in atTop, (∀ z ∈ D₀ i, pull z ∈ D i) ∧ AreSmall X.self (D i) (c⁻¹ • p i)) →
      Deep X atTop (H := fun _ => H) (fun i => twisted n ξ' (g i) (t i)) D p (C * a) := by
  obtain ⟨c, c0, C, C0, main⟩ := exists_pushed X X₀ n vars K
  refine ⟨c, c0, C, C0, fun ξ' A' like {pull} f H₀ H dom q p g t₀ t D₀ D a deep a0 big same am each kills => ?_⟩
  obtain ⟨m, late⟩ := eventually_atTop.1 (each.and kills)
  rw [← map_add_atTop_eq_nat m] at deep ⊢
  exact main like f dom (q := fun i => q (i + m)) (p := fun i => p (i + m)) (g := fun i => g (i + m)) (t₀ := fun i => t₀ (i + m)) (t := fun i => t (i + m)) (D₀ := fun i => D₀ (i + m))
    (D := fun i => D (i + m)) deep a0 big (fun _ => same _) (fun _ => am _) (fun _ => (late _ le_add_self).1) fun _ => (late _ le_add_self).2

theorem hilbertTest_pull [Algebra ℚ R] {ρ} (f : X₀.Hom X (· ∘ ρ)) (dom : H₀.1 ∘ ρ ∈ Deg H) {ζ : Exact.Class P₀} {D} (vars : ∀ j, ∀ u ∈ (ζ.poly D j).vars, u ∈ Deg H₀)
    (E : (Y.all.axes H).Mod R) : hilbertTest H₀ d₀ ζ D (E.obj.chi ∘ f.isPull.deg dom) = hilbertTest H d (ζ.pull ρ) (D ∘ ρ) E.obj.chi := by
  refine congrArg Fibres.exists_linearLimit.choose (funext fun j => ?_)
  have chi {P : Type} [Divisors P] {d} [NeZero d] {X : Summit.Model P d} {Y : X.Over} {H} (E : (Y.all.axes H).Mod R) :
      (theoryOf H R Y).Div = Deg H ∧ Summit.Near.hilbertOf (T := theoryOf H R Y) H Period.Local.euler (Tests.Cox.ob E) = E.obj.chi :=
    ⟨Submodule.ext fun u => (Y.all.cox H).mem_div.trans ⟨fun ⟨g, e⟩ => e ▸ g.2, fun m => ⟨⟨u, m⟩, rfl⟩⟩, funext fun g => by
      rw [Summit.Near.hilbertOf, Robustness.Link.twist_object, Period.Local.euler_ob_eq_chi]; exact (Frame.chi_shift E g 0).trans (congrArg _ (zero_add g))⟩
  obtain ⟨⟨u, x⟩, v, y⟩ := And.intro (chi ((Proper.ground f Y).cx dom E)) (chi E)
  replace x := x.trans (funext ((Proper.ground f Y).eulerChar_directImage dom E))
  have := Fibres.op_pull (σ := ρ) (f.isPull.deg dom) (fun _ => rfl) u v (Robustness.isTest_euler ..) (Robustness.isTest_euler ..) (x.trans (congrArg (· ∘ _) y.symm)) (vars j)
  replace this := ((Fibres.derive_eq u ..).trans this).trans (congrArg (· ∘ _) (Fibres.derive_eq v ..).symm)
  exact ((congrArg (derive _ _ _ · 0) x.symm).trans (congrFun this 0)).trans ((congrArg₂ (derive _ _ _) y (map_zero _)).trans (congrArg (derive _ _ · _ _) (Exact.Class.pull_poly ..).symm))

end FormsAsCovers.Summit.Prime.Strong
