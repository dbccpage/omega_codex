import Gln.GaussianModel.FormsAsCovers.MainTheorem.Robustness.HilbertFunctional.Translates
import Gln.GaussianModel.FormsAsCovers.MainTheorem.ExactTests.StripCover
import Gln.GaussianModel.FormsAsCovers.MainTheorem.Transport.DeepSheafBounds

set_option backward.isDefEq.respectTransparency false

namespace FormsAsCovers.Summit.Robustness.ExactTestTheory
open Filter Topology Transport Fibres FormsAsCovers.Tests
open FormsAsCovers.Summit.Exact (Class TheoryConstantsCost modelConstantsCost polarisations eventually_deg exists_fit_thickSheaves point)
open Grand.Limit (Divisors IsConvex majorant_pos)
open FormsAsCovers.Near (thickSheaves thickObject mass_thickObject)
open FormsAsCovers.Near.Line (pt)
open MvPolynomial (rename)
open Robustness.Hodge (thinOf)

variable {P Q I : Type} [Divisors P] [Divisors Q] {d n : ℕ} [Grand.HasField n] {X : Summit.Model Q d} {l : Filter I}

section
variable {H : I → (Summit.convex Q).Convex} {p : ∀ i, Deg (H i)} {t : ∀ i, Test (H i)} {a B : ℝ}

variable (X l p t a B) in
def HasLinear : Prop := ∀ θ ∈ Set.Ioc (0 : ℝ) 1, ∀ᶠ i in l, ∀ ⦃Y : X.Over⦄ ⦃R : Type⦄ [Ring R] [Algebra ℚ R] [RamanujanBound.BigLength R] ⦃E : (Y.all.axes (H i)).Mod R⦄, IsAlong E →
  |t i E.obj.chi| ≤ a * Transport.size (p i) E + B * thinOf (p i) (θ / 2) E

theorem HasLinear.hasDeep (h : HasLinear X l p t a B) (pos : 0 < B) (Z) : HasDeep X l p Z t a := fun _ _ _ lim _ _ _ _ _ deep mem _ z =>
  let ⟨θ, thin, m⟩ := ((deep.thin (div_pos z pos)).and (Ioc_mem_nhdsGT one_half_pos)).exists
  ((lim.eventually (h (θ * 2) ⟨mul_pos m.1 two_pos, (le_div_iff₀ two_pos).1 m.2⟩)).and (mem.and thin)).mono fun _ k =>
    (k.1 k.2.1.along).trans (add_le_add le_rfl ((le_div_iff₀' pos).1 (by rw [mul_div_cancel_right₀ _ two_ne_zero]; exact k.2.2)))

theorem HasLinear.deep (h : HasLinear X l p t a B) (pos : 0 < B) (nef : ∀ i, IsConvex (p i).1) (Z) : Transport.Deep X l t Z p a := .of_linear fun _ z =>
  ⟨B * (1 + cost d 1), fun θ m => (h θ m).mono fun i k _ E f =>
  (k (Belongs.along (Z := ∅) (belongs_iff.2 ⟨f.thick, fun _ => False.elim⟩))).trans (add_le_add (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right z.le) (Transport.size_nonneg ..))
    ((mul_le_mul_of_nonneg_left ((thinAt_mono (E := E) (nef i) (half_le_self m.1.le) (by linarith only [m.2])).trans (mul_le_mul_of_nonneg_left
      (le_add_of_nonneg_right (mul_nonneg m.1.le (Transport.size_nonneg (p i) E))) (add_pos one_pos (cost_twist_constant_pos d 1)).le)) pos.le).trans (mul_assoc ..).ge))⟩

end

variable [NeZero d] {ζ : Class P} {pr : P → Graph.Pair n} {V : P → ℝ} {U Z : P × ℝ → ℝ} {κ : TheoryConstantsCost} {R ε : ℝ}

set_option maxHeartbeats 800000 in
theorem exists_linear (k : ζ.HasSmallDefect pr V U Z κ) (le : modelConstantsCost d ≤ κ) (cU : IsConvex U) (cZ : IsConvex Z) (one : 1 ≤ R) (pos : 0 < ε) : ∃ B > 0, ∀ᶠ g in 𝓝 1,
    g ∈ Grand.linearGL n → ∀ {σ : Q → P × ℝ} {ρ}, FormsAsCovers.Summit.Exact.Slope.Moved pr g σ (σ ∘ ρ) → ∃ S ∈ polarisations Q,
    ∀ (X : Summit.Model Q d) {I : Type} {l : Filter I} {H : I → _} {p : ∀ i, Deg (H i)} {N : I → ℝ}, Tendsto N l atTop →
    (∀ᶠ i in l, H i ∈ S ∧ (∀ v, v ∘ ρ ∈ Deg (H i) ↔ v ∈ Deg (H i)) ∧ IsAmple (X.self.all.rich (H i)) (p i) ∧ IsConvex ((p i).1 - N i • pt ∘ σ) ∧
      ∀ φ ∈ ({σ, σ ∘ ρ} : Set _), IsConvex (R • (p i).1 - U ∘ φ) ∧ IsConvex ((p i).1 - N i • Z ∘ φ)) →
      HasLinear X l p (fun i => exact d ζ V σ (H i) (N i) - ExactTestTheory.moved ρ (exact d ζ V σ (H i) (N i))) ε B := by
  obtain ⟨A, A0, B, k⟩ := k.lower le R one ε pos
  obtain ⟨N₀, k⟩ := k.exists
  have c₁ := cost_twist_constant_pos d 1
  refine ⟨(|B| + 1) * (cost d 1 * (1 + cost d 1)), by positivity, k.mono fun g k lin σ ρ moves => ?_⟩
  obtain ⟨S, sub, count, k⟩ := Space.exists_countable_of_eventually_rich (k lin Q σ _ moves)
  have cpt := moves.left Summit.Exact.convex_pt
  refine ⟨_, ((eventually_countable_ball count).2 fun _ m => eventually_deg (sub m)).and ((eventually_deg Divisors.majorant_mem).and (eventually_deg cpt)), ?_⟩
  intro X I l H p N top fits θ mθ
  have θ0 := half_pos mθ.1
  filter_upwards [fits, top.eventually_ge_atTop N₀, top.eventually_gt_atTop 0, top.eventually_ge_atTop (A / (θ / 2))]
    with i ⟨⟨rich, big, mpt⟩, keeps, am, line, dom⟩ late N0 far Y W _ _ _ E along
  replace am : IsAmple (Y.all.rich (H i)) (p i) := am
  have eq := deg_polarOf am
  have same : SameDegrees (polarOf am) (H i) id := ⟨(p i).2, am⟩
  have chi := (Summit.Model.Shift.refl Y).chi_directImage same E
  have mass := (size_polar _).symm.trans ((Summit.Model.Shift.refl Y).size_directImage same E _)
  let y : Deg (polarOf am) := ⟨A • pt ∘ σ, eq.ge (Submodule.smul_mem _ A mpt)⟩
  have y0 : 0 ≤ y.1 := fun _ => mul_nonneg A0.le (le_max_right ..)
  have small : Dom (Y.all.rich (polarOf am)) ((θ / 2) • (Summit.convex Q).polar (polarOf am)) y := .of_nef (cpt.const_mul A0.le)
    (((line.const_mul θ0.le).add (cpt.const_mul (sub_nonneg.2 ((div_le_iff₀ θ0).1 far)))).congr fun x => by change _ = θ / 2 * (p i).1 x - A * _; dsimp; ring)
  have loss := (Summit.Model.Shift.refl Y).defect_directImage same E ((Summit.convex Q).polar _) (Y.all.one y0)
  have thick := ((Summit.Model.Shift.refl Y).isAlong_cx same along).thickOn (γ := ⟨_, eq.ge big⟩) fun x => (majorant_pos x).le
  generalize ((Summit.Model.Shift.refl Y).cx same).obj E = M at chi mass loss thick
  let T := thickSheaves W (Y.all.cox (polarOf am)) (Y.all.regular _) ⟨_, eq.ge big⟩
  have nef {v} (c : IsConvex v) (m : v ∈ Deg (H i)) : v ∈ T.Nef := ⟨⟨v, eq.ge m⟩, c, rfl⟩
  have under {R : ℝ} {u} (z : 0 ≤ R) (c : IsConvex u) (k : IsConvex (R • (p i).1 - u)) : R • T.H - u ∈ T.Nef :=
    Y.all.nef_of_dom (u := R • (polarOf am).1 - u) W z k (by simpa)
  have t := Cox.isTest_chi (R := W) (Y.all.cox (polarOf am)) (Y.all.regular _) fun _ => True
  replace k := k T (fun u m => nef (sub m) (rich u m)) ((exists_fit_thickSheaves d 0).choose_spec _ _ _ _ (fun p => (majorant_pos p).le) fun g => by
      obtain ⟨U, c, le⟩ := Summit.Model.exists_convex_ge g
      exact (Divisors.exists_le c).imp fun _ l p => (le p).trans ((le_abs_self _).trans (l p))) _ late (fun φ m => by
      have s : Summit.Exact.Pulls φ := m.elim (· ▸ moves.left) fun (e : _ = _) => e ▸ moves.right
      exact ⟨under (zero_le_one.trans one) (s cU) (dom φ m).1, by
        simpa only [one_smul] using under zero_le_one (Divisors.smul_mem N0.le (s cZ)) (by rw [one_smul]; exact (dom φ m).2)⟩)
    ⟨nef (Divisors.add_mem (am.smul (inv_pos.2 N0)).nef cpt) (add_mem ((N i)⁻¹ • p i).2 mpt), nef (v := (N i)⁻¹ • (p i).1 - _)
      ((line.const_mul (inv_pos.2 N0).le).congr fun _ => by dsimp; field_simp) (sub_mem ((N i)⁻¹ • p i).2 mpt)⟩
  have cone : T.mass (T.cone (A • pt ∘ σ) (thickObject _ thick)) ≤ cost d 1 * ((1 + cost d 1) * thinOf (p i) (θ / 2) E) := by
    change ((theoryOf (polarOf am) W Y).cone ((Y.all.cox _).ord y) (Cox.ob M)).mass ≤ _
    rw [show (theoryOf (polarOf am) W Y).cone ((Y.all.cox _).ord y) (Cox.ob M) = (Cox.ob M).cone ((Y.all.cox _).form y) from
      congrArg (fun g => (Cox.ob M).cone ((Y.all.cox _).form g)) (Cox.deg_ord ..), Cox.cone_isoClass, Cox.twist_isoClass, Cox.mass_isoClass, ← size_polar]
    refine (Transport.size_tw (K := 1) ample_polar.nef (small.of_le ample_polar.nef (by linarith only [mθ.2])).neg _).trans ?_
    rw [Robustness.Hodge.size_res]
    refine mul_le_mul_of_nonneg_left (((congrArg (Transport.loss _ _ · M) (ite_eq_left y0)).trans loss).trans_le ?_) c₁.le
    rw [map_one]
    exact (loss_le_thin (U := injective Y (H i)) ⟨_, 1, Y.all.one y0, isUnit_one, rfl⟩ (Filtration.of_mem ..)).trans
      (Robustness.Hodge.thin_le_thinOf (θ := θ / 2) am.nef (by exact small) (by linarith only [mθ.2]) E)
  change |N i * _ - N i * _| ≤ _
  rw [← mul_sub, abs_mul, abs_of_pos N0, ← le_div_iff₀' N0]
  refine abs_sub_moved_le (d := d) keeps (k.mono fun j k => (le_div_iff₀' N0).2 ?_)
  replace k := k (fun M => (Cox.IsomorphismClass.out M.1).obj.chi 0) (thickObject _ thick) ⟨fun _ _ _ e => t.additive e, zero_le_one, fun {M} => t.le (M := M.1)⟩
  have op (x) : Fibres.derive (H i) (Cox.const d 0) x E.obj.chi 0 = T.op x (fun M => (Cox.IsomorphismClass.out M.1).obj.chi 0) (thickObject _ thick) := by
    have e := congrFun (derive_eq (T := T) (H := H i) ((div_theory _ Y).trans eq) x (fun M => (Cox.IsomorphismClass.out M.1).obj.chi 0) (thickObject _ thick)) 0
    rw [Submodule.coe_zero, T.twist_zero] at e
    refine .trans (congrArg (Fibres.derive _ _ _ · 0) (funext fun g => ?_)) e
    change _ = Period.Local.euler ((theoryOf (polarOf am) W Y).twist g (Cox.ob M))
    erw [Cox.twist_eq (K := Y.all.cox (polarOf am)) (g := Submodule.inclusion eq.ge g), Period.Local.euler_ob_eq_chi, Grand.GradedComplexes.chi_twist, zero_add, chi]; rfl
  have poly : (ζ.pull (σ · |>.1)).poly (point (V ∘ Prod.fst) Prod.snd ∘ σ) j = rename (· ∘ σ) (ζ.line V j) := by
    rw [Class.line, ← Class.pull_poly, Class.pull_pull]; rfl
  rw [op, poly, MvPolynomial.rename_rename]
  refine k.trans (add_le_add (le_of_eq (congrArg _ ((mass_thickObject _).trans mass))) ?_)
  exact (mul_le_mul ((le_abs_self B).trans (lt_add_one _).le) cone (T.mass_nonneg _) (by positivity)).trans_eq (by ring)

end FormsAsCovers.Summit.Robustness.ExactTestTheory
