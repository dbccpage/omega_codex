import Gln.GaussianModel.FormsAsCovers.MainTheorem.NearSheaf.SecondLift.Defs
import Gln.GaussianModel.FormsAsCovers.MainTheorem.NearSheaf.Moments.HilbertPolynomial
import Gln.GaussianModel.FormsAsCovers.MainTheorem.ExactTests.Existence

set_option backward.isDefEq.respectTransparency false

noncomputable section

namespace FormsAsCovers.Summit.Near

open Grand Grand.Limit FormsAsCovers.Tests FormsAsCovers.Near Exact Fibres Filter Topology Second
open FormsAsCovers.Near.Copy (whole)

variable {P Q : Type} [Divisors P] [Divisors Q] {d m : ℕ} [NeZero d] {H h : (convex Q).Convex}

def regradedTest (e : Deg h = Deg H) : ((Deg H → ℝ) →ₗ[ℝ] ℝ) →ₗ[ℝ] PolyFun (Deg h) →ₗ[ℝ] ℝ :=
  .lcomp ℝ ℝ ⟨⟨fun χ g => χ (Submodule.inclusion e.ge g), fun _ _ => rfl⟩, fun _ _ => rfl⟩

theorem euler_regradedTest {X : Model Q d} (Y : X.Over) (e : Deg h = Deg H) (t χ) :
    euler Y e (regradedTest e t) χ = ∑ n, ((scale d).coef n).re * χ ((n.1 + 1) • polar e) + t fun g => χ (g + polar e) := by
  simp only [succ_nsmul]; rfl

theorem abs_hilbertTest_le {ζ : Class Q} {D F c} (l : ∀ᶠ j in atTop, |derive H (Cox.const d 0) (ζ.poly D j) F 0| ≤ c) : |hilbertTest H d ζ D F| ≤ c := by
  obtain ⟨x, m, t⟩ := (isCompact_Icc (a := -c) (b := c)).ultrafilter_le_nhds ((hyperfilter ℕ).map fun j => derive H (Cox.const d 0) (ζ.poly D j) F 0)
    (le_principal_iff.2 (Nat.hyperfilter_le_atTop (l.mono fun _ => abs_le.1)))
  exact (congrArg _ (exists_linearLimit.choose_spec t)).trans_le (abs_le.2 m)

theorem eventually_hasNorm {ζ : Class P} {V U Z κ B} {σ : Q → P × ℝ} (k : ζ.IsExact V U Z κ m B) (le : modelConstantsCost d ≤ κ) (s : Pulls σ) (cU : IsConvex U) (cZ : IsConvex Z) :
    ∀ᶠ H in polarisations Q, ∃ γ : Deg H, 0 ≤ γ.1 ∧ ∀ ⦃h : (convex Q).Convex⦄ (e : Deg h = Deg H), ∀ R ≥ (1 : ℝ), IsConvex (R • h.1 - U ∘ σ) → ∀ N ≥ (1 : ℝ), IsConvex (h.1 - N • Z ∘ σ) →
      ∀ c : ℝ, |c| * (B * R ^ (m + 1) / N) ≤ slack d → ∀ {X : Model Q d} (Y : X.Over), HasNorm Y (Submodule.inclusion e.ge γ)
        (regradedTest e (c • hilbertTest H d (ζ.pull (σ · |>.1)) (point (V ∘ Prod.fst) Prod.snd ∘ σ))) (slack d) := by
  obtain ⟨S, sub, count, k⟩ := Space.exists_countable_of_eventually_rich (k.lower le Q σ s)
  filter_upwards [(eventually_countable_ball count).2 fun _ m => eventually_deg (sub m), eventually_deg Divisors.majorant_mem] with H rich big
  refine ⟨⟨_, big⟩, fun p => (majorant_pos p).le, fun h e R a b N x y c small X Y S _ _ _ M thick => ?_⟩
  let T := thickSheaves S (Y.all.cox h) (Y.all.regular h) (Submodule.inclusion e.ge ⟨_, big⟩)
  have nef {R : ℝ} {u} (p : 0 ≤ R) (c : IsConvex u) (k : IsConvex (R • h.1 - u)) : R • T.H - u ∈ T.Nef := Y.all.nef_of_dom (u := R • h.1 - u) S p k (by simpa)
  have t := Cox.isTest_chi (R := S) (Y.all.cox h) (Y.all.regular h) fun _ => True
  have bound := k T (fun u m => (Y.all.mem_nef h).2 ⟨sub m, e.ge (rich u m)⟩) ((exists_fit_thickSheaves d 0).choose_spec _ _ _ _ (fun p => (majorant_pos p).le) fun g => by
    obtain ⟨U, c, le⟩ := Model.exists_convex_ge g
    exact (Divisors.exists_le c).imp fun _ l p => (le p).trans ((le_abs_self _).trans (l p))) R a (nef (zero_le_one.trans a) (s cU) b) N x
    (by simpa only [one_smul] using nef zero_le_one (Divisors.smul_mem (zero_le_one.trans x) (s cZ)) (by rwa [one_smul]))
  grw [← small, mul_assoc]; swap; exact M.norm_nonneg
  refine (abs_mul ..).trans_le (mul_le_mul_of_nonneg_left (abs_hilbertTest_le (Eventually.mono bound fun j l => ?_)) (abs_nonneg c))
  replace l := @l 1 (fun M => (Cox.IsomorphismClass.out M.1).obj.chi 0) ⟨fun _ _ _ e => t.additive e, zero_le_one, fun {M} => t.le (M := M.1)⟩ (thickObject _ thick) trivial
  rw [mass_thickObject, mul_one] at l
  have eq := congrFun (derive_eq (T := T) (H := H) ((div_theory h Y).trans e) ((ζ.pull (σ · |>.1)).poly (point (V ∘ Prod.fst) Prod.snd ∘ σ) j)
    (fun M => (Cox.IsomorphismClass.out M.1).obj.chi 0) (thickObject _ thick)) 0
  rw [Submodule.coe_zero, T.twist_zero] at eq
  refine le_of_eq_of_le (congrArg _ (.trans (congrArg (derive H _ _ · 0) (funext fun g => ?_)) eq)) l
  change _ = Period.Local.euler (((Y.all.cox h).sheaves (Y.all.regular h) S).twist g (Cox.ob M))
  erw [Cox.twist_eq (K := Y.all.cox h) (g := Submodule.inclusion e.ge g), Period.Local.euler_ob_eq_chi]
  exact ((Grand.GradedComplexes.chi_twist ..).trans (congrArg _ (zero_add _))).symm

end FormsAsCovers.Summit.Near
