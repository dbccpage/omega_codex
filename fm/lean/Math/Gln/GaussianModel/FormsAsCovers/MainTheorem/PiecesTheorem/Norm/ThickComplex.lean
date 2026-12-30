import Gln.GaussianModel.FormsAsCovers.MainTheorem.PiecesTheorem.Hecke.AmpleMass
import Gln.GaussianModel.FormsAsCovers.MainTheorem.PiecesTheorem.Norm.LinearDensity
import Gln.GaussianModel.FormsAsCovers.MainTheorem.PiecesTheorem.Norm.StrongNormOfTests

set_option backward.isDefEq.respectTransparency false

namespace FormsAsCovers.Summit.Strong
open CategoryTheory FormsAsCovers.Tests FormsAsCovers.Tests.Mods RamanujanBound RamanujanBound.Axes Filter Topology
open Transport hiding along
open Fibres hiding exists_changePolarisation
open Grand.Limit (Divisors IsConvex)
open FormsAsCovers.Period.Local (euler image)

variable {P : Type} [Divisors P] {d : ℕ} [NeZero d] {X : Summit.Model P d} {Y : X.Over} {H : (convex P).Convex} {h : Deg H} {R : Type} [Ring R] [Algebra ℚ R] [BigLength R]
  {E : (Y.all.axes H).Mod R}

set_option maxHeartbeats 800000 in
theorem exists_changePolarisation (k : IsAmple (Y.all.rich H) h) (thick : Thick E h) : letI T := (Y.all.cox (polarOf k)).sheaves (Y.all.regular _) R
    ∃ M : T.Ob, (∀ g : Deg H, euler (T.twist g M) = E.obj.chi g ∧ T.mass (T.twist g M) = size h ((Shear.tw _ _ g).obj E)) ∧
      (∀ g : Deg H, 0 ≤ g.1 → EquationAnnihilates g E → T.LiesOn g.1 M) ∧ IsSteady T M := by
  let f := (Y.again.isProper (H := polarOf k) (H' := H) h.2).axes
  let 𝔸 := k.axesOf (fun i => f.ring ((Y.all.axes _).x i)) (fun i => f.mem _ _ ((Y.all.axes _).mem i)) f.central
  have := IsAmple.same (𝔸' := 𝔸) k f.noZero
  let φ : Axes.Hom (Y.all.axes (polarOf k)) 𝔸 := ⟨f.deg, f.ring, f.mem, rfl, fun _ => rfl⟩
  have norm (F : 𝔸.Mod R) : (Cox.ob ((image φ).obj F)).mass = size h F := by
    rw [Cox.mass_isoClass, ← size_polar, size_eq_sum, size_eq_sum]
    exact Finset.sum_congr rfl fun n _ => by simp only [row]; congr 2; exact funext (φ.cohomologyLength_push₂ _ _ _)
  refine ⟨Cox.ob ((image φ).obj ((switch 𝔸).obj E)), fun g => ?_, fun g pos z => ?_, fun D e => ?_⟩
  · have e := (Cox.twist_eq (K := Y.all.cox _) (reg := Y.all.regular _) (g := ⟨g, (deg_polarOf k).ge g.2⟩)).trans
      (Cox.twist_isoClass.symm.trans (Period.Local.twist_image (N := (switch 𝔸).obj E) (φ := φ) _))
    erw [e, Period.Local.euler_ob_eq_chi]
    refine ⟨finsum_congr fun j => ?_, (norm _).trans (((isSize_size h).iso (switchTw g E)).trans (size_switch _))⟩
    exact congrArg (_ * ENNReal.toReal ·) ((φ.cohomologyLength_push₂ R _ _ _).trans (by erw [cohomologyLength_twist₂, Same.homologyLength_large_obj, map_zero, zero_add]; rfl))
  · have sends : Period.Local.Sends φ ((Y.all.cox _).form ⟨g, (deg_polarOf k).ge g.2⟩) ((Y.all.cox H).form g) := ⟨rfl, (congrArg f.ring (ite_eq_left pos)).trans
      (((Y.again.map (H := polarOf k) (H' := H) h.2).alg_of (Y.all.one pos)).trans ((congrArg (Y.all.of _) (map_one _)).trans (ite_eq_left pos).symm))⟩
    exact Objects.Kills.liesOn (T := (Y.all.cox (polarOf k)).sheaves (Y.all.regular _) R) (((Y.all.cox _).killed_ord (g := ⟨g, (deg_polarOf k).ge g.2⟩) pos).2 (sends.kills (Hecke.kills_switch z)))
  obtain ⟨g, pos, rfl⟩ := (Y.all.cox _).of_eff e
  obtain ⟨x, px, big⟩ := ((eventually_gt_atTop 0).and (k.eventually (f.deg g))).exists
  have lim := (thick_iff.1 thick).comp (tendsto_nhdsWithin_iff.2 ⟨(Continuous.tendsto' (by fun_prop) 0 0 (by simp)).mono_left nhdsWithin_le_nhds,
    eventually_mem_nhdsWithin.mono fun δ (p : 0 < δ) => Set.mem_Ioi.2 (by positivity)⟩ : Tendsto (fun δ => δ * x) (𝓝[>] 0) (𝓝[>] 0))
  refine Asymptotics.IsBigO.trans_tendsto (.of_bound (Transport.cost d 1 * (1 + Transport.cost d 1)) ?_) lim
  filter_upwards [Ioc_mem_nhdsGT (show 0 < 1 / 2 / x by positivity)] with δ ⟨p, l⟩
  rw [le_div_iff₀ px] at l
  have eff : 0 ≤ (δ • g).1 := smul_nonneg p.le pos
  have sends : Period.Local.Sends φ ((Y.all.cox _).form (δ • g)) ⟨δ • f.deg g, Y.all.of _ 1, Filtration.of_mem .., fun y => (Subring.mem_center_iff.1 (Y.all.cen _ 1).2 y).symm⟩ :=
    ⟨rfl, (congrArg f.ring (ite_eq_left eff)).trans 
      (((Y.again.map (H := polarOf k) (H' := H) h.2).alg_of (Y.all.one eff)).trans (congrArg (Y.all.of _) (map_one _)))⟩
  rw [Real.norm_of_nonneg (Sheaves.mass_nonneg ..), Function.comp_apply, Real.norm_of_nonneg (thin_nonneg ..), ← map_smul, Cox.cone_eq]
  have e := Cox.ob_eq_ob_iff_nonempty_iso.1 (Cox.twist_isoClass.symm.trans (Period.Local.twist_image (N := (switch 𝔸).obj E) (φ := φ) (-(δ • g))))
  refine le_of_eq_of_le (b := along h (δ • f.deg g) ((Shear.tw _ _ (-(δ • f.deg g))).obj E)) ?_ ?_
  · erw [Cox.ob_eq_ob_iff_nonempty_iso.2 ⟨resCongr _ e.some⟩, sends.res]
    exact (norm _).trans (((isSize_size h).iso (ObjectProperty.isoMk _
      (Descent.coneObj (Shear.sec (Y.all.cen (δ • f.deg g) 1) (δ • f.deg g) ((Shear.tw _ _ (-(δ • f.deg g))).obj ((switch 𝔸).obj E)))))).trans
      ((size_cone_sec h (δ • f.deg g) (Y.all.cen _ 1) _).trans (((isSize_loss ..).iso (switchTw _ E)).trans (loss_switch ..))))
  have := (Transport.cost_twist_constant_pos d 1).le
  grw [along, loss_tw k.nef (Dom.of_le k.nef (smul_smul δ x h ▸ big.smul p.le) (y := 1) (by linarith)).neg,
    loss_le_thin (U := injective Y H) ⟨δ • f.deg g, _, Y.all.one eff, isUnit_one, rfl⟩ (Filtration.of_mem ..),
    Robustness.Hodge.thin_le_thinOf k.nef (smul_smul δ x h ▸ big.smul p.le) l, mul_assoc]

variable (h E) in
structure Shows (T : Sheaves P) (χ : T.Ob → ℝ) (M : T.Ob) : Prop where
  div : T.Div = Deg H
  test : T.IsTest (fun _ => True) 1 χ
  steady : IsSteady T M
  chi : Near.hilbertOf H χ M = E.obj.chi
  mass : T.mass M = size h E
  nef ⦃c : ℝ⦄ ⦃u : P → ℝ⦄ : u ∈ Deg H → IsConvex (c • h.1 - u) → c • T.H - u ∈ T.Nef
  dom ⦃u : P → ℝ⦄ : (convex P).Dominates h.1 u → T.Dom 1 u
  on (g : Deg H) : 0 ≤ g.1 → EquationAnnihilates g E → T.LiesOn g.1 M

variable (X) in
theorem eventually_shows {p : Sheaves P → Prop} (late : ∀ᶠ T in theories P d, p T) : ∀ᶠ H in polars P, ∀ {Y : X.Over} {R : Type} [Ring R] [Algebra ℚ R] [BigLength R]
    {E : (Y.all.axes H).Mod R} {h}, IsAmple (Y.all.rich H) h → Thick E h → ∃ T χ M, p T ∧ Shows h E T χ M := by
  obtain ⟨s, sub, count, k⟩ := Space.exists_countable_of_eventually_rich (eventually_theories.1 late)
  filter_upwards [(eventually_countable_ball count).2 fun u m => polars_mem (Space.mem_div (sub m))] with H all Y R _ _ _ E h am thick
  have e := deg_polarOf am
  obtain ⟨M, rows, on, steady⟩ := exists_changePolarisation am thick
  have nef {u} (c : IsConvex u) (m : u ∈ Deg H) : u ∈ ((Y.all.cox (polarOf am)).sheaves (Y.all.regular _) R).Nef := ⟨⟨u, e.ge m⟩, c, rfl⟩
  refine ⟨(Y.all.cox (polarOf am)).sheaves (Y.all.regular _) R, euler, M, k _ (fun u m => nef (sub m) (all u m)) ⟨_, _, _, _, _, _, _, _, _, rfl⟩, (div_theory _ Y).trans e, Cox.isTest_chi .., steady, by exact funext (rows · |>.1),
    (congrArg _ (Sheaves.twist_zero _ M).symm).trans ((rows 0).2.trans ((isSize_size h).iso (Shear.twZero rfl E))),
    fun c u m k => nef k (sub_mem (c • h).2 m), fun u k => ?_, on⟩
  have m : u ∈ Deg H := e.le ⟨1, by simpa using! k⟩
  constructor <;> rw [one_smul]
  exacts [nef k.1 (add_mem h.2 m), nef k.2 (sub_mem h.2 m)]

end FormsAsCovers.Summit.Strong
