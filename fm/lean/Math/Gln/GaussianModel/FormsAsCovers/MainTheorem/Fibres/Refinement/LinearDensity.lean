import Gln.GaussianModel.FormsAsCovers.MainTheorem.Fibres.Refinement.OrdinaryDensity
import Gln.GaussianModel.FormsAsCovers.MainTheorem.Fibres.Refinement.BoxRanks
import Gln.GaussianModel.FormsAsCovers.MainTheorem.Fibres.Refinement.SubalgebraRounding
import Gln.GaussianModel.FormsAsCovers.MainTheorem.PiecesTheorem.Norm.LinearDensity

set_option backward.isDefEq.respectTransparency false

noncomputable section
namespace FormsAsCovers.Summit.Fibres.Finer
open CategoryTheory RamanujanBound RamanujanBound.Axes RamanujanBound.Axes.Large Filter Topology Transport Finset Robustness.Ranks
open Grand.Limit (Divisors)
open FormsAsCovers.Tests.Cox (ob)
open Summit.Generic (reach window)
open scoped NNReal

variable {P R : Type} [Divisors P] [Ring R] [Algebra ℚ R] [BigLength R] {d : ℕ} [NeZero d] {X : Summit.Model P d} {Y : X.Over} {H : (convex P).Convex} {O : Finer.Over (Y.all.deg H)}
  {A : Language.Rich (O.axes (Y.all.axes H))} {𝓡 : Set (Axes.Form O.deg)} {U : Set O.B'} {h : Deg H} {μ η : ℝ} {ν : ℝ → ℝ} {E : (O.axes (Y.all.axes H)).Mod R}

variable (E) in
abbrev coarse := low (O.map (Y.all.axes H)) (ob E)

theorem IsLight.isSteady (k : IsLight A 𝓡 U h μ E ν) (am : IsAmple A h) (lim : Tendsto ν (𝓝[>] 0) (𝓝 0)) (sub : ∀ s ∈ injective Y H, O.hom s ∈ U) :
    IsSteady ((Y.all.cox H).sheaves (Y.all.regular H) R) (coarse E) := fun D e => by
  obtain ⟨g, pos, rfl⟩ := (Y.all.cox H).of_eff e
  obtain ⟨⟨b, dom⟩, κ, polar⟩ := And.intro (Finer.exists_dom am g) (Finer.exists_dom am (Y.all.axes H).h)
  have tiny := (continuous_mul_const (b ⊔ 1)).tendsto' 0 0 (zero_mul _) |>.mono_left (nhdsWithin_le_nhds (s := .Ioi 0))
  have := cost_twist_constant_pos d κ; have := cost_twist_constant_pos d 1
  refine squeeze_zero' (g := fun δ => cost d κ * (cost d 1 * (ν (δ * (b ⊔ 1)) * μ))) (.of_forall fun _ => Tests.Sheaves.mass_nonneg ..) ?_ (by
    simpa using (((lim.comp (tendsto_nhdsWithin_iff.2 ⟨tiny, eventually_nhdsWithin_of_forall fun _ p => mul_pos p (by simp : 0 < b ⊔ 1)⟩)).mul_const μ).const_mul _).const_mul _)
  filter_upwards [self_mem_nhdsWithin, tiny.eventually_le_const one_pos] with δ (p : 0 < δ) l
  have eff : 0 ≤ (δ • g).1 := smul_nonneg p.le pos
  have narrow := (dom_smul (dom.of_le am.nef (le_max_left b 1)) (abs_of_pos p).le).congr (smul_smul ..) rfl
  refine le_of_eq_of_le (b := (low (O.map (Y.all.axes H)) ((ob E).cone (O.form ((Y.all.cox H).form (δ • g))))).mass) ?_ ((mass_low _).trans_le ((size_polar _).ge.trans ((Transport.size_le am.nef polar _).trans ?_)))
  · rw [low_cone (y := (Y.all.cox H).form (δ • g)) _ ⟨rfl, rfl⟩, ← map_smul]; exact congrArg (fun g => ((coarse E).cone ((Y.all.cox H).form g)).mass) ((Y.all.cox H).deg_ord _)
  grw [size_cone (y := O.form ((Y.all.cox H).form (δ • g))) am.nef (narrow.of_le am.nef l)]
  gcongr
  exact k.loss (sub _ ⟨_, 1, Y.all.one eff, isUnit_one, (ite_eq_left eff).symm⟩) (Axes.Form.mem _) (by positivity) l narrow

open Grand (HasField) in
theorem _root_.FormsAsCovers.Summit.Fibres.IsRule.eventually_box {n N : ℕ} [HasField n] [NeZero n] [IsPrincipalIdealRing (NumberField.RingOfIntegers (Grand.Fld n))] [NeZero N] {φ ι Z 𝒯 l lines V δ}
    {B : Period.Boxes (Grand.Fld n) Z ι} {D : Period.Base B _ 𝒯} (rule : IsRule (n := n) (P := P) N d φ D l lines V δ) : ∀ᶠ T in theories P d,
    ∀ {R : Type} [Ring R] [Algebra ℚ R] [BigLength R] {X : Summit.Model P d} {Y : X.Over} {H}, letI 𝕋 := (Y.all.cox H).sheaves (Y.all.regular H) R
      𝕋 = T → ∀ ⦃M⦄, IsSteady 𝕋 M → ∀ J, ∀ ψ ∈ 𝒯, ∀ s, Period.Window (1 / 16) s ψ →
        factorTestProduct N φ l (D.special (B.prime J)) s 𝕋 (𝕋.op (points lines) Period.Local.euler) (D.box 𝕋 M J ψ) = ∫ z, ψ z * δ H (Tests.Cox.IsomorphismClass.out M).obj.chi z := by
  filter_upwards [rule.density]
  rintro _ dens R _ _ _ X Y H rfl M steady J ψ m s w
  refine ((dens (H := H) (Submodule.ext fun _ => (Tests.Cox.mem_div _).trans ⟨fun ⟨g, e⟩ => e ▸ g.2, fun m => ⟨⟨_, m⟩, rfl⟩⟩) (Tests.Cox.isTest_chi ..) steady).2.eq J trivial ψ m s w).trans
    (congrArg (∫ z, ψ z * δ H · z) (funext fun g => (congrArg _ (twist_ord (K := Y.all.cox H) (g := g))).trans ((Period.Local.euler_ob_eq_chi ..).trans ?_)))
  exact finsum_congr fun j => congrArg (_ * ENNReal.toReal ·) ((cohomologyLength_twist₂ ..).trans (by rw [zero_add]; rfl))

def IsLight.rounded {c : ℝ≥0} {W M} (k : IsLight A 𝓡 U h (μ / c) E ν) (rounds : Rounds W M E (η / c)) (pos : 0 < c) (nef : h ∈ A.nef) (sub : ∀ s ∈ injective Y H, O.hom s ∈ U)
    (rows : ∀ n ∈ Icc 1 (reach d), n • h ∈ W) : Strong.Rounded Y h η (ν · * (2 * μ)) where
  R := R
  Q := (coarse E).out
  V := (Frame.rowModuleFunctor _ _).obj (M.restrict (O.map (Y.all.axes H)).deg O.hom (O.map (Y.all.axes H)).mem)
  c := c
  pos := pos
  under θ m := by
    have μ0 := (size_nonneg ..).trans k.size; have := m.1
    grw [Kind.gauge, thin_le_of (U := injective Y H) (g := θ • h) (mul_nonneg (m.1.trans (k.le m.1)) μ0) fun s o deg => le_of_eq_of_le
      (sum_congr rfl fun n _ => tsum_congr fun j => act_low O E j (by simpa)) (k.loss (sub s o) (O.mem deg) m.1 m.2 (.refl (A.nef.smul_mem m.1 nef))),
        show Transport.size h (coarse E).out ≤ _ from le_of_eq_of_le (by simp only [size_eq_sum, row_low]) k.size]
    exact le_trans (b := 2 * (ν θ * (μ / c))) (by linarith [mul_le_mul_of_nonneg_right (k.le m.1) μ0]) (le_of_eq (by ring))
  reads := ⟨⟨_, ((rounds.1.low O).mono (by rintro _ ⟨n, m, rfl | ⟨_, ⟨⟩, _⟩⟩; exact rows n m) le_rfl).casts, _, 𝟙 _, 𝟙 _, fun n m => ⟨⟨nofun, nofun, nofun⟩,
    and_self_iff.2 ((isoError_of_isIso (𝟙 _)).trans_le ((Frame.irreg_nonneg ..).trans (rounds.2 _ (rows n m))))⟩⟩,
      fun n m => by rw [Frame.irreg, row_low, len_low]; exact rounds.2 _ (rows n m)⟩

end FormsAsCovers.Summit.Fibres.Finer
