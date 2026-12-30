import Gln.GaussianModel.FormsAsCovers.MainTheorem.Products.LiftEstimates.AlmostRegularBounds
import Gln.GaussianModel.FormsAsCovers.MainTheorem.Products.LiftEstimates.SubmoduleLifts
import Gln.GaussianModel.FormsAsCovers.MainTheorem.Products.FirstSlices.Statement

set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSectionVars false

noncomputable section

namespace FormsAsCovers.Summit.Products.Rough

open CategoryTheory GaussianFoundations.Laurent QuaternionForms RamanujanBound Finset FormsAsCovers.Summit.Transport
open Grand.Limit (Divisors IsConvex)

section

variable {G B S K : Type} [AddCommGroup G] [DecidableEq G] [Ring B] [SetLike S B] [AddSubgroupClass S B] {𝒜 : G → S} [GradedRing 𝒜] [OpField K] {r : ℕ} {𝔸 : Axes 𝒜 r}
  {M : GrMod 𝒜 (ModuleCat.{0} Kᵐᵒᵖ)}

theorem chi_twists {σ : Stability (𝔸.Mod Kᵐᵒᵖ)} {a b c g : G} {Z : GradedSubmodules M} {m n} (z : Spanned σ a (GradedSubmodules.map (toRowsOf m) (twist Z c)))
    (w : Spanned σ a (GradedSubmodules.map (toRowsOf n) (twist (twist Z g) b))) (h : b + g = c) : w.T.A.obj.chi = z.T.A.obj.chi := by
  have e (a) : a + b + g = a + c := h ▸ add_assoc ..
  let i : M.twist c ⟶ (M.twist g).twist b := ⟨fun a => M.act _ _ 1, fun a a' x => ModuleCat.hom_ext (LinearMap.ext fun v => (cast_act (M := M) (e a').symm x v).trans (act_cast (M := M) (e a).symm x v).symm)⟩
  let π : (M.twist g).twist b ⟶ M.twist c := ⟨fun a => M.act _ _ 1, fun a a' x => ModuleCat.hom_ext (LinearMap.ext fun v => (cast_act (M := M) (e a') x v).trans (act_cast (M := M) (e a) x v).symm)⟩
  have back {a b : G} (e : a = b) : M.act a b 1 ≫ M.act b a 1 = 𝟙 _ := by subst e; simp
  simpa only [Nat.cast_one, one_smul] using chi_span_sum z w (fun _ : Fin 1 => i) (fun _ => π) (fun j l => (GrMod.hom_ext fun a => back (e a).symm).trans (ite_eq_left (Subsingleton.elim j l)).symm)
    ((Fin.sum_univ_one _).trans (GrMod.hom_ext fun a => back (e a))) (fun _ _ _ m => GradedSubmodules.act_mem Z m _ 1) fun _ _ _ m => GradedSubmodules.act_mem Z m _ 1

end

variable {P : Type} [Divisors P] {d N C : ℕ} [NeZero d] {X : Summit.Model P d} {Y : X.Over} {H : (convex P).Convex} {M : Y.Mod H} {c g h k : Deg H} {Z V : GradedSubmodules M}

theorem hilbert_twisted (s : IsSheaf M) (am : IsAmple (Y.all.rich H) h) (p : IsConvex (c - h).1) (q : IsConvex g.1) (Z : GradedSubmodules M) : hilbert h c (twist Z g) = shift g (hilbert h (g + c) Z) := by
  have r : IsConvex (g + c - h).1 := convex_add p q
  rw [hilbert_eq (M := M.twist g) am (isSheaf_of (s.toSheaf.twist g q)) p, hilbert_eq am s r]
  exact funext fun a => (congrFun (chi_twists (M := M) (span am (s.toSheaf.twist _ r) (twist Z _)) _ (by abel)) _).trans (congrArg _ (by dsimp only; abel))

theorem Rules.near {K t A B κ ω δ} (r : Rules X N K C k h) (w : Window X N K k h c) (b : IsTest X t k A B κ) (s : IsSlim M k κ ω) (n : IsNear (GradedSubmodules.mod V) h (ray h c N) δ)
    (l : ∀ a ∈ ray h c N, ∀ j ≤ d + 1, ∀ b, a + j • h = b → subspaceDist (Z.1 b) (V.1 b) ≤ δ) : |t (hilbert h c Z) - t (hilbert h c V)| ≤ 2 * (C * (A * ((1 + 2 ^ (d + 1)) * δ) + B * ω)) := by
  have := s.lengths
  have e (a) : ex (Z.1 a) ((Z ⊓ V).1 a) = ex (Z.1 a) (V.1 a) ∧ ex (V.1 a) ((Z ⊓ V).1 a) = ex (V.1 a) (Z.1 a) :=
    ⟨(ex_of_le inf_le_left).trans (ex_eq ..).symm, (ex_of_le inf_le_right).trans (by rw [ex_eq _ (Z.1 a), inf_comm])⟩
  have near (U : GradedSubmodules M) (le : ∀ a, subspaceDist (U.1 a) (V.1 a) ≤ subspaceDist (Z.1 a) (V.1 a)) : IsNear (GradedSubmodules.mod U) h (ray h c N) ((1 + 2 ^ (d + 1)) * δ) := isNear_iff.2 fun 𝔸 _ e a m =>
    (koszulDefect_le_add_of_subspaceDist_le fun j k => (le _).trans (l a m j k _ rfl)).trans (by linarith only [isNear_iff.1 n 𝔸 e a m])
  have both := near (Z ⊓ V) fun a => add_le_add (ex_mono inf_le_left le_rfl) (e a).2.le
  have small (a m) := (l a m 0 (by simp) a (by simp)).trans (le_mul_of_one_le_left (n.nonneg (w.am Y)) (le_add_of_nonneg_right (b := 2 ^ (d + 1)) (by positivity)))
  have x := (r.size w b s ⟨inf_le_left, both, near Z fun _ => le_rfl⟩ fun a m => (e a).1.trans_le ((le_add_of_nonneg_right (ex_nonneg ..)).trans (small a m))).1
  have y := (r.size w b s ⟨inf_le_right, both, near V fun _ => (add_nonpos (Rk.real_eq_zero le_rfl).le (Rk.real_eq_zero le_rfl).le).trans (subspaceDist_nonneg ..)⟩
    fun a m => (e a).2.trans_le ((le_add_of_nonneg_left (ex_nonneg ..)).trans (small a m))).1
  rw [map_sub, abs_le] at x y; exact abs_le.2 ⟨by linarith only [x, y], by linarith only [x, y]⟩

end Rough

namespace First

open Grand Grand.Limit RamanujanBound Finset Filter Topology Products.Lat Products.Lat.Stage
open Order.Ideal (principal)

variable {P ι : Type} [Divisors P] {d : ℕ} [NeZero d] {X : Summit.Model P d} {H : (convex P).Convex} {F : Frame ι X H} {E : Stage F}
  (ν : Bool → ι → PolyFun (Deg H) →ₗ[ℝ] ℝ) (D : ι → Deg H)

variable (d) in
def radius : ℕ := (exists_jump d).choose + Rough.koszulPassCostBound 1 (d + 1) (d + 1) + Lat.half d + (d + 1)

def Outcome (Z : Bool → E.Sub) (h k g o : Point) (δ : ℝ) : Prop := ∃ (V : Bool → E.Sub) (ω : ℝ), (∀ σ, (Z σ).Close (V σ) h g o (radius d) δ) ∧ ∃ x ∈ Set.Ioc 0 1,
  ∀ᶠ n in F.𝒰, ∃ (Y : X.Over) (O : Bool → Y.Cx H), ∃ r ≥ (0 : ℝ), (∀ i, Transport.IsThick (O i) ∧ LiesOn (D n) (O i) ∧ r * Transport.size (F.deg h n) (O i) ≤ ω * E.unit n) ∧
    ∀ σ, Rough.IsSlight X (F.deg k n) x (δ * E.unit n) (ω * E.unit n)
      (Rough.shift (F.deg o n) (Rough.hilbert (F.deg k n) (F.deg o n) (V σ n)) - r • (lifted (ν σ n) (O true) - lifted (ν σ n) (O false)))

def Serves (Z : Bool → E.Sub) (h g o : Point) (δ : ℝ) : Prop := ∀ j : ℕ, ∀ w ≤ h, ∀ᶠ k in atTop, Outcome ν D Z (h + reciprocalStep k) (w + reciprocalStep k) g (o + j • reciprocalStep k) δ

variable {ν D} {Z : Bool → E.Sub} {h g o w : Point} {δ : ℝ}

theorem Serves.close (s : Serves ν D Z h g o δ) (σ) : ∃ V, ∃ k ≥ h, (Z σ).Close V k g o (radius d) δ :=
  let ⟨k, V, _, c, _⟩ := (s 0 h le_rfl).exists; ⟨V σ, h + reciprocalStep k, le_self_add, by simpa only [zero_smul, add_zero] using c σ⟩

theorem lifted_twist {Y : X.Over} (ν) (O : Y.Cx H) (g a) : lifted ν ((Shear.tw _ _ g).obj O) a = lifted ν O (a + g) :=
  congrArg ν (PolyFun.ext fun b => (congrFun (Rough.chi_twist O g) (b + a)).trans (congrArg O.obj.chi (add_assoc ..)))

set_option maxHeartbeats 600000 in
variable (F) in
theorem exists_test (w : Point) : ∃ C : ℝ, ∀ {E : Stage F} {ν D h g δ τ A} {Z : Bool → E.Sub}, Serves ν D Z h g (g + F.centre w • w) δ → w ≤ h → F.Bounds w τ A → Cancels F ν D τ →
    |test τ w g (Z true) - test τ w g (Z false)| ≤ A * (C * δ) := by
  obtain ⟨C, C0, slight⟩ := Rough.exists_slight d (K := F.centre w + 1) (by simp)
  refine ⟨4 * F.ruleCostThreshold w * (1 + 2 ^ (d + 1)) + 2 * C, fun {E ν D h g δ τ A Z} serves le b cancels => Frame.le_of_mul_eta (4 * F.ruleCostThreshold w + 4) fun η p =>
    le_of_tendsto ((b.tendsto g _).sub (b.tendsto g _)).abs (F.eventually_𝒱 ?_)⟩
  filter_upwards [serves (F.centre w) w le, b.le] with k ⟨V, ω, close, x, mem, out⟩ bound
  rw [add_assoc, ← smul_add] at close out
  have ready {x} (q : 0 < x) (ω : ℝ) : ∀ᶠ n in F.𝒰, ∃ B, ω * B ≤ η ∧ Rough.IsTest X (τ n) (F.step w (k, n)) A B x :=
    let ⟨B, r, l⟩ := exists_pos_mul_lt p ω; (bound x q B r).mono fun _ k => ⟨B, l.le, ⟨b.nonneg, r.le⟩, k⟩
  obtain ⟨y, y0, thin⟩ := (eventually_mem_nhdsWithin.and (E.eventually_isSlim g (w + reciprocalStep k))).exists
  obtain ⟨Ω, thin⟩ := thin.exists
  obtain ⟨ε, ε0, tiny⟩ := exists_pos_mul_lt p (Transport.cost d (F.centre w) * ω)
  have narrow : w + reciprocalStep k ≤ h + reciprocalStep k := add_le_add le le_rfl
  have within {i j : ℕ} (l : i ≤ j + radius d) : g + i • (w + reciprocalStep k) ≤ g + j • (w + reciprocalStep k) + radius d • (h + reciprocalStep k) := by grw [← narrow, add_assoc, ← add_smul, l]
  filter_upwards [out, thin, ready y0 Ω, ready mem.1 (C * ω), cancels _ (close true).step ε ε0, eventually_all.2 (close · |>.flat), eventually_all.2 fun σ =>
    (eventually_all_finset (Icc (F.centre w - Lat.half d) (F.centre w + Lat.half d + (d + 1)))).2 fun j m => le_unit (tendsto_subspaceDist_gap (g + j • (w + reciprocalStep k)) (Z σ) (V σ))
      ((close σ).gap le_self_add (within (by rw [mem_Icc] at m; unfold radius; omega)) (within (by rw [mem_Icc] at m; unfold radius; omega)))]
    with n ⟨Y, O, r, r0, lies, out⟩ thin ⟨B, small, test⟩ ⟨B', small', test'⟩ cancels flat rows
  have win := Frame.window (F := F) w (k, n); have cv := F.convex_deg (w + reciprocalStep k) n; have u := E.pos n
  have first (σ) := (F.rules w (k, n)).near (Z := Rough.twist (Z σ n) (F.deg g n)) (V := Rough.twist (V σ n) (F.deg g n)) (δ := δ * E.unit n) win test (thin _ le_rfl)
    (Rough.isNear_iff.2 fun 𝔸 _ e a ⟨j, l, q⟩ => Rough.submoduleKoszulLength_twist.trans_le (Rough.isNear_iff.1 ((flat σ).isNear cv (F.convex_le narrow n) (by unfold radius; omega)) 𝔸 e _
      ⟨j, l, by rw [← q, F.deg_add, F.deg_nsmul]; module⟩)) (by
    rintro _ ⟨j, l, rfl⟩ i m _ rfl
    have : Lat.half d ≤ F.centre w := le_add_right le_self_add
    rw [abs_le] at l; obtain ⟨t, e⟩ := Int.eq_ofNat_of_zero_le (a := F.centre w + j + i) (by omega)
    refine le_of_eq_of_le (congrArg (fun a => Rough.subspaceDist ((Z σ n).1 a) ((V σ n).1 a)) ?_) (rows σ t (mem_Icc.2 (by omega)))
    rw [F.deg_add g, F.deg_nsmul, ← natCast_zsmul _ t, ← e]; module)
  let T (i) := (Shear.tw _ _ (-(F.centre w • F.step w (k, n)))).obj (O i)
  have second (σ) := slight (k := F.step w (k, n)) (F.centre w • F.step w (k, n)) (q := Rough.hilbert (F.step w (k, n)) (F.centre w • F.step w (k, n)) (Rough.twist (V σ n) (F.deg g n)) -
      r • (lifted (ν σ n) (T true) - lifted (ν σ n) (T false))) F.big mem (win.am _) cv win.step (Rough.dom_of_le (R := F.centre w + 1) (x := F.centre w) cv (Rough.convex_self _) (by simp)
        |>.congr (by module) (Nat.cast_smul_eq_nsmul ℝ ..)) (out σ) (fun a => by
    rw [Rough.hilbert_twisted (E.isSheaf n) (win.am _) (Rough.convex_of (Rough.convex_nsmul cv (Lat.half d + 2 * F.margin w)) (by rw [Frame.centre]; module)) (F.convex_deg g n), F.deg_add g, F.deg_nsmul]
    simp only [T, Pi.sub_apply, Pi.smul_apply, lifted_twist, add_neg_cancel_right, Rough.shift_apply]; rw [add_right_comm a, add_assoc]) test'
  have third (i) : |r * τ n (lifted (ν true n) (T i) - lifted (ν false n) (T i))| ≤ η * E.unit n := by
    have := Transport.cost_twist_constant_pos d (F.centre w)
    grw [abs_mul, abs_of_nonneg r0, cancels ((lies i).1.twist _) ((lies i).2.1.tw _), Transport.size_tw (A := Y.all.rich H) (F.convex_deg (h + reciprocalStep k) n)
      (Rough.dom_of_le (R := F.centre w) (x := -F.centre w) cv (F.convex_le narrow n) (by simp)), ← tiny]
    linear_combination ε * Transport.cost d (F.centre w) * (lies i).2.2
  simp only [poly, map_smul, smul_eq_mul, ← mul_sub]
  refine Frame.abs_le_of_unit (a := τ n (Rough.hilbert _ _ (Rough.twist (Z true n) _)) - τ n (Rough.hilbert _ _ (Rough.twist (Z false n) _))) ?_
  simp only [Bool.forall_bool, abs_le, map_sub, map_smul, smul_eq_mul] at first second third ⊢
  constructor <;> linarith only [first, second, third, mul_le_mul_of_nonneg_right small (mul_nonneg (F.ruleCostThreshold w).cast_nonneg u.le), mul_le_mul_of_nonneg_right small' u.le]

variable (F) in
def Suits (w h : Point) : Prop := w ≤ h ∧ ∀ j, ((F.axis j).r + 3) • (F.axis j).i.by (w (F.axis j).i) ≤ h

variable (F) in
theorem eventually_testIndistinguishable (w : Point) : ∀ᶠ C : ℝ in atTop, ∀ {E : Stage F} {ν D h g δ} {Z : Bool → E.Sub}, (∀ o ∈ F.wideBox w, Serves ν D Z h g (g + o) δ) → Suits F w h →
    TestIndistinguishable ν D w g Z (C * δ) := by
  obtain ⟨B, test⟩ := exists_test F w
  filter_upwards [eventually_ge_atTop B, eventually_ge_atTop (∑ _ ∈ F.wideBox w, ((exists_jump d).choose_spec.choose + 2) +
    ∑ _ ∈ F.box w, ∑ j with w (F.axis j).i ≠ 0, (2 ^ Rough.koszulPassCostBound ((F.axis j).r + 1) (d + 1) (d + 1) + 2 ^ ((F.axis j).r + 1)))] with C x y E ν D h g δ Z serves suits
  have centre := serves (F.centre w • w) (Frame.mem_grid.2 fun i => ⟨F.centre w, by omega, by simp⟩)
  have ⟨_, _, _, c⟩ := centre.close true; have := c.pos
  refine ⟨fun σ => ?_, fun τ A b k => by have := b.nonneg; grw [test centre suits.1 b k, x]⟩
  grw [← y]; rw [add_mul]; simp only [sum_mul]
  refine add_le_add (sum_le_sum fun o m => ?_) (sum_le_sum fun o m => sum_le_sum fun j _ => ?_)
  · obtain ⟨_, _, _, c⟩ := (serves o m).close σ; exact jump_le (c.size_le (by unfold radius; omega))
  · obtain ⟨_, _, l, c⟩ := (serves o (Frame.box_subset m)).close σ; exact (fault_top ..).trans_le (c.fault_le (by unfold radius; omega) ((suits.2 j).trans l))

end FormsAsCovers.Summit.Products.First
