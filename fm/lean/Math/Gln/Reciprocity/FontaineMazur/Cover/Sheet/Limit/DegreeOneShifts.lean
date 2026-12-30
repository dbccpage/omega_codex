import Gln.Reciprocity.FontaineMazur.Cover.Sheet.Limit.SmallSubspaces
import Gln.Reciprocity.FontaineMazur.Cover.WeakCurve.BaseDivisors
import Gln.Reciprocity.FontaineMazur.Cover.Divisor.TestFunctions
import Gln.Reciprocity.FontaineMazur.BaseCurve.Construction.Density
import Gln.Reciprocity.FontaineMazur.BaseCurve.Construction.Translation
import Gln.Reciprocity.FontaineMazur.WeilPairing.QuadraticForm
import Gln.Reciprocity.FontaineMazur.WeilPairing.SmoothFunctions.Plateau

noncomputable section

open MeasureTheory Real Set Filter Topology MetricLattice

namespace FontaineMazurTheory.Cover.Sheet

variable {K : Type} [Group K] [SheetGroup K] {Λ : DepthSpace} {P : PrimeDepths Λ} {law : FrobeniusLaw K}
  {V : Places P law} {E W T : Bundle Λ}

def unitTest : ℝ → ℝ := (Weil.exists_test_deg_eq_one one_pos).choose

theorem isTest_unitTest : Weil.IsTest unitTest := (Weil.exists_test_deg_eq_one one_pos).choose_spec.1

@[simp] theorem deg_unitTest : Weil.deg unitTest = 1 := (Weil.exists_test_deg_eq_one one_pos).choose_spec.2.2.1

theorem isDivisor_unitTest {d e : ℝ} (le : e ≤ d) : BaseCurve.IsDivisor ((d - e) • unitTest) :=
  .smul (.of_isTest isTest_unitTest (Weil.exists_test_deg_eq_one one_pos).choose_spec.2.1) (sub_nonneg.2 le)

def shiftSub (d : ℝ) (S : (Pt K → ℝ) → E.Sub) (e : ℝ) : E.Sub := S (base ((d - e) • unitTest))

def behind (d : ℝ) (S : (Pt K → ℝ) → E.Sub) (e u : ℝ) (c : ℝ → ℝ) : E.Sub := S (base ((d - e) • unitTest + translate u c))

theorem eventually_const_le_mul_exp (a : ℝ) {ε : ℝ} (pos : 0 < ε) : ∀ᶠ u in atTop, a ≤ ε * exp u :=
  (tendsto_exp_atTop.const_mul_atTop pos).eventually_ge_atTop a

section

variable {d e e' u ε : ℝ} {S : (Pt K → ℝ) → E.Sub} {c c' : ℝ → ℝ} (hS : IsPrecurve V d S) (le : e ≤ d)
include le

theorem deg_unitTest_add (hc : BaseCurve.IsDivisor c) : Weil.deg ((d - e) • unitTest + translate u c) = d - e + Weil.deg c := by
  rw [(isDivisor_unitTest le).deg_add (hc.translate u), Weil.deg_smul, deg_unitTest, mul_one, Weil.deg_translate]

include hS

theorem val_shiftSub (he : 0 ≤ e) : d * val (shiftSub d S e) = e := by
  rw [shiftSub, hS.val_base (isDivisor_unitTest le).2 (isDivisor_unitTest le).1, Weil.deg_smul]
  simpa

theorem shiftSub_mono (le' : e' ≤ e) : shiftSub d S e' ≤ shiftSub d S e := by
  rw [shiftSub, ← sub_add_sub_cancel d e e', add_smul]
  exact hS.add_le_left (isDivisor_unitTest le).base (isDivisor_unitTest le').base

theorem val_behind (hc : BaseCurve.IsDivisor c) : d * val (behind d S e u c) = max (e - Weil.deg c) 0 := by
  have div := (isDivisor_unitTest le).add (hc.translate u)
  rw [behind, hS.val_base div.2 div.1, deg_unitTest_add le hc]
  congr 1; ring

theorem behind_le (hc : BaseCurve.IsDivisor c) : behind d S e u c ≤ shiftSub d S e :=
  hS.add_le_left (isDivisor_unitTest le).base (hc.translate u).base

theorem behind_sup (hc : BaseCurve.IsDivisor c) (hc' : BaseCurve.IsDivisor c') :
    behind d S e u (c ⊔ c') = behind d S e u c ⊓ behind d S e u c' :=
  (congrArg S (funext fun _ => add_max ..)).trans (hS.map_sup ((isDivisor_unitTest le).add (hc.translate u)).base
    ((isDivisor_unitTest le).add (hc'.translate u)).base)

theorem dist_behind (hc : BaseCurve.IsDivisor c) (hc' : BaseCurve.IsDivisor c') :
    d * dist (behind d S e u c) (behind d S e u c') ≤ ∫ v, |c v - c' v| := by
  rw [dist_eq_val_add_sub, ← behind_sup hS le hc hc']
  linarith [val_behind (u := u) hS le hc, val_behind (u := u) hS le hc', val_behind (u := u) hS le (hc.sup hc'),
    hc.dim_gap_le hc' e]

theorem eventually_behind_eq (hc : Weil.IsTest c) (h0 : 0 ≤ c) :
    ∀ᶠ u in atTop, behind d S e u c = shiftSub d S e ⊓ S (base (translate u c)) := by
  obtain ⟨a, ha⟩ := (isTest_unitTest.smul (d - e)).hasCompactSupport.isCompact.bddAbove
  obtain ⟨b, hb⟩ := hc.hasCompactSupport.isCompact.bddBelow
  filter_upwards [eventually_gt_atTop (a - b)] with u hu
  refine hS.map_add (isDivisor_unitTest le).base ((BaseCurve.IsDivisor.of_isTest hc h0).translate u).base fun x => ?_
  by_contra! h
  have : x.u ≤ a := ha (subset_tsupport _ h.1)
  have : b ≤ x.u - u := hb (subset_tsupport c h.2)
  linarith

theorem eventually_shiftSub_sup (hc : Weil.IsTest c) (h0 : 0 ≤ c) (room : Weil.deg c ≤ e) :
    ∀ᶠ u in atTop, shiftSub d S e ⊔ S (base (translate u c)) = ⊤ := by
  have div := BaseCurve.IsDivisor.of_isTest hc h0
  filter_upwards [eventually_behind_eq hS le hc h0] with u eq
  refine eq_of_le_of_val_le le_top (le_of_mul_le_mul_left ?_ hS.pos)
  have a := val_behind (u := u) hS le div
  have b := hS.le_val (div.translate u).base
  rw [eq, max_eq_left (by linarith)] at a
  rw [deg_base, Weil.deg_translate] at b
  rw [Bundle.val_top, hS.dim_eq]
  linarith [val_shiftSub hS le (div.deg_nonneg.trans room),
    congrArg (d * ·) (val_sup_add_val_inf (shiftSub d S e) (S (base (translate u c))))]

theorem eventually_degGE_behind (hc : Weil.IsTest c) (h0 : 0 ≤ c) (room : Weil.deg c ≤ e) (pos : 0 < ε) :
    ∀ᶠ u in atTop, (behind d S e u c).DegGE (-(((e - Weil.deg c) * Weil.wt c + 2 * Weil.Q c + ε) * exp u / d)) := by
  have div := BaseCurve.IsDivisor.of_isTest hc h0
  have reg := (isTest_unitTest.smul (d - e)).regular
  filter_upwards [eventually_const_le_mul_exp ((e - Weil.deg c) * Weil.wt ((d - e) • unitTest) +
    2 * Weil.Q ((d - e) • unitTest)) pos] with u hu
  have reg' := hc.regular.translate u
  refine (hS.degGE_base (reg.add reg') ((isDivisor_unitTest le).add (div.translate u)).1
    (by rw [deg_unitTest_add le div]; linarith)).mono (neg_le_neg (div_le_div_of_nonneg_right ?_ hS.pos.le))
  rw [BaseCurve.exactHeight, deg_unitTest_add le div, Weil.wt_add reg reg', Weil.wt_translate]
  linarith [Weil.Q_add_le reg reg', Weil.Q_translate u c]

end

instance instNeBotProdNatRealCurryAtTop : ((atTop : Filter ℕ).curry (atTop : Filter ℝ)).NeBot :=
  frequently_true_iff_neBot _ |>.1 ((frequently_curry_iff _).2 (.of_forall fun _ => .of_forall fun _ => trivial))

def towerScales : Scales (ℕ × ℝ) := .ofFilter (atTop.curry atTop) (fun i => exp i.2) (fun _ => exp_pos _)
  ⟨Prod.fst, tendsto_fst.mono_left curry_le_prod⟩

@[simp] theorem towerScales_factor (i : ℕ × ℝ) : towerScales.factor i = exp i.2 := rfl

theorem eventually_tower {p : ℕ × ℝ → Prop} (h : ∀ᶠ n in atTop, ∀ᶠ u in atTop, p (n, u)) : ∀ᶠ i in towerScales.filter, p i :=
  Scales.ofFilter_le _ _ _ _ (eventually_curry_iff.2 h)

instance : towerScales.IsFar :=
  ⟨tendsto_atTop.2 fun a => eventually_tower (.of_forall fun _ => tendsto_exp_atTop.eventually_ge_atTop a)⟩

theorem SpreadLimit.exists_baseCurve {Λ' : DepthSpace} {E' : Bundle Λ'} [IsSpace E'] {φ : DepthHom Λ Λ'} {d : ℕ → ℝ}
    {S : ℕ → (Pt K → ℝ) → E.Sub} (hS : ∀ n, IsPrecurve V (d n) (S n)) (le : ∀ n, 1 ≤ d n)
    (A : SpreadLimit towerScales (fun i => d i.1) (fun i => shiftSub (d i.1) (S i.1) 1) E' φ) :
    ∃ B, IsBaseCurve (P.map φ) B ∧ ∀ {c}, BaseCurve.IsDivisor c → A.Lim (fun i => behind (d i.1) (S i.1) 1 i.2 c) (B c) := by
  have lim c (hc : BaseCurve.IsDivisor c) : ∃ B, A.Lim (fun i => behind (d i.1) (S i.1) 1 i.2 c) B := by
    refine A.exists_lim (fun i => behind_le (hS _) (le _) hc) fun ε pos => ?_
    obtain ⟨g, hg, g0, near⟩ := hc.exists_test_near pos
    have div := BaseCurve.IsDivisor.of_isTest hg g0
    have near n u := (dist_behind (u := u) (hS n) (le n) div hc).trans near
    rcases le_total (Weil.deg g) 1 with room | big
    · exact ⟨_, eventually_tower (.of_forall fun n =>
        (eventually_degGE_behind (hS n) (le n) hg g0 room one_pos).mono fun u h => ⟨_, near n u, h⟩)⟩
    · refine ⟨0, .of_forall fun i => ⟨_, near _ _, ?_⟩⟩
      have sum := (isDivisor_unitTest (le i.1)).add (div.translate i.2)
      rw [behind, (hS _).base_eq_bot sum.2 sum.1 (by rw [deg_unitTest_add (le _) div]; linarith)]
      exact ⟨.bot, by simp⟩
  choose! B lim using lim
  have add (n u) (L D : ℝ → ℝ) : behind (d n) (S n) 1 u (L + D) =
      S n (base ((d n - 1) • unitTest + translate u L + translate u D)) := by rw [add_assoc]; rfl
  refine ⟨B, ⟨inferInstance, fun hD => ?_, fun hD hD' => ?_, fun {p L D D' j δ} hp hL hD hD' hj hδ dom => ?_,
    fun {p L D D' δ} hp hL hD hD' hδ apart => ?_, 2, fun D hD h0 lt => ?_⟩, lim _⟩
  · rw [IsSpace.dim_eq]
    exact tendsto_nhds_unique (A.tendsto_val (lim _ hD)) (tendsto_const_nhds.congr fun i => (val_behind (hS _) (le _) hD).symm)
  · exact A.eq (lim _ (hD.sup hD')) (A.inf (lim _ hD) (lim _ hD')) fun ε pos => .of_forall fun i => by
      simpa [behind_sup (hS _) (le _) hD hD'] using pos.le
  · rw [← lengthMod_eq_zero_iff, show δ • P.map φ p = φ (δ • P p) from (map_smul φ ..).symm]
    refine tendsto_nhds_unique (A.tendsto_lengthMod (smul_nonneg hδ.le (P.nonneg p)) (lim _ (hL.add hD)) (lim _ (hL.add hD')))
      (tendsto_const_nhds.congr fun i => ?_)
    rw [add, add, smul_smul, towerScales_factor, mul_comm _ δ, lengthMod_eq_zero_iff.2 ((hS _).fermat_base hp
      ((isDivisor_unitTest (le _)).add (hL.translate _)) (hD.translate _) (hD'.translate _) hj (by positivity)
      (dom.translate i.2)), mul_zero, zero_div]
  · rw [show δ • P.map φ p = φ (δ • P p) from (map_smul φ ..).symm]
    refine tendsto_nhds_unique (A.tendsto_contact (lim _ (hL.add hD)) (lim _ (hL.add hD')) (smul_nonneg hδ.le (P.nonneg p)))
      (tendsto_const_nhds.congr fun i => ?_)
    rw [add, add, smul_smul, towerScales_factor, (hS _).unramified_base hp ((isDivisor_unitTest (le _)).add (hL.translate _))
      (hD.translate _) (hD'.translate _) (by positivity) (apart.translate i.2), mul_zero, zero_div]
  · rw [IsSpace.dim_eq] at lt ⊢
    have key ε (pos : 0 < ε) : (B D).DegGE (-((1 - Weil.deg D) * Weil.wt D + 2 * Weil.Q D + ε)) := by
      obtain ⟨Y, near, deg⟩ := A.exists_near (ε := 0) (lim _ (.of_isTest hD h0)) (eventually_tower (.of_forall fun n =>
        (eventually_degGE_behind (hS n) (le n) hD h0 lt.le pos).mono fun u h => ⟨_, by simp, h⟩))
      exact dist_le_zero.1 near ▸ deg
    exact ⟨(key 1 one_pos).1, le_of_forall_pos_le_add fun ε pos => by linarith [(key ε pos).2]⟩

end FontaineMazurTheory.Cover.Sheet
