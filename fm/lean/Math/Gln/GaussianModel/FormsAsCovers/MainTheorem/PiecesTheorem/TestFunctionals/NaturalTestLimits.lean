import Gln.GaussianModel.FormsAsCovers.MainTheorem.PiecesTheorem.TestFunctionals.Limit
import Gln.GaussianModel.FormsAsCovers.MainTheorem.PiecesTheorem.TestFunctionals.AlmostRegularComplex
import Gln.GaussianModel.FormsAsCovers.SheafTests.HeckeRecurrence.SpecialFibreAngles

set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSectionVars false
noncomputable section
namespace FormsAsCovers.Summit.Generic
open CategoryTheory Limits Real RamanujanBound RamanujanBound.Axes RamanujanBound.Axes.Large FormsAsCovers.Language Transport Filter Topology Finset GenericFibreTheory.Rational Robustness.Ranks Grand.GradedComplexes
open FormsAsCovers.Tests.Limit (Lim big Tends)
open FormsAsCovers.Tests.Mods (tw twAdd twZero res row)
open Language.Thick (coh len_coh)
open Transport.Frame (irreg)
open scoped NNReal
variable {G B S : Type} [AddCommGroup G] [DecidableEq G] [Module ℝ G] [Ring B] [SetLike S B] [AddSubgroupClass S B] {𝒜 : G → S} [GradedRing 𝒜] {r a b N : ℕ} [NeZero r]
  {𝔸 : Axes 𝒜 r} {A : Rich 𝔸} {κ : Kind 𝒜} {h : G} {C : ℝ}

section
variable {R : Type} [Ring R] [Algebra ℚ R] [BigLength R] {σ : Stability (𝔸.Mod R)} {E : 𝔸.Mod R} {y z : Form 𝒜}

theorem kills_iff : Kills y (𝟙 E.obj) ↔ Shear.sec y.cen y.g E = 0 := kills_id.trans ⟨fun e => ObjectProperty.hom_ext _ e, congrArg InducedCategory.Hom.hom⟩

theorem IsNatural.add {t : Test 𝔸} {X Z : 𝔸.Mod R} (p : IsNatural A κ h t) (e : IsExt X E Z) (x : κ.Has h X) (y : κ.Has h E) (z : κ.Has h Z) : t E = t X + t Z :=
  eq_of_forall_dist_le fun ε pos => by
    obtain ⟨δ, pos, le⟩ := exists_pos_mul_lt pos (size h X + size h E + size h Z)
    obtain ⟨s, pw, near⟩ := p
    obtain ⟨n, near⟩ := near δ pos
    have a := abs_le.1 (near x); have b := abs_le.1 (near y); have c := abs_le.1 (near z); have := (sum_congr (s₁ := range n) rfl fun l _ => (pw l).add R e x y z).trans sum_add_distrib
    exact abs_le.2 ⟨by linarith [a.2, b.1, c.2], by linarith [a.1, b.2, c.1]⟩

theorem isoError_act {M V : GrMod 𝒜 (Spaces R)} (e : M ≅ V) (a b s) : isoError (V.act a b s) = isoError (M.act a b s) := by
  have := (GrMod.isIso_iff e.hom).1 inferInstance
  rw [isoError_eq, isoError_eq, ← rank_epi_comp (e.hom.app a), ← e.hom.comm, rank_comp_mono, len_congr (asIso (e.hom.app a)), len_congr (asIso (e.hom.app b))]

theorem loose_tw (am : IsAmple A h) (k : κ.loose.Has h E) (g) : κ.loose.Has h ((tw g).obj E) := by
  obtain ⟨K, dom⟩ := (am.eventually g).exists
  refine ⟨squeeze_zero (fun _ => thin_nonneg ..) (fun θ => ?_) (by simpa using k.thick.const_mul (cost r K)), nofun, fun y m => isIso_sec.2 fun a => ?_⟩
  · exact thin_le_of (mul_nonneg (cost_twist_constant_pos r K).le (thin_nonneg ..)) fun s u m =>
      (loss_tw am.nef dom ..).trans (mul_le_mul_of_nonneg_left (loss_le_thin u m) (cost_twist_constant_pos r K).le)
  · exact (lossAt_tw ..).trans_le (add_right_comm a g y.g ▸ isIso_sec.1 (k.unit y m) (a + g))

theorem exists_link (w : IsWindow A h a b N C σ) (small : κ.Small A ((2 * C)⁻¹ • h)) (has : κ.Has h E) (ty : σ.Turns σ.toSlicing (tw y.g).obj (1 / 20))
    (tz : σ.Turns σ.toSlicing (tw z.g).obj (1 / 20)) (n : σ.Between (-(1 / 5)) (1 / 4) E) (b : σ.below (1 / 4) ((tw (-y.g)).obj E)) (k : Kills (y * z) (𝟙 E.obj)) :
    ∃ I Q K, IsExt I E Q ∧ IsExt ((tw (-y.g)).obj E) I K ∧ σ.below (-(1 / 2)) K ∧ σ.above (-(1 / 5)) I ∧ σ.Between (-2) (1 / 2) Q ∧ Kills y (𝟙 Q.obj) ∧ Kills z (𝟙 I.obj) ∧
      (κ.Has h I ∧ κ.Has h Q) ∧ κ.Under h ((4 * C) • (κ.gauge h · E)) I ∧ κ.Under h ((4 * C) • (κ.gauge h · E)) Q := by
  have := pi_gt_three
  have e : (tw y.g).obj ((tw (-y.g)).obj E) ≅ E := twAdd E rfl ≪≫ twZero _ (neg_add_cancel _)
  have c := σ.cuts (-(1 / 2)) (res y ((tw (-y.g)).obj E))
  obtain ⟨I, t, u, k, k'⟩ := Tests.Mods.kills_image (θ := -(1 / 2)) (ε := 1 / 20) (ty.above c.above) (tz.above c.above) (tz.above (n.above.of_iso e.symm)).mono
    (by norm_num) (by linarith) b.mono (n.above.of_iso e.symm).mono (Tests.Mods.kills_twist_obj.2 k)
  replace t := t.iso₂ e
  have lo : σ.below (1 / 4) I := u.below₂ b c.below.mono
  have loose := (w.loose_cut (κ := κ) small.2 c ((loose_tw w.ample has.loose _).of_le has.loose fun _ m => m.le₃ ((Tests.Mods.ext_res y _).iso₂ e))).2
  exact ⟨I, _, _, t, u, c.below, t.above₁ n.above c.above, ⟨c.above.mono, (t.below₃ (θ := 1 / 4) lo n.below).mono⟩, k, k',
    w.has_of_gap small t has (has.loose.of_le loose fun _ m => m.le₁ t) lo c.above, w.under_cut t lo.mono c.above fun _ _ => le_rfl⟩

end

variable {I : Type} {R : I → Type} [∀ i, Ring (R i)] [∀ i, Algebra ℚ (R i)] [∀ i, BigLength (R i)] {U : Ultrafilter I} {c : I → ℝ≥0} {E F : ∀ i, 𝔸.Mod (R i)}
  {σ : ∀ i, Stability (𝔸.Mod (R i))} {X : ∀ L : Lim R U c, 𝔸.Large L.S} {ω : ℝ → ℝ} {t : Test 𝔸}

theorem tendsto_tsum {f : I → ℤ → ℝ} {g : ℤ → ℝ} {n : ℕ} (z : ∀ i (j : ℤ), n < |j| → f i j = 0) (t : ∀ j, Tendsto (fun i => c i * f i j) U (𝓝 (g j))) :
    Tendsto (fun i => c i * ∑' j, f i j) U (𝓝 (∑' j, g j)) := by
  have e {f : ℤ → ℝ} (z : ∀ j : ℤ, n < |j| → f j = 0) : ∑' j, f j = ∑ j ∈ Icc (-n : ℤ) n, f j := tsum_eq_sum fun j l => z j (by rwa [← not_le, abs_le, ← mem_Icc])
  simp only [fun i => e (z i), e fun j l => tendsto_nhds_unique (t j) (by simp [z _ j l]), mul_sum]
  exact tendsto_finsetSum _ fun j _ => t j

variable (κ h U c E) in
structure IsLimit {S : Type} [Ring S] [BigLength S] (Q : 𝔸.Mod S) : Prop where
  has : κ.Has h Q
  chi (a : G) : Tendsto (fun i => c i * (E i).obj.chi a) U (𝓝 (Q.obj.chi a))
  irreg (a : G) : Tendsto (fun i => c i * irreg (E i) a) U (𝓝 (irreg Q a))
  gauge {θ x : ℝ} : (∀ i, c i * κ.gauge h θ (E i) ≤ x) → κ.gauge h θ Q ≤ x

variable (κ h c E ω) in
def AreUnder : Prop := ∀ θ ∈ Set.Icc 0 1, ∀ i, c i * κ.gauge h θ (E i) ≤ ω θ

theorem size_le_gauge {S : Type} [Ring S] [BigLength S] (Q : 𝔸.Mod S) : size h Q ≤ κ.gauge h 1 Q := le_add_of_nonneg_of_le (thin_nonneg ..) (one_mul _).ge

theorem AreUnder.size (u : AreUnder κ h c E ω) (i) : c i * size h (E i) ≤ ω 1 := by grw [size_le_gauge (κ := κ), u 1 (by simp)]

theorem AreUnder.mul (u : AreUnder κ h c E ω) (p : 0 ≤ C) (l : ∀ i, κ.Under h (C • (κ.gauge h · (E i))) (F i)) : AreUnder κ h c F (C * ω ·) := fun θ m i => by
  grw [l i θ m, Pi.smul_apply, smul_eq_mul, mul_left_comm, u θ m]

theorem AreUnder.bounded (u : AreUnder κ h c E ω) (am : IsAmple A h) (j a) : ∃ m : ℝ, ∀ᶠ i in U, c i * len ((coh j (E i)).obj a) ≤ m :=
  let ⟨K, dom⟩ := (am.eventually a).exists; have := cost_twist_constant_pos r K
  ⟨cost r K * ω 1, .of_forall fun i => by grw [len_le_row, row_le am.nef dom, mul_left_comm, u.size]⟩

theorem AreUnder.measures (u : AreUnder κ h c E ω) (am : IsAmple A h) (j) : ∀ᶠ L in big R U c, Measures L fun i => coh j (E i) := eventually_measures (u.bounded am j)

theorem eventually_big {ι : Type} {p : ι → Lim R U c → Prop} (k : ∀ j, ∀ᶠ L in big R U c, p j L) : ∀ᶠ L in big R U c, ∀ j, p j L := by
  choose x k using fun j => eventually_atTop.1 (eventually_comap.1 (k j))
  exact eventually_comap.2 ((eventually_ge_atTop (Cardinal.sum x)).mono fun y l L e j => k j y ((Cardinal.le_sum x j).trans l) L e)

variable [HasStandard 𝔸] (w : ∀ i, IsWindow A h a b N C (σ i)) (am : IsAmple A h)
include w am

theorem isLimit (k : Tends (fun i => (E i).obj) X) (has : ∀ i, κ.Has h (E i)) (n : ∀ i, (σ i).Between (-2) (1 / 2) (E i)) (u : AreUnder κ h c E ω)
    (lim : Tendsto ω (𝓝[>] 0) (𝓝 0)) : ∀ᶠ L in big R U c, ∃ fin, IsLimit κ h U c E (⟨X L, fin⟩ : 𝔸.Mod L.S) := by
  choose m amp using bounded_degrees a b N A h C
  have zero (x i) (j : ℤ) (l : m x < |j|) : len ((coh j (E i)).obj x) = 0 := by rw [len_coh, amp x (w i) (n i) j l]; rfl
  obtain ⟨K, dom⟩ := (am.eventually 𝔸.h).exists
  have := cost_twist_constant_pos r K
  filter_upwards [k.chi (b := cost r K * ω 1) (.of_forall fun i => by grw [← size_polar, size_le am.nef dom, mul_left_comm, u.size]) fun x => ⟨_, fun i => amp x (w i) (n i)⟩,
    eventually_big (eventually_coh k), eventually_big (u.measures am), eventually_big fun y : κ.kill => k.kills fun i => kills_iff.2 ((has i).kill y y.2)]
    with L ⟨fin, chi⟩ iso ms kill
  replace iso (j) := (iso j fin (ms j)).some
  have rows (j x) := len_congr ((GrMod.eval _ _ x).mapIso (iso j)).symm ▸ (ms j).tendsto_len x
  have loss (x y s) : Tendsto (fun i => c i * lossAt x y s (E i)) U (𝓝 (lossAt x y s (⟨X L, fin⟩ : 𝔸.Mod L.S))) := by
    simp only [← (hasSum_lossAt ..).tsum_eq]
    refine tendsto_tsum (n := m x + m y) (fun i j l => (isoError_nonneg _).antisymm' ?_) fun j => isoError_act (iso j) x y s ▸ (ms j).tendsto_loss x y s
    rw [isoError_eq, zero x i j (by omega), zero y i j (by omega)]; simpa using len_nonneg _
  have total (x) := tendsto_tsum (zero x) (rows · x)
  have size : Tendsto (fun i => c i * size h (E i)) U (𝓝 (size h (⟨X L, fin⟩ : 𝔸.Mod L.S))) := by
    simp only [Transport.size, mul_sum]; exact tendsto_finsetSum _ fun _ _ => total _
  have gauge {θ x} (l : ∀ i, c i * κ.gauge h θ (E i) ≤ x) : κ.gauge h θ (⟨X L, fin⟩ : 𝔸.Mod L.S) ≤ x := by
    have key {f : I → ℝ} {y} (t : Tendsto (fun i => c i * f i) U (𝓝 y)) (le : ∀ i, f i ≤ thin κ.U h (θ • h) (E i)) := le_sub_iff_add_le.2 <|
      le_of_tendsto' (t.add (size.const_mul θ)) fun i => le_trans (by grw [le, Kind.gauge]; linarith) (l i)
    refine le_sub_iff_add_le.1 (thin_le_of (key (f := 0) (by simp) fun _ => thin_nonneg ..) fun s u m => key ?_ fun _ => loss_le_thin u m)
    simp only [loss_eq_sum, mul_sum]; exact tendsto_finsetSum _ fun _ _ => loss ..
  refine ⟨fin, ⟨squeeze_zero' (.of_forall fun _ => thin_nonneg ..) (eventually_of_mem (Icc_mem_nhdsGT one_pos) fun θ m =>
    (le_add_of_nonneg_right (mul_nonneg m.1 (size_nonneg ..))).trans (gauge (u θ m))) lim, fun y m => kills_iff.1 (kill ⟨y, m⟩), fun y m => isIso_sec.2 fun x =>
      le_of_tendsto' (loss ..) fun i => mul_nonpos_of_nonneg_of_nonpos (c i).2 (isIso_sec.1 ((has i).unit y m) x)⟩, chi, fun x => ?_, gauge⟩
  simp only [irreg, ← (hasSum_row ..).tsum_eq, mul_sub]; exact (total x).sub (rows 0 x)

variable (one : 1 ≤ C) (small : κ.Small A ((80 * C)⁻¹ • h)) (k : Tends (fun i => (E i).obj) X) (has : ∀ i, κ.Has h (E i)) (n : ∀ i, (σ i).Between (-(1 / 5)) (1 / 5) (E i))
  (u : AreUnder κ h c E ω) (lim : Tendsto ω (𝓝[>] 0) (𝓝 0))
include one small k has n u lim

theorem IsPiecewise.tendsto (p : IsPiecewise A κ h t) : ∀ᶠ L in big R U c, ∀ fin, Tendsto (fun i => c i * t (E i)) U (𝓝 (t (⟨X L, fin⟩ : 𝔸.Mod L.S))) := by
  have := pi_gt_three
  obtain ⟨z, mz, chain⟩ := p.chain
  obtain ⟨m, y, d, e, dom, dvd, deg⟩ := chain _ (by positivity) (small.1 z mz)
  have turn (q) {i j} (x : i ≤ m) (y : j ≤ m) {g} (e : d i - d j = g) : (σ q).Turns (σ q).toSlicing (tw g).obj (1 / 20) := by
    convert (w q).turns (δ := 4 * (80 * C)⁻¹) (g := g) (by positivity) (((dom i x).add (dom j y).neg).congr (by module) (by rw [← e, sub_eq_add_neg])) using 1
    all_goals first | rfl | field
  suffices ∀ j ≤ m, ∀ {E : ∀ i, 𝔸.Mod (R i)} {X : ∀ L : Lim R U c, 𝔸.Large L.S} {ω}, Tends (fun i => (E i).obj) X → AreUnder κ h c E ω → Tendsto ω (𝓝[>] 0) (𝓝 0) →
      (∀ q, κ.Has h (E q) ∧ (σ q).above (-(1 / 5)) (E q) ∧ (∀ i, j ≤ i → i ≤ m → (σ q).below (1 / 4) ((tw (d j - d i)).obj (E q))) ∧ Kills (∏ i ∈ Ico j m, y i) (𝟙 (E q).obj)) →
      ∀ᶠ L in big R U c, ∃ fin, κ.Has h (⟨X L, fin⟩ : 𝔸.Mod L.S) ∧ Tendsto (fun i => c i * t (E i)) U (𝓝 (t (⟨X L, fin⟩ : 𝔸.Mod L.S))) from
    (this 0 m.zero_le k u lim fun q => ⟨has q, (n q).above, fun i _ l => ((turn q m.zero_le l rfl).below (n q).below).mono,
      (kills_iff.2 ((has q).kill z mz)).of_dvd (by rwa [← range_eq_Ico])⟩).mono fun _ k _ => k.2.2
  clear k has n u lim
  intro j le
  induction le using Nat.decreasingInduction with
  | self =>
    intro E X ω k _ _ all
    have z (q) : IsZero (E q).obj := (Tests.Mods.avoids_one _).isZero (Tests.Mods.nil_of_kills ((all q).2.2.2.of_dvd (by simp)))
    have zero {S : Type} [Ring S] [Algebra ℚ S] [BigLength S] {Q : 𝔸.Mod S} (z : IsZero Q.obj) : t Q = 0 :=
      have z := FinPart.isZero_iff.2 z; left_eq_add.1 (p.add S (.id_zero Q z) (.zero z) (.zero z) (.zero z))
    exact (k.isZero z).mono fun L y => let ⟨Z, o⟩ := HasZeroObject.zero (C := 𝔸.Mod L.S)
      ⟨isFin.of_iso Z.2 ((FinPart.isZero_iff.1 o).iso y), .zero (FinPart.isZero_iff.2 y), by rw [zero (Q := ⟨_, _⟩) y]; simp [fun q => zero (z q)]⟩
  | of_succ j le ih =>
    intro E X ω k u lim all
    choose has hi lo kill using all
    have n (q) : (σ q).Between (-(1 / 5)) (1 / 4) (E q) := ⟨hi q, (lo q j le_rfl le.le).of_iso (twZero _ (sub_self _))⟩
    have next : d j - d (j + 1) = -(y j).g := by rw [e, neg_sub]
    have rest : d m - d (j + 1) = (∏ i ∈ Ico (j + 1) m, y i).g := by
      have : (∏ i ∈ range (j + 1), y i).g + (∏ i ∈ Ico (j + 1) m, y i).g = _ := congrArg Form.g (prod_range_mul_prod_Ico y le)
      rw [Tests.Mods.Respects.prod_g e, Tests.Mods.Respects.prod_g e] at this
      rw [eq_sub_of_add_eq' this]; abel
    choose J Q K ext ext' bK aJ nQ kQ kJ hs uJ uQ using fun q => exists_link (w q) (small.mono am.nef (by gcongr; norm_num)) (has q) (turn q le le.le (e j).symm)
      (turn q le_rfl le rest) (n q) (next ▸ lo q (j + 1) j.le_succ le) (prod_eq_prod_Ico_succ_bot le y ▸ kill q)
    obtain ⟨X₁, X₂, k₁, k₂, tri⟩ := k.ext fun q => FinPart.isExt_iff.1 (ext q)
    have lim' : Tendsto (4 * C * ω ·) (𝓝[>] 0) (𝓝 0) := by simpa using lim.const_mul (4 * C)
    filter_upwards [tri, isLimit w am k has (fun q => (n q).mono) u lim, isLimit w am k₂ (hs · |>.2) nQ (u.mul (by positivity) uQ) lim', ih k₁ (u.mul (by positivity) uJ) lim'
      fun q => ⟨(hs q).1, aJ q, fun i x z => ((ext' q).map (tw _)).below₂ ((lo q i (by omega) z).of_iso (twAdd _ (by rw [← next, sub_add_sub_cancel])).symm)
        ((turn q le z rfl).below (bK q)).mono, kJ q⟩, k₂.kills kQ] with L tri ⟨f, l⟩ ⟨f₂, l₂⟩ ⟨f₁, h₁, t₁⟩ z
    obtain ⟨g, eq⟩ := deg j
    refine ⟨f, l.has, ?_⟩
    rw [p.add L.S (X := ⟨_, f₁⟩) (Y := ⟨_, f⟩) (Z := ⟨_, f₂⟩) (FinPart.isExt_iff.2 tri) h₁ l.has l₂.has, eq l₂.has z]
    refine (t₁.add (tendsto_finsetSum _ fun a _ => (l₂.chi a).const_mul _)).congr fun q => ?_
    simp only [p.add _ (ext q) (hs q).1 (has q) (hs q).2, eq (hs q).2 (kQ q), Finsupp.sum, mul_add, mul_sum, mul_left_comm (g _)]

theorem IsNatural.tendsto (p : IsNatural A κ h t) :
    ∀ᶠ L in big R U c, ∃ fin, IsLimit κ h U c E (⟨X L, fin⟩ : 𝔸.Mod L.S) ∧ Tendsto (fun i => c i * t (E i)) U (𝓝 (t (⟨X L, fin⟩ : 𝔸.Mod L.S))) := by
  obtain ⟨s, pw, near⟩ := p
  filter_upwards [isLimit w am k has (fun q => (n q).mono) u lim, eventually_big fun l => (pw l).tendsto w am one small k has n u lim] with L ⟨fin, l⟩ all
  refine ⟨fin, l, Metric.tendsto_nhds.2 fun ε p => ?_⟩
  obtain ⟨δ, pos, le⟩ := exists_pos_mul_lt (div_pos p three_pos) (ω 1)
  obtain ⟨m, near⟩ := near δ pos
  filter_upwards [Metric.tendsto_nhds.1 (tendsto_finsetSum (range m) fun l _ => all l fin) _ (div_pos p three_pos)] with i x
  have y := near l.has
  grw [size_le_gauge (κ := κ), l.gauge (u 1 (by simp))] at y
  rw [← mul_sum] at x
  have z : |c i * t (E i) - c i * ∑ l ∈ range m, s l (E i)| ≤ δ * ω 1 := by grw [← mul_sub, abs_mul, NNReal.abs_eq, near (has i), mul_left_comm, u.size]
  rw [Real.dist_eq, abs_lt] at x ⊢; rw [abs_le] at y z
  constructor <;> linarith [x.1, x.2, y.1, y.2, z.1, z.2]

end FormsAsCovers.Summit.Generic
