import Gln.GaussianModel.RankTwo.Planes.Words.ShadowExistence
import Gln.GaussianModel.RankTwo.Planes.Words.DiagonalShadowHeight
import Gln.GaussianModel.RankTwo.Planes.Shadows.DirectSum
import Gln.GaussianModel.MaassForms.HardSubspace.Existence

noncomputable section
namespace RankTwoForms.Planes.Letters
open GaussianFoundations GaussianFoundations.Flag GaussianFoundations.Nullstellensatz GaussianFoundations.Galois Lin.Sub Finset Diagonal MeasureTheory
open RankTwoForms.Planes.Shadow (hat Span IsLiouvilleReduction sum_le_of_obeysLiouville rk_inf_le_spec)
open Maass (Scale AllFields)
open scoped BigOperators
variable {τ : Scale} {L : Lin} [World L] (W : AllFields τ L) {S J : Set Site}

namespace Diagonal
variable {T B : Type} [Fintype T] [Nonempty T] {h : ℝ}

section
variable {K : Lin} [Ranked K] (a b : GaussianFoundations.Flag (K.Sub T))

def energy : ℝ := ‖a‖ ^ 2 / Fintype.card T
def gap : ℝ := (‖a‖ ^ 2 - pair a b) / Fintype.card T

omit [Nonempty T] in
theorem gap_add : gap a b + gap b a = d2 a b ^ 2 / Fintype.card T := by rw [gap, gap, d2_sq, Flag.pair_comm]; ring

omit [Nonempty T] in
theorem gap_spec : 0 ≤ gap a b + gap b a ∧ gap a b - gap b a = energy a - energy b :=
  ⟨gap_add a b ▸ by positivity, by rw [gap, gap, energy, energy, Flag.pair_comm]; ring⟩

theorem sq_dist_le (c d) : (dist a d / Fintype.card T) ^ 2 ≤ 3 * (gap a b + gap b a + (gap b c + gap c b) + (gap c d + gap d c)) := by
  grw [gap_add, gap_add, gap_add, div_pow, dist_sq_le, rk_top, Nat.card_eq_fintype_card]
  have := pow_le_pow_left₀ (d2_nonneg a d) ((d2_triangle a c d).trans (add_le_add (d2_triangle a b c) le_rfl)) 2
  field_simp; linarith [sq_nonneg (d2 a b - d2 b c), sq_nonneg (d2 a b - d2 c d), sq_nonneg (d2 b c - d2 c d)]

variable {a b} (s : a.LawSupportedIn (Set.Icc 0 1))
include s

theorem energy_mem : 0 ≤ energy a ∧ energy a ≤ 1 :=
  ⟨by unfold energy; positivity, (div_le_one (by positivity)).2 (by simpa using Planes.Shadow.norm_sq_le s)⟩

omit [Nonempty T] in
theorem gap_le (l : ∀ r, a.meanOn (a r) - b.meanOn (a r) ≤ h) : gap a b ≤ h / Fintype.card T := by
  unfold gap; gcongr
  simpa only [sum_singleton] using Planes.Shadow.sum_gap_le {()} (y := fun _ => b) (fun _ => s) (h := h) (by simpa only [sum_singleton])

end

variable (x y : Word L T S J) (V : L.Div)

def redFlag := hat (red V) (glue x.flag)

def lowFlag := shadowOf (IsDiagonalOf (RedOn V S ·)) (ind (x.low V)).meanOn

theorem lawSupportedIn_glue : (glue x.flag).LawSupportedIn (Set.Icc 0 1) :=
  x.isShade.isShadow.lawSupportedIn_of_supermodular (isLat_of (isLat_class _)) (supermodular_meanOn (Nullstellensatz.Shadow.lawSupportedIn_ind _))

omit [Nonempty T] in
theorem isShadow_low : IsShadow (IsDiagonalOf (RedOn V S ·)) (ind (x.low V)).meanOn (lowFlag x V) :=
  (supermodular_meanOn (Nullstellensatz.Shadow.lawSupportedIn_ind _)).isShadowOf (isLat_of (isLat_class _)) (closed_of (RedOn.closed S _))

omit [Nonempty T] in
theorem lawSupportedIn_lowFlag : (lowFlag x V).LawSupportedIn (Set.Icc 0 1) :=
  (isShadow_low x V).lawSupportedIn_of_supermodular (isLat_of (isLat_class _)) (supermodular_meanOn (Nullstellensatz.Shadow.lawSupportedIn_ind _))

theorem exists_slack {Λ : B → Lin} [∀ j, Ranked (Λ j)] {F : Finset B} {Δ : B → ℝ} {φ : ∀ j, Spec L (Λ j)} (two : ∀ v : L.M, v + v = 0 → v = 0)
    (h : Liouville F Δ φ) (c : S.Countable) : ∃ e : B → ℝ, (∀ j, 0 ≤ e j) ∧ ∑ j ∈ F, Δ j * e j ≤ ht x.sub ∧
      ∀ j Z, IsDiagonalOf (Span (φ j) S ·) Z → rk (φ j x.sub ⊓ Z) - (hat (φ j) (glue x.flag)).meanOn Z ≤ e j := by
  let f (j) (Z : {Z // IsDiagonalOf (Span (φ j) S ·) Z}) := rk (φ j x.sub ⊓ Z.1) - (hat (φ j) (glue x.flag)).meanOn Z
  have bd (j) : BddAbove (Set.range (f j)) := ⟨rk (φ j x.sub), Set.forall_mem_range.2 fun Z => by
    have := (supermodular_meanOn ((lawSupportedIn_glue x).map (.ofSpec (φ j)))).ge (bot_le (a := Z.1))
    exact (sub_le_self _ (by simpa using this)).trans (rk_mono inf_le_left)⟩
  have z (j) := (isLat_of (T := T) (isLat_class (Span (φ j) S))).bot
  refine ⟨fun j => iSup (f j), fun j => le_ciSup_of_le (bd j) ⟨⊥, z j⟩ (by simp [f]), ?_, fun j Z g => le_ciSup (bd j) ⟨Z, g⟩⟩
  choose u _ lim Z e using fun j => exists_seq_tendsto_sSup (S := .range (f j)) ⟨_, ⟨⊥, z j⟩, rfl⟩ (bd j)
  refine le_of_tendsto' (tendsto_finsetSum F fun j _ => (lim j).const_mul (Δ j)) fun k => ?_
  simpa only [← e] using Diagonal.sum_le two x.isShade.isShadow h c x.bdl fun j => (Z j k).2

theorem gap_red_low : gap (redFlag x V) (lowFlag x V) ≤ x.defect V := by
  refine (gap_le (a := redFlag x V) ((lawSupportedIn_glue x).map _) fun r => le_trans ?_ (x.dist_le V)).trans (by simp)
  have e : (redFlag x V).meanOn (redFlag x V r) = (glue x.flag).meanOn (glue x.flag r) :=
    (integrates_meanOn ..).unique (integrates_meanOn ..) fun a => by simp only [← (Flag.antitone _).map_sup]; simp [redFlag]
  grw [e, ← x.isShade.isShadow.eq, ← (isShadow_low x V).le (Z := redFlag x V r) ⟨_, fun t => On.redOn (x.isShade.mem t r), (spec_eq ..).symm⟩,
    meanOn_ind, meanOn_ind, sub_le_iff_le_add', dist_comm, ← excess_le_dist₂, ← excess_inf_right_le _ _ (redFlag x V r), rk_inf_le_spec (red V)]
  exact rk_le_rk_add_excess ..

theorem sums_gap (c : S.Countable) {l} (s : x.Size W l) : Codes.Sums W (fun V => gap (lowFlag x V) (redFlag x V)) (l + l) := by
  intro B F V p d
  obtain ⟨e, -, a, k⟩ := exists_slack x (Maass.HardSubspace₂.halves W.rat) (Planes.Shadow.liouville_red (p · · |>.toPosDiv) d) c
  have g (j) : gap (lowFlag x (V j)) (redFlag x (V j)) ≤ e j / Fintype.card T + x.defect (V j) := by
    refine (gap_le (h := e j + Fintype.card T * x.defect (V j)) (lawSupportedIn_lowFlag ..) fun r => ?_).trans (by simp [add_div])
    grw [← (isShadow_low ..).eq, meanOn_ind, ← k j _ ((isShadow_low x _).mem r), ← x.dist_le, ← excess_le_dist₂, ← excess_inf_right_le _ _ (lowFlag x (V j) r), redFlag]
    linarith [rk_le_rk_add_excess (x.low (V j) ⊓ lowFlag x (V j) r) (red (V j) x.sub ⊓ lowFlag x (V j) r)]
  refine (sum_le_sum fun j m => mul_le_mul_of_nonneg_left (g j) (p j m).pos.le).trans ?_
  simp only [mul_add, sum_add_distrib, ← mul_div_assoc, ← sum_div]
  grw [a, s.1, s.2 F V p d]; simp

variable {x y V} in
theorem gap_low_low (d : Disjoint S J) (k : ∀ X, (∀ t, RedOn V Jᶜ (X t)) → sols (x.low V) X - sols (y.low V) X ≤ h) :
    gap (lowFlag x V) (lowFlag y V) ≤ h := by
  refine (gap_le (h := h * Fintype.card T) (lawSupportedIn_lowFlag ..) fun r => ?_).trans (by simp)
  have m := (isShadow_low x V).mem r
  grw [← (isShadow_low ..).eq, ← (isShadow_low y V).le m, meanOn_ind, meanOn_ind, ← div_le_iff₀ (by positivity), sub_div]
  obtain ⟨X, o, e⟩ := m
  exact e ▸ k X fun t => Planes.Shadow.span_mono (o t) d.subset_compl_right

end Diagonal

theorem exists_stacks (T : Type) [Fintype T] [Nonempty T] (c : S.Countable ∧ J.Countable) (d : Disjoint S J) :
    ∃ (ρ : Reader W T S J) (u : Label L ℝ), u.IsUniform ∧ u.In Neutral ∧ u.In (On ρ.U) ∧ ∀ x t, ρ.cell x t = u.integral (x.flag t) := by
  have : IsProbabilityMeasure (volume.restrict (Set.Ioc (0 : ℝ) 1)) := ⟨by simp⟩
  obtain ⟨u, U, w : u.IsUniform, n, k, d', o⟩ := Maass.exists_neutral_label (L := L) (volume.restrict (Set.Ioc (0 : ℝ) 1)) c.1
  have two := Maass.HardSubspace₂.halves W.rat
  have on (x : Word L T S J) (t r) : On Uᶜ (x.flag t r) := On.compl (x.isShade.mem t r) d'.symm
  have i (x t) := Label.hasIntegral_flag (o.off <| on x t ·)
  have b (x : Word L T S J) : (∀ t, Bdl (u.integral (x.flag t))) ∧ ∑ t, ht (u.integral (x.flag t)) ≤ ht x.sub := by
    have h := ht_stack two x.isShade.isShadow w n o c.1 k d' x.bdl
    rw [show u.integral (glue x.flag) = diag fun t => u.integral (x.flag t) from (Label.HasIntegral.inter fun t => (i x t).comap _).eq] at h
    have b (t) : Bdl (u.integral (x.flag t)) := by rw [← entry_diag (X := fun t => u.integral (x.flag t))]; exact Class.map _ h.1
    exact ⟨b, by simpa only [eq_pi, ht_reindex _ (Class.pi _ b), ht_pi b] using h.2⟩
  have e (x : Word L T S J) (V) : energy (glue x.flag) = energy (redFlag x V) := by rw [energy, energy, redFlag, (Map.isSpec_ofSpec (red V)).norm]
  have g (x : Word L T S J) (V) := gap_spec (lowFlag x V) (redFlag x V)
  refine ⟨{
    U, countable := k, disjoint := d'
    cell x t := u.integral (x.flag t)
    count x := 3 * energy (glue x.flag) + 6 * x.count
    defect x V := 3 * (energy (lowFlag x V) - energy (redFlag x V)) + 6 * x.defect V
    on x t := (i x t).mem (On.closed (S ∪ U)) (On.inr <| o ·) (On.inl <| x.isShade.mem t ·)
    bdl x := (b x).1
    rk_cell x := by simp only [w.rk_eq_mean (i x _) (x.isShade.lawSupportedIn₃ _), x.isShade.mean]
    ht_cell x := by grw [Fintype.expect_eq_sum_div_card, (b x).2]
    defect_nonneg x V _ := by linarith [g x V, gap_red_low x V]
    bounded {x A} h := ?bounded
    sums {x l} s B F V p q := ?sums
    close {x y V h} p q := ?close
    exists_slack x B Λ _ F Δ φ h := ?slack }, u, w, n, o, fun _ _ => rfl⟩
  case bounded =>
    have a := abs_le.1 h.1
    have m := energy_mem (lawSupportedIn_glue x)
    exact ⟨abs_le.2 ⟨by linarith, by linarith⟩, fun V _ => by linarith [energy_mem (lawSupportedIn_lowFlag x V), e x V, h.2 V]⟩
  case sums =>
    have : 0 ≤ l := nonneg_of_mul_nonneg_right ((ht_nonneg x.bdl).trans s.1) (by positivity)
    refine (sum_le_sum fun j m => mul_le_mul_of_nonneg_left
      (show _ ≤ 6 * gap (lowFlag x (V j)) (redFlag x (V j)) + 6 * x.defect (V j) by linarith [g x (V j)]) (p j m).pos.le).trans ?_
    simp only [mul_add, sum_add_distrib, mul_left_comm _ (6 : ℝ), ← mul_sum]
    linarith [sums_gap W x c.1 s F V p q, s.2 F V p q]
  case close =>
    have a := gap_low_low d fun X m => (abs_sub_le_iff.1 (q.2 X m)).1
    have a' := gap_low_low d fun X m => (abs_sub_le_iff.1 (q.2 X m)).2
    have m := gap_spec (lowFlag x V) (lowFlag y V)
    have q := abs_le.1 q.1
    have l : 𝔼 t, distAt V (u.integral (x.flag t)) (u.integral (y.flag t)) ≤ dist (redFlag x V) (redFlag y V) / Fintype.card T := by
      have r (x : Word L T S J) : redFlag x V = glue fun t => hat (red V) (x.flag t) := GaussianFoundations.Flag.ext fun _ => spec_eq ..
      rw [r, r, dist_glue, ← Fintype.expect_eq_sum_div_card]
      exact expect_le_expect fun t _ => (distAt_eq p.toPosDiv ..).trans_le ((Planes.Shadow.obeysLiouville_red p.toPosDiv).dist_stack_le w n o (on x t) (on y t))
    refine ⟨by rw [e x V, e y V, abs_le]; constructor <;> linarith, (pow_le_pow_left₀ (expect_nonneg fun _ _ => distAt_nonneg p.toPosDiv ..) l 2).trans ?_⟩
    linarith [sq_dist_le (redFlag x V) (lowFlag x V) (lowFlag y V) (redFlag y V), g x V, g y V, gap_red_low x V, gap_red_low y V]
  case slack =>
    classical
    obtain ⟨e, p, a, l⟩ := exists_slack x two h c.1
    refine ⟨fun j => if IsLiouvilleReduction (φ j) then e j / Fintype.card T else 1, fun j => by have := p j; positivity, ?_, fun j _ E m => ?_⟩
    · refine (sum_le_of_obeysLiouville h (b := (e · / Fintype.card T)) fun j _ f => by simp [f]).trans ?_
      simp only [← mul_div_assoc, ← sum_div]; gcongr; linarith [ht_nonneg x.bdl]
    dsimp only; split_ifs with f
    · rw [sols, Letters.meet, Fintype.expect_eq_sum_div_card, ← add_div]; gcongr
      grw [← l j _ ⟨_, fun t => Planes.Shadow.span_of_on (m t), rfl⟩,
        show hat (φ j) (glue x.flag) = glue fun t => hat (φ j) (x.flag t) from GaussianFoundations.Flag.ext fun _ => spec_eq .., meanOn_glue,
        sum_le_sum fun t _ => f.meanOn_le_stack w n o (on x t) (x.isShade.lawSupportedIn₃ t) (On.compl (m t) d'.symm), add_sub_cancel]
    · refine le_add_of_nonneg_of_le (expect_nonneg fun _ _ => rk_nonneg _) ?_
      grw [sols, rk_le_card]; simp

end RankTwoForms.Planes.Letters
