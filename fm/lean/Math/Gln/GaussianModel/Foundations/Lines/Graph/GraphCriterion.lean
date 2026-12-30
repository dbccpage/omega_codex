import Gln.GaussianModel.Foundations.Lines.Graph.Tripods

set_option linter.unusedSectionVars false
noncomputable section
namespace GaussianFoundations.Lines
open Filter Topology ENNReal MeasureTheory Set
variable {Λ L : Type} [CompleteLattice L] [Legs Λ L] {S U : Set Λ} {i j k : Λ} {X Y Z M : L} {u v D D' : ℝ → L} {a b c s t w δ κ q : ℝ}
  {E F : Type} [MetricSpace E] [ProperSpace E] [MeasurableSpace E] [BorelSpace E]
  [MetricSpace F] [ProperSpace F] [MeasurableSpace F] [BorelSpace F]

namespace Tripod
variable (T : Tripod L i) (T' : Tripod L j)

theorem excess_total (h : i ≠ j) (a : T.Hom T'.1 Y) (m : Y ≤ total T.m T'.m c) (p : 0 ≤ c) (hY : Lies {i, j} Y) (t) :
    exc {i, j} (total T.deg T'.deg t) (T.deg c ⊔ Y) = T.unit * T'.unit * (max (t - c) 0 ^ 2 / 2) - rk {i, j} (Y ⊓ total T.deg T'.deg t) := by
  have d := T.disjoint_of_hom T' h a (fun δ _ => m.trans (total_le_sup T.flag_m.anti T'.flag_m.anti (by simp))) (sub_zero c).le
  rw [T.flag_x.top le_rfl, inf_top_eq] at d
  have e := ((T.splits_total_iff _ h).2 (T.hom_deg T'.1 h c t)).sup_inf ((T.splits_total_iff _ h).2 (a t))
  have := T.finRank_total T'.1 t h
  rw [T.plane_total_deg] at e
  rw [realExcess_eq _ _ _, inf_comm, e, rk_sup_of_disjoint {i, j} (d.mono (inf_le_left (b := total T.deg T'.deg t)) (inf_le_left (b := total T.deg T'.deg t)))]
  have k {t} (l : t ≤ c) : T.deg c ⊓ total T.deg T'.deg t = total T.deg T'.deg t :=
    inf_eq_right.2 ((T.total_deg_le _ t).trans (inf_le_of_left_le (T.mono l)))
  rcases le_total t c with l | l
  · simp [k l, l]
  have := T.rk_inf_strip T'.1 h (T.hom_deg _ h c) l
  rw [T.rk_deg_strip _ h p le_rfl l, k le_rfl, T.rk_total_deg _ h, max_eq_left p] at this
  rw [T.rk_total_deg _ h, max_eq_left (p.trans l), max_eq_left (sub_nonneg.2 l)]
  linarith

theorem isGraph_of_sup (h : i ≠ j) (f : IsFlag D) (a : ∀ c > 0, T.Hom T'.1 (D c)) (b : Box D T.m T'.m) (e : ∀ c > 0, T.deg c ⊔ D c = ⊤)
    (l : ∀ c, Lies {i, j} (D c) := by legs) : IsGraph T T' D := by
  refine ⟨h, f, l, a _, fun {c} t p => ?_, b⟩
  have := T.finRank_total T'.1 t h
  have k := T.excess_total T' h (a c p) ((T.flip.box_iff T'.flip.1 h).1 b c) p.le (l c) t
  rw [e c p, (realExcess_eq_zero {i, j} (X := total T.deg T'.deg t)).2 le_top] at k
  rw [sub_eq_zero.1 k.symm, ofReal_rk _ _]

def graph (c : ℝ) : L := homPart (total T.deg T'.deg) (total T.x T'.x) (total T.m T'.m c)

theorem lies_graph (c) : Lies {i, j} (T.graph T' c) := by unfold graph homPart; legs
macro_rules | `(tactic| lies_atom) => `(tactic| apply lies_graph)
theorem graph_comm : T.graph T' = T'.graph T := by
  unfold graph; rw [total_comm T.deg, total_comm T.x, total_comm T.m]
theorem graph_le (c) : T.graph T' c ≤ total T.m T'.m c := iInf_le_of_le 0 (iSup_le fun _ => inf_le_left)
theorem box_graph : Box (T.graph T') T.m T'.m := fun _ _ => (T.graph_le T' _).trans (total_le_sup T.flag_m.anti T'.flag_m.anti le_rfl)
theorem le_graph (h : i ≠ j) (a : T.Hom T'.1 Y) (l : Y ≤ total T.m T'.m c) : Y ≤ T.graph T' c := le_iInf fun n =>
  (T.iSup_strip _ h a (δ := (2 ^ n)⁻¹) (by positivity)).ge.trans (iSup_mono fun k => inf_le_inf l (by rw [← add_one_mul]; rfl))
theorem isFlag_graph (h : i ≠ j) : IsFlag (T.graph T') :=
  ⟨fun _ _ l => iInf_mono fun _ => iSup_mono fun _ => inf_le_inf_right _ ((T.flag_m.total T'.flag_m).anti l), fun l =>
    top_unique (T.le_graph T' h (by simpa using T.hom_plane T'.1 h univ) ((T.flag_m.total T'.flag_m).top l).ge)⟩

def dyadicPart (M : L) (n : ℕ) : L := ⨆ k : ℕ, M ⊓ T.strip T'.1 (k / 2 ^ n) ((k + 1) / 2 ^ n)

theorem antitone_dyadicPart (M : L) : Antitone (T.dyadicPart T' M) := antitone_nat_of_succ_le fun n => iSup_le fun k => by
  have a : ((k / 2 : ℕ) : ℝ) * 2 ≤ k := by norm_cast; omega
  have b : k + 1 ≤ (((k / 2 : ℕ) : ℝ) + 1) * 2 := by norm_cast; omega
  refine le_iSup_of_le (k / 2) (inf_le_inf_left _ (inf_le_inf (monotone_total _ T'.mono ?_) ((T.flag_x.total T'.flag_x).anti ?_))) <;>
    rw [pow_succ', ← div_div] <;> exact div_le_div_of_nonneg_right (by linarith) (by positivity)

theorem hom_graph (h : i ≠ j) (c) : T.Hom T'.1 (T.graph T' c) := fun t => by
  have k (N : ℕ) (z : ℤ) : (T.plane T'.1 h).Splits {p | p.1 + p.2 < z / 2 ^ N} (T.graph T' c) := by
    rw [show T.graph T' c = _ from ((T.antitone_dyadicPart T' _).iInf_nat_add N).symm]
    refine .iInf fun n => .iSup fun k => ?_
    rw [← T.plane_strip _ h, show (z : ℝ) / 2 ^ N = (z * 2 ^ n : ℤ) / 2 ^ (n + N) by push_cast; field]
    rcases le_or_gt (z * 2 ^ n) k with l | l
    · rw [← compl_compl {p : ℝ × ℝ | p.1 + p.2 < _}]
      refine .compl (Grading.splits_of_le _ (inf_le_of_right_le (Grading.mono _ fun p m o => ?_)))
      exact m.1.not_gt (lt_of_lt_of_le o (by gcongr; exact mod_cast l))
    · exact Grading.splits_of_le _ (inf_le_of_right_le (Grading.mono _ fun p m => m.2.trans_le (by gcongr; exact mod_cast l)))
  rw [← T.splits_total_iff _ h]
  convert Grading.Splits.iUnion fun N => k N ⌊t * 2 ^ N⌋ using 1
  ext p
  simp only [mem_iUnion, mem_ofPred_eq, lt_div_iff₀ (pow_pos (zero_lt_two' ℝ) _)]
  refine ⟨fun l => ?_, fun ⟨n, l⟩ => lt_of_mul_lt_mul_right (l.trans_le (Int.floor_le _)) (by positivity)⟩
  obtain ⟨n, m⟩ := pow_unbounded_of_one_lt (1 / (t - (p.1 + p.2))) (_root_.one_lt_two (α := ℝ))
  exact ⟨n, by linarith [(div_lt_iff₀ (sub_pos.2 l)).1 m, Int.lt_floor_add_one (t * 2 ^ n)]⟩

theorem isGraph_of_nat (h : i ≠ j) (l : ∀ c (t : ℕ), 0 < c → c < (t : ℝ) →
    T.unit * T'.unit * ((t - c) ^ 2 / 2) ≤ rk {i, j} (T.graph T' c ⊓ total T.deg T'.deg t)) : IsGraph T T' (T.graph T') := by
  refine T.isGraph_of_sup T' h (T.isFlag_graph T' h) (fun c _ => T.hom_graph T' h c) (T.box_graph T') fun c p =>
    top_unique (T.le_of_inf_total T'.1 fun t => ?_)
  obtain ⟨n, m⟩ := exists_nat_gt (max c t)
  rw [max_lt_iff] at m
  have := T.finRank_total T'.1 n h
  refine inf_le_of_right_le ((monotone_total _ T'.mono m.2.le).trans ((realExcess_eq_zero {i, j}).1 (le_antisymm ?_ (realExcess_nonneg _ _ _))))
  rw [T.excess_total T' h (T.hom_graph T' h c) (T.graph_le T' c) p.le (T.lies_graph T' c), max_eq_left (by linarith)]
  exact sub_nonpos.2 (l c n p m.1)
theorem isGraph_of_rank (h : i ≠ j) (l : ∀ c t, 0 < c → c < t →
    T.unit * T'.unit * ((t - c) ^ 2 / 2) ≤ rk {i, j} (T.graph T' c ⊓ total T.deg T'.deg t)) : IsGraph T T' (T.graph T') :=
  T.isGraph_of_nat T' h (l · ·)
theorem isGraph_of_strips (h : i ≠ j) (l : ∀ c s t, 0 < c → 0 ≤ s → s < t →
    rk {i, j} (T.strip T'.1 s t) ≤ rk {i, j} (total T.m T'.m c ⊓ T.strip T'.1 (c + s) (c + t))) : IsGraph T T' (T.graph T') := by
  refine T.isGraph_of_nat T' h fun c t p q => ?_
  have fin t := T.finRank_total T'.1 t h
  have anti := T.antitone_dyadicPart T' (total T.m T'.m c)
  set W := T.dyadicPart T' (total T.m T'.m c)
  have lies n : Lies {i, j} (W n) := by unfold W dyadicPart; legs
  have key (n k : ℕ) : T.unit * T'.unit * ((max (k / 2 ^ n - c) 0 ^ 2 - (1 / 2 ^ n) ^ 2) / 2) ≤ rk {i, j} (W n ⊓ total T.deg T'.deg (k / 2 ^ n)) := by
    have small {s : ℝ} (l : s ≤ 1 / 2 ^ n) (X : L) : T.unit * T'.unit * ((max s 0 ^ 2 - (1 / 2 ^ n) ^ 2) / 2) ≤ rk {i, j} X :=
      (mul_nonpos_of_nonneg_of_nonpos (mul_pos T.unit_pos T'.unit_pos).le
        (by linarith [pow_le_pow_left₀ (le_max_right s 0) (max_le l (by positivity)) 2])).trans (rk_nonneg _ _)
    induction k with
    | zero => exact small (le_trans (by simpa using p.le) (by positivity : (0 : ℝ) ≤ _)) _
    | succ k ih =>
      have m : total T.m T'.m c ⊓ T.strip T'.1 (k / 2 ^ n) ((k + 1) / 2 ^ n) ≤ W n := le_iSup_of_le k le_rfl
      have o : (0 : ℝ) < 1 / 2 ^ n := by positivity
      push_cast
      rw [_root_.add_div] at m ⊢
      generalize (k : ℝ) / 2 ^ n = s, (1 : ℝ) / 2 ^ n = δ at *
      rcases le_total s c with a | a
      · exact small (by linarith) _
      have b := l c (s - c) (s + δ - c) p (by linarith) (by linarith)
      rw [T.rk_strip _ h (by linarith) (by linarith), add_sub_cancel, add_sub_cancel] at b
      have e := rk_mono {i, j} (X := W n ⊓ total T.deg T'.deg s ⊔ total T.m T'.m c ⊓ T.strip T'.1 s (s + δ)) (Y := W n ⊓ total T.deg T'.deg (s + δ))
        (sup_le (inf_le_inf_left _ (monotone_total _ T'.mono (by linarith))) (le_inf m (inf_le_of_right_le inf_le_left)))
      rw [rk_sup_of_disjoint {i, j} ((T.isCompl_total T'.1 h s).1.mono inf_le_right (inf_le_of_right_le inf_le_right))] at e
      rw [max_eq_left (by linarith)] at ih ⊢
      linarith
  rw [← ofReal_le_ofReal_iff (rk_nonneg _ _), ofReal_rk _ _, show T.graph T' c = ⨅ n, W n from rfl, iInf_inf, rank,
    excess_iInf_left {i, j} (X := fun n => W n ⊓ total T.deg T'.deg t) (Antitone.directed_ge fun _ _ l => inf_le_inf_right _ (anti l)) 0]
  refine le_iInf fun N => le_trans (ofReal_le_ofReal ?_) (ofReal_rk {i, j} (W N ⊓ total T.deg T'.deg t)).le
  have z := ((show Continuous fun δ => T.unit * T'.unit * (((t - c) ^ 2 - δ ^ 2) / 2) by fun_prop).tendsto 0).comp
    (tendsto_pow_atTop_nhds_zero_of_lt_one (r := (1 / 2 : ℝ)) (by simp) (by norm_num))
  refine le_trans (by simp) (le_of_tendsto z ((eventually_ge_atTop N).mono fun n l => ?_))
  exact le_trans (by simpa [q.le] using key n (t * 2 ^ n)) (rk_mono {i, j} (inf_le_inf_right (total T.deg T'.deg t) (anti l)))

theorem ground_graph {P : L → Prop} (g : IsGround P) (a : ∀ t, P (T.deg t) ∧ P (T.x t) ∧ P (T.m t))
    (b : ∀ t, P (T'.deg t) ∧ P (T'.x t) ∧ P (T'.m t)) (c) : P (T.graph T' c) :=
  g.iInf fun _ => g.iSup fun _ => g.inf (g.total (a · |>.2.2) (b · |>.2.2) _)
    (g.inf (g.total (a · |>.1) (b · |>.1) _) (g.total (a · |>.2.1) (b · |>.2.1) _))
theorem rel_graph {i' j'} (T₁ : Tripod L i') (T₁' : Tripod L j') {R : L → L → Prop}
    (sup : ∀ {ι : Type} {X Y : ι → L}, (∀ n, R (X n) (Y n)) → R (⨆ n, X n) (⨆ n, Y n))
    (inf : ∀ {X Y : ℕ → L}, (∀ n, R (X n) (Y n)) → R (⨅ n, X n) (⨅ n, Y n))
    (a : ∀ t, R (T.deg t) (T₁.deg t) ∧ R (T.x t) (T₁.x t) ∧ R (T.m t) (T₁.m t))
    (b : ∀ t, R (T'.deg t) (T₁'.deg t) ∧ R (T'.x t) (T₁'.x t) ∧ R (T'.m t) (T₁'.m t)) (c) : R (T.graph T' c) (T₁.graph T₁' c) := by
  have two {X Y X' Y'} (a : R X Y) (b : R X' Y') : R (X ⊓ X') (Y ⊓ Y') := by
    have := inf (X := fun n => if n = 0 then X else X') (Y := fun n => if n = 0 then Y else Y') (by grind)
    rw [← inf_iInf_nat_succ, ← inf_iInf_nat_succ fun n => if n = 0 then Y else Y'] at this
    simpa using this
  exact inf fun _ => sup fun _ => two (sup fun _ => two (a _).2.2 (b _).2.2)
    (two (sup fun _ => two (a _).1 (b _).1) (sup fun _ => two (a _).2.1 (b _).2.1))

end Tripod
end GaussianFoundations.Lines
