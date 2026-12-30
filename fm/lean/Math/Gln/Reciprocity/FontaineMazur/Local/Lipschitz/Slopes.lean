import Gln.Reciprocity.FontaineMazur.Local.Lipschitz.Pairing
import Gln.Reciprocity.FontaineMazur.Cover.Curve

noncomputable section

open MeasureTheory Set Filter Topology MetricLattice

namespace FontaineMazurTheory.Local.Lipschitz

open Cover Bundle

variable {K : Type} [Group K] [SheetGroup K] {len D L : Pt K → ℝ} {A A' M a d ε : ℝ} {F F' : ℕ → Pt K → ℝ} {Q : Form K}
  {Λ : DepthSpace} {P : PrimeDepths Λ} {law : FrobeniusLaw K} {V : Cover.Places P law} {E : Bundle Λ}
  {S : (Pt K → ℝ) → E.Sub}

theorem Approx.curve_le (h : Approx len A D F) (c : Cover.IsCurve V Q d S) (n : ℕ) : S D ≤ S (F n) :=
  c.anti (h.test n).isDivisor h.isBump.isDivisor (h.le n)

theorem Approx.tendsto_curve (h : Approx len A D F) (c : Cover.IsCurve V Q d S) :
    Tendsto (fun n => S (F n)) atTop (𝓝 (S D)) :=
  tendsto_iff_dist_tendsto_zero.2 <| squeeze_zero (fun _ => dist_nonneg)
    (fun n => (le_div_iff₀' c.pos).2 (c.dist_le_of_le (h.test n).isDivisor h.isBump.isDivisor (h.le n)))
    (by simpa using (h.tendsto_deg.const_sub (deg D)).div_const d)

theorem tendsto_val {X : ℕ → E.Sub} {Y : E.Sub} (h : Tendsto X atTop (𝓝 Y)) :
    Tendsto (fun n => val (X n)) atTop (𝓝 (val Y)) := (continuous_val.tendsto _).comp h

namespace Modest

variable (m : Modest len Q M) (c : Cover.IsCurve V Q d S)
include m

theorem eventually_segment (hL : Approx len A' L F') (h : Approx len A D F) (pos : 0 < ε) :
    ∀ᶠ n in atTop, ∀ t ∈ Icc (0 : ℝ) 1, ∀ x, 0 < F n x →
      |Q (F' n) x + t * Q (F n) x - (extend len Q L x + t * extend len Q D x)| ≤ ε := by
  obtain ⟨R, -, lives⟩ := h.isBump.exists_livesNear
  filter_upwards [m.eventually_near_of_le hL (half_pos pos) (Real.exp (0 + R)),
    m.eventually_near_of_le h (half_pos pos) (Real.exp (0 + R))] with n a b t ⟨_, _⟩ x hx
  have le := lives.frequency_le_of_livesNear (hx.trans_le (h.le n x)).ne'
  obtain ⟨_, _⟩ := abs_lt.1 (a x le)
  obtain ⟨_, _⟩ := abs_lt.1 (b x le)
  exact abs_le.2 ⟨by nlinarith, by nlinarith⟩

include c

theorem exists_floor (h : Approx len A D F) (adm : Admissible d D) :
    ∃ Z b, Z ≤ S D ∧ ∀ n, SlopesGE Sub.deg Z (S (F n)) b := by
  obtain ⟨N, test, nonneg, le, lt⟩ := h.isBump.exists_test_base adm
  have hN := isTestDivisor_base (K := K) test nonneg
  obtain ⟨k, -, lip⟩ := m.exists_lip_base test
  obtain ⟨C, t, t'⟩ := ((m.eventually_tame hN.isBump k).and (m.eventually_tame h.isBump A)).exists
  replace t := t hN le_rfl lip
  refine ⟨S (base N), -(C * (1 + Real.exp (0 + C))), c.anti h.isBump.isDivisor hN.isDivisor le, fun n => ?_⟩
  rw [← add_sub_cancel (F n) (base N)]
  refine c.slopesGE (h.test n) (hN.sub (h.test n) ((h.le n).trans le))
    (by rw [add_sub_cancel]; exact admissible_base test.regular.integrable lt) fun s ⟨_, _⟩ x hx => ?_
  rw [form_sub Q hN.1 (h.test n).1]
  have h1 := t.livesNear.frequency_le_of_livesNear (((h.test n).apply_nonneg x).trans_lt (sub_pos.1 hx)).ne'
  have h2 := (abs_le.1 (t.pairing x)).2
  have h3 := (abs_le.1 ((t' (h.test n) (h.le n) (h.lip n)).pairing x)).2
  nlinarith [mul_pos c.pos x.frequency_pos₂, nonneg_of_tame t]

theorem tendsto_degree (h : Approx len A D F) (adm : Admissible d D) :
    (S D).FinDeg ∧ Tendsto (fun n => (S (F n)).deg) atTop (𝓝 (S D).deg) := by
  obtain ⟨Z, b, le, ge⟩ := m.exists_floor c h adm
  have lim := h.tendsto_curve c
  have closed {a} (k : ∃ᶠ n in atTop, a ≤ (S (F n)).deg) : (S D).DegGE a :=
    (E.isClosed_degGE a).mem_of_frequently_of_tendsto (k.mono fun n k => ⟨(ge n).finDeg_right, k⟩) lim
  have low {X : E.Sub} {a} (fin : X.FinDeg) (l : Z ≤ X) (r : X ≤ S D) (lt : a < b * (val (S D) - val X) + X.deg) :
      ∀ᶠ n in atTop, a < (S (F n)).deg :=
    (((((tendsto_val lim).sub_const _).const_mul b).add_const _).eventually_const_lt lt).mono fun n k => by
      linarith [(ge n).bound fin l (r.trans (h.curve_le c n))]
  have fin := (closed ((low (ge 0).finDeg_left le_rfl le (sub_one_lt _)).frequently.mono fun _ => le_of_lt)).1
  refine ⟨fin, tendsto_order.2 ⟨fun a lt => low fin le le_rfl (by simpa), fun a lt => ?_⟩⟩
  by_contra no
  exact lt.not_ge (closed ((not_eventually.1 no).mono fun _ => not_lt.1)).2

variable (hL : Approx len A' L F') (h : Approx len A D F) (adm : Admissible d (L + D))
include hL h adm

theorem slopesLE
    (le : ∀ t ∈ Icc (0 : ℝ) 1, ∀ x, 0 < D x → d * x.freq - (extend len Q L x + t * extend len Q D x) ≤ a) :
    SlopesLE Sub.deg (S (L + D)) (S L) a := by
  have sum := hL.add h
  obtain ⟨Z, b, hZ, ge⟩ := m.exists_floor c sum adm
  obtain ⟨fin, limDeg⟩ := m.tendsto_degree c sum adm
  have lim := sum.tendsto_curve c
  refine ⟨c.add_le_left hL.isBump.isDivisor h.isBump.isDivisor, fin,
    (m.tendsto_degree c hL (adm.of_add_left h.isBump.nonneg)).1, fun {X} hX l r => le_of_forall_pos_le_add fun e he => ?_⟩
  obtain ⟨ε, pos, lt⟩ := exists_pos_mul_lt he (val X - val (S (L + D)))
  have : X.deg - (S (L + D)).deg ≤ (a + ε) * (val (X ⊔ S (L + D)) - val (S (L + D))) -
      b * (val (S (L + D)) - val (X ⊓ S (L + D))) := by
    refine le_of_tendsto_of_tendsto (limDeg.const_sub _)
      ((((tendsto_val (tendsto_const_nhds.sup_nhds lim)).sub (tendsto_val lim)).const_mul _).sub
        (((tendsto_val lim).sub (tendsto_val (tendsto_const_nhds.inf_nhds lim))).const_mul _)) ?_
    filter_upwards [m.eventually_segment hL h pos] with n near
    have s := c.slopesLE (a := a + ε) (hL.test n) (h.test n) (adm.mono (sum.le n)) fun t ht x hx => by
      linarith [(abs_le.1 (near t ht x hx)).1, le t ht x (hx.trans_le (h.le n x))]
    have h1 := s.bound (hX.sup s.finDeg_left) le_sup_right (sup_le (r.trans (hL.curve_le c n)) s.le)
    have h2 := (ge n).bound (hX.inf s.finDeg_left) (le_inf (hZ.trans l) (ge n).le) inf_le_right
    have h3 := E.o.deg_supermodular hX s.finDeg_left
    rw [Lat.o_deg] at h3
    linarith
  rw [sup_eq_left.2 l, inf_eq_right.2 l] at this
  linarith

theorem le_deg
    (le : ∀ t ∈ Icc (0 : ℝ) 1, ∀ x, 0 < D x → a ≤ d * x.freq - (extend len Q L x + t * extend len Q D x)) :
    a * Cover.deg D ≤ d * ((S L).deg - (S (L + D)).deg) := by
  refine le_of_forall_pos_le_add fun e he => ?_
  obtain ⟨ε, pos, lt⟩ := exists_pos_mul_lt he (Cover.deg D)
  suffices (a - ε) * Cover.deg D ≤ d * ((S L).deg - (S (L + D)).deg) by linarith
  refine le_of_tendsto_of_tendsto (h.tendsto_deg.const_mul _)
    (((m.tendsto_degree c hL (adm.of_add_left h.isBump.nonneg)).2.sub (m.tendsto_degree c (hL.add h) adm).2).const_mul _) ?_
  filter_upwards [m.eventually_segment hL h pos] with n near
  have adm' := adm.mono ((hL.add h).le n)
  have s := c.slopesGE (a := a - ε) (hL.test n) (h.test n) adm' fun t ht x hx => by
    linarith [(abs_le.1 (near t ht x hx)).2, le t ht x (hx.trans_le (h.le n x))]
  rw [← c.relVal_add_of_admissible (hL.test n).isDivisor (h.test n).isDivisor adm', relVal_of_ge s.le, mul_left_comm]
  exact mul_le_mul_of_nonneg_left (s.bound s.finDeg_left le_rfl s.le) c.pos.le

end Modest

end FontaineMazurTheory.Local.Lipschitz
