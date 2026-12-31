import Gln.Reciprocity.FontaineMazur.Cover.Curve
import Gln.Reciprocity.FontaineMazur.WeilPairing.NullDivisors.Completion
import Gln.Reciprocity.FontaineMazur.BaseCurve.Construction.Density

open Filter Topology MetricLattice CompleteMetricLattice MeasureTheory Real Set
open scoped NNReal
noncomputable section
namespace FontaineMazurTheory.Transfer
open Cover

variable {K : Type} [Group K] [SheetGroup K] {Λ : DepthSpace} {P : PrimeDepths Λ} {law : FrobeniusLaw K}
  {V : Cover.Places P law} {Q : Form K} {E W B : Bundle Λ} {d : ℝ} {S : (Pt K → ℝ) → E.Sub}

variable {α : Type*} {l : Filter α} {C C' : α → E.Sub}

def IsAsymptoticallyHeightZero (l : Filter α) (C : α → E.Sub) : Prop :=
  ∀ η > (0 : ℝ), ∀ᶠ a in l, ∃ Y : E.Sub, dist Y (C a) ≤ η ∧ Y.DegGE (-η)

theorem isAsymptoticallyHeightZero_of_degGE {h : α → ℝ} (lim : Tendsto h l (𝓝 0)) (le : ∀ᶠ a in l, (C a).DegGE (-h a)) :
    IsAsymptoticallyHeightZero l C := fun η pos => by
  filter_upwards [lim.eventually_le_const pos, le] with a small le
  exact ⟨C a, by simpa using pos.le, le.mono (neg_le_neg small)⟩

theorem IsAsymptoticallyHeightZero.sup [E.IsNeutral] (h : IsAsymptoticallyHeightZero l C) (h' : IsAsymptoticallyHeightZero l C') : IsAsymptoticallyHeightZero l fun a => C a ⊔ C' a := fun η pos => by
  filter_upwards [h _ (half_pos pos), h' _ (half_pos pos)] with a ⟨Y, near, deg⟩ ⟨Y', near', deg'⟩
  exact ⟨Y ⊔ Y', (dist_sup_sup_le_add ..).trans (by linarith), (deg.sup deg').mono (by linarith)⟩

theorem IsAsymptoticallyHeightZero.inf [E.IsNeutral] (h : IsAsymptoticallyHeightZero l C) (h' : IsAsymptoticallyHeightZero l C') : IsAsymptoticallyHeightZero l fun a => C a ⊓ C' a := fun η pos => by
  filter_upwards [h _ (half_pos pos), h' _ (half_pos pos)] with a ⟨Y, near, deg⟩ ⟨Y', near', deg'⟩
  exact ⟨Y ⊓ Y', (dist_inf_inf_le_add ..).trans (by linarith), (deg.inf deg').mono (by linarith)⟩

theorem IsAsymptoticallyHeightZero.map (h : IsAsymptoticallyHeightZero l C) (e : Embedding E W) : IsAsymptoticallyHeightZero l fun a => e.sub (C a) := fun η pos =>
  (h η pos).mono fun _ ⟨Y, near, deg⟩ => ⟨e.sub Y, by simpa using near, e.degGE_sub deg⟩

theorem isAsymptoticallyHeightZero_left (h : IsCurve V Q d S) {D : Pt K → ℝ} (hD : IsDivisor D) (adm : Admissible d D) :
    IsAsymptoticallyHeightZero atBot fun u => S (left (.central u) D) := fun η pos => by
  obtain ⟨F, hF, adm, near⟩ := hD.exists_admissible_test_near adm (mul_pos h.pos pos)
  filter_upwards [(tendsto_exp_atBot.mul_const (Q.prod F F / 2 - d * wt F)).eventually_const_le
    (show d * -η < _ by simpa using mul_pos h.pos pos)] with u small
  refine ⟨_, dist_comm (S _) _ ▸ h.dist_left_le hD hF.isDivisor near (.central u), h.finDeg (hF.left _) (adm.left _),
    le_of_mul_le_mul_left (small.trans_eq ?_) h.pos⟩
  rw [h.deg_eq (hF.left _) (adm.left _), wt_left, Form.prod, Form.prod,
    ← integral_mul_left_eq_self (fun x => Q (left _ F) x * _) (.central u)]
  simp only [Q.map_left hF.toIsTest, left_apply, inv_mul_cancel_left, mul_assoc, integral_const_mul, Pt.frequency_central]
  ring

def LowersHeightByContact (l : Filter α) (δ : Λ) (a : ℝ) (N : E.Sub) (C : α → E.Sub) : Prop :=
  ∀ η > (0 : ℝ), ∀ᶠ u in l, ∃ Y : E.Sub, dist Y (C u) ≤ η ∧ Y.FinDeg ∧
    contact δ Y N + N.deg + a * (val N - val (N ⊓ Y)) ≤ (N ⊓ Y).deg + η

theorem lowersHeightByContact_top {δ : Λ} (hδ : 0 ≤ δ) (a : ℝ) (N : E.Sub) : LowersHeightByContact l δ a N fun _ => ⊤ := fun η pos =>
  .of_forall fun _ => ⟨⊤, by simp [pos.le, contact_comm hδ ⊤, contact_of_le]⟩

theorem LowersHeightByContact.inf [E.IsNeutral] {δ : Λ} {a : ℝ} {N : E.Sub} (h : LowersHeightByContact l δ a N C) (hδ : 0 ≤ δ) (fin : N.FinDeg)
    (h' : IsAsymptoticallyHeightZero l C')
    (touch : ∀ᶠ u in l, ∃ δ', a ≤ size δ' ∧ δ' ⊓ δ = 0 ∧ (N ⊓ C u).red δ' ≤ (C' u).red δ') :
    LowersHeightByContact l δ a N fun u => C u ⊓ C' u := fun η pos => by
  obtain ⟨θ, θ0, small⟩ := exists_pos_mul_lt pos (2 + 2 * |a|)
  filter_upwards [h θ θ0, h' θ θ0, touch] with u ⟨Y, near, fY, le⟩ ⟨Y', near', deg⟩ ⟨δ', large, apart, red⟩
  have hδ' : 0 ≤ δ' := apart ▸ inf_le_left
  refine ⟨Y ⊓ Y', (dist_inf_inf_le_add ..).trans (by nlinarith [abs_nonneg a]), fY.inf deg.1, ?_⟩
  have h1 := contact_le_add_inf hδ (inf_le_left : Y ⊓ Y' ≤ Y) N
  have h2 := contact_le_of_le hδ (inf_le_right : Y ⊓ Y' ≤ Y') (inf_comm Y N).le
  rw [show Y ⊓ Y' ⊓ (Y ⊓ N) = Y' ⊓ (N ⊓ Y) by ac_rfl, sub_self, contact_comm hδ Y'] at h2
  have h3 := liouville (fin.inf fY) deg.1 (add_nonneg hδ' hδ)
  rw [contact_add apart] at h3
  have h4 := Bundle.IsNeutral.deg_nonpos ((fin.inf fY).sup deg.1)
  have h5 : lengthMod δ' (N ⊓ Y) Y' ≤ size δ' * (θ + θ) := by
    have := le_of_abs_le (abs_lengthMod_sub_le hδ' (N ⊓ Y) Y' (N ⊓ C u) (C' u))
    rw [lengthMod_eq_zero_iff.2 red, sub_zero] at this
    exact this.trans (mul_le_mul_of_nonneg_left (add_le_add ((dist_inf_inf_le_add ..).trans (by simpa)) near') (size_nonneg hδ'))
  have h6 : a * relVal (N ⊓ Y) Y' ≤ contact δ' (N ⊓ Y) Y' + |a| * (θ + θ) := by
    rw [lengthMod_eq] at h5
    have := contact_nonneg hδ' (N ⊓ Y) Y'
    obtain le | le := le_total (relVal (N ⊓ Y) Y') (θ + θ) <;>
      nlinarith [le_abs_self a, abs_nonneg a, relVal_nonneg (N ⊓ Y) Y']
  rw [relVal] at h6
  rw [← inf_assoc]
  linarith [deg.2]

theorem exists_lowersHeightByContact (h : IsPrecurve V d S) {c : ℝ → ℝ} (hc : BaseCurve.IsDivisor c) {δ : Λ} {p : ℕ} {b ε : ℝ}
    (hδ : 0 ≤ δ) (le : δ ≤ b • P p) (pos : 0 < ε) : ∃ N a, ∃ σ > 0, Weil.IsNullDivisor N ∧ (∀ᶠ u in atBot, N u = 0) ∧
    (∀ v, ∀ᶠ u in atBot, ∃ δ', a ≤ size δ' ∧ δ' ⊓ δ = 0 ∧ Touches V N (u + v) σ (p + 1) δ') ∧
    ∀ C : ℝ → E.Sub, LowersHeightByContact atBot δ a (S (base N)) C → ∀ᶠ u in atBot, contact δ (C u) (S (base c)) ≤ ε := by
  obtain ⟨θ, θ0, small⟩ := exists_pos_mul_lt pos (2 + 3 * size δ)
  obtain ⟨g, test, g0, near⟩ := hc.exists_test_near (mul_pos h.pos θ0)
  simp only [abs_sub_comm (g _)] at near
  obtain ⟨r, smooth, r0, zero, degree, -, null⟩ := test.exists_high_completion (mul_pos h.pos θ0) 0
  have hN : Weil.IsNullDivisor (g + r) := ⟨test.isSmooth.add smooth, null, add_nonneg g0 r0⟩
  have hg : IsDivisor (base g : Pt K → ℝ) := isDivisor_base g0 test.regular.integrable
  have hr : IsDivisor (base r : Pt K → ℝ) := isDivisor_base r0 smooth.regular.integrable
  obtain ⟨σ, σ0, touch⟩ := exists_touches_atBot V hN.continuous hN.regular.integrable hN.nonneg (sub_lt_self _ θ0)
  refine ⟨_, Weil.wt (g + r) - θ, σ, σ0, hN, ?_, fun v => ?_, fun C hC => ?_⟩
  · filter_upwards [eventually_le_atBot 0, atBot_le_cocompact test.hasCompactSupport.isCompact.compl_mem_cocompact] with u le out
    simp [zero u le, image_eq_zero_of_notMem_tsupport out]
  · filter_upwards [(tendsto_atBot_add_const_right _ v tendsto_id).eventually (touch (p + 1))] with u ⟨δ', large, t⟩
    refine ⟨δ', large, le_antisymm ?_ (le_inf t.nonneg hδ), t⟩
    exact (inf_le_inf_left _ (le.trans (smul_le_smul_of_nonneg_right (le_abs_self b) (P.nonneg p)))).trans_eq
      (by simpa using Depth.smul_inf_smul_eq_zero (t.apart p p.lt_succ_self) zero_le_one (abs_nonneg b))
  filter_upwards [hC θ θ0] with u ⟨Y, close, fin, le⟩
  have h1 := (h.slopesLE_bot_base hN.regular hN.nonneg).bound ((h.finDeg_base hN.regular hN.nonneg).inf fin) bot_le inf_le_left
  have h2 : dist (S (base c)) (S (base (g + r))) ≤ θ + θ := (dist_triangle _ (S (base g)) _).trans <| add_le_add
    (le_of_mul_le_mul_left ((h.dist_le hc.base hg).trans ((deg_base fun u => |c u - g u|).trans_le near)) h.pos)
    (le_of_mul_le_mul_left ((h.dist_le_of_le hg (hg.add hr) (le_add_of_nonneg_right hr.1)).trans
      (by simpa [hg.deg_add hr])) h.pos)
  have h3 := (le_of_abs_le (abs_contact_sub_le hδ (C u) (S (base c)) Y (S (base (g + r))))).trans
    (mul_le_mul_of_nonneg_left (add_le_add (dist_comm Y _ ▸ close) h2) (size_nonneg hδ))
  have h4 : val (S (base (g + r))) ≤ 1 := h.dim_eq ▸ val_mono le_top
  rw [h.deg_null hN] at le
  simp only [Bundle.Sub.deg_bot, Bundle.val_bot] at h1
  nlinarith [val_nonneg (S (base (g + r)) ⊓ Y)]

theorem eventually_contact_low (h : IsPrecurve V d S) {c : ℝ → ℝ} (hc : BaseCurve.IsDivisor c) (_lt : Weil.deg c < d)
    {δ : Λ} {p : ℕ} {b ε : ℝ} (hδ : 0 ≤ δ) (le : δ ≤ b • P p) (pos : 0 < ε) :
    ∃ σ > 0, ∀ {ι : Type} (s : Finset ι) (ψ : ι → Pt K → ℝ) (C : ι → ℝ → E.Sub),
      (∀ i ∈ s, IsDivisor (ψ i) ∧ (∀ x, ψ i x ≤ σ) ∧ ∃ v, LivesNear v σ (ψ i)) →
      (∀ i ∈ s, IsAsymptoticallyHeightZero atBot (C i) ∧ ∀ u, S (left (.central u) (ψ i)) ≤ C i u) →
      ∀ᶠ u in atBot, contact δ (s.inf (C · u)) (S (base c)) ≤ ε := by
  have := h.isNeutral
  obtain ⟨N, a, σ, σ0, hN, -, touch, key⟩ := exists_lowersHeightByContact h hc hδ le pos
  obtain ⟨τ, τ0, room⟩ := exists_pos_mul_lt h.pos (2 * σ)
  refine ⟨min σ τ, lt_min σ0 τ0, fun s ψ C hψ hC => key _ ?_⟩
  induction s using Finset.cons_induction with
  | empty => exact lowersHeightByContact_top hδ _ _
  | cons i s _ ih =>
    rw [Finset.forall_mem_cons] at hψ hC
    obtain ⟨divisor, thin, v, lives⟩ := hψ.1
    replace lives := lives.mono (min_le_left ..)
    simp only [Finset.inf_cons, inf_comm (C i _)]
    refine (ih hψ.2 hC.2).inf hδ (h.finDeg_base hN.regular hN.nonneg) hC.1.1 ?_
    filter_upwards [touch v] with u ⟨δ', large, apart, t⟩
    have := t.red_le h .zero (divisor.left (.central u)) (fun _ => (thin _).trans (min_le_left ..)) (lives.left _)
    simp only [zero_add] at this
    exact ⟨δ', large, apart, (Bundle.Sub.red_mono inf_le_left _).trans
      ((this ((lives.admissible σ0.le (fun _ => (thin _).trans (min_le_right ..)) room).left _)).trans
        (Bundle.Sub.red_mono (hC.1.2 u) _))⟩

theorem eventually_contact_left (h : IsCurve V Q d S) {c : ℝ → ℝ} (hc : BaseCurve.IsDivisor c) {D : Pt K → ℝ}
    (hD : IsDivisor D) (adm : Admissible d D) {δ : Λ} {p : ℕ} {b ε : ℝ} (hδ : 0 ≤ δ) (le : δ ≤ b • P p) (pos : 0 < ε) :
    ∀ᶠ u in atBot, contact δ (S (left (.central u) D)) (S (base c)) ≤ ε := by
  have := h.isNeutral
  obtain ⟨N, a, σ, σ0, hN, zero, touch, key⟩ := exists_lowersHeightByContact h.toIsPrecurve hc hδ le pos
  refine key _ fun η η0 => ?_
  obtain ⟨F, hF, adm, near⟩ := hD.exists_admissible_test_near adm (mul_pos h.pos (half_pos η0))
  suffices LowersHeightByContact atBot δ a (S (base N)) fun u => S (left (.central u) F) from
    (this _ (half_pos η0)).mono fun u ⟨Y, close, fin, le⟩ => ⟨Y, (dist_triangle_right ..).trans
      ((add_le_add close (h.dist_left_le hD hF.isDivisor near _)).trans (by simp)), fin, by linarith⟩
  obtain ⟨R, -, lives⟩ := hF.isBump.exists_livesNear
  obtain ⟨τ, -, norm⟩ := hF.exists_normLE
  obtain ⟨w, zero⟩ := eventually_atBot.1 zero
  refine Lowering.slab_induction Q d hF.1 ⟨hF, lives, norm⟩ σ0
    (p := fun F => LowersHeightByContact atBot δ a (S (base N)) fun u => S (left (.central u) F))
    (by simpa [h.map_zero] using lowersHeightByContact_top hδ _ _) fun L ψ x _ _ hL hψ below _ lives _ ih => ?_
  convert ih.inf hδ (h.finDeg_base hN.regular hN.nonneg)
    (isAsymptoticallyHeightZero_left h (hL.isDivisor.add hψ.isDivisor) (adm.mono below)) ?_ using 2 with u
  · exact (inf_of_le_right (h.add_le_left (hL.isDivisor.left _) (hψ.isDivisor.left _))).symm
  filter_upwards [touch x.u, eventually_le_atBot (w - R)] with u ⟨δ', large, apart, t⟩ low
  refine ⟨δ', large, apart, ?_⟩
  rw [← h.map_add (isDivisor_base hN.nonneg hN.regular.integrable) (hL.isDivisor.left _) fun y =>
    (le_or_gt y.u w).imp (zero _) fun lt => hL.livesNear.eq_zero (lt_abs.2 (.inl (by simp; linarith))), add_comm]
  exact t.red_le h.toIsPrecurve (hL.isDivisor.left _) (hψ.isDivisor.left (.central u)) (fun _ => hψ.normLE.le _) (lives.left _)
    ((adm.mono below).left _)

end FontaineMazurTheory.Transfer
