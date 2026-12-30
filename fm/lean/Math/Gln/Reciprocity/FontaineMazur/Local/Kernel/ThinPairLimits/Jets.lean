import Gln.Reciprocity.FontaineMazur.Local.Kernel.PairComparison
import Gln.Reciprocity.FontaineMazur.Local.Kernel.Scalar

noncomputable section

open MeasureTheory Set Real Filter Topology MetricLattice

namespace FontaineMazurTheory.Local.Kernel.Value

open Cover

variable {K : Type} [Group K] [SheetGroup K] {Λ : DepthSpace} {P : PrimeDepths Λ} {law : FrobeniusLaw K}
  {G : Ground Λ} {V : Places P law} {Q Q' : Form K} {C a ε θ : ℝ} {L D f f₀ g : Pt K → ℝ} {x : Pt K}

theorem off_of_eventually (h : IsBump f) (z : ∀ᶠ y in 𝓝 1, f y = 0) : Off f := ⟨h, notMem_tsupport_iff_eventuallyEq.2 z⟩

theorem eventually_zero (h : x ∉ tsupport f) : ∀ᶠ y in 𝓝 x, f y = 0 := notMem_tsupport_iff_eventuallyEq.1 h

theorem off_add (h : Off f) (h' : Off g) : Off (f + g) := off_of_eventually (h.1.add h'.1) <| by
  filter_upwards [eventually_zero h.2, eventually_zero h'.2] with y a b using by simp [a, b]

theorem off_smul (h : Off f) (ha : 0 ≤ a) : Off (a • f) :=
  off_of_eventually (h.1.smul ha) ((eventually_zero h.2).mono fun y e => by simp [e])

theorem off_of_le (h : Off f) (h' : IsBump g) (le : g ≤ f) : Off g :=
  off_of_eventually h' ((eventually_zero h.2).mono fun y e => ((le y).trans e.le).antisymm (h'.nonneg y))

theorem off_reflect (h : Off f) : Off (reflect f) := off_of_eventually h.1.reflect <|
  ((continuous_inv.tendsto' 1 1 inv_one).eventually (eventually_zero h.2)).mono fun y e => by simp [e]

theorem off_right (h : IsBump D) (hx : x ∉ tsupport D) : Off (right x D) := off_of_eventually (h.right x) <|
  (((by fun_prop : Continuous fun y : Pt K => y * x).tendsto' 1 x (one_mul x)).eventually (eventually_zero hx)).mono
    fun y e => by simp [e]

theorem eventually_graph {p : Pt K → ℝ → Prop} (h : ∀ᶠ z : Pt K × ℝ in 𝓝 (x, 0), p z.1 z.2) :
    ∀ᶠ θ in 𝓝[>] 0, ∀ ξ, Thin θ x ξ → ∀ y, 0 < ξ y → p y (ξ y) := by
  obtain ⟨r, pos, h⟩ := Metric.eventually_nhds_iff.1 h
  filter_upwards [Ioo_mem_nhdsGT pos] with θ hθ ξ thin y hy
  exact @h (y, ξ y) (max_lt ((thin.near y hy.ne').trans_lt hθ.2) (by simpa [abs_of_pos hy] using (thin.le y).trans_lt hθ.2))

theorem eventually_support {p : Pt K → Prop} (h : ∀ᶠ y in 𝓝 x, p y) : ∀ᶠ θ in 𝓝[>] 0, ∀ ξ, Thin θ x ξ → ∀ y, 0 < ξ y → p y :=
  eventually_graph (p := fun y _ => p y) (h.prod_inl_nhds _)

theorem eventually_mul_lt (c : ℝ) (pos : 0 < ε) : ∀ᶠ t : ℝ in 𝓝[>] 0, t * c < ε :=
  (((by fun_prop : Continuous fun t : ℝ => t * c).tendsto' 0 0 (zero_mul c)).eventually (gt_mem_nhds pos)).filter_mono nhdsWithin_le_nhds

variable (G V Q) in
structure Jet where
  d : ℝ
  S : (Pt K → ℝ) → G.Sub
  ξ : Pt K → ℝ
  curve : IsCurve V Q d S
  tame : Tame Q 1 ξ
  pos : 0 < deg ξ

def Jet.dim (j : Jet G V Q) : ℝ := deg j.ξ / j.d

theorem Jet.dim_pos (j : Jet G V Q) : 0 < j.dim := div_pos j.pos j.curve.pos

variable (G V Q) in
def jets : Filter (Jet G V Q) where
  sets := {s | ∀ᶠ d in atTop, ∀ S h, ∀ᶠ θ in 𝓝[>] 0, ∀ ξ t pos, Thin θ 1 ξ → (⟨d, S, ξ, h, t, pos⟩ : Jet G V Q) ∈ s}
  univ_sets := by simp
  sets_of_superset h le := Eventually.mono h fun _ h S c => (h S c).mono fun _ h ξ t pos thin => le (h ξ t pos thin)
  inter_sets h h' := (Eventually.and h h').mono fun _ h S c => ((h.1 S c).and (h.2 S c)).mono
    fun _ h ξ t pos thin => ⟨h.1 ξ t pos thin, h.2 ξ t pos thin⟩

theorem eventually_jets {p : Jet G V Q → Prop} : (∀ᶠ j in jets G V Q, p j) ↔
    ∀ᶠ d in atTop, ∀ S h, ∀ᶠ θ in 𝓝[>] 0, ∀ ξ t pos, Thin θ 1 ξ → p ⟨d, S, ξ, h, t, pos⟩ := Iff.rfl

theorem neBot_jets (h : G.HasCurve V Q) : (jets G V Q).NeBot := by
  refine ⟨fun e => ?_⟩
  obtain ⟨d, H, d0⟩ := ((eventually_jets.1 (eventually_false_iff_eq_bot.2 e)).and (eventually_gt_atTop 0)).exists
  obtain ⟨S, hS⟩ := h.exists_curve d0
  obtain ⟨θ, H, θ0, θ1⟩ := ((H S hS).and (Ioo_mem_nhdsGT one_pos)).exists
  obtain ⟨χ, hχ, le, one, near⟩ := exists_plateau_ball (1 : Pt K) θ0
  obtain ⟨C, tame⟩ := (eventually_tame h hχ).exists
  obtain ⟨t, lt, t0, tθ⟩ := ((eventually_mul_lt C one_pos).and (Ioo_mem_nhdsGT θ0)).exists
  refine H (t • χ) (tame.smul t0.le lt.le fun y hy => ?_) ?_
    ⟨fun y => (mul_le_of_le_one_right t0.le (le y)).trans tθ.le, fun y hy => (near y (right_ne_zero_of_mul hy)).le⟩
  · rw [sub_zero]; linarith [y.abs_u_le, near y hy]
  · rw [deg_smul]; exact mul_pos t0 (hχ.isBump.deg_pos (x := 1) (by simp [one]))

theorem jets_ge (d : ℝ) : ∀ᶠ j in jets G V Q, d ≤ j.d :=
  eventually_jets.2 ((eventually_ge_atTop d).mono fun _ h _ _ => .of_forall fun _ _ _ _ _ => h)

theorem jets_thin {p : (Pt K → ℝ) → Prop} (h : ∀ᶠ θ in 𝓝[>] 0, ∀ ξ, Thin θ 1 ξ → p ξ) : ∀ᶠ j in jets G V Q, p j.ξ :=
  eventually_jets.2 (.of_forall fun _ _ _ => h.mono fun _ h ξ _ _ => h ξ)

theorem jets_admissible (h : IsBump D) : ∀ᶠ j in jets G V Q, Admissible j.d (D + j.ξ) := by
  obtain ⟨d, -, adm⟩ := h.exists_admissible
  exact (jets_ge (d + 3)).mono fun j le => (adm.add (j.tame.admissible (by norm_num))).mono_degree le

theorem jets_finDeg (h : IsTestDivisor D) : ∀ᶠ j in jets G V Q, (j.S D).FinDeg ∧ (j.S j.ξ).FinDeg :=
  (jets_admissible h.isBump).mono fun j adm =>
    ⟨j.curve.finDeg h (adm.of_add_left j.tame.nonneg), j.curve.finDeg j.tame.1 (adm.of_add_right h.nonneg)⟩

theorem jets_inf (hf : Off f) : ∀ᶠ j in jets G V Q, j.S (f + j.ξ) = j.S f ⊓ j.S j.ξ :=
  (jets_thin (eventually_apart hf.2)).mono fun j => j.curve.map_add hf.isDivisor j.tame.isDivisor

theorem jets_relVal_add (hL : IsBump L) (hf : Off f) : ∀ᶠ j in jets G V Q, relVal (j.S (L + f)) (j.S (L + j.ξ)) = j.dim := by
  filter_upwards [jets_thin (eventually_apart hf.2), jets_admissible (hL.add hf.1)] with j apart adm
  rw [Jet.dim, ← pair_relVal j.curve hL.isDivisor hf.isDivisor j.tame.isDivisor apart adm, mul_div_cancel_left₀ _ j.curve.pos.ne']

theorem jets_relVal (hf : Off f) : ∀ᶠ j in jets G V Q, relVal (j.S f) (j.S j.ξ) = j.dim := by
  simpa only [zero_add] using jets_relVal_add .zero hf

theorem jets_gap_add (hL : IsTestDivisor L) (hf : Off f) (tf : IsTest f) (lt : Q f 1 < a) :
    ∀ᶠ j in jets G V Q, gap (j.S (L + f)) (j.S (L + j.ξ)) ≤ a * j.dim := by
  filter_upwards [jets_thin (eventually_apart hf.2), jets_admissible (hL.isBump.add hf.1),
    jets_thin (eventually_support (((Q.continuous tf).tendsto 1).eventually (ge_mem_nhds lt)))] with j apart adm le
  rw [Jet.dim, ← mul_div_assoc, le_div_iff₀' j.curve.pos, pair_gap j.curve hL ⟨tf, hf.nonneg⟩ j.tame.1 apart adm]
  exact j.tame.isDivisor.integral_mul_le (j.tame.integrable_mul (Q.continuous tf)) le

theorem jets_gap (hf : Off f) (tf : IsTest f) (lt : Q f 1 < a) : ∀ᶠ j in jets G V Q, gap (j.S f) (j.S j.ξ) ≤ a * j.dim := by
  simpa only [zero_add] using jets_gap_add .zero hf tf lt

theorem jets_contact_mono (hf : Off f) (hg : Off g) (le : f ≤ g) :
    ∀ᶠ j in jets G V Q, ∀ δ : Λ, contact δ (j.S f) (j.S j.ξ) ≤ contact δ (j.S g) (j.S j.ξ) := by
  filter_upwards [jets_relVal hf, jets_relVal hg] with j a b δ
  rw [contact, contact, a, b]
  exact sub_le_sub_left (lengthMod_mono le_rfl (j.curve.anti hf.isDivisor hg.isDivisor le) le_rfl) _

theorem jets_squeeze (hf : Off f) (t₀ : IsTestDivisor f₀) (hg : Off g) (tg : IsTest g) (ge : f₀ ≤ f) (le : f ≤ f₀ + g) (lt : Q g 1 < ε) :
    ∀ᶠ j in jets G V Q, ∀ {q : Λ} {e}, Near (j.S f₀) (j.S j.ξ) q e → Near (j.S f) (j.S j.ξ) q (e + ε) := by
  have h₀ := off_of_le hf t₀.isBump ge
  filter_upwards [jets_relVal hf, jets_relVal h₀, jets_contact_mono h₀ hf ge, jets_contact_mono hf (off_add h₀ hg) le,
    jets_gap_add t₀ hg tg lt, jets_inf h₀, jets_finDeg t₀, jets_finDeg (t₀.add ⟨tg, hg.nonneg⟩)] with j a b lo hi small inf fin fin' q e n δ hδ
  have n := abs_le.1 (n δ hδ)
  have c := contact_le_add_inf hδ (j.curve.add_le_left t₀.isDivisor hg.isDivisor) (j.S j.ξ)
  have l := contact_le_gap fin'.1 (fin.1.inf fin.2) hδ
  rw [inf] at small
  rw [b] at n
  rw [a, abs_le]
  constructor <;> linarith [lo δ, hi δ]

def ThinPairs (V : Places P law) (Q : Form K) (C d₀ : ℝ) (D : Pt K → ℝ) (x : Pt K) (p : G.Sub → G.Sub → Prop) : Prop :=
  ∀ d (S : (Pt K → ℝ) → G.Sub), d₀ ≤ d → IsCurve V Q d S → ∀ᶠ θ in 𝓝[>] 0, ∀ L ξ, Tame Q C L → Tame Q C ξ → Thin θ x ξ →
    p (S (L + D)) (S (L + ξ))

theorem ThinPairs.mono {d₀} {p p' : G.Sub → G.Sub → Prop} (h : ThinPairs V Q C d₀ D x p) (imp : ∀ A B, p A B → p' A B) :
    ThinPairs V Q C d₀ D x p' := fun d S le c => (h d S le c).mono fun _ h L ξ a b t => imp _ _ (h L ξ a b t)

theorem ThinPairs.eventually {d₀} {p : G.Sub → G.Sub → Prop} (h : ThinPairs V Q C d₀ D 1 p) (one : 1 ≤ C) (hL : Tame Q C L) :
    ∀ᶠ j in jets G V Q, p (j.S (L + D)) (j.S (L + j.ξ)) :=
  eventually_jets.2 ((eventually_ge_atTop d₀).mono fun d le S c => (h d S le c).mono fun _ h ξ t _ => h L ξ hL (t.mono one))

theorem form_reflect_right (Q : Form K) (h : IsTest D) (x : Pt K) : Q (reflect (right x D)) 1 = Q D x := by
  simp [Zeros.pairing_reflect Q (h.right x), Q.map_right h]

theorem exists_margin (h : G.HasCurve V Q) (hD : Tame Q C D) (hx : x ∉ tsupport D) (pos : 0 < ε) :
    ∃ g, Tame Q (C + 1) g ∧ x ∉ tsupport g ∧ Q g x < ε ∧ ∀ y ∈ tsupport D, 0 < g y := by
  have sub : tsupport D ⊆ {y | |y.u - 0| ≤ C} := closure_minimal hD.livesNear (isClosed_le (by fun_prop) (by fun_prop))
  obtain ⟨χ, hχ, -, one, supp⟩ := exists_plateau (U := {x}ᶜ ∩ {y | |y.u - 0| < C + 1}) hD.hasCompactSupport.isCompact
    (isOpen_compl_singleton.inter (isOpen_lt (by fun_prop) (by fun_prop)))
    fun y hy => ⟨fun e => hx (e ▸ hy), lt_of_le_of_lt (α := ℝ) (sub hy) (lt_add_one C)⟩
  obtain ⟨B, tame⟩ := (eventually_tame h hχ).exists
  obtain ⟨t, lt, small, t0⟩ := ((eventually_mul_lt B (show 0 < C + 1 by linarith [hD.zero_le])).and
    ((eventually_mul_lt (Q χ x) pos).and eventually_mem_nhdsWithin)).exists
  exact ⟨t • χ, tame.smul (le_of_lt t0) lt.le fun y hy => le_of_lt (supp (subset_tsupport _ hy)).2,
    fun mem => (supp (tsupport_smul_subset_right (fun _ => t) χ mem)).1 rfl, by rwa [Q.map_smul hχ.toIsTest],
    fun y hy => by simpa [one y hy] using t0⟩

theorem eventually_fits (hD : IsBump D) (hg : Continuous g) (pos : ∀ y ∈ tsupport D, 0 < g y) :
    ∀ᶠ θ in 𝓝[>] 0, ∀ ξ, Thin θ 1 ξ → Fits (reflect (D + g)) D ξ := by
  have cD := hD.continuous
  have cF := continuous_reflect (cD.add hg)
  refine (eventually_graph (p := fun z t => ∀ y ∈ tsupport D, y.freq * D y + z.freq * t < z.freq * reflect (D + g) (y⁻¹ * z)) ?_).mono
    fun θ h ξ thin y z hy hz => (h ξ thin z hz y (subset_tsupport _ hy.ne')).le
  refine hD.hasCompactSupport.isCompact.eventually_forall_of_forall_eventually fun y hy => ?_
  exact ContinuousAt.eventually_lt (Continuous.continuousAt (by fun_prop)) (Continuous.continuousAt (.mul (by fun_prop) (cF.comp (by fun_prop))))
    (by simpa [y.frequency_pos₂] using pos y hy)

theorem exists_close (h : G.HasCurve V Q) (C : ℝ) : ∃ d₀, ∀ {D x}, Tame Q C D → x ∉ tsupport D → ∀ ε > 0,
    ∃ g, Off g ∧ IsTest g ∧ Q g 1 < ε ∧ ∀ᶠ j in jets G V Q,
      ThinPairs V Q C d₀ D x fun A B => Close A B (j.S (reflect (right x D) + g)) (j.S j.ξ) (3 * ε) := by
  obtain ⟨d₀, H⟩ := exists_excess_le G V Q Q (max C (exp (C + (C + 1)) * (C + (C + 1))))
  refine ⟨max d₀ (2 * (C + C + C) * (C + C + C) + 1), fun {D x} hD hx ε pos => ?_⟩
  obtain ⟨g, hg, gx, small, above⟩ := exists_margin h hD hx pos
  have og := off_reflect (off_right hg.isBump gx)
  have off := off_add (off_reflect (off_right hD.isBump hx)) og
  refine ⟨_, og, (hg.toIsTest.right x).reflect, by rwa [form_reflect_right Q hg.toIsTest], ?_⟩
  rw [← reflect_add, ← right_add] at off ⊢
  have test := ((hD.1.add hg.1).right x).reflect
  filter_upwards [jets_ge d₀, jets_relVal off, jets_finDeg test, jets_thin (eventually_fits hD.isBump hg.continuous above),
    jets_gap off test.toIsTest (a := Q D x + ε) (by
      rw [form_reflect_right Q (hD.1.add hg.1).toIsTest, Q.map_add hD.toIsTest hg.toIsTest]; linarith)]
    with j large rel fin fits gap' d S le c
  have d0 := c.pos
  have j0 := j.dim_pos
  obtain ⟨r, r0, H⟩ := H (le_of_max_le_left le) large c j.curve (hD.mono (le_max_left ..))
    ((hD.add hg).reflect.mono (le_max_right ..)) hx (ε * j.dim / d) (by positivity)
  filter_upwards [Ioo_mem_nhdsGT r0, eventually_apart hx,
    eventually_support (((Q.continuous hD.toIsTest).tendsto x).eventually (le_mem_nhds (sub_lt_self _ pos)))] with θ hθ apart low L ξ hL hξ thin
  have adm : Admissible d (L + D + ξ) := ((hL.add hD).add hξ).admissible (by linarith [le_of_max_le_right le])
  have f₁ := c.finDeg (hL.1.add hD.1) (adm.of_add_left hξ.nonneg)
  have f₂ := c.finDeg (hL.1.add hξ.1) (adm.mono (add_le_add (le_add_of_nonneg_right hD.nonneg) le_rfl))
  have dim := pair_relVal c hL.isDivisor hD.isDivisor hξ.isDivisor (apart ξ thin) adm
  have ex := H (hL.mono (le_max_left ..)) (hξ.mono (le_max_left ..)) (thin.mono hθ.2.le) j.tame.isBump fin.2 fits
  rw [← reflect_right, ← dim, ← mul_assoc, div_mul_cancel₀ _ d0.ne'] at ex
  have ge := hξ.isDivisor.le_integral_mul (hξ.integrable_mul (Q.continuous hD.toIsTest)) (low ξ thin)
  rw [← pair_gap c hL.1 hD.1 hξ.1 (apart ξ thin) adm, ← dim, mul_left_comm] at ge
  have nn := relVal_nonneg (S (L + D)) (S (L + ξ))
  refine ⟨f₁, f₂, fin.1, fin.2, ?_, ?_⟩
  · rw [rel]; linarith [mul_nonneg (mul_pos pos j0).le nn]
  · rw [excess_swap f₁ f₂ fin.1 fin.2, rel]
    linarith [mul_le_mul_of_nonneg_left gap' nn, mul_le_mul_of_nonneg_left (le_of_mul_le_mul_left ge d0) j0.le]

end FontaineMazurTheory.Local.Kernel.Value
