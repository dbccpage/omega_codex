import Gln.Reciprocity.FontaineMazur.Cover.Sections.Conditions

noncomputable section

open Filter Topology MetricLattice CompleteMetricLattice

namespace FontaineMazurTheory.Cover

variable {K : Type} [Group K] [SheetGroup K] {Λ : DepthSpace} {P : PrimeDepths Λ} {law : FrobeniusLaw K}
  {V : Places P law} {E W T : Bundle Λ} {X : Scales ℕ} [X.IsFar] [law.Along X] {d : ℝ} {S : (Pt K → ℝ) → E.Sub}
  {t : Tensor E W T} {Γ Γ' : T.Sub} {Y : (X.farBundle W).Sub} {fibre : Pt K → W.Sub} {D ψ : Pt K → ℝ} {a b e η : ℝ}

def NearNeutral (U : T.Sub) (ε : ℝ) : Prop := ∃ U' : T.Sub, dist U' U ≤ ε ∧ U'.DegGE (-ε)

theorem NearNeutral.mono (h : NearNeutral Γ a) (le : a ≤ b) : NearNeutral Γ b :=
  h.imp fun _ h => ⟨h.1.trans le, h.2.mono (neg_le_neg le)⟩

theorem NearNeutral.inf [T.IsNeutral] (h : NearNeutral Γ a) (h' : NearNeutral Γ' b) : NearNeutral (Γ ⊓ Γ') (a + b) :=
  let ⟨U, near, low⟩ := h
  let ⟨U', near', low'⟩ := h'
  ⟨U ⊓ U', (dist_inf_inf_le_add ..).trans (add_le_add near near'), neg_add a b ▸ low.inf low'⟩

theorem NearNeutral.tensor [IsSpace E] [IsSpace W] (t : Tensor E W T) {U : E.Sub} {Z : W.Sub} (h : NearNeutral U a)
    (h' : NearNeutral Z b) : NearNeutral (t.left U ⊔ t.right Z) (a + (1 - val U + a) * b) := by
  obtain ⟨U', near, low⟩ := h
  obtain ⟨Z', near', low'⟩ := h'
  have ha := dist_nonneg.trans near
  have hb := dist_nonneg.trans near'
  have le (U : E.Sub) : 0 ≤ 1 - val U := by simpa [IsSpace.dim_eq] using val_mono (le_top (a := U))
  refine ⟨t.left U' ⊔ t.right Z', (t.dist_sup_sup_le ..).trans ?_, by fin_deg, ?_⟩
  · simp only [IsSpace.dim_eq]
    linarith [mul_nonneg (val_nonneg Z') (dist_nonneg (x := U') (y := U)), mul_le_mul_of_nonneg_left near' (le U),
      mul_nonneg ha hb]
  · simp only [t.deg_sup low.1 low'.1, IsSpace.dim_eq]
    linarith [mul_le_mul_of_nonneg_left low'.2 (le U'), low.2,
      mul_nonpos_of_nonneg_of_nonpos (val_nonneg Z') (Bundle.IsNeutral.deg_nonpos low.1),
      mul_le_mul_of_nonneg_right (abs_le.1 ((abs_val_sub_val_le U' U).trans near)).1 hb]

theorem IsWeakCurve.eventually_nearNeutral (hS : IsWeakCurve V d S) (pos : 0 < e) :
    ∀ᶠ ψ in thin K, ∀ᶠ u in atBot, NearNeutral (S (left (.central u) ψ)) (e * (deg ψ / d)) := by
  refine eventually_thin.2 ⟨1, one_pos, fun χ hχ hdeg _ => ?_⟩
  have hd := hS.pos
  obtain ⟨ε, hε, eq⟩ : ∃ ε > 0, e * (deg χ / d) = 2 * ε := ⟨e * (deg χ / d) / 2, by positivity, by ring⟩
  filter_upwards [hS.approx_thin hχ ε hε, self_mem_nhdsWithin] with τ h (hτ : 0 < τ)
  filter_upwards [h.filter_mono le_sup_left,
    (Real.tendsto_exp_atBot.mul_const (wt χ + ε)).eventually_le_const (u := ε) (by simpa)] with u ⟨Z, near, low⟩ small
  rw [show e * (deg (τ • χ) / d) = τ * (2 * ε) by rw [deg_smul, ← eq]; ring]
  exact ⟨Z, by nlinarith, low.mono (by nlinarith)⟩

namespace Sections

variable (V X d S t Y fibre) in
structure CutOut (e : ℝ) (Γ : T.Sub) (D : Pt K → ℝ) : Prop where
  isBump : IsBump D
  vanishes : Vanishes V X d S t Y Γ D (e * deg D)
  low : (∀ᶠ u in atBot, NearNeutral (fibre (.central u)) e) → NearNeutral Γ (3 * e * (deg D / d))

variable (hS : IsWeakCurve V d S) [IsSpace W]
include hS

theorem cutOut_top : CutOut V X d S t Y fibre e ⊤ 0 :=
  have := hS.isSpace
  have := t.isNeutral
  ⟨.zero, by simpa using vanishes_zero hS, fun _ => ⟨⊤, by simp, by simpa using Bundle.Sub.DegGE.top⟩⟩

variable (rational : X.IsRational V Y fibre) (pos : 0 < e)
include rational pos

variable (t) in
theorem eventually_exists_condition : ∀ᶠ ψ in thin K, ∀ Γ D, CutOut V X d S t Y fibre e Γ D →
    ∃ Γ' ≤ Γ, ∃ D', CutOut V X d S t Y fibre e Γ' D' ∧ deg D' = deg D + deg ψ ∧
      val Γ - val Γ' ≤ relVal (X.old Γ) (kernel X S t Y ψ) := by
  have := hS.isSpace
  have := t.isNeutral
  obtain ⟨C, hC⟩ := exists_chart V X
  obtain ⟨θ, hθ, near⟩ := rational e pos
  filter_upwards [thin_val X hS, thin_le hθ, thin_dist_lt hθ, hS.eventually_nearNeutral (lt_min pos one_pos)]
    with ψ ⟨hψ, hz, _, z⟩ small close low Γ D cut
  obtain ⟨R, _, hR⟩ := cut.isBump.exists_livesNear
  obtain ⟨R', _, hR'⟩ := hψ.exists_livesNear
  obtain ⟨u, low, low', lt⟩ := (low.and ((eventually_imp_distrib_left.2
    (id : (∀ᶠ u in atBot, NearNeutral (fibre (.central u)) e) → _)).and (eventually_lt_atBot (-R - R')))).exists
  have hy := hψ.left (.central u)
  have sum : deg (D + left (.central u) ψ) = deg D + deg ψ := by rw [cut.isBump.deg_add hy, deg_left]
  refine ⟨Γ ⊓ (t.left (S (left (.central u) ψ)) ⊔ t.right (fibre (.central u))), inf_le_left, _,
    ⟨cut.isBump.add hy, ?_, fun h => ?_⟩, sum, ?_⟩
  · refine (cut.vanishes.add hS cut.isBump.isDivisor hy.isDivisor (fun x => ?_) inf_le_left inf_le_right).mono ?_
    · by_contra! ne
      have a := abs_le.1 (hR x ne.1)
      have b := abs_le.1 (hR'.left _ x ne.2)
      rw [Pt.central_u] at b
      linarith [a.1, b.2]
    · specialize near _ _ (hC ▸ C.nonneg hy.integrable hy.nonneg) 
        (X.farDepth_le_ballDepth V (y := .central u) hy.integrable (fun _ => small _) fun x ne => by simpa using close _ ne)
      rw [dist_red, hC, C.size_eq hy.integrable, ← deg, deg_left] at near
      rw [sum, hC]
      linarith [lengthMod_nonneg (C (left (.central u) ψ)) Y (X.old (fibre (.central u)))]
  · refine ((cut.low h).inf (low.tensor t (low' h))).mono ?_
    rw [z, sum, add_div]
    linarith [mul_le_mul_of_nonneg_right (min_le_left e 1) hz.le,
      mul_le_mul_of_nonneg_right (min_le_right e 1) (mul_pos hz pos).le]
  · simpa [hS.map_zero, relVal, kernel] using
      hS.relVal_le_far_of_specialises X t hψ .zero (rational.specialises (.central u)) Γ

theorem CutOut.exists_batch (cut : CutOut V X d S t Y fibre e Γ D) (hη : 0 < η) :
    ∃ Γ' ≤ Γ, ∃ D', CutOut V X d S t Y fibre e Γ' D' ∧ deg D' - deg D ∈ Set.Icc η (2 * η) ∧ ∀ᶠ ψ in thin K,
      deg ψ / d * (d * (val Γ - val Γ')) ≤
        (deg D' - deg D) * (relVal (X.old Γ) (kernel X S t Y ψ) + e * (deg ψ / d)) := by
  have hd := hS.pos
  obtain ⟨s, mem, hs⟩ := (thin_deg_pos.and ((thin_deg_lt hη).and (eventually_exists_condition t hS rational pos))).exists_mem
  let r (ψ) := relVal (X.old Γ) (kernel X S t Y ψ) / (deg ψ / d)
  have bdd : BddBelow (r '' s) := ⟨0, Set.forall_mem_image.2 fun ψ h =>
    div_nonneg (relVal_nonneg ..) (div_pos (hs ψ h).1 hd).le⟩
  obtain ⟨_, ⟨ψ, hψ, rfl⟩, least⟩ := Real.lt_sInf_add_pos ((nonempty_of_mem mem).image r) pos
  obtain ⟨hdeg, small, step⟩ := hs ψ hψ
  have many (n : ℕ) : ∃ Γ' ≤ Γ, ∃ D', CutOut V X d S t Y fibre e Γ' D' ∧ deg D' - deg D = n * deg ψ ∧
      val Γ - val Γ' ≤ n * relVal (X.old Γ) (kernel X S t Y ψ) := by
    induction n with
    | zero => exact ⟨Γ, le_rfl, D, cut, by simp, by simp⟩
    | succ n ih =>
      obtain ⟨Γ₁, le₁, D₁, cut₁, e₁, c₁⟩ := ih
      obtain ⟨Γ₂, le₂, D₂, cut₂, e₂, c₂⟩ := step _ _ cut₁
      have := relVal_mono (OrderHomClass.mono X.old le₁) (le_refl (kernel X S t Y ψ))
      exact ⟨Γ₂, le₂.trans le₁, D₂, cut₂, by push_cast; linarith, by push_cast; linarith⟩
  obtain ⟨Γ', le, D', cut', eq, cost⟩ := many ⌈η / deg ψ⌉₊
  refine ⟨Γ', le, D', cut', eq ▸ ⟨(div_le_iff₀ hdeg).1 (Nat.le_ceil _), ?_⟩, ?_⟩
  · have := mul_lt_mul_of_pos_right (Nat.ceil_lt_add_one (div_pos hη hdeg).le) hdeg
    rw [add_mul, div_mul_cancel₀ _ hdeg.ne'] at this
    linarith
  filter_upwards [mem] with φ hφ
  have hz := (hs φ hφ).1
  have le : r ψ ≤ r φ + e := by linarith [csInf_le bdd ⟨φ, hφ, rfl⟩]
  rw [eq]
  generalize ⌈η / deg ψ⌉₊ = n at cost
  calc _ ≤ deg φ / d * (d * (n * relVal (X.old Γ) (kernel X S t Y ψ))) := by gcongr
    _ = deg φ / d * (n * deg ψ) * r ψ := by simp only [r]; field_simp
    _ ≤ deg φ / d * (n * deg ψ) * (r φ + e) := by gcongr
    _ = _ := by simp only [r]; field_simp

end Sections

end FontaineMazurTheory.Cover
