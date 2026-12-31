import Gln.Reciprocity.FontaineMazur.JetTransfer.ExactContact.NullDivisorReduction
import Gln.Reciprocity.FontaineMazur.JetTransfer.ExactContact.Amplification
import Gln.ForMathlib.Compatibility02.Lemmas

open Filter Topology MetricLattice CompleteMetricLattice MeasureTheory Real Set
open scoped NNReal
noncomputable section
namespace FontaineMazurTheory.Transfer
open Cover

variable {K : Type} [Group K] [SheetGroup K] {Λ : DepthSpace} {P : PrimeDepths Λ} {law : FrobeniusLaw K}
  {V : Cover.Places P law} {Q : Form K} {E W B : Bundle Λ} {d : ℝ} {S : (Pt K → ℝ) → E.Sub}

open DeRham Bundle Lowering

variable [Fintype K] {G : Ground Λ} {S : (Pt K → ℝ) → G.Sub} {a u v : ℝ}

variable (S u v) in
def finiteContact (δ : Λ) (s : Finset (Icc 0 a)) (Y : K → Icc 0 a → G.Sub) : ℝ :=
  jointContact δ fun κ => sumOfProducts s (fun k => S (k.1 • cell (Ico u v) κ)) (Y κ)

theorem tendsto_finiteContact (h : IsPrecurve V d S) (δ : Λ) {y : K → RealFiltration G.Sub} (ha : 0 ≤ a)
    (top : ∀ κ, (y κ).step (-a) = ⊤) : Tendsto (fun s : Finset (Icc 0 a) => finiteContact S u v δ s fun κ k => (y κ).step (-k.1))
      atTop (𝓝 (sheetContact G.tensor S δ (Ico u v) y)) := by
  have each (κ) : Tendsto (fun s : Finset (Icc 0 a) => sumOfProducts s (fun k => S (k.1 • cell (Ico u v) κ)) fun k => (y κ).step (-k.1))
      atTop (𝓝 (condition G.tensor S (cell (Ico u v) κ) (y κ))) := by
    refine (tendsto_finsetSup_iSup _).trans_eq (congrArg 𝓝 (le_antisymm (iSup_le fun k => le_iSup₂_of_le k.1 k.2.1 le_rfl)
      (iSup₂_le fun k k0 => ?_)))
    obtain le | le := le_total k a
    · exact le_iSup_of_le ⟨k, k0, le⟩ le_rfl
    exact le_iSup_of_le ⟨a, ha, le_rfl⟩ (inf_le_inf (G.tensor.left_mono (h.anti ((isDivisor_sheet κ).smul ha)
      ((isDivisor_sheet κ).smul k0) (smul_le_smul_of_nonneg_right le (isDivisor_sheet κ).1))) (by simp [top]))
  exact (continuous_val.continuousAt.tendsto.comp
    (Tendsto.finset_inf'_nhds_apply Finset.univ_nonempty fun κ _ => tendsto_const_nhds.subRed (each κ))).sub
    (continuous_val.continuousAt.tendsto.comp (tendsto_const_nhds.subRed (Tendsto.finset_inf_nhds_apply fun κ _ => each κ)))

theorem abs_finiteContact_cut_le {N : ℝ → ℝ} (h : IsPrecurve V (d + Weil.deg N) S) (hN : BaseCurve.IsDivisor N) {δ : Λ} (hδ : 0 ≤ δ)
    {s : Finset (Icc 0 a)} {Y : K → Icc 0 a → G.Sub} {k₀} (mem : k₀ ∈ s) (top : ∀ κ, Y κ k₀ = ⊤) (uv : u ≤ v)
    (room : a * (v - u) < d) (zero : ∀ w, u ≤ w → N w = 0) :
    |finiteContact (fun D => S (base N + D)) u v δ s Y - finiteContact S u v δ s Y| ≤
      Fintype.card K * contact δ (S (base N)) (S (base (intervalStepFunction a u v))) := by
  have ha := k₀.2.1.trans k₀.2.2
  have hD (κ : K) (k : Icc 0 a) := (isDivisor_sheet (u := u) (v := v) κ).smul k.2.1
  have span := sup_base_eq_top h hN (isDivisor_intervalStepFunction (u := u) (v := v) ha)
    (fun w => (le_or_gt u w).imp (zero w) fun lt => indicator_of_notMem (fun h => lt.not_ge h.1) _) (by rw [deg_intervalStepFunction uv]; linarith)
  have above (κ k) := h.anti (hD κ k) (isDivisor_intervalStepFunction ha).base
    ((smul_le_smul_of_nonneg_right k.2.2 (isDivisor_sheet κ).1).trans (cell_le_intervalStepFunction ha κ))
  have split (κ k) := h.map_add hN.base (hD κ k) fun x => (le_or_gt u x.u).imp (zero _) fun lt => by
    rw [smul_cell_apply, if_neg fun h => lt.not_ge h.1.1]
  simp only [finiteContact, split]
  generalize S (base N) = R, S (base (intervalStepFunction a u v)) = Z at span above
  have low {X : Icc 0 a → G.Sub} {Z} (κ) (le : Z ≤ X k₀) : G.tensor.left Z ≤ sumOfProducts s X (Y κ) :=
    Finset.le_sup_of_le mem (by simpa [top] using G.tensor.left_mono le)
  have cut {X : Icc 0 a → G.Sub} (κ) (le : ∀ k, Z ≤ X k) :
      G.tensor.left R ⊓ sumOfProducts s X (Y κ) = sumOfProducts s (fun k => R ⊓ X k) (Y κ) := by
    have inside : sumOfProducts s (fun k => R ⊓ X k) (Y κ) ≤ G.tensor.left R :=
      Finset.sup_le fun k _ => inf_le_of_left_le (G.tensor.left_mono inf_le_left)
    refine le_antisymm ?_ (le_inf inside (Finset.sup_mono_fun fun k _ => inf_le_inf_right _ (G.tensor.left_mono inf_le_right)))
    calc _ ≤ G.tensor.left R ⊓ (G.tensor.left Z ⊔ sumOfProducts s (fun k => R ⊓ X k) (Y κ)) :=
          inf_le_inf_left _ <| Finset.sup_le fun k hk => by
            rw [show X k = Z ⊔ R ⊓ X k by rw [← sup_inf_assoc_of_le _ (le k), sup_comm, span, top_inf_eq], Tensor.left_sup_inf_right]
            exact sup_le_sup inf_le_left (Finset.le_sup_of_le hk le_rfl)
      _ ≤ _ := by
          rw [← inf_sup_assoc_of_le _ inside, ← InfHomClass.map_inf]
          exact sup_le (low κ (inf_le_inf_left R (le k₀))) le_rfl
  simpa only [Pi.inf_def, fun κ => cut κ (above κ), joint_const, zero_add, G.tensor.contact_left, G.dim_eq, one_mul, mul_one] using
    abs_joint_inf_sub_le hδ (fun _ : K => le_refl (G.tensor.left R))
      (fun κ => low (X := fun k => S (k.1 • cell (Ico u v) κ)) κ (above κ k₀)) (by rw [← SupHomClass.map_sup, span, TopHomClass.map_top])

variable {c : Scales (ℕ × ℝ)} (one : ∀ i, c.factor i = 1) (order : (c.filter : Filter (ℕ × ℝ)) ≤ atTop.curry atBot) {Λ' : DepthSpace}
  {Δ : c.DepthLimit (fun _ => Λ) Λ'} {G' : Ground Λ'} (L : c.GroundLimit Δ (fun _ => G) G')

include one order in
theorem exists_curve_of_large {T : ℝ → (Pt K → ℝ) → G.Sub} (curves : ∀ n > 0, IsCurve V Q n (T n)) (pos : 0 < d) :
    ∃ S : (Pt K → ℝ) → G'.Sub, IsCurve (V.map Δ.hom) Q d S ∧
    ∀ {a u v b : ℝ} {p : ℕ} {s : Finset (Icc 0 a)} {Y : K → Icc 0 a → ℕ × ℝ → G.Sub} {Y' : K → Icc 0 a → G'.Sub} {δ δ' k₀},
      (∀ κ k, L.SubLim (Y κ k) (Y' κ k)) → Δ.Lim δ δ' → (∀ i, 0 ≤ δ i ∧ δ i ≤ b • P p) → k₀ ∈ s → (∀ κ i, Y κ k₀ i = ⊤) →
      u ≤ v → a * (v - u) < d →
      Tendsto (fun i : ℕ × ℝ => i.1 * finiteContact (T i.1) u v (δ i) s (Y · · i)) c.filter (𝓝 (d * finiteContact S u v δ' s Y')) := by
  choose N null degree zero using fun n : ℕ => exists_low_null (le_max_right (n - d) 0)
  have hT (n) := curves (d + Weil.deg (N n)) (by rw [degree]; positivity)
  choose E e C shift using fun i : ℕ × ℝ => (hT i.1).exists_isShift ((null i.1).translate i.2) (by simpa)
  have ev {p : ℕ × ℝ → Prop} (h : ∀ᶠ n in atTop, ∀ᶠ u in atBot, p (n, u)) : ∀ᶠ i in c.filter, p i := order (eventually_curry_iff.2 h)
  have pre (i) : IsPrecurve V d (C i) := by simpa using (shift i).isPrecurve
  have light (n) : Tendsto (fun u => Weil.wt (translate u (N n))) atBot (𝓝 0) := by simpa using tendsto_exp_atBot.mul_const (Weil.wt (N n))
  have upper : HasUpperSlopes Q d c.filter c.factor (rescaled c C) := fun {L D a b} hL hD adm le lt => ev <| .of_forall fun n => by
    obtain ⟨m, am, mb⟩ := exists_between lt
    filter_upwards [eventually_slopesLE_low (hT n) (null n) (zero n) hL hD adm le am, (light n).eventually_le_const (sub_pos.2 mb)]
      with u h small
    simpa [rescaled, one] using ((shift (n, u)).slopesLE_iff (s := b) hL.isDivisor (hL.add hD).isDivisor).2 (h.mono (by linarith))
  have := fun i => (pre i).isNeutral
  have := c.isTame_of_isNeutral E (.of_forall fun i => (pre i).dim_eq.le)
  obtain ⟨E', ⟨A⟩⟩ := c.exists_bundleLimit Δ E
  obtain ⟨m, hm⟩ := exists_amplified K one e (fun i => (shift i).sub_bot) (fun i => (pre i).dim_eq)
    (fun U hU => ev <| .of_forall fun n => ((light n).neg.eventually (neg_zero (G := ℝ) ▸ hU)).mono fun u h => by
      rwa [← (shift (n, u)).shift] at h) A L
  have lim {D} (hD : IsDivisor D) : A.SubLim (C · D) (limitSections A C D) := by
    simpa [one] using subLim_limitSections (V := V) (φ := fun _ => .id Λ) A pre (fun D hD adm => .of_degGE
      (eventually_degGE (V := V) (φ := fun _ => .id Λ) pre upper pos hD adm (sub_one_lt _))) hD
  refine ⟨_, (isCurve_limit (V := V) (φ := fun _ => .id Λ) pre upper pos A Δ.lim_hom).map m, ?_⟩
  intro a u v b p s Y Y' δ δ' k₀ hY depth hδ mem top uv room
  have hD (κ : K) (k : Icc 0 a) := (isDivisor_sheet (u := u) (v := v) κ).smul k.2.1
  refine ((hm s (fun κ k => lim (hD κ k)) hY depth fun i => (hδ i).1).const_mul d).congr_dist
    (Metric.tendsto_nhds.2 fun θ θ0 => ev ?_)
  filter_upwards [tendsto_natCast_atTop_atTop.eventually_ge_atTop d] with n large
  have eq : d + Weil.deg (N n) = n := by rw [degree, max_eq_left (sub_nonneg.2 large), add_sub_cancel]
  obtain ⟨η, η0, small⟩ := exists_pos_mul_lt θ0 (n * Fintype.card K)
  filter_upwards [eventually_contact_left (hT n) (isDivisor_intervalStepFunction (u := u) (v := v) (k₀.2.1.trans k₀.2.2))
    (isDivisor_base (null n).nonneg (null n).regular.integrable) (admissible_base (null n).regular.integrable (by simpa))
    ((hδ 0).1.trans (hδ 0).2) le_rfl η0, eventually_le_atBot (u - 2)] with w apart low
  rw [left_base, eq] at apart
  have near := abs_finiteContact_cut_le (V := V) (S := T n) (N := translate w (N n)) (Y := (Y · · (n, w)))
    (by simpa [eq] using (hT n).1) ⟨(shift (n, w)).null.nonneg, (shift (n, w)).null.regular.integrable⟩ (hδ (n, w)).1 mem
    (top · _) uv room fun z le => zero n _ (by linarith)
  have ratio : d / (e (n, w)).ratio = n := div_eq_of_eq_mul (e _).ratio_pos.ne' (by simpa [← eq] using (shift (n, w)).ratio.symm)
  simp only [fun κ k => (shift (n, w)).sub_eq (hD κ k), eq, Real.dist_eq, sub_zero, abs_abs]
  rw [← mul_comm_div, ratio, ← mul_sub, abs_mul, Nat.abs_cast]
  refine small.trans_le' ((mul_le_mul_of_nonneg_left (near.trans ?_) n.cast_nonneg).trans_eq (mul_assoc ..).symm)
  exact mul_le_mul_of_nonneg_left ((contact_mono (hδ _).1 (hδ _).2 _ _).trans apart) (Nat.cast_nonneg _)

include one order L in
theorem exists_isTypical_limit (h : G.HasCurve V Q) (pos : 0 < d) :
    ∃ S : (Pt K → ℝ) → G'.Sub, IsTypical (V.map Δ.hom) Q d S G'.tensor := by
  choose! T curves using fun n (pos : 0 < n) => h.exists_curve pos
  obtain ⟨S, hS, lim⟩ := exists_curve_of_large one order L curves pos
  refine ⟨S, hS, fun {y a u v b x ε δ' p} hδ le ha top uv room near => ?_⟩
  obtain ⟨d', near, large⟩ := (near.and (eventually_ge_atTop d)).exists
  obtain ⟨S', hS', lim'⟩ := exists_curve_of_large one order L curves (pos.trans_le large)
  obtain ⟨δ, depth, between⟩ := ((Δ.lim_const one (P p)).smul |b|).exists_le (fun _ => smul_nonneg (abs_nonneg b) (P.nonneg p)) hδ
    (le.trans (smul_le_smul_of_nonneg_right (le_abs_self b) ((P.map Δ.hom).nonneg p)))
  have family (Y' : G'.Sub) : ∃ Y, L.SubLim Y Y' ∧ (Y' = ⊤ → ∀ i, Y i = ⊤) := by
    obtain rfl | ne := eq_or_ne Y' ⊤
    exacts [⟨_, L.top, by simp⟩, (L.exists_family Y').imp fun _ h => ⟨h, ne.elim⟩]
  choose Y hY whole using fun κ (k : Icc 0 a) => family ((y κ).step (-k.1))
  refine le_of_eq_of_le (congrArg (|· - x|) ?_) (near S' hS')
  refine tendsto_nhds_unique_of_eventuallyEq ((tendsto_finiteContact hS.1 δ' ha top).const_mul d)
    ((tendsto_finiteContact hS'.1 δ' ha top).const_mul d') ?_
  filter_upwards [eventually_ge_atTop {⟨a, ha, le_rfl⟩}] with s mem
  replace mem := Finset.singleton_subset_iff.1 mem
  exact tendsto_nhds_unique (lim hY depth between mem (fun κ => whole κ _ (top κ)) uv room)
    (lim' hY depth between mem (fun κ => whole κ _ (top κ)) uv (room.trans_le large))

variable (G) in
theorem exists_extension_isTypical : ∃ (Λ' : DepthSpace) (G' : Ground Λ') (φ : DepthHom Λ Λ'), G.IsIteratedLimit G' φ ∧
    ∀ {K : Type} [Group K] [SheetGroup K] [Fintype K] {P : PrimeDepths Λ} {law : FrobeniusLaw K} {V : Cover.Places P law} {Q d},
      G.HasCurve V Q → 0 < d → ∃ S : (Pt K → ℝ) → G'.Sub, IsTypical (V.map φ) Q d S G'.tensor := by
  have : ((atTop : Filter ℕ).curry (atBot : Filter ℝ)).NeBot := ⟨fun h => by
    simpa [eventually_curry_iff, -eventually_false_iff_eq_bot] using eventually_false_iff_eq_bot.2 h⟩
  let c : Scales (ℕ × ℝ) := .ofFilter (atTop.curry atBot) 1 (fun _ => one_pos) ⟨_, tendsto_fst.mono_left curry_le_prod⟩
  obtain ⟨Λ', Δ, G', ⟨L⟩⟩ := c.exists_limit fun _ => G
  exact ⟨Λ', G', _, L.isIteratedLimit_of_one_le_factor fun _ => le_rfl, exists_isTypical_limit (fun _ => rfl) (Scales.ofFilter_le _ _ _ _) L⟩

end FontaineMazurTheory.Transfer
