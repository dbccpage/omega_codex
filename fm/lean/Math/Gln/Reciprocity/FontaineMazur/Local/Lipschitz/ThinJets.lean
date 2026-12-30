import Gln.Reciprocity.FontaineMazur.Local.Lipschitz.Slopes

noncomputable section

open MeasureTheory Set Filter Topology MetricLattice Function
open scoped Pointwise

namespace FontaineMazurTheory.Local.Lipschitz

open Cover

variable {K : Type} [Group K] [SheetGroup K] {len D E E' L ξ f f' : Pt K → ℝ} {A M d ε ε' : ℝ} {Q : Form K}
  {Λ : DepthSpace} {P : PrimeDepths Λ} {law : FrobeniusLaw K} {V : Cover.Places P law} {G : Ground Λ}
  {S : (Pt K → ℝ) → G.Sub} {κ : (Pt K → ℝ) → Λ} {q q' δ : Λ}

theorem abs_size_inf_sub_le (δ q q' : Λ) : |size (δ ⊓ q) - size (δ ⊓ q')| ≤ ‖q - q'‖ := by
  rw [← size_sub, inf_comm δ, inf_comm δ]
  exact (abs_size_le _).trans (norm_inf_sub_inf_le_norm ..)

def Close (d : ℝ) (S : (Pt K → ℝ) → G.Sub) (L E ξ : Pt K → ℝ) (q : Λ) (ε : ℝ) : Prop :=
  ∀ δ : Λ, 0 ≤ δ → |d * contact δ (S (L + E)) (S (L + ξ)) - deg ξ * size (δ ⊓ q)| ≤ ε * deg ξ

theorem Close.move (h : Close d S L E ξ q (ε / 2)) (nonneg : 0 ≤ ξ) (near : ‖q - q'‖ ≤ ε / 2) : Close d S L E ξ q' ε :=
  fun δ hδ => by
    obtain ⟨_, _⟩ := abs_le.1 (h δ hδ)
    obtain ⟨_, _⟩ := abs_le.1 ((abs_size_inf_sub_le δ q q').trans near)
    have := Cover.deg_nonneg nonneg
    exact abs_le.2 ⟨by nlinarith, by nlinarith⟩

theorem contact_le_contact (c : Cover.IsCurve V Q d S) (hL : IsBump L) (hξ : IsBump ξ) (hE : IsBump E) (hE' : IsBump E')
    (le : E ≤ E') (apart : ∀ y, E' y = 0 ∨ ξ y = 0) (adm : Admissible d (L + ξ + E')) (hδ : 0 ≤ δ) :
    d * contact δ (S (L + E)) (S (L + ξ)) ≤ d * contact δ (S (L + E')) (S (L + ξ)) := by
  have both y : 0 ≤ E' y ∧ 0 ≤ ξ y := ⟨hE'.nonneg y, hξ.nonneg y⟩
  have span := c.map_inf_of_admissible (hL.add hE').isDivisor (hL.add hξ).isDivisor (adm.mono fun y => by
    simp only [Pi.sup_apply, Pi.add_apply]; grind)
  rw [show (L + E') ⊓ (L + ξ) = L by ext y; simp only [Pi.inf_apply, Pi.add_apply]; grind] at span
  have := contact_le_of_ge hδ (c.anti (hL.add hE).isDivisor (hL.add hE').isDivisor (add_le_add le_rfl le))
    (le_refl (S (L + ξ)))
  rw [← span] at this
  refine mul_le_mul_of_nonneg_left ?_ c.pos.le
  nlinarith [size_nonneg hδ,
    val_mono (sup_le (c.add_le_left hL.isDivisor hE.isDivisor) (c.add_le_left hL.isDivisor hξ.isDivisor))]

variable (k : Kernel.IsKernel G V Q κ)
include k

theorem exists_norm_sub_le {B : Set (Pt K)} (hB : IsCompact B) (off : 1 ∉ B) (pos : 0 < ε) : ∃ η > 0, ∀ {f f'},
    IsBump f → IsBump f' → support f ⊆ B → support f' ⊆ B → (∀ x ∈ B, |f x - f' x| ≤ η) → ‖κ f - κ f'‖ ≤ ε := by
  obtain ⟨χ, hχ, -, one, sub⟩ := exists_plateau hB isOpen_compl_singleton (subset_compl_singleton_iff.2 off)
  have isOff {f} (h : IsBump f) (zero : ∀ x, χ x = 0 → f x = 0) : Kernel.Off f :=
    ⟨h, fun mem => sub (closure_mono (fun x => mt (zero x)) mem) rfl⟩
  have oχ := isOff hχ.isBump fun _ => id
  obtain ⟨η, hη, lt⟩ := exists_pos_mul_lt pos (size (κ χ))
  have key {f f'} (h : IsBump f) (h' : IsBump f') (s : support f ⊆ B) (s' : support f' ⊆ B)
      (le : ∀ x ∈ B, f x - f' x ≤ η) : κ f - κ f' ≤ η • κ χ := by
    have zero {f : Pt K → ℝ} (s : support f ⊆ B) x (z : χ x = 0) : f x = 0 := by_contra fun no => by
      simp [one x (s no)] at z
    have sum := h'.add (hχ.isBump.smul hη.le)
    have rest := isOff (sum.sub h fun x => by
      by_cases z : f x = 0
      · exact z.trans_le (sum.nonneg x)
      · simpa [one x (s z), add_comm] using le x (s z)) fun x z => by simp [zero s x z, zero s' x z, z]
    have := k.map_add (isOff h (zero s)) rest
    rw [add_sub_cancel, k.map_add (isOff h' (zero s')) (isOff (hχ.isBump.smul hη.le) fun x z => by simp [z]),
      k.map_smul oχ hη.le] at this
    rw [sub_le_iff_le_add', this]
    exact le_add_of_nonneg_right (k.nonneg rest)
  refine ⟨η, hη, fun h h' s s' le => ?_⟩
  rw [norm_eq_size_abs]
  refine (size_mono (abs_le'.2 ⟨key h h' s s' fun x hx => (abs_sub_le_iff.1 (le x hx)).1, ?_⟩)).trans (by simp; linarith)
  rw [neg_sub]
  exact key h' h s' s fun x hx => (abs_sub_le_iff.1 (le x hx)).2

theorem continuousAt_right (hE : IsBump E) {x : Pt K} (hx : x ∉ tsupport E) :
    ContinuousAt (fun x => κ (right x E)) x := by
  obtain ⟨U, near, sub, hU⟩ := local_compact_nhds ((isClosed_tsupport E).compl_mem_nhds hx)
  have hB := hE.hasCompactSupport.isCompact.mul hU.inv
  have cont := hE.continuous
  have s {y} (hy : y ∈ U) : support (right y E) ⊆ tsupport E * U⁻¹ := fun z hz =>
    ⟨z * y, subset_tsupport _ (right_ne_zero_of_mul hz), y⁻¹, by simpa, by simp⟩
  refine Metric.nhds_basis_closedBall.tendsto_right_iff.2 fun ε pos => ?_
  obtain ⟨η, hη, le⟩ := exists_norm_sub_le k hB (fun ⟨a, ha, b, hb, e⟩ => sub hb (eq_inv_of_mul_eq_one_left e ▸ ha)) pos
  have : Continuous fun p : Pt K × Pt K => |right p.1 E p.2 - right x E p.2| := by simp only [right_apply]; fun_prop
  filter_upwards [near, hB.eventually_forall_of_forall_eventually (x₀ := x)
    (P := fun y z => |right y E z - right x E z| ≤ η) fun z _ => (this.tendsto _).eventually_le_const (by simpa)] with y hy h
  exact mem_closedBall_iff_norm.2 (le (hE.right y) (hE.right x) (s hy) (s (mem_of_mem_nhds near)) h)

variable (m : Modest len Q M) (hD : IsBump D) (hE : IsBump E) (lip : Lip len A E) (apart : Disjoint (tsupport D) (tsupport E))
include m hD hE lip apart

theorem thin_at : ∀ᶠ d in atTop, ∀ {S : (Pt K → ℝ) → G.Sub}, Cover.IsCurve V Q d S → ∀ x ∈ tsupport D, ∀ ε > 0,
    ∃ θ > 0, ∀ {L ξ}, IsTestDivisor L → IsTestDivisor ξ → Lip len A L → Lip len A ξ → L + ξ ≤ D →
      Kernel.Thin θ x ξ → Close d S L E ξ (κ (right x E)) ε := by
  obtain ⟨χ, hχ, le_one, one, sub⟩ :=
    exists_plateau hE.hasCompactSupport (isClosed_tsupport D).isOpen_compl apart.subset_compl_left
  obtain ⟨C₁, t₁⟩ := (m.eventually_tame hE A).exists
  obtain ⟨C₂, t₂⟩ := m.tame hχ
  obtain ⟨C, tame, large⟩ := ((m.eventually_tame hD A).and (eventually_ge_atTop (C₁ + C₂))).exists
  obtain ⟨d₀, -, adm⟩ := (hD.add (hE.add hχ.isBump)).exists_admissible
  filter_upwards [k.thin C, eventually_ge_atTop d₀] with d thin hd S c x hx ε pos
  obtain ⟨e, he, norm⟩ := exists_norm_sub_le k ((Homeomorph.mulRight x).isCompact_preimage.2 hχ.hasCompactSupport)
    (fun h => sub h (by simpa)) (half_pos pos)
  obtain ⟨η, hη, η1, ηe⟩ : ∃ η > 0, η ≤ 1 ∧ η ≤ e / x.freq := ⟨_, by positivity, min_le_left .., min_le_right ..⟩
  obtain ⟨F, hF, lipF, le, near⟩ := exists_below hE lip hη
  replace t₁ := t₁ hF le lipF
  have zE y (z : χ y = 0) : E y = 0 := by_contra fun no => by simp [one y (subset_tsupport _ no)] at z
  have zF (s : ℝ) y (z : χ y = 0) : (F + s • χ) y = 0 := by
    simpa [z] using le_antisymm ((le y).trans (zE y z).le) (hF.nonneg y)
  have key (s : ℝ) (hs : 0 ≤ s) (sη : s ≤ η) : ∃ θ > 0, ∀ {L ξ}, Kernel.Tame Q C L → Kernel.Tame Q C ξ →
      Kernel.Thin θ x ξ → Close d S L (F + s • χ) ξ (κ (right x E)) ε := by
    have c₁ := nonneg_of_tame t₁
    have c₂ := nonneg_of_tame t₂
    have t : Kernel.Tame Q C (F + s • χ) := ⟨hF.add (hχ.smul hs),
      (t₁.livesNear.mono (by linarith)).add ((t₂.livesNear.mono (by linarith)).smul s),
      fun y => show F y + s * χ y ≤ C by nlinarith [t₁.le y, t₂.le y], fun y => by
        rw [Q.map_add hF.1 (hχ.1.smul s), Q.map_smul hχ.1]
        grw [abs_add_le, abs_mul, abs_of_nonneg hs, sη, η1, t₁.pairing y, t₂.pairing y, ← large]
        linarith⟩
    obtain ⟨θ, hθ, h⟩ := thin c t (x := x) (fun mem => sub (closure_mono (fun y => mt (zF s y)) mem) hx) _ (half_pos pos)
    refine ⟨θ, hθ, fun a b c => Close.move (h a b c) b.nonneg (norm (t.isBump.right x) (hE.right x)
      (fun y hy => subset_tsupport χ (mt (zF s _) (right_ne_zero_of_mul hy)))
      (fun y hy => subset_tsupport χ (mt (zE _) (right_ne_zero_of_mul hy))) fun y _ => ?_)⟩
    rw [right_apply, right_apply, ← mul_sub, abs_mul, abs_of_pos x.frequency_pos₂, ← le_div_iff₀' x.frequency_pos₂]
    have h0 := hχ.apply_nonneg (y * x)
    have h1 : χ (y * x) ≤ 1 := le_one _
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    exact abs_le.2 ⟨by nlinarith [near (y * x)], by nlinarith [le (y * x)]⟩
  obtain ⟨θ, hθ, lower⟩ := key 0 le_rfl hη.le
  obtain ⟨θ', hθ', upper⟩ := key η hη.le le_rfl
  refine ⟨min θ θ', by positivity, fun {L ξ} hL hξ lipL lipξ sum th δ hδ => ?_⟩
  have ξD := (le_add_of_nonneg_left hL.nonneg).trans sum
  have tL := tame hL ((le_add_of_nonneg_right hξ.nonneg).trans sum) lipL
  have tξ := tame hξ ξD lipξ
  have th' {t} (l : min θ θ' ≤ t) : Kernel.Thin t x ξ := ⟨fun y => (th.le y).trans l, fun y h => (th.near y h).trans l⟩
  have either y : χ y = 0 ∨ ξ y = 0 := or_iff_not_imp_left.2 fun h =>
    le_antisymm ((ξD y).trans (image_eq_zero_of_notMem_tsupport (sub (subset_tsupport _ h))).le) (hξ.nonneg y)
  have above : E ≤ F + η • χ := fun y => by
    by_cases z : E y = 0
    · exact z.trans_le ((hF.add (hχ.smul hη.le)).nonneg y)
    · simpa [one y (subset_tsupport _ z)] using near y
  have adm' : Admissible d (L + ξ + (F + η • χ)) := (adm.mono_degree hd).mono
    (add_le_add sum (add_le_add le fun y => mul_le_of_le_one_left (hχ.nonneg y) η1))
  have h1 := (abs_le.1 (lower tL tξ (th' (min_le_left ..)) δ hδ)).1
  have h2 := (abs_le.1 (upper tL tξ (th' (min_le_right ..)) δ hδ)).2
  rw [zero_smul, add_zero] at h1
  have h3 := contact_le_contact c hL.isBump hξ.isBump hF.isBump hE le (fun y => (either y).imp_left (zE y))
    (adm'.mono (add_le_add le_rfl above)) hδ
  have h4 := contact_le_contact c hL.isBump hξ.isBump hE (hF.add (hχ.smul hη.le)).isBump above
    (fun y => (either y).imp_left (zF η y)) adm' hδ
  exact abs_le.2 ⟨by linarith, by linarith⟩

theorem thin_uniform : ∀ᶠ d in atTop, ∀ {S : (Pt K → ℝ) → G.Sub}, Cover.IsCurve V Q d S → ∀ ε > 0, ∀ᶠ θ in 𝓝 0,
    ∀ x ∈ tsupport D, ∀ {L ξ}, IsBump L → IsBump ξ → Lip len A L → Lip len A ξ → L + ξ ≤ D →
      Kernel.Thin θ x ξ → Close d S L E ξ (κ (right x E)) ε := by
  filter_upwards [thin_at k m hD hE lip apart] with d h S c ε pos
  refine hD.hasCompactSupport.isCompact.eventually_forall_of_forall_eventually fun x hx => ?_
  obtain ⟨θ, hθ, h⟩ := h c x hx _ (half_pos pos)
  filter_upwards [(eventually_le_nhds (half_pos hθ)).prod_nhds
    ((Metric.tendsto_nhds.1 (continuousAt_right k hE (disjoint_left.1 apart hx)) _ (half_pos pos)).and
      (Metric.tendsto_nhds.1 tendsto_id _ (half_pos hθ)))]
  rintro ⟨t, y⟩ ⟨ht, near, hy⟩ L ξ hL hξ lipL lipξ sum th
  dsimp only [id] at *
  refine Close.move (fun δ hδ => ?_) hξ.nonneg ((dist_eq_norm' ..).ge.trans near.le)
  obtain ⟨F, a⟩ := exists_approx hL lipL
  obtain ⟨F', b⟩ := exists_approx hξ lipξ
  have lim : Tendsto (fun n => S (F n + E)) atTop (𝓝 (S (L + E))) := by
    refine tendsto_iff_dist_tendsto_zero.2 (squeeze_zero (g := fun n => (deg L - deg (F n)) / d) (fun _ => dist_nonneg)
      (fun n => (le_div_iff₀' c.pos).2 ?_) (by simpa using (a.tendsto_deg.const_sub (deg L)).div_const d))
    simpa [hL.deg_add hE, (a.test n).isBump.deg_add hE] using
      c.dist_le_of_le ((a.test n).isBump.add hE).isDivisor (hL.add hE).isDivisor (add_le_add (a.le n) le_rfl)
  exact le_of_tendsto_of_tendsto' (((tendsto_const_nhds.contact lim ((a.add b).tendsto_curve c)).const_mul d).sub
    (b.tendsto_deg.mul_const _)).abs (b.tendsto_deg.const_mul _) fun n =>
      h (a.test n) (b.test n) (a.lip n) (b.lip n) (((a.add b).le n).trans sum)
        ⟨fun z => by linarith [b.le n z, th.le z], fun z hz => by
          linarith [dist_triangle z y x, th.near z ((((b.test n).apply_nonneg z).lt_of_ne' hz).trans_le (b.le n z)).ne']⟩ δ hδ

end FontaineMazurTheory.Local.Lipschitz
