import Gln.Reciprocity.FontaineMazur.Cover.Sheet.Patching
import Gln.Reciprocity.FontaineMazur.Cover.Sheet.Sections
import Gln.Reciprocity.FontaineMazur.Cover.Sheet.SpanningReductions

noncomputable section

open MeasureTheory Real Set Filter Topology MetricLattice

namespace FontaineMazurTheory.Cover.Sheet

open Bundle

variable {K : Type} [Group K] [SheetGroup K] {Λ : DepthSpace} {P : PrimeDepths Λ} {law : FrobeniusLaw K}
  {V : Places P law} {E W T : Bundle Λ}

variable {X : Scales ℕ} [X.IsFar] [law.Along X] [IsSpace W] {Wa Wb : Bundle Λ} [IsSpace Wa] [IsSpace Wb] {ε ε' d : ℝ} {p p' : ℕ}

variable (K X Wa) in
structure MarkSystem where
  radius : ℝ
  net : Net K radius
  marks : ℝ → K → Wa.Sub
  far : K → (X.farBundle Wa).Sub

structure MarkSystem.Within (A : MarkSystem K X Wa) (V : Places P law) (ε : ℝ) (p : ℕ) : Prop where
  radius_le : A.radius ≤ ε
  isFarMarks : ∃ θ ϑ, IsFarMarks X V A.net ε θ ϑ (ε / A.net.points.card) A.marks A.far
  spans : ∀ p' ≤ p, law.Good p' → ∀ u, ∀ δ > (0 : ℝ), SpansMod (δ • P p') A.net.points (A.marks u) (ε * (δ * log p'))

private theorem grading_mono {r : ℝ} {N : Net K r} {m : K → E.Sub} (h : IsGrading N ε m) (le : ε ≤ ε') : IsGrading N ε' m :=
  ⟨h.1.trans le, by linarith [h.2]⟩

private theorem farMarks_mono {r θ ϑ k k' : ℝ} {N : Net K r} {m : ℝ → K → E.Sub} {far} (h : IsFarMarks X V N ε θ ϑ k m far)
    (le : ε ≤ ε') (le' : k ≤ k') : IsFarMarks X V N ε' θ ϑ k' m far :=
  ⟨h.depth_pos, h.width_pos, fun u => grading_mono (h.grading u) le, grading_mono h.grading_far le,
    fun u κ hκ => (h.degGE u κ hκ).mono (by gcongr), fun κ hκ => (h.degGE_far κ hκ).mono (by gcongr),
    fun u c hc a b κ hκ Ω hΩ Y hY => (h.lengthMod_le u c hc a b κ hκ Ω hΩ Y hY).trans (by gcongr; exact hc.deg_nonneg)⟩

private theorem one_le_card_points {r : ℝ} (N : Net K r) : (1 : ℝ) ≤ N.points.card :=
  Nat.one_le_cast.2 (Finset.card_pos.2 ⟨_, N.round_mem 1⟩)

theorem MarkSystem.Within.mono {A : MarkSystem K X Wa} (h : A.Within V ε p) (le : ε ≤ ε') (le' : p' ≤ p) :
    A.Within V ε' p' := by
  obtain ⟨θ, ϑ, far⟩ := h.isFarMarks
  exact ⟨h.radius_le.trans le, ⟨θ, ϑ, farMarks_mono far le (by gcongr)⟩,
    fun n hn good u δ pos => (h.spans n (hn.trans le') good u δ pos).mono (by gcongr)⟩

theorem MarkSystem.Within.isNegligible {A : MarkSystem K X Wa} (h : A.Within V ε p) (t' : Tensor Wa Wb W)
    (le : 2 * ε * d + ε ≤ ε') : IsNegligible ε' d A.net fun κ => (X.farTensor t').left (A.far κ) := by
  obtain ⟨θ, ϑ, far⟩ := h.isFarMarks
  let e := (X.farTensor t').leftEmbedding IsSpace.dim_eq
  refine ⟨ε, _, ⟨by simpa [IsSpace.dim_eq] using far.grading_far.1, ?_⟩, fun κ hκ => e.degGE_sub (far.degGE_far κ hκ), ?_⟩
  · have := far.grading_far.2
    rwa [← e.val_sub, map_finset_sup] at this
  · rwa [mul_div_cancel₀ _ (one_pos.trans_le (one_le_card_points _)).ne']

variable (X) in
theorem exists_markSystem {G : Ground Λ} (marks : G.HasMarks V univ) (pos : 0 < ε) (p : ℕ) :
    ∃ A : MarkSystem K X G.toBundle, A.Within V ε p := by
  obtain ⟨N, hN⟩ := marks ε pos
  obtain ⟨ε', far, pos', le⟩ := ((eventually_isFarMarks (W := G.toBundle) X V pos N pos).and (Ioc_mem_nhdsGT pos)).exists
  obtain ⟨h, M, hM⟩ := hN ε' pos' p
  have hpos := one_pos.trans_le hM.one_le
  have := one_le_card_points N
  obtain ⟨a, ha⟩ := far hM (ε / N.points.card / h) (by positivity)
  rw [mul_div_cancel₀ _ hpos.ne'] at ha
  exact ⟨⟨ε, N, _, a⟩, le_rfl, ⟨_, _, ha⟩, fun n hn good u δ hδ => (hM.spansMod_prime good hn trivial hδ).mono (by gcongr)⟩

variable (V X) in
theorem eventually_patches (t : Tensor E W T) (t' : Tensor Wa Wb W) {r η l : ℝ} (hr : 0 < r) (hη : 0 < η) (hl : 0 < l)
    {C : Net K r} (jordan : Tendsto (fun ρ => volume.real (C.edge ρ)) (𝓝[>] 0) (𝓝 0)) (p : ℕ) :
    ∀ᶠ rb in 𝓝[>] 0, ∀ Nb : Net K rb, ∀ᶠ ε' in 𝓝[>] 0, ∀ h (M : ℝ → K → Wb.Sub), IsMarks V univ Nb ε' p h M →
    ∃ C₀ > 0, ∀ᶠ q in atTop, ∀ (w : Window) θ, w.width = l → w.order ≤ θ → ∃ ε > 0, ∀ A : MarkSystem K X Wa, A.Within V ε p →
    ∀ {d S Q}, IsWeakCurve P.line d S → Weil.IsTest Q → 0 ≤ Q → C₀ * θ ≤ d - Weil.deg Q → ∃ Γ : K → T.Sub,
      (∀ γ ∈ C.points, Γ γ ≤ t.left (S (base Q)) ∧ (Γ γ).FinDeg) ∧
      (∀ᶠ u in atTop, Patches V d A.net C t S (w.move u) q (fun κ => (X.farTensor t').left (A.far κ)) Nb.points
        (fun v β => t'.right (M (v + log θ) β)) (fun γ => Γ γ ⊔ t.left (S (base (w.move u).cap))) η) ∧
      (Q = 0 → law.Good p → ∀ δ > (0 : ℝ), ∀ᶠ u in atTop, SpansMod ((δ * exp u) • P p) C.points
        (fun γ => Γ γ ⊔ t.left (S (base (w.move u).cap))) (η * (w.order * w.width) * (δ * exp u * log p) / d)) := by
  have cardC := one_le_card_points C
  obtain ⟨η₁, η₁pos, rfl⟩ : ∃ η₁ > 0, η = 2 * C.points.card * η₁ := ⟨η / (2 * C.points.card), by positivity, by field_simp⟩
  obtain ⟨ε₁, ε₁pos, sections⟩ := exists_family_sections X P t C.points η₁pos
  obtain ⟨ε₂, ε₂pos, small⟩ := exists_between (show 0 < min 1 (min (ε₁ / 100) (η₁ / 200)) by positivity)
  simp only [lt_min_iff] at small
  obtain ⟨small, small₁, small₂⟩ := small
  filter_upwards [self_mem_nhdsWithin, eventually_nhdsGT_zero_mul_left (x := (100 : ℝ)) (by norm_num)
    (jordan.eventually_le_const ε₂pos)] with rb (pos : 0 < rb) edge Nb
  have cardB := one_le_card_points Nb
  filter_upwards [eventually_isFarMarks (W := Wb) X V pos Nb ε₂pos, Ioc_mem_nhdsGT ε₂pos] with ε' far hε' h M hM
  have hpos := one_pos.trans_le hM.one_le
  refine ⟨(l + Nb.points.card * (1 + h)) / ε₁, by positivity, ?_⟩
  have mesh := tendsto_const_div_atTop_nhds_zero_nat l
  filter_upwards [eventually_gt_atTop 0, mesh.eventually_le_const (show 0 < (2 * h)⁻¹ by positivity),
    mesh.eventually_le_const hr] with q hq short short'
  rintro w θ rfl deep
  have order := w.order_pos
  have θpos := order.trans_le deep
  obtain ⟨b, hb⟩ := far hM θ θpos
  obtain ⟨ε, εpos, tiny⟩ := exists_between
    (show 0 < min (min rb θ) (min (ε₂ / Nb.points.card) (ε₂ * (w.order * (w.width / q)))) by positivity)
  simp only [lt_min_iff] at tiny
  obtain ⟨⟨tiny₁, tiny₂⟩, tiny₃, tiny₄⟩ := tiny
  have tiny₅ : ε ≤ ε₂ := tiny₃.le.trans (div_le_self ε₂pos.le cardB)
  refine ⟨ε, εpos, fun A hA d S Q hS hQ Q0 room => ?_⟩
  obtain ⟨θa, ϑa, ha⟩ := hA.isFarMarks
  have total : A.net.points.card * (ε / A.net.points.card) = ε :=
    mul_div_cancel₀ _ (one_pos.trans_le (one_le_card_points _)).ne'
  have finer := hA.radius_le.trans tiny₁.le
  rw [div_mul_eq_mul_div, div_le_iff₀' ε₁pos] at room
  obtain ⟨Γ, hΓ, spans⟩ := sections (relative (X.farTensor t') C A.net Nb A.far b)
    (fun γ u => relative t' C A.net Nb (A.marks u) (M (u + log θ)) γ) hS hQ Q0 w.isDivisor_cap w.deg_cap_pos
    (by
      rw [w.deg_cap]
      linarith [mul_le_mul_of_nonneg_right deep hl.le, show 0 ≤ Nb.points.card * (1 + h) * θ by positivity])
    (fun γ _ => by
      obtain ⟨fin, near, θ', pos', le⟩ :=
        nearlyRational_relative t' (farMarks_mono ha tiny₃.le le_rfl) hb finer pos small.le edge γ
      exact ⟨fin, fun u => (near u).trans (by linarith), θ', pos', fun u c hc a b =>
        (le u c hc a b).trans (mul_le_mul_of_nonneg_right (by linarith) hc.deg_nonneg)⟩)
    fun γ _ => (degGE_relative (X.farTensor t') ha.degGE_far hb.degGE_far γ).mono (by
      rw [total]
      linarith [mul_pos hl θpos, mul_le_mul_of_nonneg_left tiny₂.le (zero_le_one.trans cardB)])
  simp only [← w.cap_move, w.deg_cap] at hΓ spans
  refine ⟨Γ, fun γ hγ => ⟨(hΓ γ hγ).1, (hΓ γ hγ).2.1⟩, ?_, fun zero good δ hδ => ?_⟩
  · filter_upwards [C.points.eventually_all.2 fun γ hγ => (hΓ γ hγ).2.2] with u hu
    exact patches (w := w.move u) t' (grading_mono ha.grading_far tiny₅) ha.degGE_far (total.trans_le tiny₄.le) hb deep hq
      short short' finer pos small.le edge hu (by nlinarith)
  refine (spans zero p good.1 (fun u δ hδ => ?_) δ hδ).mono fun u hu => hu.mono ?_
  · refine ((hA.spans p le_rfl good u δ hδ).tensor t' (hM.spansMod_prime good le_rfl (mem_univ (u + log θ)) hδ)
      (smul_nonneg hδ.le (P.nonneg p))).of_le (fun i hi => ⟨_, C.round_mem (i.1⁻¹ * i.2), ?_⟩) ?_
    · exact Finset.le_sup_of_le (b := i) (by simpa using hi) le_rfl
    · rw [← add_mul]; gcongr; linarith [hε'.2]
  · have := hS.pos
    gcongr ?_ * _ * _ / _
    nlinarith

end FontaineMazurTheory.Cover.Sheet
