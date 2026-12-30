import Gln.GaussianModel.RankTwo.MainComponent.Main
import Gln.GaussianModel.RankTwo.MainComponent.Basic
import Gln.GaussianModel.RankTwo.Foundations.SampledSystems.Rank
import Gln.GaussianModel.RankTwo.Leaf.ColumnBlocks.SubmoduleValues

noncomputable section
namespace RankTwoForms.Leaf.Near
open GaussianFoundations GaussianFoundations.Galois Maass Lin.Sub ValuedField Filter Topology Component MeasureTheory

variable {K : Lin} [Tensor K] [ValuedField K] {P I : Type} {𝓢 : Surface K P} {𝒰 : Ultrafilter I} {X : I → Samp K P} {κ : I → ℝ} {N : Fam K P I}
  {U : Set Lattices.Lat} {A b s θ ε k Λ : ℝ}

theorem gap_add {w : Weight P} {B} {M J Y : K.Mod Unit} (i : Y ≤ J) (j : J ≤ M) (v : M ≲ Y := by within) : gap w B M J + gap w B J Y = gap w B M Y :=
  w.lenShare_target_add B i j

theorem gap_twist_self {w : Weight P} {X : Samp K P} {r} (h : X.HasRank w r) (p : 0 ≤ s) :
    gap w X.kernel (lat X.source) (twist s (lat X.source)) = s * (w.mass * r) := by
  simp [gap, len_target _ _ p (show lat X.source ≲ _ by within), ← h.mean_eq]; exact .inl rfl

theorem mul_gap_le {w : Weight P} (B) {M J : K.Mod Unit} (h : twist s M ≤ J) (p : 0 < θ) (l : θ ≤ s) : θ * gap w B M J ≤ s * gap w B M (J ⊔ twist θ M) := by
  have := bdd_len B M J; have := bdd_len B M (J ⊔ twist θ M)
  simpa [gap] using w.mono fun z => show θ * len M (J ⊔ sub (B z)) ≤ s * len M (J ⊔ twist θ M ⊔ sub (B z)) by
    have k := (concaveOn_len_sup_twist M (J ⊔ sub (B z))).neg.secant_mono Set.self_mem_Ici p.le (p.le.trans l) p.ne' (p.trans_le l).ne' l
    simp only [Pi.neg_apply, twist_zero, len_of_le (le_sup_right : M ≤ _ ⊔ M), neg_zero, sub_zero, neg_div, neg_le_neg_iff] at k
    rwa [div_le_div_iff₀ (p.trans_le l) p, sup_right_comm J, sup_of_le_left h, mul_comm, mul_comm _ s, sup_right_comm J] at k

def step (U : Set Lattices.Lat) (s : ℝ) : Level := (SimpleFunc.const _ s).restrict U

theorem step_apply (u : MeasurableSet U) (x) : step U s x = U.indicator (fun _ => s) x := SimpleFunc.restrict_apply _ u x

theorem step_nonneg (u : MeasurableSet U) (p : 0 ≤ s) : 0 ≤ step U s := fun _ => (Set.indicator_nonneg (fun _ _ => p) _).trans (step_apply u _).ge

theorem lenShare_step (u : MeasurableSet U) {M Y : K.Mod Unit} (l : Y ≤ M) (B) :
    𝓢.w.lenShare (vanish M B fun z => step U s (𝓢.plane z)) Y = gap (𝓢.w.restrict (𝓢.plane ⁻¹' U)) B Y (twist s M) := by
  refine congrArg 𝓢.w (funext fun z => ?_)
  by_cases h : 𝓢.plane z ∈ U <;> simp [step_apply u, vanish, h]
  exact len_of_le (le_sup_of_le_left l)

abbrev famOf (X : I → Samp K P) : Fam K P I := ⟨fun i => (X i).source, fun i => (X i).kernel⟩

@[simp] theorem sample_famOf : (famOf X).familySample = X := funext fun _ => Samp.sampled_source_kernel _

variable [Unbounded (𝒰 : Filter I)] (u : MeasurableSet U)
include u

theorem dim_step_le {Y} (h : 𝓢.IsFrame 𝒰 N.familySample κ b A) (y : 𝓢.Has 𝒰 N Y 0 k) (k0 : 0 ≤ k) (l : k ≤ b) (p : 0 ≤ θ) (q : θ ≤ s) :
    𝓢.dim 𝒰 κ N Y (step U θ) k ≤ (θ + b - k) * (s + A) * 𝓢.share 𝒰 N Y (step U θ) := by
  have a := h.flat.snd_pos
  have c : 0 ≤ θ + b - k := by linarith
  refine OppositeSectionBounds.dim_le h y k0 (step_nonneg u p) (mul_nonneg c (by linarith)) fun x m => ?_
  by_cases i : x ∈ U <;> simp [step_apply u, i, density, posPart_of_nonneg c] at m ⊢
  exact mul_le_mul_of_nonneg_left (max_le (by linarith) (by linarith)) c

theorem eventually_hullAt_le (h : 𝓢.IsFrame 𝒰 X κ b A) (p : 0 < θ) (l : 0 < Λ) (e : 0 < ε) : ∀ᶠ i in 𝒰,
    (X i).hullAt (𝓢.w.restrict (𝓢.plane ⁻¹' U)) θ (Λ * κ i) ≤ ((θ + b) * (θ + A) * volume.real U + ε) * (κ i * 𝓢.w (X i).rank) := by
  rw [← sample_famOf (X := X)] at h
  have d := dim_step_le u h (Surface.has_zero le_rfl) le_rfl h.flat.fst_pos.le p.le le_rfl
  simp only [h.flat.share_lat (step_nonneg u p.le), step_apply u, integral_indicator_const _ u] at d
  filter_upwards [h.sized.lenHull_le le_rfl (step U θ) l (mul_pos p e)] with i k
  have := h.flat.unit_pos i; have := h.flat.scaled.pos i
  rw [Samp.hullAt, Weight.hullAt, div_le_iff₀ p]
  grw [d] at k
  refine (Weight.lenHull_le_lenHull_add (ε := 0) _ fun J j _ => ?_).trans ((add_zero _).le.trans (k.trans_eq (by simp; ring)))
  rw [lenShare_step u (M := (famOf X).lat i) j, add_zero]; rfl

theorem eventually_deep (h : 𝓢.IsFrame 𝒰 X κ b A) (s0 : 0 ≤ s) (l : s * volume.real U ≤ b) (p : 0 ≤ θ) (e : 0 < ε) : ∀ᶠ i in 𝒰,
    letI M := lat (X i).source; letI σ (U) := gap (𝓢.w.restrict (𝓢.plane ⁻¹' U)) (X i).kernel
    ∃ J ≤ M, twist s M ≤ J ∧ σ U J (twist s M) ≤ ε * 𝓢.w (X i).rank ∧ ∀ Y ≤ J, J ≲ Y → (b * A * θ - ε) * 𝓢.w (X i).rank ≤ len J Y / κ i +
      (s + θ + A) * ((s + θ + b - s * volume.real U) * σ U Y (twist (s + θ) M) + (θ + b - s * volume.real U) * σ Uᶜ Y (twist θ M)) := by
  rw [← sample_famOf (X := X)] at h
  have z := h.sized; have v := h.flat.toEven
  have k0 : 0 ≤ s * volume.real U := by positivity
  have j := z.has_largest (step U s) (s * volume.real U)
  have low := z.twist_le_largest (m := step U s) s0 (fun x => by by_cases i : x ∈ U <;> simp [step_apply u, i, s0]) (mul_le_of_le_one_right s0 (measureReal_le_one (μ := volume) (s := U)))
  have total := z.tendsto_dim j.le (step U s + θ) (s * volume.real U + θ)
  rw [z.dim_largest (fun _ => by simpa) (by simpa), h.flat.dim_add_const (step_nonneg u s0) k0 p, add_sub_cancel_left] at total
  generalize z.largest (step U s) _ = J at *
  have key (Y) (y : Y ≤ J) : 𝓢.dim 𝒰 κ (famOf X) Y (step U s + θ) (s * volume.real U + θ) ≤ (s + θ + A) *
      ((s + θ + b - s * volume.real U) * 𝓢.share 𝒰 (famOf X) Y (step U (s + θ)) + (θ + b - s * volume.real U) * 𝓢.share 𝒰 (famOf X) Y (step Uᶜ θ)) := by
    have y := (j.of_le v y).snd
    have a := z.dim_submodular_right y.le (step U (s + θ)) (step Uᶜ θ) (s * volume.real U) (s * volume.real U)
    rw [show step U (s + θ) ⊔ step Uᶜ θ = step U s + θ by ext x; by_cases i : x ∈ U <;> simp [step_apply u, step_apply u.compl, i, p, add_nonneg s0],
      max_self] at a
    have c := z.has_largest (step U s + θ) (s * volume.real U)
    have g := Maximum.gaussShare_le (m := step U s + θ) h.flat.toRect c.le fun x => add_nonneg (step_nonneg u s0 x) p
    rw [c.points, SimpleFunc.coe_add, integral_add' (Level.integrable _) (Level.integrable _)] at g
    have := z.dim_le (k := s * volume.real U + θ) (.of_le_zero v c.le c.points.le (by simpa [step_apply u, u, mul_comm] using g)) (z.lengthLe_dim y.le _ _)
    grw [← z.dim_nonneg Y (_ ⊓ _)] at a
    linarith [dim_step_le u h y k0 l (add_nonneg s0 p) le_rfl, dim_step_le u.compl h y k0 l p (le_add_of_nonneg_left s0)]
  by_contra no
  have _ (i) : Nonempty {Y // Y ≤ J i ∧ J i ≲ Y} := ⟨_, le_rfl, by within⟩
  have no := ((Ultrafilter.eventually_not.2 no).and ((v.share_eq_zero_iff j.le).1 j.points ε e)).mono fun i k =>
    not_forall.1 fun a : ∀ Y : {Y // Y ≤ J i ∧ J i ≲ Y}, (b * A * θ - ε) * 𝓢.w (X i).rank ≤ len (J i) Y.1 / κ i + (s + θ + A) *
        ((s + θ + b - s * volume.real U) * gap (𝓢.w.restrict (𝓢.plane ⁻¹' U)) (X i).kernel Y.1 (twist (s + θ) (lat (X i).source)) +
          (θ + b - s * volume.real U) * gap (𝓢.w.restrict (𝓢.plane ⁻¹' Uᶜ)) (X i).kernel Y.1 (twist θ (lat (X i).source))) =>
      k.1 ⟨J i, j.le i, low i, by simpa [lenShare_step u (j.le i)] using! k.2, fun Y p q => a ⟨Y, p, q⟩⟩
  obtain ⟨Y, no⟩ := skolem.1 no
  have y : (fun i => (Y i).1) ≤ (famOf X).lat := fun i => (Y i).2.1.trans (j.le i)
  obtain ⟨i, no, t⟩ := (no.and <| ((total.sub (z.tendsto_dim y (step U s + θ) (s * volume.real U + θ))).add
    ((((v.tendsto_share y (step U (s + θ))).const_mul (s + θ + b - s * volume.real U)).add
      ((v.tendsto_share y (step Uᶜ θ)).const_mul (θ + b - s * volume.real U))).const_mul (s + θ + A))).eventually_const_le (u := b * A * θ - ε)
        (by linarith [key _ fun i => (Y i).2.1])).exists
  have r := v.rank_pos i; have := h.flat.unit_pos i
  simp only [sample_famOf, lenShare_step u (y i), lenShare_step u.compl (y i)] at r t
  grw [len_triangle (J i) (Y i).1 _ (Y i).2.2 ((y i).within.trans (z.within_largest ..)), ← mul_le_mul_iff_of_pos_right r] at t
  exact no (t.trans_eq (by simp only [Fam.lat]; field_simp; ring))

theorem eventually_sections_generate_balanced {Δ} (h : 𝓢.IsFrame 𝒰 X κ b A) (s0 : 0 ≤ s) (l : s * volume.real U ≤ b) (p : 0 < θ) (e : 0 < ε)
    (lt : (θ + b) * (s + θ + A) < b * A + Δ) : ∀ᶠ i in 𝒰, letI M := lat (X i).source; letI w (U) := 𝓢.w.restrict (𝓢.plane ⁻¹' U)
    ∃ J ≤ M, twist s M ≤ J ∧ gap (w U) (X i).kernel J (twist s M) ≤ ε * 𝓢.w (X i).rank ∧
      A * (b - s * volume.real U) * gap (w Uᶜ) (X i).kernel M J ≤ (s + θ) * Δ * 𝓢.w (X i).rank ∧
      (A * s * volume.real U - Δ) * κ i * 𝓢.w (X i).rank ≤ (w U).hullAt θ (A * s * κ i) J (X i).kernel := by
  have a0 := h.flat.snd_pos
  obtain ⟨η, small, e0, e1⟩ := (((Continuous.tendsto' (f := fun η => η * (1 + (s + θ + A) * (s + θ + b - s * volume.real U))) (by fun_prop) 0 0 (by simp)).mono_left
    nhdsWithin_le_nhds |>.eventually_le_const (mul_pos p (sub_pos.2 lt))).and (Ioc_mem_nhdsGT e)).exists
  filter_upwards [eventually_deep u h s0 l p.le e0] with i ⟨J, hi, lo, inside, k⟩
  have r := h.flat.rank_pos i; have k0 := h.flat.unit_pos i
  have full {U} (u : MeasurableSet U) := gap_twist_self ((Samp.HasRank.of_forall (w := 𝓢.w) (h.flat.rank_eq i)).restrict (𝓢.plane ⁻¹' U)) p.le
  have f₁ := full u; have f₂ := full u.compl
  rw [Weight.mass_restrict, 𝓢.prob_plane (by simpa)] at f₁ f₂
  rw [probReal_compl_eq_one_sub u] at f₂
  have bound : lat (X i).source ≲ ball 0 := by within
  generalize lat (X i).source = M at *; generalize (X i).kernel = B at *; generalize 𝓢.w (X i).rank = x at *
  generalize 𝓢.w.restrict (𝓢.plane ⁻¹' U) = w at *; generalize 𝓢.w.restrict (𝓢.plane ⁻¹' Uᶜ) = v at *
  have key (Y) (y : Y ≤ J) (y' : J ≲ Y) : ∃ α ≥ 0, ∃ β ≥ 0, A * s * α + A * (b - s * volume.real U) * β ≤ len J Y / κ i + θ * Δ * x ∧
      (θ * volume.real U + η) * x - gap w B Y (twist (s + θ) M) = α ∧ gap v B M (Y ⊔ twist θ M) = β := by
    have a : gap w B Y (twist (s + θ) M) ≤ (θ * volume.real U + η) * x := by
      grw [gap_triangle w B Y (twist s M) (twist (s + θ) M), gap_mono (Z := twist s M) y le_rfl, inside, ← twist_twist, gap_twist s M (twist θ M), f₁]; linarith
    have c := gap_add (w := v) (B := B) (le_sup_right (a := Y)) (sup_le (y.trans hi) (twist_le M p.le))
    rw [gap_sup_of_le le_rfl, f₂, ← eq_sub_iff_add_eq'] at c
    have n := gap_nonneg v B M (Y ⊔ twist θ M)
    refine ⟨_, sub_nonneg.2 a, _, n, ?_, rfl, rfl⟩
    have k := k Y y y'; have := sub_nonneg.2 a
    rw [c] at k
    grw [show A * s ≤ (s + θ + A) * (s + θ + b - s * volume.real U) by gcongr <;> linarith,
      show A * (b - s * volume.real U) ≤ (s + θ + A) * (θ + b - s * volume.real U) by gcongr <;> linarith]
    nlinarith
  have := sub_nonneg.2 l
  refine ⟨J, hi, lo, by grw [inside, e1], le_of_mul_le_mul_left ?_ p, (le_div_iff₀ p).2 (w.le_lenHull fun Y y y' => ?_)⟩
  · obtain ⟨α, a, _, -, k, -, rfl⟩ := key J le_rfl (by within)
    grw [← a.le, len_self] at k
    grw [mul_left_comm, mul_gap_le B ((twist_le_twist (le_add_of_nonneg_right p.le) le_rfl).trans lo) p (by linarith), mul_left_comm]
    simp at k; grw [k]; linarith
  · obtain ⟨_, -, β, a, k, rfl, -⟩ := key Y y y'
    grw [← a.le, gap_triangle w B Y (twist θ J) (twist (s + θ) M), add_comm s, ← twist_twist, gap_twist θ J (twist s M), inside, ← sub_le_iff_le_add,
      le_div_iff₀ k0] at k
    change _ ≤ _ + _ * gap w B Y (twist θ J); linarith

end RankTwoForms.Leaf.Near
