import Gln.GaussianModel.Foundations.Lines.Graph.Flags

set_option linter.unusedSectionVars false
noncomputable section
namespace GaussianFoundations.Lines
open Filter Topology ENNReal MeasureTheory Set
variable {Λ L : Type} [CompleteLattice L] [Legs Λ L] {S U : Set Λ} {i j k : Λ} {X Y Z M : L} {u v D D' : ℝ → L} {a b c s t w δ κ q : ℝ}
  {E F : Type} [MetricSpace E] [ProperSpace E] [MeasurableSpace E] [BorelSpace E]
  [MetricSpace F] [ProperSpace F] [MeasurableSpace F] [BorelSpace F]

namespace Graded
variable (A : Graded L i) (B : Graded L j)

theorem total_deg_le (t) : total A.deg B.deg t ≤ A.deg t ⊓ B.deg t := iSup_le fun s => by
  rcases le_total s 0 with l | l
  · simp [A.deg_eq_bot l]
  rcases le_total (t - s) 0 with m | m
  · simp [B.deg_eq_bot m]
  exact inf_le_inf (A.mono (by linarith)) (B.mono (by linarith))
theorem iSup_total_deg : ⨆ t, total A.deg B.deg t = ⊤ := top_unique (A.union ▸ iSup_le fun a =>
  le_of_inf_le B.mono.directed_le (B.union ▸ le_top) fun b => le_iSup_of_le (a + b) (le_total_of_eq _ _ rfl))
theorem le_of_inf_total (l : ∀ t, Y ⊓ total A.deg B.deg t ≤ Z) : Y ≤ Z :=
  le_of_inf_le (monotone_total A.deg B.mono).directed_le (A.iSup_total_deg B ▸ le_top) l

def plane (h : i ≠ j := by legs) : Grading L {i, j} (ℝ × ℝ) := A.grading.prod B.grading (disjoint_singleton.2 h)

abbrev strip (s t : ℝ) : L := total A.deg B.deg t ⊓ total A.x B.x s

abbrev Hom (Y : L) : Prop := Homogeneous (total A.deg B.deg) (total A.x B.x) Y

section
variable (h : i ≠ j) {V W : Set (ℝ × ℝ)}
include h
theorem plane_fst : (A.plane B h).Maps Prod.fst A.grading := Grading.maps_fst
theorem plane_snd : (A.plane B h).Maps Prod.snd B.grading := Grading.maps_snd
theorem plane_swap : (A.plane B h).Maps Prod.swap (B.plane A h.symm) := (A.plane_snd B h).prod (A.plane_fst B h) _
theorem plane_μ_pos : (A.plane B h).μ = ENNReal.ofReal (A.unit * B.unit) • volume.restrict (Ioi 0 ×ˢ Ioi 0) := by
  refine Grading.prod_μ.trans ?_
  rw [grading_μ, grading_μ, Measure.prod_smul_left, Measure.prod_smul_right, ← restrict_Ioi_eq_restrict_Ici, Measure.prod_restrict,
    smul_smul, ofReal_mul A.unit_pos.le, Measure.volume_eq_prod]
theorem plane_μ : (A.plane B h).μ = ENNReal.ofReal (A.unit * B.unit) • volume.restrict (Ici 0) := by
  rw [plane_μ_pos, Measure.volume_eq_prod, ← Measure.prod_restrict, restrict_Ioi_eq_restrict_Ici, Measure.prod_restrict, Ici_prod_Ici]; rfl
theorem rank_plane (V) : rank {i, j} (A.plane B h V) = .ofReal (A.unit * B.unit) * volume (V ∩ Ici 0) := by
  rw [Grading.rank_eq, plane_μ, Measure.smul_apply, Measure.restrict_apply' measurableSet_Ici]; rfl
theorem plane_mono (l : ∀ a b, 0 < a → 0 < b → (a, b) ∈ V → (a, b) ∈ W) : A.plane B h V ≤ A.plane B h W :=
  Grading.mono_ae _ (A.plane_μ_pos B h ▸ Measure.ae_smul_measure
    (ae_restrict_of_forall_mem (measurableSet_Ioi.prod measurableSet_Ioi) fun p m => l p.1 p.2 m.1 m.2) _)
theorem plane_ext (l : ∀ a b, 0 < a → 0 < b → ((a, b) ∈ V ↔ (a, b) ∈ W)) : A.plane B h V = A.plane B h W :=
  le_antisymm (A.plane_mono B h fun a b p q => (l a b p q).1) (A.plane_mono B h fun a b p q => (l a b p q).2)
theorem plane_congr (e : V =ᵐ[volume] W) : A.plane B h V = A.plane B h W :=
  Grading.congr_ae _ (A.plane_μ B h ▸ Measure.ae_smul_measure (ae_restrict_of_ae e) _)
theorem plane_interior (c : Convex ℝ V) : A.plane B h (interior V) = A.plane B h V :=
  A.plane_congr B h (interior_ae_eq_of_null_frontier (c.addHaar_frontier (volume.prod volume)))
theorem plane_closure (c : Convex ℝ V) : A.plane B h (closure V) = A.plane B h V :=
  A.plane_congr B h (closure_ae_eq_of_null_frontier (c.addHaar_frontier (volume.prod volume)))
theorem plane_prod (I J : Set ℝ) (hI : MeasurableSet I := by borel) (hJ : MeasurableSet J := by borel) :
    A.plane B h (I ×ˢ J) = A.grading I ⊓ B.grading J := Grading.prod_prod I J hI hJ
theorem plane_closedBall (p δ) :
    A.plane B h (Metric.closedBall p δ) = A.deg (p.1 + δ) ⊓ A.x (p.1 - δ) ⊓ (B.deg (p.2 + δ) ⊓ B.x (p.2 - δ)) := by
  rw [← closedBall_prod_same, Real.closedBall_eq_Icc, Real.closedBall_eq_Icc, plane_prod _ _ _ _ _, grading_Icc, grading_Icc]
theorem plane_open (o : IsOpen V) :
    A.plane B h V = ⨆ (s) (t) (s') (t') (_ : Icc s t ×ˢ Icc s' t' ⊆ V), A.deg t ⊓ A.x s ⊓ (B.deg t' ⊓ B.x s') := by
  refine le_antisymm (Grading.le_of_nhds _ fun p m => ?_) (iSup₂_le fun _ _ => iSup₂_le fun _ _ => iSup_le fun l => ?_)
  · obtain ⟨δ, q, l⟩ := Metric.nhds_basis_closedBall.mem_iff.1 (o.mem_nhds m)
    rw [← closedBall_prod_same, Real.closedBall_eq_Icc, Real.closedBall_eq_Icc] at l
    exact ⟨_, mem_nhdsWithin_of_mem_nhds (Metric.closedBall_mem_nhds p q),
      le_iSup₂_of_le _ _ (le_iSup₂_of_le _ _ (le_iSup_of_le l (A.plane_closedBall B h p δ).le))⟩
  · rw [← grading_Icc, ← grading_Icc, ← A.plane_prod B h _ _]
    exact Grading.mono _ l
theorem plane_deg (t) : A.plane B h {p | p.1 < t} = A.deg t := ((A.plane_fst B h).2 measurableSet_Iio).trans (A.grading_Iio t)
theorem plane_deg' (t) : A.plane B h {p | p.2 < t} = B.deg t := ((A.plane_snd B h).2 measurableSet_Iio).trans (B.grading_Iio t)
theorem plane_x (s) : A.plane B h {p | s ≤ p.1} = A.x s := ((A.plane_fst B h).2 measurableSet_Ici).trans (A.grading_Ici s)
theorem plane_x' (s) : A.plane B h {p | s ≤ p.2} = B.x s := ((A.plane_snd B h).2 measurableSet_Ici).trans (B.grading_Ici s)
theorem plane_fst_le (t) : A.plane B h {p | p.1 ≤ t} = A.deg t := ((A.plane_fst B h).2 measurableSet_Iic).trans (A.grading_Iic t)
theorem plane_snd_le (t) : A.plane B h {p | p.2 ≤ t} = B.deg t := ((A.plane_snd B h).2 measurableSet_Iic).trans (B.grading_Iic t)
theorem plane_le_eq_lt (n : a ≠ 0 ∨ b ≠ 0) (c) :
    A.plane B h {p | a * p.1 + b * p.2 ≤ c} = A.plane B h {p | a * p.1 + b * p.2 < c} := by
  have : volume {p : ℝ × ℝ | a * p.1 + b * p.2 = c} = 0 := by
    rw [Measure.volume_eq_prod]
    rcases n with n | n <;> [rw [Measure.prod_apply_symm (by borel)]; rw [Measure.prod_apply (by borel)]] <;>
      exact (lintegral_congr fun _ => Set.Subsingleton.measure_zero
        (fun x (e : _ = c) y (f : _ = c) => mul_left_cancel₀ n (by linarith)) _).trans lintegral_zero
  exact A.plane_congr B h ((measure_eq_zero_iff_ae_notMem.1 this).mono fun p n => propext (Ne.le_iff_lt n))
theorem plane_le_of_boxes (l : ∀ a b, (a, b) ∈ V → ∃ I ∈ 𝓝 a, ∃ J ∈ 𝓝 b, A.grading I ⊓ B.grading J ≤ Z) : A.plane B h V ≤ Z :=
  Grading.le_of_nhds _ fun p m => by
    obtain ⟨I, a, J, b, l⟩ := l p.1 p.2 m
    refine ⟨_, mem_nhdsWithin_of_mem_nhds (prod_mem_nhds (interior_mem_nhds.2 a) (interior_mem_nhds.2 b)), le_trans ?_ l⟩
    rw [plane_prod _ _ _ _ _]
    gcongr <;> exact interior_subset
theorem plane_total_deg (t) : A.plane B h {p | p.1 + p.2 < t} = total A.deg B.deg t := by
  refine le_antisymm (A.plane_le_of_boxes B h fun a b (m : a + b < t) => ?_) (iSup_le fun s => ?_)
  · obtain ⟨s, p, q⟩ := exists_between (lt_sub_iff_add_lt.2 m)
    exact ⟨_, Iio_mem_nhds p, _, Iio_mem_nhds (lt_sub_comm.1 q), le_iSup_of_le s (by simp)⟩
  · rw [← grading_Iio, ← grading_Iio, ← A.plane_prod B h _ _]
    exact Grading.mono _ (by grind)
theorem plane_lt_total (s) : A.plane B h {p | s < p.1 + p.2} = total A.x B.x s := by
  refine le_antisymm (A.plane_le_of_boxes B h fun a b (m : s < a + b) => ?_) (iSup_le fun s => ?_)
  · obtain ⟨s, p, q⟩ := exists_between (sub_lt_iff_lt_add.2 m)
    exact ⟨_, Ioi_mem_nhds q, _, Ioi_mem_nhds (sub_lt_comm.1 p), le_iSup_of_le s (by simp)⟩
  · rw [← grading_Ioi, ← grading_Ioi, ← A.plane_prod B h _ _]
    exact Grading.mono _ (by grind)
theorem plane_total_x (s) : A.plane B h {p | s ≤ p.1 + p.2} = total A.x B.x s := by
  have := A.plane_le_eq_lt B h (a := -1) (b := -1) (by simp) (-s)
  simpa only [neg_one_mul, ← neg_add, neg_le_neg_iff, neg_lt_neg_iff, plane_lt_total] using this
theorem plane_total_le (t) : A.plane B h {p | p.1 + p.2 ≤ t} = total A.deg B.deg t := by
  simpa [plane_total_deg] using A.plane_le_eq_lt B h (a := 1) (b := 1) (by simp) t
theorem plane_strip (s t) : A.plane B h {p | s ≤ p.1 + p.2 ∧ p.1 + p.2 < t} = A.strip B s t := by
  rw [ofPred_and, Grading.inter _ _ _, plane_total_x, plane_total_deg, inf_comm]

theorem terms_deg : Y ≤ A.deg t ↔ ∀ p ∈ (A.plane B h).terms Y, p.1 ≤ t :=
  A.plane_fst_le B h t ▸ (Grading.terms_subset_iff _ (isClosed_le (by fun_prop) (by fun_prop))).symm
theorem terms_deg' : Y ≤ B.deg t ↔ ∀ p ∈ (A.plane B h).terms Y, p.2 ≤ t :=
  A.plane_snd_le B h t ▸ (Grading.terms_subset_iff _ (isClosed_le (by fun_prop) (by fun_prop))).symm
theorem terms_x : Y ≤ A.x s ↔ ∀ p ∈ (A.plane B h).terms Y, s ≤ p.1 :=
  A.plane_x B h s ▸ (Grading.terms_subset_iff _ (isClosed_le (by fun_prop) (by fun_prop))).symm
theorem terms_x' : Y ≤ B.x s ↔ ∀ p ∈ (A.plane B h).terms Y, s ≤ p.2 :=
  A.plane_x' B h s ▸ (Grading.terms_subset_iff _ (isClosed_le (by fun_prop) (by fun_prop))).symm
theorem terms_total_deg : Y ≤ total A.deg B.deg t ↔ ∀ p ∈ (A.plane B h).terms Y, p.1 + p.2 ≤ t :=
  A.plane_total_le B h t ▸ (Grading.terms_subset_iff _ (isClosed_le (by fun_prop) (by fun_prop))).symm
theorem terms_total_x : Y ≤ total A.x B.x s ↔ ∀ p ∈ (A.plane B h).terms Y, s ≤ p.1 + p.2 :=
  A.plane_total_x B h s ▸ (Grading.terms_subset_iff _ (isClosed_le (by fun_prop) (by fun_prop))).symm
theorem terms_nonneg {p} (m : p ∈ (A.plane B h).terms Y) : 0 ≤ p.1 ∧ 0 ≤ p.2 :=
  ⟨(A.terms_x B h).1 (by simp [A.flag_x.top]) p m, (A.terms_x' B h).1 (by simp [B.flag_x.top]) p m⟩
theorem terms_x_sup : Y ≤ A.x a ⊔ B.x b ↔ ∀ p ∈ (A.plane B h).terms Y, a ≤ p.1 ∨ b ≤ p.2 := by
  rw [← A.plane_x B h, ← A.plane_x' B h, ← Grading.union]
  exact (Grading.terms_subset_iff _ (by apply IsClosed.union <;> apply isClosed_le <;> fun_prop)).symm
theorem terms_deg_sup : Y ≤ A.deg a ⊔ B.deg b ↔ ∀ p ∈ (A.plane B h).terms Y, p.1 ≤ a ∨ p.2 ≤ b := by
  rw [← A.plane_fst_le B h, ← A.plane_snd_le B h, ← Grading.union]
  exact (Grading.terms_subset_iff _ (by apply IsClosed.union <;> apply isClosed_le <;> fun_prop)).symm
theorem mem_terms {p} : p ∈ (A.plane B h).terms Y ↔
    ∀ δ > 0, ¬Y ≤ A.deg (p.1 - δ) ⊔ A.x (p.1 + δ) ⊔ (B.deg (p.2 - δ) ⊔ B.x (p.2 + δ)) := by
  have e δ : A.plane B h (Metric.ball p δ)ᶜ = A.deg (p.1 - δ) ⊔ A.x (p.1 + δ) ⊔ (B.deg (p.2 - δ) ⊔ B.x (p.2 + δ)) := by
    simp only [← A.plane_fst_le B h, ← A.plane_snd_le B h, ← A.plane_x B h, ← A.plane_x' B h, ← Grading.union]
    rw [← ball_prod_same, Real.ball_eq_Ioo, Real.ball_eq_Ioo]
    congr 1; ext; simp only [mem_compl_iff, mem_prod, mem_Ioo, not_and_or, not_lt, mem_union, mem_ofPred_eq]
  simp only [← e]
  refine ⟨fun k δ q => k _ Metric.isOpen_ball (Metric.mem_ball_self q), fun k u o m l => ?_⟩
  obtain ⟨δ, q, n⟩ := Metric.isOpen_iff.1 o p m
  exact k δ q (l.trans (Grading.mono _ (compl_subset_compl.2 n)))
theorem isCompact_terms (l : Y ≤ A.deg a) (m : Y ≤ B.deg b) : IsCompact ((A.plane B h).terms Y) :=
  (isCompact_Icc (a := 0) (b := (a, b))).of_isClosed_subset (Grading.isClosed_terms _ _) fun p k =>
    ⟨A.terms_nonneg B h k, (A.terms_deg B h).1 l p k, (A.terms_deg' B h).1 m p k⟩

theorem total_x_eq_iInf (c) : total A.x B.x c = ⨅ s, A.x s ⊔ B.x (c - s) :=
  (le_iInf fun _ => total_le_sup A.flag_x.anti B.flag_x.anti (by simp)).antisymm ((A.terms_total_x B h).2 fun p m => by
    cases (A.terms_x_sup B h).1 (iInf_le (fun s => A.x s ⊔ B.x (c - s)) ((c + p.1 - p.2) / 2)) p m <;> linarith)
theorem total_deg_eq_iInf (c) : total A.deg B.deg c = ⨅ s, A.deg s ⊔ B.deg (c - s) := by
  refine le_antisymm (le_iInf fun s => (A.terms_deg_sup B h).2 fun p m => ?_) ((A.terms_total_deg B h).2 fun p m => ?_)
  · have := (A.terms_total_deg B h).1 le_rfl p m
    exact (le_total p.1 s).imp_right fun _ => by linarith
  · cases (A.terms_deg_sup B h).1 (iInf_le (fun s => A.deg s ⊔ B.deg (c - s)) ((c + p.1 - p.2) / 2)) p m <;> linarith
theorem box_iff : Box D A.x B.x ↔ ∀ c, D c ≤ total A.x B.x c := by
  simp only [A.total_x_eq_iInf B h, le_iInf_iff]
  exact ⟨fun k c s => by simpa using k s (c - s), fun k a b => by simpa using k (a + b) a⟩
theorem isCompl_total (t) : IsCompl (total A.deg B.deg t) (total A.x B.x t) := by
  simpa [compl_ofPred, plane_total_deg, plane_total_x] using (A.plane B h).isCompl {p | p.1 + p.2 < t}
theorem le_total_x (l : ∀ δ > 0, Y ≤ total A.x B.x (c - δ)) : Y ≤ total A.x B.x c :=
  (A.terms_total_x B h).2 fun p m => _root_.le_of_forall_pos_le_add fun δ q => by linarith [(A.terms_total_x B h).1 (l δ q) p m]
theorem le_total_deg (l : ∀ δ > 0, Y ≤ total A.deg B.deg (c + δ)) : Y ≤ total A.deg B.deg c :=
  (A.terms_total_deg B h).2 fun p m => _root_.le_of_forall_pos_le_add fun δ q => (A.terms_total_deg B h).1 (l δ q) p m

theorem rk_region {f g : ℝ → ℝ} (hf : Continuous f) (hg : Continuous g) (p : 0 ≤ a) (l : a ≤ b) (m : ∀ x ∈ Icc a b, 0 ≤ f x ∧ f x ≤ g x) :
    rk {i, j} (A.plane B h (regionBetween f g (Icc a b))) = A.unit * B.unit * ∫ x in a..b, g x - f x := by
  have e : regionBetween f g (Icc a b) ⊆ Ici 0 := fun x k => ⟨p.trans k.1.1, (m _ k.1).1.trans k.2.1.le⟩
  rw [rk, rank_plane, inter_eq_left.2 e, Measure.volume_eq_prod,
    volume_regionBetween_eq_integral hf.integrableOn_Icc hg.integrableOn_Icc measurableSet_Icc fun x k => (m x k).2, toReal_mul,
    toReal_ofReal (mul_pos A.unit_pos B.unit_pos).le, integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le l]
  exact congrArg _ (toReal_ofReal (intervalIntegral.integral_nonneg l fun x k => sub_nonneg.2 (m x k).2))
theorem rk_total_deg (t) : rk {i, j} (total A.deg B.deg t) = A.unit * B.unit * (max t 0 ^ 2 / 2) := by
  rw [← A.plane_total_deg B h, A.plane_ext B h (W := regionBetween (fun _ => 0) (max t 0 - ·) (Icc 0 (max t 0))) (by simp [regionBetween]; grind),
    A.rk_region B h (by fun_prop) (by fun_prop) le_rfl (le_max_right t 0) (by grind)]
  simp only [sub_zero, intervalIntegral.integral_comp_sub_left fun x => x]
  simp
theorem rank_total (t) : rank {i, j} (total A.deg B.deg t) = .ofReal (A.unit * B.unit * (max t 0 ^ 2 / 2)) := by
  have := A.finRank_total B t h
  rw [← A.rk_total_deg B h, ofReal_rk _ _]
theorem rk_piece_strip (p : 0 ≤ a) (l : a ≤ w) (m : w ≤ s) (n : s ≤ t) :
    rk {i, j} (A.deg w ⊓ A.x a ⊓ A.strip B s t) = A.unit * B.unit * ((w - a) * (t - s)) := by
  have e : A.deg w ⊓ A.x a ⊓ A.strip B s t = A.plane B h (regionBetween (s - ·) (t - ·) (Icc a w)) := by
    rw [strip, ← A.plane_lt_total B h, ← A.plane_total_deg B h, ← grading_Icc, (A.plane_fst B h).eq _, ← Grading.inter _ _ _, ← Grading.inter _ _ _]
    exact A.plane_ext B h (by simp [regionBetween]; grind)
  rw [e, A.rk_region B h (by fun_prop) (by fun_prop) p l (by grind)]
  simp only [sub_sub_sub_cancel_right, intervalIntegral.integral_const, smul_eq_mul]
theorem rk_deg_strip (p : 0 ≤ w) (m : w ≤ s) (n : s ≤ t) : rk {i, j} (A.deg w ⊓ A.strip B s t) = A.unit * B.unit * (w * (t - s)) := by
  simpa [A.flag_x.top] using A.rk_piece_strip B h le_rfl p m n

theorem splits_total_iff : (A.plane B h).Splits {p | p.1 + p.2 < t} Y ↔ Y ≤ Y ⊓ total A.deg B.deg t ⊔ Y ⊓ total A.x B.x t := by
  rw [← A.plane_total_deg B h, ← A.plane_total_x B h, show {p : ℝ × ℝ | t ≤ p.1 + p.2} = {p | p.1 + p.2 < t}ᶜ by ext; simp]
  exact ⟨(·.le), fun l => ⟨by borel, l⟩⟩
theorem hom_iff : A.Hom B Y ↔ (A.plane B h).Respects (fun p => p.1 + p.2) Y :=
  ((Grading.respects_iff _).trans (forall_congr' fun _ => A.splits_total_iff B h)).symm
theorem hom_plane (V) : A.Hom B (A.plane B h V) := (A.hom_iff B h).2 (Grading.respects_part _ _ _)
theorem hom_deg (t) : A.Hom B (A.deg t) := A.plane_deg B h t ▸ A.hom_plane B h _
theorem hom_x (t) : A.Hom B (A.x t) := A.plane_x B h t ▸ A.hom_plane B h _
theorem hom_sup (a : A.Hom B Y) (b : A.Hom B Z) : A.Hom B (Y ⊔ Z) :=
  (A.hom_iff B h).2 (((A.hom_iff B h).1 a).sup ((A.hom_iff B h).1 b))
theorem hom_inf (a : A.Hom B Y) (b : A.Hom B Z) : A.Hom B (Y ⊓ Z) :=
  (A.hom_iff B h).2 (((A.hom_iff B h).1 a).inf ((A.hom_iff B h).1 b))
theorem rk_inf_strip (a : A.Hom B Y) (l : s ≤ t) (hY : Lies {i, j} Y := by legs) :
    rk {i, j} (Y ⊓ A.strip B s t) = rk {i, j} (Y ⊓ total A.deg B.deg t) - rk {i, j} (Y ⊓ total A.deg B.deg s) := by
  have k := A.hom_inf B h a (A.plane_total_deg B h t ▸ A.hom_plane B h _) s
  have := A.finRank_total B s h
  have := A.finRank_total B t h
  rw [k.antisymm (sup_le inf_le_left inf_le_left), rk_sup_of_disjoint {i, j} ((A.isCompl_total B h s).1.mono inf_le_right inf_le_right),
    inf_assoc, inf_assoc, inf_eq_right.2 (monotone_total A.deg B.mono l), add_sub_cancel_left]
theorem rk_strip (p : 0 ≤ s) (l : s ≤ t) : rk {i, j} (A.strip B s t) = A.unit * B.unit * ((t ^ 2 - s ^ 2) / 2) := by
  have := A.rk_inf_strip B h (A.hom_plane B h univ) l
  simp only [Grading.univ, top_inf_eq, A.rk_total_deg B h, max_eq_left p, max_eq_left (p.trans l)] at this
  linarith
theorem iSup_strip (a : A.Hom B Y) (p : 0 < δ) : ⨆ n : ℕ, Y ⊓ A.strip B (n * δ) (n * δ + δ) = Y := by
  simp only [← A.plane_strip B h]
  rw [← Grading.Splits.inf_iUnion (s := fun n : ℕ => {p : ℝ × ℝ | n * δ ≤ p.1 + p.2 ∧ p.1 + p.2 < n * δ + δ})
    fun n => (A.hom_iff B h).1 a measurableSet_Ico, A.plane_ext B h (W := univ), Grading.univ, inf_top_eq]
  exact fun x y _ _ => iff_true_intro (mem_iUnion.2 ⟨⌊(x + y) / δ⌋₊, (le_div_iff₀ p).1 (Nat.floor_le (by positivity)),
    add_one_mul _ δ ▸ (div_lt_iff₀ p).1 (Nat.lt_floor_add_one _)⟩)
theorem respects_of_hom (a : A.Hom B Y) {G : Grading L S E} {H : Grading L U F} {f g} (m : G.Maps f (A.plane B h)) (n : G.Maps g H)
    (hY : Lies Uᶜ Y := by legs) : G.Respects (fun p => ((f p).1 + (f p).2, g p)) Y :=
  (m.respects ((A.hom_iff B h).1 a)).prod (n.respects_of_lies Y hY)
end

end Graded
end GaussianFoundations.Lines
