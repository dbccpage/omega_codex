import Gln.GaussianModel.Foundations.Lines.Graph.Terms

set_option linter.unusedSectionVars false
noncomputable section
namespace GaussianFoundations.Lines
open Filter Topology ENNReal MeasureTheory Set
variable {Λ L : Type} [CompleteLattice L] [Legs Λ L] {S U : Set Λ} {i j k : Λ} {X Y Z M : L} {u v D D' : ℝ → L} {a b c s t w δ κ q : ℝ}
  {E F : Type} [MetricSpace E] [ProperSpace E] [MeasurableSpace E] [BorelSpace E]
  [MetricSpace F] [ProperSpace F] [MeasurableSpace F] [BorelSpace F]

include Λ in
theorem Graph.le_of_compl {C : L} (l : X ≤ Y) (m : Y ≤ C ⊔ X) (d : Disjoint C Y) : Y ≤ X := by
  simpa [d.eq_bot] using (le_inf (m.trans_eq (sup_comm C X)) le_rfl).trans_eq (sup_inf_assoc_of_le C l)

theorem le_of_steps {f : ℝ → ℝ} (C : ℝ) (l : a ≤ b) (h : ∀ᶠ δ in 𝓝[>] 0, ∀ s, a ≤ s → s + δ ≤ b → f (s + δ) - f s ≤ C * δ ^ 2) :
    f b ≤ f a := by
  rcases l.eq_or_lt with rfl | l
  · rfl
  have z : Tendsto (fun n : ℕ => (b - a) / n) atTop (𝓝 0) := tendsto_const_div_atTop_nhds_zero_nat _
  have p := sub_pos.2 l
  have z' : Tendsto (fun n : ℕ => (b - a) / n) atTop (𝓝[>] 0) :=
    tendsto_nhdsWithin_iff.2 ⟨z, (eventually_gt_atTop 0).mono fun n _ => mem_Ioi.2 (by positivity)⟩
  rw [← sub_nonpos, ← mul_zero (C * (b - a))]
  refine ge_of_tendsto (z.const_mul _) ?_
  filter_upwards [z'.eventually h, eventually_gt_atTop 0] with n h _
  have e : n * ((b - a) / n) = b - a := by field_simp
  have q : 0 < (b - a) / n := by positivity
  generalize (b - a) / n = δ at h e q
  have (k : ℕ) (l : (k : ℝ) ≤ n) : f (a + k * δ) - f a ≤ C * (k * δ) * δ := by
    induction k with
    | zero => simp
    | succ k ih =>
      push_cast at l ⊢
      rw [add_one_mul, ← add_assoc]
      linarith [ih (by linarith), h (a + k * δ) (le_add_of_nonneg_right (by positivity)) (by nlinarith)]
  simpa only [e, add_sub_cancel] using this n le_rfl

theorem le_total_of_eq (u v : ℝ → L) (h : a + b = c) : u a ⊓ v b ≤ total u v c := le_iSup_of_le a (by rw [← h, add_sub_cancel_left])
theorem total_comm (u v : ℝ → L) : total u v = total v u := funext fun _ => by
  apply le_antisymm <;> exact iSup_le fun s => (inf_comm _ _).trans_le (le_total_of_eq _ _ (sub_add_cancel _ _))
theorem monotone_total (u : ℝ → L) (h : Monotone v) : Monotone (total u v) :=
  fun _ _ l => iSup_mono fun _ => inf_le_inf_left _ (h (by linarith))
theorem total_le_sup (h : Antitone u) (k : Antitone v) (l : a + b ≤ c) : total u v c ≤ u a ⊔ v b :=
  iSup_le fun s => (le_total a s).elim (fun m => inf_le_of_left_le (le_sup_of_le_left (h m)))
    fun m => inf_le_of_right_le (le_sup_of_le_right (k (by linarith)))
theorem total_div (u v : ℝ → L) (hq : 0 < q) (t) : total (fun s => u (s / q)) (fun s => v (s / q)) t = total u v (t / q) :=
  le_antisymm (iSup_le fun s => le_total_of_eq u v (by ring)) (iSup_le fun s => le_iSup_of_le (s * q) (by
    simp only [sub_div, mul_div_cancel_right₀ _ hq.ne', le_rfl]))
set_option linter.unusedVariables false in
theorem iInf_le_total (S : Set Λ) (h : IsFlag u) (k : IsFlag v) (l : b < c) (hu : ∀ s, Lies S (u s) := by legs)
    (hv : ∀ s, Lies Sᶜ (v s) := by legs) : ⨅ s, u s ⊔ v (c - s) ≤ total u v b := by
  have p := sub_pos.2 l
  obtain ⟨n, m⟩ := exists_nat_ge (b / (c - b))
  have := staircase (X := fun n => v (b - n * (c - b))) (V := fun n => u (n * (c - b)))
    (fun _ _ l => k.anti (by gcongr)) (fun _ _ l => h.anti (by gcongr)) n
  rw [k.top (sub_nonpos.2 ((div_le_iff₀ p).1 m)), Nat.cast_zero, zero_mul, h.top le_rfl, top_inf_eq, top_inf_eq] at this
  refine le_trans (le_iInf₂ fun n _ => iInf_le_of_le ((n + 1 : ℕ) * (c - b)) ?_)
    (this.ge.trans (iSup₂_le fun n _ => (inf_comm _ _).trans_le (le_total_of_eq u v (by ring))))
  exact (sup_comm _ _).trans_le (sup_le_sup_right (k.anti (by push_cast; linarith)) _)
theorem IsFlag.total (h : IsFlag u) (k : IsFlag v) : IsFlag (total u v) :=
  ⟨fun _ _ l => iSup_mono fun _ => inf_le_inf_left _ (k.anti (by linarith)), fun l =>
    top_unique (le_iSup_of_le 0 (by simp [h.top, k.top l]))⟩

namespace IsFlag
theorem max_zero (h : IsFlag u) (c) : u (max c 0) = u c := by rcases le_total c 0 with l | l <;> simp [l, h.top]

theorem excess_eq (h : IsFlag u) (e : ∀ {c}, 0 ≤ c → excess S ⊤ (u c) = .ofReal (κ * c)) (p : 0 ≤ a) (l : a ≤ b)
    (hu : ∀ c, Lies S (u c) := by legs) : excess S (u a) (u b) = .ofReal (κ * (b - a)) := by
  have := excess_add S le_top (h.anti l)
  rw [e p, e (p.trans l)] at this
  rcases le_total 0 κ with k | k
  · rw [mul_sub, ofReal_sub _ (by positivity), this, ENNReal.add_sub_cancel_left ofReal_ne_top]
  · rw [ofReal_of_nonpos (by nlinarith)] at this ⊢
    exact (add_eq_zero.1 this.symm).2
theorem excess_le (h : IsFlag u) (e : ∀ {c}, 0 ≤ c → excess S ⊤ (u c) = .ofReal (κ * c)) (l : a ≤ b)
    (hu : ∀ c, Lies S (u c) := by legs) : excess S (u a) (u b) ≤ .ofReal (κ * (b - a)) := by
  have m : max a 0 ≤ max b 0 := by gcongr
  rw [← h.max_zero a, ← h.max_zero b, h.excess_eq e (le_max_right a 0) m]
  rcases le_total 0 κ with k | k
  · exact ofReal_le_ofReal (mul_le_mul_of_nonneg_left (by grind) k)
  · simp [ofReal_of_nonpos (mul_nonpos_of_nonpos_of_nonneg k (sub_nonneg.2 m))]
theorem le_of_forall_lt (h : IsFlag u) (e : ∀ {c}, 0 ≤ c → excess S ⊤ (u c) = .ofReal (κ * c)) (l : ∀ δ > 0, Y ≤ u (c - δ))
    (hu : ∀ c, Lies S (u c) := by legs) : Y ≤ u c :=
  (le_iInf₂ l).trans (le_of_excess_le_fun S (κ * ·) (eventually_nhdsWithin_of_forall fun δ (p : 0 < δ) =>
    (excess_mono S (iInf₂_le (f := fun δ (_ : δ > 0) => u (c - δ)) δ p) le_rfl).trans (by simpa using h.excess_le e (sub_le_self c p.le))))
theorem le_of_forall_gt (h : IsFlag u) (e : ∀ {c}, 0 ≤ c → excess S ⊤ (u c) = .ofReal (κ * c)) (l : ∀ δ > 0, u (c + δ) ≤ Y)
    (hu : ∀ c, Lies S (u c) := by legs) : u c ≤ Y := by
  refine le_trans ?_ (iSup₂_le l)
  exact le_of_excess_le_fun S (κ * ·) (eventually_nhdsWithin_of_forall fun δ (p : 0 < δ) =>
    (excess_mono S le_rfl (le_iSup₂ (f := fun δ (_ : δ > 0) => u (c + δ)) δ p)).trans
      (by simpa using h.excess_le e (le_add_of_nonneg_right (a := c) p.le)))
end IsFlag

namespace Graded
variable (A : Graded L i) {I J : Set ℝ}

theorem rank_deg (t) : rank {i} (A.deg t) = .ofReal (A.unit * t) := by simpa [A.flag_x.top] using A.rank_piece t le_rfl
theorem rank_piece_le (t s) : rank {i} (A.deg t ⊓ A.x s) ≤ .ofReal (A.unit * (t - s)) := by
  rw [← A.flag_x.max_zero, A.rank_piece t (le_max_right s 0)]
  exact ofReal_le_ofReal (mul_le_mul_of_nonneg_left (by grind) A.unit_pos.le)
theorem disjoint (l : t ≤ s) : Disjoint (A.deg t) (A.x s) := disjoint_iff.2 ((rank_eq_zero {i}).1 (le_zero_iff.1
  ((A.rank_piece_le t s).trans_eq (ofReal_of_nonpos (by nlinarith [A.unit_pos])))))
theorem deg_eq_bot (h : t ≤ 0) : A.deg t = ⊥ := by simpa [A.flag_x.top] using A.disjoint h
theorem deg_sup_piece (l : s ≤ t) : A.deg s ⊔ A.deg t ⊓ A.x s = A.deg t := by
  rcases le_total s 0 with p | p
  · simp [A.deg_eq_bot p, A.flag_x.top p]
  refine eq_of_rank_le {i} (sup_le (A.mono l) inf_le_left) ?_
  rw [rank_sup_of_disjoint {i} ((A.disjoint le_rfl).mono_right (inf_le_right : A.deg t ⊓ A.x s ≤ _)), A.rank_deg, A.rank_deg, A.rank_piece t p]
  exact le_trans (ofReal_le_ofReal (by linarith)) ofReal_add_le
theorem isCompl (t) : IsCompl (A.deg t) (A.x t) :=
  ⟨A.disjoint le_rfl, codisjoint_iff_le_sup.2 (A.union ▸ iSup_le fun s => (A.mono (le_max_left s t)).trans
    ((A.deg_sup_piece (le_max_right s t)).ge.trans (sup_le_sup_left inf_le_right _)))⟩
theorem corank_x (c) : excess {i} ⊤ (A.x c) = .ofReal (A.unit * c) := by rw [corank_of_isCompl {i} (A.isCompl c), A.rank_deg]
theorem piece_sup_x (l : s ≤ t) : A.deg t ⊓ A.x s ⊔ A.x t = A.x s := by
  rw [inf_comm, inf_sup_assoc_of_le _ (A.flag_x.anti l), (A.isCompl t).sup_eq_top, inf_top_eq]
theorem piece_le (s t r) : A.deg t ⊓ A.x s ≤ A.deg (min t r) ⊓ A.x s ⊔ A.deg t ⊓ A.x (max s r) := by
  rcases le_total r s with l | l
  · exact le_sup_of_le_right (by rw [max_eq_left l])
  rcases le_total t r with m | m
  · exact le_sup_of_le_left (by rw [min_eq_left m])
  rw [min_eq_right m, max_eq_right l, inf_comm _ (A.x r), ← sup_inf_assoc_of_le _ (inf_le_of_left_le (A.mono m)), A.piece_sup_x l, inf_comm]

theorem exists_grading : ∃ G : Grading L {i} ℝ, G.μ = ENNReal.ofReal A.unit • volume.restrict (Ici 0) ∧
    ∀ s t, G (Ico s t) = A.deg t ⊓ A.x s := by
  have : IsLocallyFiniteMeasure (ENNReal.ofReal A.unit • volume.restrict (Ici (0 : ℝ))) :=
    isLocallyFiniteMeasureSMulNNReal (volume.restrict (Ici 0)) A.unit.toNNReal
  refine (Grading.Boxes.exists_grading (box := fun k : ℝ × ℝ => Ico k.1 k.2) (e := fun k => A.deg k.2 ⊓ A.x k.1)
    ⟨fun _ => by legs, fun _ => measurableSet_Ico, fun _ => Metric.isBounded_Ico _ _, fun k => ?_, ?_, fun {s} c => ?_, fun {p u} m => ?_,
      fun ⟨s, t⟩ ⟨a, b⟩ => ?_⟩).imp fun _ => And.imp_right fun h s t => h (s, t)
  · rw [← A.flag_x.max_zero, A.rank_piece _ (le_max_right _ _), ofReal_mul A.unit_pos.le]
    simp [Ico_inter_Ici]
  · exact top_unique (A.union ▸ iSup_le fun t => le_iSup_of_le (0, t) (by simp [A.flag_x.top]))
  · obtain ⟨r, l⟩ := c.isBounded.subset_ball 0
    exact ⟨(0 - r, 0 + r), (Real.ball_eq_Ioo 0 r ▸ l).trans Ioo_subset_Ico_self⟩
  · obtain ⟨a, b, _, m, l⟩ := exists_Icc_mem_subset_of_mem_nhds m
    exact ⟨(a, b), by simpa using m, Ico_subset_Icc_self.trans l⟩
  rcases le_total b a with l | l
  · exact ⟨(s, t), (t, t), by simp, by grind, le_sup_of_le_left le_sup_left⟩
  refine ⟨(s, min t a), (max (max s a) b, t), by grind, by grind, (A.piece_le s t a).trans ?_⟩
  rw [sup_assoc (A.deg _ ⊓ _)]
  exact sup_le_sup_left ((A.piece_le _ t b).trans (sup_le (le_sup_of_le_right
    (inf_le_inf (A.mono (min_le_right t b)) (A.flag_x.anti (le_max_right s a)))) le_sup_left)) _

def grading : Grading L {i} ℝ := A.exists_grading.choose

theorem grading_μ : A.grading.μ = ENNReal.ofReal A.unit • volume.restrict (Ici 0) := A.exists_grading.choose_spec.1
theorem grading_congr (e : I =ᵐ[volume] J) : A.grading I = A.grading J :=
  A.grading.congr_ae (A.grading_μ ▸ Measure.ae_smul_measure (ae_restrict_of_ae e) _)
@[simp] theorem grading_Ico (s t) : A.grading (Ico s t) = A.deg t ⊓ A.x s := A.exists_grading.choose_spec.2 s t
@[simp] theorem grading_Icc (s t) : A.grading (Icc s t) = A.deg t ⊓ A.x s := by simp [← A.grading_congr Ico_ae_eq_Icc]
@[simp] theorem grading_Ioo (s t) : A.grading (Ioo s t) = A.deg t ⊓ A.x s := by simp [A.grading_congr Ioo_ae_eq_Ico]
@[simp] theorem grading_Iio (t) : A.grading (Iio t) = A.deg t :=
  le_antisymm (A.grading.le_of_nhds fun p m => ⟨Ioo (p - 1) t, mem_nhdsWithin_of_mem_nhds (Ioo_mem_nhds (by simp) m), by simp⟩)
    (by simpa [A.flag_x.top] using A.grading.mono (Ico_subset_Iio_self : Ico 0 t ⊆ _))
@[simp] theorem grading_Iic (t) : A.grading (Iic t) = A.deg t := by simp [← A.grading_congr Iio_ae_eq_Iic]
@[simp] theorem grading_Ioi (s) : A.grading (Ioi s) = A.x s := by
  have l : A.grading (Ioi s) ≤ A.x s :=
    A.grading.le_of_nhds fun p m => ⟨Ioo s (p + 1), mem_nhdsWithin_of_mem_nhds (Ioo_mem_nhds m (by simp)), by simp⟩
  exact l.antisymm (Graph.le_of_compl l (by rw [← A.grading_Iic, ← Grading.union]; simp) (A.isCompl s).1)
@[simp] theorem grading_Ici (s) : A.grading (Ici s) = A.x s := by simp [← A.grading_congr Ioi_ae_eq_Ici]
theorem le_deg_iff : Y ≤ A.deg t ↔ ∀ p ∈ A.grading.terms Y, p ≤ t :=
  A.grading_Iic t ▸ (A.grading.terms_subset_iff isClosed_Iic).symm
theorem le_x_iff : Y ≤ A.x s ↔ ∀ p ∈ A.grading.terms Y, s ≤ p :=
  A.grading_Ici s ▸ (A.grading.terms_subset_iff isClosed_Ici).symm
theorem iInf_x : ⨅ c, A.x c = ⊥ := by_contra fun n => (A.grading.terms_nonempty.2 n).elim fun p m => by
  linarith [A.le_x_iff.1 (iInf_le A.x (p + 1)) p m]
theorem le_deg (h : ∀ δ > 0, Y ≤ A.deg (t + δ)) : Y ≤ A.deg t :=
  A.le_deg_iff.2 fun p m => _root_.le_of_forall_pos_le_add fun δ q => A.le_deg_iff.1 (h δ q) p m
theorem deg_le (h : ∀ δ > 0, A.deg (t - δ) ≤ Y) : A.deg t ≤ Y :=
  A.grading_Iio t ▸ A.grading.le_of_nhds fun p (m : p < t) =>
    ⟨_, mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds (by linarith)), (A.grading_Iio _).trans_le (h ((t - p) / 2) (by linarith))⟩

end Graded
end GaussianFoundations.Lines
