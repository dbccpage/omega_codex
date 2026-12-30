import Gln.GaussianModel.RankTwo.Square.Boxes

noncomputable section
namespace RankTwoForms
open Filter Topology MeasureTheory Set Metric

def legBox (a b : ℝ) : Set MainLog := Icc (a, fun _ => a) (b, fun _ => b)

variable {a b a' b' : ℝ} {u v : MainLog}

theorem mem_legBox : u ∈ legBox a b ↔ u.1 ∈ Icc a b ∧ ∀ i, u.2 i ∈ Icc a b := by
  simp only [legBox, mem_Icc, Prod.le_def, Pi.le_def, forall_and]; tauto

theorem fst_mem_of_legBox (m : u ∈ legBox a b) : u.1 ∈ Icc a b := (mem_legBox.1 m).1
theorem corner_mem_legBox (l : a ≤ b) : (a, fun _ => a) ∈ legBox a b := by simp [mem_legBox, l]
theorem zero_mem_legBox (l : a ≤ 0) (k : 0 ≤ b) : 0 ∈ legBox a b := by simp [mem_legBox, l, k]
theorem isCompact_legBox (a b) : IsCompact (legBox a b) := isCompact_Icc
theorem isClosed_legBox : IsClosed (legBox a b) := isClosed_Icc
@[simp, measurability] theorem measurableSet_legBox : MeasurableSet (legBox a b) := isClosed_legBox.measurableSet

@[gcongr] theorem legBox_mono (l : a' ≤ a) (k : b ≤ b') : legBox a b ⊆ legBox a' b' := Icc_subset_Icc ⟨l, fun _ => l⟩ ⟨k, fun _ => k⟩

theorem MainLog.norm_le_iff : ‖u‖ ≤ a ↔ |u.1| ≤ a ∧ ∀ i, |u.2 i| ≤ a :=
  norm_prod_le_iff.trans (and_congr_right fun h => pi_norm_le_iff_of_nonneg ((norm_nonneg _).trans h))

def principalPosition : MainLog →+ Posn := posn.comp LogLeg.ofMain

theorem principalPosition_eq (u) : principalPosition u = posn (LogLeg.ofMain u) := rfl
@[simp] theorem principalPosition_fst (u) : (principalPosition u).1 = u.1 := rfl
@[fun_prop] theorem continuous_principalPosition : Continuous principalPosition := continuous_toLogPosition.comp LogLeg.continuous_ofMain

theorem MainLog.bounds (h : ‖u‖ ≤ a) : -a ≤ u.1 ∧ u.1 ≤ a := abs_le.1 (MainLog.norm_le_iff.1 h).1

theorem norm_le_of_legBox (m : u ∈ legBox a b) : ‖u‖ ≤ max |a| |b| :=
  MainLog.norm_le_iff.2 ((mem_legBox.1 m).imp (fun h => abs_le_max_abs_abs h.1 h.2) fun h i => abs_le_max_abs_abs (h i).1 (h i).2)

theorem abs_le_of_legBox (m : u ∈ legBox a b) : |u.1| ≤ max |a| |b| := (norm_fst_le u).trans (norm_le_of_legBox m)

theorem mem_legBox_neg : u ∈ legBox (-a) a ↔ ‖u‖ ≤ a := by simp [mem_legBox, MainLog.norm_le_iff, abs_le]

theorem norm_sub_le_of_legBox (m : u ∈ legBox a b) (n : v ∈ legBox a b) : ‖u - v‖ ≤ b - a := by
  rw [mem_legBox] at m n
  exact MainLog.norm_le_iff.2 ⟨abs_sub_le_of_le_of_le m.1.1 m.1.2 n.1.1 n.1.2, fun i => abs_sub_le_of_le_of_le (m.2 i).1 (m.2 i).2 (n.2 i).1 (n.2 i).2⟩

theorem legBox_eq : legBox a b = Icc a b ×ˢ pi univ fun _ => Icc a b := by ext; simp only [mem_legBox, mem_prod, mem_univ_pi]

theorem volume_legBox (l : a ≤ b) : volume (legBox a b) = .ofReal ((b - a) ^ (datum.d + 1)) := by
  rw [legBox_eq, Measure.volume_eq_prod, Measure.prod_prod, volume_pi_pi, ENNReal.ofReal_pow (sub_nonneg.2 l)]; simp [pow_succ']

theorem real_legBox (l : a ≤ b) : volume.real (legBox a b) = (b - a) ^ (datum.d + 1) := by
  rw [Measure.real, volume_legBox l, ENNReal.toReal_ofReal (pow_nonneg (sub_nonneg.2 l) _)]

instance MainLog.isAddHaar : (volume : Measure MainLog).IsAddHaarMeasure := Measure.prod.instIsAddHaarMeasure ..

@[simp] theorem volume_legBox_ne : volume (legBox a b) ≠ ⊤ := (isCompact_legBox a b).measure_lt_top.ne

instance : IsFiniteMeasure (volume.restrict (legBox a b)) := isFiniteMeasure_restrict.2 volume_legBox_ne

theorem _root_.Continuous.integrableOn_legBox {f : MainLog → ℝ} (c : Continuous f) : IntegrableOn f (legBox a b) :=
  c.continuousOn.integrableOn_compact (isCompact_legBox a b)

theorem interior_legBox_ae : interior (legBox a b) =ᵐ[volume] legBox a b := interior_ae_eq_of_null_frontier ((convex_Icc ..).addHaar_frontier _)

end RankTwoForms
