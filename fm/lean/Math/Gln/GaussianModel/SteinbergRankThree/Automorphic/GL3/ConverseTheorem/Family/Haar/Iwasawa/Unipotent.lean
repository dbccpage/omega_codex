import Gln.GaussianModel.SteinbergRankThree.Automorphic.GL3.ConverseTheorem.Family.Haar.Iwasawa.Additive
import Gln.GaussianModel.SteinbergRankThree.Automorphic.GL3.ConverseTheorem.Family.Haar.General

noncomputable section
namespace AutomorphicGLn.Family.IwasawaMeasure
open AutomorphicGLn.Statement AutomorphicGLn.Statement.Adelic MeasureTheory Function
open scoped ENNReal NNReal Pointwise

variable {k : Type} [Field k] [NumberField k] {n : ℕ} {A A' : NonUnitalSubring (Adele k)} {m : Measure (Adele k)}
  {H H' : Set (G k n)} {u : G k n}

abbrev Root (n : ℕ) := {p : Fin n × Fin n // p.1 < p.2}

def ofRoots (x : Root n → Adele k) : G k n :=
  Matrix.GeneralLinearGroup.mk'' (.of fun i j => if h : i < j then x ⟨(i, j), h⟩ else if i = j then 1 else 0) (by
    rw [Matrix.det_of_isUpperTriangular fun i j (h : j < i) => by simp [h.not_gt, h.ne']]
    simp)

theorem ofRoots_apply (x : Root n → Adele k) (i j) :
    ofRoots x i j = if h : i < j then x ⟨(i, j), h⟩ else if i = j then 1 else 0 := rfl

@[simp] theorem ofRoots_root (x : Root n → Adele k) (a : Root n) : ofRoots x a.1.1 a.1.2 = x a := dite_eq_left a.2

theorem ofRoots_mem (x : Root n → Adele k) : ofRoots x ∈ Uni k n := fun i j h => by
  simp [ofRoots_apply, h.not_gt, Matrix.one_apply]

theorem ext_Uni {u' : G k n} (h : u ∈ Uni k n) (h' : u' ∈ Uni k n) (e : ∀ a : Root n, u a.1.1 a.1.2 = u' a.1.1 a.1.2) :
    u = u' :=
  Units.ext <| Matrix.ext fun i j => (lt_or_ge i j).elim (fun l => e ⟨(i, j), l⟩) fun l => (h i j l).trans (h' i j l).symm

theorem ofRoots_eq (h : u ∈ Uni k n) : ofRoots (fun a => u a.1.1 a.1.2) = u := ext_Uni (ofRoots_mem _) h (by simp)

@[fun_prop] theorem continuous_ofRoots : Continuous (ofRoots : _ → G k n) := by
  have h : Continuous fun x => (ofRoots x : G k n).1 := continuous_matrix fun i j => by
    simp only [ofRoots_apply]
    split_ifs <;> fun_prop
  refine Units.continuous_iff.2 ⟨h, h.matrix_adjugate.congr fun x => ?_⟩
  rw [Matrix.coe_units_inv, Matrix.inv_def, det_of_mem_Uni (ofRoots_mem x)]
  simp

theorem mul_apply_root {u' : G k n} (h : u ∈ Uni k n) (h' : u' ∈ Uni k n) (a : Root n) : (u * u') a.1.1 a.1.2 =
    u a.1.1 a.1.2 + u' a.1.1 a.1.2 + ∑ l ∈ Finset.Ioo a.1.1 a.1.2, u a.1.1 l * u' l a.1.2 := by
  obtain ⟨⟨i, j⟩, (lt : i < j)⟩ := a
  rw [mem_Uni] at h h'
  rw [Units.val_mul, Matrix.mul_apply, ← Finset.sum_subset (Finset.Icc i j).subset_univ,
    Finset.Icc_eq_cons_Ico lt.le, Finset.sum_cons, Finset.Ico_eq_cons_Ioo lt, Finset.sum_cons]
  · simp [h.2, h'.2, add_assoc]
  · intro l _ hl
    rw [Finset.mem_Icc, not_and_or, not_le, not_le] at hl
    obtain hl | hl := hl
    · exact mul_eq_zero_of_left (h.1 hl) _
    · exact mul_eq_zero_of_right _ (h'.1 hl)

structure IsOver (A : NonUnitalSubring (Adele k)) (H : Set (G k n)) : Prop where
  sub : IsClosedSub H
  mem : ∀ u ∈ Uni k n, u ∈ H ↔ ∀ i j, i < j → u i j ∈ A

theorem IsOver.inter (h : IsOver A H) (h' : IsOver A' H') : IsOver (A ⊓ A') (H ∩ H') :=
  ⟨h.sub.inter h'.sub, fun u hu => by simp [h.mem u hu, h'.mem u hu, imp_and, forall_and]⟩

theorem IsOver.closedSub (h : IsOver A H) : IsClosedSub (unipotent k n ∩ H) := (IsClosedSub.of _ isClosed_Uni).inter h.sub

theorem IsOver.ofRoots_mem (h : IsOver A H) {x : Root n → Adele k} (hx : ∀ a, x a ∈ A) : ofRoots x ∈ H :=
  (h.mem _ (IwasawaMeasure.ofRoots_mem x)).2 fun i j l => by simp [ofRoots_apply, l, hx]

variable (n) in
def uniMeasure (m : Measure (Adele k)) : Measure (G k n) := (Measure.pi fun _ : Root n => m).map ofRoots

theorem IsAddHaar.sigmaFinite (h : IsAddHaar A m) : SigmaFinite m := have := h.finite; inferInstance

theorem IsAddHaar.ae_pi (h : IsAddHaar A m) : ∀ᵐ x ∂Measure.pi fun _ : Root n => m, ∀ a, x a ∈ A :=
  have := h.sigmaFinite; ae_all_iff.2 fun a => (Measure.tendsto_eval_ae_ae (μ := fun _ : Root n => m) (i := a)).eventually h.mem

theorem IsAddHaar.map_uniMeasure (h : IsAddHaar A m) {T : G k n → G k n} (hT : Continuous T) (rank : Root n → ℤ)
    (f : Root n → (Root n → Adele k) → Adele k) (hf : ∀ a, Continuous (f a))
    (dep : ∀ a x y, (∀ b, rank b < rank a → x b = y b) → f a x = f a y) (mem : ∀ a x, (∀ b, x b ∈ A) → f a x ∈ A)
    (e : ∀ x, T (ofRoots x) = ofRoots fun a => x a + f a x) : (uniMeasure n m).map T = uniMeasure n m := by
  have := h.sigmaFinite
  have p := measurePreserving_triangular (m := m) rank (f := fun a x => (A : Set (Adele k)).indicator id (f a x))
    (fun a => (measurable_id.indicator h.closed.measurableSet).comp (hf a).measurable)
    (fun a x y e => by rw [dep a x y e]) fun a x => h.invariant _ (by by_cases c : f a x ∈ A <;> simp [c])
  unfold uniMeasure
  conv_rhs => rw [← p.map_eq]
  rw [Measure.map_map hT.measurable continuous_ofRoots.measurable, Measure.map_map continuous_ofRoots.measurable p.measurable]
  exact Measure.map_congr (h.ae_pi.mono fun x hx => by simp [e, mem _ x hx])

theorem IsOver.isHaar (h : IsOver A H) (hm : IsAddHaar A m) : IsHaar (unipotent k n ∩ H) (uniMeasure n m) := by
  have := hm.finite
  have me : Measurable (ofRoots : _ → G k n) := continuous_ofRoots.measurable
  refine ⟨(Measure.map_ne_zero_iff me.aemeasurable).2 ?_, ?_, ⟨fun C hC => ?_⟩, fun u hu => ?_⟩
  · rw [← Measure.measure_univ_ne_zero, Measure.pi_univ]
    exact Finset.prod_ne_zero_iff.2 fun _ _ => Measure.measure_univ_ne_zero.2 hm.ne_zero
  · exact (ae_map_iff me.aemeasurable h.closedSub.closed.measurableSet).2
      (hm.ae_pi.mono fun x hx => ⟨IwasawaMeasure.ofRoots_mem x, h.ofRoots_mem hx⟩)
  · rw [uniMeasure, Measure.map_apply me hC.measurableSet]
    refine lt_of_le_of_lt (measure_mono ?_) (hC.image (f := fun g (a : Root n) => g a.1.1 a.1.2) (by fun_prop)).measure_lt_top
    exact fun x hx => ⟨_, hx, by simp⟩
  · have hA := (h.mem u hu.1).1 hu.2
    refine hm.map_uniMeasure (by fun_prop) (fun a => -a.1.1.1)
      (fun a x => u a.1.1 a.1.2 + ∑ l ∈ Finset.Ioo a.1.1 a.1.2, u a.1.1 l * ofRoots x l a.1.2)
      (fun a => continuous_const.add (continuous_finsetSum _ fun l _ =>
        continuous_const.mul ((continuous_entry _ _).comp continuous_ofRoots))) ?_ ?_ ?_
    · refine fun a x y e => congrArg _ (Finset.sum_congr rfl fun l hl => ?_)
      rw [Finset.mem_Ioo] at hl
      simp only [ofRoots_apply, dite_eq_left hl.2]
      rw [e _ (by simpa using hl.1)]
    · refine fun a x hx => add_mem (hA _ _ a.2) (sum_mem fun l hl => ?_)
      rw [Finset.mem_Ioo] at hl
      exact A.mul_mem (hA _ _ hl.1) (by simp [ofRoots_apply, hl.2, hx])
    · refine fun x => ext_Uni (mul_mem (s := Uni k n) hu.1 (IwasawaMeasure.ofRoots_mem x)) (IwasawaMeasure.ofRoots_mem _) fun a => ?_
      rw [mul_apply_root hu.1 (IwasawaMeasure.ofRoots_mem x), ofRoots_root, ofRoots_root]
      ring

theorem unimodular_of_map {μ : Measure (G k n)} (hH : IsClosedSub H) (h : IsHaar H μ) (inv : ∀ a ∈ H, μ.map (· * a) = μ) :
    Unimodular H := by
  refine ⟨hH, fun h' a ha => ?_⟩
  obtain ⟨c, -, rfl⟩ := hH.unique h' h
  rw [Measure.map_smul, inv a ha]
  all_goals fun_prop

theorem IsOver.unimodular (h : IsOver A H) (closed : IsClosed (A : Set (Adele k))) : Unimodular (unipotent k n ∩ H) := by
  obtain ⟨m, hm⟩ := exists_isAddHaar closed
  refine unimodular_of_map h.closedSub (h.isHaar hm) fun u hu => ?_
  have hA := (h.mem u hu.1).1 hu.2
  refine hm.map_uniMeasure (by fun_prop) (fun a => a.1.2.1)
    (fun a x => u a.1.1 a.1.2 + ∑ l ∈ Finset.Ioo a.1.1 a.1.2, ofRoots x a.1.1 l * u l a.1.2)
    (fun a => continuous_const.add (continuous_finsetSum _ fun l _ =>
      ((continuous_entry _ _).comp continuous_ofRoots).mul continuous_const)) ?_ ?_ ?_
  · refine fun a x y e => congrArg _ (Finset.sum_congr rfl fun l hl => ?_)
    rw [Finset.mem_Ioo] at hl
    simp only [ofRoots_apply, dite_eq_left hl.1]
    rw [e _ (by simpa using hl.2)]
  · refine fun a x hx => add_mem (hA _ _ a.2) (sum_mem fun l hl => ?_)
    rw [Finset.mem_Ioo] at hl
    exact A.mul_mem (by simp [ofRoots_apply, hl.1, hx]) (hA _ _ hl.2)
  · refine fun x => ext_Uni (mul_mem (s := Uni k n) (IwasawaMeasure.ofRoots_mem x) hu.1) (IwasawaMeasure.ofRoots_mem _) fun a => ?_
    rw [mul_apply_root (IwasawaMeasure.ofRoots_mem x) hu.1, ofRoots_root, ofRoots_root]
    ring

def weight (N : Fin n → ℝ) : ℝ := ∏ i, N i ^ (2 * i.1 + 1 - n : ℤ)

theorem weight_pos {N : Fin n → ℝ} (h : ∀ i, 0 < N i) : 0 < weight N := Finset.prod_pos fun i _ => zpow_pos (h i) _

theorem weight_mul (N N' : Fin n → ℝ) : weight (N * N') = weight N * weight N' := by
  simp [weight, mul_zpow, Finset.prod_mul_distrib]

theorem prod_root {N : Fin n → ℝ} (h : ∀ i, 0 < N i) : ∏ a : Root n, (N a.1.1 * (N a.1.2)⁻¹)⁻¹ = weight N := by
  rw [← Finset.prod_subtype {p : Fin n × Fin n | p.1 < p.2} (by simp) fun p => (N p.1 * (N p.2)⁻¹)⁻¹]
  simp only [mul_inv, inv_inv, Finset.prod_mul_distrib]
  rw [Finset.prod_finset_product _ .univ Finset.Ioi (by simp), Finset.prod_finset_product_right _ .univ Finset.Iio (by simp),
    ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun i _ => ?_
  simp only [Finset.prod_const, Fin.card_Ioi, Fin.card_Iio]
  rw [← zpow_natCast, ← zpow_natCast, inv_zpow', ← zpow_add₀ (h i).ne']
  congr 1
  omega

theorem IsAddHaar.map_conj (hm : IsAddHaar A m) {t : Fin n → (Adele k)ˣ} {N : Fin n → ℝ} (h : ∀ i, Scales m (t i) (N i)) :
    (uniMeasure n m).map (fun u => torus t * u * (torus t)⁻¹) = ENNReal.ofReal (weight N) • uniMeasure n m := by
  have := hm.sigmaFinite
  have me : Measurable (ofRoots : _ → G k n) := continuous_ofRoots.measurable
  have sc (a : Root n) := (h a.1.1).mul (h a.1.2).inv
  have e := map_pi_smul (m := m) (c := fun a : Root n => ((N a.1.1 * (N a.1.2)⁻¹)⁻¹).toNNReal)
    (fun a : Root n => measurable_mul_const (t a.1.1 * (t a.1.2)⁻¹).1) fun a => (sc a).2
  rw [← Real.toNNReal_prod_of_nonneg fun a _ => (inv_pos.2 (sc a).1).le, prod_root fun i => (h i).1] at e
  change _ = (weight N).toNNReal • uniMeasure n m
  rw [uniMeasure, ← Measure.map_smul, ← e, Measure.map_map (by fun_prop) me, Measure.map_map me (by fun_prop)]
  · refine congrArg (Measure.map · _) (funext fun x => ext_Uni (torus_conj_mem_Uni t (ofRoots_mem x)) (ofRoots_mem _) fun a => ?_)
    simp only [comp_apply, ← map_inv, mul_torus_apply, torus_mul_apply, ofRoots_root]
    simp only [Units.val_mul, Pi.inv_apply]
    ring
  all_goals exact me.aemeasurable

end AutomorphicGLn.Family.IwasawaMeasure
