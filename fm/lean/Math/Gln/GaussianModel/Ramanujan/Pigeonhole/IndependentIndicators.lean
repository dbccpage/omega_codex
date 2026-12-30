import Gln.GaussianModel.Ramanujan.Pigeonhole.Grading
import Gln.GaussianModel.Foundations.Sites.Independence

noncomputable section
namespace RamanujanBound.Pigeon
open GaussianFoundations Lin.Sub Finset MeasureTheory

variable {L : Lin} {ι σ : Type} [Fintype ι]

section
variable [Ranked L] (t t' : ι → GaussianFoundations.Flag (L.Sub Unit))

def diagFlag : GaussianFoundations.Flag (L.Sub ι) :=
  have e (A) : (∑ p, (t p).law).real A = ∑ p, (t p).law.real A := by simp [Measure.real, ENNReal.toReal_sum]
  ⟨fun s => RamanujanBound.diag (t · s), fun _ _ l _ m => mem_diag.2 fun p => (t p).antitone l (mem_diag.1 m p), ∑ p, (t p).law, inferInstance,
    by simp [e], by simp [e], (memLp_two_iff_integrable_sq (by fun_prop)).2 (integrable_finsetSum_measure.2 fun p _ => (t p).integrable_sq)⟩

@[simp] theorem diagFlag_apply (s) : diagFlag t s = RamanujanBound.diag (t · s) := rfl

@[simp] theorem map_diagFlag (G : Grading L ι) (p) : (diagFlag t).map (G.piece p) = t p := by ext1; simp [G.piece_diag]

theorem mean_diagFlag : (diagFlag t).mean = ∑ p, (t p).mean := by
  simpa using ((Classical.arbitrary (Grading L ι)).grades.mean (diagFlag t)).symm

theorem norm_diagFlag : ‖diagFlag t‖ ^ 2 = ∑ p, ‖t p‖ ^ 2 := by
  simpa using ((Classical.arbitrary (Grading L ι)).grades.norm_sq (diagFlag t)).symm

theorem diagFlag_add [Complete L] : diagFlag t + diagFlag t' = diagFlag fun p => t p + t' p :=
  Flag.add_eq (fun _ _ _ m => mem_diag.2 fun p => Flag.inf_le_add (t p) (t' p) le_rfl ⟨mem_diag.1 m.1 p, mem_diag.1 m.2 p⟩)
    (by simp [mean_diagFlag, sum_add_distrib])

theorem diagFlag_ind (X : ι → L.Sub Unit) : (diagFlag fun p => .ind (X p)) = .ind (RamanujanBound.diag X) := by
  ext; simp only [diagFlag_apply, Flag.ind_apply]; split_ifs <;> simp [funext_iff]

end

variable [Tensor L]

theorem pair_indep {y z : GaussianFoundations.Flag (L.Sub Unit)} (h : ∀ s t, Indep (y s) (z t)) : y.pair z = y.mean * z.mean := by
  simpa [fun s t => (h s t).rk_inf, sub_eq_zero] using (y.hoeffding z).symm

variable [Complete L] [Fintype σ]

theorem sum_meanOn_le {y z : GaussianFoundations.Flag (L.Sub ι)} (e : z.mean = y.mean) {T : Set Site} (oy : ∀ t, On T (y t)) {X : σ → ι → L.Sub Unit}
    (R : ι → σ → Set Site) (d : ∀ p, Pairwise fun i j => Disjoint (R p i) (R p j)) (dT : ∀ p i, Disjoint T (R p i))
    (o : ∀ i p, On (R p i) (X i p)) (m : ℝ) : ∑ i, z.meanOn (RamanujanBound.diag (X i)) ≤
      y.pair (obs fun p => ∑ i, rk (X i p)) + z.d2 y * √(∑ p, (∑ i, (rk (X i p) - rk (X i p) ^ 2) + (∑ i, rk (X i p) - m) ^ 2)) := by
  classical
  have (s : Finset σ) : ∃ t : ι → GaussianFoundations.Flag (L.Sub Unit), ∑ i ∈ s, z.meanOn (RamanujanBound.diag (X i)) - m * z.mean ≤ z.pair (diagFlag t) ∧ ∀ p,
      (t p).In (On (⋃ i ∈ s, R p i) ·) ∧ (t p).mean = ∑ i ∈ s, rk (X i p) - m ∧
        ‖t p‖ ^ 2 = ∑ i ∈ s, (rk (X i p) - rk (X i p) ^ 2) + (t p).mean ^ 2 := by
    induction s using Finset.induction with
    | empty =>
      refine ⟨fun _ => .const (-m), ?_, fun p => ⟨(Flag.isLat_class _).const _, by simp, by rw [← Flag.pair_self, Flag.pair_const_left]; simp [sq]⟩⟩
      rw [show (diagFlag fun _ : ι => .const (-m)) = .const (-m) by ext; simp only [diagFlag_apply, Flag.const_apply]; split <;> simp [funext_iff]]
      simp
    | insert a s n ih =>
      obtain ⟨t, l, h⟩ := ih
      refine ⟨fun p => t p + .ind (X a p), ?_, fun p => ?_⟩
      · rw [← diagFlag_add, diagFlag_ind, sum_insert n]
        linarith [z.le_pair_add_right (diagFlag t) (.ind (RamanujanBound.diag (X a))), z.pair_ind (RamanujanBound.diag (X a))]
      obtain ⟨i, mean, norm⟩ := h p
      have k : (Flag.ind (X a p)).In (On (R p a) ·) := (Flag.isLat_class _).ind (o a p)
      refine ⟨?_, by simp [mean, n]; ring, ?_⟩
      · rw [set_biUnion_insert]
        exact .add (fun t => On.inr (i t)) (fun t => On.inl (k t)) (Flag.isLat_class _) (On.closed _ _)
      · rw [Flag.norm_add_sq, norm, pair_indep fun u v => On.indep (i u) (k v) (by simpa using fun i m => d p (by grind)), sum_insert n]
        simp [-sum_sub_distrib]; ring
  obtain ⟨t, l, h⟩ := this univ
  obtain ⟨G, g⟩ := exists_grading L fun p => ∑ i, rk (X i p)
  have a := le_of_abs_le (z.abs_pair_sub_le y (diagFlag t))
  rw [← Real.sqrt_sq (diagFlag t).norm_nonneg, norm_diagFlag] at a
  have b := G.grades.pair_le y (diagFlag t)
  have i (p) : (y.map (G.piece p)).pair (t p) = (t p).mean * G.level y p :=
    (pair_indep fun u v => On.indep (G.mem _ p (oy u)) ((h p).1 v) (by simp [dT])).trans (mul_comm ..)
  simp only [fun p => (h p).2.2, fun p => (h p).2.1] at a
  simp only [map_diagFlag, one_mul, i, fun p => (h p).2.1, sub_mul, sum_sub_distrib, ← mul_sum, G.sum_level, ← g, ← e] at b
  linarith

end RamanujanBound.Pigeon
