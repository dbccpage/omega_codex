import Gln.GaussianModel.MaassForms.HardSubspace.SeparatingFlags.Flags.PauliOrbitCentre
import Gln.GaussianModel.MaassForms.HardSubspace.OrthogonalCopies.GradedStar

noncomputable section
namespace Maass.HardSubspace₂.SeparatingFlags₂.Flags
open GaussianFoundations GaussianFoundations.Flag Lin.Sub Copies MeasureTheory Set
variable {h u v e : ℝ}

def snap (h u x : ℝ) : ℝ := h * (⌊h⁻¹ * x + u⌋ + (2⁻¹ - u))

theorem isScore_meshRounding (p : 0 < h) (u) : Score (snap h u) :=
  (Score.mul p.le).comp ((Score.add _).comp (Score.floor.comp ((Score.add _).comp (Score.mul (by positivity)))))

theorem snap_sub_eq_mul_fract (p : 0 < h) (u x) : snap h u x - x = h * (2⁻¹ - Int.fract (h⁻¹ * x + u)) := by rw [snap, Int.fract]; field_simp; ring

theorem abs_snap_sub_le (p : 0 < h) (u x) : |snap h u x - x| ≤ h / 2 := by
  rw [snap_sub_eq_mul_fract p, abs_le]; constructor <;> nlinarith [Int.fract_nonneg (h⁻¹ * x + u), Int.fract_lt_one (h⁻¹ * x + u)]

theorem integral_snap_sub_eq_zero (p : 0 < h) (x) : ∫ u in Ioc 0 1, (snap h u x - x) = 0 := by
  simp only [snap_sub_eq_mul_fract p]
  rw [← intervalIntegral.integral_of_le zero_le_one, intervalIntegral.integral_comp_add_left fun u => h * (2⁻¹ - Int.fract u), add_zero,
    Function.Periodic.intervalIntegral_add_eq (by simp) _ 0, intervalIntegral.integral_of_le (by simp), integral_Ioc_eq_integral_Ioo, zero_add,
    setIntegral_congr_fun (g := fun u => h * (2⁻¹ - u)) measurableSet_Ioo fun u m => by simp [Int.fract_eq_self.2 ⟨m.1.le, m.2⟩],
    ← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le zero_le_one, intervalIntegral.integral_const_mul,
    intervalIntegral.integral_sub (by simp) (by simp)]
  simp

section
variable {β γ I : Type} [Lattice β] [BoundedOrder β] [RankLattice β] [Lattice γ] [BoundedOrder γ] [RankLattice γ] [Fintype I]
  {m : Mesh β} {M a A : GaussianFoundations.Flag β} {P : β → Prop}

structure Rounds (m : Mesh β) (M : GaussianFoundations.Flag β) (h : ℝ) : Prop where
  gap : m.η = h
  comp : ∃ φ s, m.M = M.comp φ s ∧ ∀ x, |φ x - x| ≤ h / 2

theorem Rounds.isIn (r : Rounds m M h) (ρ : Map β γ) {P} (l : IsLat P) (k : (M.map ρ).In P) : (m.M.map ρ).In P := by
  obtain ⟨φ, s, e, -⟩ := r.comp; rw [e, GaussianFoundations.Flag.map_comp]; exact k.comp l s

theorem Rounds.le (r : Rounds m M h) : m.M ≤ M.shift (h / 2) ∧ M ≤ m.M.shift (h / 2) := by
  obtain ⟨φ, s, e, k⟩ := r.comp
  rw [e, shift, shift, comp_comp]
  exact ⟨comp_le_comp _ _ _ fun x => by linarith [abs_le.1 (k x)], (comp_id M .id).ge.trans (comp_le_comp _ _ _ fun x => by linarith [abs_le.1 (k x)])⟩

theorem exists_rounds (b : M.LawSupportedIn (Icc u v)) (ρ : Map β γ) (y : I → GaussianFoundations.Flag γ) (p : 0 < h) : ∃ m, Rounds m M h ∧
    ∑ s, d2 (y s) (m.M.map ρ) ^ 2 ≤ ∑ s, (d2 (y s) (M.map ρ) ^ 2 + h ^ 2 / 4 * rk (⊤ : γ)) := by
  let ν := volume.restrict (Ioc (0 : ℝ) 1)
  have : IsProbabilityMeasure ν := ⟨by simp [ν]⟩
  have me : Measurable fun q : ℝ × ℝ × ℝ => snap h q.1 q.2.2 - q.2.2 := by simp only [snap_sub_eq_mul_fract p]; fun_prop
  have i s := (memLp_sub (y s) (M.map ρ)).integrable one_le_two
  have j s := ((i s).comp_snd ν).mul_bdd me.aestronglyMeasurable (.of_forall fun _ => abs_snap_sub_le p ..)
  obtain ⟨t, l⟩ := exists_integral_le (integrable_finsetSum .univ fun s _ => (j s).integral_prod_left)
  rw [integral_finsetSum _ fun s _ => (j s).integral_prod_left, Finset.sum_eq_zero fun s _ => by
    rw [← integral_prod _ (j s), integral_prod_symm _ (j s)]; simp [integral_const_mul, ν, integral_snap_sub_eq_zero p]] at l
  have sc := isScore_meshRounding p t
  refine ⟨⟨M.comp _ sc, (Finset.Icc ⌊h⁻¹ * u + t⌋ ⌊h⁻¹ * v + t⌋).image fun j : ℤ => h * (j + (2⁻¹ - t)), h, p,
    b.comp _ (Finset.measurableSet _) fun x ⟨_, _⟩ => Finset.mem_image_of_mem _ (Finset.mem_Icc.2 ⟨by gcongr, by gcongr⟩), ?_⟩,
    ⟨rfl, _, sc, rfl, abs_snap_sub_le p t⟩, le_trans ?_ (sub_le_self _ (mul_nonneg zero_le_two l))⟩
  · simp only [Finset.forall_mem_image]; intro c _ d _ l
    have : (c + 1 : ℝ) ≤ d := mod_cast Int.add_one_le_of_lt (by simpa [p] using l)
    nlinarith
  rw [Finset.mul_sum, ← Finset.sum_sub_distrib]; refine Finset.sum_le_sum fun s _ => ?_
  have k : Integrable (fun q : ℝ × ℝ => (q.1 - q.2) * (snap h t q.2 - q.2)) _ :=
    (i s).mul_bdd (me.comp (measurable_prodMk_left (x := t))).aestronglyMeasurable (.of_forall fun _ => abs_snap_sub_le p ..)
  simp only [GaussianFoundations.Flag.map_comp]; generalize y s = a, M.map ρ = M at k ⊢
  have g := (memLp_sub a M).integrable_sq
  rw [show d2 a (M.comp _ sc) ^ 2 = ∫ p, (p.1 - snap h t p.2) ^ 2 ∂joint a M by
    simpa [d2_sq_eq_integral] using integral_joint_comp a M .id sc fun p => (p.1 - p.2) ^ 2]
  refine (integral_mono_of_nonneg (.of_forall fun _ => sq_nonneg _) ((g.fun_add (integrable_const (h ^ 2 / 4))).sub' (k.const_mul 2))
    (.of_forall fun q => by have := abs_le.1 (abs_snap_sub_le p t q.2); dsimp only; nlinarith)).trans_eq ?_
  rw [integral_sub (by fun_prop) (k.const_mul 2), integral_add g (by fun_prop), integral_const_mul, ← d2_sq_eq_integral]; simp [mul_comm]

theorem raise_le (n : Nearest P a A) (k : m.M.In P) {Y : m.F → β} (f : ∀ c, P (Y c)) (l : ∀ c : m.F, m.M (c + m.η) ≤ Y c ∧ Y c ≤ m.M c) :
    2 * m.η * ∑ c : m.F, (gain a c (Y c) - gain a c (m.M (c + m.η))) ≤ d2 a m.M ^ 2 - d2 a A ^ 2 + 2 * m.η ^ 2 * rk (⊤ : β) := by
  have pos := m.pos
  have gap (c d : m.F) := m.gap c c.2 d d.2
  have best {X} (x : P X) t : gain a t X ≤ gain a t (A t) := (n.gain_le x t).trans (n.gain_eq t ▸ (gain_step A t X).1)
  have r := (m.grades .id).rk_eq ⊤
  simp only [Mesh.rk_quot] at r; simp only [one_mul, top_inf_eq, Map.id_apply] at r
  have := (Integrates.sum .univ fun c : m.F => (⟨(continuous_const (y := gain a c (Y c) - gain a c (m.M (c + m.η)) - m.η * (rk (m.M c) - rk (m.M (c + m.η))))
    |>.integrableOn_Ioc (a := c.1) (b := c + m.η)).integrable_indicator measurableSet_Ioc, integral_indicator_const _ measurableSet_Ioc⟩ : Integrates _ _)).le
    (integrates_d2 a A m.M) fun t => by
      by_cases! j : ∃ c : m.F, t ∈ Ioc c.1 (c + m.η)
      · obtain ⟨c, j⟩ := j
        rw [Fintype.sum_eq_single c fun d n => indicator_of_notMem (by have := gap c d; have := gap d c; clear r best; grind) _, indicator_of_mem j,
          show m.M t = m.M (c + m.η) from m.scores.step_eq fun x i => by have := gap c ⟨x, i⟩; clear r best; grind]
        have := best (f c) t; unfold gain at this ⊢; nlinarith [j.2, rk_mono (l c).1, rk_mono (l c).2]
      · simpa [indicator_of_notMem (j _)] using best (k t) t
  simp only [Real.volume_real_Ioc, add_sub_cancel_left, max_eq_left pos.le, smul_eq_mul, ← Finset.mul_sum] at this
  rw [Finset.sum_sub_distrib, ← Finset.mul_sum, r] at this; linarith

end

variable {L : Lin} [Ranked L] {ι α I : Type} [Finite ι] [Finite α] [Nonempty α] [Fintype I] (m : Mesh (L.Sub α)) (Y : m.sub.lin.Sub ι)

def part (c : m.F) : L.Sub (ι × α) :=
  leading ((m.sub.lift Y).reindex ⟨fun p => (p.2.1, p.1, p.2.2), fun p => (p.2.1, p.1, p.2.2), fun _ => rfl, fun _ => rfl⟩) c

theorem mem_part {c y} : y ∈ part m Y c ↔ ∃ x : m.F → ι × α → L.M, (fun p => x p.2.1 (p.1, p.2.2)) ∈ m.sub.lift Y ∧ (∀ d > c, x d = 0) ∧ x c = y :=
  mem_leading.trans ((Equiv.curry ..).exists_congr fun x => and_congr mem_reindex (by simp only [funext_iff]; rfl))

theorem part_between (c : m.F) : (m.M (c + m.η)).right ι ≤ part m Y c ∧ part m Y c ≤ (m.M c).right ι := by
  refine ⟨fun x k => (mem_part ..).2 ⟨fun d => if d = c then x else 0, m.sub.le_lift Y (mem_right.2 fun i => mem_pi.2 fun d => ?_), fun d l => by simp [l.ne'], by simp⟩,
    fun y k => ?_⟩
  · by_cases h : d = c <;> simp [h, mem_right.1 k]
  · obtain ⟨x, j, -, rfl⟩ := (mem_part ..).1 k; exact mem_right.2 fun i => mem_pi.1 (mem_right.1 (m.sub.lift_le Y j) i) c

theorem meanOn_le_parts (a : GaussianFoundations.Flag (L.Sub (ι × α))) :
    Nat.card α * (m.grade a).meanOn Y ≤ ∑ c : m.F, (gain a c (part m Y c) - gain a c ((m.M (c + m.η)).right ι)) := by
  refine ((integrates_meanOn ..).mul _).le (.sum _ fun c => (integrates_gain ..).sub (integrates_gain ..)) fun t => ?_
  have r : ∑ c, rk (part m Y c) = _ := (sum_leading _).trans ((rk_reindex ..).trans (m.sub.rk_lift Y))
  rw [m.size_sub, show rk m.sub.bot = _ from rk_pi _] at r
  have q := m.sub.rk_induce (m.sub.lift Y ⊓ block fun c : m.F => a (t + c))
  rw [m.sub.induce_inf (m.sub.le_lift _), m.sub.induce_lift, ← Mesh.grade_apply, inf_comm, m.size_sub, inf_comm (m.sub.lift _), inf_assoc, inf_assoc,
    inf_eq_left.2 (m.sub.lift_le Y), inf_eq_right.2 (m.sub.le_lift Y), show m.sub.bot.right ι = _ from right_pi _, block_inf, rk_block] at q
  have : rk ((block fun c : m.F => a (t + c)) ⊓ m.sub.lift Y) ≤ ∑ c : m.F, rk (a (t + c) ⊓ part m Y c) := by
    rw [← rk_reindex (κ := m.F × ι × α) ⟨fun p => (p.2.1, p.1, p.2.2), fun p => (p.2.1, p.1, p.2.2), fun _ => rfl, fun _ => rfl⟩, ← sum_leading]
    refine Finset.sum_le_sum fun c _ => rk_mono fun y j => ?_
    obtain ⟨x, k, z, rfl⟩ := mem_leading.1 j
    exact ⟨mem_block.1 (mem_inf.1 (mem_reindex.1 k)).1 c, mem_leading.2 ⟨x, k.2, z, rfl⟩⟩
  split_ifs <;> simp only [Finset.sum_sub_distrib, rk_right, ← Finset.mul_sum] <;> linarith

variable {m Y}

theorem part_kept {g : Mat (ι × α) (ι × α)} (k : ∀ x : m.F → ι × α → L.M,
    (fun p => x p.2.1 (p.1, p.2.2)) ∈ m.sub.lift Y → (fun p => g.app (x p.2.1) (p.1, p.2.2)) ∈ m.sub.lift Y) (c) : part m Y c ≤ (part m Y c).comap g := fun y j => by
  obtain ⟨x, i, z, rfl⟩ := (mem_part ..).1 j
  exact mem_comap.2 ((mem_part ..).2 ⟨fun d => g.app (x d), k x i, fun d l => by simp [z d l], rfl⟩)

theorem part_kept_mat {f : Mat ι ι} (k : Y ≤ Y.comap f) (c) : part m Y c ≤ (part m Y c).comap (Subquot.mat α f) := by
  rw [← m.sub.lift_le_iff, Subquot.lift_comap] at k
  exact part_kept (fun x j => by simpa using (mem_inf.1 (k j)).1) c

theorem repeated_part [Nonempty ι] (Y : m.sub.lin.Sub Unit) (c) : Repeated (part m (Y.pow ι) c) :=
  repeated_of_kept fun f => part_kept_mat (fun _ j => mem_comap.2 (mem_pow.2 (app_mem f (mem_pow.1 j)))) c

theorem exists_view {P : I → L.Sub (ι × α) → Prop} {y A : I → GaussianFoundations.Flag _} (n : ∀ s, Nearest (P s) (y s) (A s)) {M : GaussianFoundations.Flag (L.Sub α)}
    (b : M.LawSupportedIn (Icc u v)) (fix : ∀ s, (M.map (repeats ι)).In (P s)) (p : 0 < h)
    (near : ∀ s, d2 (y s) (M.map (repeats ι)) ^ 2 ≤ d2 (y s) (A s) ^ 2 + h ^ 2 * (Nat.card ι * Nat.card α)) :
    ∃ m, Rounds m M h ∧ ∀ s, -(2 * Nat.card I * h * Nat.card ι) ≤ (m.grade (y s)).mean ∧
      ∀ Y, (∀ c, P s (part m Y c)) → (m.grade (y s)).meanOn Y ≤ 2 * Nat.card I * h * Nat.card ι := by
  obtain ⟨m, r, l⟩ := exists_rounds b (repeats ι) y p
  have k s := r.isIn _ (n s).lat (fix s)
  have low s {F : GaussianFoundations.Flag _} (f : F.In (P s)) := le_of_add_le_of_nonneg_left ((n s).le f) (sq_nonneg _)
  have top : rk (⊤ : L.Sub (ι × α)) = Nat.card ι * Nat.card α := by simp
  refine ⟨m, r, fun s => ?_⟩
  have : Nonempty I := ⟨s⟩
  have one := mul_le_mul_of_nonneg_right (Nat.one_le_cast.2 (Nat.card_pos (α := I))) (by positivity : 0 ≤ h ^ 2 * (Nat.card ι * Nat.card α))
  have zero : 0 ≤ h ^ 2 * (Nat.card ι * Nat.card α) := by positivity
  have good : d2 (y s) (m.M.map (repeats ι)) ^ 2 ≤ d2 (y s) (A s) ^ 2 + 2 * Nat.card I * (h ^ 2 * (Nat.card ι * Nat.card α)) := by
    have p := Finset.single_le_sum (fun s _ => sub_nonneg.2 (low s (k s))) (Finset.mem_univ s)
    have q := Finset.sum_le_sum fun s (_ : s ∈ Finset.univ) => near s
    simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, ← Nat.card_eq_fintype_card, nsmul_eq_mul, top] at p q l
    linarith
  have pos := mul_pos p (Nat.cast_pos.2 (Nat.card_pos (α := α)))
  refine ⟨le_of_mul_le_mul_left ?_ pos, fun Y f => le_of_mul_le_mul_left ?_ pos⟩
  · have := low s ((k s).shift (-h))
    rw [d2_sq _ (shift ..), pair_shift_right, norm_shift_sq, top] at this; rw [d2_sq] at good
    linear_combination (this + good) / 2 - h * m.mean_grade (y s) + one + zero / 2
  · have := raise_le (m := ⟨m.M.map (repeats ι), m.F, m.η, m.pos, m.scores.map _, m.gap⟩) (n s) (k s) f (part_between m Y)
    obtain rfl := r.gap
    simp only [top, GaussianFoundations.Flag.map_apply, repeats_apply] at this
    linear_combination (this + good) / 2 + m.η * meanOn_le_parts m Y (y s) + one

end Maass.HardSubspace₂.SeparatingFlags₂.Flags
