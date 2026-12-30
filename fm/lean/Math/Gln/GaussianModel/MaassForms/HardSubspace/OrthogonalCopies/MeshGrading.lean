import Gln.GaussianModel.Foundations.Flag.Main
import Gln.GaussianModel.Foundations.Ultralimits.SubquotientRank
import Gln.GaussianModel.MaassForms.HardSubspace.Permutations.SeparatingFlags

noncomputable section
namespace Maass.HardSubspace₂.Copies
open GaussianFoundations GaussianFoundations.Flag Lin.Sub MeasureTheory

structure Mesh (β : Type) [Lattice β] [BoundedOrder β] [RankLattice β] where
  M : GaussianFoundations.Flag β
  F : Finset ℝ
  η : ℝ
  pos : 0 < η
  scores : M.LawSupportedIn F
  gap : ∀ c ∈ F, ∀ x ∈ F, c < x → c + η ≤ x

variable {L : Lin} {ι κ α C : Type} [Finite ι] [Finite κ] [Finite α] [Fintype C]

def block (X : C → L.Sub (ι × α)) : L.Sub (ι × C × α) :=
  (pi X).reindex ⟨fun p => (p.2.1, p.1, p.2.2), fun p => (p.2.1, p.1, p.2.2), fun _ => rfl, fun _ => rfl⟩

@[simp] theorem mem_block {X : C → L.Sub (ι × α)} {x} : x ∈ block X ↔ ∀ c, (fun p => x (p.1, c, p.2)) ∈ X c := by simp [block]

theorem block_inf (X Y : C → L.Sub (ι × α)) : block X ⊓ block Y = block fun c => X c ⊓ Y c := by ext; simp [forall_and]

theorem right_pi (X : C → L.Sub α) : (pi X).right ι = block fun c => (X c).right ι := by ext; simpa using forall_comm

theorem block_mono {X Y : C → L.Sub (ι × α)} (h : ∀ c, X c ≤ Y c) : block X ≤ block Y :=
  fun _ m => mem_block.2 fun c => h c (mem_block.1 m c)

variable [Ranked L]

@[simp] theorem rk_block (X : C → L.Sub (ι × α)) : rk (block X) = ∑ c, rk (X c) := by simp [block]

theorem block_sup (X Y : C → L.Sub (ι × α)) : block X ⊔ block Y = block fun c => X c ⊔ Y c := by
  refine eq_of_le_of_rk_le (sup_le (block_mono fun _ => le_sup_left) (block_mono fun _ => le_sup_right)) ?_
  simp [eq_sub_of_add_eq (rk_sup_add_inf _ _), block_inf, Finset.sum_add_distrib]

@[simp] theorem repeats_apply (X : L.Sub α) : repeats ι X = X.right ι := rfl

namespace Mesh
section
variable {β γ : Type} [Lattice β] [BoundedOrder β] [RankLattice β] [Lattice γ] [BoundedOrder γ] [RankLattice γ] (m : Mesh β) (ρ : Map β γ)

theorem next_le (c : ℝ) : m.M (c + m.η) ≤ m.M c := m.M.antitone (by linarith [m.pos])

abbrev quot (c : ℝ) := induce (ρ (m.M (c + m.η))) (ρ (m.M c))

theorem rk_quot (c X) : rk (m.quot ρ c X) = rk (X ⊓ ρ (m.M c)) - rk (X ⊓ ρ (m.M (c + m.η))) := rk_induce (ρ.mono (m.next_le c)) X

theorem sum_quot (a : GaussianFoundations.Flag γ) (g : ℝ → ℝ) :
    ∑ c : m.F, rk (m.quot ρ c (a (g c))) = (joint a (m.M.map ρ)).real {p | g p.2 ≤ p.1} := by
  have := m.pos; have := m.gap
  have e c : rk (m.quot ρ c (a (g c))) = (joint a (m.M.map ρ)).real ({p | g c ≤ p.1 ∧ c ≤ p.2} \ {p | g c ≤ p.1 ∧ c + m.η ≤ p.2}) := by
    rw [measureReal_sdiff (by grind) (by measurability), rk_quot]; simp
  rw [m.F.sum_coe_sort fun c => rk (m.quot ρ c (a (g c)))]; simp only [e]
  rw [← measureReal_biUnion_finset (fun c h d h' n => Set.disjoint_left.2 (by grind)) (by measurability)]
  refine measureReal_congr (Filter.eventuallyEqSet_iff.2 ((ae_snd a _ (m.scores.map ρ)).mono fun p h => ?_))
  simp only [Set.mem_iUnion]
  exact ⟨fun ⟨c, k, _⟩ => by obtain rfl : c = p.2 := (by grind); grind, fun _ => ⟨p.2, h, by grind⟩⟩

theorem grades : Grades Finset.univ (fun _ => 1) fun c : m.F => m.quot ρ c :=
  ⟨by simp, fun X => by simpa [ind_apply, not_le.2 (zero_lt_one' ℝ)] using m.sum_quot ρ (ind X) fun _ => 1⟩

end

variable [Nonempty α] (m : Mesh (L.Sub α)) (a b : GaussianFoundations.Flag (L.Sub (ι × α)))

omit [Nonempty α] in
theorem rk_sub : rk (pi fun c : m.F => m.M c) - rk (pi fun c : m.F => m.M (c + m.η)) = Nat.card α := by
  have := (m.grades .id).rk_eq ⊤
  simp only [rk_quot] at this; simpa using this

def sub : Subquot L (m.F × α) where
  bot := pi fun c => m.M (c + m.η)
  top := pi fun c => m.M c
  lt := lt_of_le_of_ne (fun _ h => mem_pi.2 fun c => m.next_le _ (mem_pi.1 h c)) fun e => by
    have := m.rk_sub; rw [e, sub_self] at this; exact Nat.card_pos.ne (mod_cast this)

@[simp] theorem size_sub : m.sub.size = Nat.card α := m.rk_sub

theorem rk_induce (X : m.F → L.Sub (ι × α)) : Nat.card α * rk (m.sub.induce (block X)) = ∑ c : m.F, rk (m.quot (repeats ι) c (X c)) := by
  rw [← m.size_sub, Subquot.rk_induce]; simp only [rk_quot]; simp [sub, right_pi, block_inf]

theorem rk_induce_inf (X Y : m.F → L.Sub (ι × α)) : Nat.card α * rk (m.sub.induce (block X) ⊓ m.sub.induce (block Y)) =
    ∑ c : m.F, rk (m.quot (repeats ι) c (X c) ⊓ m.quot (repeats ι) c (Y c)) := by
  rw [← m.size_sub, ← sub_eq_of_eq_add (m.sub.rk_lift _), ← rk_right, Subquot.lift_inf, Subquot.lift_induce, Subquot.lift_induce]
  simp only [Between.rk_def, Between.val_inf, val_induce, inf_eq_left.2 ((repeats ι).mono (m.next_le _))]
  simp only [sub, right_pi, block_inf, block_sup, rk_block, Finset.sum_sub_distrib, repeats_apply]

def grade : GaussianFoundations.Flag (m.sub.lin.Sub ι) :=
  ofVar (P := (Nat.card α : NNReal)⁻¹ • joint a (m.M.map (repeats ι))) (fun t => m.sub.induce (block fun c => a (t + c)))
    (fun _ _ l => m.sub.induce_mono (block_mono fun _ => by gcongr)) ((memLp_sub ..).smul_measure ENNReal.coe_ne_top)
    (by have := Nat.card_pos (α := α); simp; field_simp) fun t => by
      have := m.sum_quot (repeats ι) a (t + ·)
      rw [← rk_induce] at this; simp [le_sub_iff_add_le, ← this, Nat.card_pos.ne']

theorem grade_apply (t) : m.grade a t = m.sub.induce (block fun c => a (t + c)) := rfl

theorem law_grade : (m.grade a).law = ((Nat.card α : NNReal)⁻¹ • joint a (m.M.map (repeats ι))).map fun p => p.1 - p.2 := law_ofVar ..

theorem integral_grade (f : ℝ → ℝ) (h : Measurable f := by fun_prop) :
    Nat.card α * ∫ x, f x ∂(m.grade a).law = ∫ p, f (p.1 - p.2) ∂joint a (m.M.map (repeats ι)) := by
  rw [law_grade, integral_map (by fun_prop) h.aestronglyMeasurable]; simp [NNReal.smul_def, Nat.card_pos.ne']

theorem norm_grade : Nat.card α * ‖m.grade a‖ ^ 2 = d2 a (m.M.map (repeats ι)) ^ 2 := by
  rw [norm_sq, m.integral_grade a (· ^ 2), d2_sq_eq_integral]

theorem mean_grade : Nat.card α * (m.grade a).mean = a.mean - (m.M.map (repeats ι)).mean :=
  (m.integral_grade a id).trans (by simp [integral_sub (integrable_fst ..) (integrable_snd ..)])

def piece (c : ℝ) := (a.map (m.quot (repeats ι) c)).shift (-c)

theorem joint_grade : joint (m.grade a) (m.grade b) = (Nat.card α : NNReal)⁻¹ • ∑ c : m.F, joint (m.piece a c) (m.piece b c) :=
  joint_eq _ _ fun s t => by
    rw [measureReal_nnreal_smul_apply, measureReal_def, Measure.finsetSum_apply, ENNReal.toReal_sum fun _ _ => measure_ne_top _ _]
    simp only [← measureReal_def, joint_quadrant, piece, shift_apply, sub_neg_eq_add, GaussianFoundations.Flag.map_apply]
    rw [← rk_induce_inf]; simp [grade_apply, Nat.card_pos.ne']

theorem d2_grade : Nat.card α * d2 (m.grade a) (m.grade b) ^ 2 ≤ d2 a b ^ 2 := by
  refine le_of_eq_of_le ?_ ((m.grades (repeats ι)).d2_sq_le a b)
  rw [d2_sq_eq_integral, joint_grade, integral_smul_nnreal_measure, integral_finsetSum_measure fun _ _ => (memLp_sub ..).integrable_sq]
  simp only [← d2_sq_eq_integral, piece, d2_shift]; simp [ NNReal.smul_def, Nat.card_pos.ne']

variable {a} in
theorem grade_le_comap {b : GaussianFoundations.Flag (L.Sub (κ × α))} {f : Mat ι κ} {l : ℝ} (h : ∀ t, a t ≤ (b (t - l)).comap (Subquot.mat α f)) (t) :
    m.grade a t ≤ (m.grade b (t - l)).comap f :=
  m.sub.induce_le_comap fun x k => by simpa [sub_add_eq_add_sub] using fun c : m.F => h _ (mem_block.1 k c)

theorem grade_copies {b : GaussianFoundations.Flag (L.Sub (κ × α))} (e : C × ι ≃ κ) (h : ∀ t x, x ∈ b t ↔ ∀ j, (fun p => x (e (j, p.1), p.2)) ∈ a t) (t x) :
    x ∈ m.grade b t ↔ ∀ j, (fun i => x (e (j, i))) ∈ m.grade a t := by
  simp only [grade_apply, Subquot.mem_induce, mem_block, h]
  refine ⟨by rintro ⟨u, k, rfl⟩ j; exact ⟨fun i => u (e (j, i)), (k · j), rfl⟩, fun k => ?_⟩
  choose u k v using k
  refine ⟨fun p => u (e.symm p).1 (e.symm p).2, fun c j => by simpa [Subquot.flat] using k j c, funext fun p => ?_⟩
  exact (congrFun (v (e.symm p).1) (e.symm p).2).trans (by simp)

end Mesh
end Maass.HardSubspace₂.Copies
