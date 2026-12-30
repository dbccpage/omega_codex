import Gln.GaussianModel.SteinbergForms.Cycles.LineBundleForms
import Gln.GaussianModel.SteinbergForms.Cycles.Rounding.PermutationAction
import Gln.GaussianModel.Foundations.Laurent.OperatorCorrespondence.Basic

noncomputable section

namespace SteinbergForms
open GaussianFoundations Round Move Filter
open GaussianFoundations.Laurent (Op)

variable {K : Lin} [Tensor K] {σ : Type} [Fintype σ] {m : ℕ} {U : Set Site}

theorem Round.supports_iff {x : Op K} : Supports U x ↔ U.Countable ∧ On U x.graph := and_congr_right fun c => by simp only [on_iff c, ← Op.graph_smul, Op.graph_inj]

instance : Supported (Op K) := ⟨fun x => by simpa only [supports_iff] using exists_on x.graph⟩

instance Round.nontrivial : Nontrivial (Op K) := ⟨1, 0, fun e => by simpa [-Op.rk_range] using congrArg (rk ·.range) e⟩

namespace Forms
variable (𝒜 : Forms K σ m)

theorem one_mem_iff {L} : 1 ∈ 𝒜.Hom L L ↔ 𝒜.IsLine L :=
  have (P : Class K) : P (1 : Op K).graph := by rw [Op.graph_one, Lin.Sub.relOfMat]; in_class
  ⟨fun h => (𝒜.width_le h one_ne_zero).1, fun h => 𝒜.const_mem h (this _) (this _)⟩

abbrev placed : Placed σ where
  R := Op K
  Line := 𝒜.Line
  sites := 𝒜.sites
  width := 𝒜.width
  Hom := 𝒜.Hom
  commute h k d := (Op.tensor (Laurent.Lies.apart ⟨_, le_rfl, h⟩ ⟨_, le_rfl, k⟩ d)).1
  supports L := ⟨𝒜.countable L, fun _ => 𝒜.smul_eq⟩
  sites_smul := 𝒜.sites_smul
  width_mul := 𝒜.width_mul
  width_smul := 𝒜.width_smul
  one_mem := 𝒜.one_mem_iff.2 𝒜.isLine_one
  comp_mem := 𝒜.comp_mem
  smul_mem := 𝒜.smul_mem
  tensor_mem {L L' E E' f g U V} a b h k d := by
    obtain rfl | p := eq_or_ne f 0; simp
    obtain rfl | q := eq_or_ne g 0; simp
    have p := 𝒜.width_le a p; have q := 𝒜.width_le b q
    simp only [Set.disjoint_union_left, Set.disjoint_union_right] at d
    refine 𝒜.comp_mem ((𝒜.twist_mem ?_ ?_ (On.compl (supports_iff.1 h).2 (.symm (by tauto)))).2 a) ?_
    iterate 2 simp [𝒜.isLine_mul, p, q, d]
    simp only [mul_comm L]
    refine (𝒜.twist_mem ?_ ?_ (On.compl (supports_iff.1 k).2 (by tauto))).2 b <;> rw [mul_comm] <;> simp [𝒜.isLine_mul, p, q, d]
  exists_line := by simpa only [one_mem_iff] using 𝒜.exists_line
  exists_iso a b e := by
    obtain ⟨f, h, u⟩ := 𝒜.exists_unit (𝒜.one_mem_iff.1 a) (𝒜.one_mem_iff.1 b) e.le
    obtain ⟨g, k, r⟩ := 𝒜.regular h e
    exact ⟨f, h, g, k, u.mul_left_cancel (by simpa [← mul_assoc]), u.mul_right_cancel (by simpa)⟩

instance instSupportedLine : Supported 𝒜.Line := Placed.instSupportedLine 𝒜.placed

abbrev bundles : Bundles σ := 𝒜.placed.bundles

def length : Length 𝒜.bundles where
  len := 𝒜.len
  left f g := 𝒜.len_left f fun i j => sum_mem fun k _ => 𝒜.comp_mem (g i k) (f k j)
  right := 𝒜.len_right
  blocks := 𝒜.len_blocks
  move {_ _ _ _ L _ f} g h := by
    obtain ⟨p, a, b⟩ := ((eventually_all.2 fun i => g.eventually_act (α := 𝒜.placed.Line) (L i)).and
      (eventually_all.2 fun i => eventually_all.2 fun j => g.eventually_act (α := Op K) (f i j))).exists
    exact (congrArg₂ _ (funext a) (Matrix.ext b)).trans (𝒜.len_smul p h)

abbrev cohomology (F : Cx 𝒜.bundles) (j : ℤ) (w : σ → ℝ) : ℝ := (𝒜.length.theory.twist j w).h F

end Forms
end SteinbergForms
