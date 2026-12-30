import Gln.GaussianModel.FormsAsCovers.SheafTests.Complexes.CutMassBound
import Gln.GaussianModel.FormsAsCovers.SheafTests.Complexes.TwistSizes

noncomputable section
namespace FormsAsCovers.Tests.Mods
open CategoryTheory Limits RamanujanBound RamanujanBound.Axes RamanujanBound.Axes.Large Grand.GradedComplexes
open RamanujanBound.Descent (cone toCone tri_cone ext_cone coneCongr coneMap ext_comp nine)
open Finset Filter

theorem exists_mild (r n₀ : ℕ) [NeZero r] : ∃ c : ℝ, 0 ≤ c ∧ ∀ {G B S : Type} [AddCommGroup G] [DecidableEq G] [Ring B] [SetLike S B] [AddSubgroupClass S B]
    {𝒜 : G → S} [GradedRing 𝒜] {𝔸 : Axes 𝒜 r}, RegularFrom 𝔸 n₀ → ∀ (R : Type) [Ring R] [Algebra ℚ R] [BigLength R],
    ∃ σ : Stability (𝔸.Mod R), IsMild σ ∧ ∀ M, σ.mass M ≤ c * ‖M‖ ∧ ‖M‖ ≤ c * σ.mass M := by
  obtain ⟨v, h⟩ := Grand.GradedComplexes.exists_standard r n₀
  let s : Scale r := ⟨1 / 10, by simp, le_rfl, 0, v + 1⟩
  refine ⟨s.C, zero_le_one.trans s.one_le_C, fun g R _ _ _ => (h s v.le_succ _ g R).imp fun σ h => ⟨?_, fun M => ⟨h.mass_le M, h.norm_le M⟩⟩⟩
  have := (h.turns_twist (n := -1) (by simp [s])).below.mono (show 1 / 10 ≤ Real.pi / 8 by linarith [Real.two_le_pi])
  rwa [neg_one_zsmul] at this

def cutGrowthConstantCost (r n₀ : ℕ) [NeZero r] : ℝ := (exists_mild r n₀).choose

variable {G B S : Type} [AddCommGroup G] [DecidableEq G] [Ring B] [SetLike S B] [AddSubgroupClass S B] {𝒜 : G → S} [GradedRing 𝒜]
  {r : ℕ} {𝔸 : Axes 𝒜 r} {R : Type} [Ring R] [BigLength R] {𝔸' : Axes 𝒜 r} {n₀ : ℕ} {M : 𝔸.Mod R}

def Akin (𝔸 𝔸' : Axes 𝒜 r) : Prop := ∀ i, ∃ a b : ℕ, 𝔸.x i ^ (a + 1) = 𝔸'.x i ^ (b + 1)

namespace Akin
variable (h : Akin 𝔸 𝔸')
include h

theorem symm : Akin 𝔸' 𝔸 := fun i => let ⟨a, b, e⟩ := h i; ⟨b, a, e.symm⟩

theorem tame (R : Type) [Ring R] : 𝔸.Tame (𝟭 (GrMod 𝒜 (ModuleCat.{0} R))) 𝔸' where
  torsion M k i := (nilp_iff (M := M)).2 fun t => by
    obtain ⟨a, b, e⟩ := h i
    obtain ⟨n, k⟩ := nilp_iff.1 (k i) t
    exact ⟨(b + 1) * n, show _ • t = 0 by rw [pow_mul, ← e, ← pow_mul, add_one_mul, pow_add, mul_smul, k, smul_zero]⟩
  inverts i M k := (inverts_iff (M := M) (𝔸'.mem i)).2 <| by
    obtain ⟨a, b, e⟩ := h i
    have := e ▸ k.bijective (𝔸.mem i) (a + 1)
    exact ⟨fun s t e => this.1 (by simp only [pow_succ, mul_smul, e]), fun t => let ⟨s, e⟩ := this.2 t; ⟨_, by simpa only [pow_succ', mul_smul] using e⟩⟩

theorem exists_iso (a j) : Nonempty ((𝟭 _).mapHomologicalComplex _ ⋙ 𝔸'.ComplexHypercohomology R a j ≅ 𝔸.ComplexHypercohomology R a j) := ((h.tame R).exists_iso (a := a) (a' := a) (.refl _)).nonempty

theorem derives : Derives 𝔸 𝔸' (𝟭 (GrMod 𝒜 (ModuleCat.{0} R))) := ⟨fun {E} k a j => (objectLength_congr ((h.exists_iso a j).some.app E.as)).trans (k ..)⟩

theorem regular (k : RegularFrom 𝔸 n₀) {m : ℕ} (e : 𝔸'.h = (m + 1) • 𝔸.h) : RegularFrom 𝔸' n₀ := fun n l => by
  rw [e, smul_smul]
  exact fun j => ((MorphismProperty.isomorphisms _).arrow_mk_iso_iff
    ((h.tame ℤ).arrowIso (a := (n * (m + 1)) • 𝔸.h) (a' := (n * (m + 1)) • 𝔸.h) (.refl _) _).some).2 (k _ (by nlinarith) j)

theorem exists_functors (M : 𝔸.Mod R) : ∃ (F : 𝔸'.Mod R ⥤ 𝔸.Mod R) (_ : F.CommShift ℤ) (_ : F.IsTriangulated) (M' : 𝔸'.Mod R), Nonempty (F.obj M' ≅ M) ∧
    (∀ N a, row (F.obj N) a = row N a) ∧ ∀ y : Form 𝒜, (Kills y (𝟙 M.obj) → Kills y (𝟙 M'.obj)) ∧ ∀ N, Kills y (𝟙 N.obj) → Kills y (𝟙 (F.obj N).obj) := by
  have := h.derives (R := R)
  have := h.symm.derives (R := R)
  let I := 𝟭 (GrMod 𝒜 (ModuleCat.{0} R))
  have hl {𝔸 𝔸' : Axes 𝒜 r} (h : Akin 𝔸 𝔸') [Derives 𝔸 𝔸' I] (E a) : ((derive 𝔸 𝔸' I).obj E).hl a = E.hl a := funext fun j => by
    rw [Large.hl, ← CategoryTheory.Functor.map_id, (model 𝔸 𝔸' I).hrank_map (h.exists_iso a j).some, Large.hl]
  have fin {𝔸 𝔸' : Axes 𝒜 r} (h : Akin 𝔸 𝔸') [Derives 𝔸 𝔸' I] : KeepsFin (derive 𝔸 𝔸' I) := ⟨fun f => isFin_of_homologyLength_lt_top fun _ _ => hl h .. ▸ esum_cohomologyLength_lt_top f _⟩
  have kills (𝔸 𝔸' : Axes 𝒜 r) [Derives 𝔸 𝔸' I] (y : Form 𝒜) (E) (k : Kills y (𝟙 E)) : Kills y (𝟙 ((derive 𝔸 𝔸' I).obj E)) := by
    have s := (Strict.toTwist (x := y.cen) (a := y.g) E.complexIso).map (model 𝔸 𝔸' I)
    rw [Strict, show (𝔸.toTwist R y.cen y.g).app E = 0 from kills_id.1 k, Functor.map_zero, zero_comp, eq_comm, Preadditive.IsIso.comp_left_eq_zero] at s
    exact kills_id.2 ((times_eq_zero_iff ((model 𝔸 𝔸' I).on E.complexIso)).2 s)
  have := fin h
  have := fin h.symm
  exact ⟨FinPart.map (derive 𝔸' 𝔸 I), inferInstance, inferInstance, (FinPart.map (derive 𝔸 𝔸' I)).obj M,
    ⟨ObjectProperty.isoMk _ ((model 𝔸' 𝔸 I).on ((model 𝔸 𝔸' I).on M.obj.complexIso) ≪≫ M.obj.complexIso.symm)⟩,
    fun N a => congr((finiteSupportSum $(hl h.symm N.obj a)).toReal), fun y => ⟨kills _ _ y _, fun _ => kills _ _ y _⟩⟩

end Akin

variable [Module ℝ G] (A : Ample 𝔸)

omit [Module ℝ G] in
theorem noZero_pow {s : Set B} (h : 𝔸.NoZero s) (n : ℕ) (i) : ∃ k : ℕ, (𝔸.x i ^ (n + 1)) ^ k ∈ Ideal.span s := by
  obtain ⟨k, e⟩ := h i
  exact ⟨k, by rw [pow_right_comm, pow_succ]; exact Ideal.mul_mem_left _ _ e⟩

include A in
theorem exists_noZero (n : ℕ) (g : G) : ∃ s, 𝔸.NoZero s ∧ ∃ m : ℤ, s ⊆ 𝒜 (g + m • (n + 1) • 𝔸.h) := by
  obtain ⟨c, h⟩ := A.absorbs (-g)
  obtain ⟨m, l⟩ := exists_nat_ge c
  have l : c ≤ (m * (n + 1) : ℕ) := l.trans (Nat.cast_le.2 (Nat.le_mul_of_pos_right _ n.succ_pos))
  have k := A.mono h l
  rw [Nat.cast_smul_eq_nsmul, mul_smul, sub_neg_eq_add, add_comm, ← natCast_zsmul] at k
  obtain ⟨s, d, z⟩ := A.sections k
  exact ⟨_, z, m, Set.range_subset_iff.2 fun j => d j ▸ (s j).mem⟩

def veronese (n : ℕ) : Axes 𝒜 r where
  h := (n + 1) • 𝔸.h
  x i := 𝔸.x i ^ (n + 1)
  mem i := (𝔸.form i).pow_mem _ rfl
  central i y := (𝔸.central i y).pow_left _
  strong g i := let ⟨_, z, m, l⟩ := exists_noZero A n g; (noZero_pow z n i).imp fun _ e => Ideal.span_mono (Set.subset_iUnion_of_subset m l) e

def veroneseAmple (n : ℕ) : Ample (veronese A n) where
  nef := A.nef
  mem := nsmul_mem A.mem _
  absorbs g := let ⟨c, h⟩ := A.absorbs g; ⟨c / (n + 1 : ℕ), by
    change _ • (n + 1) • 𝔸.h - g ∈ _
    rwa [← Nat.cast_smul_eq_nsmul ℝ, smul_smul, div_mul_cancel₀ _ (by positivity)]⟩
  sections h := (A.sections h).imp fun _ h => ⟨h.1, noZero_pow h.2 n⟩

variable [NeZero r] [Algebra ℚ R] (reg : RegularFrom 𝔸 n₀)
include reg

theorem pieces_of_mild {Q} {k : ℝ} (p : 0 ≤ k) (h : ∀ σ : Stability (𝔸.Mod R), IsMild σ → Pieces σ.mass Q (k * σ.mass M) M) :
    Pieces (‖·‖) Q (k * cutGrowthConstantCost r n₀ ^ 2 * ‖M‖) M := by
  obtain ⟨c, e⟩ := (exists_mild r n₀).choose_spec
  obtain ⟨σ, m, l⟩ := e reg R
  refine ((h σ m).bind c fun N q => .of q (l N).2).mono ?_
  grw [(l M).1]; exact le_of_eq (by rw [cutGrowthConstantCost]; ring)

variable {y : ℕ → Form 𝒜} {d : ℕ → G} {k : ℕ} (e : ∀ i, (y i).g = d (i + 1) - d i) (z : Kills (∏ i ∈ range k, y i) (𝟙 M.obj))
include e z

theorem cut_small (s : ∀ i ≤ k, ∀ j ≤ k, 𝔸.h - (d j - d i) ∈ A.nef) :
    Pieces (‖·‖) (fun N => ∃ i < k, Kills (y i) (𝟙 N.obj)) (2 * cutGrowthConstantCost r n₀ ^ 2 * ‖M‖) M := pieces_of_mild reg zero_le_two fun σ m =>
  (Respects.cut (σ := σ) (K := 1) (Z := ∅) ⟨fun _ _ => ⟨avoids_one _, avoids_one _⟩, nofun⟩ e (fun i j l u _ _ _ a => A.lowers m (s i (l.trans u) j u) a) M
    ⟨avoids_one _, nofun⟩ z).imp fun _ => And.right

theorem cut_large (n : ℕ) (s : ∀ i ≤ k, ∀ j ≤ k, (n + 1) • 𝔸.h - (d j - d i) ∈ A.nef) : Pieces (‖·‖) (fun N => ∃ i < k, Kills (y i) (𝟙 N.obj))
    ((r + 1) ^ 2 * (2 * (r + 1)) ^ twistCostConstant r * (2 * cutGrowthConstantCost r n₀ ^ 2) * ((r + 1) * (n + 2)) ^ growth r * ‖M‖) M := by
  have h : Akin 𝔸 (veronese A n) := fun _ => ⟨n, 0, (pow_one _).symm⟩
  obtain ⟨F, _, _, M', ⟨i⟩, ρ, κ⟩ := h.exists_functors M
  have down N : ‖F.obj N‖ ≤ (r + 1) * (2 * (r + 1)) ^ twistCostConstant r * ‖N‖ := by
    rw [mul_assoc]
    refine norm_le_rows _ fun j l => ?_
    have := norm_tw_le (M := N) (veroneseAmple A n) (n := r + 1) (by simp) (u := j • 𝔸.h) (add_mem (nsmul_mem (nsmul_mem A.mem _) _) (nsmul_mem A.mem _))
      (by change (r + 1) • (n + 1) • 𝔸.h - j • 𝔸.h ∈ A.nef; rw [smul_smul, sub_eq_add_neg, ← sub_nsmul _ (by nlinarith)]; exact nsmul_mem A.mem _) (.refl _)
    simpa [ρ] using (row_le_norm r.zero_le).trans this
  have up : ‖M'‖ ≤ (r + 1) * (((r + 1) * (n + 2)) ^ growth r * ‖M‖) := norm_le_rows _ fun j l => by
    rw [← ρ, row_iso i, show j • (veronese A n).h = ((j * (n + 1) : ℕ) : ℤ) • 𝔸.h by rw [natCast_zsmul, mul_smul]; rfl]
    refine (row_zsmul A M _).trans (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) ?_ _) (by simp))
    norm_cast; nlinarith
  refine ((cut_small (veroneseAmple A n) (h.regular reg rfl) e ((κ _).1 z) s).map F (by positivity) fun N q =>
    .of (q.imp fun _ => And.imp_right ((κ _).2 N)) (down N)).mono ?_ i
  grw [up]; exact le_of_eq (by ring)

end FormsAsCovers.Tests.Mods
