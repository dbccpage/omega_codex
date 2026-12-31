import Gln.GaussianModel.Ramanujan.Pairing.DerivedProduct
import Gln.GaussianModel.Ramanujan.Pairing.FlatModules.ColourFractions
import Gln.GaussianModel.Ramanujan.Laminations.Operators.Pullback
import Gln.GaussianModel.Ramanujan.Module.Large.Affine
import Gln.GaussianModel.Ramanujan.LengthCategory.LargeCoefficients.Main
import Gln.GaussianModel.Ramanujan.Variety.GradedModule.ClosedSubscheme

noncomputable section
namespace RamanujanBound.Pairing
open CategoryTheory Function Variety

variable {k : Type} [Field k] {P : Variety k}

variable (P) in
structure Coords where
  r : ℕ
  [pos : NeZero r]
  S : P.System (Fin (r + 1))
  polarises : P.Polarises S.deg

attribute [instance] Coords.pos

namespace Coords
variable (c : Coords P) (𝒜 : P.Alg)

abbrev axes : Axes 𝒜.deg c.r where
  h := c.S.deg
  x i := algebraMap P.A _ (c.S.val i)
  mem i := 𝒜.algebraMap_mem (c.S.mem i)
  central _ := Algebra.commutes _
  strong g i := ((c.S.axes c.polarises).strong g i).imp fun n h => by
    simp only [System.axes_x, System.axes_h] at h
    rw [← map_pow, ← Ideal.mem_comap]
    refine Ideal.span_le.2 (Set.iUnion_subset fun m a x => Ideal.mem_comap.2 (Ideal.subset_span (Set.mem_iUnion_of_mem m ?_))) h
    exact 𝒜.algebraMap_mem (g := g + m • c.S.deg) x

abbrev base : (c.axes 𝒜).Base P where
  deg := .id _
  injective := injective_id
  mem := 𝒜.algebraMap_mem
  irr i := (c.polarises.mem_radical (c.S.mem i)).imp fun _ h => by
    rw [← map_pow, Algebra.algebraMap_eq_smul_one]; exact Submodule.smul_mem_smul h trivial

abbrev affine : (c.axes 𝒜).Affine P :=
  .ofSystem _ (.id _) (algebraMap P.A _) (fun _ _ => 𝒜.algebraMap_mem) c.S (fun i => c.polarises.mem_radical (c.S.mem i)) fun _ => rfl

abbrev cut (I : Ideal P.A) [P.Homog I] : Coords (P.cut I) :=
  ⟨c.r, ⟨c.S.deg, (P.cutMap I).ring ∘ c.S.val, fun i => (P.cutMap I).map_mem (c.S.mem i), by
    rw [Set.range_comp, ← Ideal.map_span]; exact (Ideal.map_mono c.S.irr_le).trans (Ideal.map_radical_le _)⟩, c.polarises.cut I⟩

end Coords

section
variable (𝒜 : P.Alg) (I : Ideal P.A) [P.Homog I] {C : Type*} [Category C] [Preadditive C]

abbrev cutAlg : (P.cut I).Alg := 𝒜.comap (P.cutMap I)

def toCut : 𝒜.B →+* (cutAlg 𝒜 I).B := .mk' ⟨⟨𝒜.toComap _, rfl⟩, 𝒜.toComap_mul _⟩ (𝒜.toComap _).map_add

theorem toCut_apply (x) : toCut 𝒜 I x = 𝒜.toComap (P.cutMap I) x := rfl

theorem toCut_algebraMap (a : P.A) : toCut 𝒜 I (algebraMap P.A _ a) = algebraMap (P.cut I).A _ ((P.cutMap I).ring a) := by
  rw [Algebra.algebraMap_eq_smul_one, Algebra.algebraMap_eq_smul_one]; exact (𝒜.toComap _).map_smulₛₗ ..

theorem toCut_surjective : Surjective (toCut 𝒜 I) := (P.cutMap I).toPull_surjective Ideal.Quotient.mk_surjective 𝒜.B

variable {𝒜 I}

theorem toCut_eq_zero {x} : toCut 𝒜 I x = 0 ↔ x ∈ I • (⊤ : Submodule P.A 𝒜.B) := 𝒜.mod.toPull_cut_eq_zero I

theorem toCut_mem {g x} (h : x ∈ 𝒜.deg g) : toCut 𝒜 I x ∈ (cutAlg 𝒜 I).deg g :=
  Submodule.subset_span ⟨0, g, 1, (P.cut I).one_mem, x, h, zero_add g, one_smul ..⟩

theorem exists_toCut {g : P.G} {y} (h : y ∈ (cutAlg 𝒜 I).deg g) : ∃ x ∈ 𝒜.deg g, toCut 𝒜 I x = y := by
  obtain ⟨x, rfl⟩ := toCut_surjective 𝒜 I y
  exact ⟨_, 𝒜.mod.proj_mem g x, (𝒜.mod.proj_comm (cutAlg 𝒜 I).mod (toCut 𝒜 I) (e := id) injective_id (fun _ _ => toCut_mem) g x).symm.trans
    ((cutAlg 𝒜 I).mod.proj_of_mem h)⟩

variable (I) in
def LiesOn (M : GrMod 𝒜.deg C) : Prop := ∀ x ∈ I • (⊤ : Submodule P.A 𝒜.B), ∀ a b, M.act a b x = 0

omit [P.Homog I] in
theorem liesOn_span {M : GrMod 𝒜.deg C} {ι : Type} {s : ι → P.A} (mem : ∀ i, ∃ g, s i ∈ P.deg g) (h : ∀ i a b, M.act a b (algebraMap P.A _ (s i)) = 0) :
    LiesOn (.span (.range s)) M := fun x m a b => by
  refine Submodule.smul_induction_on (p := (M.act a b · = 0)) m (fun c m => ?_) (by simp_all)
  induction m using Submodule.span_induction with
  | zero => simp
  | add => simp_all [add_smul]
  | smul c d _ e => exact fun y _ => by rw [smul_assoc, smul_comm, e _ trivial]
  | mem _ m =>
    obtain ⟨i, rfl⟩ := m
    exact fun y _ => by rw [Algebra.smul_def, Algebra.commutes, M.act_mul _ _ (𝒜.algebraMap_mem (mem i).choose_spec) rfl, h, Limits.zero_comp]

namespace LiesOn
variable {M : GrMod 𝒜.deg C} (h : LiesOn I M)

def act (a b : P.G) : (cutAlg 𝒜 I).B →+ (M.obj a ⟶ M.obj b) :=
  (toCut 𝒜 I).toAddMonoidHom.liftOfSurjective (toCut_surjective 𝒜 I) ⟨M.act a b, fun x m => h x (toCut_eq_zero.1 m) a b⟩

@[simp] theorem act_toCut (a b x) : h.act a b (toCut 𝒜 I x) = M.act a b x := (toCut 𝒜 I).toAddMonoidHom.liftOfRightInverse_comp_apply ..

abbrev module : GrMod (cutAlg 𝒜 I).deg C where
  obj := M.obj
  act := h.act
  act_of_ne m n := by obtain ⟨x, hx, rfl⟩ := exists_toCut m; exact (h.act_toCut ..).trans (M.act_of_ne hx n)
  act_one a := (h.act_toCut a a 1).trans (M.act_one a)
  act_mul c y m e := by
    obtain ⟨x, hx, rfl⟩ := exists_toCut m
    obtain ⟨y, rfl⟩ := toCut_surjective 𝒜 I y
    rw [← map_mul, act_toCut, act_toCut, act_toCut, M.act_mul c y hx e]

end LiesOn
end

variable [P.Projective] {Γ Ω : Type} [Group Γ] {π : P.Covering Γ} [MeasurableSpace Ω] {𝒞 : Colours Ω} [MulAction Γ Ω] [𝒞.Invariant Γ]
  (c : Coords P) (O : π.Operators 𝒞) (I : Ideal P.A) [P.Homog I] {z : P.Point} (hz : z ∈ π.Z)

variable (z) in
abbrev cutSheaf : (P.cut I).Mod := (P.cut I).O.quot (z.ideal.map (P.cutMap I).ring)

variable (z) in
abbrev Coords.setting : ((c.cut I).axes (cutAlg O.toAlg I)).Setting (P.cut I) where
  toBase := (c.cut I).base _
  Z := (P.cutMap I).pt ⁻¹' π.Z
  N := Classical.epsilon ((P.cut I).ProjDimLE .univ (cutSheaf I z))
  flat := ((c.cut I).base _).flatAlong (O.flat.pull (M := O.mod) _)

abbrev Coords.fibreColourSections : (c.setting O I z).ColourSections (z.ideal.map (P.cutMap I).ring) 𝒞 :=
  O.pieceColourSections _ (O.toComap (P.cutMap I)) (fun _ _ => toCut_mem) le_rfl (Covering.base_closure (h := hz) (γ := 1)).ge

include hz in
theorem Coords.admits (perfect : (P.cut I).Perfect (cutSheaf I z)) : (c.setting O I z).Admits (z.ideal.map (P.cutMap I).ring) (cutSheaf I z) where
  finite := perfect.finite
  tame := ⟨flatOn_of_disjoint (Set.disjoint_compl_left_iff_subset.2 fun y m =>
    le_trans (α := Ideal P.A) hz ((P.cutMap I).le_pt.2 (by simpa using m))), Classical.epsilon_spec perfect.bounded⟩
  kills _ m := Module.mem_annihilator.1 (Ideal.annihilator_quotient.ge m)

def large (D : LenCat k) : Enlargement D := (nonempty_enlargement D).some

open Classical in
def Coords.cls {D : LenCat k} (M : GrMod O.deg D) : 𝒞 → ℝ :=
  if h : LiesOn I M then (c.setting O I z).cls (c.fibreColourSections O I hz) (cutSheaf I z) ((Axes.of _ (large D).R).obj (h.module.map (large D).F)) else 0

theorem Coords.cls_eq {D : LenCat k} {M : GrMod O.deg D} (h : LiesOn I M) :
    c.cls O I hz M = (c.setting O I z).cls (c.fibreColourSections O I hz) (cutSheaf I z) ((Axes.of _ (large D).R).obj (h.module.map (large D).F)) := by
  simp only [cls, h, dite_true]

end RamanujanBound.Pairing
