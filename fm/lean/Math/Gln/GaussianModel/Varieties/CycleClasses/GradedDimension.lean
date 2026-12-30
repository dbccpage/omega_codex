import Gln.GaussianModel.Cohomology.Classes.Sheaf.CohomologyInDegree
import Gln.GaussianModel.Cohomology.Rank.RealDimension

set_option backward.isDefEq.respectTransparency false

noncomputable section

namespace GaussianVarieties.Class
open GaussianCohomology RamanujanBound RamanujanBound.Variety RamanujanBound.Variety.Rep Function CategoryTheory

variable {k R ι : Type} [Field k] [Ring R] [Algebra k R] {X Y : Variety k} {A B C M : X.Rep R} {g h : X.G}

def _root_.RamanujanBound.Variety.System.along {σ : Type} (x : X.System σ) (f : Map Y X) : Y.System σ :=
  ⟨f.deg x.deg, fun i => f.ring (x.val i), fun i => f.map_mem (x.mem i), f.irr_le.trans <| Ideal.radical_le_radical_iff.2 <|
    (Ideal.map_mono x.irr_le).trans <| (Ideal.map_radical_le _).trans <| by rw [Ideal.map_span, ← Set.range_comp]; rfl⟩

def Seq (A B C : X.Rep R) : Prop := ∃ (f : A ⟶ B) (g : B ⟶ C), Injective f.hom ∧ Exact f.hom g.hom ∧ Surjective g.hom

theorem seq_ker (f : A ⟶ B) (s : Surjective f.hom) : Seq (ker f) A B := ⟨fromKer f, f, Subtype.val_injective, LinearMap.exact_subtype_ker_map _, s⟩

theorem seq_image (f : A ⟶ B) : Seq (ker f) A (image f) :=
  ⟨fromKer f, toImage f, Subtype.val_injective, fun m => Subtype.ext_iff.trans (LinearMap.exact_subtype_ker_map f.hom m), f.hom.surjective_rangeRestrict⟩

theorem seq_coker (f : A ⟶ B) : Seq (image f) B (coker f) :=
  ⟨fromImage f, toCoker f, Subtype.val_injective, LinearMap.exact_subtype_mkQ _, Submodule.mkQ_surjective _⟩

theorem seq_prod (A B : X.Rep R) : Seq A (A.prod B) B := ⟨A.inl B, A.snd B, LinearMap.inl_injective (R := X.A), Exact.inl_snd (R := X.A), Prod.snd_surjective⟩

theorem Seq.twist : Seq A B C → Seq (A.twist g) (B.twist g) (C.twist g) := fun ⟨u, v, h⟩ => ⟨twistMap u g, twistMap v g, h⟩

theorem Seq.short : Seq A B C → A.Short B C := fun ⟨f, g, a, b, c⟩ => .of_exact f g a b c

class Spaced (M : X.Rep R) : Prop where
  out (g : X.G) : Space R (M.Part g)

instance [s : Spaced M] : Module.Finite R (M.Part g) := (s.out g).1
instance [s : Spaced M] : Module.Projective R (M.Part g) := (s.out g).2

instance [s : Spaced M] : Spaced (no_index (M.twist g)) := ⟨fun h => (s.out _).congr (M.twistPart g h).symm⟩

instance [s : Spaced M] (f : Map X Y) [f.Linear] : Spaced (no_index (M.push f)) := ⟨fun h => (s.out _).congr (M.pushPart f h).symm⟩

def piPart [Finite ι] (L : ι → X.Rep R) (g : X.G) : (Rep.pi L).Part g ≃ₗ[R] ∀ i, (L i).Part g where
  toFun m i := ⟨m.1 i, Mod.mem_pi.1 m.2 i⟩
  invFun m := ⟨fun i => (m i).1, Mod.mem_pi.2 fun i => (m i).2⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

instance [Finite ι] (L : ι → X.Rep R) [∀ i, Spaced (L i)] : Spaced (no_index (Rep.pi L)) := ⟨fun g => by
  classical
  have := Fintype.ofFinite ι
  exact Space.congr ⟨inferInstance, .of_equiv (DFinsupp.linearEquivFunOnFintype (R := R))⟩ (piPart L g).symm⟩

theorem Seq.spaced (s : Seq A B C) [a : Spaced A] [c : Spaced C] : Spaced B :=
  have ⟨_, _, i, e, s⟩ := s
  ⟨fun g => .middle (part_injective i g) (part_exact e g) (part_surjective s g) (a.out g) (c.out g)⟩

instance spaced_prod [Spaced A] [Spaced B] : Spaced (no_index (A.prod B)) := (seq_prod A B).spaced

variable [Norm R] [Neumann R]

theorem spaced_coker (f : A ⟶ B) (p : B ⟶ C) (e : Exact f.hom p.hom) (s : Surjective p.hom) [Spaced A] [Spaced B] : Spaced C :=
  ⟨fun g => Space.congr ⟨inferInstance, inferInstance⟩ ((part_exact e g).linearEquivOfSurjective (part_surjective s g))⟩

theorem spaced_ker (f : A ⟶ B) (p : B ⟶ C) (i : Injective f.hom) (e : Exact f.hom p.hom) [b : Spaced B] [c : Spaced C] : Spaced A :=
  ⟨fun g => .left (part_injective i g) (part_exact e g) (b.out g) (c.out g)⟩

instance (f : A ⟶ B) [Spaced A] [Spaced B] : Spaced (no_index (ker f)) := spaced_ker (fromKer f) f Subtype.val_injective (LinearMap.exact_subtype_ker_map _)

instance (f : A ⟶ B) [Spaced A] [Spaced B] : Spaced (no_index (coker f)) := spaced_coker f (toCoker f) (LinearMap.exact_map_mkQ_range _) (Submodule.mkQ_surjective _)

instance (f : A ⟶ B) [Spaced A] [Spaced B] : Spaced (no_index (image f)) := spaced_ker (fromImage f) (toCoker f) Subtype.val_injective (LinearMap.exact_subtype_mkQ _)

def dim (M : X.Rep R) (g : X.G) : ℝ := rdim R (M.Part g)

theorem dim_nonneg (M : X.Rep R) (g) : 0 ≤ dim M g := ENNReal.toReal_nonneg

@[simp] theorem dim_twist (M : X.Rep R) (g h) : dim (M.twist g) h = dim M (h + g) := realModuleDim_congr (M.twistPart g h)

@[simp] theorem dim_push (M : X.Rep R) (f : Map X Y) [f.Linear] (g) : dim (M.push f) g = dim M (f.deg g) := realModuleDim_congr (M.pushPart f g)

theorem dim_pi [Fintype ι] (L : ι → X.Rep R) [∀ i, Spaced (L i)] (g) : dim (Rep.pi L) g = ∑ i, dim (L i) g := (realModuleDim_congr (piPart L g)).trans (by simp [dim])

theorem Seq.dim (s : Seq A B C) [Spaced B] (g) : dim B g = dim A g + dim C g :=
  have ⟨_, _, i, e, s⟩ := s
  realDim_add_of_exact (part_exact e g) (part_injective i g) (part_surjective s g)

theorem dim_le_of_injective (f : A ⟶ B) (i : Injective f.hom) [Spaced B] (g) : dim A g ≤ dim B g := realDim_le_of_injective _ (part_injective i g)

theorem dim_le_of_surjective (f : A ⟶ B) (s : Surjective f.hom) [Spaced A] (g) : dim B g ≤ dim A g := realDim_le_of_surjective _ (part_surjective s g)

theorem dim_ker (f : A ⟶ B) [Spaced A] (g) : dim (ker f) g = dim A g - linearMapRealRank (f.part g) := by
  have := linearMapRealRank_add_of_exact (part_exact (u := fromKer f) (v := f) (LinearMap.exact_subtype_ker_map _) g)
  rw [linearMapRealRank_of_injective (part_injective (u := fromKer f) Subtype.val_injective g)] at this
  exact eq_sub_of_add_eq this

theorem dim_image (f : A ⟶ B) [Spaced A] (g) : dim (image f) g = linearMapRealRank (f.part g) := by linarith [(seq_image f).dim g, dim_ker f g]

theorem dim_coker (f : A ⟶ B) [Spaced A] [Spaced B] (g) : dim (coker f) g = dim B g - linearMapRealRank (f.part g) := by linarith [(seq_coker f).dim g, dim_image f g]

end GaussianVarieties.Class
