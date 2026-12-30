import Gln.GaussianModel.SteinbergRankThree.Descent.RuledSurface.Flow
import Gln.GaussianModel.SteinbergRankThree.Descent.RuledSurface.Heights.Poles

noncomputable section
namespace SteinbergRankThree.Descent.Base
open GaussianFoundations GaussianFoundations.Galois Maass Hodge Hodge.Variety
variable {G : HaarGroup} {B : Base G} {ι : Type} [Finite ι] {X : B.Ω.Sub ι} {Y : B.Ω.Sub Unit} {τ : Scaling G}

theorem map_quotient (φ : B.v.Map B.v τ) (y : B.v.field Y) : (sys ⊤ Y).map φ.emb.toPPoint = sys ⊤ (φ.emb Y) := by
  rw [Sys.map_sys _ B.v.field.top y]; simp

theorem finite_quotient (φ : B.v.Map B.v τ) (y : B.V.Sheaf Y) (z : Y ≠ ⊤) : B.V.Finite (sys ⊤ (φ.emb Y)) :=
  map_quotient φ y.field ▸ φ.towerHom.finite (y.finite z)

theorem sheaf_map (φ : B.v.Map B.v τ) (y : B.V.Sheaf Y) : B.V.Sheaf (φ.emb Y) :=
  ⟨φ.field y.field, fun z => finite_quotient φ y (by rintro rfl; simp at z)⟩

theorem poles_map (φ : B.v.Map B.v τ) (y : B.V.Sheaf Y) : B.V.poles (φ.emb Y) = φ.towerHom.cl (B.V.poles Y) := by
  obtain rfl | z := eq_or_ne Y ⊤
  · simp [poles_const (V := B.V) B.V.const.top]
  simp only [poles, chern, Sys.rank_sys, excess_of_ge₂ le_top, φ.emb.rk_eq y.field, map_smul, φ.towerHom.cl_cls (y.finite z)]
  rw [← map_quotient φ y.field]; rfl

namespace Flow
variable (Φ : B.Flow) (s : ℝ)

theorem exists_K {T} (m : T ∈ B.v.frames) : ∃ U ∈ B.v.frames, U.width = Real.exp (-s) * T.width ∧
    ∀ ψ, B.v.field (U.K B.v.pt (Real.exp (-s) • ψ)) ∧ (Φ.fn s).emb (U.K B.v.pt (Real.exp (-s) • ψ)) = T.K B.v.pt ψ := by
  obtain ⟨U, u, w, e⟩ := Φ.onto_K s m
  refine ⟨U, u, by simp [← w, Real.exp_neg], fun ψ => ⟨(B.v.toGround.adjoin_le.1 (le_refl B.v.field)).2 U u _, ?_⟩⟩
  rw [fn, Surface.Var.Map.ofHom_K _ _ u, e]; congr 1; ext
  simp [Real.exp_neg, (Real.exp_pos s).le]

theorem field_le_range : B.v.field ≤ (Φ.fn s).emb.range := B.v.toGround.adjoin_le.2
  ⟨fun _ _ X c => ((Φ.const_iff s X).1 c).imp fun _ => And.imp_left (B.V.le ·), fun _ m ψ => let ⟨_, _, _, h⟩ := Φ.exists_K s m; ⟨_, h ψ⟩⟩

def inv : B.v.Map B.v (.exp (-s)) where
  emb := (Φ.fn s).emb.symm.restrict (Φ.field_le_range s)
  bound_le := le_rfl
  const {_ _ X} c := by
    obtain ⟨X, x, rfl⟩ := (Φ.const_iff s X).1 c
    exact (congrArg B.v.const.Mem ((Φ.fn s).emb.symm_apply_apply (B.V.le x))).mpr x
  frame m := let ⟨U, u, w, h⟩ := Φ.exists_K s m; ⟨U, u, w, fun ψ => by
    rw [← (h ψ).2, Scaling.exp_app]; exact (Φ.fn s).emb.symm_apply_apply (h ψ).1⟩

theorem inv_fn (x : B.v.field X) : (Φ.inv s).emb ((Φ.fn s).emb X) = X := (Φ.fn s).emb.symm_apply_apply x
theorem fn_inv (x : B.v.field X) : (Φ.fn s).emb ((Φ.inv s).emb X) = X := (Φ.fn s).emb.apply_symm_apply (Φ.field_le_range s x)

theorem sheaf_fn (y : B.v.field Y) : B.V.Sheaf ((Φ.fn s).emb Y) ↔ B.V.Sheaf Y := ⟨fun h => Φ.inv_fn s y ▸ sheaf_map (Φ.inv s) h, sheaf_map _⟩

theorem poles_fn (y : B.V.Sheaf Y) : B.V.poles ((Φ.fn s).emb Y) = Φ.cl s (B.V.poles Y) := poles_map _ y

end Flow
end SteinbergRankThree.Descent.Base
