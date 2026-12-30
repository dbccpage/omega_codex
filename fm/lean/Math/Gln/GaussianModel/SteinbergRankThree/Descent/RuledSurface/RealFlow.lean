import Gln.GaussianModel.SteinbergRankThree.Descent.RuledSurface.Defs
import Gln.GaussianModel.SteinbergRankThree.Descent.RuledSurface.Packings.GenericPoints.SpecialPoints
import Gln.GaussianModel.SteinbergRankThree.Descent.BaseChange.Model

namespace SteinbergRankThree
open GaussianFoundations GaussianFoundations.Galois Maass Descent
variable [Datum] {Z : Flow} {K : Lin} [Tensor K] [Complete K] [IsRich K] {W : Weil Z} {σ : Action Z K}

theorem Model.exists_flow (𝓜 : Model W σ) : ∃ Φ : 𝓜.base.Flow, Φ.Pointed := by
  have x := Classical.arbitrary Special
  choose h c m using W.exists_real_moves x
  let φ (s) : W.pairs := ⟨_, (m s 1).mem_pairs⟩
  have e (s) : scaling (φ s).1 = .exp s := Scaling.ext (Z.exp_real s) (DFunLike.ext _ _ fun g => Subtype.ext (c s g.1).inv_left.mul_inv_cancel)
  have hom (s) : ∃ f : 𝓜.v.toGround.Hom 𝓜.v.toGround (.exp s), f.emb = (𝓜.sym (φ s)).emb ∧ f.frame = (𝓜.sym (φ s)).frame := by
    rw [← e]; exact ⟨_, rfl, rfl⟩
  choose f emb frame using hom
  have act {ι : Type} [Finite ι] (s) {X : 𝓜.Fn.Sub ι} (x : 𝓜.v.const X) : (f s).emb X = 𝓜.act (φ s) X := by rw [emb, 𝓜.sym_emb _ x]
  refine ⟨⟨f, fun s Y y => ?_, fun {T} s n => ?_⟩, (𝓜.dense x.point).mono ?_⟩
  · have k := (𝓜.sym (φ s)⁻¹).const y
    rw [𝓜.sym_emb _ y] at k
    exact ⟨_, k, (act s k).trans 𝓜.act.apply_inv_apply⟩
  · have i : scaling (φ s)⁻¹.1 = .exp (-s) := Scaling.ext (by simp [φ, Real.exp_neg])
      (DFunLike.ext _ _ fun g => Subtype.ext (c s g.1).inv_left.inv_left.mul_inv_cancel)
    have u := (𝓜.sym (φ s)⁻¹).mem n
    refine ⟨_, u, by rw [(𝓜.sym _).width_eq n, i]; simp [Real.exp_neg], fun ψ => ?_⟩
    have a := 𝓜.act_K (φ s) (𝓜.v.subset u) ((scaling (φ s)⁻¹.1).app ψ)
    rw [← 𝓜.act_K _ (𝓜.v.subset n), 𝓜.act.apply_inv_apply, ← frame] at a
    refine .trans (congrArg _ ?_) a.symm
    rw [e, i]; ext; simp [Real.exp_neg, (Real.exp_pos s).le]
  · rintro _ ⟨g, rfl⟩
    rw [← map_smul]
    refine ⟨𝓜.rational _, fun {T} s n ψ => (act s (𝓜.rational _ T n ψ)).trans ?_⟩
    rw [← Scaling.exp_app]
    exact (𝓜.act_cm (φ s) (𝓜.v.subset n) (m s g) ψ).trans (by rw [← frame, e])

end SteinbergRankThree
