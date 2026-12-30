import Gln.GaussianModel.SteinbergRankThree.Descent.AlgebraicClasses.Ultrapower.CountableConstants
import Gln.GaussianModel.SteinbergRankThree.Descent.AlgebraicClasses.Ultrapower.FiniteLevels
import Gln.GaussianModel.SteinbergRankThree.Descent.AlgebraicClasses.Ultrapower.Main

namespace SteinbergRankThree.Descent.Base
open GaussianFoundations GaussianFoundations.Galois Maass Hodge Filter

variable [Datum] {A : Base 𝔾} {B C : A.Over} {I : Type}

theorem IsTrue.bounded {y : A.SurfaceClass} (t : A.IsTrue y) : y ∈ closure {ξ | ∃ X, A.Good X ∧ ∃ t ≥ (0 : ℝ), ∃ c : ℝ, t • A.V.cls X - c • A.H = ξ} := by
  obtain ⟨z, lim, prim, same⟩ := Ultra.exists_tendsto_proj t.prim
  obtain ⟨c, a, b⟩ := t.nef
  replace a := isClosed_closure.mem_of_tendsto (lim.const_add (c • A.H)) (.of_forall fun s => by simpa only [map_add, map_smul, s.proj_H] using s.proj_mem a)
  replace b := isClosed_closure.mem_of_tendsto (lim.const_sub (c • A.H)) (.of_forall fun s => by simpa only [map_sub, map_smul, s.proj_H] using s.proj_mem b)
  have tz : A.IsTrue z := ⟨prim, c, closure_mono (fun _ h => h.imp fun _ h => h.2) a, closure_mono (fun _ h => h.imp fun _ h => h.2) b⟩
  obtain rfl : z = y := sub_eq_zero.1 <| Ultra.eq_zero_of_nef (A.trueClasses.sub_mem tz t) fun r n => by
    refine Ultra.le_H Ultra.frequently_good n (by simp [prim, t.prim]) fun X x Q S L q h => ?_
    have : (z - y) ⬝ A.V.chern L = 0 := by
      obtain e | p := L.rank_nonneg.eq_or_lt'
      · simp [Variety.chern, e]
      simp [Variety.chern, same L (Exists.imp (fun s x => ⟨x.1, (h.chern (V := s.variety) (x.2.mul (.const q))).2.1 p⟩) x)]
    rw [add_dot, smul_dot, this, mul_zero, add_zero]
    exact Ultra.degree_add_le h ((Ultra.finite_of_good x).mul (.const q))
  simpa only [add_sub_cancel_left] using map_mem_closure (t := {ξ | ∃ X, A.Good X ∧ ∃ t ≥ (0 : ℝ), ∃ c : ℝ, t • A.V.cls X - c • A.H = ξ})
    (continuous_sub_right (c • A.H)) a fun _ ⟨X, x, t, p, e⟩ => ⟨X, x, t, p, c, e ▸ rfl⟩

theorem Over.Hom.proj_ultrapower_eq_zero_of_isTrue (f : B.Hom C) (𝒰 : Ultrafilter I) [Unbounded (𝒰 : Filter I)] {Δ : C.SurfaceClass} (t : C.IsTrue Δ) (z : f.proj Δ = 0) :
    (f.upow 𝒰).proj ((C.diag 𝒰).cl Δ) = 0 :=
  Ultra.eq_zero_of_nef t fun _ n => by
    have := Ultra.proj_ultrapower_le_of_nef f 𝒰 n (by simp [z, Ultra.proj_H])
    rwa [map_add, map_add, map_smul, map_smul, cl_H, Ultra.proj_H] at this

theorem Over.exists_countable (y : B.SurfaceClass) :
    ∃ s : Set (B.k.Sub Unit), s.Countable ∧ ∀ (C : A.Over) (f : C.Hom B), (∀ X ∈ s, f.emb.range X) → ∃ y', f.cl y' = y :=
  (Ultra.countable_cl y).imp fun _ h => ⟨h.1, fun C f m => ⟨_, h.2 C f m⟩⟩

end SteinbergRankThree.Descent.Base
