import Gln.GaussianModel.SteinbergRankThree.Descent.Flat.Ultraproduct.Twist
import Gln.GaussianModel.SteinbergRankThree.Descent.Flat.Ultraproduct.Representatives.Classes

namespace SteinbergRankThree.Descent.Base

open GaussianFoundations GaussianFoundations.Galois Maass Hodge Filter

variable {G : HaarGroup} {A : Base G} {F : A.Over} {𝓕 : Family F.V} {D : F.SurfaceClass}

noncomputable def Twist.toTerms (t : Twist F 𝓕) : Terms t.lim.toBase F.toBase 𝓕 where
  emb := t.terms
  lift c := by
    obtain ⟨K, -, rfl⟩ := t.lim.const_eq.le c
    obtain ⟨K, -, rfl⟩ := exists_ultralimit_eq K
    exact ⟨_, fun n => F.const_eq.ge (F.const.range_self (K n)), t.terms_const K⟩
  limit c := by
    choose K _ e using fun n => F.const_eq.le (c n)
    exact ⟨_, t.lim.const_eq.ge (t.lim.const.range_self _), (t.terms_const K).trans (ultralimit_congr₄ (.of_forall e))⟩
  frame h := by
    obtain ⟨T, m, rfl⟩ := t.lim.frames_eq.le h
    exact ⟨_, fun n => F.ground.mem (t.mem n m),
      fun n => by rw [F.ground.width_eq (t.mem n m), t.width_eq n m, t.lim.ground.width_eq m, mul_left_comm], fun ψ => t.terms_K ψ m⟩

theorem Twist.exists_class (t : Twist F 𝓕) (d : F.IsTrue D) : ∃ D' : t.lim.SurfaceClass, t.lim.IsTrue D' ∧ Shorter _ _ D' D ∧
    ∀ (Y : t.lim.Ω.Sub Unit) (Z : ℕ → F.Ω.Sub Unit), t.lim.v.field Y → t.terms Y = ulim 𝓕.𝒰 Z → rk Y < 1 → (𝓕.Rational fun n => sys ⊤ (Z n)) →
      t.lim.V.Finite (sys ⊤ Y) ∧ t.lim.V.cls (sys ⊤ Y) ⬝ D' = (𝓕.proj fun n => sys ⊤ (Z n)) ⬝ D := by
  refine ⟨_, t.toTerms.isTrue_proj d, t.toTerms.shorter D, fun Y Z y e lt z => ?_⟩
  have r := t.toTerms.lifts_top.rep ⟨z.over.mono fun _ o => (Sys.over_sys.1 o).2.1, y, e⟩ (by simp) (by simp) (by simpa [exc] using lt)
  exact ⟨r.finite z, by rw [dot_comm, r.proj_dot (r.finite z), dot_comm]⟩

end SteinbergRankThree.Descent.Base
