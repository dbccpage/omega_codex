import Gln.GaussianModel.SteinbergRankThree.LineBundles.Curves.Gluing.SubmoduleLattice
import Gln.GaussianModel.SteinbergRankThree.LineBundles.Curves.LengthRules
import Gln.GaussianModel.SteinbergRankThree.LineBundles.Curves.RegularModules.Main
import Gln.GaussianModel.SteinbergRankThree.LineBundles.Curves.IntersectionNumbers.Defs

noncomputable section
namespace SteinbergRankThree.Bundles.Curves.NefGradedModule.Sub
open CategoryTheory
universe u
variable {M : Weights} {R : Type u} [Ring R] [Length R] {P Q N : NefGradedModule M R} {A B : P.Sub}

theorem isFormula_iff : A.IsFormula ↔
    ∃ (Q N : NefGradedModule M R) (u : P ⟶ N) (v : Q ⟶ N), Q.Good ∧ N.Good ∧ ∀ a x, x ∈ A.obj a ↔ ∃ y, v.app a y = u.app a x := by
  simp [IsFormula, SetLike.ext_iff]

namespace IsFormula

theorem top (p : P.Good) : (⊤ : P.Sub).IsFormula := ⟨P, P, 0, 0, p, p, by simp⟩
theorem bot (p : P.Good) : (⊥ : P.Sub).IsFormula := ⟨P, P, 𝟙 P, 0, p, p, by simp⟩

theorem comap (h : A.IsFormula) (w : Q ⟶ P) : (A.comap w).IsFormula :=
  let ⟨Q, N, u, v, q, n, e⟩ := h; ⟨Q, N, w ≫ u, v, q, n, fun a => by simp [e, Submodule.comap_comp]⟩

theorem shift (h : A.IsFormula) (a) : (A.shift a).IsFormula :=
  let ⟨_, _, u, v, q, n, e⟩ := h; ⟨_, _, u.shift a, v.shift a, q.shift a, n.shift a, fun _ => e _⟩

theorem inf (h : A.IsFormula) (k : B.IsFormula) : (A ⊓ B).IsFormula := by
  obtain ⟨Q, N, u, v, q, n, e⟩ := h
  obtain ⟨Q', N', u', v', q', n', e'⟩ := k
  exact isFormula_iff.2 ⟨_, _, u ≫ N.inl N' + u' ≫ N.inr N', corner v 0 v', q.prod q', n.prod n', by simp [e, e']⟩

theorem map (h : A.IsFormula) (p : P.Good) (q : Q.Good) (w : P ⟶ Q) : (A.map w).IsFormula := by
  obtain ⟨T, N, u, v, t, n, e⟩ := h
  refine isFormula_iff.2 ⟨_, _, N.inr Q, corner v (-u) w, t.prod p, n.prod q, fun a x => ?_⟩
  simp [e, add_neg_eq_zero]; grind

theorem sup (h : A.IsFormula) (k : B.IsFormula) (p : P.Good) : (A ⊔ B).IsFormula := by
  convert ((h.comap (P.fst P)).inf (k.comap (P.snd P))).map (p.prod p) p (P.fst P + P.snd P)
  ext; simp [Submodule.mem_sup, and_assoc]

theorem ker (q : Q.Good) (u : P ⟶ Q) : (Sub.comap u ⊥).IsFormula := (bot q).comap u
theorem range (p : P.Good) (q : Q.Good) (u : P ⟶ Q) : (Sub.map u ⊤).IsFormula := (top p).map p q u

end IsFormula

@[simp] theorem hilbert_top : (⊤ : P.Sub).hilbert = P.hilbert := rfl
@[simp] theorem hilbert_bot : (⊥ : P.Sub).hilbert = 0 := funext fun _ => realLength_bot
theorem hilbert_shift (A : P.Sub) (a) : (A.shift a).hilbert = fun b => A.hilbert (a + b) := rfl

theorem hilbert_mono (p : P.Good) (h : A ≤ B) : A.hilbert ≤ B.hilbert := fun a => have := Short.mk (p.finite a); realLength_mono (h a)

theorem hilbert_sup_add_inf (p : P.Good) (A B : P.Sub) : (A ⊔ B).hilbert + (A ⊓ B).hilbert = A.hilbert + B.hilbert :=
  funext fun a => have := Short.mk (p.finite a); length_sup_add_inf₂ (A.obj a) _

theorem hilbert_ker_add_map (p : P.Good) (u : P ⟶ Q) (A : P.Sub) : (A ⊓ comap u ⊥).hilbert + (A.map u).hilbert = A.hilbert :=
  funext fun a => have := Short.mk (p.finite a); length_inf_ker_add_map (u.app a) _

theorem hilbert_comap (p : P.Good) (q : Q.Good) (u : P ⟶ Q) (A : Q.Sub) :
    P.hilbert - (A.comap u).hilbert = (map u ⊤ ⊔ A).hilbert - A.hilbert := by
  have h := hilbert_ker_add_map p u (A.comap u)
  have k := hilbert_ker_add_map p u ⊤
  rw [inf_eq_right.2 ((gc u).monotone_u bot_le), map_comap] at h
  rw [top_inf_eq, hilbert_top] at k
  linear_combination h - k - hilbert_sup_add_inf q (map u ⊤) A

end SteinbergRankThree.Bundles.Curves.NefGradedModule.Sub
