import Gln.GaussianModel.SteinbergRankThree.Descent.AlgebraicClasses.Ultrapower.TrueClasses
import Gln.GaussianModel.SteinbergRankThree.Descent.AlgebraicClasses.FlatExtensions

namespace SteinbergRankThree.Descent.Base
open GaussianFoundations GaussianFoundations.Galois GaussianFoundations.Nullstellensatz Maass Hodge Filter

variable [Datum] {A : Base 𝔾} {B C M N : A.Over} {I : Type}

variable (A) in
structure Kind where
  space (B : A.Over) : Submodule ℝ B.SurfaceClass
  isTrue {B : A.Over} {y} : y ∈ space B → B.IsTrue y
  cl_mem {B C : A.Over} (f : B.Hom C) {y} : y ∈ space B → f.cl y ∈ space C
  proj_mem {B C : A.Over} (f : B.Hom C) {y} : y ∈ space C → f.proj y ∈ space B

variable (M N) in
def Blinds : Prop := ∀ (C : A.Over) (τ : M.Hom C), ∃ (E : A.Over) (g : C.Hom E) (l : N.Hom E), FlatExt g.emb ∧
  ∀ Δ y, C.IsTrue Δ → τ.proj Δ = 0 → N.IsTrue y → l.cl y ⬝ g.cl Δ = 0

theorem blinds_ultrapower (𝒰 : Ultrafilter I) [Unbounded (𝒰 : Filter I)] : Blinds M (M.upow 𝒰) := fun C τ =>
  ⟨_, C.diag 𝒰, τ.upow 𝒰, flatExt_udiag _ 𝒰, fun Δ y t z _ => by rw [dot_comm, ← Over.Hom.proj_dot, τ.proj_ultrapower_eq_zero_of_isTrue 𝒰 t z]; simp⟩

theorem Over.Hom.injective (f : B.Hom C) : Function.Injective f.cl := Function.LeftInverse.injective f.proj_cl

namespace Kind

variable (T : A.Kind)

def Bounded (B : A.Over) : Prop := ∃ n : ℕ, ∀ (C : A.Over) (f : B.Hom C), FlatExt f.emb → Module.rank ℝ (T.space C) ≤ n

theorem ne_bot (f : B.Hom C) (h : T.space B ≠ ⊥) : T.space C ≠ ⊥ :=
  have ⟨_, m, n⟩ := (Submodule.ne_bot_iff _).1 h
  (Submodule.ne_bot_iff _).2 ⟨_, T.cl_mem f m, (map_ne_zero_iff _ f.injective).2 n⟩

variable {T}

theorem Bounded.flat (h : T.Bounded B) (f : B.Hom C) (flat : FlatExt f.emb) : T.Bounded C :=
  h.imp fun _ h _ g k => h _ (g.comp f) (flat.trans k)

theorem Bounded.finite (h : T.Bounded B) : FiniteDimensional ℝ (T.space B) :=
  have ⟨_, h⟩ := h
  Module.rank_lt_aleph0_iff.1 ((h _ B.id (.refl _)).trans_lt Cardinal.natCast_lt_aleph0)

theorem Bounded.exists_full (h : T.Bounded B) :
    ∃ (C : A.Over) (_ : B.Hom C), ∀ (E : A.Over) (g : C.Hom E), FlatExt g.emb → (T.space C).map g.cl.toLinearMap = T.space E := by
  let s := {d | ∃ (C : A.Over) (f : B.Hom C), FlatExt f.emb ∧ Module.finrank ℝ (T.space C) = d}
  have b : BddAbove s := h.imp fun n h _ ⟨C, f, k, e⟩ => e ▸ Module.finrank_le_of_rank_le (h C f k)
  obtain ⟨C, f, k, e⟩ := Nat.sSup_mem (s := s) ⟨_, B, B.id, .refl _, rfl⟩ b
  refine ⟨C, f, fun E g l => ?_⟩
  have := ((h.flat f k).flat g l).finite
  refine Submodule.eq_of_le_of_finrank_le (Submodule.map_le_iff_le_comap.2 fun _ => T.cl_mem g) ?_
  rw [← (Submodule.equivMapOfInjective g.cl.toLinearMap g.injective (T.space C)).finrank_eq, e]
  exact le_csSup b ⟨E, g.comp f, k.trans l, rfl⟩

theorem Bounded.ne_bot (h : T.Bounded M) (b : Blinds M N) (n : T.space N ≠ ⊥) : T.space M ≠ ⊥ := fun z => by
  obtain ⟨y, m, n⟩ := (Submodule.ne_bot_iff _).1 n
  obtain ⟨C, τ, full⟩ := h.exists_full
  obtain ⟨E, g, l, flat, orth⟩ := b C τ
  obtain ⟨Δ, d, (e : g.cl Δ = _)⟩ := (full E g flat).ge (T.cl_mem l m)
  have o := orth Δ y (T.isTrue d) (by simpa [z] using T.proj_mem τ d) (T.isTrue m)
  obtain ⟨c, -, k⟩ := N.v.tower.timelike_H.exists_norm_le
  rw [e, l.dot_cl] at o
  exact n (by simpa [o, show N.v.tower.H ⬝ y = 0 from (T.isTrue m).prim] using k y)

end Kind
end SteinbergRankThree.Descent.Base
