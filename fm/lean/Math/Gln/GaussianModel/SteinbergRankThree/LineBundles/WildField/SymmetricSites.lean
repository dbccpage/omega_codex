import Gln.GaussianModel.Foundations.Ultralimits.SiteAction
import Gln.GaussianModel.Foundations.Ultralimits.Product

noncomputable section

namespace SteinbergRankThree.Bundles.DeFinettiTheory

open GaussianFoundations Lin.Sub Equiv

variable {N : Lin} [Ranked N] {ι κ : Type} [Finite ι] [Finite κ]

structure IsOrbits (P : Families fun _ : Perm Site => N) : Prop where
  mul {ι : Type} [Finite ι] {Y : Perm Site → N.Sub ι} (h) : P Y → P fun g => Y (g * h)
  rk_eq {ι : Type} [Finite ι] {Y : Perm Site → N.Sub ι} : P Y → ∀ g, rk (Y g) = rk (Y 1)
  support {ι : Type} [Finite ι] {Y : Perm Site → N.Sub ι} : P Y → ∃ S : Set Site, S.Countable ∧ ∀ g : Perm Site, (∀ s ∈ S, g s = s) → Y g = Y 1

namespace IsOrbits

variable {P : Families fun _ : Perm Site => N} (h : IsOrbits P)
include h

theorem congr {Y Z : Perm Site → N.Sub ι} (y : P Y) (z : P Z) (e : Y 1 = Z 1) (g) : Y g = Z g := by
  rw [← dist_eq_zero, dist_eq_rk, h.rk_eq (P.sup y z), h.rk_eq (P.inf y z)]; simp [e]

theorem exists_sited : ∃ (F : Lin) (_ : Sited F) (i : Emb F N), ∀ {ι : Type} [Finite ι] (Y : Perm Site → N.Sub ι), P Y ↔ ∃ X, ∀ g, i (perm g X) = Y g := by
  let C : Class N := ⟨fun X => ∃ Y, P Y ∧ Y 1 = X, ⟨_, P.top, rfl⟩, fun ⟨_, a, e⟩ ⟨_, b, f⟩ => ⟨_, P.inf a b, by rw [e, f]⟩,
    fun {_ _ _ _ f _} ⟨_, a, e⟩ => ⟨_, P.map (f := f) a, by rw [e]⟩, fun {_ _ _ _ f _} ⟨_, a, e⟩ => ⟨_, P.comap (f := f) a, by rw [e]⟩⟩
  have (ι : Type) [Finite ι] (X : C.lin.Sub ι) : ∃ π : Perm Site → C.lin.Sub ι, P (fun g => C.incl (π g)) ∧ π 1 = X := by
    obtain ⟨Y, y, e⟩ := C.incl_mem X
    exact ⟨fun g => C.toLin (Y g) ⟨_, h.mul g y, by simp⟩, by simpa, by simp [e]⟩
  choose π p one using this
  have q {ι : Type} [Finite ι] {X : C.lin.Sub ι} {Y} (y : P Y) (e : C.incl X = Y 1) := h.congr (p ι X) y (by rwa [one])
  let _ : Sited C.lin :=
    { perm g := ⟨.mk' (fun X => π _ X g)
          (fun X Y => C.incl_eq_iff.1 ((q (P.inf (p _ X) (p _ Y)) (by simp [one]) g).trans (by simp)))
          (fun f X => C.incl_eq_iff.1 ((q (P.map (f := f) (p _ X)) (by simp [one]) g).trans (by simp)))
          fun f X => C.incl_eq_iff.1 ((q (P.comap (f := f) (p _ X)) (by simp [one]) g).trans (by simp)),
        fun X => by have := h.rk_eq (p _ X) g; simp only [Class.rk_incl, one] at this; exact this⟩
      perm_one := one _
      perm_mul g k X := C.incl_eq_iff.1 (q (X := π _ X k) (h.mul k (p _ X)) (by simp) g).symm
      exists_fixed X := (h.support (p _ X)).imp fun _ s => ⟨s.1, fun g f => (C.incl_eq_iff.1 (s.2 g f)).trans (one ..)⟩ }
  refine ⟨C.lin, ‹_›, C.emb, fun Y => ?_⟩
  exact ⟨fun y => ⟨C.toLin _ ⟨Y, y, rfl⟩, q y (by simp)⟩, fun ⟨X, e⟩ => funext e ▸ p _ X⟩

end IsOrbits

end SteinbergRankThree.Bundles.DeFinettiTheory
