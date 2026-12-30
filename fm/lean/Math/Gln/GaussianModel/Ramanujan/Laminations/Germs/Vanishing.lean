import Gln.GaussianModel.Ramanujan.Laminations.Germs.Basic
import Gln.GaussianModel.Ramanujan.Variety.Points.LocalTriviality
import Gln.GaussianModel.Ramanujan.Variety.Points.Coherent

namespace RamanujanBound.Variety.Covering

open TensorProduct

variable {k : Type} [CommRing k] {X : Variety k} {Γ : Type} [Group Γ] {M N P : Type} [AddCommGroup M] [Module X.A M] [AddCommGroup N]
  [Module X.A N] [AddCommGroup P] [Module X.A P] {B : Type} [Ring B] [Algebra X.A B] {C : X.Covering Γ} {T T' : C.Piece} {J J' : Ideal X.A}
  {φ : C.Germs M} {a : X.A} {m : M}

theorem mem_vanish_of_map {ψ : C.Germs N} (h : φ ∈ C.vanish M T J) (l : ∀ x n γ, ∃ f : _ →ₗ[X.A] _, f (φ x n γ) = ψ x n γ) : ψ ∈ C.vanish N T J :=
  mem_vanish.2 fun x γ p n => let ⟨f, e⟩ := l x n γ; e ▸ Submodule.smul_top_le_comap_smul_top J f (mem_vanish.1 h x γ p n)

@[gcongr] theorem vanish_mono (t : T' ≤ T) (j : J ≤ J') : C.vanish M T J ≤ C.vanish M T' J' :=
  fun _ h => mem_vanish.2 fun x γ p n => Submodule.smul_mono_left j (mem_vanish.1 h x γ (t p) n)

theorem shift_mem_vanish {δ : Γ} : C.shift δ φ ∈ C.vanish M T J ↔ φ ∈ C.vanish M (δ • T) J := by
  simp only [mem_vanish]
  exact forall_congr' fun x => by rw [(mul_left_surjective δ).forall (p := fun γ => (x, γ) ∈ (δ • T).pts → _)]; simp

theorem smul_mem_vanish (h : a ∈ J) (φ : C.Germs M) : a • φ ∈ C.vanish M T J := mem_vanish.2 fun _ _ _ _ => Submodule.smul_mem_smul h trivial

theorem bind_mem_vanish (σ : M →ₗ[X.A] C.Germs N) (h : φ ∈ C.vanish M T J) : C.bind σ φ ∈ C.vanish N T J :=
  mem_vanish_of_map h fun x n γ => ⟨((C.germ x n γ ∘ₗ σ).liftBaseChange (x.Germ (C.I ^ n))).restrictScalars X.A, rfl⟩

theorem mapGerms_mem_vanish (l : M →ₗ[X.A] N) (h : φ ∈ C.vanish M T J) : C.mapGerms l φ ∈ C.vanish N T J :=
  mem_vanish_of_map h fun _ _ _ => ⟨l.lTensor _, rfl⟩

theorem mulGerms_mem_vanish_left (β : M →ₗ[X.A] N →ₗ[X.A] P) (h : φ ∈ C.vanish M T J) (ψ) : C.mulGerms β φ ψ ∈ C.vanish P T J :=
  mulGerms_eq_bind β φ ψ ▸ bind_mem_vanish _ h

theorem mulGerms_mem_vanish_right (β : N →ₗ[X.A] M →ₗ[X.A] P) (ψ) (h : φ ∈ C.vanish M T J) : C.mulGerms β ψ φ ∈ C.vanish P T J :=
  mulGerms_flip β ψ φ ▸ mulGerms_mem_vanish_left _ h ψ

theorem mul_mem_vanish_left {φ : C.Germs B} (h : φ ∈ C.vanish B T J) (ψ) : φ * ψ ∈ C.vanish B T J :=
  mul_eq_mulGerms φ ψ ▸ mulGerms_mem_vanish_left _ h ψ

theorem mul_mem_vanish_right {φ : C.Germs B} (ψ) (h : φ ∈ C.vanish B T J) : ψ * φ ∈ C.vanish B T J :=
  mul_eq_mulGerms ψ φ ▸ mulGerms_mem_vanish_right _ ψ h

theorem mem_vanish_of_forms (h : ∀ x ∈ T.base, ∃ s : X.Form, s.val ∉ x.ideal ∧ s.val • φ ∈ C.vanish M T J) : φ ∈ C.vanish M T J :=
  mem_vanish.2 fun x γ p n => let ⟨_, s, v⟩ := h x ⟨γ, p⟩; (Point.germ_cancel_mem s).1 (mem_vanish.1 v x γ p n)

theorem bind_mem_vanish_of_forall {σ : M →ₗ[X.A] C.Germs N} (h : ∀ m, σ m ∈ C.vanish N T J) (φ) : C.bind σ φ ∈ C.vanish N T J := by
  refine mem_vanish.2 fun x γ p n => ?_
  rw [bind_apply]
  induction φ x n γ using germ_induction with
  | one m => simpa using mem_vanish.1 (h m) x γ p n
  | smul s z h e => exact (Point.germ_cancel_mem h).1 (by simpa using e)

theorem toGerms_mem_vanish (h : m ∈ (J • ⊤ : Submodule X.A M)) : C.toGerms m ∈ C.vanish M T J :=
  mem_vanish.2 fun _ _ _ _ => Submodule.smul_top_le_comap_smul_top J (TensorProduct.mk X.A _ M 1) h

theorem toGerms_mem_vanish_of_torsion (h : Submodule.Quotient.mk m ∈ X.torsion (M ⧸ (J • ⊤ : Submodule X.A M))) : C.toGerms m ∈ C.vanish M T J :=
  mem_vanish_of_forms fun x _ => (mem_torsion_iff_forms.1 h x).imp fun _ e =>
    ⟨e.1, by rw [← map_smul]; exact toGerms_mem_vanish ((Submodule.Quotient.mk_eq_zero _).1 e.2)⟩

variable [IsNoetherianRing X.A] [X.Homog J]

theorem exists_order (h : X.zeros J ⊆ C.Z) : ∃ n₀, ∀ n ≥ n₀, ∀ (x : X.Point) (m : M),
    (1 : x.Germ (C.I ^ n)) ⊗ₜ[X.A] m ∈ (J • ⊤ : Submodule X.A _) → ∃ s : X.Form, s.val ∉ x.ideal ∧ s.val • m ∈ (J • ⊤ : Submodule X.A M) := by
  obtain ⟨n₀, l⟩ := Ideal.exists_pow_le_of_le_radical_of_fg (zeros_subset_iff.1 h) (IsNoetherian.noetherian _)
  refine ⟨n₀, fun n hn x m hm => ?_⟩
  obtain ⟨s, hs, e⟩ := Point.one_tmul_mem.1 hm
  obtain ⟨t, i, ht⟩ := x.exists_form
  refine ⟨t ^ n * s, x.isPrime.mul_notMem (mt (x.isPrime.mem_of_pow_mem n) ht) hs, ?_⟩
  have := Submodule.smul_mem_smul (Ideal.pow_mem_pow i n) e
  rw [← mul_smul, ← mul_smul] at this
  refine Submodule.smul_mono_left ?_ this
  rw [Ideal.mul_sup, ← mul_pow, mul_comm X.irr]
  exact sup_le ((Ideal.pow_le_pow_right hn).trans l) (Ideal.mul_le_inf.trans inf_le_right)

theorem toGerms_mem_vanish_iff (h : X.zeros J ⊆ T.base) :
    C.toGerms m ∈ C.vanish M T J ↔ Submodule.Quotient.mk m ∈ X.torsion (M ⧸ (J • ⊤ : Submodule X.A M)) := by
  refine ⟨fun v => mem_torsion_iff_forms.2 fun x => ?_, toGerms_mem_vanish_of_torsion⟩
  simp only [← Submodule.Quotient.mk_smul, Submodule.Quotient.mk_eq_zero]
  by_cases z : x ∈ X.zeros J
  · obtain ⟨n, o⟩ := exists_order (M := M) (h.trans T.base_subset)
    obtain ⟨γ, p⟩ := h z
    exact o n le_rfl x m (mem_vanish.1 v x γ p n)
  · exact (exists_form z).imp fun s e => ⟨e.2, Submodule.smul_mem_smul e.1 trivial⟩

end RamanujanBound.Variety.Covering
