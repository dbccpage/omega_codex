import Gln.GaussianModel.Ramanujan.FormalSchemes.Coverings.TaylorSeries
import Gln.GaussianModel.Ramanujan.Laminations.Germs.Basic

namespace RamanujanBound.Formal.Cover

open Filter TensorProduct Variety Space

variable {k : Type} [Field k] {p : ℕ} [Fact p.Prime] [CharP k p] [IsAlgClosed k] {𝔛 : Space k p} {M : 𝔛.Model} {Γ Λ : Type} [Group Γ] [Ring Λ]
  [Algebra k Λ] (C : M.X.Covering Γ)

def Matches (g : M.X.G) (Φ : Sections M Γ Λ) (φ : C.Germs (M.X.A ⊗[k] Λ)) : Prop :=
  ∀ ξ ∈ C.Z, ∀ γ n m, ∃ s : M.X.Form, s.val ∉ ξ.ideal ∧ ∃ b ∈ M.X.constDeg Λ (g + s.deg),
    s.val • Φ - toSections M Γ b ∈ null Λ C ξ γ m ∧ s.val • φ ξ n γ = 1 ⊗ₜ b

variable {C} {g h : M.X.G} {Φ Ψ : Sections M Γ Λ} {φ ψ : C.Germs (M.X.A ⊗[k] Λ)}

variable (Λ) in
theorem exists_germ_fraction_eq (e : C.I = M.I) (n : ℕ) : ∃ m, ∀ ξ ∈ C.Z, ∀ γ g Φ (s t : M.X.Form), ∀ a ∈ M.X.constDeg Λ (g + s.deg),
    ∀ b ∈ M.X.constDeg Λ (g + t.deg), s.val • Φ - toSections M Γ a ∈ null Λ C ξ γ m → t.val • Φ - toSections M Γ b ∈ null Λ C ξ γ m →
      t.val • (1 : ξ.Germ (C.I ^ n)) ⊗ₜ[M.X.A] a = s.val • 1 ⊗ₜ b := by
  obtain ⟨m, H⟩ := (eventually_null Λ e n).exists
  refine ⟨m, fun ξ z γ g Φ s t a ha b hb u v => ?_⟩
  rw [← tmul_smul, ← tmul_smul, ← sub_eq_zero, ← tmul_sub]
  refine Point.one_tmul_eq_zero.2 (H ξ z γ (g + s.deg + t.deg) _ (sub_mem ((M.X.const Λ).smul_mem' t.mem ha) ((M.X.const Λ).smul_mem' s.mem hb)) ?_)
  convert sub_mem (Submodule.smul_mem _ s.val v) (Submodule.smul_mem _ t.val u) using 1
  simp only [map_sub, map_smul]
  module

namespace Matches

theorem const {b} (hb : b ∈ M.X.constDeg Λ g) : Matches C g (toSections M Γ b) (C.toGerms b) :=
  fun ξ _ _ _ _ => ⟨1, ξ.ideal.one_notMem, b, by simpa, by simp⟩

theorem add (u : Matches C g Φ φ) (v : Matches C g Ψ ψ) : Matches C g (Φ + Ψ) (φ + ψ) := fun ξ z γ n m => by
  obtain ⟨s, hs, a, ha, u, e⟩ := u ξ z γ n m
  obtain ⟨t, ht, b, hb, v, e'⟩ := v ξ z γ n m
  refine ⟨s * t, ξ.isPrime.mul_notMem hs ht, t.val • a + s.val • b,
    add_mem ((M.X.const Λ).smul_mem' t.mem ha (by simp; abel)) ((M.X.const Λ).smul_mem' s.mem hb (by simp; abel)), ?_, ?_⟩
  · convert add_mem (Submodule.smul_mem _ t.val u) (Submodule.smul_mem _ s.val v) using 1
    simp only [map_add, map_smul, Form.val_mul]
    module
  · simp only [tmul_add, tmul_smul, ← e, ← e', Pi.add_apply, Form.val_mul]
    module

theorem sum {ι : Type} {Φ : ι → Sections M Γ Λ} {φ : ι → C.Germs (M.X.A ⊗[k] Λ)} (u : ∀ i, Matches C g (Φ i) (φ i)) (t : Finset ι) :
    Matches C g (∑ i ∈ t, Φ i) (∑ i ∈ t, φ i) := by
  induction t using Finset.cons_induction with
  | empty => simpa using const (C := C) (zero_mem (M.X.constDeg Λ g))
  | cons i t _ h => simpa only [Finset.sum_cons] using (u i).add h

theorem mul (u : Matches C g Φ φ) (v : Matches C h Ψ ψ) {l : M.X.G} (d : g + h = l) : Matches C l (Φ * Ψ) (φ * ψ) := fun ξ z γ n m => by
  obtain ⟨s, hs, a, ha, u, e⟩ := u ξ z γ n m
  obtain ⟨t, ht, b, hb, v, e'⟩ := v ξ z γ n m
  refine ⟨s * t, ξ.isPrime.mul_notMem hs ht, a * b, ?_, ?_, ?_⟩
  · rw [← d, Form.deg_mul, add_add_add_comm]; exact SetLike.mul_mem_graded ha hb
  · have := add_mem (null_mul u (t.val • Ψ)) (mul_null (toSections M Γ a) v)
    rwa [sub_mul, mul_sub, sub_add_sub_cancel, smul_mul_smul_comm, ← map_mul] at this
  · simp only [Pi.mul_apply]
    rw [Form.val_mul, ← smul_mul_smul_comm, e, e', Algebra.TensorProduct.tmul_mul_tmul, one_mul]

theorem shift (u : Matches C g Φ φ) (δ : Γ) : Matches C g (fun y γ => Φ y (δ * γ)) (C.shift δ φ) := fun ξ z γ n m => by
  obtain ⟨s, hs, a, ha, u, e⟩ := u ξ z (δ * γ) n m
  exact ⟨s, hs, a, ha, mem_null.2 <| (mem_null.1 u).mono fun y h => by rw [mul_assoc] at h; exact h, e⟩

theorem unique (u : Matches C g Φ φ) (v : Matches C g Ψ ψ) (e : C.I = M.I) (h : ∀ y γ, Φ y γ = Ψ y γ) : φ = ψ := by
  obtain rfl : Φ = Ψ := funext₂ h
  refine Covering.germs_ext fun ξ z n γ => ?_
  obtain ⟨m, H⟩ := exists_germ_fraction_eq Λ e n
  obtain ⟨s, hs, a, ha, u, p⟩ := u ξ z γ n m
  obtain ⟨t, ht, b, hb, v, q⟩ := v ξ z γ n m
  rw [← Point.germ_cancel hs, ← Point.germ_cancel ht, p, smul_comm, q]
  exact H ξ z γ g Φ s t a ha b hb u v

end Matches

theorem IsSection.exists_matches (h : IsSection C g Φ) (e : C.I = M.I) : ∃ φ ∈ C.formal (M.X.const Λ) g, Matches C g Φ φ := by
  choose o H using exists_germ_fraction_eq Λ e
  have (ξ : M.X.Point) (n γ) : ∃ v : ξ.Germ (C.I ^ n) ⊗[M.X.A] (M.X.A ⊗[k] Λ), ξ ∈ C.Z → ∀ s : M.X.Form, ∀ b ∈ M.X.constDeg Λ (g + s.deg),
      s.val • Φ - toSections M Γ b ∈ null Λ C ξ γ (o n) → s.val • v = 1 ⊗ₜ b := by
    by_cases! z : ξ ∉ C.Z
    · exact ⟨0, fun h => (z h).elim⟩
    obtain ⟨s, hs, a, ha, u⟩ := h.exists_fraction e z γ (o n)
    obtain ⟨c, i⟩ := (Point.isUnit_germ (J := C.I ^ n) hs).exists_right_inv
    refine ⟨c ⊗ₜ a, fun _ t b hb v => ?_⟩
    rw [← Point.germ_cancel hs, smul_comm, smul_tmul' s.val c, Algebra.smul_def s.val c, i]
    exact H n ξ z γ g Φ s t a ha b hb u v
  choose φ hφ using this
  refine ⟨φ, fun η n γ => ?_, fun ξ z γ n m => ?_⟩
  · by_cases z : η ∈ C.Z
    · obtain ⟨s, hs, a, ha, u⟩ := h.exists_fraction e z γ ((Finset.Iic n).sup o)
      refine ⟨s, hs, a, ha, ?_⟩
      rintro ξ z l i hi δ rfl
      exact hφ ξ i δ z s a ha (null_anti (Finset.le_sup (Finset.mem_Iic.2 hi)) (null_of_le e z l u))
    · exact ⟨1, η.ideal.one_notMem, 0, zero_mem _, fun ξ h l => (z (mem_zeros_of_le h l)).elim⟩
  · obtain ⟨s, hs, a, ha, u⟩ := h.exists_fraction e z γ (m ⊔ o n)
    exact ⟨s, hs, a, ha, null_anti le_sup_left u, hφ ξ n γ z s a ha (null_anti le_sup_right u)⟩

end RamanujanBound.Formal.Cover
