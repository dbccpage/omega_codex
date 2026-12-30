import Gln.GaussianModel.MaassForms.Variety.Hull.Map
import Gln.GaussianModel.MaassForms.Variety.Hull.Product
import Gln.GaussianModel.MaassForms.RichFields.SiteRelations
namespace Maass.Ladder.Compact
open GaussianFoundations GaussianFoundations.Galois Lin.Sub
variable {Ω Ω' : Lin} [Tensor Ω] [Tensor Ω'] {X Y X' Y' Z : Sys Ω} {K B N A : Ω.Sub Unit}

def Within (X Y : Sys Ω) : Prop := ∃ K B N A, K ≤ N ∧ K ⊓ B = K ⊓ A ∧ sys K B = X ∧ sys N A = Y

theorem exists_sites₄ (K B N A : Ω.Sub Unit) : ∃ S : Set Site, S.Countable ∧ On S K ∧ On S B ∧ On S N ∧ On S A := by
  obtain ⟨S, c, k, b⟩ := Sys.exists_sites K B
  obtain ⟨T, d, n, a⟩ := Sys.exists_sites N A
  exact ⟨_, c.union d, On.inl k, On.inl b, On.inr n, On.inr a⟩

namespace Within
protected theorem refl (X : Sys Ω) : Within X X := ⟨_, _, _, _, le_rfl, rfl, X.sys_source, X.sys_source⟩

theorem exists_eq (h : Within X (sys N A)) : ∃ K B, K ≤ N ∧ K ⊓ B = K ⊓ A ∧ sys K B = X := by
  obtain ⟨K, B, N', A', l, e, rfl, s⟩ := h
  obtain ⟨g, rfl, rfl⟩ := sys_eq_iff.1 s
  exact ⟨perm g K, perm g B, by simpa, by simpa using congr(perm g $e), by simp⟩

theorem trans (h : Within X Y) (h' : Within Y Z) : Within X Z := by
  obtain ⟨K', B', N, A, l', e', rfl, rfl⟩ := h'
  obtain ⟨K, B, l, e, rfl⟩ := h.exists_eq
  exact ⟨K, B, N, A, l.trans l', by rw [e, ← inf_eq_left.2 l, inf_assoc, e', inf_assoc], rfl, rfl⟩

theorem exists_off (h : Within X Y) {S : Set Site} (c : S.Countable) :
    ∃ K B N A, K ≤ N ∧ K ⊓ B = K ⊓ A ∧ sys K B = X ∧ sys N A = Y ∧ On Sᶜ K ∧ On Sᶜ B ∧ On Sᶜ N ∧ On Sᶜ A := by
  obtain ⟨K, B, N, A, l, e, rfl, rfl⟩ := h
  obtain ⟨g, -, o⟩ := exists_perm_off_family c (X := fun _ : Unit => (⊤ : Ω.Sub Unit)) (by simp) ![K, B, N, A]
  exact ⟨perm g K, perm g B, perm g N, perm g A, by simpa, by simpa using congr(perm g $e), by simp, by simp, o 0, o 1, o 2, o 3⟩

protected theorem mul (h : Within X Y) (h' : Within X' Y') : Within (X * X') (Y * Y') := by
  obtain ⟨K, B, N, A, l, e, rfl, rfl⟩ := h
  obtain ⟨S, c, k, b, n, a⟩ := exists_sites₄ K B N A
  obtain ⟨K', B', N', A', l', e', rfl, rfl, k', b', n', a'⟩ := h'.exists_off c
  exact ⟨_, _, _, _, inf_le_inf l l', by rw [kernel_inf_sup k b k' b', kernel_inf_sup k a k' a', e, e'], (sys_mul k b k' b').symm, (sys_mul n a n' a').symm⟩

protected theorem pow (h : Within X Y) : ∀ m : ℕ, Within (X ^ m) (Y ^ m)
  | 0 => .refl _
  | m + 1 => (h.pow m).mul h
end Within
end Maass.Ladder.Compact
