import Gln.GaussianModel.QuaternionForms.Rings.Action.Main

namespace QuaternionForms.Resultant
open GaussianFoundations.Laurent Set Function

variable {α β γ ι : Type*} [MulAction 𝔖 α] [MulAction 𝔖 β] [MulAction 𝔖 γ] [Nominal α] [Nominal β] [Nominal γ] [Finite ι] {z : γ}

theorem exists_pair (x : α) (y : β) (z : γ) : ∃ g h : 𝔖, g • x ⫫ h • y ∧ g • x ⫫ z ∧ h • y ⫫ z := by
  obtain ⟨g, p⟩ := exists_apart_copy x z
  obtain ⟨h, q⟩ := exists_apart_copy y (g • x, z)
  exact ⟨g, h, by apart!⟩

theorem exists_perm₂ {x : α} {y : β} {g h : 𝔖} (p : x ⫫ y) (q : g • x ⫫ h • y) (r : (x, y) ⫫ z) (s : (g • x, h • y) ⫫ z) :
    ∃ k : 𝔖, k • z = z ∧ k • x = g • x ∧ k • y = h • y := by
  obtain ⟨j, a, b⟩ := p.exists_glue q
  obtain ⟨k, c, d⟩ := r.exists_glue (g := j) (h := 1) (by simpa [a, b] using s)
  exact ⟨k, by simpa using d, by simpa [a, b] using c⟩

theorem exists_copies (x : ι → α) (z : γ) : ∃ g : ι → 𝔖, (Pairwise fun i j => g i • x i ⫫ g j • x j) ∧ ∀ i, g i • x i ⫫ z :=
  let ⟨g, s, a⟩ := exists_separate_copies (α := fun _ => α) x z
  ⟨g, s.pairwise, a.apart_apply_dependent⟩

theorem exists_perm {x : ι → α} {g : ι → 𝔖} (p : Pairwise fun i j => x i ⫫ x j) (q : Pairwise fun i j => g i • x i ⫫ g j • x j)
    (r : ∀ i, x i ⫫ z) (s : ∀ i, g i • x i ⫫ z) : ∃ k : 𝔖, k • z = z ∧ ∀ i, k • x i = g i • x i := by
  obtain ⟨j, a⟩ := ((separate_iff (α := fun _ => α)).2 p).exists_glue (g := g) (separate_iff.2 q)
  obtain ⟨k, c, d⟩ := (pi_apart.2 r).exists_glue (g := j) (h := 1) (pi_apart.2 (by simpa [a] using s))
  exact ⟨k, by simpa using d, fun i => (congrFun c i).trans (a i)⟩

theorem exists_witnesses {β : ι → Type*} [∀ i, MulAction 𝔖 (β i)] [∀ i, Nominal (β i)] {x : ι → α} {P : ∀ i, β i → Prop}
    (p : Pairwise fun i j => x i ⫫ x j) (r : ∀ i, x i ⫫ z) (h : ∀ i, ∃ y, P i y)
    (inv : ∀ i (g : 𝔖) y, g • x i = x i → P i y → P i (g • y)) :
    ∃ y : ∀ i, β i, (∀ i, P i (y i)) ∧ (Pairwise fun i j => (x i, y i) ⫫ (x j, y j)) ∧ ∀ i, y i ⫫ z := by
  choose y h using h
  obtain ⟨g, q, s⟩ := exists_separate_copies (fun i => (x i, y i)) z
  replace q := q.pairwise; replace s := s.apart_apply_dependent
  simp only [Prod.smul_mk] at q s
  obtain ⟨k, e, f⟩ := exists_perm (g := g) p (fun i j n => (apart_prod.1 (prod_apart.1 (q n)).1).1) r fun i => (prod_apart.1 (s i)).1
  have f (i) : k⁻¹ • g i • x i = x i := by rw [← f, inv_smul_smul]
  refine ⟨fun i => (k⁻¹ * g i) • y i, fun i => inv _ _ _ (by rw [mul_smul, f]) (h i), fun i j n => ?_, fun i => ?_⟩
  · simpa only [Prod.smul_mk, f, mul_smul] using (q n).smul k⁻¹
  · simpa only [mul_smul, inv_smul_eq_iff.2 e.symm] using (prod_apart.1 (s i)).2.smul k⁻¹

theorem inv_apart_iff {α β : Type*} [MulAction 𝔖 α] [MulAction 𝔖 β] {x : α} {y : β} {g : 𝔖} : g⁻¹ • x ⫫ y ↔ x ⫫ g • y := by
  rw [← smul_apart_smul (g := g), smul_inv_smul]

end QuaternionForms.Resultant
