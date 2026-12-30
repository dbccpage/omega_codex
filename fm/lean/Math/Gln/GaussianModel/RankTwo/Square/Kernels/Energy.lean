import Gln.GaussianModel.RankTwo.Square.Kernels.Factor

noncomputable section
namespace RankTwoForms.Square
open GaussianFoundations GaussianFoundations.Integers Lin.Sub Filter Topology MeasureTheory Set Real
variable {L : Lin} [World L] [Sheaves L] [Places L] {ι κ : Type} [Finite ι] [Finite κ] {Θ : Integers.Theta L} {Q : Square Θ}
  {φ ψ χ φ₁ φ₂ : Posn → ℝ} {t : Posn} {c w w' : ℝ}

@[simp] theorem E_zero : Q.E 0 = 0 := Rules.Square.E_zero
theorem E_adj (o : OpenProfile φ) : Q.E (adj φ) = Q.E φ := by rw [E, adj_comp_out]; exact Rules.Square.E_adj o

namespace Tame
theorem raw (f : Q.Tame φ) : Q.curve.square.Fin (φ ∘ posFlow.out) := f
theorem isOpen (f : Q.Tame φ) : OpenProfile φ := f.raw.1
theorem profile (f : Q.Tame φ) : Profile φ := f.isOpen.profile
theorem E_nonneg (f : Q.Tame φ) : 0 ≤ Q.E φ := f.raw.nonneg
@[simp] theorem zero : Q.Tame 0 := Rules.Square.Fin.zero
theorem add (f : Q.Tame φ) (g : Q.Tame ψ) : Q.Tame (φ + ψ) := (Rules.Square.Subadditive.out f.raw g.raw).1
theorem sup (f : Q.Tame φ) (g : Q.Tame ψ) : Q.Tame (φ ⊔ ψ) := (f.raw.lattice g).1
theorem inf (f : Q.Tame φ) (g : Q.Tame ψ) : Q.Tame (φ ⊓ ψ) := (f.raw.lattice g).2.1
theorem smul (f : Q.Tame φ) (n : 0 ≤ c) : Q.Tame (c • φ) := (f.raw.smul n).1
protected theorem shift (f : Q.Tame φ) (t) : Q.Tame (shift t φ) := by rw [Tame, shift_comp_out]; exact (f.raw.shift _).1
protected theorem adj (f : Q.Tame φ) : Q.Tame (adj φ) := by rw [Tame, adj_comp_out]; exact f.raw.adj
theorem sum {α : Type*} {s : Finset α} {φ : α → Posn → ℝ} (f : ∀ a ∈ s, Q.Tame (φ a)) : Q.Tame (∑ a ∈ s, φ a) :=
  Finset.sum_induction _ _ (fun _ _ => add) zero f

theorem E_smul (f : Q.Tame φ) (n : 0 ≤ c) : Q.E (c • φ) = c ^ 2 * Q.E φ := (f.raw.smul n).2
theorem E_shift (f : Q.Tame φ) (t) : Q.E (shift t φ) = exp t.1 * Q.E φ := by rw [E, shift_comp_out]; exact (f.raw.shift _).2
theorem sqrt_E_add (f : Q.Tame φ) (g : Q.Tame ψ) : √(Q.E (φ + ψ)) ≤ √(Q.E φ) + √(Q.E ψ) := (Rules.Square.Subadditive.out f.raw g.raw).2

theorem sqrt_E_sum {α : Type*} {s : Finset α} {φ : α → Posn → ℝ} (f : ∀ a ∈ s, Q.Tame (φ a)) : √(Q.E (∑ a ∈ s, φ a)) ≤ ∑ a ∈ s, √(Q.E (φ a)) :=
  Finset.le_sum_of_subadditive_on_pred (fun φ => √(Q.E φ)) Q.Tame (by simp) (fun _ _ => sqrt_E_add) (fun _ _ => add) _ f

theorem E_add_le (f : Q.Tame φ) (g : Q.Tame ψ) : Q.E (φ + ψ) ≤ 2 * (Q.E φ + Q.E ψ) := by
  linarith [(sqrt_le_iff.1 (f.sqrt_E_add g)).2, sq_sqrt f.E_nonneg, sq_sqrt g.E_nonneg, sq_nonneg (√(Q.E φ) - √(Q.E ψ))]

theorem E_sup_add_inf (f : Q.Tame φ) (g : Q.Tame ψ) :
    (Q.E (φ ⊔ ψ) - mass (φ ⊔ ψ) * comass (φ ⊔ ψ)) + (Q.E (φ ⊓ ψ) - mass (φ ⊓ ψ) * comass (φ ⊓ ψ)) ≤
      (Q.E φ - mass φ * comass φ) + (Q.E ψ - mass ψ * comass ψ) := by simp only [← mass_comp_out, ← comass_comp_out]; exact (f.raw.lattice g).2.2
end Tame

namespace Factor
variable (F G : Q.Factor)

theorem bundle_K (f : Q.Tame φ) : Bdl (F.K φ) := F.raw.bundle_kernel_of_finite f
theorem bundle_kernel_inf_truncation (f : Q.Tame φ) (w) : Bdl (F.K φ ⊓ F.T w) := Bdl.inf (F.bundle_K f) (F.bundle_T w)

theorem ht_K_T (f : Q.Tame φ) (m : mass φ < w) (l : w ≤ F.width) : F.width * ht (F.K φ ⊓ F.T w) = (w - mass φ) * comass φ + Q.E φ := by
  simpa only [mass_comp_out, comass_comp_out] using! F.raw.ht_K_T f (by simpa) l

theorem ht_K (f : Q.Tame φ) (m : mass φ < F.width) : F.width * ht (F.K φ) = (F.width - mass φ) * comass φ + Q.E φ := by simpa using F.ht_K_T f m le_rfl

theorem ht_K_T_le (f : Q.Tame φ) (l : w ≤ F.width) : F.width * ht (F.K φ ⊓ F.T w) ≤ max (w - mass φ) 0 * comass φ + Q.E φ := by
  simpa only [mass_comp_out, comass_comp_out] using! (F.raw.bundle_kernel_inf_truncation f l).2

theorem ht_K_le (f : Q.Tame φ) : ht (F.K φ) ≤ comass φ + Q.E φ / F.width := by
  have := F.ht_K_T_le f le_rfl
  rw [T_width, inf_top_eq] at this
  rw [← sub_le_iff_le_add', le_div_iff₀ F.width_pos]
  linarith [mul_le_mul_of_nonneg_right (max_le (sub_le_self F.width f.profile.mass_nonneg) F.width_pos.le) f.profile.comass_nonneg]

theorem tame_of_bdl_kernel_inf (o : OpenProfile φ) (m : mass φ < w) (l : w ≤ F.width) (b : Bdl (F.K φ ⊓ F.T w)) : Q.Tame φ := F.raw.finite_of_bundle₂ o (by simpa) l b

theorem le_h0_K_T (f : Q.Tame φ) (m : mass φ ≤ w) (l : w ≤ F.width) (m' : comass φ ≤ w') :
    (w - mass φ) * (w' - comass φ) - Q.E φ ≤ F.width * h0 ⊥ (F.K φ ⊓ F.T w) w' := by
  simpa only [mass_comp_out, comass_comp_out] using! (f.raw.le_V (w' := w') (by simpa) (by simpa)).trans (F.raw.h0_K_T f.1 l w').ge

theorem h0_K_T_le (o : OpenProfile φ) (l : w ≤ F.width) (w') : F.width * h0 ⊥ (F.K φ ⊓ F.T w) w' ≤ max (w - mass φ) 0 * max (w' - comass φ) 0 := by
  simpa only [mass_comp_out, comass_comp_out] using! (F.raw.h0_K_T o l w').trans_le (Rules.Square.V_le o w w')

theorem const_D (φ) : Q.curve.C (F.D G φ) := G.raw.const_Γ _
@[simp] theorem neutral_D (φ) : Neutral (F.D G φ) := G.raw.neutral_Γ _
@[simp] theorem isBundle_of_profile (φ) : Bdl (F.D G φ) := (F.neutral_D G φ).1
@[simp] theorem ht_D (φ) : ht (F.D G φ) = 0 := (F.neutral_D G φ).2
@[simp] theorem D_mem (φ) : Θ.field (F.D G φ) := Θ.neutral_mem (F.neutral_D G φ)
@[simp] theorem tr_D (t φ) : Θ.tr t (F.D G φ) = F.D G φ := Θ.tr_neutral t (F.neutral_D G φ)
theorem on_D (φ) : On (F.sites ∪ G.sites) (F.D G φ) := G.raw.on_Γ subset_union_right (On.inl (F.on_K φ))
@[simp] theorem D_zero : F.D G 0 = ⊤ := by simp [D]
theorem D_sup (p : Profile φ) (q : Profile ψ) : F.D G (φ ⊔ ψ) = F.D G φ ⊓ F.D G ψ := by simp only [D, F.K_sup p q, G.raw.Γ_inf]
theorem D_anti (p : Profile φ) (q : Profile ψ) (l : φ ≤ ψ) : F.D G ψ ≤ F.D G φ := G.raw.Γ_mono (F.K_anti p q l)
theorem perm_D (g φ) : perm g (F.D G φ) = (F.copy g).D (G.copy g) φ := ((G.raw.copy_spec g).Γ _).symm

theorem perm_D_left {g : Equiv.Perm Site} (h : ∀ s ∈ G.sites, g s = s) (φ) : perm g (F.D G φ) = (F.copy g).D G φ := G.raw.perm_Γ h _

variable {F G} (d : Disjoint F.sites G.sites)
include d

theorem D_symm (o : OpenProfile φ) : F.D G φ = G.D F (adj φ) := by rw [D, D, K, K, adj_comp_out]; exact Rules.Factor.symm d o

theorem D_inf_T (φ w) : F.D G φ ⊓ F.T w = G.raw.Γ (F.K φ ⊓ F.T w) := by
  rw [G.raw.Γ_inf, G.raw.Γ_const (X := F.T w) (F.raw.const_T w) (On.compl (F.on_T w) d.symm), D]

theorem rk_D_eq (φ w) (l' : w' ≤ G.width) : G.width * rk (F.D G φ ⊓ F.T w ⊓ G.T w') = h0 ⊥ (F.K φ ⊓ F.T w) w' :=
  D_inf_T d φ w ▸ G.raw.rk_Γ_T _ l' ⟨Class.inf _ (F.raw.reg_K _) (Rules.Square.const_reg (F.raw.const_T w)),
    On.compl (Class.inf _ (F.on_K φ) (F.on_T w)) d.symm⟩

theorem le_rk_D_T (f : Q.Tame φ) (m : mass φ ≤ w) (l : w ≤ F.width) (m' : comass φ ≤ w') (l' : w' ≤ G.width) :
    (w - mass φ) * (w' - comass φ) - Q.E φ ≤ F.width * G.width * rk (F.D G φ ⊓ F.T w ⊓ G.T w') := by
  rw [mul_assoc, rk_D_eq d φ w l']; exact F.le_h0_K_T f m l m'

theorem rk_D_T_le (o : OpenProfile φ) (l : w ≤ F.width) (l' : w' ≤ G.width) :
    F.width * G.width * rk (F.D G φ ⊓ F.T w ⊓ G.T w') ≤ max (w - mass φ) 0 * max (w' - comass φ) 0 := by
  rw [mul_assoc, rk_D_eq d φ w l']; exact F.h0_K_T_le o l w'

theorem le_rk_D (f : Q.Tame φ) (m : mass φ ≤ F.width) (m' : comass φ ≤ G.width) :
    (F.width - mass φ) * (G.width - comass φ) - Q.E φ ≤ F.width * G.width * rk (F.D G φ) := by
  simpa only [T_width, inf_top_eq] using le_rk_D_T d f m le_rfl m' le_rfl

theorem rk_D_le (o : OpenProfile φ) : F.width * G.width * rk (F.D G φ) ≤ max (F.width - mass φ) 0 * max (G.width - comass φ) 0 := by
  simpa only [T_width, inf_top_eq] using rk_D_T_le d o le_rfl le_rfl

theorem rk_D_K (o : OpenProfile φ) (p₁ : Profile φ₁) (p₂ : Profile φ₂) (l : w ≤ F.width) (l' : w' ≤ G.width) :
    rk (F.D G φ ⊓ (F.K φ₁ ⊓ F.T w) ⊓ (G.K φ₂ ⊓ G.T w')) = rk (F.D G φ ⊓ F.T (w - mass φ₁) ⊓ G.T (w' - mass φ₂)) := by
  have := Rules.rk_inf_K .univ (cond · F.raw G.raw) (by rintro (_ | _) (_ | _) n; exacts [(n rfl).elim, d.symm, d, (n rfl).elim])
    (φ := fun b => cond b φ₁ φ₂ ∘ posFlow.out) (w := (cond · w w')) (Bool.rec p₂.raw p₁.raw) (Bool.rec l' l) (F.const_D G φ)
    (Bool.rec (fun _ => ⟨F.K φ, ⟨F.raw.reg_K _, On.compl (F.on_K φ) d.symm⟩, rfl⟩)
      fun _ => ⟨G.K (adj φ), ⟨G.raw.reg_K _, On.compl (G.on_K _) d⟩, (D_symm d o).symm⟩)
  simpa [inf_assoc] using! this

theorem leading (p : Profile χ) (c : Continuous χ) (o : OpenProfile ψ) (l : ∀ σ ∈ tsupport χ, χ σ < ψ σ) :
    ∀ᶠ α in thin, ∀ t s φ₁ φ₂, Profile φ₁ → Profile φ₂ →
      F.D G (shift t ψ) ⊓ F.K φ₁ ⊓ G.K φ₂ ≤ F.K (φ₁ + shift s α) ⊔ G.K (φ₂ + shift s (adj (shift t χ))) := by
  obtain ⟨δ, e, h⟩ := Rules.Factor.leading_shift Q.curve.square (χ := χ ∘ posFlow.out) (ψ := ψ ∘ posFlow.out) ⟨p.raw, c.comp posFlow.continuous_out, fun _ => l _⟩ o.raw
  refine (eventually_thin e).mono fun α a t s φ₁ φ₂ p₁ p₂ => ?_
  simpa only [one_mul, ← shift_comp_out, ← adj_comp_out] using! h (F := F.raw) (G := G.raw) d (posFlow.of t) (a.raw.shift (posFlow.of s)) p₁.raw p₂.raw

end Factor
end RankTwoForms.Square
