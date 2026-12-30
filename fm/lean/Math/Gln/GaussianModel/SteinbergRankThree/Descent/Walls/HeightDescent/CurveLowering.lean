import Gln.GaussianModel.SteinbergRankThree.Descent.Walls.HeightDescent.IncrementTransfer
import Gln.GaussianModel.RankTwo.HybridCorrelationCriterion.Degenerations.InductiveStep

noncomputable section
namespace SteinbergRankThree.Descent.Steps
open GaussianFoundations GaussianFoundations.Galois Maass RankTwoForms RankTwoForms.Surf RankTwoForms.Hybrid RankTwoForms.Hybrid.Multi
variable {A₀ P B C : Multi} {n : ℕ} (T : Links A₀ n) {g : A₀.Hom C} {g' : A₀.Hom P}

abbrev along (g : A₀.Hom C) (α : ∀ j : Fin n, (C.S j).SystemClass₂) (X : ℕ → Sys (MultiSurfaceFunctions n (C.upow T.𝒰).k)) : ℝ := T.curve g α ⟨_, Multi.id _, X⟩

theorem id_sys (X : Sys (MultiSurfaceFunctions n C.k)) : (Multi.id C).sys X = X := by obtain ⟨N, A, rfl⟩ := X.exists_rep; simp

theorem id_cl (j α) : (Multi.id C).cl j α = α := Fibre.cl_refl ..

variable [NeZero n]

theorem lowers_shadow {α α'} (𝓛) (i : C.Hom B) (p : P.Hom B) (c : i.comp g = p.comp g') (m : T.curve g α ∈ curves _ T.u n) (m' : T.curve g' α' ∈ curves _ T.u n)
    (a : ∀ j : Fin n, i.cl j (α j) = p.cl j (α' j)) : Lowers T.u 𝓛 (g.upow T.𝒰) (g'.upow T.𝒰) (along T g α) (along T g' α') := by
  have e := congrArg (·.emb) ((i.homUltrapower_comp g T.𝒰).trans (c ▸ (p.homUltrapower_comp g' T.𝒰).symm))
  have h := Lowers.of_rises (𝓛 := 𝓛) (f := g.upow _) (f' := g'.upow _) (i := i.upow T.𝒰) (i' := Multi.id _) (p := p.upow _) (p' := Multi.id _) T.top m'
    fun _ => exists_shadow e _
  simp only [id_sys] at h
  exact h.mono fun _ x => (T.curve_agree c (fun j => .of_eq (a j)) x.rational).ge.trans (curve_map (A := _) m (Multi.id _) (i.upow _) x.rational).le

theorem lowers_gain {α α₁ α₂} {t : ℝ} (𝓛) (p : P.Hom C) (j : Fin n) (γ) (m : T.curve g' α ∈ curves _ T.u n) (pos : 0 ≤ t)
    (h : ∀ R : Set Site, R.Countable → R.Infinite → ∃ δ : Deg g.emb g'.emb R, δ.Rises (.id _) (.id _) p.emb (.id _) ∧ Gains (C.S j) (P.S j) δ γ)
    (other : ∀ i ≠ j, α₁ i = p.cl i (α i) ∧ α₂ i = α i) (a : α₁ j = p.cl j (α j) + t • γ) (b : α₂ j = α j + t • (1, 0)) :
    Lowers T.u 𝓛 (g.upow T.𝒰) (g'.upow T.𝒰) (along T (p.comp g') α₁) (along T g' α₂) := by
  intro R c i
  obtain ⟨δ, rises, gains⟩ := h R c i
  refine ⟨δ.upow T.𝒰, fun {J _ L X W} _ x => ?_⟩
  have k := x.takes (f' := g'.upow T.𝒰) (δ.upow T.𝒰)
  have one := Deg.Rises.curve_le (f := g.upow T.𝒰) (f' := g'.upow T.𝒰) (δ := δ.upow T.𝒰) (i := Multi.id _) (i' := Multi.id _) (p := p.upow T.𝒰) (p' := Multi.id _)
    (by simpa only [SitedFieldEmbedding.upow, SitedFieldEmbedding.uprod_id] using! rises.upow T.𝒰) T.top k x.rational m
  have two := Gains.fibre_le (f := g.upow T.𝒰) (f' := g'.upow T.𝒰) (j := j) (α := (C.diag T.𝒰).cl j γ) (gains.upow (f := g.ground j) (f' := g'.ground j) T.𝒰) T.pos T.top k x.rational
  simp only [id_sys] at one
  generalize X.twisted L _ = Y at one two ⊢
  generalize Sheaf.twisted _ L _ = Y' at one two ⊢
  rw [← sub_nonpos] at one ⊢
  refine le_trans ?_ one
  simp only [T.curve_apply, Multi.Hom.homUltrapower_comp, add_sub_add_comm, ← Finset.sum_sub_distrib]
  refine add_le_add le_rfl (Finset.sum_le_sum fun i _ => ?_)
  rw [id_cl (C := C.upow T.𝒰), id_cl (C := P.upow T.𝒰), id_cl (C := P.upow T.𝒰), p.ultrapower_cl_diag_cl]
  obtain rfl | ne := eq_or_ne i j
  swap; rw [(other i ne).1, (other i ne).2]
  have e : (P.diag T.𝒰).cl i (1, 0) = (1, 0) := Prod.ext rfl (map_zero (IsChange.prim _))
  simp only [a, b, map_add, map_smul, e, dot_add_left, dot_smul_left]
  linear_combination mul_le_mul_of_nonneg_left two (mul_nonneg (T.nonneg i) pos)

end SteinbergRankThree.Descent.Steps
