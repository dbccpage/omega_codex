import Gln.GaussianModel.Ramanujan.Variety.Koszul.StableAnnihilator.Defs

namespace RamanujanBound.Stable

open CategoryTheory Abelian

variable {R : Type} [CommRing R] {a b c : R} {n : ℕ} {S : ShortComplex (ModuleCat.{0} R)}

def Kills (c : R) (n : ℕ) (M : ModuleCat.{0} R) : Prop := ∀ (N : ModuleCat.{0} R) (x : Ext.{0} M N (n + 1)), c • x = 0

theorem kills_projective (M : ModuleCat.{0} R) [Projective M] : Kills 1 n M := fun _ x => by
  rw [x.eq_zero_of_projective, smul_zero]

theorem Kills.right (hS : S.ShortExact) (h : Kills a n S.X₁) (h' : Kills b (n + 1) S.X₂) : Kills (a * b) (n + 1) S.X₃ := fun N x => by
  obtain ⟨y, hy⟩ := Ext.contravariant_sequence_exact₃ hS N (b • x) (by rw [Ext.comp_smul, h']) (add_comm 1 (n + 1))
  rw [mul_smul, ← hy, ← Ext.comp_smul, h, Ext.comp_zero]

theorem Kills.left (hS : S.ShortExact) (h : Kills a n S.X₂) (h' : Kills b (n + 1) S.X₃) : Kills (a * b) n S.X₁ := fun N x => by
  obtain ⟨y, hy⟩ := Ext.contravariant_sequence_exact₁ hS N (b • x) (add_comm 1 (n + 1)) (by rw [Ext.comp_smul, h'])
  rw [mul_smul, ← hy, ← Ext.comp_smul, h, Ext.comp_zero]

theorem kills_succ (hS : S.ShortExact) [Projective S.X₂] : Kills c (n + 1) S.X₃ ↔ Kills c n S.X₁ :=
  ⟨fun h => one_mul c ▸ (kills_projective _).left hS h, fun h => mul_one c ▸ h.right hS (kills_projective _)⟩

variable {M F : Type} [AddCommGroup M] [Module R M] [AddCommGroup F] [Module R F]

theorem kills_ker [Module.Projective R F] {p : F →ₗ[R] M} (hp : Function.Surjective p) :
    Kills c (n + 1) (.of R M) ↔ Kills c n (.of R (LinearMap.ker p)) :=
  kills_succ (LinearMap.shortExact_shortComplexKer hp)

theorem kills_of_stable (h : c ∈ stable R M) : Kills c n (.of R M) := fun N x => by
  obtain ⟨u, hu⟩ := h
  have : c • 𝟙 (ModuleCat.of R M) = ModuleCat.ofHom u ≫ ModuleCat.ofHom (Finsupp.linearCombination R id) :=
    ModuleCat.hom_ext (LinearMap.ext fun m => (hu m).symm)
  rw [← x.mk₀_id_comp, ← Ext.smul_comp, ← Ext.mk₀_smul, this, ← Ext.mk₀_comp_mk₀_assoc,
    Ext.eq_zero_of_projective (P := ModuleCat.of R (M →₀ R)) (Ext.comp _ x _), Ext.comp_zero]

theorem Kills.stable (h : Kills c 0 (.of R M)) : c ∈ stable R M := by
  have hS := LinearMap.shortExact_shortComplexKer (Finsupp.linearCombination_id_surjective R M)
  obtain ⟨y, hy⟩ := Ext.covariant_sequence_exact₃ (ModuleCat.of R M) hS (Ext.mk₀ (c • 𝟙 _)) (zero_add 1)
    (by rw [Ext.mk₀_smul, Ext.smul_comp]; exact h _ _)
  obtain ⟨u, rfl⟩ := (Ext.mk₀_bijective _ _).2 y
  rw [Ext.mk₀_comp_mk₀] at hy
  exact ⟨u.hom, fun m => congr($((Ext.mk₀_bijective _ _).1 hy) m)⟩

end RamanujanBound.Stable
