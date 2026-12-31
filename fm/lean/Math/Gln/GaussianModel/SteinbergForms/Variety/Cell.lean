import Gln.GaussianModel.SteinbergForms.Variety.GroundFields
import Gln.GaussianModel.SteinbergForms.Variety.Cell.Tiles

namespace SteinbergForms.Scaling
open Cell Filter Topology Function

variable {G : DimGroup} {ψ φ A B : Cell G} (τ : Scaling G)

@[simp] theorem area_app (ψ : Cell G) : (τ.app ψ).area = G.vol τ.scale * ψ.area :=
  (ψ.area_comap (τ.preserving.symm τ.aut.toHomeomorph.toMeasurableEquiv) _ _).trans (by rw [inv_inv])

@[simp] theorem peak_app (ψ : Cell G) : (τ.app ψ).peak = τ.scale * ψ.peak := (peak_comap ..).trans (by rw [div_inv_eq_mul, mul_comm])

theorem supp_app (ψ : Cell G) : (τ.app ψ).supp = τ.aut '' ψ.supp := (supp_comap ..).trans (τ.aut.toHomeomorph.image_eq_preimage_symm _).symm

theorem aut_mem_app {u a} : (τ.aut u, τ.scale * a) ∈ τ.app ψ ↔ (u, a) ∈ ψ := by simp [τ.scale_pos.isUnit.mul_div_cancel_left]

@[simp] theorem app_le_app : τ.app ψ ≤ τ.app φ ↔ ψ ≤ φ := ⟨fun l _ m => τ.aut_mem_app.1 (l (τ.aut_mem_app.2 m)), fun l _ m => l m⟩

theorem app_bijective : Bijective τ.app :=
  ⟨fun _ _ e => le_antisymm (τ.app_le_app.1 e.le) (τ.app_le_app.1 e.ge), fun ψ => ⟨ψ.comap τ.aut.toHomeomorph _ τ.scale_pos, Cell.ext fun u a =>
    show (τ.aut (τ.aut.symm u), a / τ.scale * τ.scale) ∈ ψ ↔ _ by simp [τ.scale_pos.isUnit.div_mul_cancel]⟩⟩

@[simp] theorem app_zero : τ.app 0 = 0 := rfl

theorem app_eq_scale (h : ∀ g, τ.aut g = g) (ψ : Cell G) : τ.app ψ = τ.scale • ψ := by
  ext u; rw [mem_app, ← h (τ.aut.symm u)]; simp [τ.scale_pos]

theorem app_sup (ψ φ : Cell G) : τ.app (ψ ⊔ φ) = τ.app ψ ⊔ τ.app φ := rfl

theorem app_inf (ψ φ : Cell G) : τ.app (ψ ⊓ φ) = τ.app ψ ⊓ τ.app φ := rfl

theorem app_scale (t : Width) (ψ : Cell G) : τ.app (t • ψ) = t • τ.app ψ := by ext; simp [div_right_comm _ t]

theorem app_smul (c : ℝ) (ψ : Cell G) : τ.app (c • ψ) = c • τ.app ψ := app_scale ..

theorem app_sub (ψ φ : Cell G) : τ.app (ψ - φ) = τ.app ψ - τ.app φ := by
  have e (ψ : Cell G) : τ.app ψ = τ.scale • ψ.comap τ.aut.symm.toHomeomorph 1 Width.pos_one := by
    ext; rw [mem_scale, Cell.mem_comap, mul_one, and_iff_right τ.scale_pos]; rfl
  rw [e, e, e, ← scale_sub τ.scale_pos]; congr 1; ext; simp [Cell.mem_sub]

theorem app_star (ψ : Cell G) : τ.app ψ.star = (τ.app ψ).star := by ext; simp

theorem inside_app (i : φ.Inside ψ) : (τ.app φ).Inside (τ.app ψ) := i.comap ..

theorem app_translate (g : G) (ψ : Cell G) : τ.app (g • ψ) = τ.aut g • τ.app ψ := by ext; simp

theorem app_about (g : G) (ψ : Cell G) : τ.app (ψ.about g) = (τ.app ψ).about (τ.aut g) := by ext; simp

@[simp] theorem margin_app : Margin (τ.app ψ) (τ.app A) (τ.app B) ↔ Margin ψ A B :=
  ⟨fun h _ _ _ _ p q => τ.aut_mem_app.1 (by simpa only [map_mul, mul_add] using h _ _ _ _ (τ.aut_mem_app.2 p) (τ.aut_mem_app.2 q)),
    fun h _ _ _ _ p q => by simpa [div_eq_mul_inv, add_mul] using h _ _ _ _ ((mem_app ..).1 p) ((mem_app ..).1 q)⟩

@[simp] theorem inGraphs_app : InGraphs (τ.app ψ) (τ.app A) (τ.app B) ↔ InGraphs ψ A B := by simp [inGraphs_iff_margin, ← app_star]

theorem tendsto_app_thin : Tendsto τ.app G.thin G.thin := tendsto_comap_thin (map_one τ.aut.symm) _ _

end SteinbergForms.Scaling
