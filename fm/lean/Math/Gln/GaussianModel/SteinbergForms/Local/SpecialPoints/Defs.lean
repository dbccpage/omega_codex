import Gln.GaussianModel.SteinbergForms.Local.ThetaSections.Existence

noncomputable section

namespace SteinbergForms.Local
open Maass Filter Topology

variable [SteinbergRankThree.Datum]

def Sections.comap {σ : Scale} {n : ℕ} {H Δ A A' : Type} [Group H] [TopologicalSpace H] [Group Δ] {toH : Δ →* H} {mat : Δ →* GL (Fin n) ℚ_[ℓ]}
    (𝒮 : Sections σ A toH mat) (e : A' → A) : Sections σ A' toH mat :=
  { 𝒮 with
    fn g w k a := 𝒮.fn g w k (e a)
    isSystem g w k a := 𝒮.isSystem g w k (e a)
    cong_div ε p := (𝒮.cong_div ε p).imp fun _ h => ⟨h.1, fun s => h.2 (e <| s ·)⟩
    far g w k a := 𝒮.far g w k (e a) }

@[fun_prop] theorem continuous_contra {n : ℕ} : Continuous (contra (n := n) (K := ℚ_[ℓ])) :=
  Units.continuous_iff.2 ⟨Units.continuous_coe_inv.matrix_transpose, Units.continuous_val.matrix_transpose⟩

theorem det_contra {n : ℕ} (b : GL (Fin n) ℚ_[ℓ]) : (contra b).1.det = b.1.det⁻¹ := by simp [val_contra]

end SteinbergForms.Local

namespace SteinbergForms.Local
open Maass Filter Topology

variable [Datum] [SteinbergRankThree.Datum]

abbrev Address := {a : D // CM.PrimeTo ℓ a}

namespace Choice
variable (c : Choice) (h : (Full D)ˣ) (B : GL (Fin n) ℚ_[ℓ])

def tame (σ : Scale) : Sections σ Address c.𝔭.unitAddr (contra.comp c.𝔭.unitMat) := (c.sections σ).comap Subtype.val

def mat : (Full D)ˣ →* GL (Fin n) ℚ_[ℓ] := contra.comp c.𝔭.full.glAt

def ratio : (Full D)ˣ →* ℝ := modulus.comp c.away

def adele : GL (Fin n) ℚ_[ℓ] →* (Full D)ˣ := c.𝔭.full.gl.comp contra

@[fun_prop] theorem continuous_away : Continuous c.away := Units.continuous_map (Alg.continuous_map (Away.continuous_restrict _))

@[fun_prop] theorem continuous_mat : Continuous c.mat := by
  rw [mat, MonoidHom.coe_comp]; exact continuous_contra.comp c.𝔭.full.continuous_glAt

@[fun_prop] theorem continuous_ratio : Continuous c.ratio := by
  rw [ratio, MonoidHom.coe_comp]; exact continuous_modulus.comp c.continuous_away

@[fun_prop] theorem continuous_adele : Continuous c.adele := by
  rw [adele, MonoidHom.coe_comp]; exact c.𝔭.full.continuous_gl.comp continuous_contra

theorem ratio_pos : 0 < c.ratio h := by rw [ratio, MonoidHom.comp_apply]; exact modulus_pos _

theorem ratio_div : c.ratio h / ‖(c.mat h).1.det‖ = modulus h := by rw [c.𝔭.removed.modulus_eq h]; simp [ratio, mat, det_contra]; rfl

variable {h} in
theorem ratio_eq_one (m : h ∈ NormOneGroup D FullAdeleRing) : c.ratio h = 1 := G.modulus (NormOneGroup.map (FullAdeleRing.away _) ⟨h, m⟩)

variable {h} in
theorem adele_ext {h'} (a : c.away h = c.away h') (b : c.mat h = c.mat h') : h = h' :=
  c.𝔭.removed.units.injective (Prod.ext a (funext fun _ => show c.𝔭.full.glAt h = c.𝔭.full.glAt h' by simpa [mat] using congr(contra $b)))

@[simp] theorem mat_adele : c.mat (c.adele B) = B := by simp [mat, adele]

@[simp] theorem away_adele : c.away (c.adele B) = 1 := by
  obtain ⟨x, a, b⟩ := c.𝔭.removed.exists_full 0 fun _ => (contra B).1 - 1
  replace b : c.𝔭.full.mat x = _ := b ()
  ext1
  show Alg.map _ (1 + c.𝔭.full.single ((contra B).1 - 1)) = 1
  rw [← b, Split.single_mat, Algebra.smul_def]; simp [a]

@[simp] theorem ratio_adele : c.ratio (c.adele B) = 1 := by rw [ratio, MonoidHom.comp_apply, away_adele, map_one]

@[simp] theorem modulus_adele : modulus (c.adele B) = ‖B.1.det‖⁻¹ := by simp [← c.ratio_div]

@[simp] theorem away_unitOf (δ) : c.away (Alg.unitOf FullAdeleRing δ) = c.𝔭.unitAddr δ := congr($(c.𝔭.removed.units_unitOf δ).1)

@[simp] theorem mat_unitOf (δ) : c.mat (Alg.unitOf FullAdeleRing δ) = contra (c.𝔭.unitMat δ) := by simp [mat]

end Choice
end SteinbergForms.Local
