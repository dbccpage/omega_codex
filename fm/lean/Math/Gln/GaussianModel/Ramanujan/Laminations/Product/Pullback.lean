import Gln.GaussianModel.Ramanujan.Laminations.Defs
import Gln.GaussianModel.Ramanujan.Laminations.Germs.Pullback

noncomputable section

namespace RamanujanBound.Variety.Covering

open TensorProduct

variable {k : Type} [Field k] {X Y : Variety k} {Γ Δ : Type} [Group Γ] [Group Δ] {C : X.Covering Γ}

namespace Arrow

variable {D : Y.Covering Δ} (f : D.Arrow C) [l : f.Linear] {V V' R : Type} [AddCommGroup V] [Module k V] [AddCommGroup V'] [Module k V'] [Ring R]
  [Algebra k R]

def back : C.Germs (X.A ⊗[k] V) →ₗ[k] D.Germs (Y.A ⊗[k] V) where
  toFun := f.pull (f.const V)
  map_add' := map_add _
  map_smul' a φ := by rw [← algebraMap_smul X.A a φ, LinearMap.map_smulₛₗ, l.commutes]; exact algebraMap_smul Y.A a _

theorem back_toGerms (a : X.A) (v : V) : f.back (C.toGerms (a ⊗ₜ v)) = D.toGerms (f.ring a ⊗ₜ v) := f.pull_toGerms _ _

theorem back_mem {φ g} (h : φ ∈ C.formal (X.const V) g) : f.back φ ∈ D.formal (Y.const V) (f.deg g) :=
  f.pull_mem (M := X.const V) (M' := Y.const V) f.const_mem h

theorem shift_back (δ) (φ : C.Germs (X.A ⊗[k] V)) : D.shift δ (f.back φ) = f.back (C.shift (f.group δ) φ) := f.shift_pull _ δ φ

theorem back_mul (φ ψ : C.Germs (X.A ⊗[k] R)) : f.back (φ * ψ) = f.back φ * f.back ψ := f.pull_mul _ f.const_mul φ ψ

theorem back_mapGerms (u : V →ₗ[k] V') (φ) : f.back (C.mapGerms (u.baseChange X.A) φ) = D.mapGerms (u.baseChange Y.A) (f.back φ) :=
  f.pull_mapGerms _ _ (f.baseChange_const u) φ

theorem back_bind (σ : V →ₗ[k] C.Germs (X.A ⊗[k] V')) (φ) :
    f.back (C.bind (σ.liftBaseChange X.A) φ) = D.bind ((f.back ∘ₗ σ).liftBaseChange Y.A) (f.back φ) := by
  refine f.pull_bind _ _ (fun m => ?_) φ
  induction m with
  | tmul a v => exact (LinearMap.map_smulₛₗ (f.pull (f.const V')) a (σ v)).symm
  | add _ _ a b => simp only [map_add, a, b]

end Arrow

variable {Ω : Type} [MeasurableSpace Ω] {𝒞 : Colours Ω} [MulAction Γ Ω] [𝒞.Invariant Γ] {K : Type} [Field K] {p : ℕ} {C' : Y.Covering Γ}
  (f : C'.Arrow C) [f.Linear] (h : ∀ γ, f.group γ = γ) {c : X.Form} {ι : k →+* K} {D : LenCat K} {F : Fld p}

abbrev Coordinates.back (E : C.Coordinates 𝒞) : C'.Coordinates 𝒞 where
  U := E.U
  deg := f.deg E.deg
  e B := f.back (E.e B)
  e_mem B := f.back_mem (E.e_mem B)
  e_sup d := by rw [E.e_sup d, map_add]
  e_shift γ B := by rw [f.shift_back, h, E.e_shift]

def Coordinates.Symbols.back {E : C.Coordinates 𝒞} (S : E.Symbols c ι D F) : (E.back f h).Symbols (f.form c) ι D F where
  toRandomOps := S.toRandomOps
  σ := f.back ∘ₗ S.σ
  σ_mem u := by have := f.back_mem (S.σ_mem u); rwa [map_sub] at this
  σ_shift γ u := by rw [LinearMap.comp_apply, f.shift_back, h, S.σ_shift, f.back_mapGerms]
  σ_e B := (f.back_bind S.σ (E.e B)).symm.trans (by rw [S.σ_e, f.back_toGerms]; rfl)

def Label.back (L : C.Label 𝒞 c ι D F) : C'.Label 𝒞 (f.form c) ι D F :=
  { L with
    frame := f.back L.frame
    coord := f.back L.coord
    deg := f.deg L.deg
    frame_mem := f.back_mem L.frame_mem
    coord_mem := by have := f.back_mem L.coord_mem; rwa [map_sub] at this
    frame_shift γ := by rw [f.shift_back, h, L.frame_shift, f.back_mul, f.back_toGerms, map_one]
    coord_shift γ := by rw [f.shift_back, h, L.coord_shift, f.back_mul, f.back_toGerms, map_one]
    frame_coord := by rw [← f.back_mul, L.frame_coord, f.back_toGerms]; rfl
    coord_frame := by rw [← f.back_mul, L.coord_frame, f.back_toGerms]; rfl }

def Lamination.back (L : C.Lamination 𝒞 F) (d : ∀ s : X.Form, s.val ∉ X.torsion X.A → f.ring s.val ∉ Y.torsion Y.A) : C'.Lamination 𝒞 F where
  toCoordinates := L.toCoordinates.back f h
  c := f.form L.c
  c' := f.form L.c'
  frameDeg := f.deg L.frameDeg
  c_ne := d _ L.c_ne
  c'_ne := d _ L.c'_ne
  symbols ι D o := (L.symbols ι D o).map (·.back f h)
  label ι D o := let ⟨M, e⟩ := L.label ι D o; ⟨M.back f h, congrArg f.deg e⟩

end RamanujanBound.Variety.Covering
