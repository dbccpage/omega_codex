import Gln.Reciprocity.FontaineMazur.Extension.BaseChange.Filtration
import Gln.Reciprocity.FontaineMazur.Registers.Limit
import Gln.Reciprocity.FontaineMazur.Registers.Point

noncomputable section

open Filter Discrete CatZeroCone EuclideanCone
open scoped RealInnerProductSpace

namespace FontaineMazurTheory.Ground.Extension

open Registers

variable {Λ Λ' : DepthSpace} {φ : DepthHom Λ Λ'} {G : Ground Λ} {G' : Ground Λ'} (e : G.Extension G' φ)

class KeepsPerms [G.Perms] [G'.Perms] : Prop where
  perm : ∀ g, e.Carries (G.perm g) (G'.perm g)

class KeepsRegisters [Registers G] [Registers G'] : Prop extends e.KeepsPerms where
  filt_point : ∀ z, e.filt (point z) = point z

section

variable [G.Perms] [G'.Perms] [keeps : e.KeepsPerms]

@[simps] def permHom : G.PermHom G' :=
  ⟨e.sub, InfHomClass.map_inf e.sub, e.val_sub, e.degGE_sub, fun f S => (e.sub_rename S f).symm,
    fun g S => ((keeps.perm g).sub S).symm⟩

theorem filt_perm (g : LocalPerm) (x : RealFiltration G.Sub) : e.filt (g • x) = g • e.filt x := (keeps.perm g).filt x

theorem onSites_filt {x : RealFiltration G.Sub} (h : G.OnSites x) : G'.OnSites (e.filt x) := fun f => by
  simpa only [Function.comp_def, filt_perm, filt_rename] using (e.continuous_filt.tendsto _).comp (h f)

end

variable [Registers G]

theorem exists_keepsRegisters : ∃ _ : Registers G', e.KeepsRegisters := by
  obtain ⟨P, h⟩ := e.exists_perms inferInstance
  have keeps : e.KeepsPerms := ⟨h⟩
  let R := e.permHom.registers
  exact ⟨R, { perm := h, filt_point := fun _ => rfl }⟩

variable [Registers G'] [keeps : e.KeepsRegisters] {Ω A B : Type} [Finite Ω] [Nonempty Ω] [Finite A] [Nonempty A]
  [Finite B] [Nonempty B]

theorem isPoint_filt {P : Placement Ω} {x : RealFiltration G.Sub} (h : IsPoint P x) : IsPoint P (e.filt x) where
  onSites := e.onSites_filt h.onSites
  fixed g hg := by rw [← filt_perm, h.fixed g hg]
  mean_eq := by rw [e.mean_filt, h.mean_eq]
  splits := by simpa only [Splits, ← keeps.filt_point, e.inner_filt] using h.splits

protected def point (x : Point G Ω) : Point G' Ω := .mk _ (e.isPoint_filt x.isPoint)

variable (x y : Point G Ω)

@[simp] theorem point_filt : (e.point x).filt = e.filt x.filt := rfl

@[simp] theorem point_read (P : Placement Ω) : (e.point x).read P = e.filt (x.read P) := (e.filt_perm ..).symm

@[simp] theorem inner_point : ⟪e.point x, e.point y⟫ = ⟪x, y⟫ := e.inner_filt x.filt y.filt

@[simp] theorem dist_point : dist (e.point x) (e.point y) = dist x y := e.dist_filt x.filt y.filt

theorem isConeEmbedding_point : IsConeEmbedding (e.point (Ω := Ω)) := ⟨e.inner_point⟩

@[simp] theorem point_block (c : ℝ) : e.point (.block G Ω c) = .block G' Ω c := Point.ext (keeps.filt_point _)

theorem point_relabel (σ : A ≃ B) (x : Point G A) : e.point (.relabel σ x) = .relabel σ (e.point x) :=
  Point.ext_read fun _ => by simp only [point_read, Point.relabel_read]

theorem point_sum (x : Point G A) (y : Point G B) : e.point (.sum x y) = .sum (e.point x) (e.point y) :=
  Point.ext_read fun _ => by simp only [point_read, Point.sum_read, e.filt_coneAdd]

theorem filt_info {α : Type} (Z : SampleSpace → α) : e.filt (ModP.info _ Z) = ModP.info _ Z :=
  (ModP.map_condProj e.isConeEmbedding_filt e.filt_perm Z _).trans (congrArg _ (keeps.filt_point _))

@[simp] theorem point_info {α : Type} (Z : Ω → α) : e.point (Point.info G Z) = Point.info G' Z :=
  Point.ext (e.filt_info _)

end FontaineMazurTheory.Ground.Extension
