import Gln.GaussianModel.MaassForms.RichFields.Cancellation
import Gln.GaussianModel.MaassForms.RichFields.Point

noncomputable section
namespace Maass.Cancel
open GaussianFoundations GaussianFoundations.Galois Lin.Sub
variable {Ω Ω' : Lin} [Tensor Ω] [Tensor Ω'] {κ : Type} [Finite κ] {S T : Set Site} {E' E G' G : Ω.Sub Unit} {X : Ω.Sub κ} {k F : SubField Ω}
  (c : Cancel S E' E)

section
variable (σ : PartialFieldEmb k Ω') (h : c.In k.toClass) (e' : k E') (e : k E)

def pmap : Cancel S (σ E') (σ E) := c.transport σ.toPHom 1 h e' e (fun x o => by simpa using σ.toPPoint.on x o) (by simp) rfl rfl

@[simp] theorem pmap_new : (c.pmap σ h e' e).new = c.new := Set.image_id _
theorem pmap_down (x : k X) : σ (c.down X) = (c.pmap σ h e' e).down (σ X) := (c.transport_down σ.toPHom _ _ _ _ _ _ _ _ x).symm

variable {σ}

theorem point_down {y : PPoint F Ω'} (ext : y.Extends σ) (x : F X) (o : On c.newᶜ X) (lo : E'.pow κ ≤ X) (hi : X ≤ E.pow κ) :
    y (c.down X) = (c.pmap σ h e' e).down (y X) := by
  have m : k.HasMap c.ψ := h.1
  have lo' : (σ E').pow κ ≤ y X := by rw [← ext.eq e', ← y.map_pow (ext.le e')]; exact y.mono (F.pow (ext.le e')) x lo
  have hi' : y X ≤ (σ E).pow κ := by rw [← ext.eq e, ← y.map_pow (ext.le e)]; exact y.mono x (F.pow (ext.le e)) hi
  apply eq_of_le_of_rk_le
  · have := ext.preimage_le (h.along (κ := κ)) (F.left x)
    rw [along, σ.onMap_comp m.right (.ofMat _), σ.onMap_right m, σ.onMap_ofMat, y.map_left x] at this
    rwa [down, down, sup_eq_left.2 lo, sup_eq_left.2 lo']
  · rw [y.rk_eq ((h.mono (P' := F.toClass) ext.le).down (ext.le e') x), c.rk_down_of_le o lo hi,
      rk_down_of_le _ (by simpa using y.on x o) lo' hi', y.rk_eq x, σ.rk_eq e, σ.rk_eq e']

include h e' e in
theorem fixes_down {y : PPoint F Ω} (fix : y.Fixes k) (x : F X) (o : On c.newᶜ X) (lo : E'.pow κ ≤ X) (hi : X ≤ E.pow κ) :
    y (c.down X) = c.down (y X) := by
  rw [c.point_down h e' e fix.extends x o lo hi]; ext; simp only [mem_down]
  rw [show (c.pmap ((SitedFieldEmbedding.id Ω).toPartialFieldEmb k) h e' e).ψ = c.ψ from PHom.onMap_eq_self _ h.1 rfl]; rfl

end

theorem excess_down_twice_eq_div_mul (d : Cancel T G' G) (h : Disjoint (S ∪ c.new) (T ∪ d.new)) {Y : Ω.Sub κ} (x : On c.newᶜ X) (x' : On d.newᶜ X)
    (y : On c.newᶜ Y) (y' : On d.newᶜ Y) (l : Y ≤ G.pow κ) : exc (c.down (d.down X)) (c.down (d.down Y)) =
      exc ((X ⊔ G'.pow κ) ⊓ E.pow κ ⊓ G.pow κ) (Y ⊔ E'.pow κ ⊔ G'.pow κ) / ((rk E - rk E') * (rk G - rk G')) := by
  have e : On (T ∪ d.new)ᶜ E := On.compl (On.inl c.on_top) h.symm
  have e' : On (T ∪ d.new)ᶜ E' := On.compl (On.inl c.on_bot) h.symm
  have : On d.newᶜ E := On.mono e (by simp)
  have : On d.newᶜ E' := On.mono e' (by simp)
  have := d.off_new d.on_bot
  have s := Set.union_subset_iff.1 (Set.disjoint_union_left.1 h).2.subset_compl_left
  rw [c.excess_down (d.on_down_of_subset x s.1 s.2) (d.on_down_of_subset y s.1 s.2), ← d.down_sup_off y' ((On _).pow e') l, ← d.down_sup_kernel X,
    ← d.down_inf_off ((On _).pow e) le_sup_right, d.excess_down (by in_class) (by in_class), div_div, mul_comm]

end Maass.Cancel
