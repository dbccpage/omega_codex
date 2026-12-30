import Gln.GaussianModel.SteinbergForms.FilledFibre.FibreMap.EmbeddingPoints
import Gln.GaussianModel.SteinbergForms.Variety.Frames

noncomputable section

namespace SteinbergForms
open GaussianFoundations GaussianFoundations.Galois Maass Filter Topology
open Matrix.SpecialLinearGroup (transvection transvection_coe)

variable {E Fn : Lin} [Tensor E] [Complete E] [Tensor Fn] [Complete Fn] {Φ : Type} [Group Φ] [TopologicalSpace Φ]

theorem Functions.Framed.eventually_moves {H : DimGroup} [T2Space H] {𝓕 : Functions H Φ E Fn} (𝓜 : 𝓕.Framed) :
    ∀ᶠ g in 𝓝 1, g ≠ 1 → ∃ X : Fn.Sub Unit, 𝓕.translate g X ≠ X := by
  filter_upwards [eventually_mem_nhds_iff.2 𝓜.S.nhd_mem] with g m ne
  obtain ⟨U, W, u, w, d⟩ := t2_separation_nhds ne
  obtain ⟨ψ, z, s⟩ := ((Cell.thin_ne_zero (G := H)).and (Cell.thin_support (inter_mem (inter_mem w 𝓜.S.nhd_mem)
    ((continuous_mul_const g).tendsto' 1 g (one_mul g) (inter_mem u m))))).exists
  have far {x a} (m : (x, a) ∈ ψ.about g) : x ∈ U ∩ 𝓜.S.nhd := by simpa using (s (Cell.mem_supp (Cell.mem_about.1 m))).2
  obtain ⟨T, f, -⟩ := 𝓜.S.exists_fits_off (ψ := ψ ⊔ ψ.about g) Set.countable_empty
    ((Cell.supp_subset_iff 𝓜.S.compact_nhd.isClosed).2 fun x a m => m.elim (fun m => (s (Cell.mem_supp m)).1.2) fun m => (far m).2) 0
  refine ⟨T.K 𝓜.v.pt ψ, fun e => ?_⟩
  have := 𝓜.S.excess_kernel_kernel f 𝓜.v.pt le_sup_left
  rw [T.K_sup, ← T.K_smul, ← 𝓜.translate_K g f.mem, e, Cell.area_sup fun φ a b p m =>
    (Set.disjoint_left.1 d (far (b m)).1 (s (Cell.mem_supp (a m))).1.1).elim] at this
  simp [T.unit_pos.ne', (Cell.area_pos.2 z).ne'] at this

theorem Functions.Framed.moves [Datum] [SteinbergRankThree.Datum] {𝓕 : Functions 𝔾c Φ E Fn} (𝓜 : 𝓕.Framed) (c : Local.Choice) :
    ∃ g, ∃ X : Fn.Sub Unit, 𝓕.translate (Filling.Map.toModel c (g, 1))⁻¹ X ≠ X := by
  obtain ⟨i, ne⟩ := exists_ne (0 : Fin n)
  let f (t : ℂ) : NormOneGroup D FullAdeleRing := NormOneGroup.real D ∅ (realAgree.symm fun _ => transvection ne t)
  have cont : Continuous f := G.continuous_real.comp (realAgree.symm.continuous.comp (continuous_pi fun _ => Continuous.subtype_mk (f := fun t : ℂ => 1 + Matrix.single i 0 t)
    (hp := fun t => (transvection ne t).2) <| continuous_matrix fun a b => by simp only [Matrix.add_apply, Matrix.single_apply]; split <;> fun_prop))
  have zero : f 0 = 1 := by simp [f, ← Pi.one_def]
  obtain ⟨t, h, z⟩ := (((((Full.isOpenQuotientMap_toGc.continuous.comp cont).tendsto' 0 1 (by simp [zero])).eventually 𝓜.eventually_moves).filter_mono
    (nhdsWithin_le_nhds (s := {0}ᶜ))).and self_mem_nhdsWithin).exists
  have one : (c.𝔭.removed.sl (f t)).2 = 1 := funext fun v => Matrix.SpecialLinearGroup.ext _ _ fun a b => by
    have := TotallyDisconnectedSpace.eq_of_continuous _ ((Filling.Ergodic.continuous_entry a b).comp ((continuous_apply v).comp ((map_continuous c.𝔭.removed.sl).comp cont).snd)) t 0
    simpa only [Function.comp_apply, zero, map_one] using! this
  have eq : c.lift ((c.𝔭.removed.sl (f t)).1, 1) = f t := c.𝔭.removed.sl.injective (by rw [c.sl_lift, Cover.Points.flip_inl]; exact Prod.ext rfl one.symm)
  refine ⟨(c.𝔭.removed.sl (f t)).1⁻¹, ?_⟩
  rw [← map_inv, Prod.inv_mk, inv_inv, inv_one, Filling.Map.toModel, MonoidHom.comp_apply, eq]
  refine h fun e => z ?_
  have place : NumberField.InfinitePlace F := Classical.arbitrary _
  have k := Subgroup.mem_center_iff.1 (G.toGc_eq_one.1 e).1 (Units.map (realMat (B := D') (S := lams)).toMonoidHom (G.real fun _ => transvection ne.symm 1).1)
  replace k : (G.realPart (G.real fun _ => transvection ne.symm 1) place).1 * (G.realPart (Full.toG (f t)) place).1 =
    (G.realPart (Full.toG (f t)) place).1 * (G.realPart (G.real fun _ => transvection ne.symm 1) place).1 := congr(($k).1 place)
  simpa [Full.realPart_toG, f, transvection_coe, mul_add, add_mul, ne, ne.symm] using congr($k i i)

end SteinbergForms
