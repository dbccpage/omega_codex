import Gln.Motives.AbelianVarieties.Model.Tables.Curve
import Gln.Motives.AbelianVarieties.Model.Tables.Local
import Gln.Motives.AbelianVarieties.Model.Tables.JetSlopes
import Gln.Motives.AbelianVarieties.Model.Tables.DiscriminantBoundCost
open scoped FiniteCoverTheory.Flags

noncomputable section
namespace ShtukaTheory.ModelOverPrimes
open GaussianFoundations (Lin Sheaves Places Flow)

theorem Tied.hasTables {L : Lin} [GaussianFoundations.World L] [Sheaves L] [Places L] {Zn : Zones L} {Z : Flow} {c : GaussianFoundations.Curve L Z} {γ : Z →ₜ* GalQ}
    (h : Tied Zn c γ) : HasTables Zn := by
  have := h.arith
  obtain ⟨C, hC⟩ := h.cost_exists_stripEnergyBound
  refine ⟨C, fun K A good => ?_⟩
  obtain ⟨cost, c0, le, cheap⟩ := hC K
  have := K.H.toSubgroup.quotient_finite_of_isOpen K.H.isOpen
  let _ := Fintype.ofFinite (GalQ ⧸ K.H.toSubgroup)
  have onto := QuotientGroup.mk'_surjective K.H.toSubgroup
  have ker (g) : QuotientGroup.mk' K.H.toSubgroup g = 1 ↔ g ∈ K.H := QuotientGroup.eq_one_iff g
  obtain ⟨D⟩ := h.exists_deck K good onto ker
  have k := cheap _ _ A D ker
  refine ⟨_, inferInstance, inferInstance, _, cost, D.table, onto, ker, c0, le,
    ⟨fun _ _ _ => GaussianFoundations.Flag.eheight_eq_zero.2 (AbelianMotives.Cloth.neutral_fil ..), fun _ a b => AbelianMotives.Cloth.rk_fil ⟨a, b⟩,
      fun _ _ l _ => AbelianMotives.Cloth.fil_mono _ l, k.bundle_table_ker, D.ker_anti, fun _ => D.len_ker, fun ok _ => k.ht_ker ok,
      fun _ _ => D.ht_curve .., D.curve_anti, D.len_curve, k.gentle c0⟩, ?_⟩
  filter_upwards [D.ae_cross, D.ae_vanish, D.ae_unit, D.ae_onto, D.ae_curve_vanish] with ω cross vanish unit split curve
  refine ⟨fun {q _ _ _ _} m e f pos cov l => ?_, fun m e f pos cov l l' => cross _ _ _ _ _ _ m e f pos cov (le_trans ?_ l) l',
    vanish _ _ _ _ _, fun _ => unit _ _ _ _ _, split _ _ _ _ _ _, curve _ _ _ _ _⟩
  · rw [D.ker_eq _ q, D.ker_eq _ q]
    exact cross _ _ _ _ _ _ m e f pos cov l le_rfl
  · have := (mul_pos_iff_of_pos_right (Real.exp_pos _)).1 (pos.trans_le cov.depth)
    linarith

end ShtukaTheory.ModelOverPrimes
