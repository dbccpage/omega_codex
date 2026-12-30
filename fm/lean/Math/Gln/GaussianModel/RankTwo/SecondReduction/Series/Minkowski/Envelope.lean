import Gln.GaussianModel.RankTwo.SecondReduction.Series.Minkowski.BoundedPoles
import Gln.GaussianModel.MaassForms.Reduction.ValuationRanks.ElementaryDivisors

noncomputable section
namespace RankTwoForms.Integers
open GaussianFoundations GaussianFoundations.Galois GaussianFoundations.Sheaf GaussianFoundations.Places GaussianFoundations.Motives Maass Lin.Sub Minkowski
open Maass.Reduction.ValuationRanks.Valuations (ord le_of_ae_near)

variable {L : Lin} [World L] {ι κ : Type} [Finite ι] [Finite κ] {R : L.Sub (κ ⊕ ι)} {C X : L.Sub κ} {U : L.Sub ι} {V P : L.Div}

def Away [Sheaves L] [Places L] (V : L.Div) (v : L.Place) : Prop := image v (ideal V) = ⊤

@[simp] theorem away_zero [Sheaves L] [Places L] (v : L.Place) : Away 0 v := by simp [Away]

theorem Away.of_ord [Sheaves L] [Places L] {v : L.Place} {x : ℝ} (d : V ⊓ P = 0) (o : 0 < ord P v) (n : 0 ≤ x) : Away (x • V) v := by
  have p : 0 ≤ V := d ▸ inf_le_left
  suffices s : share (ideal (x • V)) v ≤ 0 from eq_of_le_of_rk_le le_top (by simpa [share] using s)
  refine le_of_ae_near (g := fun _ => 0) ((continuous_ordAt P).continuousAt.eventually_ne (ENNReal.toReal_pos_iff.1 o).1.ne') ?_ (continuous_share _) continuous_const
  filter_upwards [ae_tail_zero (ideal (x • V))] with w e z
  have := ordAt_inf p (d ▸ inf_le_right : 0 ≤ P) w
  rw [d, (HasOrder.zero w).ordAt, eq_comm] at this
  simp [← e, tail, law_ideal_eq (smul_div_nonneg n p), ordAt_smul p n, show ordAt V w = 0 by simpa [z] using this]

namespace Between
variable {A B : L.Div} (h : Between A B R C U) (p : 0 ≤ A) [Sheaves L]
include h p

theorem ideal_smul_le : ideal A • sheaf C ≤ (sheaf R).map .fst := by
  have r := h.mor.bdl; have c := h.bundle_of_boundedPoles
  have e := height_inf_ideals (V := Sum.elim (fun _ => A) 0) (by simpa using fun _ => p) r
  rw [show (fun i : κ ⊕ ι => -Sum.elim (fun _ => A) 0 i) = fun i => Sum.elim (0 : κ → L.Div) (fun _ => A) i + -A by ext1 (_ | _) <;> simp, deg_add_const,
    h.deg_left, rk_graphIso h.iso, _root_.map_neg] at e
  refine (Sheaf.eq_of_le (F := (sheaf R ⊓ ideals (Sum.elim (fun _ => A) 0)).map .fst) ?_ (by simp [r, c, h.iso.source]) ?_).ge.trans (map_mono _ inf_le_left)
  · rw [smul_sheaf (by simp)]
    exact le_inf (le_sheaf c (by simp [r, h.iso.source])) (map_le_iff.2 fun _ m => mem_comap.2 (mem_pow.2 fun i => by simpa using mem_ideals.1 m.2 (.inl i)))
  · rw [height_ideal_smul p, sat_sheaf c, height_sheaf c]; exact (height_map_le ..).trans (by linarith)

theorem keeps_val [Places L] {v : L.Place} (s : Away A v) : Reduction.Keeps (val v) .fst R := by
  rw [Away] at s
  simpa [Reduction.Keeps, image_smul v (show Sheaf.Apart (ideal A) (sheaf C) by simp), s, h.bundle_of_boundedPoles, h.mor.bdl, h.iso.source]
    using rk_mono ((image v).mono (h.ideal_smul_le p))

end Between

namespace Envelope
variable (h : Envelope V R C U)
include h

theorem between : Between V 0 R C U := envelope_iff.1 h

theorem restrict (b : Bdl X) (l : X ≤ C) : Envelope V (X.comap .fst ⊓ R) X (R.relImage X) := envelope_iff.2 (h.between.restrict b l)

theorem ht_le (p : 0 ≤ V) : ht R ≤ ht C + ddeg V * rk C := by
  have := deg_mono (D := Sum.elim (fun _ => 0) fun _ => V) (D' := fun _ => V) (by simpa using fun _ => p) R
  rw [h.pole, deg_const, rk_graphIso h.toGraphIso] at this; linarith

theorem ht_relImage_le (p : 0 ≤ V) (b : Bdl X) (l : X ≤ C) : ht (R.relImage X) ≤ ht X + ddeg V * rk X :=
  (h.restrict b l).ht_eq ▸ (h.restrict b l).ht_le p

protected theorem perm (g) : Envelope V (perm g R) (perm g C) (perm g U) :=
  ⟨by simpa using h.hom (perm g).toHom, by simpa using h.bdl, by rw [deg_perm _ _ h.bdl, ht_perm _ h.between.bundle_of_boundedPoles, h.pole],
    by rw [ht_perm _ h.bdl, ht_perm _ h.between.symm.bundle_of_boundedPoles, h.ht_eq]⟩

variable [Sheaves L]

theorem map_sheaf : (sheaf R).map .snd = sheaf U :=
  Sheaf.eq_of_le (le_sheaf h.between.symm.bundle_of_boundedPoles (by simp [h.bdl, h.target])) (by simp [h.bdl, h.target, sat_sheaf_le])
    ((height_map_le ..).trans (by simp [h.bdl, h.between.symm.bundle_of_boundedPoles, h.ht_eq]))

theorem graphIso_val [Places L] {v : L.Place} (s : Away V v) (p : 0 ≤ V) : GraphIso (val v R) ⊥ (val v C) ⊥ (val v U) := by
  have a := h.between.keeps_val p s
  have b : Reduction.Keeps (val v) .snd R := by
    have := congrArg (image v ·) h.map_sheaf
    simp only [image_map, image_sheaf, h.bdl, h.between.symm.bundle_of_boundedPoles] at this; simp [Reduction.Keeps, this, h.target]
  refine ⟨by rw [← a.map_eq, h.source], by simp [← b.comap_inl, h.kernel], by rw [← b.map_eq, h.target], ?_⟩
  simpa [← a.map_eq, h.source, rk_graphIso h.toGraphIso] using rk_map_fst_add (val v R)

end Envelope
end RankTwoForms.Integers
