import Gln.GaussianModel.RankTwo.Planes.Words.Diagonal

noncomputable section
namespace RankTwoForms.Planes.Letters
open GaussianFoundations GaussianFoundations.Flag GaussianFoundations.Nullstellensatz Lin.Sub Diagonal
variable {L : Lin} [World L] {T : Type} [Fintype T] [Nonempty T] {S J : Set Site}

namespace IsShade
open scoped BigOperators
variable {K : Lin} [Ranked K] {P : K.Sub Unit → Prop} {I : K.Sub T} {β γ : T → GaussianFoundations.Flag (K.Sub Unit)}

theorem exists_of_closed [Complete K] (p : IsLat P) (c : IsClosed {X | P X}) (I : K.Sub T) : ∃ β, IsShade P I β := by
  have m := supermodular_meanOn (Nullstellensatz.Shadow.lawSupportedIn_ind I)
  obtain ⟨y, h⟩ := m.exists_shadow (isLat_of p) (closed_of c)
  obtain ⟨β, rfl⟩ : ∃ β, glue β = y := ⟨fun t => y.map (entryMap t), GaussianFoundations.Flag.ext fun r => (of_iff.1 (h.mem r)).2⟩
  refine ⟨β, fun t r => by simpa [glue_apply] using (of_iff.1 (h.mem r)).1 t, fun t => map_glue β t ▸ (h.lawSupportedIn_of_supermodular (isLat_of p) m).map _,
    fun z => ?_, fun r => ?_⟩ <;> rw [sols, Fintype.expect_eq_sum_div_card, ← meanOn_glue, ← meanOn_ind]
  · grw [h.le ⟨_, z, rfl⟩]
  · rw [← glue_apply, h.eq]

variable (h : IsShade P I β)
include h

theorem isShadow : IsShadow (IsDiagonalOf P) (ind I).meanOn (glue β) := by
  have e (r) : (ind I).meanOn (glue β r) = (glue β).meanOn (glue β r) := by
    simpa [sols, Fintype.expect_eq_sum_div_card, glue_apply, meanOn_glue] using h.eq r
  refine ⟨fun r => ⟨_, (h.mem · r), rfl⟩, ?_, e, ?_⟩
  · rintro _ ⟨Z, z, rfl⟩
    simpa [sols, Fintype.expect_eq_sum_div_card, meanOn_glue, div_le_div_iff_of_pos_right, Fintype.card_pos] using h.le z
  · simpa [glue_apply, (lawSupportedIn_Icc_iff.1 (h.lawSupportedIn₃ _)).1, top_eq] using (e 0).symm

theorem mean : 𝔼 t, (β t).mean = rk I / Fintype.card T := by
  have := meanOn_glue β fun _ => ⊤
  simp only [top_eq, meanOn_top, h.isShadow.mean, mean_ind] at this
  rw [this, Fintype.expect_eq_sum_div_card]

theorem max (r) {Z : T → K.Sub Unit} (z : ∀ t, P (Z t)) : sols I Z - r * 𝔼 t, rk (Z t) ≤ sols I (β · r) - r * 𝔼 t, rk (β t r) := by
  simp only [sols, Fintype.expect_eq_sum_div_card, ← mul_div_assoc, ← sub_div, ← Diagonal.rk_eq, ← meanOn_ind]
  grw [h.isShadow.max r ⟨Z, z, rfl⟩, glue_apply]

theorem unique (k : IsShade P I γ) : β = γ := funext fun t => by rw [← map_glue β, h.isShadow.unique k.isShadow, map_glue]

end IsShade

theorem Word.isShade (x : Word L T S J) : IsShade (On S ·) x.sub x.flag :=
  Classical.epsilon_spec (IsShade.exists_of_closed (isLat_class _) (On.closed S _) _)

theorem Word.isShade_off (x : Word L T S J) (c : S.Countable ∧ J.Countable) (d : Disjoint S J) : IsShade (On Jᶜ ·) x.sub x.flag := by
  obtain ⟨β, h⟩ := IsShade.exists_of_closed (isLat_class _) (On.closed Jᶜ _) x.sub
  have m {g : Equiv.Perm Site} (f : ∀ s ∈ S ∪ J, g s = s) {Y : L.Sub T} : IsDiagonalOf (On Jᶜ ·) Y → IsDiagonalOf (On Jᶜ ·) (perm g Y) := by
    rintro ⟨X, o, rfl⟩
    refine ⟨_, fun t => on_perm.2 (On.mono (o t) fun s n k => n ?_), (emb_eq ..).symm⟩
    rwa [← g.injective (f _ (.inr k))]
  have o (r) : On (S ∪ J) (glue β r) := (on_iff (c.1.union c.2)).2 fun g f =>
    DFunLike.congr_fun ((h.isShadow.map (Map.isEmb_ofEmb (perm g))
      (fun Y => ⟨fun y => ⟨_, m (fun s k => Equiv.Perm.inv_eq_iff_eq.2 (f s k).symm) y, perm_perm_inv g Y⟩, fun ⟨_, y, e⟩ => e ▸ m f y⟩)
      (Nullstellensatz.Shadow.meanOn_perm ((isLat_class _).ind x.on) f)).unique h.isShadow) r
  have o (t r) : On (S ∪ J) (β t r) := by rw [← entry_diag (X := (β · r))]; exact Class.map _ (o r)
  rwa [x.isShade.unique ⟨fun t r => On.mono (On.inter (h.mem t r) (o t r)) (by grind), h.lawSupportedIn₃,
    fun z => h.le fun t => On.mono (z t) d.subset_compl_right, h.eq⟩]

end RankTwoForms.Planes.Letters
