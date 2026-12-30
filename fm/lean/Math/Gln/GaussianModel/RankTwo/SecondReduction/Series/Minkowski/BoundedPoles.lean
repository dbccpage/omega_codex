import Gln.GaussianModel.RankTwo.SecondReduction.Series.Minkowski.Defs
import Gln.GaussianModel.Foundations.Slopes.MorphismSlopes

noncomputable section
namespace RankTwoForms.Integers
open GaussianFoundations GaussianFoundations.Galois Maass Lin.Sub

variable {L : Lin} {ι κ μ : Type} [Finite ι] [Finite κ] [Finite μ] {R : L.Sub (ι ⊕ κ)} {R' : L.Sub (κ ⊕ μ)} {X X' : L.Sub ι} {Y : L.Sub κ} {Z : L.Sub μ}

namespace Minkowski

theorem graphIso_iff : GraphIso R ⊥ X ⊥ Y ↔ (∀ x, (∃ y, R.Rel x y) ↔ x ∈ X) ∧ (∀ x, R.Rel x 0 ↔ x = 0) ∧
    (∀ y, (∃ x, R.Rel x y) ↔ y ∈ Y) ∧ ∀ y, R.Rel 0 y ↔ y = 0 := by
  simp only [← mem_map_fst, ← mem_map_snd, ← mem_comap_inl, ← mem_comap_inr, ← Lin.Sub.mem_bot, ← Lin.Sub.ext_iff]
  exact ⟨fun ⟨a, b, c, d⟩ => ⟨a, b, c, d⟩, fun ⟨a, b, c, d⟩ => ⟨a, b, c, d⟩⟩

theorem graphIso_comp (h : GraphIso R ⊥ X ⊥ Y) (k : GraphIso R' ⊥ Y ⊥ Z) : GraphIso (R'.relComp R) ⊥ X ⊥ Z := by
  constructor
  · rw [← relPreimage_top, relPreimage_relComp, relPreimage_top, k.source, ← relImage_relSymm, h.symm.relImage_source]
  · rw [← relPreimage_bot, relPreimage_relComp, relPreimage_bot, k.kernel, relPreimage_bot, h.kernel]
  · rw [← relImage_top, relImage_relComp, relImage_top, h.target, k.relImage_source]
  · rw [← relImage_bot, relImage_relComp, h.relImage_kernel, k.relImage_kernel]

theorem graphIso_restrict (h : GraphIso R ⊥ X ⊥ Y) (l : X' ≤ X) : GraphIso (X'.comap .fst ⊓ R) ⊥ X' ⊥ (R.relImage X') := by
  obtain ⟨a, b, -, d⟩ := graphIso_iff.1 h
  simpa [graphIso_iff, a, b, d] using fun x => @l x

theorem rk_graphIso [Ranked L] (h : GraphIso R ⊥ X ⊥ Y) : rk R = rk X := by rw [← rk_map_fst_add, h.source, h.slack, rk_bot, add_zero]

theorem deg_relSymm [World L] (D E) (b : Bdl R) : deg (Sum.elim E D) R.relSymm = deg (Sum.elim D E) R := by
  rw [show R.relSymm = R.reindex (.sumComm ι κ) from rel_ext fun x y => by
    rw [rel_relSymm, Lin.Sub.Rel, Lin.Sub.Rel, mem_reindex]; congr! 1; ext (_ | _) <;> rfl, deg_reindex _ _ b]
  congr; ext1 (_ | _) <;> rfl

end Minkowski
open Minkowski
variable [World L] {A B A' B' V : L.Div}

structure Between (A B : L.Div) (R : L.Sub (ι ⊕ κ)) (X : L.Sub ι) (Y : L.Sub κ) : Prop where
  iso : GraphIso R ⊥ X ⊥ Y
  mor : IsMor 0 (fun _ => A) R
  inv : IsMor 0 (fun _ => B) R.relSymm

namespace Between

theorem of_deg (g : GraphIso R ⊥ X ⊥ Y) (b : Bdl R) (p : -ht X ≤ deg (Sum.elim 0 fun _ => A) R) (q : -ht Y ≤ deg (Sum.elim (fun _ => B) 0) R) :
    Between A B R X Y :=
  ⟨g, ⟨b, by simp [← g.mem_slack], by rwa [g.source, deg_zero]⟩, Bdl.relSymm b, by simp [← g.mem_kernel],
    by rwa [g.symm.source, deg_zero, deg_relSymm _ _ b]⟩

theorem of_ht (g : GraphIso R ⊥ X ⊥ Y) (b : Bdl R) (p : ht R ≤ ht X) (q : ht R ≤ ht Y) : Between 0 0 R X Y :=
  of_deg g b (by simpa [← Pi.zero_def]) (by simpa [← Pi.zero_def])

theorem of_neutral (g : GraphIso R ⊥ X ⊥ Y) (n : Neutral R) : Between 0 0 R X Y :=
  of_ht g n.1 (n.2.trans_le (ht_nonneg (g.source ▸ Bdl.map n.1))) (n.2.trans_le (ht_nonneg (g.target ▸ Bdl.map n.1)))

variable (h : Between A B R X Y)
include h

theorem symm : Between B A R.relSymm Y X := ⟨h.iso.symm, h.inv, by simpa using h.mor⟩
theorem bundle_of_boundedPoles : Bdl X := h.iso.source ▸ Bdl.map h.mor.bdl
theorem deg_left : deg (Sum.elim 0 fun _ => A) R = -ht X := by rw [h.mor.deg_eq, h.iso.source, deg_zero]
theorem deg_right : deg (Sum.elim (fun _ => B) 0) R = -ht Y := by rw [← h.symm.deg_left, deg_relSymm _ _ h.mor.bdl]

theorem trans (k : Between A' B' R' Y Z) : Between (A' + A) (B + B') (R'.relComp R) X Z :=
  ⟨graphIso_comp h.iso k.iso, .comp (by simpa using k.mor.add_const A) h.mor,
    relSymm_relComp R R' ▸ .comp (by simpa using h.inv.add_const B') k.inv⟩

theorem restrict (b : Bdl X') (l : X' ≤ X) : Between A B (X'.comap .fst ⊓ R) X' (R.relImage X') :=
  have r := Bdl.inf (Bdl.comap (f := .fst) b) h.mor.bdl
  ⟨graphIso_restrict h.iso l, h.mor.restrict r inf_le_right, h.inv.restrict (Bdl.relSymm r) (comap_mono _ inf_le_right)⟩

end Between

theorem envelope_iff : Envelope V R X Y ↔ Between V 0 R X Y :=
  ⟨fun h => .of_deg h.toGraphIso h.bdl h.pole.ge (by simp [← Pi.zero_def, h.ht_eq]),
    fun h => ⟨h.iso, h.mor.bdl, h.deg_left, by simpa [← Pi.zero_def] using h.deg_right⟩⟩

end RankTwoForms.Integers
