import Gln.GaussianModel.RankTwo.Foundations.ValuedFields.Lift
import Gln.GaussianModel.MaassForms.Reduction.Valuation.ResidueField
import Gln.GaussianModel.MaassForms.Reduction.ValuationRanks.PoleRanks

noncomputable section
namespace RankTwoForms.ValuedField
open GaussianFoundations GaussianFoundations.Galois Maass Lin.Sub
open Maass.Reduction.ValuationRanks.Valuations (pol HasValue)

variable {K : Lin} [Tensor K] [ValuedField K] {ι κ α : Type} [Finite ι] [Finite κ] [Finite α] {X Y Z : K.Sub ι} {A : Set Site}

variable (K) in
theorem hasConstants : Reduction.Valuation.HasConstants (red (K := K)) Data.const :=
  ⟨const_isRich, const_compatibility, fun _ _ _ _ x y => by rw [← red_sup_const x y]; exact (red.rk_eq _).ge⟩

theorem exists_const_common_compl (Y : α → K.Res.Sub ι) (e : ∀ a b, rk (Y a) = rk (Y b)) :
    ∃ C : K.Sub ι, Data.const C ∧ ∀ a, IsCompl (Y a) (red C) := by
  have h := hasConstants K
  obtain ⟨_, ⟨D, c, rfl⟩, i⟩ := (h.rich.range h.emb).exists_common_compl (Y := Y)
    (fun a => by obtain ⟨X, e⟩ := red_surjective (Y a); exact e ▸ h.value_mem_overfield X) e
  exact ⟨D, c, i⟩

theorem exists_const_isCompl (Y : K.Res.Sub ι) : ∃ C : K.Sub ι, Data.const C ∧ IsCompl Y (red C) := by
  simpa using exists_const_common_compl (fun _ : Unit => Y) (by simp)

theorem eq_of_le_of_red_le (l : X ≤ Y) (h : red Y ≤ red X) : X = Y := eq_of_le_of_red_le' l h
theorem red_sup_of_disjoint (h : Disjoint (red X) (red Y)) : red (X ⊔ Y) = red X ⊔ red Y := red_sup_of_disjoint' h
theorem red_inf_of_codisjoint (h : Codisjoint (red X) (red Y)) : red (X ⊓ Y) = red X ⊓ red Y := red_inf_of_codisjoint' h

theorem disjoint_of_red (h : Disjoint (red X) (red Y)) : Disjoint X Y := by
  rw [disjoint_iff, ← rk_eq_zero, ← red.rk_eq, rk_eq_zero]
  exact le_bot_iff.1 ((red.toLax.inf_le X Y).trans h.le_bot)

theorem codisjoint_of_red (h : Codisjoint (red X) (red Y)) : Codisjoint X Y :=
  codisjoint_iff.2 (eq_of_le_of_red_le le_top (le_top.trans (h.top_le.trans (red.toLax.sup_le X Y))))

theorem isCompl_of_red (h : IsCompl (red X) (red Y)) : IsCompl X Y := ⟨disjoint_of_red h.1, codisjoint_of_red h.2⟩

theorem exists_integral_compl (h : X ≤ Z) : ∃ C, X ⊔ C = Z ∧ Disjoint (red X) (red C) := by
  obtain ⟨C, -, c, d, e, -⟩ := (rich_top (Ω := K.Res)).exists_compl_in (X := red X) (N := red Z) auxiliaryOperator_top trivial
  obtain ⟨C, z, rfl⟩ := exists_red_le c
  exact ⟨C, eq_of_le_of_red_le (sup_le h z) (e.ge.trans ((sup_le_sup_right inf_le_left _).trans (red.toLax.sup_le X C))), disjoint_iff.2 d⟩

theorem exists_integral_compl_off (h : X ≤ Z) (c : A.Countable) (x : On Aᶜ X) (z : On Aᶜ Z) :
    ∃ C, On Aᶜ C ∧ X ⊔ C = Z ∧ Disjoint (red X) (red C) := by
  obtain ⟨C, e, d⟩ := exists_integral_compl h
  obtain ⟨g, f, o⟩ := exists_perm_off_family (X := fun b : Bool => bif b then X else Z) c (by simp [x, z]) fun _ : Unit => C
  have f : perm g Z = Z ∧ perm g X = X := by simpa using f
  refine ⟨perm g C, o (), by rw [← f.2, ← Hom.map_sup, e, f.1], ?_⟩
  rw [← f.2, disjoint_iff, Point.map_perm, Point.map_perm, ← Hom.map_inf, d.eq_bot, Lax.map_bot]

theorem exists_lift_near (Z : K.Sub ι) (W : K.Res.Sub ι) : ∃ Y, red Y = W ∧ dist Z Y ≤ dist (red Z) W := by
  obtain ⟨Y, rfl⟩ := red_surjective W
  exact (hasConstants K).exists_near Z Y

theorem graphIso_of_red {F : K.Sub κ} {R : K.Sub (ι ⊕ κ)} (l : R ≤ X.prod F) (h : GraphIso (red R) ⊥ (red X) ⊥ (red F)) : GraphIso R ⊥ X ⊥ F where
  source := eq_of_le_of_red_le (map_le_iff.2 (l.trans inf_le_left)) (h.source.ge.trans (red.toLax.map_le R _))
  target := eq_of_le_of_red_le (map_le_iff.2 (l.trans inf_le_right)) (h.target.ge.trans (red.toLax.map_le R _))
  kernel := (eq_of_le_of_red_le bot_le ((red.toLax.comap_le R _).trans (h.kernel.le.trans bot_le))).symm
  slack := (eq_of_le_of_red_le bot_le ((red.toLax.comap_le R _).trans (h.slack.le.trans bot_le))).symm

theorem exists_lift_graphIso {F : K.Sub κ} {S : K.Res.Sub (ι ⊕ κ)} (h : GraphIso S ⊥ (red X) ⊥ (red F)) : ∃ R, red R = S ∧ GraphIso R ⊥ X ⊥ F := by
  obtain ⟨R, l, rfl⟩ := exists_red_le (B := X.prod F) (F := S)
    (by rw [Lax.map_prod]; exact le_inf (map_le_iff.1 h.source.le) (map_le_iff.1 h.target.le))
  exact ⟨R, rfl, graphIso_of_red l h⟩

theorem exists_lift_map (b : K.Res.Map ι κ) : ∃ a : K.Map ι κ, HasValue red.toSpec a b := by
  obtain ⟨R, e⟩ := red_surjective b.graph
  refine ⟨.ofGraph R (eq_of_le_of_red_le le_top ?_) (eq_of_le_of_red_le bot_le ?_).symm, by simpa [HasValue] using e⟩
  · exact le_trans (by simp [e]) (red.toLax.map_le R _)
  · exact (red.toLax.comap_le R _).trans (by simp [e])

end RankTwoForms.ValuedField
