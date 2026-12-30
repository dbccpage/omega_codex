import Gln.GaussianModel.FormsAsCovers.ShearedStability.StableValues.Defs

noncomputable section

namespace FormsAsCovers.Shear
open CategoryTheory Limits Real RamanujanBound ZeroObject

variable {V : Type*} [Category V] [Preadditive V] [HasZeroObject V] [HasShift V ℤ] [∀ n : ℤ, (shiftFunctor V n).Additive] [Pretriangulated V]

def biproductOption {ι : Type} [Finite ι] (F : Option ι → V) : ⨁ F ≅ F none ⊞ ⨁ fun i => F (some i) where
  hom := biprod.lift (biproduct.π F none) (biproduct.lift fun i => biproduct.π F (some i))
  inv := biproduct.lift fun | none => biprod.fst | some i => biprod.snd ≫ biproduct.π (fun i => F (some i)) i
  hom_inv_id := biproduct.hom_ext _ _ (by rintro (_ | _) <;> simp)
  inv_hom_id := biprod.hom_ext _ _ (by simp) (biproduct.hom_ext _ _ (by simp))

namespace Cond

theorem below.shift {S : Cond V} {X : V} {a θ : ℝ} (h : S.below a X) (n : ℤ) (l : a ≤ θ + n * π := by angles) : S.below θ (X⟦n⟧) :=
  below.of_iso ⟨_, h.snd.shift n l⟩ ((S.P.ι.commShiftIso n).app ⟨X, h.fst⟩)

theorem below.perp {S : Cond V} {X Y : V} {θ : ℝ} (h : S.below θ X) (k : S.above θ Y) : Perp X Y := (Perp.map_iff S.P.ι).2 (h.snd.perp k.snd)

variable [IsTriangulated V] (S : Cond V)

theorem sum (ι : Type) [Fintype ι] : ∀ F : ι → V, (∀ i, S.P (F i)) →
    S.P (⨁ F) ∧ S.Z (⨁ F) = ∑ i, S.Z (F i) ∧ S.mass (⨁ F) ≤ ∑ i, S.mass (F i) := by
  refine Fintype.induction_empty_option (P := fun ι _ => ∀ F : ι → V, (∀ i, S.P (F i)) →
    S.P (⨁ F) ∧ S.Z (⨁ F) = ∑ i, S.Z (F i) ∧ S.mass (⨁ F) ≤ ∑ i, S.mass (F i)) (fun α β _ e k F h => ?_) (fun F _ => ?_) (fun α _ k F h => ?_) ι
  · let := Fintype.ofEquiv β e.symm
    have i : (⨁ fun a => F (e a)) ≅ ⨁ F := biproduct.reindex e F
    rw [← e.sum_comp, ← e.sum_comp, ← S.Z_iso i, ← S.mass_iso i]
    exact (k _ fun _ => h _).imp_left (S.P.prop_of_iso i)
  · have z : IsZero (⨁ F) := (IsZero.iff_id_eq_zero _).2 (biproduct.hom_ext _ _ nofun)
    simp [S.Z_zero z, S.mass_zero z, S.P.prop_of_isZero z]
  · have t := (IsExt.biprod ..).iso₂ (biproductOption F).symm
    obtain ⟨p, z, m⟩ := k _ fun i => h (some i)
    rw [Fintype.sum_option, Fintype.sum_option, ← z]
    exact ⟨mem₂ _ t (h _) p, S.Z_add t (h _) p, by linarith [S.mass_le₂ t (h _) p]⟩

theorem retract {A B : V} (r : Retract A B) (h : S.P B) : S.P A := by
  obtain ⟨b, -, k⟩ := S.σ.exists_between ⟨B, h⟩
  have far (n : ℕ) : ∃ X K K', IsExt X A K ∧ S.P X ∧ S.below (b - n * π) K' ∧ Nonempty (Retract K K') := by
    induction n with
    | zero => exact ⟨0, A, B, .zero_id (isZero_zero _) _, S.P.prop_zero, .mono ⟨h, k.2⟩, ⟨r⟩⟩
    | succ n ih =>
      obtain ⟨X, K, K', t, p, l, ⟨r⟩⟩ := ih
      obtain ⟨C, ⟨e⟩⟩ := exists_biprod_of_retract r
      obtain ⟨W, u, v⟩ := t.assoc' ((IsExt.biprod C K).iso₂ (biprod.braiding .. ≪≫ e.symm)).rot
      exact ⟨W, _, _, v, mem₂ _ u p l.fst, l.shift 1, ⟨Retract.map ⟨biprod.inr ≫ e.inv, e.hom ≫ biprod.snd, by simp⟩ _⟩⟩
  obtain ⟨n, l⟩ := exists_nat_ge ((2 * b + π) / π)
  rw [div_le_iff₀ pi_pos] at l
  obtain ⟨X, K, K', t, p, low, ⟨s⟩⟩ := far n
  obtain ⟨f, g, t⟩ := t.inv
  have up : S.above (-b) B := ⟨h, k.1⟩
  replace low : S.below (-b) (K'⟦(-1 : ℤ)⟧) := low.shift _
  have c := (S.σ.isTri (-b) ⟨X, p⟩).map S.P.ι
  have lo : S.below (-b) _ := ⟨_, S.σ.below_lo (-b) ⟨X, p⟩⟩
  have hi : S.above (-b) _ := ⟨_, S.σ.above_hi (-b) ⟨X, p⟩⟩
  obtain ⟨u, hu⟩ := c.desc g ((lo.perp up).retract_right r _)
  obtain ⟨v, hv⟩ := t.desc (S.P.ι.map (S.σ.hiπ (-b) ⟨X, p⟩)) ((low.perp hi).retract_left (s.map _) _)
  refine S.P.prop_of_iso ⟨u, v, c.cancel_right ((lo.shift 1).perp hi) ?_,
    t.cancel_right ((((low.shift 1).perp up).retract_left ((s.map _).map _)).retract_right r) ?_⟩ hi.fst
  · exact ((Category.assoc ..).symm.trans ((hu =≫ v).trans hv)).trans (Category.comp_id _).symm
  · exact ((Category.assoc ..).symm.trans ((hv =≫ u).trans hu)).trans (Category.comp_id _).symm

end Cond
end FormsAsCovers.Shear
