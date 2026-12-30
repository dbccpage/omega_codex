import Gln.GaussianModel.FormsAsCovers.SheafTests.DivisorAlgebra.StructureModule
import Gln.GaussianModel.AllRanks.Transport.LengthCategory
import Gln.GaussianModel.Ramanujan.LengthCategory.LargeCoefficients.Main

noncomputable section
namespace FormsAsCovers.Tests
open Grand Grand.GradedComplexes Grand.Variety RamanujanBound CategoryTheory
open QuaternionForms (Rk)
open GaussianFoundations.Laurent (OpField)
open scoped ENNReal

theorem Space.exists_above {P : Type} {Y : Space P} {H : Y.Convex} {U} (u : U ∈ Y.Convex) (l : 0 ≤ H.1 + U) (g : Y.under H) : ∃ V ∈ Y.Convex, g ≤ V := by
  obtain ⟨c, m, -⟩ := g.2
  refine ⟨_, add_mem m (Y.Convex.smul_mem (abs_nonneg c) (Y.sup_mem H.2 u)), fun p => ?_⟩
  have k : |H.1 p| ≤ max (H.1 p) (U p) := by have := l p; dsimp at this; grind
  dsimp; grw [← k, ← abs_mul]; linarith [neg_abs_le (c * H.1 p)]

open Transport ModuleCat.Algebra in
theorem Filtration.Mod.exists_complex {P A Λ M : Type} [Ring A] {Y : Space P} {d : ℕ} {F : Filtration Y d A} [Ring Λ] [Algebra ℚ Λ] [AddCommGroup M] [Module Λ M]
    [Module A M] [SMulCommClass A Λ M] (W : F.Mod Λ M) (H : Y.Convex) (ℓ : QuaternionForms.Gauge Λ)
    (fin : ∀ D, ∀ U ∈ Y.Convex, D ≤ U → ℓ (W.N D) ((W.N D).map (DistribSMul.toLinearMap Λ M F.X.1)) ≠ ∞) (top : ∀ g : Y.under H, ∃ U ∈ Y.Convex, g ≤ U) :
    ∃ (R : Type) (_ : Ring R) (_ : Algebra ℚ R) (_ : BigLength R) (O : (F.axes H).Mod R),
      ∀ g : Y.under H, g.1 ∈ Y.Convex → O.obj.chi g = (ℓ (W.N g) ((W.N g).map (DistribSMul.toLinearMap Λ M F.X.1))).toReal := by
  have len (a : Y.under H) : Transport.size ℓ ((W.graded H).obj a) = _ := (ℓ.top_bot_quotient (W.multiples a)).trans (ℓ.top_comap_subtype ..)
  obtain ⟨ι, _, mem⟩ : ∃ (ι : Type) (_ : Infinite ι), ∀ a, modest ℓ ι ((W.graded H).obj a) := ⟨ℕ ⊕ Σ a : Y.under H, W.Part a, inferInstance, fun a =>
    ⟨let ⟨U, u, l⟩ := top a; len a ▸ fin _ U u l, Cardinal.mk_le_of_injective (f := fun x => .inr ⟨a, x⟩) fun _ _ => by simp⟩⟩
  obtain ⟨C, ⟨Φ⟩⟩ := exists_lenCat ℚ (modest ℓ ι).FullSubcategory
  let E := Transport.inside (modest ℓ ι) (W.graded H) mem
  have good {g} h := good_transfer (M := E) (U := (modest ℓ ι).ι) (W.good (g := g) h) (Φ.toFunctor ⋙ C.enlarge.F)
  refine ⟨C.enlarge.R, inferInstance, inferInstance, inferInstance,
    ⟨_, fin_of_good fun n => ⟨good (g := 0) (zero_mem _) n, (C.enlarge.elen_obj _).trans_ne ENNReal.ofReal_ne_top⟩⟩, fun g h => ?_⟩
  refine (chi_of_good (by simpa only [zero_smul, add_zero] using good h 0)).trans ((congrArg _ (C.enlarge.elen_obj _)).trans ?_)
  rw [ENNReal.toReal_ofReal (len_nonneg _), ← len]
  exact (len_obj Φ.toFunctor _).trans (one_mul _)

namespace Tower
variable {K P P' : Type} [OpField K] {d : ℕ} {T : Tower K d P} {U V : P → ℝ} {L Q : T.Deg}

theorem vol_nonneg (u : T.Near U Q) : 0 ≤ T.vol U := ge_of_tendsto' (T.tendsto u) fun _ => ENNReal.toReal_nonneg

theorem exists_of_fg {ι : P' → P} {D} {Z : Submodule (Coeff K) T.AmbientModule₃} (g : Z.FG) (l : Z ≤ T.Γ ι D) : Z = ⊥ ∨ ∃ U Q, T.Near U Q ∧ U ∘ ι ≤ D ∧ Z ≤ T.limΓ Q := by
  induction Z, g using Submodule.fg_induction with
  | singleton v => simp only [Submodule.span_singleton_eq_bot, Submodule.span_singleton_le_iff_mem] at l ⊢; exact l
  | sup A B _ _ a b =>
    obtain rfl | ⟨U, Q, h, p, m⟩ := a (le_sup_left.trans l)
    · rw [bot_sup_eq] at l ⊢; exact b l
    obtain rfl | ⟨V, L, k, q, n⟩ := b (le_sup_right.trans l)
    exacts [.inr ⟨U, Q, h, p, sup_le m bot_le⟩,
      .inr ⟨_, _, T.sup h k, sup_le p q, sup_le (m.trans (limΓ_le h (T.sup h k) le_sup_left)) (n.trans (limΓ_le k (T.sup h k) le_sup_right))⟩]

namespace IsFibre
variable {S : Set P} {z : P → ℝ} {Z : T.Deg} {X : Subring.center T.Ring} (h : T.IsFibre S z Z X) {D : S → ℝ}
include h

theorem Rk_ne_top (u : T.Near U Q) (l : ∀ p, D p ≤ U p) : Rk (T.Γ (↑) D) ((T.Γ (↑) D).map (DistribSMul.toLinearMap _ _ X.1)) ≠ ∞ := by
  let f (D : S → ℝ) := Rk (T.Γ (↑) D) ((T.Γ (↑) D).map (DistribSMul.toLinearMap _ _ X.1))
  have fin {U Q} (u : T.Near U Q) : f (U ·) ≠ ∞ := (ENNReal.add_ne_top.1 ((h.Rk_Γ u).trans_ne ENNReal.ofReal_ne_top)).1
  have line {U Q} (u : T.Near U Q) (k : ℕ) : T.vol (k • z + U) = k * (f (U ·)).toReal + T.vol U := by
    induction k generalizing U Q with
    | zero => simp
    | succ k ih =>
      have := congrArg ENNReal.toReal (h.Rk_Γ u)
      rw [ENNReal.toReal_add (fin u) ENNReal.ofReal_ne_top, ENNReal.toReal_ofReal (vol_nonneg u), ENNReal.toReal_ofReal (vol_nonneg (T.add h.near u))] at this
      rw [succ_nsmul, add_assoc, ih (T.add h.near u), h.add_fibre, ← this]; push_cast; ring
  refine ne_top_of_le_ne_top (fin u) (Rk.le_of_fg fun A m g => ?_)
  obtain rfl | ⟨V, L, v, p, m⟩ := exists_of_fg g m
  · simp
  refine le_trans (b := f (V ·)) (Rk.mono (m.trans (le_Γ v le_rfl)) (Submodule.map_mono fun _ => Or.imp_right fun ⟨U, Q, a, b, c⟩ => ⟨U, Q, a, b.trans p, c⟩)) ?_
  refine (ENNReal.toReal_le_toReal (fin v) (fin u)).1 (le_of_not_gt fun lt => ?_)
  obtain ⟨k, big⟩ := exists_lt_nsmul (sub_pos.2 lt) (T.vol (V ⊔ U))
  have w := T.sup v u
  have n {U Q} (u : T.Near U Q) := T.add (near_nsmul h.near k) u
  have := Rk.mono_left (Y := ⊥) (limΓ_le (n v) (n w) (add_le_add le_rfl le_sup_left))
  rw [Rk_limΓ (n v), Rk_limΓ (n w), ENNReal.ofReal_le_ofReal_iff (vol_nonneg (n w)), line v, line w,
    show (fun p : S => (V ⊔ U) p) = fun p : S => U p from funext fun x => sup_of_le_right ((p x).trans (l x))] at this
  rw [nsmul_eq_mul] at big; linarith [vol_nonneg v]

theorem exists_complex [Algebra ℚ K] (H : (T.space.onSet S).Convex) (top : ∀ g : Space.under H, ∃ U ∈ (T.space.onSet S).Convex, g ≤ U) :
    ∃ (R : Type) (_ : _root_.Ring R) (_ : Algebra ℚ R) (_ : BigLength R) (O : (h.filtration.axes H).Mod R),
      ∀ g : Space.under H, ∀ U ∈ T.space.Convex, g.1 = (fun p : S => U p) → O.obj.chi g = T.vol (z + U) - T.vol U := by
  obtain ⟨R, _, a, _, O, e⟩ := h.fibreMod.exists_complex H Rk (by rintro D _ ⟨U, ⟨Q, u⟩, rfl⟩; exact h.Rk_ne_top u) top
  refine ⟨R, _, a, _, O, fun g U ⟨Q, u⟩ k => ?_⟩
  rw [e g ⟨U, ⟨Q, u⟩, k.symm⟩, k, eq_sub_iff_add_eq, ← ENNReal.toReal_ofReal (vol_nonneg (T.add h.near u)), ← h.Rk_Γ u,
    ENNReal.toReal_add (h.Rk_ne_top u fun _ => le_rfl) ENNReal.ofReal_ne_top, ENNReal.toReal_ofReal (vol_nonneg u)]
  rfl

end IsFibre

theorem exists_complex [Algebra ℚ K] (H : T.space.Convex) (top : ∀ g : Space.under H, ∃ U ∈ T.space.Convex, g ≤ U) :
    ∃ (R : Type) (_ : _root_.Ring R) (_ : Algebra ℚ R) (_ : BigLength R) (O : (T.whole.axes H).Mod R), ∀ g : Space.under H, g.1 ∈ T.space.Convex → O.obj.chi g = T.vol g := by
  have z (N : Submodule (Coeff K) T.AmbientModule₃) : N.map (DistribSMul.toLinearMap _ _ T.whole.X.1) = ⊥ :=
    eq_bot_iff.2 (Submodule.map_le_iff_le_comap.2 fun v _ => zero_smul T.Ring v)
  obtain ⟨R, _, a, _, O, e⟩ := T.wholeMod.exists_complex H Rk (fun D U ⟨Q, u⟩ l => ne_top_of_le_ne_top ((Rk_limΓ u).trans_ne ENNReal.ofReal_ne_top)
    (Rk.mono (by rintro v (rfl | ⟨_, _, k, p, m⟩); exacts [zero_mem _, limΓ_le k u (p.trans l) m]) bot_le)) top
  refine ⟨R, _, a, _, O, fun g ⟨Q, u⟩ => ?_⟩
  rw [e g ⟨Q, u⟩, z, show T.wholeMod.N g = _ from Γ_eq u, Rk_limΓ u, ENNReal.toReal_ofReal (vol_nonneg u)]

end Tower
end FormsAsCovers.Tests
