import Gln.GaussianModel.RankTwo.Heights.LimitLinearSeries.ModuleEquivalence
import Gln.GaussianModel.RankTwo.Foundations.LangtonValuedLattices.HallLemma.Main
import Gln.GaussianModel.RankTwo.Foundations.TensorProducts.Monoid

noncomputable section
namespace RankTwoForms.Heights
open GaussianFoundations GaussianFoundations.Galois Maass Lin.Sub ValuedField

variable {K : Lin} [Tensor K] [ValuedField K] {β : Type} {S T F : Set Site} {ε e r : ℝ} {y y' : FinModule K β Unit} {G U Y J J₀ : K.Mod Unit}
  {C E Z : K.Sub Unit}

namespace Complete

theorem up_eq_mul (b : Basis G E) (w : G ≲ ball 0) (o : On Sᶜ b.rel) (j : Lies S J) : b.up J = G * J := by
  have e : On Sᶜ E := b.source ▸ Class.map _ o
  have g : Lies Sᶜ G := b.up_lat ▸ b.lies_up o (lies_lat.2 e)
  have h := smul_relImage (I := J) (Y := ball 0) (R := b.rel)
  rw [b.image, ← mul_eq_smul, ← mul_eq_smul, mul_ball_eq, twist_zero, pow_unit, mul_comm] at h
  have le : G * J ≤ b.up J := h.le.trans inf_le_left
  have : span (G * J) = span (b.up J) := eq_of_le_of_rk_le (span.mono le) <| by
    have := b.rk_relPreimage (span (b.up J))
    rw [← b.span_down, b.down_up, inf_of_le_left (span_le_iff.2 (b.up_le J)), core_eq_bot w, excess_bot₂] at this
    rw [← this, span_mul, Hom.map_inf, span_sub, Indep.rk_inf (by sites), Indep.rk_inf (by sites), b.rk_eq, freeRk_eq _ w, mul_comm]
  exact (h.trans (inf_of_le_left (span_le_iff.1 (this.ge.trans (by simp))))).symm

theorem len_inf_sub (Y J : K.Mod Unit) (w : Y ≲ J := by within) (a : Apart (sub Z) Y := by sites) (b : Apart (sub Z) J := by sites) :
    len (Y ⊓ sub Z) J = rk Z * len Y J := by simpa using Hall.len_inf_pow Y J w a b

theorem len_sup_pad (i : J ≤ lat C * Y) (w : Y ≲ J₀) (a : Apart (sub C) Y := by sites) (b : Apart (sub C) J₀ := by sites) :
    len Y (J ⊔ J₀) = (1 - rk C) * len Y J₀ + len (lat C * Y) (J ⊔ lat C * J₀) := by
  rw [lat_mul a, inf_comm] at i ⊢
  have h₁ := len_eq_of_le_left (inf_le_left (a := Y) (b := sub C)) (J ⊔ J₀); have h₂ := len_eq_of_le_left (inf_le_left (a := Y) (b := sub C)) J₀
  rw [← sup_assoc, sup_of_le_left i] at h₁; rw [len_inf_sub Y J₀] at h₂
  rw [lat_mul b, inf_comm (sub C), ← sup_inf_assoc_of_le _ (i.trans inf_le_right), len_inf_of_le inf_le_right]; linarith

end Complete

namespace FinModule
open Heights.Complete

theorem matches_of_rel (R : K.Mod (Unit ⊕ Unit)) (a : LenLe ε y.lattice (R.relPreimage y'.lattice)) (b : LenLe ε y'.lattice (R.relImage y.lattice))
    (c : ∀ i, LenLe ε (R.relImage (y.rel i)) (y'.rel i)) (d : ∀ i, LenLe ε (y.lattice ⊓ R.relPreimage (y'.rel i)) (y.rel i)) :
    Matches ε y y' (R ⊓ y.lattice.prod y'.lattice) := by
  have rel (x x') : (R ⊓ y.lattice.prod y'.lattice).Rel x x' ↔ R.Rel x x' ∧ x ∈ y.lattice ∧ x' ∈ y'.lattice := by simp [Lin.Sub.Rel]
  refine ⟨inf_le_right, a.inf_self.trans_le ?_, b.inf_self.trans_le ?_, fun i => (c i).of_le_left ?_, fun i => (d i).of_le_left ?_⟩ <;> intro x <;>
    simp only [← relPreimage_top, ← relImage_top, mem_inf, mem_relImage, mem_relPreimage, rel, mem_top] <;> grind

theorem exists_matches_of_mul (o : β) (b : Basis G E) (w : G ≲ ball 0) (off : On Sᶜ b.rel) (a : y.Lies S) (base : ∀ i, y'.rel o ≤ y'.rel i)
    (le : G * y.lattice ≤ y'.lattice ⊔ y'.rel o) (rel : ∀ i, G * y.rel i ≤ y'.rel i) (v : ∀ i, y.lattice ≲ y.rel i)
    (onto : LenLe e y'.lattice (G * y.lattice ⊔ y'.rel o)) (count : ∀ i, rk E * len y.lattice (y.rel i) ≤ len y'.lattice (y'.rel i) + e) :
    Matches (2 * e) (y.times E) y' ((sub b.rel ⊔ .prod ⊥ (y'.rel o)) ⊓ (y.times E).lattice.prod y'.lattice) := by
  have e0 := onto.nonneg; have := a.lattice
  have oE : On Sᶜ E := b.source ▸ Class.map _ off
  have up := up_eq_mul b w off a.lattice
  have down : (y.times E).lattice = b.down (G * y.lattice) := by simp [← up]
  refine matches_of_rel _ (LenLe.of_le ?_).mono (onto.trans_le ?_).mono (fun i => (LenLe.of_le ?_).mono) fun i => ?_ <;>
    simp only [relImage_sup_prod, relPreimage_sup_prod, sup_bot_eq, times_rel]
  · exact down.le.trans (b.down_mono le)
  · exact sup_le_sup_right (up.ge.trans (by rw [down]; exact (b.up_down_of_le (up ▸ b.up_le _) (by simp [core_eq_bot w])).ge.trans' up.le)) _
  · exact sup_le ((up_eq_mul b w off (a.rel i)).trans_le (rel i)) (base i)
  have := v i; have := a.rel i
  have u : G * y.lattice ≲ y'.rel i := (Within.mul (.refl G) (v i) (by have := b.up_lat ▸ b.lies_up off (lies_lat.2 oE); sites)
    (by have := b.up_lat ▸ b.lies_up off (lies_lat.2 oE); sites) (by have := b.up_lat ▸ b.lies_up off (lies_lat.2 oE); sites)).trans (.of_le (rel i))
  rw [sup_of_le_left (base i)]
  have sum := len_inf_eq (y.times E).lattice (b.down (y'.rel i)) (y.rel i) (.inf (down ▸ b.down_within u) (by rw [times_lattice]; within))
  have whole : len (y.times E).lattice (b.down (y'.rel i) ⊓ y.rel i) = rk E * len y.lattice (y.rel i) := by
    rw [← len_inf_sub y.lattice (y.rel i), times_lattice, pow_unit]
    have := b.down_mono ((up_eq_mul b w off (a.rel i)).trans_le (rel i)); rw [b.down_up] at this
    exact len_congr_right (by order)
  have part : len (y.times E).lattice (b.down (y'.rel i)) = len (G * y.lattice) (y'.rel i) := by
    rw [down, b.len_down (by simp) (by simp [core_eq_bot w]) u]
  have tri := len_triangle _ _ (y'.rel i) onto.within (.sup u (.of_le (base i)))
  rw [len_sup_of_le (base i)] at tri
  exact ⟨by rw [times_lattice]; within, show len (_ ⊓ b.down _) _ ≤ _ by linarith [onto.le, count i]⟩

theorem alike_of_mul [Countable β] (o : β) (cT : T.Countable) (cF : F.Countable) (d : Disjoint T F) (u : ValuedField.Lies F U) (w : U ≲ ball 0) (a : y.Lies Fᶜ)
    (off : ValuedField.Lies Tᶜ y.lattice) (off' : ValuedField.Lies Tᶜ y'.lattice) (off₀ : ValuedField.Lies Tᶜ (y'.rel o)) (p : 0 < y.unit) (p' : 0 < y'.unit)
    (base : ∀ i, y'.rel o ≤ y'.rel i) (le : U * y.lattice ≤ y'.lattice) (rel : ∀ i, U * y.rel i ≤ y'.rel i) (v : ∀ i, y.rel i ≤ y.lattice ∧ y.lattice ≲ y.rel i)
    (v' : y'.lattice ≲ y'.rel o) (big : ball 0 ≲ y'.rel o) (bdd : y.lattice ≲ ball 0)
    (hall : ∀ J ≤ y.lattice, y.lattice ≲ J → ValuedField.Lies Fᶜ J →
      len y'.lattice (y'.rel o) / y'.unit ≤ len y.lattice J / y.unit + len (U * J) (y'.rel o) / y'.unit + ε)
    (count : ∀ i, len y.lattice (y.rel i) / y.unit ≤ len y'.lattice (y'.rel i) / y'.unit + ε) (e : 0 < ε) : Alike T (4 * ε) y y' := by
  obtain ⟨A, l, cA, a⟩ := a.exists_countable
  obtain ⟨B, cB, a'⟩ := y'.exists_lies
  have cS := ((cT.union cA).union cB).union cF
  have := a.lattice; have := a'.lattice; have := a'.rel o
  obtain ⟨c, c0, c1, hc⟩ : ∃ c > (0 : ℝ), c ≤ 1 ∧ c * y'.unit / y.unit ≤ 1 :=
    ⟨y.unit / (y.unit + y'.unit), by positivity, by rw [div_le_one] <;> linarith, by field_simp; linarith⟩
  obtain ⟨Z, -, z, rZ⟩ := (rich_top (Ω := K)).ample.exists_rk cS c0.le c1
  obtain ⟨E, -, oE, rE⟩ := (rich_top (Ω := K)).ample.exists_rk cS (by positivity) hc
  obtain ⟨Q, l', cQ, z⟩ := On.exists_countable z
  obtain ⟨n, deep⟩ := bdd.trans big
  have mul (J) (j : J ≤ y.lattice) (_ : ValuedField.Lies (F ∪ Q)ᶜ J) : (lat Z * U ⊔ ball n) * J ⊔ y'.rel o = U * J ⊓ sub Z ⊔ y'.rel o := by
    rw [sup_mul_eq, ball_mul_eq, sup_assoc, sup_of_le_right (((twist n).mono j).trans deep), mul_assoc, lat_mul, inf_comm]
  have pen : IsPencil (F ∪ Q) (lat Z * U ⊔ ball n) y.lattice (y'.rel o) :=
    ⟨cF.union cQ, (Within.of_le (le_sup_left.trans (mul _ le_rfl (by sites)).le)).trans (by within), by sites, by sites⟩
  have wU : lat Z * U ⊔ ball n ≲ ball 0 := by rw [lat_mul]; within
  obtain ⟨G, R, g, dR, h⟩ := exists_hall_family (α := Unit) (r := rk E) (fun _ => pen.within) pen.countable cS (by simpa using rk_le_one E)
    (by positivity : 0 < ε * (c * y'.unit)) pen.on_sites (fun _ => pen.off) wU (rk_nonneg _)
  have := g.on_sites; have := g.le
  have wG : G ≲ ball 0 := by within
  obtain ⟨b, ob⟩ := exists_basis_off (M := G) (E := E) (by rw [freeRk_eq _ wG, g.rk_eq]) (cT.union cA) (by sites) (by sites)
  have sub' : G * y.lattice ≤ y'.lattice ⊓ sub Z ⊔ y'.rel o :=
    (le_sup_of_le_left (by gcongr)).trans ((mul _ le_rfl (by sites)).trans_le (by gcongr))
  have low : c * len y'.lattice (y'.rel o) - ε * (c * y'.unit) ≤ len (G * y.lattice) (y'.rel o) + ε * (c * y'.unit) := by
    refine (pen.le_hallLen fun J i j k => ?_).trans (h ()).2.2
    have : U * J ≤ U * y.lattice := by gcongr
    rw [← mul_eq_smul, len_congr_left (mul J i k), len_inf_sub (U * J) (y'.rel o), rZ, rE, sub_le_iff_le_add]
    convert mul_le_mul_of_nonneg_left (hall J i j (by sites)) (mul_pos c0 p').le using 1 <;> field_simp
  have m := exists_matches_of_mul (y' := y'.times Z) (e := 2 * ε * (c * y'.unit)) o b wG ob (a.mono Set.subset_union_right) base (by simpa using sub')
    (fun i => by
      have := a.rel i
      exact (le_sup_of_le_left (by gcongr)).trans ((mul _ (v i).1 (by sites)).trans_le (sup_le (inf_le_of_left_le (rel i)) (base i)))) (fun i => (v i).2)
    ⟨by rw [times_lattice, times_rel]; within, by
      have := len_eq_of_le_left sub' (y'.rel o)
      rw [len_sup, len_sup_of_le le_sup_right, len_inf_sub y'.lattice (y'.rel o), rZ] at this
      simp only [times_lattice, times_rel, pow_unit]; linarith⟩ fun i => by
      have := a'.rel i
      rw [times_lattice, times_rel, pow_unit, len_inf_sub y'.lattice _ (by within [base i]), rZ, rE]
      convert mul_le_mul_of_nonneg_left ((count i).trans (add_le_add le_rfl (by linarith : ε ≤ 2 * ε))) (mul_pos c0 p').le using 1 <;> field_simp
  have unit : rk E * y.unit = c * y'.unit := by rw [rE]; field_simp
  exact ⟨_, E, Z, _, by sites, a.mono (by sites), a'.mono (by sites), oE, by sites, by simp only [times_lattice, times_rel]; sites, unit ▸ mul_pos c0 p',
    by rw [unit, rZ], m.mono (by rw [unit]; linarith)⟩

end FinModule
end RankTwoForms.Heights
