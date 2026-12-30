import Gln.GaussianModel.RankTwo.Foundations.ValuedFields.Fibre
import Gln.GaussianModel.RankTwo.Foundations.TensorProducts.Length
import Gln.GaussianModel.RankTwo.Foundations.LatticeBases.ReducedTests
import Gln.GaussianModel.RankTwo.Foundations.ValuedFields.Generators

namespace RankTwoForms.Heights.Sections
open GaussianFoundations GaussianFoundations.Galois Maass Lin.Sub ValuedField

variable {L L' K : Lin} {ι κ : Type} [Finite ι] [Finite κ]

section
variable {R : L.Sub (ι ⊕ κ)} {X : L.Sub ι} {Y : L.Sub κ}

theorem relImage_sup_of_total (t : R.map .fst = ⊤) (X X' : L.Sub ι) : R.relImage (X ⊔ X') ≤ R.relImage X ⊔ R.relImage X' := by
  intro y h
  obtain ⟨_, m, r⟩ := mem_relImage.1 h
  obtain ⟨a, x, b, x', rfl⟩ := mem_sup.1 m
  obtain ⟨c, s⟩ := mem_map_fst.1 (t ▸ mem_top : a ∈ R.map .fst)
  exact mem_sup.2 ⟨c, mem_relImage.2 ⟨a, x, s⟩, y - c, mem_relImage.2 ⟨b, x', by simpa using r.sub s⟩, by simp⟩

theorem relImage_le_of_functional (f : R.comap .inr = ⊥) (h : R.map .fst ⊓ X ≤ (R ⊓ Y.comap .snd).map .fst) : R.relImage X ≤ Y := by
  intro y m
  obtain ⟨x, a, r⟩ := mem_relImage.1 m
  obtain ⟨z, s⟩ := mem_map_fst.1 (h (mem_inf.2 ⟨mem_map_fst.2 ⟨y, r⟩, a⟩))
  rw [rel_inf, rel_comap_snd] at s
  have : y - z ∈ R.relImage ⊥ := by simpa using r.sub s.1
  rw [relImage_bot, f, mem_bot, sub_eq_zero] at this
  exact this ▸ s.2

theorem map_pow_le (f : Mat ι κ) (Z : L.Sub Unit) : (Z.pow ι).map f ≤ Z.pow κ := map_le_iff.2 (pow_le_comap ..)

theorem relImage_pow_le [Tensor L] {Z : L.Sub Unit} (f : R.comap .inr = ⊥) (i : Indep R Z) : R.relImage (Z.pow ι) ≤ Z.pow κ :=
  relImage_le_of_functional f <| by
    rw [← map_inf_pow i]
    gcongr
    intro x h
    simp_all

end

variable [Tensor K] [ValuedField K] {R : K.Sub (ι ⊕ κ)} {θ τ : ℝ}

theorem relImage_ball_le (f : R.comap .inr = ⊥) (h : lat (R.map .fst) = (lat R).map .fst) (t) : (sub R).relImage (ball t) ≤ ball t := by
  suffices (sub R).relImage (ball 0) ≤ ball 0 by simpa using (twist t).mono this
  refine relImage_le_of_functional (by rw [← Hom.map_comap, f]; simp) ?_
  rw [← Hom.map_map, ← lat, h, lat]
  gcongr
  simp

theorem relImage_lat_le (f : R.comap .inr = ⊥) (h : lat (R.map .fst) = (lat R).map .fst) (X) : (sub R).relImage (lat X) ≤ lat (R.relImage X) :=
  le_lat_iff.2 ⟨by simp, (relImage_mono le_rfl (lat_le_ball X)).trans (relImage_ball_le f h 0)⟩

theorem len_fill_le (p : 0 < θ) (A Γ Z : K.Sub ι) : len (lat A) (lat Γ ⊔ sub Z ⊔ ball θ) ≤ θ * (exc (Γ ⊔ A) Z - excMod θ Γ Z) := by
  have a := len_sup_eq (lat A) (lat Γ) (sub Z ⊔ ball θ)
  have b := len_mono_left ((sup_comm ..).trans_le (lat_sup_le Γ A)) (sub Z ⊔ ball θ)
  have c := mul_le_mul_of_nonneg_left (reducedExcess_le_excess (Γ ⊔ A) Z p) p.le
  rw [mul_excMod _ _ p] at c
  rw [mul_sub, mul_excMod _ _ p, sup_assoc]
  linarith

theorem len_power_le (p : 0 < τ) (q : 0 ≤ θ) (Γ Z : K.Sub Unit) :
    len (ball τ) (lat Γ ⊔ sub Z ⊔ ball θ) ≤ θ * (1 - rk Z - 2 * excMod (2 * τ) Γ Z + excMod τ Γ Z) := by
  have a {t} (h : 0 < t) : len (ball 0) (lat Γ ⊔ sub Z ⊔ ball t) = t * (1 - rk Z - excMod t Γ Z) := by
    have a := len_eq_of_le_left (lat_le_ball Γ) (sub Z ⊔ ball t)
    have b := excMod_swap ⊤ Z h
    have c := mul_excMod ⊤ Z h
    rw [excMod_of_le le_top, rk_top] at b
    rw [lat_top] at c
    rw [mul_sub, mul_excMod _ _ h, sup_assoc]
    simp only [Nat.card_unique, Nat.cast_one] at b
    nlinarith
  have b := len_sup_twist_add (ball 0) (lat Γ ⊔ sub Z) p.le p.le
  simp only [twist_ball, add_zero, ← two_mul] at b
  rw [a p, a (by positivity)] at b
  have e : 1 - rk Z - 2 * excMod (2 * τ) Γ Z + excMod τ Γ Z = len (ball τ) (lat Γ ⊔ sub Z ⊔ twist τ (ball τ)) / τ := by
    rw [twist_ball, ← two_mul, eq_div_iff p.ne']; linarith
  rw [e]
  obtain l | l := le_total θ τ
  · exact (len_of_le (le_sup_of_le_right (ball_le_ball l))).trans_le (mul_nonneg q (div_nonneg (len_nonneg ..) p.le))
  refine le_trans ?_ ((div_le_iff₀' (p.trans_le l)).1 (len_sup_twist_div_anti _ _ p l))
  rw [twist_ball]
  gcongr
  linarith

end RankTwoForms.Heights.Sections
