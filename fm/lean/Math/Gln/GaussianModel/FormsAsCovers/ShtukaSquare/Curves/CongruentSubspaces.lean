import Gln.GaussianModel.FormsAsCovers.ShtukaSquare.Curves.Jets
noncomputable section
namespace FormsAsCovers.Blur.Curves
open Grand GaussianFoundations GaussianFoundations.Laurent GaussianFoundations.Galois QuaternionForms Set Filter Topology MeasureTheory
open Maass (Profile)
variable {E E' : Type} [VField E] [VField E'] {η ε ε' : ℝ} {a e p Λ : E} {X X' Y Y' Z : (lin E).Sub Unit}

@[simp] theorem length_map (φ : E →ᵥ E') : length η (linEmb φ.toOpHom X) (φ a) = length η X a := by simp [length]

theorem IsProj.along (h : IsProj e) (k : ProjAlong X p) (l : X ≤ ran e) : ProjAlong (X ⊔ ran (1 - e)) (p * e) := by
  have q := (h.quot k l).1
  have a := (ran_le_idem h.idem).1 (k.ker.le.trans l)
  refine ⟨q.int, q.idem, le_antisymm ?_ (sup_le ?_ ?_)⟩
  · rw [← k.ker]; exact ran_le_sup.2 ⟨e, 1, by noncomm_ring⟩
  · rw [← k.ker, ran_le_idem q.compl.idem, sub_mul, mul_assoc, a]; simp [mul_sub, k.idem]
  rw [ran_le_idem q.compl.idem, sub_mul, mul_assoc]; simp [mul_sub, h.idem]

theorem IsProj.corank (h : IsProj e) (l : X ≤ ran e) : 1 - rk (X ⊔ ran (1 - e)) = ‖e‖ - rk X :=
  have ⟨_, k⟩ := exists_projAlong X
  (h.along k l).rank.symm.trans (h.quot k l).2

theorem IsProj.map (h : IsProj e) (φ : E →ᵥ E') : IsProj (φ e) := ⟨by simpa using h.int, by rw [← map_mul, h.idem]⟩

variable [P : Fact (0 < η)]

theorem IsProj.length_sup (h : IsProj e) (l : X ≤ ran e) (o : X ⫫ Y) (o' : e ⫫ Y) (k : ran Λ ≤ ran e) : length η (X ⊔ ran (1 - e) ⊔ Y) Λ = length η (X ⊔ Y) Λ := by
  obtain ⟨p, hp, op⟩ := exists_projAlong_apart o
  rw [Curves.length_sup (h.along hp l) (by apart), Curves.length_sup hp op.symm, mul_assoc, (ran_le_idem h.idem).1 k]

namespace Inside

omit P in
theorem mono (h : Inside η ε X Y) (l : ε ≤ ε') : Inside η ε' X Y := fun _ k => (h _ k).trans l

omit P in
theorem of_map (φ : E →ᵥ E') (h : Inside η ε (linEmb φ.toOpHom X) (linEmb φ.toOpHom Y)) : Inside η ε X Y := fun Λ k => by
  simpa using h (φ Λ) ⟨by simpa using k.int, by simpa using (linEmb φ.toOpHom).mono k.le⟩

theorem of_excess_le₂ (h : exc X Y ≤ ε) : Inside η ε X Y := fun _ k => Curves.length_le.trans ((excess_mono₃ k.le le_rfl).trans h)

theorem of_proj (i : e * e = e) (h : length η Y e ≤ ε) : Inside η ε (ran e) Y := fun Λ k => by
  obtain ⟨p, hp⟩ := exists_projAlong Y
  rw [length_eq hp] at h ⊢
  rw [← (ran_le_idem i).1 k.le, ← mul_assoc]; exact (size_mul_le_left k.int _).trans h

theorem le (h : Inside η ε X Y) (i : 0 ≤ v Λ) : length η Y Λ ≤ length η X Λ + ε := by
  have o (X : (lin E).Sub Unit) : X ⫫ ran (1 : E) := by apart
  simpa using h.length_le (o X) (o Y) ⟨i, by simp⟩

theorem trans (h : Inside η ε X Y) (k : Inside η ε' Y Z) : Inside η (ε + ε') X Z := fun Λ l => by linarith [k.le l.int, h Λ l]

theorem symm (h : Inside η ε X Y) (r : rk X = rk Y) : Inside η ε Y X := fun Λ l => by
  obtain ⟨p, hp⟩ := exists_projAlong X
  obtain ⟨q, hq⟩ := exists_projAlong Y
  have ip : IsProj p := ⟨hp.int, hp.idem⟩
  have iq : IsProj q := ⟨hq.int, hq.idem⟩
  obtain ⟨w, iw, e⟩ := ip.exists_square (η := η) Λ
  have a := h ((1 - p) * (1 - Λ * w)) ⟨v_mul_nonneg ip.compl.int (Valued.Basic.int_one_sub (v_mul_nonneg l.int iw)), (ran_mul_le ..).trans hp.ker.le⟩
  have b := iq.compl.size_le (η := η) (int_add (v_mul_nonneg (v_mul_nonneg hp.int l.int) iw) ip.compl.int)
  rw [length_eq hq] at a
  have c := (size_add_le ..).trans (add_le_add a b)
  rw [show _ + (1 - q) * _ = p * Λ * w + (1 - p) - q * Λ * w by noncomm_ring, hq.ran_le.1 l.le, zero_mul, sub_zero, ← rk_ran, hq.ker] at c
  rw [length_eq hp]; linarith [hp.rank]

theorem sup_compl (h : Inside η ε X Y) (k : IsProj e) (x : X ≤ ran e) (y : Y ≤ ran e) : Inside η ε (X ⊔ ran (1 - e)) (Y ⊔ ran (1 - e)) := fun Λ l => by
  obtain ⟨p, hp⟩ := exists_projAlong X
  obtain ⟨q, hq⟩ := exists_projAlong Y
  rw [length_eq (k.along hq y), mul_assoc, ← length_eq hq]
  exact h _ ⟨v_mul_nonneg k.int l.int, hp.ran_le.2 (mul_assoc p e Λ ▸ (k.along hp x).ran_le.1 l.le)⟩

theorem sup_right (h : Inside η ε X Y) (x : X ⫫ Z) (y : Y ⫫ Z) : Inside η (ε * (1 - rk Z)) (X ⊔ Z) (Y ⊔ Z) := fun Λ l => by
  obtain ⟨p, hp, o⟩ := exists_projAlong_apart (x.prod y).symm
  obtain ⟨a, b⟩ := apart_prod.1 o
  have k := h.length_le (Z := ran p) (by apart) (by apart) ⟨v_mul_nonneg hp.int l.int, ran_mul_le ..⟩
  rw [← length_sup hp a.symm, ← length_sup hp b.symm, rk_ran, hp.rank, sup_comm Z, sup_comm Z] at k
  linarith [of_excess_le₂ (η := η) (ε := 0) (Y := X ⊔ Z) (by simp) Λ l]

end Inside
end FormsAsCovers.Blur.Curves
