import Gln.GaussianModel.RankTwo.Automorphic.Adelic.Group

noncomputable section
namespace Automorphic.Existence
open NumberField GaussianFoundations.Ideles RankTwoForms.Statement
open Matrix.GeneralLinearGroup (upperRightHom)
attribute [-simp] Valued.toNormedField.norm_le_one_iff Valued.toNormedField.norm_lt_one_iff Valued.toNormedField.norm_le_iff
variable {F : Type} [Field F] [NumberField F] {v : Place F} {k : GAt v} {ϖ : (v.adicCompletion F)ˣ}

theorem norm_det_le (h : ∀ i j, ‖k.1 i j‖ ≤ 1) : ‖k.1.det‖ ≤ 1 := by
  grw [Matrix.det_fin_two, norm_sub_le_max, norm_mul, norm_mul, h, h, h, h]; simp

theorem mem_top_iff : k ∈ localLevel v ⊤ ↔ (∀ i j, ‖k.1 i j‖ ≤ 1) ∧ ‖k.1.det‖ = 1 := by
  refine mem_localLevel_top.trans (and_congr_right fun a => ⟨fun b => ?_, fun b => ?_⟩)
  · have : ‖k.1.det‖ * ‖k⁻¹.1.det‖ = 1 := by rw [← norm_mul, ← Matrix.det_mul, k.mul_inv]; simp
    nlinarith [norm_det_le a, norm_det_le b, norm_nonneg k.1.det]
  · simp [Matrix.inv_def, Matrix.adjugate_fin_two, a, b]

def digit (b : 𝓞 F ⧸ v.asIdeal) : v.adicCompletion F := algebraMap F _ (b.out : 𝓞 F)

theorem exists_digit {x : v.adicCompletion F} (h : ‖x‖ ≤ 1) : ∃ b, ‖x - digit b‖ < 1 := by
  obtain ⟨a, near⟩ := exists_int_near v h one_pos
  refine ⟨.mk _ a, norm_sub_lt near ?_⟩
  simpa only [map_sub] using! (norm_int_lt_iff v ((Ideal.Quotient.mk v.asIdeal a).out - a)).2 (Ideal.Quotient.eq_zero_iff_mem.1 (by simp))

theorem exists_slope {a b c d : v.adicCompletion F} (p : ‖b‖ ≤ 1) (q : ‖c‖ ≤ 1) (r : ‖d‖ = 1) (s : ‖a * d - b * c‖ < 1) :
    ∃ t, ‖a - digit t * c‖ < 1 ∧ ‖b - digit t * d‖ < 1 := by
  have n : d ≠ 0 := by rintro rfl; simp at r
  obtain ⟨t, l⟩ := exists_digit (x := b / d) (by simpa [r])
  rw [div_sub' n, norm_div, r, div_one, mul_comm] at l
  refine ⟨t, lt_of_eq_of_lt ?_ (norm_sub_lt (a := a * d) (c := digit t * d * c) s ?_), l⟩
  · rw [mul_right_comm, ← sub_mul, norm_mul, r, mul_one]
  · grw [← sub_mul, norm_mul, q, mul_one, norm_sub_rev]; exact l

def coset (ϖ : (v.adicCompletion F)ˣ) (i : Option (𝓞 F ⧸ v.asIdeal)) : GAt v :=
  i.elim (diagonalGL 1 ϖ) fun b => upperRightHom (digit b) * diagonalGL ϖ 1

@[simp] theorem det_coset (i) : (coset ϖ i).1.det = ϖ := by cases i <;> simp [coset]

theorem inv_coset_mul (i) (k : GAt v) : ((coset ϖ i)⁻¹ * k).1 = i.elim !![k.1 0 0, k.1 0 1; k.1 1 0 / ϖ, k.1 1 1 / ϖ] fun b =>
    !![(k.1 0 0 - digit b * k.1 1 0) / ϖ, (k.1 0 1 - digit b * k.1 1 1) / ϖ; k.1 1 0, k.1 1 1] := by
  rw [Units.val_mul, Units.inv_mul_eq_iff_eq_mul]
  cases i <;> simpa [coset, mul_div_cancel₀] using k.1.eta_fin_two

variable (u : ‖ϖ.1‖ = (pnorm v : ℝ)⁻¹)
include u

theorem norm_div_le_one {x : v.adicCompletion F} : ‖x / ϖ‖ ≤ 1 ↔ ‖x‖ < 1 := by
  rw [norm_div, div_le_one (norm_pos_iff.2 ϖ.ne_zero), u, norm_lt_one_iff]

theorem exists_coset (a : ∀ i j, ‖k.1 i j‖ ≤ 1) (d : ‖k.1.det‖ = ‖ϖ.1‖) : ∃ i, (coset ϖ i)⁻¹ * k ∈ localLevel v ⊤ := by
  suffices ∃ t, ∀ i j, ‖((coset ϖ t)⁻¹ * k).1 i j‖ ≤ 1 from this.imp fun i h => mem_top_iff.2 ⟨h, by simp [d]⟩
  have s := norm_lt_one_iff.2 (d.trans u).le
  rw [Matrix.det_fin_two] at s
  suffices ‖k.1 1 0‖ < 1 ∧ ‖k.1 1 1‖ < 1 ∨ ∃ t, ‖k.1 0 0 - digit t * k.1 1 0‖ < 1 ∧ ‖k.1 0 1 - digit t * k.1 1 1‖ < 1 by
    simp only [inv_coset_mul]; simpa [Option.exists, a, norm_div_le_one u, -norm_div]
  obtain e | l := (a 1 1).eq_or_lt
  · exact .inr (exists_slope (a ..) (a ..) e s)
  obtain e | l' := (a 1 0).eq_or_lt
  exacts [.inr ((exists_slope (a ..) (a ..) e ((norm_sub_rev ..).trans_lt s)).imp fun _ => .symm), .inl ⟨l', l⟩]

theorem coset_inj {i j} (h : (coset ϖ i)⁻¹ * coset ϖ j ∈ localLevel v ⊤) : i = j := by
  have a := (mem_top_iff.1 h).1
  rw [inv_coset_mul] at a
  obtain _ | b := i <;> obtain _ | c := j
  · rfl
  · simpa [coset] using (norm_div_le_one u).1 (a 1 1)
  · simpa [coset] using (norm_div_le_one u).1 (a 0 0)
  have : ‖digit c - digit b‖ < 1 := by simpa [coset] using (norm_div_le_one u).1 (a 0 1)
  simpa using (Ideal.Quotient.eq.2 ((norm_int_lt_iff v (c.out - b.out)).1 (by simpa only [map_sub] using! this))).symm

theorem exists_perm (m : k ∈ localLevel v ⊤) : ∃ σ : Equiv.Perm _, ∀ i, (coset ϖ (σ i))⁻¹ * (k * coset ϖ i) ∈ localLevel v ⊤ := by
  obtain ⟨a, d⟩ := mem_top_iff.1 m
  have l := (norm_lt_one_iff.2 u.le).le
  have b (b : 𝓞 F ⧸ v.asIdeal) : ‖digit b‖ ≤ 1 := norm_int_le ..
  choose σ s using fun i => exists_coset (k := k * coset ϖ i) u (norm_entry_mul a (by cases i <;> simp [coset, l, b])) (by simp [d])
  refine ⟨.ofBijective σ (Finite.injective_iff_bijective.1 fun i j e => coset_inj u ?_), s⟩
  simpa [e, mul_assoc] using mul_mem (inv_mem (s i)) (s j)

end Automorphic.Existence
