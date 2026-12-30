import Gln.GaussianModel.Ramanujan.Module.ProductOfLines.Symmetric

noncomputable section
namespace RamanujanBound.Lines
open CategoryTheory Axes Real Filter
open Complex (arg)
open scoped UpperHalfPlane

variable {r : ℕ} {R : Type} [Ring R] [BigLength R] {z : ℍ} {c j : ℤ} {θ : ℝ} {E : (lines r).Mod R}

variable (r R) in
def stab (z : ℍ) : Stability ((lines r).Mod R) := family r R fun _ => z

theorem stab_Z (z : ℍ) (E : (lines r).Mod R) : (stab r R z).Z E = hilb E.obj fun _ => z := isFamily.Z _ E

theorem exists_mass_le (r : ℕ) (z : ℍ) : ∃ C > (0 : ℝ), ∀ (R : Type) [Ring R] [BigLength R] (E : (lines r).Mod R),
    (stab r R z).mass E ≤ C * ‖E‖ ∧ ‖E‖ ≤ C * (stab r R z).mass E := by
  obtain ⟨C, p, h⟩ := exists_total_le r
  have q := massBound_pos .univ fun _ : Fin r => z
  refine ⟨_, mul_pos p q, fun R _ _ E => ?_⟩
  have k := isFamily.mass (fun _ => z) E
  simp only [stab, id] at k ⊢
  exact ⟨by linear_combination k.1 + massBound .univ (fun _ : Fin r => z) * (h R E).1, by linear_combination (h R E).2 + C * k.2⟩

theorem turns_standard (z : ℍ) : (stab r R z).Turns (standard r R) id (r * π) :=
  ⟨(isFamily.raises _).mono (by simp only [Finset.sum_const, Finset.card_fin, nsmul_eq_mul]; linear_combination (r : ℝ) * (neg_pi_lt_low z).le),
    (isFamily.lowers _).mono (by simp only [Finset.sum_const, Finset.card_fin, nsmul_eq_mul]; linear_combination (r : ℝ) * top_le_pi z)⟩

theorem stab_milnor (z : ℍ) : (stab r R z).Milnor := standard_milnor.of_turns (turns_standard z).symm

variable (R) in
def permCancel (s : Equiv.Perm (Fin r)) : (perm s).push R ⋙ (perm s.symm).push R ≅ 𝟭 _ :=
  (perm s).pushComp R _ (perm (.refl _)) (fun a => by ext; simp) (fun x => by simp [MvPolynomial.rename_rename, Prod.map_comp_map]) ≪≫
    Hom.pushId _ R (fun _ => rfl) fun x => by simp

instance (s : Equiv.Perm (Fin r)) : ((perm s).push R).IsEquivalence := .mk' _ (permCancel R s).symm (permCancel R s.symm)

instance (s : Equiv.Perm (Fin r)) : (FinPart.map ((perm s).push R)).IsEquivalence where
  essSurj := ⟨fun E => have e := ((perm s).push R).objObjPreimageIso E.obj
    ⟨⟨((perm s).push R).objPreimage E.obj, by simpa [isFin] using E.2.of_iso e.symm⟩, ⟨ObjectProperty.isoMk _ e⟩⟩⟩

theorem stab_comap (z : ℍ) (s : Equiv.Perm (Fin r)) : stab r R z = (stab r R z).comap (FinPart.map ((perm s).push R)) :=
  family_perm s.symm _ (fun E => (perm s).cohomologyLength_push₂ R E.obj) _

theorem turns_perm (z : ℍ) (s : Equiv.Perm (Fin r)) : (stab r R z).Turns (stab r R z).toSlicing (FinPart.map ((perm s).push R)).obj 0 :=
  ⟨fun _ _ b => by rw [stab_comap z s] at b; rwa [add_zero], fun _ _ b => by rw [stab_comap z s] at b; rwa [sub_zero]⟩

theorem family_vadd (z : ℍ) (a : Fin r → ℤ) : (family r R fun i => (a i : ℝ) +ᵥ z).toSlicing = (stab r R z).toSlicing.comap (tw R a) :=
  Slicing.ext_below (family_twist a (fun _ => z) fun _ => rfl).1

theorem turns_twist (z : ℍ) (a : Fin r → ℤ) :
    (stab r R z).Turns (stab r R z).toSlicing (FinPart.map ((lines r).twist R a)).obj (4 * (∑ i, |(a i : ℝ)|) / z.im) := by
  have t := (family_twist (R := R) a (fun _ => z) fun _ => rfl).2
  rw [family_vadd, ← mul_div_assoc, mul_comm] at t
  exact ⟨t.1, t.2⟩

theorem stab_vadd (z : ℍ) (c : ℤ) : (stab r R z).toSlicing = (stab r R (-(c : ℝ) +ᵥ z)).toSlicing.comap (tw R fun _ => c) := by
  rw [← family_vadd, vadd_neg_vadd, stab]

theorem sub_const_mem {a} (m : a ∈ box r c) : a - (fun _ => c) ∈ box r 0 := by simp only [mem_box, Pi.sub_apply] at m ⊢; grind

theorem boxCohomologyVanishesAbove_of_below (h : (stab r R z).below θ E) (l : θ < (j + 1) * π + r * arg (1 + c - z)) : BoxCohomologyVanishesAbove c j E.obj := fun a m n k => by
  rw [stab_vadd z c] at h
  have e : low (-(c : ℝ) +ᵥ z) = arg (1 + c - z) := congrArg arg (by simp; ring)
  have k : (j + 1 : ℝ) ≤ n := mod_cast k
  have := standard_below.1 (isFamily.raises _ (Slicing.below_comap _ |>.1 h)) _ (sub_const_mem m) n
    (by simp only [Finset.sum_const, Finset.card_fin, nsmul_eq_mul, e]; linear_combination l + π * k)
  rwa [id, cohomologyLength_twist_lines, sub_add_cancel] at this

theorem boxCohomologyVanishesBelow_of_above (h : (stab r R z).above θ E) (l : (j - 1) * π + r * arg (z - c) ≤ θ) : BoxCohomologyVanishesBelow c j E.obj := fun a m n k => by
  rw [stab_vadd z c] at h
  have e : top (-(c : ℝ) +ᵥ z) = arg (z - c) := congrArg arg (by simp; ring)
  have k : (n + 1 : ℝ) ≤ j := mod_cast k
  have := standard_above.1 (isFamily.lowers _ (Slicing.above_comap _ |>.1 h)) _ (sub_const_mem m) n
    (by simp only [Finset.sum_const, Finset.card_fin, nsmul_eq_mul, e]; linear_combination l + π * k)
  rwa [id, cohomologyLength_twist_lines, sub_add_cancel] at this

theorem BoxCohomologyVanishesAbove.below (h : BoxCohomologyVanishesAbove c j E.obj) (l : j * π + r * arg (z - c) ≤ θ) : (stab r R z).below θ E :=
  (stab r R z).below_iff.2 fun _ k => FinPart.perp_iff.2 (h.perp (boxCohomologyVanishesBelow_of_above k (by angles)) (lt_add_one j))

theorem BoxCohomologyVanishesBelow.upper {X : (lines r).Large R} (h : BoxCohomologyVanishesBelow c j X) (l : θ < j * π + r * arg (1 + c - z)) : (stab r R z).Upper θ X :=
  fun _ k => (boxCohomologyVanishesAbove_of_below k (by angles)).perp h (sub_one_lt j)

theorem BoxCohomologyVanishesBelow.above (h : BoxCohomologyVanishesBelow c j E.obj) (l : θ < j * π + r * arg (1 + c - z)) : (stab r R z).above θ E :=
  Slicing.upper_obj.1 (h.upper l)

theorem exists_point (r : ℕ) (c : ℤ) (v : ℝ) {ε : ℝ} (h : 0 < ε) :
    ∃ (z : ℍ) (c' : ℤ), v ≤ z.im ∧ c ≤ c' ∧ r * arg (z - c) < ε ∧ -ε < r * arg (1 + c' - z) := by
  have t (w : ℂ) : Tendsto (fun n : ℕ => r * arg (n + w)) atTop (nhds 0) := by
    have := ((Complex.continuousAt_arg (by simp)).tendsto.comp ((tendsto_const_div_atTop_nhds_zero_nat w).const_add 1)).const_mul (r : ℝ)
    simp only [add_zero, Complex.arg_one, mul_zero, Function.comp] at this
    refine this.congr' ((eventually_gt_atTop 0).mono fun n p => congrArg _ ?_)
    rw [← Complex.arg_real_mul _ (Nat.cast_pos.2 p)]; simp [mul_add, mul_div_cancel₀, p.ne']
  let w : ℂ := ⟨0, max v 1⟩
  obtain ⟨n, a, b⟩ := (((t w).eventually_lt_const h).and ((t (1 - w)).eventually_const_lt (neg_lt_zero.2 h))).exists
  refine ⟨⟨n + w + c, by simp [w]⟩, c + 2 * n, by simp [w], by omega, by simpa using a, b.trans_eq ?_⟩
  congr 2; push_cast; ring

end RamanujanBound.Lines
