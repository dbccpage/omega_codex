import Gln.GaussianModel.Ramanujan.BaseChange.HeckeOperators
import Gln.GaussianModel.Ramanujan.Primitive.DualLattice
import Gln.GaussianModel.Ramanujan.Primitive.CyclicLatticeQuotients

set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace RamanujanBound.Change.Lemma
open MvPolynomial RamanujanBound.Lat Finset
variable {n d j : ℕ} {h : Hecke n} {O K : Type} [CommRing O] [Field K] [Algebra O K] [IsDomain O] [IsDiscreteValuationRing O] [IsFractionRing O K]
  [Finite (IsLocalRing.ResidueField O)] {f : Lat O K n → ℂ} {A D : Lat O K n}

@[irreducible] def rise : Hecke n →ₐ[ℂ] Module.End ℂ (Lat O K n → ℂ) := ((LinearEquiv.funCongrLeft ℂ ℂ dualEquiv).conjAlgEquiv ℂ).toAlgHom.comp (act O)

theorem rise_apply : rise h f A = act O h (fun B => f B.dual) A.dual := by rw [rise]; rfl

theorem rise_gen : rise (gen n j) f A = ((√(residues O : ℝ) : ℝ) ^ (j * (n - j)) : ℂ)⁻¹ * ∑ B ∈ up j A, f B := by
  rw [rise_apply, act_gen, step_apply]
  exact congrArg _ (sum_equiv dualEquiv (by simp [dual_mem_down]) (by simp)).symm

theorem rise_smul (g : GL (Fin n) K) : rise h f (g • A) = rise h (fun B => f (g • B)) A := by
  simp only [rise_apply, dual_smul, ← act_smul]; rfl

theorem rise_eq_zero (e : HasDegree d h) : (∀ B ∈ above d A, f B = 0) → rise h f A = 0 := by
  simp only [mem_above, and_imp]
  exact degree_induction (Q := fun d h => ∀ f (A : Lat O K n), (∀ B, A ≤ B → B.level = A.level + d → f B = 0) → rise h f A = 0)
    (fun r f A z => by simp [z A]) (by simp)
    (fun j f A z => by rw [← gen_succ, rise_gen, (up ..).sum_eq_zero fun B m => z B (mem_up.1 m).1 (mem_up.1 m).2.2, mul_zero])
    (fun _ _ _ p q f A z => by simp [p f A z, q f A z])
    (fun _ _ _ _ p q f A z => by rw [map_mul]; exact p _ A fun B l b => q f B fun C k c => z C (l.trans k) (by omega)) e f A

theorem exists_kernel {ι : Type} {s : Finset ι} (T : (ι → ℂ) →ₗ[ℂ] ℂ) (z : ∀ f, (∀ B ∈ s, f B = 0) → T f = 0) :
    ∃ k : ι → ℂ, ∀ f, T f = ∑ B ∈ s, k B * f B := by
  classical
  exact ⟨fun B => T (Pi.single B 1), fun f => by
    have := z (f - ∑ B ∈ s, f B • Pi.single B 1) (by simp +contextual [Pi.single_apply])
    rw [map_sub, sub_eq_zero] at this
    simp [this, mul_comm]⟩

theorem rise_above (e : HasDegree d h) (A : Lat O K n) : ∃ k : _ → ℂ, ∀ f, rise h f A = ∑ B ∈ above d A, k B * f B :=
  exists_kernel (.proj A ∘ₗ rise h) fun _ => rise_eq_zero e

theorem rise_finite (h : Hecke n) (A : Lat O K n) : ∃ (s : Finset _) (k : _ → ℂ), ∀ f, rise h f A = ∑ B ∈ s, k B * f B := by
  refine .imp (fun _ => exists_kernel (.proj A ∘ₗ rise h)) ?_
  classical
  induction h using MvPolynomial.induction_on' with
  | monomial m r => exact ⟨_, fun _ => rise_eq_zero (isWeightedHomogeneous_monomial _ m r rfl)⟩
  | add _ _ p q => obtain ⟨⟨s, p⟩, t, q⟩ := And.intro p q; exact ⟨s ∪ t, fun f z => by simp_all⟩

def turn (h : Hecke n) : Hecke n := adjoint (map (starRingEnd ℂ) h)

theorem degree_turn (e : HasDegree d h) : HasDegree ((n - 1) * d) (turn h) := degree_adjoint fun _ ne => e (by simpa [coeff_map] using ne)

theorem turn_square : turn (square h) = square (turn h) := by
  have (j : ℕ) : map (starRingEnd ℂ) (gen n j) = gen n j := by cases j <;> simp [gen, apply_dite (MvPolynomial.map _)]
  rw [turn, turn, ← adjoint_square]
  congr 1
  induction h using MvPolynomial.induction_on <;> simp_all [square]

theorem act_eq_rise (e : HasDegree d h) : act O h f A = rise (turn h) f (A.scale d) := by
  have top (k : ℕ) (f) (A : Lat O K n) : rise (gen n n ^ k) f (A.scale k) = f A := by
    induction k with
    | zero => simp
    | succ k ih => simpa [pow_succ', rise_gen] using ih
  refine degree_induction (Q := fun d h => ∀ f (A : Lat O K n), act O h f A = rise (turn h) f (A.scale d)) (by simp [turn]) (by simp [turn])
    (fun j f A => ?_) (by simp +contextual [turn]) (fun d e h h' p q f A => ?_) e f A
  · rw [turn, map_X, adjoint_X, mul_comm, map_mul, Module.End.mul_apply, Nat.cast_succ, add_comm (j : ℤ), ← scale_scale, top, rise_gen, act_X, step_apply,
      down_eq_up (Nat.add_sub_of_le j.2), Nat.sub_sub_self j.2, mul_comm (j.1 + 1)]
  simp only [turn, map_mul, Module.End.mul_apply] at p q ⊢
  rw [p, Nat.cast_add, ← scale_scale, _root_.funext (q f)]
  exact (rise_smul _).symm

variable (n) in
def euler (x : ℂ) : Hecke n := ∑ j ∈ range (n + 1), (-x) ^ j • gen n j

theorem value_euler (α : Fin n → ℂ) (x) : value α (euler n x) = ∏ i, (1 + -x * α i) := by
  rw [prod_one_add, sum_powerset]; simp only [euler, map_sum, map_smul, value_gen, smul_eq_mul, ← esym_scale]; simp [esym]

def moebius (A B : Lat O K n) : ℂ := (residues O : ℂ) ^ (index A B).choose 2 * (-1) ^ index A B

theorem sum_moebius (l : D ≤ A.scale (-1)) :
    ∑ B ∈ Icc A D, moebius A B * f B = ∑ j ∈ range (n + 1), (residues O : ℂ) ^ j.choose 2 * (-1) ^ j * ∑ B ∈ between A D (A.level + j), f B := by
  rw [← sum_fiberwise_of_maps_to (g := index A) (t := range (n + 1)) fun B m => by
    have := level_mono ((mem_Icc.1 m).2.trans l); simp [level_eq_add (mem_Icc.1 m).1] at this; simp; omega]
  refine sum_congr rfl fun j _ => ?_
  rw [mul_sum, between, filter_congr (p := fun B => level B = _) (q := (index A · = j)) fun B m => by simp [level_eq_add (mem_Icc.1 m).1]]
  exact sum_congr rfl (by simp +contextual [moebius])

theorem moebius_eq_zero (lt : A < D) (l : D ≤ A.scale (-1)) : ∑ B ∈ Icc A D, moebius A B = 0 := by
  have e := level_eq_add lt.le
  have := prod_eq_sum_qBinom (residues O : ℂ) (-1) (n := index A D) (N := n) (by simpa [e] using level_mono l)
  rw [prod_eq_zero (i := 0) (by simpa [e] using level_strictMono lt) (by simp)] at this
  simpa [card_between_eq_qBinom lt.le (scale_le_iff.2 l) e rfl, mul_right_comm _ ((-1 : ℂ) ^ _), ← this] using sum_moebius (f := 1) l

open Classical in
theorem rise_euler {G : Lat O K n → Prop} (anti : Antitone G) (out : ¬D ≤ A) (inv : ∀ B, A ≤ B → G B → G (B ⊔ D)) :
    rise (euler n ((√(residues O : ℝ) : ℝ) ^ (n - 1))) (fun B => if G B then 1 else 0) A = 0 := by
  let C := A.scale (-1) ⊓ (A ⊔ D)
  have lt : A < C := (le_inf (le_scale_neg_one A) le_sup_left).lt_of_ne fun e => out <| left_eq_sup.1 <| (gens_eq_zero le_sup_left).1 <| by
    simpa [← e] using gens_eq' (le_sup_left (a := A) (b := D))
  have maps {T} (m : C ≤ T) (B) (k : B ∈ Icc A T) : B ⊔ C ∈ Icc C T := mem_Icc.2 ⟨le_sup_right, sup_le (mem_Icc.1 k).2 m⟩
  have zero (k : ℕ) : ∀ T ∈ Icc C (A.scale (-1)), T.level < C.level + k → ∑ B ∈ Icc A (A.scale (-1)) with B ⊔ C = T, moebius A B = 0 := by
    induction k with
    | zero => exact fun T m l => absurd (level_mono (mem_Icc.1 m).1) (by omega)
    | succ k ih =>
      intro T m l
      rw [mem_Icc] at m
      rw [← moebius_eq_zero (lt.trans_le m.1) m.2, ← sum_eq_single_of_mem (f := fun T => ∑ B ∈ Icc A (A.scale (-1)) with B ⊔ C = T, moebius A B) T
        (right_mem_Icc.2 m.1) fun S a ne => ih S (Icc_subset_Icc_right m.2 a) (by have := level_strictMono ((mem_Icc.1 a).2.lt_of_ne ne); omega),
        ← sum_fiberwise_of_maps_to (maps m.1)]
      refine sum_congr rfl fun S a => sum_congr (Finset.ext fun B => ?_) fun _ _ => rfl
      simp only [mem_filter, mem_Icc, and_congr_left_iff] at a ⊢
      rintro rfl; simp [le_sup_left.trans a.2, le_sup_left.trans (a.2.trans m.2)]
  trans ∑ B ∈ Icc A (A.scale (-1)), moebius A B * if G B then 1 else 0
  · simp only [sum_moebius le_rfl, euler, map_sum, map_smul, LinearMap.sum_apply, Finset.sum_apply, LinearMap.smul_apply, Pi.smul_apply, rise_gen, smul_eq_mul, ← mul_assoc]
    refine sum_congr rfl fun j m => congrArg (· * _) ?_
    have e : (n - 1) * j = 2 * j.choose 2 + j * (n - j) := by
      rw [Nat.choose_two_right, Nat.mul_div_cancel' j.even_mul_pred_self.two_dvd, ← mul_add, mul_comm, mul_eq_mul_left_iff]; grind
    have s : (residues O : ℂ) = (√(residues O : ℝ) : ℝ) ^ 2 := by norm_cast; simp
    rw [mul_inv_eq_iff_eq_mul₀ (pow_ne_zero _ (by simpa using (one_lt_residues O).ne_bot)), neg_pow, ← pow_mul, e, s]; ring
  rw [← sum_fiberwise_of_maps_to (maps inf_le_left)]
  refine sum_eq_zero fun T m => .trans ?_ (mul_eq_zero_of_left (zero ((T.level - C.level).toNat + 1) T m (by omega)) (if G T then 1 else 0))
  refine (sum_congr rfl fun B a => ?_).trans (sum_mul ..).symm
  obtain ⟨k, rfl⟩ := mem_filter.1 a
  exact congrArg _ (if_congr ⟨fun g => anti (sup_le le_sup_left (inf_le_right.trans (sup_le_sup_right (mem_Icc.1 k).1 D))) (inv B (mem_Icc.1 k).1 g),
    anti le_sup_left⟩ rfl rfl)

end RamanujanBound.Change.Lemma
