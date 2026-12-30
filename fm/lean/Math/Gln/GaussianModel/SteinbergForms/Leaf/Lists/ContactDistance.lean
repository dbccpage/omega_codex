import Gln.GaussianModel.SteinbergForms.Leaf.Lists.NefGridWeight
import Gln.GaussianModel.SteinbergForms.Leaf.PotentialTheory.NearbyLegs

noncomputable section

namespace SteinbergForms.Leaf.Grids

open Filter Topology Matrix Potential
open SteinbergRankThree.Datum (ℓ)
open Roots (log)
open scoped NNReal

section
variable {R R' : Type} [CommRing R] [CommRing R'] {m : ℕ} (k : Fin 2) (T M M' : Matrix (Fin (m + 1)) (Fin (m + 1)) R) (a : Fin m → R) (f : R →+* R')

def line (i : Fin (m + 1)) : Fin (m + 1) → R := if k = 0 then M i else (M.adjugate · i)

def meet (i i' j l : Fin (m + 1)) : R := if k = 0 then M i j * M' i' l - M i l * M' i' j else M' i' ⬝ᵥ (M.adjugate · i)

def offset (i : Fin (m + 1)) (j : Fin m) : R := (T j.succ - a j • T 0) ⬝ᵥ line k M i

theorem map_adjugate_apply (i j) : f (M.adjugate i j) = (M.map f).adjugate i j := congr($(f.map_adjugate M) i j)

theorem map_line (i j) : f (line k M i j) = line k (M.map f) i j := by unfold line; split <;> simp [map_adjugate_apply]

theorem map_meet (i i' j l) : f (meet k M M' i i' j l) = meet k (M.map f) (M'.map f) i i' j l := by unfold meet; split <;> simp [dotProduct, map_adjugate_apply]

theorem map_offset (i j) : f (offset k T M a i j) = offset k (T.map f) (M.map f) (f ∘ a) i j := by simp [offset, dotProduct, map_line]

theorem meet_eq_zero (u : IsUnit T) (d : k ≠ 0 → M'.det = 0) {i i' j l} (r : IsRegular (line k M i l)) (r' : IsRegular (line k M' i' j))
    (h : ∀ i j, offset k T M a i j = 0) : (∀ i i' j l, meet k M M' i i' j l = 0) ↔ ∀ i j, offset k T M' a i j = 0 := by
  have kill (n : k ≠ 0) (i) : M' *ᵥ line k M' i = 0 := funext fun r => by simpa [d n, line, n] using! congr($(M'.mul_adjugate) r i)
  have cross (n : k ≠ 0) {w} (e : M' *ᵥ w = 0) : line k M' i' j • w = w j • line k M' i' := by
    have : M'.updateRow i' (Pi.single j 1) *ᵥ (line k M' i' j • w - w j • line k M' i') = 0 := by
      rw [updateRow_mulVec, mulVec_sub, mulVec_smul, mulVec_smul, e, kill n]; simp [mul_comm]
    replace := congr((M'.updateRow i' (Pi.single j 1)).adjugate *ᵥ $this)
    rw [mulVec_mulVec, adjugate_mul, ← adjugate_apply, smul_mulVec, one_mulVec] at this
    exact sub_eq_zero.1 (funext fun x => r'.left (by simpa [line, n] using congrFun this x))
  refine ⟨fun H => ?_, fun H x y s t => ?_⟩
  · obtain ⟨c, reg, e⟩ : ∃ c, IsRegular c ∧ ∀ x, ∃ b : R, c • line k M' x = b • line k M i := by
      by_cases n : k = 0
      · exact ⟨_, r, fun x => ⟨M' x l, funext fun s => by simpa [meet, line, n, sub_eq_zero, mul_comm] using H i x l s⟩⟩
      have e := cross n (w := line k M i) (funext fun x => by simpa [meet, line, n] using! H i x 0 0)
      refine ⟨line k M i j * line k M' i' j, .mul (.of_mul_left (b := line k M' i' l) ?_) r', fun x => ⟨line k M' x j * line k M' i' j, ?_⟩⟩
      exacts [(congrArg _ (congrFun e l)).mp (r'.mul r), by rw [mul_smul, mul_smul, e, cross n (kill n x), smul_comm]]
    intro x s
    obtain ⟨b, e⟩ := e x
    exact reg.left (show c * _ = c * 0 by rw [offset, ← smul_eq_mul, ← dotProduct_smul, e, dotProduct_smul, ← offset, h]; simp)
  obtain ⟨q, e⟩ := mulVec_surjective_iff_isUnit.2 u (Fin.cons 1 a)
  have par {M i} (h : ∀ j, offset k T M a i j = 0) : ∃ c : R, line k M i = c • q := ⟨T 0 ⬝ᵥ line k M i, mulVec_injective_of_isUnit u <| by
    rw [mulVec_smul, e]; ext s; exact s.cases (by simp [mulVec]) fun s => by simpa [offset, mulVec, sub_eq_zero, mul_comm] using h s⟩
  obtain ⟨b, p⟩ := par (h x)
  by_cases n : k = 0
  · obtain ⟨c, q⟩ := par (H y)
    simp only [line, meet, n, ↓reduceIte] at p q ⊢; simp [p, q]; ring
  obtain ⟨c, e⟩ := par (H i')
  have := congrFun (kill n i') y
  rw [e, mulVec_smul] at this; rw [e] at r'
  replace : M' y ⬝ᵥ q = 0 := (IsRegular.of_mul_left r').left (this.trans (mul_zero _).symm)
  simp only [line, meet, n, ↓reduceIte] at p ⊢; simp [p, this]

end

variable [SteinbergRankThree.Datum] {m : ℕ} {S : Type} (v : Vertex m) {B : Set (Pt (m + 1))} {η : ℝ≥0} {z z' : Pt (m + 1)}

def Alike (z z' : Pt (m + 1)) (η : ℝ≥0) : Prop := ∀ k f, (z'.side k).leg f ≤ max ((z.side k).leg f) (η * gauss (z.side k).size f)

theorem eventually_alike (b : Bounded B) {ε} (p : 0 < ε) :
    ∀ᶠ r in 𝓝 0, ∀ z ∈ B, ∀ z' ∈ B, ‖z'.base - z.base‖₊ ≤ r → ∀ η ≥ ε, Alike z z' η ∧ Alike z' z η := by
  obtain ⟨c, o, t, q, _, h⟩ := hasBoundedRange_side (l := 𝓟 B) (z := id) b (mem_principal_self B) 1
  obtain ⟨j, l⟩ := NNReal.exists_pow_lt_of_lt_one p (powNeg_lt_one_iff.2 q)
  filter_upwards [(NNReal.continuous_coe.tendsto 0).eventually_lt_const (lt_min o (pow_pos o (ℓ ^ j)))] with r small z i z' i' d η le
  suffices ∀ z ∈ B, ∀ z' : Pt (m + 1), ‖z'.base - z.base‖ ≤ r → Alike z z' η from ⟨this z i z' d, this z' i' z ((norm_sub_rev ..).trans_le d)⟩
  intro z i z' d k f
  by_cases n : k = 0; · simp [Shtuka.side, n]
  simp only [eventually_principal, id, Shtuka.side, one_ne_zero, ↓reduceIte] at h
  obtain ⟨a, s, -⟩ := h z i
  obtain ⟨x, y⟩ := lt_min_iff.1 ((norm_sub_rev ..).trans_lt (d.trans_lt small))
  simp only [Shtuka.side, n, ↓reduceIte]
  exact (leg_le_max (k := j) (Roots.ne_of_log (b.log_ne i)) (NNReal.coe_inj.2 (nn_eq_of_lt (a := z.base) (b := z'.base) (x.trans_le a))) (by grw [y, a]) f).trans (by grw [← s, l, le])

def Within (a : Fin 2 × Fin m → Curve) (η : ℝ≥0) (k : Fin 2) (z : Pt (m + 1)) : Prop := ∀ i : Fin m, ‖z.form k (v.row k i.succ - a (k, i) • v.row k 0)‖₊ ≤ η * v.metric k z

def Meets (η : ℝ≥0) (k : Fin 2) (z z' : Pt (m + 1)) : Prop := ∀ i i' j l, (z.side k).leg (meet k z.mat z'.mat i i' j l) ≤ η

private theorem family (b : Bounded B) (k) {z z' : S → Pt (m + 1)} {a : S → Fin 2 × Fin m → Curve} {η : S → ℝ≥0} {i i' j l c} (p : 0 < c)
    (mem : ∀ s, z s ∈ B) (mem' : ∀ s, z' s ∈ B) (int : ∀ s j ρ, gauss ρ (a s j) ≤ 1) (alike : ∀ s, Alike (z s) (z' s) (η s) ∧ Alike (z' s) (z s) (η s))
    (h : ∀ s, Within v (a s) (η s) k (z s)) (r : ∀ s, c ≤ ((z s).side k).leg ((z s).column k i l)) (r' : ∀ s, c ≤ ((z' s).side k).leg ((z' s).column k i' j)) :
    (∀ᶠ C in atTop, ∀ s, Meets (C * η s) k (z s) (z' s)) ↔ ∀ᶠ C in atTop, ∀ s, Within v (a s) (C * η s) k (z' s) := by
  have up {f : S → ℝ≥0} (C) (h : ∀ s, f s ≤ C * η s) : ∀ᶠ C in atTop, ∀ s, f s ≤ C * η s := (eventually_ge_atTop C).mono fun _ l s => by grw [h, l]
  let H := (circleBoundedFamilies (⊤ : Filter S)).toSubring
  let ev (s) : H →+* Curve := (Pi.evalRingHom _ s).comp H.subtype
  have bdd {z : S → _} (mem : ∀ s, z s ∈ B) (f : H) := (hasBoundedRange_side b (.of_forall mem) k).bdd f.2
  obtain ⟨R, _, π, onto, zero⟩ : ∃ (R : Type) (_ : CommRing R) (π : H →+* R), Function.Surjective π ∧
      ∀ f, π f = 0 ↔ ∀ᶠ C in atTop, ∀ s, ((z s).side k).leg (ev s f) ≤ C * η s := by
    let I : Ideal H :=
      { carrier := {f | ∀ᶠ C in atTop, ∀ s, ((z s).side k).leg (ev s f) ≤ C * η s}
        zero_mem' := by simp
        add_mem' x y := (x.and y).mono fun _ h s => by rw [map_add]; exact Valuation.map_add_le _ (h.1 s) (h.2 s)
        smul_mem' f g x := by
          obtain ⟨⟨C, x⟩, D, y⟩ := And.intro x.exists (bdd mem f)
          exact up (D * C) fun s => by rw [smul_eq_mul, map_mul, map_mul, mul_assoc]; exact mul_le_mul' (y s).2 (x s) }
    exact ⟨_, _, Ideal.Quotient.mk I, Ideal.Quotient.mk_surjective, fun _ => Ideal.Quotient.eq_zero_iff_mem⟩
  have move {z z' : S → _} (mem : ∀ s, z s ∈ B) (alike : ∀ s, Alike (z s) (z' s) (η s)) (f) (x : ∀ᶠ C in atTop, ∀ s, ((z s).side k).leg (ev s f) ≤ C * η s) :
      ∀ᶠ C in atTop, ∀ s, ((z' s).side k).leg (ev s f) ≤ C * η s := by
    obtain ⟨⟨C, x⟩, D, y⟩ := And.intro x.exists (bdd mem f)
    exact up (max C D) fun s => by grw [alike s k, x, show gauss _ (ev s f) ≤ D from (y s).1, max_mul, mul_comm D]
  have zero' (f) := (zero f).trans ⟨move mem (alike · |>.1) f, move mem' (alike · |>.2) f⟩
  let κ : Curve →+* H := (Pi.constRingHom ..).codRestrict H const_mem_boundedFamilies
  let A (j) : H := ⟨(a · (k, j)), fun _ _ => ⟨1, fun _ => int ..⟩⟩
  have key {z : S → _} (mem : ∀ s, z s ∈ B) (zero : ∀ f, π f = 0 ↔ ∀ᶠ C in atTop, ∀ s, ((z s).side k).leg (ev s f) ≤ C * η s) {i j}
      (r : ∀ s, c ≤ ((z s).side k).leg ((z s).column k i j)) : ∃ M : Matrix _ _ H, (∀ s, M.map (ev s) = (z s).mat) ∧ IsRegular (line k (M.map π) i j) ∧
      ((∀ i j, offset k (((of (v.row k)).map κ).map π) (M.map π) (π ∘ A) i j = 0) ↔ ∀ᶠ C in atTop, ∀ s, Within v (a s) (C * η s) k (z s)) := by
    obtain ⟨M, e⟩ : ∃ M : Matrix _ _ H, ∀ s, M.map (ev s) = (z s).mat := ⟨fun i j => ⟨_, mat_mem_boundedFamilies_of_bounded b mem i j⟩, fun _ => rfl⟩
    refine ⟨M, e, isRegular_iff_mem_nonZeroDivisors.2 (mem_nonZeroDivisors_iff_left.2 (onto.forall.2 fun f x => ?_)), ?_⟩
    · rw [← map_line, ← map_mul, zero] at x
      obtain ⟨C, x⟩ := x.exists
      exact (zero f).2 (up (c⁻¹ * C) fun s => by grw [mul_assoc, le_inv_mul_iff₀ p, ← x, map_mul, map_mul, map_line, e, r s]; rfl)
    have E (s i j) : ((z s).side k).leg (ev s (offset k ((of (v.row k)).map κ) M A i j)) = ‖(z s).form k (v.row k j.succ - a s (k, j) • v.row k 0)‖₊ * (z s).factor k i := by
      rw [map_offset, e]; exact Shtuka.leg_column (b.log_ne (mem s)) ..
    simp only [← map_offset, zero, E, ← eventually_all]
    obtain ⟨U, st, sub⟩ := b.exists_steady
    constructor <;> intro x <;> obtain ⟨C, x⟩ := x.exists
    · obtain ⟨⟨c, p, f⟩, d, q, g⟩ := And.intro (b.le_factor k) (above_metric v st k)
      filter_upwards [eventually_ge_atTop (C / c / d)] with _ l s j
      obtain ⟨i, f⟩ := f _ (mem s)
      grw [← l, ← g _ (sub (mem s)), mul_right_comm, div_mul_cancel₀ _ q.ne', div_mul_eq_mul_div, le_div_iff₀ p, f, x]
    choose D f using fun i j => bdd mem (line k M i j)
    choose F g using fun i => st.leg_le k (v.row k i)
    filter_upwards [eventually_ge_atTop (C * Finset.univ.sup F * Finset.univ.sup fun i => Finset.univ.sup (D i))] with _ l i j s
    grw [x s j, ← l, mul_right_comm C, mul_right_comm _ (η s), metric_eq v (b.log_ne (mem s))]; gcongr _ * ?_ * ?_ * _
    · refine Finset.sup_mono_fun fun i _ => (nnnorm_form ..).trans_le (Valuation.map_sum_le _ fun j _ => ?_)
      grw [map_mul, g i _ (sub (mem s)), Shtuka.leg_vector_le (b.log_ne (mem s)), mul_one]
    · exact Finset.le_sup_of_le (Finset.mem_univ i) (Finset.sup_mono_fun fun j _ => le_of_eq_of_le (congrArg _ ((map_line k M (ev s) i j).trans (congrArg (line k · i j) (e s))).symm) (f i j s).2)
  obtain ⟨⟨M, e, reg, near⟩, M', e', reg', near'⟩ := And.intro (key mem zero r) (key mem' zero' r')
  rw [← near', ← meet_eq_zero k (((of (v.row k)).map κ).map π) _ _ _ (((isUnit_rows v k).map κ.mapMatrix).map π.mapMatrix) (fun n => ?_) reg reg'
    (near.2 ((eventually_ge_atTop 1).mono fun C l s j => by grw [h s j, ← l, one_mul]))]
  · simp only [← map_meet, zero]; simp only [map_meet, e, e', ← eventually_all]
    exact eventually_congr (.of_forall fun _ => ⟨fun h _ _ _ _ s => h s _ _ _ _, fun h s _ _ _ _ => h _ _ _ _ s⟩)
  exact (π.map_det M').symm.trans ((zero' _).2 (.of_forall fun _ s => by simp [RingHom.map_det, e', Shtuka.side, n, Shtuka.det_eq, Roots.leg_self]))

theorem eventually_meets (b : Bounded B) (k) : ∀ᶠ C in atTop, ∀ z ∈ B, ∀ z' ∈ B, ∀ a η, (∀ j ρ, gauss ρ (a j) ≤ 1) → Alike z z' η ∧ Alike z' z η → Within v a η k z →
    (Within v a η k z' → Meets (C * η) k z z') ∧ (Meets η k z z' → Within v a (C * η) k z') := by
  obtain ⟨c, p, big⟩ := b.le_factor k
  replace big {z} (i : z ∈ B) := (big z i).imp fun _ => (Finset.le_sup_iff p).1
  let P (i i' j l) (s : Pt (m + 1) × Pt (m + 1) × (Fin 2 × Fin m → Curve) × ℝ≥0) := s.1 ∈ B ∧ s.2.1 ∈ B ∧ (∀ j ρ, gauss ρ (s.2.2.1 j) ≤ 1) ∧
    (Alike s.1 s.2.1 s.2.2.2 ∧ Alike s.2.1 s.1 s.2.2.2) ∧ Within v s.2.2.1 s.2.2.2 k s.1 ∧ c ≤ (s.1.side k).leg (s.1.column k i l) ∧ c ≤ (s.2.1.side k).leg (s.2.1.column k i' j)
  have F (Q : _ → Prop) (i i' j l) := family (S := {s // P i i' j l s ∧ Q s}) v b k p (·.2.1.1) (·.2.1.2.1) (·.2.1.2.2.1) (·.2.1.2.2.2.1) (·.2.1.2.2.2.2.1)
    (·.2.1.2.2.2.2.2.1) (·.2.1.2.2.2.2.2.2)
  have x (i i' j l) := (F (fun s => Within v s.2.2.1 s.2.2.2 k s.2.1) i i' j l).2 ((eventually_ge_atTop 1).mono fun _ l s j => by grw [s.2.2 j, ← l, one_mul])
  have y (i i' j l) := (F (fun s => Meets s.2.2.2 k s.1 s.2.1) i i' j l).1 ((eventually_ge_atTop 1).mono fun _ l s _ _ _ _ => le_mul_of_one_le_of_le l (s.2.2 ..))
  simp only [← eventually_all] at x y
  filter_upwards [x, y] with C x y z u z' u' a η int alike h
  obtain ⟨⟨i, l, -, r⟩, i', j, -, r'⟩ := And.intro (big u) (big u')
  have : P i i' j l (z, z', a, η) := ⟨u, u', int, alike, h, r, r'⟩
  exact ⟨fun h => x i i' j l ⟨_, this, h⟩, fun h => y i i' j l ⟨_, this, h⟩⟩

end SteinbergForms.Leaf.Grids
