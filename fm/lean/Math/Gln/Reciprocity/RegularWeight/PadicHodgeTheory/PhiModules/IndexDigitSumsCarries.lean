import Gln.Reciprocity.RegularWeight.PadicHodgeTheory.PhiModules.AbstractAnnuli
section

open scoped BigOperators

namespace PhiModuleTheory.C.RadiusDigitCarries

variable {p : ℕ} {F : Type} [NormedField F] [IsUltrametricDist F] (A : AnnulusRings p F)
  {R : Type} [NormedCommRing R] [IsUltrametricDist R] (a : A.B →+* R) (r : ℝ)

structure Gen : Prop where
  r0 : 0 < r
  r1 : r < 1
  term : ∀ c i, ‖a (A.trm c i)‖ = ‖c‖ * r ^ i
  orth : ∀ (x : ℤ →₀ F) i, ‖x i‖ * r ^ i ≤ ‖a (A.ds x)‖
  dens : ∀ (f : R) (ε : ℝ), 0 < ε → ∃ x, ‖f - a (A.ds x)‖ < ε
  cont : ∀ f, ‖a f‖ ≤ ‖f‖

variable {A a r}

theorem teichmullerTerm_zero (i : ℤ) : A.trm 0 i = 0 := by simp [AnnulusRings.trm]

theorem teichmullerTerm_mul (c d : F) (i j : ℤ) : A.trm c i * A.trm d j = A.trm (c * d) (i + j) := by
  simp only [AnnulusRings.trm, map_mul, zpow_add, Units.val_mul]
  ring

theorem digitSum_eq_sum_support (x : ℤ →₀ F) : A.ds x = ∑ i ∈ x.support, A.trm (x i) i := rfl

theorem digitSum_eq_sum_of_support_subset {x : ℤ →₀ F} {S : Finset ℤ} (h : x.support ⊆ S) :
    A.ds x = ∑ i ∈ S, A.trm (x i) i := by
  rw [digitSum_eq_sum_support]
  refine Finset.sum_subset h fun i _ hi => ?_
  rw [Finsupp.notMem_support_iff.1 hi, teichmullerTerm_zero]

theorem digitSum_single (c : F) (i : ℤ) : A.ds (Finsupp.single i c) = A.trm c i := by
  classical
  rw [digitSum_eq_sum_of_support_subset (S := {i}) Finsupp.support_single_subset]
  simp

theorem sum_bound {ι : Type} {S : Finset ι} {g : ι → R} {C : ℝ} (hC : 0 ≤ C)
    (h : ∀ t ∈ S, ‖g t‖ ≤ C) : ‖∑ t ∈ S, g t‖ ≤ C :=
  IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg hC h

theorem cont_a (G : Gen A a r) : Continuous a :=
  AddMonoidHomClass.continuous_of_bound a 1 fun f => by simpa using G.cont f

theorem carry_fin (G : Gen A a r) (n : ℕ) (c : Fin n → F) (s : Fin n → ℤ) (C : ℝ) (hC : 0 ≤ C)
    (hc : ∀ j, ‖c j‖ ≤ C) (i : ℤ) :
    ‖a ((∑ j, (s j : A.B) * A.tm (c j) - A.tm (∑ j, (s j : F) * c j)) *
      ((A.π ^ i : A.Bˣ) : A.B))‖ ≤ C * r ^ (i + A.e) := by
  obtain ⟨d, hd, hs⟩ := A.carry n c s C hC hc
  have h2 := (hs.map a (cont_a G)).mul_right (a ((A.π ^ i : A.Bˣ) : A.B))
  rw [map_mul]
  have hb : 0 ≤ C * r ^ (i + A.e) := mul_nonneg hC (zpow_nonneg G.r0.le _)
  have key : ∀ k : ℕ, ‖(a ∘ fun k : ℕ => A.tm (d k) * (A.π : A.B) ^ (A.e * (k + 1))) k *
      a ((A.π ^ i : A.Bˣ) : A.B)‖ ≤ C * r ^ (i + A.e) := by
    intro k
    have e1 : (a ∘ fun k : ℕ => A.tm (d k) * (A.π : A.B) ^ (A.e * (k + 1))) k *
        a ((A.π ^ i : A.Bˣ) : A.B) = a (A.trm (d k) (i + ((A.e * (k + 1) : ℕ) : ℤ))) := by
      simp only [Function.comp, AnnulusRings.trm, ← map_mul, zpow_add, Units.val_mul, zpow_natCast,
        Units.val_pow_eq_pow_val]
      congr 1
      ring
    rw [e1, G.term]
    have e2 : r ^ (i + ((A.e * (k + 1) : ℕ) : ℤ)) ≤ r ^ (i + A.e) := by
      refine zpow_le_zpow_right_of_le_one₀ G.r0 G.r1.le ?_
      have : A.e ≤ A.e * (k + 1) := Nat.le_mul_of_pos_right _ (Nat.succ_pos k)
      omega
    exact mul_le_mul (hd k) e2 (zpow_nonneg G.r0.le _) hC
  have h3 := h2.tsum_eq
  rw [← h3]
  exact IsUltrametricDist.norm_tsum_le_of_forall_le_of_nonneg hb key

theorem carry_set (G : Gen A a r) {ι : Type} (S : Finset ι) (c : ι → F) (C : ℝ) (hC : 0 ≤ C)
    (hc : ∀ t ∈ S, ‖c t‖ ≤ C) (i : ℤ) :
    ‖a ((∑ t ∈ S, A.tm (c t) - A.tm (∑ t ∈ S, c t)) * ((A.π ^ i : A.Bˣ) : A.B))‖ ≤
      C * r ^ (i + A.e) := by
  classical
  have h := carry_fin G S.card (fun j => c (S.equivFin.symm j).1) (fun _ => 1) C hC
    (fun j => hc _ (S.equivFin.symm j).2) i
  have e1 : ∀ {M : Type} [AddCommMonoid M] (g : ι → M),
      ∑ j, g (S.equivFin.symm j).1 = ∑ t ∈ S, g t := by
    intro M _ g
    rw [← Finset.sum_coe_sort S g]
    exact Fintype.sum_equiv S.equivFin.symm _ _ fun _ => rfl
  simp only [Int.cast_one, one_mul] at h
  rwa [e1 (fun t => A.tm (c t)), e1 c] at h

theorem carry_neg (G : Gen A a r) (c : F) (i : ℤ) :
    ‖a ((-A.tm c - A.tm (-c)) * ((A.π ^ i : A.Bˣ) : A.B))‖ ≤ ‖c‖ * r ^ (i + A.e) := by
  have h := carry_fin G 1 (fun _ => c) (fun _ => -1) ‖c‖ (norm_nonneg _) (fun _ => le_rfl) i
  simpa using h

end PhiModuleTheory.C.RadiusDigitCarries
end
section

set_option linter.unusedSectionVars false

open scoped BigOperators

namespace PhiModuleTheory.C.RadiusDominantIndices
open RadiusDigitCarries

variable {p : ℕ} {F : Type} [NormedField F] [IsUltrametricDist F] {A : AnnulusRings p F}
  {R : Type} [NormedCommRing R] [IsUltrametricDist R] {a : A.B →+* R} {r : ℝ}

theorem sub_le_max {M : Type} [NormedAddCommGroup M] [IsUltrametricDist M] (u v : M) :
    ‖u - v‖ ≤ max ‖u‖ ‖v‖ := by
  have := IsUltrametricDist.norm_add_le_max u (-v)
  rwa [norm_neg, ← sub_eq_add_neg] at this

theorem norm_eq_of_sub_lt {M : Type} [NormedAddCommGroup M] [IsUltrametricDist M] {u v : M}
    (h : ‖u - v‖ < ‖u‖) : ‖v‖ = ‖u‖ := by
  have h1 : ‖v‖ ≤ max ‖u‖ ‖u - v‖ := by
    have := sub_le_max u (u - v)
    simpa using this
  have h2 : ‖u‖ ≤ max ‖v‖ ‖u - v‖ := by
    have := IsUltrametricDist.norm_add_le_max v (u - v)
    simpa using this
  rw [max_eq_left h.le] at h1
  refine le_antisymm h1 ?_
  rcases le_max_iff.1 h2 with h3 | h3
  · exact h3
  · exact absurd h (not_lt.2 h3)

theorem shift_le {u T : ℝ} {i : ℤ} (hr : 0 < r) (h : u * r ^ i ≤ T) : u ≤ T * r ^ (-i) := by
  have h1 : r ^ i * r ^ (-i) = 1 := by rw [← zpow_add₀ hr.ne']; simp
  calc u = u * r ^ i * r ^ (-i) := by rw [mul_assoc, h1, mul_one]
    _ ≤ T * r ^ (-i) := mul_le_mul_of_nonneg_right h (zpow_nonneg hr.le _)

theorem exists_top (G : Gen A a r) (x : ℤ →₀ F) : ∃ n, ∀ m, ‖x m‖ * r ^ m ≤ ‖x n‖ * r ^ n := by
  have hp : ∀ n, 0 ≤ ‖x n‖ * r ^ n := fun n => mul_nonneg (norm_nonneg _) (zpow_nonneg G.r0.le _)
  by_cases h : x.support.Nonempty
  · obtain ⟨n, _, hn⟩ := Finset.exists_max_image x.support (fun m => ‖x m‖ * r ^ m) h
    refine ⟨n, fun m => ?_⟩
    by_cases hm : m ∈ x.support
    · exact hn m hm
    · rw [Finsupp.notMem_support_iff.1 hm]
      simpa using hp n
  · refine ⟨0, fun m => ?_⟩
    have : m ∉ x.support := fun hm => h ⟨m, hm⟩
    rw [Finsupp.notMem_support_iff.1 this]
    simp

theorem norm_digitSum_le (G : Gen A a r) {x : ℤ →₀ F} {T : ℝ} (hT : 0 ≤ T)
    (h : ∀ m, ‖x m‖ * r ^ m ≤ T) : ‖a (A.ds x)‖ ≤ T := by
  rw [digitSum_eq_sum_support, map_sum]
  refine sum_bound hT fun i _ => ?_
  rw [G.term]
  exact h i

theorem exists_norm_digit_mul_eq_norm_digitSum (G : Gen A a r) (x : ℤ →₀ F) : ∃ n, ‖x n‖ * r ^ n = ‖a (A.ds x)‖ := by
  obtain ⟨n, hn⟩ := exists_top G x
  exact ⟨n, le_antisymm (G.orth x n)
    (norm_digitSum_le G (mul_nonneg (norm_nonneg _) (zpow_nonneg G.r0.le _)) hn)⟩

theorem q_lt (G : Gen A a r) : r ^ (A.e : ℤ) < 1 := by
  have := zpow_lt_zpow_right_of_lt_one₀ G.r0 G.r1 (show (0 : ℤ) < A.e by exact_mod_cast A.he)
  simpa using this

theorem add_err (G : Gen A a r) {x y : ℤ →₀ F} {T : ℝ} (hT : 0 ≤ T)
    (hx : ∀ m, ‖x m‖ * r ^ m ≤ T) (hy : ∀ m, ‖y m‖ * r ^ m ≤ T) :
    ‖a (A.ds x) + a (A.ds y) - a (A.ds (x + y))‖ ≤ T * r ^ (A.e : ℤ) := by
  classical
  set S := x.support ∪ y.support
  have e0 : a (A.ds x) + a (A.ds y) - a (A.ds (x + y)) =
      ∑ i ∈ S, a ((∑ t ∈ (Finset.univ : Finset (Fin 2)), A.tm (![x i, y i] t) -
        A.tm (∑ t ∈ (Finset.univ : Finset (Fin 2)), ![x i, y i] t)) *
        ((A.π ^ i : A.Bˣ) : A.B)) := by
    rw [digitSum_eq_sum_of_support_subset (S := S) Finset.subset_union_left, digitSum_eq_sum_of_support_subset (S := S) Finset.subset_union_right,
      digitSum_eq_sum_of_support_subset (S := S) Finsupp.support_add, ← map_add, ← map_sub, ← Finset.sum_add_distrib,
      ← Finset.sum_sub_distrib, map_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp [AnnulusRings.trm, Fin.sum_univ_two, add_mul, sub_mul]
  rw [e0]
  refine sum_bound (mul_nonneg hT (zpow_nonneg G.r0.le _)) fun i _ => ?_
  have h := carry_set G (Finset.univ : Finset (Fin 2)) ![x i, y i] (T * r ^ (-i))
    (mul_nonneg hT (zpow_nonneg G.r0.le _)) (fun t _ => by
      fin_cases t
      · exact shift_le G.r0 (hx i)
      · exact shift_le G.r0 (hy i)) i
  have e1 : T * r ^ (-i) * r ^ (i + A.e) = T * r ^ (A.e : ℤ) := by
    rw [mul_assoc, ← zpow_add₀ G.r0.ne']
    simp
  rwa [e1] at h

theorem sub_small (G : Gen A a r) {x y : ℤ →₀ F} {T : ℝ} (hT : 0 < T)
    (hx : ∀ m, ‖x m‖ * r ^ m ≤ T) (hy : ∀ m, ‖y m‖ * r ^ m ≤ T)
    (h : ‖a (A.ds x) - a (A.ds y)‖ < T) (n : ℤ) : ‖x n - y n‖ * r ^ n < T := by
  have hz : ∀ m, ‖(x - y) m‖ * r ^ m ≤ T := by
    intro m
    have h1 := sub_le_max (x m) (y m)
    have h2 : 0 ≤ r ^ m := zpow_nonneg G.r0.le _
    rw [Finsupp.sub_apply]
    rcases le_max_iff.1 h1 with h3 | h3
    · exact (mul_le_mul_of_nonneg_right h3 h2).trans (hx m)
    · exact (mul_le_mul_of_nonneg_right h3 h2).trans (hy m)
  have h1 := add_err G hT.le hy hz
  rw [show y + (x - y) = x by abel] at h1
  have h2 : a (A.ds (x - y)) = (a (A.ds x) - a (A.ds y)) +
      (a (A.ds y) + a (A.ds (x - y)) - a (A.ds x)) := by abel
  have h3 : ‖a (A.ds (x - y))‖ < T := by
    rw [h2]
    refine (IsUltrametricDist.norm_add_le_max _ _).trans_lt (max_lt h ?_)
    refine h1.trans_lt ?_
    have := q_lt G
    nlinarith
  simpa using (G.orth (x - y) n).trans_lt h3

def IsDigitSumApproximation (a : A.B →+* R) (f : R) (x : ℤ →₀ F) : Prop := ‖f - a (A.ds x)‖ < ‖f‖

theorem IsDigitSumApproximation.norm {f : R} {x : ℤ →₀ F} (h : IsDigitSumApproximation a f x) : ‖a (A.ds x)‖ = ‖f‖ :=
  norm_eq_of_sub_lt h

theorem IsDigitSumApproximation.pos {f : R} {x : ℤ →₀ F} (h : IsDigitSumApproximation a f x) : 0 < ‖f‖ :=
  (norm_nonneg _).trans_lt h

theorem IsDigitSumApproximation.ne {f : R} {x : ℤ →₀ F} (h : IsDigitSumApproximation a f x) : f ≠ 0 := norm_pos_iff.1 h.pos

theorem IsDigitSumApproximation.le (G : Gen A a r) {f : R} {x : ℤ →₀ F} (h : IsDigitSumApproximation a f x) (n : ℤ) :
    ‖x n‖ * r ^ n ≤ ‖f‖ := h.norm ▸ G.orth x n

theorem ap_exists (G : Gen A a r) {f : R} (h : f ≠ 0) : ∃ x : ℤ →₀ F, IsDigitSumApproximation a f x :=
  G.dens f _ (norm_pos_iff.2 h)

theorem ap_dom (G : Gen A a r) {f : R} {x y : ℤ →₀ F} (hx : IsDigitSumApproximation a f x) (hy : IsDigitSumApproximation a f y) {n : ℤ}
    (h : ‖y n‖ * r ^ n = ‖f‖) : ‖x n‖ * r ^ n = ‖f‖ := by
  have h0 : ‖a (A.ds y) - a (A.ds x)‖ < ‖f‖ := by
    have e : a (A.ds y) - a (A.ds x) = (f - a (A.ds x)) - (f - a (A.ds y)) := by abel
    rw [e]
    exact (sub_le_max _ _).trans_lt (max_lt hx hy)
  have h1 := sub_small G hx.pos (hy.le G) (hx.le G) h0 n
  rw [← h] at h1
  have h2 : ‖y n - x n‖ < ‖y n‖ := lt_of_mul_lt_mul_right h1 (zpow_nonneg G.r0.le _)
  rw [norm_eq_of_sub_lt h2, h]

theorem dom_iff (G : Gen A a r) {f : R} {x : ℤ →₀ F} (hx : IsDigitSumApproximation a f x) {n : ℤ} :
    A.IsDominantIndex₂ a r f n ↔ ‖x n‖ * r ^ n = ‖f‖ := by
  constructor
  · rintro ⟨_, y, hy, h⟩
    exact ap_dom G hx hy h
  · exact fun h => ⟨hx.ne, x, hx, h⟩

theorem dom_supp (G : Gen A a r) {f : R} {x : ℤ →₀ F} (hx : IsDigitSumApproximation a f x) :
    {n | A.IsDominantIndex₂ a r f n} ⊆ x.support := by
  intro n hn
  have h1 := (dom_iff G hx).1 hn
  refine Finsupp.mem_support_iff.2 fun h0 => ?_
  rw [h0] at h1
  have := hx.pos
  simp at h1
  exact this.ne' h1.symm

theorem dom_nonempty (G : Gen A a r) {f : R} {x : ℤ →₀ F} (hx : IsDigitSumApproximation a f x) :
    {n | A.IsDominantIndex₂ a r f n}.Nonempty := by
  obtain ⟨n, hn⟩ := exists_norm_digit_mul_eq_norm_digitSum G x
  exact ⟨n, (dom_iff G hx).2 (hn.trans hx.norm)⟩

theorem lo_mem (G : Gen A a r) {f : R} (h : f ≠ 0) : A.IsDominantIndex₂ a r f (A.lo a r f) := by
  obtain ⟨x, hx⟩ := ap_exists G h
  exact Int.csInf_mem (dom_nonempty G hx) ((x.support.bddBelow).mono (dom_supp G hx))

theorem hi_mem (G : Gen A a r) {f : R} (h : f ≠ 0) : A.IsDominantIndex₂ a r f (A.hi a r f) := by
  obtain ⟨x, hx⟩ := ap_exists G h
  exact Int.csSup_mem (dom_nonempty G hx) ((x.support.bddAbove).mono (dom_supp G hx))

theorem lo_le (G : Gen A a r) {f : R} {n : ℤ} (h : A.IsDominantIndex₂ a r f n) : A.lo a r f ≤ n := by
  obtain ⟨x, hx⟩ := ap_exists G h.1
  exact csInf_le ((x.support.bddBelow).mono (dom_supp G hx)) h

theorem le_hi (G : Gen A a r) {f : R} {n : ℤ} (h : A.IsDominantIndex₂ a r f n) : n ≤ A.hi a r f := by
  obtain ⟨x, hx⟩ := ap_exists G h.1
  exact le_csSup ((x.support.bddAbove).mono (dom_supp G hx)) h

theorem idx_congr {f g : R} (h : ∀ n, A.IsDominantIndex₂ a r f n ↔ A.IsDominantIndex₂ a r g n) :
    A.lo a r f = A.lo a r g ∧ A.hi a r f = A.hi a r g := by
  have : {n | A.IsDominantIndex₂ a r f n} = {n | A.IsDominantIndex₂ a r g n} := Set.ext h
  exact ⟨by simp only [AnnulusRings.lo, this], by simp only [AnnulusRings.hi, this]⟩

end PhiModuleTheory.C.RadiusDominantIndices
end
section

set_option linter.unusedSectionVars false

open scoped BigOperators

namespace PhiModuleTheory.C.RadiusIndexProduct
open RadiusDigitCarries RadiusDominantIndices

variable {p : ℕ} {F : Type} [NormedField F] [IsUltrametricDist F] {A : AnnulusRings p F}
  {R : Type} [NormedCommRing R] [IsUltrametricDist R] {a : A.B →+* R} {r : ℝ}

open Classical in
noncomputable def projectionDatum (x y : ℤ →₀ F) (n : ℤ) : Finset (ℤ × ℤ) :=
  (x.support ×ˢ y.support).filter fun q => q.1 + q.2 = n

noncomputable def finsuppConvolutionCoeff (x y : ℤ →₀ F) (n : ℤ) : F := ∑ q ∈ projectionDatum x y n, x q.1 * y q.2

open Classical in
noncomputable def cv (x y : ℤ →₀ F) : ℤ →₀ F :=
  Finsupp.onFinset ((x.support ×ˢ y.support).image fun q => q.1 + q.2) (finsuppConvolutionCoeff x y) (by
    intro n hn
    obtain ⟨q, hq, -⟩ := Finset.exists_ne_zero_of_sum_ne_zero hn
    have h := Finset.mem_filter.1 hq
    exact Finset.mem_image.2 ⟨q, h.1, h.2⟩)

theorem digitConvolution_apply (x y : ℤ →₀ F) (n : ℤ) : cv x y n = ∑ q ∈ projectionDatum x y n, x q.1 * y q.2 := rfl

theorem sum_lt {ι : Type} {S : Finset ι} {g : ι → F} {T : ℝ} (hT : 0 < T)
    (h : ∀ t ∈ S, ‖g t‖ < T) : ‖∑ t ∈ S, g t‖ < T := by
  classical
  induction S using Finset.induction_on with
  | empty => simpa using hT
  | insert b S hb ih =>
    rw [Finset.sum_insert hb]
    exact (IsUltrametricDist.norm_add_le_max _ _).trans_lt (max_lt (h b (by simp))
      (ih fun t ht => h t (by simp [ht])))

theorem norm_rn (G : Gen A a r) (x y : ℤ →₀ F) {i j n : ℤ} (h : i + j = n) :
    ‖x i * y j‖ * r ^ n = (‖x i‖ * r ^ i) * (‖y j‖ * r ^ j) := by
  rw [norm_mul, ← h, zpow_add₀ G.r0.ne']
  ring

theorem mul_err (G : Gen A a r) {x y : ℤ →₀ F} {T U : ℝ} (hT : 0 ≤ T) (hU : 0 ≤ U)
    (hx : ∀ m, ‖x m‖ * r ^ m ≤ T) (hy : ∀ m, ‖y m‖ * r ^ m ≤ U) :
    ‖a (A.ds x) * a (A.ds y) - a (A.ds (cv x y))‖ ≤ T * U * r ^ (A.e : ℤ) := by
  classical
  set W := (x.support ×ˢ y.support).image fun q => q.1 + q.2 with hW
  have hTU : 0 ≤ T * U := mul_nonneg hT hU
  have e1 : A.ds x * A.ds y = ∑ n ∈ W, ∑ q ∈ projectionDatum x y n, A.trm (x q.1 * y q.2) n := by
    rw [digitSum_eq_sum_support, digitSum_eq_sum_support, Finset.sum_mul_sum, ← Finset.sum_product',
      ← Finset.sum_fiberwise_of_maps_to (s := x.support ×ˢ y.support) (t := W)
        (g := fun q => q.1 + q.2) (fun q hq => Finset.mem_image_of_mem _ hq)]
    refine Finset.sum_congr rfl fun n _ => Finset.sum_congr rfl fun q hq => ?_
    rw [teichmullerTerm_mul, (Finset.mem_filter.1 hq).2]
  have e2 : A.ds (cv x y) = ∑ n ∈ W, A.trm (cv x y n) n := digitSum_eq_sum_of_support_subset Finsupp.support_onFinset_subset
  have e3 : a (A.ds x) * a (A.ds y) - a (A.ds (cv x y)) =
      ∑ n ∈ W, a ((∑ q ∈ projectionDatum x y n, A.tm (x q.1 * y q.2) -
        A.tm (∑ q ∈ projectionDatum x y n, x q.1 * y q.2)) * ((A.π ^ n : A.Bˣ) : A.B)) := by
    rw [← map_mul, e1, e2, ← map_sub, ← Finset.sum_sub_distrib, map_sum]
    refine Finset.sum_congr rfl fun n _ => ?_
    simp only [AnnulusRings.trm, sub_mul, Finset.sum_mul, digitConvolution_apply]
  rw [e3]
  refine sum_bound (mul_nonneg hTU (zpow_nonneg G.r0.le _)) fun n _ => ?_
  have h := carry_set G (projectionDatum x y n) (fun q => x q.1 * y q.2) (T * U * r ^ (-n))
    (mul_nonneg hTU (zpow_nonneg G.r0.le _)) (fun q hq => by
      refine shift_le G.r0 ?_
      rw [norm_rn G x y (Finset.mem_filter.1 hq).2]
      exact mul_le_mul (hx _) (hy _) (mul_nonneg (norm_nonneg _) (zpow_nonneg G.r0.le _)) hT) n
  have e4 : T * U * r ^ (-n) * r ^ (n + A.e) = T * U * r ^ (A.e : ℤ) := by
    rw [mul_assoc, ← zpow_add₀ G.r0.ne']
    simp
  rwa [e4] at h

theorem prod_lt {u v T U : ℝ} (hu : 0 ≤ u) (hv : 0 ≤ v) (h1 : u ≤ T) (h2 : v ≤ U) (hT : 0 < T)
    (hU : 0 < U) (h : u < T ∨ v < U) : u * v < T * U := by
  rcases h with h | h
  · exact (mul_le_mul_of_nonneg_left h2 hu).trans_lt (mul_lt_mul_of_pos_right h hU)
  · exact (mul_le_mul_of_nonneg_right h1 hv).trans_lt (mul_lt_mul_of_pos_left h hT)

theorem norm_cv_mul_eq_of_extreme_indices (G : Gen A a r) {x y : ℤ →₀ F} {T U : ℝ} (hT : 0 < T) (hU : 0 < U)
    (hx : ∀ m, ‖x m‖ * r ^ m ≤ T) (hy : ∀ m, ‖y m‖ * r ^ m ≤ U) {i j : ℤ}
    (hi : ‖x i‖ * r ^ i = T) (hj : ‖y j‖ * r ^ j = U)
    (h : ∀ k l, k + l = i + j → ¬ (k = i ∧ l = j) → ‖x k‖ * r ^ k < T ∨ ‖y l‖ * r ^ l < U) :
    ‖cv x y (i + j)‖ * r ^ (i + j) = T * U := by
  classical
  have hp := zpow_pos G.r0 (i + j)
  have m0 : ∀ {z : ℤ →₀ F} {k : ℤ} {V : ℝ}, 0 < V → ‖z k‖ * r ^ k = V → k ∈ z.support := by
    intro z k V hV h
    refine Finsupp.mem_support_iff.2 fun h0 => ?_
    rw [h0] at h
    simp at h
    exact hV.ne h
  have hq : (i, j) ∈ projectionDatum x y (i + j) :=
    Finset.mem_filter.2 ⟨Finset.mem_product.2 ⟨m0 hT hi, m0 hU hj⟩, rfl⟩
  have h0 : ‖x i * y j‖ * r ^ (i + j) = T * U := by rw [norm_rn G x y rfl, hi, hj]
  have hrest : ‖∑ q ∈ (projectionDatum x y (i + j)).erase (i, j), x q.1 * y q.2‖ < ‖x i * y j‖ := by
    have hpos : 0 < ‖x i * y j‖ := by
      by_contra hc
      have : ‖x i * y j‖ = 0 := le_antisymm (not_lt.1 hc) (norm_nonneg _)
      rw [this, zero_mul] at h0
      exact (mul_pos hT hU).ne h0
    refine sum_lt hpos fun q hq' => ?_
    have h1 := Finset.mem_erase.1 hq'
    have h2 := (Finset.mem_filter.1 h1.2).2
    have h3 := prod_lt (mul_nonneg (norm_nonneg _) (zpow_nonneg G.r0.le _))
      (mul_nonneg (norm_nonneg _) (zpow_nonneg G.r0.le _)) (hx q.1) (hy q.2) hT hU
      (h q.1 q.2 h2 fun hh => h1.1 (Prod.ext hh.1 hh.2))
    rw [← norm_rn G x y h2, ← h0] at h3
    exact lt_of_mul_lt_mul_right h3 hp.le
  have e : cv x y (i + j) = x i * y j + ∑ q ∈ (projectionDatum x y (i + j)).erase (i, j), x q.1 * y q.2 := by
    rw [digitConvolution_apply]
    exact (Finset.add_sum_erase _ (fun q => x q.1 * y q.2) hq).symm
  have e2 : ‖cv x y (i + j)‖ = ‖x i * y j‖ := by
    refine norm_eq_of_sub_lt ?_
    rw [e, sub_add_cancel_left, norm_neg]
    exact hrest
  rw [e2, h0]

theorem exists_dominant_indices_of_norm_cv_eq (G : Gen A a r) {x y : ℤ →₀ F} {T U : ℝ} (hT : 0 < T) (hU : 0 < U)
    (hx : ∀ m, ‖x m‖ * r ^ m ≤ T) (hy : ∀ m, ‖y m‖ * r ^ m ≤ U) {n : ℤ}
    (h : ‖cv x y n‖ * r ^ n = T * U) :
    ∃ i j, i + j = n ∧ ‖x i‖ * r ^ i = T ∧ ‖y j‖ * r ^ j = U := by
  have hp := zpow_pos G.r0 n
  by_contra hc
  have h1 : ‖cv x y n‖ < T * U * r ^ (-n) := by
    rw [digitConvolution_apply]
    refine sum_lt (mul_pos (mul_pos hT hU) (zpow_pos G.r0 _)) fun q hq => ?_
    have h2 := (Finset.mem_filter.1 hq).2
    have h3 := prod_lt (mul_nonneg (norm_nonneg _) (zpow_nonneg G.r0.le _))
      (mul_nonneg (norm_nonneg _) (zpow_nonneg G.r0.le _)) (hx q.1) (hy q.2) hT hU (by
        by_contra h4
        simp only [not_or, not_lt] at h4
        exact hc ⟨q.1, q.2, h2, le_antisymm (hx _) h4.1, le_antisymm (hy _) h4.2⟩)
    rw [← norm_rn G x y h2] at h3
    have h5 : r ^ n * r ^ (-n) = 1 := by rw [← zpow_add₀ G.r0.ne']; simp
    calc ‖x q.1 * y q.2‖ = ‖x q.1 * y q.2‖ * r ^ n * r ^ (-n) := by rw [mul_assoc, h5, mul_one]
      _ < T * U * r ^ (-n) := mul_lt_mul_of_pos_right h3 (zpow_pos G.r0 _)
  have h6 : r ^ (-n) * r ^ n = 1 := by rw [← zpow_add₀ G.r0.ne']; simp
  have h7 := mul_lt_mul_of_pos_right h1 hp
  rw [h, mul_assoc, h6, mul_one] at h7
  exact lt_irrefl _ h7

end PhiModuleTheory.C.RadiusIndexProduct
end
section

set_option linter.unusedSectionVars false

open scoped BigOperators

namespace PhiModuleTheory.C.RadiusIndexPerturbation
open RadiusDigitCarries RadiusDominantIndices RadiusIndexProduct

variable {p : ℕ} {F : Type} [NormedField F] [IsUltrametricDist F] {A : AnnulusRings p F}
  {R : Type} [NormedCommRing R] [IsUltrametricDist R] {a : A.B →+* R} {r : ℝ}

theorem teichmullerTerm_one : A.trm 1 0 = 1 := by simp [AnnulusRings.trm]

theorem one_norm (G : Gen A a r) : ‖(1 : R)‖ = 1 := by
  have := G.term 1 0
  rw [teichmullerTerm_one] at this
  simpa using this

theorem one_ne (G : Gen A a r) : (1 : R) ≠ 0 := by
  intro h
  have := one_norm G
  rw [h] at this
  simp at this

theorem dom_lo (G : Gen A a r) {f : R} {x : ℤ →₀ F} (hx : IsDigitSumApproximation a f x) :
    ‖x (A.lo a r f)‖ * r ^ (A.lo a r f) = ‖f‖ := (dom_iff G hx).1 (lo_mem G hx.ne)

theorem dom_hi (G : Gen A a r) {f : R} {x : ℤ →₀ F} (hx : IsDigitSumApproximation a f x) :
    ‖x (A.hi a r f)‖ * r ^ (A.hi a r f) = ‖f‖ := (dom_iff G hx).1 (hi_mem G hx.ne)

theorem strict_lo (G : Gen A a r) {f : R} {x : ℤ →₀ F} (hx : IsDigitSumApproximation a f x) {i : ℤ}
    (hi : i < A.lo a r f) : ‖x i‖ * r ^ i < ‖f‖ :=
  lt_of_le_of_ne (hx.le G i) fun h => absurd (lo_le G ((dom_iff G hx).2 h)) (not_le.2 hi)

theorem strict_hi (G : Gen A a r) {f : R} {x : ℤ →₀ F} (hx : IsDigitSumApproximation a f x) {i : ℤ}
    (hi : A.hi a r f < i) : ‖x i‖ * r ^ i < ‖f‖ :=
  lt_of_le_of_ne (hx.le G i) fun h => absurd (le_hi G ((dom_iff G hx).2 h)) (not_le.2 hi)

theorem mul_near (G : Gen A a r) {f g : R} {x y : ℤ →₀ F} (hx : IsDigitSumApproximation a f x) (hy : IsDigitSumApproximation a g y) :
    ‖f * g - a (A.ds (cv x y))‖ < ‖f‖ * ‖g‖ := by
  have e : f * g - a (A.ds (cv x y)) = (f - a (A.ds x)) * g + a (A.ds x) * (g - a (A.ds y)) +
      (a (A.ds x) * a (A.ds y) - a (A.ds (cv x y))) := by ring
  have h1 : ‖(f - a (A.ds x)) * g‖ < ‖f‖ * ‖g‖ :=
    (norm_mul_le _ _).trans_lt (mul_lt_mul_of_pos_right hx hy.pos)
  have h2 : ‖a (A.ds x) * (g - a (A.ds y))‖ < ‖f‖ * ‖g‖ := by
    refine (norm_mul_le _ _).trans_lt ?_
    rw [hx.norm]
    exact mul_lt_mul_of_pos_left hy hx.pos
  have h3 := mul_err G (norm_nonneg f) (norm_nonneg g) (hx.le G) (hy.le G)
  have h4 : ‖f‖ * ‖g‖ * r ^ (A.e : ℤ) < ‖f‖ * ‖g‖ := by
    have := q_lt G
    have h5 := mul_pos hx.pos hy.pos
    nlinarith
  rw [e]
  exact (IsUltrametricDist.norm_add_le_max _ _).trans_lt (max_lt
    ((IsUltrametricDist.norm_add_le_max _ _).trans_lt (max_lt h1 h2)) (h3.trans_lt h4))

theorem norm_cv_lo_add_lo (G : Gen A a r) {f g : R} {x y : ℤ →₀ F} (hx : IsDigitSumApproximation a f x) (hy : IsDigitSumApproximation a g y) :
    ‖cv x y (A.lo a r f + A.lo a r g)‖ * r ^ (A.lo a r f + A.lo a r g) = ‖f‖ * ‖g‖ := by
  refine norm_cv_mul_eq_of_extreme_indices G hx.pos hy.pos (hx.le G) (hy.le G) (dom_lo G hx) (dom_lo G hy) fun k l h1 h2 => ?_
  have : k < A.lo a r f ∨ l < A.lo a r g := by omega
  exact this.imp (strict_lo G hx) (strict_lo G hy)

theorem norm_cv_hi_add_hi (G : Gen A a r) {f g : R} {x y : ℤ →₀ F} (hx : IsDigitSumApproximation a f x) (hy : IsDigitSumApproximation a g y) :
    ‖cv x y (A.hi a r f + A.hi a r g)‖ * r ^ (A.hi a r f + A.hi a r g) = ‖f‖ * ‖g‖ := by
  refine norm_cv_mul_eq_of_extreme_indices G hx.pos hy.pos (hx.le G) (hy.le G) (dom_hi G hx) (dom_hi G hy) fun k l h1 h2 => ?_
  have : A.hi a r f < k ∨ A.hi a r g < l := by omega
  exact this.imp (strict_hi G hx) (strict_hi G hy)

theorem mul_ap (G : Gen A a r) {f g : R} {x y : ℤ →₀ F} (hx : IsDigitSumApproximation a f x) (hy : IsDigitSumApproximation a g y) :
    ‖f * g‖ = ‖f‖ * ‖g‖ ∧ IsDigitSumApproximation a (f * g) (cv x y) := by
  have h1 := mul_near G hx hy
  have h2 := G.orth (cv x y) (A.lo a r f + A.lo a r g)
  rw [norm_cv_lo_add_lo G hx hy] at h2
  have h3 : ‖f‖ * ‖g‖ ≤ ‖f * g‖ := by
    by_contra hc
    have h4 := sub_le_max (f * g) (f * g - a (A.ds (cv x y)))
    rw [sub_sub_cancel] at h4
    exact absurd (h2.trans h4) (not_le.2 (max_lt (not_le.1 hc) h1))
  have h5 : ‖f * g‖ = ‖f‖ * ‖g‖ := le_antisymm (norm_mul_le _ _) h3
  refine ⟨h5, ?_⟩
  unfold IsDigitSumApproximation
  rw [h5]
  exact h1

theorem mul_norm (G : Gen A a r) (f g : R) : ‖f * g‖ = ‖f‖ * ‖g‖ := by
  by_cases hf : f = 0
  · simp [hf]
  by_cases hg : g = 0
  · simp [hg]
  obtain ⟨x, hx⟩ := ap_exists G hf
  obtain ⟨y, hy⟩ := ap_exists G hg
  exact (mul_ap G hx hy).1

theorem mul_ne (G : Gen A a r) {f g : R} (hf : f ≠ 0) (hg : g ≠ 0) : f * g ≠ 0 := by
  obtain ⟨x, hx⟩ := ap_exists G hf
  obtain ⟨y, hy⟩ := ap_exists G hg
  exact (mul_ap G hx hy).2.ne

theorem lo_mul (G : Gen A a r) {f g : R} (hf : f ≠ 0) (hg : g ≠ 0) :
    A.lo a r (f * g) = A.lo a r f + A.lo a r g := by
  obtain ⟨x, hx⟩ := ap_exists G hf
  obtain ⟨y, hy⟩ := ap_exists G hg
  obtain ⟨hn, hap⟩ := mul_ap G hx hy
  refine le_antisymm (lo_le G ((dom_iff G hap).2 ?_)) ?_
  · rw [hn]
    exact norm_cv_lo_add_lo G hx hy
  · have h1 := (dom_iff G hap).1 (lo_mem G hap.ne)
    rw [hn] at h1
    obtain ⟨i, j, h2, h3, h4⟩ := exists_dominant_indices_of_norm_cv_eq G hx.pos hy.pos (hx.le G) (hy.le G) h1
    have h5 := lo_le G ((dom_iff G hx).2 h3)
    have h6 := lo_le G ((dom_iff G hy).2 h4)
    omega

theorem hi_mul (G : Gen A a r) {f g : R} (hf : f ≠ 0) (hg : g ≠ 0) :
    A.hi a r (f * g) = A.hi a r f + A.hi a r g := by
  obtain ⟨x, hx⟩ := ap_exists G hf
  obtain ⟨y, hy⟩ := ap_exists G hg
  obtain ⟨hn, hap⟩ := mul_ap G hx hy
  refine le_antisymm ?_ (le_hi G ((dom_iff G hap).2 ?_))
  · have h1 := (dom_iff G hap).1 (hi_mem G hap.ne)
    rw [hn] at h1
    obtain ⟨i, j, h2, h3, h4⟩ := exists_dominant_indices_of_norm_cv_eq G hx.pos hy.pos (hx.le G) (hy.le G) h1
    have h5 := le_hi G ((dom_iff G hx).2 h3)
    have h6 := le_hi G ((dom_iff G hy).2 h4)
    omega
  · rw [hn]
    exact norm_cv_hi_add_hi G hx hy

theorem lo_le_hi (G : Gen A a r) {f : R} (hf : f ≠ 0) : A.lo a r f ≤ A.hi a r f :=
  lo_le G (hi_mem G hf)

theorem single_idx (G : Gen A a r) {f : R} {c : F} {i : ℤ} (hx : IsDigitSumApproximation a f (Finsupp.single i c)) :
    A.lo a r f = i ∧ A.hi a r f = i := by
  classical
  have key : ∀ {n : ℤ}, A.IsDominantIndex₂ a r f n → n = i := by
    intro n hn
    have h1 := (dom_iff G hx).1 hn
    by_contra hc
    rw [Finsupp.single_eq_of_ne hc] at h1
    have := hx.pos
    simp at h1
    exact this.ne h1
  exact ⟨key (lo_mem G hx.ne), key (hi_mem G hx.ne)⟩

theorem lo_term_eq_and_hi_term_eq (G : Gen A a r) {c : F} (i : ℤ) (hc : c ≠ 0) :
    A.lo a r (a (A.trm c i)) = i ∧ A.hi a r (a (A.trm c i)) = i := by
  refine single_idx G (c := c) ?_
  unfold IsDigitSumApproximation
  rw [digitSum_single, sub_self, norm_zero, G.term]
  exact mul_pos (norm_pos_iff.2 hc) (zpow_pos G.r0 _)

theorem idx_one (G : Gen A a r) : A.lo a r (1 : R) = 0 ∧ A.hi a r (1 : R) = 0 := by
  have := lo_term_eq_and_hi_term_eq G (c := (1 : F)) 0 one_ne_zero
  rwa [teichmullerTerm_one, map_one] at this

theorem idx_neg_one (G : Gen A a r) : A.lo a r (-1 : R) = 0 ∧ A.hi a r (-1 : R) = 0 := by
  refine single_idx G (c := (-1 : F)) ?_
  unfold IsDigitSumApproximation
  rw [digitSum_single, norm_neg, one_norm G]
  have h := carry_neg G (1 : F) 0
  have e : a ((-A.tm 1 - A.tm (-1)) * ((A.π ^ (0 : ℤ) : A.Bˣ) : A.B)) = -1 - a (A.trm (-1) 0) := by
    simp [AnnulusRings.trm]
  rw [e] at h
  refine h.trans_lt ?_
  simpa using q_lt G

theorem idx_neg (G : Gen A a r) (f : R) :
    A.lo a r (-f) = A.lo a r f ∧ A.hi a r (-f) = A.hi a r f := by
  by_cases hf : f = 0
  · simp [hf]
  have h1 : (-1 : R) ≠ 0 := neg_ne_zero.2 (one_ne G)
  have e : -f = -1 * f := by ring
  rw [e, lo_mul G h1 hf, hi_mul G h1 hf, (idx_neg_one G).1, (idx_neg_one G).2]
  simp

theorem idx_pert (G : Gen A a r) {f g : R} (h : ‖g‖ < ‖f‖) :
    A.lo a r (f + g) = A.lo a r f ∧ A.hi a r (f + g) = A.hi a r f := by
  have hf : f ≠ 0 := norm_pos_iff.1 ((norm_nonneg _).trans_lt h)
  obtain ⟨x, hx⟩ := ap_exists G hf
  have h1 : ‖f + g‖ = ‖f‖ := by
    refine norm_eq_of_sub_lt ?_
    rwa [sub_add_cancel_left, norm_neg]
  have h2 : IsDigitSumApproximation a (f + g) x := by
    unfold IsDigitSumApproximation
    rw [h1, show f + g - a (A.ds x) = (f - a (A.ds x)) + g by abel]
    exact (IsUltrametricDist.norm_add_le_max _ _).trans_lt (max_lt hx h)
  refine idx_congr fun n => ?_
  rw [dom_iff G h2, dom_iff G hx, h1]

end PhiModuleTheory.C.RadiusIndexPerturbation
end
section

set_option linter.unusedSectionVars false

open scoped BigOperators
open Filter Topology

namespace PhiModuleTheory.C.RadiusUnitCriterion
open RadiusDigitCarries RadiusDominantIndices RadiusIndexProduct RadiusIndexPerturbation

variable {p : ℕ} {F : Type} [NormedField F] [IsUltrametricDist F] {A : AnnulusRings p F}
  {R : Type} [NormedCommRing R] [IsUltrametricDist R] {a : A.B →+* R} {r : ℝ}

theorem unit_of_near {S : Type} [NormedCommRing S] [CompleteSpace S] {f t u : S}
    (h : t * u = 1) (hz : ‖(t - f) * u‖ < 1) : IsUnit f := by
  have h1 := isUnit_one_sub_of_norm_lt_one hz
  have e : 1 - (t - f) * u = f * u := by
    rw [sub_mul, h]
    ring
  rw [e] at h1
  exact isUnit_of_mul_isUnit_left h1

theorem term_mul_term_inv_eq_one {c : F} (hc : c ≠ 0) (n : ℤ) : A.trm c n * A.trm c⁻¹ (-n) = 1 := by
  rw [teichmullerTerm_mul, mul_inv_cancel₀ hc, add_neg_cancel, teichmullerTerm_one]

theorem norm_digitSum_sub_term_lt (G : Gen A a r) {x : ℤ →₀ F} {T : ℝ} (hT : 0 < T) {n : ℤ}
    (h : ∀ m, m ≠ n → ‖x m‖ * r ^ m < T) : ‖a (A.ds x) - a (A.trm (x n) n)‖ < T := by
  classical
  set S := x.support.erase n
  have e1 : A.ds x = A.trm (x n) n + ∑ i ∈ S, A.trm (x i) i := by
    rw [digitSum_eq_sum_of_support_subset (S := insert n S) (by
      intro i hi
      by_cases hin : i = n
      · simp [hin]
      · exact Finset.mem_insert_of_mem (Finset.mem_erase.2 ⟨hin, hi⟩)),
      Finset.sum_insert (Finset.notMem_erase _ _)]
  have e2 : A.ds (x.erase n) = ∑ i ∈ S, A.trm (x i) i := by
    rw [digitSum_eq_sum_support, Finsupp.support_erase]
    refine Finset.sum_congr rfl fun i hi => ?_
    rw [Finsupp.erase_ne (Finset.mem_erase.1 hi).1]
  have e3 : a (A.ds x) - a (A.trm (x n) n) = a (A.ds (x.erase n)) := by
    rw [e1, e2, map_add]
    abel
  rw [e3]
  obtain ⟨m, hm⟩ := exists_norm_digit_mul_eq_norm_digitSum G (x.erase n)
  rw [← hm]
  by_cases hmn : m = n
  · rw [hmn, Finsupp.erase_same]
    simpa using hT
  · rw [Finsupp.erase_ne hmn]
    exact h m hmn

theorem near_idx (G : Gen A a r) {f : R} {x : ℤ →₀ F} (hx : IsDigitSumApproximation a f x) {n : ℤ}
    (h1 : A.lo a r f = n) (h2 : A.hi a r f = n) :
    ‖x n‖ * r ^ n = ‖f‖ ∧ ‖f - a (A.trm (x n) n)‖ < ‖f‖ := by
  have h3 : ‖x n‖ * r ^ n = ‖f‖ := by
    have := dom_lo G hx
    rwa [h1] at this
  refine ⟨h3, ?_⟩
  have h4 := norm_digitSum_sub_term_lt G hx.pos (x := x) (n := n) fun m hm => by
    rcases lt_or_gt_of_ne hm with h | h
    · exact strict_lo G hx (h1 ▸ h)
    · exact strict_hi G hx (h2 ▸ h)
  have e : f - a (A.trm (x n) n) = (f - a (A.ds x)) + (a (A.ds x) - a (A.trm (x n) n)) := by abel
  rw [e]
  exact (IsUltrametricDist.norm_add_le_max _ _).trans_lt (max_lt hx h4)

theorem norm_term_mul_norm_term_inv (G : Gen A a r) {c : F} (hc : c ≠ 0) (n : ℤ) :
    ‖a (A.trm c n)‖ * ‖a (A.trm c⁻¹ (-n))‖ = 1 := by
  rw [← mul_norm G, ← map_mul, term_mul_term_inv_eq_one hc, map_one, one_norm G]

theorem x_ne {f : R} {x : ℤ →₀ F} {n : ℤ} (hx : IsDigitSumApproximation a f x) (h : ‖x n‖ * r ^ n = ‖f‖) :
    x n ≠ 0 := by
  intro h0
  rw [h0] at h
  have := hx.pos
  simp at h
  exact this.ne h

theorem unit_gen [CompleteSpace R] (G : Gen A a r) (f : R) :
    IsUnit f ↔ f ≠ 0 ∧ A.lo a r f = A.hi a r f := by
  constructor
  · intro hu
    obtain ⟨g, hg⟩ := hu.exists_right_inv
    have hf : f ≠ 0 := by
      rintro rfl
      exact one_ne G (by simpa using hg.symm)
    have h0 : g ≠ 0 := by
      rintro rfl
      exact one_ne G (by simpa using hg.symm)
    refine ⟨hf, ?_⟩
    have h1 := lo_mul G hf h0
    have h2 := hi_mul G hf h0
    rw [hg, (idx_one G).1] at h1
    rw [hg, (idx_one G).2] at h2
    have h3 := lo_le_hi G hf
    have h4 := lo_le_hi G h0
    omega
  · rintro ⟨hf, h⟩
    obtain ⟨x, hx⟩ := ap_exists G hf
    obtain ⟨h1, h2⟩ := near_idx G hx rfl h.symm
    have hc := x_ne hx h1
    set n := A.lo a r f
    have hs := norm_term_mul_norm_term_inv (a := a) (r := r) G hc n
    rw [G.term (x n) n, h1] at hs
    refine unit_of_near (t := a (A.trm (x n) n)) (u := a (A.trm (x n)⁻¹ (-n))) ?_ ?_
    · rw [← map_mul, term_mul_term_inv_eq_one hc, map_one]
    · refine (norm_mul_le _ _).trans_lt ?_
      rw [norm_sub_rev, ← hs]
      exact mul_lt_mul_of_pos_right h2 (by
        by_contra hc2
        have h5 : ‖a (A.trm (x n)⁻¹ (-n))‖ = 0 := le_antisymm (not_lt.1 hc2) (norm_nonneg _)
        rw [h5] at hs
        simp at hs)

theorem orth_inf (G : Gen A a r) (z : ℤ → F) (f : R)
    (h : HasSum (fun i => a (A.trm (z i) i)) f) (i : ℤ) : ‖z i‖ * r ^ i ≤ ‖f‖ := by
  classical
  have h1 : Tendsto (fun S : Finset ℤ => ‖∑ j ∈ S, a (A.trm (z j) j)‖) atTop (𝓝 ‖f‖) :=
    (continuous_norm.tendsto f).comp h
  refine ge_of_tendsto h1 ?_
  filter_upwards [eventually_ge_atTop ({i} : Finset ℤ)] with S hS
  have hi : i ∈ S := hS (by simp)
  set x : ℤ →₀ F := Finsupp.onFinset S (fun j => if j ∈ S then z j else 0) (by
    intro j hj
    by_contra hc
    simp [hc] at hj) with hxd
  have hxa : ∀ j ∈ S, x j = z j := by
    intro j hj
    simp [hxd, hj]
  have e : A.ds x = ∑ j ∈ S, A.trm (z j) j := by
    rw [digitSum_eq_sum_of_support_subset (S := S) Finsupp.support_onFinset_subset]
    exact Finset.sum_congr rfl fun j hj => by rw [hxa j hj]
  have h2 := G.orth x i
  rw [e, hxa i hi, map_sum] at h2
  exact h2

theorem side [CompleteSpace R] (G : Gen A a r) (hi : Function.Injective a) : A.Side a r where
  mul := mul_norm G
  one := one_norm G
  inj := hi
  le := fun _ _ hx n => IsDigitSumApproximation.le G hx n
  spec := fun _ _ hx => ⟨dom_lo G hx, dom_hi G hx, fun _ hn =>
    ⟨lo_le G ((dom_iff G hx).2 hn), le_hi G ((dom_iff G hx).2 hn)⟩⟩
  lo_le := fun _ hf => lo_le_hi G hf
  lo_mul := fun _ _ hf hg => lo_mul G hf hg
  hi_mul := fun _ _ hf hg => hi_mul G hf hg
  trm := fun _ i hc => lo_term_eq_and_hi_term_eq G i hc
  neg := idx_neg G
  pert := fun _ _ h => idx_pert G h
  unit := unit_gen G
  orth := orth_inf G

end PhiModuleTheory.C.RadiusUnitCriterion
end
section

set_option linter.unusedSectionVars false

open scoped BigOperators

namespace PhiModuleTheory.C
namespace AnnulusIndexTheory₂
open RadiusDigitCarries RadiusDominantIndices RadiusIndexProduct RadiusIndexPerturbation RadiusUnitCriterion

variable {p : ℕ} {F : Type} [NormedField F] [IsUltrametricDist F] (A : AnnulusRings p F)

theorem radiusHypotheses_firstRestriction (hp : 0 < p) : Gen A A.a1 (A.ρ ^ p) where
  r0 := pow_pos A.ρ0 p
  r1 := pow_lt_one₀ A.ρ0.le A.ρ1 hp.ne'
  term := fun c i => A.term1 c i
  orth := A.orth1
  dens := A.dense1
  cont := fun f => by rw [A.nm]; exact le_max_left _ _

theorem radiusHypotheses_secondRestriction : Gen A A.a2 A.ρ where
  r0 := A.ρ0
  r1 := A.ρ1
  term := fun c i => A.term2 c i
  orth := A.orth2
  dens := A.dense2
  cont := fun f => by rw [A.nm]; exact le_max_right _ _

variable {A}

theorem inj_of {R S : Type} [NormedCommRing R] [IsUltrametricDist R] [NormedCommRing S]
    [IsUltrametricDist S] {a : A.B →+* R} {b : A.B →+* S} {r s : ℝ} (G1 : Gen A a r)
    (G2 : Gen A b s) (hnm : ∀ f, ‖f‖ = max ‖a f‖ ‖b f‖) : Function.Injective a := by
  refine (injective_iff_map_eq_zero a).2 fun f hf => ?_
  by_contra hne
  have h0 : 0 < ‖f‖ := norm_pos_iff.2 hne
  have h1 : ‖f‖ = ‖b f‖ := by
    have := hnm f
    rw [hf, norm_zero, max_eq_right (norm_nonneg _)] at this
    exact this
  have hg : 0 < ‖b f‖ := h1 ▸ h0
  set n := A.hi b s (b f)
  have hL : 0 < ‖b f‖ * s ^ (-n) * r ^ n :=
    mul_pos (mul_pos hg (zpow_pos G2.r0 _)) (zpow_pos G1.r0 _)
  obtain ⟨x, hx⟩ := A.dense f (min ‖b f‖ (‖b f‖ * s ^ (-n) * r ^ n)) (lt_min hg hL)
  have hx1 := hx.trans_le (min_le_left _ _)
  have hx2 := hx.trans_le (min_le_right _ _)
  have hap : IsDigitSumApproximation b (b f) x := by
    unfold IsDigitSumApproximation
    rw [← map_sub]
    exact (G2.cont _).trans_lt hx1
  have h2 : ‖x n‖ * s ^ n = ‖b f‖ := dom_hi G2 hap
  have h3 : ‖x n‖ = ‖b f‖ * s ^ (-n) := by
    rw [← h2, mul_assoc, ← zpow_add₀ G2.r0.ne']
    simp
  have h4 := G1.orth x n
  have h5 : ‖a (A.ds x)‖ ≤ ‖f - A.ds x‖ := by
    have := G1.cont (f - A.ds x)
    rwa [map_sub, hf, zero_sub, norm_neg] at this
  rw [h3] at h4
  exact absurd (h4.trans h5) (not_le.2 hx2)

theorem dom_of {R : Type} [NormedCommRing R] [IsUltrametricDist R] {a : A.B →+* R} {r : ℝ}
    (G : Gen A a r) : IsDomain R := by
  have : Nontrivial R := ⟨⟨1, 0, one_ne G⟩⟩
  have : NoZeroDivisors R := ⟨fun {f g} h => by
    have h1 := mul_norm G f g
    rw [h, norm_zero] at h1
    rcases mul_eq_zero.1 h1.symm with h2 | h2
    · exact Or.inl (norm_eq_zero.1 h2)
    · exact Or.inr (norm_eq_zero.1 h2)⟩
  exact NoZeroDivisors.to_isDomain R

theorem ap_of {R : Type} [NormedCommRing R] [IsUltrametricDist R] {a : A.B →+* R} {r : ℝ}
    (G : Gen A a r) {f : A.B} {x : ℤ →₀ F} (h : ‖f - A.ds x‖ < ‖a f‖) : IsDigitSumApproximation a (a f) x := by
  unfold IsDigitSumApproximation
  rw [← map_sub]
  exact (G.cont _).trans_lt h

theorem cross_of (hp : 1 < p) (h1 : Function.Injective A.a1) (h2 : Function.Injective A.a2)
    {f : A.B} (hf : f ≠ 0) : A.hi1 (A.a1 f) ≤ A.lo2 (A.a2 f) := by
  have G1 := radiusHypotheses_firstRestriction A (by omega)
  have G2 := radiusHypotheses_secondRestriction A
  have hu : 0 < ‖A.a1 f‖ := norm_pos_iff.2 fun h => hf (h1 (by rw [h, map_zero]))
  have hv : 0 < ‖A.a2 f‖ := norm_pos_iff.2 fun h => hf (h2 (by rw [h, map_zero]))
  obtain ⟨x, hx⟩ := A.dense f _ (lt_min hu hv)
  have a1 := ap_of G1 (hx.trans_le (min_le_left _ _))
  have a2 := ap_of G2 (hx.trans_le (min_le_right _ _))
  unfold AnnulusRings.hi1 AnnulusRings.lo2
  set i := A.hi A.a1 (A.ρ ^ p) (A.a1 f)
  set j := A.lo A.a2 A.ρ (A.a2 f)
  have e1 : ‖x i‖ * (A.ρ ^ p) ^ i = ‖A.a1 f‖ := dom_hi G1 a1
  have e2 : ‖x j‖ * A.ρ ^ j = ‖A.a2 f‖ := dom_lo G2 a2
  have e3 := a1.le G1 j
  have e4 := a2.le G2 i
  rw [← e1] at e3
  rw [← e2] at e4
  have hρ := A.ρ0
  have pi : 0 < ‖x i‖ := by
    by_contra hc
    have : ‖x i‖ = 0 := le_antisymm (not_lt.1 hc) (norm_nonneg _)
    rw [this, zero_mul] at e1
    exact hu.ne e1
  have pj : 0 < ‖x j‖ := by
    by_contra hc
    have : ‖x j‖ = 0 := le_antisymm (not_lt.1 hc) (norm_nonneg _)
    rw [this, zero_mul] at e2
    exact hv.ne e2
  have z1 : ∀ k : ℤ, (A.ρ ^ p) ^ k = A.ρ ^ ((p : ℤ) * k) := by
    intro k
    rw [zpow_mul, zpow_natCast]
  rw [z1, z1] at e3
  have e5 := mul_le_mul e3 e4 (mul_nonneg pi.le (zpow_nonneg hρ.le _))
    (mul_nonneg pi.le (zpow_nonneg hρ.le _))
  have e6 : ‖x i‖ * ‖x j‖ * A.ρ ^ ((p : ℤ) * j + i) ≤ ‖x i‖ * ‖x j‖ * A.ρ ^ ((p : ℤ) * i + j) := by
    rw [zpow_add₀ hρ.ne', zpow_add₀ hρ.ne']
    nlinarith [e5]
  have e7 := le_of_mul_le_mul_left e6 (mul_pos pi pj)
  have e8 := (zpow_right_strictAnti₀ hρ A.ρ1).le_iff_ge.1 e7
  have hp' : (1 : ℤ) < p := by exact_mod_cast hp
  by_contra hc
  have hc' : j < i := not_le.1 hc
  nlinarith

theorem frobenius_uniformizer_zpow₂ (i : ℤ) : A.φ (A.a2 ((A.π ^ i : A.Bˣ) : A.B)) = A.a1 ((A.π ^ i : A.Bˣ) : A.B) := by
  have h : Units.map ((A.φ.toRingHom.comp A.a2 : A.B →+* A.B1) : A.B →* A.B1) A.π =
      Units.map (A.a1 : A.B →* A.B1) A.π := Units.ext A.φπ
  have h2 := congrArg (fun u => ((u ^ i : A.B1ˣ) : A.B1)) h
  simp only [← map_zpow] at h2
  exact h2

open Classical in
theorem frobenius_digitSum₂ (hp : 0 < p) (x : ℤ →₀ F) :
    A.φ (A.a2 (A.ds x)) = A.a1 (A.ds (x.mapRange (· ^ p) (zero_pow hp.ne'))) := by
  rw [digitSum_eq_sum_of_support_subset (x := x.mapRange (· ^ p) (zero_pow hp.ne')) (S := x.support)
    Finsupp.support_mapRange, digitSum_eq_sum_support, map_sum, map_sum, map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp only [AnnulusRings.trm, map_mul, frobenius_uniformizer_zpow₂, Finsupp.mapRange_apply]
  have := A.φtm (x i)
  rw [this]

theorem phi_of (hp : 0 < p) (f : A.B2) :
    A.lo1 (A.φ f) = A.lo2 f ∧ A.hi1 (A.φ f) = A.hi2 f := by
  have G1 := radiusHypotheses_firstRestriction A hp
  have G2 := radiusHypotheses_secondRestriction A
  have key : {n | A.IsDominantIndex₂ A.a1 (A.ρ ^ p) (A.φ f) n} = {n | A.IsDominantIndex₂ A.a2 A.ρ f n} := by
    by_cases hf : f = 0
    · subst hf
      ext n
      simp [AnnulusRings.IsDominantIndex₂]
    obtain ⟨x, hx⟩ := ap_exists G2 hf
    have hn : ∀ g : A.B2, ‖A.φ g‖ = ‖g‖ ^ p := A.nφ
    have hx2 : IsDigitSumApproximation A.a1 (A.φ f) (x.mapRange (· ^ p) (zero_pow hp.ne')) := by
      unfold IsDigitSumApproximation
      rw [← frobenius_digitSum₂ hp, ← map_sub, hn, hn]
      exact pow_lt_pow_left₀ hx (norm_nonneg _) hp.ne'
    ext n
    change A.IsDominantIndex₂ A.a1 (A.ρ ^ p) (A.φ f) n ↔ A.IsDominantIndex₂ A.a2 A.ρ f n
    rw [dom_iff G1 hx2, dom_iff G2 hx, Finsupp.mapRange_apply, hn, norm_pow]
    have e : ‖x n‖ ^ p * (A.ρ ^ p) ^ n = (‖x n‖ * A.ρ ^ n) ^ p := by
      rw [mul_pow, ← zpow_natCast, ← zpow_natCast, ← zpow_natCast, ← zpow_mul, ← zpow_mul,
        mul_comm (p : ℤ) n]
    rw [e, pow_left_inj₀ (mul_nonneg (norm_nonneg _) (zpow_nonneg A.ρ0.le _)) (norm_nonneg _) hp.ne']
  simp only [AnnulusRings.lo1, AnnulusRings.hi1, AnnulusRings.lo2, AnnulusRings.hi2, AnnulusRings.lo, AnnulusRings.hi, key]
  exact ⟨trivial, trivial⟩

theorem near_lt {R : Type} [NormedCommRing R] [IsUltrametricDist R] {a : A.B →+* R} {r : ℝ}
    (G : Gen A a r) {f : A.B} {x : ℤ →₀ F} (hx : IsDigitSumApproximation a (a f) x) {n : ℤ}
    (h1 : A.lo a r (a f) = n) (h2 : A.hi a r (a f) = n) :
    ‖a ((A.trm (x n) n - f) * A.trm (x n)⁻¹ (-n))‖ < 1 := by
  obtain ⟨h3, h4⟩ := near_idx G hx h1 h2
  have hc := x_ne hx h3
  have hs := norm_term_mul_norm_term_inv (a := a) (r := r) G hc n
  rw [G.term (x n) n, h3] at hs
  have hu : 0 < ‖a (A.trm (x n)⁻¹ (-n))‖ := by
    by_contra hc2
    have h5 : ‖a (A.trm (x n)⁻¹ (-n))‖ = 0 := le_antisymm (not_lt.1 hc2) (norm_nonneg _)
    rw [h5] at hs
    simp at hs
  rw [map_mul, mul_norm G, map_sub, norm_sub_rev, ← hs]
  exact mul_lt_mul_of_pos_right h4 hu

theorem unit_of (hp : 1 < p) (h1 : Function.Injective A.a1) (h2 : Function.Injective A.a2)
    (f : A.B) : IsUnit f ↔ f ≠ 0 ∧ A.hi2 (A.a2 f) = A.lo1 (A.a1 f) := by
  have G1 := radiusHypotheses_firstRestriction A (by omega)
  have G2 := radiusHypotheses_secondRestriction A
  have n1 : ∀ {g : A.B}, g ≠ 0 → A.a1 g ≠ 0 := fun hg h => hg (h1 (by rw [h, map_zero]))
  have n2 : ∀ {g : A.B}, g ≠ 0 → A.a2 g ≠ 0 := fun hg h => hg (h2 (by rw [h, map_zero]))
  have : Nontrivial A.B := ⟨⟨1, 0, fun h => one_ne G1 (by simpa using congrArg A.a1 h)⟩⟩
  constructor
  · intro hu
    obtain ⟨g, hg⟩ := hu.exists_right_inv
    have hf : f ≠ 0 := by
      rintro rfl
      simp at hg
    have h0 : g ≠ 0 := by
      rintro rfl
      simp at hg
    refine ⟨hf, ?_⟩
    have c1 := cross_of hp h1 h2 hf
    have c2 := cross_of hp h1 h2 h0
    have u1 := ((unit_gen G1 _).1 (hu.map A.a1)).2
    have u2 := ((unit_gen G2 _).1 (hu.map A.a2)).2
    have m1 := hi_mul G1 (n1 hf) (n1 h0)
    have m2 := lo_mul G2 (n2 hf) (n2 h0)
    rw [← map_mul, hg, map_one, (idx_one G1).2] at m1
    rw [← map_mul, hg, map_one, (idx_one G2).1] at m2
    unfold AnnulusRings.hi1 AnnulusRings.lo2 at c1 c2
    unfold AnnulusRings.hi2 AnnulusRings.lo1
    omega
  · rintro ⟨hf, h⟩
    have c1 := cross_of hp h1 h2 hf
    have l1 := lo_le_hi G1 (n1 hf)
    have l2 := lo_le_hi G2 (n2 hf)
    unfold AnnulusRings.hi1 AnnulusRings.lo2 at c1
    unfold AnnulusRings.hi2 AnnulusRings.lo1 at h
    have hu : 0 < ‖A.a1 f‖ := norm_pos_iff.2 (n1 hf)
    have hv : 0 < ‖A.a2 f‖ := norm_pos_iff.2 (n2 hf)
    obtain ⟨x, hx⟩ := A.dense f _ (lt_min hu hv)
    have a1 := ap_of G1 (hx.trans_le (min_le_left _ _))
    have a2 := ap_of G2 (hx.trans_le (min_le_right _ _))
    set n := A.lo A.a1 (A.ρ ^ p) (A.a1 f) with hn
    have b1 := near_lt G1 a1 rfl (show A.hi A.a1 (A.ρ ^ p) (A.a1 f) = n by omega)
    have b2 := near_lt G2 a2 (show A.lo A.a2 A.ρ (A.a2 f) = n by omega) h
    have hc : x n ≠ 0 := x_ne a1 (near_idx G1 a1 rfl
      (show A.hi A.a1 (A.ρ ^ p) (A.a1 f) = n by omega)).1
    refine unit_of_near (t := A.trm (x n) n) (u := A.trm (x n)⁻¹ (-n)) (term_mul_term_inv_eq_one hc n) ?_
    rw [A.nm]
    exact max_lt b1 b2

theorem indx (hp : 1 < p) : A.HasIndexTheory := by
  have G1 := radiusHypotheses_firstRestriction A (by omega)
  have G2 := radiusHypotheses_secondRestriction A
  have h1 : Function.Injective A.a1 := inj_of G1 G2 A.nm
  have h2 : Function.Injective A.a2 :=
    inj_of G2 G1 fun f => by rw [A.nm f, max_comm]
  have := dom_of G1
  exact
    { s1 := side G1 h1
      s2 := side G2 h2
      dom := h1.isDomain A.a1
      dom1 := dom_of G1
      dom2 := dom_of G2
      cross := fun _ hf => cross_of hp h1 h2 hf
      phi := phi_of (by omega)
      unit := unit_of hp h1 h2 }

end AnnulusIndexTheory₂

theorem tIndx (p : ℕ) [Fact p.Prime] (F : Type) [NontriviallyNormedField F] [IsUltrametricDist F]
    [IsAlgClosed F] [CharP F p] : T.AnnulusIndexTheory p F :=
  fun _ => AnnulusIndexTheory₂.indx (Fact.out : p.Prime).one_lt

end PhiModuleTheory.C
end
