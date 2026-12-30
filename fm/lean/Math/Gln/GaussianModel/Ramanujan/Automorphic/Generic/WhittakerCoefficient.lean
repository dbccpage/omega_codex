import Gln.GaussianModel.Ramanujan.Automorphic.Generic.WhittakerLatticeSupport

set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace RamanujanBound.Cusp
open NumberField MeasureTheory GaussianFoundations.Ideles RamanujanBound.Statement Matrix Automorphic.Tate
variable {E : Type} [Field E] [NumberField E]

section
variable {ι : Type} [Fintype ι] {f : (ι → Adele E) → ℂ}

theorem integral_cell_add (p : ∀ v x, f (rat v + x) = f x) (y) : ∫ x, f (x + y) ∂cell E ι = ∫ x, f x ∂cell E ι := by
  have := countable E
  have : Countable (rat (F := E) (ι := ι)).range := (AddMonoidHom.rangeRestrict_surjective _).countable
  have d (y) : IsAddFundamentalDomain (rat (F := E) (ι := ι)).range ((· + y) ⁻¹' Set.univ.pi fun _ : ι => domain E) :=
    .mk' ((MeasurableSet.univ_pi fun _ => measurableSet_domain).preimage (measurable_add_const y)).nullMeasurableSet fun x => by
      obtain ⟨v, m, u⟩ := existsUnique_rat (x + y)
      simp only [← add_assoc] at m u
      exact ⟨⟨_, v, rfl⟩, m, by rintro ⟨_, w, rfl⟩ m; exact Subtype.ext (congrArg rat (u w m))⟩
  rw [cell_eq, ← (measurePreserving_add_right volume y).setIntegral_preimage_emb (measurableEmbedding_addRight y) f,
    (d y).setIntegral_eq (d 0) (by rintro ⟨_, v, rfl⟩ x; exact (congrArg f (add_assoc ..)).trans (p v _))]
  simp only [add_zero, Set.preimage_id']

def IsShear {R : Type} [Zero R] (Y : Matrix ι ι R) : Prop := ∃ S : ι → Prop, ∀ i j, ¬S i ∨ S j → Y i j = 0

theorem IsShear.integral {Y : Matrix ι ι (Adele E)} (s : IsShear Y) (p : OnTorus f) : ∫ x, f (x + Y *ᵥ x) ∂cell E ι = ∫ x, f x ∂cell E ι := by
  classical
  obtain ⟨S, s⟩ := s
  let e := (MeasurableEquiv.piEquivPiSubtypeProd (fun _ => Adele E) S).symm
  have he (a b i) : e (a, b) i = if h : S i then a ⟨i, h⟩ else b ⟨i, h⟩ := rfl
  have m := (measurePreserving_piEquivPiSubtypeProd (fun _ : ι => volume.restrict (domain E)) S).symm
  have split {f : (ι → Adele E) → ℂ} (c : Continuous f) : ∫ x, f x ∂cell E ι = ∫ b, ∫ a, f (e (a, b)) ∂cell E _ ∂cell E _ :=
    (m.integral_comp' f).symm.trans (integral_prod_symm _ (m.integrable_comp_of_integrable (integrable_cell c)))
  rw [split p.1, split (p.1.comp' (continuous_id'.fun_add (continuous_const.matrix_mulVec continuous_id')))]
  refine congrArg _ (funext fun b => .trans (congrArg _ (funext fun a => congrArg f ?_))
    (integral_cell_add (f := fun a => f (e (a, b))) (fun v a => ?_) fun i => (Y *ᵥ e (0, b)) i))
  · have : Y *ᵥ e (a, b) = Y *ᵥ e (0, b) := funext fun i => Finset.sum_congr rfl fun j _ => by by_cases h : S j <;> simp [he, h, s]
    rw [this]
    ext i
    by_cases h : S i <;> simp [he, h, mulVec, dotProduct, s]
  · rw [← p.2 (fun i => if h : S i then v ⟨i, h⟩ else 0) (e (a, b))]
    exact congrArg f (funext fun i => by by_cases h : S i <;> simp [he, h])

end

variable {n : ℕ} {φ W : GA n E → ℂ} {k : Fin n} {ξ η : Fin n → E} {g : GA n E}

structure Stage (φ : GA n E → ℂ) (k : ℕ) (W : GA n E → ℂ) : Prop where
  ne_zero : W ≠ 0
  continuous : Continuous W
  bounded : ∃ C, ∀ g, ‖W g‖ ≤ C
  right {ι : Type} (s : Finset ι) (c : ι → ℂ) (h : ι → GA n E) : (∀ g, ∑ i ∈ s, c i * φ (g * h i) = 0) → ∀ g, ∑ i ∈ s, c i * W (g * h i) = 0
  left (γ : GL (Fin n) E) (Y) : γ.1 = 1 + Y → IsShear Y → (∀ i j : Fin n, k ≤ i ∨ k < j → Y i j = 0) → ∀ g, W (global γ * g) = W g
  cuspidal (r) : 0 < r → r ≤ k → ∀ g, ∫ x, W (unipotent r x * g) ∂box n E = 0
  columns (i j : Fin n) : k ≤ i → i.1 + 1 = j → ∃ a : E, a ≠ 0 ∧ ∀ x g, W (column j x * g) = psi (algebraMap E _ a * x i) * W g

def coeff (W : GA n E → ℂ) (k : Fin n) (ξ : Fin n → E) (g : GA n E) : ℂ := modes (fun x => W (column k x * g)) ξ

@[fun_prop] theorem continuous_column : Continuous (column (R := Adele E) k) :=
  continuous_unipotent.comp (continuous_pi fun i => continuous_pi fun j => by split_ifs <;> fun_prop)

namespace Stage
variable (s : Stage φ k W)
include s

theorem onTorus (g) : OnTorus fun x => W (column k x * g) := ⟨s.continuous.comp' (continuous_column.mul_const g), fun v x => by
  rw [column_add, mul_assoc, ← s.left (column k v) _ (column_val v) ⟨(· < k), ?_⟩ ?_ (_ * g), map_column]; rfl
  all_goals simp only [vecMulVec_apply, cut, Pi.single_apply]; grind⟩

theorem integrand (ξ : Fin n → E) (g) : OnTorus fun x => W (column k x * g) * psi (-(rat ξ ⬝ᵥ x)) :=
  ⟨(s.onTorus g).1.mul (by fun_prop), fun v x => by
    rw [(s.onTorus g).2, dotProduct_add, AddChar.map_neg_eq_inv, AddChar.map_neg_eq_inv, AddChar.map_add_eq_mul, psi_rat, one_mul]⟩

theorem coeff_column (y) : coeff W k ξ (column k y * g) = psi (rat ξ ⬝ᵥ y) * coeff W k ξ g := by
  rw [coeff, coeff, modes, modes,
    ← integral_cell_add (f := fun x => W (column k x * g) * psi (-(rat ξ ⬝ᵥ x))) (s.integrand ξ g).2 y, ← integral_const_mul]
  refine congrArg _ (funext fun x => ?_)
  rw [mul_left_comm, ← coe_psi_add, column_add, mul_assoc, dotProduct_add, neg_add_rev, add_neg_cancel_left]

theorem coeff_mul {h : GA n E} {Y} (e : h.1 = 1 + Y) (sh : IsShear Y) (z : ∀ i j, k ≤ i → Y i j = 0)
    (d : rat η = rat ξ + cut k (rat ξ ᵥ* Y)) : coeff W k ξ (h * g) = coeff (fun g => W (h * g)) k η g := by
  have c (u x : Fin n → Adele E) : cut k u ⬝ᵥ x = u ⬝ᵥ cut k x := by simp [dotProduct, cut]
  have : IsShear (of fun i => cut k (Y i)) := sh.imp fun S h i j p => by simp [cut, h i j p]
  refine (this.integral (s.integrand ξ _)).symm.trans (congrArg _ (funext fun x => ?_))
  rw [show (of fun i => cut k (Y i)) *ᵥ x = Y *ᵥ cut k x from funext fun i => c _ x, ← mul_assoc, ← mul_column e z, mul_assoc, d,
    add_dotProduct, c, dotProduct_add, dotProduct_mulVec]

theorem coeff_global {γ : GL (Fin n) E} {Y} (e : γ.1 = 1 + Y) (sh : IsShear Y) (z : ∀ i j, k ≤ i ∨ k ≤ j → Y i j = 0) :
    coeff W k ξ (global γ * g) = coeff W k (ξ + ξ ᵥ* Y) g := by
  rw [s.coeff_mul (Y := Y.map (algebraMap E _)) (η := ξ + ξ ᵥ* Y), funext (s.left γ Y e sh fun i j p => z i j (p.imp id (le_of_lt (α := ℕ))))]
  · ext i j; simp [e, one_apply]
  · exact sh.imp fun S h i j p => by simp [h i j p]
  · simp +contextual [z]
  · ext j
    obtain l | l := lt_or_ge j k <;> simp [cut, vecMul, dotProduct, l, z, not_lt.2]

theorem lt_of_coeff (h : coeff W k ξ g ≠ 0) {i} (ne : ξ i ≠ 0) : i < k := by
  by_contra l
  obtain ⟨t, ht⟩ := exists_psi_ne E
  have := s.coeff_column (ξ := ξ) (g := g) (Pi.single i (algebraMap E _ (ξ i)⁻¹ * t))
  have z (t : Adele E) : cut k (Pi.single i t) = 0 := funext fun j => by by_cases e : j = i <;> simp [cut, *]
  rw [show column k _ = 1 from Units.ext (by simp [column_val, z]), one_mul, right_eq_mul₀ h, dotProduct_single, rat_apply, ← mul_assoc, ← map_mul] at this
  simp [ne, ht] at this

theorem coeff_zero (pos : 0 < k.1) : coeff W k 0 g = 0 := by
  have (x : Fin n → Fin n → Adele E) : W (unipotent k x * g) = W (column k (x · k) * g) := by
    have e : x = (∑ l ∈ Finset.univ.erase k, fun i j => if j = l then x i l else 0) + fun i j => if j = k then x i k else 0 := by
      rw [Finset.sum_erase_add _ _ (Finset.mem_univ k)]; ext; simp
    conv_lhs => rw [e, unipotent_add, mul_assoc]
    refine Finset.sum_induction _ (fun y => ∀ g, W (unipotent k y * g) = W g) (fun a b p q g => by rw [unipotent_add, mul_assoc, p, q])
      (by simp) (fun l m g => ?_) _
    obtain lt | lt := (Finset.ne_of_mem_erase m).lt_or_gt
    · rw [show unipotent k _ = 1 by ext i j; rw [unipotent_apply, Units.val_one, one_apply]; grind, one_mul]
    · obtain ⟨a, -, h⟩ := s.columns ⟨l - 1, by omega⟩ l (by dsimp; omega) (by dsimp; omega)
      rw [show unipotent k _ = column l (cut k (x · l)) by ext i j; simp only [column, unipotent_apply, cut]; grind, h, cut,
        ite_eq_right (by grind)]
      simp
  have m := measurePreserving_pi _ _ fun _ : Fin n => measurePreserving_eval (fun _ : Fin n => volume.restrict (domain E)) k
  rw [← s.cuspidal k pos le_rfl g]
  simp only [this, coeff, modes, map_zero, zero_dotProduct, neg_zero, AddChar.map_zero_eq_one, Circle.coe_one, mul_one]
  rw [cell, ← m.map_eq]
  exact integral_map m.aemeasurable (s.onTorus g).1.aestronglyMeasurable

theorem exists_coeff {l : Fin n} (lt : l < k) : ∃ a ≠ 0, coeff W k (Pi.single l a) ≠ 0 := by
  have move {η ξ i} (h : coeff W k η ≠ 0) (ne : η i ≠ 0) (e : ξ i = η i) (z : ∀ j, k ≤ j → ξ j = 0) : coeff W k ξ ≠ 0 := fun zero => by
    obtain ⟨g, h⟩ := Function.ne_iff.1 h
    let Y := vecMulVec (Pi.single i (η i)⁻¹) (η - ξ)
    have : Y * Y = 0 := by simp [Y, vecMulVec_mul_vecMulVec, e]
    have := s.coeff_global (ξ := ξ) (g := g) (γ := ⟨1 + Y, 1 - Y, by simp [add_mul, mul_sub, this], by simp [mul_add, sub_mul, this]⟩) rfl
      ⟨(· = i), by rintro a b (p | p) <;> simp [Y, vecMulVec_apply, p, e]⟩ (by
        rintro a b (p | p)
        · simp [Y, vecMulVec_apply, ((s.lt_of_coeff h ne).trans_le p).ne']
        · simp [Y, vecMulVec_apply, z b p, not_not.1 (mt (s.lt_of_coeff h) p.not_gt)])
    exact h (by simpa [zero, Y, vecMul_vecMulVec, e, ne] using this.symm)
  obtain ⟨g, ne⟩ := Function.ne_iff.1 s.ne_zero
  obtain ⟨η, h⟩ : ∃ η, coeff W k η ((column k 0)⁻¹ * g) ≠ 0 := not_forall.1 fun h => ne (by simpa using congrFun ((s.onTorus _).eq_zero h) 0)
  obtain ⟨i, ne⟩ := Function.ne_iff.1 fun z : η = 0 => h (z ▸ s.coeff_zero (by omega))
  have := move (ξ := cut k fun _ => η i) (Function.ne_iff.2 ⟨_, h⟩) ne (by simp [cut, s.lt_of_coeff h ne]) fun j p => by simp [cut, p.not_gt]
  exact ⟨η i, ne, move (i := l) this (by simpa [cut, lt]) (by simp [cut, lt]) fun j p => by simp [(lt.trans_le p).ne']⟩

theorem step {l : Fin n} (e : l.1 + 1 = k) : ∃ a ≠ 0, Stage φ l (coeff W k (Pi.single l a)) := by
  obtain ⟨a, z, ne⟩ := s.exists_coeff (l := l) (by omega)
  obtain ⟨C, b⟩ := s.bounded
  have b (g) (t : Adele E) : ‖W g * psi t‖ ≤ C := by simpa using b g
  have c := s.continuous
  have fix {R : Type} [CommRing R] {Y : Matrix (Fin n) (Fin n) R} (h : ∀ j, Y l j = 0) (a) : Pi.single l a ᵥ* Y = 0 := by ext; simp [h]
  have single : rat (Pi.single l a) = Pi.single l (algebraMap E (Adele E) a) := by ext j; by_cases h : j = l <;> simp [h]
  refine ⟨a, z, ne, ?_, ⟨C, fun g => ?_⟩, fun t d h p g => ?_, fun γ Y p sh z g => ?_, fun r pos le g => ?_, fun i j p q => ?_⟩
  · exact continuous_of_dominated (fun g => (s.integrand _ g).1.aestronglyMeasurable) (fun g => .of_forall fun x => b ..) (integrable_const C)
      (.of_forall fun x => (c.comp (continuous_const_mul _)).mul_const _)
  · exact (norm_integral_le_of_norm_le_const (.of_forall fun x => b ..)).trans (by simp)
  · simp only [coeff, modes, ← integral_const_mul]
    rw [← integral_finsetSum _ fun i _ => (integrable_cell (s.integrand _ _).1).const_mul _]
    simp only [← mul_assoc, ← Finset.sum_mul, s.right t d h p, zero_mul, integral_zero]
  · rw [s.coeff_global p sh fun i j p => z i j (by omega), fix fun j => z l j (.inl le_rfl), add_zero]
  · have (y : Fin n → Fin n → Adele E) := s.coeff_mul (ξ := Pi.single l a) (η := Pi.single l a) (g := g) (h := unipotent r y) rfl
      ⟨(·.1 < r), by simp only [of_apply]; grind⟩ (by simp only [of_apply]; grind)
      (by rw [single, fix (by simp [le.not_gt])]; ext; simp [cut])
    simp only [this]
    simp only [coeff, modes]
    rw [integral_integral_swap (.of_bound (Continuous.aestronglyMeasurable ?_) C (.of_forall fun x => b ..))]
    · simp only [integral_mul_const, s.cuspidal r pos (by omega), zero_mul, integral_zero]
    · exact (c.comp' (continuous_unipotent.fst'.fun_mul (continuous_column.snd'.mul_const g))).fun_mul
        (continuous_coe_psi.comp' (continuous_const.dotProduct continuous_snd).fun_neg)
  · obtain rfl | p := (Fin.le_def.2 p).eq_or_lt
    · obtain rfl : k = j := by omega
      exact ⟨a, z, fun x g => by rw [s.coeff_column, single, single_dotProduct]⟩
    refine (s.columns i j (by omega) q).imp fun a' h => ⟨h.1, fun y g => ?_⟩
    simp only [coeff, modes, ← integral_const_mul]
    refine congrArg _ (funext fun x => ?_)
    rw [← mul_assoc, mul_column (column_val x) (by simp only [vecMulVec_apply, cut]; grind), mul_assoc, h.2, mul_assoc]
    simp [vecMulVec_mulVec, cut, show ¬i < k by omega, show k < j by omega]

end Stage

theorem exists_whittaker {φ : GA (n + 1) E → ℂ} (c : IsCuspForm φ) : ∃ W, Stage φ 0 W := by
  have (k : Fin (n + 1)) : ∃ W, Stage φ k W := by
    induction k using Fin.reverseInduction with
    | last => exact ⟨φ, c.ne_zero, c.continuous, c.bounded, fun _ _ _ h => h, fun γ _ _ _ _ => c.left γ,
        fun r p l => (isCuspidal_iff c.continuous c.left).1 c.cuspidal r p (Nat.lt_succ_of_le l), by grind⟩
    | cast k ih => exact ih.elim fun _ s => (s.step (l := k.castSucc) rfl).elim fun _ h => ⟨_, h.2⟩
  exact this 0

end RamanujanBound.Cusp
