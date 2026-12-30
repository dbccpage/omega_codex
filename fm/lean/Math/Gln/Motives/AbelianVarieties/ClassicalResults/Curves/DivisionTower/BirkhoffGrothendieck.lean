import Gln.Motives.AbelianVarieties.ClassicalResults.Curves.DivisionTower.Defs

noncomputable section
namespace AbelianMotives.ClassicalResults₂.Curves
open ShtukaTheory.Abelian Polynomial Module
open scoped LaurentSeries

namespace Birkhoff
variable {K : Type} [Field K]

def atInfinity : K[X] →+* K⸨X⸩ := eval₂RingHom HahnSeries.C (HahnSeries.single (-1) 1)

def Pole (x : K⸨X⸩) (k : ℕ) : Prop := ∀ n : ℤ, n < -k → x.coeff n = 0

theorem coeff_atInfinity_mul (P : K[X]) (x : K⸨X⸩) (m : ℤ) :
    (atInfinity P * x).coeff m = ∑ n ∈ P.support, P.coeff n * x.coeff (m + n) := by
  have h : atInfinity P = ∑ n ∈ P.support, (HahnSeries.single (-(n : ℤ)) (P.coeff n) : K⸨X⸩) := by
    rw [atInfinity, coe_eval₂RingHom, eval₂_eq_sum, Polynomial.sum]
    refine Finset.sum_congr rfl fun n _ => ?_
    rw [HahnSeries.single_pow, HahnSeries.C_apply, HahnSeries.single_mul_single]
    simp
  rw [h, Finset.sum_mul, HahnSeries.coeff_sum]
  refine Finset.sum_congr rfl fun n _ => ?_
  rw [HahnSeries.coeff_single_mul, sub_neg_eq_add]

theorem Pole.mul {x : K⸨X⸩} {e k : ℕ} (hx : Pole x e) {P : K[X]} (hP : ∀ n, P.coeff n ≠ 0 → e + n ≤ k) :
    Pole (atInfinity P * x) k := fun m hm => by
  rw [coeff_atInfinity_mul]
  refine Finset.sum_eq_zero fun n hn => ?_
  have := hP n (mem_support_iff.1 hn)
  rw [hx _ (by omega), mul_zero]

theorem Pole.lead {x : K⸨X⸩} {e k : ℕ} (hx : Pole x e) {P : K[X]} (hP : ∀ n, P.coeff n ≠ 0 → e + n ≤ k) :
    (atInfinity P * x).coeff (-k) = P.coeff (k - e) * x.coeff (-e) := by
  rw [coeff_atInfinity_mul, Finset.sum_eq_single (k - e)]
  · by_cases h : P.coeff (k - e) = 0
    · rw [h, zero_mul, zero_mul]
    · have := hP _ h
      rw [show (-k + ((k - e : ℕ) : ℤ)) = -e by omega]
  · intro n hn hne
    have := hP n (mem_support_iff.1 hn)
    rw [hx _ (by omega), mul_zero]
  · intro h
    rw [notMem_support_iff.1 h, zero_mul]

theorem exists_pole (x : K⸨X⸩) : ∃ k, ∀ k' ≥ k, Pole x k' :=
  ⟨(-x.order).toNat, fun k' hk n hn => HahnSeries.coeff_eq_zero_of_lt_order (by omega)⟩

theorem eq_zero_of_vanishes {P : K[X]} (h : ∀ n : ℤ, n < 1 → (atInfinity P).coeff n = 0) : P = 0 := by
  have one : Pole (1 : K⸨X⸩) 0 := fun n hn => by
    rw [HahnSeries.coeff_one, if_neg (by omega)]
  have := one.lead (P := P) (k := P.natDegree) fun n hn => by simpa using le_natDegree_of_ne_zero hn
  rw [mul_one, h _ (by omega)] at this
  simpa using this.symm

theorem vanishes_mul {x y : K⸨X⸩} (hx : ∀ n : ℤ, n < 1 → x.coeff n = 0) (hy : ∀ n : ℤ, n < 1 → y.coeff n = 0) :
    ∀ n : ℤ, n < 1 → (x * y).coeff n = 0 := by
  have key (z : K⸨X⸩) : (∀ n : ℤ, n < 1 → z.coeff n = 0) ↔ ((1 : ℤ) : WithTop ℤ) ≤ z.orderTop := by
    rw [HahnSeries.le_orderTop_iff_forall]
    simp only [WithTop.coe_lt_coe]
  rw [key] at hx hy ⊢
  refine le_trans ?_ ((add_le_add hx hy).trans HahnSeries.orderTop_add_le_mul)
  rw [← WithTop.coe_add, WithTop.coe_le_coe]
  norm_num

variable {B : Type} [CommRing B] [Algebra K[X] B] {ι κ : Type} [Fintype ι] [Fintype κ]

theorem map_sum_smul {β : B →+* K⸨X⸩} (hβ : ∀ P, β (algebraMap K[X] B P) = atInfinity P) (P : κ → K[X]) (f : κ → B) :
    β (∑ l, P l • f l) = ∑ l, atInfinity (P l) * β (f l) := by
  simp only [map_sum, Algebra.smul_def, map_mul, hβ]

theorem linearIndependent_poles (f : Basis κ K[X] B) {b : ι → B →+* K⸨X⸩}
    (hb : ∀ i P, b i (algebraMap K[X] B P) = atInfinity P) (inj : Function.Injective b) :
    LinearIndependent K⸨X⸩ fun i l => b i (f l) := by
  have h := (linearIndependent_monoidHom B K⸨X⸩).comp (fun i => (b i : B →* K⸨X⸩))
    fun i i' e => inj (RingHom.ext fun u => DFunLike.congr_fun e u)
  rw [Fintype.linearIndependent_iff] at h ⊢
  refine fun c hc => h c (funext fun u => ?_)
  have hc' (l : κ) : ∑ i, c i * b i (f l) = 0 := by simpa using congrFun hc l
  have : ∑ i, c i * b i u = 0 := by
    rw [← f.sum_repr u]
    simp only [map_sum_smul (hb _), Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_eq_zero fun l _ => ?_
    simp only [mul_left_comm (c _)]
    rw [← Finset.mul_sum, hc', mul_zero]
  simpa using this

theorem card_poles_le (f : Basis κ K[X] B) {b : ι → B →+* K⸨X⸩}
    (hb : ∀ i P, b i (algebraMap K[X] B P) = atInfinity P) (inj : Function.Injective b) :
    Fintype.card ι ≤ Fintype.card κ := by
  simpa using (linearIndependent_poles f hb inj).fintype_card_le_finrank

theorem norm_eq_prod (f : Basis ι K[X] B) {b : ι → B →+* K⸨X⸩}
    (hb : ∀ i P, b i (algebraMap K[X] B P) = atInfinity P) (inj : Function.Injective b) (u : B) :
    atInfinity (Algebra.norm K[X] u) = ∏ i, b i u := by
  classical
  let M : Matrix ι ι K⸨X⸩ := Matrix.of fun i l => b i (f l)
  have hM : IsUnit M := Matrix.linearIndependent_rows_iff_isUnit.1 (linearIndependent_poles f hb inj)
  have e : M * (atInfinity (K := K)).mapMatrix (Algebra.leftMulMatrix f u) = Matrix.diagonal (fun i => b i u) * M := by
    ext1 i l
    rw [Matrix.diagonal_mul, Matrix.mul_apply]
    change _ = b i u * b i (f l)
    rw [← map_mul, ← f.sum_repr (u * f l), map_sum_smul (hb i)]
    refine Finset.sum_congr rfl fun m _ => ?_
    rw [mul_comm, ← Algebra.leftMulMatrix_eq_repr_mul]
    rfl
  have d := congrArg Matrix.det e
  rw [Matrix.det_mul, Matrix.det_mul, Matrix.det_diagonal, ← RingHom.map_det, ← Algebra.norm_eq_matrix_det,
    mul_comm] at d
  exact mul_right_cancel₀ ((Matrix.isUnit_iff_isUnit_det M).1 hM).ne_zero d

theorem eq_zero_of_vanishes_poles [IsDomain B] (f : Basis ι K[X] B) {b : ι → B →+* K⸨X⸩}
    (hb : ∀ i P, b i (algebraMap K[X] B P) = atInfinity P) (inj : Function.Injective b) {u : B}
    (hu : ∀ i (n : ℤ), n < 1 → (b i u).coeff n = 0) : u = 0 := by
  have := f.index_nonempty
  refine (Algebra.norm_eq_zero_iff_of_basis f).1 (eq_zero_of_vanishes ?_)
  rw [norm_eq_prod f hb inj]
  exact Finset.prod_induction_nonempty _ (fun x : K⸨X⸩ => ∀ n : ℤ, n < 1 → x.coeff n = 0)
    (fun _ _ => vanishes_mul) Finset.univ_nonempty fun i _ => hu i

theorem exists_exchange [DecidableEq κ] (f : Basis κ K[X] B) (P : κ → K[X]) (l : κ) (h : IsUnit (P l)) :
    ∃ f' : Basis κ K[X] B, ⇑f' = Function.update f l (∑ m, P m • f m) := by
  have : IsUnit (f.det (Function.update f l (∑ m, P m • f m))) := by
    rw [Basis.det_apply, Basis.toMatrix_update, Basis.toMatrix_self, ← Matrix.cramer_apply, Matrix.cramer_one,
      f.repr_sum_self]
    exact h
  obtain ⟨h1, h2⟩ := f.is_basis_iff_det.2 this
  exact ⟨Basis.mk h1 h2.ge, Basis.coe_mk _ _⟩

theorem exists_basis_lead (f₀ : Basis κ K[X] B) {b : ι → B →+* K⸨X⸩}
    (hb : ∀ i P, b i (algebraMap K[X] B P) = atInfinity P)
    (h0 : ∀ u : B, (∀ i (n : ℤ), n < 1 → (b i u).coeff n = 0) → u = 0) :
    ∃ (f : Basis κ K[X] B) (e : κ → ℕ), (∀ i l, Pole (b i (f l)) (e l)) ∧
      ∀ c : κ → K, (∀ i, ∑ l, c l * (b i (f l)).coeff (-e l) = 0) → c = 0 := by
  classical
  have ex : ∃ s : ℕ, ∃ (f : Basis κ K[X] B) (e : κ → ℕ), (∀ i l, Pole (b i (f l)) (e l)) ∧ ∑ l, e l = s := by
    choose k hk using fun i l => exists_pole (b i (f₀ l))
    exact ⟨_, f₀, fun l => Finset.univ.sup fun i => k i l,
      fun i l => hk i l _ (Finset.le_sup (f := fun i => k i l) (Finset.mem_univ i)), rfl⟩
  obtain ⟨f, e, he, hs⟩ := Nat.find_spec ex
  refine ⟨f, e, he, fun c hc => by_contra fun c0 => ?_⟩
  obtain ⟨l₀, hl₀, hmax⟩ := (Finset.univ.filter fun l => c l ≠ 0).exists_max_image e (by
    obtain ⟨l, hl⟩ := Function.ne_iff.1 c0
    exact ⟨l, by simpa using hl⟩)
  have cl₀ : c l₀ ≠ 0 := by simpa using hl₀
  let P : κ → K[X] := fun l => monomial (e l₀ - e l) (c l)
  have hP (l n) (h : (P l).coeff n ≠ 0) : e l + n ≤ e l₀ := by
    simp only [P, coeff_monomial] at h
    split_ifs at h with h'
    · have := hmax l (by simpa using h)
      omega
    · exact absurd rfl h
  obtain ⟨f', hf'⟩ := exists_exchange f P l₀ (by
    simp only [P, Nat.sub_self, monomial_zero_left]
    exact isUnit_C.2 cl₀.isUnit)
  have small (i) (n : ℤ) (hn : n ≤ -e l₀) : (b i (f' l₀)).coeff n = 0 := by
    rw [hf', Function.update_self, map_sum_smul (hb i), HahnSeries.coeff_sum]
    rcases hn.lt_or_eq with hn | rfl
    · exact Finset.sum_eq_zero fun l _ => (he i l).mul (hP l) n hn
    · rw [← hc i]
      refine Finset.sum_congr rfl fun l _ => ?_
      rw [(he i l).lead (hP l)]
      simp only [P, coeff_monomial, if_true]
  have pos : 0 < e l₀ := Nat.pos_of_ne_zero fun h =>
    f'.ne_zero l₀ (h0 _ fun i n hn => small i n (by omega))
  refine Nat.find_min ex (m := ∑ l, Function.update e l₀ (e l₀ - 1) l) ?_ ⟨f', _, fun i l => ?_, rfl⟩
  · rw [← hs]
    refine Finset.sum_lt_sum (fun l _ => ?_) ⟨l₀, Finset.mem_univ _, by rw [Function.update_self]; omega⟩
    rcases eq_or_ne l l₀ with rfl | h
    · rw [Function.update_self]; omega
    · rw [Function.update_of_ne h]
  · rcases eq_or_ne l l₀ with rfl | h
    · rw [Function.update_self]
      exact fun n hn => small i n (by omega)
    · rw [Function.update_of_ne h, hf', Function.update_of_ne h]
      exact he i l

omit [Fintype ι] in
theorem pole_iff {f : κ → B} {e : κ → ℕ} {b : ι → B →+* K⸨X⸩}
    (hb : ∀ i P, b i (algebraMap K[X] B P) = atInfinity P) (he : ∀ i l, Pole (b i (f l)) (e l))
    (ind : ∀ c : κ → K, (∀ i, ∑ l, c l * (b i (f l)).coeff (-e l) = 0) → c = 0) (P : κ → K[X]) (k : ℕ) :
    (∀ i, Pole (b i (∑ l, P l • f l)) k) ↔ ∀ l n, (P l).coeff n ≠ 0 → e l + n ≤ k := by
  classical
  refine ⟨fun h l n hn => by_contra fun hk => ?_, fun h i n hn => ?_⟩
  · obtain ⟨l₀, hl₀, hmax⟩ := (Finset.univ.filter fun l => P l ≠ 0).exists_max_image
      (fun l => e l + (P l).natDegree) ⟨l, by simpa using fun h => hn (by rw [h, coeff_zero])⟩
    have P0 : P l₀ ≠ 0 := by simpa using hl₀
    have hP (l n) (hn : (P l).coeff n ≠ 0) : e l + n ≤ e l₀ + (P l₀).natDegree :=
      (Nat.add_le_add_left (le_natDegree_of_ne_zero hn) _).trans
        (hmax l (by simpa using fun h => hn (by rw [h, coeff_zero])))
    have := hP l n hn
    have z := ind (fun l => (P l).coeff (e l₀ + (P l₀).natDegree - e l)) fun i => by
      rw [← h i (-((e l₀ + (P l₀).natDegree : ℕ) : ℤ)) (by omega), map_sum_smul (hb i), HahnSeries.coeff_sum]
      exact Finset.sum_congr rfl fun l _ => ((he i l).lead (hP l)).symm
    exact P0 (by simpa using congrFun z l₀)
  · rw [map_sum_smul (hb i), HahnSeries.coeff_sum]
    exact Finset.sum_eq_zero fun l _ => (he i l).mul (h l) n hn

end Birkhoff

open Birkhoff

variable {ℓ : ℕ} [Fact ℓ.Prime] {g r : ℕ}

theorem isPole_aeval {C : Tower ℓ g r} {β : C.A →+* Qbar⸨X⸩} (h : C.IsPole β) (P : Qbar[X]) :
    β (aeval C.t P) = atInfinity P := by
  rw [aeval_def, hom_eval₂, h.2, show β.comp (algebraMap Qbar C.A) = HahnSeries.C from RingHom.ext h.1]
  rfl

theorem lSplit : LSplit ℓ g r := by
  classical
  intro C d δ G j D fin rank b hb ne
  have := G.domain
  let t : C.level j := ⟨C.t, G.t_mem⟩
  letI : Algebra Qbar[X] (C.level j) := (aeval (R := Qbar) t).toRingHom.toAlgebra
  have am (P : Qbar[X]) : ((algebraMap Qbar[X] (C.level j) P : C.level j) : C.A) = aeval C.t P :=
    (aeval_algHom_apply (C.level j).val t P).symm
  have sm {n : ℕ} (P : Fin n → Qbar[X]) (f : Fin n → C.level j) :
      ((∑ i, P i • f i : C.level j) : C.A) = ∑ i, aeval C.t (P i) * (f i : C.A) := by
    rw [AddSubmonoidClass.coe_finset_sum]
    exact Finset.sum_congr rfl fun i _ => by rw [Algebra.smul_def, MulMemClass.coe_mul, am]
  have : IsTorsionFree Qbar[X] (C.level j) := isTorsionFree_iff_algebraMap_injective.2 fun P Q h => by
    have := congrArg (fun u : C.level j => C.taylor u) h
    simp only [am, G.taylor_aeval] at this
    exact Polynomial.coe_injective _ this
  have : Module.Finite Qbar[X] (C.level j) := by
    obtain ⟨n, f, hf⟩ := fin
    refine Module.Finite.of_surjective (Fintype.linearCombination Qbar[X] f) fun u => ?_
    obtain ⟨P, hP⟩ := hf u u.2
    exact ⟨P, Subtype.ext (by rw [Fintype.linearCombination_apply, sm, hP])⟩
  obtain ⟨n, f₀⟩ : Σ n, Basis (Fin n) Qbar[X] (C.level j) := Module.basisOfFiniteTypeTorsionFree'
  let res (β : C.A →+* Qbar⸨X⸩) : C.level j →+* Qbar⸨X⸩ := β.comp (C.level j).val.toRingHom
  have hres (β) (h : C.IsPole β) (P) : res β (algebraMap Qbar[X] (C.level j) P) = atInfinity P :=
    (congrArg β (am P)).trans (isPole_aeval h P)
  have inj : Function.Injective fun i => res (b i) := fun i i' h => by_contra fun hi => by
    obtain ⟨u, hu, hne⟩ := ne i i' hi
    exact hne (DFunLike.congr_fun h ⟨u, hu⟩)
  have hb' := fun i => hres _ (hb i)
  obtain rfl : n = D := by
    refine le_antisymm (not_lt.1 fun h => ?_) (by simpa using card_poles_le f₀ hb' inj)
    obtain ⟨P, P0, hP⟩ := rank fun i => f₀ (Fin.castLE h i)
    refine P0 (funext (Fintype.linearIndependent_iff.1
      (f₀.linearIndependent.comp _ (Fin.castLE_injective (Nat.succ_le_of_lt h))) P (Subtype.ext ?_)))
    rw [sm]
    exact hP
  have all (β) (h : C.IsPole β) : ∃ i, res (b i) = res β := by
    by_contra hn
    have := card_poles_le f₀ (b := fun o : Option (Fin n) => o.elim (res β) fun i => res (b i))
      (by rintro (_ | i); exacts [hres _ h, hb' i])
      (by
        rintro (_ | i) (_ | i') e
        exacts [rfl, absurd ⟨i', e.symm⟩ hn, absurd ⟨i, e⟩ hn, congrArg some (inj e)])
    simp at this
  obtain ⟨f, e, he, ind⟩ := exists_basis_lead f₀ hb' fun u => eq_zero_of_vanishes_poles f₀ hb' inj
  refine ⟨f, e, fun u hu => ⟨f.repr ⟨u, hu⟩, ?_, fun P hP => ?_⟩, fun P k => ?_⟩
  · exact (sm _ _).symm.trans (congrArg Subtype.val (f.sum_repr ⟨u, hu⟩))
  · have : (⟨u, hu⟩ : C.level j) = ∑ i, P i • f i := Subtype.ext ((sm _ _).trans hP).symm
    rw [this, f.repr_sum_self]
  · rw [← pole_iff hb' he ind P k, ← sm]
    refine ⟨fun h i => h (b i) (hb i), fun h β hβ => ?_⟩
    obtain ⟨i, hi⟩ := all β hβ
    have := h i
    rw [hi] at this
    exact this

end AbelianMotives.ClassicalResults₂.Curves
