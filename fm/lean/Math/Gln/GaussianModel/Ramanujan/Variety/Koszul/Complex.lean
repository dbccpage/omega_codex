import Mathlib

namespace RamanujanBound.Koszul
open Finset

variable {R σ M N : Type*} [CommRing R] [LinearOrder σ] [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N] (s : σ → R)

def sign (i : σ) (T : Finset σ) : ℤ := ∏ j ∈ T, if j < i then -1 else 1

def d : (Finset σ → M) →ₗ[R] Finset σ → M where
  toFun c T := ∑ i ∈ T, sign i T • s i • c (T.erase i)
  map_add' _ _ := by ext; simp [sum_add_distrib]
  map_smul' a _ := by ext; simp [smul_sum, smul_comm a]

theorem d_apply (c : Finset σ → M) (T : Finset σ) : d s c T = ∑ i ∈ T, sign i T • s i • c (T.erase i) := rfl

def coef (U T : Finset σ) : R := ∑ i ∈ U, if U.erase i = T then sign i U • s i else 0

theorem d_eq_sum [Fintype σ] (c : Finset σ → M) (U : Finset σ) : d s c U = ∑ T, coef s U T • c T := by
  simp only [coef, sum_smul, ite_smul, zero_smul, smul_assoc]
  rw [sum_comm]
  simp [d_apply]

theorem coef_eq_zero {U T : Finset σ} (h : #U ≠ #T + 1) : coef s U T = 0 :=
  sum_eq_zero fun _ hi => ite_eq_right_iff.2 fun e => (h (e ▸ (card_erase_add_one hi).symm)).elim

theorem sign_mul_self (i : σ) (T : Finset σ) : sign i T * sign i T = 1 := by
  rw [sign, ← prod_mul_distrib]
  exact prod_eq_one fun _ _ => by split_ifs <;> rfl

theorem sign_insert (i : σ) {j : σ} {T : Finset σ} (h : j ∉ T) : sign i (insert j T) = if j < i then -sign i T else sign i T := by
  simp [sign, prod_insert h]

theorem sign_erase (i : σ) {j : σ} {T : Finset σ} (h : j ∈ T) : sign i (T.erase j) = if j < i then -sign i T else sign i T := by
  have := sign_insert i (notMem_erase j T)
  rw [insert_erase h] at this
  split_ifs <;> simp [*]

@[simp] theorem d_d (c : Finset σ → M) : d s (d s c) = 0 := by
  ext T
  simp only [d_apply, smul_sum, sum_sigma', Pi.zero_apply]
  refine sum_involution (fun a _ => ⟨a.2, a.1⟩) ?_ (by grind) (by grind) fun _ _ => rfl
  rintro ⟨i, j⟩ h
  obtain ⟨hi, n, hj⟩ : i ∈ T ∧ j ≠ i ∧ j ∈ T := by simpa using h
  simp only [sign_erase _ hi, sign_erase _ hj, erase_right_comm (a := j)]
  obtain l | l := n.lt_or_gt <;> simp only [l, l.not_gt, ↓reduceIte] <;> module

theorem coef_compl [Fintype σ] (U T : Finset σ) : coef s Tᶜ Uᶜ = ((∏ i ∈ U, sign i univ) * ∏ i ∈ T, sign i univ) • coef s U T := by
  simp only [coef, ← sum_filter, smul_sum]
  refine sum_congr (Finset.ext fun i => by simp only [mem_filter, Finset.ext_iff, mem_erase, mem_compl]; grind) fun i h => ?_
  obtain ⟨hi, rfl⟩ := mem_filter.1 h
  rw [← mul_prod_erase _ _ hi, mul_assoc, ← prod_mul_distrib, smul_smul, show sign i univ = sign i Uᶜ * sign i U from (prod_compl_mul_prod ..).symm]
  simp [sign_mul_self, mul_assoc, sign_insert, hi]

theorem d_comp (f : M →ₗ[R] N) (c : Finset σ → M) : d s (f ∘ c) = f ∘ d s c := by ext; simp [d_apply]

def contract (i : σ) (c : Finset σ → M) (T : Finset σ) : M := if i ∈ T then 0 else sign i T • c (insert i T)

theorem d_contract (i : σ) (c : Finset σ → M) (T : Finset σ) : d s (contract i c) T + contract i (d s c) T = s i • c T := by
  by_cases h : i ∈ T
  · rw [d_apply, sum_eq_single_of_mem i h fun j _ n => by simp [contract, h, n.symm]]
    simp [contract, h, sign_erase, smul_comm (s i), smul_smul, sign_mul_self]
  rw [contract, ite_eq_right h, d_apply, d_apply, sum_insert h, smul_add, add_left_comm, smul_sum, ← sum_add_distrib, sum_eq_zero]
  · simp [h, sign_insert, smul_smul, sign_mul_self]
  intro j hj
  have n : i ≠ j := by grind
  simp only [contract, mem_erase, h, and_false, ↓reduceIte, sign_erase _ hj, sign_insert _ h, erase_insert_of_ne n]
  obtain l | l := n.lt_or_gt <;> simp only [l, l.not_gt, ↓reduceIte] <;> module

theorem exists_d_eq_smul {a : R} (ha : a ∈ Ideal.span (.range s)) {c : Finset σ → M} (h : d s c = 0) : ∃ b, d s b = a • c := by
  refine (Ideal.span_le (I := (d s).range.comap (LinearMap.toSpanSingleton R _ c))).2 ?_ ha
  rintro _ ⟨i, rfl⟩
  exact ⟨contract i c, funext fun T => by simpa [h, contract] using d_contract s i c T⟩

theorem exists_d_eq {a : R} (ha : a ∈ (Ideal.span (.range s) ⊔ Module.annihilator R M).radical) (bij : Function.Bijective fun m : M => a • m)
    {c : Finset σ → M} (h : d s c = 0) : ∃ b, d s b = c := by
  obtain ⟨n, hn⟩ := ha
  obtain ⟨b, hb, z, hz, e⟩ := Submodule.mem_sup.1 hn
  have : Function.Bijective fun c : Finset σ → M => a ^ n • c := (smul_iterate (α := M) a n ▸ bij.iterate n).comp_left
  obtain ⟨c, rfl⟩ := this.2 c
  exact (exists_d_eq_smul s hb (c := c) (this.1 (by simpa using h))).imp fun _ h => h.trans (by ext; simp [← e, add_smul, Module.mem_annihilator.1 hz])

theorem d_insert {a : σ} {T : Finset σ} (h : ∀ j ∈ T, j < a) (c : Finset σ → M) :
    d s c (insert a T) = sign a T • s a • c T + d s (fun U => c (insert a U)) T := by
  have n : a ∉ T := fun m => (h a m).false
  rw [d_apply, sum_insert n, d_apply]
  congr 1
  · simp [sign_insert, n]
  · exact sum_congr rfl fun j hj => by simp [sign_insert _ n, (h j hj).not_gt, erase_insert_of_ne (h j hj).ne']

theorem d_mem (c : Finset σ → M) (T : Finset σ) : d s c T ∈ Ideal.span (s '' T) • (⊤ : Submodule R M) :=
  sum_mem fun i hi => zsmul_mem (Submodule.smul_mem_smul (Ideal.subset_span (Set.mem_image_of_mem s hi)) Submodule.mem_top) _

theorem exists_d_eq_of_regular [Fintype σ]
    (reg : ∀ a (m : M), s a • m ∈ Ideal.span (s '' .Iio a) • (⊤ : Submodule R M) → m ∈ Ideal.span (s '' .Iio a) • (⊤ : Submodule R M))
    {c : Finset σ → M} (z : d s c = 0) (top : c univ ∈ Ideal.span (.range s) • (⊤ : Submodule R M)) : ∃ b, d s b = c := by
  suffices ∀ E : Finset σ, IsLowerSet (E : Set σ) → ∀ c : Finset σ → M, (∀ T ⊆ E, d s c T = 0) →
      c E ∈ Ideal.span (s '' E) • (⊤ : Submodule R M) → ∃ b, ∀ T ⊆ E, d s b T = c T from
    (this univ (by simpa using isLowerSet_univ) c (by simp [z]) (by simpa)).imp fun _ h => funext fun T => h T T.subset_univ
  clear z top c
  intro E
  induction E using Finset.induction_on_max with
  | empty => exact fun _ c _ h => ⟨0, by simpa [eq_comm] using h⟩
  | insert a E lt ih =>
    intro low c z top
    have hE : (E : Set σ) = .Iio a := Set.ext fun j => ⟨lt j, fun l => by simpa [ne_of_lt l] using low (le_of_lt l) (by simp : a ∈ _)⟩
    replace ih := ih (hE ▸ isLowerSet_Iio a)
    have cone {T} (h : T ⊆ E) := d_insert (M := M) s fun j hj => lt j (h hj)
    obtain ⟨b, hb⟩ := ih c (fun T h => z T (h.trans (subset_insert ..))) <| by
      have := zsmul_mem (neg_mem (d_mem s (fun U => c (insert a U)) E)) (sign a E)
      rw [← eq_neg_of_add_eq_zero_left ((cone le_rfl c).symm.trans (z _ le_rfl)), smul_smul, sign_mul_self, one_smul] at this
      rw [hE] at this ⊢
      exact reg a _ this
    replace top := sub_mem top (d_mem s b _)
    rw [coe_insert, Set.image_insert_eq, Ideal.span_insert, Submodule.sup_smul, Submodule.ideal_span_singleton_smul] at top
    obtain ⟨_, ⟨m, -, rfl⟩, n, hn, e⟩ := Submodule.mem_sup.1 top
    let b' : Finset σ → M := b + Pi.single E (sign a E • m)
    have single {T} (h : T ⊆ E) {j} (hj : j ∈ T) : T.erase j ≠ E := by grind
    have hb' T (h : T ⊆ E) : d s b' T = c T := (sum_congr rfl fun j hj => by simp [b', single h hj]).trans (hb T h)
    obtain ⟨f, hf⟩ := ih (fun U => (c - d s b') (insert a U))
      (fun T h => by simpa [z _ (insert_subset_insert a h), hb' T h] using (cone h (c - d s b')).symm) <| by
        convert hn using 1
        have this U : insert a U ≠ E := by grind
        rw [← add_sub_cancel_left _ n, e]
        simp [b', cone le_rfl (Pi.single _ _), this, d_apply s _ E, smul_comm (s a), smul_smul, sign_mul_self, sub_sub]
    have no {T} (h : T ⊆ E) : a ∉ T := fun m => (lt a (h m)).false
    refine ⟨b' + fun T => if a ∈ T then f (T.erase a) else 0, fun T h => ?_⟩
    rw [map_add, Pi.add_apply]
    obtain h | ⟨T, h', rfl⟩ : T ⊆ E ∨ ∃ U ⊆ E, insert a U = T :=
      (em' (a ∈ T)).imp (fun n => (subset_insert_iff_of_notMem n).1 h) fun m => ⟨_, subset_insert_iff.1 h, insert_erase m⟩
    · simp [hb' T h, d_apply, no h]
    rw [← eq_sub_iff_add_eq', ← Pi.sub_apply, ← hf T h', cone h']
    simp [no h', d_apply]

end RamanujanBound.Koszul
