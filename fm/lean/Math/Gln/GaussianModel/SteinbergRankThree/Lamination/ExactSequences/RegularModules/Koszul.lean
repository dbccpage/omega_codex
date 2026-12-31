import Gln.GaussianModel.SteinbergRankThree.Lamination.ExactSequences.RegularModules.Defs
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Algebra.BigOperators.GroupWithZero.Action
import Mathlib.Data.Finset.Prod

namespace SteinbergRankThree.Lam

open Finset

variable {R V V' ι : Type*} [Ring R] [AddCommGroup V] [Module R V] [AddCommGroup V'] [Module R V'] [LinearOrder ι]
  (q : ι → Module.End R V) (f g : Finset ι → V)

@[simps] def kosMap : Module.End R (Finset ι → V) where
  toFun := kos q
  map_add' f g := funext fun S => by simp only [kos, Pi.add_apply, map_add, smul_add, sum_add_distrib]
  map_smul' a f := funext fun S => by simp only [kos, Pi.smul_apply, map_smul, smul_sum, RingHom.id_apply, smul_comm a]

theorem kos_add : kos q (f + g) = kos q f + kos q g := map_add (kosMap q) f g

theorem kos_sub : kos q (f - g) = kos q f - kos q g := map_sub (kosMap q) f g

theorem kos_neg : kos q (-f) = -kos q f := map_neg (kosMap q) f

@[simp] theorem kos_zero : kos q 0 = 0 := map_zero (kosMap q)

theorem kos_smul (a : R) : kos q (a • f) = a • kos q f := map_smul (kosMap q) a f

theorem kos_sum {κ : Type*} (s : Finset κ) (f : κ → Finset ι → V) : kos q (∑ k ∈ s, f k) = ∑ k ∈ s, kos q (f k) :=
  map_sum (kosMap q) f s

@[simp] theorem kos_empty : kos q f ∅ = 0 := rfl

@[simp] theorem kos_singleton (c) : kos q f {c} = q c (f ∅) := by simp [kos, filter_singleton]

variable {q f g}

theorem kos_mem {A : Type*} [SetLike A V] [AddSubgroupClass A V] {N : A} {S} (h : ∀ c ∈ S, q c (f (S.erase c)) ∈ N) : kos q f S ∈ N :=
  sum_mem fun c m => zsmul_mem (h c m) _

theorem map_kos {q' : ι → Module.End R V'} {f' : Finset ι → V'} (φ : V →ₗ[R] V') {S}
    (h : ∀ c ∈ S, φ (q c (f (S.erase c))) = q' c (f' (S.erase c))) : φ (kos q f S) = kos q' f' S :=
  (map_sum φ _ _).trans (sum_congr rfl fun c m => by rw [map_zsmul, h c m])

theorem kos_comp {q' : ι → Module.End R V'} (φ : V →ₗ[R] V') (h : ∀ c x, φ (q c x) = q' c (φ x)) (f : Finset ι → V) :
    kos q' (fun S => φ (f S)) = fun S => φ (kos q f S) :=
  funext fun _ => (map_kos φ fun c _ => h c _).symm

theorem kos_kos (h : ∀ c c', Commute (q c) (q c')) (f : Finset ι → V) : kos q (kos q f) = 0 := by
  funext S
  let t (a b : ι) := ((-1 : ℤ) ^ #(S.filter (· < a)) * (-1) ^ #((S.erase a).filter (· < b))) • q a (q b (f ((S.erase a).erase b)))
  have k {a b} (m : a ∈ S) (l : a < b) : t a b + t b a = 0 := by
    have e : q a (q b _) = q b (q a _) := LinearMap.congr_fun (h a b) (f ((S.erase a).erase b))
    simp only [t, filter_erase]
    rw [e, erase_right_comm (a := b), ← add_smul, erase_eq_of_notMem (a := b) (s := S.filter _) (by simp [l.le]),
      ← card_erase_add_one (s := S.filter (· < b)) (mem_filter.2 ⟨m, l⟩)]
    simp [pow_succ, mul_comm]
  have e : kos q (kos q f) S = ∑ p ∈ S.offDiag, t p.1 p.2 := by
    rw [sum_finset_product S.offDiag S S.erase (by grind)]
    simp only [kos, t, map_sum, map_zsmul, smul_sum, mul_smul]
  refine e.trans (sum_involution (fun p _ => p.swap) (fun p m => ?_) (by grind) (by grind) (by simp))
  obtain ⟨a, b, n⟩ := mem_offDiag.1 m
  exact n.lt_or_gt.elim (k a) fun l => (add_comm _ _).trans (k b l)

end SteinbergRankThree.Lam
