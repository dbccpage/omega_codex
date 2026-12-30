import Gln.GaussianModel.Foundations.Laurent.Series.Substitution

noncomputable section
namespace GaussianFoundations.Laurent.Ser
open Set Function Filter
variable {F R R' R'' : Type} [OpField F] [OpField R] [OpField R'] [OpField R'']

structure Null (R : Type) [OpField R] where
  space : Submodule (Scalar R) (ℕ → R)
  of_zero {X : ℕ → R} : (∀ᶠ n in atTop, X n = 0) → X ∈ space
  const {x : R} : (fun _ => x) ∈ space → x = 0

namespace Null

variable (R) in
def discrete : Null R :=
  ⟨⟨⟨⟨{X | ∀ᶠ n in atTop, X n = 0}, fun h k => (Eventually.and h k).mono (by simp +contextual)⟩, by simp⟩,
    fun _ _ h => Eventually.mono h (by simp +contextual)⟩, id, eventually_const.1⟩

theorem of_sum (N : Null R) {X : ℕ → R} {Y : ℤ → ℕ → R} (s : Finset ℤ) (c : ℤ → Scalar R) (h : ∀ i, Y i ∈ N.space)
    (e : ∀ᶠ n in atTop, X n = ∑ i ∈ s, c i • Y i n) : X ∈ N.space :=
  (N.space.sub_mem_iff_left (N.space.sum_smul_mem (t := s) c fun i _ => h i)).1 (N.of_zero (e.mono (by simp +contextual)))

def ser (N : Null R) : Null (Ser R) where
  space := {
    carrier := {X | (∃ a : ℤ, ∀ᶠ n in atTop, X n ∈ Val a) ∧ ∀ i, (fun n => coeff i (X n)) ∈ N.space}
    zero_mem' := ⟨by simp, fun _ => N.of_zero (by simp)⟩
    add_mem' := fun ⟨⟨a, h⟩, p⟩ ⟨⟨b, k⟩, q⟩ => ⟨⟨min a b, (h.and k).mono fun _ v => by simpa using Val.add_min v.1 v.2⟩,
      fun i => by simpa [Pi.add_def] using add_mem (p i) (q i)⟩
    smul_mem' := fun s X ⟨⟨a, h⟩, p⟩ => ⟨⟨ord s + a, h.mono fun _ v => by simpa using Val.smul v⟩, fun i =>
      N.of_sum (.Icc (ord s) (i - a)) (scalarEquiv s).coeff (fun j => p (i - j)) <| h.mono fun n v => by
        simp only [Pi.smul_apply]; simp only [Algebra.smul_def, coeff_mul Val.scalar v, coeff_scalar]⟩ }
  of_zero h := ⟨⟨0, h.mono (by simp +contextual)⟩, fun _ => N.of_zero (h.mono (by simp +contextual))⟩
  const := fun ⟨⟨_, h⟩, k⟩ => ext (Val.series (eventually_const.1 h)) (zero_mem _) fun i => by simpa using N.const (k i)

end Null

class Weak (φ : R →ₒ R') (N' : Null R') (N : outParam (Null R)) : Prop where
  maps {X : ℕ → R} : X ∈ N.space → (fun n => φ (X n)) ∈ N'.space

variable {φ : R →ₒ R'} {ψ : R' →ₒ R''} {N : Null R} {N' : Null R'} {N'' : Null R''}

instance (priority := 10) : Weak φ N' (.discrete R) := ⟨fun h => N'.of_zero (Eventually.mono h (by simp +contextual))⟩
instance : Weak (.id R) N N := ⟨id⟩
instance [q : Weak ψ N'' N'] [p : Weak φ N' N] : Weak (ψ.comp φ) N'' N := ⟨fun h => q.maps (p.maps h)⟩

instance : Weak C N.ser N := ⟨fun h => ⟨⟨0, by simp⟩, fun i => by
  by_cases e : i = 0
  exacts [by simpa [e], N.of_zero (by simp [e])]⟩⟩

instance [p : Weak φ N' N] : Weak (map φ) N'.ser N.ser := ⟨fun ⟨⟨a, h⟩, k⟩ => ⟨⟨a, by simpa only [map_mem_val_iff]⟩, fun i =>
  N'.of_sum {i} 1 (fun j => p.maps (k j)) (h.mono fun _ v => by simp [Val.series v])⟩⟩

instance {s} : Weak (subst s) N.ser N.ser := by
  by_cases p : 0 < ord s; swap; · exact subst_of_not_ord_pos p ▸ inferInstance
  refine ⟨fun ⟨⟨a, h⟩, k⟩ => ⟨⟨ord s * a, h.mono fun _ v => mod_cast (scales_subst p).val v⟩, fun i => ?_⟩⟩
  refine N.of_sum (.Ico a (|i| + 1)) (fun j => (scalarEquiv (s ^ j)).coeff i) k (h.mono fun n v => ?_)
  have := (scales_subst p).val (Val.sub_sum v (|i| + 1))
  rw [map_sub] at this
  rw [Val.coeff_eq this (by norm_cast; nlinarith [le_abs_self i, abs_nonneg i])]
  simp only [map_sum, hom_smul, map_zpow₀ (subst s).scalar, subst_t p, subst_C]
  simp only [Algebra.smul_def, coeff_mul_C scalar_mem_series, coeff_scalar]

instance {n} : Weak (expand n) N.ser N.ser := inferInstanceAs (Weak (subst _) _ _)

theorem weak_ext (N : Null R) {φ ψ : Ser F →ₒ R} [p : Weak φ N (Null.discrete F).ser] [q : Weak ψ N (Null.discrete F).ser]
    (c : ∀ x, φ (C x) = ψ (C x)) (e : φ.scalar (t F) = ψ.scalar (t F)) : φ = ψ := ext_series fun X h => by
  obtain ⟨m, v⟩ := exists_val h
  have : (fun n : ℕ => X - ∑ i ∈ .Ico m n, t F ^ i • C (coeff i X)) ∈ (Null.discrete F).ser.space :=
    ⟨⟨0, .of_forall fun n => Val.mono (Val.sub_sum v n) (by simp)⟩,
      fun i => (eventually_gt_atTop i.toNat).mono fun n l => Val.coeff_eq_zero (Val.sub_sum v n) (by norm_cast; omega)⟩
  exact sub_eq_zero.1 (N.const (by simpa [Pi.sub_def, c, e] using sub_mem (p.maps this) (q.maps this)))

end GaussianFoundations.Laurent.Ser
