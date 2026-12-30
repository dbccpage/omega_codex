import Gln.GaussianModel.Ramanujan.Variety.Smooth.Frobenius.Defs

noncomputable section
namespace RamanujanBound
open Finset
variable (R : Type*) [CommRing R] (Q : ℕ) {P : ℕ} {ι κ : Type*} [Fintype ι] [Fintype κ]

class AddPow : Prop where
  ne_zero : Q ≠ 0
  add (a b : R) : (a + b) ^ Q = a ^ Q + b ^ Q

instance (priority := low) [h : Fact Q.Prime] [CharDvd R Q] : AddPow R Q := ⟨h.out.ne_zero, by simpa using (frob R Q 1).map_add⟩

instance [h : AddPow R Q] (n : ℕ) : AddPow R (Q ^ n) :=
  ⟨pow_ne_zero _ h.ne_zero, fun a b => by induction n <;> simp [pow_succ, pow_mul, h.add, *]⟩

@[simps] def AddPow.hom [h : AddPow R Q] : R →+* R where
  toFun a := a ^ Q
  map_one' := one_pow Q
  map_mul' a b := mul_pow a b Q
  map_zero' := zero_pow h.ne_zero
  map_add' := h.add

variable {R Q} {e : ι → R} {s : R}

theorem AddPow.sum [AddPow R Q] {ι : Type*} (t : Finset ι) (f : ι → R) : (∑ i ∈ t, f i) ^ Q = ∑ i ∈ t, f i ^ Q := map_sum (hom R Q) f t

variable (Q) in
@[simps] def frobComb [h : AddPow R Q] (e : ι → R) : (ι → R) →ₛₗ[AddPow.hom R Q] R where
  toFun c := ∑ i, c i ^ Q * e i
  map_add' := by simp [h.add, add_mul, sum_add_distrib]
  map_smul' := by simp [mul_sum, mul_pow, mul_assoc]

theorem isFrobBasis_iff [AddPow R Q] :
    IsFrobBasis Q e ↔ (∀ c : ι → R, ∑ i, c i ^ Q * e i = 0 → c = 0) ∧ ∀ a, ∃ c : ι → R, ∑ i, c i ^ Q * e i = a :=
  and_congr_left' (injective_iff_map_eq_zero (frobComb Q e))

namespace IsFrobBasis

theorem reindex (h : IsFrobBasis Q e) (σ : κ ≃ ι) {e' : κ → R} (H : ∀ j, e (σ j) = e' j) : IsFrobBasis Q e' := by
  unfold IsFrobBasis
  convert h.comp (σ.arrowCongr (.refl R)).bijective
  simp [← σ.sum_comp, H]

theorem mul_pow (h : IsFrobBasis Q e) {u e' : ι → R} (hu : ∀ i, IsUnit (u i)) (H : ∀ i, u i ^ Q * e i = e' i) : IsFrobBasis Q e' := by
  unfold IsFrobBasis
  convert h.comp (Units.mulRight_bijective (Pi.isUnit_iff.2 hu).unit)
  simp [_root_.mul_pow, mul_assoc, H]

theorem map (h : IsFrobBasis Q e) {S : Type*} [CommRing S] (f : R ≃+* S) : IsFrobBasis Q fun i => f (e i) := by
  unfold IsFrobBasis
  convert f.bijective.comp (h.comp f.symm.bijective.comp_left)
  simp

end IsFrobBasis

namespace FrobDual

theorem θ_sum (D : FrobDual Q e s) (c : ι → R) (i : ι) : D.θ i (∑ j, c j ^ Q * e j) = c i * s := by
  rw [map_sum, sum_eq_single i (fun j _ n => by rw [D.θ_mul, D.θ_ne n.symm, mul_zero]) (by simp), D.θ_mul, D.θ_self]

theorem isFrobBasis (D : FrobDual Q e 1) : IsFrobBasis Q e :=
  Function.bijective_iff_has_inverse.2 ⟨fun a i => D.θ i a, fun c => by simp only [D.θ_sum, mul_one], fun a => by simp [D.sum_θ]⟩

def mul (D : FrobDual Q e s) (t : R) {z : R} (h : t * s = z) : FrobDual Q e z where
  θ i := t • D.θ i
  θ_mul i a f := by simp [D.θ_mul, mul_left_comm]
  θ_self i := by simp [D.θ_self, h]
  θ_ne n := by simp [D.θ_ne n]
  sum_θ f := by simp [mul_pow, mul_assoc, ← mul_sum, D.sum_θ, ← h]

@[simp] theorem mul_θ (D : FrobDual Q e s) (t : R) {z : R} (h : t * s = z) (i : ι) (f : R) : (D.mul t h).θ i f = t * D.θ i f := rfl

def reindex (D : FrobDual Q e s) (σ : κ ≃ ι) {e' : κ → R} (H : ∀ j, e (σ j) = e' j) : FrobDual Q e' s where
  θ j := D.θ (σ j)
  θ_mul _ := D.θ_mul _
  θ_self j := H j ▸ D.θ_self _
  θ_ne {_ j} n := H j ▸ D.θ_ne (σ.injective.ne n)
  sum_θ f := by simp [← D.sum_θ, ← σ.sum_comp, H]

def step [AddPow R Q] {w z : R} {e' : κ → R} (D : FrobDual (P + 2) (fun i => w * e i) z) (E : FrobDual Q e' (w * z ^ 2)) :
    FrobDual (Q * (P + 2)) (fun i : ι × κ => e i.1 ^ Q * e' i.2) (w * z ^ 2) where
  θ i := w • (D.θ i.1).comp (z ^ P • E.θ i.2)
  θ_mul i a f := by
    simp only [AddMonoidHom.smul_apply, AddMonoidHom.comp_apply, smul_eq_mul, pow_mul', E.θ_mul]
    rw [mul_left_comm, D.θ_mul, mul_left_comm]
  θ_self i := by
    simp only [AddMonoidHom.smul_apply, AddMonoidHom.comp_apply, smul_eq_mul, E.θ_mul, E.θ_self]
    rw [show z ^ P * (e i.1 * (w * z ^ 2)) = z ^ (P + 2) * (w * e i.1) by ring, D.θ_mul, D.θ_self, sq]
  θ_ne {i j} n := by
    simp only [AddMonoidHom.smul_apply, AddMonoidHom.comp_apply, smul_eq_mul, E.θ_mul]
    by_cases h : i.2 = j.2
    · rw [h, E.θ_self, show z ^ P * (e j.1 * (w * z ^ 2)) = z ^ (P + 2) * (w * e j.1) by ring, D.θ_mul, D.θ_ne fun a => n (Prod.ext a h)]
      simp
    · simp [E.θ_ne h]
  sum_θ f := by
    have (y : R) : ∑ i, (w * D.θ i (z ^ P * y)) ^ (P + 2) * e i = (w * z ^ 2) ^ (P + 1) * y := by
      trans w ^ (P + 1) * (z ^ (P + 2) * (z ^ P * y))
      · rw [← D.sum_θ, mul_sum]
        exact sum_congr rfl fun _ _ => by ring
      · ring
    simp only [AddMonoidHom.smul_apply, AddMonoidHom.comp_apply, smul_eq_mul, Fintype.sum_prod_type_right, pow_mul', ← mul_assoc (_ ^ Q),
      ← mul_pow, ← sum_mul, ← AddPow.sum, this]
    simp only [mul_pow _ (E.θ _ f), mul_assoc, ← mul_sum, E.sum_θ]
    ring

theorem of_killed [AddPow R Q] (i : ∀ c : ι → R, ∑ i, c i ^ Q * e i = 0 → ∀ i, s * c i = 0)
    (h : ∀ a, ∃ c : ι → R, ∑ i, c i ^ Q * e i = s ^ Q * a) : Nonempty (FrobDual Q e (s * s)) := by
  classical
  choose c hc using h
  change ∀ a, frobComb Q e (c a) = _ at hc
  have key {a} (d) (H : frobComb Q e d = s ^ Q * a) (j) : s * c a j = s * d j := by
    simpa [mul_sub, sub_eq_zero] using i (c a - d) (show frobComb Q e _ = _ by rw [map_sub, hc, H, sub_self]) j
  have one (j) := key (a := e j) (Pi.single j s) (by simp [Pi.single_apply, AddPow.ne_zero R (Q := Q)])
  exact ⟨fun j => .mk' (s * c · j) fun a b => by simp [key (a := a + b) (c a + c b) (by rw [map_add, hc, hc, mul_add]), mul_add],
    fun j a f => by simp [key (a := a ^ Q * f) (a • c f) (by rw [map_smulₛₗ, hc]; simp [mul_left_comm]), mul_left_comm],
    fun j => by simp [one], fun n => by simp [one, n], fun f => by simp [mul_pow, mul_assoc, ← hc f, mul_sum]⟩

end FrobDual

theorem IsFrobBasis.dual [AddPow R Q] (h : IsFrobBasis Q e) : Nonempty (FrobDual Q e 1) := by
  obtain ⟨i, s⟩ := isFrobBasis_iff.1 h
  simpa using FrobDual.of_killed (Q := Q) (e := e) (s := 1) (fun c h => by simp [i c h]) (by simpa using s)

def ratioMonomial (u s : ι → R) (α : ι → Fin Q) : R := ∏ i, u i ^ (α i : ℕ) * s i ^ (Q - α i)

@[simp] theorem ratioMonomial_one (u : ι → R) : ratioMonomial (Q := Q) u 1 = smallMonomial u := by
  ext; simp [ratioMonomial, smallMonomial]

theorem ratioMonomial_mul (v s : ι → R) (α : ι → Fin Q) : ratioMonomial (v * s) s α = (∏ i, s i) ^ Q * smallMonomial v α := by
  rw [smallMonomial, ← prod_pow, ← prod_mul_distrib]
  refine prod_congr rfl fun i _ => ?_
  rw [Pi.mul_apply, mul_pow, mul_assoc, ← pow_add, Nat.add_sub_cancel' (α i).2.le, mul_comm]

theorem map_smallMonomial {S F : Type*} [CommRing S] [FunLike F R S] [MonoidHomClass F R S] (f : F) (v : ι → R) (α : ι → Fin Q) :
    f (smallMonomial v α) = smallMonomial (fun i => f (v i)) α := by simp [smallMonomial]

theorem map_ratioMonomial {S F : Type*} [CommRing S] [FunLike F R S] [MonoidHomClass F R S] (f : F) (u s : ι → R) (α : ι → Fin Q) :
    f (ratioMonomial u s α) = ratioMonomial (fun i => f (u i)) (fun i => f (s i)) α := by simp [ratioMonomial]

variable [DecidableEq ι] {p : ℕ} [hp : Fact p.Prime] [CharDvd R p]

theorem FrobDual.iterate {u s : ι → R} {z : R} (D : FrobDual p (ratioMonomial (Q := p) u s) z) (n : ℕ) :
    Nonempty (FrobDual (p ^ n) (ratioMonomial (Q := p ^ n) u s) ((∏ i, s i) * z ^ 2)) := by
  induction n with
  | zero =>
    change Nonempty (FrobDual 1 (ratioMonomial (Q := 1) u s) _)
    exact ⟨fun _ => .mulLeft (z ^ 2), by simp [mul_left_comm], by simp [ratioMonomial, mul_comm], fun n => (n (Subsingleton.elim ..)).elim,
      fun f => by simp [ratioMonomial]; ring⟩
  | succ n ih =>
    obtain ⟨E⟩ := ih
    have : AddPow R (p ^ n) := inferInstance
    rw [pow_succ]
    generalize p ^ n = Q at *
    obtain ⟨P, rfl⟩ := Nat.exists_eq_add_of_le' hp.out.two_le
    refine ⟨(step (e := fun α : ι → Fin (P + 2) => ∏ i, u i ^ (α i : ℕ) * s i ^ (P + 1 - α i)) (D.reindex (.refl _) fun α => ?_) E).reindex
      ((Equiv.piCongrRight fun _ => (finCongr (mul_comm ..)).trans finProdFinEquiv.symm).trans (.arrowProdEquivProdArrow ..)) fun α => ?_⟩
    · rw [← prod_mul_distrib]
      refine prod_congr rfl fun i _ => ?_
      rw [Equiv.refl_apply, show P + 2 - α i = P + 1 - α i + 1 by omega]
      ring
    · simp only [ratioMonomial, ← prod_pow, ← prod_mul_distrib]
      refine prod_congr rfl fun i _ => ?_
      change (u i ^ (α i / Q : ℕ) * s i ^ (P + 1 - α i / Q : ℕ)) ^ Q * (u i ^ (α i % Q : ℕ) * s i ^ (Q - α i % Q : ℕ)) = _
      rw [mul_pow, mul_mul_mul_comm, ← pow_mul, ← pow_mul, ← pow_add, ← pow_add, Nat.div_add_mod']
      congr 2
      have a := Nat.div_add_mod' (α i) Q
      have b := (Nat.mod_lt (α i) (Nat.pos_of_ne_zero this.ne_zero)).le
      have c := Nat.le_of_lt_succ (Nat.div_lt_of_lt_mul (α i).2)
      generalize (α i / Q : ℕ) = q, (α i % Q : ℕ) = r at *
      zify [b, c, (α i).2.le] at a ⊢
      linear_combination -a

theorem IsPBasis.pow {v : ι → R} (h : IsPBasis p v) (n : ℕ) : IsFrobBasis (p ^ n) (smallMonomial (Q := p ^ n) v) := by
  obtain ⟨D⟩ := h.dual
  rw [← ratioMonomial_one] at D ⊢
  exact ((D.iterate n).some.mul 1 (by simp)).isFrobBasis

end RamanujanBound
