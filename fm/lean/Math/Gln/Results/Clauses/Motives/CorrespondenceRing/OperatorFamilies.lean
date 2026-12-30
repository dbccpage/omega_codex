import Gln.Results.Clauses.Motives.Projectors.EquivariantImage

set_option autoImplicit false

noncomputable section

open Module Polynomial

namespace MainClauses.ArithmeticGeometry.Chow.Ring

theorem exists_polynomial (N : ℕ) : ∃ F : ℤ[X], (X ^ 2 - X) ^ (N + 1) ∣ F * F - F ∧ X ^ 2 - X ∣ F - X := by
  induction N with
  | zero => exact ⟨X, ⟨1, by ring⟩, ⟨0, by ring⟩⟩
  | succ N ih =>
    obtain ⟨F, ⟨G, hG⟩, H, hH⟩ := ih
    refine ⟨3 * F ^ 2 - 2 * F ^ 3, ⟨(X ^ 2 - X) ^ N * G ^ 2 * (4 * F ^ 2 - 4 * F - 3), ?_⟩, (X ^ 2 - X) ^ N * G * (1 - 2 * F) + H, ?_⟩
    · linear_combination (4 * F ^ 2 - 4 * F - 3) * (F * F - F + (X ^ 2 - X) ^ (N + 1) * G) * hG
    · linear_combination (1 - 2 * F) * hG + hH

theorem exists_idempotent {R : Type*} [Ring R] (x : R) (h : IsNilpotent (x ^ 2 - x)) : ∃ e y : R, IsIdempotentElem e ∧ e - x = (x ^ 2 - x) * y := by
  obtain ⟨N, hN⟩ := h
  obtain ⟨F, ⟨G, hG⟩, H, hH⟩ := exists_polynomial N
  refine ⟨aeval x F, aeval x H, ?_, by simpa using congrArg (aeval x) hH⟩
  have := congrArg (aeval x) hG
  simp only [map_sub, map_mul, map_pow, aeval_X, pow_succ (x ^ 2 - x), hN, zero_mul] at this
  exact sub_eq_zero.1 this

variable {E T : Type} {I : Type*} [Field E] {K W : T → Type} [∀ t, Field (K t)] [∀ t, AddCommGroup (W t)] [∀ t, Module (K t) (W t)]
  (j : ∀ t, E →+* K t) (v : ∀ t, I → End (K t) (W t))

def comb (p : I →₀ E) (t : T) : End (K t) (W t) := p.sum fun c a => j t a • v t c

theorem comb_add (p q : I →₀ E) : comb j v (p + q) = comb j v p + comb j v q :=
  funext fun _ => Finsupp.sum_add_index' (fun c => by rw [map_zero, zero_smul]) fun c x y => by rw [map_add, add_smul]

theorem comb_single (c : I) (a : E) (t : T) : comb j v (Finsupp.single c a) t = j t a • v t c :=
  Finsupp.sum_single_index (by rw [map_zero, zero_smul])

theorem comb_zero : comb j v 0 = 0 := funext fun _ => Finsupp.sum_zero_index

theorem comb_smul (a : E) (p : I →₀ E) (t : T) : comb j v (a • p) t = j t a • comb j v p t := by
  induction p using Finsupp.induction_linear with
  | zero => simp [comb_zero]
  | add p q hp hq => simp [comb_add, hp, hq]
  | single c b => rw [Finsupp.smul_single, comb_single, comb_single, smul_eq_mul, map_mul, mul_smul]

structure Data : Prop where
  one : ∃ c, ∀ t, v t c = 1
  mul : ∀ c c', ∃ p : I →₀ E, ∀ t, v t c * v t c' = comb j v p t
  rational : ∀ c, ∃ a : E, ∀ t, LinearMap.trace (K t) _ (v t c) = j t a

variable {j v}

theorem Data.comb_mul (D : Data j v) (p q : I →₀ E) : ∃ r, comb j v r = comb j v p * comb j v q := by
  induction p using Finsupp.induction_linear with
  | zero => exact ⟨0, by rw [comb_zero, zero_mul]⟩
  | add p p' a b =>
    obtain ⟨r, a⟩ := a
    obtain ⟨r', b⟩ := b
    exact ⟨r + r', by rw [comb_add, comb_add, a, b, add_mul]⟩
  | single c x =>
    induction q using Finsupp.induction_linear with
    | zero => exact ⟨0, by rw [comb_zero, mul_zero]⟩
    | add q q' a b =>
      obtain ⟨r, a⟩ := a
      obtain ⟨r', b⟩ := b
      exact ⟨r + r', by rw [comb_add, comb_add, a, b, mul_add]⟩
    | single c' x' =>
      obtain ⟨r, h⟩ := D.mul c c'
      exact ⟨(x * x') • r, funext fun t => by rw [comb_smul, Pi.mul_apply, comb_single, comb_single, smul_mul_smul_comm, h, map_mul]⟩

def Data.ring (D : Data j v) : Subring (∀ t, End (K t) (W t)) where
  carrier := Set.range (comb j v)
  mul_mem' := by
    rintro _ _ ⟨p, rfl⟩ ⟨q, rfl⟩
    exact D.comb_mul p q
  one_mem' := by
    obtain ⟨c, h⟩ := D.one
    exact ⟨Finsupp.single c 1, funext fun t => by rw [comb_single, map_one, one_smul, h, Pi.one_apply]⟩
  add_mem' := by
    rintro _ _ ⟨p, rfl⟩ ⟨q, rfl⟩
    exact ⟨p + q, comb_add j v p q⟩
  zero_mem' := ⟨0, comb_zero j v⟩
  neg_mem' := by
    rintro _ ⟨p, rfl⟩
    exact ⟨(-1 : E) • p, funext fun t => by rw [comb_smul, map_neg, map_one, neg_smul, one_smul, Pi.neg_apply]⟩

theorem Data.rational_mem (D : Data j v) {x} (hx : x ∈ D.ring) : ∃ a : E, ∀ t, LinearMap.trace (K t) _ (x t) = j t a := by
  obtain ⟨p, rfl⟩ := hx
  induction p using Finsupp.induction_linear with
  | zero => exact ⟨0, fun t => by simp [comb_zero]⟩
  | add p q a b =>
    obtain ⟨r, a⟩ := a
    obtain ⟨r', b⟩ := b
    exact ⟨r + r', fun t => by rw [comb_add, Pi.add_apply, map_add, map_add, a, b]⟩
  | single c x =>
    obtain ⟨a, h⟩ := D.rational c
    exact ⟨x * a, fun t => by rw [comb_single, map_smul, h, map_mul, smul_eq_mul]⟩

theorem Data.mem (D : Data j v) (c : I) : (fun t => v t c) ∈ D.ring :=
  ⟨Finsupp.single c 1, funext fun t => by rw [comb_single, map_one, one_smul]⟩

theorem Data.orthogonal (D : Data j v) {x y} (hx : x ∈ D.ring) (hy : y ∈ D.ring) {t₀ : T} (h : ∀ c, LinearMap.trace (K t₀) _ (x t₀ * v t₀ c) = 0) (t : T) :
    LinearMap.trace (K t) _ (x t * y t) = 0 := by
  have zero : LinearMap.trace (K t₀) _ (x t₀ * y t₀) = 0 := by
    obtain ⟨p, rfl⟩ := hy
    induction p using Finsupp.induction_linear with
    | zero => simp [comb_zero]
    | add p q a b => rw [comb_add, Pi.add_apply, mul_add, map_add, a, b, add_zero]
    | single c a => rw [comb_single, mul_smul_comm, map_smul, h, smul_zero]
  obtain ⟨a, ha⟩ := D.rational_mem (mul_mem hx hy)
  have : a = 0 := (map_eq_zero (j t₀)).1 ((ha t₀).symm.trans zero)
  exact (ha t).trans (by rw [this, map_zero])

variable [CharZero E] [∀ t, IsAlgClosed (K t)] [∀ t, Module.Finite (K t) (W t)]

theorem Data.charpoly (D : Data j v) {x} (hx : x ∈ D.ring) : ∃ Q : E[X], ∀ t (y : End (K t) (W t)),
    (∀ s : ℕ, LinearMap.trace (K t) _ (y ^ s) = LinearMap.trace (K t) _ (x t ^ s)) → y.charpoly = Q.map (j t) := by
  choose a ha using fun s : ℕ => D.rational_mem (pow_mem hx s)
  obtain ⟨Q, hQ⟩ := Projector.st_image.2.2 E a
  refine ⟨Q, fun t y h => ?_⟩
  rw [← LinearMap.charpoly_toMatrix y (finBasis (K t) (W t))]
  refine hQ (K t) (j t) _ _ fun s => ?_
  rw [LinearMap.toMatrix_pow, ← LinearMap.trace_eq_matrix_trace, h]
  exact ha s t

theorem Data.nilpotent (D : Data j v) {x} (hx : x ∈ D.ring) {t₀ : T} (h : ∀ c, LinearMap.trace (K t₀) _ (x t₀ * v t₀ c) = 0) : IsNilpotent x := by
  obtain ⟨Q, hQ⟩ := D.charpoly (zero_mem D.ring)
  refine ⟨Q.natDegree, funext fun t => ?_⟩
  have e₀ := hQ t 0 fun _ => rfl
  have e := hQ t (x t) fun s => by
    cases s with
    | zero => rfl
    | succ s =>
      rw [pow_succ', pow_succ', Pi.zero_apply, zero_mul, map_zero]
      exact D.orthogonal hx (pow_mem hx s) h t
  have deg : Q.natDegree = finrank (K t) (W t) := by rw [← natDegree_map (j t), ← e, LinearMap.charpoly_natDegree]
  have := (x t).aeval_self_charpoly
  rw [e, ← e₀, IsNilpotent.charpoly_eq_X_pow_finrank IsNilpotent.zero, map_pow, aeval_X, ← deg] at this
  exact this

theorem Data.polynomial (D : Data j v) (p : I →₀ E) : ∃ Q : E[X], ∀ t, (comb j v p t).charpoly = Q.map (j t) :=
  (D.charpoly (x := comb j v p) ⟨p, rfl⟩).imp fun _ h t => h t _ fun _ => rfl

theorem Data.trivial (D : Data j v) (p : I →₀ E) (t₀ : T) (h : ∀ c, LinearMap.trace (K t₀) _ (comb j v p t₀ * v t₀ c) = 0) (t : T) :
    (∀ c, LinearMap.trace (K t) _ (comb j v p t * v t c) = 0) ∧ IsNilpotent (comb j v p t) :=
  ⟨fun c => D.orthogonal ⟨p, rfl⟩ (D.mem c) h t, (D.nilpotent ⟨p, rfl⟩ h).imp fun _ e => congrFun e t⟩

theorem Data.lift (D : Data j v) (p : I →₀ E) (t₀ : T) (h : ∀ c, LinearMap.trace (K t₀) _ ((comb j v p t₀ ^ 2 - comb j v p t₀) * v t₀ c) = 0) :
    ∃ p' : I →₀ E, ∀ t, IsIdempotentElem (comb j v p' t) ∧ (∀ c, LinearMap.trace (K t) _ ((comb j v p' t - comb j v p t) * v t c) = 0) ∧
      (IsIdempotentElem (comb j v p t) → comb j v p' t = comb j v p t) := by
  let x : D.ring := ⟨comb j v p, p, rfl⟩
  have nil : IsNilpotent (x ^ 2 - x) := (D.nilpotent (x ^ 2 - x).2 h).imp fun _ e => Subtype.ext e
  obtain ⟨⟨_, p', rfl⟩, y, idem, e⟩ := exists_idempotent x nil
  refine ⟨p', fun t => ?_⟩
  have e' : comb j v p' t - comb j v p t = (comb j v p t ^ 2 - comb j v p t) * y.1 t := congrFun (congrArg Subtype.val e) t
  refine ⟨congrFun (congrArg Subtype.val idem.eq) t, fun c => ?_, fun hp => ?_⟩
  · rw [e', mul_assoc]
    exact D.orthogonal (x ^ 2 - x).2 (mul_mem y.2 (D.mem c)) h t
  · rw [← sub_eq_zero, e', sq, hp.eq, sub_self, zero_mul]

end MainClauses.ArithmeticGeometry.Chow.Ring
