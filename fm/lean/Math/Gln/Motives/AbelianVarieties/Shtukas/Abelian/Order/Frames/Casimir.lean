import Gln.Motives.AbelianVarieties.Shtukas.Abelian.Order.Frames.Basic

noncomputable section
namespace ShtukaTheory.Abelian.Order.WeilPolynomialFrames
open Polynomial Finset

variable {h : ℕ} {c₀ : ℝ} (w : Weil h c₀) {S S' C : Type} [Ring S] [Ring S'] [CommRing C]

def rel (F V : S) : S := w.P.coeff h + ∑ k ∈ range h, w.P.coeff (h + k + 1) • (F ^ (k + 1) + V ^ (k + 1))

structure Rel (F V : S) : Prop where
  mul : F * V = w.p
  mul' : V * F = w.p
  rel : rel w F V = 0

theorem map_rel (f : S →+* S') (F V : S) : f (rel w F V) = rel w (f F) (f V) := by simp [rel]

theorem map_casimir (f : S →+* S') (F V F' V' : S) :
    f (casimir w F V F' V') = casimir w (f F) (f V) (f F') (f V') := by simp [casimir, divDiff]

theorem map_aeval (f : S →+* S') (F : S) (P : ℤ[X]) : f (aeval F P) = aeval (f F) P :=
  (aeval_algHom_apply f.toIntAlgHom F P).symm

theorem casimir_mem (T : Subring S) {F V F' V' : S} (a : F ∈ T) (b : V ∈ T) (c : F' ∈ T) (d : V' ∈ T) :
    casimir w F V F' V' ∈ T :=
  map_casimir w T.subtype ⟨F, a⟩ ⟨V, b⟩ ⟨F', c⟩ ⟨V', d⟩ ▸ Subtype.prop _

open scoped IsMulCommutative in
theorem exists_comm {a b c d : S} (ab : a * b = b * a) (cd : c * d = d * c) (ac : a * c = c * a) (ad : a * d = d * a)
    (bc : b * c = c * b) (bd : b * d = d * b) : ∃ (C : Type) (_ : CommRing C) (f : C →+* S) (a' b' c' d' : C),
    Function.Injective f ∧ f a' = a ∧ f b' = b ∧ f c' = c ∧ f d' = d := by
  have := Subring.isMulCommutative_closure (s := {a, b, c, d}) (by
    rintro x (rfl | rfl | rfl | rfl) y (rfl | rfl | rfl | rfl) <;> simp [Commute, SemiconjBy, *])
  exact ⟨Subring.closure {a, b, c, d}, inferInstance, Subring.subtype _, ⟨a, Subring.subset_closure (by simp)⟩,
    ⟨b, Subring.subset_closure (by simp)⟩, ⟨c, Subring.subset_closure (by simp)⟩, ⟨d, Subring.subset_closure (by simp)⟩,
    Subtype.val_injective, rfl, rfl, rfl, rfl⟩

theorem aeval_eq_rel' {F V : C} (e : F * V = w.p) : aeval F w.P = F ^ h * rel w F V := by
  rw [aeval_eq, two_mul, add_assoc, sum_range_add, sum_range_succ', ← sum_range_reflect, ← add_assoc, ← sum_add_distrib,
    rel, mul_add, add_comm, Finset.mul_sum]
  congr 1
  · simp [mul_comm]
  refine sum_congr rfl fun k hk => ?_
  have s : h - 1 - k + (k + 1) = h := by have := mem_range.1 hk; omega
  have t : F ^ h = F ^ (h - 1 - k) * F ^ (k + 1) := by rw [← pow_add, s]
  rw [coeff_symm w s, pow_add F h, t, ← add_assoc]
  simp only [zsmul_eq_mul, Int.cast_mul, Int.cast_pow, Int.cast_natCast, ← e]
  ring

theorem aeval_eq_rel {F V : S} (e : F * V = w.p) (e' : V * F = w.p) : aeval F w.P = F ^ h * rel w F V := by
  have c := e.trans e'.symm
  obtain ⟨C, _, f, a, b, -, -, i, rfl, rfl, -⟩ := exists_comm c c rfl c c.symm rfl
  rw [← map_aeval, aeval_eq_rel' w (F := a) (V := b) (i (by simpa using e)), map_mul, map_pow, map_rel]

namespace Rel
variable {w} {F V : S}

theorem root (r : Rel w F V) : aeval F w.P = 0 := by rw [aeval_eq_rel w r.mul r.mul', r.rel, mul_zero]

theorem symm (r : Rel w F V) : Rel w V F := ⟨r.mul', r.mul, by simpa only [WeilPolynomialFrames.rel, add_comm (F ^ _)] using r.rel⟩

theorem commute (r : Rel w F V) : Commute F V := r.mul.trans r.mul'.symm

theorem of_root (e : F * V = w.p) (e' : V * F = w.p) (root : aeval F w.P = 0) (reg : IsLeftRegular (w.p : S)) :
    Rel w F V :=
  ⟨e, e', (IsLeftRegular.of_mul (a := V) (e' ▸ reg)).pow h <| by simp only [← aeval_eq_rel w e e', root, mul_zero]⟩

theorem of_isRoot (r : IsRoot w F V) : Rel w F V := of_root r.mul r.mul' r.root r.unit.isRegular.left

theorem map (r : Rel w F V) (f : S →+* S') : Rel w (f F) (f V) :=
  ⟨by simp [← map_mul, r.mul], by simp [← map_mul, r.mul'], by simp [← map_rel, r.rel]⟩

theorem of_map {f : S →+* S'} (r : Rel w (f F) (f V)) (i : Function.Injective f) : Rel w F V :=
  ⟨i (by simp [r.mul]), i (by simp [r.mul']), i (by simp [map_rel, r.rel])⟩

theorem op (r : Rel w F V) : Rel w (MulOpposite.op F) (.op V) :=
  ⟨congrArg MulOpposite.op r.mul', congrArg MulOpposite.op r.mul, by
    simpa only [WeilPolynomialFrames.rel, MulOpposite.op_add, op_sum, MulOpposite.op_smul, MulOpposite.op_pow, MulOpposite.op_intCast,
      MulOpposite.op_zero] using congrArg MulOpposite.op r.rel⟩

variable (R : Type) [CommRing R] [Algebra R S]

theorem mulLeft (r : Rel w F V) : Rel w (LinearMap.mulLeft R F) (.mulLeft R V) := r.map (Algebra.lmul R S).toRingHom

theorem mulRight (r : Rel w F V) : Rel w (LinearMap.mulRight R F) (.mulRight R V) :=
  r.op.map (Module.toModuleEnd R (S := Sᵐᵒᵖ) S)

end Rel

structure Pair (F V F' V' : S) : Prop where
  fst : Rel w F V
  snd : Rel w F' V'
  FF : F * F' = F' * F
  FV : F * V' = V' * F
  VerschiebungFrobeniusCommute : V * F' = F' * V
  VV : V * V' = V' * V

theorem sub_mul_divDiff (a b : C) :
    (a - b) * divDiff w a b = ∑ k ∈ range h, w.P.coeff (h + k + 1) • (a ^ (k + 1) - b ^ (k + 1)) := by
  rw [divDiff, Finset.mul_sum]
  exact sum_congr rfl fun k _ => by rw [mul_smul_comm, ← geom_sum₂_mul, mul_comm]; rfl

theorem divDiff_comm (a b : C) : divDiff w a b = divDiff w b a :=
  sum_congr rfl fun k _ => congrArg _ (geom_sum₂_comm a b (k + 1))

namespace Pair
variable {w} {F V F' V' : S}

theorem symm (r : Pair w F V F' V') : Pair w F' V' F V := ⟨r.snd, r.fst, r.FF.symm, r.VerschiebungFrobeniusCommute.symm, r.FV.symm, r.VV.symm⟩

theorem sides (R : Type) [CommRing R] [Algebra R S] (r : Rel w F V) (s : Rel w F' V') :
    Pair w (LinearMap.mulLeft R F) (.mulLeft R V) (.mulRight R F') (.mulRight R V') :=
  have c (a b : S) := (LinearMap.commute_mulLeft_right (R := R) a b).eq
  ⟨r.mulLeft R, s.mulRight R, c _ _, c _ _, c _ _, c _ _⟩

theorem identities (r : Pair w F V F' V') : F * casimir w F V F' V' = F' * casimir w F V F' V' ∧
    V * casimir w F V F' V' = V' * casimir w F V F' V' ∧ casimir w F' V' F V = casimir w F V F' V' ∧
    casimir w V F V' F' = -casimir w F V F' V' := by
  obtain ⟨C, _, f, a, b, c, d, i, rfl, rfl, rfl, rfl⟩ := exists_comm r.fst.commute r.snd.commute r.FF r.FV r.VerschiebungFrobeniusCommute r.VV
  have x := r.fst.of_map i
  have y := r.snd.of_map i
  have k : (a - c) * divDiff w a c + (b - d) * divDiff w b d = 0 := by
    have x := x.rel
    have y := y.rel
    simp only [rel, sub_mul_divDiff, smul_add, smul_sub, sum_add_distrib, sum_sub_distrib] at x y ⊢
    linear_combination x - y
  simp only [← map_casimir, ← map_mul, ← map_neg, i.eq_iff]
  simp only [casimir, divDiff_comm w c, divDiff_comm w d]
  exact ⟨by linear_combination c * k - divDiff w b d * (x.mul - y.mul),
    by linear_combination -b * k + divDiff w a c * (x.mul - y.mul), by linear_combination k, by linear_combination -k⟩

theorem mul_eq (r : Pair w F V F' V') : F * casimir w F V F' V' = F' * casimir w F V F' V' := r.identities.1

theorem mul_eq' (r : Pair w F V F' V') : V * casimir w F V F' V' = V' * casimir w F V F' V' := r.identities.2.1

theorem swap (r : Pair w F V F' V') : casimir w F' V' F V = casimir w F V F' V' := r.identities.2.2.1

theorem flip (r : Pair w F V F' V') : casimir w V F V' F' = -casimir w F V F' V' := r.identities.2.2.2

end Pair

variable {R R' M N Q : Type} [CommRing R] [CommRing R'] [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R' N]
  [AddCommGroup Q]

theorem casimir_keeps (f : M →+ Q) (g : N →+ Q) {a b c d : Module.End R M} {a' b' c' d' : Module.End R' N}
    (ha : ∀ x y, f x = g y → f (a x) = g (a' y)) (hb : ∀ x y, f x = g y → f (b x) = g (b' y))
    (hc : ∀ x y, f x = g y → f (c x) = g (c' y)) (hd : ∀ x y, f x = g y → f (d x) = g (d' y)) (x y) (e : f x = g y) :
    f (casimir w a b c d x) = g (casimir w a' b' c' d' y) := by
  let T : Subring (Module.End R M × Module.End R' N) :=
    { carrier := {a | ∀ x y, f x = g y → f (a.1 x) = g (a.2 y)}
      zero_mem' := by simp
      one_mem' := fun _ _ e => e
      add_mem' := fun a b x y e => by simp [a x y e, b x y e]
      mul_mem' := fun a b x y e => a _ _ (b x y e)
      neg_mem' := fun a x y e => by simp [a x y e] }
  have := casimir_mem w T (F := (a, a')) (V := (b, b')) (F' := (c, c')) (V' := (d, d')) ha hb hc hd x y e
  have e₁ := map_casimir w (RingHom.fst _ _) (a, a') (b, b') (c, c') (d, d')
  have e₂ := map_casimir w (RingHom.snd _ _) (a, a') (b, b') (c, c') (d, d')
  simp only [RingHom.coe_fst, RingHom.coe_snd] at e₁ e₂
  rwa [e₁, e₂] at this

theorem casimir_contract (pos : 0 < h) (f : M →+ Q) {F V F' V' : Module.End R M} (c : F * F' = F' * F)
    (hF : ∀ x, f x = 0 → f (F x) = 0) (hV : ∀ x, f x = 0 → f (V x) = 0) (x : M)
    (zF : ∀ m, m + 1 < h → f ((F' ^ (m + 1)) x) = 0) (zV : ∀ m < h, f ((V' ^ m) x) = 0) :
    f (casimir w F V F' V' x) = f ((F' ^ h) x) := by
  have pow {A : Module.End R M} (k : ∀ x, f x = 0 → f (A x) = 0) (l : ℕ) (x) (e : f x = 0) : f ((A ^ l) x) = 0 := by
    induction l with
    | zero => exact e
    | succ l ih => rw [pow_succ']; exact k _ ih
  have e (l m : ℕ) : F' * (F ^ l * F' ^ m) = F ^ l * F' ^ (m + 1) := by
    rw [pow_succ', ← mul_assoc, ← mul_assoc, (Commute.pow_left c l).eq]
  have : f (V (divDiff w V V' x)) = 0 := hV _ <| by
    simp only [divDiff, LinearMap.sum_apply, LinearMap.smul_apply, map_sum, map_zsmul, Module.End.mul_apply]
    refine sum_eq_zero fun k hk => ?_
    rw [sum_eq_zero fun l _ => pow hV l _ (zV _ (by have := mem_range.1 hk; omega)), smul_zero]
  rw [casimir, LinearMap.sub_apply, map_sub, Module.End.mul_apply V, this, sub_zero]
  simp only [divDiff, Finset.mul_sum, mul_smul_comm, e]
  simp only [LinearMap.sum_apply, LinearMap.smul_apply, map_sum, map_zsmul, Module.End.mul_apply]
  rw [sum_eq_single_of_mem (h - 1) (by simpa), sum_eq_single_of_mem 0 (by simp),
    show h + (h - 1) + 1 = 2 * h by omega, coeff_top, show h - 1 - 0 + 1 = h by omega]
  · simp
  · exact fun l hl ne => pow hF l _ (zF _ (by have := mem_range.1 hl; omega))
  · intro k hk ne
    rw [sum_eq_zero fun l _ => pow hF l _ (zF _ (by have := mem_range.1 hk; omega)), smul_zero]

end ShtukaTheory.Abelian.Order.WeilPolynomialFrames
