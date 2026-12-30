import Gln.GaussianModel.Varieties.PointCounts.IntegralModel
import Gln.GaussianModel.Varieties.YoungSymmetricGroup.CycleProducts
import Gln.GaussianModel.Cohomology.Weil.RationalPoints

noncomputable section

namespace GaussianVarieties.Count
open Function Young

theorem card_twisted {α Ω : Type} [Fintype α] [DecidableEq α] (f : Ω → Ω) (σ : Equiv.Perm α) :
    Nat.card {x : α → Ω // ∀ i, f (x (σ i)) = x i} = cyc (fun n => (Nat.card {x // f^[n] x = x} : ℂ)) σ := by
  refine rotate_induction (P := fun α _ _ σ => Nat.card {x : α → Ω // ∀ i, f (x (σ i)) = x i} = cyc (fun n => (Nat.card {x // f^[n] x = x} : ℂ)) σ)
    (fun α β _ _ _ _ e σ h => ?_) (fun α β _ _ _ _ σ τ a b => ?_) (by simp) (fun n => ?_) σ
  · rw [cyc_permCongr, ← h]
    exact congrArg _ (Nat.card_congr ((e.arrowCongr (.refl _)).subtypeEquiv fun x => by rw [← e.forall_congr_right]; simp)).symm
  · rw [cyc_sumCongr, ← a, ← b, ← Nat.cast_mul, ← Nat.card_prod]
    exact congrArg _ (Nat.card_congr (.trans ((Equiv.sumArrowEquivProdArrow ..).subtypeEquiv fun _ => Sum.forall) .subtypeProdEquivProd))
  have h (x : {x : Fin (n + 1) → Ω // ∀ i, f (x (finRotate _ i)) = x i}) : ∀ i : Fin (n + 1), f^[n - i] (x.1 (.last n)) = x.1 i :=
    Fin.reverseInduction (by simp) fun i h => by rw [show n - i.castSucc = n - i.succ + 1 by grind, iterate_succ_apply', h]; simpa using x.2 i.castSucc
  rw [cyc_finRotate]
  refine congrArg _ (Nat.card_congr ⟨fun x => ⟨x.1 (.last n), (iterate_succ_apply' ..).trans ((congrArg f (h x 0)).trans (by simpa using x.2 (.last n)))⟩,
    fun x => ⟨fun i => f^[n - i] x, Fin.lastCases (by simpa [← iterate_succ_apply'] using x.2) fun i => ?_⟩, fun x => Subtype.ext (funext (h x)), fun _ => Subtype.ext (by simp)⟩)
  exact (iterate_succ_apply' ..).symm.trans (congrArg (f^[·] x) (by simp; omega))

variable {K K' K'' : Type} [Field K] [Field K'] [Field K''] {X : Factor} (e : K →+* K')

def pointMap (x : X.points K) : X.points K' := ⟨_, mem_points e x.2 (by simpa [funext_iff] using x.1.rep_nonzero)⟩

theorem pointMap_eq {x : X.points K} {y} : pointMap e x = y ↔ ∃ c, ∀ j, e (x.1.rep j) = c * y.1.rep j := by
  conv_lhs => rw [Subtype.ext_iff, ← y.1.mk_rep, pointMap, Projectivization.mk_eq_mk_iff']
  simp [funext_iff, eq_comm]

theorem pointMap_comp (f : K' →+* K'') (x : X.points K) : pointMap (f.comp e) x = pointMap f (pointMap e x) :=
  have ⟨a, h⟩ := (pointMap_eq e (x := x)).1 rfl
  have ⟨b, k⟩ := (pointMap_eq f (x := pointMap e x)).1 rfl
  (pointMap_eq _).2 ⟨f a * b, fun j => by rw [f.comp_apply, h, map_mul, k, mul_assoc]⟩

theorem pointMap_id (x : X.points K) : pointMap (.id K) x = x := (pointMap_eq _).2 ⟨1, by simp⟩

theorem pointMap_injective : Injective (pointMap (X := X) e) := fun x y h => by
  obtain ⟨a, k⟩ := (Projectivization.mk_eq_mk_iff' ..).1 congr($(h).1)
  obtain ⟨i, n⟩ : ∃ i, y.1.rep i ≠ 0 := ne_iff.1 y.1.rep_nonzero
  replace k (j) : e (x.1.rep j) = a * e (y.1.rep j) := (congrFun k j).symm
  exact (pointMap_id x).symm.trans ((pointMap_eq _).2 ⟨x.1.rep i / y.1.rep i, fun j => e.injective (by simp [k, n])⟩)

variable (X) in
def count (p : Nat.Primes) (n : ℕ) : ℕ := have := Fact.mk p.2; (X.points (GaloisField p n)).ncard

variable (X) in
theorem count_eq [Finite K] {p : Nat.Primes} {n : ℕ} (h : Nat.card K = p.1 ^ n) : 0 < n ∧ (X.points K).ncard = count X p n := by
  have := Fact.mk p.2
  have z : n ≠ 0 := by rintro rfl; exact Finite.one_lt_card.ne' h
  have := Fintype.ofFinite K
  have := Fintype.ofFinite (GaloisField p.1 n)
  have e : K ≃+* GaloisField p.1 n := FiniteField.ringEquivOfCardEq (by simp only [Fintype.card_eq_nat_card, h, GaloisField.card _ _ z])
  exact ⟨z.bot_lt, (Nat.card_le_card_of_injective _ (pointMap_injective e.toRingHom)).antisymm (Nat.card_le_card_of_injective _ (pointMap_injective e.symm.toRingHom))⟩

theorem card_fixed [IsAlgClosed K] (p : Nat.Primes) [Fact p.1.Prime] [CharP K p] {n : ℕ} (z : n ≠ 0) :
    Nat.card {x : X.points K // pointMap (iterateFrobenius K p n) x = x} = count X p n := by
  let _ := ZMod.algebra K p
  have e : GaloisField p n →+* K := (IsAlgClosed.lift (R := ZMod p)).toRingHom
  have := Fintype.ofFinite (GaloisField p n)
  have card : Fintype.card (GaloisField p n) = _ := Fintype.card_eq_nat_card.trans (GaloisField.card p n z)
  refine (Nat.card_eq_of_bijective (β := {x : X.points K // pointMap (iterateFrobenius K p n) x = x}) (fun x => ⟨pointMap e x, ?_⟩) ⟨fun _ _ h => pointMap_injective e (congrArg Subtype.val h), fun ⟨x, h⟩ => ?_⟩).symm
  · rw [← pointMap_comp]
    exact congrArg (pointMap · x) (RingHom.ext fun a => (map_pow e ..).symm.trans (congrArg e (card ▸ FiniteField.pow_card a)))
  obtain ⟨c, h⟩ := (pointMap_eq _).1 h
  obtain ⟨i, i0⟩ : ∃ i, x.1.rep i ≠ 0 := ne_iff.1 x.1.rep_nonzero
  choose v hv using fun j => GaussianCohomology.Weil.exists_of_pow_card e (c := (x.1.rep i)⁻¹ * x.1.rep j) <| by
    rw [card, ← iterateFrobenius_def, inv_mul_eq_div, map_div₀, h, h, mul_div_mul_left _ _ (left_ne_zero_of_mul (h i ▸ (map_ne_zero _).2 i0))]
  have v0 : v ≠ 0 := by rintro rfl; simpa [i0] using hv i
  have e0 : e ∘ v ≠ 0 := by simpa [funext_iff] using v0
  have mk : Projectivization.mk K _ e0 = x.1 := ((Projectivization.mk_eq_mk_iff' ..).2 ⟨_, (funext hv).symm⟩).trans x.1.mk_rep
  have ev (f : MvPolynomial X.Var ℤ) : f.aeval (e ∘ v) = e (f.aeval v) := by induction f using MvPolynomial.induction_on <;> simp [*, -hv]
  obtain ⟨a, k⟩ := Projectivization.exists_smul_eq_mk_rep (GaloisField p n) v v0
  exact ⟨⟨.mk _ v v0, fun f m => (aeval_rep (X.homogeneous m) v0).2 ((map_eq_zero e).1 ((ev f).symm.trans ((aeval_rep (X.homogeneous m) e0).1 (mk ▸ x.2 f m))))⟩,
    Subtype.ext ((pointMap_eq _).2 ⟨e a * (x.1.rep i)⁻¹, by simp [← k, Units.smul_def, hv, mul_assoc]⟩)⟩

theorem ncard_twisted [IsAlgClosed K] (p : Nat.Primes) [CharP K p] {m n : ℕ} (z : n ≠ 0) (σ : Equiv.Perm (Fin m)) :
    {x : Fin m → X.points K | ∀ i, ∃ c, ∀ j, (x (σ i)).1.rep j ^ p.1 ^ n = c * (x i).1.rep j}.ncard = cyc (fun k => (count X p (n * k) : ℂ)) σ := by
  have := Fact.mk p.2
  refine .trans (by simp only [pointMap_eq]; rfl) ((card_twisted (pointMap (X := X) (iterateFrobenius K p n)) σ).trans (cyc_congr fun k => ?_))
  have (k : ℕ) (x : X.points K) : (pointMap (iterateFrobenius K p n))^[k] x = pointMap (iterateFrobenius K p (n * k)) x := by
    induction k generalizing x <;> simp [pointMap_id, mul_add, iterateFrobenius_add, pointMap_comp, *]
  simp only [this, card_fixed p (mul_ne_zero z k.succ_ne_zero)]

end GaussianVarieties.Count
