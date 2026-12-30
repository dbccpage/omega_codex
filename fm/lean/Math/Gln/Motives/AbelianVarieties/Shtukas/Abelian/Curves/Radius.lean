import Gln.Motives.AbelianVarieties.Shtukas.Abelian.Curves.Defs
import Gln.Motives.AbelianVarieties.Shtukas.Abelian.Curves.Radius.GaussNorm
import Gln.Motives.AbelianVarieties.Shtukas.Galois.AlgebraicPrimes

noncomputable section
namespace ShtukaTheory.Abelian.Radius
open PowerSeries Theta

variable {ℓ : ℕ} [Fact ℓ.Prime] {g r d n : ℕ} {T : Tower ℓ g r} {δ : Polynomial Qbar} {v : AbsoluteValue Qbar ℝ} {ρ : ℝ}

structure Eigen (T : Tower ℓ g r) (n : ℕ) (χ : (HomologyBasisIndex g → ℤ_[ℓ]) → Qbar) (f : T.A) : Prop where
  mem : f ∈ T.level n
  eq (a) : T.deck a f = algebraMap Qbar T.A (χ a) * f

section
variable {χ χ' : (HomologyBasisIndex g → ℤ_[ℓ]) → Qbar} {f h : T.A} {N : ℕ}

theorem Eigen.pow (e : Eigen T n χ f) (hχ : ∀ a, χ a ^ N = 1) : f ^ N ∈ T.level 0 := Tower.mem_level.2 fun a => by
  rw [map_pow, e.eq, mul_pow, ← map_pow, hχ, map_one, one_mul]

theorem Eigen.mul (e : Eigen T n χ f) (e' : Eigen T n χ' h) (hχ : ∀ a, χ a * χ' a = 1) : f * h ∈ T.level 0 :=
  Tower.mem_level.2 fun a => by rw [map_mul, e.eq, e'.eq, mul_mul_mul_comm, ← map_mul, hχ, map_one, one_mul]

theorem Eigen.deriv (G : T.Generic d δ) (e : Eigen T n χ f) (hN : N ≠ 0) (hχ : ∀ a, χ a ^ N = 1) :
    ∃ f', Eigen T n χ f' ∧ T.taylor f' = δ * derivative (T.taylor f) := by
  have := G.isDomain
  by_cases f0 : f = 0
  · exact ⟨f, e, by simp [f0]⟩
  obtain ⟨f', mem, hf⟩ := G.derivation f e.mem
  obtain ⟨u, hu, eu⟩ := G.derivation _ (e.pow hχ)
  have k : N * f ^ N * f' = u * f := G.injective <| by
    obtain ⟨N, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hN
    simp only [map_mul, eu, hf, map_pow, map_natCast, Derivation.leibniz_pow, nsmul_eq_mul, smul_eq_mul,
      Nat.succ_eq_add_one, Nat.add_sub_cancel]
    ring
  have N0 : (N : T.A) ≠ 0 := by
    rw [← map_natCast (algebraMap Qbar T.A)]; exact (map_ne_zero _).2 (Nat.cast_ne_zero.2 hN)
  refine ⟨f', ⟨mem, fun a => mul_left_cancel₀ (mul_ne_zero N0 (pow_ne_zero N f0)) ?_⟩, hf⟩
  have fix {w} (h : w ∈ T.level 0) : T.deck a w = w := by simpa using Tower.mem_level.1 h a
  have k' := congrArg (T.deck a) k
  rw [map_mul, map_mul, map_mul, map_natCast, fix hu, fix (e.pow hχ), e.eq] at k'
  linear_combination k' - algebraMap Qbar T.A (χ a) * k

theorem Eigen.bounded (G : T.Generic d δ) (o : Ok v ρ) (low : ∀ f ∈ T.level 0, T.taylor f ∈ o.bounded)
    (inv : ∃ w ∈ o.bounded, w * δ = 1) (e : Eigen T n χ f) (e' : Eigen T n χ' h) (hN : N ≠ 0) (hχ : ∀ a, χ a ^ N = 1)
    (hχ' : ∀ a, χ a * χ' a = 1) (h0 : constantCoeff (T.taylor h) ≠ 0) :
    ∃ M, ∀ m, nm v (ρ * (v N * v N)) (T.taylor f) m ≤ M := by
  obtain ⟨w, hw, ew⟩ := inv
  let E := AddSubmonoid.closure {F | ∃ s ∈ o.bounded, ∃ f, Eigen T n χ f ∧ F = s * T.taylor f}
  have mem (i : ℕ) : hasse i (T.taylor f) ∈ E := by
    induction i with
    | zero => exact AddSubmonoid.subset_closure ⟨1, one_mem _, f, e, by simp⟩
    | succ i ih =>
      rw [hasse_succ]
      generalize ((i : Qbar) + 1)⁻¹ = c
      generalize hasse i (T.taylor f) = F at ih
      induction ih using AddSubmonoid.closure_induction with
      | zero => simp
      | add x y _ _ a b => rw [map_add, mul_add]; exact add_mem a b
      | mem x hx =>
        obtain ⟨s, hs, f, e, rfl⟩ := hx
        obtain ⟨f', e', k⟩ := e.deriv G hN hχ
        rw [Derivation.leibniz, mul_add, smul_eq_mul, smul_eq_mul]
        refine add_mem (AddSubmonoid.subset_closure ⟨C c * s * w, mul_mem (mul_mem (o.C_mem c) hs) hw, f', e', ?_⟩)
          (AddSubmonoid.subset_closure ⟨_, mul_mem (o.C_mem c) (o.derivative_mem hs), f, e, by ring⟩)
        rw [k, mul_assoc _ w, ← mul_assoc w, ew]; ring
  refine o.kummer hN (by simpa using low _ (e.pow hχ)) h0 fun i => ?_
  have ih := mem i
  generalize hasse i (T.taylor f) = F at ih
  induction ih using AddSubmonoid.closure_induction with
  | zero => simp
  | add x y _ _ a b => rw [add_mul]; exact add_mem a b
  | mem x hx =>
    obtain ⟨s, hs, f, e, rfl⟩ := hx
    rw [mul_assoc, ← map_mul]
    exact mul_mem hs (low _ (e.mul e' hχ'))

end

def lift (a : Tors ℓ (HomologyBasisIndex g) n) : HomologyBasisIndex g → ℤ_[ℓ] := fun k => (a k).val

@[simp] theorem toZModPow_lift (a : Tors ℓ (HomologyBasisIndex g) n) (k) : PadicInt.toZModPow n (lift a k) = a k := by
  rw [lift, map_natCast, ZMod.natCast_zmod_val]

@[simp] theorem lift_zero : lift (0 : Tors ℓ (HomologyBasisIndex g) n) = 0 := funext fun _ => by simp [lift]

theorem exists_delta (G : T.Generic d δ) (n) :
    ∃ f ∈ T.level n, T.value 0 f ≠ 0 ∧ ∀ a : Tors ℓ (HomologyBasisIndex g) n, a ≠ 0 → T.value (lift a) f = 0 := by
  have (a : {a : Tors ℓ (HomologyBasisIndex g) n // a ≠ 0}) : ∃ f ∈ T.level n, T.value 0 f ≠ T.value (lift a.1) f := by
    obtain ⟨m, f, u, e⟩ := G.free (j := n) (a := lift a.1) fun b e => a.2 <| funext fun k => by
      rw [← toZModPow_lift a.1 k, e, Pi.smul_apply, map_nsmul, nsmul_eq_mul, ZMod.natCast_self, zero_mul]; rfl
    by_contra! h
    have := congrArg (fun f => constantCoeff (T.taylor f)) e
    simp only [map_sum, map_mul, map_sub, map_one] at this
    refine zero_ne_one ((Finset.sum_eq_zero fun i _ => mul_eq_zero_of_left ?_ _).symm.trans this)
    simpa [Tower.value, G.deck_zero, sub_eq_zero] using (h _ (f i).2).symm
  choose f mem ne using this
  have e (b) : T.value b (∏ a, (f a - algebraMap Qbar _ (T.value (lift a.1) (f a)))) =
      ∏ a, (T.value b (f a) - T.value (lift a.1) (f a)) := by simp [Tower.value]
  refine ⟨∏ a, (f a - algebraMap Qbar _ (T.value (lift a.1) (f a))),
    prod_mem fun a _ => sub_mem (mem a) (Subalgebra.algebraMap_mem _ _), ?_, fun a ha => ?_⟩ <;> rw [e]
  · exact Finset.prod_ne_zero_iff.2 fun a _ => sub_ne_zero.2 (ne a)
  · rw [Finset.prod_eq_zero_iff]
    exact ⟨⟨a, ha⟩, by simp⟩

theorem bounded_level (G : T.Generic d δ) (o : Ok v ρ) (low : ∀ f ∈ T.level 0, T.taylor f ∈ o.bounded)
    (inv : ∃ w ∈ o.bounded, w * δ = 1) {f} (hf : f ∈ T.level n) :
    ∃ M, ∀ m, nm v (ρ * (v (ℓ ^ n : ℕ) * v (ℓ ^ n : ℕ))) (T.taylor f) m ≤ M := by
  have N0 : ℓ ^ n ≠ 0 := NeZero.ne _
  have pos := v.pos (Nat.cast_ne_zero.2 N0)
  have o' : Ok v (ρ * (v (ℓ ^ n : ℕ) * v (ℓ ^ n : ℕ))) := ⟨o.ultra, mul_pos o.pos (mul_pos pos pos)⟩
  obtain ⟨ζ, hζ⟩ := HasEnoughRootsOfUnity.exists_primitiveRoot Qbar (ℓ ^ n)
  obtain ⟨ψ, prim⟩ : ∃ ψ : AddChar (ZMod (ℓ ^ n)) Qbar, ψ.IsPrimitive :=
    ⟨_, AddChar.zmodChar_primitive_of_primitive_root _ hζ⟩
  let pr (b : Tors ℓ (HomologyBasisIndex g) n) (f : T.A) := ∑ a : Tors ℓ (HomologyBasisIndex g) n, algebraMap Qbar T.A (ψ (-(b ⬝ᵥ a))) * T.deck (lift a) f
  have eig (b) {f} (hf : f ∈ T.level n) : Eigen T n (fun c => ψ (b ⬝ᵥ fun k => PadicInt.toZModPow n (c k))) (pr b f) := by
    refine ⟨sum_mem fun a _ => mul_mem (Subalgebra.algebraMap_mem _ _) (G.deck_mem _ hf), fun c => ?_⟩
    rw [map_sum, Finset.mul_sum]
    refine Fintype.sum_equiv (.addLeft fun k => PadicInt.toZModPow n (c k)) _ _ fun a => ?_
    rw [map_mul, AlgEquiv.commutes, G.deck_deck, ← mul_assoc, ← map_mul, ← ψ.map_add_eq_mul]
    exact congrArg₂ _ (by simp) (G.deck_congr hf fun k => by simp)
  have sum : ∑ b, pr b f = algebraMap Qbar _ (Fintype.card (Tors ℓ (HomologyBasisIndex g) n)) * f := by
    rw [Finset.sum_comm, Finset.sum_eq_single_of_mem 0 (Finset.mem_univ _)]
    · simp [G.deck_zero]
    intro a _ ha
    obtain ⟨k, hk⟩ := Function.ne_iff.1 ha
    let φ : AddChar (Tors ℓ (HomologyBasisIndex g) n) Qbar := ⟨fun b => ψ (-(b ⬝ᵥ a)), by simp, fun _ _ => by
      rw [add_dotProduct, neg_add, ψ.map_add_eq_mul]⟩
    have : ∑ b, ψ (-(b ⬝ᵥ a)) = 0 := φ.sum_eq_zero_of_ne_one fun e => prim hk <| DFunLike.ext _ _ fun c => by
      simpa [φ, mul_comm] using DFunLike.congr_fun e (Pi.single k (-c))
    rw [← Finset.sum_mul, ← map_sum, this, map_zero, zero_mul]
  obtain ⟨u, hu, u0, u1⟩ := exists_delta G n
  have mem (b) : T.taylor (pr b f) ∈ o'.bounded := (eig b hf).bounded G o low inv (eig (-b) hu) N0
    (fun a => by rw [← ψ.map_nsmul_eq_pow, nsmul_eq_mul, ZMod.natCast_self, zero_mul, ψ.map_zero_eq_one])
    (fun a => by rw [← ψ.map_add_eq_mul]; simp) <| by
      rw [map_sum, map_sum, Finset.sum_eq_single_of_mem 0 (Finset.mem_univ _)]
      · simpa [Tower.value] using u0
      exact fun a _ ha => by rw [map_mul, map_mul]; exact mul_eq_zero_of_right _ (u1 a ha)
  have := mul_mem (o'.C_mem (Fintype.card (Tors ℓ (HomologyBasisIndex g) n) : Qbar)⁻¹) (sum_mem (t := Finset.univ) fun b _ => mem b)
  rwa [← map_sum, sum, map_mul, AlgHom.commutes, ← C_eq_algebraMap, ← mul_assoc (C _), ← C.map_mul,
    inv_mul_cancel₀ (Nat.cast_ne_zero.2 Fintype.card_ne_zero), map_one, one_mul] at this

theorem taylor_eval₂ {S : Type} [CommRing S] (φ : S →+* Qbar) (Q : MvPolynomial (Fin (r + 1)) S) :
    T.taylor (Q.eval₂ ((algebraMap Qbar T.A).comp φ) T.y) = Q.eval₂ (C.comp φ) fun i => T.taylor (T.y i) := by
  induction Q using MvPolynomial.induction_on <;> simp_all

variable {Y : Family ℓ g} (P : Patch Y)

def cost (k : ℕ) (x : Fin Y.m → Qbar) (v : AlgebraicPrime) : ℝ := localHeight (P.coord x) v + if v.p ≤ k then 1 else 0

theorem localHeight_nonneg (x v) : 0 ≤ localHeight (P.coord x) v :=
  Finset.sum_nonneg fun _ _ => Real.log_nonneg (le_max_left _ _)

theorem cost_radiusTerm_nonneg (k x v) : 0 ≤ cost P k x v := add_nonneg (localHeight_nonneg P x v) (by positivity)

theorem cost_radiusTerm_mono {k l : ℕ} (h : k ≤ l) (x v) : cost P k x v ≤ cost P l x v := by
  unfold cost; split_ifs <;> first | omega | simp

theorem eventually_le (q) :
    ∀ᶠ k : ℕ in .atTop, ∀ x (v : AlgebraicPrime), v.p.Prime → v.abs (P.ev x q) ≤ Real.exp (k * cost P k x v) := by
  have mono {k l : ℕ} (h : k ≤ l) (x v) : Real.exp (k * cost P k x v) ≤ Real.exp (l * cost P l x v) :=
    Real.exp_le_exp.2 (mul_le_mul (Nat.cast_le.2 h) (cost_radiusTerm_mono P h x v) (cost_radiusTerm_nonneg P k x v) l.cast_nonneg)
  let Q (q) := ∃ k : ℕ, ∀ x (v : AlgebraicPrime), v.p.Prime → v.abs (P.ev x q) ≤ Real.exp (k * cost P k x v)
  suffices Q q from let ⟨k, h⟩ := this; Filter.eventually_atTop.2 ⟨k, fun l le x v hv => (h x v hv).trans (mono le x v)⟩
  induction q using MvPolynomial.induction_on with
  | C a =>
    refine ⟨a.den, fun x v hv => ?_⟩
    have := Fact.mk hv
    have e : v.abs (P.ev x (.C a)) ≤ (v.abs a.den)⁻¹ := by
      rw [show P.ev x (.C a) = (a.num : Qbar) / a.den by simp [Patch.ev, ← Rat.cast_def], map_div₀, ← one_div]
      exact div_le_div_of_nonneg_right (AlgebraicPrime.abs_intCast_le hv _) (v.abs.nonneg _)
    refine e.trans ?_
    by_cases h : v.p ∣ a.den
    · obtain ⟨j, m, hm, eq⟩ := Nat.exists_eq_pow_mul_and_not_dvd a.den_ne_zero v.p hv.ne_one
      have le : (v.p : ℝ) ^ j ≤ a.den := by exact_mod_cast Nat.le_of_dvd a.den_pos ⟨m, eq⟩
      have : (v.abs a.den)⁻¹ = v.p ^ j := by simp [eq, AlgebraicPrime.abs_p hv, AlgebraicPrime.abs_natCast_eq_one hv hm]
      refine this.trans_le (le.trans (le_trans ?_ (Real.add_one_le_exp _)))
      simp only [cost, Nat.le_of_dvd a.den_pos h, ite_true]
      nlinarith [mul_nonneg (a.den.cast_nonneg (α := ℝ)) (localHeight_nonneg P x v)]
    · simpa [AlgebraicPrime.abs_natCast_eq_one hv h] using mul_nonneg (a.den.cast_nonneg (α := ℝ)) (cost_radiusTerm_nonneg P a.den x v)
  | add a b ha hb =>
    obtain ⟨⟨k, ha⟩, l, hb⟩ := And.intro ha hb
    refine ⟨k + l, fun x v hv => ?_⟩
    rw [map_add]
    exact (AlgebraicPrime.isNonarchimedean hv _ _).trans
      (max_le ((ha x v hv).trans (mono (by omega) x v)) ((hb x v hv).trans (mono (by omega) x v)))
  | mul_X a i ha =>
    obtain ⟨k, ha⟩ := ha
    refine ⟨k + 1, fun x v hv => ?_⟩
    rw [map_mul, map_mul, Nat.cast_succ, add_mul, one_mul, Real.exp_add]
    refine mul_le_mul ((ha x v hv).trans (by gcongr; exact cost_radiusTerm_mono P k.le_succ x v)) ?_ (v.abs.nonneg _) (Real.exp_nonneg _)
    rw [show P.ev x (.X i) = P.coord x i by simp [Patch.ev]]
    refine (le_max_right 1 _).trans ((Real.log_le_iff_le_exp (by positivity)).1 (le_add_of_le_of_nonneg ?_ (by positivity)))
    exact Finset.single_le_sum (f := fun i => Real.log (max 1 (v.abs (P.coord x i))))
      (fun _ _ => Real.log_nonneg (le_max_left _ _)) (Finset.mem_univ i)

end Radius

open Radius PowerSeries Filter in
theorem Patch.Standard.finiteRadius {ℓ g : ℕ} [Fact ℓ.Prime] {Y : Family ℓ g} {P : Patch Y} (S : P.Standard) :
    P.FiniteRadius := by
  choose G H eq using S.parameter
  obtain ⟨u, hu⟩ := S.unit
  have all (Q : MvPolynomial (Fin (P.r + 1)) _) := (eventually_all_finset Q.support).2 fun d _ => eventually_le P (Q.coeff d)
  obtain ⟨k, hG, hH, hδ, hℓ⟩ := ((eventually_all.2 fun i => all (G i)).and <|
    (eventually_all.2 fun i => eventually_all.2 fun a => eventually_all.2 fun b => all (H i a b)).and <|
    ((eventually_all_finset P.δ.support).2 fun m _ => eventually_le P (u * P.δ.coeff m)).and
      (eventually_le P (.C (ℓ : ℚ)⁻¹))).exists
  refine ⟨2 * k, fun x hx n v hv f hf => ?_⟩
  have gen := S.generic hx
  set B := Real.exp (k * cost P k x v) with eB
  have B1 : 1 ≤ B := Real.one_le_exp (mul_nonneg k.cast_nonneg (cost_radiusTerm_nonneg P k x v))
  have B0 : 0 < B := Real.exp_pos _
  have ε1 : B⁻¹ ≤ 1 := inv_le_one_of_one_le₀ B1
  have o : Ok v.abs (B⁻¹ * B⁻¹) := ⟨AlgebraicPrime.isNonarchimedean hv, by positivity⟩
  have ρB : B⁻¹ * B⁻¹ * B = B⁻¹ := by field_simp
  have hy (K : ℕ) : ∀ i, InitialTermsLe v.abs (B⁻¹ * B⁻¹) K B⁻¹ ((P.tower x).taylor ((P.tower x).y i)) := by
    induction K with
    | zero => intro i m h; omega
    | succ K ih =>
      intro i m hm
      have one (i) := (ih i).mono ε1
      have e := congrArg (P.tower x).taylor (eq i x hx)
      simp only [map_add, map_sum, map_mul, taylor_eval₂, gen.taylor_t] at e
      refine le_of_le_of_eq ?_ ρB
      rw [e]
      refine o.add (o.le_mul_succ B0.le (by simp) (fun m _ => ?_)
          (o.le_eval₂ _ _ B0.le one fun d hd => hG i d hd x v hv) m hm)
        (o.sum (by positivity) fun a _ => o.sum (by positivity) fun b _ => o.le_mul_succ B0.le (by simp [gen.origin])
          (o.le_mul_both (by positivity) (gen.origin a) (gen.origin b) (ih a) (ih b))
          (o.le_eval₂ _ _ B0.le one fun d hd => hH i a b d hd x v hv) m hm)
      rw [nm, coeff_X]
      split_ifs with h <;> simp [h, o.pos.le]
  have low : ∀ f ∈ (P.tower x).level 0, (P.tower x).taylor f ∈ o.bounded := fun f hf => by
    rw [gen.level_zero] at hf
    induction hf using Algebra.adjoin_induction with
    | mem _ h => obtain ⟨i, rfl⟩ := h; exact ⟨_, fun m => hy _ i m m.lt_succ_self⟩
    | algebraMap a => simpa using o.C_mem a
    | add _ _ _ _ a b => simpa using add_mem a b
    | mul _ _ _ _ a b => simpa using mul_mem a b
  have inv : ∃ w ∈ o.bounded, w * (P.δ.map (P.ev x) : Polynomial Qbar) = 1 := by
    let D : Qbar⟦X⟧ := C (P.ev x u) * (P.δ.map (P.ev x) : Polynomial Qbar)
    have co (m : ℕ) : coeff m D = P.ev x (u * P.δ.coeff m) := by
      rw [coeff_C_mul, Polynomial.coeff_coe, Polynomial.coeff_map, map_mul]
    have D0 : constantCoeff D = 1 := by rw [← coeff_zero_eq_constantCoeff_apply, co, hu x hx]
    have e := D.mul_inv_cancel (D0 ▸ one_ne_zero)
    refine ⟨D⁻¹ * C (P.ev x u), mul_mem ⟨1, o.inv D0 (fun m => ?_) e⟩ (o.C_mem _), by rw [mul_assoc, mul_comm]; exact e⟩
    by_cases m0 : m = 0
    · simp [m0, nm, D0]
    rw [nm, co]
    by_cases h : m ∈ P.δ.support
    · refine (mul_le_mul (hδ m h x v hv) (pow_le_of_le_one o.pos.le (by nlinarith [inv_pos.2 B0]) m0)
        (by positivity) B0.le).trans ?_
      rw [mul_comm]; exact ρB.trans_le ε1
    · simp [Polynomial.notMem_support_iff.1 h]
  obtain ⟨M, hM⟩ := bounded_level gen o low inv hf
  have ℓ0 : 0 < v.abs ℓ := v.abs.pos (Nat.cast_ne_zero.2 (NeZero.ne ℓ))
  have le : B⁻¹ ≤ v.abs ℓ := inv_le_of_inv_le₀ ℓ0 (by simpa [Patch.ev] using hℓ x v hv)
  refine ⟨M, fun m => ?_⟩
  rw [← mul_inv_le_iff₀ (Real.exp_pos _), Real.exp_nat_mul, ← inv_pow]
  refine le_trans ?_ (hM m)
  rw [nm, Nat.cast_pow, map_pow]
  gcongr
  calc _ ≤ (B ^ (2 * (n + 1)))⁻¹ := by
        refine inv_anti₀ (by positivity) ?_
        rw [eB, ← Real.exp_nat_mul, Real.exp_le_exp]
        refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_left (cost_radiusTerm_mono P (by omega : k ≤ 2 * k) x v) (by positivity))
        push_cast; ring
    _ = B⁻¹ * B⁻¹ * (B⁻¹ ^ n * B⁻¹ ^ n) := by rw [← inv_pow]; generalize B⁻¹ = ε; ring
    _ ≤ _ := by gcongr

end ShtukaTheory.Abelian
