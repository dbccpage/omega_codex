import Gln.PCurvature.GrothendieckKatz.Line.NewtonPolygon
import Gln.PCurvature.GrothendieckKatz.Line.Laurent

noncomputable section

open Polynomial
open scoped PowerSeries RatFunc
open scoped Matrix

namespace GrothendieckKatz

namespace Fuchs

section Ring

variable {R S : Type} [CommRing R] [CommRing S] (φ : R →+* S)

theorem companion_map {ν : ℕ} (c : Fin (ν + 1) → R) :
    companion (fun j => φ (c j)) = (companion c).map φ := by
  ext i j
  simp only [companion, Matrix.map_apply, Matrix.of_apply, apply_ite φ, map_one, map_zero]

theorem iterMatrix_map {ι : Type} [Fintype ι] [DecidableEq ι] {D : R → R} {D' : S → S}
    (h : ∀ f, D' (φ f) = φ (D f)) (A : Matrix ι ι R) (m : ℕ) :
    iterMatrix D' (A.map φ) m = (iterMatrix D A m).map φ := by
  induction m with
  | zero => simp [iterMatrix]
  | succ m ih =>
    ext i j
    simp [iterMatrix, ih, h, Matrix.mul_apply]

end Ring

variable {k : Type} [Field k]

def orderAtZero (f : RatFunc k) : ℤ :=
  (algebraMap (RatFunc k) (LaurentSeries k) f).order

theorem orderAtZero_mul {f g : RatFunc k} (hf : f ≠ 0) (hg : g ≠ 0) :
    orderAtZero (f * g) = orderAtZero f + orderAtZero g := by
  rw [orderAtZero, map_mul]
  exact HahnSeries.order_mul ((_root_.map_ne_zero _).2 hf) ((_root_.map_ne_zero _).2 hg)

theorem orderAtZero_polynomial {q : k[X]} (hq : q ≠ 0) :
    orderAtZero (algebraMap k[X] (RatFunc k) q) = q.natTrailingDegree := by
  have hne : (HahnSeries.ofPowerSeries ℤ k q).coeff q.natTrailingDegree ≠ 0 := by
    rwa [LaurentSeries.coeff_coe_powerSeries, coeff_coe, coeff_natTrailingDegree_ne_zero]
  refine (congrArg HahnSeries.order (RatFunc.coe_coe q)).symm.trans ?_
  refine (HahnSeries.order_le_of_coeff_ne_zero hne).antisymm ?_
  refine (HahnSeries.le_order_iff_forall (HahnSeries.ne_zero_of_coeff_ne_zero hne)).2 fun m hm => ?_
  rw [PowerSeries.coeff_coe, coeff_coe]
  split_ifs
  exacts [rfl, coeff_eq_zero_of_lt_natTrailingDegree (by omega)]

theorem orderAtZero_map (σ : RatFunc k →ₐ[k] RatFunc k) {f : RatFunc k} (hf : f ≠ 0) :
    orderAtZero (σ f) =
      orderAtZero (σ (algebraMap _ _ f.num)) - orderAtZero (σ (algebraMap _ _ f.denom)) := by
  have hd := RatFunc.algebraMap_ne_zero f.denom_ne_zero
  rw [(div_eq_iff hd).1 f.num_div_denom, map_mul,
    orderAtZero_mul ((_root_.map_ne_zero σ).2 hf) ((_root_.map_ne_zero σ).2 hd),
    add_sub_cancel_right]

theorem orderAtZero_laurent (a : k) {f : RatFunc k} (hf : f ≠ 0) :
    orderAtZero (RatFunc.laurent a f) = f.num.rootMultiplicity a - f.denom.rootMultiplicity a := by
  have key (q : k[X]) (hq : q ≠ 0) :
      orderAtZero (RatFunc.laurent a (algebraMap _ _ q)) = q.rootMultiplicity a := by
    rw [RatFunc.laurent_algebraMap, orderAtZero_polynomial (by rwa [Ne, taylor_eq_zero]),
      rootMultiplicity_eq_natTrailingDegree, taylor_apply]
  rw [orderAtZero_map _ hf, key _ (RatFunc.num_ne_zero hf), key _ f.denom_ne_zero]

theorem aeval_inv_X_injective : Function.Injective (aeval (R := k) (RatFunc.X : RatFunc k)⁻¹) :=
  transcendental_iff_injective.1 fun h => RatFunc.transcendental_X (IsAlgebraic.inv_iff.1 h)

def inversion : RatFunc k →ₐ[k] RatFunc k :=
  IsFractionRing.liftAlgHom (aeval_inv_X_injective (k := k))

theorem inversion_algebraMap (q : k[X]) :
    inversion (algebraMap k[X] (RatFunc k) q) = aeval (RatFunc.X : RatFunc k)⁻¹ q := by
  rw [inversion, IsFractionRing.liftAlgHom_apply]
  exact IsFractionRing.lift_algebraMap _ q

theorem inversion_X : inversion (RatFunc.X : RatFunc k) = RatFunc.X⁻¹ :=
  (inversion_algebraMap (X : k[X])).trans (aeval_X _)

theorem inversion_mul_X_pow (q : k[X]) :
    inversion (algebraMap k[X] (RatFunc k) q) * algebraMap k[X] _ (X ^ q.natDegree) =
      algebraMap k[X] _ q.reverse := by
  have := invertibleOfNonzero (inv_ne_zero (RatFunc.X_ne_zero (K := k)))
  rw [inversion_algebraMap, aeval_def, ← eval₂_reverse_mul_pow, invOf_eq_inv, inv_inv, ← aeval_def,
    RatFunc.aeval_X_left_eq_algebraMap, map_pow, RatFunc.algebraMap_X, inv_pow,
    inv_mul_cancel_right₀ (pow_ne_zero _ RatFunc.X_ne_zero)]

theorem orderAtZero_inversion {f : RatFunc k} (hf : f ≠ 0) :
    orderAtZero (inversion f) = -f.intDegree := by
  have key (q : k[X]) (hq : q ≠ 0) :
      orderAtZero (inversion (algebraMap k[X] (RatFunc k) q)) = -q.natDegree := by
    have hX : (X : k[X]) ^ q.natDegree ≠ 0 := pow_ne_zero _ X_ne_zero
    have e := orderAtZero_mul ((_root_.map_ne_zero inversion).2 (RatFunc.algebraMap_ne_zero hq))
      (RatFunc.algebraMap_ne_zero hX)
    rw [inversion_mul_X_pow, orderAtZero_polynomial hX, natTrailingDegree_X_pow,
      orderAtZero_polynomial (mt reverse_eq_zero.1 hq), natTrailingDegree_reverse] at e
    omega
  rw [orderAtZero_map _ hf, key _ (RatFunc.num_ne_zero hf), key _ f.denom_ne_zero,
    RatFunc.intDegree]
  ring

theorem exists_fg_coeff_of_zeroModP {L ι : Type} [Field L] [Fintype ι] (σ : L →+* RatFunc k)
    {u : ι → ℕ → L} (h : ∀ i, ZeroModP (u i)) :
    ∃ (R : Subalgebra ℤ k) (p₀ : ℕ), R.FG ∧ ∀ p ≥ p₀, p.Prime → ∀ i m, ∃ r ∈ R,
      (algebraMap (RatFunc k) (LaurentSeries k) (σ (u i p))).coeff m = p * r := by
  choose B n hB h using h
  have hsup : (Finset.univ.sup B).FG :=
    Finset.sup_induction Subalgebra.fg_bot (fun _ h₁ _ h₂ => h₁.sup h₂) fun i _ => hB i
  let τ : L →ₐ[ℤ] RatFunc k := ⟨σ, fun z => by simp⟩
  obtain ⟨R, hR, hcoeff⟩ := exists_fg_coeff (hsup.map τ)
  refine ⟨R, Finset.univ.sup n, hR, fun p hle hp i m => ?_⟩
  obtain ⟨r, hr, e⟩ := h i p ((Finset.le_sup (Finset.mem_univ i)).trans hle) hp
  refine ⟨_, hcoeff (σ r) ⟨r, Finset.le_sup (f := B) (Finset.mem_univ i) hr, rfl⟩ m, ?_⟩
  rw [e, ← nsmul_eq_mul, map_nsmul, map_nsmul, HahnSeries.coeff_nsmul, Pi.smul_apply, nsmul_eq_mul]

section Derivation

variable {D : Derivation k (RatFunc k) (RatFunc k)}
  (hD : ∀ f : k[X], D (algebraMap _ _ f) = algebraMap _ _ (derivative f))
include hD

theorem derivation_X : D RatFunc.X = 1 := by
  rw [← RatFunc.algebraMap_X, hD, derivative_X, map_one]

theorem derivation_map (σ : RatFunc k →ₐ[k] RatFunc k) (f : RatFunc k) :
    D (σ f) = D (σ RatFunc.X) * σ (D f) := by
  have key (q : k[X]) : D (σ (algebraMap _ _ q)) = σ (D (algebraMap _ _ q)) * D (σ RatFunc.X) := by
    rw [hD, ← RatFunc.aeval_X_left_eq_algebraMap, ← RatFunc.aeval_X_left_eq_algebraMap,
      ← aeval_algHom_apply σ, ← aeval_algHom_apply σ]
    exact D.map_aeval _ _
  induction f using RatFunc.induction_on with | _ p q _
  simp only [map_div₀, Derivation.leibniz_div, smul_eq_mul, map_mul, map_sub, map_pow, map_inv₀,
    key]
  ring

variable [CharZero k] [IsAlgClosed k] {ν : ℕ} {c : Fin (ν + 1) → RatFunc k}
  (h : ∀ j, ZeroModP fun p => iterMatrix D (companion c) p j 0)
include h

theorem le_orderAtZero (σ : RatFunc k →ₐ[k] RatFunc k) (s : ℤ) (u : k)
    (hσ : HahnSeries.single (s + 1) u * algebraMap _ (LaurentSeries k) (D (σ RatFunc.X)) = 1)
    {j : Fin (ν + 1)} (hj : c j ≠ 0) : s * ((ν : ℤ) + 1 - (j : ℕ)) ≤ orderAtZero (σ (c j)) := by
  let φ := (algebraMap (RatFunc k) (LaurentSeries k)).comp σ.toRingHom
  let D' (f : LaurentSeries k) : LaurentSeries k :=
    HahnSeries.single (s + 1) u * LaurentSeries.derivative k f
  have hφ (f : RatFunc k) : D' (φ f) = φ (D f) := by
    change _ * LaurentSeries.derivative k (algebraMap _ (LaurentSeries k) (σ f)) = _
    rw [laurent_derivative_ratFunc hD, derivation_map hD σ f, map_mul, ← mul_assoc, hσ]
    exact one_mul _
  have hD' (f : LaurentSeries k) (m : ℤ) (hf : f.coeff m = 0) : (D' f).coeff (m + s) = 0 := by
    rw [show m + s = m - 1 + (s + 1) by ring]
    exact HahnSeries.coeff_single_mul_add.trans (by simp [hf])
  refine (HahnSeries.le_order_iff_forall ((_root_.map_ne_zero φ).2 hj)).2 fun m hm =>
    coeff_eq_zero_of_zero_curvature D' s hD' (fun j => φ (c j)) ?_ j hm
  simp only [companion_map, iterMatrix_map φ hφ]
  exact exists_fg_coeff_of_zeroModP σ.toRingHom h

theorem rootMultiplicity_denom_le {j : Fin (ν + 1)} (hj : c j ≠ 0) (a : k) :
    (c j).denom.rootMultiplicity a ≤ ν + 1 - j := by
  have hX : D (RatFunc.laurent a RatFunc.X) = 1 := by
    rw [← RatFunc.algebraMap_X, RatFunc.laurent_algebraMap, hD, taylor_X, derivative_X_add_C,
      map_one]
  have hle := le_orderAtZero hD h (RatFunc.laurent a) (-1) 1 (by rw [hX]; simp) hj
  rw [orderAtZero_laurent a hj] at hle
  have hroot := aeval_ne_zero_of_isCoprime (c j).isCoprime_num_denom a
  rw [coe_aeval_eq_eval] at hroot
  have : (c j).num.rootMultiplicity a = 0 ∨ (c j).denom.rootMultiplicity a = 0 :=
    hroot.imp rootMultiplicity_eq_zero rootMultiplicity_eq_zero
  omega

theorem intDegree_le {j : Fin (ν + 1)} (hj : c j ≠ 0) : (c j).intDegree ≤ -(ν + 1 - j : ℕ) := by
  have hX : D (inversion RatFunc.X) = -RatFunc.X⁻¹ ^ 2 := by
    rw [inversion_X, Derivation.leibniz_inv, derivation_X hD]
    exact mul_one _
  have hle := le_orderAtZero hD h inversion 1 (-1)
    (by simp [hX, HahnSeries.single_mul_single]) hj
  rw [orderAtZero_inversion hj] at hle
  omega

end Derivation

theorem dvd_prod_X_sub_C_pow [IsAlgClosed k] {q : k[X]} (hq : q ≠ 0) {S : Finset k} {n : ℕ}
    (hS : ∀ a ∈ q.roots, a ∈ S) (hn : ∀ a, q.rootMultiplicity a ≤ n) :
    q ∣ (∏ a ∈ S, (X - C a)) ^ n := by
  classical
  refine (IsAlgClosed.splits q).dvd_of_roots_le_roots hq (Multiset.le_iff_count.2 fun a => ?_)
  by_cases ha : a ∈ q.roots
  · rw [roots_pow, roots_prod_X_sub_C, Multiset.count_nsmul,
      Multiset.count_eq_one_of_mem S.nodup (hS a ha), mul_one, count_roots]
    exact hn a
  · exact (Multiset.count_eq_zero.2 ha).trans_le (Nat.zero_le _)

theorem exists_numerator {f : RatFunc k} (hf : f ≠ 0) {Q : k[X]} (hQ : Q ≠ 0) {n : ℕ}
    (hdvd : f.denom ∣ Q ^ n) (hdeg : f.intDegree ≤ -n) : ∃ b : k[X],
    b.natDegree ≤ n * (Q.natDegree - 1) ∧ algebraMap _ _ Q ^ n * f = algebraMap _ _ b := by
  have hpow := RatFunc.algebraMap_ne_zero (pow_ne_zero n hQ)
  obtain ⟨b, hb⟩ := (RatFunc.denom_dvd (pow_ne_zero n hQ)).1 hdvd
  rw [eq_div_iff hpow] at hb
  refine ⟨b, ?_, by rw [← hb, map_pow, mul_comm]⟩
  have e := RatFunc.intDegree_mul hf hpow
  rw [hb, RatFunc.intDegree_polynomial, RatFunc.intDegree_polynomial, natDegree_pow] at e
  rw [Nat.mul_sub_one]
  omega

end Fuchs

theorem exists_fuchsian_coefficients {k : Type} [Field k] [CharZero k] [IsAlgClosed k] {ν : ℕ}
    {D : Derivation k (RatFunc k) (RatFunc k)}
    (hD : ∀ f : k[X], D (algebraMap _ _ f) = algebraMap _ _ (derivative f))
    (c : Fin (ν + 1) → RatFunc k) (h : ∀ j, ZeroModP fun p => iterMatrix D (companion c) p j 0) :
    ∃ (Q : k[X]) (b : Fin (ν + 1) → k[X]), Q.Monic ∧ Q.Separable ∧ 0 < Q.natDegree ∧ ∀ j,
      (b j).natDegree ≤ (ν + 1 - j) * (Q.natDegree - 1) ∧
      algebraMap _ _ Q ^ (ν + 1 - j) * c j = algebraMap _ _ (b j) := by
  classical
  let S : Finset k := insert 0 (Finset.univ.biUnion fun j => (c j).denom.roots.toFinset)
  let Q : k[X] := ∏ a ∈ S, (X - C a)
  have hQ : Q.Monic := monic_prod_X_sub_C _ S
  have key (j : Fin (ν + 1)) : ∃ b : k[X], b.natDegree ≤ (ν + 1 - j) * (Q.natDegree - 1) ∧
      algebraMap _ _ Q ^ (ν + 1 - j) * c j = algebraMap _ _ b := by
    by_cases hj : c j = 0
    · exact ⟨0, by simp [hj]⟩
    have hS (a : k) (ha : a ∈ (c j).denom.roots) : a ∈ S := Finset.mem_insert_of_mem
      (Finset.mem_biUnion.2 ⟨j, Finset.mem_univ j, Multiset.mem_toFinset.2 ha⟩)
    exact Fuchs.exists_numerator hj hQ.ne_zero
      (Fuchs.dvd_prod_X_sub_C_pow (c j).denom_ne_zero hS (Fuchs.rootMultiplicity_denom_le hD h hj))
      (Fuchs.intDegree_le hD h hj)
  choose b hb using key
  refine ⟨Q, b, hQ, separable_prod_X_sub_C_iff'.2 fun _ _ _ _ e => e, ?_, hb⟩
  exact (Finset.insert_nonempty _ _).card_pos.trans_eq
    (natDegree_finsetProd_X_sub_C_eq_card S fun a => a).symm

end GrothendieckKatz
