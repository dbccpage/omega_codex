import Gln.Motives.AbelianVarieties.Shtukas.Abelian.Curves.Transport.TwoIntegralModels
import Gln.Motives.AbelianVarieties.Shtukas.Abelian.Curves.Transport.IntegralModel
import Gln.Motives.AbelianVarieties.Shtukas.Abelian.Curves.Transport.Descent
import Gln.Motives.AbelianVarieties.Shtukas.Abelian.Basic

noncomputable section
namespace ShtukaTheory.Abelian
open Polynomial Theta Matrix Filter

variable {ℓ : ℕ} [Fact ℓ.Prime] {g r d n : ℕ}

namespace Transport
variable {T T' : Tower ℓ g r} {δ δ' : Qbar[X]} {v : AbsoluteValue Qbar ℝ}

theorem isUnit_of_abs (u : IsNonarchimedean v) {a : integers v} (h : 1 ≤ v a) : IsUnit a :=
  .of_mul_eq_one ⟨a.1⁻¹, (mem_integers u).2 (by simpa using inv_le_one_of_one_le₀ h)⟩
    (Subtype.ext (mul_inv_cancel₀ (v.pos_iff.1 (one_pos.trans_le h))))

theorem rank_one (u : IsNonarchimedean v) {ϖ : integers v} (ne : ϖ.1 ≠ 0) (a : integers v) : IsUnit a ∨ ∃ n, ϖ ∣ a ^ n :=
  (le_or_gt 1 (v a)).imp (isUnit_of_abs u) fun h => (exists_pow_lt_of_lt_one (v.pos ne) h).imp fun n h =>
    ⟨⟨a.1 ^ n / ϖ, (mem_integers u).2 (by simpa using div_le_one_of_le₀ h.le (v.nonneg _))⟩,
      Subtype.ext (mul_div_cancel₀ _ ne).symm⟩

theorem carry {t t'} (H : Good d n T δ v t) (H' : Good d n T' δ' v t') {q : (integers v)[X]}
    (hq : q.map (algebraMap _ _) = δ') (monic : q.Monic) (unit : IsUnit (q.coeff 0)) {ϖ : integers v} (ne : ϖ.1 ≠ 0)
    (φ : T'.model v n →ₐ[integers v] T.model v n ⧸ Ideal.span {algebraMap _ (T.model v n) ϖ})
    (ht : φ t' = Ideal.Quotient.mk _ t) {G : Germs (Tors ℓ (HomologyBasisIndex g) n)} (F : T.Frame d G) {f' : T'.A} (mem : f' ∈ T'.level n) :
    ∃ (M : ℝ) (K : ℕ), ∀ j, ∃ P : _ → Qbar[X], (∀ i, (P i).natDegree ≤ 2 * j * q.natDegree + K ∧ ∀ m, v ((P i).coeff m) ≤ M) ∧
      ∀ a a', (∀ u' u, φ u' = Ideal.Quotient.mk _ u → v (T.value a u - T'.value a' u') ≤ v ϖ) → ∀ m,
        v ((G.taylor (.id _) P (fun k => PadicInt.toZModPow n (a k)) -
          (δ' ^ (2 * j) : Qbar[X]) * T'.taylor (T'.deck a' f')).coeff m) ≤ M * v ϖ ^ j := by
  obtain ⟨B⟩ := H.poles
  obtain ⟨B'⟩ := H'.poles
  obtain ⟨E, hE⟩ := H'.derivation hq
  obtain ⟨M, hM⟩ := H.bounded F
  obtain ⟨c, c0, int⟩ := H'.red.span f' mem
  choose K hK using fun i => exists_ord (B'.b i ⟨_, int⟩)
  refine ⟨v c⁻¹ * max M 1, B.k + Finset.univ.sup K, fun j => ?_⟩
  have := H'.red.smooth
  obtain ⟨f, ord, same⟩ := transport B B' E hE (hE ▸ H'.unramified E) monic unit (rank_one H.ultra ne) φ ht
    (Nat.le_add_right B.k (Finset.univ.sup K)) (fun i => (hK i).mono (le_add_left (Finset.le_sup (Finset.mem_univ i)))) j
  obtain ⟨P, sum, bound⟩ := hM f
  have deg := (F.pole P _).1 (sum ▸ H.poleLE B ord)
  refine ⟨fun i => C c⁻¹ * P i, fun i => ⟨(natDegree_C_mul_le _ _).trans (natDegree_le_iff_coeff_eq_zero.2 fun m h => ?_),
    fun m => ?_⟩, fun a a' near m => ?_⟩
  · by_contra z
    have := deg i m z
    omega
  · rw [coeff_C_mul, map_mul]
    exact mul_le_mul_of_nonneg_left (le_max_of_le_left (bound i m)) (v.nonneg _)
  obtain ⟨e, et, he⟩ := H.expansion a
  obtain ⟨e', et', he'⟩ := H'.expansion a'
  obtain ⟨w, hw⟩ := same e e' et et' (fun u' u h =>
    ⟨⟨(T.value a u - T'.value a' u') / ϖ, (mem_integers H.ultra).2 (by simpa using div_le_one_of_le₀ (near u' u h) (v.nonneg _))⟩,
      Subtype.ext <| by
        simp only [← PowerSeries.coeff_zero_eq_constantCoeff_apply, AddSubgroupClass.coe_sub, he, he', MulMemClass.coe_mul,
          mul_div_cancel₀ _ ne, Tower.value]⟩) m
  replace hw := congrArg Subtype.val hw
  rw [map_sub, AddSubgroupClass.coe_sub, he, he', ← map_pow, MulMemClass.coe_mul, H'.val_aeval, Polynomial.map_pow, hq,
    map_mul, map_mul, H'.gen.deck_aeval, H'.gen.taylor_aeval, Subtype.coe_mk, map_smul (T'.deck a'), map_smul T'.taylor,
    mul_smul_comm, PowerSeries.coeff_smul, smul_eq_mul] at hw
  have : G.taylor (.id _) (fun i => C c⁻¹ * P i) (fun k => PadicInt.toZModPow n (a k)) = .C c⁻¹ * T.taylor (T.deck a f) := by
    simp [← sum, Germs.taylor, F.eq, H.gen.deck_aeval, H.gen.taylor_aeval, Finset.mul_sum, mul_assoc]
  rw [this, map_sub, PowerSeries.coeff_C_mul, eq_add_of_sub_eq hw, mul_add, inv_mul_cancel_left₀ c0, add_sub_cancel_right,
    map_mul, mul_assoc, MulMemClass.coe_mul, map_mul, SubmonoidClass.coe_pow, map_pow, mul_comm (v ϖ ^ j)]
  gcongr
  exact le_max_of_le_right ((mem_integers H.ultra).1 w.2)

theorem eventually_aeval {ι : Type} (q : MvPolynomial ι ℚ) : ∀ᶠ p : ℕ in atTop, ∀ v : AlgebraicPrime, v.p = p →
    IsNonarchimedean v.abs → ∀ x : ι → Qbar, (∀ i, v.abs (x i) ≤ 1) → MvPolynomial.aeval x q ∈ integers v.abs := by
  induction q using MvPolynomial.induction_on with
  | C a => exact (eventually_integral a).mono fun p h v e u x _ => (mem_integers u).2 (by simpa using h v e)
  | add q q' a b => filter_upwards [a, b] with p a b v e u x h; rw [map_add]; exact add_mem (a v e u x h) (b v e u x h)
  | mul_X q i a =>
    filter_upwards [a] with p a v e u x h
    rw [map_mul, MvPolynomial.aeval_X]
    exact mul_mem (a v e u x h) ((mem_integers u).2 (h i))

theorem exists_modulus {ι : Type} [Finite ι] {p : ℕ} (hv : IsPrimeOver p v) {ε : ℝ} (pos : 0 < ε) {z : ι → Qbar}
    (h : ∀ i, v (z i) ≤ ε) : ∃ ϖ ≠ 0, v ϖ ≤ ε ∧ ∀ i, v (z i) ≤ v ϖ := by
  obtain ⟨k, hk⟩ := exists_pow_lt_of_lt_one pos (hv.apply_eq.trans_lt (inv_lt_one_of_one_lt₀ (mod_cast hv.prime.one_lt)))
  obtain ⟨i, max⟩ := Finite.exists_max fun i : Option ι => v (i.elim (p ^ k) z)
  refine ⟨_, v.pos_iff.1 ((v.pos (pow_ne_zero k (Nat.cast_ne_zero.2 hv.prime.ne_zero))).trans_le (max none)), ?_,
    fun i => max (some i)⟩
  cases i
  exacts [(map_pow ..).trans_le hk.le, h _]

theorem exists_lift_tors (a : Tors ℓ (HomologyBasisIndex g) n) : ∃ b : HomologyBasisIndex g → ℤ_[ℓ], (fun k => PadicInt.toZModPow n (b k)) = a :=
  ⟨fun k => (a k).val, by simp⟩

end Transport

namespace Patch
open Transport
variable {X : Family ℓ g} (P : Patch X)

def TransportsLarge : Prop := ∃ C₀ : ℕ, ∀ C ≥ (C₀ : ℝ), ∀ x x' (v : AlgebraicPrime) n (G G' : Germs (Tors ℓ (HomologyBasisIndex g) n)) (δ : ℝ),
  C₀ ≤ v.p → 0 < δ → P.Good v.p v.abs x → P.Good v.p v.abs x' → (∀ i, v.abs (x i - x' i) ≤ Real.exp (-δ)) →
  (P.tower x).Frame P.d G → (P.tower x').Frame P.d G' → G'.Transport G v (padicMatrixToZModPow n (X.red v.abs x' x)).mulVec C δ

variable {P} in
theorem Standard.transports (S : P.Standard) (B : X.Basic) : P.TransportsLarge := by
  obtain ⟨w, hw⟩ := S.unit
  obtain ⟨p₂, large⟩ := eventually_atTop.1 <| (eventually_aeval w).and <|
    (eventually_all_finset P.δ.support).2 fun m _ => eventually_aeval (P.δ.coeff m)
  refine ⟨p₂ + (2 * P.δ.natDegree + 1), fun C hC x x' v n G G' δ big pos hx hx' close F F' => ?_⟩
  have u := hx.prime.ultra
  have lt : Real.exp (-δ) < 1 := by simpa
  obtain ⟨intw, int⟩ := large v.p (by omega)
  obtain ⟨q, hq, deg, monic⟩ := lifts_and_natDegree_eq_and_monic (f := algebraMap (integers v.abs) Qbar)
    ((lifts_iff_coeff_lifts _).2 fun m => by
      rw [coeff_map]
      by_cases z : P.δ.coeff m = 0
      · exact ⟨0, by simp [z]⟩
      · exact ⟨⟨_, int m (mem_support_iff.2 z) v rfl u _ hx'.integral⟩, rfl⟩) (S.monic.map (P.ev x'))
  have unit : IsUnit (q.coeff 0) := .of_mul_eq_one_right ⟨_, intw v rfl u _ hx'.integral⟩ <| Subtype.ext <| by
    have := hw x' hx'.mem
    rwa [map_mul, ← coeff_map, ← hq, coeff_map] at this
  obtain ⟨ϖ, ne, small, le⟩ := exists_modulus hx.prime (Real.exp_pos _) close
  obtain ⟨φ, hφ⟩ := S.congruent n ⟨ϖ, (mem_integers u).2 (small.trans lt.le)⟩ hx hx' (small.trans_lt lt) le
  obtain ⟨t, H⟩ := exists_good u (S.generic hx.mem) (S.reduces n hx)
  obtain ⟨t', H'⟩ := exists_good u (S.generic hx'.mem) (S.reduces n hx')
  choose M K Q bound same using fun i => carry H H' hq monic unit (by exact ne) φ ((hφ t' t).1 H'.val H.val) F (F'.mem i)
  obtain ⟨M₀, hM⟩ := Finite.exists_le M
  obtain ⟨K₁, fin₁, mem₁⟩ := G.field
  obtain ⟨K₂, fin₂, mem₂⟩ := G'.field
  obtain ⟨K₃, fin₃, mem₃⟩ := (H'.gen.defined (aeval (P.tower x').t (P.δ.map (P.ev x')))).1
  rw [H'.gen.taylor_aeval] at mem₃
  let L := K₁ ⊔ K₂ ⊔ K₃
  have mul {a b : PowerSeries Qbar} (ha : ∀ m, a.coeff m ∈ L) (hb : ∀ m, b.coeff m ∈ L) (m : ℕ) : (a * b).coeff m ∈ L :=
    PowerSeries.coeff_mul m a b ▸ sum_mem fun _ _ => mul_mem (ha _) (hb _)
  have pow (j : ℕ) : ∀ m, ((P.δ.map (P.ev x') ^ j : Qbar[X]) : PowerSeries Qbar).coeff m ∈ L := by
    rw [Polynomial.coe_pow]
    induction j with
    | zero => intro m; rw [pow_zero, PowerSeries.coeff_one]; split_ifs <;> simp
    | succ j ih => rw [pow_succ]; exact mul ih fun m => le_sup_right (b := K₃) (mem₃ m)
  refine ⟨L, max M₀ 1 + 1, inferInstance, (eventually_all.2 fun i => eventually_ge_atTop (K i)).mono fun j hj =>
    ⟨fun _ => (P.δ.map (P.ev x') ^ (2 * j) : Qbar[X]), fun _ => ?_, fun i => ?_⟩⟩
  · simp only [pow, true_and]
    simp only [← hq, ← Polynomial.map_pow, coeff_coe, coeff_map]
    have one (a : integers v.abs) : v.abs (algebraMap _ Qbar a) ≤ 1 := (mem_integers u).1 a.2
    refine ⟨le_antisymm (one _) ?_, fun _ => one _⟩
    obtain ⟨b, hb⟩ := (show IsUnit ((q ^ (2 * j)).coeff 0) from map_pow constantCoeff q _ ▸ unit.pow _).exists_right_inv
    have := congr(v.abs (algebraMap _ Qbar $hb))
    rw [map_mul, map_mul, map_one, map_one] at this
    exact this.ge.trans (mul_le_of_le_one_right (v.abs.nonneg _) (one b))
  refine (descend (K := L) u G (fun i a m => le_sup_left (b := K₃) (le_sup_left (b := K₂) (mem₁ i a m))) (fun l => ?_) _
    (fun a => mul (pow (2 * j)) fun m => le_sup_left (b := K₃) (le_sup_right (a := K₁) (mem₂ i a m)))
    (lt_max_of_lt_right one_pos) (Real.exp_pos _)
    (fun l => ⟨(bound i j l).1, fun m => le_max_of_le_left (((bound i j l).2 m).trans (hM i))⟩) fun a m => ?_).imp
    fun R h => ⟨fun l => ⟨?_, (h.1 l).2⟩, h.2⟩
  · obtain ⟨c, c0, int⟩ := H.red.span _ (F.mem l)
    refine ⟨1 / v.abs c, by positivity, fun a m => ?_⟩
    obtain ⟨a, rfl⟩ := exists_lift_tors a
    rw [F.eq, le_div_iff₀' (v.abs.pos c0)]
    simpa using ((Tower.mem_model u).1 (H.red.deck_mem a _ int)).2 m
  · obtain ⟨a, rfl⟩ := exists_lift_tors a
    have e : padicMatrixToZModPow n (X.red v.abs x' x) *ᵥ (fun k => PadicInt.toZModPow n (a k)) =
        fun k => PadicInt.toZModPow n ((X.red v.abs x' x *ᵥ a) k) := funext fun k => (RingHom.map_mulVec _ _ _ k).symm
    rw [e, F'.eq]
    refine (same i j _ a (fun f' f h => ?_) m).trans ?_
    · have := (hφ f' f).2 h (X.red v.abs x' x *ᵥ a)
      rwa [mulVec_mulVec, B.red_mul_red hx.prime (S.large.trans hx.large) hx'.mem.1 hx.mem.1
        (.symm u fun i => ⟨hx.integral (some i), (close i).trans_lt lt⟩), one_mulVec] at this
    · rw [show -(δ * j) = j * -δ by ring, Real.exp_nat_mul]
      exact mul_le_mul (le_max_of_le_left (hM i)) (pow_le_pow_left₀ (v.abs.nonneg _) small j) (by positivity) (by positivity)
  · refine le_trans ?_ (mul_le_mul_of_nonneg_right hC j.cast_nonneg)
    have := (h.1 l).1
    rw [deg, S.monic.natDegree_map] at this
    norm_cast
    nlinarith [hj i, Nat.zero_le (p₂ * j)]

end Patch
end ShtukaTheory.Abelian
