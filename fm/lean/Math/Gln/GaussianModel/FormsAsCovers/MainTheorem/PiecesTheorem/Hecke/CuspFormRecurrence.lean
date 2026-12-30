import Gln.GaussianModel.FormsAsCovers.MainTheorem.PiecesTheorem.Hecke.Main

set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace FormsAsCovers.Summit.Hecke
open FormsAsCovers.Tests FormsAsCovers.Tests.Global FormsAsCovers.Tests.Cusp Sheaves Filter Fibres NumberField Finset
open FormsAsCovers.Tests.Hecke (Good)
open Grand (Exponent HasField Fld frank)
open Grand.Limit (Divisors units)
open FormsAsCovers.Graph (Pair IsGauss)
open FormsAsCovers.Infinity.True (IsFamily)

theorem mem_after {P} {D : Submodule ℝ (Operator P)} {Φ Θ} : Φ ∈ D.comap (after Θ) ↔ (fun T χ => Φ T (Θ T χ)) ∈ D := .rfl

theorem real_recurrence {M : Type*} [AddCommGroup M] [Module ℝ M] {k : ℕ} {β : Fin k → ℂ} {g : Polynomial ℝ} (A : ℕ → ℂ →ₗ[ℝ] M)
    (h : ∀ m z, ∑ i : Fin (k + 1), A (k - i + m) ((-1) ^ i.1 * RamanujanBound.esym β i * z) = 0) (dvd : ∏ i, (.X - .C (β i)) ∣ g.map Complex.ofRealHom) :
    ∑ e ∈ g.support, g.coeff e • A e 1 = 0 := by
  have e : ∏ i, (.X - .C (β i)) = ∑ j : Fin (k + 1), Polynomial.monomial (k - j) ((-1) ^ j.1 * RamanujanBound.esym β j) := by
    have := Multiset.prod_X_sub_X_eq_sum_esymm (univ.1.map β)
    simp only [Multiset.map_map, Multiset.card_map, card_val, card_univ, Fintype.card_fin, sum_range, esymm_map_val] at this
    exact this.trans (sum_congr rfl fun j _ => by simp [← Polynomial.C_mul_X_pow_eq_monomial, RamanujanBound.esym, mul_assoc])
  have mono (m z) : Polynomial.lsum A (.monomial m z) = A m z := Polynomial.sum_monomial_index z _ (map_zero _)
  trans Polynomial.lsum A (g.map Complex.ofRealHom)
  · conv_rhs => rw [g.as_sum_support]
    simp only [Polynomial.map_sum, map_sum, Polynomial.map_monomial, mono, ← map_smul, Complex.real_smul, mul_one, Complex.ofRealHom_eq_coe]
  obtain ⟨q, eq⟩ := dvd
  rw [eq, q.as_sum_support, mul_sum, map_sum]
  exact sum_eq_zero fun _ _ => by simp only [e, sum_mul, map_sum, Polynomial.monomial_mul_monomial, mono, h]

variable {P : Type} [Divisors P] {d n N : ℕ} [NeZero d] [HasField n] [IsPrincipalIdealRing (𝓞 (Fld n))] [NeZero n] [NeZero N] [IsGauss (Fld n)] {pr : P → Pair n}
  (G : Good n N) (φ : RamanujanBound.Cusp.GA (frank n) (Fld n) → ℂ) (σ : ℝ) (f : ℤ → Lattices n N → ℝ) (g : Polynomial ℝ)

set_option quotPrecheck false
local notation "𝐒" => special pr G.v
local notation "𝐥" => Real.log (Ideal.absNorm G.v.asIdeal)

def IsLadder : Prop := ∃ (x : ℝ) (ρ : ℝ → ℂ) (α : Fin (frank n) → ℂ), RamanujanBound.Statement.HasSatake G.v φ α ∧ LocallyLipschitz ρ ∧ ρ.support ⊆ Metric.closedBall σ (1 / 4) ∧
  (∀ j : ℤ, f j = weight N φ fun s => Real.exp (x * s) * ρ (s + j * 𝐥)) ∧ ∏ i, (.X - .C (Real.exp (((frank n - 1) / 2 - x) * 𝐥) * α i)) ∣ g.map Complex.ofRealHom

variable {G φ σ f g} (h : IsFamily pr) (rank : 2 ≤ frank n) (tame : IsTame N φ)
include h rank tame

theorem IsLadder.mem {D : Submodule ℝ (Operator P)} (l : IsLadder G φ σ f g) (comb : ∀ (j : ℤ) ⦃f⦄, IsShort f (σ - j * 𝐥) → combination pr G f ∈ D)
    (null : ∀ ⦃Φ : Operator P⦄, (∀ᶠ T in theories P d, ∀ ⦃a χ⦄, T.IsTest (T.LiesOn 𝐒) a χ → ∀ M, T.LiesOn 𝐒 M → Φ T χ M = 0) → Φ ∈ D) (j : ℤ) :
    (∑ e ∈ g.support, g.coeff e • fun T => test pr T (f (j + e)) 𝐒) ∈ D := by
  obtain ⟨x, ρ, α, satake, lip, supp, eq, dvd⟩ := l
  let W (j : ℤ) (z : ℂ) : Lattices n N → ℝ := weight N φ fun s => z * Real.exp (x * s) * ρ (s + j * 𝐥)
  have near (j : ℤ) {s} (o : ρ (s + j * 𝐥) ≠ 0) : |s - (σ - j * 𝐥)| ≤ 1 / 4 := by rw [sub_sub_eq_add_sub]; exact supp o
  have short (j : ℤ) (z) : IsShort (W j z) (σ - j * 𝐥) := ⟨tame.isWeight ((contDiff_mul (𝕜 := ℝ) (n := 1)).locallyLipschitz.comp
    ((ContDiff.locallyLipschitz (𝕂 := ℝ) (contDiff_const.mul (Complex.ofRealCLM.contDiff.comp (by fun_prop : ContDiff ℝ 1 fun s => Real.exp (x * s))))).prodMk
      (lip.comp (LocallyLipschitz.id.add (.const _))))) (.of_support_subset_isCompact (isCompact_closedBall (σ - j * 𝐥) (1 / 4)) fun _ o => near j (right_ne_zero_of_mul o)),
    fun o => near j fun z => o (by simp [W, weight, z])⟩
  have lin (j z w) (r s : ℝ) : D.mkQ (test pr · (W j (r • z + s • w)) 𝐒) = r • D.mkQ (test pr · (W j z) 𝐒) + s • D.mkQ (test pr · (W j w) 𝐒) := by
    rw [← map_smul, ← map_smul, ← map_add, show W j (r • z + s • w) = r • W j z + s • W j w by ext; simp [W, weight, -Complex.ofReal_exp]; ring]
    exact (Submodule.Quotient.eq _).2 (null (((isSpecial h rank G.not_mem).linear (short j z) (short j w) r s).mono fun _ k _ _ t M m => sub_eq_zero.2 (k t M m)))
  let A (j : ℤ) : ℂ →ₗ[ℝ] _ := ⟨⟨fun z => D.mkQ (test pr · (W j z) 𝐒), fun z w => by simpa only [one_smul] using lin j z w 1 1⟩,
    fun r z => by simpa only [zero_smul, add_zero, RingHom.id_apply] using lin j z z r 0⟩
  refine (Submodule.Quotient.mk_eq_zero D).1 <| .trans ((map_sum D.mkQ ..).trans (sum_congr rfl fun e _ => ?_)) (real_recurrence (fun e => A (j + e)) (fun m z => ?_) dvd)
  · simp only [map_smul, A, W, eq, LinearMap.coe_mk, AddHom.coe_mk, one_mul]
  refine .trans (sum_congr rfl fun i _ => ?_) ((map_sum D.mkQ ..).symm.trans ((Submodule.Quotient.mk_eq_zero D).2 (comb _ (short (j + (frank n + m)) z))))
  have q : (0 : ℝ) < G.v.asIdeal.absNorm := mod_cast (HeightOneSpectrum.one_lt_absNorm G.v).pos
  have move : hecke G.v i (W (j + (frank n + m)) z) = W (j + ↑(frank n - i + m)) (z * RamanujanBound.heckeValue G.v.asIdeal.absNorm α i * Real.exp (-(x * (i.1 * 𝐥)))) := by
    refine (hecke_weight G.not_mem tame satake _).trans (congrArg _ (funext fun s => ?_))
    rw [mul_sub, sub_eq_add_neg (x * s), Real.exp_add]; push_cast [i.is_le]; ring_nf
  have e : (G.v.asIdeal.absNorm : ℝ) ^ i.1.choose 2 * √G.v.asIdeal.absNorm ^ (i * (frank n - i)) * Real.exp (-(x * (i.1 * 𝐥))) =
      Real.exp (((frank n - 1) / 2 - x) * 𝐥) ^ i.1 := Real.log_injOn_pos (Set.mem_Ioi.2 (by positivity)) (Set.mem_Ioi.2 (by positivity)) (by
    rw [Real.log_mul (by positivity) (by positivity), Real.log_mul (by positivity) (by positivity)]
    simp [Real.log_sqrt q.le, Nat.cast_choose_two, i.is_le]; ring)
  have scale (c : ℂ) : RamanujanBound.esym (c * α ·) i = c ^ i.1 * RamanujanBound.esym α i := by
    rw [RamanujanBound.esym, RamanujanBound.esym, mul_sum]; exact sum_congr rfl fun t m => by simp [prod_mul_distrib, (mem_powersetCard.1 m).2]
  rw [map_smul, move]
  refine .trans (congrArg _ ?_) ((A _).map_smul ..)
  simp only [scale, ← Complex.ofReal_pow, ← e, Good.coeff, RamanujanBound.heckeValue, Complex.real_smul]
  push_cast; ring

set_option maxHeartbeats 800000 in
variable (G) in
theorem exists_recurs {υ : P → ℝ} (unit : υ ∈ units P) (o : ℕ) {A : Set ℝ} (count : A.Countable) :
    ∃ B₀, Exact.IsBase o (fun p => (pr p).det) υ B₀ ∧ ∃ S : Set (Exponent (Graph.base n)), S.Countable ∧ ∀ {d} [NeZero d] {X : Summit.Model P d} {B L},
      Ready X B (fun p => (pr p).det) υ (fun p => (pr p).det.z) L S (equation G).exponentFieldMirror → B₀ ∈ Deg B →
      ∀ σ ∈ A, ∀ ⦃f g Θ⦄, IsLadder G φ σ f g → IsProduct X 𝐒 Θ → ∀ j : ℤ,
        (fun T χ => (∑ e ∈ g.support, g.coeff e • fun T => test pr T (f (j + e)) 𝐒 : Operator P) T (Θ T χ)) ∈ dead X B 𝐒 (υ :: L) := by
  obtain ⟨B₀, base, S, count, k⟩ := exists_hecke_combination_vanishing G h rank unit o (count.image2 Set.countable_univ fun σ (j : ℤ) => σ - j * 𝐥)
  refine ⟨B₀, base, S, count, fun {d _ X B L} ready mB σ m f g Θ l p j => mem_after.1 ?_⟩
  refine l.mem (d := d) h rank tame (fun j _ w => mem_after.2 (k ready mB _ ⟨σ, m, j, trivial, rfl⟩ w p)) (fun Φ z => mem_after.2 ?_) j
  obtain ⟨_, _, _, -, p⟩ := p
  refine mem_vanishing_of_approx (Ψ := fun _ : Unit => 0) ready.points (fun _ => zero_mem _) ?_
  filter_upwards [p, polars_true X z] with H ⟨⟨_, t⟩, _⟩ z ε e
  exact ⟨(), fun Y => isTest_congr (isTest_zero e.le) fun M m => (sub_zero _).trans (z Y (t Y) M m)⟩

end FormsAsCovers.Summit.Hecke
