import Gln.GaussianModel.RankTwo.Automorphic.FourthMoment.LargeSieve.GaussSums
import Gln.GaussianModel.RankTwo.Automorphic.CharacterFamilies.Kernel

noncomputable section
namespace Automorphic.Fourth.Large
open NumberField Finset Module GaussianFoundations.Statement.Hecke
open Real (exp log)
open scoped Classical Real
variable {F ι J κ : Type} [Field F] [NumberField F] {𝔞 : Ideal (𝓞 F)}

variable (F) in
def root (X : ℝ) : ℝ := exp (log X / finrank ℚ F)

variable (F) in
theorem exists_generators : ∃ D C, ∀ 𝔫 ≠ ⊥, ∃ 𝔞 ∈ ideals F D, ∃ ν, 𝔞 * 𝔫 = .span {ν} ∧ ν ∈ Family.box F C (log 𝔫.absNorm / finrank ℚ F) := by
  obtain ⟨D, h⟩ := Family.exists_small_partner F
  obtain ⟨C, k⟩ := Family.exists_generator F D
  refine ⟨D, C, fun 𝔫 n => ?_⟩
  obtain ⟨𝔞, le, μ, z, e⟩ := h 𝔫 n
  have a := (ne_bot_of_mul e z).1
  obtain ⟨ν, m, k⟩ := k (log 𝔫.absNorm / finrank ℚ F) μ z <| by
    rw [mul_div_cancel₀ _ (mod_cast finrank_pos.ne'), ← e, map_mul, Nat.cast_mul, Real.log_mul (absNorm_pos a).ne' (absNorm_pos n).ne',
      add_sub_cancel_right, abs_of_nonneg (by positivity)]
    exact (Real.log_le_self (by positivity)).trans (mod_cast le)
  exact ⟨𝔞, mem_ideals.2 ⟨a, mod_cast le⟩, ν, e.trans k, m⟩

theorem le_root {𝔫 X C ν} (m : 𝔫 ∈ ideals F X) (h : ν ∈ Family.box F C (log 𝔫.absNorm / finrank ℚ F)) (w : InfinitePlace F) : w ν ≤ exp C * root F X := by
  grw [Family.mem_ball.1 (mem_filter.1 h).1 w, Real.log_le_log (absNorm_pos (mem_ideals.1 m).1) (mem_ideals.1 m).2, Real.exp_add, root]

theorem exists_coord_le (n : 𝔞 ≠ ⊥) (ℓ : 𝔞 →ₗ[ℤ] ℤ) : ∃ C, ∀ (x : 𝔞) R, (∀ w : InfinitePlace F, w x.1 ≤ R) → |(ℓ x : ℝ)| ≤ C * R := by
  let f : 𝓞 F →+ 𝔞 := .mk' (fun x => x • ⟨_, 𝔞.absNorm_mem⟩) fun _ _ => add_smul ..
  let L := ((canonicalEmbedding.latticeBasis F).constr ℂ fun i => (ℓ (f (RingOfIntegers.basis F i)) : ℂ)).toContinuousLinearMap
  have e (x : 𝓞 F) : L (canonicalEmbedding F (algebraMap _ F x)) = ℓ (f x) := by
    rw [← (RingOfIntegers.basis F).sum_repr x]
    simp only [map_sum, map_zsmul, ← integralBasis_apply, ← canonicalEmbedding.latticeBasis_apply, L, LinearMap.coe_toContinuousLinearMap',
      Basis.constr_basis]
    simp
  refine ⟨‖L‖, fun x R h => le_trans ?_ (L.le_opNorm_of_le (x := canonicalEmbedding F (algebraMap _ F x.1))
    ((canonicalEmbedding.norm_le_iff ..).2 fun φ => h (.mk φ)))⟩
  rw [e, show f x = 𝔞.absNorm • x from Subtype.ext (by simp [f, mul_comm]), map_nsmul]
  simpa using le_mul_of_one_le_left (abs_nonneg _) (one_le_absNorm n)

theorem addChar_eq_cis_sum_repr {G : Type} [AddCommGroup G] [Fintype κ] {e : Basis κ ℤ G} {θ : AddChar G ℂ} {x : κ → ℝ} (h : ∀ j, θ (e j) = cis (2 * π * x j)) (y) :
    θ y = cis (2 * π * ∑ j, x j * e.repr y j) := by
  conv_lhs => rw [← e.sum_repr y]
  induction (univ : Finset κ) using Finset.cons_induction with
  | empty => simp
  | cons j s _ ih =>
    simp only [sum_cons, AddChar.map_add_eq_mul, mul_add, cis_add, ih, AddChar.map_zsmul_eq_zpow, h]
    simp only [cis, ← Complex.exp_int_mul]
    push_cast; ring_nf

theorem fractions (n : 𝔞 ≠ ⊥) (C : ℝ) : ∃ K ≥ 0, ∀ Q ≥ 1, ∀ {ι J : Type} (s : Finset ι) (t : Finset J) (θ : ι → AddChar 𝔞 ℂ) (ν : J → 𝔞), Set.InjOn ν t →
    (∀ n ∈ t, ∀ w : InfinitePlace F, w (ν n).1 ≤ C * root F (Q ^ 2)) → Set.InjOn θ s → (∀ i x, ‖θ i x‖ = 1) →
      (∀ i, ∃ 𝔠 ∈ ideals F Q, ∀ r ∈ 𝔠, ∀ x, θ i (r • x) = 1) → Bessel s t (fun i n => θ i (ν n)) (K * Q ^ 2) := by
  let e := 𝔞.selfBasis (RingOfIntegers.basis F) n
  have card : Fintype.card (Free.ChooseBasisIndex ℤ (𝓞 F)) = finrank ℚ F := (finrank_eq_card_basis (integralBasis F)).symm
  obtain ⟨K, k, add⟩ := additive (Free.ChooseBasisIndex ℤ (𝓞 F))
  obtain ⟨_, G, gen⟩ := exists_generators F
  choose c coord using fun j => exists_coord_le n (e.coord j)
  choose E basis using fun j => Finite.exists_le fun w : InfinitePlace F => w (e j).1
  obtain ⟨A, one, a, a'⟩ := ((Filter.eventually_ge_atTop 1).and ((Filter.eventually_all.2 fun j => Filter.eventually_ge_atTop (2 * c j * C)).and
    (Filter.eventually_all.2 fun i => Filter.eventually_ge_atTop ((∑ j, c j) * exp G * E i)))).exists
  refine ⟨K * (2 * A) ^ finrank ℚ F, by positivity, fun Q q ι J s t θ ν inj le apart unit kill => ?_⟩
  have y : 1 ≤ root F (Q ^ 2) := Real.one_le_exp (div_nonneg (Real.log_nonneg (one_le_pow₀ q)) (by positivity))
  obtain ⟨L, _, lt, up⟩ : ∃ L : ℕ, NeZero L ∧ A * root F (Q ^ 2) < L ∧ L ≤ 2 * A * root F (Q ^ 2) :=
    ⟨_, inferInstance, Nat.lt_succ_floor _, by push_cast; nlinarith [Nat.floor_le (a := A * root F (Q ^ 2)) (by positivity)]⟩
  have (i) (j) : ∃ x, θ i (e j) = cis (2 * π * x) := by
    obtain ⟨x, h⟩ := (Complex.norm_eq_one_iff _).1 (unit i (e j))
    exact ⟨x / (2 * π), by rw [mul_div_cancel₀ _ (by positivity), cis, h]⟩
  choose x h using this
  simp only [addChar_eq_cis_sum_repr (h _)]
  refine (add L x (fun n j => e.repr (ν n) j) (e.equivFun.injective.comp_injOn inj) (fun j n m => ?_) fun i m i' m' near => apart m m' ?_).mono ?_
  · refine lt_of_le_of_lt ?_ lt
    grw [← a j, ← e.coord_apply, coord j _ _ (le n m)]
    linarith
  · choose z near using near
    have eq := addChar_eq_cis_sum_repr (e := e) (θ := θ i / θ i') (x := fun j => x i j - x i' j - z j) fun j => by
      rw [AddChar.div_apply', h, h, cis, cis, ← Complex.exp_sub]
      exact Complex.exp_eq_exp_iff_exists_int.2 ⟨z j, by push_cast; ring⟩
    let δ : 𝔞 →+ ℝ := .mk' (fun y => ∑ j, (x i j - x i' j - z j) * e.repr y j) (by simp [mul_add, sum_add_distrib])
    change ∀ y, _ = cis (2 * π * δ y) at eq
    obtain ⟨𝔠, u, k⟩ := kill i
    obtain ⟨𝔡, v, l⟩ := kill i'
    rw [mem_ideals] at u v
    obtain ⟨𝔟, -, γ, span, box⟩ := gen (𝔠 * 𝔡) (mul_ne_zero u.1 v.1)
    have mem : γ ∈ 𝔠 ⊓ 𝔡 := Ideal.mul_le_inf (Ideal.dvd_span_singleton.1 (Dvd.intro_left _ span))
    have small := le_root (X := Q ^ 2) (mem_ideals.2 ⟨mul_ne_zero u.1 v.1, by grw [map_mul, Nat.cast_mul, u.2, v.2, sq]⟩) box
    have zero (p) : δ (γ • e p) = 0 := by
      have := eq (γ • e p)
      rw [AddChar.div_apply', k γ mem.1, l γ mem.2, div_one] at this
      obtain ⟨r, h⟩ := Complex.exp_eq_one_iff.1 this.symm
      replace h : δ (γ • e p) = r := Complex.ofReal_injective (mul_right_cancel₀ Complex.two_pi_I_ne_zero (by push_cast at h ⊢; linear_combination h))
      have : L * |δ (γ • e p)| < L := lt_of_le_of_lt (b := A * root F (Q ^ 2)) (calc
        _ ≤ ∑ j, 1 * (c j * (exp G * root F (Q ^ 2) * E p)) := by
          grw [AddMonoidHom.mk'_apply, abs_sum_le_sum_abs, mul_sum]
          refine sum_le_sum fun j _ => ?_
          grw [abs_mul, ← mul_assoc, near j, ← e.coord_apply, coord j _ (exp G * root F (Q ^ 2) * E p) fun w => by
            simpa using mul_le_mul (small w) (basis p w) (by positivity) (by positivity)]
        _ ≤ _ := by grw [← a' p, ← mul_sum, ← sum_mul]; linarith) lt
      replace := (mul_lt_iff_lt_one_right (lt.trans' (by positivity))).1 this
      rw [h] at this ⊢
      exact_mod_cast Int.abs_lt_one_iff.1 (mod_cast this)
    refine div_eq_one.1 (AddChar.ext _ _ fun y => ?_)
    have all (y) : δ (γ • y) = 0 := by rw [← e.sum_repr y]; simp only [smul_sum, smul_comm γ, map_sum, map_zsmul, zero, smul_zero, sum_const_zero]
    obtain ⟨r, h⟩ := Ideal.mem_span_singleton.1 (Ideal.span {γ}).absNorm_mem
    have := all (r • y)
    rw [smul_smul, ← h, Nat.cast_smul_eq_nsmul, map_nsmul, smul_eq_zero, Ideal.absNorm_eq_zero_iff, Ideal.span_singleton_eq_bot] at this
    simp only [eq, this.resolve_left (Family.mem_box.1 box).1, mul_zero, cis_zero, AddChar.one_apply]
  · grw [card, up, mul_pow, root, ← Real.exp_nat_mul, mul_div_cancel₀ _ (mod_cast finrank_pos.ne'), Real.exp_log (by positivity), mul_assoc]

theorem residues (n : 𝔞 ≠ ⊥) (C : ℝ) {f : Ideal (𝓞 F) → 𝔞 →ₗ[𝓞 F] 𝓞 F} (onto : ∀ 𝔠 ≠ ⊥, ∃ α, f 𝔠 α - 1 ∈ 𝔠) : ∃ K ≥ 0, ∀ Q ≥ 1,
    ∀ (t : Finset J) (ν : J → 𝔞), Set.InjOn ν t → (∀ n ∈ t, ∀ w : InfinitePlace F, w (ν n).1 ≤ C * root F (Q ^ 2)) →
      Bessel ((ideals F Q).sigma chars) t (fun i n => i.2 (f i.1 (ν n)) * √(i.1.absNorm / totient i.1)) (K * Q ^ 2) := by
  obtain ⟨K, k, h⟩ := fractions n C
  refine ⟨4 * K, by positivity, fun Q q t ν inj le b => ?_⟩
  have (𝔠 : ideals F Q) := @Fintype.ofFinite _ (Ideal.finiteQuotientOfFreeOfNeBot _ (mem_ideals.1 𝔠.2).1)
  let g (𝔠 : ideals F Q) : 𝔞 →+ 𝓞 F ⧸ 𝔠.1 := (Ideal.Quotient.mk _).toAddMonoidHom.comp (f 𝔠)
  have smul (𝔠) (r : 𝓞 F) (x) : g 𝔠 (r • x) = Ideal.Quotient.mk _ r * g 𝔠 x := by simp [g]
  have surj (𝔠) : Function.Surjective (g 𝔠) := Ideal.Quotient.mk_surjective.forall.2 fun r =>
    have ⟨α, e⟩ := onto _ (mem_ideals.1 𝔠.2).1
    ⟨r • α, by rw [smul, show g 𝔠 α = 1 from Ideal.Quotient.eq.2 e, mul_one]⟩
  have ann {𝔠} {θ : AddChar _ ℂ} (p : θ.IsPrimitive) (r) : r ∈ 𝔠.1 ↔ ∀ x, θ.compAddMonoidHom (g 𝔠) (r • x) = 1 := by
    simp only [AddChar.compAddMonoidHom_apply, smul, ← Ideal.Quotient.eq_zero_iff_mem (I := 𝔠.1)]
    exact ⟨by simp +contextual, fun h => not_not.1 fun n => p n (AddChar.ext _ _ ((surj 𝔠).forall.2 h))⟩
  specialize h Q q (univ.sigma fun 𝔠 : ideals F Q => {θ : AddChar (𝓞 F ⧸ 𝔠.1) ℂ | θ.IsPrimitive}) t (fun i => i.2.compAddMonoidHom (g i.1)) ν inj le ?_
    (fun i _ => i.2.norm_apply _) (fun i => ⟨_, i.1.2, fun r m x => by simp [smul, Ideal.Quotient.eq_zero_iff_mem.2 m]⟩) b
  · rintro ⟨𝔠, θ⟩ u ⟨𝔡, η⟩ v (e : θ.compAddMonoidHom (g 𝔠) = η.compAddMonoidHom (g 𝔡))
    simp only [mem_coe, mem_sigma, mem_filter, mem_univ, true_and] at u v
    obtain rfl : 𝔠 = 𝔡 := by ext r; rw [ann u, ann v, e]
    rw [AddChar.compAddMonoidHom_injective_left _ (surj 𝔠) e]
  grw [mul_assoc 4, mul_assoc 4, ← h, sum_sigma, sum_sigma, ← sum_coe_sort, mul_sum]
  refine sum_le_sum fun 𝔠 _ => le_trans (le_of_eq ?_) (sum_chars_le t b fun n => f 𝔠 (ν n))
  simp only [← mul_assoc, ← sum_mul, norm_mul, mul_pow, Complex.norm_real, Real.norm_eq_abs, sq_abs]
  rw [Real.sq_sqrt (by positivity), mul_comm]

def frequency (ψ : Hecke F) : InfinitePlace F ⊕ InfinitePlace F → ℝ :=
  Sum.elim (fun v => ψ.t v / v.mult) fun v => (if v.IsReal then ψ.n v % 2 else ψ.n v : ℤ)

def angle (y : ℝ) (x : F) : InfinitePlace F ⊕ InfinitePlace F → ℝ := Sum.elim (fun v => v.mult * (log (v x) - y)) fun v => (v.embedding x).arg

theorem frequency_le (ψ : Hecke F) : 1 ≤ archSize ψ 0 ∧ ∀ j, |frequency ψ j| ≤ archSize ψ 0 := by
  let f (v : InfinitePlace F) := 2 + |0 - ψ.t v / v.mult| + if v.IsReal then 0 else |(ψ.n v : ℝ)|
  have one (v) : 1 ≤ f v := by unfold f; grind
  have le (v) : f v ≤ archSize ψ 0 := (le_self_pow₀ (one v) v.mult_ne_zero).trans <| by
    rw [archSize, ← mul_prod_erase _ _ (mem_univ v)]
    exact le_mul_of_one_le_right (by have := one v; positivity) (one_le_prod₀ fun v _ => one_le_pow₀ (one v))
  refine ⟨(one Units.dirichletUnitTheorem.w₀).trans (le _), ?_⟩
  rintro (v | v) <;> refine le_trans ?_ (le v) <;> simp only [frequency, f, Sum.elim_inl, Sum.elim_inr]
  · grind
  · rcases Int.emod_two_eq_zero_or_one (ψ.n v) with h | h <;> rw [h] <;> push_cast <;> grind

theorem arch_eq_cis_sum_frequency_mul_angle {ψ : Hecke F} (d : drift ψ = 0) (y) {x : F} (n : x ≠ 0) : arch ψ.t ψ.n x = cis (∑ j, frequency ψ j * angle y x j) := by
  have (v : InfinitePlace F) : GaussianFoundations.Statement.Hecke.unitaryComplexCharacter (ψ.t v) (ψ.n v) (v.embedding x) =
      cis (frequency ψ (.inl v) * angle y x (.inl v) + frequency ψ (.inr v) * angle y x (.inr v) + ψ.t v * y) := by
    have z : v.embedding x ≠ 0 := by simpa
    have e : v.embedding x / ‖v.embedding x‖ = cis (v.embedding x).arg := (div_eq_iff (by simpa)).2 ((Complex.norm_mul_exp_arg_mul_I _).symm.trans (mul_comm ..))
    have k : (v.embedding x / ‖v.embedding x‖) ^ ψ.n v = (v.embedding x / ‖v.embedding x‖) ^ if v.IsReal then ψ.n v % 2 else ψ.n v := by
      split_ifs with r; swap; rfl
      have : (v.embedding x / ‖v.embedding x‖) ^ (2 : ℤ) = 1 := by
        rw [zpow_ofNat, div_pow, ← Complex.mul_conj', ← ComplexEmbedding.conjugate_coe_eq, v.conjugate_embedding_eq_of_isReal r, sq, div_self (mul_ne_zero z z)]
      conv_lhs => rw [← Int.emod_add_mul_ediv (ψ.n v) 2, zpow_add₀ (by simpa), zpow_mul, this, one_zpow, mul_one]
    simp only [unitaryComplexCharacter_eq z, k]
    simp only [e, cis, ← Complex.exp_int_mul, ← Complex.exp_add, frequency, angle, Sum.elim_inl, Sum.elim_inr]
    rw [← mul_assoc (_ / _), div_mul_cancel₀ _ v.mult_coe_ne_zero, v.norm_embedding_eq]
    generalize (if v.IsReal then ψ.n v % 2 else ψ.n v) = m
    push_cast; ring_nf
  replace d : ∑ v, ψ.t v = 0 := by simpa [drift, finrank_pos.ne'] using d
  simp only [arch_apply, this, cis, ← Complex.exp_sum, ← sum_mul, ← Complex.ofReal_sum, sum_add_distrib, d, zero_mul, add_zero, Fintype.sum_sum_type]

def entry (ψ : Ideal (𝓞 F) → (𝓞 F → ℂ) → Hecke F) (i : (_ : Ideal (𝓞 F)) × (𝓞 F → ℂ)) (𝔫 : Ideal (𝓞 F)) : ℂ :=
  (ψ i.1 i.2).χ 𝔫 * (√(i.1.absNorm / totient i.1) / archSize (ψ i.1 i.2) 0 ^ Fintype.card (InfinitePlace F ⊕ InfinitePlace F) : ℝ)

theorem one_class (n : 𝔞 ≠ ⊥) (C : ℝ) : ∃ K, ∀ Q ≥ 1, ∀ ψ : Ideal (𝓞 F) → (𝓞 F → ℂ) → Hecke F,
    (∀ 𝔠, ∀ χ ∈ chars 𝔠, (ψ 𝔠 χ).𝔪 = 𝔠 ∧ (ψ 𝔠 χ).fin = χ ∧ drift (ψ 𝔠 χ) = 0) → ∀ t ⊆ ideals F (Q ^ 2),
      (∀ 𝔫 ∈ t, ∃ ν : 𝔞, 𝔞 * 𝔫 = .span {ν.1} ∧ ν.1 ∈ Family.box F C (log 𝔫.absNorm / finrank ℚ F)) →
        Bessel ((ideals F Q).sigma chars) t (entry ψ) (K * Q ^ 2) := by
  choose! f onto chart using fun 𝔠 => exists_chart (𝔠 := 𝔠) n
  obtain ⟨K, k, h⟩ := residues (J := Ideal (𝓞 F)) n (exp C) onto
  refine ⟨(4 * (1 + 2 * max π (2 * C)) ^ 2) ^ Fintype.card (InfinitePlace F ⊕ InfinitePlace F) * K, fun Q q ψ good t sub gen => ?_⟩
  choose! ν e box using gen
  specialize h Q q t ν (fun 𝔪 a 𝔫 b h => mul_left_cancel₀ n (by rw [e 𝔪 a, e 𝔫 b, h])) fun 𝔫 m => le_root (sub m) (box 𝔫 m)
  refine ((h.waves (P := max π (2 * C)) (by positivity) (by positivity) (p := fun j 𝔫 => angle (log 𝔫.absNorm / finrank ℚ F) ((ν 𝔫).1 : F) j)
    (fun i _ => (frequency_le (ψ i.1 i.2)).1) (fun j i _ => (frequency_le (ψ i.1 i.2)).2 j) ?_ univ).rows (D := 1) fun i m => ?_).mono (by simp [mul_assoc])
  · rintro (v | v) 𝔫 m
    · refine le_max_of_le_right ((abs_mul ..).trans_le (mul_le_mul ?_ ((Family.mem_box.1 (box 𝔫 m)).2 v) (abs_nonneg _) zero_le_two))
      unfold InfinitePlace.mult; split <;> simp
    · exact le_max_of_le_left (Complex.abs_arg_le_pi _)
  rw [mem_sigma] at m
  obtain ⟨c, fin, d⟩ := good _ _ m.2
  obtain ⟨z, le, eq⟩ := chart _ (mem_ideals.1 m.1).1 _ c
  refine ⟨z, le, fun 𝔫 m => ?_⟩
  have z := (Family.mem_box.1 (box 𝔫 m)).1
  rw [entry, eq _ 𝔫 z (e 𝔫 m), fin, ← arch_eq_cis_sum_frequency_mul_angle d _ (RingOfIntegers.coe_ne_zero_iff.2 z), card_univ]
  push_cast; ring

theorem Bessel.of_fibres [DecidableEq κ] {s : Finset ι} {t : Finset J} {M C} {S : Finset κ} {f : J → κ} (m : ∀ n ∈ t, f n ∈ S)
    (h : ∀ k ∈ S, Bessel s {n ∈ t | f n = k} M C) : Bessel s t M (#S * C) := fun b => by
  simp only [← sum_fiberwise_of_maps_to m]
  grw [mul_assoc, mul_sum, ← sum_le_sum fun k m => h k m b, sum_comm, mul_sum]
  exact sum_le_sum fun i _ => by grw [norm_sum_le, sq_sum_le_card_mul_sum_sq]

variable (F) in
theorem _root_.Automorphic.Fourth.sieve : Sieve F := by
  obtain ⟨D, C, gen⟩ := exists_generators F
  choose! 𝔞 mem ν e box using gen
  choose K h using fun 𝔞 : ideals F D => one_class (mem_ideals.1 𝔞.2).1 C
  obtain ⟨L, le⟩ := Finite.exists_le K
  refine ⟨#(ideals F D) * L, Fintype.card (InfinitePlace F ⊕ InfinitePlace F) * 2, fun Q q ψ good Z z b => ?_⟩
  have := Bessel.of_fibres (t := ideals F Z) (C := L * Q ^ 2) (fun 𝔫 m => mem 𝔫 (mem_ideals.1 m).1) fun 𝔟 m =>
    (h ⟨𝔟, m⟩ Q q ψ (fun 𝔠 χ m => (good 𝔠 χ m).2) _ ((filter_subset ..).trans (ideals_mono z)) fun 𝔫 k => by
      obtain ⟨l, rfl⟩ := mem_filter.1 k
      have n := (mem_ideals.1 l).1
      exact ⟨⟨ν 𝔫, Ideal.dvd_span_singleton.1 ⟨_, (e 𝔫 n).symm⟩⟩, e 𝔫 n, box 𝔫 n⟩).mono (mul_le_mul_of_nonneg_right (le _) (sq_nonneg Q))
  convert this b using 1; swap; ring
  simp only [sum_sigma, entry, ← mul_assoc, ← sum_mul, norm_mul, mul_pow, Complex.norm_real, Real.norm_eq_abs, sq_abs, div_pow, pow_mul]
  refine sum_congr rfl fun 𝔠 _ => ?_
  rw [Real.sq_sqrt (by positivity), mul_sum]
  exact sum_congr rfl fun _ _ => mul_div_left_comm ..

end Automorphic.Fourth.Large
