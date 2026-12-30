import Gln.GaussianModel.RankTwo.Automorphic.FourthMoment.Resolution.InfinityTypes

noncomputable section
namespace Automorphic.Fourth.Resolve
open NumberField Finset ComplexConjugate GaussianFoundations.Statement.Hecke Classical
variable {F : Type} [Field F] [NumberField F] {𝔪 𝔨 𝔠 𝔟 : Ideal (𝓞 F)} {ψ φ : Hecke F} {μ ν : 𝓞 F}

def pairs (𝔪 : Ideal (𝓞 F)) := {x ∈ divisors 𝔪 ×ˢ divisors 𝔪 | x.1 * x.2 = 𝔪}

theorem mem_pairs (h : 𝔪 ≠ ⊥) {x} : x ∈ pairs 𝔪 ↔ x.1 * x.2 = 𝔪 := by
  simp only [pairs, mem_filter, mem_product, mem_divisors h, and_iff_right_iff_imp]
  rintro rfl; simp

def induce (𝔨 : Ideal (𝓞 F)) (χ : 𝓞 F → ℂ) (ν : 𝓞 F) : ℂ := if IsCoprime (.span {ν}) 𝔨 then χ ν else 0

theorem fin_eq_induce (m : ψ.𝔪 = 𝔨 * φ.𝔪) (t : φ.t = ψ.t) (n : φ.n = ψ.n) (e : ∀ 𝔞 ≠ ⊥, IsCoprime 𝔞 ψ.𝔪 → φ.χ 𝔞 = ψ.χ 𝔞) : ψ.fin = induce 𝔨 φ.fin := by
  ext ν
  obtain ⟨a, z, h⟩ := exists_ne_zero ψ.ne_bot ν
  have := Ideal.mul_le_inf (m.le h)
  simp only [induce, ← isUnit_mk, ← ψ.fin_congr h, ← φ.fin_congr this.2, ← Ideal.Quotient.eq.2 this.1]
  simp only [isUnit_mk]
  by_cases c : IsCoprime (.span {a}) ψ.𝔪
  · simp [(m ▸ c).of_mul_right_left, fin_eq _ z, raw, t, n, e _ (by simpa) c]
  · rw [ψ.fin_eq_zero c, right_eq_ite_iff]; exact fun k => (φ.fin_eq_zero fun l => c (m ▸ k.mul_right l)).symm

theorem le_of_primitive (p : ψ.Primitive) (e : ∀ a, IsCoprime (.span {a}) ψ.𝔪 → IsCoprime (.span {a}) φ.𝔪 → ψ.fin a = φ.fin a) : φ.𝔪 ≤ ψ.𝔪 := by
  refine le_sup_right.trans (primitive_iff.1 p (ψ.𝔪 ⊔ φ.𝔪) le_sup_left fun a _ c m => ?_)
  obtain ⟨x, i, y, j, s⟩ := Submodule.mem_sup.1 m
  rw [show x = a - (y + 1) by linear_combination s] at i
  rw [← add_sub_cancel_right y 1] at j
  rw [← isUnit_mk, Ideal.Quotient.eq.2 i, isUnit_mk] at c
  exact (ψ.fin_congr i).trans ((e _ c (coprime_of_sub j)).trans ((φ.fin_congr j).trans φ.fin_one))

theorem eq_of_primitive (h : 𝔪 ≠ ⊥) (p : ψ.Primitive) (q : φ.Primitive) (l : 𝔪 ≤ ψ.𝔪) (m : 𝔪 ≤ φ.𝔪)
    (e : ∀ a, IsCoprime (.span {a}) 𝔪 → ψ.fin a = φ.fin a) : ψ.𝔪 = φ.𝔪 ∧ ψ.fin = φ.fin := by
  replace e (a : 𝓞 F) (c : IsCoprime (.span {a}) ψ.𝔪) (d : IsCoprime (.span {a}) φ.𝔪) : ψ.fin a = φ.fin a := by
    obtain ⟨n, i, c⟩ := exists_lift (coprime_inf.2 ⟨c, d⟩) h (le_inf l m)
    rw [← add_sub_cancel_left a n, Ideal.mem_inf] at i
    exact (ψ.fin_congr i.1).symm.trans ((e _ c).trans (φ.fin_congr i.2))
  have eq := (le_of_primitive (φ := ψ) q fun a c d => (e a d c).symm).antisymm (le_of_primitive p e)
  refine ⟨eq, funext fun a => ?_⟩
  by_cases c : IsCoprime (.span {a}) ψ.𝔪
  exacts [e a c (eq ▸ c), (ψ.fin_eq_zero c).trans (φ.fin_eq_zero (a := a) (eq ▸ c)).symm]

theorem sum_mulChar {R : Type} [CommRing R] [Finite R] [Fintype (MulChar R ℂ)] (x y : R) :
    ∑ η : MulChar R ℂ, η x * conj (η y) = if IsUnit y ∧ x = y then (Nat.card Rˣ : ℂ) else 0 := by
  by_cases u : IsUnit y; swap; simp [u, MulChar.map_nonunit _ u]
  obtain ⟨y, rfl⟩ := u
  have (η : MulChar R ℂ) : conj (η y) = η y⁻¹.1 := (η.star_apply' _).trans (by simp [MulChar.inv_apply])
  simp only [this, ← map_mul, y.isUnit, true_and]
  split_ifs with e
  · simp [e, ← MulChar.card_eq_card_units_of_hasEnoughRootsOfUnity R ℂ]
  obtain ⟨η, n⟩ := MulChar.exists_apply_ne_one_of_hasEnoughRootsOfUnity R ℂ (mt Units.mul_inv_eq_one.1 e)
  exact eq_zero_of_mul_eq_self_left n ((mul_sum ..).trans (Fintype.sum_equiv (.mulLeft η) _ _ fun _ => rfl))

theorem sum_induce (h : 𝔪 ≠ ⊥) (μ ν) : ∑ x ∈ pairs 𝔪, ∑ χ ∈ chars x.2, induce x.1 χ μ * conj (induce x.1 χ ν) =
    if IsCoprime (.span {ν}) 𝔪 ∧ μ - ν ∈ 𝔪 then (totient 𝔪 : ℂ) else 0 := by
  have := Ideal.finiteQuotientOfFreeOfNeBot 𝔪 h
  have := Fintype.ofFinite (MulChar (𝓞 F ⧸ 𝔪) ℂ)
  rw [sum_sigma', ← sum_image (f := fun χ : 𝓞 F → ℂ => χ μ * conj (χ ν)) (g := fun x : Σ _ : _ × Ideal (𝓞 F), _ => induce x.1.1 x.2),
    show image _ _ = univ.image fun η : MulChar (𝓞 F ⧸ 𝔪) ℂ => η ∘ Ideal.Quotient.mk 𝔪 from ?_,
    sum_image fun _ _ _ _ e => DFunLike.coe_injective (Ideal.Quotient.mk_surjective.injective_comp_right e)]
  · simp only [Function.comp, sum_mulChar, isUnit_mk, Ideal.Quotient.eq, totient]
  · ext χ; simp only [mem_image, mem_sigma, mem_pairs h, mem_chars, mem_univ, true_and]; constructor
    · rintro ⟨⟨⟨𝔨, _⟩, _⟩, ⟨e, φ, -, rfl, rfl⟩, rfl⟩
      have m : (φ * power 0 𝔪 h).𝔪 = 𝔪 := inf_of_le_right (Ideal.le_of_dvd (Dvd.intro_left _ e))
      have := exists_mulChar (φ * power 0 𝔪 h)
      rwa [m, fin_eq_induce (φ := φ) (m.trans e.symm) (by ext; simp) (by simp) (by rw [m]; simp +contextual [power_χ])] at this
    · rintro ⟨η, rfl⟩
      obtain ⟨ψ, rfl, e, -⟩ := (exists_near F).choose_spec 𝔪 h η 0
      obtain ⟨φ, p, le, t, n, eq⟩ := ψ.exists_primitive
      obtain ⟨𝔨, m⟩ := exists_eq_mul_left_of_dvd (Ideal.dvd_iff_le.2 le)
      exact ⟨⟨(𝔨, φ.𝔪), φ.fin⟩, ⟨m.symm, φ, p, rfl, rfl⟩, (fin_eq_induce m t n fun 𝔞 _ => eq 𝔞).symm.trans e⟩
  · simp only [Set.InjOn, mem_coe, mem_sigma, mem_pairs h, mem_chars]
    rintro ⟨⟨𝔨, _⟩, _⟩ ⟨a, ψ, p, rfl, rfl⟩ ⟨⟨𝔩, _⟩, _⟩ ⟨b, φ, q, rfl, rfl⟩ e
    obtain ⟨m, f⟩ := eq_of_primitive h p q (Ideal.le_of_dvd (Dvd.intro_left _ a)) (Ideal.le_of_dvd (Dvd.intro_left _ b)) fun x c => by
      simpa [induce, c.of_isCoprime_of_dvd_right (Dvd.intro _ a), c.of_isCoprime_of_dvd_right (Dvd.intro _ b)] using congr($e x)
    simpa [m, f, φ.ne_bot] using a.trans b.symm

theorem exists_coprime (b : 𝔟 ≠ ⊥) (m : 𝔪 ≠ ⊥) : ∃ 𝔠 ≠ ⊥, IsCoprime 𝔠 𝔪 ∧ ∃ a, 𝔠 * 𝔟 = .span {a} := by
  obtain ⟨a, e⟩ := IsDedekindDomain.exists_sup_span_eq (Ideal.le_of_dvd (dvd_mul_left 𝔟 𝔪)) (mul_ne_zero m b)
  obtain ⟨c, z, h⟩ := exists_ne_zero (mul_ne_zero m b) a
  replace e : 𝔪 * 𝔟 ⊔ .span {c} = 𝔟 := .trans (le_antisymm
    (sup_le le_sup_left (by simpa using Submodule.add_mem_sup h (Ideal.mem_span_singleton_self a)))
    (sup_le le_sup_left (by simpa using Submodule.sub_mem_sup h (Ideal.mem_span_singleton_self c)))) e
  obtain ⟨𝔠, k⟩ := exists_eq_mul_left_of_dvd (Ideal.dvd_iff_le.2 (le_sup_right.trans e.le))
  exact ⟨𝔠, (ne_bot_of_mul k.symm z).1, (Ideal.isCoprime_iff_sup_eq.2 (mul_right_cancel₀ b (by rwa [Ideal.sup_mul, ← k, Ideal.top_mul]))).symm, c, k.symm⟩

theorem exists_local (b : 𝔟 ≠ ⊥) (m : 𝔪 ≠ ⊥) : ∃ θ : Ideal (𝓞 F) → (𝓞 F → ℂ) → 𝓞 F → ℂ,
    (∀ μ ν, ∑ x ∈ pairs 𝔪, ∑ χ ∈ chars x.2, θ x.1 χ μ * conj (θ x.1 χ ν) = if .span {ν} ⊔ 𝔟 * 𝔪 = 𝔟 ∧ μ - ν ∈ 𝔟 * 𝔪 then (totient 𝔪 : ℂ) else 0) ∧
    ∀ 𝔨, 𝔨 ∣ 𝔪 → ∀ ψ : Hecke F, ∃ u, ‖u‖ ≤ 1 ∧ ∀ ν ≠ 0,
      θ 𝔨 ψ.fin ν * arch ψ.t ψ.n (ν : F) = u * dilate 𝔟 (fun 𝔫 => if IsCoprime 𝔫 𝔨 then ψ.χ 𝔫 else 0) (.span {ν}) := by
  obtain ⟨𝔠, c, -, x, ex⟩ := exists_coprime b m
  obtain ⟨𝔢, e, cop, y, ey⟩ := exists_coprime c m
  have x0 : x ≠ 0 := by rintro rfl; simp [b, c] at ex
  have y0 : y ≠ 0 := by rintro rfl; simp [e, c] at ey
  choose! r lin eq using fun ν => exists_ratio (x := ν) ex ((mul_comm ..).trans ey) x0
  have mem {ν 𝔫} (h : .span {ν} = 𝔟 * 𝔫) : ν ∈ 𝔟 := Ideal.dvd_span_singleton.1 ⟨_, h⟩
  have span {ν 𝔫} (h : .span {ν} = 𝔟 * 𝔫) : .span {r ν} = 𝔢 * 𝔫 := mul_right_cancel₀ b (by rw [eq ν (mem h), h]; ring)
  refine ⟨fun 𝔨 χ ν => if ν ∈ 𝔟 then induce 𝔨 χ (r ν) else 0, fun μ ν => ?_, fun 𝔨 d ψ => ⟨ψ.χ 𝔢 / arch ψ.t ψ.n (y / x : F), ?_, fun ν z => ?_⟩⟩
  · by_cases j : ν ∈ 𝔟; swap
    · rw [ite_eq_right fun h => j (h.1.le (Ideal.mem_sup_left (Ideal.mem_span_singleton_self ν)))]; simp [j]
    by_cases i : μ ∈ 𝔟; swap
    · rw [ite_eq_right fun h => i (by simpa using add_mem (Ideal.mul_le_inf h.2).1 j)]; simp [i]
    obtain ⟨𝔫, h⟩ := Ideal.dvd_span_singleton.2 j
    obtain ⟨𝔥, k⟩ := Ideal.dvd_span_singleton.2 (sub_mem i j)
    simp only [i, j, ite_true, sum_induce m]
    refine if_congr (and_congr ?_ ?_) rfl rfl
    · rw [span h, IsCoprime.mul_left_iff, and_iff_right cop, h, ← Ideal.mul_sup, mul_eq_left₀ b, Ideal.isCoprime_iff_sup_eq, Ideal.one_eq_top]
    · rw [show r μ - r ν = r (μ - ν) from mul_left_cancel₀ x0 (by simp [mul_sub, lin, i, j, sub_mem i j]), ← Ideal.dvd_span_singleton,
        ← Ideal.dvd_span_singleton, span k, k, mul_dvd_mul_iff_left b]
      exact ⟨cop.symm.dvd_of_dvd_mul_left, (·.mul_left _)⟩
  · rw [norm_div, norm_arch (by simp [x0, y0]), div_one]; exact ψ.norm_le _
  dsimp only; split_ifs with j; swap; simp [dilate_of_not_dvd (mt Ideal.dvd_span_singleton.1 j)]
  obtain ⟨𝔫, h⟩ := Ideal.dvd_span_singleton.2 j
  have k : (r ν : F) = y / x * ν := by rw [div_mul_eq_mul_div, eq_div_iff (by simpa), mul_comm]; exact congr(($(lin ν j) : F))
  simp only [induce, span h, h, dilate_mul b, IsCoprime.mul_left_iff, cop.of_isCoprime_of_dvd_right d, true_and]
  split_ifs; swap; simp
  rw [div_mul_eq_mul_div, ← map_mul, ← span h, ← ψ.fin_mul_arch fun n => by simp [n, x0, y0, z] at k, k, map_mul,
    eq_div_iff (arch_ne_zero (by simp [x0, y0]))]; ring

theorem totient_pow (v : Place F) (k : ℕ) : totient (v.asIdeal ^ (k + 1)) = (v.asIdeal ^ (k + 1)).absNorm * (1 - (pnorm v : ℝ)⁻¹) := by
  have := Ideal.finiteQuotientOfFreeOfNeBot _ (pow_ne_zero (k + 1) v.ne_bot)
  let f := (Ideal.Quotient.factor (v.asIdeal.pow_le_self k.succ_ne_zero)).toAddMonoidHom
  have a : Nat.card f.ker * pnorm v = (v.asIdeal ^ (k + 1)).absNorm := .trans (congrArg _
    (Nat.card_congr (QuotientAddGroup.quotientKerEquivOfSurjective f (Ideal.Quotient.factor_surjective (v.asIdeal.pow_le_self k.succ_ne_zero))).symm.toEquiv)) f.ker.card_mul_index
  have b : Nat.card f.ker + totient (v.asIdeal ^ (k + 1)) = (v.asIdeal ^ (k + 1)).absNorm := by
    refine .trans (congrArg _ ?_) (Set.ncard_add_ncard_compl (SetLike.coe f.ker))
    refine (Set.ncard_range_of_injective Units.val_injective).symm.trans (congrArg _ (Set.ext fun x => ?_))
    obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective x
    exact isUnit_mk.trans (by rw [IsCoprime.pow_right_iff k.succ_pos, Family.coprime_span_iff]; exact Ideal.Quotient.eq_zero_iff_mem.not.symm)
  have := pnorm_pos v
  rify at a b; field_simp; linear_combination pnorm v * b - a

theorem totient_eq (h : 𝔪 ≠ ⊥) {S : Finset (Place F)} : (∀ v : Place F, v.asIdeal ∣ 𝔪 → v ∈ S) →
    totient 𝔪 = 𝔪.absNorm * ∏ v ∈ S, if v.asIdeal ∣ 𝔪 then 1 - (pnorm v : ℝ)⁻¹ else 1 := by
  refine ideal_induction h (by simp [totient, Ideal.dvd_iff_le, fun v : Place F => v.isPrime.ne_top]) fun v k 𝔫 n ih s => ?_
  replace ih := ih fun v d => s v (d.mul_left _)
  rcases k with _ | k; simpa using ih
  have : totient (v.asIdeal ^ (k + 1) * 𝔫) = totient (v.asIdeal ^ (k + 1)) * totient 𝔫 := (Nat.card_congr ((Units.mapEquiv
    (Ideal.quotientMulEquivQuotientProd _ _ (isCoprime_place.2 n).pow_left).toMulEquiv).trans .prodUnits).toEquiv).trans (Nat.card_prod ..)
  have d := (dvd_pow_self v.asIdeal k.succ_ne_zero).mul_right 𝔫
  rw [this, Nat.cast_mul, totient_pow, ih, mul_mul_mul_comm, map_mul, Nat.cast_mul, ← mul_prod_erase _ _ (s v d), ← mul_prod_erase _ _ (s v d),
    ite_eq_right n, ite_eq_left d, one_mul]
  congr! 4 with w m
  rw [w.prime.dvd_mul, or_iff_right (mt eq_of_dvd_pow (ne_of_mem_erase m))]

theorem totient_mul_le (k : 𝔨 ≠ ⊥) (c : 𝔠 ≠ ⊥) : (totient 𝔨 * totient 𝔠 : ℝ) ≤ totient (𝔨 * 𝔠) := by
  have s (v : Place F) := (mem_primeFactors (v := v) (mul_ne_zero k c)).2
  rw [totient_eq (mul_ne_zero k c) s, totient_eq k fun v d => s v (d.mul_right _), totient_eq c fun v d => s v (d.mul_left _),
    mul_mul_mul_comm, ← prod_mul_distrib, map_mul, Nat.cast_mul]
  have (v : Place F) := And.intro (inv_pos.2 (pnorm_pos v)) (inv_le_one_of_one_le₀ (one_le_two.trans (two_le_pnorm v)))
  gcongr with v _ v
  · intro v _; split_ifs <;> nlinarith [this v]
  · simp only [v.prime.dvd_mul]; split_ifs <;> first | nlinarith [this v] | tauto

theorem totient_pos (h : 𝔪 ≠ ⊥) : (0 : ℝ) < totient 𝔪 := have := Ideal.finiteQuotientOfFreeOfNeBot 𝔪 h; mod_cast Nat.card_pos

end Automorphic.Fourth.Resolve
