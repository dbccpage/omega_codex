import Gln.GaussianModel.Varieties.Contraction.IntegralPlaces.Place

noncomputable section
set_option maxHeartbeats 800000
set_option backward.isDefEq.respectTransparency false
namespace GaussianVarieties.Integral
open GaussianFoundations GaussianFoundations.Laurent Filter Setting Ground Matrix MulOpposite NumberField
open RankTwoForms.Planes (Width Adm Entries)
variable {D : ℕ} {A : Type} [CommRing A] [IsLocalization.Away (D : ℤ) A] [Algebra A Qbar]

theorem mem_away {x : Qbar} (h : IsIntegral A x) : x ∈ away D := by
  have n : (D : Qbar) ≠ 0 := by simpa using ((IsLocalization.Away.algebraMap_isUnit (S := A) (D : ℤ)).map (algebraMap A Qbar)).ne_zero
  refine h.map_of_comp_eq ((algebraMap A Qbar).codRestrict (Algebra.adjoin ℤ {(D : Qbar)⁻¹}) fun a => ?_) (.id _) rfl
  obtain ⟨k, b, e⟩ := IsLocalization.Away.surj (D : ℤ) a
  rw [(eq_mul_inv_iff_mul_eq₀ (pow_ne_zero k n) (a := algebraMap A Qbar a) (b := b)).2 (by simpa using congrArg (algebraMap A Qbar) e), ← inv_pow]
  exact mul_mem (by simp) (pow_mem (Algebra.self_mem_adjoin_singleton ℤ _) _)

variable [Ground] {v : L.Place} (ρ : Root D v)

theorem Root.adm_of_mul {x : τ → Qbar} (h : Adm fun i => ρ.m i * x i) (int : ∀ᶠ i in τ.𝒰, IsIntegral A (x i)) : Adm x := by
  obtain ⟨K, _, _, e, E, h⟩ := h
  refine ⟨K, _, ‹_›, e, E ⊔ 0, ?_⟩
  filter_upwards [h, int] with i ⟨y, k, l⟩ int
  obtain ⟨z, rfl⟩ := mul_left_surjective₀ (NeZero.ne (ρ.m i : K)) y
  replace k : e z = x i := by simpa [NeZero.ne] using k
  refine ⟨z, k, fun s => ?_⟩
  replace l := (l s).trans (Real.exp_le_exp.2 (mul_le_mul_of_nonneg_right (le_sup_left (b := 0)) (τ.N i).cast_nonneg))
  obtain _ | p := s
  · exact (pow_le_pow_left₀ (house_nonneg _) ((le_mul_of_one_le_left (house_nonneg _) (mod_cast ρ.pos i)).trans (house_nat_mul z (ρ.m i)).ge) _).trans l
  obtain ⟨⟨_, n, rfl⟩, int⟩ := int.exists_multiple_integral_of_isLocalization (.powers (D : ℤ))
  obtain ⟨a, b, one⟩ := (Nat.isCoprime_iff_coprime.2 ((ρ.coprime i).pow_left n))
  have le {y : K} (h : IsIntegral ℤ y) : HeightOneSpectrum.adicAbv K p y ≤ 1 := p.adicAbv_coe_le_one _ ⟨y, h⟩
  rw [show z = a * (D ^ n * z) + b * (ρ.m i * z) by have := congrArg (Int.cast (R := K)) one; push_cast at this; linear_combination -z * this]
  refine (p.isNonarchimedean_adicAbv _ _ _).trans (max_le ((le ((isIntegral_intCast a).mul ?_)).trans (Real.one_le_exp (mul_nonneg le_sup_right (by simp))))
    ((map_mul ..).trans_le ((mul_le_of_le_one_left (apply_nonneg ..) (le (isIntegral_intCast b))).trans l)))
  exact (isIntegral_algHom_iff e.toIntAlgHom e.injective).1 (by simpa [k, Submonoid.smul_def] using int)

theorem exists_letter (Q : Width τ) : ∃ 𝔉 : RankTwoForms.Planes.Frame matrices Q, 𝔉.chart = (Word.letter Q).chart := ⟨(baseFrame Q).move _, rfl⟩

def admissible (Q : Width τ) : Subalgebra Qbar (∀ i, Matrix (Fin (Q i)) (Fin (Q i)) Qbar) where
  carrier := {a | Entries Adm a}
  mul_mem' a b := a.mul b (by simpa using Q.poly)
  add_mem' := .add
  algebraMap_mem' c := by rw [Algebra.algebraMap_eq_smul_one]; exact Pascal.entries_smul (.const c)

variable {Q : Width τ} (𝔉 : RankTwoForms.Planes.Frame matrices Q)

def onRows : admissible Q →ₐ[Qbar] Ops := ⟨.mk' ⟨⟨(rows 𝔉 ·.1), toMap.injective (by simp [𝔉.act_one])⟩,
  fun a b => toMap.injective (by simpa using 𝔉.act_mul b.2.transpose a.2.transpose)⟩ fun a b => toMap.injective (by simpa using 𝔉.act_add a.2.transpose b.2.transpose),
  fun c => toMap.injective (by rw [toMap_algebraMap 𝔉]; exact congrArg 𝔉.act (by simp [Algebra.algebraMap_eq_smul_one]))⟩

theorem exists_up {O} (h : ActsAt v O) (a : admissible Q) (m : ∀ i p q, a.1 i p q ∈ O) : ∃ y : (integralOperators₂ v)ᵐᵒᵖ, up y = onRows 𝔉 a :=
  ⟨op ⟨_, h.mem 𝔉 a.2.transpose fun _ _ _ => m ..⟩, rfl⟩

theorem up_injective : Function.Injective (up (v := v)) := fun _ _ h => unop_injective (Subtype.ext (congrArg unop h))

theorem Root.onRows_smul {a b : admissible Q} (e : ∀ i, a.1 i = (ρ.m i : Qbar) • b.1 i) : onRows 𝔉 a = onRows 𝔉 b * up (op ρ.π) :=
  toMap.injective (.trans (congrArg 𝔉.act (by simp [e])) (Pascal.act_smul 𝔉 ρ.adm b.2.transpose))

theorem Root.onRows_dvd (k : ℕ) (a : admissible Q) (h : ∀ i p q, ∃ x, IsIntegral A x ∧ a.1 i p q = ρ.m i ^ k * x) : ∃ y, onRows 𝔉 a = up (op (ρ.π ^ k * y)) := by
  choose x int e using h
  induction k generalizing a with
  | zero => exact let ⟨y, h⟩ := exists_up 𝔉 ρ.acts a (by simp [e, mem_away (int ..)]); ⟨y.unop, by simp [h]⟩
  | succ k ih =>
    let b : admissible Q := ⟨fun i p q => ρ.m i ^ k * x i p q, fun y m => ρ.adm_of_mul (A := A) (a.2 (m.mono fun i ⟨p, q, h⟩ => ⟨p, q, by rw [e, ← h, pow_succ', mul_assoc]⟩))
      (m.mono fun i ⟨p, q, h⟩ => h ▸ ((isIntegral_natCast _).pow k).mul (int ..))⟩
    obtain ⟨y, h⟩ := ih b fun _ _ _ => rfl
    exact ⟨y, by rw [ρ.onRows_smul 𝔉 (b := b) fun i => Matrix.ext fun p q => by rw [e, pow_succ', mul_assoc]; rfl, h, ← map_mul, ← op_mul, pow_succ', mul_assoc]⟩

theorem Root.eq_of_pairs (c : 𝔉.chart = (Word.letter Q).chart) [(ρ.toLocal A).Has (ρ.frame (.letter Q))] {a : admissible Q} {y} (e : up y = onRows 𝔉 a) {z}
    (h : (a.1, z) ∈ Transfer.pairs (G := ρ.toLocal A) (ρ.frame (.letter Q))) : z.unop = Hat.of y.unop := by
  obtain ⟨n, ω, m, h⟩ := Transfer.exists_sum h
  obtain ⟨d, d0, int⟩ := have := IsLocalization.isAlgebraic ℚ (nonZeroDivisors ℤ); have := Algebra.IsAlgebraic.trans ℤ ℚ Qbar; Algebra.IsAlgebraic.exists_integral_multiples ℤ (A := Qbar) (open Classical in .image ω .univ)
  refine Hat.ext fun k => ?_
  let r (j) := ρ.rep (W := .letter Q) k fun i => (m j i)ᵀ
  let b (j) : admissible Q := ⟨fun i => ((r j).1 i)ᵀ.map Int.cast, (Entries.of_admissible (Rat.castHom _) (r j).2).transpose.congr (.of_forall fun _ => by ext; simp)⟩
  have rb (j) : onRows 𝔉 (b j) = up (op ((Word.letter Q).hom ρ.acts (r j))) :=
    toMap.injective (.trans (congrArg 𝔉.act (by ext; simp [b])) ((𝔉.act_eq (Rat.castHom _) (r j).2).trans (by rw [c]; rfl)))
  have dvd (j i p q) : (ρ.m i ^ k : A) ∣ m j i p q - (r j).1 i q p := by
    obtain ⟨l, b, e⟩ := IsLocalization.Away.surj (D : ℤ) (m j i p q - (r j).1 i q p)
    rw [← ((IsLocalization.Away.algebraMap_isUnit (S := A) (D : ℤ)).pow l).dvd_mul_right, e]
    simpa using map_dvd (algebraMap ℤ A) ((ZMod.intCast_zmod_eq_zero_iff_dvd b (ρ.m i ^ k)).1 (by simpa [r, rep] using congrArg (ρ.res k i) e.symm))
  choose x dvd using dvd
  obtain ⟨u, eq⟩ := ρ.onRows_dvd (A := A) 𝔉 k ((d : Qbar) • (a - ∑ j, ω j • b j)) fun i p q => ⟨∑ j, d • ω j * algebraMap A _ (x j i p q),
    .sum _ fun j _ => (int _ (by simp)).tower_top.mul isIntegral_algebraMap, by
      simp [show a.1 = _ from congrArg Prod.fst h, Prod.fst_sum, Matrix.sum_apply, Transfer.plain, b, eq_add_of_sub_eq (dvd ..), ← Finset.sum_sub_distrib, Finset.mul_sum]
      exact Finset.sum_congr rfl fun _ _ => by ring⟩
  simp only [map_smul, map_sub, map_sum, rb, ← e] at eq
  simp only [← map_smul up, ← map_sum up, ← map_sub up, up_injective.eq_iff, ← eq_inv_smul_iff₀ (Int.cast_ne_zero (α := Qbar).2 d0), sub_eq_iff_eq_add] at eq
  rw [eq, show z = _ from congrArg Prod.snd h]
  simp only [Prod.snd_sum, Prod.smul_snd, unop_add, Finset.unop_sum, unop_smul, unop_op, map_add, map_sum, ← mul_smul_comm, map_smul, map_mul, map_pow, sub_add_eq_sub_sub_swap,
    ← Finset.sum_sub_distrib, ← smul_sub]
  exact (Finset.dvd_sum fun j _ => dvd_smul_of_dvd _ (Hat.dvd_mk (ρ.seq (.letter Q) fun i => (m j i)ᵀ) k |>.trans (congrArg (· - _) (ρ.act_ker ..).symm).dvd)).sub (dvd_mul_right ..)

end GaussianVarieties.Integral
