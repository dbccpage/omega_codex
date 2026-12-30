import Gln.Motives.AbelianVarieties.Shtukas.Abelian.Order.Casimir

noncomputable section
namespace ShtukaTheory.Abelian.Order
open Matrix
open scoped Matrix.Norms.Elementwise

variable {ℓ : ℕ} [hℓ : Fact ℓ.Prime] {O : Type} [Ring O] [Algebra ℤ_[ℓ] O] {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ]

namespace ActsAux

theorem mem_iff {n : ℕ} {x y : ℤ_[ℓ]} : x - y ∈ mults ℤ_[ℓ] _ n ↔ PadicInt.toZModPow n x = PadicInt.toZModPow n y := by
  rw [← RingHom.sub_mem_ker_iff, PadicInt.ker_toZModPow, Ideal.mem_span_singleton]
  exact exists_congr fun _ => eq_comm

theorem mat_mem_iff {n : ℕ} {x y : Matrix ι ι ℤ_[ℓ]} :
    x - y ∈ mults ℤ_[ℓ] _ n ↔ (PadicInt.toZModPow n).mapMatrix x = (PadicInt.toZModPow n).mapMatrix y := by
  refine ⟨fun ⟨z, e⟩ => Matrix.ext fun a b => mem_iff.1 ⟨z a b, congrFun₂ e a b⟩, fun e => ?_⟩
  choose z e using fun a b => (mem_iff (x := x a b) (y := y a b)).2 (congrFun₂ e a b)
  exact ⟨.of z, Matrix.ext e⟩

theorem mults_le {M : Type} [AddCommGroup M] [Module ℤ_[ℓ] M] {n n' : ℕ} (le : n' ≤ n) {x : M} :
    x ∈ mults ℤ_[ℓ] M n → x ∈ mults ℤ_[ℓ] M n' := by
  rintro ⟨y, rfl⟩
  exact ⟨(Adic.L ℤ_[ℓ] : ℤ_[ℓ]) ^ (n - n') • y, by simp [smul_smul, ← pow_add, le]⟩

def up : Matrix ι ι ℤ_[ℓ] →+* Matrix ι ι ℚ_[ℓ] := PadicInt.Coe.ringHom.mapMatrix

theorem up_smul (t : ℤ_[ℓ]) (x : Matrix ι ι ℤ_[ℓ]) : up (t • x) = (t : ℚ_[ℓ]) • up x := rfl

theorem up_zsmul (t : ℤ) (x : Matrix ι ι ℤ_[ℓ]) : up (t • x) = (t : ℚ_[ℓ]) • up x := by
  rw [map_zsmul, Int.cast_smul_eq_zsmul]

theorem norm_up (x : Matrix ι ι ℤ_[ℓ]) : ‖up x‖ ≤ 1 := (norm_le_iff zero_le_one).2 fun a b => (x a b).2

theorem norm_mem {n : ℕ} {x : Matrix ι ι ℤ_[ℓ]} : x ∈ mults ℤ_[ℓ] _ n → ‖up x‖ ≤ ((ℓ : ℝ) ^ n)⁻¹ := by
  rintro ⟨y, rfl⟩
  change ‖up ((ℓ : ℤ_[ℓ]) ^ n • y)‖ ≤ _
  rw [up_smul, norm_smul]
  simpa using mul_le_of_le_one_right (by positivity) (norm_up y)

omit [DecidableEq ι] in
theorem sum_le {f : κ → Matrix ι ι ℚ_[ℓ]} {a : ℝ} (pos : 0 ≤ a) (h : ∀ k, ‖f k‖ ≤ a) : ‖∑ k, f k‖ ≤ a :=
  (norm_le_iff pos).2 fun i j => by
    rw [Matrix.sum_apply]
    exact IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg pos fun k _ => (norm_le_iff pos).1 (h k) i j

omit [DecidableEq ι] in
theorem mul_le {x y : Matrix ι ι ℚ_[ℓ]} {a b : ℝ} (hx : ‖x‖ ≤ a) (hy : ‖y‖ ≤ b) : ‖x * y‖ ≤ a * b :=
  have ha := (norm_nonneg _).trans hx
  have hb := (norm_nonneg _).trans hy
  (norm_le_iff (mul_nonneg ha hb)).2 fun i j => IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg (mul_nonneg ha hb)
    fun k _ => norm_mul_le_of_le ((norm_le_iff ha).1 hx i k) ((norm_le_iff hb).1 hy k j)

theorem norm_inv_le {m : ℤ} {B : ℝ} (pos : 0 < m) (le : m ≤ B) : ‖(m : ℚ_[ℓ])⁻¹‖ ≤ B := by
  rw [norm_inv, Padic.norm_eq_zpow_neg_valuation (by exact_mod_cast pos.ne'), Padic.valuation_intCast, _root_.zpow_neg, inv_inv]
  exact le_trans (by exact_mod_cast Int.le_of_dvd pos (padicValInt_dvd (p := ℓ) m)) le

theorem le_of_smul {M : Type} [NormedAddCommGroup M] [NormedSpace ℚ_[ℓ] M] {m : ℤ} {B a : ℝ} (pos : 0 < m) (le : m ≤ B)
    {x : M} (h : ‖(m : ℚ_[ℓ]) • x‖ ≤ a) : ‖x‖ ≤ B * a := by
  rw [← inv_smul_smul₀ (a := (m : ℚ_[ℓ])) (by exact_mod_cast pos.ne') x, norm_smul]
  exact mul_le_mul (norm_inv_le pos le) h (norm_nonneg _) ((norm_nonneg _).trans (norm_inv_le (ℓ := ℓ) pos le))

end ActsAux
open ActsAux

namespace Traced
variable {T : Traced ℓ O} {n : ℕ} {B : ℝ} {c c' : Matrix ι ι O} {ε ε' : κ → Matrix ι ι ℤ_[ℓ]}

theorem Acts.mono {n' : ℕ} {B' : ℝ} (le : n' ≤ n) (hB : B ≤ B') : T.Acts n B c ε → T.Acts n' B' c ε
  | ⟨⟨m, a, b, one, mul⟩, ⟨m', z, a', b', tr⟩, m'', r, x, y, a'', b'', e, sp⟩ =>
    ⟨⟨m, a, b.trans hB, mults_le le one, fun _ _ => mults_le le (mul _ _)⟩,
      ⟨m', z, a', b'.trans hB, fun _ => mults_le le (tr _)⟩,
      m'', r, x, y, a'', b''.trans hB, e, fun u => (sp u).imp fun _ => mults_le le⟩

theorem Acts.conj {Q : Matrix ι ι ℤ_[ℓ]} (unit : IsUnit Q) (hc : ∀ a, T.app c' a * Q - Q * T.app c a ∈ mults ℤ_[ℓ] _ n)
    (hε : ∀ k, ε' k * Q - Q * ε k ∈ mults ℤ_[ℓ] _ n) : T.Acts n B c ε → T.Acts n B c' ε' := by
  rintro ⟨⟨m, a, b, one, mul⟩, ⟨m', z, a', b', tr⟩, m'', r, x, y, a'', b'', e, sp⟩
  have t (x : Matrix ι ι ℤ_[ℓ]) : PadicInt.toZModPow n x.trace = ((PadicInt.toZModPow n).mapMatrix x).trace :=
    AddMonoidHom.map_trace ..
  have s (t : ℤ_[ℓ]) (x : Matrix ι ι ℤ_[ℓ]) :
    (PadicInt.toZModPow n).mapMatrix (t • x) = PadicInt.toZModPow n t • (PadicInt.toZModPow n).mapMatrix x := by ext; simp
  simp only [Acts, mat_mem_iff, mem_iff, t] at *
  generalize (PadicInt.toZModPow (p := ℓ) n).mapMatrix (m := ι) = red at *
  obtain ⟨U, hU⟩ := unit.map red
  simp only [map_mul, ← hU, ← Units.eq_mul_inv_iff_mul_eq] at hc hε
  simp only [map_mul, map_zsmul, map_one, map_sum, s, hc, hε] at one mul tr sp ⊢
  refine ⟨⟨m, a, b, ?_, fun u v => ?_⟩, ⟨m', z, a', b', fun u => ?_⟩, m'', r, x, y, a'', b'', e, fun u => ?_⟩
  · rw [one, mul_smul_comm, smul_mul_assoc, mul_one, U.mul_inv]
  · rw [← smul_mul_assoc, ← mul_smul_comm, ← mul]; simp only [mul_assoc, U.inv_mul_cancel_left]
  · rw [trace_units_conj, tr]
  · obtain ⟨Q', hQ⟩ := unit.exists_left_inv
    have : red Q' = ↑U⁻¹ := Units.eq_inv_of_mul_eq_one_right (by rw [hU, ← map_mul, hQ, map_one])
    refine (sp (Q' * u * Q)).imp fun t e => ?_
    simpa only [map_mul, this, ← hU, Finset.mul_sum, Finset.sum_mul, mul_assoc, mul_smul_comm, smul_mul_assoc]
      using congrArg (U.val * · * U⁻¹.val) e

variable (T ι κ) in
theorem exists_matches {d : ℕ} {E : Subalgebra ℚ_[ℓ] (Matrix (Fin d) (Fin d) ℚ_[ℓ])} (j : O →+* Matrix (Fin d) (Fin d) ℚ_[ℓ])
    (inj : Function.Injective j) (smul : ∀ (t : ℤ_[ℓ]) x, j (t • x) = (t : ℚ_[ℓ]) • j x) (mem : ∀ x, j x ∈ E)
    (span : ∀ a ∈ E, a ∈ Submodule.span ℚ_[ℓ] (Set.range j)) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ (n : ℕ) (B B' δ : ℝ) (c : Matrix ι ι O) (ε : κ → Matrix ι ι ℤ_[ℓ]), T.Acts n B c ε →
      C * B ^ 3 ≤ B' → B' * ((ℓ : ℝ) ^ n)⁻¹ ≤ δ → δ ≤ 1 → ∃ φ : E →ₗ[ℚ_[ℓ]] Matrix ι ι ℚ_[ℓ],
      (∀ a, ‖φ a‖ ≤ B' * ‖a.1‖) ∧ (∀ a, ‖a.1‖ ≤ B' * ‖φ a‖) ∧ ‖φ 1 - 1‖ ≤ δ ∧
      (∀ a b, ‖φ (a * b) - φ a * φ b‖ ≤ δ * ‖a.1‖ * ‖b.1‖) ∧
      (∀ (γ : Matrix ι ι ℤ_[ℓ]) (g g' : O), g * g' = 1 → (∀ a, γ * T.app c a - T.app c (g * a * g') * γ ∈ mults ℤ_[ℓ] _ n) →
        ∀ a b : E, j g * a = b * j g →
          ‖γ.map ((↑) : ℤ_[ℓ] → ℚ_[ℓ]) * φ a - φ b * γ.map ((↑) : ℤ_[ℓ] → ℚ_[ℓ])‖ ≤ δ * ‖a.1‖) ∧
      ∀ γ : Matrix ι ι ℤ_[ℓ], (∀ k, γ * ε k - ε k * γ ∈ mults ℤ_[ℓ] _ n) →
        ∀ (u : Matrix ι ι ℚ_[ℓ]) (e : ℝ), δ * ‖u‖ ≤ e → (∀ a, ‖u * φ a - φ a * u‖ ≤ e * ‖a.1‖) →
          ‖γ.map ((↑) : ℤ_[ℓ] → ℚ_[ℓ]) * u - u * γ.map ((↑) : ℤ_[ℓ] → ℚ_[ℓ])‖ ≤ B' * e := by
  have := T.free
  have := T.finite
  let b := Module.finBasis ℤ_[ℓ] O
  let J : O →+* E := j.codRestrict E mem
  have Jval (x) : (J x).1 = j x := rfl
  have Jsmul (t : ℤ_[ℓ]) (x) : J (t • x) = (t : ℚ_[ℓ]) • J x := Subtype.ext (smul t x)
  have Jsum (x) : J x = ∑ k, (b.repr x k : ℚ_[ℓ]) • J (b k) := by simp only [← Jsmul, ← map_sum, b.sum_repr]
  obtain ⟨bE, hb⟩ : ∃ bE : Module.Basis _ ℚ_[ℓ] E, ∀ k, bE k = J (b k) := by
    refine ⟨.mk (v := fun k => J (b k)) (.of_comp E.val.toLinearMap ((LinearIndependent.iff_fractionRing ℤ_[ℓ] ℚ_[ℓ]).1 ?_))
      fun a _ => ?_, Module.Basis.mk_apply _ _⟩
    · exact b.linearIndependent.map_injOn (⟨⟨j, j.map_add⟩, smul⟩ : O →ₗ[ℤ_[ℓ]] _) inj.injOn
    · obtain ⟨a', h, e⟩ := (Submodule.span_le (p := (Submodule.span ℚ_[ℓ] (Set.range fun k => J (b k))).map E.val.toLinearMap)).2
        (Set.range_subset_iff.2 fun x => ⟨J x, Jsum x ▸ Submodule.sum_mem _ fun k _ =>
          Submodule.smul_mem _ _ (Submodule.subset_span ⟨k, rfl⟩), Jval x⟩) (span a a.2)
      exact (Subtype.ext e : a' = a) ▸ h
  obtain ⟨D⟩ := T.nonempty_dual
  obtain ⟨C, C1, CN, Cj, Ca⟩ : ∃ C : ℝ, 1 ≤ C ∧ D.N ≤ C ∧ (∀ x, ‖j x‖ ≤ C) ∧
      ∀ a : E, ∃ (t : ℚ_[ℓ]) (x : O), t • J x = a ∧ ‖t‖ ≤ C * ‖a.1‖ := by
    obtain ⟨l, hl⟩ := E.val.toLinearMap.exists_leftInverse_of_injective (LinearMap.ker_eq_bot.2 Subtype.val_injective)
    obtain ⟨C₀, -, bound⟩ := SemilinearMapClass.bound_of_continuous _
      (bE.equivFun.toLinearMap ∘ₗ l).continuous_of_finiteDimensional
    obtain ⟨C, hC⟩ := Finset.exists_le ({1, (D.N : ℝ), ∑ k, ‖j (b k)‖, C₀} : Finset ℝ)
    refine ⟨C, hC _ (by simp), hC _ (by simp), fun x => ?_, fun a => ?_⟩
    · rw [← b.sum_repr x, map_sum]
      refine (norm_sum_le_of_le _ fun k _ => ?_).trans (hC (∑ k, ‖j (b k)‖) (by simp))
      rw [smul, norm_smul]; exact mul_le_of_le_one_left (norm_nonneg _) (b.repr x k).2
    have := T.nontrivial
    have := b.index_nonempty
    obtain ⟨k, max⟩ := Finite.exists_max fun k => ‖bE.repr a k‖
    choose s hs using fun l => show ∃ s : ℤ_[ℓ], bE.repr a k * s = bE.repr a l from
      ⟨⟨bE.repr a l / bE.repr a k, by rw [norm_div]; exact div_le_one_of_le₀ (max l) (norm_nonneg _)⟩,
        mul_div_cancel_of_imp' fun e => by simpa [e] using max l⟩
    refine ⟨bE.repr a k, ∑ l, s l • b l, by simp only [map_sum, Jsmul, Finset.smul_sum, smul_smul, hs, ← hb, bE.sum_repr], ?_⟩
    have := bound a.1
    rw [LinearMap.comp_apply, show l a.1 = a from LinearMap.congr_fun hl a] at this
    exact (norm_le_pi_norm (bE.equivFun a) k).trans (this.trans (by gcongr; exact hC _ (by simp)))
  have C3 : C ≤ C ^ 3 := le_self_pow₀ C1 (by norm_num)
  refine ⟨5 * C ^ 3, by linarith, ?_⟩
  rintro n B B' δ c ε ⟨⟨m, m0, mB, one, mul⟩, ⟨m', z, m0', mB', tr⟩, m'', r, x, y, m0'', mB'', sum, sp⟩ hB' hδ δ1
  have B1 : 1 ≤ B := le_trans (by exact_mod_cast m0) mB
  have big (s t : ℕ) (hs : s ≤ 3) (ht : t ≤ 3) : 2 * (C ^ s * B ^ t) ≤ B' ∧ C ^ s * B ^ t ≤ B' := by
    have : C ^ s * B ^ t ≤ C ^ 3 * B ^ 3 := by gcongr
    have : 0 ≤ C ^ s * B ^ t := by positivity
    constructor <;> linarith
  have nm := @norm_mem ℓ _ ι _ _ n
  have η0 : 0 ≤ ((ℓ : ℝ) ^ n)⁻¹ := by positivity
  generalize hη : ((ℓ : ℝ) ^ n)⁻¹ = η at *
  have small (s t : ℕ) (hs : s ≤ 3) (ht : t ≤ 3) : C ^ s * B ^ t * η ≤ δ :=
    (mul_le_mul_of_nonneg_right (big s t hs ht).2 η0).trans hδ
  have ηδ : η ≤ δ := by simpa using small 0 0
  obtain ⟨φ, hφ⟩ : ∃ φ : E →ₗ[ℚ_[ℓ]] Matrix ι ι ℚ_[ℓ], ∀ x, up (T.app c x) = (m : ℚ_[ℓ]) • φ (J x) := by
    refine ⟨(m : ℚ_[ℓ])⁻¹ • bE.constr ℚ_[ℓ] fun k => up (T.app c (b k)), fun x => ?_⟩
    rw [LinearMap.smul_apply, smul_inv_smul₀ (by exact_mod_cast m0.ne'), Jsum, map_sum]
    simp only [map_smul, ← hb, bE.constr_basis, ← up_smul, ← map_sum]
    conv_lhs => rw [← b.sum_repr x]
    congr 1; ext1
    simp only [app, map_apply, Matrix.sum_apply, Finset.sum_mul, map_sum, smul_mul_assoc, map_smul, Matrix.smul_apply]
  have φle (x) : ‖φ (J x)‖ ≤ B := (le_of_smul (ℓ := ℓ) m0 mB (by rw [← hφ]; exact norm_up _)).trans_eq (mul_one B)
  refine ⟨φ, fun a => ?_, fun a => ?_, ?_, fun a a' => ?_, fun γ g g' inv e a a' rel => ?_, fun γ com u e hu hc => ?_⟩
  · obtain ⟨t, x, e, le⟩ := Ca a
    calc ‖φ a‖ = ‖t‖ * ‖φ (J x)‖ := by rw [← e, map_smul, norm_smul]
      _ ≤ C * ‖a.1‖ * B := by gcongr; exact φle x
      _ = C ^ 1 * B ^ 1 * ‖a.1‖ := by ring
      _ ≤ _ := by gcongr; exact (big 1 1 (by omega) (by omega)).2
  · obtain ⟨t, x, e, le⟩ := Ca a
    have (y : O) : ‖(T.tr (y * x) : ℚ_[ℓ])‖ ≤ B * (η + B * (‖φ (J x)‖ + η)) := by
      have h₁ : ‖up (T.app c (z * y * x))‖ ≤ B * (‖φ (J x)‖ + η) := by
        refine le_of_smul (ℓ := ℓ) m0 mB ((norm_le_insert (up (T.app c (z * y)) * up (T.app c x)) _).trans (add_le_add ?_ ?_))
        · refine (mul_le (norm_up _) le_rfl).trans ?_
          rw [one_mul, hφ, norm_smul]; exact mul_le_of_le_one_left (norm_nonneg _) (Padic.norm_int_le_one m)
        · simpa only [map_sub, map_mul, up_zsmul] using nm (mul (z * y) x)
      have pos := (norm_nonneg _).trans h₁
      refine le_of_smul (ℓ := ℓ) m0' mB' ((norm_le_insert (up (T.app c (z * y * x))).trace _).trans ?_)
      rw [add_comm]
      refine add_le_add ?_ (IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg pos fun k _ => (norm_le_iff pos).1 h₁ k k)
      obtain ⟨s, e : (ℓ : ℤ_[ℓ]) ^ n * s = _⟩ := tr (y * x)
      have := congrArg ((↑) : ℤ_[ℓ] → ℚ_[ℓ]) e
      rw [zsmul_eq_mul, ← mul_assoc] at this
      push_cast at this
      rw [show (up (T.app c (z * y * x))).trace = ((T.app c (z * y * x)).trace : ℤ_[ℓ]) from
        (AddMonoidHom.map_trace PadicInt.Coe.ringHom _).symm, smul_eq_mul, ← this]
      simpa [hη] using mul_le_of_le_one_right η0 s.norm_le_one
    have : ‖j x‖ ≤ C * (B * (η + B * (‖φ (J x)‖ + η)) * C) := by
      refine le_of_smul (ℓ := ℓ) D.pos CN ?_
      rw [Int.cast_smul_eq_zsmul, ← map_zsmul, ← D.expand, map_sum]
      refine sum_le (by positivity) fun k => ?_
      rw [smul, norm_smul]; gcongr; exacts [this _, Cj _]
    have B0 : 0 ≤ B' := by have := (big 0 0 (by omega) (by omega)).2; linarith
    have a1 := mul_le_mul_of_nonneg_right (big 2 2 (by omega) (by omega)).1 (norm_nonneg (φ a))
    have a2 : C ^ 3 * (B + B ^ 2) * η ≤ 1 / 2 := by
      have : C ^ 3 * (B + B ^ 2) ≤ C ^ 3 * (B ^ 3 + B ^ 3) := by gcongr; exacts [le_self_pow₀ B1 (by omega), by omega]
      nlinarith
    have : ‖a.1‖ ≤ C ^ 2 * B ^ 2 * ‖φ a‖ + C ^ 2 * (B + B ^ 2) * η * ‖t‖ := by
      rw [← e, map_smul, norm_smul, Subalgebra.coe_smul, norm_smul, Jval]
      exact (mul_le_mul_of_nonneg_left this (norm_nonneg t)).trans_eq (by ring)
    have a3 := mul_le_mul_of_nonneg_left le (by positivity : 0 ≤ C ^ 2 * (B + B ^ 2) * η)
    have a4 := mul_le_mul_of_nonneg_right a2 (norm_nonneg a.1)
    linarith
  · refine (le_of_smul (ℓ := ℓ) m0 mB (a := η) ?_).trans (by simpa using small 0 1)
    simpa only [map_sub, up_zsmul, hφ, map_one, smul_sub] using nm one
  · obtain ⟨t, x, e, le⟩ := Ca a
    obtain ⟨t', x', e', le'⟩ := Ca a'
    have : ‖φ (J x) * φ (J x') - φ (J x * J x')‖ ≤ B * (B * η) := le_of_smul (ℓ := ℓ) m0 mB <| le_of_smul (ℓ := ℓ) m0 mB <| by
      simpa only [map_sub, map_mul, up_zsmul, hφ, smul_sub, smul_mul_assoc, mul_smul_comm] using nm (mul x x')
    calc _ = ‖t‖ * ‖t'‖ * ‖φ (J x) * φ (J x') - φ (J x * J x')‖ := by
          rw [← e, ← e', map_smul, map_smul, smul_mul_smul_comm, smul_mul_smul_comm, map_smul, ← smul_sub, norm_smul, norm_mul,
            norm_sub_rev]
      _ ≤ C * ‖a.1‖ * (C * ‖a'.1‖) * (B * (B * η)) := by gcongr
      _ = C ^ 2 * B ^ 2 * η * ‖a.1‖ * ‖a'.1‖ := by ring
      _ ≤ _ := by gcongr; exact small 2 2 (by omega) (by omega)
  · obtain ⟨t, x, ea, le⟩ := Ca a
    have ea' : a' = t • J (g * x * g') := Subtype.ext <| by
      rw [← mul_one a'.1, ← map_one j, ← inv, map_mul, ← mul_assoc, ← rel, ← ea]; simp [Jval]
    have : ‖up γ * φ (J x) - φ (J (g * x * g')) * up γ‖ ≤ B * η := le_of_smul (ℓ := ℓ) m0 mB <| by
      simpa only [map_sub, map_mul, hφ, smul_sub, smul_mul_assoc, mul_smul_comm] using nm (e x)
    calc ‖up γ * φ a - φ a' * up γ‖ = ‖t‖ * ‖up γ * φ (J x) - φ (J (g * x * g')) * up γ‖ := by
          rw [← ea, ea', map_smul, map_smul, mul_smul_comm, smul_mul_assoc, ← smul_sub, norm_smul]
      _ ≤ C * ‖a.1‖ * (B * η) := by gcongr
      _ = C ^ 1 * B ^ 1 * η * ‖a.1‖ := by ring
      _ ≤ _ := by gcongr; exact small 1 1 (by omega) (by omega)
  · obtain ⟨s, v, rfl, le⟩ : ∃ (s : ℚ_[ℓ]) (v : Matrix ι ι ℤ_[ℓ]), s • up v = u ∧ ‖s‖ ≤ ‖u‖ := by
      cases isEmpty_or_nonempty ι
      · exact ⟨0, 0, Subsingleton.elim _ _, by simp⟩
      obtain ⟨k, max⟩ := Finite.exists_max fun k : ι × ι => ‖u k.1 k.2‖
      exact ⟨u k.1 k.2, .of fun a b => ⟨u a b / u k.1 k.2, by rw [norm_div]; exact div_le_one_of_le₀ (max (a, b)) (norm_nonneg _)⟩,
        Matrix.ext fun a b => mul_div_cancel_of_imp' fun e => by simpa [e] using max (a, b), norm_entry_le_entrywise_sup_norm u⟩
    have se : ‖s‖ * η ≤ e := le_trans (by rw [mul_comm]; exact mul_le_mul ηδ le (norm_nonneg _) (η0.trans ηδ)) hu
    have e0 : 0 ≤ e := le_trans (by positivity) se
    obtain ⟨t, ht⟩ := sp v
    generalize hS : ∑ k, T.app c (x k) * v * T.app c (y k) = S at ht
    have h₁ : ‖s • up (γ * S - S * γ)‖ ≤ e := by
      rw [norm_smul]
      refine le_trans (mul_le_mul_of_nonneg_left (nm (mat_mem_iff.2 ?_)) (norm_nonneg _)) se
      rw [map_mul, map_mul, mat_mem_iff.1 ht, ← map_mul, ← map_mul, ← mat_mem_iff, Finset.mul_sum, Finset.sum_mul,
        ← Finset.sum_sub_distrib]
      exact sum_mem fun k _ => by simpa only [mul_smul_comm, smul_mul_assoc, smul_sub] using Submodule.smul_mem _ (t k) (com k)
    rw [map_sub, map_mul, map_mul, smul_sub, ← mul_smul_comm, ← smul_mul_assoc] at h₁
    have h₂ : ‖s • up (v * (∑ k, T.app c (x k) * T.app c (y k) - m • m'' • m • 1))‖ ≤ e := by
      rw [norm_smul]
      refine le_trans (mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)) se
      rw [map_mul]
      refine (mul_le (norm_up v) (nm ?_)).trans_eq (one_mul _)
      have : ∑ k, T.app c (x k * y k) = m'' • T.app c 1 := by
        ext1; simp only [app, map_apply, Matrix.sum_apply, ← map_sum, ← Finset.sum_mul, sum, Matrix.smul_apply, one_mul,
          ← zsmul_eq_mul, map_zsmul]
      convert add_mem (sum_mem (t := .univ) fun k _ => mul (x k) (y k)) (zsmul_mem (zsmul_mem one m'') m) using 1
      rw [Finset.sum_sub_distrib, ← Finset.smul_sum, this, smul_sub, smul_sub]; abel
    have h₃ : ‖∑ k, (s • up v * up (T.app c (x k)) - up (T.app c (x k)) * s • up v) * up (T.app c (y k))‖ ≤ e * C * 1 := by
      refine sum_le (by positivity) fun k => mul_le ?_ (norm_up _)
      rw [hφ, mul_smul_comm, smul_mul_assoc (m : ℚ_[ℓ]), ← smul_sub, norm_smul]
      exact (mul_le_of_le_one_left (norm_nonneg _) (Padic.norm_int_le_one m)).trans ((hc _).trans (by gcongr; exact Cj _))
    have h₄ : ‖s • up S - (m : ℚ_[ℓ]) • (m'' : ℚ_[ℓ]) • (m : ℚ_[ℓ]) • s • up v‖ ≤ e + e * C * 1 := by
      convert norm_sub_le_of_le h₂ h₃ using 2
      simp only [← hS, map_mul, map_sub, map_sum, up_zsmul, map_one, mul_sub, sub_mul, Finset.sum_sub_distrib, mul_smul_comm,
        smul_mul_assoc, Finset.mul_sum, ← Finset.smul_sum, mul_assoc, mul_one]
      module
    generalize s • up v = u at *
    have : ‖up γ * u - u * up γ‖ ≤ B * (B * (B * (e + 1 * (e + e * C * 1) + (e + e * C * 1) * 1))) := by
      refine le_of_smul (ℓ := ℓ) m0 mB (le_of_smul (ℓ := ℓ) m0'' mB'' (le_of_smul (ℓ := ℓ) m0 mB ?_))
      convert norm_add_le_of_le (norm_sub_le_of_le h₁ (mul_le (norm_up γ) h₄)) (mul_le h₄ (norm_up γ)) using 2
      simp only [mul_sub, sub_mul, mul_smul_comm, smul_mul_assoc]
      module
    refine this.trans (le_trans ?_ (mul_le_mul_of_nonneg_right hB' e0))
    have : 0 ≤ B ^ 3 * e := by positivity
    nlinarith

end Traced
end ShtukaTheory.Abelian.Order
