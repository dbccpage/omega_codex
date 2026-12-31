import Gln.Functoriality.SmallRank.AutomorphicForms.UnitaryLift.Main
import Gln.ForMathlib.Compatibility.MemLp

noncomputable section

open NumberField MeasureTheory Matrix Filter Topology UnitaryLift
open SymplecticTransfer (UniT supA eA rt schur lastZ normalizedHaar qv FSmooth IsCasselmanShalika δnh)
open AdelicSymplecticBasics (Fv)
open scoped Classical

namespace FontaineMazurTheory.Automorphy.Twists.Outer

variable {r : ℕ}

theorem lastEntry_eq_zero_of_schur_ne_zero {μ : Fin r → ℤ} {y : Fin r → ℂ} (hy : ∏ i, y i = 0) (h : schur μ y ≠ 0) : lastZ μ = 0 := by
  by_contra ne
  exact h (by rw [schur, hy, _root_.zero_zpow _ ne, zero_mul])

theorem eq_zero_of_schur_zero {μ : Fin r → ℤ} (hμ : ∀ i, 0 ≤ μ i) (h : schur μ 0 ≠ 0) : μ = 0 := by
  have eq := SymplecticTransfer.LC.schur_mul two_ne_zero μ 0
  simp only [Pi.zero_apply, mul_zero] at eq
  have one := congrArg norm ((mul_eq_right₀ h).1 eq.symm)
  rw [norm_zpow, norm_one, zpow_eq_one_iff_right₀ (norm_nonneg _) (by simp)] at one
  exact (Fintype.sum_eq_zero_iff_of_nonneg hμ).1 one

theorem norm_schur_le {m : Fin r → ℕ} (anti : Antitone fun i => (m i : ℤ)) (last : 0 ≤ lastZ fun i => (m i : ℤ))
    {y : Fin r → ℂ} (hy : ∀ i, ‖y i‖ ≤ 1) : ‖schur (fun i => m i) y‖ ≤ ∏ i, (2 ^ (2 * r * r) : ℝ) ^ m i := by
  have cont : Continuous (schur fun i => (m i : ℤ)) :=
    .mul (.zpow₀ (by fun_prop) _ fun _ => .inr last) (Continuous.matrix_det (continuous_matrix fun i j =>
      .if_const _ (MvPolynomial.continuous_eval _) continuous_const))
  have lim : Tendsto (fun (ε : ℝ) i => if y i = 0 then (ε : ℂ) else y i) (𝓝[>] 0) (𝓝 y) :=
    tendsto_nhdsWithin_of_tendsto_nhds (Continuous.tendsto' (continuous_pi fun i =>
      .if_const _ Complex.continuous_ofReal continuous_const) _ _ (by ext i; split_ifs with h <;> simp [h]))
  refine le_of_tendsto ((cont.tendsto y).comp lim).norm ?_
  filter_upwards [Ioo_mem_nhdsGT one_pos] with ε hε
  obtain ⟨π, le⟩ := UnitaryLift.KoikeCauchyDeterminant.sbd anti (y := fun i => if y i = 0 then (ε : ℂ) else y i)
    (fun i => by split_ifs with h; exacts [mod_cast hε.1.ne', h]) (P := 2 ^ ∑ i, m i) (one_le_pow₀ one_le_two) fun i => by
      have : m i + 1 ≤ 2 ^ ∑ i, m i := (Finset.single_le_sum (by simp) (Finset.mem_univ i)).trans_lt Nat.lt_two_pow_self
      simpa using (Nat.cast_le (α := ℝ)).2 this
  rw [Finset.prod_pow_eq_pow_sum, pow_right_comm]
  refine le.trans (mul_le_of_le_one_right (by positivity) (Finset.prod_le_one₀ (fun _ _ => by positivity) fun i _ => ?_))
  rw [zpow_natCast]
  refine pow_le_one₀ (norm_nonneg _) ?_
  split_ifs
  exacts [by simpa [abs_of_pos hε.1] using hε.2.le, hy _]

theorem tsum_prod_pow_le (ι : Type) [Fintype ι] {x : ℝ} (h0 : 0 ≤ x) (h : x ≤ 1 / 2) :
    ∑' m : ι → ℕ, ENNReal.ofReal (∏ i, x ^ m i) ≤ .ofReal (Real.exp (Fintype.card ι * (2 * x))) := by
  refine ENNReal.summable.tsum_le_of_sum_le fun s => ?_
  refine (Finset.sum_le_sum_of_subset (t := Fintype.piFinset fun i => s.image (· i)) fun m hm =>
    Fintype.mem_piFinset.2 fun i => Finset.mem_image_of_mem _ hm).trans ?_
  rw [← ENNReal.ofReal_sum_of_nonneg fun _ _ => by positivity, ← Finset.prod_univ_sum _ fun _ k => x ^ k,
    Real.exp_nat_mul, ← Finset.card_univ, ← Finset.prod_const]
  gcongr with i
  refine (sum_le_hasSum _ (fun _ _ => by positivity) (hasSum_geometric_of_lt_one h0 (by linarith))).trans
    (le_trans ?_ (Real.add_one_le_exp _))
  rw [inv_le_iff_one_le_mul₀ (by linarith)]; nlinarith

variable {E : Type} [Field E] [NumberField E] [IsCMField E] {v : V E}

theorem nonneg_of_dominant₂ {μ : LocalCocharacter r v} (h : IsDominantCocharacter μ) (w i) : 0 ≤ μ w i := (h w).2.trans (WhittakerFunctionals.lastEntry_le_of_antitone (h w).1 i)

def asaiRoot (y : Ov v → Fin r → ℂ) (i : Fin r × Fin r) : ℂ :=
  if Split v ∨ i.1 < i.2 then y (chosenPlaceAbove₂ v) i.1 * y (cO (chosenPlaceAbove₂ v)) i.2 else if i.1 = i.2 then y (chosenPlaceAbove₂ v) i.1 else 0

theorem norm_asaiRoot_le {y : Ov v → Fin r → ℂ} {b : ℝ} (h : ∀ w i, ‖y w i‖ ≤ b) (hb : b ≤ 1) (i) : ‖asaiRoot y i‖ ≤ b := by
  unfold asaiRoot
  split_ifs
  · rw [norm_mul]
    exact (mul_le_of_le_one_right (norm_nonneg _) ((h ..).trans hb)).trans (h ..)
  · exact h ..
  · exact norm_zero.trans_le ((norm_nonneg _).trans (h (chosenPlaceAbove₂ v) i.1))

def localFactor (t : Ov v → Fin (2 * r + 1) → ℂ) (y : Ov v → Fin r → ℂ) : ℂ :=
  (∏ i, (1 - asaiRoot y i)) / ∏ w, ∏ a, ∏ i, (1 - t w a * y w i)

@[simp] theorem localFactor_zero (t : Ov v → Fin (2 * r + 1) → ℂ) : localFactor t 0 = 1 := by
  simp [localFactor, asaiRoot]

theorem hasSum_localFactor {t : Ov v → Fin (2 * r + 1) → ℂ} {W : LocalOddUnitary r v → ℂ} (hW : UnitaryCasselmanShalikaFormula t W) {y : Ov v → Fin r → ℂ}
    (small : ∀ w a i, ‖t w a * y w i‖ < 1) :
    HasSum (fun μ => if IsDominantCocharacter μ then (δG μ : ℂ)⁻¹ * W (mG (tA μ)) * ∏ w, schur (μ w) (y w) else 0) (localFactor t y) := by
  have ne (μ : LocalCocharacter r v) : (δG μ : ℂ) ≠ 0 := mod_cast (δG_pos' μ).ne'
  by_cases split : Split v
  · obtain ⟨ht, val⟩ := (if_pos split).mp hW
    have other := (split_iff' (chosenPlaceAbove₂ v)).1 split
    let e (p : Dom r × Dom r) : LocalCocharacter r v := fun w => (if w = chosenPlaceAbove₂ v then p.1 else p.2).1
    have inj : Function.Injective e := fun p p' h => Prod.ext
      (Subtype.ext (by simpa [e] using congrFun h (chosenPlaceAbove₂ v))) (Subtype.ext (by simpa [e, other] using congrFun h (cO (chosenPlaceAbove₂ v))))
    refine (inj.hasSum_iff fun μ h => if_neg fun dom => h ⟨(⟨_, dom (chosenPlaceAbove₂ v)⟩, ⟨_, dom (cO (chosenPlaceAbove₂ v))⟩), funext fun w => by
      rcases placeOver_eq_or_eq_conj (chosenPlaceAbove₂ v) w with rfl | rfl <;> simp [e, other]⟩).1 ?_
    simp only [localFactor, asaiRoot, split, true_or, if_true, Fintype.prod_prod_type, prod_placesOver_of_split split (chosenPlaceAbove₂ v), (ht _ _).2]
    refine (stKoike r (t (chosenPlaceAbove₂ v)) (y (chosenPlaceAbove₂ v)) (y (cO (chosenPlaceAbove₂ v))) (fun a => (ht _ a).1)
      fun a i => ⟨small .., (ht _ a).2 ▸ small ..⟩).congr_fun fun p => ?_
    have dom : IsDominantCocharacter (e p) := fun w => Subtype.prop (p := fun μ => Antitone μ ∧ 0 ≤ lastZ μ) _
    simp only [Function.comp_apply, val, if_pos dom, inv_mul_cancel_left₀ (ne _)]
    simp [e, other, mul_assoc]
  · obtain ⟨z, ht, val⟩ := (if_neg split).mp hW
    let e (p : Dom r) : LocalCocharacter r v := fun _ => p.1
    have inj : Function.Injective e := fun p p' h => Subtype.ext (congrFun h (chosenPlaceAbove₂ v))
    refine (inj.hasSum_iff fun μ h => if_neg fun dom => h ⟨⟨_, dom (chosenPlaceAbove₂ v)⟩, funext fun w =>
      congrArg μ (placeOver_eq_of_not_split split ..)⟩).1 ?_
    have small' (a i) := small (chosenPlaceAbove₂ v) (ixE r a) i
    simp only [ht, uEig, Function.comp_apply, Equiv.symm_apply_apply] at small'
    have lin : ∏ i, (1 - y (chosenPlaceAbove₂ v) i) ≠ 0 := Finset.prod_ne_zero_iff.2 fun i _ h => by
      simpa [← sub_eq_zero.1 h] using small' (.inr ()) i
    have row (i) : ∏ j, (1 - asaiRoot y (i, j)) =
        (∏ j ∈ Finset.Ioi i, (1 - y (chosenPlaceAbove₂ v) i * y (chosenPlaceAbove₂ v) j)) * (1 - y (chosenPlaceAbove₂ v) i) := by
      rw [← Fintype.prod_ite_mem (Finset.Ioi i), ← Fintype.prod_ite_eq i fun _ => 1 - y (chosenPlaceAbove₂ v) i, ← Finset.prod_mul_distrib]
      refine Finset.prod_congr rfl fun j _ => ?_
      simp only [asaiRoot, split, false_or, conjPlaceOver_of_not_split split, Finset.mem_Ioi]
      split_ifs <;> first | omega | simp
    rw [localFactor, prod_placesOver_of_not_split split (chosenPlaceAbove₂ v), ← (ixE r).prod_comp, Fintype.prod_sum_type, Fintype.prod_unique (ι := Unit),
      Fintype.prod_prod_type]
    simp only [row, Finset.prod_mul_distrib, ht, uEig, Function.comp_apply, Equiv.symm_apply_apply, Sum.elim_inl,
      Sum.elim_inr, one_mul, mul_div_mul_right _ _ lin]
    refine (symplecticCauchyIdentity_holds r z (y (chosenPlaceAbove₂ v)) fun a => small' (.inl a)).congr_fun fun p => ?_
    have dom : IsDominantCocharacter (e p) := fun _ => p.2
    simp only [Function.comp_apply, val, if_pos dom, inv_mul_cancel_left₀ (ne _), prod_placesOver_of_not_split split (chosenPlaceAbove₂ v)]
    rfl

end FontaineMazurTheory.Automorphy.Twists.Outer
