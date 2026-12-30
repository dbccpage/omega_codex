import Gln.GaussianModel.SteinbergRankThree.Automorphic.GL3.ConverseTheorem.Family.ShearAverage.Defs
import Gln.GaussianModel.SteinbergRankThree.Automorphic.GL3.ConverseTheorem.Family.AdelicGroup
import Gln.GaussianModel.SteinbergRankThree.Automorphic.GL3.ConverseTheorem.Family.Smooth
import Gln.GaussianModel.SteinbergRankThree.Automorphic.GL3.ConverseTheorem.Family.Adeles

noncomputable section
namespace AutomorphicGLn.Family
open AutomorphicGLn.Statement AutomorphicGLn.Statement.Adelic MeasureTheory Matrix
open scoped Pointwise
set_option linter.unusedSectionVars false

variable {k : Type} [Field k] [NumberField k] [IsImaginaryQuadratic k] {n r m p₀ : ℕ} {ψ : AddChar (Adele k) Circle}
  {F W W' : G k n → ℂ} {y : ℝ}

theorem IsTest.compactWhittaker (hF : IsTest p₀ ψ y F) : IsCompactWhittaker ψ F :=
  ⟨hF.whittaker, hF.smooth.cont, hF.compactMod⟩

theorem IsCompactWhittaker.right (hF : IsCompactWhittaker ψ F) (a : G k n) : IsCompactWhittaker ψ (right a F) := by
  obtain ⟨C, hC, h⟩ := hF.compact
  refine ⟨fun u hu g => by simp only [Adelic.right, mul_assoc, hF.whittaker u hu], hF.continuous.comp (by fun_prop),
    (· * a⁻¹) '' C, hC.image (by fun_prop), fun g hg => ?_⟩
  obtain ⟨u, hu, h⟩ := h _ hg
  exact ⟨u, hu, _, h, by group⟩

theorem IsCompactWhittaker.smul (hF : IsCompactWhittaker ψ F) (c : ℂ) : IsCompactWhittaker ψ (c • F) := by
  obtain ⟨C, hC, h⟩ := hF.compact
  exact ⟨fun u hu g => by simp [hF.whittaker u hu, mul_left_comm], hF.continuous.const_smul c,
    C, hC, fun g hg => h g (right_ne_zero_of_mul hg)⟩

theorem IsCompactWhittaker.sum {ι : Type} (s : Finset ι) {f : ι → G k n → ℂ} (hf : ∀ i ∈ s, IsCompactWhittaker ψ (f i)) :
    IsCompactWhittaker ψ (∑ i ∈ s, f i) := by
  choose! C hC h using fun i hi => (hf i hi).compact
  rw [Finset.sum_fn]
  refine ⟨fun u hu g => ?_, continuous_finsetSum _ fun i hi => (hf i hi).continuous, _, s.isCompact_biUnion hC, fun g hg => ?_⟩
  · simpa only [Finset.mul_sum] using Finset.sum_congr rfl fun i hi => (hf i hi).whittaker u hu g
  · obtain ⟨i, hi, ne⟩ := Finset.exists_ne_zero_of_sum_ne_zero hg
    obtain ⟨u, hu, h⟩ := h i hi g ne
    exact ⟨u, hu, Set.mem_iUnion₂.2 ⟨i, hi, h⟩⟩

namespace Sharp

theorem isClosed_sat {C : Set (G k n)} (hC : IsCompact C) : IsClosed {g | ∃ u ∈ Uni k n, u * g ∈ C} := by
  convert (isClosed_Uni (k := k) (n := n)).mul_right_of_isCompact hC
  ext g
  constructor
  · rintro ⟨u, hu, h⟩
    exact ⟨u⁻¹, inv_mem hu, _, h, by group⟩
  · rintro ⟨u, hu, c, h, rfl⟩
    exact ⟨u⁻¹, inv_mem hu, by simpa⟩

theorem compactMod_derivs (h : CompactMod (Uni k n) F) (L) : CompactMod (Uni k n) (derivs L F) := by
  obtain ⟨C, hC, h⟩ := h
  exact ⟨C, hC, fun g hg => support_derivs_subset (isClosed_sat hC) (fun g => h g) L hg⟩

theorem exists_norm {t : (Adele k)ˣ} (ht : IsInt t.1) :
    ∃ M : ℕ, 0 < M ∧ (M : ℝ) = ‖t.1.2‖⁻¹ ∧ IsInt ((M : Adele k) * t⁻¹.1) := by
  have pos (v) : ((ideleOrd t v).toNat : ℤ) = ideleOrd t v := by
    have := ht v
    rw [val_eq_ideleOrd, ← WithZero.exp_zero, WithZero.exp_le_exp] at this
    omega
  have hN (v : Place k) : 0 < ResidueFieldSize v := Nat.pos_of_ne_zero (mt Ideal.absNorm_eq_zero_iff.1 v.ne_bot)
  refine ⟨∏ v ∈ (ideleOrd t).support, ResidueFieldSize v ^ (ideleOrd t v).toNat, Finset.prod_pos fun v _ => pow_pos (hN v) _, ?_, fun v => ?_⟩
  · rw [finNorm_eq_prod, Finsupp.prod, ← Finset.prod_inv_distrib, Nat.cast_prod]
    refine Finset.prod_congr rfl fun v _ => ?_
    rw [Nat.cast_pow, ← zpow_natCast, pos, _root_.zpow_neg, inv_inv]
  · have dvd : ResidueFieldSize v ^ (ideleOrd t v).toNat ∣ ∏ v ∈ (ideleOrd t).support, ResidueFieldSize v ^ (ideleOrd t v).toNat := by
      by_cases h : ideleOrd t v = 0
      · simp [h]
      · exact Finset.dvd_prod_of_mem _ (Finsupp.mem_support_iff.2 h)
    have h1 := (isMul_self (k := k) _).of_dvd dvd v
    have h2 : Valued.v ((ResidueFieldSize v : Adele k).2 v) ≤ WithZero.exp (-1 : ℤ) := by
      have lt := (val_natCast_lt_one_iff (v := v) (q := ResidueFieldSize v)).2 (Nat.minFac_dvd _)
      rw [← WithZero.exp_log (val_natCast_ne_zero (hN v).ne' v)] at lt ⊢
      rw [← WithZero.exp_zero, WithZero.exp_lt_exp] at lt
      rw [WithZero.exp_le_exp]
      omega
    have h3 : Valued.v (((ResidueFieldSize v ^ (ideleOrd t v).toNat : ℕ) : Adele k).2 v) ≤ Valued.v (t.1.2 v) := by
      rw [Nat.cast_pow, Prod.pow_snd, fin_pow_apply, map_pow, val_eq_ideleOrd]
      refine (pow_le_pow_left' h2 _).trans ?_
      rw [← WithZero.exp_nsmul, nsmul_eq_mul, pos, mul_neg_one]
    rw [Prod.snd_mul, fin_mul_apply, map_mul]
    refine (mul_le_mul' (h1.trans h3) le_rfl).trans ?_
    rw [← map_mul, ← fin_mul_apply, ← Prod.snd_mul, Units.mul_inv]
    simp

theorem exists_residue {x : Adele k} (hx : IsInt x) {M : ℕ} (hM : 0 < M) :
    ∃ a : ℕ × ℕ, a.1 < M ∧ a.2 < M ∧ IsMul M (x - ((a.1 : Adele k) + (a.2 : Adele k) * principal k (intGen k))) := by
  obtain ⟨a, ha⟩ := hx.exists_sub_isMul hM.ne'
  obtain ⟨i, j, rfl⟩ := exists_int_coords a
  have div (i : ℤ) : ∃ (a : ℕ) (b : ℤ), a < M ∧ i = a + M * b := by
    have h : (0 : ℤ) < M := by exact_mod_cast hM
    have := Int.emod_nonneg i h.ne'
    have := Int.emod_lt_of_pos i h
    have := Int.emod_add_mul_ediv i M
    exact ⟨(i % M).toNat, i / M, by omega, by omega⟩
  obtain ⟨a, a', h, rfl⟩ := div i
  obtain ⟨b, b', h', rfl⟩ := div j
  refine ⟨(a, b), h, h', ?_⟩
  convert ha.add ((isMul_self M).mul_right ((isInt_intCast a').add ((isInt_intCast b').mul
    (isInt_principal_iff.2 ⟨intGen k, rfl⟩)))) using 1
  simp only [NumberField.RingOfIntegers.coe_eq_algebraMap, map_add, map_mul, map_intCast]
  push_cast
  ring

theorem isInt_mul_inv {a b : G k n} {M : ℕ} (hM : M ≠ 0) (h : ∀ i j, IsMul M (a i j - b i j))
    (hb : ∀ i j, IsInt ((M : Adele k) * (b⁻¹ : G k n) i j)) (i j) : IsInt ((a * b⁻¹ : G k n) i j) := by
  have : (a * b⁻¹).1 = 1 + (a.1 - b.1) * (b⁻¹).1 := by rw [sub_mul, Units.mul_inv, Units.val_mul, add_sub_cancel]
  rw [this, Matrix.add_apply, mul_apply]
  refine (isInt_of_mem_maximalCompact (one_mem _) i j).add (.sum fun l _ => ?_)
  obtain ⟨z, hz, e⟩ := (isMul_iff_exists hM).1 (h i l)
  rw [Matrix.sub_apply, e, mul_comm _ z, mul_assoc]
  exact hz.mul (hb l j)

theorem exists_translates (y : ℝ) : ∃ A : Finset (G k n), A.card ≤ (⌊Real.exp y⌋₊ + 1) ^ (2 * n * n + 1) ∧
    ∀ g ∈ supp k n y, ∃ a ∈ A, g * a ∈ supp k n 0 := by
  classical
  set R := ⌊Real.exp y⌋₊ + 1
  let P (l : Fin R × (Fin n → Fin n → Fin R × Fin R)) (b : G k n) : Prop := ∀ i j,
    IsInt (((l.1 : ℕ) : Adele k) * (b⁻¹ : G k n) i j) ∧
      IsMul l.1 (b i j - (((l.2 i j).1.1 : Adele k) + ((l.2 i j).2.1 : Adele k) * principal k (intGen k)))
  refine ⟨Finset.univ.image fun l => (Classical.epsilon (P l))⁻¹ * atInfinity (infPart (Classical.epsilon (P l))),
    Finset.card_image_le.trans (le_of_eq (by simp; ring)), ?_⟩
  rintro _ ⟨u, hu, t, κ, hκ, rfl, ht, hy⟩
  obtain ⟨M, hM, eM, int⟩ := exists_norm (t := ∏ i, t i) (by rw [Units.coe_prod]; exact .prod fun i _ => (ht i).1)
  have lt : M < R := Nat.lt_succ_of_le (Nat.le_floor (by
    rw [eM, Units.coe_prod, finNorm_prod]
    exact inv_le_of_inv_le₀ (Real.exp_pos _) (by rwa [← Real.exp_neg])))
  have inv (j) : IsInt ((M : Adele k) * (t j)⁻¹.1) := by
    convert int.mul (IsInt.prod (s := Finset.univ.erase j) fun i _ => (ht i).1) using 1
    rw [mul_assoc, ← Units.coe_prod, ← Units.val_mul, ← Finset.prod_erase_mul _ _ (Finset.mem_univ j)]
    congr 2
    group
  choose a h1 h2 ha using fun i j => exists_residue ((ht i).1.mul (isInt_of_mem_maximalCompact hκ i j)) hM
  let l : Fin R × (Fin n → Fin n → Fin R × Fin R) := (⟨M, lt⟩, fun i j => (⟨_, (h1 i j).trans lt⟩, ⟨_, (h2 i j).trans lt⟩))
  have p : P l (torus t * κ) := fun i j => ⟨by
    rw [_root_.mul_inv_rev, ← map_inv, mul_torus_apply, mul_left_comm]
    exact (isInt_of_mem_maximalCompact (inv_mem hκ) i j).mul (inv j), by rw [torus_mul_apply]; exact ha i j⟩
  have p' := Classical.epsilon_spec ⟨_, p⟩
  refine ⟨_, Finset.mem_image_of_mem _ (Finset.mem_univ l), ?_⟩
  generalize Classical.epsilon (P l) = b at p'
  have ord : ∀ v, HasOrder (torus t * κ * b⁻¹) v 0 := forall_hasOrder_iff.2
    ⟨isInt_mul_inv hM.ne' (fun i j => by simpa only [sub_sub_sub_cancel_right] using (p i j).2.sub (p' i j).2) fun i j => (p' i j).1, by
      rw [_root_.mul_inv_rev, inv_inv]
      exact isInt_mul_inv hM.ne' (fun i j => by simpa only [sub_sub_sub_cancel_right] using (p' i j).2.sub (p i j).2)
        fun i j => (p i j).1⟩
  let t' (i) : (Adele k)ˣ := MulEquiv.prodUnits.symm ((MulEquiv.prodUnits (t i)).1, 1)
  have ht' (i) : (t' i).1 = ((t i).1.1, 1) := rfl
  have e : torus t' = atInfinity (infPart (torus t)) := by
    refine Units.ext (Matrix.ext fun i j => ?_)
    rw [atInfinity_apply, infPart_apply, torus_apply, torus_apply, one_apply]
    split_ifs <;> rfl
  refine ⟨u, hu, t', (torus t')⁻¹ * (torus t * κ * b⁻¹) * atInfinity (infPart b), ⟨?_, fun v => (ord v).of_agree ?_⟩, by group,
    fun i => ⟨fun v => by simp [ht'], (ht i).2⟩, by simp [ht']⟩
  · convert hκ.1 using 2
    simp only [e, map_mul, map_inv, infPart_atInfinity]
    group
  · simp only [agree_some_iff, e, map_mul, map_inv, locPart_atInfinity]
    group

variable (k n) in
theorem exists_closed_count : ∃ C ≥ (0 : ℝ), ∀ y ≥ 0, ∃ Z : Set (G k n), IsClosed Z ∧ supp k n y ⊆ Z ∧
    (∀ u ∈ Uni k n, ∀ g ∈ Z, u * g ∈ Z) ∧ ∀ (H : Subgroup (G k n)) (g : G k n), ∃ s : Finset (Cosets H),
      s.card ≤ Real.exp (C * (y + 1)) ∧ ∀ c : Cosets H, c.out.1 * g ∈ Z → c ∈ s := by
  classical
  obtain ⟨C, hC, h⟩ := exists_compact_supp (k := k) (n := n) 0
  obtain ⟨M, hM⟩ := exists_card_cosets_le hC
  refine ⟨(2 * n * n + 1 : ℕ) + M, by positivity, fun y hy => ?_⟩
  obtain ⟨A, card, hA⟩ := exists_translates (k := k) (n := n) y
  refine ⟨⋃ a ∈ A, (· * a) ⁻¹' {g | ∃ u ∈ Uni k n, u * g ∈ C},
    isClosed_biUnion_finset fun a _ => (isClosed_sat hC).preimage (by fun_prop), fun g hg => ?_, fun u hu g hg => ?_, fun H g => ?_⟩
  · obtain ⟨a, ha, hg⟩ := hA g hg
    exact Set.mem_iUnion₂.2 ⟨a, ha, h _ hg⟩
  · obtain ⟨a, ha, u', hu', hg⟩ := Set.mem_iUnion₂.1 hg
    exact Set.mem_iUnion₂.2 ⟨a, ha, u' * u⁻¹, mul_mem hu' (inv_mem hu), by simpa [mul_assoc] using hg⟩
  have fin (a) := Set.finite_of_encard_le_coe (hM H (g * a))
  refine ⟨A.biUnion fun a => (fin a).toFinset, ?_, fun c hc => ?_⟩
  · have := Finset.card_biUnion_le_card_mul A (fun a => (fin a).toFinset) M fun a _ => by
      exact_mod_cast (fin a).encard_eq_coe_toFinset_card.symm.trans_le (hM H (g * a))
    refine (Nat.cast_le.2 (this.trans (Nat.mul_le_mul_right M card))).trans ?_
    rw [add_mul (_ : ℝ), Real.exp_add, Real.exp_nat_mul, Nat.cast_mul, Nat.cast_pow]
    gcongr
    · rw [Real.exp_add]
      push_cast
      nlinarith [Nat.floor_le (Real.exp_pos y).le, Real.add_one_le_exp 1, Real.add_one_le_exp y]
    · nlinarith [Real.add_one_le_exp (M * (y + 1)), M.cast_nonneg (α := ℝ)]
  · obtain ⟨a, ha, u, hu, hg⟩ := Set.mem_iUnion₂.1 hc
    exact Finset.mem_biUnion.2 ⟨a, ha, (fin a).mem_toFinset.2 ⟨u, hu, by simpa [mul_assoc] using hg⟩⟩

theorem norm_orbitSum_le_card {H : Subgroup (G k n)} {s : Finset (Cosets H)} {g : G k n} {A B : ℝ} (le : ∀ g, ‖F g‖ ≤ A)
    (card : s.card ≤ B) (h : ∀ c : Cosets H, F (c.out.1 * g) ≠ 0 → c ∈ s) : ‖orbitSum H F g‖ ≤ A * B := by
  rw [orbitSum, tsum_eq_sum (s := s) fun c hc => not_not.1 (mt (h c) hc)]
  refine (norm_sum_le_of_le _ fun c _ => le _).trans ?_
  rw [Finset.sum_const, nsmul_eq_mul, mul_comm]
  exact mul_le_mul_of_nonneg_left card ((norm_nonneg _).trans (le 1))

theorem isSmooth_orbitSum (H : Subgroup (G k n)) (hF : IsSmooth F) (cpt : CompactMod (Uni k n) F) :
    IsSmooth (orbitSum H F) ∧ ∀ L, derivs L (orbitSum H F) = orbitSum H (derivs L F) := by
  obtain ⟨e, he⟩ := hF.level
  have := isSmooth_tsum (f := fun (c : Cosets H) g => F (c.out.1 * g)) (e := e) (fun c => hF.left _)
    (fun c a ha g => by simp only [← mul_assoc, he a ha]) fun g => by
      obtain ⟨C, hC, hg⟩ := exists_compact_mem_nhds g
      exact ⟨C, hg, (finite_cosets H cpt hC).subset fun c ⟨x, h, h'⟩ => ⟨x, h', h⟩⟩
  simp only [derivs_left] at this
  exact this

theorem compactMod_of_supp (h : Function.support F ⊆ supp k n y) : CompactMod (Uni k n) F := by
  obtain ⟨C, hC, h'⟩ := exists_compact_supp (k := k) (n := n) y
  exact ⟨C, hC, fun g hg => h' g (h hg)⟩

end Sharp
open Sharp

variable (k n) in
theorem card_cosets_supp_le : ∃ C ≥ (0 : ℝ), ∀ y ≥ 0, ∀ (H : Subgroup (G k n)) (g : G k n), ∃ s : Finset (Cosets H),
    s.card ≤ Real.exp (C * (y + 1)) ∧ ∀ c : Cosets H, c.out.1 * g ∈ supp k n y → c ∈ s := by
  obtain ⟨C, hC, h⟩ := exists_closed_count k n
  refine ⟨C, hC, fun y hy H g => ?_⟩
  obtain ⟨Z, -, sub, -, h⟩ := h y hy
  obtain ⟨s, card, h⟩ := h H g
  exact ⟨s, card, fun c hc => h c (sub hc)⟩

variable (k n) in
theorem norm_orbitSum_le_exp : ∃ C ≥ (0 : ℝ), ∀ y ≥ 0, ∀ (H : Subgroup (G k n)) (F : G k n → ℂ) (A : ℝ),
    Function.support F ⊆ supp k n y → (∀ g, ‖F g‖ ≤ A) → ∀ g, ‖orbitSum H F g‖ ≤ A * Real.exp (C * (y + 1)) := by
  obtain ⟨C, hC, h⟩ := card_cosets_supp_le k n
  refine ⟨C, hC, fun y hy H F A sub le g => ?_⟩
  obtain ⟨s, card, h⟩ := h y hy H g
  exact norm_orbitSum_le_card le card fun c hc => h c (sub hc)

variable (k n) in
theorem tame_orbitSum_exp : ∃ C ≥ (0 : ℝ), ∀ y ≥ 0, ∀ (H : Subgroup (G k n)) (F : G k n → ℂ) (d : ℕ) (A : ℝ), IsSmooth F →
    Function.support F ⊆ supp k n y → Tame d A F →
    IsSmooth (orbitSum H F) ∧ Tame d (A * Real.exp (C * (y + 1))) (orbitSum H F) := by
  obtain ⟨C, hC, h⟩ := exists_closed_count k n
  refine ⟨C, hC, fun y hy H F d A sm sub tame => ?_⟩
  obtain ⟨Z, hZ, sub', -, h⟩ := h y hy
  obtain ⟨sm', der⟩ := Sharp.isSmooth_orbitSum H sm (Sharp.compactMod_of_supp sub)
  refine ⟨sm', fun L hL g => ?_⟩
  obtain ⟨s, card, h⟩ := h H g
  rw [der]
  exact norm_orbitSum_le_card (tame L hL) card fun c hc => h c (support_derivs_subset hZ (sub.trans sub') L hc)

end AutomorphicGLn.Family
