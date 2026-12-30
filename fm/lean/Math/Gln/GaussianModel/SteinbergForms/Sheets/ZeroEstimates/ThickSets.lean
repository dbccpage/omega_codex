import Gln.GaussianModel.SteinbergForms.Sheets.ZeroEstimates.Defs
import Gln.GaussianModel.SteinbergForms.Sheets.Defs
import Gln.GaussianModel.SteinbergRankThree.PadicHalfSpace.Building.GeneralPoints
import Mathlib.Data.Int.CardIntervalMod
import Mathlib.RingTheory.RootsOfUnity.AlgebraicallyClosed

noncomputable section
namespace SteinbergForms.Sheets
open Filter SteinbergRankThree Finset Topology
open SteinbergRankThree.Half (Cl Coef)
open SteinbergRankThree.Datum (ℓ)
open SteinbergForms.Leaf (Roots)

variable [SteinbergRankThree.Datum] {I X : Type} [Fintype I] {l : Filter X} [l.NeBot] {B B' : Set Cl} {E E' Q : ℝ} {k j : ℕ}

theorem Thick.mono (h : Thick E B) (s : B ⊆ B') : Thick E B' := Frequently.mono h fun _ => .imp fun _ h t => (h t).imp_left (@s _)

omit [SteinbergRankThree.Datum] in
theorem exists_slack {ρ s : ℝ} (h : ρ < s) : ∃ ε > 0, ε ≤ 1 ∧ (1 + ε) * ρ ≤ s :=
  ((eventually_le_nhds one_pos).and ((Continuous.tendsto' (f := fun ε => (1 + ε) * ρ) (by fun_prop) 0 ρ (by simp)).eventually_le_const h)).exists_gt

theorem thick_of_kernel [Nonempty I] (z : I → X → Cl) (D : I → I → ℝ) (symm : ∀ i j, D i j = D j i) (p : ∀ i, 0 ≤ D i i)
    (mem : ∀ i, ∀ᶠ x in l, z i x ∈ B) (far : ∀ i j x, ∀ᶠ y in l, (ℓ : ℝ) ^ (-D i j) ≤ ‖z i y - z j x‖) (sum : ∀ i, ∑ j, D i j ≤ E * Fintype.card I) :
    Thick E B := by
  obtain ⟨x, m, f⟩ := exists_seq_of_forall_finset_exists (fun x => ∀ i, z i x ∈ B) (fun x y => ∀ i j, (ℓ : ℝ) ^ (-D i j) ≤ ‖z i y - z j x‖) fun s _ =>
    ((eventually_all.2 mem).and (s.eventually_all.2 fun x _ => eventually_all.2 fun i => eventually_all.2 (far i · x))).exists
  refine frequently_atTop.2 fun n => ⟨n * Fintype.card I, Nat.le_mul_of_pos_right _ Fintype.card_pos, ?_⟩
  have e : Fin (n * Fintype.card I) ≃ Fin n × I := Fintype.equivOfCardEq (by simp)
  refine ⟨fun s => z (e s).2 (x s), fun s => ⟨m _ _, le_trans (b := ∏ t ∈ {s}ᶜ, (ℓ : ℝ) ^ (-D (e s).2 (e t).2)) ?_ ?_⟩⟩
  · rw [← Real.rpow_sum_of_pos (one_pos.trans Bop.one_lt), Real.rpow_le_rpow_left_iff Bop.one_lt, sum_neg_distrib, neg_le_neg_iff]
    have := Fintype.sum_eq_add_sum_compl s fun t => D (e s).2 (e t).2
    rw [e.sum_comp fun t => D (e s).2 t.2, Fintype.sum_prod_type] at this
    simp only [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, Nat.cast_mul] at this ⊢
    linarith [p (e s).2, mul_le_mul_of_nonneg_left (sum (e s).2) n.cast_nonneg]
  · gcongr with t m
    obtain o | o := lt_or_gt_of_ne (show t ≠ s by simpa using m)
    · exact f _ _ o ..
    · rw [symm, norm_sub_rev]; exact f _ _ o ..

theorem eventually_tiny (p : 0 < Q) : ∀ᶠ k in atTop, (ℓ : ℝ)⁻¹ ^ ℓ ^ k < Q :=
  ((tendsto_pow_atTop_nhds_zero_of_lt_one (by simp) (inv_lt_one_of_one_lt₀ Bop.one_lt)).comp
    (tendsto_pow_atTop_atTop_of_one_lt (Fact.out : Nat.Prime ℓ).one_lt)).eventually_lt_const p

theorem eventually_level_mem (p : 0 < Q) : ∀ᶠ k in atTop, ∀ y, level k y ∈ discOf Q k ↔ ‖y‖ ≤ Q := (eventually_tiny p).mono fun k h y => by
  simpa only [max_le_iff, h.le, and_true, eq_iff_iff, discOf, Set.mem_ofPred] using congr($(max_norm_level k y) ≤ Q)

theorem level_far (h : (ℓ : ℝ)⁻¹ ^ ℓ ^ k < (ℓ : ℝ) ^ (-E)) {x y : Roots Cl} (f : (ℓ : ℝ) ^ (-E) ≤ ‖x - y‖) :
    (ℓ : ℝ) ^ (-(E / ℓ ^ k)) ≤ ‖level k x - level k y‖ := by
  refine le_of_pow_le_pow_left₀ (NeZero.ne (ℓ ^ k)) (norm_nonneg _) ?_
  rw [← Real.rpow_mul_natCast (by simp), Nat.cast_pow, neg_mul, div_mul_cancel₀ _ (NeZero.ne _)]
  simpa [level, div_sub_one] using (le_max_iff.1 ((le_max_of_le_left f).trans (max_norm_level k _).ge)).resolve_right h.not_ge

theorem exists_level (k : ℕ) {z : Cl} (h : ‖z - 1‖ < 1) : ∃ y, level k y = z :=
  let ⟨y, e⟩ := Roots.exists_apply_one h; ⟨(ℓ : ℚ_[ℓ]) ^ k • y, by simpa [level, NeZero.ne]⟩

theorem eventually_level_onto (p : 0 < Q) (l : Q < 1) : ∀ᶠ k in atTop, ∀ z ∈ discOf Q k, ∃ y, ‖y‖ ≤ Q ∧ level k y = z :=
  (eventually_level_mem p).mono fun k h z m => (exists_level (z := z) k ((pow_lt_one_iff_of_nonneg (norm_nonneg _) (NeZero.ne _)).1 (lt_of_le_of_lt m l))).imp
    fun y (e : _ = z) => ⟨(h y).1 (by rwa [e]), e⟩

theorem exists_roots {m : ℕ} (l : j + m < k) : ∃ Z : Finset Cl, ℓ ^ (m + 1) * (#Z * ℓ ^ j) = ℓ ^ k ∧ ∀ ζ ∈ Z, IsPrimitiveRoot ζ (ℓ ^ (k - j)) ∧
    ∃ u : ℚ_[ℓ], ‖u‖ = (ℓ : ℝ)⁻¹ ^ j ∧ ‖u - ℓ ^ j‖ ≤ (ℓ : ℝ)⁻¹ ^ (j + m) ∧ level k (u • Roots.unity) = ζ := by
  classical
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le (show j ≤ k by omega)
  rw [Nat.add_sub_cancel_left]
  have H (m : ℕ) : level d Roots.unity ^ m = 1 ↔ ℓ ^ d ∣ m := by
    rw [level, ← Roots.apply_nat_mul, Roots.unity_eq_one, norm_mul, ← le_div_iff₀ (by simp [NeZero.pos]), ← Int.natCast_dvd_natCast]
    simpa using Padic.norm_int_le_pow_iff_dvd (p := ℓ) m d
  have P : IsPrimitiveRoot _ _ := ⟨(H _).2 dvd_rfl, fun m => (H m).1⟩
  obtain ⟨n, e⟩ := Nat.exists_eq_add_of_le (show m + 1 ≤ d by omega)
  have c (a) : Nat.Coprime ℓ (1 + ℓ ^ (m + 1) * a) := by simp [pow_succ', mul_assoc]
  refine ⟨(range (ℓ ^ n)).image fun a => level d .unity ^ (1 + ℓ ^ (m + 1) * a), ?_, forall_mem_image.2 fun a _ =>
    ⟨P.pow_of_coprime _ ((c a).symm.pow_right _), (1 + ℓ ^ (m + 1) * a : ℕ) * ℓ ^ j, ?_, ?_, ?_⟩⟩
  · rw [card_image_of_injOn fun a x b y k => (P.pow (NeZero.pos _) (e ▸ pow_add ℓ (m + 1) n)).injOn_pow x y (by
      simpa only [pow_add _ 1, pow_mul, pow_one, mul_right_inj' (P.ne_zero (NeZero.ne _))] using k), card_range, e]; ring
  · rw [norm_mul, Padic.norm_natCast_eq_one_iff.2 (c a)]; simp
  · rw [show ((1 + ℓ ^ (m + 1) * a : ℕ) * ℓ ^ j - ℓ ^ j : ℚ_[ℓ]) = (ℓ * a : ℕ) * ℓ ^ (j + m) by push_cast; ring]
    grw [norm_mul, IsUltrametricDist.norm_natCast_le_one, one_mul, norm_pow, Padic.norm_p]
  · rw [level, level, ← Roots.apply_nat_mul]; generalize 1 + ℓ ^ (m + 1) * a = b; simp [pow_add, mul_assoc, NeZero.ne, mul_left_comm]

theorem norm_graph_le {u : ℚ_[ℓ]} (h : ‖u‖ = (ℓ : ℝ)⁻¹ ^ j) (y : Roots Cl) : ‖u • y‖ = ‖y‖ ^ ℓ ^ j := by
  rw [Roots.norm_smul (norm_pos_iff.1 (by simp [h, NeZero.pos])), h, ← Real.rpow_natCast ‖y‖]; simp

theorem eventually_graph_le (p : 0 < Q) : ∀ᶠ j in atTop, ∀ u : ℚ_[ℓ], ‖u‖ = (ℓ : ℝ)⁻¹ ^ j → ‖u • (Roots.unity : Roots Cl)‖ ≤ Q :=
  (((tendsto_pow_atTop_nhds_zero_of_lt_one (norm_nonneg _) (Roots.norm_lt_one (K := Cl) .unity)).comp
    (tendsto_pow_atTop_atTop_of_one_lt (Fact.out : Nat.Prime ℓ).one_lt)).eventually_le_const p).mono fun _ l _ h => (norm_graph_le h _).trans_le l

theorem exists_thick_spread {r : ℝ} (p : 0 < r) : ∀ᶠ E : ℝ in atTop, ∀ᶠ k in atTop, ∀ {X : Type} (l : Filter X) [l.NeBot] (y : X → Roots Cl) (B : Set Cl),
    (∀ a, ∀ᶠ b in l, r ≤ ‖y b - y a‖) → (∀ᶠ b in l, level k (y b) ∈ B) → Thick (E / ℓ ^ k) B := by
  have := NeZero.pos ℓ
  filter_upwards [eventually_ge_atTop 0, ((tendsto_rpow_atBot_of_base_gt_one _ Bop.one_lt).comp tendsto_neg_atTop_atBot).eventually_le_const p] with E q o
  filter_upwards [eventually_tiny (Q := (ℓ : ℝ) ^ (-E)) (by positivity)] with k h X l _ y B f m
  exact thick_of_kernel (I := Unit) (fun _ b => level k (y b)) (fun _ _ => E / ℓ ^ k) (fun _ _ => rfl) (fun _ => by positivity) (fun _ => m)
    (fun _ _ a => (f a).mono fun _ f => level_far h (o.trans f)) (by simp)

theorem norm_unit_smul {u : ℚ_[ℓ]} (h : ‖u‖ = 1) (y : Roots Cl) : ‖u • y‖ = ‖y‖ := by simpa using norm_graph_le (j := 0) h y

theorem le_norm_unity : (ℓ : ℝ) ^ (-2 : ℝ) ≤ ‖(Roots.unity : Roots Cl)‖ := by
  have e := Roots.size_unity (K := Cl)
  have : (ℓ : ℝ)⁻¹ ≤ 2⁻¹ := inv_anti₀ two_pos (mod_cast (Fact.out : Nat.Prime ℓ).two_le)
  rw [Roots.size] at e
  rw [← Real.le_logb_iff_rpow_le Bop.one_lt ((norm_nonneg _).lt_of_ne' fun z => by simp [z] at e)]; nlinarith

theorem thick_circles {M : ℝ} (pM : 1 ≤ M) : ∃ U : Finset ℚ_[ℓ], (∀ u ∈ U, ‖u‖ = 1) ∧ ∀ᶠ k in atTop, ∀ {X : Type} (l : Filter X) [l.NeBot] (y : X → Roots Cl)
    (B : Set Cl), (∀ b, ‖y b - .unity‖ ≤ radius M) → (∀ x, ∀ᶠ b in l, radius M ≤ ‖y b - x‖) → (∀ u ∈ U, ∀ᶠ b in l, level k (u • y b) ∈ B) →
    Thick (6 * ℓ * M / ℓ ^ k) B := by
  classical
  have pos := NeZero.pos ℓ
  have one := Bop.one_lt
  let m := ⌈M⌉₊
  let u (a : Fin (ℓ ^ m)) : ℚ_[ℓ] := (1 + ℓ * a : ℕ)
  have U (a) : ‖u a‖ = 1 := Padic.norm_natCast_eq_one_iff.2 (by simp)
  let D (a b : Fin (ℓ ^ m)) : ℝ := 2 * ℓ * ∑ t ∈ range (m + 1), if b ≡ a [MOD ℓ ^ t] then (ℓ : ℝ) ^ t else 0
  have le {a b : Fin (ℓ ^ m)} {t} (l : t ≤ m) (e : b ≡ a [MOD ℓ ^ t]) : 2 * ℓ * ℓ ^ t ≤ D a b := mul_le_mul_of_nonneg_left
    (le_trans (by simp [e]) (single_le_sum (fun _ _ => by positivity) (mem_range_succ_iff.2 l))) (by positivity)
  refine ⟨univ.image u, by simpa, ?_⟩
  filter_upwards [eventually_all.2 fun a => eventually_all.2 fun b => eventually_tiny (Q := (ℓ : ℝ) ^ (-D a b)) (by positivity)] with k h X l _ y B near far mem
  refine thick_of_kernel (fun a b => level k (u a • y b)) (D · · / ℓ ^ k) (fun a b => by simp only [D, Nat.ModEq.comm]) (fun _ => by positivity)
    (fun a => mem _ (by simp)) (fun a b x => (far ((u a)⁻¹ • u b • y x)).mono fun x' f => level_far (h a b) ?_) fun a => ?_
  · rw [← norm_unit_smul (U a), smul_sub, smul_inv_smul₀ (norm_pos_iff.1 (by simp [U]))] at f
    obtain rfl | ne := eq_or_ne a b
    · refine le_trans (Real.rpow_le_rpow_of_exponent_le one.le (neg_le_neg ?_)) f
      grw [← le le_rfl .rfl, Real.rpow_le_rpow_of_exponent_le one.le (Nat.le_ceil M), Real.rpow_natCast]
      exact le_mul_of_one_le_left (by positivity) (by linarith)
    have : ‖(u a - u b) • (Roots.unity : Roots Cl)‖ ≤ ‖u a • y x' - u b • y x‖ := by
      rw [show (u a - u b) • Roots.unity = u a • y x' - u b • y x + (u b • (y x - .unity) + u a • (.unity - y x')) by module]
      grw [IsUltrametricDist.norm_add_le_max, IsUltrametricDist.norm_add_le_max, norm_unit_smul (U _), norm_unit_smul (U _), norm_sub_rev Roots.unity, near, near]
      simpa
    refine le_trans ?_ this
    have z : (a - b : ℤ) ≠ 0 := by omega
    have e : u a - u b = ℓ * (a - b : ℤ) := by simp only [u]; push_cast; ring
    have d := padicValInt_dvd (p := ℓ) (a - b : ℤ)
    grw [e, Roots.norm_smul (mul_ne_zero (NeZero.ne _) (mod_cast z)), ← le_norm_unity, ← Real.rpow_mul (by simp), Real.rpow_le_rpow_left_iff one,
      ← le (t := padicValInt ℓ (a - b : ℤ)) ?_ (Nat.modEq_iff_dvd.2 (mod_cast d)), norm_mul, Padic.norm_eq_zpow_neg_valuation (Int.cast_ne_zero.2 z),
      Padic.valuation_intCast]
    · simp [mul_comm, mul_left_comm, mul_assoc]
    · have := Int.le_of_dvd (abs_pos.2 z) ((dvd_abs ..).2 d)
      exact (Nat.pow_le_pow_iff_right (a := ℓ) (mod_cast one)).1 (mod_cast this.trans (c := ((ℓ ^ m : ℕ) : ℤ)) (abs_le.2 (by omega)))
  · have H (t) (l : t ∈ range (m + 1)) : (∑ b : Fin (ℓ ^ m), if b ≡ a [MOD ℓ ^ t] then (ℓ : ℝ) ^ t else 0) = ℓ ^ m := by
      have d := pow_dvd_pow ℓ (mem_range_succ_iff.1 l)
      rw [← sum_range fun b => if b ≡ a [MOD ℓ ^ t] then (ℓ : ℝ) ^ t else 0, ← sum_filter, sum_const, ← Nat.count_eq_card_filter_range,
        Nat.count_modEq_card _ (NeZero.pos _), Nat.mod_eq_zero_of_dvd d]
      simp [d, NeZero.ne]
    rw [← sum_div, ← mul_sum, sum_comm, sum_eq_card_nsmul H, card_range, Fintype.card_fin, nsmul_eq_mul]
    push_cast; field_simp; linarith [Nat.ceil_lt_add_one (a := M) (by linarith)]

theorem thick_discs (Z : Finset Cl) (n : Cl → ℕ) (h : 1 < E * ∑ ζ ∈ Z, n ζ) :
    ∀ᶠ Θ : ℝ in atTop, Thick (E * Θ) {z | ∃ ζ ∈ Z, ‖z - ζ‖ ≤ (ℓ : ℝ) ^ (-(Θ / n ζ))} := by
  classical
  choose x g using Coef.exists_general
  have t := (tendsto_rpow_atBot_of_base_gt_one _ Bop.one_lt).comp tendsto_neg_atTop_atBot
  obtain ⟨C, pC, sep⟩ : ∃ C : ℝ, 0 ≤ C ∧ ∀ a b : Z, a ≠ b → (ℓ : ℝ) ^ (-C) < ‖a.1 - b‖ := ((eventually_ge_atTop 0).and (eventually_all.2 fun a =>
    eventually_all.2 fun b => eventually_all.2 fun n => t.eventually_lt_const (by simpa [sub_eq_zero] using n))).exists
  filter_upwards [eventually_ge_atTop 0, eventually_all.2 fun ζ : Z => eventually_ge_atTop (C * n ζ), eventually_all.2 fun ζ : Z =>
    (tendsto_id.const_mul_atTop (sub_pos.2 h)).eventually_ge_atTop (n ζ + C * ∑ ζ ∈ Z, n ζ)] with Θ pΘ deep big
  have card : Fintype.card (Σ ζ : Z, Fin (n ζ)) = ∑ ζ ∈ Z, n ζ := by simp [sum_attach]
  have : Nonempty (Σ ζ : Z, Fin (n ζ)) := Fintype.card_pos_iff.1 (card ▸ Nat.pos_of_ne_zero fun z => by norm_num [z] at h)
  have N (ζ : Z) : ‖(ℓ : Cl) ^ ⌈Θ / n ζ⌉₊‖ = (ℓ : ℝ) ^ (-(⌈Θ / n ζ⌉₊ : ℝ)) := by simp
  have le {a b : ℝ} (h : a ≤ b) := Real.rpow_le_rpow_of_exponent_le Bop.one_lt.le (neg_le_neg h)
  have S (ζ : Z) (𝕜) : ‖(ℓ : Cl) ^ ⌈Θ / n ζ⌉₊ * x 𝕜‖ ≤ (ℓ : ℝ) ^ (-(Θ / n ζ)) := by
    rw [norm_mul, N, ← coe_nnnorm, (g 𝕜).nnnorm, NNReal.coe_one, mul_one]; exact le (Nat.le_ceil _)
  refine thick_of_kernel (l := atTop) (I := Σ ζ : Z, Fin (n ζ)) (fun i (𝕜 : Coef) => ((ℓ : Cl) ^ ⌈Θ / n i.1⌉₊ : Cl) * x 𝕜 + i.1.1)
    (fun i j => C + if i.1 = j.1 then (⌈Θ / n i.1⌉₊ : ℝ) else 0) (fun _ _ => by grind) (fun _ => by positivity)
    (fun i => .of_forall fun 𝕜 => ⟨_, i.1.2, by rw [add_sub_cancel_right]; exact S ..⟩) (fun ⟨a, _⟩ ⟨b, o⟩ 𝕜 => ?_) fun ⟨a, o⟩ => ?_
  · filter_upwards [Coef.eventually_mem (a - (ℓ ^ ⌈Θ / n b⌉₊ * x 𝕜 + b))] with 𝕜' m
    rw [add_sub_assoc, ← coe_nnnorm, g 𝕜' _ (pow_mem (natCast_mem ..) _) _ m, NNReal.coe_max, coe_nnnorm, coe_nnnorm, N]
    split
    · exact le_max_of_le_left (le (by simpa))
    · refine le_max_of_le_right (le_of_not_ge fun k => (sep a b ‹_›).not_ge ?_)
      have := IsUltrametricDist.norm_add_le_max (a.1 - (ℓ ^ ⌈Θ / n b⌉₊ * x 𝕜 + b)) ((ℓ : Cl) ^ ⌈Θ / n b⌉₊ * x 𝕜)
      grw [k, S, le ((le_div_iff₀ (mod_cast o.pos)).2 (deep b)), add_zero, max_self] at this
      convert this using 2; ring
  · have p := o.pos
    have : n a * (⌈Θ / n a⌉₊ : ℝ) ≤ Θ + n a := by grw [Nat.ceil_lt_add_one (by positivity)]; field_simp; rfl
    rw [sum_add_distrib, sum_const, card_univ, card, Fintype.sum_sigma]
    simp only [sum_ite_irrel, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, mul_zero, Fintype.sum_ite_eq, id] at big ⊢
    linarith [big a]

theorem exists_graphs (d : ℕ) {δ c θ ε : ℝ} (pδ : 0 < δ) (pc : 0 < c) (pθ : 0 < θ) (pε : 0 < ε) (lε : ε ≤ 1) (pQ : 0 < Q) {p : ℕ → Prop}
    (h : ∃ᶠ j in atTop, p j) : ∃ J : Finset ℕ, (∀ j ∈ J, p j) ∧ ∀ᶠ k in atTop, ∀ᶠ Θ in atTop, ∀ T ρ, HarnackProperty (δ / ℓ ^ k) (discOf Q k) Θ T →
      (∀ j ∈ J, ∀ u : ℚ_[ℓ], ‖u‖ = (ℓ : ℝ)⁻¹ ^ j → ‖u - ℓ ^ j‖ ≤ (ℓ : ℝ)⁻¹ ^ (j + d) → IsPrimitiveRoot (level k (u • .unity)) (ℓ ^ (k - j)) →
        ∀ z ∈ discOf Q k, ‖z - level k (u • .unity)‖ ≤ (ℓ : ℝ) ^ (-(Θ / (c * ℓ ^ j))) → T Θ z ≤ ρ) → ∀ z ∈ discOf Q k, T θ z ≤ (1 + ε) * ρ := by
  classical
  have pos := NeZero.pos ℓ
  have prime : Nat.Prime ℓ := Fact.out
  obtain ⟨n, big⟩ := exists_nat_gt (32 * ℓ ^ (d + 1) * θ / (ε ^ 2 * δ * c))
  obtain ⟨J, sub, rfl⟩ := (Nat.frequently_atTop_iff_infinite.1 (h.and_eventually (eventually_graph_le pQ))).exists_subset_card_eq n
  refine ⟨J, fun j m => (sub m).1, ?_⟩
  filter_upwards [eventually_level_mem pQ, eventually_tiny pQ, J.eventually_all.2 fun j _ => eventually_gt_atTop (j + d)] with k lev tiny lt
  choose! Z card roots using fun j m => exists_roots (lt j m)
  have N {j} (m : j ∈ J) {ζ : Cl} (r : IsPrimitiveRoot ζ (ℓ ^ (k - j))) : ℓ ^ k / orderOf ζ = ℓ ^ j := by
    rw [← r.eq_orderOf, Nat.pow_div (by simp) pos, Nat.sub_sub_self (by have := lt j m; omega)]
  have H := thick_discs (E := ε ^ 2 * δ * c / (32 * θ * ℓ ^ k)) (J.biUnion Z) (ℓ ^ k / orderOf ·) (by
    have : #J * ℓ ^ k ≤ ℓ ^ (d + 1) * ∑ ζ ∈ J.biUnion Z, ℓ ^ k / orderOf ζ := by
      rw [sum_biUnion fun i a j b n => disjoint_left.2 fun ζ x y =>
        n (Nat.pow_right_injective prime.two_le ((N a (roots i a ζ x).1).symm.trans (N b (roots j b ζ y).1))), mul_sum]
      exact card_nsmul_le_sum _ _ _ fun j m => by rw [sum_eq_card_nsmul fun ζ r => N m (roots j m ζ r).1]; exact (card j m).ge
    generalize ∑ ζ ∈ _, ℓ ^ k / orderOf (ζ : Cl) = s at this
    rw [div_lt_iff₀ (by positivity)] at big
    grw [← show (#J * ℓ ^ k / ℓ ^ (d + 1) : ℝ) ≤ s by rw [div_le_iff₀' (by positivity)]; exact_mod_cast this]
    field_simp; linarith)
  filter_upwards [(tendsto_id.atTop_div_const pc).eventually H, eventually_ge_atTop (32 * θ / ε ^ 2),
    J.eventually_all.2 fun j _ => eventually_ge_atTop (c * ℓ ^ j)] with Θ H l deep T ρ har le
  refine har pθ pε lε (by grw [id, ← l]; field_simp; rfl) (by rw [id]; field_simp; rfl) (H.mono fun z ⟨ζ, b, d⟩ => ?_)
  obtain ⟨j, m, o⟩ := mem_biUnion.1 b
  obtain ⟨r, u, e, near, rfl⟩ := roots j m ζ o
  rw [N m r, id, div_div, Nat.cast_pow] at d
  suffices z ∈ discOf Q k from ⟨this, le j m u e near r z this d⟩
  obtain o | o := le_max_iff.1 (dist_triangle_max z (level k (u • .unity)) 1) <;> rw [dist_eq_norm, dist_eq_norm] at o <;> grw [discOf, Set.mem_ofPred, o]
  · grw [d, ← tiny, ← Real.rpow_neg_one]; gcongr; exacts [Bop.one_lt.le, (one_le_div (by positivity)).2 (deep j m)]
  · exact (lev _).2 ((sub m).2 u e)

end SteinbergForms.Sheets
