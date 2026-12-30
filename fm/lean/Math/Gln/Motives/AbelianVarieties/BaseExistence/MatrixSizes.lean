import Gln.Motives.AbelianVarieties.BaseExistence.Approximation

noncomputable section
namespace AbelianMotives.BaseExistence₄
open GaussianFoundations GaussianFoundations.Places GaussianFoundations.Motives GaussianFoundations.Motives.Fields NumberField MeasureTheory Filter Topology
open GaussianFoundations.Integers (Cover Realisation placesOver)
open Maass RankTwoForms.Planes
open GaussianFoundations.Large (Same)
variable {τ : Scale} {L : Lin} [World L] {K : Type} [Field K] [NumberField K] (W : AllFields τ L) (e : K →+* Qbar)
variable {W e} {V : InfinitePlace K → L.Div}

namespace Rule
variable {ι : τ → Type} {b : ∀ i, Matrix (ι i) (ι i) K} {c r : InfinitePlace K → ℝ} {η : τ → K} {A t : ℝ} {P : L.Div} {D : Spot K →₀ ℝ}

theorem const_le (A : ℝ) {δ : ℝ} (p : 0 < δ) : ∀ᶠ i in τ.𝒰, A ≤ Real.exp (δ * τ.N i) :=
  (Real.tendsto_exp_atTop.comp ((tendsto_natCast_atTop_atTop.comp τ.tendsto_N).const_mul_atTop p)).eventually_ge_atTop A

theorem house_le {y : K} {s : ℝ} (h : ∀ w : InfinitePlace K, w y ≤ s) : house y ≤ s :=
  (canonicalEmbedding.norm_le_iff ..).2 fun σ => by simpa using h (.mk σ)

theorem bound_mul (h : ∀ᶠ i in τ.𝒰, ∀ w : InfinitePlace K, w (η i) ≤ A * Real.exp (r w * τ.N i)) (l : ∀ w, r w + c w ≤ t)
    (inf : ∀ w : InfinitePlace K, ∀ s > c w, ∀ᶠ i in τ.𝒰, ∀ x y, w (b i x y) ≤ Real.exp (s * τ.N i)) :
    ∀ s > t, ∀ᶠ i in τ.𝒰, ∀ x y, house (η i * b i x y) ≤ Real.exp (s * τ.N i) := fun s k => by
  have p : 0 < (s - t) / 2 := by linarith
  filter_upwards [h, const_le A p, eventually_all.2 fun w => inf w (c w + (s - t) / 2) (by linarith)] with i h a m x y
  refine house_le fun w => ?_
  have n : (0 : ℝ) ≤ τ.N i := Nat.cast_nonneg _
  have u : w (η i) ≤ Real.exp ((s - t) / 2 * τ.N i) * Real.exp (r w * τ.N i) := (h w).trans (mul_le_mul_of_nonneg_right a (Real.exp_nonneg _))
  rw [map_mul]
  refine (mul_le_mul u (m w x y) (apply_nonneg w _) (by positivity)).trans ?_
  rw [← Real.exp_add, ← Real.exp_add, ← add_mul, ← add_mul]
  exact Real.exp_le_exp.2 (mul_le_mul_of_nonneg_right (by linarith [l w]) n)

theorem infty_apply (z) : W.infty.1 z = (Module.finrank ℚ K : ℝ) * ((W.wide e).div none).1 z := by rw [W.infty_eq e]; rfl

theorem size_infinite {y : τ → K} (a : Adm fun i => e (y i)) (h : ∀ s > t, ∀ᶠ i in τ.𝒰, house (y i) ≤ Real.exp (s * τ.N i)) :
    W.SizeOn {z | W.infty.1 z ≠ 0} (t • W.infty) fun i => e (y i) := by
  have d : (0 : ℝ) < Module.finrank ℚ K := Nat.cast_pos.2 Module.finrank_pos
  have ne {z} (m : W.infty.1 z ≠ 0) : ((W.wide e).div none).1 z ≠ 0 := right_ne_zero_of_mul (infty_apply (W := W) (e := e) z ▸ m)
  refine (AllFields.SizeOn.of_abs (Z := {z | W.infty.1 z ≠ 0}) e a (.single none (t * Module.finrank ℚ K)) ?_).mono_on le_rfl fun z m => ?_
  · rintro (_ | 𝔭) ⟨z, m, k⟩ s l
    · rw [Finsupp.single_eq_same] at l
      refine (h (s / Module.finrank ℚ K) ((lt_div_iff₀ d).2 l)).mono fun i h => (pow_le_pow_left₀ (house_nonneg _) h _).trans_eq ?_
      rw [← Real.exp_nat_mul]
      congr 1
      field_simp
    · have := (AllFields.divisor_apply k (.single none 1)).symm.trans (AllFields.divisor_apply (ne m) (.single none 1))
      rw [Finsupp.single_eq_same, Finsupp.single_eq_of_ne (Option.some_ne_none _), zero_mul, one_mul] at this
      exact absurd this.symm (ne m)
  · rw [AllFields.divisor_apply (ne m), Finsupp.single_eq_same, mul_assoc, ← infty_apply]
    exact le_rfl

theorem size_finite {y : τ → K} (a : Adm fun i => e (y i)) (h : ∀ 𝔭, ∀ s > D (some 𝔭), ∀ᶠ i in τ.𝒰, Spot.abs (some 𝔭) (y i) ≤ Real.exp (s * τ.N i)) :
    W.SizeOn {z | W.infty.1 z = 0} ((W.wide e).divisor D) fun i => e (y i) := by
  have d : (0 : ℝ) < Module.finrank ℚ K := Nat.cast_pos.2 Module.finrank_pos
  refine AllFields.SizeOn.of_abs e a D ?_
  rintro (_ | 𝔭) ⟨z, m, k⟩
  · exact absurd ((infty_apply (W := W) (e := e) z).symm.trans m) (mul_ne_zero d.ne' k)
  · exact h 𝔭

theorem entries_size (adm : Entries Adm fun i => (b i).map e) (z : D none = 0)
    (fin : ∀ 𝔭, ∀ s > D (some 𝔭), ∀ᶠ i in τ.𝒰, ∀ x y, Spot.abs (some 𝔭) (b i x y) ≤ Real.exp (s * τ.N i))
    (p : 0 ≤ P) (h : W.SizeOn {z | W.infty.1 z = 0} P fun i => e (η i))
    (inf : ∀ s > t, ∀ᶠ i in τ.𝒰, ∀ x y, house (η i * b i x y) ≤ Real.exp (s * τ.N i)) :
    Entries (W.Size ((W.wide e).divisor D + P + t • W.infty)) fun i => e (η i) • (b i).map e := fun x k => by
  obtain ⟨y, m⟩ := (k.mono fun i ⟨u, v, k⟩ => (⟨_, k, u, v, rfl⟩ : ∃ y, e (η i) * e y = x i ∧ ∃ u v, b i u v = y)).choice
  have a : Adm fun i => e (y i) := adm (m.mono fun i ⟨_, u, v, k⟩ => ⟨u, v, congrArg e k⟩)
  have f := h.mul (size_finite (W := W) a fun 𝔭 s l => ((fin 𝔭 s l).and m).mono fun i ⟨s, _, u, v, k⟩ => k ▸ s u v)
  have g := size_infinite (W := W) (e := e) (y := fun i => η i * y i) (t := t) (f.adm.congr (.of_forall fun i => (map_mul ..).symm))
    fun s l => ((inf s l).and m).mono fun i ⟨s, _, u, v, k⟩ => k ▸ s u v
  refine ((f.glue (g.congr (.of_forall fun i => map_mul ..))) fun w _ => ?_).congr (m.mono fun _ h => h.1)
  by_cases n : W.infty.1 w = 0
  · refine .inl ⟨n, ?_⟩
    change P.1 w + ((W.wide e).divisor D).1 w ≤ ((W.wide e).divisor D).1 w + P.1 w + t * W.infty.1 w
    rw [n]
    linarith
  · refine .inr ⟨n, ?_⟩
    change t * W.infty.1 w ≤ ((W.wide e).divisor D).1 w + P.1 w + t * W.infty.1 w
    have q : (0 : ℝ) ≤ P.1 w := p w
    rw [AllFields.divisor_apply (v := none) (right_ne_zero_of_mul (infty_apply (W := W) (e := e) w ▸ n)), z]
    linarith

variable {k T : ℕ} {ε : InfinitePlace K → τ → K}

theorem exp_le_one (i : τ) : Real.exp (-T * τ.N i) ≤ 1 :=
  Real.exp_le_one_iff.2 (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.2 (Nat.cast_nonneg _)) (Nat.cast_nonneg _))

open Classical in
theorem bound_near (h : Approx k T ε) (w) :
    ∀ᶠ i in τ.𝒰, ∀ w' : InfinitePlace K, w' (ε w i) ≤ 2 * Real.exp ((if w = w' then 0 else -T : ℝ) * τ.N i) := h.close.mono fun i h w' => by
  have h := h w w'
  have o := exp_le_one (T := T) i
  by_cases q : w = w'
  · rw [ite_eq_left q] at h ⊢
    have := w'.1.add_le (ε w i - 1) 1
    rw [sub_add_cancel, map_one] at this
    rw [zero_mul, Real.exp_zero]
    change w'.1 _ ≤ _ at h ⊢
    linarith
  · rw [ite_eq_right q] at h ⊢
    rw [sub_zero] at h
    linarith [Real.exp_nonneg (-T * τ.N i)]

theorem sq_sub_le (w : InfinitePlace K) {x j : K} {δ : ℝ} (o : δ ≤ 1) (l : w j ≤ 1) (h : w (x - j) ≤ δ) : w (j * j - x * x) ≤ 3 * δ := by
  have a := w.1.add_le (x - j + j) j
  have b := w.1.add_le (x - j) j
  rw [show j * j - x * x = -((x - j + j + j) * (x - j)) by ring]
  change w.1 _ ≤ _ at l h ⊢
  rw [w.1.map_neg, w.1.map_mul]
  exact mul_le_mul (by linarith) h (w.1.nonneg _) (by norm_num)

theorem bound_rest (h : Approx k T ε) : ∀ᶠ i in τ.𝒰, ∀ w' : InfinitePlace K,
    w' (1 - ∑ w, ε w i * ε w i) ≤ (Fintype.card (InfinitePlace K) * 3 : ℝ) * Real.exp (-T * τ.N i) := h.close.mono fun i h w' => by
  classical
  have q : 1 - ∑ w, ε w i * ε w i = ∑ w, ((if w = w' then 1 else 0) * (if w = w' then 1 else 0) - ε w i * ε w i) := by
    rw [Finset.sum_sub_distrib]
    congr 1
    simp
  rw [q]
  refine (w'.1.sum_le _ _).trans ((Finset.sum_le_card_nsmul _ _ (3 * Real.exp (-T * τ.N i)) fun w _ => ?_).trans_eq ?_)
  · refine sq_sub_le w' (exp_le_one i) ?_ (by convert h w w')
    split <;> simp
  · rw [nsmul_eq_mul, Finset.card_univ, mul_assoc]

theorem poles_nonneg (k) : 0 ≤ poles W k := fun z =>
  mul_nonneg (mul_nonneg (Nat.cast_nonneg k) (Real.log_nonneg one_le_two)) (W.splitting.div_nonneg _ z)

theorem poles_eq_zero (k) {z} (n : W.infty.1 z ≠ 0) : (poles W k).1 z = 0 :=
  mul_eq_zero_of_right _ (AllFields.eq_zero_of_inf ((inf_comm ..).trans (W.infty_inf_div _)) n)

theorem size_near (h : Approx k T ε) (w) : W.SizeOn {z | W.infty.1 z = 0} (poles W k) fun i => e (ε w i) := by
  refine (size_of_bound W e (c := 0) (h.integral w) fun s l => ?_).mono_on le_top fun z _ => by rw [zero_smul, add_zero]
  filter_upwards [bound_near h w, const_le 2 l] with i h a w'
  refine (h w').trans (le_trans ?_ a)
  have := exp_le_one (T := T) i
  split
  · simp
  · linarith

theorem size_rest (h : Approx k T ε) : W.SizeOn {z | W.infty.1 z = 0} (poles W k + poles W k) fun i => e (1 - ∑ w, ε w i * ε w i) := by
  have p := poles_nonneg (W := W) k
  have a : W.SizeOn {z | W.infty.1 z = 0} (poles W k + poles W k) fun _ => 1 := (AllFields.SizeOn.const 1).mono (add_nonneg p p)
  have b : W.SizeOn {z | W.infty.1 z = 0} (poles W k + poles W k) fun i => ∑ w, e (ε w i) * e (ε w i) :=
    SumClosed.sum (P := W.SizeOn {z | W.infty.1 z = 0} (poles W k + poles W k)) (f := fun w i => e (ε w i) * e (ε w i))
      fun w _ => (size_near h w).mul (size_near h w)
  exact (a.sub b).congr (.of_forall fun i => by simp only [map_sub, map_one, map_sum, map_mul])

theorem sum_apply {s : Finset (InfinitePlace K)} (U : InfinitePlace K → L.Div) (z) : (∑ w ∈ s, U w).1 z = ∑ w ∈ s, (U w).1 z := by
  rw [AddSubmonoidClass.coe_finsetSum, Finset.sum_apply]

theorem smul_sum_le (n : ∀ w, 0 ≤ V w) {s : Finset (InfinitePlace K)} (l : ∀ w, t ≤ c w) : t • ∑ w ∈ s, V w ≤ ∑ w ∈ s, c w • V w := by
  rw [Finset.smul_sum]
  exact Finset.sum_le_sum fun w _ z => mul_le_mul_of_nonneg_right (l w) (n w z)

theorem mor_smul (h : Parts W e V) {Q} (F : Frame W Q) {b : ∀ i, Matrix (Fin (Q i)) (Fin (Q i)) K} (adm : Entries Adm fun i => (b i).map e) (z : D none = 0)
    (fin : ∀ 𝔭, ∀ s > D (some 𝔭), ∀ᶠ i in τ.𝒰, ∀ x y, Spot.abs (some 𝔭) (b i x y) ≤ Real.exp (s * τ.N i))
    (inf : ∀ w : InfinitePlace K, ∀ s > c w, ∀ᶠ i in τ.𝒰, ∀ x y, w (b i x y) ≤ Real.exp (s * τ.N i))
    (p : 0 ≤ P) (s : W.SizeOn {z | W.infty.1 z = 0} P fun i => e (η i))
    (m : ∀ᶠ i in τ.𝒰, ∀ w : InfinitePlace K, w (η i) ≤ A * Real.exp (r w * τ.N i)) (l : ∀ w, r w + c w ≤ t) :
    (F.act fun i => e (η i) • (b i).map e).Mor 0 fun _ => (W.wide e).divisor D + P + t • ∑ w, V w :=
  mor_same (F.mor_act (entries_size adm z fin p s (bound_mul m l inf))) ((Same.refl _).add (h.same.smul t))

theorem act_eq (h : Approx k T ε) {Q} (F : Frame W Q) {a : ∀ i, Matrix (Fin (Q i)) (Fin (Q i)) Qbar} (adm : Entries Adm a) :
    F.act a = ∑ w, (GaussianVarieties.Pascal.num W fun i => e (ε w i)) * (F.act fun i => e (ε w i) • a i) + F.act fun i => e (1 - ∑ w, ε w i * ε w i) • a i := by
  have n (w) := (size_near (W := W) (e := e) h w).adm
  have q (w) : Entries Adm fun i => e (ε w i) • e (ε w i) • a i := (adm.smul (n w)).smul (n w)
  rw [Finset.sum_congr rfl fun w _ => (GaussianVarieties.Pascal.act_smul F (n w) (adm.smul (n w))).symm, ← F.toActs.act_sum q,
    ← F.act_add (.sum fun w _ => q w) (adm.smul (size_rest (W := W) (e := e) h).adm)]
  congr 1
  funext i
  simp only [smul_smul, ← Finset.sum_smul, ← add_smul, map_sub, map_one, map_sum, map_mul, add_sub_cancel, one_smul]

end Rule

theorem Parts.mor_act (h : Parts W e V) {Q} (F : Frame W Q) {b : ∀ i, Matrix (Fin (Q i)) (Fin (Q i)) K} (adm : Entries Adm fun i => (b i).map e)
    {D : Spot K →₀ ℝ} (z : D none = 0) {c : InfinitePlace K → ℝ}
    (fin : ∀ 𝔭, ∀ s > D (some 𝔭), ∀ᶠ i in τ.𝒰, ∀ x y, Spot.abs (some 𝔭) (b i x y) ≤ Real.exp (s * τ.N i))
    (inf : ∀ w : InfinitePlace K, ∀ s > c w, ∀ᶠ i in τ.𝒰, ∀ x y, w (b i x y) ≤ Real.exp (s * τ.N i)) :
    (F.act fun i => (b i).map e).Mor 0 fun _ => (W.wide e).divisor D + ∑ w, c w • V w := by
  classical
  obtain ⟨M, bd⟩ : ∃ M : ℕ, ∀ w, |c w| ≤ M := by
    obtain ⟨B, l⟩ := Finite.exists_le fun w => |c w|
    exact (exists_nat_ge B).imp fun M m w => (l w).trans m
  have lo (w) := neg_le_of_abs_le (bd w)
  have hi (w) := le_of_abs_le (bd w)
  obtain ⟨k, ε, a⟩ := exists_approx (τ := τ) (K := K) (2 * M + 1)
  have cast : ((2 * M + 1 : ℕ) : ℝ) = 2 * M + 1 := by push_cast; rfl
  have p := Rule.poles_nonneg (W := W) k
  have crude : (F.act fun i => (b i).map e).Mor 0 fun _ => (W.wide e).divisor D + 0 + (M : ℝ) • ∑ w, V w := by
    have := Rule.mor_smul (η := fun _ => 1) (A := 1) (r := 0) (t := M) h F adm z fin inf le_rfl (AllFields.SizeOn.const _) (.of_forall fun _ _ => by simp)
      fun w => by simpa using hi w
    simpa only [map_one, one_smul] using this
  have fine : (F.act fun i => (b i).map e).Mor 0 fun _ => (W.wide e).divisor D + (poles W k + poles W k) + ∑ w, c w • V w := by
    rw [Rule.act_eq (e := e) a F adm]
    refine .add (.sum fun w _ => ?_) ?_
    · have near := Rule.mor_smul (t := c w) h F adm z fin inf p (Rule.size_near a w) (Rule.bound_near a w) fun w' => by
        split
        · subst_vars; simp
        · linarith [lo w, hi w']
      refine GaussianVarieties.Pascal.mor_comp (h.mor (Nat.succ_pos _) a w) near ?_
      have l := Rule.smul_sum_le (t := c w - (2 * M + 1 : ℕ)) (c := c) (s := Finset.univ.erase w) h.nonneg fun w' => by linarith [lo w', hi w]
      rw [← Finset.add_sum_erase _ V (Finset.mem_univ w), ← Finset.add_sum_erase _ (fun w => c w • V w) (Finset.mem_univ w)]
      refine le_trans (le_of_eq ?_) (add_le_add le_rfl (add_le_add le_rfl l))
      module
    · have rest := Rule.mor_smul (t := -M) (r := fun _ => -(2 * M + 1 : ℕ)) h F adm z fin inf (add_nonneg p p) (Rule.size_rest a) (Rule.bound_rest a)
        fun w => by linarith [hi w]
      exact rest.mono (fun _ => le_rfl) fun _ => add_le_add le_rfl (Rule.smul_sum_le h.nonneg lo)
  refine (mor_inf crude fine).mono (fun _ => le_rfl) fun _ x => ?_
  change min (((W.wide e).divisor D).1 x + 0 + M * (∑ w, V w).1 x) (((W.wide e).divisor D).1 x + ((poles W k).1 x + (poles W k).1 x) + (∑ w, c w • V w).1 x) ≤
    ((W.wide e).divisor D).1 x + (∑ w, c w • V w).1 x
  by_cases n : W.infty.1 x = 0
  · have v (w) : (V w).1 x = 0 := le_antisymm ((h.le w x).trans_eq n) (h.nonneg w x)
    refine min_le_of_left_le (le_of_eq ?_)
    have s₁ : (∑ w, V w).1 x = 0 := (Rule.sum_apply ..).trans (Finset.sum_eq_zero fun w _ => v w)
    have s₂ : (∑ w, c w • V w).1 x = 0 := (Rule.sum_apply ..).trans (Finset.sum_eq_zero fun w _ => mul_eq_zero_of_right (c w) (v w))
    rw [s₁, s₂, mul_zero, add_zero]
  · refine min_le_of_right_le (le_of_eq ?_)
    rw [Rule.poles_eq_zero k n, add_zero, add_zero]

end AbelianMotives.BaseExistence₄
