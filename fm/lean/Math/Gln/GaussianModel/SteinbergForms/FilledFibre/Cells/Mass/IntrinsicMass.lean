import Gln.GaussianModel.SteinbergForms.FilledFibre.Cells.Mass.LevelChange

noncomputable section
namespace SteinbergForms.Filling.Cells
open SteinbergRankThree.Half Filter Set SteinbergForms.Leaf Mass
open SteinbergRankThree.Datum (ℓ)
open scoped Pointwise MatrixGroups Topology

variable {ι : Type} [Fintype ι] {n k k' m m' : ℕ} {Θ θ θ' : ℝ}

theorem Mass.growth {a b : ℝ} (p : 0 ≤ a) (q : 0 ≤ b) (l : 1 ≤ Θ) (h : ∀ᶠ x : ℝ in atTop, a * (orders ι ⌊x⌋₊).card ≤ b * (orders ι ⌊Θ * x⌋₊).card) :
    a ≤ b * Θ ^ Fintype.card ι := by
  classical
  obtain ⟨x, x₁, h⟩ := (atTop_basis' 1).eventually_iff.1 h
  have big (j : ℕ) : x ≤ Θ ^ j * x := le_mul_of_one_le_left (by linarith) (one_le_pow₀ l)
  have low (j : ℕ) : a ^ j ≤ b ^ j * (orders ι ⌊Θ ^ j * x⌋₊).card := by
    induction j with
    | zero => simpa using ⟨0, by simp [orders]⟩
    | succ j i => grw [pow_succ', i, mul_left_comm, h (big j), pow_succ, pow_succ']; simp only [mul_assoc, le_rfl]
  have up (N) : (orders ι N).card ≤ (N + 1) ^ Fintype.card ι := by
    simpa using Finset.card_le_card_of_injOn (s := orders ι N) (t := Fintype.piFinset fun _ : ι => .Iic N) (⇑) (fun J m =>
      Fintype.mem_piFinset.2 fun i => Finset.mem_Iic.2 ((J.le_degree i).trans (by simpa [orders] using m))) DFunLike.coe_injective.injOn
  refine le_of_not_gt fun o => ?_
  have a₀ : 0 < a := lt_of_le_of_lt (by positivity) o
  obtain ⟨j, s⟩ := exists_pow_lt_of_lt_one (show 0 < 1 / (2 * x) ^ Fintype.card ι by positivity) ((div_lt_one a₀).2 o)
  refine s.not_ge ?_
  grw [div_pow, div_le_div_iff₀ (by positivity) (by positivity), low, up]
  push_cast
  grw [show (⌊Θ ^ j * x⌋₊ + 1 : ℝ) ≤ Θ ^ j * (2 * x) by linarith [big j, Nat.floor_le (a := Θ ^ j * x) (by positivity)]]
  apply le_of_eq; ring

variable [SteinbergRankThree.Datum] {P P' : Set (Pt n)} {ρ ρ' : ι → Pt n → ℝ} {Z Z' : ι → Pt n → Cl} {μ μ' : ℚ} {γ γ' : SL(n, ℚ_[ℓ])} {r r' : ι → ℝ}

theorem Expands.descends {ν : Type} [Fintype ν] {β : ν → _} {c C} (h : Expands P Z k β c C) (γ : SL(n, ℚ_[ℓ])) (r) : Descends (lat k γ) (γ • core P Z r) :=
  Mass.descends (U := core P Z r) (k := k) (fun z m w e => ⟨h.periodic z m.1 w e, fun i => by
    obtain ⟨F, E⟩ := Local.exists_of_mem_ring (h.Z_mem i)
    simpa only [← E, e] using m.2 i⟩) γ

omit [SteinbergRankThree.Datum] in
theorem Mass.eventually_least (o : θ ∈ Ioc 0 1) (l : ∀ i, r i ∈ Ioc 0 1) : ∀ᶠ s in 𝓝[>] 0, 0 < s ∧ (∀ i, r i ∈ Icc s 1) ∧ ∀ i, (θ • r) i ∈ Icc s 1 := by
  filter_upwards [self_mem_nhdsWithin, eventually_all.2 fun i => Ioc_mem_nhdsGT (mul_pos o.1 (l i).1)] with s p h
  exact ⟨p, fun i => ⟨(h i).2.trans (mul_le_of_le_one_left (l i).1.le o.2), (l i).2⟩, fun i => ⟨(h i).2, (mul_le_of_le_one_left (l i).1.le o.2).trans (l i).2⟩⟩

section
variable (o : θ ∈ Ioc 0 1) (o' : θ' ∈ Ioc 0 1) (l : ∀ i, r i ∈ Ioc 0 1) (l' : ∀ i, r' i ∈ Ioc 0 1) (Θ₁ : 1 ≤ Θ) (lt : θ' ^ Θ < θ)
include o o' l l' Θ₁ lt

theorem HasDegree.le (h : HasDegree P Z k m) (h' : HasDegree P' Z' k' m') (e : m = μ * ℓ ^ (k * (n * n))) (e' : m' = μ' * ℓ ^ (k' * (n * n)))
    (u : γ' • core P' Z' r' ⊆ γ • core P Z r) (w : γ • core P Z (θ • r) ⊆ γ' • core P' Z' (θ' • r')) : (μ : ℝ) ≤ μ' * Θ ^ Fintype.card ι := by
  obtain ⟨⟨ν, _, β, c, C, h⟩, ν', _, β', c', C', h'⟩ := And.intro h h'
  obtain ⟨s, ⟨p, a, b⟩, -, a', -⟩ := ((eventually_least o l).and (eventually_least o' l')).exists
  obtain ⟨K, le, le'⟩ := ((eventually_lat k γ).and (eventually_lat k' γ')).exists
  obtain ⟨⟨σ, _, _, R, i⟩, σ', _, _, R', i'⟩ := And.intro (exists_reps le) (exists_reps le')
  obtain ⟨A, A₀, H⟩ := R.induce (h.descends γ r) (h.descends γ (θ • r))
  obtain ⟨A', A'₀, H'⟩ := R'.induce (h'.descends γ' r') (h'.descends γ' (θ' • r'))
  obtain ⟨θ₀, θ'₀, C₁, C'₁, ℓ₀⟩ := And.intro o.1 (And.intro o'.1 (And.intro (h.one_le s) (And.intro (h'.one_le s) ell_gt_zero)))
  have E {m k N : ℕ} {μ : ℚ} (e : m = μ * ℓ ^ (k * (n * n))) (i : N * ℓ ^ (k * (n * n)) = ℓ ^ (K * (n * n))) : (μ : ℝ) = N * m / ℓ ^ (K * (n * n)) := by
    rify at e i; rw [eq_div_iff (by positivity), ← i, e]; ring
  rw [E e i, E e' i']
  refine growth (by positivity) (by positivity) Θ₁ ?_
  filter_upwards [eventually_ge_atTop 0, ((tendsto_rpow_atTop_of_base_lt_one _ (neg_one_lt_zero.trans (by positivity)) ((div_lt_one θ₀).2 lt)).const_mul
    (C s * A * C' s * A' / θ')).eventually_lt_const (u := 1) (by simp)] with x x₀ small
  have := ((H _ _ (by positivity)).2 ((lower ⌊x⌋₊ h p o a b).smul γ)).le ((H' _ _ (by positivity)).1 ((upper ⌊Θ * x⌋₊ h' p o' a').smul γ')) (fun _ => monos_bdd) u w
    (by positivity) (by positivity) <| lt_of_le_of_lt (by
      simp only [← Real.rpow_natCast]
      grw [Real.rpow_le_rpow_of_exponent_le ((one_le_inv₀ θ₀).2 o.2) (Nat.floor_le x₀), Real.rpow_le_rpow_of_exponent_ge θ'₀ o'.2 (Nat.sub_one_lt_floor (Θ * x)).le]
      rw [Real.rpow_sub_one θ'₀.ne', Real.rpow_mul θ'₀.le, Real.div_rpow (by positivity) θ₀.le, Real.inv_rpow θ₀.le]
      apply le_of_eq; ring) small
  rw [div_mul_eq_mul_div, div_mul_eq_mul_div, mul_assoc, mul_assoc]
  exact div_le_div_of_nonneg_right (mod_cast this) (by positivity)

omit o o' l l' Θ₁ lt [Fintype ι] in
theorem Agrees.inner {ε} (h : Agrees P ρ ε Z) (l : ∀ i, ε ≤ r i) : inner P (‖Z · ·‖) r = inner P ρ r :=
  sep_ext_iff.2 fun z m => forall_congr' fun i => by simpa [l] using congr($(h i z m) ≤ r i)

theorem HasMass.le (h : HasMass P ρ μ) (h' : HasMass P' ρ' μ') (u : γ' • inner P' ρ' r' ⊆ γ • inner P ρ r)
    (w : γ • inner P ρ (θ • r) ⊆ γ' • inner P' ρ' (θ' • r')) : (μ : ℝ) ≤ μ' * Θ ^ Fintype.card ι := by
  obtain ⟨s, ⟨p, a, b⟩, -, a', b'⟩ := ((eventually_least o l).and (eventually_least o' l')).exists
  obtain ⟨⟨Z, A, h⟩, Z', A', h'⟩ := And.intro (h s p) (h' s p)
  obtain ⟨k, ⟨m, h, e⟩, m', h', e'⟩ := (h.and h').exists
  rw [← A.inner fun i => (a i).1, ← A'.inner fun i => (a' i).1] at u
  rw [← A.inner fun i => (b i).1, ← A'.inner fun i => (b' i).1] at w
  exact h.le o o' l l' Θ₁ lt h' e e' u w

end

omit [SteinbergRankThree.Datum] in
theorem Mass.le_of_ratio {d : ℕ} (h : ∀ Θ > (1 : ℝ), μ ≤ μ' * Θ ^ d) : μ ≤ μ' := Rat.cast_le.1 <|
  ge_of_tendsto (x := 𝓝[>] 1) ((Continuous.tendsto' (by fun_prop) 1 _ (by simp)).mono_left nhdsWithin_le_nhds) (eventually_nhdsWithin_of_forall h)

theorem HasDegree.unique {ε ε'} (h : HasDegree P Z k m) (h' : HasDegree P Z' k' m') (a : Agrees P ρ ε Z) (a' : Agrees P ρ ε' Z') (l : ε < 1) (l' : ε' < 1)
    (e : m = μ * ℓ ^ (k * (n * n))) : m' = μ * ℓ ^ (k' * (n * n)) := by
  obtain ⟨μ', e'⟩ : ∃ μ' : ℚ, m' = μ' * ℓ ^ (k' * (n * n)) := ⟨_, (div_mul_cancel₀ _ (NeZero.ne _)).symm⟩
  obtain ⟨θ, b, θ₁⟩ := exists_between (max_lt one_pos (max_lt l l'))
  simp only [max_lt_iff] at b
  have o : θ ∈ Ioc 0 1 := ⟨b.1, θ₁.le⟩
  have same (r : ι → ℝ) (k : ∀ i, θ ≤ r i) : (1 : SL(n, ℚ_[ℓ])) • core P Z r = (1 : SL(n, ℚ_[ℓ])) • core P Z' r :=
    congrArg _ ((a.inner fun i => b.2.1.le.trans (k i)).trans (a'.inner fun i => b.2.2.le.trans (k i)).symm)
  have u := same 1 fun _ => θ₁.le
  have w := same (θ • 1) (by simp)
  have one (i : ι) : (1 : ι → ℝ) i ∈ Ioc 0 1 := by simp
  rw [e', le_antisymm (le_of_ratio fun Θ p => h.le o o one one p.le (Real.rpow_lt_self_of_lt_one b.1 θ₁ p) h' e e' u.ge w.le)
    (le_of_ratio fun Θ p => h'.le o o one one p.le (Real.rpow_lt_self_of_lt_one b.1 θ₁ p) h e' e u.le w.ge)]

theorem HasMass.degree (h : HasMass P ρ μ) {ε} (l : ε < 1) (a : Agrees P ρ ε Z) (d : HasDegree P Z k m) : m = μ * ℓ ^ (k * (n * n)) :=
  let ⟨_, b, h⟩ := h _ one_half_pos; let ⟨_, _, h, e⟩ := h.exists; h.unique d b a one_half_lt_one l e

theorem HasMass.mass_eq (h : HasMass P ρ μ) : mass P ρ = μ :=
  let ⟨_, b, d⟩ := h _ one_half_pos; let ⟨_, _, d, e⟩ := d.exists
  mul_right_cancel₀ (NeZero.ne _) (((Classical.epsilon_spec ⟨μ, h⟩).degree one_half_lt_one b d).symm.trans e)

theorem HasMass.pos (h : HasMass P ρ μ) (e : P.Nonempty) : 0 < μ := by
  obtain ⟨⟨Z, -, d⟩, z, o⟩ := And.intro (h 1 one_pos) e
  obtain ⟨k, m, ⟨ν, _, β, c, C, h⟩, e⟩ := d.exists
  refine pos_of_mul_pos_left (e ▸ Nat.cast_pos.2 (Nat.pos_of_ne_zero ?_)) (by positivity)
  rintro rfl
  have := h.rest ∅ (one_mem _) le_rfl z o fun a J _ => by
    have := (Submodule.finrank_eq_zero.1 ((h.jets (isLowerSet_orders J.degree)).2.trans (zero_mul _))).le ⟨1, one_mem (ofLevel k P), rfl⟩
    simp [show c a J 1 = 0 from congrFun this (a, ⟨J, by simp [orders]⟩)]
  norm_num at this

theorem HasMass.eq' (h' : HasMass P' ρ' μ') (γ : SL(n, ℚ_[ℓ])) {C : ℝ} (p : 0 ≤ C) 
    (H : ∀ K : ℝ, ∃ (P : _) (ρ : ι → _), HasMass P ρ μ ∧ ∃ a a' : ι → ℝ, (∀ i, C ≤ a i ∧ C ≤ a' i) ∧ ∀ s ∈ Icc 0 K,
    γ • inner P ρ (fun i => (ℓ : ℝ) ^ (-(a i + s + C))) ⊆ inner P' ρ' (fun i => (ℓ : ℝ) ^ (-(a' i + s))) ∧
      inner P' ρ' (fun i => (ℓ : ℝ) ^ (-(a' i + s))) ⊆ γ • inner P ρ fun i => (ℓ : ℝ) ^ (-(a i + s - C))) : μ = μ' := by
  suffices ∀ Θ > (1 : ℝ), μ ≤ μ' * Θ ^ Fintype.card ι ∧ μ' ≤ μ * Θ ^ Fintype.card ι from
    (le_of_ratio fun Θ l => (this Θ l).1).antisymm (le_of_ratio fun Θ l => (this Θ l).2)
  intro Θ l
  obtain ⟨K, big, huge⟩ := ((eventually_ge_atTop (2 * C)).and (eventually_gt_atTop (2 * C * Θ / (Θ - 1)))).exists
  rw [div_lt_iff₀ (sub_pos.2 l)] at huge
  obtain ⟨P, ρ, h, a, a', b, H⟩ := H K
  have o {x : ℝ} (p : 0 ≤ x) : (ℓ : ℝ) ^ (-x) ∈ Ioc 0 1 := ⟨Local.p_rpow_pos _, Real.rpow_le_one_of_one_le_of_nonpos ell_gt.le (by simpa)⟩
  have lt {x y : ℝ} (p : y < x * Θ) : ((ℓ : ℝ) ^ (-x)) ^ Θ < (ℓ : ℝ) ^ (-y) := by rw [← Real.rpow_mul ell_gt_zero.le, Real.rpow_lt_rpow_left_iff ell_gt]; linarith
  have mul (x) (a : ι → ℝ) : (ℓ : ℝ) ^ (-x) • (fun i => (ℓ : ℝ) ^ (-a i)) = fun i => (ℓ : ℝ) ^ (-(a i + x)) := by ext; simp [Real.rpow_add ell_gt_zero]
  have u := H 0 ⟨le_rfl, by linarith⟩
  have w := H K ⟨by linarith, le_rfl⟩
  simp only [add_zero] at u
  refine ⟨h.le (γ := γ) (γ' := 1) (o (x := K + 2 * C) (by linarith)) (o (x := K) (by linarith)) (fun i => o (sub_nonneg.2 (b i).1)) (fun i => o (p.trans (b i).2)) l.le
    (lt (by nlinarith)) h' ((one_smul ..).le.trans u.2) ?_, h'.le (γ := 1) (γ' := γ) (o (x := K) (by linarith)) (o (sub_nonneg.2 big)) (fun i => o (p.trans (b i).2))
    (fun i => o (add_nonneg (p.trans (b i).1) p)) l.le (lt (by nlinarith)) h (u.1.trans (one_smul ..).ge) ?_⟩ <;> rw [mul, mul, one_smul]
  · simpa only [show ∀ x, x - C + (K + 2 * C) = x + K + C from fun _ => by ring] using w.1
  · simpa only [show ∀ x, x + C + (K - 2 * C) = x + K - C from fun _ => by ring] using w.2

theorem HasMass.eq (h : HasMass P ρ μ) (h' : HasMass P' ρ' μ') (γ : SL(n, ℚ_[ℓ])) {C : ℝ} (p : 0 ≤ C) (H : ∀ K : ℝ, ∃ a a' : ι → ℝ, (∀ i, C ≤ a i ∧ C ≤ a' i) ∧ ∀ s ∈ Icc 0 K,
    γ • inner P ρ (fun i => (ℓ : ℝ) ^ (-(a i + s + C))) ⊆ inner P' ρ' (fun i => (ℓ : ℝ) ^ (-(a' i + s))) ∧
      inner P' ρ' (fun i => (ℓ : ℝ) ^ (-(a' i + s))) ⊆ γ • inner P ρ fun i => (ℓ : ℝ) ^ (-(a i + s - C))) : μ = μ' := h'.eq' γ p fun K => ⟨P, ρ, h, H K⟩

end SteinbergForms.Filling.Cells
