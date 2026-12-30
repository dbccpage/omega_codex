import Gln.GaussianModel.RankTwo.SecondReduction.Jensen.Potential
import Gln.GaussianModel.RankTwo.SecondReduction.Jensen.Sampling

noncomputable section
namespace RankTwoForms.Integers.Jensen
open GaussianFoundations GaussianFoundations.Galois Maass Lin.Sub ValuedField Finset Filter Topology

variable {p : RayPrime}

def potential {P : Type} (p : RayPrime) (j : ℕ) (a : P → Fld) (μ : Weight P) (z : P) : ℝ := μ fun y => close p j (a z) (a y)

theorem exists_windows {P : Type} [Fintype P] {j n : ℕ} {η Δ : ℝ} (a : P → Fld) (μ μ' : Weight P) [μ.IsMean] [μ'.IsMean] {f : P → ℝ}
    (h : ∀ z, f z ∈ Set.Icc 0 1) (small : ∀ ν ∈ [μ, μ'], ∀ z, ν.prob {y | Cong p j (a z) (a y)} ≤ η) (e : 8 * n ^ 2 * η ≤ 1) (pos : 0 ≤ Δ)
    (sq : 6 * (j + 1) * n ≤ Δ ^ 2) :
    ∃ A : Finset P, #A ≤ 2 * n ∧ (∀ z ∈ A, ∀ y ∈ A, Cong p j (a z) (a y) → z = y) ∧ ∀ k ≤ n, ∃ B ⊆ A, #B = n ∧
      |∑ y ∈ B, f y - ((n - k) * μ f + k * μ' f)| ≤ 2 * Δ ∧
      ∀ z, |∑ y ∈ B, close p j (a z) (a y) - ((n - k) * potential p j a μ z + k * potential p j a μ' z)| ≤ j * (2 * Δ) := by
  classical
  let c (i z) := {y | Cong p i (a z) (a y)}
  have eq (i y z) : c i y = c i z ↔ Cong p i (a z) (a y) := ⟨fun h => (Set.ext_iff.1 h y).1 .rfl, fun h => Set.ext fun _ => h.symm.iff⟩
  let ν (l : ℕ) := if l < n then μ else μ'
  have mean (l) : (ν l).IsMean := by unfold ν; split <;> assumption
  let x : Option (ℕ × Set P) → P → ℝ := fun o => o.elim f fun i y => if c i.1 y = i.2 then 1 else 0
  obtain ⟨z, d, sum⟩ := exists_sample (μ := ν) (s := insertNone (range j ×ˢ univ)) (x := x) (C := j + 1) (η := η) (n := 2 * n) (c j) (by positivity)
    (by rintro (_ | i) y; exact h y; simp only [x, Option.elim]; split <;> simp)
    (fun y => by simp only [x, sum_insertNone, Option.elim, sum_product]; simp; linarith [(h y).2])
    (fun l y => by simpa only [eq] using small (ν l) (by grind) y) (by push_cast; linarith)
  have inj {k l} (a' : k < 2 * n) (b : l < 2 * n) (h : Cong p j (a (z k)) (a (z l))) : k = l := by by_contra n; exact (Nat.lt_or_gt_of_ne n).elim (d l b k · ((eq ..).2 h)) (d k a' l · ((eq ..).2 h.symm))
  refine ⟨(range (2 * n)).image z, card_image_le.trans (by simp), by simpa using fun k a l b h => congrArg z (inj a b h), fun k le => ?_⟩
  have inj : Set.InjOn z (Ico k (k + n)) := fun l a l' b e => inj (by grind) (by grind) (e ▸ .rfl)
  have near (i) (m : i ∈ insertNone (range j ×ˢ univ)) : |∑ y ∈ (Ico k (k + n)).image z, x i y - ((n - k) * μ (x i) + k * μ' (x i))| ≤ 2 * Δ := by
    have b (k) (le : k ≤ 2 * n) : |∑ l ∈ range k, (x i (z l) - ν l (x i))| ≤ Δ :=
      abs_le_of_sq_le_sq (((single_le_sum (f := fun i => _ ^ 2) (fun _ _ => sq_nonneg _) m).trans (sum k le)).trans (by grw [le]; push_cast; linarith)) pos
    have : ∑ l ∈ Ico k (k + n), ν l (x i) = (n - k) * μ (x i) + k * μ' (x i) := by
      rw [← sum_Ico_consecutive _ le (by simp), sum_eq_card_nsmul (b := μ (x i)) (by grind), sum_eq_card_nsmul (b := μ' (x i)) (by grind)]; simp [le]
    rw [sum_image inj, ← this, ← sum_sub_distrib, sum_Ico_eq_sub _ (by simp), two_mul]
    exact (abs_sub ..).trans (add_le_add (b _ (by omega)) (b _ (by omega)))
  refine ⟨(Ico k (k + n)).image z, image_subset_image (by grind), by simp [card_image_of_injOn inj], near none (by simp), fun y => ?_⟩
  have := (abs_sum_le_sum_abs ..).trans (sum_le_sum (s := range j) fun i m => near (some (i, c i y)) (by simpa using m))
  simp only [x, Option.elim, eq, sum_sub_distrib, sum_add_distrib, ← mul_sum, sum_const, card_range, nsmul_eq_mul] at this
  simp only [potential, close, Weight.map_sum]; rw [sum_comm]; linarith

theorem eventually_level (G : ℝ) {γ : ℝ} (pos : 0 < γ) :
    ∀ᶠ n : ℕ in atTop, ∃ j ≥ (2 : ℕ), ∃ Δ ≥ (1 : ℝ), 8 * n ^ 2 * (G / p ^ j) ≤ 1 ∧ 6 * (j + 1) * n ≤ Δ ^ 2 ∧ (j + 1) * Δ ≤ γ * n := by
  have p1 : (1 : ℝ) < p := mod_cast p.2.one_lt
  have root : Tendsto (Nat.nthRoot 5) atTop atTop := tendsto_atTop_atTop.2 fun j => ⟨j ^ 5, fun _ => (Nat.le_nthRoot_iff (by simp)).2⟩
  filter_upwards [root.eventually_ge_atTop 2, (tendsto_natCast_atTop_atTop.comp root).eventually_ge_atTop (40 / γ),
    root.eventually (((tendsto_pow_const_div_const_pow_of_one_lt 10 p1).const_mul (8 * 32 ^ 2 * |G|)).eventually_le_const (u := 1) (by simp))] with n two large exp
  have a := Nat.pow_nthRoot_le (n := 5) (a := n) (by simp)
  have b := (Nat.lt_pow_nthRoot_add_one (n := 5) (by simp) n).le
  rw [Function.comp, div_le_iff₀ pos] at large
  generalize Nat.nthRoot 5 n = j at *
  have j1 : (1 : ℝ) ≤ j := by norm_cast; omega
  have c : (j + 1 : ℝ) ≤ 2 * j := by linarith
  rify at a b
  refine ⟨j, two, 20 * j ^ 3, by grw [← j1]; norm_num, le_trans ?_ exp, by grw [b, c, c]; nlinarith [pow_nonneg (zero_le_one.trans j1) 6], ?_⟩
  · grw [le_abs_self G, b, c]; apply le_of_eq; ring
  · grw [← a, c]; nlinarith [pow_nonneg (zero_le_one.trans j1) 4]

variable {K : Lin} [Tensor K] [ValuedField K] {ι P : Type} [Finite ι]

variable (p) in
structure OnLine (S : Set Site) (ε v D δ u : ℝ) (L : K.Mod ι) (a : P → Fld) (Z : P → K.Sub ι) : Prop where
  pos : 0 < u
  integral (z) : p.abv (a z) ≤ 1
  lies : Lies S L
  lattice : L ≋ ball 0
  rank (z) : |exc ⊤ (Z z) - ε * u| ≤ δ * (ε * u)
  bound : ∃ X V, Interpolates p S ε v L X V ∧ (∀ a, On S (V a)) ∧ (∀ z, V (a z) ≤ Z z) ∧
    ∀ A : Finset P, Set.InjOn a A → exc X (A.inf Z) ≤ u * (v + D + δ * ε * #A)

theorem comm_smul {M : K.Mod Unit} {L : K.Mod ι} (m : M ≋ ball 0) (l : L ≋ ball 0) (h : Apart M L) : M • L ≋ ball 0 :=
  ⟨(smul_within m.1 h).trans l.1, l.2.trans (within_smul m.2 h)⟩

theorem eventually_jensen (G : ℝ) {v W δ : ℝ} (large : W + 2 ≤ v) (pos : δ ∈ Set.Ioc 0 1) : ∀ᶠ ε in 𝓝[>] 0, ∃ J : ℕ, ∀ {K : Lin} [Tensor K] [ValuedField K]
    {ι P : Type} [Finite ι] [Fintype P] {S} {D u w H ω : ℝ} {L : K.Mod ι} {a : P → Fld} {Z} {M M' : P → K.Mod Unit} (μ μ' : Weight P) [μ.IsMean] [μ'.IsMean],
    OnLine p S ε v D δ u L a Z → 0 ≤ D → w ∈ Set.Icc 0 W → 0 ≤ H → Family p 2 S w a M → Family p 2 S w a M' → (∀ z, M z ≋ ball 0) →
    (∀ z, M' z ∈ Set.Icc (twist H (M z)) (M z)) → (∀ j ≤ J, ∀ ν ∈ [μ, μ'], ∀ z, ν.prob {y | Cong p j (a z) (a y)} ≤ G / p ^ j) →
    (∀ j ≤ J, ∃ c, ∀ z, potential p j a μ' z - potential p j a μ z - c ∈ Set.Icc 0 ω) →
    (μ' fun z => len (M z • L) (M' z • L ⊔ sub (Z z))) - (μ fun z => len (M z • L) (M' z • L ⊔ sub (Z z))) ≤
      ε * u * ((H / (v - W - 1) + ω) * (D + w) + δ * (1 + H + ω) * (8 * v + D)) := by
  obtain ⟨pos, one⟩ := pos
  obtain ⟨R, big⟩ := exists_nat_ge δ⁻¹
  have R0 : (0 : ℝ) < R := (inv_pos.2 pos).trans_le big
  obtain ⟨N, level⟩ := (eventually_level (p := p) G (γ := δ / (14 * (R + 2))) (by positivity)).exists_forall_of_atTop
  choose! j two Δ Δ1 coll sq err using level
  filter_upwards [Ioo_mem_nhdsGT (show 0 < δ / (R + 2 + N) by positivity)] with ε ⟨ε0, ε1⟩
  rw [lt_div_iff₀ (by positivity)] at ε1
  refine ⟨(Iic ⌊v / ε⌋₊).sup j, fun {K _ _ ι P _ _ S D u w H ω L a Z M M'} μ μ' _ _ o D0 ⟨w0, wW⟩ H0 f f' lat mem small osc => ?_⟩
  obtain ⟨n₀, lo, hi⟩ : ∃ n : ℕ, (R * n : ℕ) * ε ≤ v - w - 2 * ε ∧ v - w - δ ≤ (R * n : ℕ) * ε := by
    have a := Nat.floor_le (a := (v - w - 2 * ε) / (R * ε)) (div_nonneg (by nlinarith [N.cast_nonneg (α := ℝ)]) (by positivity))
    have b := Nat.lt_floor_add_one ((v - w - 2 * ε) / (R * ε))
    rw [le_div_iff₀ (by positivity)] at a; rw [div_lt_iff₀ (by positivity)] at b
    exact ⟨⌊(v - w - 2 * ε) / (R * ε)⌋₊, by push_cast; constructor <;> nlinarith [N.cast_nonneg (α := ℝ)]⟩
  generalize def_n : R * n₀ = n at lo hi
  have nN : N ≤ n := by rify; nlinarith
  have n0 : (0 : ℝ) < n := by nlinarith
  have jJ : j n ≤ (Iic ⌊v / ε⌋₊).sup j := le_sup (mem_Iic.2 (Nat.le_floor ((le_div_iff₀ ε0).2 (by linarith))))
  obtain ⟨c, osc⟩ := osc _ jJ
  specialize two n nN; specialize Δ1 n nN; specialize coll n nN; specialize sq n nN; specialize err n nN; specialize small _ jJ
  clear jJ; generalize j n = j, Δ n = Δ at *
  have u0 := o.pos
  have ω0 : 0 ≤ ω := let ⟨z⟩ := μ.nonempty; (osc z).1.trans (osc z).2
  have ap {M : P → K.Mod Unit} (f : Family p 2 S w a M) (z) : Apart (M z) L := Apart.symm ⟨S, o.lies, f.lies z⟩
  have lat (z) := comm_smul (lat z) o.lattice (ap f z)
  have mem (z) : M' z • L ∈ Set.Icc (twist H (M z • L)) (M z • L) :=
    have := ap f z; have := ap f' z; ⟨twist_smul H (M z) L ▸ smul_le_left (mem z).1, smul_le_left (mem z).2⟩
  set F := fun z => len (M z • L) (M' z • L ⊔ sub (Z z))
  have unit : 0 < (H + 1) * (2 * (ε * u)) := by positivity
  obtain ⟨A, cardA, d, win⟩ := exists_windows a μ μ' (f := (F · / ((H + 1) * (2 * (ε * u))))) (fun z => ⟨div_nonneg (len_nonneg ..) unit.le, by
    rw [div_le_one unit]
    refine (len_mono_right _ (sup_le_sup_right (mem z).1 _) (.trans_le (by simp) le_sup_left)).trans ?_
    rw [len_twist_sup (lat z) H0]
    exact mul_le_mul (by simp) (by nlinarith [abs_le.1 (o.rank z), mul_pos ε0 u0]) (exc_nonneg ..) (by positivity)⟩) small coll (by linarith) sq
  choose! B sub card value near using win
  obtain ⟨X, V, i, on, le, bound⟩ := o.bound
  have kn {k} (l : k ≤ R) : k * n₀ ≤ n := def_n ▸ Nat.mul_le_mul_right _ l
  have free {M : P → K.Mod Unit} (f : Family p 2 S w a M) (k) (l : k ≤ R) : Free X A Z (2 * (ε * (j * (2 * Δ))) + 3 * ε * (j + 1)) (B (k * n₀)) fun z =>
      twist (ε * n * potential p j a μ z + k * (ε * n₀ * (potential p j a μ' z - potential p j a μ z - c))) (M z • L) := by
    convert (f.mono two le_rfl).free (A := A) (B := B (k * n₀)) (e := ε * (j * (2 * Δ))) i ε0.le o.integral o.lies on le
      (t := fun z => ε * ((n - (k * n₀ : ℕ)) * potential p j a μ z + (k * n₀ : ℕ) * potential p j a μ' z))
      (fun z m y m' => d z (sub _ (kn l) m) y (sub _ (kn l) m')) (by rw [card _ (kn l)]; linarith)
      (fun z => by grw [← mul_sub, abs_mul, near _ (kn l), abs_of_pos ε0]) (-(k * ε * n₀ * c)) using 5
    push_cast; ring
  have main := sum_le_sum_add (B := fun k => B (k * n₀)) (h := ε * n₀ * ω) (ρ := u * (v + D + 2 * δ * v)) (D := u * (D + w + 4 * δ * v))
    (by positivity) (by positivity) H0 (fun z => ⟨mul_nonneg (by positivity) (osc z).1, by grw [(osc z).2]⟩) lat mem (fun k l => sub _ (kn l))
    ((bound A fun z m y m' e => d z m y m' (e ▸ .rfl)).trans (by gcongr _ * (_ + ?_); grw [cardA]; push_cast; nlinarith))
    (fun k l => by
      grw [← card_nsmul_le_sum _ _ ((1 - δ) * (ε * u)) fun z _ => by linarith [abs_le.1 (o.rank z)], card _ (kn l), nsmul_eq_mul]
      linear_combination u * (hi + δ * (lo + w0 + 2 * ε0.le + large + wW + w0) + pos.le)) (free f) (free f')
  have first := (abs_le.1 (value 0 n.zero_le)).2
  have last := (abs_le.1 (value n le_rfl)).1
  simp only [← sum_div, Weight.div_const, Nat.cast_zero, sub_zero, sub_self, zero_mul, zero_div, add_zero, zero_add, ← mul_div_assoc, ← sub_div, div_le_iff₀ unit,
    le_div_iff₀ unit] at first last
  rw [zero_mul, def_n] at main
  rw [div_mul_eq_mul_div, le_div_iff₀ (by positivity)] at err
  rw [inv_le_iff_one_le_mul₀ pos] at big
  have v0 : 0 < v - W - 1 := by linarith
  have v2 : 2 ≤ v := by linarith
  have v1 : 0 < v := by linarith
  rify at def_n
  have j0 := j.cast_nonneg (α := ℝ)
  have e₁ : 8 * Δ ≤ δ * n := by grw [← err, ← j0, ← R0.le]; linarith
  have e₂ : ε * n₀ * ω + 2 * (R + 2) * (2 * (ε * (j * (2 * Δ))) + 3 * ε * (j + 1)) ≤ n * ε * (δ * (1 + ω)) := by
    have : 4 * j * Δ + 3 * (j + 1) ≤ 7 * (j + 1) * Δ := by linear_combination (3 * j + 7) * Δ1.le
    linear_combination ε * err + 2 * ε * (R + 2) * this + ε * n₀ * ω * big + ε * ω * δ * def_n
  have e₃ : H + R * (ε * n₀ * ω) ≤ n * ε * (H / (v - W - 1) + ω) := by
    have : v - W - 1 ≤ n * ε := by linarith
    linear_combination H / (v - W - 1) * this + ε * ω * def_n - div_mul_cancel₀ H v0.ne'
  have e₄ : H / (v - W - 1) ≤ H := div_le_self H0 (by linarith)
  have e₅ : (H + 1) * δ + (H / (v - W - 1) + ω) * (4 * δ * v) + δ * (1 + ω) * (v + D + 2 * δ * v) ≤ δ * (1 + H + ω) * (8 * v + D) := by
    have : 0 ≤ δ * (H * (3 * v + D + 1) + ω * v + 4 * v + 1) := by positivity
    linear_combination 4 * δ * v * e₄ + 2 * δ * (1 + ω) * v * one + (H + 1) * δ * v2 + this
  grw [e₂, e₃] at main
  refine le_of_mul_le_mul_left ?_ n0
  simp only [F] at first last ⊢
  linear_combination main + first + last + (H + 1) * ε * u * e₁ + n * ε * u * e₅

end RankTwoForms.Integers.Jensen
