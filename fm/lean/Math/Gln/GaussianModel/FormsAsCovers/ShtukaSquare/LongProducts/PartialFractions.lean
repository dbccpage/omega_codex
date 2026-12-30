import Gln.GaussianModel.FormsAsCovers.ShtukaSquare.LongProducts.FillingGaps

noncomputable section

namespace FormsAsCovers.Blur.Long.Padded
open GaussianFoundations GaussianFoundations.Galois Maass Grand.Count Filter Topology Evens
open Maass.Fractions (Gen Generates Between IsNext Petridis tail exists_petridis exists_next)

variable {I : Type} {Ω : Lin} [Tensor Ω] [Complete Ω] {𝕜 : SubField Ω} {𝓕 : Padded 𝕜 I} {M N P Q R X Y Z : I → Sys Ω} {Y₀ Y₁ K B : I → Ω.Sub Unit} {θ : I → ℝ}
  {c t δ ε Λ : ℝ} {s : ℕ}

variable (𝓕) in
def residues (s : ℕ) (N X : I → Sys Ω) : ℝ :=
  ⨅ Y : {Y // 𝓕.Bounded Y ∧ ∀ M, 𝓕.Bounded M → 𝓕.dimOver s (X * M) ≤ 𝓕.dimOver s (Y * M)}, 𝓕.dimOver s (Y.1 * N) - 𝓕.dimOver s Y.1

variable (𝓕) in
structure AreFractions (N : I → Sys Ω) (B : ℕ → I → Sys Ω) : Prop where
  bounded (m : _) : 𝓕.Bounded (B m)
  dim_le (s : _) {X : _} (m : ℕ) : 𝓕.Bounded X → 𝓕.dimOver s (X * B m) ≤ 𝓕.dimOver s X + m * (𝓕.dimOver s (X * N) - 𝓕.dimOver s X)
  le_dim (s : _) {X : _} (m : ℕ) : 𝓕.Bounded X → m * 𝓕.residues s N X ≤ 𝓕.dimOver s (X * B m)
  gaps (s : _) {X N' : _} {m L : ℕ} (j : ℕ) : 𝓕.Bounded X → 𝓕.Bounded N' → 0 < m → 0 < L →
    𝓕.dimOver s (X * N) + j * 𝓕.residues s (N * N') X ≤ 𝓕.dimOver s (X * (N * N') ^ j) + ((m : ℝ)⁻¹ + (L : ℝ)⁻¹) * 𝓕.dimOver s (X * B m) +
      (1 - (L : ℝ)⁻¹) ^ j * 𝓕.dimOver s (X * N ^ m * N' ^ j)

theorem residues_le (b : 𝓕.Bounded N) (x : 𝓕.Bounded X) (y : 𝓕.Bounded Y) (h : 𝓕.Incl X Y) :
    𝓕.residues s N X ≤ 𝓕.dimOver s (Y * N) - 𝓕.dimOver s Y :=
  ciInf_le_of_le ⟨0, Set.forall_mem_range.2 fun Y => sub_nonneg.2 (dimOver_le_mul Y.2.1 b)⟩ ⟨Y, y, fun _ => dimOver_mono h x y⟩ le_rfl

theorem mul_residues_le (b : 𝓕.Bounded N) (x : 𝓕.Bounded X) (y : 𝓕.Bounded Y) (h : 𝓕.Incl X Y) (j : ℕ) :
    𝓕.dimOver s Y + j * 𝓕.residues s N X ≤ 𝓕.dimOver s (Y * N ^ j) := by
  induction j with
  | zero => simp
  | succ j le =>
    rw [pow_succ, ← mul_assoc]; push_cast
    linarith [residues_le (s := s) b x (y.mul (b.pow j)) (h.comp (incl_mul y.over (b.pow j).over))]

theorem Fills.pow (h : Fills 𝓕 s t N Y Z) (t0 : 0 ≤ t) (b : 𝓕.Bounded N) (m : 𝓕.Bounded M) (j : ℕ) :
    𝓕.dimOver s (Y * (N ^ j * M)) - 𝓕.dimOver s (Z * (N ^ j * M)) ≤ t ^ j * (𝓕.dimOver s (Y * M) - 𝓕.dimOver s (Z * M)) := by
  induction j with
  | zero => simp
  | succ j le =>
    rw [pow_succ, pow_succ, mul_right_comm, ← mul_assoc Y, ← mul_assoc Z]
    linarith [h ((b.pow j).mul m), mul_le_mul_of_nonneg_left le t0]

variable (𝓕) in
structure Step (N Q R : I → Sys Ω) : Prop where
  bounded : 𝓕.Bounded Q
  incl : 𝓕.Incl R (Q * N)
  add_le (s : _) {X : _} : 𝓕.Bounded X → 𝓕.dimOver s (X * R) + 𝓕.dimOver s X ≤ 𝓕.dimOver s (X * Q) + 𝓕.dimOver s (X * N)
  fill (s : _) {X M ε : _} {L : ℕ} (j : ℕ) : 𝓕.Bounded X → 𝓕.Bounded M → 0 < L → 0 < ε → ∃ Y, 𝓕.Bounded Y ∧ 𝓕.Incl X Y ∧
    𝓕.dimOver s (Y * N) - 𝓕.dimOver s Y ≤ 𝓕.dimOver s (X * R) - (1 - (L : ℝ)⁻¹) * 𝓕.dimOver s (X * Q) + ε ∧
      𝓕.dimOver s (Y * (N ^ j * M)) ≤ 𝓕.dimOver s (X * (N ^ j * M)) + (1 - (L : ℝ)⁻¹) ^ j * 𝓕.dimOver s (X * Q * M) + ε

variable (𝓕) in
def HasUnit (P Q : I → Sys Ω) : Prop := 𝓕.Bounded Q ∧ Gens 𝓕 P Q ∧ ∀ s {X}, 𝓕.Bounded X → 𝓕.dimOver s (X * P) = 𝓕.dimOver s X

theorem HasUnit.step {P'} (h : HasUnit 𝓕 P Q) (b : 𝓕.Bounded N) (g' : Gens 𝓕 P' R) (next : ∀ᶠ n in 𝓕.𝒰, IsNext 𝕜 (θ n) (N n) (P n) (Q n) (R n)) (small : Tendsto θ 𝓕.𝒰 (𝓝 0))
    (same : ∀ᶠ n in 𝓕.𝒰, ∀ M Λ, M.Over 𝕜 ⊤ → 0 ≤ Λ → (P' n * M : Sys Ω).hull 𝕜 Λ = (P n * M).hull 𝕜 Λ) : HasUnit 𝓕 P' R ∧ Step 𝓕 N Q R := by
  obtain ⟨q, g, unit⟩ := h
  have p := g.bounded q
  have gen : Gens 𝓕 R (Q * N) := next.mono fun _ h => h.gen
  have r := gen.bounded (q.mul b)
  refine ⟨⟨r, g', fun s X x => ?_⟩, q, gen.incl (q.mul b), fun s X x => ?_, fun s X M ε L j x m L0 e => ?_⟩
  · obtain ⟨Λ, l, t₁, t₂⟩ := ((eventually_ge_atTop 0).and ((tendsto_dim s (x.mul (Gens.bounded g' r))).and (tendsto_dim s (x.mul p)))).exists
    refine (tendsto_nhds_unique_of_eventuallyEq t₁ t₂ (eventually_curry_iff.2 (.of_forall fun T => ?_))).trans (unit s x)
    filter_upwards [same, T.over.mul x.over] with n h m
    have e := congrArg (· / T.unit n) (h _ _ m.top (mul_nonneg l (T.unit_pos n).le))
    simp only [mul_comm _ ((T.sys * X) n)] at e
    simpa only [Pi.mul_apply, mul_assoc] using e
  · rw [← unit s x, ← unit s (x.mul b)]
    refine (eventually_const (f := (atTop : Filter ℝ))).1 ?_
    filter_upwards [eventually_ge_atTop 0, tendsto_dim s (x.mul r), tendsto_dim s (x.mul p), tendsto_dim s (x.mul q),
      tendsto_dim s ((x.mul b).mul p)] with Λ l t₁ t₂ t₃ t₄
    refine le_of_pads (t₁.add t₂) (t₃.add t₄) fun T => ?_
    filter_upwards [next, T.over.mul x.over] with n h m
    have u := (T.unit_pos n).le
    have le := div_le_div_of_nonneg_right (h.add_le m.top (mul_nonneg l u)) u
    simp only [mul_comm _ ((T.sys * X) n)] at le
    simpa only [Pi.mul_apply, mul_assoc, mul_comm (N n), add_div] using le
  have m' := (b.pow j).mul m
  have t0 : 0 ≤ 1 - (L : ℝ)⁻¹ := sub_nonneg.2 (Nat.cast_inv_le_one L)
  obtain ⟨T, ⟨Y, lo, hi, fill, growth⟩, near⟩ := ((dimOver_le_dimOver_sub_add s next small b p q r x L0 e).and
    (((tendsto_dimOver_pad s (x.mul m')).add ((tendsto_dimOver_pad s ((x.mul q).mul m)).const_mul ((1 - (L : ℝ)⁻¹) ^ j))).eventually_le_const
      (lt_add_of_pos_right _ e))).exists
  have y := hi.bounded (T.bounded.mul (x.mul q))
  refine ⟨Y, y, (incl_mul x.over (T.over.mul p.over)).comp (mul_left_comm T.sys X P ▸ lo.incl y), growth, ?_⟩
  have shrink := fill.pow t0 b m j
  have le := (sub_le_self _ (dimOver_nonneg (s := s) ((lo.bounded y).mul m))).trans (dimOver_mono (s := s) (hi.incl (T.bounded.mul (x.mul q))) y (T.bounded.mul (x.mul q)) m)
  rw [show T.sys * (X * P) * (N ^ j * M) = T.sys * (X * (N ^ j * M)) * P by ac_rfl, unit s (T.bounded.mul (x.mul m'))] at shrink
  rw [mul_assoc _ (X * Q)] at le
  linarith [mul_le_mul_of_nonneg_left le (pow_nonneg t0 j)]

theorem Step.residues_le (h : Step 𝓕 N Q R) (s) (b : 𝓕.Bounded N) (x : 𝓕.Bounded X) :
    𝓕.residues s N X ≤ 𝓕.dimOver s (X * R) - 𝓕.dimOver s (X * Q) := by
  refine (ge_of_tendsto ((((tendsto_inv_atTop_nhds_zero_nat (𝕜 := ℝ)).const_sub 1).mul_const (𝓕.dimOver s (X * Q))).const_sub (𝓕.dimOver s (X * R)))
    ((eventually_gt_atTop 0).mono fun L L0 => le_of_forall_pos_le_add fun ε e => ?_)).trans_eq (by simp)
  obtain ⟨Y, y, i, le, -⟩ := h.fill s 0 x x L0 e
  exact (Padded.residues_le b x y i).trans le

theorem areFractions {B : ℕ → I → Sys Ω} (b : 𝓕.Bounded N) (zero : B 0 = 1) (h : ∀ m, Step 𝓕 N (B m) (B (m + 1))) : 𝓕.AreFractions N B where
  bounded m := (h m).bounded
  dim_le s X m x := by
    induction m with
    | zero => simp [zero]
    | succ m le => push_cast; linarith [(h m).add_le s x]
  le_dim s X m x := by
    induction m with
    | zero => simpa [zero] using dimOver_nonneg x
    | succ m le => push_cast; linarith [(h m).residues_le s b x]
  gaps s X N' m L j x b' m0 L0 := by
    have mono : Monotone fun i => 𝓕.dimOver s (X * B i) := monotone_nat_of_le_succ fun i =>
      sub_nonneg.1 (((h i).residues_le s b x).trans' (Real.iInf_nonneg fun Y => sub_nonneg.2 (dimOver_le_mul Y.2.1 b)))
    obtain ⟨i, lt, small⟩ := Finset.exists_le_of_sum_le (f := fun i => 𝓕.dimOver s (X * B (i + 1)) - 𝓕.dimOver s (X * B i))
      (g := fun _ => (m : ℝ)⁻¹ * 𝓕.dimOver s (X * B m)) (Finset.nonempty_range_iff.2 m0.ne') (by
        rw [Finset.sum_range_sub fun i => 𝓕.dimOver s (X * B i)]; simpa [zero, m0.ne'] using dimOver_nonneg x)
    replace lt := Finset.mem_range_le lt
    have incl (i) : 𝓕.Incl (B i) (N ^ i) := by
      induction i with
      | zero => rw [zero, pow_zero]; exact .refl
      | succ i le => rw [pow_succ]; exact (h i).incl.comp (le.mul_right b.over)
    replace incl := (incl i).comp (incl_mul (b.over.pow i) (b.over.pow (m - i)))
    rw [pow_mul_pow_sub _ lt] at incl
    refine le_of_forall_pos_le_add fun ε e => ?_
    obtain ⟨Y, y, le, growth, shrink⟩ := (h i).fill s j x (b'.pow j) L0 (half_pos e)
    rw [← mul_pow] at shrink
    linarith [mul_residues_le (s := s) (b.mul b') x y le j, dimOver_mono (s := s) le x y b,
      mul_le_mul_of_nonneg_left (mono lt) (inv_nonneg.2 L.cast_nonneg),
      mul_le_mul_of_nonneg_left (dimOver_mono (s := s) (incl.mul_left x.over) (x.mul (h i).bounded) (x.mul (b.pow m)) (b'.pow j))
        (pow_nonneg (sub_nonneg.2 (Nat.cast_inv_le_one L)) j)]

theorem HasUnit.one : HasUnit 𝓕 1 1 := ⟨.one, .of_forall fun _ => .refl (F := ⊤) .one, by simp⟩

theorem exists_steps (b : 𝓕.Bounded N) : ∃ B : ℕ → I → Sys Ω, B 0 = 1 ∧ ∀ m, Step 𝓕 N (B m) (B (m + 1)) := by
  have (Q : I → Sys Ω) : (∃ P, HasUnit 𝓕 P Q) → ∃ R, (∃ P, HasUnit 𝓕 P R) ∧ Step 𝓕 N Q R := fun ⟨P, h⟩ => by
    obtain ⟨f, large⟩ := 𝓕.unbounded.out
    have next := (b.over.and h.2.1).mono fun n h => exists_next 𝓕.rich 𝓕.swaps h.1 h.2 (ε := 1 / (f n + 1)) (by positivity)
    simp only [skolem, eventually_and] at next
    obtain ⟨P', R, g, next, same⟩ := next
    exact ⟨R, (h.step b g next (tendsto_one_div_add_atTop_nhds_zero_nat.comp large) same).imp_left (⟨_, ·⟩)⟩
  choose! f unit step using this
  refine ⟨fun m => f^[m] 1, rfl, fun m => ?_⟩
  simp only [Function.iterate_succ_apply']
  exact step _ (Set.MapsTo.iterate (s := {Q | ∃ P, HasUnit 𝓕 P Q}) unit m ⟨1, .one⟩)

end FormsAsCovers.Blur.Long.Padded
