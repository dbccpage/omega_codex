import Gln.GaussianModel.FormsAsCovers.ShtukaSquare.LongProducts.Tower.FiniteSets

noncomputable section

namespace FormsAsCovers.Blur.Long
open GaussianFoundations GaussianFoundations.Galois GaussianFoundations.Laurent Maass Grand Grand.Variety Grand.Count Filter Topology QuaternionForms FormsAsCovers.Blur.True
open Grand.Volume (Exact Rep)
open scoped Pointwise

variable {K F σ : Type} [OpField K] [OpField F] [Consts K F] [Fintype σ] {d : ℕ} (X : Tower K F late σ d) {a b t : σ → ℚ} {Λ ε u : ℝ} {c c' : F} {A B : Set F} {C C' : ℕ → Set F}

structure Shifts (a : σ → ℚ) (c : F) : Prop where
  nonneg : 0 ≤ a
  scalar : IsScalar c
  le {t : σ → ℚ} : Pos t → ∀ᶠ i in late, (c * ·) '' X.pad t i ⊆ X.pad (a + t) i

structure Scalars (a : σ → ℚ) (C : ℕ → Set F) : Prop where
  finite (n : ℕ) : (C n).Finite
  nonempty (n : ℕ) : (C n).Nonempty
  shifts (n : ℕ) : ∀ c ∈ C n, Shifts X a c

structure Full (a : σ → ℚ) (C : ℕ → Set F) : Prop extends Scalars X a C where
  gen {t : σ → ℚ} {ε : ℝ} : Pos t → 0 < ε → ∃ A : Set F, (∀ᶠ n in late, A ⊆ C n) ∧ ∀ᶠ i in late, excess K (X.κ i) (X.pad (a + t) i) (A * X.pad t i) ≤ ε

theorem unit_pos (i) : (0 : ℝ) < X.κ i := Nat.cast_pos.2 (X.κ_pos i)

variable {X}

theorem pos_add (z : 0 ≤ a) (p : Pos t) : Pos (a + t) := fun j => add_pos_of_nonneg_of_pos (z j) (p j)
theorem Shifts.of_mem (p : Pos a) (m : c ∈ X.scalars a) : Shifts X a c := ⟨fun j => (p j).le, X.scalar m, (X.smul · m)⟩
theorem Shifts.one : Shifts X 0 1 := ⟨le_rfl, ⟨isUnit_one, smul_one⟩, by simp⟩

theorem Shifts.mul (h : Shifts X a c) (h' : Shifts X b c') : Shifts X (a + b) (c * c') := ⟨add_nonneg h.1 h'.1, h.2.mul h'.2, fun p => by
  filter_upwards [h.le (pos_add h'.1 p), h'.le p] with i l l'
  simpa only [add_assoc, Set.image_image, mul_assoc] using (Set.image_mono l').trans l⟩

theorem Shifts.scalars (h : Shifts X a c) : Scalars X a fun _ => {c} := ⟨by simp, by simp, by simpa⟩
theorem Scalars.nonneg (h : Scalars X a C) : 0 ≤ a := (h.shifts 0 _ (h.nonempty 0).some_mem).1
theorem Scalars.unit (h : Scalars X a C) (n) : ∃ c ∈ C n, IsUnit c := (h.nonempty n).imp fun c m => ⟨m, (h.shifts n c m).2.1⟩

theorem Scalars.mul (h : Scalars X a C) (h' : Scalars X b C') : Scalars X (a + b) (C * C') :=
  ⟨fun n => (h.1 n).mul (h'.1 n), fun n => (h.2 n).mul (h'.2 n), fun n => Set.forall_mem_image2.2 fun _ m _ o => (h.3 n _ m).mul (h'.3 n _ o)⟩

theorem image_od_mul_eq_tens (h : ∀ c ∈ A, IsScalar c) (B : Set F) : od '' (A * B) = tens A B := by rw [tens_scalars h, Set.image_mul, Set.EqOn.image_eq_self fun c m => (h c m).odd_eq_self]

theorem Scalars.terms (h : Scalars X a C) : X.Terms late a C := fun t ε p e => .of_forall fun n => ((h.1 n).eventually_all.2 fun c m => (h.3 n c m).le p).mono fun i l => by
  rw [← image_od_mul_eq_tens fun c m => (h.3 n c m).2, excess_eq_zero ((Set.image_mono (s := C n * X.pad t i) (Set.image2_subset_iff_left.2 l)).trans Submodule.subset_span)]; exact e.le

theorem Full.one : Full X 0 1 := ⟨Shifts.one.scalars, fun _ e => ⟨1, by simp, .of_forall fun i => (excess_eq_zero (by simpa using Submodule.subset_span)).trans_le e.le⟩⟩

theorem Full.mul (h : Full X a C) (h' : Full X b C') : Full X (a + b) (C * C') := ⟨h.1.mul h'.1, fun {t ε} p e => by
  obtain ⟨A, s, x⟩ := h.gen (pos_add h'.nonneg p) (half_pos e)
  obtain ⟨δ, q, lt⟩ := exists_pos_mul_lt (half_pos e) A.ncard
  obtain ⟨B, s', y⟩ := h'.gen p q
  obtain ⟨n, l, l'⟩ := (s.and s').exists
  refine ⟨A * B, by filter_upwards [s, s'] with _ using Set.mul_subset_mul, ?_⟩
  filter_upwards [x, y] with i x y
  have f := (h.finite n).subset l
  have := excess_tens_row («K» := K) (Λ := X.κ i) f le_rfl (X.pad (b + t) i) (B * X.pad t i)
  simp only [← image_od_mul_eq_tens fun c m => (h.shifts n c (l m)).2] at this
  rw [excess_image_oddEmbedding (f.mul (X.finite ..)) (f.mul (((h'.finite n).subset l').mul (X.finite ..)))] at this
  grw [add_assoc, mul_assoc, excess_triangle _ (A * X.pad (b + t) i), x, this, y]; linarith⟩

theorem Full.pow (h : Full X a C) (m : ℕ) : Full X (m • a) (C ^ m) := by
  induction m with
  | zero => simpa only [pow_zero, zero_smul] using Full.one
  | succ m e => simpa only [pow_succ, succ_nsmul] using e.mul h

theorem eventually_fills (p : Pos t) (sub : ∀ᶠ i in late, C i ⊆ X.pad t i) (z : 0 < u) (h : ∀ c < 1, ∀ᶠ i in late, c ≤ excess K (X.κ i * u) (C i) ∅) (lt : X.len (real t) - u < ε) :
    ∀ᶠ i in late, excess K (X.κ i) (X.pad t i) (C i) ≤ ε := by
  obtain ⟨v, lo, hi⟩ := exists_between (sub_lt_iff_lt_add.1 lt)
  obtain ⟨w, lo, mid⟩ := exists_between lo
  obtain ⟨c, l, small⟩ := ((eventually_ge_atTop u).and (((tendsto_inv_atTop_zero.const_add 1).mul_const w).eventually_lt_const (u := v) (by simpa))).exists
  have q := z.trans_le l
  filter_upwards [sub, h ((v - ε) / u) ((div_lt_one z).2 (by linarith)), (X.stable p).dimLe c q _ (sub_pos.2 lo)] with i sub h top
  have a := excess_add_le («K» := K) (unit_pos X i) q (X.pad t i) (C i)
  have b := h.trans (excess_le_mul ((one_le_div z).2 l))
  rw [mul_assoc, mul_div_cancel₀ _ z.ne', div_mul_eq_mul_div, div_le_div_iff_of_pos_right z] at b
  rw [Set.union_eq_right.2 sub] at a
  rw [X.len_real p, add_sub_cancel] at top
  linear_combination a + b + (1 + c⁻¹) * top + small - excess K (X.κ i * c) (X.pad t i) ∅ * inv_mul_cancel₀ q.ne'

theorem len_pos (p : Pos t) : 0 < X.len (real t) := X.len_real p ▸ mul_pos X.v_pos (p.monomial d)

theorem exists_finsets (α : Type) [Countable α] : ∃ S : ℕ → Finset α, ∀ a, ∀ᶠ n in atTop, a ∈ S n :=
  (exists_seq_monotone_tendsto_atTop_atTop (Finset α)).imp fun _ h a => by simpa using h.2.eventually_ge_atTop {a}

theorem Scalars.exists_full (h : Scalars X a C) (p : Pos a) : ∃ C' ≥ C, Full X a C' := by
  have (q : {t : σ → ℚ // Pos t} × ℕ) : ∃ A ⊆ X.scalars a, A.Finite ∧ ∀ᶠ i in late, excess K (X.κ i) (X.pad (a + q.1) i) (A * X.pad q.1 i) ≤ 1 / (q.2 + 1) := by
    have s := p.add q.1.2
    obtain ⟨u, lo, hi⟩ := exists_between (max_lt (len_pos (X := X) s) (sub_lt_self _ (Nat.one_div_pos_of_nat (n := q.2))))
    rw [max_lt_iff, sub_lt_comm] at lo
    obtain ⟨A, l, f, g⟩ := X.generate p q.1.2 lo.1 (X.len_real s ▸ hi)
    exact ⟨A, l, f, eventually_fills s ((f.eventually_all.2 fun _ m => X.smul q.1.2 (l m)).mono fun _ => Set.image2_subset_iff_left.2) lo.1 g lo.2⟩
  choose A l f g using this
  obtain ⟨S, large⟩ := exists_finsets ({t : σ → ℚ // Pos t} × ℕ)
  refine ⟨fun n => C n ∪ ⋃ q ∈ S n, A q, fun _ => by simp, ⟨fun n => (h.1 n).union ((S n).finite_toSet.biUnion fun q _ => f q), fun n => (h.2 n).inl,
    fun n c m => m.elim (h.3 n c) fun m => .of_mem p (Set.iUnion₂_subset (fun q _ => l q) m)⟩, fun {t ε} q e => ?_⟩
  obtain ⟨j, lt⟩ := exists_nat_one_div_lt e
  exact ⟨A (⟨t, q⟩, j), ((large (⟨t, q⟩, j)).filter_mono HullFunction.hyperfilter_le_atTop_nat).mono fun n m _ o => .inr (Set.mem_iUnion₂.2 ⟨_, m, o⟩), (g (⟨t, q⟩, j)).mono fun _ h => h.trans lt.le⟩

variable (X) in
structure Systems extends AutomorphicFormDictionary K F where
  c : (σ → ℚ) → F
  shifts {t : σ → ℚ} : Pos t → Shifts X t (c t)
  T : (σ → ℚ) → ℕ → Sys (lin F)
  of {t : σ → ℚ} : Pos t → ∀ i, toAutomorphicFormDictionary.IsSpannedBy (T t i) ({c t} ∪ X.pad t i)
  row {t : σ → ℚ} : Pos t → ∀ i, ∃ Z, Rep k (T t i) Z ∧ 1 ∈ Z

instance [Serves K F] : Nonempty (Systems X) := by
  obtain ⟨𝓓⟩ : Nonempty (AutomorphicFormDictionary K F) := inferInstance
  choose! c m using fun t (p : Pos t) => (X.nonempty p).imp fun _ => Shifts.of_mem p
  choose! T o r using fun t (p : Pos t) i => 𝓓.exists_of ((Set.finite_singleton (c t)).union (X.finite t i)) ⟨_, .inl rfl, (m t p).2.1⟩
  exact ⟨𝓓, c, m _, T, o _, r _⟩

namespace Systems
variable (𝓣 : Systems X) {N M : Sys (lin F)} {Z : ℕ → Sys (lin F)}

def h (t : σ → ℚ) (N : Sys (lin F)) : ℝ → ℝ := hullIn 𝓣.k late (fun i => N * 𝓣.T t i) (X.κ ·)

theorem systems (p : Pos t) (o : N.Over 𝓣.k ⊤) : Count.Systems 𝓣.k late fun i => N * 𝓣.T t i := .of_forall fun i => o.mul (𝓣.of p i).over

theorem tendsto (p : Pos t) (o : N.Over 𝓣.k ⊤) (l : 0 ≤ Λ) : Tendsto (fun i => (N * 𝓣.T t i).hull 𝓣.k (Λ * X.κ i) / X.κ i) late (𝓝 (𝓣.h t N Λ)) :=
  tendsto_hullIn (𝓣.systems p o) (unit_pos X) l

theorem h_mem (p : Pos t) (o : N.Over 𝓣.k ⊤) (l : 0 ≤ Λ) : 𝓣.h t N Λ ∈ Set.Icc 0 Λ := ⟨hullIn_nonneg (𝓣.systems p o) (unit_pos X) l, hullIn_le (𝓣.systems p o) (unit_pos X) l⟩

theorem h_le_mul (p : Pos t) (o : N.Over 𝓣.k ⊤) (m : M.Over 𝓣.k ⊤) (l : 0 ≤ Λ) : 𝓣.h t N Λ ≤ 𝓣.h t (N * M) Λ := by
  simpa only [h, Pi.mul_def, mul_right_comm N M] using hullIn_le_mul (𝓣.systems p o) (unit_pos X) (Exact.rich _) (.const m) l

variable [NeZero d] [Nonempty σ] [Serves K F]

omit [NeZero d] [Nonempty σ] [Serves K F] in
theorem _root_.FormsAsCovers.Blur.Long.tendsto_len (X : Tower K F late σ d) (t : σ → ℚ) : Tendsto (fun e : ℚ => X.len (real (t + fun _ => e))) (𝓝[>] 0) (𝓝 (X.len (real t))) :=
  (Continuous.tendsto' (X.continuous_len.comp (continuous_pi fun j => Rat.continuous_coe_real.comp (continuous_const_add (t j)))) _ _ (congrArg X.len (by ext; simp [real]))).mono_left nhdsWithin_le_nhds

theorem _root_.FormsAsCovers.Blur.Long.tendsto_excess (X : Tower K F late σ d) (f : A.Finite) (l : 0 < Λ) : Tendsto (fun i => excess K (X.κ i * Λ) A ∅) late (𝓝 0) := by
  refine tendsto_order.2 ⟨fun _ e => .of_forall fun _ => e.trans_le excess_nonneg, fun ε e => ?_⟩
  obtain ⟨δ, (q : 0 < δ), small⟩ := (eventually_mem_nhdsWithin.and ((((tendsto_len X 0).div_const Λ).const_mul (A.ncard : ℝ)).eventually_lt_const (u := 1 / 2 * ε)
    (by simpa [X.len_eq_zero (t := real 0) (by simp [Pos, real])]))).exists
  have p : Pos (0 + fun _ : σ => δ) := by simpa [Pos]
  have s := X.len_real p ▸ X.stable p
  filter_upwards [stable_lower s (len_pos p) le_rfl one_half_lt_one, ((s Λ l).const_mul (A.ncard : ℝ)).eventually_lt_const (small.trans_le' (by grw [min_le_right]))] with i lo hi
  obtain ⟨z, m, dvd⟩ := exists_sample («K» := K) (X.finite (0 + fun _ => δ) i)
  refine lt_of_mul_lt_mul_left (hi.trans_le' ?_) one_half_pos.le
  grw [lo.trans (excess_le_norm fun s m => Submodule.mem_sup_right (dvd s m)), le_excess_single f (mul_pos (unit_pos X i) l), ← excess_tens_row f le_rfl, excess_comm,
    excess_le_of_span (tens_subset_span (Set.singleton_subset_iff.2 m) Submodule.subset_span) (Set.empty_subset _)] <;> simp

theorem tendsto_drop (p : Pos t) (o : N.Over 𝓣.k ⊤) (f : A.Finite) (s : ∀ i, 𝓣.IsSpannedBy (N * 𝓣.T t i) (A ∪ C i)) (l : 0 < Λ) :
    Tendsto (fun i => Λ * excess K (X.κ i * Λ) (C i) ∅) late (𝓝 (𝓣.h t N Λ)) := by
  have := (𝓣.tendsto p o l.le).congr fun i => by rw [(s i).hull (mul_pos l (unit_pos X i)), mul_right_comm, mul_div_cancel_right₀ _ (unit_pos X i).ne', mul_comm Λ (X.κ i : ℝ)]
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le (by simpa only [mul_zero, sub_zero] using this.sub ((tendsto_excess X f l).const_mul Λ))
    this (fun i => ?_) fun i => by dsimp only; gcongr; simp
  dsimp only; grw [excess_union]; linarith

theorem tendsto_set (p : Pos t) (o : 𝓣.IsSpannedBy N A) (l : 0 < Λ) : Tendsto (fun i => Λ * excess K (X.κ i * Λ) (tens A (X.pad t i)) ∅) late (𝓝 (𝓣.h t N Λ)) :=
  𝓣.tendsto_drop p o.over (finite_tens o.1 (Set.finite_singleton (𝓣.c t))) (fun i => by simpa only [tens_eq, Set.image2_union_right] using o.tens (𝓣.of p i)) l

theorem h_le {A' N'} {r : ℕ} (p : Pos t) (q : Pos a) (o : 𝓣.IsSpannedBy N A) (o' : 𝓣.IsSpannedBy N' A') (m : 𝓣.IsSpannedBy M B) (short : B.ncard ≤ r) (l : 0 < Λ)
    (le : ∀ᶠ i in late, excess K (X.κ i) (tens A (X.pad t i)) (tens A' (X.pad a i)) ≤ ε) : 𝓣.h t (M * N) Λ ≤ 𝓣.h a (M * N') Λ + (Λ + 1) * r * ε := by
  have lim {t N A} (p : Pos t) (o : 𝓣.IsSpannedBy N A) := 𝓣.tendsto_drop (C := fun i => tens B (tens A (X.pad t i))) p (m.over.mul o.over)
    (finite_tens m.1 (finite_tens o.1 (Set.finite_singleton (𝓣.c t)))) (fun i => by simpa only [tens_eq, Set.image2_union_right, mul_assoc] using m.tens (o.tens (𝓣.of p i))) l
  refine le_of_tendsto_of_tendsto (lim p o) ((lim q o').add_const _) (le.mono fun i le => ?_)
  have := (excess_le_mul (c := (Λ + 1) / Λ) (Λ := X.κ i * Λ) ((one_le_div l).2 (by simp))).trans <| mul_le_mul_of_nonneg_left
    ((excess_mono (by rw [mul_assoc, mul_div_cancel₀ _ l.ne']; nlinarith [unit_pos X i]) subset_rfl subset_rfl).trans le) (by positivity)
  dsimp only; grw [excess_triangle _ (tens B (tens A' (X.pad a i))), excess_tens_row m.1 short, this]; exact le_of_eq (by field_simp; ring)

theorem h_one (p : Pos t) (l : 0 < Λ) : 𝓣.h t 1 Λ = min (X.len (real t)) Λ := by
  refine (tendsto_nhds_unique (𝓣.tendsto_set p .one l) (by simpa only [one_tens] using (isStable_odd_image (X.stable p) (X.finite t) Λ l).const_mul Λ)).trans ?_
  rw [mul_min_of_nonneg _ _ l.le, mul_one, mul_div_cancel₀ _ l.ne', X.len_real p, min_comm]

theorem h_terms {l : Filter ℕ} (s : X.Terms l a C) (z : ∀ n, 𝓣.IsSpannedBy (Z n) (C n)) (p : Pos t) (q : Pos (a + t)) (o : N.Over 𝓣.k ⊤) (l0 : 0 < Λ) (e : 0 < ε) :
    ∀ᶠ n in l, 𝓣.h t (N * Z n) Λ ≤ 𝓣.h (a + t) N Λ + ε := by
  obtain ⟨B, b⟩ := AutomorphicFormDictionary.exists_set o
  obtain ⟨δ, pos, small⟩ := exists_pos_mul_lt e ((Λ + 1) * B.ncard)
  filter_upwards [s p pos] with n h
  grw [𝓣.h_le (ε := δ) p q (z n) .one b le_rfl l0 (by simpa only [one_tens]), small, mul_one]

theorem h_pad (p : Pos t) (q : Pos a) (o : N.Over 𝓣.k ⊤) (l : 0 < Λ) (lt : 𝓣.h (a + t) N Λ < u) : ∀ᶠ i in late, 𝓣.h t (N * 𝓣.T a i) Λ < u := by
  refine (𝓣.h_terms (fun t ε p e => ?_) (𝓣.of q) p (q.add p) o l (half_pos (sub_pos.2 lt))).mono fun _ h => by linarith
  filter_upwards [(𝓣.shifts q).scalars.terms p (half_pos e), X.mul q p (half_pos e)] with n a b
  filter_upwards [a, b] with i a b
  grw [union_tens, excess_union, a, b, add_halves]

end Systems
end FormsAsCovers.Blur.Long
