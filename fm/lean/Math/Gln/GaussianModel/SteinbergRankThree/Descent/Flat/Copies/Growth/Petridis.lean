import Gln.GaussianModel.MaassForms.Variety.StableHull.Petridis
import Gln.GaussianModel.MaassForms.Variety.Hull.CoveringsInclusions

namespace SteinbergRankThree.Hodge.Growth
open GaussianFoundations GaussianFoundations.Galois Lin.Sub Maass Hulls Petridis Sys Filter Topology

variable {Ω : Lin} [Tensor Ω] {k : SubField Ω} {T B X Y : Sys Ω} {A J K : Ω.Sub Unit} {t t' z ζ ζ' μ σ θ s a ε Λ : ℝ}

def Grows (k : SubField Ω) (t ζ : ℝ) (X B : Sys Ω) : Prop :=
  ∀ M : Sys Ω, M.Over k ⊤ → ∀ Λ ≥ 0, (M * (B * X)).hull k (t * Λ) ≤ t * ((M * B).hull k Λ + ζ * Λ)

def Corank (k : SubField Ω) (Λ : ℝ) (X : Sys Ω) (c : ℝ) : Prop := ∃ K : Sys Ω, K.IsSub k X ∧ Λ * K.rank ≤ K.raw k Λ ∧ X.size - K.size ≤ c

theorem Grows.mul (h : Grows k t ζ X B) (h' : Grows k t' ζ' Y B) (x : X.Over k ⊤) (p : 0 ≤ t) (p' : 0 ≤ t') :
    Grows k (t * t') (ζ + ζ') (X * Y) B := fun M m Λ l => by
  have := h' _ (m.mul x) _ (mul_nonneg p l)
  grw [show M * X * B = M * (B * X) by ac_rfl, h M m Λ l] at this
  convert this using 1
  · ac_rfl
  · ring

theorem Grows.pow (h : Grows k t ζ X B) (x : X.Over k ⊤) (p : 0 ≤ t) (L : ℕ) : Grows k (t ^ L) (L * ζ) (X ^ L) B := by
  induction L with
  | zero => simp [Grows]
  | succ L ih => simpa [pow_succ, add_mul] using ih.mul h (x.pow L) (pow_nonneg p L) p

theorem full_sup (j : k J) (c : k K) (l : 0 ≤ Λ) (h : Λ * exc J A ≤ rawHull k Λ J A) (h' : Λ * exc K A ≤ rawHull k Λ K A) :
    Λ * exc (J ⊔ K) A ≤ rawHull k Λ (J ⊔ K) A := by
  have := unnormalisedHull_add_quot c l (le_sup_right (a := J)) A
  rw [unnormalisedHull_sup_of_le c l le_sup_right] at this
  rw [excess_sup_eq_add₅]
  linarith [mul_exc_sub_unnormalisedHull_anti j l (le_sup_left (a := A) (b := K))]

theorem supermodular_rk_sub_rawHull {U : Set Site} {P : Ω.Sub Unit} (p : On U P) (l : 0 ≤ Λ) (t : ℝ) (N A : Ω.Sub Unit) :
    Supermodular (IsAdmissibleSubspace k U N) fun B => t * rk B - rawHull k Λ (B ⊓ P) A :=
  have h := supermodular_petridis_function k p t N A
  have : Continuous fun B : Ω.Sub Unit => rawHull k Λ B A := (LipschitzWith.of_le_add fun B C =>
    (rawHull_le_add_excess l B C A).trans (add_le_add_right (excess_le_dist₂ B C) _)).continuous
  { nonempty := h.nonempty
    sup := h.sup
    inf := h.inf
    add_le {X Y} x y := by
      have h := unnormalisedHull_submodular (k := k) l (X ⊓ P) A (Y ⊓ P) A
      rw [sup_idem, inf_idem, ← inf_inf_distrib_right, ← (On.indep_compl p x.2.1).symm.sup_inf (On.indep_compl p y.2.1).symm] at h
      linear_combination h - t * rk_sup_add_inf X Y
    closed c := ((k.closed Unit).inter ((On.closed _ Unit).inter isClosed_Iic)).inter
      (isClosed_le (g := fun B => t * rk B - rawHull k Λ (B ⊓ P) A) continuous_const (.sub (by fun_prop) (this.comp (by fun_prop))))
    bounded := ⟨|t|, fun X _ => by nlinarith [unnormalisedHull_nonneg (k := k) (N := X ⊓ P) (A := A) l, rk_nonneg X, rk_le_one X, le_abs_self t, abs_nonneg t]⟩ }

theorem pow_le_exp (p : 0 ≤ t) (L : ℕ) : (1 + t / L) ^ L ≤ t.exp := by
  simpa [neg_div] using Real.one_sub_div_pow_le_exp_neg (t := -t) (n := L) (by linarith [L.cast_nonneg (α := ℝ)])

variable [Complete Ω] (r : k.Rich)
include r

theorem Grows.covers (h : Grows k t ζ X B) (o : T.Over k ⊤) (x : X.Over k ⊤) (b : B.IsSub k T) (t1 : 1 ≤ t) (s0 : 0 < σ) (s1 : σ ≤ 1)
    (large : σ * T.rank ≤ B.rank) : Covers k (t - σ + t * ζ) T X := fun M m Λ l => by
  have ob := b.over o ((mul_pos s0 o.pos).trans_le large)
  have h₁ := (hull_le_mul r (x.mul m).source ob l).trans (hull_mono l (le_mul_of_one_le_left l t1))
  have h₂ := (b.mul_right m.source).raw_le_raw l
  rw [show X * M * B = M * (B * X) by ac_rfl] at h₁
  rw [(ob.mul m).raw_eq_rank_mul_hull, (o.mul m).raw_eq_rank_mul_hull, Sys.rank_mul, Sys.rank_mul, mul_comm B] at h₂
  have := hull_nonneg (X := M * B) (k := k) l
  have m0 := m.pos
  grw [← large] at h₂
  have h₃ : σ * (M * B).hull k Λ ≤ (T * M).hull k Λ := le_of_mul_le_mul_left (by linarith) (mul_pos o.pos m0)
  linarith [h M m Λ l, mul_le_mul_of_nonneg_left ((m.mul ob).hull_le l) (sub_nonneg.2 (s1.trans t1))]

omit r in
theorem grows_of_tame (h : Tame k X z (t * X.rank) B) (b : B.Over k ⊤) (x : X.Over k ⊤) (p : 0 ≤ t) (small : z ≤ ζ * (B.rank * X.rank)) :
    Grows k t ζ X B := fun M m Λ l => by
  obtain ⟨Y, y, e, -⟩ := exists_minimiser (b.mul m).source l
  have tl := mul_nonneg p l
  replace h := h M Y m y _ tl
  have := (Y * X).rank_nonneg
  have m0 := m.pos
  grw [hull_le (source_mem_mul y.source x.source) tl, small] at h
  rw [(b.mul m).raw_eq_rank_mul_hull] at e
  rw [← mul_assoc, mul_comm M]
  simp only [Sys.rank_mul] at h e
  exact le_of_mul_le_mul_left (by linear_combination h - t * X.rank * e) (mul_pos (mul_pos b.pos m0) x.pos)

theorem exists_slow (o : T.Over k ⊤) (x : X.Over k ⊤) (l : 0 ≤ Λ) (p : 0 ≤ t) : ∃ (B : Sys Ω) (z : ℝ), B.IsSub k T ∧ Tame k X z t B ∧
    (∀ u ≥ 0, (B * X).raw k u ≤ (B * X).raw k Λ + (u - Λ) * z) ∧ t * (T.size - B.size) + (B * X).raw k Λ ≤ (T * X).raw k Λ ∧
      ∀ M c, M.Over k ⊤ → Corank k Λ (B * M) c → Corank k Λ (B * M * X) (t * c) := by
  obtain ⟨P, D, N, A, U, u, oP, oD, n, a, rfl, rfl⟩ := Sys.exists_pair X T
  have kp := (over_sys.1 x).1
  have mul {N A} (n : On Uᶜ N) (a : On Uᶜ A) := sys_mul_of_disjoint disjoint_compl_left n a oP oD
  obtain ⟨B, top⟩ : ∃ B, IsMaximiser (IsAdmissibleSubspace k U N) (fun B => t * rk B - rawHull k Λ (B ⊓ P) (A ⊔ D)) B := ⟨_, (supermodular_rk_sub_rawHull oP l ..).least⟩
  have ⟨kb, b, le⟩ := top.mem
  obtain ⟨J, min⟩ : ∃ J, IsMinimiser k Λ (B ⊓ P) (A ⊔ D) J := ⟨_, isMinimiser (k.inf kb kp) l _⟩
  obtain ⟨S, s, d, oB, oA, j⟩ : ∃ S : Set Site, S.Countable ∧ Disjoint S U ∧ On S B ∧ On S A ∧ On (S ∪ U) J := by
    obtain ⟨W, w, n₁, a₁, j₁⟩ := Site.exists_large ((eventually_on B).and ((eventually_on A).and (eventually_on J)))
    exact ⟨W ∩ Uᶜ, w.mono Set.inter_subset_left, disjoint_compl_left.mono_left Set.inter_subset_right, On.inter n₁ b, On.inter a₁ a,
      On.mono j₁ fun i m => (em (i ∈ U)).elim .inr fun h => .inl ⟨m, h⟩⟩
  have best : IsMaximiser (IsAdmissibleSubspace k U B) (scaledRankSubExcess t P J) B := ⟨⟨kb, b, le_rfl⟩, fun Y y => by
    unfold scaledRankSubExcess
    linarith [top.le (Y := Y) ⟨y.1, y.2.1, y.2.2.trans le⟩, min.eq, rawHull_le (N := Y ⊓ P) (A := A ⊔ D) l min.mem]⟩
  refine ⟨_, _, isSub_sys kb le A, tame_of_best r s u d oA oP oD j kp min.mem oB best, fun u q => ?_, ?_, ?_⟩
  · simpa only [mul b a, raw_sys_eq_unnormalisedHull] using min.tangent q
  · simp only [size_sys, mul n a, mul b a, raw_sys_eq_unnormalisedHull]
    linarith [top.le (Y := N) ⟨(over_sys.1 o).1, n, le_rfl⟩]
  rintro M c om ⟨Y, y, full, small⟩
  replace full := (mul_le_mul_of_nonneg_right full x.pos.le).trans (unnormalizedHull_le_mul r y.source x.source l)
  obtain ⟨M, C, W, -, w, m, oC, rfl⟩ := M.exists_off (s.union u)
  have km := (over_sys.1 om).1
  replace m := On.compl m w; replace oC := On.compl oC w
  rw [sys_mul (N' := M) (A' := C) oB oA (On.mono m (by simp)) (On.mono oC (by simp))] at y small ⊢
  have bm : On Uᶜ (B ⊓ M) := Class.inf _ b (On.mono m (by simp))
  have ac : On Uᶜ (A ⊔ C) := Class.sup _ a (On.mono oC (by simp))
  have ad : On (S ∪ U) (A ⊔ D) := Class.sup _ (On.mono oA (by simp)) (On.mono oD (by simp))
  obtain ⟨Y, ky, ly, oy, rfl⟩ := exists_sub_off y u bm ac
  rw [mul_assoc, ← Sys.rank_mul, mul oy ac, rank_sys, raw_sys_eq_unnormalisedHull] at full
  have sub : J ⊓ M ⊔ Y ⊓ P ≤ B ⊓ M ⊓ P := sup_le (inf_right_comm B P M ▸ inf_le_inf_right _ min.le) (inf_le_inf_right _ ly)
  rw [mul bm ac]
  refine ⟨_, isSub_sys (k.sup (k.inf min.mem km) (k.inf ky kp)) sub _, ?_, ?_⟩
  · rw [rank_sys, raw_sys_eq_unnormalisedHull]
    refine full_sup (k.inf min.mem km) (k.inf ky kp) l ?_ full
    rw [sup_right_comm, excess_inf_sup_of_on_compl₂ j ad m oC, ← mul_assoc, ← min.unnormalisedHull_self l le_rfl le_rfl]
    exact le_unnormalisedHull_inf_sup r l min.mem km j ad m oC
  · simp only [size_sys] at small ⊢
    grw [← excess_of_ge₂ sub, sup_comm, ← sup_inf_assoc_of_le _ (inf_le_left.trans (ly.trans inf_le_right)), inf_comm (_ ⊔ J),
      excess_inf_right_of_le₂ (inf_le_left.trans inf_le_right), sup_comm, petridis r s u oP j oB best km m ⟨ky, oy, ly⟩, small]

theorem IsSub.corank_le (b : B.IsSub k T) (o : T.Over k ⊤) (x : X.Over k ⊤) (l : 0 ≤ Λ) (t1 : 1 < t)
    (h : t * X.rank * (T.size - B.size) + (B * X).raw k Λ ≤ (T * X).raw k Λ) (few : (T * X).hull k Λ ≤ T.hull k Λ + (t - 1) * s) :
      T.size - B.size ≤ s * T.rank := by
  grw [← unnormalizedHull_le_mul r b.source x.source l, ← sub_le_iff_le_add.2 (b.unnormalizedHull_le_add l), o.raw_eq_rank_mul_hull, (o.mul x).raw_eq_rank_mul_hull, Sys.rank_mul] at h
  · exact le_of_mul_le_mul_left (by linarith [mul_le_mul_of_nonneg_left few (mul_pos o.pos x.pos).le]) (mul_pos (sub_pos.2 t1) x.pos)
  · exact x.pos.le

theorem exists_covers_pow (a1 : 1 < a) (e : 0 < ε) : ∃ δ > 0, ∀ {T X : Sys Ω} {u : ℝ} {L : ℕ}, T.Over k ⊤ → X.Over k ⊤ → 0 < u → 0 < L →
    (1 - δ / L) * u ≤ T.hull k u → (T * X).hull k (a * u) ≤ (1 + δ / L) * u → Covers k ε T (X ^ L) := by
  obtain ⟨c, c0, c1, c2⟩ := ((eventually_le_nhds (show (0 : ℝ) < 1 / 6 by simp)).and ((Continuous.tendsto' (f := fun c : ℝ =>
    c.exp - (1 - 3 * c) + c.exp * (4 * c ^ 2 / (a - 1))) (by fun_prop) 0 0 (by simp)).eventually_le_const e)).exists_gt
  refine ⟨c ^ 2, by positivity, fun {T X u L} o x u0 L0 full few => ?_⟩
  have a0 := sub_pos.2 a1
  have le := le_mul_of_one_le_left u0.le a1.le
  have t1 : 1 < 1 + c / L := lt_add_of_pos_right _ (by positivity)
  have T0 := o.pos
  have X0 := x.pos
  obtain ⟨B, z, b, tame, tail, size, -⟩ := exists_slow (Λ := a * u) (t := (1 + c / L) * X.rank) r o x (by positivity) (by positivity)
  replace size := IsSub.corank_le (s := 2 * c * u) r b o x (by positivity) t1 size (by
    linear_combination few + full + hull_mono (X := T) (k := k) u0.le le)
  have large : (1 - 3 * c) * T.rank ≤ B.rank := by
    have h := b.cost_raw_le_size_sub_add_mul_rank u0.le
    have : c ^ 2 / L ≤ c := (div_le_self (sq_nonneg c) (Nat.one_le_cast.2 L0)).trans (by nlinarith)
    grw [o.raw_eq_rank_mul_hull, size, ← full, this] at h
    exact le_of_mul_le_mul_left (by linarith) u0
  have half : T.rank / 2 ≤ B.rank := by nlinarith
  have g := grows_of_tame (ζ := 4 * (c ^ 2 / L) / (a - 1)) tame (b.over o (by linarith)) x (by positivity) (by
    have h := (b.mul_right x.source).unnormalisedHull_sub_le (o.mul x).source u0.le le
    grw [(o.mul x).raw_eq_rank_mul_hull, (o.mul x).raw_eq_rank_mul_hull, Sys.rank_mul, few, ← hull_le_mul r o.source x u0.le, ← full] at h
    grw [← half, div_mul_eq_mul_div, le_div_iff₀ a0]
    exact le_of_mul_le_mul_left (by linarith [tail u u0.le]) u0)
  refine ((g.pow x (by positivity) L).covers r o (x.pow L) b (one_le_pow₀ t1.le) (by linarith) (by linarith) large).mono ?_
  grw [pow_le_exp c0.le, ← c2]
  apply le_of_eq; field

theorem exists_grows {L : ℕ} (o : T.Over k ⊤) (x : X.Over k ⊤) (l : 0 < Λ) (t1 : 1 < t) (a0 : 0 ≤ a) (a1 : a < 1) (s0 : 0 < s) (p : 0 < θ)
    (m0 : 0 < μ) (gap : t ^ L ≤ (1 - θ) * μ) (few : (T * X).hull k Λ + (t - 1) * (s * Λ) ≤ t * T.hull k Λ) :
      ∃ B : Sys Ω, B.IsSub k T ∧ θ * s * T.rank ≤ B.rank ∧ ∀ ζ ≥ 0,
        (T * X ^ L).hull k Λ ≤ (T * X ^ L).hull k (a * Λ) + ζ * (θ * s * (1 - a)) * Λ → Grows k μ ζ (X ^ L) B := by
  have T0 := o.pos
  have X0 := x.pos
  have y := x.pow L
  have Y0 := y.pos
  obtain ⟨B, -, b, -, -, size, step⟩ := exists_slow (t := t * X.rank) r o x l.le (by positivity)
  replace size := IsSub.corank_le (s := T.hull k Λ - s * Λ) r b o x l.le t1 size (by linarith)
  have many : s * Λ * T.rank ≤ B.raw k Λ := by linarith [b.unnormalizedHull_le_add l.le, o.raw_eq_rank_mul_hull Λ]
  have B0 : 0 < B.raw k Λ := many.trans_lt' (by positivity)
  have ob := b.over o (pos_of_mul_pos_right (B0.trans_le (raw_le_mul_rank b.source l.le)) l.le)
  have (L : ℕ) : Corank k Λ (B * X ^ L) (t ^ L * (X ^ L).rank * B.raw k Λ) := by
    induction L with
    | zero =>
      obtain ⟨K, i, e, f, -⟩ := exists_minimiser b.source l.le
      exact ⟨K, by simpa, (f Λ l.le le_rfl).ge, by simpa [e] using mul_nonneg l.le K.rank_nonneg⟩
    | succ L ih => convert step _ _ (x.pow L) ih using 1 <;> simp only [pow_succ, Sys.rank_mul] <;> ac_rfl
  obtain ⟨K, i, full, small⟩ := this L
  obtain ⟨C, _, c, -, tame, -, size⟩ := exists_tame r ob y i (μ * (X ^ L).rank) (μ * (X ^ L).rank)
  have large : θ * s * T.rank ≤ C.rank := by
    grw [small, gap] at size
    have : B.size - C.size ≤ (1 - θ) * B.raw k Λ := le_of_mul_le_mul_left (by linarith) (mul_pos m0 Y0)
    exact le_of_mul_le_mul_left (by linarith [c.cost_raw_le_size_sub_add_mul_rank l.le, mul_le_mul_of_nonneg_left many p.le]) l
  refine ⟨C, c.trans b, large, fun ζ z tail => grows_of_tame tame (c.over ob (large.trans_lt' (by positivity))) y m0.le ?_⟩
  have h := (i.trans (b.mul_right y.source)).unnormalisedHull_sub_le (o.mul y).source (mul_nonneg a0 l.le) (mul_le_of_le_one_left l.le a1.le)
  grw [(o.mul y).raw_eq_rank_mul_hull, (o.mul y).raw_eq_rank_mul_hull, Sys.rank_mul, tail, ← full, raw_le_mul_rank i.source (mul_nonneg a0 l.le)] at h
  grw [← large]
  exact le_of_mul_le_mul_left (by linarith) (mul_pos (sub_pos.2 a1) l)

end SteinbergRankThree.Hodge.Growth
