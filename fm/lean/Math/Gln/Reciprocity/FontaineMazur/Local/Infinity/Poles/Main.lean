import Gln.Reciprocity.FontaineMazur.Local.Infinity.Poles.Chain

noncomputable section

open Real Filter MeasureTheory NumberField CatZeroCone EuclideanCone FontaineMazurTheory.Fine FontaineMazurTheory.Fine.Scale FontaineMazurTheory.Boxes FontaineMazurTheory.Local.Lattice
open FontaineMazurTheory.Character (IsGoodFrobenius)
open FontaineMazurTheory.Traces (Points logRange)
open scoped NNReal RealInnerProductSpace

namespace FontaineMazurTheory.Local.Infinity.Poles

variable {K : Type} [Group K] [TowerGroup K] {Ω : Type} [Field Ω] [CharZero Ω] [IsGalois ℚ Ω] {Λ : DepthSpace}
  {G : Ground Λ} {T : Tower K Ω G} {B : Base} {ι : Type} [Fintype ι] [DecidableEq ι] {V : Rep T B ι} {bad : Finset ℕ}

variable {I : Type} {S : Scale I} {n N R : I → ℕ} {r u : I → ℝ}

variable (S) in
theorem isAlmostHom_sparse (n m R : I → ℕ) : S.IsAlmostHom fun i (z : Ball (n i) × Ball (m i)) => ((z.1.val + R i * z.2.val : ℕ) : ℤ) :=
  ((isAlmostHom_val _).comp isAlmostHom_fst).add
    ((isAlmostHom fun i => AddMonoidHom.mulLeft (R i : ℤ)).comp ((isAlmostHom_val _).comp isAlmostHom_snd))

theorem sparse_mem {n m N R : ℕ} {r e : ℝ} {v : T.Place} {a : 𝓞 B.E} (hp : (T.prime v).Prime)
    (eq : (V.adic (T.gal (T.sheet v))).trace * T.prime v = algebraMap _ _ a) (size : ‖B.emb a‖ ≤ exp e) (le : n * log 2 + e ≤ r) (z : Ball n × Ball m) :
    ((z.1.val + R * z.2.val) • 1 - ((z.1.val + R * z.2.val) % T.prime v) • 1, z.2) ∈ hyperplane V N m R r v := by
  refine ⟨a, _, eq, .trans ?_ (sub_mod_mul eq N (z.1.val + R * z.2.val)), ?_⟩
  · simp only [mul_sub, Matrix.mul_smul, mul_one, Matrix.trace_sub, Matrix.trace_smul, nsmul_eq_mul (α := Res B _), trace_reduced]
  rw [← nsmul_eq_mul _ a, map_nsmul, ← Nat.cast_smul_eq_nsmul ℝ, ← sub_smul, _root_.norm_smul]
  grw [← le, exp_add, size]
  gcongr
  have p1 : (1 : ℝ) ≤ T.prime v := Nat.one_le_cast.2 hp.pos
  have up := Nat.cast_div_le (α := ℝ) (m := z.1.val + R * z.2.val) (n := T.prime v)
  have down := Nat.lt_floor_add_one (((z.1.val + R * z.2.val : ℕ) : ℝ) / T.prime v)
  rw [Nat.floor_div_eq_div] at down
  rw [Nat.cast_add, add_div, Nat.cast_mul] at up down
  exact abs_le.2 ⟨by linarith [one_le_exp (x := n * log 2) (by positivity), show 0 ≤ (z.1.val : ℝ) / T.prime v by positivity],
    by linarith [div_le_self z.1.val.cast_nonneg p1, val_le z.1]⟩

theorem preimage_mem {m N R : ℕ} {r : ℝ} {v : T.Place} {a : 𝓞 B.E} (eq : (V.adic (T.gal (T.sheet v))).trace * T.prime v = algebraMap _ _ a)
    {z} (h : z ∈ almostPreimage (traceOf (reduced V N (T.gal (T.sheet v)))) (ball B N r)) : (z.1, 0) ∈ hyperplane V N m R (r + 1) v := by
  obtain ⟨x, y, ⟨_, hb, _, hc, e⟩, rfl⟩ := h
  obtain ⟨b, lb, rfl⟩ := exists_of_mem_ball hb
  obtain ⟨c, lc, rfl⟩ := exists_of_mem_ball hc
  refine ⟨a, b - c, eq, by simpa [mul_sub] using (congrArg Prod.fst e).symm, ?_⟩
  simpa using (norm_sub_le_of_le lb lc).trans (by rw [exp_add, ← mul_two]; gcongr; exact exp_one_gt_two.le : _ ≤ exp (r + 1))

variable [Registers G] [Nonempty ι] {𝒱 : Set T.Place}

namespace Settings

variable (F : Settings V bad) (𝔞 : Ideals G T.primes)

abbrev kernelBox (n N R : ℕ) (r u : ℝ) :=
  glued G.points (fun z => (z.1.val + R * z.2.val) • ((1, 0) : Reg ι (Res B N) 1)) (𝔞.sparse n R u) (F.box N r (u + n * log 2) u)

variable (S n R u) in
theorem glues [len : IsLength S n] [IsLength S N] (hr : ∀ i, r i ∈ Set.Icc 0 (N i * log 2)) :
    Glues (P := fun _ => G.points) S (fun i => F.box (N i) (r i) (u i + n i * log 2) (u i))
      (fun i z => (z.1.val + R i * z.2.val) • ((1, 0) : Reg ι (Res B (N i)) 1)) fun i => 𝔞.sparse (n i) (R i) (u i) :=
  ⟨isAlmostHom_smul (isAlmostHom_sparse ..) _, (𝔞.sparse_box R u len.1).1, F.sharp S hr fun _ => le_add_of_nonneg_right (by positivity),
    (𝔞.sparse_box R u len.1).2⟩

variable {𝔞} in
theorem exists_large (pole : HasPole V bad) (band : IsBoundedBelowRealPlaces T 𝒱) (collapse : 𝔞.Collapse (T.depth 𝒱)) {c : ℕ} {r : ℕ → ℝ}
    (room : ∀ n : ℕ, ∀ l ∈ Set.Icc 0 (n * log 2), HasRoom V n (c * (n + 1)) (r n + (n * log 2 - l))) (b : ℝ) :
    ∃ C : ℝ, ∀ h > 0, ∃ (n R : ℕ) (u : ℝ), h ≤ n ∧ log (log R) ≤ C / h * n ∧
      Fintype.card (ι × ι) * ∑ _ : InfinitePlace B.E, 2 * r n + b + n * log 2 / 4 ≤
        (G.pairingAt (exp (u + n * log 2 / 2) • T.depth 𝒱)).pair (F.kernelBox 𝔞 n (c * (n + 1)) R (r n) u) (G.points.sum 0 (G.points.neg _)) := by
  obtain ⟨C, collapse⟩ := collapse
  refine ⟨C / 2, fun h pos => ?_⟩
  obtain ⟨R, small, u, collapse⟩ := collapse (2 * h)
  let n k := 2 * h * k
  let N k := c * (n k + 1)
  have : IsLength levels fun k => k := ⟨levels.bounded_size⟩
  have : IsLength levels n := this.of_le (2 * h) fun k => Nat.mul_le_mul_left _ k.le_succ
  have : IsLength levels N := this.of_le c fun _ => le_rfl
  have hr k : r (n k) ∈ Set.Icc 0 (N k * log 2) := by simpa only [sub_self, add_zero] using (room (n k) _ ⟨by positivity, le_rfl⟩).mem
  have glues := F.glues levels n R u 𝔞 hr
  have sharp := glues.join.sharp
  have := sharp.1
  let f k (l : ℝ) (Y) := (G.pairingAt (exp (u k + l) • T.depth 𝒱)).pair (F.kernelBox 𝔞 (n k) (N k) (R k) (r (n k)) (u k)) (G.points.sum 0 Y)
  let g k l := f k l (F.box (N k) (r (n k) + (n k * log 2 - l)) (u k + l) (u k))
  have mem {j : ℝ} (j0 : 0 ≤ j) (le : j ≤ 2 * h) (k : ℕ) : j * k * log 2 ∈ Set.Icc 0 (n k * log 2) := ⟨by positivity, by simp only [n]; push_cast; gcongr⟩
  have chain (j : ℕ) (ge : h ≤ j) (le : j ≤ 2 * h) :
      levels.Small fun k => g k (j * k * log 2) + j * k * log 2 - (g k (h * k * log 2) + h * k * log 2) := by
    induction j, ge using Nat.le_induction with
    | base => exact small_of_nonpos fun _ => (sub_self _).le
    | succ j ge ih =>
      have low := mem j.cast_nonneg (mod_cast Nat.le_of_succ_le le)
      have high := mem (j := j + 1) (by positivity) (mod_cast le)
      have step : levels.Small fun k => g k ((j + 1) * k * log 2) + (j + 1) * k * log 2 - (g k (j * k * log 2) + j * k * log 2) :=
        F.step (n := n) (N := N) (u := u) pole band 𝔞 (fun k => room _ _ (low k)) (fun k => room _ _ (high k)) (fun k => (low k).1)
          (fun k => by gcongr; simp) (fun k => (high k).2) (fun _ => by ring) sharp fun E z m => by
            have := glues.mem_part E (collapse u le_rfl j le (by omega) E z m)
            simp only [ZMod.val_zero, mul_zero, add_zero] at this
            exact this
      exact (step.add (ih (by omega))).mono fun k => by push_cast; linarith
  have top : levels.Small fun k => Fintype.card (ι × ι) * ∑ _ : InfinitePlace B.E, 2 * r (n k) - g k (n k * log 2) :=
    small_of_elements (fun k => G.pairingAt (exp (u k + n k * log 2) • T.depth 𝒱)) fun E => by
      simp only [g, sub_self, add_zero]
      rw [E.value_sub, sub_nonpos]
      refine le_trans ?_ (dim_part_inf sharp glues.right.1 E).ge
      rw [inf_eq_right.2 (glues.le_part E), F.dim_eq hr E (F.isBox _ fun _ => le_add_of_nonneg_right (by positivity))]
  have bottom : levels.Small fun k => g k (h * k * log 2) - f k (h * k * log 2) (G.points.neg _) := by
    have half := mem h.cast_nonneg (by linarith [h.cast_nonneg (α := ℝ)])
    have crude := (F.sharp levels (n := N) (fun k => (room _ _ (half k)).mem) fun k => le_add_of_nonneg_right (a := u k) (half k).1).1
    refine small_of_elements (fun k => G.pairingAt (exp (u k + h * k * log 2) • T.depth 𝒱)) fun E => ?_
    rw [E.value_sub, sub_nonpos]
    refine (dim_part_inf sharp crude E).trans_le (le_trans ?_ (dim_part_inf sharp isCrudeSubgroup_neg E).ge)
    rw [E.group_neg, inf_top_eq]; exact E.dim_mono inf_le_left
  obtain ⟨k, ⟨le, hR⟩, k0⟩ := (((((chain (2 * h) (by omega) le_rfl).add top).add (bottom.add (levels.small_const b)) (h * log 2 / 2)
    (by positivity)).and small).and (eventually_gt_atTop 0)).exists
  have eq : (n k : ℝ) = 2 * h * k := by simp [n]
  refine ⟨n k, R k, u k, by simp only [n]; nlinarith, hR.trans_eq (by rw [eq]; field_simp), ?_⟩
  change _ ≤ f k (n k * log 2 / 2) _
  rw [show n k * log 2 / 2 = h * k * log 2 by rw [eq]; ring, eq]
  simp only [eq, Nat.cast_mul, Nat.cast_ofNat] at le
  linarith

set_option maxHeartbeats 400000 in
theorem kernel_le [len : IsLength S n] [IsLength S N] (hr : ∀ i, r i ∈ Set.Icc 0 (N i * log 2))
    (wide : ∀ i, F.twist.exists_trace.choose + (1 + 2 * |V.β + 1|) * (n i * log 2) ≤ r i) (small : S.Small fun i => log (log (R i)))
    {W : I → Type} [∀ i, Fintype (W i)] {C : ∀ i, Probe T.toSites (W i)} {e : I → ℝ} (he : S.Small e)
    (near : ∀ i, IsNear V bad (C i) (u i) (n i * log 2) (e i)) {M : I → Type} [∀ i, AddCommGroup (M i)] [∀ i, Finite (M i)] [mod : S.Moderate M]
    (f : ∀ i, Matrix ι ι (Res B (N i)) × Ball (𝔞.width * n i) →+ M i) {z : ∀ i, W i → G.points.Point (M i)} {L : ∀ i, W i → Set (M i)}
    (rep : (S.comap Sigma.fst).Represents (P := fun _ => G.points) (fun j : Σ i, W i => z j.1 j.2) fun j => L j.1 j.2)
    (maps : (S.comap Sigma.fst).Maps (fun j : Σ i, {x : W i × T.Place // (C i).fn x.1 x.2 ≠ 0} => f j.1)
      (fun j => hyperplane V _ _ (R j.1) (r j.1 + 1) j.2.1.2) fun j => L j.1 j.2.1.1)
    {s : ℕ} (hs : 0 < s) (crude : S.IsCrudeSubgroup₂ (P := fun _ => G.points) fun i => bary (C i).apart fun k => datum G.points s false (z i k))
    {β : I → G.points.Pairing} [∀ i, (β i).IsLocal] (E : Elements S (P := fun _ => G.points) β) :
    (E.value fun i => (β i).pair (F.kernelBox 𝔞 (n i) (N i) (R i) (r i) (u i)) (G.points.sum 0 (G.points.neg _))) ≤
      E.dim ((E.group fun i => bary (C i).apart fun k => datum G.points s false (z i k)).comap (E.map fun i => (f i).comp (.inl _ _))) := by
  have upper {i k w} (ne : (C i).fn k w ≠ 0) : log (T.prime w) ≤ 2 * (n i * log 2) := by
    linarith [abs_le.1 ((near i).place k w ne).2.2.2.1, (near i).two_mul_le]
  choose W' _ C' π' v ref fine using fun i => exists_refines (F.level (N i)) (C i) (.Iic ⌊exp (2 * (n i * log 2))⌋₊) fun k w ne =>
    Finset.mem_Iic.2 (Nat.le_floor ((le_exp_log _).trans (exp_le_exp.2 (upper ne))))
  have total i := (near i).total.trans_eq (ref i).total.symm
  have pos i := (exp_pos _).trans_le (total i)
  have range : F.IsRange S N u (fun i => u i + n i * log 2) C' v :=
    ⟨fine, pos, he.mono fun i => by linarith [(le_log_iff_exp_le (pos i)).2 (total i)], fun i => u i + e i, e, he, by simpa using he,
      fun i => (exp_le_exp.2 (by linarith [(near i).two_mul_le])).trans (total i), fun i k w ne => by
        rw [(ref i).fn_eq ne, add_sub_cancel_left]; exact (near i).place _ w ((ref i).ne_zero ne)⟩
  have o := range.liesOver
  have ne (j : Σ i, W' i) := (ref j.1).ne_zero ((fine j.1).mem j.2)
  have rep' : range.scale.Represents (P := fun _ => G.points) (fun j => z j.1 (π' j.1 j.2)) fun j => L j.1 (π' j.1 j.2) :=
    rep.pull (p := fun j : Σ i, W' i => ⟨j.1, π' j.1 j.2⟩) fun ⟨_, h, le⟩ => (o.small h).mono fun _ => le _
  have maps' : range.scale.Maps (fun j => f j.1) (fun j => hyperplane V _ _ (R j.1) (r j.1 + 1) (v j.1 j.2)) fun j => L j.1 (π' j.1 j.2) :=
    Within.pull maps (p := fun j : Σ i, W' i => ⟨j.1, (_, _), ne j⟩) fun ⟨_, h, le⟩ => (o.small h).mono fun _ => le _
  choose a eq size using fun j : Σ i, W' i => F.twist.exists_trace.choose_spec 1 (range.good j.1 j.2).1 (by simpa using (range.good j.1 j.2).2)
  simp only [pow_one] at eq
  simp only [← (ref _).bary_eq] at crude ⊢
  have glues := F.glues S n R u 𝔞 hr
  have := glues.join.sharp.1
  let f' i : Reg ι (Res B (N i)) 1 × Ball (𝔞.width * n i) →+ M i := (f i).comp (.prodMap (.fst _ _) (.id _))
  have first := (isAlmostHom (S := S) f').comp (glues.hom.prod isAlmostHom_snd)
  have second : S.IsAlmostHom fun i a => f' i (a, 0) := (isAlmostHom f').comp (isAlmostHom_id.prod isAlmostHom_zero)
  have le i : u i ≤ u i + n i * log 2 := le_add_of_nonneg_right (by positivity)
  refine (dim_part_inf glues.join.sharp isCrudeSubgroup_neg E).trans_le ?_
  rw [E.group_neg, inf_top_eq]
  refine E.dim_le_of_injOn _ _ (E.map fun _ => .fst _ _) (fun x m => ?_) fun x _ => (map_eq_zero_iff _ (E.map_injective fun _ _ _ => ext_fst)).1
  rw [AddSubgroup.mem_comap, E.map_map (fun i => (f' i).comp (.inl _ _)) fun _ _ => rfl]
  refine glues.part_le crude f'
    (Poles.generate (fun i => (C' i).apart) pos hs (z := fun i k => z i (π' i k)) rep'.isCrudeSubgroup crude glues.left (𝔞.sparse_low u len.1 small) range.deep first fun E x m => ?_)
    (Poles.generate (fun i => (C' i).apart) pos hs (z := fun i k => z i (π' i k)) rep'.isCrudeSubgroup crude glues.right (F.isLow S hr le) range.deep second fun E x m => ?_) E x m
  all_goals have ln := o.length n; have := o.length N; have : range.scale.Moderate fun j => M j.1 := mod.mean
  · have ov := range.isOver hs
    simp only [add_sub_cancel_left] at ov
    have _ (j : Σ i, W' i) : NeZero (T.prime (v j.1 j.2)) := ⟨(ov.prime j).ne_zero⟩
    refine almostHomMap_mem_of_dvd (first.pull o.small) rep' (ov.bounded (n := fun j => n j.1) fun _ => le_rfl) (isAlmostHom_sparse _ _ _ fun j => R j.1)
      (fun j => f j.1 (1, 0)) ?_ E (𝔞.sparse_dvd (fun j => R j.1) ln.1 ov E x m)
    refine (Within.comp maps' fun j z => ⟨_, sparse_mem (n := n j.1) (ov.prime j) (eq j) (size j) ?_ z⟩).of_eq fun j z => ?_
    · rw [Nat.cast_one, one_mul]; grw [upper (ne j)]; linarith [wide j.1]
    · simp only [f', AddMonoidHom.comp_apply, ← map_nsmul, ← map_sub]
      congr 1
      exact Prod.ext rfl (by simp)
  · have node := F.trace_mem (fun j : Σ i, W' i => hr j.1) E (range.congruent hr (fun _ => le_rfl) le hs E m)
    rw [E.map_map (fun j => traceOf (reduced V _ (T.gal (T.sheet (v j.1 j.2))))) fun _ m => by simp [Matrix.trace_mul_comm m.1], ← mem_preimage] at node
    exact (represents_preimage ..).inducedElementHom_mem_of_represents rep' (second.pull o.small) (Within.comp maps' fun j z => ⟨_, preimage_mem (eq j) z.2⟩) node

end Settings

theorem IsTwist.nonempty_largeKernel (h : IsTwist V bad) (pole : HasPole V bad) (band : IsBoundedBelowRealPlaces T 𝒱) {𝔞 : Ideals G T.primes}
    (collapse : 𝔞.Collapse (T.depth 𝒱)) (A : ℝ) : Nonempty (LargeKernel V bad (T.depth 𝒱) A) := by
  obtain ⟨F⟩ := h.nonempty_settings
  have len (n : ℕ) : n * log 2 ≤ n + 1 := by nlinarith [log_two_lt_d9, n.cast_nonneg (α := ℝ)]
  have one (n : ℕ) : (1 : ℝ) ≤ n + 1 := by simp
  obtain ⟨a, ⟨a0, aA⟩, a1, a2⟩ := (((eventually_ge_atTop 0).and (eventually_ge_atTop A)).and
    ((eventually_ge_atTop (3 + |V.β + 1|)).and (eventually_ge_atTop (|h.exists_trace.choose| + (1 + 2 * |V.β + 1|))))).exists
  have share := (exists_share T (isOpen_sub V)).choose_spec.1
  have unit := B.unit_pos
  have large {x : ℝ} (pos : 0 < x) (y : ℝ) : ∀ᶠ c : ℕ in atTop, y ≤ c * x := (tendsto_natCast_atTop_atTop.atTop_mul_const pos).eventually_ge_atTop y
  obtain ⟨c, c1, c2, c3⟩ := ((large (log_pos one_lt_two) (a + 2)).and ((large one_pos (a * (a + 1))).and (large (mul_pos unit share) 1))).exists
  have room (n : ℕ) l (hl : l ∈ Set.Icc 0 (n * log 2)) : HasRoom V n (c * (n + 1)) (a * (n + 1) + (n * log 2 - l)) :=
    ⟨le_add_of_le_of_nonneg (by gcongr ?_ * ?_; exact len n) (sub_nonneg.2 hl.2), by push_cast; nlinarith [len n, hl.1, one n],
      by push_cast; nlinarith [one n]⟩
  obtain ⟨C, ex⟩ := F.exists_large pole band collapse room (Fintype.card (ι × ι) * ∑ _ : InfinitePlace B.E, 2)
  choose n R u ge small kernel using fun i : ℕ => ex (i + 1) i.succ_pos
  exact ⟨{
    n, R, u
    seed i := 𝔞.width * n i
    level i := c * (n i + 1)
    radius i := a * (n i + 1) + 1
    top := tendsto_atTop_mono ge (tendsto_add_atTop_nat 1)
    le_radius i := by grw [aA]; linarith
    le_level i := by grw [aA]; push_cast; nlinarith [one (n i)]
    bounded := ⟨𝔞.width + 2 * c, fun i => ⟨by gcongr; omega, by nlinarith [show 1 ≤ n i by have := ge i; omega, (𝔞.width * n i).zero_le]⟩⟩
    small ε pos := (((tendsto_const_div_atTop_nhds_zero_nat C).comp (tendsto_add_atTop_nat 1)).eventually_le_const pos).mono fun i le =>
      (small i).trans (mul_le_mul_of_nonneg_right le (n i).cast_nonneg)
    Sample i := (Ball (n i) × Ball (𝔞.width * n i)) × Reg ι (Res B (c * (n i + 1))) 1
    test i := F.kernelBox 𝔞 (n i) (c * (n i + 1)) (R i) (a * (n i + 1)) (u i)
    box i := G.points.sum 0 (G.points.neg _)
    large i := (kernel i).trans_eq' (by simp only [Finset.sum_const, nsmul_eq_mul]; ring)
    le := by
      intro I S p bounded small W _ C e he near M _ _ _ f z L rep maps s hs crude β _ E
      have : IsLength S fun i => n (p i) := ⟨bounded⟩
      refine F.kernel_le 𝔞 (fun i => ?_) (fun i => ?_) small he near f rep maps hs crude E
      · simpa only [sub_self, add_zero] using (room (n (p i)) _ ⟨by positivity, le_rfl⟩).mem
      · grw [← a2, len]; nlinarith [one (n (p i)), le_abs_self h.exists_trace.choose, abs_nonneg h.exists_trace.choose] }⟩

end FontaineMazurTheory.Local.Infinity.Poles
