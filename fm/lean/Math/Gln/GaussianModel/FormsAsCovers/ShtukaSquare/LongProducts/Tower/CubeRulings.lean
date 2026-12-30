import Gln.GaussianModel.FormsAsCovers.ShtukaSquare.LongProducts.Tower.StableHulls
import Gln.GaussianModel.FormsAsCovers.ShtukaSquare.LongProducts.Multiplicities
import Gln.GaussianModel.FormsAsCovers.ShtukaSquare.LongProducts.FiniteRows

noncomputable section

namespace FormsAsCovers.Blur.Long
open GaussianFoundations GaussianFoundations.Galois GaussianFoundations.Laurent Maass Grand Grand.Variety Grand.Count Filter Topology QuaternionForms FormsAsCovers.Blur.True
open Grand.Volume (Exact Rep Monos Apt single)
open Grand.Toric (points seg)
open scoped Pointwise Grand.Volume

variable {E : Type} [AddCommGroup E] {S S' : ℕ → Set E} {A B : Set E}

structure Exhausts (S : ℕ → Set E) (A : Set E) : Prop where
  finite (n : ℕ) : (S n).Finite
  zero (n : ℕ) : 0 ∈ S n
  sub (n : ℕ) : S n ⊆ A
  mem : ∀ φ ∈ A, ∀ᶠ n in late, φ ∈ S n

theorem Exhausts.add (s : Exhausts S A) (t : Exhausts S' B) : Exhausts (S + S') (A + B) :=
  ⟨fun n => (s.1 n).add (t.1 n), fun n => ⟨0, s.2 n, 0, t.2 n, add_zero 0⟩, fun n => Set.add_subset_add (s.3 n) (t.3 n),
    Set.forall_mem_image2.2 fun _ a _ b => ((s.4 _ a).and (t.4 _ b)).mono fun _ h => Set.add_mem_add h.1 h.2⟩

theorem exists_exhausts [Module ℚ E] (ψ : E) : ∃ S, Exhausts S (edge ψ 1) :=
  have ⟨S, h⟩ := exists_finsets ℚ
  ⟨fun n => (· • ψ) '' (insert 0 ↑(S n) ∩ .Icc (0 : ℚ) 1), fun _ => Set.toFinite _, fun _ => ⟨0, by simp⟩, fun _ => Set.image_mono Set.inter_subset_right,
    Set.forall_mem_image.2 fun q m => ((h q).filter_mono HullFunction.hyperfilter_le_atTop_nat).mono fun _ o => ⟨q, ⟨.inr o, m⟩, rfl⟩⟩

variable {K F σ : Type} [OpField K] [OpField F] [Consts K F] [Fintype σ] {d : ℕ} {X : Tower K F late σ d} (𝓣 : Systems X) {x : AddChar E F}

theorem Systems.exists_monomials (x : AddChar E F) (f : ∀ n, (S n).Finite) (z : ∀ n, 0 ∈ S n) : ∃ (Z : Fam 𝓣.k late) (M : ℕ → Finset _),
    (∀ n, 𝓣.IsSpannedBy (Z.1 n) (x '' S n)) ∧ (∀ n, Rep 𝓣.k (Z.1 n) (M n)) ∧ 1 ≤ M ∧ ∀ n, ↑(M n) = toOp F '' (x '' S n) := by
  choose M e using fun n => (((f n).image x).image (toOp F)).exists_finset_coe
  choose Z r using fun n => Volume.exists_sys 𝓣.k (M n)
  have o n := AutomorphicFormDictionary.of_rep ((f n).image x) ⟨_, ⟨0, z n, rfl⟩, by simp⟩ (e n) (r n)
  exact ⟨⟨Z, .of_forall fun n => (o n).over⟩, M, o, r, fun n => Finset.one_subset.2 ((e n).ge ⟨_, ⟨0, z n, rfl⟩, by simp⟩), e⟩

variable [NeZero d] [Nonempty σ] [Serves K F]

abbrev Systems.counting : Counting 𝓣.k late :=
  ⟨𝓣.hull, 𝓣.exists_counting.choose.counter, by simpa only [𝓣.exists_counting.choose_spec] using @𝓣.exists_counting.choose.tail_eq,
    by simpa only [𝓣.exists_counting.choose_spec] using @𝓣.exists_counting.choose.bases⟩

namespace HasCube
variable [Module ℚ E] {ψ : Fin (d * Fintype.card σ) → E} {v : ℝ} (h : HasCube X x ψ v)
include h

def monos : Monos E 𝓣.counting.counter where
  Mono φ a := a = fun _ => toOp F (x φ)
  exists_mono _ := ⟨_, rfl⟩
  mul := by rintro _ _ _ _ rfl rfl; funext; simp [x.map_add_eq_mul]
  inv := by rintro φ _ rfl; refine ⟨_, rfl, ?_, ?_⟩ <;> funext <;> simp [← map_mul, ← x.map_add_eq_mul]
  copy := by rintro φ _ rfl g; funext n; rw [Pi.smul_apply', ← map_smul, (h.scalar φ).2]
  zero := by rintro _ rfl; exact .of_le fun _ => by simp

omit [NeZero d] [Nonempty σ] [Serves K F] in
theorem eventually_shifts {a} (p : Pos a) : ∀ᶠ m : ℕ in atTop, ∃ c, ∀ i, ∀ φ ∈ edge (ψ i) (m : ℚ)⁻¹, Shifts X a (c * x φ) := by
  obtain ⟨e, q, lt⟩ := (eventually_pos p).exists
  obtain ⟨δ, z, c, s⟩ := h.narrow q
  obtain ⟨b, m⟩ := X.nonempty lt
  refine (tendsto_inv_atTop_nhds_zero_nat.eventually_le_const z).mono fun _ l => ⟨b * c, fun i => Set.forall_mem_image.2 fun t o => ?_⟩
  simpa [mul_assoc] using (Shifts.of_mem lt m).mul (.of_mem (pos_const q) (s i t ⟨o.1, o.2.trans l⟩))

theorem exists_edge (i) : ∃ Z S, Holds (h.monos 𝓣) Z (points (seg (ψ i))) ∧ Exhausts S (edge (ψ i) 1) ∧ ∀ n, 𝓣.IsSpannedBy (Z.1 n) (x '' S n) := by
  obtain ⟨S, s⟩ := exists_exhausts (ψ i)
  obtain ⟨Z, M, o, r, one, e⟩ := 𝓣.exists_monomials x s.1 s.2
  have key (m n : ℕ) : ∃ T : Set E, T.Finite ∧ 0 ∈ T ∧ T ⊆ edge (ψ i) (m : ℚ)⁻¹ ∧ (0 < m → S n ⊆ m • {0, (m : ℚ)⁻¹ • ψ i} + T) :=
    ⟨insert 0 (S n - m • {0, (m : ℚ)⁻¹ • ψ i}) ∩ edge (ψ i) (m : ℚ)⁻¹, (((s.1 n).sub (by rw [nsmul_pair]; exact (Set.finite_Iic m).image _)).insert 0).inter_of_left _,
      ⟨.inl rfl, 0, by simp⟩, Set.inter_subset_right, fun p φ o => by
        obtain ⟨a, u, b, w, rfl⟩ := edge_subset (N := m) (s := (m : ℚ)⁻¹) (by positivity) (by simp [add_mul, p.ne']) le_rfl (s.3 n o)
        exact ⟨a, u, b, ⟨.inr ⟨_, o, a, u, by simp⟩, w⟩, rfl⟩⟩
  choose T fin zero narrow sum using key
  choose Y N o' r' one' e' using fun m => 𝓣.exists_monomials x (fin m) (zero m)
  refine ⟨Z, S, ⟨M, r, one, .of_small ?_ (Tendsto.frequently (f := N) (l₁ := atTop) ?_ ((eventually_gt_atTop 0).mono fun m p => ?_).frequently)⟩, s, o⟩
  · rintro φ m _ rfl
    exact .of_span ((s.4 φ (Toric.mem_points_seg.1 m)).mono fun n m => Volume.finsetSpan_mono (Finset.singleton_subset_iff.2 ((e n).ge ⟨_, ⟨φ, m, rfl⟩, rfl⟩)))
  · refine (Volume.Counter.tendsto_small _).2 ⟨.of_forall one', fun M Λ l ε z => ?_⟩
    obtain ⟨W, w⟩ := 𝓣.counting.exists_spans (M := M) rfl
    obtain ⟨δ, q, small⟩ := exists_pos_mul_lt (mul_pos l z) (Volume.share 𝓣.k late M)
    obtain ⟨t, lt⟩ := exists_lt_of_ciInf_lt (lt_add_of_pos_right (𝓣.hull W Λ) q)
    obtain ⟨a, p, rest⟩ := (eventually_pos t.2).exists
    filter_upwards [h.eventually_shifts rest] with m ⟨c, shifts⟩ g apt
    have u : IsUnit c := by simpa using (shifts i 0 ⟨0, by simp⟩).2.1
    have := (𝓣.hull_le (W * Y m).2 l.le (pos_const p)).trans <| 𝓣.H_scalars W.2 l ⟨fun n => ((fin m n).image x).image _, fun n => ((Set.nonempty_of_mem (zero m n)).image x).image _,
      fun n => Set.forall_mem_image.2 (Set.forall_mem_image.2 fun φ o => shifts i φ (narrow m n o))⟩ (fun n => (o' m n).smul u) (pos_const p)
    rw [sub_add_cancel] at this
    have one := Volume.one_le_copy (one' m) g
    refine le_of_mul_le_mul_left ?_ l
    grw [mul_add, ← w.tail l, ← (w.mul (𝓣.counting.spans_of_rep (X := Y m) (M := g • N m) (fun n => (r' m n).copy _) one) one apt).tail l, ← small, ← mul_add]
    exact mul_le_mul_of_nonneg_left (this.trans lt.le) w.nonneg
  refine ⟨_, (fills_powers (𝓜 := h.monos 𝓣) (ψ := (m : ℚ)⁻¹ • ψ i) rfl m).1.mono ?_, ⟨fun n => Finset.forall_mem_image.2 fun _ _ _ _ => ((toOp F).apart (.of_fixed (h.scalar _).2)).pow⟩,
    .of_le fun n _ o => ?_⟩
  · rw [nsmul_pair]; rintro _ ⟨j, (l : j ≤ m), rfl⟩
    exact Toric.mem_points_seg.2 ⟨j * (m : ℚ)⁻¹, ⟨by positivity, mul_inv_le_one_of_le₀ (mod_cast l) (by positivity)⟩, by dsimp only; module⟩
  obtain ⟨_, ⟨φ, u, rfl⟩, rfl⟩ := (e n).le o
  obtain ⟨_, ⟨j, l, rfl⟩, b, w, rfl⟩ := nsmul_pair ((m : ℚ)⁻¹ • ψ i) m ▸ sum m n p u
  simp only [x.map_add_eq_mul, x.map_nsmul_eq_pow, map_mul, map_pow]
  exact Finset.mul_mem_mul (Finset.mem_image.2 ⟨j, Finset.mem_range_succ_iff.2 l, rfl⟩) ((e' m n).ge ⟨_, ⟨b, w, rfl⟩, rfl⟩)

theorem exists_cube : ∃ Q : Cube (h.monos 𝓣) (d * Fintype.card σ), ∀ a, Pos a → ∃ (C : _) (Z : Fam 𝓣.k late), Full X a C ∧ (∀ n, 𝓣.IsSpannedBy (Z.1 n) (C n)) ∧ Q.Covers Z ∧ Q.ruled.Big Z := by
  choose Z S holds s of using h.exists_edge 𝓣
  let P (Z : Fam 𝓣.k late) (A : Set E) := ∃ S, Exhausts S A ∧ ∀ n, 𝓣.IsSpannedBy (Z.1 n) (x '' S n)
  have prod {α : Type} {Z : α → Fam 𝓣.k late} {A : α → Set E} (p : ∀ i, P (Z i) (A i)) (s : Finset α) : P (∏ i ∈ s, Z i) (∑ i ∈ s, A i) := by
    induction s using Finset.cons_induction with
    | empty => exact ⟨0, ⟨by simp, by simp, by simp, by simp⟩, fun _ => by simpa [Set.singleton_one] using .one⟩
    | cons i s _ q =>
      obtain ⟨S, s, a⟩ := p i
      obtain ⟨T, t, b⟩ := q
      rw [Finset.prod_cons, Finset.sum_cons]
      exact ⟨_, s.add t, fun n => (Set.image_image2_distrib x.map_add_eq_mul : x '' (S + T) n = x '' S n * x '' T n) ▸ (a n).scalars (b n) (Set.forall_mem_image.2 fun _ _ => h.scalar _)⟩
  have power (j : ℕ) : P ((∏ i, Z i) ^ j) (points (j • ∑ i, seg (ψ i))) := by
    simpa only [Finset.prod_const, Finset.sum_const, Finset.card_range, points_nsmul (Lower.isPolytope_cube ψ), ← Toric.points_sum fun i => Toric.isPolytope_seg (ψ i), ← Lower.cube.eq_1] using
      prod (fun _ => prod (A := fun i => points (seg (ψ i))) (fun i => ⟨S i, by convert s i; exact Set.ext fun _ => Toric.mem_points_seg, of i⟩) .univ) (.range j)
  generalize w : ∏ i, Z i = W at power
  have lim {Z S} {e : ℚ} {Λ : ℝ} (o : 𝓣.IsSpannedBy Z (x '' S)) (p : 0 < e) (l : 0 < Λ) := (𝓣.tendsto_set (pos_const p) o l).congr fun i => by
    rw [← image_od_mul_eq_tens (Set.forall_mem_image.2 fun _ _ => h.scalar _), ← Set.image_empty od, excess_image_oddEmbedding (o.1.mul (X.finite ..)) Set.finite_empty]
  have upper {ε} (z : 0 < ε) : ∃ δ > (0 : ℚ), ∀ j : ℕ, 0 < j → ∀ Λ > 0, 𝓣.H (fun _ => j * δ) (W ^ j).1 Λ ≤ (v + ε) * j ^ (d * Fintype.card σ) :=
    (h.upper z).imp fun δ ⟨q, u⟩ => ⟨q, fun j p Λ l => let ⟨S, s, o⟩ := power j; le_of_tendsto' (𝓣.tendsto_H (W ^ j).2 l.le (pos_const (by positivity))) fun n =>
      le_of_forall_pos_le_add fun _ e => le_of_tendsto (lim (o n) (by positivity) l) (u j p _ (s.3 n) (s.1 n) Λ l _ e)⟩
  have v0 := h.pos
  have cube {j : ℕ} (p : 0 < j) (Λ) (l : 0 < Λ) : 𝓣.hull (W ^ j).1 Λ = min (v * j ^ (d * Fintype.card σ)) Λ := by
    refine le_antisymm (le_min ((div_le_iff₀ (by positivity)).1 (le_of_forall_pos_le_add fun ε e => (div_le_iff₀ (by positivity)).2 ?_)) (𝓣.counting.meter.le _ l.le))
      (le_of_forall_lt_imp_le_of_dense fun u lt => ?_)
    · obtain ⟨δ, q, u⟩ := upper e
      exact (𝓣.hull_le (W ^ j).2 l.le (pos_const (by positivity))).trans (u j p Λ l)
    obtain z | z := le_or_gt u 0
    · exact z.trans (𝓣.counting.meter.nonneg _ l.le)
    obtain ⟨S, s, o⟩ := power j
    rw [lt_min_iff] at lt
    refine le_trans (ge_of_tendsto (𝓣.tendsto_hull (W ^ j).2 z) (eventually_mem_nhdsWithin.mono fun e q => ?_)) (𝓣.hull_mono (W ^ j).2 z.le lt.2.le)
    obtain ⟨T, sub, f, lo⟩ := h.lower q z lt.1
    refine ge_of_tendsto (𝓣.tendsto_H (W ^ j).2 z.le (pos_const q)) ((f.eventually_all.2 fun φ m => s.4 φ (sub m)).mono fun n (sub : T ⊆ S n) => le_of_forall_lt_imp_le_of_dense fun c lt => ?_)
    exact ge_of_tendsto (lim (o n) q z) ((lo _ ((div_lt_one z).2 lt)).mono fun i h => (div_le_iff₀' z).1 (h.trans (by gcongr)))
  have all : ∏ i ∈ .range (d * Fintype.card σ), (if o : i < d * Fintype.card σ then Z ⟨i, o⟩ else 1) = W := by simpa [Finset.prod_range]
  have dim : 0 < d * Fintype.card σ := Nat.pos_of_neZero _
  obtain ⟨Q, all⟩ : ∃ Q : Cube (h.monos 𝓣) (d * Fintype.card σ), Q.ruled.W = W := by
    refine ⟨⟨fun i => if o : i < _ then ψ ⟨i, o⟩ else 0, fun i => if o : i < _ then Z ⟨i, o⟩ else 1, dim, v, v0, fun i o => dite_eq_right o.not_gt, fun i => ?_,
      fun {j Λ} p l => ?_, _, HullFunction.hyperfilter_le_atTop_nat⟩, all⟩
    · split_ifs
      exacts [holds _, by simpa [show seg (0 : E) = 0 by ext; simp [seg]] using Holds.one]
    obtain rfl | l := l.eq_or_lt
    · simp; positivity
    rw [all]; exact cube p Λ l
  refine ⟨Q, fun a p => ?_⟩
  obtain ⟨m, m0, c, shifts⟩ := ((eventually_gt_atTop 0).and (h.eventually_shifts p)).exists
  obtain ⟨C, large, full⟩ := Scalars.exists_full (X := X) (C := fun n => ⋃ i, (fun φ => c * x ((m : ℚ)⁻¹ • φ)) '' S i n)
    ⟨fun n => Set.finite_iUnion fun i => ((s i).1 n).image _, fun n => Set.nonempty_iUnion.2 ⟨0, _, 0, (s 0).2 n, rfl⟩, fun n _ o => by
      obtain ⟨i, φ, o, rfl⟩ := Set.mem_iUnion.1 o
      obtain ⟨t, ⟨z, o⟩, rfl⟩ := (s i).3 n ‹_›
      exact shifts i _ ⟨_, ⟨by positivity, mul_le_of_le_one_right (by positivity) ‹t ≤ 1›⟩, mul_smul ..⟩⟩ p
  obtain ⟨Y, y⟩ := 𝓣.exists_fam full.1
  have covers : 𝓣.counting.Under W Y := fun ε e => by
    obtain ⟨θ, q, cov⟩ := 𝓣.counting.exists_cov e
    obtain ⟨δ, z, u⟩ := upper (half_pos (mul_pos q v0))
    obtain ⟨j, j0, lt⟩ := ((eventually_gt_atTop 0).and (eventually_all.2 fun i => (tendsto_natCast_atTop_atTop.atTop_mul_const z).eventually_gt_atTop (a i))).exists
    refine ⟨j, (eventually_gt_atTop 0).mono fun m p => cov (by positivity) (cube (by positivity)) ?_⟩
    have rest : Pos ((fun _ => (j * m : ℕ) * δ) - m • a) := fun i => by simpa [mul_assoc, mul_left_comm (j : ℚ), p] using lt i
    have := (𝓣.hull_le (W ^ (j * m) * Y ^ m).2 (Λ := 2 * (v * (j * m : ℕ) ^ (d * Fintype.card σ))) (by positivity) rest).trans
      (𝓣.H_scalars (W ^ _).2 (by positivity) (full.pow m).1 (fun n => (y n).pow (fun c m => (full.shifts n c m).2) m) rest)
    rw [add_sub_cancel, mul_comm (W ^ _), two_mul] at this
    exact (this.trans (u _ (by positivity) _ (by positivity))).trans_lt (by rw [← mul_assoc, ← add_mul]; gcongr; linarith [mul_pos q v0])
  rw [← all] at covers
  refine ⟨C, Y, full, y, covers, Cube.Covers.tame covers, m * (d * Fintype.card σ), by positivity, ?_⟩
  refine .trans (.of_eq (all.trans w.symm)) ((HullFunction.HullLe₂.prod (Y := fun _ => Y ^ m) fun i _ => 𝓣.counting.le_of_covers (.of_forall fun n => ?_)).trans (.of_eq (by simp [pow_mul])))
  have u : IsUnit c := by simpa using (shifts i 0 ⟨0, by simp⟩).2.1
  refine ((of i n).smul (u.pow m)).covers ((y n).pow (fun c m => (full.shifts n c m).2) m) ?_
  rintro _ ⟨_, ⟨φ, o, rfl⟩, rfl⟩
  convert Set.pow_mem_pow (n := m) (large n (Set.mem_iUnion.2 ⟨i, φ, o, rfl⟩))
  rw [((h.scalar _).commute c).symm.mul_pow, ← x.map_nsmul_eq_pow, ← Nat.cast_smul_eq_nsmul ℚ, smul_inv_smul₀ (by positivity)]

end HasCube
end FormsAsCovers.Blur.Long
