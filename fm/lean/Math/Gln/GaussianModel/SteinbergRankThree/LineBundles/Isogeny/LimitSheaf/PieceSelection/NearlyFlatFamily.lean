import Gln.GaussianModel.SteinbergRankThree.LineBundles.Isogeny.LimitSheaf.PieceSelection.PrimeAndPiece
import Gln.GaussianModel.SteinbergRankThree.LineBundles.Isogeny.LimitSheaf.SurfaceCount.Main
import Gln.GaussianModel.SteinbergRankThree.LineBundles.Isogeny.LimitSheaf.BellInequality.Main
noncomputable section
namespace SteinbergRankThree.Isogeny.Limit.EnsembleLimitConditions
open Finset Filter Topology
open scoped UpperHalfPlane BigOperators
variable (R H : Type) [Ring R] [Algebra ℂ R] [HasDim R] [AddCommGroup H] [Module R H] [Module ℂ H] [IsScalarTower ℂ R H] (τ : Bool → ℍ)
  {ι : Type} [Fintype ι] {X : ℕ → Sample ι} {D : ℕ → ℝ} {β : ℝ} (F : EnsembleLimitConditions X D β)
include F

theorem counts (q : Pair ι) (a : q.s ≠ 0) (b : q.t ≠ 0) (h : q.f = q.f' → ∃ i j, q.s i * q.t j ≠ q.s j * q.t i) (y : ℝ) {c : ℝ}
    (l : (if q.f = q.f' then 0 else β * (q.s ⬝ᵥ q.t : ℤ) ^ 2) < c) :
    ∀ᶠ n in atTop, ∀ {P Q} {S : ∀ o, Stage R H τ ((X n).N o) Q} (W : ∀ o i, (S o).Piece P i) {A : Type} [Fintype A] [Nonempty A]
      {p : A → Plane τ ι q.f q.f'} {T : ℕ}, Room τ P Q → T ≤ y * D n → (∀ a, (p a).Fits P T) →
        (X n).sum (fun o i => 𝔼 a, (((X n).N o).r i * #(p a).Y * #(p a).Z - (W o i).count q.s q.t (p a))) ≤ c * D n ^ 2 := by
  obtain ⟨C, 𝒮, count⟩ := exists_count R H τ q a b h
  obtain ⟨ε, ε0, small⟩ := exists_pos_mul_lt (sub_pos.2 l) |C|
  obtain ⟨x, x0, yx, error⟩ := ((eventually_gt_atTop 0).and ((eventually_ge_atTop y).and (F.error ε0))).exists
  filter_upwards [error 𝒮 (x + 1), F.large.eventually_ge_atTop 1, Tendsto.eventually_lt_const (lt_sub_comm.1 small) (F.det q)]
    with n error one det P Q S W A _ _ p T room le fits
  have d := F.pos n
  have z := mul_pos x0 d
  have le : T ≤ ⌈x * D n⌉₊ := Nat.cast_le.1 (le.trans (le_trans (by gcongr) (Nat.le_ceil _)))
  refine (X n).sum_expect_le fun a => (sum_le_sum fun o _ => mul_le_mul_of_nonneg_left
    (count (W o) room (Nat.ceil_pos.2 z) { fits a with card := (fits a).card.trans le }) ((X n).nonneg o)).trans ?_
  have := mul_le_mul (le_abs_self C) (error _ (Nat.le_ceil _) (by linarith [Nat.ceil_lt_add_one z.le])) ((X n).error_nonneg 𝒮 (Nat.cast_nonneg _)) (abs_nonneg C)
  rw [div_lt_iff₀ (by positivity), Sample.after_apply, Sample.before_apply] at det
  rw [Sample.error] at this
  simp only [mul_add, mul_sub, mul_left_comm _ C, sum_add_distrib, sum_sub_distrib, ← mul_sum]
  linarith

variable [DecidableEq ι]

theorem exists_testFinset_sum_le_neg (β0 : 0 < β) (e : Bool ↪ ι) : ∃ 𝒯 : Finset (Test τ), ∃ k > 0, ∃ γ > 0,
    ∀ᶠ n in atTop, ∀ {P Q} {S : ∀ o, Stage R H τ ((X n).N o) Q} (W : ∀ o i, (S o).Piece P i) {A : Type} [Fintype A] [Nonempty A]
      {x : A → Bool → ι → ℂ} {ν : ℕ}, Room τ P Q → 0 < ν → k * D n ≤ ν ^ 2 → ν ^ 2 ≤ 4 * (k * D n) → (∀ T ∈ 𝒯, ∀ f j, T.grid f j ∈ P) → (∀ a, Over P (x a)) →
        ∃ u, (X n).sum u ≤ -γ ∧ ∀ o i, u o i = 0 ∨ ∃ T ∈ 𝒯, 𝔼 a, (W o i).value e (T.probe ν) (x a) = ν ^ 8 * (((X n).N o).r i * T.bound + u o i) := by
  obtain ⟨C, 𝒮, count⟩ := exists_bell_tests R H τ e
  have third : 0 < β / 3 := by positivity
  obtain ⟨ε, ε0, hε⟩ := exists_pos_mul_lt third |C|
  obtain ⟨y, y0, error⟩ := ((eventually_gt_atTop 0).and (F.error ε0)).exists
  obtain ⟨η, η0, hη⟩ := exists_pos_mul_lt third (|C| * (4 * y) ^ 2)
  obtain ⟨m, m0, 𝒯, count⟩ := count η η0
  have m1 : (0 : ℝ) < m := Nat.cast_pos.2 m0
  refine ⟨𝒯, y / m, by positivity, β * m ^ 4 / (4 * y) ^ 2, by positivity, ?_⟩
  filter_upwards [error 𝒮 (4 * y), Tendsto.eventually_const_lt (show 5 / 3 * β < 2 * β by linarith) (F.bell e)]
    with n error bell P Q S W A _ _ x ν room ν0 lo hi grid ox
  have d := F.pos n
  choose G T count using fun o => count (W o) room ν0 grid
  refine ⟨fun o i => (𝔼 a, if i ∈ G o then (W o i).value e ((T o i).1.probe ν) (x a) - ((X n).N o).r i * ν ^ 8 * (T o i).1.bound else 0) / ν ^ 8, ?_, fun o i => ?_⟩
  · rw [Sample.sum_div_const, div_le_iff₀ (by positivity)]
    refine (X n).sum_expect_le fun a => (sum_le_sum fun o _ => mul_le_mul_of_nonneg_left
      ((Fintype.sum_ite_mem _ _).trans_le (count o _ (ox a))) ((X n).nonneg o)).trans ?_
    have lo : y * D n ≤ m * ν ^ 2 := by field_simp at lo; linarith
    have hi : m * ν ^ 2 ≤ 4 * y * D n := by field_simp at hi; linarith
    rw [show -(β * m ^ 4 / (4 * y) ^ 2) * ν ^ 8 = (m * ν ^ 2) ^ 2 * -(β * (m * ν ^ 2 / (4 * y)) ^ 2) by ring]
    generalize (m * ν ^ 2 : ℝ) = t at lo hi
    have t0 : 0 < t := (mul_pos y0 d).trans_le lo
    simp only [mul_left_comm _ (t ^ 2), ← mul_sum]
    refine mul_le_mul_of_nonneg_left ?_ (sq_nonneg t)
    have u := mul_le_mul (le_abs_self C) (add_le_add (error t lo hi) (show η * t ^ 2 ≤ η * (4 * y * D n) ^ 2 by gcongr))
      (add_nonneg ((X n).error_nonneg 𝒮 t0.le) (by positivity)) (abs_nonneg C)
    have v : β * (t / (4 * y)) ^ 2 ≤ β * D n ^ 2 := by gcongr; exact (div_le_iff₀' (by positivity)).2 hi
    rw [lt_div_iff₀ (by positivity), Sample.after_apply, Sample.before_apply] at bell
    rw [Sample.error] at u
    simp only [mul_add, mul_sub, mul_left_comm ((X n).w _), sum_add_distrib, sum_sub_distrib, ← mul_sum, (X n).total]
    linarith [mul_le_mul_of_nonneg_right (add_le_add hε.le hη.le) (sq_nonneg (D n))]
  · by_cases g : i ∈ G o
    · refine .inr ⟨_, (T o i).2, ?_⟩
      simp only [g, ↓reduceIte, expect_sub_distrib, Fintype.expect_const]; field_simp; ring
    · simp [g]

variable {R H τ}

theorem hasNearlyFlatSheaves_of_counts (β0 : 0 < β) (e : Bool ↪ ι) {Free : ∀ (V : Type) [AddCommGroup V] [Module R V], Prop} (free : ∀ (α : Type) [Fintype α], Free (α → H))
    (stage : ∀ n o (P Q : Submodule ℚ ℂ), (Q : Set ℂ).Countable → Room τ P Q → ∃ S : Stage R H τ ((X n).N o) Q, ∀ i, Nonempty (S.Piece P i)) :
    HasNearlyFlatSheaves R τ Free e := by
  obtain ⟨𝒯, k, k0, γ, γ0, tests⟩ := F.exists_testFinset_sum_le_neg R H τ β0 e
  obtain ⟨b, b0, bound⟩ := ((eventually_gt_atTop 0).and (𝒯.eventually_all.2 fun T _ => eventually_ge_atTop T.bound)).exists
  obtain ⟨C, δ, δ0, pick⟩ := Sample.exists_piece ι γ0 b0 ((β + 1) / k ^ 2)
  refine ⟨𝒯, C, δ, δ0, fun 𝒮 𝒬 m zero comp ε ε0 => ?_⟩
  obtain ⟨η, η0, pick⟩ := pick (𝒬 ⊕ Bool × 𝒮) _ (half_pos ε0)
  have fine (q : 𝒬) : q.1.s ≠ 0 ∧ q.1.t ≠ 0 ∧ (q.1.f = q.1.f' → ∃ i j, q.1.s i * q.1.t j ≠ q.1.s j * q.1.t i) ∧
      (if q.1.f = q.1.f' then 0 else β * (q.1.s ⬝ᵥ q.1.t : ℤ) ^ 2) = 0 := by
    have c := comp q q.2
    unfold Compatible at c; split_ifs at c ⊢ with h
    · exact ⟨fun z => by simp [z] at c, fun z => by simp [z] at c, fun _ => c, rfl⟩
    · exact ⟨c.1, c.2.1, h.elim, by simp [c.2.2]⟩
  have planes := eventually_all.2 fun q : 𝒬 =>
    F.counts R H τ q (fine q).1 (fine q).2.1 (fine q).2.2.1 (m * 4 * k) (c := η * k ^ 2) ((fine q).2.2.2.trans_lt (by positivity))
  have height := F.counts R H τ ⟨true, false, Pi.single (e true) 1, Pi.single (e true) 1⟩ (by simp) (by simp) (by simp) (m * 4 * k)
    (c := (β + 1) / k ^ 2 * k ^ 2) (by simp [k0.ne'])
  have lines := eventually_all.2 fun s : Bool × 𝒮 => (F.e s.1 s.2).eventually_lt_const (mul_pos η0 k0)
  have primes := (F.large.const_mul_atTop k0).eventually <| eventually_prime <| (eventually_gt_atTop m).and <| 𝒮.eventually_all.2 fun s _ =>
    (((tendsto_pow_atTop two_ne_zero).comp tendsto_natCast_atTop_atTop).atTop_mul_const (half_pos ε0)).eventually_ge_atTop ((∑ j, |(s j : ℝ)|) ^ 2)
  obtain ⟨n, tests, planes, height, lines, ν, ⟨big, short⟩, prime, lo, hi⟩ := (tests.and (planes.and (height.and (lines.and primes)))).exists
  refine ⟨ν, big, prime, fun P c period grid A _ _ p h x fp fh ox => ?_⟩
  obtain ⟨Q, c, room⟩ := exists_room c period
  choose S W using fun o => stage n o P Q c room
  replace W (o i) := (W o i).some
  have d := F.pos n
  have ν0 := prime.pos
  obtain ⟨u, U, value⟩ := tests W room ν0 lo hi grid ox
  have le : ((m * ν ^ 2 : ℕ) : ℝ) ≤ m * 4 * k * D n := by push_cast; grw [hi]; linarith
  have scale {v} {c : ℝ} (c0 : 0 < c) (l : (X n).sum v ≤ c * k ^ 2 * D n ^ 2) : (X n).sum (fun o i => v o i / ν ^ 4) ≤ c := by
    rw [Sample.sum_div_const, div_le_iff₀ (by positivity)]
    grw [l, mul_assoc, ← mul_pow, lo, ← pow_mul]
  have lack {f f'} (s t) (p : A → Plane τ ι f f') (o i) : 0 ≤ (𝔼 a, (((X n).N o).r i * #(p a).Y * #(p a).Z - (W o i).count s t (p a))) / ν ^ 4 :=
    div_nonneg (expect_nonneg fun a _ => sub_nonneg.2 ((W o i).hasRank.count_le_mul (Numbers.r_nonneg _ i) _ _ _)) (by positivity)
  obtain ⟨o, i, r, violates, high, small⟩ := pick (X n) u _
    (Sum.elim (fun q o i => (𝔼 a, (((X n).N o).r i * #(p a q).Y * #(p a q).Z - (W o i).count q.1.s q.1.t (p a q))) / ν ^ 4)
      fun s o i => ((X n).N o).e i s.1 s.2 / ν ^ 2) U (scale (by positivity) (height W room le fh))
    (Sum.rec (fun q => scale η0 (planes q W room le (fp · q))) fun s => by
      rw [Sum.elim_inr, Sample.sum_div_const, div_le_iff₀ (by positivity)]
      grw [← lo, ← mul_assoc]; exact (div_le_iff₀ d).1 (lines s).le)
    (fun o i => by
      have r := ((X n).N o).r_nonneg i
      obtain z | ⟨T, m, z⟩ := value o i
      · rw [z]; positivity
      · grw [← bound T m]; exact nonneg_of_mul_nonneg_right ((expect_nonneg fun _ _ => excess_nonneg _ _).trans_eq z) (by positivity))
    (lack _ _ h) (Sum.rec (fun q => lack _ _ (p · q)) fun s o i => div_nonneg (Numbers.e_nonneg _ _ _ _) (sq_nonneg _))
  obtain ⟨T, mem, value⟩ := (value o i).resolve_left fun z => by linarith [mul_pos r δ0]
  refine ⟨_, _, _, _, inferInstance, (W o i).toPresheaf, _, r, T, mem, free _, (W o i).hasRank, fun f s m => ?_, fun q => ?_, ?_, ?_⟩
  · refine Presheaf.NearlyFlat.weaken ((W o i).flat f (ne_of_mem_of_not_mem m zero)) ?_
    have a := (div_le_iff₀ (by positivity)).1 (small (.inr (f, ⟨s, m⟩)))
    have b := mul_le_mul_of_nonneg_left (short s m) r.le
    simp only [Function.comp] at a b; linarith
  · exact ((div_le_iff₀ (by positivity)).1 (small (.inl q))).trans (by rw [mul_right_comm]; gcongr; linarith)
  · exact ((div_le_iff₀ (by positivity)).1 high).trans_eq (mul_right_comm ..)
  · rw [value]; linear_combination (ν : ℝ) ^ 8 * violates.le

end SteinbergRankThree.Isogeny.Limit.EnsembleLimitConditions
