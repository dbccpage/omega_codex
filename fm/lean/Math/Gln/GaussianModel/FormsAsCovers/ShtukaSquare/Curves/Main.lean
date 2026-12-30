import Gln.GaussianModel.FormsAsCovers.ShtukaSquare.Curves.SchwarzLiouville
import Gln.GaussianModel.FormsAsCovers.ShtukaSquare.Curves.Labels
noncomputable section
namespace FormsAsCovers.Blur.Curves
open Grand GaussianFoundations GaussianFoundations.Laurent GaussianFoundations.Galois QuaternionForms Set Filter Topology MeasureTheory
open Maass (Profile)
open scoped Pointwise
variable {n : ℕ} [NeZero n] (α₀ : Profile (FarGroup n)) {U : Set (V n)}

omit [NeZero n] in
theorem deep_pos : ∀ᶠ p in deep n, 0 < p.2 := mem_of_superset (mem_generate_of_mem ⟨∅, 0, 1, isCompact_empty, fun _ => le_rfl, (0 : Test (Fin n) ℝ).isTest', one_pos, rfl⟩) fun _ => And.left

theorem exists_full {δ : ℝ} (q : 0 < δ) : ∃ C > 0, ∀ W, ∃ B₀, IsCompact B₀ ∧ ∀ α, Similar α₀ α → ∀ B, IsCompact B → ∀ᶠ p in deep n,
    ∀ (E : Type) [VField E] (J : Jets E α W), IsChainOf J.line p.1 → ∀ ν B', B₀ ⊆ B' → Far B' δ ν → J.Sound p.2 δ ν → J.Full p.2 (5 * δ) (C * W) B := by
  obtain ⟨C, pC, h⟩ := liouvilleClaim α₀ δ q
  refine ⟨C, pC, fun W => ?_⟩
  obtain ⟨B₀, c, big⟩ := exists_large n (max (C * W / δ) (C * W))
  rw [max_lt_iff] at big
  refine ⟨B₀, c, fun α s B b => ((h α s W _ (b.union c)).and deep_pos).mono fun p ⟨h, pos⟩ E _ J chain ν B' sub far sound => ?_⟩
  have : Fact (0 < p.2) := ⟨pos⟩
  exact ((h E J chain).1.full sound ⟨far.prob, fun m u i => far.le m u (sub i)⟩ subset_union_right c (mul_pos pC J.width_pos) q ((div_le_iff₀' q).1 big.1.le) big.2).mono
    subset_union_left le_rfl

theorem boundaryClaim (u : U ∈ 𝓝 0) : BoundaryClaim α₀ U := fun W => by
  obtain ⟨Q, nQ, cQ, vol, diff, -⟩ := exists_third u
  obtain ⟨C₁, p₁, full⟩ := exists_full α₀ (δ := 1 / 50) (by norm_num)
  obtain ⟨B₀, c₀, full⟩ := full W
  obtain ⟨C₂, collide⟩ := schwarzClaim α₀ (1 / 10) (by norm_num)
  set M := max (C₁ * W) (C₂ * W)
  obtain ⟨k, many⟩ := exists_lt_nsmul vol M
  obtain ⟨B, b, big⟩ := exists_large n ((k + 1) * M)
  refine ⟨B₀ ∪ B, k, C₂, c₀.union b, fun α α' s s' => ?_⟩
  obtain ⟨K, cK, collide⟩ := collide α s B b
  refine ⟨K, cK, _, (full α s B b).and deep_pos, fun S cS => ⟨_, full α' s' _ (((finite_Iio k).isCompact_biUnion fun j _ => cS.image (continuous_nsmul j)).add cQ), ?_⟩⟩
  rintro E _ J J' c c' η chain chain' ⟨h, pos⟩ h' ν ν' far far' sound sound' u mem out Λ z z' large small ⟨e, f, stab, rest⟩
  have : Fact (0 < η) := ⟨pos⟩
  replace h := (h E J chain ν _ subset_union_left far sound).mono le_rfl (le_max_left _ (C₂ * W))
  replace h' := (h' E J' chain' ν' _ subset_union_left far' sound').mono le_rfl (le_max_left _ (C₂ * W))
  rw [show (5 : ℝ) * (1 / 50) = 1 / 10 by norm_num] at h h'
  refine big.not_ge (Jets.boundary (x := (· • u)) (z := z) (z' := z') h h' (le_max_of_le_left (mul_pos p₁ J.width_pos).le) large cQ.measurableSet ?_
    (fun j l _ m => add_mem_add (mem_biUnion l (mem_image_of_mem _ mem)) m) (by rwa [← nsmul_eq_mul])
    (fun j _ => (collide E W J c chain η pos _ ⟨e, f, nsmul_mem stab j, rest⟩).mono le_rfl (le_max_right ..) le_rfl) fun a m j l x i => ?_)
  · have key {i j} (l : j < i) (m : i < k) : i • u - j • u ∉ Q - Q := fun h => out (i - j) ⟨by omega, by omega⟩ (diff (by rwa [sub_nsmul _ l.le, ← sub_eq_add_neg]))
    refine fun i a j b n => n.lt_or_gt.elim (fun l h => key l (by simpa using b) ?_) (key · (by simpa using a))
    rwa [← neg_sub Q, Set.mem_neg, neg_sub]
  have := small a (.inr m) j l 0 (mem_of_mem_nhds ‹_›) x (diff ⟨x, i, 0, mem_of_mem_nhds nQ, by simp⟩)
  rw [add_zero] at this; linarith

theorem labelsClaim (u : U ∈ 𝓝 0) : LabelsClaim α₀ U := by
  classical
  obtain ⟨Q, nQ, cQ, vol, -, third⟩ := exists_third u
  have zero := mem_of_mem_nhds nQ
  have sub {a} (m : a ∈ Q) : a ∈ U := by simpa using third a m 0 zero 0 zero
  have cD := isCompact_sub cQ cQ
  obtain ⟨C₁, p₁, full⟩ := exists_full α₀ (δ := 1 / 20) (by norm_num)
  set C := 2 * C₁ / volume.real Q + 1
  have pC : 0 < C := by positivity
  refine ⟨4608 * C, by positivity, -Q, neg_mem_nhds_zero _ nQ, fun W one => ?_⟩
  have pW : 0 < W := by positivity
  obtain ⟨B₁, c₁, full⟩ := full W
  obtain ⟨k, pk, many, few⟩ : ∃ k : ℕ, 0 < k ∧ C₁ * W < k * (volume.real Q / 2) ∧ k ≤ C * W :=
    ⟨⌊C₁ * W / (volume.real Q / 2)⌋₊ + 1, by simp, (div_lt_iff₀ (half_pos vol)).1 (Nat.lt_succ_floor _), by
      grw [Nat.cast_succ, Nat.floor_le (by positivity)]; simp only [C]; linear_combination one⟩
  obtain ⟨δ, q, tiny, small⟩ : ∃ δ > (0 : ℝ), δ ≤ 1 / 64 ∧ δ ≤ 1 / (256 * k) / 16 := ⟨_, by positivity, min_le_left .., min_le_right ..⟩
  obtain ⟨C₂, p₂, full'⟩ := exists_full α₀ (δ := δ / 5) (by positivity)
  obtain ⟨B₂, c₂, full'⟩ := full' W
  obtain ⟨C₃, -, even⟩ := liouvilleClaim α₀ δ q
  set M := max (C₂ * W) (C₃ * W)
  obtain ⟨l, more⟩ := exists_lt_nsmul vol M
  obtain ⟨x, sep⟩ := exists_separated (g := .id (V n)) (DFunLike.ne_iff.2 (exists_ne 0)) (cD.add cD)
  have cx := ((finite_Iio (k + l)).image x).isCompact
  refine ⟨δ / 5, by positivity, B₁ ∪ B₂ ∪ x '' Iio (k + l), (c₁.union c₂).union cx, fun g h ne near => ?_⟩
  replace near (i) (m : i < k + l) := near (x i) (.inr ⟨i, m, rfl⟩)
  simp only [Set.mem_neg, neg_sub] at near
  obtain ⟨a, apart⟩ := exists_separated (sub_ne_zero.2 ne) cD
  obtain ⟨m, most⟩ := exists_lt_nsmul vol (3 * M)
  set D := (fun j => g (a j) - a j) '' Iio m + Q
  have cD : IsCompact D := ((finite_Iio m).image _).isCompact.add cQ
  let A := Finset.image₂ (a · + x ·) (.range m) (.range (k + l))
  have cB := cD.union (cx.add cQ)
  refine ⟨A ∪ A.image g, fun α α' s s' => ⟨_, deep_pos.and <| (full α s _ (((finite_Iio (k + l)).image fun i => h (g (x i))).isCompact.add cQ)).and <|
    (full' α' s' _ cB).and (even α' s' W _ cB), ?_⟩⟩
  rintro E _ J J' c c' η chain chain' ⟨pos, full, -⟩ ⟨-, -, full', even⟩ ν ν' far far' sound sound' r Λ Λ' z z' hr large large' vanish
  have : Fact (0 < η) := ⟨pos⟩
  replace full := full E J chain ν _ (subset_union_left.trans subset_union_left) ⟨far.prob, fun m u i => (far.le m u i).trans (by linarith)⟩
    fun Z Λ o l => le_trans (by nlinarith [rk_nonneg Z]) (sound Z Λ o l)
  rw [show (5 : ℝ) * (1 / 20) = 1 / 4 by norm_num] at full
  have wider {Λ} (l : J.Large J' η r Λ) : J.Large J' η √(1 / (4608 * C * W)) Λ := { l with
    large := le_trans (mul_le_mul_of_nonneg_right (sub_le_sub_left (Real.le_sqrt_of_sq_le ((le_div_iff₀' (by positivity)).2 hr)) 1) (mul_pos J.N_pos J'.N_pos).le) l.large }
  refine most.not_ge (le_trans ?_ (Jets.labels (U := Q) (k := k) (l := l) (x := x) (y := fun i => h (g (x i))) (M' := M) full
    ((full' E J' chain' ν' _ (subset_union_right.trans subset_union_left) far' sound').mono le_rfl (le_max_left ..))
    (fun σ d Z Λ o l e => ((even E J' chain').2 (J'.move σ) rfl d Z Λ o l e).imp fun _ f => f.mono le_rfl (le_max_right ..) (by rw [mul_div_cancel₀ _ (by simp)]))
    (by positivity) (by positivity) (wider large) (wider large') (by positivity) ?_
    ⟨cQ, fun i _ j _ n e => sep n ⟨_, e, 0, ⟨0, zero, 0, zero, by simp⟩, by simp⟩, fun i m _ e => .inr (add_mem_add ⟨i, by simpa using m, rfl⟩ e)⟩
    ⟨cQ, fun i a j b n e => sep n ⟨_, e, _, sub_mem_sub (near i (by simpa using a)).2 (near j (by simpa using b)).2, by dsimp; abel⟩, fun i m _ e => add_mem_add ⟨i, by simpa using m, rfl⟩ e⟩
    many (by rwa [← nsmul_eq_mul]) cD subset_union_left ?_))
  · have all : TranslateVolumeLe D (volume.real D) univ := fun _ => by simp [ofReal_measureReal cD.measure_ne_top]
    simpa using all.card_le (r := volume.real Q) measureReal_nonneg cQ.measurableSet (.range m) (fun j => g (a j) - a j) 0 (fun _ _ _ _ n => apart n)
      (fun j i _ e => add_mem_add ⟨j, by simpa using i, rfl⟩ e) fun _ _ => by simp [ofReal_measureReal cQ.measure_ne_top]
  · have : 9 * (1 / (4608 * C * W)) ≤ 1 / (256 * (k : ℝ)) / 2 := by grw [mul_assoc, ← few]; apply le_of_eq; ring
    rw [Real.sq_sqrt (by positivity)]; linarith
  rintro _ ⟨_, ⟨j, lj, rfl⟩, e, me, rfl⟩
  refine ⟨z + h (g (a j)), z' + a j, fun i li y my y' my' => ?_⟩
  have mem : a j + x i ∈ A := Finset.mem_image₂_of_mem (by simpa using lj) (by simpa using li)
  refine le_trans (le_of_eq ?_) ((add_le_add ((vanish _ (Finset.mem_union_left _ mem)).1 y (sub my) y' (sub my'))
    ((vanish _ (Finset.mem_union_right _ (Finset.mem_image_of_mem g mem))).2 y (sub my) _ (third _ (near i li).1 _ my' _ me))).trans (by linarith))
  congr 2 <;> (try simp only [map_add]) <;> abel

end FormsAsCovers.Blur.Curves
