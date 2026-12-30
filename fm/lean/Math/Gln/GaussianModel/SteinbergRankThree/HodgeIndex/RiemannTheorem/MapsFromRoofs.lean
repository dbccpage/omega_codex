import Gln.GaussianModel.SteinbergRankThree.HodgeIndex.ClassSpace
import Gln.GaussianModel.MaassForms.RichFields.ExactIsomorphism

noncomputable section

namespace SteinbergRankThree.Hodge
open GaussianFoundations GaussianFoundations.Galois Lin.Sub Maass Filter Topology Hulls

variable {Ω : Lin} [Tensor Ω] {k F : SubField Ω} {N A B K M Y : Ω.Sub Unit} {X : Sys Ω} {s t δ ε : ℝ}

namespace Riemann

theorem excess_preimage₆ (f : Ω.Map Unit Unit) (N A : Ω.Sub Unit) : exc N (f.preimage A) = exc (f.image N) A := by
  have l : f.ker ≤ f.preimage A := fun x h => by simp_all
  rw [excess_eq_rank_sub_rank_inf₂ (f.image N), ← Lin.Map.image_inf_preimage, Lin.Map.rk_image, Lin.Map.rk_image]
  linarith [inf_eq_right.2 l ▸ excess_inf_eq_add₂ N (f.preimage A) f.ker]

theorem dist_preimage (f : Ω.Map Unit Unit) (A B : Ω.Sub Unit) : dist (f.preimage A) (f.preimage B) ≤ dist A B := by
  simp only [dist_eq_excess_add_excess, excess_preimage₆, Lin.Map.image_preimage]
  exact add_le_add (excess_mono₃ inf_le_right le_rfl) (excess_mono₃ inf_le_right le_rfl)

theorem dist_inf_le (Y A B : Ω.Sub Unit) : dist (Y ⊓ A) (Y ⊓ B) ≤ dist A B := by simpa using dist_inf_inf Y A Y B

theorem dist_inf_mono (l : Y ≤ N) : dist (Y ⊓ A) (Y ⊓ B) ≤ dist (N ⊓ A) (N ⊓ B) := by
  simpa only [← inf_assoc, inf_eq_left.2 l] using dist_inf_le Y (N ⊓ A) (N ⊓ B)

variable [Complete Ω] (r : k.Rich)
include r

theorem exists_shrink (p : 0 < s) (l : s ≤ exc N A) : ∃ Q, k Q ∧ Q ≠ ⊥ ∧ exc (N ⊓ Q) A = s ∧ sys (N ⊓ Q) A = sys N A * sys Q ⊥ := by
  have z := p.trans_le l
  obtain ⟨Q, q, -, e, -⟩ := r.exists_general (N := (⊤ : Ω.Sub Unit)) (Y := Empty.elim) (t := s / exc N A) nofun (Class.top _) (by positivity)
    (by simpa [div_le_one z])
  obtain ⟨S, c, n, a⟩ := Sys.exists_sites N A
  obtain ⟨g, i⟩ := exists_on_compl c Q
  have rank : exc (N ⊓ perm g Q) A = s := by simp [excess_inf_eq_mul_rk₂ n a i, e, mul_div_cancel₀ _ z.ne']
  exact ⟨_, k.perm_mem g q, fun z => p.ne (by simpa [z, exc] using rank), rank, by rw [sys_mul n a i (Class.bot _), sup_bot_eq]⟩

theorem exists_place (h : Sys.Incl k δ X (sys N A)) (p : 0 < (1 - 2 * δ) * exc N A) : ∃ Q M B, k Q ∧ Q ≠ ⊥ ∧ sys M B = X * sys Q ⊥ ∧ M ≤ N ∧
    exc M B = (1 - 2 * δ) * exc N A ∧ dist (M ⊓ B) (M ⊓ A) ≤ δ * exc N A := by
  obtain ⟨Q, M, B, q, z, e, l, d, g⟩ := Sys.incl_sys_iff.1 h
  rw [sup_comm, exc_sup_eq_sub_of_le l] at g
  obtain ⟨Q', q', z', rank, e'⟩ := exists_shrink (N := M) (A := B) r p (by
    linarith [le_of_abs_le (abs_rk_sub_le (M ⊓ B) (M ⊓ A)), excess_eq_rank_sub_rank_inf₂ M A, excess_eq_rank_sub_rank_inf₂ M B])
  obtain ⟨P, c, o, m⟩ := Sys.exists_const_mul q z q' z'
  exact ⟨P, _, B, c, o, by rw [e', e, mul_assoc, m], inf_le_left.trans l, rank, (dist_inf_mono inf_le_left).trans d⟩

theorem exists_projection (m : k M) (c : k K) : ∃ f : Ω.Map Unit Unit, k f.graph ∧ (∀ x, f x ∈ M) ∧ ∀ Y A B, Y ≤ M ⊔ K →
    dist (Y ⊓ A) (Y ⊓ f.preimage B) ≤ 2 * exc K A + dist (M ⊓ A) (M ⊓ B) := by
  have o := r.swaps_iff_le_exchangeable.1 r.swaps m
  obtain ⟨D, d, l, z, e, -⟩ := r.exists_compl_in o c
  obtain ⟨C, q, l', i⟩ := r.exists_common_compl_ge (fun _ : Unit => o) (fun _ _ => rfl) d fun _ => z
  refine ⟨projAlong (i ()), hasMap_projAlong _ m q, projAlong_mem _, fun Y A B y => ?_⟩
  have near (x) (h : x ∈ Y) : x - projAlong (i ()) x ∈ A ⊔ K := by
    obtain ⟨a, ha, b, hb, rfl⟩ := mem_sup.1 ((y.trans (sup_le le_sup_left (e.ge.trans (sup_le_sup_right inf_le_left D)))) h)
    rw [(projAlong_eq_iff (i ())).2 ⟨ha, by simpa using l' hb⟩, add_sub_cancel_left]
    exact le_sup_right (a := A) (l hb)
  have into := projAlong_mem (i ())
  generalize projAlong (i ()) = f at near into
  have same : Y ⊓ (A ⊔ K) = Y ⊓ f.preimage (A ⊔ K) := by
    ext x
    simp only [mem_inf, Lin.Map.mem_preimage]
    exact and_congr_right fun h => ⟨fun a => by simpa only [sub_sub_cancel] using sub_mem a (near x h),
      fun a => by simpa only [sub_add_cancel] using add_mem (near x h) a⟩
  have inf (A) : f.preimage (M ⊓ A) = f.preimage A := by ext; simp [into]
  have far : dist A (A ⊔ K) = exc K A := by rw [dist_of_le le_sup_left, sup_comm, exc]
  have a := same ▸ dist_inf_le Y A (A ⊔ K)
  have b := inf A ▸ inf B ▸ dist_preimage f (M ⊓ A) (M ⊓ B)
  linarith [dist_triangle (Y ⊓ A) (Y ⊓ f.preimage (A ⊔ K)) (Y ⊓ f.preimage B), dist_inf_le Y (f.preimage (A ⊔ K)) (f.preimage B),
    dist_triangle_left (f.preimage (A ⊔ K)) (f.preimage B) (f.preimage A), dist_preimage f A (A ⊔ K)]

end Riemann

open Riemann in
theorem exists_mapsInto [Complete Ω] (r : k.Rich) (swaps : k.Swaps F) (e : 0 < ε) (t0 : 0 < t) : ∃ δ > 0, ∀ (X Z R : Sys Ω) (Λ),
    X.Over k F → Z.Over k F → R.Over k F → Sys.Incl k δ X R → Sys.Incl k δ Z R → 0 < Λ → R.hull k (2 * Λ) ≤ Z.hull k Λ + δ * Λ →
      (t - δ) * Λ ≤ X.hull k (t * Λ) → ∃ (Q : _) (Y : Sys Ω), k Q ∧ Q ≠ ⊥ ∧ Y.IsSub k (X * sys Q ⊥) ∧ Y.rank = (X * sys Q ⊥).rank ∧
        (X * sys Q ⊥).size - Y.size ≤ ε * Λ * Y.rank ∧ MapsInto k ε Y Z := by
  obtain ⟨δ, d0, d⟩ := exists_between (show 0 < min (1 / 4) (min (ε / 40) (t * ε / 40)) by positivity)
  simp only [lt_min_iff] at d
  refine ⟨δ, d0, fun X Z R Λ x z o ix iz pos gap full => ?_⟩
  obtain ⟨N, A, rfl⟩ := R.exists_rep
  obtain ⟨n, -, ρ⟩ := Sys.over_sys.1 o
  have half : exc N A / 2 ≤ (1 - 2 * δ) * exc N A := by nlinarith only [d.1, ρ]
  obtain ⟨Q, M, B, q, q0, ex, l, rank, near⟩ := exists_place r ix ((half_pos ρ).trans_le half)
  obtain ⟨Q', M', B', q', q0', ez, l', rank', near'⟩ := exists_place r iz ((half_pos ρ).trans_le half)
  obtain ⟨m, b, p⟩ := Sys.over_sys.1 (ex ▸ x.mul (Sys.over_const q q0))
  obtain ⟨m', -, p'⟩ := Sys.over_sys.1 (ez ▸ z.mul (Sys.over_const q' q0'))
  obtain ⟨K, min⟩ : ∃ K, IsMinimiser k (2 * Λ) N A K := ⟨_, isMinimiser n (by positivity) A⟩
  have key : exc N (M' ⊔ K) + Λ * exc K A ≤ Λ * (4 * δ * exc N A) := by
    have hz := Sys.hull_mul_const r z.source (Sys.over_const q' q0') pos.le
    rw [← ez, Sys.hull_sys, div_eq_iff p'.ne', rank'] at hz
    rw [Sys.hull_sys, div_le_iff₀ ρ, min.eq] at gap
    have move := Sys.mul_le_add_inf (M := 1) m' (Sys.Over.one (F := k)).source pos.le B' A
    simp only [mul_one, Sys.raw_sys_eq_unnormalisedHull, Sys.rank_one] at move
    grw [show exc (M' ⊓ A) B' ≤ δ * exc N A by linarith only [dist_inf_eq M' B' A, near', exc_nonneg (M' ⊓ B') A]] at move
    rw [sup_comm, exc_sup_eq_sub_of_le l']
    linarith only [hz, gap, move, rawHull_le (N := M') (A := A) pos.le min.mem, mul_le_mul_of_nonneg_right (z.hull_le pos.le) (mul_pos d0 ρ).le]
  have few : exc K A ≤ 4 * δ * exc N A := le_of_mul_le_mul_left (le_of_add_le_of_nonneg_right key (exc_nonneg ..)) pos
  obtain ⟨Y, y, sub, inside, corank⟩ : ∃ Y, k Y ∧ Y ≤ M ∧ Y ≤ M' ⊔ K ∧ exc M Y ≤ Λ * (4 * δ * exc N A) :=
    ⟨_, k.inf m (k.sup m' min.mem), inf_le_left, inf_le_right, (excess_self_inf₃ ..).trans_le ((excess_mono₃ l le_rfl).trans
      (le_of_add_le_of_nonneg_left key (mul_nonneg pos.le (exc_nonneg ..))))⟩
  obtain ⟨U, u, sub', -, span, size⟩ := r.exists_compl_in (Class.sup _ (r.swaps_iff_le_exchangeable.1 swaps b) (r.swaps_iff_le_exchangeable.1 r.swaps y)) m
  have tiny := mul_lt_mul_of_pos_right d.2.1 ρ
  have small : rk U ≤ ε / 8 * exc N A := by
    rw [← Sys.hull_mul_const r x.source (Sys.over_const q q0) (mul_pos t0 pos).le, ← ex, Sys.hull_sys, le_div_iff₀ p, rank] at full
    rw [size, exc_sup_eq_sub_of_le sub, rank]
    refine le_of_mul_le_mul_left ?_ (mul_pos t0 pos)
    linarith only [full, corank, rawHull_le (N := M) (A := B) (mul_pos t0 pos).le y, mul_lt_mul_of_pos_right d.2.2 (mul_pos pos ρ),
      mul_pos (mul_pos d0 d0) (mul_pos pos ρ)]
  have le := sup_le sub sub'
  have gen : exc (Y ⊔ U) B = exc M B := by
    linarith only [exc_sup_eq_sub_of_le le B, excess_eq_zero₂.2 (sup_assoc B Y U ▸ span.ge.trans (sup_le_sup_right inf_le_left U))]
  replace half := mul_le_mul_of_nonneg_left (rank ▸ half) e.le
  obtain ⟨f, const, into, close⟩ := exists_projection r m' min.mem
  refine ⟨Q, sys (Y ⊔ U) B, q, q0, ex ▸ Sys.isSub_sys (k.sup y u) le B, by simp [← ex, gen], ?_, ⊤, Q', Y ⊔ U, B, M', B', f, Class.top _, q',
    ne_bot_of_le_ne_bot q0 le_top, q0', (mul_one _).symm, ez, const, fun _ h => ?_, by rw [gen, rank, rank'], ?_⟩
  · simp only [← ex, Sys.size_sys, Sys.rank_sys, gen]
    rw [excess_eq_rank_sub_rank_inf₂, inf_eq_right.2 sub] at corank
    nlinarith only [corank, rk_mono (le_sup_left (a := Y) (b := U)), mul_lt_mul_of_pos_left tiny pos, half, pos, mul_pos pos (mul_pos e ρ)]
  · obtain ⟨x, -, rfl⟩ := Lin.Map.mem_image.1 h
    exact into x
  have extra (C) : dist (Y ⊓ C) ((Y ⊔ U) ⊓ C) ≤ rk U := (dist_inf_inf ..).trans (by
    rw [dist_self, dist_of_le le_sup_left, add_zero, sup_comm]; exact excess_le_rk₂ U Y)
  rw [gen]
  linarith only [dist_triangle_left ((Y ⊔ U) ⊓ B) ((Y ⊔ U) ⊓ f.preimage B') (Y ⊓ B), dist_triangle4 (Y ⊓ B) (Y ⊓ A) (Y ⊓ f.preimage B') ((Y ⊔ U) ⊓ f.preimage B'),
    extra B, extra (f.preimage B'), (dist_inf_mono sub).trans near, close Y A B' inside, dist_comm (M' ⊓ A) (M' ⊓ B'), near', few, small, tiny, half]

end SteinbergRankThree.Hodge
