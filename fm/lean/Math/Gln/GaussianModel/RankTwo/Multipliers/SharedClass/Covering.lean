import Gln.GaussianModel.RankTwo.Multipliers.SharedClass.Containment
import Gln.GaussianModel.MaassForms.Variety.Degree.Family
import Gln.GaussianModel.MaassForms.Variety.Classes

namespace Maass
open GaussianFoundations GaussianFoundations.Galois Lin.Sub Hulls Filter

namespace Sys.Inside
variable {Ω : Lin} [Tensor Ω] [Complete Ω] {k F : SubField Ω} {T U L X : Sys Ω} {δ Λ : ℝ} {N A N' A' C K : Ω.Sub Unit}

theorem cost_covering_bound (rich : k.Rich) (x : X.Over k F) (l : 0 ≤ Λ) (n : k N) (n' : k N') (c : k C) (kk : k K) (le : C ≤ N) (le' : C ≤ N' ⊔ K) (A A') :
    letI g (N A) := exc N A * ((sys N A * X).hull k Λ - X.hull k Λ)
    g N (N ⊓ A ⊔ C ⊓ (N' ⊓ A' ⊔ K)) ≤ g N' A' + g N A := by
  let g (N A) := exc N A * ((sys N A * X).hull k Λ - X.hull k Λ)
  have pos {N} (n : k N) (A) : 0 ≤ g N A := by
    have := unnormalizedHull_le_mul rich x.source ((source_mem_sys (A := A)).2 n) l
    rwa [x.raw_eq_rank_mul_hull, mul_comm X, rank_sys, mul_assoc, ← le_div_iff₀' x.pos, ← excess_mul_hull_mul n x l, mul_comm, ← sub_nonneg, ← mul_sub] at this
  have sub {N N' A A'} (n : k N) (n' : k N') (a : A ≤ N) (a' : A' ≤ N') : g (N ⊔ N') (A ⊔ A') + g (N ⊓ N') (A ⊓ A') ≤ g N A + g N' A' := by
    suffices (sys (N ⊔ N') (A ⊔ A') * X).raw k Λ + (sys (N ⊓ N') (A ⊓ A') * X).raw k Λ ≤ (sys N A * X).raw k Λ + (sys N' A' * X).raw k Λ by
      simp only [g, mul_sub, excess_mul_hull_mul n x l, excess_mul_hull_mul n' x l, excess_mul_hull_mul (k.inf n n') x l, excess_mul_hull_mul (Class.sup _ n n') x l]
      rw [excess_of_ge₂ a, excess_of_ge₂ a', excess_of_ge₂ (sup_le_sup a a'), excess_of_ge₂ (inf_le_inf a a')]
      have r := x.pos
      linear_combination X.rank⁻¹ * this + X.hull k Λ * (rk_sup_add_inf A A' - rk_sup_add_inf N N')
    obtain ⟨P, B, S, n, a, n', a', p, b, rfl⟩ := X.exists_apart₄ N A N' A'
    have e := inf_sup_pow (On.indep_compl a b) (On.indep_compl a' b)
    rw [show B.pow Unit = B by ext; simp] at e
    rw [sys_mul n a p b, sys_mul n' a' p b, sys_mul (Class.sup _ n n') (Class.sup _ a a') p b, sys_mul (Class.inf _ n n') (Class.inf _ a a') p b,
      (On.indep_compl n p).sup_inf (On.indep_compl n' p), sup_sup_distrib_right A, inf_inf_distrib_right N, e]
    simpa only [raw_sys_eq_unnormalisedHull] using unnormalisedHull_submodular l ..
  have one := sub n' kk (inf_le_left (b := A')) le_rfl
  have two := sub c (Class.sup _ n' kk) le_rfl (sup_le_sup_right (inf_le_left (b := A')) K)
  have three := sub n c (inf_le_left (b := A)) (inf_le_left (b := N' ⊓ A' ⊔ K))
  have same {N} (n : k N) (A) : g N (N ⊓ A) = g N A := by simp only [g, excess_self_inf₃, hull_mul_congr n x.source l (inf_left_idem N A)]
  have zero (N) : g N N = 0 := by simp [g]
  rw [same n', zero] at one
  rw [inf_eq_left.2 le', zero] at two
  rw [sup_eq_left.2 le, same n] at three
  change g _ _ ≤ g _ _ + g _ _
  linear_combination one + two + three + pos (k.inf n' kk) (N' ⊓ A' ⊓ K) + pos (Class.sup _ c (Class.sup _ n' kk)) (C ⊔ (N' ⊓ A' ⊔ K)) +
    pos (k.inf n c) (N ⊓ A ⊓ (C ⊓ (N' ⊓ A' ⊔ K)))

theorem exists_covers (h : Inside k δ T U L) (rich : k.Rich) (sub : k ≤ F) (t : T.Over k F) (u : U.Over k F) (o : L.Over k F) (size : U.size ≤ 3 * U.rank)
    (d0 : 0 ≤ δ) (d1 : δ ≤ 1 / 4) : ∃ Z : Sys Ω, Z.Over k F ∧ Covers k (8 * δ) Z U ∧
      (∀ (h : Height k F) Λ, 0 ≤ Λ → h.tilt Z Λ ≤ (1 + 6 * δ) * h.tilt L Λ + 6 * h.tilt T Λ) ∧
      ∀ X : Sys Ω, X.Over k ⊤ → ∀ Λ, 0 ≤ Λ → letI g (Y) := (Y * X).hull k Λ - X.hull k Λ; g Z ≤ (1 + 6 * δ) * g L + 6 * g T := by
  obtain ⟨S, N, A, M, B, N', A', C, K, ⟨n, a, m, b⟩, ⟨rfl, rfl, rfl⟩, ⟨kc, kk, le, le'⟩, dense, near, rank⟩ := h
  have ⟨⟨kn, fa, t0⟩, ⟨km, _, u0⟩, kn', fa', _⟩ := And.intro (over_sys.1 t) (And.intro (over_sys.1 u) (over_sys.1 o))
  have z : M ≠ ⊥ := by rintro rfl; simp [exc] at u0
  have w := k.inf kn km
  have e : sys N A * sys M ⊥ = sys (N ⊓ M) A := by rw [sys_mul n a m (Class.bot _), sup_bot_eq]
  simp only [rank_sys, size_sys] at dense near rank size
  have fe : F (N' ⊓ A' ⊔ K) := Class.sup _ (F.inf (sub kn') fa') (sub kk)
  set Y := N ⊓ M ⊓ A ⊔ C ⊓ (N' ⊓ A' ⊔ K) with y
  have fy : F Y := Class.sup _ (F.inf (sub w) fa) (F.inf (sub kc) fe)
  have ly : N ⊓ M ⊓ Y = Y := inf_eq_right.2 (sup_le inf_le_left (inf_le_left.trans le))
  have move : dist (N ⊓ M ⊓ (A ⊔ B)) (N ⊓ M ⊓ Y) ≤ 2 * δ * (exc N A * exc M B) := by
    have p := dist_inf_inf (N ⊓ M) (A ⊔ B) (N ⊓ M ⊓ A ⊔ C) (A ⊔ B)
    have q := dist_sup_sup (N ⊓ M ⊓ A) (C ⊓ (A ⊔ B)) (N ⊓ M ⊓ A) (C ⊓ (N' ⊓ A' ⊔ K))
    have r : dist (N ⊓ M) (N ⊓ M ⊓ A ⊔ C) = exc (N ⊓ M) (A ⊔ C) := by
      rw [inf_sup_assoc_of_le _ le, dist_eq_excess_add_excess, excess_self_inf₃, excess_eq_zero₂.2 (inf_le_left (a := N ⊓ M)), add_zero]
    rw [dist_self] at p q
    rw [r, sup_inf_assoc_of_le _ (inf_le_right.trans le_sup_left)] at p
    rw [ly]
    exact (dist_triangle ..).trans ((add_le_add p q).trans (by linarith))
  have low : (1 - 2 * δ) * (exc N A * exc M B) ≤ exc (N ⊓ M) Y := by
    linear_combination excess_le_add_inf₂ (N ⊓ M) (A ⊔ B) Y + excess_add_excess_le_dist_inf (N ⊓ M) (A ⊔ B) Y + move - excess_inf_sup_of_on_compl₂ n a m b + exc_nonneg (N ⊓ M ⊓ (A ⊔ B)) Y
  have two : exc N A * exc M B ≤ 2 * exc (N ⊓ M) Y := by linear_combination 2 * low + 4 * (exc N A * exc M B) * d1
  have pos : 0 < exc (N ⊓ M) Y := by linarith [mul_pos t0 u0]
  have oz := over_sys.2 ⟨w, fy, pos⟩
  have divide {z l t : ℝ} (l0 : 0 ≤ l) (t0' : 0 ≤ t) (h : exc (N ⊓ M) Y * z ≤ exc N' A' * l + exc (N ⊓ M) A * t) : z ≤ (1 + 6 * δ) * l + 6 * t := by
    rw [excess_inf_eq_mul_rk₂ n a m] at h
    refine le_of_mul_le_mul_left ?_ pos
    linear_combination h + l * (rank + (1 + 6 * δ) * low + 12 * δ * (exc N A * exc M B) * d1) + t * (exc N A * size + 3 * two)
  refine ⟨_, oz, ?_, fun h Λ l => divide (h.tilt_nonneg _ l) (h.tilt_nonneg _ l) ?_, fun X x Λ l => ?_⟩
  · have i : Incl k (4 * δ) (sys N A * sys M B) (sys (N ⊓ M) Y) :=
      sys_mul n a m b ▸ incl_sys le_rfl (by linear_combination move + 2 * δ * two) (by rw [sub_self]; positivity)
    exact ((i.covers rich (t.mul u) oz).trans (mul_comm (sys M B) _ ▸ covers_mul rich u t)).mono (by linarith)
  · have (X) (x : k X) (Y) (y : F Y) := (h.excess_mul_tilt_eq_tiltHt x y l).trans (congrArg _ (h.emb.map_inf (sub x) y).symm)
    rw [← h.tilt_mul_const rich t km z l, e, this _ w _ fy, this _ kn' _ fa', this _ w _ fa, ly, y,
      h.emb.map_sup (F.inf (sub w) fa) (F.inf (sub kc) fe), h.emb.map_inf (sub kc) fe, h.emb.map_sup (F.inf (sub kn') fa') (sub kk), add_comm, inf_comm (h.emb C)]
    exact (tiltHt_sup_le l ..).trans (add_le_add le_rfl ((tiltHt_inf_neutral l (h.neutral kc) _).trans (tiltHt_sup_neutral l (h.neutral kk) _)))
  · have nonneg {Y : Sys Ω} (y : Y.Over k F) : 0 ≤ (Y * X).hull k Λ - X.hull k Λ := sub_nonneg.2 (mul_comm X Y ▸ hull_le_mul rich x.source y l)
    refine divide (nonneg o) (nonneg t) ?_
    beta_reduce
    rw [← hull_mul_const rich (t.top.mul x).source (over_const km z) l, mul_right_comm (sys N A), e]
    exact cost_covering_bound rich x l w kn' kc kk le le' A A'

end Sys.Inside

variable {I : Type} {Ω : I → Lin} [∀ n, Tensor (Ω n)] [∀ n, Complete (Ω n)] {ι : Type} [Fintype ι] {𝓕 : Varieties Ω ι} {T U L : ∀ n, Sys (Ω n)} {δ : ℝ}

set_option simprocs false in
theorem Varieties.exists_covers_of_inside (t : 𝓕.Rational T) (l : 𝓕.Rational L) (u : 𝓕.Over U) (size : ∀ᶠ n in 𝓕.𝒰, (U n).size ≤ 3 * (U n).rank)
    (h : ∀ᶠ n in 𝓕.𝒰, Sys.Inside (𝓕.const n) δ (T n) (U n) (L n)) (d0 : 0 ≤ δ) (d1 : δ ≤ 1 / 4) :
    ∃ Z, 𝓕.Rational Z ∧ (∀ᶠ n in 𝓕.𝒰, Sys.Covers (𝓕.const n) (8 * δ) (Z n) (U n)) ∧ 𝓕.cls Z ≤ (1 + 6 * δ) • 𝓕.cls L + (6 : ℝ) • 𝓕.cls T := by
  obtain ⟨Z, h⟩ := Filter.skolem.1 ((h.and (size.and (Eventually.and u (Eventually.and t.over l.over)))).mono fun n ⟨h, s, u, t, l⟩ =>
    h.exists_covers (𝓕.term n).rich (𝓕.term n).le t u l s d0 d1)
  have o : 𝓕.Over Z := h.mono fun _ h => h.1
  have z : 𝓕.Rational Z := (o.rational (a := fun i => (1 + 6 * δ) * (𝓕.deg L i + 1) + 6 * (𝓕.deg T i + 1)) fun i m => o.tilt_le m.cast_nonneg <| by
    filter_upwards [h, t.over.eventually_tilt_le m.cast_nonneg ((t.tilt_le i m).trans_lt (lt_add_one _)),
      l.over.eventually_tilt_le m.cast_nonneg ((l.tilt_le i m).trans_lt (lt_add_one _))] with n h a b
    linear_combination h.2.2.1 ((𝓕.term n).height i) _ (𝓕.mul_unit_nonneg_for_price m.cast_nonneg n) + 6 * a + (1 + 6 * δ) * b).1
  have : 𝓕.PositivePartCoversNegativePart .univ ![1 + 6 * δ, 6, -1, -6 * δ - 6] ![L, T, Z, 1] := ⟨by simp [Fin.sum_univ_succ]; ring, fun ε e => h.mono fun n h M m Λ l => by
    have := h.2.2.2 M m Λ l
    simp only [Fin.sum_univ_succ, Fin.sum_univ_zero, Matrix.cons_val_zero, Matrix.cons_val_succ, Pi.one_apply, one_mul]
    linarith [mul_nonneg e.le l]⟩
  exact ⟨Z, z, h.mono fun _ h => h.2.1, by simpa [Fin.sum_univ_succ, ← add_assoc] using this.nonneg (by simp [Fin.forall_fin_succ, *])⟩

end Maass
