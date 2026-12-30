import Gln.GaussianModel.RankTwo.Multipliers.SharedClass.Containment
import Gln.GaussianModel.RankTwo.Multipliers.SharedClass.Taming
import Gln.GaussianModel.RankTwo.TameSystems.Norm.OptimalPerturbation

namespace Maass
open GaussianFoundations GaussianFoundations.Galois Filter Topology Hulls

theorem Sys.Incl.exists_near {Ω : Lin} [Tensor Ω] [Complete Ω] {k F : SubField Ω} {X Y : Sys Ω} {ε a c : ℝ} (h : Incl k ε X Y) (rich : k.Rich) (sub : k ≤ F)
    (x : X.Over k F) (y : Y.Over k F) (e0 : 0 ≤ ε) (a0 : 0 ≤ a) (low : a * X.rank ≤ X.size) (high : Y.size ≤ ((1 - 2 * ε) * a + c) * Y.rank) :
    (∃ Z : Sys Ω, Z.Over k F ∧ Cheaper k F Z X ∧ Near ((2 * c + ε) * Y.rank) Y Z) ∧ ∀ (h : Height k F) u v, 0 ≤ u → 0 ≤ v →
      skewHt u v (h.emb (Y.source ⊓ Y.kernel)) / Y.rank ≤ h.tilt X (u + v) + 2 * ε * (u + v) + v * c := by
  obtain ⟨Q, C, B, q, z, e, le, move, share⟩ := incl_sys_iff.1 (Y.sys_source.symm ▸ h)
  have ⟨kc, fb, pos⟩ := over_sys.1 (e ▸ x.mul (over_const q z))
  have like := (e ▸ alike_mul_const rich x q z).1
  replace low : a * (sys C B).rank ≤ (sys C B).size := by simpa [e, excess_bot₂, mul_assoc] using mul_le_mul_of_nonneg_right low (rk_nonneg Q)
  have ⟨r, r'⟩ := Inside.ranks le move share
  have eq := Y.sys_source
  obtain ⟨kn, fa, y0⟩ := y
  rw [rank_sys, size_sys] at low
  unfold rank size at *
  generalize Y.source = N at *
  generalize Y.kernel = A at *
  have corank : rk N - rk C ≤ c * exc N A := by linear_combination high + low + a * r'
  have small : exc (N ⊓ A) (C ⊓ A) ≤ c * exc N A := (excess_inf_right_le ..).trans ((excess_of_ge₂ le).trans_le corank)
  have zero := excess_eq_zero₂.2 (inf_le_inf_right A le)
  have fy := F.inf (sub kc) fb
  refine ⟨?_, fun h u v u0 v0 => ?_⟩
  · obtain ⟨K, kk, -, disj, top, -⟩ := rich.exists_compl_in (le_baseConstantPart kc) kn
    rw [inf_eq_left.2 le] at top
    subst top
    have sum := rk_sup_add_inf C K
    rw [disj, rk_bot] at sum
    have rank : exc (C ⊔ K) (C ⊓ B ⊔ K) = exc C B := by
      have := rk_sup_add_inf (C ⊓ B) K
      rw [inf_right_comm, disj, bot_inf_eq, rk_bot] at this
      rw [excess_of_ge₂ (sup_le_sup_right inf_le_left K), excess_eq_rank_sub_rank_inf₂]; linarith
    have w : k (C ⊔ K) := kn
    have f := Class.sup _ fy (sub kk)
    refine ⟨sys (C ⊔ K) (C ⊓ B ⊔ K), over_sys.2 ⟨kn, f, rank ▸ pos⟩, .trans ⟨fun M m Λ l => ?_, fun h Λ l => ?_⟩ like, _, _, _, eq, rfl, ?_⟩
    · have := (mul_le_quot_add l kn m.source (C ⊓ B ⊔ K) ⊥)
      simp only [hull_eq_div, rank_mul, rank_sys, rank, zero_mul, add_zero]
      refine div_le_div_of_nonneg_right (le_trans ?_ ((unnormalizedHull_mul_mono l le_rfl (le_sup_left (b := K)) M).trans_eq (unnormalizedHull_mul_congr kc m.source l (inf_left_idem C B))))
        (mul_nonneg pos.le M.rank_nonneg)
      obtain ⟨P, D, S, c, b, o, -, p, d, rfl⟩ := M.exists_apart₄ C (C ⊓ B ⊔ K) K K
      rw [sys_mul (Class.sup _ c o) b p d, sys_mul c b p d, raw_sys_eq_unnormalisedHull, raw_sys_eq_unnormalisedHull, (On.indep_compl c p).sup_inf (On.indep_compl o p),
        unnormalisedHull_sup_of_le (k.inf kk (over_sys.1 m).1) l (inf_le_left.trans (le_sup_right.trans le_sup_left))]
    · rw [h.tilt_sys (sub kn) f, h.tilt_sys (sub kc) fb, rank, h.emb.map_sup fy (sub kk), h.emb.map_inf (sub kc) fb, inf_comm]
      exact div_le_div_of_nonneg_right ((tiltHt_inf_neutral l (h.neutral kn) _).trans (tiltHt_sup_neutral l (h.neutral kk) _)) pos.le
    · have := dist_sup_sup (C ⊓ A) ⊥ (C ⊓ B) K
      rw [sup_bot_eq, dist_eq_excess_add_excess ⊥, excess_bot₂, excess_eq_zero₂.2 bot_le] at this
      rw [inf_eq_right.2 (sup_le_sup_right inf_le_left K)]
      linear_combination dist_triangle ((C ⊔ K) ⊓ A) (C ⊓ A) (C ⊓ B ⊔ K) + this + move + dist_comm (C ⊓ A) (C ⊓ B) +
        dist_eq_excess_add_excess ((C ⊔ K) ⊓ A) (C ⊓ A) + small + zero + corank - sum
  have w := add_nonneg u0 v0
  have fn := F.inf (sub kn) fa
  obtain ⟨D, d, -, min⟩ := exists_tiltHt' w (h.emb (C ⊓ B))
  have one := excess_triangle₄ D (h.emb (C ⊓ B)) (h.emb (N ⊓ A))
  have two := excess_triangle₄ (h.emb (N ⊓ A)) (h.emb (C ⊓ B)) D
  rw [h.emb.exc_apply_apply fy fn] at one
  rw [h.emb.exc_apply_apply fn fy] at two
  rw [dist_eq_excess_add_excess] at min move
  have t := h.excess_mul_tilt_eq_tiltHt kc fb w
  rw [← h.emb.map_inf (sub kc) fb] at t
  have := h.tilt_nonneg (sys C B) w
  rw [div_le_iff₀ y0]
  linear_combination Norms.skewHt_le u0 v0 d (h.emb (N ⊓ A)) + u * (one + excess_triangle₄ (C ⊓ B) (C ⊓ A) (N ⊓ A) + zero + exc_nonneg (h.emb (C ⊓ B)) D + exc_nonneg (C ⊓ A) (C ⊓ B)) +
    v * (two + excess_triangle₄ (N ⊓ A) (C ⊓ A) (C ⊓ B) + small + exc_nonneg D (h.emb (C ⊓ B)) + exc_nonneg (C ⊓ B) (C ⊓ A)) + min - t + (u + v) * move +
    h.tilt (sys C B) (u + v) * r + exc N A * like.tilt h w + ε * exc N A * h.tilt_le_self (over_sys.2 ⟨kc, fb, pos⟩) w

namespace Varieties
variable {I : Type} {Ω : I → Lin} [∀ n, Tensor (Ω n)] [∀ n, Complete (Ω n)] {𝓕 : Varieties Ω (Fin 2)} {X Y : ∀ n, Sys (Ω n)} {c τ κ v : ℝ}

variable (𝓕) in
structure Close (c : ℝ) (X Y : ∀ n, Sys (Ω n)) : Prop where
  «over» : 𝓕.Over X
  rational : 𝓕.Rational Y
  incl : 𝓕.Incl X Y
  size : ∃ a b, b < a + c ∧ Tendsto (fun n => (X n).size / (X n).rank) 𝓕.𝒰 (𝓝 a) ∧ Tendsto (fun n => (Y n).size / (Y n).rank) 𝓕.𝒰 (𝓝 b)

namespace Close
variable (h : 𝓕.Close c X Y)
include h

theorem terms : ∀ᶠ ε in 𝓝[>] (0 : ℝ), ∀ᶠ n in 𝓕.𝒰,
    (∃ Z : Sys _, Z.Over (𝓕.const n) (𝓕.field n) ∧ Sys.Cheaper (𝓕.const n) (𝓕.field n) Z (X n) ∧ Sys.Near ((2 * c + ε) * (Y n).rank) (Y n) Z) ∧
    ∀ (h : Height (𝓕.const n) (𝓕.field n)) u v, 0 ≤ u → 0 ≤ v →
      skewHt u v (h.emb ((Y n).source ⊓ (Y n).kernel)) / (Y n).rank ≤ h.tilt (X n) (u + v) + 2 * ε * (u + v) + v * c := by
  obtain ⟨a, b, lt, p, q⟩ := h.size
  filter_upwards [eventually_mem_nhdsWithin, nhdsWithin_le_nhds ((show Continuous fun ε : ℝ => (1 - 2 * ε) * a + c by fun_prop).continuousAt.eventually_const_lt
    (u := b) (by simpa))] with ε (e : 0 < ε) lt
  filter_upwards [h.incl ε e, h.over, h.rational.over, q.eventually_lt ((p.const_mul (1 - 2 * ε)).add_const c) lt] with n i x y lt
  exact i.exists_near (𝓕.term n).rich (𝓕.term n).le x y e.le (div_nonneg (x.pos.le.trans (X n).rank_le_size) x.pos.le) (div_mul_cancel₀ _ x.pos.ne').le
    ((div_le_iff₀ y.pos).1 lt.le)

theorem deg_le (i) (v0 : 0 ≤ v) : 𝓕.deg Y i ≤ 𝓕.deg X i + 𝓕.lower Y i v + v * c := by
  have x := h.incl.rational h.over h.rational
  suffices ⨆ u : ℕ, 𝓕.skew Y i u v ≤ 𝓕.deg X i + v * c by rw [lower]; linarith
  refine ciSup_le fun u => ?_
  have w : 0 ≤ u + v := by positivity
  refine ge_of_tendsto (((show Continuous fun ε : ℝ => 𝓕.deg X i + (2 * ε * (u + v) + v * c) by fun_prop).tendsto' 0 _ (by simp)).mono_left nhdsWithin_le_nhds)
    (h.terms.mono fun ε t => le_trans ?_ (add_le_add (x.over.tilt_le_of_nat (x.tilt_le i) w) le_rfl))
  refine le_of_tendsto_of_tendsto (h.rational.over.tendsto_skew i u.cast_nonneg v0) ((x.over.tendsto_tilt i w).add_const _) (t.mono fun n t => ?_)
  have p := 𝓕.unit_pos n
  refine (div_le_div_of_nonneg_right (t.2 _ _ _ (by positivity) (by positivity)) p.le).trans_eq ?_
  rw [← add_mul]; field_simp; ring

theorem length_le (y : 𝓕.Mild Y τ κ) (c0 : 0 < c) (l : 3 * c ≤ (κ ^ 2 / trimConst) ^ 2) : ‖𝓕.cls Y - 𝓕.cls X‖ ≤ 2 * κ * τ := by
  obtain ⟨ε, t, -, e⟩ := (h.terms.and (Ioc_mem_nhdsGT c0)).exists
  obtain ⟨Z, t⟩ := Filter.skolem.1 (t.mono fun _ h => h.1)
  have ⟨z, le⟩ := (h.incl.rational h.over h.rational).of_cheaper (t.mono fun _ h => h.1) (t.mono fun _ h => h.2.1)
  obtain ⟨-, G, -, -, -, up, down⟩ := y.exists_near
  replace down := down Z z (t.mono fun n h => h.2.2.mono (mul_le_mul_of_nonneg_right (by linarith) (Y n).rank_nonneg))
  have ⟨k0, t0⟩ := And.intro y.mem.1 y.pos
  refine ((Nef.cls Y).length_le_of_sq (τ := 2 * τ) (.cls X) k0.le y.mem.2 (by positivity) (by linarith [dot_rulings_cls y.rational, y.deg 0, y.deg 1])
    (((up.add down).add (.of_le le)).congr (by module)) (.of_le (le_add_of_le_of_nonneg (h.incl.cls_le h.over h.rational) ((nef_rulings _).smul (by positivity)).nonneg))).trans_eq (by ring)

end Close
end Varieties
end Maass
