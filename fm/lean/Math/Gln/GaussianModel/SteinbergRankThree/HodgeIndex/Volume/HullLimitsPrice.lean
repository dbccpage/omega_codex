import Gln.GaussianModel.SteinbergRankThree.HodgeIndex.Volume.Limits

namespace SteinbergRankThree.Hodge
open GaussianFoundations GaussianFoundations.Galois Maass Filter Topology

structure IsHull (h : ℝ → ℝ) : Prop where
  zero : h 0 = 0
  mono {Λ Λ'} : 0 ≤ Λ → Λ ≤ Λ' → h Λ ≤ h Λ'
  le_add {Λ Λ'} : 0 ≤ Λ → Λ ≤ Λ' → h Λ' ≤ h Λ + (Λ' - Λ)
  concaveOn : ConcaveOn ℝ (.Ici 0) h

namespace IsHull
variable {h : ℝ → ℝ} (i : IsHull h) {Λ Λ' t u : ℝ}
include i

theorem nonneg (l : 0 ≤ Λ) : 0 ≤ h Λ := i.zero ▸ i.mono le_rfl l
theorem le (l : 0 ≤ Λ) : h Λ ≤ Λ := by simpa [i.zero] using i.le_add le_rfl l

theorem abs_sub_le (l : 0 ≤ Λ) (l' : 0 ≤ Λ') : |h Λ - h Λ'| ≤ |Λ - Λ'| := by
  wlog o : Λ' ≤ Λ generalizing Λ Λ'
  · rw [abs_sub_comm, abs_sub_comm Λ]; exact this l' l (le_of_not_ge o)
  exact abs_le_abs_of_nonneg (sub_nonneg.2 (i.mono l' o)) (by linarith [i.le_add l' o])

theorem continuousOn : ContinuousOn h (.Ici 0) := (LipschitzOnWith.mk_one fun _ l _ l' => i.abs_sub_le l l').continuousOn

theorem of_le (full : u ≤ h u) (l : 0 ≤ Λ) (o : Λ ≤ u) : h Λ = Λ := (i.le l).antisymm (by linarith [i.le_add l o])

theorem mul_le (l : 0 ≤ Λ) (t0 : 0 ≤ t) (t1 : t ≤ 1) : t * h Λ ≤ h (t * Λ) := by
  simpa [i.zero] using i.concaveOn.2 (x := Λ) l Set.self_mem_Ici t0 (sub_nonneg.2 t1) (by simp)

theorem le_mul (l : 0 ≤ Λ) (t1 : 1 ≤ t) : h (t * Λ) ≤ t * h Λ := by
  have z : 0 < t := by linarith
  rw [← inv_mul_le_iff₀ z]
  exact (i.mul_le (by positivity) (by positivity) (inv_le_one_of_one_le₀ t1)).trans (by rw [inv_mul_cancel_left₀ z.ne'])

theorem eq_min (u0 : 0 ≤ u) (full : u ≤ h u) (few : ∀ Λ ≥ 0, h Λ ≤ u) (l : 0 ≤ Λ) : h Λ = min u Λ := by
  obtain o | o := le_total Λ u
  · rw [min_eq_right o, i.of_le full l o]
  · exact (min_eq_left o).symm ▸ (few Λ l).antisymm (full.trans (i.mono u0 o))

end IsHull

variable {Ω : Lin} [Tensor Ω]

theorem isHull_of_tendsto {ι : Type*} {f : Filter ι} [f.NeBot] {g : ι → ℝ → ℝ} {h : ℝ → ℝ} (i : ∀ᶠ n in f, IsHull (g n))
    (t : ∀ {Λ}, 0 ≤ Λ → Tendsto (g · Λ) f (𝓝 (h Λ))) : IsHull h where
  zero := tendsto_nhds_unique (t le_rfl) (tendsto_nhds_of_eventually_eq (i.mono fun _ i => i.zero))
  mono l o := le_of_tendsto_of_tendsto (t l) (t (l.trans o)) (i.mono fun _ i => i.mono l o)
  le_add l o := le_of_tendsto_of_tendsto (t (l.trans o)) ((t l).add_const _) (i.mono fun _ i => i.le_add l o)
  concaveOn := ⟨convex_Ici 0, fun _ x _ y a b p q e => le_of_tendsto_of_tendsto (((t x).const_mul a).add ((t y).const_mul b))
    (t (convex_Ici 0 x y p q e)) (i.mono fun _ i => i.concaveOn.2 x y p q e)⟩

theorem isHull_sys {k : SubField Ω} {X : Sys Ω} {κ : ℝ} (x : k X.source) (p : 0 < κ) : IsHull fun Λ => X.hull k (κ * Λ) / κ where
  zero := by simp
  mono l o := by gcongr
  le_add {Λ Λ'} l o := by
    obtain z | z := X.rank_nonneg.eq_or_lt'
    · simpa [Sys.hull, z]
    grw [Sys.Over.hull_le_add (F := ⊤) ⟨x, trivial, z⟩ (Λ := κ * Λ) (Λ' := κ * Λ') (by positivity) (by gcongr)]
    exact le_of_eq (by field)
  concaveOn := ⟨convex_Ici 0, fun u x v y a b r s e => by
    have := (X.concaveOn_hull k).2 (x := κ * u) (mul_nonneg p.le x) (y := κ * v) (mul_nonneg p.le y) r s e
    simp only [smul_eq_mul, mul_add, mul_left_comm κ] at this ⊢
    linear_combination this / κ⟩

namespace Family
variable {V : Variety Ω} {𝓢} {𝓕 : Family V 𝓢} {X Y K : ℕ → Sys Ω} {κ κ' : ℕ → ℝ} {Λ Λ' σ : ℝ}

theorem sq_unit_pos (𝓕 : Family V 𝓢) (n) : 0 < 𝓕.unit n ^ 2 := pow_pos (𝓕.unit_pos n) 2

theorem Sourced.isHull (x : 𝓕.Sourced X) (p : ∀ᶠ n in 𝓕.𝒰, 0 < κ n) :
    ∀ᶠ n in 𝓕.𝒰, IsHull fun Λ => (X n).hull V.const (κ n * 𝓕.unit n ^ 2 * Λ) / (κ n * 𝓕.unit n ^ 2) := by
  filter_upwards [x, p] with n x p using isHull_sys x (mul_pos p (𝓕.sq_unit_pos n))

theorem Sourced.tendsto_hullIn (x : 𝓕.Sourced X) (p : ∀ᶠ n in 𝓕.𝒰, 0 < κ n) (l : 0 ≤ Λ) :
    Tendsto (fun n => (X n).hull V.const (κ n * 𝓕.unit n ^ 2 * Λ) / (κ n * 𝓕.unit n ^ 2)) 𝓕.𝒰 (𝓝 (𝓕.hullIn X κ Λ)) :=
  𝓕.tendsto_lim ((x.isHull p).mono fun _ i => ⟨i.nonneg l, i.le l⟩)

theorem tendsto_hullIn (x : 𝓕.Over X) (p : ∀ᶠ n in 𝓕.𝒰, 0 < κ n) (l : 0 ≤ Λ) :
    Tendsto (fun n => (X n).hull V.const (κ n * 𝓕.unit n ^ 2 * Λ) / (κ n * 𝓕.unit n ^ 2)) 𝓕.𝒰 (𝓝 (𝓕.hullIn X κ Λ)) := x.sourced.tendsto_hullIn p l

theorem isHull_hullIn (x : 𝓕.Sourced X) (p : ∀ᶠ n in 𝓕.𝒰, 0 < κ n) : IsHull (𝓕.hullIn X κ) := isHull_of_tendsto (x.isHull p) (x.tendsto_hullIn p)

@[simp] theorem hullIn_zero : 𝓕.hullIn X κ 0 = 0 := by simp [hullIn]

theorem hullIn_congr (x : ∀ᶠ n in 𝓕.𝒰, X n = Y n) (e : ∀ᶠ n in 𝓕.𝒰, κ n = κ' n) : 𝓕.hullIn X κ Λ = 𝓕.hullIn Y κ' Λ :=
  𝓕.lim_congr (by filter_upwards [x, e] with n x e; rw [x, e])

theorem Covers.hullIn_le (h : 𝓕.Covers X Y) (x : 𝓕.Over X) (y : 𝓕.Over Y) (p : ∀ᶠ n in 𝓕.𝒰, 0 < κ n) (l : 0 ≤ Λ) :
    𝓕.hullIn Y κ Λ ≤ 𝓕.hullIn X κ Λ := by
  refine le_of_forall_pos_le_add fun δ d => ?_
  obtain ⟨ε, e, lt⟩ := exists_pos_mul_lt d Λ
  refine le_of_tendsto_of_tendsto (tendsto_hullIn y p l) ((tendsto_hullIn x p l).add_const _) ?_
  filter_upwards [h ε e, p] with n h p
  have := 𝓕.unit_pos n
  grw [h.hull_le (by positivity), ← lt]
  exact le_of_eq (by field)

theorem HasShare.hullIn_sub_le [Complete Ω] (h : 𝓕.HasShare K X σ) (x : 𝓕.Over X) (p : ∀ᶠ n in 𝓕.𝒰, 0 < κ n) (l : 0 ≤ Λ) (o : Λ ≤ Λ') :
    σ * (𝓕.hullIn K κ Λ' - 𝓕.hullIn K κ Λ) ≤ 𝓕.hullIn X κ Λ' - 𝓕.hullIn X κ Λ := by
  refine le_of_tendsto_of_tendsto (h.share.mul ((h.sourced.tendsto_hullIn p (l.trans o)).sub (h.sourced.tendsto_hullIn p l)))
    ((tendsto_hullIn x p (l.trans o)).sub (tendsto_hullIn x p l)) ?_
  filter_upwards [x, h.sub, p] with n x k p
  have u := mul_pos p (𝓕.sq_unit_pos n)
  generalize κ n * 𝓕.unit n ^ 2 = κ at u ⊢
  have := x.pos
  have h := k.unnormalisedHull_sub_le x.source (mul_nonneg u.le l) (mul_le_mul_of_nonneg_left o u.le)
  simp only [x.raw_eq_rank_mul_hull, ← Sys.rank_mul_hull k.source (mul_nonneg u.le l), ← Sys.rank_mul_hull k.source (mul_nonneg u.le (l.trans o))] at h
  linear_combination (norm := (apply le_of_eq; field)) h / ((X n).rank * κ)

end Family
end SteinbergRankThree.Hodge
