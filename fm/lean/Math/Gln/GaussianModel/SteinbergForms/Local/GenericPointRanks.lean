import Gln.GaussianModel.SteinbergForms.Local.LeafRanks

noncomputable section
namespace SteinbergForms.Local
open GaussianFoundations Maass RankTwoForms SteinbergRankThree SteinbergRankThree.Half Filter Topology Set Theta
open Kummer (near)
open SteinbergRankThree.Datum (ℓ)
open SteinbergForms.Leaf hiding Tame
open SteinbergForms.Leaf.Roots
variable [SteinbergRankThree.Datum] {n : ℕ} {z : Shtuka Cl n}

variable (n) in
def deep : Filter (GL (Fin n) ℚ_[ℓ]) := comap (‖·.1.det‖) (𝓝 0)

theorem tendsto_deep (o : Fin n) (B b) : Tendsto (B * stretch o · * b) (𝓝[≠] 0) (deep n) := tendsto_comap_iff.2 <|
  (((by fun_prop : Continuous fun u : ℚ_[ℓ] => ‖B.1.det * u * b.1.det‖).tendsto' 0 0 (by simp)).mono_left nhdsWithin_le_nhds).congr'
    (eventually_mem_nhdsWithin.mono fun _ z => by simp [det_stretch o z])

theorem exists_spread : ∃ u : ℕ → Roots Cl, (∀ k, ‖u k 1 - 1‖ < (ℓ : ℝ)⁻¹ ^ 2) ∧ (∃ c > 0, ∀ k, c ≤ ‖log (u k)‖) ∧ ∃ δ > 0, Pairwise fun i j => δ ≤ ‖u i - u j‖ := by
  have p := pow_pos inv_p_pos 2
  obtain ⟨a, mono, m, -⟩ := exists_seq_strictMono_tendsto' (half_lt_self p)
  choose c lo hi using fun k => exists_norm_btwn Cl ((half_pos p).trans (m k).1) (mono k.lt_succ_self)
  choose u e f using fun k => exists_log (((hi k).trans (m _).2).trans sq_le_inv)
  obtain ⟨δ, d, H⟩ := Metric.eventually_nhds_iff.1 ((tendsto_log_zero Cl).eventually_lt_const (half_pos p))
  refine ⟨u, fun k => f k ▸ (hi k).trans (m _).2, ⟨_, half_pos p, fun k => e k ▸ ((m k).1.trans (lo k)).le⟩, δ, d, fun i j z => ?_⟩
  wlog l : j < i generalizing i j
  · exact norm_sub_rev (u j) _ ▸ this j i z.symm (by omega)
  refine not_lt.1 fun o => (H (y := u i - u j) (by simpa)).not_gt ?_
  rw [map_sub, e, e, norm_eq_of_near (y := c i) (by simpa using (hi j).trans ((mono.monotone l).trans_lt (lo i)))]; exact (m i).1.trans (lo i)

namespace Sections
variable [NeZero n] {σ : Scale} {H Δ A ι : Type} [Group H] [TopologicalSpace H] [Group Δ] {toH : Δ →* H} {mat : Δ →* GL (Fin n) ℚ_[ℓ]} (𝒮 : Sections σ A toH mat)
  {K : Lin} [Tensor K] [ValuedField K] [AdicField σ K] (T : Test K ι A) (g : ι → H) (b : ι → GL (Fin n) ℚ_[ℓ]) {r : ι → ℝ} {s ρ : ℝ}

theorem leafRank_translate (h : GL (Fin n) ℚ_[ℓ]) : 𝒮.leafRank (z.translate h) T g b r = 𝒮.leafRank z T g (h * b ·) r := by
  simp only [leafRank, Units.val_mul, Shtuka.translate_mul]

variable [Finite ι] (pos : ∀ l, 0 < r l)
include pos

theorem eventually_leafRank (m : z ∈ offGraphs n) (h : s < 𝒮.leafRank z T g b r) : ∀ᶠ y in near z, y ∈ offGraphs n ∧ s < 𝒮.leafRank y T g b r := by
  obtain ⟨C, R, S, p⟩ := ((eventually_all.2 fun l => 𝒮.readable_near m (b l) (pos l)).and
    ((eventually_all.2 fun l => eventually_shift_near (translate_mem m (b l)) (pos l)).and (eventually_ge_atTop 0))).exists
  obtain ⟨Y, i, t⟩ := exists_tame m
  exact .and (mem_of_superset i fun _ => t.log_ne) (eventually_lt_rank (g' := fun _ => g) (fun l => mem_of_near (R l)) (eventually_all.2 R)
    (fun V v D => eventually_all.2 fun l => ((tendsto_translate _).eventually (S l D)).mono fun _ k => k.covers v) p h)

omit [NeZero n] in
theorem exists_direction [NeZero n] (h : ∀ᶠ B in deep n, ∃ α ≠ 0, s < 𝒮.graphRank T g b r B α) : ∃ α ≠ 0, ‖α‖ ≤ 1 ∧ ∀ᶠ B in deep n, s < 𝒮.graphRank T g b r B α := by
  have big (l) : ∀ᶠ B in deep n, 1 ≤ r l / ‖(B * b l).1.det‖ := by
    have p := norm_pos_iff.2 (b l).det_ne_zero
    filter_upwards [(tendsto_comap : Tendsto _ (deep n) _).eventually_le_const (div_pos (pos l) p)] with B o
    rwa [one_le_div (norm_pos_iff.2 (B * b l).det_ne_zero), Units.val_mul, Matrix.det_mul, norm_mul, ← le_div_iff₀ p]
  obtain ⟨D, m, H⟩ := (h.and (eventually_all.2 big)).exists_mem
  have : SecondCountableTopology (Matrix (Fin n) (Fin n) ℚ_[ℓ]) := inferInstanceAs (SecondCountableTopology (_ → _))
  have := (MulOpposite.opHomeomorph (M := Matrix (Fin n) (Fin n) ℚ_[ℓ])).symm.secondCountableTopology
  have := Module.punctured_nhds_neBot ℚ_[ℓ] (Fin n → ℚ_[ℓ]) 0
  have : SecondCountableTopology (GL (Fin n) ℚ_[ℓ]) := Units.isInducing_embedProduct.secondCountableTopology
  obtain ⟨t, l, c, cov⟩ := TopologicalSpace.countable_cover_nhdsWithin (s := D) (f := fun B => {E | ∀ l, (B * b l)⁻¹ * (E * b l) ∈ Local.integral n})
    fun B _ => nhdsWithin_le_nhds (eventually_all.2 fun l => (isOpen_integral.preimage (by fun_prop : Continuous fun E => (B * b l)⁻¹ * (E * b l))).mem_nhds (by simp))
  obtain ⟨α, I, a, z⟩ := (dense_biInter_of_isOpen (fun B i => 𝒮.isOpen_farRank T T.mark g (B := (B * b ·)) (H B (l i)).2 s) c
    fun B i => let ⟨_, z, k⟩ := (H B (l i)).1; 𝒮.dense_farRank T T.mark g (H B (l i)).2 z k).exists_mem_open (Metric.isOpen_ball.inter isOpen_compl_singleton)
    (Filter.nonempty_of_mem (inter_mem (nhdsWithin_le_nhds (Metric.ball_mem_nhds (0 : Fin n → ℚ_[ℓ]) one_pos)) (self_mem_nhdsWithin (s := {0}ᶜ))))
  refine ⟨α, z, (mem_ball_zero_iff.1 a).le, mem_of_superset m fun E i => ?_⟩
  obtain ⟨B, i, k⟩ := mem_iUnion₂.1 (cov i)
  have this (l) : ‖(E * b l).1.det‖ = ‖(B * b l).1.det‖ := by
    rw [← mul_inv_cancel_left (B * b l) (E * b l), Units.val_mul, Matrix.det_mul, norm_mul, norm_det_integral (k l), mul_one]
  simpa only [mem_ofPred, graphRank, this, 𝒮.farRank_congr T T.mark g k] using (mem_iInter₂.1 I B i).2

theorem continuation (upper : ∀ᶠ B in deep n, ∀ α ≠ 0, 𝒮.graphRank T g b r B α ≤ ρ) (lower : ∀ s < ρ, ∀ᶠ B in deep n, ∃ α ≠ 0, s < 𝒮.graphRank T g b r B α)
    (p : 0 ≤ ρ) : ∀ z ∈ offGraphs n, 𝒮.leafRank z T g b r ≤ ρ ∧ ∀ s < ρ, ∃ᶠ y in near z, y ∈ offGraphs n ∧ s < 𝒮.leafRank y T g b r := by
  obtain ⟨Q, sq⟩ := 𝒮.exists_rank_sq T
  have tr (B h y) : 𝒮.leafRank (linePt 0 B h y) T g b r = 𝒮.leafRank (linePt 0 B 1 y) T g (h * b ·) r := by rw [← leafRank_translate, translate_linePt, one_mul]
  have gr (B h) : 𝒮.graphRank T g (h * b ·) r B = 𝒮.graphRank T g b r (B * h) := by ext; simp only [graphRank, mul_assoc]
  refine Kummer.continuation (K := K) (o := 0) (fun _ _ => rank_mem ..) (fun z m s => 𝒮.eventually_leafRank T g b pos m)
    (.of_forall fun a => ⟨𝒮.isRank T g b pos a fun _ _ => rfl, 𝒮.isRank Q g b pos a fun z m => ?_⟩) p (fun h z m ⟨α, π, e⟩ => ?_) fun s l => ?_
  · obtain ⟨C, R⟩ := (eventually_all.2 fun l => 𝒮.readable_near m (b l) (pos l)).exists
    exact sq _ _ C fun l => mem_of_near (R l)
  · obtain ⟨B, k, y, rfl⟩ := exists_eq_linePt 0 m e
    rw [tr]
    refine (𝒮.line_rank T g _ pos (Y := {y}) ⟨⟨_, y.norm_lt_one, by simp⟩, _, norm_pos_iff.2 (linePt_mem.1 m), by simp⟩).1 ?_ y rfl
    filter_upwards [(tendsto_deep 0 B k).eventually upper] with u h
    rw [gr]; exact h _ (Adapted.ne (B := B) (o := 0) ⟨⟨1, one_mem _, (mul_one B).symm⟩, 1, by simp⟩)
  obtain ⟨α, z, a, h⟩ := 𝒮.exists_direction T g b pos (lower s l)
  obtain ⟨u, sm, ⟨c, c0, lg⟩, δ, d, sep⟩ := exists_spread
  refine ⟨α, z, u, fun k i => (apply_le _ (by simpa using (norm_le_pi_norm α i).trans a)).trans_lt (sm k), fun β o => ?_⟩
  obtain ⟨B, k, t, col, E⟩ := exists_linePt 0 o
  have : ∀ᶠ j in atTop, s < 𝒮.leafRank (linePt 0 B 1 (u j + t • unity)) T g (k * b ·) r := by
    by_contra N
    obtain ⟨φ, mono, N⟩ := extraction_of_frequently_atTop (not_eventually.1 N)
    refine ((𝒮.line_rank T g _ pos (Y := range (u · + t • unity)) ⟨⟨_, max_lt inv_p_lt (t • unity : Roots Cl).norm_lt_one, forall_mem_range.2 fun j => ?_⟩,
      c, c0, by simpa⟩).2 ?_ (fun j => u (φ j) + t • unity) (fun _ => ⟨_, rfl⟩) δ d fun i j z => by simpa using sep (mono.injective.ne z)).elim N
    · rw [norm_up]; exact add_le (le_max_of_le_left (by simpa using (apply_le_iff le_rfl).1 ((sm j).trans sq_le_inv).le)) (le_max_right ..)
    · simpa only [gr, col] using ((tendsto_deep 0 B k).eventually h).frequently
  filter_upwards [this] with j h y e
  rw [E _ y e, tr]; exact ⟨linePt_mem.2 (by simpa using c0.trans_le (lg j)), h.le⟩

end Sections
end SteinbergForms.Local
