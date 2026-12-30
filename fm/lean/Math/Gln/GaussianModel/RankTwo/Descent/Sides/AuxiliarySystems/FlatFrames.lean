import Gln.GaussianModel.RankTwo.Descent.Sides.AuxiliarySystems.Basic
import Gln.GaussianModel.RankTwo.Descent.Frames.EmbeddingLemmaBox
import Gln.GaussianModel.RankTwo.Points.Balance.Frames.NarrowBases
import Gln.GaussianModel.RankTwo.GenericSurface.Bases.Main

noncomputable section
namespace RankTwoForms.Points.Pads
open GaussianFoundations GaussianFoundations.Galois Maass Filter Topology ValuedField Descent Set
variable {Ω K : Lin} [Tensor Ω] [Complete Ω] [Tensor K] [ValuedField K] {S : GenericSurface Ω} {f : SitedFieldEmbedding S.const.lin K} (Q : Quadrics S f) {a b z R ε η Λ : ℝ} {X Y : Sys Ω}

omit [Complete Ω] in
theorem box_over : Descent.IsBox S a η X → X.Over S.const ⊤ | ⟨_, b, e⟩ => e ▸ .prod fun i _ => b.over i

omit [Complete Ω] in
theorem box_mono (h : Descent.IsBox S a η X) (l : η ≤ ε) : Descent.IsBox S a ε X := h.imp fun _ h => ⟨h.1.mono l l, h.2⟩

theorem box_mul (e : η ∈ Icc 0 1) : Descent.IsBox S a (η / 4) X → Descent.IsBox S b (η / 4) Y → Descent.IsBox S (a + b) η (X * Y) := by
  rintro ⟨A, x, rfl⟩ ⟨B, y, rfl⟩
  have l : η / 4 ≤ 1 := by linarith [e.2]
  exact ⟨A * B, .mono ⟨fun i => (x.over i).mul (y.over i), fun i => (x.same i).mul (y.same i) (x.over i) (y.over i) l,
    fun {i _} n => by simpa using (x.other n).mul (y.other n) (x.over i) (y.over i) l⟩ (by linarith) (by linarith [e.1]), Finset.prod_mul_distrib⟩

theorem eventually_fst_le (e : 0 < ε) : ∀ᶠ p in late, p.1 ≤ ε := (tendsto_fst_nhdsGT_zero.mono_right nhdsWithin_le_nhds).eventually_le_const e

theorem eventually_skew_mirror_admissible (e : 0 < ε) : ∀ᶠ p in late, GenericSurface.AreSmallAndSkew ε (skew p.1 p.2) (skew p.1 p.2).mirror := by
  filter_upwards [eventually_pos_and_pos, eventually_fst_le e, tendsto_snd_eventualFilter_atTop.inv_tendsto_atTop.eventually_le_const e] with p ⟨d, r⟩ h k i
  have : p.1 / p.2 ≤ ε * p.1 := by rw [div_eq_inv_mul]; gcongr; exact k
  fin_cases i <;> simp [d, r, h, this]

variable (S)

theorem eventually_exists_isBox_prod_blocksOf (p : 0 < a) (e : 0 < η) : ∀ᶠ p in late, ∃ b ∈ Icc 0 a, Descent.IsBox S b η (S.prod (blocksOf p a a)) := by
  obtain ⟨θ, h, t⟩ := ((S.eventually_isBox e (half_pos p) a).and self_mem_nhdsWithin).exists
  filter_upwards [eventually_pos_and_pos, eventually_fst_le (half_pos p), eventually_skew_mirror_admissible t] with q ⟨d, r⟩ l k
  have m := floor_mul_mem d p.le
  have e (i) : (![skew q.1 q.2, (skew q.1 q.2).mirror] i).scale i = q.1 := by fin_cases i <;> simp [d]
  have := h _ _ k fun _ => ⌊a / q.1⌋₊
  simp only [e] at this
  exact ⟨_, ⟨by positivity, m.2⟩, _, this fun _ => ⟨by linarith [m.1], m.2⟩, by simp [blocksOf, blocks]⟩

theorem exists_hull_le (r : 0 < R) (p : 0 < z) (l : 0 ≤ Λ) (e : 0 < ε) : ∃ η > 0, ∀ a ∈ Icc 0 R, ∀ X s, Descent.IsBox S a η X → (∀ i, Member.degree s i ≤ η) →
    S.hull (X * S.prod s) (fun _ => z) Λ ≤ (z + a) ^ 2 + ε := by
  obtain ⟨η, e0, h⟩ := exists_hull_box (ε := ε / R ^ 2) (c := z / R) (Λ := Λ / R ^ 2) (by positivity) (by positivity) (by positivity)
  refine ⟨min (η * R) η, by positivity, ?_⟩
  rintro a m _ s ⟨B, b, rfl⟩ d
  have := (abs_le.1 (h S.variety r (fun _ => m) (b.mono (min_le_left ..) (min_le_right ..)) (S.over_prod s)
    fun i => (S.tilt_prod s i r.le).trans ((d i).trans (min_le_left ..)))).2
  grw [min_le_left] at this
  simpa [r.ne', add_comm ε] using this

variable {S}

theorem exists_frames (r : 0 < R) (l : 0 ≤ Λ) (e : 0 < ε) : ∃ η > 0, ∀ᶠ p in late, ∀ t : Finset (Sys Ω), ∃ Y κ B, Y.Over S.const ⊤ ∧ 0 < κ ∧ Q.IsFlat (Y, κ) B p R ε ∧
    ∀ X ∈ t, ∀ a ∈ Icc 0 R, Descent.IsBox S a η X → ∀ M, Q.IsLattice Q.w (sysOver S f X) M → (M * B).hull Q.w (Λ * κ) ≤ X.rank * Y.rank * ((a ^ 2 + ε) * κ) := by
  classical
  obtain ⟨ξ, x0, small⟩ := Degree.exists_small (fun ξ => ξ + 2 * R * ξ + (ξ ^ 2 + ξ * Λ)) (b := ε) (by simpa)
  obtain ⟨η, e0, box⟩ := exists_hull_le S r x0 l x0
  obtain ⟨η', e1, bal⟩ := Q.balanced R (lt_min x0 (half_pos e0))
  obtain ⟨ε', ⟨σ, s0, h⟩, -, e2⟩ := ((S.hasBases.completes e1).and (Ioc_mem_nhdsGT x0)).exists
  obtain ⟨z, h, -, z1⟩ := (h.and (Ioc_mem_nhdsGT x0)).exists
  obtain ⟨θ, h, t0⟩ := (h.and self_mem_nhdsWithin).exists
  refine ⟨η, e0, ?_⟩
  have bal := (eventually_iff_nhdsGT_zero_atTop (P := fun p => ∃ n : ℕ, n * p.1 ≤ _ ∧ ∀ O κ, S.Completes (skew p.1 p.2) (skew p.1 p.2).mirror σ η' O κ →
    ∃ M, Q.IsLattice Q.w (sysOver S f (O * S.prod (blocks p.1 p.2 n n))) M ∧ ∀ j k : ℕ, j * p.1 ≤ R → k * p.1 ≤ R →
      letI X := (M * Q.plain (blocks p.1 p.2 j k)).map red
      X.deficit Q.w (κ * (j * p.1) * (k * p.1)) ≤ min ξ (η / 2) * κ * Q.w X.rank)).2 (bal σ s0)
  filter_upwards [bal, eventually_pos_and_pos, eventually_skew_mirror_admissible t0, eventually_fst_le x0, tendsto_snd_eventualFilter_atTop.eventually_ge_atTop 1] with p ⟨n, deg, bal⟩ ⟨d0, r0⟩ lt d1 r1 t
  obtain ⟨O, κ, base, c⟩ := h _ _ lt (t.image (· * S.prod (blocks p.1 p.2 n n)))
  obtain ⟨B, lat, flat⟩ := bal O κ c
  have o := c.over.mul (S.over_prod (blocks p.1 p.2 n n))
  have k0 := c.pos
  have y0 := o.pos
  refine ⟨_, κ, B, o, k0, ⟨lat, fun a ⟨a0, a1⟩ b ⟨b0, b1⟩ => ?_⟩, fun X mem a m b M k => ?_⟩
  · have ⟨a2, a3⟩ := floor_mul_mem d0 a0
    have ⟨b2, b3⟩ := floor_mul_mem d0 b0
    have v0 := (S.over_prod (blocksOf p a b)).pos
    have h := flat _ _ (a3.trans a1) (b3.trans b1)
    rw [← blocksOf, Samp.map_mul, Samp.deficit, (lat.fibreRank.mul (Q.hasRank_blockFibre ..)).mean_eq, rank_sysOver, show Q.w.mass = 1 by simp] at h
    rw [Quadrics.Full, Q.above_univ, Samp.deficit, (lat.fibreRank.mul (Q.hasRank_blockFibre ..)).mean_eq, rank_sysOver, show Q.w.mass = 1 by simp]
    grw [Samp.hull_mono _ _ (show _ ≤ κ * (a * b) by grw [a3, b3, mul_assoc]), min_le_left] at h
    have : a * b ≤ ⌊a / p.1⌋₊ * p.1 * (⌊b / p.1⌋₊ * p.1) + 2 * R * ξ := by
      linear_combination b * a2 + ⌊a / p.1⌋₊ * p.1 * b2 + p.1 * (b1 + a3 + a1) + 2 * R * d1
    linear_combination h + κ * (O * S.prod (blocks p.1 p.2 n n)).rank * (S.prod (blocksOf p a b)).rank * (this + small.le + (by positivity : 0 ≤ ξ ^ 2 + ξ * Λ))
  · have x := box_over b
    have := x.pos
    have up := base.upper (a := fun _ => ξ) (Finset.mem_image_of_mem _ mem) (x.mul (S.over_prod _)) (fun _ => z1) l
    have box := box a m X (blocks p.1 p.2 n n) b fun i => by
      have := div_le_self (a := n * p.1) (by positivity) r1
      rw [degree_blocks d0 r0]; fin_cases i <;> dsimp <;> linarith [min_le_right ξ (η / 2)]
    have k := k.mul lat
    rw [← sysOver_mul] at k
    rw [k.hull_sysOver Q.generic (x.mul o), Sys.rank_mul, mul_left_comm X]
    refine mul_le_mul_of_nonneg_left ((div_le_iff₀ k0).1 (up.trans ?_)) (by positivity)
    change S.hull .. + _ ≤ _
    linear_combination box + small.le + Λ * e2 + 2 * ξ * m.2

end RankTwoForms.Points.Pads
