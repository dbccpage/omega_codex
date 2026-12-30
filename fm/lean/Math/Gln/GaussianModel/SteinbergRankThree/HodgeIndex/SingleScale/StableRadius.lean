import Gln.GaussianModel.SteinbergRankThree.HodgeIndex.SingleScale.MeanRadius

noncomputable section

namespace SteinbergRankThree.Hodge.Family
open GaussianFoundations GaussianFoundations.Galois Maass Filter Topology

variable {Ω : Lin} [Tensor Ω] {V : Variety Ω} {𝓢} (𝓕 : Family V 𝓢) {X Y M : ℕ → Sys Ω} {N A C : ℕ → Ω.Sub Unit} {a b c u R τ : ℝ}

abbrev radius (X : ℕ → Sys Ω) : ℝ → ℝ := meanRadius (𝓕.hull X)

def RadiiAdd : Prop := ∀ ⦃X Y⦄ ⦃a b : ℝ⦄, 𝓕.Over X → 𝓕.Over Y → 0 ≤ a → 0 ≤ b → a ^ 2 ≤ 𝓕.hull X (a ^ 2) → b ^ 2 ≤ 𝓕.hull Y (b ^ 2) →
  (a + b) ^ 2 ≤ 𝓕.hull (X * Y) ((a + b) ^ 2)

variable {𝓕} [Complete Ω]

theorem radius_pieces (x : 𝓕.Over fun n => sys (N n) (A n)) (m : 𝓕.Over M) (k : ∀ᶠ n in 𝓕.𝒰, V.const (C n) ∧ C n ≤ N n)
    (share : Tendsto (fun n => exc (C n) (A n) / exc (N n) (A n)) 𝓕.𝒰 (𝓝 τ)) (l : 0 ≤ R) (z : 0 ≤ u) (full : 𝓕.hull (fun n => sys (N n) (A n)) u = u)
    (h : ∀ Z, 𝓕.Over Z → u ≤ 𝓕.hull Z u → c ≤ 𝓕.radius (Z * M) R) :
    τ * 𝓕.radius ((fun n => sys (C n) (A n)) * M) R + (1 - τ) * c ≤ 𝓕.radius ((fun n => sys (N n) (A n)) * M) R := by
  have s := (hasShare_sys k share).sourced.mul m.sourced
  have q := ((sourced_sys (A := fun n => A n ⊔ C n)).2 (sourced_sys.1 x.sourced)).mul m.sourced
  refine le_trans ?_ ((((isHull_hull s).mean.mul τ).add ((isHull_hull q).mean.mul (1 - τ))).mono (x.mul m).isHull.mean l fun t _ => ?_)
  swap
  · have := ((positivePartCovers_pieces x k share).mul_right m).hull_nonneg (by simp [Fin.forall_fin_succ, s, q, (x.mul m).sourced]) (sq_nonneg t)
    simp [Fin.sum_univ_three] at this
    linarith
  obtain rfl | lt := (hasShare_sys k share).le_one.eq_or_lt
  · simp
  replace lt := sub_pos.2 lt
  have t : Tendsto (fun n => exc (N n) (A n ⊔ C n) / exc (N n) (A n)) 𝓕.𝒰 (𝓝 (1 - τ)) := (share.const_sub 1).congr' <| by
    filter_upwards [x, k] with n x k
    rw [Hulls.exc_sup_eq_sub_of_le k.2, one_sub_div (Sys.over_sys.1 x).2.2.ne']
  gcongr
  refine h _ ?_ (by nlinarith [hull_quotient x (.of_forall fun _ => le_sup_left) t z])
  filter_upwards [x, k, t.eventually_const_lt lt] with n x k p
  rw [Sys.over_sys] at x ⊢
  exact ⟨x.1, V.field.sup x.2.1 (V.le k.1), (div_pos_iff_of_pos_right x.2.2).1 p⟩

theorem add_radius_le (x : 𝓕.Over X) (m : 𝓕.Over M) (a0 : 0 ≤ a) (l : 0 ≤ R)
    (h : ∀ u ∈ Set.Icc 0 a, ∀ Z, 𝓕.Over Z → u ^ 2 ≤ 𝓕.hull Z (u ^ 2) → c + u ≤ 𝓕.radius (Z * M) R) : c + 𝓕.radius X a ≤ 𝓕.radius (X * M) R := by
  obtain ⟨p, b, late⟩ := exists_base fun _ : Unit => x
  let Y (n) := (p n).1 * X n
  have y : 𝓕.Over Y := b.over.mul x
  let C (t : ℝ) (n) := minimiser V.const ((p n).2 * 𝓕.unit n ^ 2 * t ^ 2) (Y n).source (Y n).kernel
  let K (t n) := sys (C t n) (Y n).kernel
  have best (t : ℝ) : ∀ᶠ n in 𝓕.𝒰, IsMinimiser V.const ((p n).2 * 𝓕.unit n ^ 2 * t ^ 2) (Y n).source (Y n).kernel (C t n) := by
    filter_upwards [y, b.pos] with n y z using isMinimiser y.source (by positivity) _
  have (t : ℝ) : ∃ σ, 𝓕.IsSequenceMinimiser p X (K t) (t ^ 2) σ :=
    (exists_hasShare (K := K t) (X := Y) ((best t).mono fun n h => by simpa using Sys.isSub_sys h.mem h.le (Y n).kernel)).imp fun _ h =>
      ⟨h, (best t).mono fun n h => le_of_eq (Eq.trans (by rw [excess_of_ge₂ h.le, Sys.size_sys, Sys.rank_sys]; rfl) h.eq.symm)⟩
  choose σ k using this
  have o (t) := (k t).toHasShare.over y
  have full (t) := (k t).hull_eq b (late ()) x (sq_nonneg t)
  have tangent (s t : ℝ) : 𝓕.hull X (t ^ 2) - 𝓕.hull X (s ^ 2) ≤ σ s * (t ^ 2 - s ^ 2) := by
    simp only [← (late ()).hull_eq (sq_nonneg _)]
    refine le_of_tendsto_of_tendsto ((tendsto_hullIn y b.pos (sq_nonneg t)).sub (tendsto_hullIn y b.pos (sq_nonneg s))) ((k s).share.mul_const _) ?_
    filter_upwards [best s, b.pos, y] with n h z y
    have := 𝓕.unit_pos n
    have := y.pos
    change (Y n).hull _ _ / _ - (Y n).hull _ _ / _ ≤ _ / (Y n).rank * _
    grw [Sys.hull, Sys.hull, h.tangent (Λ' := _ * t ^ 2) (by positivity), Sys.rank_sys]
    exact le_of_eq (by field)
  have sum := le_of_steps (fun t => σ t * (𝓕.radius (K t * M) R - (c + t)) + 𝓕.radius X t) σ a0 fun s t u v w => by
    have sub : ∀ᶠ n in 𝓕.𝒰, V.const (C t n) ∧ C t n ≤ C s n := by
      filter_upwards [best t, b.pos] with n h z using ⟨h.mem, minimiser_mono h.source h.source (by positivity) (by gcongr) le_rfl le_rfl⟩
    obtain ⟨τ, i⟩ := exists_hasShare (𝓕 := 𝓕) (K := K t) (X := K s) (sub.mono fun n h => Sys.isSub_sys h.1 h.2 _)
    have r := x.isHull.mean.sub_le (by simp [x.isHull.zero]) u v fun t _ => tangent s t
    rw [tendsto_nhds_unique (k t).share (i.trans (k s).toHasShare).share]
    obtain z | z := (k s).nonneg.eq_or_lt'
    · simpa [z] using r
    linear_combination r + σ s * radius_pieces (τ := τ) (o s z) m sub (by simpa [K] using i.share) l (sq_nonneg s) (full s z) (h s ⟨u, v.trans w⟩)
  have last : 0 ≤ σ a * (𝓕.radius (K a * M) R - (c + a)) := by
    obtain z | z := (k a).nonneg.eq_or_lt'
    exacts [by simp [z], mul_nonneg z.le (sub_nonneg.2 (h a ⟨a0, le_rfl⟩ _ (o a z) (full a z).ge))]
  have e : ∀ᶠ n in 𝓕.𝒰, K 0 n = Y n := Eventually.mono y fun n y => by simp [K, C, minimiser_of_le_one y.source le_rfl zero_le_one]
  have one : σ 0 = 1 := tendsto_nhds_unique_of_eventuallyEq (k 0).share (HasShare.refl y).share (e.mono fun n e => by simp only [e, Y])
  have first : 𝓕.radius (K 0 * M) R = 𝓕.radius (X * M) R := by
    rw [radius, hull_congr (Y := (fun n => (p n).1) * (X * M)) (e.mono fun n e => by simp [e, Y, mul_assoc])]
    simp only [meanRadius, b.null.mul_hull (x.mul m) (sq_nonneg _)]
  rw [one, first, show 𝓕.radius X 0 = 0 by simp] at sum
  linarith

theorem RadiiAdd.radius_mul (h : 𝓕.RadiiAdd) (x : 𝓕.Over X) (y : 𝓕.Over Y) (a0 : 0 ≤ a) (b0 : 0 ≤ b) :
    𝓕.radius X a + 𝓕.radius Y b ≤ 𝓕.radius (X * Y) (a + b) :=
  mul_comm Y X ▸ add_radius_le y x b0 (add_nonneg a0 b0) fun u ⟨u0, u1⟩ Z z f => by
    rw [add_comm _ u, mul_comm]
    refine add_radius_le x z a0 (add_nonneg a0 b0) fun v ⟨v0, v1⟩ W w g => add_comm v u ▸ ?_
    exact ((w.mul z).isHull.le_radius (add_nonneg v0 u0) (h w z v0 u0 g f)).trans ((w.mul z).isHull.radius_mono (add_nonneg v0 u0) (add_le_add v1 u1))

end SteinbergRankThree.Hodge.Family
