import Gln.GaussianModel.RankTwo.FatPointMass.FatDiagonals.HeightBound
import Gln.GaussianModel.RankTwo.FatPointMass.FatDiagonals.Colength

set_option maxHeartbeats 1000000
noncomputable section
namespace RankTwoForms.Diagonals
open GaussianFoundations GaussianFoundations.Galois Maass Lin.Sub Tails Filter Topology Submod

variable {K : Ground} {O : Origin K} {B : Ball} {u : ℕ → ℕ} {F : ℕ → Sys (Fun K.k)} {C h ε : ℝ} {R : Set Site} {𝒲 : Ultrafilter (MovingFatPoint₂ O B u)}

theorem exists_kernelQuotientStep_disjoint (O : Origin K) (t : Tendsto u (hyperfilter ℕ) atTop) (m) {S : ℕ → Set Site} (c : ∀ n, (S n).Countable) :
    ∃ e : KernelQuotientStep O u m, ∀ n, Disjoint (S n) ((e.d n).T ∪ (e.d n).c.new) := by
  obtain ⟨slim, rank, -⟩ := rational_members O t {m} (d := m.size) fun i => by simpa using m.scale_le_size i
  choose d o b e using fun n => exists_basis (O.fixed_prod {m * .of (u n) (u n)}).isOver (c n)
  have top (n) : (d n).N = ⊤ := by
    obtain ⟨Y, h⟩ := Colength.exists_top O {m * .of (u n) (u n)}
    obtain ⟨g, h, -⟩ := sys_eq_iff.1 (h.trans (e n).symm)
    simpa using h.symm
  simp only [top] at b e
  simp only [Multiset.map_singleton, ← e] at slim rank
  exact ⟨⟨d, fun n => ⟨top n, b n, by simpa [(b n).rk] using rank n⟩, e, .plain_of_isBoundedRankRational slim⟩, o⟩

variable (𝒲) in
structure State (R : Set Site) (h r v : ℝ) (M : Submod O B u) (s : Multiset Member) : Prop where
  imposes : Imposes M s
  off (n) : Disjoint (M.S n) R
  pos : 0 < v
  light : ∀ᶠ T in 𝒲, Light T (M.Z T) v
  approx : Approx M 𝒲 v (h * r * v)
  root : √r ≤ h * r * v

theorem exists_stop (mass : Mass.HasColength O.G) (small : O.Small B) (top : Tendsto u (hyperfilter ℕ) atTop) (w : ↑𝒲 ≤ fatPointFilter O B u) (f : (K.scaled u).Box F 1)
    (C0 : 0 < C) (grows : Grows O B u F 0 C) : ∃ c ∈ Set.Ioc (0 : ℝ) 1, ∀ (𝓜 : Finset Member) {R : Set Site} {h ε} (r₀), R.Countable → 0 < h → ε ∈ Set.Ioc (0 : ℝ) (1 / 2) →
    ∃ r ≥ r₀, ∃ v M s, State 𝒲 R h r v M s ∧ (∃ g : Move M.S fun _ => R, ¬∀ᶠ T in 𝒲, Light T ((M.sup (M.copy g)).Z T) (c * v)) ∧
      ∀ m ∈ 𝓜, ∃ e : KernelQuotientStep O u (m * .of r r), (∀ n, Disjoint (M.S n) ((e.d n).T ∪ (e.d n).c.new)) ∧ ¬∀ᶠ T in 𝒲, Light T ((M.sup (e.part B)).Z T) ((1 - ε) * v) := by
  obtain ⟨a, mass⟩ := le_mass O mass
  obtain ⟨c, c0, c1, ca⟩ : ∃ c : ℝ, 0 < c ∧ c ≤ 1 / 2 ∧ 2 ^ a * c = 1 / 2 :=
    ⟨1 / 2 / 2 ^ a, by positivity, div_le_self (by simp) (one_le_pow₀ one_le_two), by field_simp⟩
  refine ⟨c, ⟨c0, by linarith⟩, fun 𝓜 R h ε r₁ cR h0 ⟨ε0, ε1⟩ => ?_⟩
  obtain ⟨H, zero⟩ := exists_approx_zero w small
  obtain ⟨D, D1, bound⟩ : ∃ D : ℝ, 1 ≤ D ∧ ∀ m ∈ 𝓜, Lattices.size m.g ≤ D ∧ ∀ i, (m.scale i)⁻¹ ≤ D ∧ m.scale i ≤ D :=
    Eventually.exists (f := atTop) (by simp only [eventually_and, eventually_all_finset, eventually_all, eventually_ge_atTop, implies_true, and_self])
  obtain ⟨r₀, one, large, l₁, l₂⟩ : ∃ r : ℝ, 1 ≤ r ∧ r₁ ≤ r ∧ H / (2 * h) ≤ r ∧ 1 / (2 * h) ^ 2 ≤ r :=
    Eventually.exists (f := atTop) (by simp only [eventually_and, eventually_ge_atTop, and_self])
  obtain ⟨q, q1, hq⟩ : ∃ q : ℝ, 1 ≤ q ∧ (12 + (260 * C + 3) * (D / h + √D)) / c ^ 2 ≤ q := ⟨_, le_max_left .., le_max_right ..⟩
  rw [div_le_iff₀ (by positivity)] at hq
  have twelve : 12 ≤ q * c ^ 2 := (le_add_of_nonneg_right (by positivity)).trans hq
  have le (i : ℕ) : r₀ ≤ r₀ * q ^ i := le_mul_of_one_le_right (by positivity) (one_le_pow₀ q1)
  by_contra! never
  have climb (i : ℕ) : ∃ (v M s : _) (k : ℕ), State 𝒲 R h (r₀ * q ^ i) v M s ∧ 0 < k ∧ s.card ≤ i * k ∧ k ^ a * v ≤ 2 * (1 - ε) ^ i ∧
      ∀ m' ∈ s, ∃ m ∈ 𝓜, ∃ j < i, m * .of (r₀ * q ^ j) (r₀ * q ^ j) = m' := by
    induction i with
    | zero =>
      refine ⟨2, .zero O B u, 0, 1, ⟨.zero, by simp, two_pos, ((fatPointFilter_line .one).filter_mono w).mono fun T x => (x.good.gen 1 one_pos).mono fun n g => ?_,
        by simpa using zero.rescale (c := 1) (H' := h * r₀ * 2) (by simp) (by field_simp at l₁; linarith),
        Real.sqrt_le_iff.2 ⟨by positivity, by field_simp at l₂ ⊢; linarith⟩⟩, by simp⟩
      simpa [two_mul] using (Pt.Gen.bounds (p := T.pt n) (N := ⊤) (A := ⊥) g (Class.top _) le_rfl).1
    | succ i ih =>
      obtain ⟨v, M, s, k, st, k0, card, value, mem⟩ := ih
      rw [pow_succ, ← mul_assoc]
      have r1 := one.trans (le i)
      specialize never _ (large.trans (le i)) v M s st
      have old (m') (i' : m' ∈ s) := (mem m' i').imp fun _ => And.imp_right (Exists.imp fun _ => And.imp_left (Nat.lt_succ_of_lt))
      generalize def' : r₀ * q ^ i = r at *
      have v0 := st.pos
      have next {N t b} (imposes : Imposes N t) (off : ∀ n, Disjoint (N.S n) R) (lo : c ≤ b) (hi : b ≤ 1) (light : ∀ᶠ T in 𝒲, Light T (N.Z T) (b * v)) {H}
          (approx : Approx N 𝒲 v H) (l : H ≤ q * c ^ 2 * (h * r * v)) : State 𝒲 R h (r * q) (b * v) N t := by
        have b0 := c0.trans_le lo
        refine ⟨imposes, off, by positivity, light, approx.rescale ⟨b0, hi⟩ (by grw [l, lo]; linarith), ?_⟩
        grw [Real.sqrt_mul (by positivity), st.root, ← lo, show √q ≤ q * c from Real.sqrt_le_iff.2 ⟨by positivity, by nlinarith⟩]
        linarith
      obtain ⟨g⟩ := M.exists_move fun _ => cR
      by_cases two : ∀ᶠ T in 𝒲, Light T ((M.sup (M.copy g)).Z T) (c * v)
      · refine ⟨_, _, _, 2 * k, next (st.imposes.sup (st.imposes.copy g) fun n => (g.off n).mono_left Set.subset_union_left)
          (fun n => Set.disjoint_union_left.2 ⟨st.off n, ((g.off n).mono_left Set.subset_union_right).symm⟩) le_rfl (by linarith) two (st.approx.double w g)
          (by gcongr; linarith), by positivity, by rw [Multiset.card_add]; nlinarith, ?_, by simpa only [Multiset.mem_add, or_self] using old⟩
        rw [Nat.cast_mul, mul_pow, mul_mul_mul_comm, Nat.cast_two, ca, pow_succ]
        nlinarith [pow_nonneg (by linarith : 0 ≤ 1 - ε) i]
      obtain ⟨m, i', loses⟩ := never ⟨g, by simpa using two⟩
      obtain ⟨e, o⟩ := exists_kernelQuotientStep_disjoint O top (m * .of r r) fun n => (M.countable n).union cR
      have off (n) := (o n).mono_left Set.subset_union_left
      have scale (j) : (m * .of r r).scale j ≤ D * r := by rw [Member.mul_scale, Member.scale_diag (by positivity)]; gcongr; exact ((bound m i').2 j).2
      obtain ⟨slim, -, deg⟩ := rational_members O top {m * .of r r} (d := D * r) fun j => Member.degree_singleton.trans_le (scale j)
      simp only [Multiset.map_singleton, ← e.eq] at slim deg
      refine ⟨_, _, _, k, next (st.imposes.sup (e.imposes B) (by simpa only [e.part_S] using off)) (fun n => by rw [sup_S, e.part_S]; sites [st.off n, o n])
        (by linarith) (by linarith) (loses e off) (st.approx.impose w grows f C0 v0 st.light e off (one_le_mul_of_one_le_of_one_le D1 r1) scale ⟨slim.1, deg⟩) ?_,
        k0, by simp; nlinarith, by rw [pow_succ]; nlinarith, fun m' h => (Multiset.mem_add.1 h).elim (old m') fun h => ⟨m, i', i, by simp, by simp_all⟩⟩
      grw [← hq, Real.sqrt_mul (by positivity), st.root]
      exact le_of_eq (by field_simp)
  obtain ⟨L, fast⟩ := exists_pow_lt_of_lt_one c0 (sub_lt_self 1 ε0)
  obtain ⟨j, slow⟩ := pow_unbounded_of_one_lt (2 * q ^ L) one_lt_two
  obtain ⟨k₀, mass⟩ := eventually_atTop.1 (mass B small j)
  obtain ⟨l, l₁, l₂, l₃, l₄⟩ : ∃ l : ℕ, k₀ ≤ 2 ^ l ∧ D * r₀ ≤ 2 ^ l ∧ (1 / 2 : ℝ) ^ l < 1 / 2 ∧ L * (l ^ 1 / 2 ^ l : ℝ) ≤ 1 :=
    (((tendsto_pow_atTop_atTop_of_one_lt one_lt_two).eventually_ge_atTop _).and <| ((tendsto_pow_atTop_atTop_of_one_lt one_lt_two).eventually_ge_atTop _).and <|
      ((tendsto_pow_atTop_nhds_zero_of_lt_one one_half_pos.le one_half_lt_one).eventually_lt_const one_half_pos).and <|
      ((tendsto_pow_const_div_const_pow_of_one_lt 1 one_lt_two).const_mul _).eventually_le_const (by simp)).exists
  obtain ⟨v, M, s, k, st, k0, card, value, mem⟩ := climb (L * l)
  obtain ⟨Y, y, above⟩ := st.imposes.mass
  have big : (2 : ℝ) ^ l ≤ (2 ^ l * k : ℕ) := mod_cast Nat.le_mul_of_pos_right _ k0
  have Dk := ((le_mul_of_one_le_right (by positivity) one).trans l₂).trans big
  specialize mass (2 ^ l * k) (l₁.trans (mod_cast big)) u top s (card.trans (Nat.mul_le_mul_right _ (by field_simp at l₄; exact mod_cast l₄))) fun m' i' => by
    obtain ⟨m, i, n, lt, rfl⟩ := mem m' i'
    refine ⟨by simpa using (bound m i).1.trans Dk, fun x => ?_⟩
    have ⟨lo, hi⟩ := (bound m i).2 x
    rw [Member.mul_scale, Member.scale_diag (by positivity)]
    refine ⟨(inv_le_of_inv_le₀ (m.pos x) (lo.trans Dk)).trans (le_mul_of_one_le_right (m.pos x).le (one.trans (le n))), ?_⟩
    grw [hi, lt, ← big, pow_right_comm 2, ← slow, mul_pow, ← l₂, pow_mul, mul_assoc]
  obtain ⟨T, light, mass, above, off⟩ := (st.light.and (w (mass.and (above.and (fatPointFilter_off M.countable))))).exists
  obtain ⟨n, light, mass⟩ := (Eventually.and light mass).exists
  have pos : 0 < exc ⊤ (Y n) := by simpa [← (y n).2.2] using (O.fixed_prod (s.map (· * .of (u n) (u n)))).isOver.pos
  have above := (above n ((T.pt n).value ⊤ ⊥) (by have : Disjoint (T.pt n).sites _ := off n; apart)).trans (mul_le_mul_of_nonneg_left light pos.le)
  rw [← sup_assoc, sup_of_le_right (value_mono (Class.bot _) (y n).2.1 bot_le)] at above
  have bad : (T.pt n).mass * (1 - rk (Y n)) / _ ≤ _ := (mass _ (On.compl (y n).1 (off n)) (y n).2.2).trans above
  have := (T.pt n).mass_pos; have : 0 ≤ 1 - ε := by linarith
  rw [show 1 - rk (Y n) = exc ⊤ (Y n) by simp [exc]] at bad
  field_simp at bad
  push_cast at bad
  grw [mul_pow, mul_assoc, value, pow_mul, fast.le, pow_right_comm, mul_left_comm, ← mul_pow, ca] at bad
  linarith

end RankTwoForms.Diagonals
