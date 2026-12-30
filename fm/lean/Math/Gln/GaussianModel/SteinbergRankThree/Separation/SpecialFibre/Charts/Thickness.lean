import Gln.GaussianModel.SteinbergRankThree.Separation.SpecialFibre.Charts.ThickPointCollisions
import Gln.GaussianModel.SteinbergRankThree.Separation.SpecialFibre.Charts.BlockBezout
import Gln.GaussianModel.SteinbergRankThree.Separation.SpecialFibre.Charts.Carriers
import Gln.GaussianModel.SteinbergRankThree.Separation.SpecialFibre.Charts.GaugeFactors

namespace SteinbergRankThree.Separation.Coords.BezoutWitnessCost
open GaussianFoundations GaussianFoundations.Galois Maass Finset Lin.Sub Filter Topology RankTwoForms RankTwoForms.ValuedField
open scoped Pointwise

variable [Datum] {K : Lin} [Tensor K] {ι J : Type} [Fintype ι] {𝒞 : Coords K} (𝒮 : 𝒞.BezoutWitnessCost ι)

theorem exists_simple_thick [Fintype J] {δ : ℝ} (p : 0 < δ) : ∃ ρ > 0, ∀ {P : Val K} {y c κ k M} {Γ : 𝒞.Gauge ι J} {n} {t v : Fin (n + 1) → Addr} {N : Type} [Finite N]
    {u : N → ι → Addr} {G : N → N → Prop} (T : J → Finset Addr) (Y : N → Fin (n + 1) → P.L.Res.Sub (J × Unit)), Γ.EvenOn y (ρ / 3) t v → 0 < M → 0 < k → 0 ≤ κ →
      ∑ j, 𝒮.k (Γ.letter j).coord (ρ / 3) ≤ k → (∀ j, #(T j) ≤ M * Real.exp (Γ.letter j).scale ∧ M * (Γ.letter j).degree ≤ κ) →
      (∀ j, ∀ w ∈ c, w * (Γ.letter j).isogeny.1.1 ∈ ↑(T j) + (𝒮.V (Γ.letter j).coord (ρ / 3) + 𝒞.periods (Γ.letter j).coord)) →
      let A i j p w := P.red ((Γ.letter j).val y (u i · + t p) w)
      (∀ i, (∃ i', G i i' ∨ G i' i) → ∀ j, ∑ f ∈ T j, (∑ p, dist (A i j p (v p)) (A i j p (f + v p))) / (n + 1) ≤ ρ) →
      (∀ i i', G i i' → (∑ p, exc (.pi (A i' · p (v p))) (Y i p)) / (n + 1) + δ ≤ (∑ p, exc (.pi (A i · p (v p))) (Y i p)) / (n + 1)) →
        𝒮.Simple P y c (4 * k ^ 2 / ρ * κ) 0 0 u G := by
  classical
  obtain ⟨d, d0, ρ, r0, h⟩ := exists_collide J p
  refine ⟨ρ, r0, ?_⟩
  intro P y c κ k M Γ n t v N _ u G T Y ev m0 k0 κ0 hk hM cell A near gap ε e
  obtain ⟨Q, S, U, α, cS, US, oU, oQ, rQ, fac⟩ := 𝒮.exists_factors ev
  obtain ⟨W, cW, UW, oY⟩ := Site.exists_large ((Site.eventually_subset (cS.mono US)).and (eventually_all.2 fun i => eventually_all.2 fun p => eventually_on (Y i p)))
  obtain ⟨θ, R, top, oR, rR, mix⟩ := exists_red_mix cW UW ((oQ.emb P.emb).subset fun _ m => m.2) (by simpa using rQ)
  obtain ⟨S', cS', SS, oθ⟩ := Site.exists_large ((Site.eventually_subset cS).and (eventually_on θ.graph))
  replace fac j := fac j 1 S' (by simpa) cS'
  simp only [perm_one] at fac
  have oA j w z : On U (P.emb ((Γ.letter j).val y w z)) := P.emb.on (oU ..)
  have off j w z : R.Off (P.red ((Γ.letter j).val y w z)) := oR.off_compl (On.mono (red.on (oA ..)) UW)
  have shift i j f p : (Γ.letter j).val y (u i · + f * (Γ.letter j).isogeny.1⁻¹.1 + t p) (v p) = (Γ.letter j).val y (u i · + t p) (f + v p) := by
    simp only [Letter.val, add_mul, Units.inv_mul_cancel_right]; congr 1; abel
  have kp j := (𝒮.cell (Γ.letter j).coord (ρ / 3) (by positivity)).1
  have lim : Tendsto (fun s => 2 * k * M / ρ * s) atTop atTop := tendsto_id.const_mul_atTop (by positivity)
  obtain ⟨m₀, large⟩ := eventually_atTop.1 (h ε e)
  filter_upwards [lim.eventually_ge_atTop m₀, lim.eventually_ge_atTop 2⁻¹, eventually_gt_atTop 0,
    eventually_all.2 fun j => eventually_ge_atTop (#(T j) / (k * M))] with s first big s0 late
  obtain ⟨m, lo, hi⟩ : ∃ m : ℕ, 2 * k * M / ρ * s ≤ m ∧ m ≤ 2 * (2 * k * M / ρ * s) := ⟨_, Nat.le_ceil _, Nat.ceil_le_two_mul big⟩
  replace h := @large m (mod_cast first.trans lo)
  clear large
  obtain ⟨g, ⟨-, -, dj⟩, -⟩ := exists_copies (J × Fin m) Set.countable_empty cS' cS' (by simp)
  let r j := ⌊s * 𝒮.k (Γ.letter j).coord (ρ / 3) / Real.exp (Γ.letter j).scale⌋₊
  let X i j f := Q.mix fun p => (Γ.letter j).val y (u i · + t p) (f + v p)
  obtain ⟨F, f⟩ : ∃ F : Finset J, ∀ j, j ∈ F ↔ d ≤ α j - 2 * (ρ / 3) := ⟨univ.filter fun j => d ≤ α j - 2 * (ρ / 3), by simp⟩
  have car := Carries.prod (F := F) (fun j i => (fac j).carries (u := u) (c := c) (t := s) (r := r j)
    (O := fun i => (T j).sup fun f => atLeast univ (fun a => perm (g (j, a)) (X i j f)) (m - r j)) (by positivity) (by linarith [(f j).1 i]) (g ⟨j, ·⟩)
    (fun a b n => dj (by simpa)) ((div_le_iff₀ (Real.exp_pos _)).1 (Nat.lt_floor_add_one _).le) fun i w l => by
      obtain ⟨f, a, z, b, e⟩ := Set.mem_add.1 (cell j w l)
      exact ⟨f * (Γ.letter j).isogeny.1⁻¹.1, by simpa [sub_mul, ← e] using b, le_sup_of_le a (by simp only [shift]; rfl)⟩)
    fun i _ j _ n => Set.disjoint_iUnion_left.2 fun _ => Set.disjoint_iUnion_right.2 fun _ => dj (by simp [n])
  refine ⟨_, _, _, car.cover ?_ fun i w l => ⟨i, w, l, rfl, le_rfl⟩, ?_⟩
  · refine (sum_le_sum (g := fun j => 4 * k / ρ * κ * 𝒮.k (Γ.letter j).coord (ρ / 3)) fun j _ => ?_).trans ?_
    · have := kp j
      have : 0 < (Γ.letter j).degree := div_pos (Real.exp_pos _) (modulus_pos _)
      grw [hi, ← (hM j).2]; apply le_of_eq; field_simp; ring
    · grw [← mul_sum, sum_le_univ_sum_of_nonneg fun j => (kp j).le, hk]; apply le_of_eq; ring
  have key := h (G := G) (T := T) (r := r) (fun i j f => P.emb (X i j f)) 0 θ cS' top oθ (fun i j f => ?_) f dj (fun j => ?_) (fun i a j => ?_) fun i => ?_
  · simpa [P.emb.map_perm] using key
  · have a := abs_le.1 ((fac j).near (u i · + f * (Γ.letter j).isogeny.1⁻¹.1))
    have b := (fac j).isMean.on_sites (u i · + f * (Γ.letter j).isogeny.1⁻¹.1)
    simp only [shift] at a b
    rw [Emb.rk_eq]; exact ⟨P.emb.on b, by linarith [a.1], by linarith [a.2]⟩
  · have := kp j
    have a : #(T j) * (r j : ℝ) ≤ s * (k * M) := by
      grw [(hM j).1, Nat.floor_le (by positivity), (single_le_sum (fun j _ => (kp j).le) (mem_univ j)).trans hk]; apply le_of_eq; field_simp
    rw [div_mul_eq_mul_div, div_le_iff₀ r0] at lo
    linarith [(div_le_iff₀ (by positivity)).1 (late j)]
  · refine (sum_le_sum fun f _ => ?_).trans (near i a j)
    simp only [X, Q.map_mix, mix _ fun _ => oA _ _ _, zero_add]
    rw [R.excess_mix₂ (fun _ => off _ _ _) fun _ => off _ _ _, div_eq_inv_mul, mul_sum]
    exact sum_le_sum fun p _ => by grw [rR, excess_le_dist₂, dist_comm]; simp [A]
  · refine ⟨R.mix (Y i), fun i' l => ?_⟩
    simp only [X, Q.map_mix, mix _ fun _ => oA _ _ _, zero_add, ← R.mix_pi,
      R.excess_mix₂ (fun _ => Class.pi _ fun _ => off _ _ _) fun p => oR.off_compl (oY i p), rR, ← mul_sum]
    simpa [div_eq_inv_mul] using gap i i' l

theorem thick [Finite J] (a : J → 𝒞.A) (j₀ : J) : ∀ δ > 0, ∃ η > 0, ∃ C > 0, ∃ V ∈ 𝓝 (0 : Addr),
    ∀ F : Finset Addr, ∃ ε > 0, ∀ (P y c κ) (Γ : 𝒞.Gauge ι J), Γ.Even y η → 0 ≤ κ → (∀ j, (Γ.letter j).coord = a j) →
    (∀ j ≠ j₀, ∀ v ∈ c, v * (Γ.letter j).isogeny.1.1 ∈ V + 𝒞.periods (a j)) → (∀ v ∈ c, v * (Γ.letter j₀).isogeny.1.1 ∈ ↑F + (V + 𝒞.periods (a j₀))) →
    (∀ i j, (Γ.letter i).degree ≤ κ * Real.exp (Γ.letter j).scale) → (∀ i, (Γ.letter i).degree ≤ ε * κ * Real.exp (Γ.letter j₀).scale) →
      𝒮.Sep P y c (C * κ) fun u s => (∃ Y, Continuous Y ∧ ∀ u' ∈ s, Γ.result P y Y u' + δ ≤ Γ.result P y Y u) ∧ ∀ w ∈ insert u s, ∀ f ∈ F,
        mean Γ.outer (fun t => mean Γ.inner fun v =>
          dist (P.red ((Γ.letter j₀).val y (w · + t) v)) (P.red ((Γ.letter j₀).val y (w · + t) (f + v)))) ≤ ε := by
  classical
  intro δ p
  cases nonempty_fintype J
  obtain ⟨ρ, r0, h⟩ := 𝒮.exists_simple_thick (J := J) (half_pos p)
  have cell j := 𝒮.cell (a j) (ρ / 3) (by positivity)
  have k0 := sum_pos (fun j _ => (cell j).1) ⟨j₀, mem_univ _⟩
  refine ⟨ρ / 4, by positivity, 4 * (∑ j, 𝒮.k (a j) (ρ / 3)) ^ 2 / ρ, by positivity, _, iInter_mem.2 fun j => (cell j).2.1.mem_nhds (cell j).2.2, fun F => ?_⟩
  obtain ⟨ε, e, small⟩ := exists_pos_mul_lt (lt_min one_pos (half_pos r0)) (#F : ℝ)
  rw [lt_min_iff] at small
  refine ⟨ε, e, fun P y c κ Γ ev κ0 co thin tiles cost cost₀ => .of_simple fun n u G g => ?_⟩
  have test i : ∃ Y, Continuous Y ∧ ∀ j, G i j → Γ.result P y Y (u j) + δ ≤ Γ.result P y Y (u i) := by
    by_cases k : ∃ j, G i j
    · obtain ⟨s, ⟨⟨Y, c, y⟩, -⟩, m⟩ := g i k; exact ⟨Y, c, fun j l => y _ (m j l)⟩
    · exact ⟨fun _ => ⊥, continuous_const, fun j l => (k ⟨j, l⟩).elim⟩
  choose Y cY gap using test
  obtain ⟨m, t, v, ev, s⟩ := ev.exists_sample (η' := ρ / 3) (I := Fin n × Fin n ⊕ Fin n × F) (by linarith) (lt_min e (div_pos p four_pos))
    (Sum.elim (fun i t v => exc (.pi fun j => P.red ((Γ.letter j).val y (u i.2 · + t) v)) (Y i.1 v))
      fun i t v => dist (P.red ((Γ.letter j₀).val y (u i.1 · + t) v)) (P.red ((Γ.letter j₀).val y (u i.1 · + t) (i.2 + v))))
    (by rintro (⟨i, _⟩ | ⟨i, _⟩) <;> have := cY i <;> simp only [Sum.elim_inl, Sum.elim_inr] <;> fun_prop)
  simp only [le_min_iff, abs_le] at s
  have : Nonempty J := ⟨j₀⟩
  obtain ⟨b, max⟩ := Finite.exists_max fun j => (Γ.letter j).degree
  have d0 : 0 < (Γ.letter b).degree := div_pos (Real.exp_pos _) (modulus_pos _)
  have m0 := div_pos (pos_of_mul_pos_left (d0.trans_le (cost b b)) (Real.exp_nonneg _)) d0
  refine h (fun j => if j = j₀ then F else {0}) (fun i p => Y i (v p)) ev m0 k0 κ0 (by simp only [co, le_rfl]) (fun j => ⟨?_, ?_⟩) (fun j w l => ?_)
    (fun i ⟨i', k⟩ j => ?_) fun i i' l => ?_
  · rw [div_mul_eq_mul_div, le_div_iff₀ d0]
    split_ifs with k
    · grw [cost₀ b, k, ← mul_assoc, ← mul_assoc, small.1, one_mul]
    · simpa using cost b j
  · grw [max j, div_mul_cancel₀ _ d0.ne']
  · grw [co, ← Set.iInter_subset (fun j => 𝒮.V (a j) (ρ / 3)) j]
    split_ifs with k
    · exact k ▸ tiles w l
    · simpa using thin j k w l
  · split_ifs with l
    swap; simpa using r0.le
    refine (sum_le_card_nsmul _ _ (2 * ε) fun f m => ?_).trans (by rw [nsmul_eq_mul]; linarith)
    have a := (s (.inr (i, ⟨f, m⟩))).1.2
    have b := k.elim (fun k => (g i ⟨_, k⟩).choose_spec.1.2 (u i) (.inl rfl) f m)
      fun k => (g i' ⟨_, k⟩).choose_spec.1.2 (u i) (.inr ((g i' ⟨_, k⟩).choose_spec.2 _ k)) f m
    simp only [Sum.elim_inr, l] at a ⊢; linarith
  · have a := (s (.inl (i, i))).2.1
    have b := (s (.inl (i, i'))).2.2
    have c := gap i i' l
    simp only [Sum.elim_inl, Gauge.result] at a b c ⊢; linarith

end SteinbergRankThree.Separation.Coords.BezoutWitnessCost
