import Gln.GaussianModel.RankTwo.Points.Blocks.RandomSlopes
import Gln.GaussianModel.RankTwo.Points.RandomPoints.TypicalPrimes

noncomputable section
namespace RankTwoForms.Congruence.Rows.Block
open GaussianFoundations GaussianFoundations.Galois Maass Planes ValuedField Lattices Filter Topology Points Points.Blocks

variable {τ : Scale} {L : Lin} [World L] [Sheaves L] [Places L] {W : AllFields τ L} {Y : Rules W}

theorem frequently_leg {a b : ℝ} {x : Leg} {S : Set Leg} (d : Dense S) (l : a < b) (m : (x : ℝ) ∈ Set.Icc a b) :
    ∃ᶠ y : Leg in 𝓝 x, (y : ℝ) ∈ Set.Ioo a b ∧ y ∈ S :=
  have o : IsOpenMap Leg.toReal := Real.isOpenEmbedding_exp.isOpenMap.comp isOpenMap_fst
  mem_closure_iff_frequently.1 (closure_minimal (d.open_subset_closure_inter (isOpen_Ioo.preimage (by fun_prop))) isClosed_closure
    (o.preimage_closure_subset_closure_preimage ((closure_Ioo l.ne).ge m)))

theorem eventually_test {F : Far W} {ι κ : Type} [Finite ι] [Finite κ] {f : Mat ι κ} {n} {X : G → (Fin n → ℕ) → L.Sub ι} {θ c : ℝ} (h : F.Keeps bases f X)
    (x : HasLim fun z : G × _ => X z.1 z.2) (e : 0 < θ)
    (l : c < ultrafilterLimitMean F.𝒰 fun i => bases.prod ((slopes (F.p i)).pow n) fun z => rk ((X z.1 fun j => z.2 j % F.p i).map f)) :
    ∀ᶠ i in F.𝒰, c ≤ bases.prod ((slopes (F.p i)).pow n) fun z => testAt (power W (F.p i) 1) (F.v i) θ f (X z.1 fun j => z.2 j % F.p i) := by
  have (z : F.I → G × (Fin n → ℕ)) : HasLim fun i => X (z i).1 fun j => (z i).2 j % F.p i := x.comp _ fun i => ((z i).1, fun j => (z i).2 j % F.p i)
  have t (z : F.I → G × (Fin n → ℕ)) := F.limit.tendsto_test f (fun i => X (z i).1 fun j => (z i).2 j % F.p i) e
  have lim := Weight.isLimit_ultralimit F.𝒰 fun i => bases.prod ((slopes (F.p i)).pow n)
  have b := Bdd.of_mem fun z => isClosed_Icc.mem_of_tendsto (t z) (.of_forall fun _ => ⟨testAt_nonneg .., testAt_le_card ..⟩)
  exact (lim.tendsto (f := fun i z => testAt _ (F.v i) θ f (X z.1 fun j => z.2 j % F.p i)) t b).eventually_const_le
    (l.trans_le ((h _ lim).trans (Weight.mono _ (fun _ => rk_map_red_le_test _ _ e) (.rk _) b)))

omit [Sheaves L] [Places L] in
theorem hasLim_nearSum (Φ : Frame W (.N τ)) {k} (σ : Fin k → _) (l s N n) : HasLim fun z : G × _ => nearSum Y Φ σ l s N n z.1 z.2 := by
  have (P : G × (Fin n → ℕ) → _) : HasLim fun i => Y.val (P i) := .of_on Y.countable fun _ => Y.on _
  have (P : G × (Fin n → ℕ) → _) : HasLim fun i => zero Φ N (P i) := .of_on Φ.finite.countable fun _ => Φ.on_kernel
  unfold nearSum jetSum powKer; infer_instance

theorem tendsto_count {D : ℝ} (d : 0 < D) : Tendsto (fun δ => ⌊D / δ⌋₊) (𝓝[>] 0) atTop :=
  tendsto_nat_floor_atTop.comp (tendsto_inv_nhdsGT_zero.const_mul_atTop d)

theorem typical_test (u : Line.UnitDegree Y) (Φ : Frame W (.N τ)) {σ : ∀ k, Fin k → Equiv.Perm Site} (av : ∀ k, Avoids (σ k) Y.sites Φ.sites) :
    ∀ᶠ F in typicalFar W, ∀ D > (0 : ℝ), ∀ η > 0, ∃ s ∈ Set.Icc 0 η, ∀ᶠ δ : ℝ in 𝓝[>] 0, ∀ k, ⌊D / δ⌋₊ = k →
      ∀ᶠ r : ℝ in atTop, ∀ l₀ : Leg × Leg, l₀.1 = δ → l₀.2 = δ / r → ∃ᶠ l in 𝓝 l₀, ∀ᶠ n : ℕ in atTop,
      ∃ N : ℕ, (N : ℝ)⁻¹ ∈ Set.Ioc 0 (D / n) ∧ ∀ᶠ i in F.𝒰, (D - η) / 2 ^ k + n * (1 - (N : ℝ)⁻¹ / 2 ^ k) ≤ bases.prod ((slopes (F.p i)).pow n) fun z : G × (Fin n → ℕ) =>
        testAt (power W (F.p i) 1) (F.v i) (D / n) (jetMat n) (nearSum Y Φ (σ k) l s N n z.1 (z.2 · % F.p i)) := by
  obtain ⟨S, c, dense⟩ := TopologicalSpace.exists_countable_dense Leg
  have := c.to_subtype
  have : ∀ᶠ F in typicalFar W, ∀ k (a b : S) (s : ℚ) N n, (b.1 : ℝ) ≤ a.1 → F.Keeps bases (jetMat n) (nearSum Y Φ (σ k) (a, b) s N n) := by
    simp only [eventually_countable_forall]; exact fun k a b s N n l => typical_nearSum Y Φ (l := (a, b)) (av k) l (by simp) s N n
  filter_upwards [this] with F keeps D d η z
  obtain ⟨s, s0, small⟩ := exists_rat_btwn (lt_min (lt_min d one_pos) (show 0 < η / 6 by positivity))
  simp only [lt_min_iff] at small
  refine ⟨s, ⟨s0.le, by linarith⟩, ?_⟩
  have t : Tendsto (fun δ => ⌊D / δ⌋₊ * δ) (𝓝[>] 0) (𝓝 D) := by
    simpa [Function.comp_def, div_eq_mul_inv] using (tendsto_nat_floor_mul_div_atTop d.le).comp tendsto_inv_nhdsGT_zero
  filter_upwards [(tendsto_count d).eventually ((eventually_nearRank u (γ := s / (2 * D)) (by positivity)).and (eventually_gt_atTop 0)),
    t.eventually_const_lt small.1.1, t.eventually_const_lt (show D - η / 2 < D by linarith), self_mem_nhdsWithin] with x ⟨H, k0⟩ big near (δ : 0 < x) k hk
  have top := (le_div_iff₀ δ).1 (Nat.floor_le (div_pos d δ).le)
  rw [hk] at H k0 big near top
  have d' : 0 < k * x := by positivity
  obtain ⟨R, H⟩ := eventually_atTop.1 (eventually_comap.1 H)
  filter_upwards [eventually_ge_atTop R, eventually_ge_atTop 1] with r large one ⟨a₀, b₀⟩ (ea : _ = x) (eb : _ = x / r)
  have w : 0 < x / r := by positivity
  rw [nhds_prod_eq]
  refine (frequently_prod_and.2 ⟨frequently_leg dense (lt_two_mul_self δ) ⟨ea.ge, ea.trans_le (by linarith)⟩, frequently_leg dense w ⟨b₀.pos.le, eb.le⟩⟩).mono ?_
  rintro ⟨a, b⟩; dsimp only; rintro ⟨⟨⟨lo, hi⟩, ha⟩, ⟨q, le⟩, hb⟩
  have ratio : r ≤ (a : ℝ) / b := by grw [le_div_iff₀ q, le, ← lo, mul_div_cancel₀ _ (by positivity)]
  replace lo : k * x < k * a := by gcongr
  replace hi : k * (a : ℝ) ≤ 2 * D := by grw [hi]; linarith
  have t := tendsto_natCast_atTop_atTop.atTop_div_const d'
  have mass := tendsto_const_nhds (x := k * x).div (tendsto_nat_ceil_div_atTop.comp t) one_ne_zero
  filter_upwards [(tendsto_nat_ceil_atTop.comp t).eventually (H _ (large.trans ratio) (a, b) rfl Φ 1 one_pos (by simp)), eventually_gt_atTop 0,
    mass.eventually_const_le (u := D - η / 2) (by linarith)] with n H n0 mass
  have ceil := Nat.le_ceil (n / (k * x))
  simp only [Function.comp, Pi.div_apply] at H mass; generalize ⌈n / (k * x)⌉₊ = N at *
  have N0 : (0 : ℝ) < N := lt_of_lt_of_le (by positivity) ceil
  refine ⟨N, ⟨by positivity, by grw [← ceil, inv_div, top]⟩, ?_⟩
  replace H := F.tendsto_cofinite.eventually (H (σ k) n s (k * a) (av k) (mul_one _) (((div_le_comm₀ d' N0).1 ceil).trans lo.le)
    (by grw [hi, div_mul_cancel₀ _ (by positivity)]) (by linarith) small.1.2.le)
  refine eventually_test (keeps k ⟨a, ha⟩ ⟨b, hb⟩ s N n ((one_le_div q).1 (one.trans ratio))) (hasLim_nearSum ..) (by positivity) ?_
  refine lt_of_lt_of_le (b := (n / N - 3 * (s / (2 * D)) * (k * a)) / 2 ^ k + n * (1 - (N : ℝ)⁻¹ / 2 ^ k)) ?_
    (ge_of_tendsto (tendsto_ultrafilterLimitMean _ _ (Weight.bdd_apply' _ (.rk _))) (H.mono fun i H => ?_))
  · grw [hi]; gcongr ?_ / _ + _; linear_combination (norm := exact le_of_eq (by field)) mass + 3 * small.2
  · have (ζ : Fin n → ℕ) (P : Fin n → _) := Data.rk_eq (S := Y.sites) (T := Φ.sites) (Z := fun c => zero Φ N (ζ c)) (A := fun c => Y.val (P c))
      ⟨fun _ => Φ.on_kernel, fun _ => Φ.rk_kernel (.adm _) (by positivity) N.cast_inv_le_one (by simp), fun _ => Y.on _, fun _ => Y.rk_val _⟩ (av k)
    simpa [nearSum, nearRank, this] using H

end RankTwoForms.Congruence.Rows.Block
