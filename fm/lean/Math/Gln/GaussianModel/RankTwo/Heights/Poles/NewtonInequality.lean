import Gln.GaussianModel.RankTwo.Heights.Poles.PolynomialSkewBlocks
import Gln.GaussianModel.MaassForms.Variety.Cut.Existence
import Gln.GaussianModel.MaassForms.Variety.Cut.PoissonLemma

namespace RankTwoForms.Heights.Poles
open GaussianFoundations GaussianFoundations.Galois Maass Varieties Filter Topology Set Real

theorem exists_wide {I ι : Type} [Fintype ι] {Ω : I → Lin} [∀ n, Tensor (Ω n)] [∀ n, Complete (Ω n)] {𝓕 : Varieties Ω ι} {X V a b J τ κ Λ} (x : 𝓕.Even X b)
    (v : 𝓕.Even V a) (t : 𝓕.Timed V J τ) (k : ∀ n, 0 < κ n) (ab : 𝓕.Absorbed (X * V) κ) (l : 0 ≤ Λ) :
    ∃ s C, 𝓕.IsCut V J s C X ∧ 𝓕.hullIn X κ Λ ≤ τ * ∏ i, (b + a) i + s * ∏ i, (b i - τ * a i) := by
  have c0 := Finset.prod_nonneg (s := .univ) fun i _ => (x.mul v).nonneg i
  obtain ⟨s, C, cut, corank⟩ := t.exists_cut x.over k c0 (lt_add_one _) (ab.even k (x.mul v) (by simp)).le
  refine ⟨s, C, cut, le_of_forall_pos_le_add fun η η0 => ?_⟩
  obtain ⟨L, le, lim⟩ : ∃ L ≤ s * ∏ i, (b i - τ * a i), Tendsto (fun n => (C n).rank / (X n).rank * ((C n).hull (𝓕.const n) (Λ * κ n) / κ n)) 𝓕.𝒰 (𝓝 L) := by
    obtain rfl | s0 := cut.nonneg.eq_or_lt
    · refine ⟨0, by simp, cut.share.zero_mul_isBoundedUnder_le (isBoundedUnder_of_eventually_le (a := Λ) (cut.isSub.mono fun n c => ?_))⟩
      have := k n
      rw [Function.comp, Real.norm_of_nonneg (div_nonneg (Sys.hull_nonneg (by positivity)) this.le), div_le_iff₀ this]
      exact Sys.hull_le c.source (by positivity)
    exact ⟨_, mul_le_mul_of_nonneg_left (cut.hullIn_le t s0 x v (ab.incl k (x.mul v).over x.over (incl_mul x.over v.over)) k l) s0.le,
      cut.share.mul (tendsto_hullIn (cut.over_left s0) k l)⟩
  have t0 := t.nonneg
  refine (le_of_tendsto_of_tendsto (tendsto_hullIn x.over k l) (lim.add_const (τ * ∏ i, (b + a) i + η)) ?_).trans (by linarith)
  filter_upwards [cut.isSub, corank (τ * ∏ i, (b + a) i + η) (by grw [Varieties.hullIn_le (x.mul v).over k c0]; simpa), x.over] with n c co o
  have := k n; have := o.pos
  have h := c.unnormalizedHull_le_add (Λ := Λ * κ n) (by positivity)
  rw [o.raw_eq_rank_mul_hull, ← Sys.rank_mul_hull c.source (by positivity)] at h
  generalize Sys.hull (C n) _ _ = y, Sys.hull (X n) _ _ = y' at h ⊢
  field_simp; linarith

variable {Ω E : Lin} [Tensor Ω] [Complete Ω] [Tensor E] [Complete E] [IsRich E] {S : GenericSurface Ω} {j : SitedFieldEmbedding S.const.lin E} {𝒮 : Sizes S j}
  {a b : Fin 2 → ℝ} {c y z ℓ σ τ ε δ D q : ℝ}

theorem exact_bar (i) (p : 0 < D) (d : 0 < δ) : ∀ᶠ m : ℕ in atTop, Plain δ δ (along i D 0) (bar i (m + 1) D m) := by
  have t : Tendsto (fun r => D * ((1 + log r) / r)) atTop (𝓝 0) := by
    simpa [add_div] using (tendsto_inv_atTop_zero.add isLittleO_log_id_atTop.tendsto_div_nhds_zero).const_mul D
  filter_upwards [plain_bar i p d, (t.comp (tendsto_natCast_atTop_atTop.atTop_add (tendsto_const_nhds (x := 1)))).eventually_le_const d] with m h l
  exact (h _ (by simp)).mono l

variable (S j) in
theorem even_bar (i) {m : ℕ → ℕ} {r : ℕ → ℝ} (t : Tendsto m (surface S j).family.𝒰 atTop) (p : 0 < D) (o : ∀ n, 0 < r n)
    (l : Tendsto (D / r ·) (surface S j).family.𝒰 (𝓝 q)) : (surface S j).family.Even (fun n => prod S j (bar i (r n) D (m n))) (along i D q) := by
  obtain ⟨A, e⟩ := exists_spanning S j
  have d (k) : Tendsto (fun n => along i D (D / r n) k) (surface S j).family.𝒰 (𝓝 (along i D q k)) := by unfold along; split_ifs; exacts [tendsto_const_nhds, l]
  refine Varieties.Over.even_of_tendsto (.of_forall fun n => over_prod S j _) d fun k ε p' => ?_
  obtain ⟨δ, δ0, l⟩ := Degree.exists_small (b := ε) (fun δ => max δ (δ * along i D q k)) (by simpa)
  rw [max_lt_iff] at l
  filter_upwards [((tendsto_add_atTop_nat 1).comp t).eventually (A.even δ δ0), ((d k).const_mul δ).eventually_le_const l.2] with n h b
  rw [← sum_bar (m := m n) p (o n), bar, Multiset.map_replicate, Multiset.sum_replicate, nsmul_eq_mul] at b ⊢
  simp only [← e, Bases.Spanning.prod, Bases.product, Multiset.map_replicate, Multiset.prod_replicate, Variety.family_unit, mul_one]
  exact (h k _).mono b l.1.le

theorem eventually_absorbs (h : PlainFlat S j) {X} (x : Degrees S j (fun _ => c) X) (y0 : 0 < y) (z0 : 0 < z) (z1 : z ≤ 1) : ∀ᶠ p in 𝒮.late y z z,
    ∃ V, ∃ D > 0, Height.IsBox (surface S j).height V (fun _ => D) z z ∧ (p.1 * X * ∏ i, V i).hull (surface S j).const (2 * (p.2 * D ^ 2)) ≤
      (p.1 * X * ∏ i, V i).hull (surface S j).const (p.2 * D ^ 2) + 13 * z * (p.2 * D ^ 2) := by
  have c0 := x.nonneg 0
  obtain ⟨D, D0, big⟩ : ∃ D > 0, c + 3 * z ≤ z / 3 * D := ⟨(c + 3 * z) / (z / 3), by positivity, by field_simp; rfl⟩
  obtain ⟨δ, full, d, dz⟩ := ((h.exact D (z * D ^ 2) (by positivity) y y0).and (Ioc_mem_nhdsGT z0)).exists
  have u : Tendsto (fun n : ℕ => n) (surface S j).family.𝒰 atTop := Nat.hyperfilter_le_atTop
  have ev (i) := even_bar S j i u D0 (fun n => n.cast_add_one_pos) (((tendsto_natCast_atTop_atTop.comp u).atTop_add tendsto_const_nhds).const_div_atTop D)
  have box := box_of_factors (a := fun _ => D) (fun i => (show along i D 0 = Pi.single i D from funext fun _ => (Pi.single_apply ..).symm) ▸ ev i)
    (.of_forall fun _ => rfl) z z0
  obtain ⟨m, ⟨V, v, e⟩, p⟩ := (box.and (u.eventually (eventually_all.2 fun i => exact_bar i D0 (half_pos d)))).exists
  rw [Fin.prod_univ_two fun i => prod S j _, ← prod_add] at e
  replace p := ((p 0).add (p 1)).near (b := fun _ => D) (ζ' := δ) (by simp [along]) |>.mono le_rfl (half_le_self d.le)
  filter_upwards [𝒮.eventually_isBaseAt {X * ∏ i, V i}] with ⟨O, κ⟩ b
  refine ⟨V, D, D0, by simp only [Variety.family_unit, mul_one] at v; exact v, ?_⟩
  have k : 0 < κ := b.pos
  have deg := e ▸ p.degrees
  have lo {Λ} (l : D ^ 2 ≤ Λ) : (1 - 2 * z) * D ^ 2 * κ ≤ (O * (X * ∏ i, V i)).hull (surface S j).const (Λ * κ) := by
    have a := (full _ _ (fun _ => ⟨D0.le, le_rfl⟩) p).trans (b.lower (over_prod S j _) (fun _ => ⟨y0, le_rfl⟩) (by positivity))
    grw [← l, mul_comm X, ← mul_assoc O, ← Sys.hull_le_mul (surface S j).rich (b.over.mul deg.over).source x.over (by positivity), ← le_div_iff₀ k, e, sq]
    linear_combination a
  have hi := b.isUpperBaseAt_of_isBaseAt.hull (μ := (1 + z) * D ^ 2) (η := 3 * z) (Λ := 2 * D ^ 2) (by simp) (x.mul deg)
    (by grw [← sq, show c + (D + δ) + z ≤ (1 + z / 3) * D by linarith]; linear_combination z * D ^ 2 / 9 * z1 + 2 / 9 * D ^ 2 * z0)
    (le_trans (by linear_combination 3 * z * D ^ 2 * κ * z0) (lo (le_mul_of_one_le_left (by positivity) (by linarith)))) (by positivity)
  rw [mul_assoc O, mul_comm κ, ← mul_assoc 2]
  linear_combination hi + lo le_rfl

theorem exists_cut (h : PlainFlat S j) (hb : 𝒮.HasBases) {f v : ℕ → Sys (Fun E)}
    (even : ∀ m : ℕ → ℕ, Tendsto m (surface S j).family.𝒰 atTop → (surface S j).family.Even (f ∘ m) b ∧ (surface S j).family.Even (v ∘ m) a)
    (over_f : ∀ m, (f m).Over (surface S j).const (surface S j).field)
    (deg : ∀ᶠ m in atTop, Degrees S j (fun _ => c) (f m * v m)) (low : ∀ y > 0, ∀ᶠ m in atTop, ℓ ≤ (surface S j).hull (f m) (fun _ => y) (∏ i, b i))
    (a0 : a ≠ 0) (t0 : 0 ≤ τ) (s0 : 0 < σ) (pos : 0 < ∏ i, (b i - τ * a i)) (room : τ * ∏ i, (b + a) i + σ * ∏ i, (b i - τ * a i) ≤ ℓ) (e : 0 < ε) (d : 0 < δ) :
    ∃ᶠ m in atTop, ∃ T, Degrees S j (fun _ => δ) T ∧ (∀ i, 𝒮.HasSize i δ T) ∧ ∀ Y : Sys (Fun E), Y.Over (surface S j).const ⊤ → ∀ Λ ≥ 0, ∀ Λ' ≥ 0,
      σ * (Y.hull (surface S j).const Λ + τ * (Y * v m).hull (surface S j).const Λ') ≤ (Y * (T * f m)).hull (surface S j).const (Λ + τ * Λ') + ε * (Λ + Λ') := by
  let z (n : ℕ) : ℝ := 1 / (n + 1)
  have z0 (n) : 0 < z n := by positivity
  have tz : Tendsto z atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  have u : (surface S j).family.𝒰 ≤ (atTop : Filter ℕ) := Nat.hyperfilter_le_atTop
  choose y y0 ne using fun n => hb (z n) (z0 n) (z n) (z0 n)
  choose m big deg low using fun n => ((eventually_ge_atTop n).and (deg.and (low _ (y0 n)))).exists
  choose p base size abs using fun n => have := ne n; ((𝒮.eventually_isBaseAt ∅).and (𝒮.eventually_hasSize.and
    (eventually_absorbs h (deg n) (y0 n) (z0 n) (div_le_one_of_le₀ (by simp) (by positivity))))).exists
  have tm := (tendsto_atTop_mono big tendsto_id).mono_left u
  obtain ⟨ef, ev⟩ := even m tm
  have k (n) := (base n).pos
  have ⟨r, zero⟩ := Degrees.rational (a := 0) (fun n => (base n).isUpperBaseAt_of_isBaseAt.degrees) fun _ => tz
  have ex := (r.even_zero fun i => (zero i).antisymm (deg_nonneg ..)).mul ef
  rw [zero_add] at ex
  have ab : (surface S j).family.Absorbed ((fun n => (p n).1) * f ∘ m * v ∘ m) fun n => (p n).2 := fun ε e => by
    filter_upwards [u (tz.eventually_le_const (show 0 < ε / 13 by positivity))] with n (l : z n ≤ _)
    obtain ⟨V, D, D0, box, h⟩ := abs n
    refine ⟨V, fun _ => D, fun _ => D0, by simp only [Variety.family_unit, mul_one]; exact box.mono (by linarith) (by linarith), ?_⟩
    have := k n
    simp only [Pi.mul_apply, Function.comp, mul_assoc (p n).1 (f _), Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    exact h.trans (add_le_add le_rfl (by gcongr; linarith))
  have b0 := Finset.prod_nonneg (s := .univ) fun i _ => ex.nonneg i
  obtain ⟨J, t⟩ := exists_timed ev.over (ev.thin a0) t0
  obtain ⟨s, C, cut, key⟩ := exists_wide ex ev t k ab b0
  replace key := le_trans (a := ℓ) (le_of_tendsto_of_tendsto' (by simpa using ((tz.mono_left u).mul_const (∏ i, b i)).const_sub ℓ) (tendsto_hullIn ex.over k b0)
    fun n => sub_le_iff_le_add.2 ((low n).trans ((base n).lower (over_f _) (fun _ => ⟨y0 n, le_rfl⟩) b0))) key
  have ls : σ ≤ s := le_of_mul_le_mul_right (by linarith) pos
  have c := cut.over_left (s0.trans_le ls)
  refine tm.frequently (Eventually.frequently ?_)
  filter_upwards [u (tz.eventually_le_const d), cut.poisson t 2 e, c, ev.over] with n (l : z n ≤ δ) h c v
  refine ⟨_, (base n).isUpperBaseAt_of_isBaseAt.degrees.mono fun _ => l, fun i => (size n i).mono l, fun Y y Λ q Λ' q' => ?_⟩
  have := h Y y (fun r => if r = 0 then Λ else Λ') (Λ + τ * Λ') (Λ + Λ') (by positivity) (fun r _ => by split_ifs <;> simp [q, q'])
    ((mul_le_of_le_one_left (by positivity) (by simpa using t0)).trans (by simp [Finset.sum_range_succ]))
  rw [mul_comm Y (_ * _)]
  refine le_trans (mul_le_mul ls ?_ (add_nonneg (Sys.hull_nonneg q) (mul_nonneg t0 (Sys.hull_nonneg q'))) (by linarith)) this
  refine (add_le_add (Sys.hull_le_mul (surface S j).rich y.source c q)
    (mul_le_mul_of_nonneg_left (Sys.hull_le_mul (surface S j).rich (y.mul v.top).source c q') t0)).trans_eq ?_
  rw [show (surface S j).family.const n = (surface S j).const from rfl]
  simp [Finset.sum_range_succ, mul_comm, mul_left_comm]

end RankTwoForms.Heights.Poles
