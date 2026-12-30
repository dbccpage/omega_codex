import Gln.GaussianModel.RankTwo.SignComparison.Twist.LocalBound.CellAdditivity

noncomputable section
namespace RankTwoForms.Same.Twist
open GaussianFoundations GaussianFoundations.Galois Maass Points Descent Heights Heights.Complete ValuedField Filter Topology
variable {Ω K : Lin} [Tensor Ω] [GaussianFoundations.Complete Ω] [Tensor K] [ValuedField K] {S : GenericSurface Ω} {f : SitedFieldEmbedding S.const.lin K} {Q : Sample S f}
  {𝓢 : Component.Surface K Q.P} {𝓕 : Frames 𝓢} {M : Samp K Q.P} {U : Set Lattices.Lat} {x A α e θ Λ Λ' : ℝ} {p : ℝ × ℝ}

theorem HasSide.newton {s : Set Q.P} (h : HasSide Q 𝓢 M x U A p α e) (st : ∀ s, (M * Q.plain s).Steady 𝓢.w) (r : ∀ z, M.rank z = x) (i : s ⊆ 𝓢.plane ⁻¹' U)
    (A0 : 0 < A) (α0 : 0 < α) (α2 : α ≤ 2) (e0 : 0 < e) (l : 0 ≤ Λ) : ∀ᶠ D in thin K 𝓢.w,
      D.hull (𝓢.w.restrict s) 1 Λ + α / A * (D.hull (𝓢.w.restrict s) (Q.plain (blocksOf p A 0)) (A * Λ) / (1 / 2) ^ ⌊A / p.1⌋₊) ≤
        D.hull (𝓢.w.restrict s) M (3 * Λ) / x + 10 * Λ * e := by
  obtain ⟨d, le, h⟩ := h
  have := h.generates.pos
  refine thin_le s ((Twist.newton (ρ := (1 / 2) ^ ⌊A / p.1⌋₊) (Λ' := A * Λ) h (𝓢.w.restrict_le_restrict i) (by simpa using (st 0).restrict s) ((st _).restrict s) r
    (by simp [blocksOf, blocks]) Q.size_plain (by positivity) (by positivity) l (by positivity) e0).mono fun D h => ?_)
  have eq : α / A * 2 ^ ⌊A / p.1⌋₊ * (1 / 2) ^ ⌊A / p.1⌋₊ * (A * Λ) = α * Λ := by rw [one_div, inv_pow]; field_simp
  rw [mul_assoc 2, mul_assoc 2, eq] at h
  grw [le, D.hull_mono _ M (show Λ + α * Λ ≤ 3 * Λ by nlinarith)] at h
  rw [one_div, inv_pow, div_inv_eq_mul]
  linear_combination h + 4 * e * Λ * α2

theorem exists_thin_layer₂ {q : (Weight Q.P → Samp K Q.P → ℝ → ℝ) → Prop} (h : ∀ᶠ D in thin K 𝓢.w, q D.hull) {m : Q.P → ℝ} (b : Bdd m) : ∀ᶠ θ in 𝓝[>] 0, ∀ᶠ η in 𝓝[>] 0,
    ∀ (y : Frame K Q.P × Frame K Q.P), y.1.Valid → y.2.Valid → ∀ Y ≤ y.1.lat, y.1.share 𝓢.w m Y ≤ η → q fun v M Λ => pairHull y Y v (m · + θ) M 1 Λ / θ := by
  obtain ⟨δ, δ0, h⟩ := exists_thin h
  filter_upwards [Ioo_mem_nhdsGT δ0] with θ ⟨θ0, l⟩
  filter_upwards [Ioo_mem_nhdsGT (mul_pos δ0 θ0)] with η ⟨_, o⟩ y a t Y i s
  obtain ⟨T, u, k⟩ := exists_layer a.toValid i (m · + θ)
  have := a.rank_pos; have := t.rank_pos; have := t.κ_pos
  convert h ⟨T, Y, _, θ, y.1.rank, y.2.κ, k, ⟨θ0, a.rank_pos, t.κ_pos⟩, fun z => ⟨_, On.mono (a.kernel_on z) u, sub_le_vanish,
    (excess_mono₃ ((span.mono i).trans_eq (span_lat _)) le_rfl).trans_eq (a.rank_eq z)⟩⟩ ⟨l, ?_⟩ y.2.toSample₂ _ (congrFun t.rank_toSample) t.rank_pos using 4
  · simp only [pairHull, mulHull_eq_tensHull (e := (m · + θ)) a.toValid i, LayerData₂.hull]; field_simp
  · have e := 𝓢.w.lenShare_twist θ (y.1.vanish m) Y
    simp only [twist_vanish] at e
    refine e.trans_le ?_
    grw [a.lenShare_eq, s, o]; exact le_of_eq (by ring)

theorem price_lenHull_div_le_mul_share_add {X : Frame K Q.P} {Y} {m : Q.P → ℝ} (a : X.Valid) (i : Y ≤ X.lat) (b : Bdd m) (t : 0 ≤ θ) (p : 0 ≤ Λ) :
    𝓢.w.lenHull (Λ * X.κ) Y (X.vanish (m · + θ)) / (X.κ * X.rank) ≤ Λ * (X.share 𝓢.w m Y + θ) := by
  have := a.rank_pos; have := a.κ_pos; have := bdd_len Y (X.vanish m)
  have s : 𝓢.w.lenShare (X.vanish (m · + θ)) Y ≤ 𝓢.w fun z => len Y (X.vanish m z) + θ * X.rank := 𝓢.w.mono (fun z =>
    (len_target_le_add Y X.lat (X.kernel z) (m z) (m z + θ)).trans (by
      grw [add_sub_cancel_left, max_eq_left t, excess_mono₃ ((span.mono i).trans_eq (span_lat _)) le_rfl, a.rank_eq]; rfl)) (bdd_len Y (X.vanish (m · + θ)))
  rw [Weight.map_add, ← Weight.lenShare, show 𝓢.w.lenShare (X.vanish m) Y = _ from a.lenShare_eq ..] at s
  grw [𝓢.w.lenHull_le_mul (Λ * X.κ) Y (X.vanish (m · + θ)), s]
  exact le_of_eq (by simp; field_simp)

theorem HasWidths.hasLocal {l} (h : HasWidths Q 𝓕 l) (le : ∀ {a b}, 0 < a → 0 < b → l a b ≤ 𝓕.late a b) (sep : Q.Separates 𝓢.w 𝓢.plane)
    (st : ∀ s, (Q.plain s).Steady 𝓢.w) : HasLocal Q 𝓕 l := by
  classical
  intro τ ι _ U c Λ₀ ε v top mU c0 above p₀ ε0
  let β := τ.m.range × (ι → Prop)
  let cell (x) : β := (⟨τ.m x, τ.m.mem_range_self x⟩, (x ∈ U ·))
  let side (b : β) (i) : ℝ := if b.2 i then 1 else 2
  have meas (b) : MeasurableSet {x | cell x = b} :=
    (τ.m.measurable.subtype_mk.prodMk (measurable_pi_iff.2 fun i => (mU i).mem) : Measurable cell) (measurableSet_singleton b)
  replace above (x) : τ.m x < ∑ i, c i * side (cell x) i := (above x).trans_eq <| Finset.sum_congr rfl fun i _ => by
    by_cases m : x ∈ U i <;> norm_num [side, cell, m]
  have sides (b i) : side b i ∈ Set.Icc 1 2 := by by_cases m : b.2 i <;> norm_num [side, m]
  have μ0 (b) : 0 < ∑ i, c i * side b i := by
    have x : Lattices.Lat := Classical.arbitrary _
    have : ∑ i, c i * side (cell x) i ≤ ∑ i, 2 * (c i * side b i) := Finset.sum_le_sum fun i _ => by nlinarith [c0 i, (sides b i).1, (sides (cell x) i).2]
    rw [← Finset.mul_sum] at this; linarith [above x, show 0 ≤ τ.m x from v.m x]
  have C0 : 0 ≤ ∑ i, c i := Finset.sum_nonneg fun i _ => c0 i
  obtain ⟨d, ⟨d0, d1⟩, dε⟩ := ((show ∀ᶠ d : ℝ in 𝓝[>] 0, _ from Ioo_mem_nhdsGT one_pos).and
    (ExactFrameFilter.small (fun d => (5 * ∑ i, c i + 2 * Λ₀ * (1 + ∑ i, c i) + Fintype.card β) * d) ε)).exists
  have d1' := sub_pos.2 d1
  choose L L0 wide using fun b => h v top (meas b) (μ0 b) (fun x (e : cell x = b) => e ▸ above x) p₀ d0
  obtain ⟨Λ, ⟨Λ0, big⟩, hL⟩ := (((eventually_gt_atTop 0).and (eventually_ge_atTop ((1 - d) * Λ₀ / d))).and (eventually_all.2 fun b => eventually_ge_atTop (L b))).exists
  refine ⟨3 * Λ, by positivity, ?_⟩
  filter_upwards [Ioo_mem_nhdsGT d0, ExactFrameFilter.small (fun e => Fintype.card β * (10 * Λ * e)) d] with e ⟨e0, ed⟩ eΛ
  filter_upwards [eventually_all.2 wide, eventually_gt_atTop 0] with A wide A0
  filter_upwards [eventually_all.2 wide] with p wide M x sided δ δ0
  obtain ⟨s, total, cells⟩ := thin_cells (Λ := 3 * Λ) sep st meas .univ (by positivity) d0 δ0
  simp only [Finset.mem_univ, Set.ofPred_true, Weight.restrict_univ] at cells
  let W (b : β) := 𝓢.w.restrict {z | cell (𝓢.plane z) = b}
  let q (H : Weight Q.P → Samp K Q.P → ℝ → ℝ) := ∀ i, H 𝓢.w 1 Λ +
    ∑ b, (1 - e) * side b i / A * (H (W b) (Q.plain (blocksOf p A 0)) (A * Λ) / (1 / 2) ^ ⌊A / p.1⌋₊) ≤ H 𝓢.w (Q.plain s * M i) (3 * Λ) / x i / (1 / 2) ^ s.card + 2 * d
  have e1 : 0 < 1 - e := by linarith
  have key : ∀ᶠ D in thin K 𝓢.w, q D.hull := eventually_all.2 fun i => by
    have k (b : β) : ∃ V, HasSide Q 𝓢 (M i) (x i) V A p ((1 - e) * side b i) e ∧ {z | cell (𝓢.plane z) = b} ⊆ 𝓢.plane ⁻¹' V := by
      by_cases m : b.2 i
      exacts [⟨U i, by simpa [side, m] using (sided i).inside, by rintro z rfl; exact m⟩, ⟨(U i)ᶜ, by simpa [side, m] using (sided i).outside, by rintro z rfl; exact m⟩]
    choose V k sub using k
    filter_upwards [eventually_all.2 fun b => (k b).newton (sided i).steady (sided i).rank (sub b) A0 (mul_pos e1 (one_pos.trans_le (sides b i).1))
      (by nlinarith [(sides b i).2]) e0 Λ0.le, thin_mul (p := fun H => ∑ b, H (W b) 1 (3 * Λ) ≤ H 𝓢.w (Q.plain s) (3 * Λ) / (1 / 2) ^ s.card + d) cells
      (sided i).rank (sided i).pos] with D n cells
    have n := Finset.sum_le_sum fun b (_ : b ∈ Finset.univ) => n b
    simp only [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul, Finset.card_univ, one_mul] at n cells
    linarith [D.hull_le_sum 𝓢.w (fun z => cell (𝓢.plane z)) Λ0.le]
  have bd : Bdd fun z => τ.m (𝓢.plane z) := by fun_prop
  refine ⟨s, total, ?_⟩
  filter_upwards [eventually_all.2 wide, exists_thin_layer₂ key bd, eventually_mem_nhdsWithin] with θ wide key (θ0 : 0 < θ)
  choose ηs η0 wide using wide
  obtain ⟨η, ⟨key, η0, ηθ⟩, hη⟩ := ((key.and (Ioo_mem_nhdsGT θ0)).and (eventually_all.2 fun b => Ioo_mem_nhdsGT (η0 b))).exists
  refine ⟨η, η0, ?_⟩
  have late := after_le_pairs 𝓕 (le v.a v.b)
  filter_upwards [eventually_all.2 wide, late (𝓕.valid_pairs _ _),
    late (𝓕.keeps_points v.a v.b (t := 1 - d) (ε := d * θ / Λ) (τ.m.map (· + θ)) ⟨d1', by linarith⟩ (by positivity))] with y wide ⟨a, t, dis⟩ keeps Y i defect
  have share := (a.points_le 𝓢 τ.m τ.k Y).trans defect
  replace key := key y a t Y i share
  replace keeps := le_pairHull_of_keeps (e := fun z => τ.m (𝓢.plane z) + θ) (Λ := Λ₀) (Λ' := Λ) keeps a t dis i (by rwa [sub_sub_cancel, ← div_le_iff₀' d0])
  have bound := price_lenHull_div_le_mul_share_add (𝓢 := 𝓢) a i bd θ0.le p₀.le
  have := a.κ_pos; have := a.rank_pos
  have sum := div_le_div_of_nonneg_right (lenHull_le_sum (w := 𝓢.w) (Λ := Λ₀ * y.1.κ) (Y := Y) (B := y.1.vanish fun z => τ.m (𝓢.plane z) + θ)
    (fun z => cell (𝓢.plane z)) (by within_all) (by positivity)) a.unit_pos.le
  rw [Finset.sum_div] at sum
  replace sum := sum.trans <| Finset.sum_le_sum fun b _ => (wide b Y i (defect.trans (hη b).2.le)).trans <| add_le_add (mul_le_mul_of_nonneg_left
    (pairHull_mono a t i (W b) _ (mul_le_mul_of_nonneg_left (hL b) A0.le) (mul_pos A0 (L0 b)).le) (div_pos (μ0 b) A0).le) le_rfl
  have unit (v M x Λ) : pairHull y Y v (fun z => τ.m (𝓢.plane z) + θ) M x Λ = θ * (pairHull y Y v (fun z => τ.m (𝓢.plane z) + θ) M 1 Λ / θ / x) := by
    rw [div_right_comm, mul_div_cancel₀ _ θ0.ne']; unfold pairHull; ring
  generalize hH : (fun v M Λ => pairHull y Y v (fun z => τ.m (𝓢.plane z) + θ) M 1 Λ / θ) = H at key
  replace unit (v M x Λ) := (unit v M x Λ).trans (congrArg (fun H => θ * (H v M Λ / x)) hH)
  simp only [unit, div_one, mul_div_cancel₀ _ Λ0.ne'] at sum keeps ⊢
  generalize 𝓢.w.lenHull _ Y _ / _ = G at sum keeps bound ⊢
  have k := Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) => mul_le_mul_of_nonneg_left (key i) (c0 i)
  have swap (g : β → ℝ) : θ * ∑ i, c i * ∑ b, (1 - e) * side b i / A * g b = (1 - e) * ∑ b, (∑ i, c i * side b i) / A * (θ * g b) := by
    simp only [Finset.mul_sum, Finset.sum_div, Finset.sum_mul]
    exact Finset.sum_comm.trans (Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring)
  have out : ∑ i, c i * (θ * (H 𝓢.w (M i * Q.plain s) (3 * Λ) / (x i * (1 / 2) ^ s.card))) = θ * ∑ i, c i * (H 𝓢.w (Q.plain s * M i) (3 * Λ) / x i / (1 / 2) ^ s.card) := by
    rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun i _ => by rw [mul_comm (M i), div_div]; ring
  simp only [mul_add, Finset.sum_add_distrib, ← Finset.sum_mul, Finset.sum_const, nsmul_eq_mul, Finset.card_univ] at k sum
  grw [share, ηθ] at bound
  have z : 0 ≤ (e * Fintype.card β + 2 * ∑ i, c i) * (d * θ) := by positivity
  linear_combination θ * k - swap (fun b => H (W b) (Q.plain (blocksOf p A 0)) (A * Λ) / (1 / 2) ^ ⌊A / p.1⌋₊) - out + (1 - e) * sum + (∑ i, c i) * keeps +
    (e + d * ∑ i, c i) * bound + θ * dε.le + 2 * Λ₀ * θ * ed.le + z

end RankTwoForms.Same.Twist
