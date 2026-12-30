import Gln.GaussianModel.SteinbergRankThree.Separation.SpecialFibre.Polynomials.ProductValues.ValueSpan
import Gln.GaussianModel.SteinbergRankThree.Separation.SpecialFibre.Basic.CellPackings

namespace SteinbergRankThree.Separation
open GaussianFoundations GaussianFoundations.Galois Lin.Sub Maass Real Finset Filter Topology MeasureTheory ProductValueBounds

variable [Datum] {K : Lin} [Tensor K] [Complete K] [IsRich K]

namespace ProductValueBounds

theorem rk_products_le {𝒥 : Jets K} {c V : Set Addr} {w θ η α k μ C : ℝ} {m : ℕ} {A : Fin m → Addr → K.Sub Unit} {S : Fin m → Set Site}
    (h : ∀ i, 𝒥.IsFunction w θ V η (A i)) (cut : 𝒥.HasCutoffs) (hw : 0 < w) (hθ : 0 < θ) (hη : 0 ≤ η) (hα : 0 ≤ α) (hk : 0 ≤ k) (hμ : 0 ≤ μ) (hC : 0 < C)
    (cS : ∀ i, (S i).Countable) (oA : ∀ i u, On (S i) (A i u)) (d : Pairwise fun i j => Disjoint (S i) (S j)) (j : Disjoint (⋃ i, S i) 𝒥.sites)
    (le : ∀ i u, rk (A i u) ≤ α) (cont : ∀ i u, ∀ z ∈ about V u, rk (A i u) ≤ rk (A i z) + η) (zero : 0 ∈ c) (sub : c ⊆ V) {s t : Finset Addr}
    (dis : (t : Set Addr).PairwiseDisjoint (about c)) (near : ∀ u ∈ s, ∃ z ∈ t, about c z ⊆ about V u)
    (vol : ∀ z ∈ t, 𝒥.unit * μ ≤ rk (𝒥.sub (about c z) θ)) (inj : ∀ z, 𝒥.sub (about c z) θ ⊓ 𝒥.null C = ⊥) (r : ℝ) :
    μ * rk (s.sup fun u => univ.inf (A · u)) ≤
      exp (k * r) * (α + exp (-k)) ^ m * (C + m * (2 * w)) ^ 3 + #s * (exp (-r) * (α + exp 1 * (2 * η)) ^ m * C ^ 3) := by
  have pos := 𝒥.unit_pos
  choose f near using fun u : s => Subtype.exists'.1 (bex_def.2 (near u u.2))
  have e (z) : exc (𝒥.sub (about c z) θ) (𝒥.null C) = rk (𝒥.sub (about c z) θ) := by simp [excess_eq_rank_sub_rank_inf₂, inj]
  have hi (z) : rk (𝒥.sub (about c z) θ) ≤ 𝒥.unit * C ^ 3 :=
    (e z).ge.trans ((excess_mono₃ le_top le_rfl).trans (by simpa [excess_of_ge₂] using 𝒥.rk_null hC))
  have j' := Set.disjoint_iUnion_left.1 j
  obtain ⟨Z, -, small, large⟩ := covers_inf (fun i => splits (I := t) (c := fun z => about c z) (z := Subtype.val) (h i) cut hw hθ hη hα (cS i) (oA i) (j' i)
      (fun a b n => dis a.2 b.2 (Subtype.coe_injective.ne n)) (fun _ _ m => sub m) near (le i) fun q => cont i _ _ (near q (by simpa)))
    hk (by positivity) (by positivity) cS d j' (fun _ => 𝒥.on_sub ..) (fun i _ => oA i _) univ r ∅ (by simp) (by simp)
  have := mul_rk_sup_le (P := fun u : s => univ.inf (A · u)) (mul_nonneg pos.le hμ) (Set.countable_iUnion cS)
    (fun _ => Class.finsetInf _ fun i _ => On.mono (oA i _) (Set.subset_iUnion S i)) (fun _ => On.compl (𝒥.on_sub ..) j) (On.compl (𝒥.on_null C) j)
    (fun u => (vol _ (f u).2).trans (e _).ge) Z
  grw [small C hC, sum_le_sum fun u _ => (large u).trans (mul_le_mul_of_nonneg_left (hi _) (by positivity))] at this
  rw [univ_eq_attach, sup_attach s fun u => univ.inf (A · u)] at this
  simp only [card_univ, Fintype.card_fin, sum_const, card_attach, nsmul_eq_mul] at this
  exact le_of_mul_le_mul_left (by linarith) pos

omit [Datum] in
theorem add_pow_le_exp {α x δ : ℝ} (p : 0 ≤ α) (q : 0 ≤ x) (h : x ≤ α * δ) (m : ℕ) : (α + x) ^ m ≤ α ^ m * exp (m * δ) := by
  rw [exp_nat_mul, ← mul_pow]; gcongr; nlinarith [add_one_le_exp δ]

omit [Datum] in
theorem eventually_cube_le {a b δ μ : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (p : 0 < δ) (q : 0 < μ) : ∀ᶠ m : ℕ in atTop, (a + m * b) ^ 3 ≤ μ * exp (δ * m) := by
  filter_upwards [tendsto_natCast_atTop_atTop.eventually ((((isLittleO_pow_exp_pos_mul_atTop 3 p).const_mul_left ((a + b) ^ 3)).def q).and
    (eventually_ge_atTop 1))] with m ⟨h, l⟩
  refine le_trans ?_ ((le_norm_self _).trans (h.trans_eq (by simp)))
  rw [← mul_pow]; gcongr ?_ ^ 3; nlinarith

omit [Datum] in
theorem exists_constants {ε : ℝ} (pos : 0 < ε) : ∃ k > 0, ∃ η > 0, ∀ μ > 0, ∀ C > 0, ∀ w > 0, ∀ᶠ m : ℕ in atTop, ∃ r, ∀ α ≥ ε, ∀ n : ℕ,
    exp (k * r) * (α + exp (-k)) ^ m * (C + m * (2 * w)) ^ 3 + n * (exp (-r) * (α + exp 1 * (2 * η)) ^ m * C ^ 3) ≤
      μ * ((exp (ε * m) + ε * n) * α ^ m) := by
  obtain ⟨k, hk, stray⟩ := ((eventually_gt_atTop 0).and (tendsto_exp_neg_atTop_nhds_zero.eventually_le_const (show 0 < ε * (ε / 3) by positivity))).exists
  obtain ⟨ρ, hρ, eρ⟩ : ∃ ρ > 0, k * ρ = ε / 6 := ⟨ε / 6 / k, by positivity, by field_simp⟩
  obtain ⟨η, hη, eη⟩ : ∃ η > 0, exp 1 * (2 * η) = ε * ρ := ⟨ε * ρ / 2 / exp 1, by positivity, by field_simp⟩
  refine ⟨k, hk, η, hη, fun μ hμ C hC w hw => ?_⟩
  filter_upwards [eventually_cube_le hC.le (show 0 ≤ 2 * w by positivity) (show 0 < ε / 3 by positivity) hμ,
    eventually_cube_le hC.le le_rfl hρ (mul_pos hμ pos)] with m m₁ m₂
  refine ⟨2 * ρ * m, fun α ge n => ?_⟩
  have hα := pos.le.trans ge
  rw [mul_zero, add_zero] at m₂
  grw [m₁, m₂, add_pow_le_exp (δ := ε / 3) hα (exp_nonneg _) (stray.trans (by gcongr)), eη,
    add_pow_le_exp (δ := ρ) hα (mul_pos pos hρ).le (by gcongr)]
  have a : exp (ε * m) = exp (k * (2 * ρ * m)) * exp (m * (ε / 3)) * exp (ε / 3 * m) := by
    rw [← exp_add, ← exp_add]; congr 1; linear_combination -2 * m * eρ
  have b : exp (-(2 * ρ * m)) * exp (m * ρ) * exp (ρ * m) = 1 := by rw [← exp_add, ← exp_add, exp_eq_one_iff]; ring
  rw [a]; linear_combination μ * ε * n * α ^ m * b

theorem exists_cell {V : Set Addr} (h : V ∈ 𝓝 0) : ∃ c ⊆ V, IsOpen c ∧ 0 ∈ c ∧ 0 < volume.real c ∧
    ∀ s : Finset Addr, ∃ t : Finset Addr, (t : Set Addr).PairwiseDisjoint (about c) ∧ ∀ u ∈ s, ∃ z ∈ t, about c z ⊆ about V u := by
  obtain ⟨N, hN, r, hr, sub⟩ := exists_levelCell_subset h
  have p : 0 < r / 3 := by positivity
  refine ⟨_, (levelCell_mono dvd_rfl (show r / 3 ≤ r by linarith)).trans sub, isOpen_levelCell hN, zero_mem_levelCell p, volume_levelCell_pos hN p, fun s => ?_⟩
  obtain ⟨t, dis, near⟩ := exists_centres (zero_mem_levelCell (N := N) p) s
  refine ⟨t, dis, fun u m => ?_⟩
  obtain ⟨z, m, n⟩ := near u m
  obtain ⟨x, a, b⟩ := Set.not_disjoint_iff.1 n
  refine ⟨z, m, fun x' c => mem_about.2 (sub ?_)⟩
  rw [mem_about] at a b c
  simpa [add_thirds] using add_mem_levelCell (add_mem_levelCell c (neg_mem_levelCell.2 b)) a

theorem volume_about (c : Set Addr) (z) : volume.real (about c z) = volume.real c := by
  simp only [about, sub_eq_add_neg]; exact congrArg ENNReal.toReal (measure_preimage_add_right volume (-z) c)

end ProductValueBounds

theorem Coords.IsPolynomial.rk_sup_products_le {𝒞 : Coords K} (h : 𝒞.IsPolynomial) (a) {ε : ℝ} (pos : 0 < ε) : ∃ S : Set Site, S.Countable ∧ ∀ᶠ m : ℕ in atTop,
    ∀ y, ∀ α ≥ ε, (∀ u, rk (𝒞.val a y 0 u) ≤ α) →
      ∀ (g : Fin m → Equiv.Perm Site) (v : Fin m → Addr) (s : Finset Addr), Pairwise (fun i j => Disjoint (g i '' S) (g j '' S)) →
        rk (s.sup fun u => univ.inf fun i => perm (g i) (𝒞.val a y 0 (u + v i))) ≤ (Real.exp (ε * m) + ε * #s) * α ^ m := by
  obtain ⟨C, l, fibre, h⟩ := h
  obtain ⟨S, cS, o⟩ := 𝒞.on a
  refine ⟨S, cS, ?_⟩
  obtain e | ⟨⟨y⟩⟩ := isEmpty_or_nonempty CMPoint
  · exact .of_forall fun _ => isEmptyElim
  have hC := one_pos.trans_le (fibre y).one_le
  obtain ⟨k, hk, η, hη, large⟩ := exists_constants pos
  obtain ⟨w, hw, V, hV, fn⟩ := h a η hη
  obtain ⟨c, sub, op, zero, vol, net⟩ := ProductValueBounds.exists_cell (inter_mem hV (inter_mem unitCell_mem_nhds (𝒞.continuous a hη)))
  have hμ : 0 < volume.real c * w⁻¹ ^ 3 / C := by positivity
  have hθ := inv_pos.2 hw
  filter_upwards [large _ hμ _ (mul_pos hC hθ) w hw] with m ⟨r, bound⟩ y α ge le g v s d
  obtain ⟨t, dis, near⟩ := net s
  have F := fibre y
  have := F.neBot
  obtain ⟨𝒥, fn, cut, inj, j, j', vol⟩ := ((eventually_all.2 fun i => fn y 1 0 (v i)).and <| F.cutoffs.and <| F.inject.and <|
    (F.fresh (Set.countable_iUnion fun i => cS.image (g i))).and <| (F.fresh cS).and <| t.eventually_all.2 fun z _ =>
      F.volume (c := about c z) (op.preimage (continuous_sub_right z)) hθ).exists
  simp only [exp_zero, OneMemClass.coe_one, _root_.map_one, Units.val_one, mul_one, one_div, inv_one, one_smul] at fn
  refine le_of_mul_le_mul_left (le_trans ?_ (bound α ge #s)) hμ
  refine rk_products_le (A := fun i u => perm (g i) (𝒞.val a y 0 (u + v i)))
    (fun i => ((fn i).mono le_rfl le_rfl Set.inter_subset_left le_rfl).copy cS (fun _ => o ..) (j'.union_left (Set.disjoint_iUnion_left.1 j i)))
    cut hw hθ hη.le (pos.le.trans ge) hk.le hμ.le (mul_pos hC hθ) (fun i => cS.image (g i)) (fun _ _ => On.image (o ..) _) d j
    (fun _ _ => (Emb.rk_eq ..).trans_le (le _)) (fun i u z m => ?_) zero sub dis near (fun z m => (vol z m).trans_eq' ?_) (fun z => ?_) r
  · have := (abs_rk_sub_le ..).trans (m.2.2 y 0 (u + v i))
    rw [show u + v i + (z - u) = z + v i by abel] at this
    simp only [Emb.rk_eq]; linarith [(abs_le.1 this).1]
  · rw [ProductValueBounds.volume_about]; ring
  · exact le_bot_iff.1 ((inf_le_inf_right _ (𝒥.sub_mono (c := about c z) (c' := about unitCell z) (fun _ m => (sub m).2.1) le_rfl)).trans (inj z _ hθ).le)

end SteinbergRankThree.Separation
