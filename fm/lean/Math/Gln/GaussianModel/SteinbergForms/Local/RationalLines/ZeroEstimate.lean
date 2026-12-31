import Gln.GaussianModel.SteinbergForms.Local.RationalLines.Defs
import Gln.GaussianModel.SteinbergForms.Sheets.ZeroEstimates.RowCompression
import Gln.GaussianModel.SteinbergForms.Sheets.ZeroEstimates.ThickSets

noncomputable section
namespace SteinbergForms.Local.IsLine
open GaussianFoundations Maass RankTwoForms SteinbergRankThree SteinbergRankThree.Half Filter Topology
open SteinbergForms.Leaf (Roots)
open SteinbergRankThree.Datum (ℓ)
open SteinbergForms.Sheets (HarnackProperty discOf level)
variable [SteinbergRankThree.Datum] {σ : Scale} {K : Lin} [Tensor K] [ValuedField K] [AdicField σ K] {J : Type} [Finite J] {R r s h θ : ℝ} {i : ℕ}
  {a : ℕ → ℝ → Problem σ J (Roots Cl)} {f : ℚ_[Datum.ℓ] → ℝ → Problem σ J Unit} {Y : J → K.Sub Unit}

theorem harnack (L : IsLine K R i a f) (R1 : R < 1) {Q : ℝ} (p : 0 < Q) (l : Q < R) (Y : J → K.Sub Unit) : ∃ δ > 0, ∀ᶠ k in atTop, ∀ D, ∃ T,
    (∀ Θ ≤ D, HarnackProperty (δ / ℓ ^ k) (discOf Q k) Θ T) ∧ ∀ θ y, T θ (level k y) = test ((a k D).mat y) Y θ := by
  have := Fintype.ofFinite J
  have pR := p.trans l
  obtain ⟨δ, e⟩ := Bop.exists_rpow (div_pos p pR)
  have pδ : 0 < δ := lt_of_not_ge fun h => ((div_lt_one pR).2 l).not_ge (e ▸ Real.one_le_rpow Bop.one_lt.le (by simpa))
  refine ⟨δ, pδ, L.slow.mono fun k ⟨c, n, h⟩ D => ?_⟩
  choose m slow eq using h D
  have z : c ≠ 0 := by rintro rfl; simp [← n, NeZero.ne] at pR
  refine ⟨fun θ z => test (m · ((z - 1) / c)) Y θ, fun Θ o => ?_, fun θ y => by rw [funext (eq · y)]; rfl⟩
  refine Sheets.Zeros.IsTame.harnackProperty_level (K := K) (L := fun θ z => length (m · ((z - 1) / c)) Y θ) pδ z
    ((pow_le_one_iff_of_nonneg (norm_nonneg _) (NeZero.ne _)).1 (n.trans_le R1.le)) (by rw [e, n, div_mul_cancel₀ _ pR.ne']) ?_
  simpa [z] using Sheets.Zeros.isTame_length (a := fun w j => m j w) (fun j => (slow j).mono o) Y

theorem near_graphs (L : IsLine K R i a f) (p : 0 < h) {ε : ℝ} (q : 0 < ε) (d : ℕ) : ∀ᶠ c : ℝ in 𝓝[>] 0, ∀ᶠ j : ℕ in atTop, ∀ᶠ k in atTop, ∀ᶠ θ in atTop,
    ∀ᶠ D in atTop, ∀ u : ℚ_[ℓ], ‖u‖ = (ℓ : ℝ)⁻¹ ^ j → ‖u - ℓ ^ j‖ ≤ (ℓ : ℝ)⁻¹ ^ (j + d) → IsPrimitiveRoot (level k (u • .unity)) (ℓ ^ (k - j)) →
      ∀ y, ‖y‖ ≤ R → ‖level k y - level k (u • .unity)‖ ≤ (ℓ : ℝ) ^ (-(θ / (c * ℓ ^ j))) → ∃ v : ℚ_[ℓ], ‖v‖ = (ℓ : ℝ)⁻¹ ^ j ∧
        ‖v - ℓ ^ j‖ ≤ (ℓ : ℝ)⁻¹ ^ (j + d) ∧ ∀ Y, test ((a k D).mat y) Y θ ≤ 1 - (config K ((f v h).mat ())).count Y + ε := by
  have pos := NeZero.pos ℓ
  obtain ⟨b, pb, graph⟩ := L.graph h p
  filter_upwards [Ioc_mem_nhdsGT pb] with c ⟨pc, lc⟩
  filter_upwards [eventually_ge_atTop i] with j lj
  filter_upwards [graph, eventually_ge_atTop (i + j)] with k graph lk
  have le {m n : ℕ} := pow_le_pow_of_le_one (m := m) (n := n) (a := (ℓ : ℝ)⁻¹) (by simp) (Nat.cast_inv_le_one _)
  let U := {u : ℚ_[ℓ] | ‖u‖ = (ℓ : ℝ)⁻¹ ^ j ∧ ‖u - ℓ ^ j‖ ≤ (ℓ : ℝ)⁻¹ ^ (j + d)}
  obtain ⟨V, sub, fin, e⟩ := Set.Finite.exists_subset_finite_image_eq (f := fun u : ℚ_[ℓ] => level k (u • .unity)) (s := U)
    ((primitiveRoots (ℓ ^ (k - j)) Cl).finite_toSet.inter_of_left _) Set.inter_subset_right
  filter_upwards [eventually_gt_atTop 0, fin.eventually_all.2 fun v m => graph v (by rw [(sub m).1, ← pow_add]; exact le lk) ((sub m).1 ▸ le lj) ε q] with θ pθ H
  filter_upwards [eventually_ge_atTop (θ / b)] with D lD u n o r y l near
  obtain ⟨v, m, e⟩ := e.ge ⟨(mem_primitiveRoots (NeZero.pos _)).2 r, u, ⟨n, o⟩, rfl⟩
  refine ⟨v, (sub m).1, (sub m).2, fun Y => ?_⟩
  grw [H v m D ((div_le_iff₀' pb).1 lD) y l ?_, test_le_count _ _ pθ]
  refine (e ▸ near).trans (Real.rpow_le_rpow_of_exponent_le Bop.one_lt.le (neg_le_neg ?_))
  rw [(sub m).1, inv_pow]; field_simp; exact lc

theorem upper (L : IsLine K R i a f) (R1 : R < 1) (p : 0 < h) (far : ∀ᶠ u in 𝓝[≠] 0, 1 - (config K ((f u h).mat ())).count Y ≤ r) {y : Roots Cl} (m : ‖y‖ < R)
    (q : 0 < θ) (l : r < s) : ∀ᶠ k in atTop, ∀ᶠ D in atTop, test ((a k D).mat y) Y θ ≤ s := by
  obtain ⟨Q, m, lQ⟩ := exists_between m
  have pQ := (norm_nonneg _).trans_lt m
  have pos := NeZero.pos ℓ
  obtain ⟨ρ, l, l'⟩ := exists_between l
  obtain ⟨t, pt, far⟩ := Metric.eventually_nhds_iff.1 (eventually_nhdsWithin_iff.1 far)
  obtain ⟨⟨ε, pε, lε, le⟩, δ, pδ, har⟩ := And.intro (Sheets.exists_slack l') (L.harnack R1 pQ lQ Y)
  obtain ⟨c, graph, pc⟩ := ((L.near_graphs p (sub_pos.2 l) 0).and self_mem_nhdsWithin).exists
  obtain ⟨S, deep, zero⟩ := Sheets.exists_graphs 0 pδ pc q pε lε pQ (graph.and
    ((tendsto_pow_atTop_nhds_zero_of_lt_one (by simp) (inv_lt_one_of_one_lt₀ Bop.one_lt)).eventually_lt_const pt)).frequently
  filter_upwards [har, zero, Sheets.eventually_level_mem pQ, Sheets.eventually_level_onto pQ (lQ.trans R1),
    S.eventually_all.2 fun j m => (deep j m).1] with k har zero mem onto graph
  obtain ⟨Θ, zero, graph⟩ := (zero.and (S.eventually_all.2 graph)).exists
  filter_upwards [S.eventually_all.2 graph, eventually_ge_atTop Θ] with D graph o
  obtain ⟨T, har, e⟩ := har D
  refine e .. ▸ (zero T ρ (har Θ o) (fun j m u n v pr z mz d => ?_) _ ((mem y).2 m.le)).trans le
  obtain ⟨y, l, rfl⟩ := onto z mz
  obtain ⟨w, n, -, H⟩ := graph j m u n v pr y (l.trans lQ.le) d
  linarith [e Θ y, H Y, @far w (by simpa [n] using (deep j m).2) (norm_pos_iff.1 (by rw [n]; positivity))]

theorem lower (L : IsLine K R i a f) (R1 : R < 1) (p : 0 < h) {u : ℚ_[Datum.ℓ]} (z : u ≠ 0) (deep : ‖u‖ ≤ (Datum.ℓ : ℝ)⁻¹ ^ i) (inner : ‖u • (Roots.unity : Roots Cl)‖ < R)
    (far : r ≤ 1 - (config K ((f u (-h)).mat ())).count Y) {y : ℕ → Roots Cl} {Q δ : ℝ}
    (o : Q < R) (m : ∀ j, ‖y j‖ ≤ Q) (d : 0 < δ) (sep : Pairwise fun i j => δ ≤ ‖y i - y j‖) (l : s < r) :
    ∃ θ > 0, ∀ᶠ k in atTop, ∀ᶠ D in atTop, ∃ j, s ≤ test ((a k D).mat (y j)) Y θ := by
  obtain ⟨Q', lt, lQ⟩ := exists_between (max_lt o inner)
  rw [max_lt_iff] at lt
  have pQ := (norm_nonneg _).trans_lt lt.2
  have pos := NeZero.pos ℓ
  obtain ⟨ρ, l, l'⟩ := exists_between l
  obtain ⟨ρ', l', l''⟩ := exists_between (l'.trans_le far)
  obtain ⟨⟨ε, pε, lε, le⟩, t, pt, har⟩ := And.intro (Sheets.exists_slack l) (L.harnack R1 pQ lQ Y)
  obtain ⟨_, ⟨θ, pθ, η, pη, near⟩, far⟩ := ((L.near h p u z deep inner _ (sub_pos.2 l')).and ((tendsto_test _ Y).eventually_const_lt l'')).exists
  obtain ⟨E, H, lE⟩ := ((Sheets.exists_thick_spread d).and (eventually_ge_atTop t)).exists
  have pE := pt.trans_le lE
  refine ⟨32 * θ * E / (ε ^ 2 * t), by positivity, ?_⟩
  filter_upwards [har, near, H, Sheets.eventually_level_mem pQ] with k har near H mem
  filter_upwards [near, eventually_ge_atTop (32 * θ * E / (ε ^ 2 * t))] with D near o
  obtain ⟨T, har, e⟩ := har D
  by_contra! no
  have := har _ o pθ pε lε (by gcongr) (le_of_eq (by field_simp)) (H cofinite y _ (fun a => (eventually_cofinite_ne a).mono fun _ n => sep n)
    (.of_forall fun j => ⟨(mem _).2 ((m j).trans lt.1.le), (e ..).trans_le (no j).le⟩)) _ ((mem _).2 lt.2.le)
  linarith [e θ (u • .unity), near (u • .unity) (by simpa using pη.le) Y]

end SteinbergForms.Local.IsLine
