import Gln.GaussianModel.RankTwo.Congruence.Fibre.GaussFibre.Lines.Defs
import Gln.GaussianModel.RankTwo.Congruence.Fibre.GaussFibre.Lines.WindowFilling.ThinLayers
import Gln.GaussianModel.RankTwo.Congruence.Fibre.GaussFibre.Lines.WindowFilling.FirstLayer
import Gln.GaussianModel.RankTwo.Points.Grid.Filling.RectangleFilling
import Gln.GaussianModel.RankTwo.Points.Rows.Algebraic

noncomputable section
namespace RankTwoForms.Congruence.Fibre.Lines.Thin
open GaussianFoundations GaussianFoundations.Galois Maass Planes Lin.Sub ValuedField Filter Topology Finset Points Points.Grid Component.JetRanks
variable {τ : Scale} {L : Lin} [World L] [Sheaves L] [Places L] {W : AllFields τ L} {F : Far W} [F.Principal] [Countable F.I] {V : Samp F.K F.Pt}
  {B : F.Pt → F.K.Sub Unit} {v a w η : ℝ} {r m : ℕ}

theorem eventually_column [HasLim B] (h : FillsRows F (levels W) (sampledSystem₂ ⊤ B) w η) (l : r ≤ w) (p : 0 ≤ η) (one : η ≤ 1) (x : Axes F) (off : ∀ z, On x.sitesᶜ (B z)) :
    ∀ᶠ M in atTop, ∀ [NeZero M], ∀ᶠ u in atTop, (r - η) * F.w (sampledSystem₂ ⊤ B).rank ≤ M * drawMean F fun ω =>
      exc (red ((plane M x.P x.disjoint).fst.polys (1 / M))) (univ.inf fun y =>
        red ((plane M x.P x.disjoint).fst.zeros (ω.rows (r * u) y ·.1) (M * u)) ⊔ red (B (F.point ω.1.1 (ω.rows (r * u) y) ω.2))) := by
  obtain ⟨g, e⟩ := x.copy
  have copy : IsCopy F (levels W) (sampledSystem₂ ⊤ B) ⊤ fun z => perm g⁻¹ (B z) := ⟨inferInstance, by simp, fun z => by
    have : On (g '' (levels W).sites)ᶜ (B z) := On.mono (off z) (Set.compl_subset_compl.2 (by rw [Axes.sites, e]; exact Set.subset_union_right))
    simpa [on_perm, Equiv.image_eq_preimage_symm] using this, by simp, by simpa using sampled_perm g⁻¹ ⊤ B⟩
  filter_upwards [h copy] with M h _
  have pos := NeZero.pos M
  filter_upwards [(tendsto_id.const_mul_atTop' pos).eventually h, eventually_gt_atTop 0] with u h q
  refine le_trans (le_of_eq (by push_cast [id]; field_simp)) ((h (r * u) (by push_cast [id]; grw [← l]; linarith)).trans ?_)
  refine le_trans (b := drawMean F fun ω => fibreRank F (levels W) M (M * u) (fun i => F.p i * M) η ⊤ (ω.rows (r * u)) fun y =>
    perm g⁻¹ (B (F.point ω.1.1 (ω.rows (r * u) y) ω.2))) (le_of_eq ?_) ?_
  · simp only [← F.slope.sequence_apply]; unfold Draw.rows; simp [drawMean]
  simp only [fibreRank, Weight.const_mul]; gcongr _ * ?_; refine Weight.mono _ fun ω => ?_
  simp only [fun y : F.I → ℕ => plane_zeros M x.P x.disjoint (y ·) (M * u), map_natCast]
  have le : (plane M x.P x.disjoint).fst.polys (η / M) ≤ (plane M x.P x.disjoint).fst.polys (1 / M) := Rep.space_mono _ (.of_forall fun j _ k =>
    mem_range_cutAt.2 fun i l => mem_range_cutAt.1 k i (le_trans (by gcongr) l))
  refine le_trans (le_of_eq ?_) (excess_mono₃ (Lax.mono _ le) le_rfl)
  rw [plane_polys _ _ _ (by positivity), e, ← (perm g).excess_hom_eq]; simp [Function.comp_def]

theorem fills_of (pr : 0 < r) (pm : 0 < m) (pv : 0 < v) (p : 0 < η) (one : η ≤ 1) (pa : 0 < a) (thin : a ≤ 1) (rank : ∀ z, V.rank z = v)
    (row : F.Algebraic F.typicalPt V.kernel (η * a * v)) (column : FillsRows F (levels W) V w η) (l : r ≤ w)
    (steady : (F.lattice fun l => F.slope fun y => F.slope fun x => F.slope fun x' =>
      excMod (3 * a) (V.kernel (F.point l y x)) (V.kernel (F.point l y x'))) ≤ η * v) : Fills F V v r m (21 * η) := by
  rintro B _ rfl
  have mean : F.w (sampledSystem₂ ⊤ B).rank = v := (F.w.congr rank).trans (by simp)
  obtain ⟨g, -, e⟩ := Samp.exists_perm ⊤ B
  simp only [e, excMod_perm, top_inf_eq] at steady; simp only [Far.algebraic_samp_kernel_iff, top_inf_eq] at row
  replace rank (z : _) : rk (B z) = 1 - v := by simp [← rank z, exc]
  have prime : ∀ᶠ i in F.𝒰, Associated (-LocalRingAtPrime.dir (F.p i)) (F.p i : ℕ) := .of_forall fun _ => .neg_left (LocalRingAtPrime.associated_dir _)
  have r₁ : (1 : ℝ) ≤ r := mod_cast pr
  have m₁ : (1 : ℝ) ≤ m := mod_cast pm
  obtain ⟨S, cS, -, on⟩ := exists_common_sites ⊤ B
  filter_upwards [show ∀ᶠ x in axes F, Disjoint x.sites S from mem_iInf_of_mem ⟨S, cS⟩ (mem_principal_self _)] with x d
  have off (z : _) : On x.sitesᶜ (B z) := by sites
  filter_upwards [tendsto_natCast_atTop_atTop.eventually_ge_atTop (m + 1 : ℝ), eventually_gt_atTop 0] with D big pD
  filter_upwards [(tendsto_inv_atTop_nhdsGT_zero.comp tendsto_natCast_atTop_atTop).eventually
    (eventually_count x.P x.disjoint prime off row (.of_forall rank) D pa.le (η := η * a * v) (by positivity)),
    tendsto_inv_atTop_nhds_zero_nat.eventually_le_const (mul_pos p pa), eventually_gt_atTop 0] with q count fine pq
  filter_upwards [eventually_column column l p.le one x off] with M fill _
  filter_upwards [fill, eventually_gt_atTop 0] with u fill pu
  have pM := NeZero.pos M; have : NeZero (D * q) := .of_pos (by positivity)
  have mass : (D * q : ℕ) * (q : ℝ)⁻¹ = D := by push_cast; field_simp
  have fine' := fine.trans (mul_le_of_le_one_left pa.le one)
  have few : ⌈a * q⌉₊ * (q : ℝ)⁻¹ ≤ 2 * a := by grw [Nat.ceil_lt_add_one (by positivity), add_mul, one_mul, mul_inv_cancel_right₀ (by positivity)]; linarith
  let f : Fin ⌈a * q⌉₊ ↪ Fin (D * q) := Fin.castLEEmb (Nat.ceil_le.2 (by push_cast; gcongr; linarith))
  let G := x.mesh r D q M u B; let A (ω : Draw F) (y) := B (F.point ω.1.1 (ω.rows (r * u) y) ω.2)
  let T (y ω) := ((G ω).disc y).count (Fin (2 * D)) (ball 0) a + (3 * (q : ℝ)⁻¹ * ∑ c, excMod (3 * a) ((G ω).A y (f c)) (A ω y) + v * (q : ℝ)⁻¹)
  have bdd (y) : Bdd (T y) := by simp only [T, excMod_eq_excess _ _ (by positivity : 0 < 3 * a)]; fun_prop
  have first (y) : drawMean F (T y) ≤ a * v * (1 + 9 * η) := by
    have s (c) : (drawMean F fun ω => excMod (3 * a) ((G ω).A y c) (A ω y)) ≤ η * v := by
      refine le_trans (le_of_eq (Weight.congr F.lattice fun l => ?_)) steady
      have at' {n} (k : Fin n) (f) : (F.slope.sequence fun s => f (s k)) = F.slope f := (F.slope.sequence_apply fun s => f (s k)).trans (F.slope.pow_eval f k)
      exact .trans (Weight.congr F.slope.sequence fun s => at' c fun x => F.slope fun x' => excMod (3 * a) (B (F.point l (s y) x)) (B (F.point l (s y) x')))
        (at' y fun y => F.slope fun x => F.slope fun x' => excMod (3 * a) (B (F.point l y x)) (B (F.point l y x')))
    simp only [T, Weight.map_add, Weight.const_mul, Weight.map_sum, Weight.const, Weight.IsMean.mass_eq, one_mul]
    have c : (drawMean F fun ω => ((G ω).disc y).count (Fin (2 * D)) (ball 0) a) ≤ _ := count M (M * u) (r * u) (D * q) (Fin (2 * D)) y mass.le (by simp; linarith)
    grw [c, sum_le_card_nsmul _ _ _ fun c _ => s (f c), card_fin, nsmul_eq_mul]
    linear_combination 3 * η * v * few + v * fine
  have key (ω) (_ : (G ω).Good) : r * v * (m - (q : ℝ)⁻¹) / M - (G ω).rank (Fin m) ((G ω).window (Fin (2 * D)) (Fin m) 0) (1 / M) univ ≤
      ⌈m / a⌉₊ * ((∑ y, T y ω) / (M * u : ℕ) - a * exc (red ((plane M x.P x.disjoint).fst.polys (1 / M)))
        (univ.inf fun y => red ((plane M x.P x.disjoint).fst.zeros (ω.rows (r * u) y ·.1) (M * u)) ⊔ red (A ω y))) := by
    refine le_trans (sub_le_sub_right ?_ _) ((le_rank (G ω) (by rw [Fintype.card_fin, mass]; simp; linarith) (A := A ω) (fun _ => off _) pa.le (by simp; linarith)
      (by simp; linarith) (k := ⌈m / a⌉₊) (by simpa using (div_le_iff₀ pa).1 (Nat.le_ceil _))).trans ?_)
    · grw [← card_nsmul_le_sum _ _ _ fun y _ => le_count ((G ω).disc y) (fun _ => rank _) pv.le (by simpa) (by rw [Fintype.card_fin, mass, Nat.card_fin]; linarith)
        (by rw [Nat.card_fin, Nat.card_fin]; push_cast; linarith)]
      apply le_of_eq; simp; field_simp
    refine mul_le_mul_of_nonneg_left (sub_le_sub_right ?_ _) (by simp); gcongr with y
    exact add_le_add (Disc.count_ball _ pa.le).ge (by
      simpa only [plane_unit, mul_one] using rankModulo_rel_le_sum_excMod (κ := Fin (2 * D)) ((G ω).disc y) (A := A ω y) (off _) (rank _) f pa
        ((le_mul_inv_iff₀ (by positivity)).2 (Nat.le_ceil _)) few fine' (by simp; linarith))
  clear_value T
  replace key := (drawMean F).mono_ae ((Component.JetRanks.ae_good M x.P x.disjoint (M * u) (r * u) (D * q) prime off (by positivity : 0 < (q : ℝ)⁻¹)).mono key)
  simp only [Weight.map_sub, Weight.const_mul, Weight.div_const, Weight.map_sum, Weight.const, Weight.IsMean.mass_eq, one_mul, A] at key
  rw [mean, ← div_le_iff₀' (by positivity)] at fill
  grw [← fill, sum_le_card_nsmul _ _ _ fun y _ => first y, show #(univ : Finset (Fin (r * u))) • (a * v * (1 + 9 * η)) / (M * u : ℕ) - a * ((r - η) * v / M) ≤
    10 * η * a * v * r / M by simp only [card_fin, nsmul_eq_mul, Nat.cast_mul]; field_simp; nlinarith,
    Nat.ceil_le_two_mul (by rw [le_div_iff₀ pa]; linarith), fine, sub_le_comm] at key
  grw [← key]; field_simp; nlinarith

end RankTwoForms.Congruence.Fibre.Lines.Thin
