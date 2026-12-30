import Gln.GaussianModel.SteinbergForms.Canonical.LimitFibre.Connectedness.VanishingForm
import Gln.GaussianModel.SteinbergForms.Canonical.LimitFibre.Connectedness.NonSplitting

noncomputable section
namespace SteinbergForms.Canonical.Graph
open GaussianFoundations Maass RankTwoForms ValuedField Filter Topology MeasureTheory
open Filling hiding pw
open SteinbergRankThree (Bop)
open SteinbergRankThree.Bop (Deep)
open SteinbergRankThree.Datum (ℓ)
open SteinbergRankThree.Half (Cl)
open Leaf (Roots Shtuka pw)
open Cover.Points (Tubular level label At Core OfLabels tendsto_coords)
open scoped NNReal MatrixGroups Pointwise
variable [SteinbergRankThree.Datum] {n j : ℕ} [n.AtLeastTwo] {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [T2Space G] {Γ : Subgroup (G × SL(n, ℚ_[ℓ]))}
  {B : Set (G × SL(n, ℚ_[ℓ]))}

variable (n j) in
abbrev labels : OpenSubgroup SL(n, ℚ_[ℓ]) := ⟨level n {j}, Cover.Points.isOpen_level⟩

theorem isCompact_labels : IsCompact (labels n j : Set SL(n, ℚ_[ℓ])) := ((IsClosed.isClosedEmbedding_subtypeVal (X := Fin n → Fin n → ℚ_[ℓ])
  (isClosed_eq (Continuous.matrix_det continuous_id) continuous_const)).isCompact_preimage (isCompact_univ_pi fun a => isCompact_univ_pi fun b =>
    isCompact_closedBall 0 (‖Cover.Points.step j b‖ / ‖Cover.Points.step j a‖))).of_isClosed_subset (labels n j).isClosed fun _ m a _ b _ =>
      mem_closedBall_zero_iff.2 ((le_div_iff₀' (by simp)).2 ((norm_mul ..).ge.trans (m.1 j (by simp) a b)))

omit [TopologicalSpace G] [IsTopologicalGroup G] [T2Space G] in
theorem Stable.ofLabels (h : Stable Γ (labels n j) B) : OfLabels Γ {j} (· ∈ B) := fun γ a u b w => propext ⟨Function.mtr (h.compl γ a u b w), h γ a u b w⟩

theorem Embeds.exists_sparse (L : Embeds Γ) {C} (c : IsCompact C) (w : G × SL(n, ℚ_[ℓ])) :
    ∃ B ∈ 𝓝 w, Stable Γ (labels n j) B ∧ ∀ᶠ g in 𝓝 1, ∀ z ∈ B, ∀ u ∈ C, z * (g, u) ∈ B → u ∈ labels n j := by
  have := L.discrete
  have o := ((Subgroup.isClosed_of_discreteTopology : IsClosed (Γ : Set (G × SL(n, ℚ_[ℓ])))).isClosedMap_subtype_val _ (isClosed_discrete ({1}ᶜ : Set Γ))).isOpen_compl
  have k := isCompact_labels (n := n) (j := j)
  have H := (c.prod (k.prod k)).eventually_forall_of_forall_eventually (x₀ := ((1 : G), w.1, w.1))
    (P := fun g u => (g.2.2, w.2 * u.2.2) * (g.1, u.1)⁻¹ * (g.2.1, w.2 * u.2.1)⁻¹ ∉ Subtype.val '' ({1}ᶜ : Set Γ)) fun u _ =>
      (o.preimage (by fun_prop)).mem_nhds fun ⟨γ, ne, e⟩ => ne (Subtype.ext (L.free _ γ.2 (by simp [e])))
  rw [nhds_prod_eq, nhds_prod_eq] at H
  obtain ⟨⟨N, Z⟩, m, H⟩ := ((𝓝 (1 : G)).basis_sets.prod (𝓝 w.1).basis_sets.prod_self).eventually_iff.1 H
  refine ⟨tile Γ _ Z w.2, mem_of_superset (prod_mem_nhds m.2 (smul_mem_nhds_self.2 (labels n j).mem_nhds_one)) (Set.subset_mul_right _ Γ.one_mem), stable_tile,
    mem_of_superset m.1 fun g i z a u mu b => ?_⟩
  obtain ⟨⟨γ, p, a, x⟩, δ, q, b, y⟩ := And.intro (mem_tile.1 a) (mem_tile.1 b)
  obtain rfl : δ = γ := by_contra fun e => H (x := (g, _, _)) ⟨i, a, b⟩ (u, _, _) ⟨mu, x, y⟩
    ⟨⟨_, mul_mem q (inv_mem p)⟩, by simpa [mul_inv_eq_one], Prod.ext (by simp [mul_assoc]) (by simp [mul_assoc])⟩
  simpa [mul_assoc] using mul_mem (inv_mem x) y

variable [LocallyCompactSpace G] [SecondCountableTopology G]

theorem Embeds.exists_inside (L : Embeds Γ) (s : Stable Γ (labels n j) B) {w} (m : B ∈ 𝓝 w) : ∃ A, IsOpenNullBoundary Γ A ∧ Stable Γ (labels n j) A ∧ A ∈ 𝓝 w ∧ closure A ⊆ B := by
  let _ := borel G; have : BorelSpace G := ⟨rfl⟩; have := L.discrete
  obtain ⟨Z, i, o, cZ, -, null, small⟩ := L.exists_tile .haar (isCompact_labels (j := j)) w ((Continuous.prodMk_left w.2).tendsto w.1 m)
  have o : IsOpen (tile Γ (labels n j) Z w.2) := (o.prod ((labels n j).isOpen.smul _)).mul_left
  exact ⟨_, ⟨o, ⟨_, stable_tile⟩, fun k => (null k).mono fun _ h => by simpa [o.frontier_eq]⟩, stable_tile, o.mem_nhds (mem_tile.2 ⟨1, one_mem _, by simpa⟩),
    (closure_minimal (Set.mul_subset_mul_left (Set.prod_mono_left subset_closure))
      (Subgroup.isClosed_of_discreteTopology.mul_right_of_isCompact (cZ.prod (isCompact_labels.smul w.2)))).trans fun _ m =>
        let ⟨_, c, x, y⟩ := mem_tile.1 m; by_contra (s.compl.slice c y · (small x))⟩

variable {I O : Type} {𝒰 : Ultrafilter I} {K : Lin} [Tensor K] [ValuedField K] {V : ValuedPow 𝒰 1 K} {out : I → O} {y : O → Roots Cl} {Y : Filled Γ V out y}

omit [n.AtLeastTwo] in
theorem power {Y : Fibre n K} {D e} (m : e ∈ Y.forms D) (k : ℕ) :
    e ^ k ∈ Y.forms (k • D) ∧ ∀ x, (∀ t, Deep t (e x) → Deep (k * t) (e x ^ k)) ∧ ((e x).lattice = ball 0 → ∀ {t c}, Deep t (e x ^ k * c) → Deep t c) := by
  induction k with
  | zero => simpa using Y.one_mem le_rfl
  | succ k h =>
    simp only [pow_succ, succ_nsmul, mul_assoc]
    refine ⟨Y.mul_mem h.1 m, fun x => ⟨fun t d => ((h.2 x).1 t d).mul d (by simp [add_mul]), fun u t c d => ?_⟩⟩
    obtain ⟨v, l, -, inv⟩ := Bop.exists_inverse_of_lattice u
    simpa [← mul_assoc, inv] using (Bop.deep_iff.2 l.le).mul ((h.2 x).2 u d) le_rfl

omit [SecondCountableTopology G] in
theorem deep_off (t : Tubular Y {j}) (s : Stable Γ (labels n j) B) (o : IsOpen B) {w f v} (int : Y.Integral (.std n w) f)
    (h : ∀ᶠ x in (Cover.Points.deep Y.toric 0).mean.ae, label Y {j} x ∉ B → Deep v (f x)) {ρ} (pos : ∀ k, 0 < (ρ k : ℝ)) :
    ∀ᶠ x in Y.large, Sits Y.toFibre ρ x → (¬∃ w ∈ closure B, At Y {j} x w) → Deep v (f x) := by
  obtain ⟨e, i, -, H⟩ := t.exists_label s.closure.compl.ofLabels isClosed_closure.isOpen_compl Set.countable_empty
  obtain ⟨k, big⟩ := exists_lt_nsmul (inv_pos.2 Leaf.ell_gt_zero) v
  obtain ⟨m, P⟩ := power i.mem k
  replace m := Y.mul_mem m int.mem; rw [Cover.Points.poles, ← map_nsmul, ← map_add] at m
  have low := (vanishes_line Y.toric (ρ := 0) (v := v) m).2 <| by
    filter_upwards [h, t.core (.inl rfl), sits _ _, Frames.List.ae_le _ (H.and (int.lattice_le.and ord_sits))] with x h c s ⟨H, int, ord⟩
    by_cases b : label Y {j} x ∈ B
    · exact Deep.mul ((P x).1 _ (Bop.deep_iff.2 (((H c).2 _ (t.at_label c)).2 (by simpa using o.subset_interior_closure b)))) (Bop.deep_iff.2 int)
        (by simpa [weight_std, ord s] using big.le)
    · exact Deep.mul ((P x).1 _ (Bop.deep_iff.2 (H c).1)) (h b) (by simp)
  simp only [Cover.Points.deep, Pi.zero_apply, ite_self] at low; erw [Y.toric.vertex_zero] at low
  filter_upwards [low.le, H, ord_sits, tendsto_coords Y, eventually_corner (k := 0)] with x low H ord T corner s far
  have zero (k) : Y.ord x (.coord k 0) = 0 := by simp [ord s, (pos k).le]
  have c : Core Y {j} x := ⟨T.1, fun k => by simpa [zero] using T.2 k 0, fun a m => tendsto_const_nhds.congr' (by
    filter_upwards [t.kind_base T.1, corner.2 fun k => ⟨zero k, by simp +contextual [ord s, pos]⟩] with i k c
    exact (Cover.Points.incidence_eq_one (k a m).1 (Fin.forall_fin_two.2 ⟨(c · · |>.1), (c · · |>.2)⟩) a).symm)⟩
  exact (P x).2 ((H c).1.antisymm (((H c).2 _ (t.at_label c)).1 fun m => far ⟨_, m, t.at_label c⟩))
    (low.trans (by simp [Frames.List.weight, weight_std, zero, Y.gauss_metric]))

variable (j) in
theorem joined_of_sparse (big : (10 * n) ^ 6 ≤ ℓ) (L : Embeds Γ) : ∃ C, IsCompact C ∧ ∃ E, ∃ κ > 0, ∀ {B₁ B₂ B : Set _}, (∀ᶠ g in 𝓝 1, ∀ z ∈ B₁, ∀ u ∈ C, z * (g, u) ∈ B₁ → u ∈ labels n j) →
    IsOpen B₂ → Stable Γ (labels n j) B₂ → closure B₂ ⊆ B₁ → IsOpenNullBoundary Γ B → Stable Γ (labels n j) B → closure B ⊆ B₂ → Nearby j Γ fun Y M =>
      Tubular Y {j} → ∀ Z : Y.Pt → Bool, (∀ᶠ x in Y.gauss.mean.ae, Z x → label Y {j} x ∈ B) → Y.Joined Z E κ M := by
  let _ := borel G; have : BorelSpace G := ⟨rfl⟩
  obtain ⟨⟨c, loss⟩, s₀, nigh⟩ := And.intro (exists_loss n j) (exists_isNearGraph big (det_step (j := j)) univ_mem)
  obtain ⟨s, ls, wide⟩ := exists_ge_ge (s₀ + 1) (2 * (8 * (n + c + 10 + 1)))
  obtain ⟨C, cC, loss⟩ := loss (s + 2)
  obtain ⟨r₀, loss⟩ := eventually_atTop.1 loss
  have one : (1 : ℝ) ≤ (ℓ ^ j : ℕ) := Nat.one_le_cast.2 NeZero.one_le
  refine ⟨C, cC, 5 • (2 * 1 : ℝ) • Divisor.term (ℓ ^ j) 0, (64 * (ℓ ^ j : ℕ))⁻¹, by positivity, fun {B₁ B₂ B} sparse o₂ s₂ l₂ neat st sub => ?_⟩
  filter_upwards [eventually_isNearGraph big (det_step (j := j)) (labels n j).mem_nhds_one, tendsto_nat_floor_atTop.eventually_ge_atTop (r₀ + 4 * s + 20), eventually_ge_atTop 0]
    with M ⟨s', U', le, c', deep, nigh'⟩ large pM I O 𝒰 _ K _ _ V _ out y Y bumps circle t Z side
  replace circle : Circle 𝒰 (fun i => (fold n j).det • y (out i)) M := by simpa [Cover.Points.step] using circle
  replace nigh' := nigh' bumps circle
  have gauss : Cover.Points.deep Y.toric 0 = Y.gauss := by simpa [Cover.Points.deep] using! Y.toric.vertex_zero
  obtain ⟨e, int, unit, far⟩ := nigh'.exists_cut L c' (A := (closure B)ᶜ) ⟨isClosed_closure.isOpen_compl, ⟨_, st.closure.compl⟩, fun k => (neat.2.2 k).mono fun _ =>
    mt fun m => frontier_closure_subset (frontier_compl (closure B) ▸ m)⟩ fun γ a u b => st.closure.compl γ a u (le b)
  obtain ⟨me, P⟩ := power int.mem 5
  refine ⟨_, me, ?_, fun θ pθ f integral low => ?_⟩
  · filter_upwards [unit, side, gauss ▸ t.core (.inl rfl), Y.gauss.ae_le (far.and int.lattice_le)] with x u side c h
    simp only [weight_term, u.1, mul_zero, add_zero, sub_zero] at h
    split_ifs with z; swap; · exact ((P x).1 _ (Bop.deep_iff.2 h.2)).mono (by simp)
    exact ((P x).1 _ (h.1 fun w s => by
      simpa using neat.1.subset_interior_closure ((t.apply_eq st.ofLabels (t.at_label c) (s.toAt t c nigh'.big)).mp (side z)))).mono (by push_cast; linarith)
  obtain ⟨r, floor, lr, lo⟩ : ∃ r, ⌊M⌋₊ = r + s + 2 + 1 ∧ r₀ ≤ r ∧ 2 * s + 8 < r := ⟨⌊M⌋₊ - s - 3, by omega⟩
  obtain ⟨l, a, b⟩ : ∃ l, r + s + 2 ≤ n * l + n ∧ n * l ≤ r + s + 2 := ⟨_, (Nat.lt_mul_div_succ _ (NeZero.pos n)).le, Nat.mul_div_le ..⟩
  rw [Nat.floor_eq_iff pM, Nat.cast_succ] at floor
  have range : M ∈ Set.Icc ((r + s + 2 : ℕ) + 1 : ℝ) ((r + s + 2 : ℕ) + 2) := ⟨floor.1, by linarith⟩
  obtain ⟨U, -, cU, nigh⟩ := nigh r s ls lo
  replace nigh := nigh M range bumps circle
  choose N hN close using fun x : G × SL(n, ℚ_[ℓ]) =>
    (eventually_prod_self_iff (r := fun g h => ∀ z ∈ B₁, ∀ u ∈ C, z * (g⁻¹ * h, u) ∈ B₁ → u ∈ labels n j)).1 (nhds_prod_eq (x := x.1) (y := x.1) ▸
    (Continuous.tendsto' (f := fun g : G × G => g.1⁻¹ * g.2) (by fun_prop) (x.1, x.1) 1 (by simp)).eventually sparse)
  choose T mT oT cT free _ small using fun x => L.exists_tile .haar cU x (hN x)
  choose v g mg H using fun x => nigh.exists_coordinate (c := c) (circle.dist range) a b (by omega) (B := closure B₂)
    (fun γ m w h => by simpa [Prod.mk_one_one] using s₂.closure γ m 1 (one_mem _) w h) (oT x) (cT x) (free x) (fun z z' ⟨p, g, i, u, q, m⟩ ⟨p', g', i', u', q', m'⟩ =>
      have h := loss r lr b p p' q q'; h.2 (close x g (small x i) g' (small x i') _ (l₂ m) _ h.1 (by simpa [mul_assoc] using l₂ m'))) pθ
  obtain ⟨D, cD, back⟩ := L.compact
  obtain ⟨S, cover⟩ := cD.elim_finite_subcover (fun x => tile Γ U (T x) x.2) (fun x => ((oT x).prod (U.isOpen.smul _)).mul_left) fun x _ =>
    Set.mem_iUnion.2 ⟨x, mem_tile.2 ⟨1, one_mem _, by simp [mT]⟩⟩
  replace H (x) := (H x).mono fun _ h t => @h t (8 * (n + c + 10 + 1)) (by positivity) (mod_cast wide)
  refine spread Y.toric (l := l) (e := fun x : S => g x) (c := n + c + 10) ⟨Y.size_zero, circle.size range (by omega)⟩ one pθ (by positivity) rfl
    (by rify at b; push_cast at floor; linarith) (by rify at a lo wide; push_cast at floor; linarith [c.cast_nonneg (α := ℝ), n.cast_nonneg (α := ℝ)]) integral
    (deep_off t s₂ o₂ integral ?_ (Fin.forall_fin_two.2 ⟨one_pos, by dsimp; positivity⟩))
    (fun x => ⟨⟨_, mg x⟩, (H x).mono fun _ h t s => ⟨(h t s).1, fun e ⟨w, a, b⟩ => (h t s).2.1 e w a b⟩⟩) ?_
  · filter_upwards [gauss ▸ unit.and low, t.core (.inl rfl)] with x ⟨⟨_, ⟨w, s⟩, u⟩, low⟩ c far
    exact (P x).2 (u w (fun m => far ((t.apply_eq s₂.ofLabels (t.at_label c) (s.toAt t c nigh'.big)).mpr (sub m))) s) low
  filter_upwards [eventually_all.2 fun x : S => H x, eventually_corner (k := 0), nigh.log_entry (circle.dist range)] with x H corner co s
  obtain ⟨w, spot⟩ := nigh.exists_spot corner.1 (corner.2 (co s (Fin.forall_fin_two.2 ⟨one_pos, by dsimp; positivity⟩)).1)
  obtain ⟨γ, m, i⟩ := back w
  obtain ⟨α, h, i⟩ := Set.mem_iUnion₂.1 (cover i)
  exact ⟨⟨α, h⟩, (H _ _ s).2.2 rfl w spot (by simpa [Prod.mk_one_one] using stable_tile _ (inv_mem m) 1 (one_mem _) _ i)⟩

variable (j) in
theorem exists_joined (big : (10 * n) ^ 6 ≤ ℓ) (L : Embeds Γ) (w : G × SL(n, ℚ_[ℓ])) : ∃ B ∈ 𝓝 w, OfLabels Γ {j} (· ∈ B) ∧ ∃ E, ∃ κ > 0, Nearby j Γ fun Y M =>
    Tubular Y {j} → ∀ Z : Y.Pt → Bool, (∀ᶠ x in Y.gauss.mean.ae, Z x → label Y {j} x ∈ B) → Y.Joined Z E κ M := by
  obtain ⟨C, cC, E, κ, p, h⟩ := joined_of_sparse j big L
  obtain ⟨B₁, m₁, s₁, sparse⟩ := L.exists_sparse (j := j) cC w
  obtain ⟨B₂, ⟨o₂, -⟩, s₂, m₂, l₂⟩ := L.exists_inside s₁ m₁
  obtain ⟨B, neat, st, mem, sub⟩ := L.exists_inside s₂ m₂
  exact ⟨B, mem, st.ofLabels, E, κ, p, h sparse o₂ s₂ l₂ neat st sub⟩

end SteinbergForms.Canonical.Graph
