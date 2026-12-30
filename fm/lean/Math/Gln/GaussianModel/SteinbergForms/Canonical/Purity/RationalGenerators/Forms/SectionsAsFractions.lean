import Gln.GaussianModel.SteinbergForms.Canonical.Purity.RationalGenerators.Forms.WidthLowering
import Gln.GaussianModel.SteinbergForms.Canonical.Purity.RationalGenerators.Forms.MonomialGenerators

namespace SteinbergForms.Canonical
open GaussianFoundations GaussianFoundations.Galois Maass RankTwoForms ValuedField Lin.Sub Filter Topology Filling Generators
open Cover.Lengths (Reads value)
open SteinbergRankThree (Bop)
open Filling.Divisor (std)

variable {n : ℕ} [n.AtLeastTwo] {w : Fin 2 → ℝ} {θ ρ e D δ η : ℝ} {ι κ : Type} [Fintype ι] [Fintype κ]

theorem Generators.exists_numerator {K : Lin} [Tensor K] [ValuedField K] [SteinbergRankThree.Datum] {Y : Fibre n K} {u f φ Z X} {g : K.Map Unit κ} {h : Y.Pt → K.Map Unit Unit} (r : Reads Y Z X)
    (few : HasFewSections₂ Y ⊤ Z (std n u) ρ e) (vf : Valued Y f φ) (low : Lowers Y X φ (u + w) u) (ig : g.act (ball 0) ≤ ball 0) (og : On Y.sitesᶜ g.graph)
    (ih : ∀ y, (h y).act (ball 0) ≤ ball 0) (near : (Y.gauss.mean fun y => 2 * exc (g - (f y).comp (h y)).range (Z y) + rk ((f y).preimage (Z y))) + e ≤ δ)
    (pu : ∀ k, 0 < u k) (pw : 0 ≤ w) (pθ : 0 < θ) (pδ : 0 < δ) : ∃ c s : Y.Pt → Bop K, (Y.Integral (std n u) c ∧ Off Y.sites c) ∧ (Y.Integral (std n (w + u)) s ∧ Off Y.sites s) ∧
      size Y θ (fun y => Bop.val (s y) - (h y).comp (Bop.val (c y))) ≤ 3 * (θ * δ) ∧
      rk (Y.frame (std n u)) * (θ - size Y θ (Bop.val <| c ·) - θ * δ) ≤ θ * (ρ - (1 - 2 * δ) * rk (Y.frame (std n (u + w)))) := by
  classical
  obtain ⟨J, _, a, ha, big⟩ := exists_generating (Y := Y) pu pw pθ.le
  obtain ⟨G, _, Γ, rG, out, rank, jets⟩ := (add_zero u).symm ▸ (((Lowers.const ig og).comp (.ofMat .fst) bot_le).add ((low.comp (ha.lowers u) bot_le).comp (.ofMat .snd) bot_le)).hasFewSections_preimage
    (((Valued.const ig og).comp (.ofMat .fst)).add ((vf.comp ha.valued).comp (.ofMat .snd))) r few
  have mat {ι : Type} [Fintype ι] (f : Mat ι (Unit ⊕ J)) := exists_isMat (Y := Y) (φ := .ofMat f) (by simpa using map_le_iff.2 (ball_le_comap ..)) (Class.HasMap.ofMat _)
  obtain ⟨i, hi, ei⟩ := mat .inl; obtain ⟨j, hj, ej⟩ := mat .inr
  let P y : K.Map (Unit ⊕ J) Unit := (h y).comp (.ofMat .fst) + (valueAt a y).comp (.ofMat .snd)
  have int : ∀ᶠ y in Y.gauss.mean.ae, (P y).act (ball 0) ≤ ball 0 := ha.valued.1.mono fun y i => (act_add_le ..).trans (by simp [act_comp, i, ih])
  obtain ⟨c, s, fc, fs, small, unit⟩ := exists_fraction (rG.sees θ) pθ (int.mono fun _ => le_pole) hi hj ha pu pw (mul_pos pθ pδ) (Γ := Γ) (ρ := ρ) (by simpa [tens] using rank)
    (fun E => by grw [act_sub, jets, Lax.map_left]; exact left_mono le_sup_right) (by
      grw [← near, ← out, ← Weight.map_add, ← Weight.const_mul]
      refine Y.gauss.mean.mono_ae (int.mono fun y i => ?_)
      have b := (act_mono (P y) (inf_le_left (b := ball θ ⊔ sub (G y)))).trans i
      have k := dist_ker (g.comp (.ofMat .fst) + ((f y).comp (valueAt a y)).comp (.ofMat .snd)) (f y) (P y) (Z y)
      grw [excess_range_le_of_eq_comp (g - (f y).comp (h y)) (.ofMat .fst) _ (by ext1; simp [P]), dist_comm, ← excess_le_dist₂] at k
      grw [← k, add_comm, ← excess_triangle₄, clip_eq_len (le_pole b) le_rfl, len_image _ _ _ (torsion b le_rfl),
        len_mono_right _ (sup_le (act_le_iff.1 (act_ball_le i θ)) ((preact_sub _ ⊥).ge.trans (preact_mono _ (by simp)))) (torsion inf_le_left le_sup_left),
        len_sub_le _ _ _ (G y) pθ.le (by grw [inf_le_left]; simp), len_of_le inf_le_right, zero_add])
    (by simp only [size, show ∀ y, valueAt a y - (P y).comp (valueAt j y) = 0 from fun y => by rw [ej]; ext1; simp [P]]; simp [clip]; positivity)
  exact ⟨c, s, fc, fs, small.trans_eq' (by congr 1; funext y; rw [ei]; ext1; simp [P]), by linarith⟩

namespace Chart
variable (C : Chart n)

structure Basis (D δ : ℝ) (w : Fin 2 → ℝ) (Z : C.Pt → C.K.Sub κ) (τ : C.K.Map Unit κ) (q : C.Fun) : Prop where
  reads : C.Reads Z
  integral (y) : (q y).lattice ≤ ball 0
  unit : ∀ θ ≥ 1, θ - θ * δ ≤ C.size θ q
  rank : 1 - δ ≤ C.mean fun y => exc ⊤ (Z y)
  gens : (C.mean fun y => gens (ball (D + δ)) (τ.act (ball 0) ⊔ sub (Z y))) ≤ δ
  mult : letI := C.datum; ∃ f φ, Valued C.Y f φ ∧ (∀ u ≥ C.weight fun _ => δ, Lowers C.Y (value C.Y Z) φ (u + C.weight w) u) ∧
    (C.mean fun y => exc (τ - (f y).comp (Bop.val (q y))).range (Z y)) ≤ δ

variable {C} in
theorem Basis.inj {Z : _ → C.K.Sub κ} {τ q} (h : C.Basis D δ w Z τ q) : (C.mean fun y => rk (τ.preimage (Z y))) ≤ 2 * δ := by
  grw [C.mean.mono fun y => rk_preimage_le τ (Z y) (D + δ), Weight.map_add, Weight.map_sub, mean_const, h.gens, ← h.rank]; simp; linarith

theorem eventually_fraction (pw : 0 ≤ w) (pθ : 0 < θ) {v : ℝ} (pv : 0 < v) : ∀ᶠ e in 𝓝[>] 0, ∀ {κ : Type} [Fintype κ] {Z : _ → C.K.Sub κ} {D τ q g} {t : C.Fun},
    C.Basis D e w Z τ q → C.HasFewSections Z (fun _ => v) (C.vol (w + fun _ => v) + e) e → g.act (ball 0) ≤ ball 0 → On C.sitesᶜ (Lin.Map.graph g) → (∀ y, (t y).lattice ≤ ball 0) →
      (C.mean fun y => exc (g - τ.comp (Bop.val (t y))).range (Z y)) ≤ e → ∃ c s, C.Narrow θ v c ∧ C.IsForm (w + fun _ => v) s ∧ C.size θ (s - q * t * c) ≤ v := by
  let := C.datum
  have pos := C.vol_pos (w := fun _ => v) fun _ => pv
  filter_upwards [Ioc_mem_nhdsGT pv, near_zero (f := fun e => 3 * (θ * (8 * e))) (g := fun _ => v) (by simpa),
    near_zero (f := fun e => θ * e * (8 * C.vol (fun _ => v) + 16 * C.vol (w + fun _ => v) + 1)) (g := fun _ => C.vol (fun _ => v) * v) (by simp; positivity)]
    with e ⟨pe, ev⟩ e₁ e₂ κ _ Z D τ q g t h few ig og it near
  obtain ⟨f, φ, vf, low, mult⟩ := h.mult
  obtain ⟨c, s, fc, fs, small, unit⟩ := exists_numerator (δ := 8 * e) (u := C.weight fun _ => v) (h := fun y => (Bop.val (q y)).comp (Bop.val (t y))) h.reads few vf (low _ (C.weight_mono fun _ => ev)) ig og
    (fun y => (act_comp ..).trans_le ((act_mono _ (it y)).trans (h.integral y))) (by
      grw [C.mean.mono (g := fun y => 2 * exc (g - τ.comp (Bop.val (t y))).range (Z y) + 3 * exc (τ - (f y).comp (Bop.val (q y))).range (Z y) + rk (τ.preimage (Z y))) fun y => ?_]
      · grw [Weight.map_add, Weight.map_add, Weight.const_mul, Weight.const_mul, near, mult, h.inj]; linarith
      have a := excess_range_add_le (τ - (f y).comp (Bop.val (q y))) ((f y).comp (Bop.val (q y))) (Z y)
      rw [sub_add_cancel] at a
      grw [← sub_add_sub_cancel g (τ.comp (Bop.val (t y))), excess_range_add_le, excess_range_le_of_eq_comp (f := τ.comp _ - _) (τ - (f y).comp (Bop.val (q y))) (Bop.val (t y)) _ rfl, rk_preimage, rk_preimage]
      linarith [excess_range_le_of_eq_comp (f y) (Bop.val (q y)) (Z y) rfl])
    (fun k => mul_pos (C.scale_pos k) pv) (by simpa using C.weight_mono pw) pθ (by positivity)
  rw [add_comm _ (C.weight w)] at unit; rw [← C.weight.map_add] at fs unit
  refine ⟨c, s, ⟨fc, le_of_mul_le_mul_left ?_ pos⟩, fs, (C.size_eq ..).trans_le (small.trans e₁)⟩
  rw [← C.size_eq, ← C.vol_eq, ← C.vol_eq] at unit; linarith

theorem eventually_common (ι : Type) [Fintype ι] (w) (pθ : 0 < θ) {u : ℝ} (pu : 0 < u) : ∀ᶠ v in 𝓝[>] 0, ∀ h : ι → C.Fun, (∀ i y, (h i y).lattice ≤ ball 0) →
    (∀ i, ∃ c s, C.Narrow θ v c ∧ C.IsForm (w + fun _ => v) s ∧ C.size θ (s - h i * c) ≤ v) →
      ∃ (c : _) (a : ι → _), C.Narrow θ u c ∧ (∀ i, C.IsForm (w + fun _ => u) (a i)) ∧ C.length θ (.of fun (_ : Unit) i => a i - h i * c) ≤ u := by
  let := C.datum
  have pos := C.vol_pos (w := fun _ => u) fun _ => pu
  filter_upwards [near_zero (f := (Fintype.card ι * ·)) (g := fun _ => u) (by simpa), near_zero (g := fun _ => C.vol (fun _ => u) * u)
    (f := fun v => Fintype.card ι * (θ * C.vol (fun _ => u) - C.vol (fun _ => u - v) * (θ - v))) (by simp [mul_comm θ]; positivity)] with v v₁ v₂ h ih k
  choose c s narrow form near using k
  obtain ⟨r, z, fr, fz, eq, unit⟩ := exists_common (u := C.weight fun _ => v) (narrow · |>.1) pθ.le (fun i => (narrow i).2.trans (C.size_eq ..).le) (C.weight fun _ => u - v)
  rw [← C.weight.map_add, show ((fun _ => u - v) + fun _ : Fin 2 => v) = fun _ => u by ext; simp] at fz unit
  refine ⟨z, fun i => s i * r i, ⟨fz, ?_⟩, fun i => ⟨(form i).1.mul (fr i).1 ?_, (form i).2.mul (fr i).2⟩, ?_⟩
  · rw [C.size_eq]; linarith [le_of_mul_le_mul_left (unit.trans v₂) pos]
  · simp only [div_eq, ← _root_.map_add]; congr 2; ext; simp
  rw [← nsmul_eq_mul] at v₁
  refine le_trans ?_ ((Finset.sum_le_card_nsmul _ _ _ fun i _ => (C.size_eq ..).ge.trans (near i)).trans v₁)
  rw [length_eq]; unfold Canonical.size; rw [← Weight.map_sum]
  refine C.mean.mono_ae ?_
  filter_upwards [eq, eventually_all.2 (narrow · |>.1.ae), eventually_all.2 (form · |>.ae), eventually_all.2 fun i => IsForm.ae (C := C) (v := fun _ => u - v) (fr i)] with y eq ic is ir
  have int i : ((s i - h i * c i) y).lattice ≤ ball 0 := (act_sub_le ..).trans (sup_le (is i) ((act_comp ..).trans_le ((act_mono _ (ic i)).trans (ih i y))))
  have w i (_ : i ∈ Finset.univ) := torsion (θ := θ) (int i) le_rfl
  refine le_trans ?_ ((len_finsetSup_le _ _ _ w).trans (Finset.sum_le_sum fun i _ => (clip_eq_len (le_pole (int i)) le_rfl).ge))
  rw [clip, sup_idem, ← len_sup (Finset.sup ..), valueAt_row, act_rowAt]
  refine len_mono_left (inf_le_of_left_le (Finset.sup_le fun i m => ?_)) _ (sup_within_iff.2 ⟨finsetSup_within_iff.2 w, .rfl⟩)
  dsimp only; rw [show s i * r i - h i * z = (s i - h i * c i) * r i + h i * (c i * r i - z) by noncomm_ring]
  exact (Bop.lattice_add_le ..).trans (sup_le_sup (Finset.le_sup_of_le m ((Bop.lattice_mul ..).trans_le (act_mono _ (ir i))))
    ((Bop.lattice_mul ..).trans_le ((act_mono _ (eq i)).trans (act_ball_le (ih i y) θ))))

theorem eventually_line (pw : 0 ≤ w) (θ₁ : 1 ≤ θ) {u : ℝ} (pu : 0 < u) (k) : ∀ᶠ v : ℝ in 𝓝[>] 0, ∀ᶠ e in 𝓝[>] 0,
    ∀ {κ : Type} [Fintype κ] {Z D q} {g : C.K.Map (Fin (k + 1)) κ} {t : _ → C.Fun}, C.Basis D e w Z (g.comp (.ofMat (axis 0))) q →
      C.HasFewSections Z (fun _ => v) (C.vol (w + fun _ => v) + e) e → g.act (ball 0) ≤ ball 0 → On C.sitesᶜ g.graph → (∀ i y, (t i y).lattice ≤ ball 0) →
      (C.mean fun y => exc (g - (g.comp (.ofMat (axis 0))).comp (rowAt t y)).range (Z y)) ≤ e → ∃ c a, C.IsLine θ u (w + fun _ => u) q c t a fun y => g.preimage (Z y) := by
  let := C.datum
  have pθ := one_pos.trans_le θ₁
  filter_upwards [C.eventually_common (Fin (k + 1)) w pθ pu, self_mem_nhdsWithin] with v common pv
  filter_upwards [C.eventually_fraction pw pθ pv, near_zero (f := fun e => θ * (3 * e)) (g := fun _ => u) (by simpa), near_zero (f := (4 * ·)) (g := fun _ => u) (by simpa)]
    with e one e₁ e₂ κ _ Z D q g t h few ig og it near
  have col i y := excess_range_le_of_eq_comp (f := g.comp (.ofMat (axis i)) - (g.comp (.ofMat (axis 0))).comp (Bop.val (t i y))) (g - (g.comp (.ofMat (axis 0))).comp (rowAt t y)) (.ofMat (axis i))
    (Z y) (by rw [← rowAt_axis t]; rfl)
  obtain ⟨c, a, narrow, form, small⟩ := common (q * t ·) (fun i y => (Bop.lattice_mul ..).trans_le ((act_mono _ (it i y)).trans (h.integral y))) fun i =>
    one h few (Finset.sup_le_iff.1 ((act_eq_sup g).ge.trans ig) i (by simp)) (Class.HasMap.comp og (Class.HasMap.ofMat _)) (it i) ((C.mean.mono (col i)).trans near)
  replace col := col 0
  generalize g.comp (.ofMat (axis 0)) = τ at h near col
  refine ⟨c, a, fun y => ⟨h.integral y, (it · y)⟩, by linarith [h.unit θ θ₁], narrow, form, small, ?_, (C.mean.mono fun y => dist_ker g τ (rowAt t y) (Z y)).trans ?_⟩
  swap; · grw [Weight.map_add, Weight.const_mul, near, h.inj]; linarith
  rw [length_eq]
  refine le_trans ?_ (C.mean.mono (f := fun y => θ - θ * (exc (g - τ.comp (rowAt t y)).range (Z y) + rk (τ.preimage (Z y)))) fun y => ?_)
  · grw [Weight.map_sub, mean_const, Weight.const_mul, Weight.map_add, near, h.inj]; linarith
  have i : values t y ≤ ball 0 := Finset.sup_le fun i _ => it i y
  have k := len_le_gens (N := values t y) le_rfl pθ.le le_rfl
  grw [len_colength i pθ.le, gens_anti _ (show (t 0 y).lattice ≤ values t y from Finset.le_sup_of_le (Finset.mem_univ 0) le_rfl), twist_zero,
    gens_le_act τ _ _ (Z y) (sup_le le_rfl (it 0 y)).within, Bop.lattice, ← act_comp, gens_le_range, col] at k
  rw [valueAt_row, act_rowAt, clip_eq_len (le_pole i) le_rfl]; simp only [Nat.card_unique, Nat.cast_one] at k; linarith

variable {C} in
theorem IsLine.span_le {N q c B} {t a : Fin N → _} (h : C.IsLine θ η w q c t a B) (r : C.Reads B) (pθ : 0 < θ) (pη : 0 ≤ η) (l : ∀ k, η ≤ w k) (x) :
    C.span θ (x + fun _ => η) (x + w) B (ball 0) ≤ C.reach θ x w a + θ * N * (C.vol (x + fun _ => η) - C.vol x) + C.vol (x + w) * ((θ + 2) * η + η + N * η) := by
  let := C.datum
  have it y : (rowAt t y).act (ball 0) ≤ ball 0 := (act_rowAt ..).trans_le (Finset.sup_le fun i _ => (h.integral y).2 i)
  have iq y : (Bop.val (q y)).act (ball 0) ≤ ball 0 := (h.integral y).1
  have i y : ((Bop.val (q y)).comp (rowAt t y)).act (ball 0) ≤ ball 0 := by grw [act_comp, it, iq]
  have fc (_ : Fin N) : C.Y.Integral (std n (C.weight fun _ => η)) c ∧ _ := h.narrow.1
  have k := len_le_numerators (r.sees θ) pθ (.of_forall (le_pole <| i ·)) (g := 1) (u := C.weight x) (e := (θ + 2) * η) (ε := η) (d := N * η) (by simp) Class.HasMap.one (isMat_diagonal fc)
    (s := .of fun _ => a) (w := C.weight w) (fun _ => h.form) (fun k => mul_nonneg (C.scale_pos k).le pη) (C.weight_mono l) ?_ ?_ ?_
  · rw [act_one, Fintype.card_fin, ← reach, ← C.weight.map_add, ← C.weight.map_add] at k; exact k
  · have e₁ := h.unit; have e₂ := h.onto
    rw [size_eq] at e₁; rw [length_eq] at e₂; simp only [Canonical.size, valueAt_row] at e₁ e₂
    refine (C.Y.gauss.mean.mono (g := fun y => θ * dist (rowAt t y).ker (B y) + (2 * θ - clip θ ((Bop.val (q y)).act (ball 0)) (ball θ) - clip θ ((rowAt t y).act (ball 0)) (ball θ)))
      fun y => ?_).trans (by grw [Weight.map_add, Weight.map_sub, Weight.map_sub, mean_const, Weight.const_mul, ← e₁, ← e₂]; linear_combination θ * h.kernel)
    have a₁ := len_eq_of_le_right (ball 0) (Z := ball θ ⊔ sub (rowAt t y).ker) (sup_le (act_le_iff.1 (act_ball_le (i y) θ))
      (by rw [preact_comp, ← preact_sub]; exact preact_mono _ (by simp))) (torsion le_rfl le_sup_left)
    have a₂ := len_sub_le (ball 0) (ball θ) (rowAt t y).ker ⊤ pθ.le (by simp)
    grw [← excess_range₂, excess_bot₂, rk_le_one, len_of_le (Z := _ ⊔ sub ⊤) (by simp)] at a₂
    rw [← len_image _ _ _ (torsion (i y) le_rfl), act_comp] at a₁
    grw [clip_eq_len (le_pole inf_le_left) le_sup_left, clip_eq_len (le_pole (iq y)) le_rfl, clip_eq_len (le_pole (it y)) le_rfl,
      len_sub_le _ _ _ (rowAt t y).ker pθ.le (by grw [inf_le_left]; simp), excess_le_dist₂]
    have := le_len_comp _ (iq y) (it y) pθ
    simp only [Nat.card_unique, Nat.cast_one] at this; linarith
  · refine ((C.length_eq ..).ge.trans h.near).trans_eq' ?_
    congr 1; funext y; ext1; simp only [Lin.Map.sub_apply, Lin.Map.comp_apply, valueAt_diagonal, valueAt_row, rowAt_apply]; simp [Finset.sum_sub_distrib]
  · grw [size_diagonal fc, ← C.size_eq, ← h.narrow.2]; simp; linarith

end SteinbergForms.Canonical.Chart
