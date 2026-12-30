import Gln.GaussianModel.FormsAsCovers.ShtukaSquare.ThickPoint.Lines.LineHeight
import Gln.GaussianModel.FormsAsCovers.ShtukaSquare.ThickPoint.Lines.SmallHeight
import Gln.GaussianModel.FormsAsCovers.ShtukaSquare.ThickPoint.Lines.SchwarzOnAllLines

noncomputable section

namespace FormsAsCovers.Blur.Thick.Lines
open Grand GaussianFoundations GaussianFoundations.Galois Maass Filter Topology Far 𝔸 Finset
open GaussianFoundations.Motives (Qbar)
open GaussianFoundations.Integers (constants)
open GaussianFoundations.Laurent (Op)

variable {L : Lin} [World L] [Arith L] {n : ℕ} [HasField n] [NeZero n] {ι : Type} [Finite ι] {γ : GL (Fin n) 𝔸} {δ : ℝ}

theorem tendsto_lattice (lin : γ ∈ linearGL n) : Tendsto (γ * shrink n ·) atTop (stableRecedingFilter n) :=
  tendsto_stableRecedingFilter.2 ⟨(tendsto_mul_recedingFilter γ).comp (tendsto_shrink_stableRecedingFilter.mono_right stableRecedingFilter_le), .of_forall fun X => isStable_of_mem (mul_mem lin (shrink_mem X))⟩

theorem exists_input (lin : γ ∈ linearGL n) (det : absDet γ = 1) (P : Layout Pos (Cond n)) (g : P.Frames → Equiv.Perm Site) : ∃ T : Set Site, T.Countable ∧ ∃ H, ∃ h > 0,
    ∀ᶠ X : ℕ in atTop, ∀ m : ℕ, 0 < m → ∀ a b, ∃ Y, (axis (matrices L)).Member T (H * X ^ n * m) (h / m) (fun c => P.input (modelOn L γ X m (a + c • b)) g) Y ∧
      (huge (matrices L)).limit.To (fun j => P.input (modelOn L γ X m (a + (huge (matrices L)).ξ j • b)) g) Y := by
  choose C C0 few using fun s => Far.exists_card_le (P.label s).1.hasCompactSupport
  refine ⟨⋃ a, g a '' (levels (matrices L)).sites, Set.countable_iUnion fun _ => (countable_levels _).image _, ∑ s, ((∫ u, max ((P.label s).1 u) 0) + 1),
    max (∑ s, 2 * C s / P.kind (P.frame s)) 1, by positivity, ?_⟩
  filter_upwards [eventually_gt_atTop 0, (((tendsto_lattice lin).mono_right stableRecedingFilter_le).comp tendsto_natCast_atTop_atTop).eventually
    (eventually_all.2 fun s => (few s).and ((tendsto_degree (P.label s).1).eventually_le_const (lt_add_one _)))] with X X0 le m m0 a b
  have r : density (γ * shrink n X) = X ^ n := by rw [density_mul, density_shrink (by positivity), density, det]; simp
  simp only [modelOn, Function.comp_apply] at le ⊢
  generalize γ * shrink n X = G at r le
  have each (s) : ∃ Y, (axis (matrices L)).Member (levels (matrices L)).sites (((∫ u, max ((P.label s).1 u) 0) + 1) * X ^ n * m) (2 * C s / P.kind (P.frame s) / m)
      (fun c => P.kernels ((FarPoint.model (matrices L) ⟨G, a + c • b⟩).scale (Real.log m)) s) Y ∧
      (huge (matrices L)).limit.To (fun j => P.kernels ((FarPoint.model (matrices L) ⟨G, a + (huge (matrices L)).ξ j • b⟩).scale (Real.log m)) s) Y := by
    obtain ⟨few, deg⟩ := le s
    simp only [Layout.kernels]
    generalize P.kind (P.frame s) = w; generalize P.label s = l at few deg
    have := w.2
    have z : (0 : ℝ) < m * (w.1 * density G) := by rw [r]; positivity
    have sc := (levels (matrices L)).scale_width z
    obtain ⟨Y, lim, k, -⟩ := (huge (matrices L)).member ((levels (matrices L)).frame _) (z.trans_eq sc.symm) (l.2 / w) (vectors G l.1) (FarPoint.site ⟨G, a⟩)
      (FarPoint.site ⟨G, b⟩) fun t => l.1 (address G t) / (w * density G)
    have site (c : Qbar) : FarPoint.site ⟨G, a + c • b⟩ = fun t => FarPoint.site ⟨G, a⟩ t + c * FarPoint.site ⟨G, b⟩ t := by
      ext; simp [FarPoint.site, mul_add, sum_add_distrib, mul_sum, mul_left_comm]
    have e (x : FarPoint n) : (x.model (matrices L)).scale (Real.log m) w = x.frame ((levels (matrices L)).frame (m * (w.1 * density x.g))).toActs w := by
      rw [FarPoint.model_scale, Real.exp_log (by positivity)]
    simp only [e, FarPoint.frame, site]
    refine ⟨Y, k.mono ((levels _).sites_frame _).le ?_ ?_, lim⟩
    · have (x : ℝ) : max (x / (w * X ^ n)) 0 = max x 0 / (w * X ^ n) := by rw [← max_div_div_right (by positivity), zero_div]
      grw [sc, ← deg, Far.degree, r]; simp only [this, ← sum_div]; exact le_of_eq (by field_simp)
    · grw [sc, few 0 (vectors G l.1) fun t k => (add_zero (address G t)).symm ▸ subset_tsupport _ (mem_vectors.1 k), r]; exact le_of_eq (by field_simp)
  choose Y k lim using each
  refine ⟨_, (Pencil.Line.Member.member_directSumSub fun s => ((k s).perm (g (P.frame s))).mono (Set.subset_iUnion (g · '' _) _) le_rfl le_rfl).mono le_rfl (by simp only [sum_mul]; rfl)
    (by rw [← sum_div]; gcongr; exact le_max_left ..), ?_⟩
  simp only [ModelUltralimit.to_iff] at lim ⊢
  rw [map_directSumSub]; simp only [SitedFieldEmbedding.map_perm, lim, ← ultralimit_perm]
  simp only [Layout.input, Grand.spread, directSumSub₂, ultralimit_reindex, ultralimit_pi]

set_option maxHeartbeats 800000 in
theorem exists_obeys (two : 2 ≤ frank n) (𝓖 : Setting L n) (lin : γ ∈ linearGL n) (det : absDet γ = 1) (d0 : 0 < δ) (d1 : δ ≤ 1 / 20) :
    ∃ c > 0, ∀ t > 0, ∀ (ι : Type) [Fintype ι] (row : ι → _), 1 ∈ Set.range row → Sized 𝓖 c t (.range row) → ∃ e, Sht.gap (Op.null fun _ : Unit => row) e < δ ∧
      ∀ᶠ g in fresh e.Frames, ∃ T : Set Site, T.Countable ∧ ∃ ν ≥ 1, ∃ U ∈ generic (matrices L) n, ∀ᶠ X : ℕ in hyperfilter ℕ, ∀ m : ℕ, 0 < m → ∀ a,
        On T (e.eval (constants L).incl (modelOn L γ X m a) g) ∧ ∀ b ∈ linearAt (γ * shrink n X), ⟨γ * shrink n X, a⟩ ∈ U → ∀ K : L.Sub Unit, On Tᶜ K → 0 < Gauss.corank₃ K → ∀ p,
          Obeys (matrices L) p (Gauss.corank₃ K) (δ ^ 3 * (t * X ^ n * m)) (ν * X ^ n) δ fun c => e.eval (constants L).incl (modelOn L γ X m (a + c • b)) g ⊔ K.pow ι := by
  obtain ⟨s, neutral, size⟩ := exists_sight (L := L) lin
  have z : 0 < δ ^ 5 / 400 := by positivity
  have z₂ : δ ^ 5 ≤ δ ^ 2 := pow_le_pow_of_le_one d0.le (by linarith) (by simp)
  have z₄ : δ ^ 5 ≤ δ ^ 4 / 20 := by nlinarith [pow_pos d0 4]
  have tiny : δ ^ 5 ≤ δ := pow_le_of_le_one d0.le (by linarith) (by simp)
  obtain ⟨c, c0, h⟩ := exists_hasSize_null two 𝓖 s neutral z
  refine ⟨c, c0, fun t t0 ι _ row one sized => ?_⟩
  have rank := excess_null_eq_one row one
  replace h := h t t0 ι row sized
  generalize (Op.null fun _ : Unit => row) = A at h rank
  obtain ⟨e, gap⟩ := Sht.exists_gap_lt A z
  refine ⟨e, by linarith, ?_⟩
  filter_upwards [size t0 z h gap, eventually_countable_forall.2 fun x : ℕ × ℕ × (Fin n → Qbar) => (e.eventually_rank (constants L).incl (modelOn L γ x.1 x.2.1 x.2.2)).and
    ((e.domain.eventually_value (constants L).incl (modelOn L γ x.1 x.2.1 x.2.2)).and (e.kernel.eventually_value (constants L).incl (modelOn L γ x.1 x.2.1 x.2.2)))] with g size eq
  obtain ⟨T, count, H, h, h0, member⟩ := exists_input (L := L) lin det e.toLayout g
  obtain ⟨T', count', on⟩ := exists_on ((constants L).incl e.rel)
  have large (a : ℝ) {b : ℝ} (p : 0 < b) : ∀ᶠ ν : ℝ in atTop, a ≤ b * ν := (tendsto_id.const_mul_atTop p).eventually_ge_atTop a
  have e0 : 0 < δ ^ 4 / 48 := by positivity
  obtain ⟨ν', n₁, n₂, n₃⟩ := ((eventually_ge_atTop 1).and ((large (2 * H * h) (pow_pos e0 2)).and (large (δ ^ 5 * t * h / 16) e0))).exists
  obtain ⟨ν, m₁, m₂, m₃⟩ := ((eventually_ge_atTop 1).and ((large ((3 + Nat.card ι) * ν') (b := (δ ^ 2 / 4) ^ 4) (by positivity)).and
    (eventually_ge_atTop (8 * H * h / (δ ^ 2 / 16) ^ 2)))).exists
  have up (t : FarTest L n) := (tendsto_count (matrices L) t).eventually_le_const (lt_add_of_pos_right _ z)
  have down (t : FarTest L n) := ((tendsto_leastCount (matrices L) t).comp ((tendsto_lattice lin).comp tendsto_natCast_atTop_atTop)).eventually_const_le (sub_lt_self _ z)
  refine ⟨_, count.union count', ν, m₁, _, (eventually_isLinear _).and ((up e.domain).and (up e.kernel)), ?_⟩
  filter_upwards [size, ((eventually_gt_atTop 0).and (member.and ((down e.domain).and (down e.kernel)))).filter_mono Nat.hyperfilter_le_atTop,
    ((tendsto_lattice lin).eventually (eventually_most _ ((up e.domain).and (up e.kernel)))).natCast_atTop.filter_mono Nat.hyperfilter_le_atTop] with X size ⟨X0, member, l₁, l₂⟩ most m m0 a
  replace member := member m m0
  have same : linearAt (γ * shrink n X) = linearAt 1 := linearAt_of_mem (mul_mem lin (shrink_mem _))
  have low {a} (k : a ∈ linearAt 1) := And.intro (l₁.trans (FarPoint.leastCount_le _ ⟨γ * shrink n X, a⟩ _ (same.ge k))) (l₂.trans (FarPoint.leastCount_le _ ⟨γ * shrink n X, a⟩ _ (same.ge k)))
  replace eq a := eq (X, m, a)
  simp only [Formula.rank, modelOn, FarPoint.sameCounts_scale _ _ _ _] at eq
  have sum a : counts ((constants L).incl e.rel) (e.input (modelOn L γ X m a) g) = FarPoint.count (matrices L) ⟨γ * shrink n X, a⟩ e.domain + FarPoint.count (matrices L) ⟨γ * shrink n X, a⟩ e.kernel := by
    rw [counts, ← Hom.map_map, ← Hom.map_comap]; exact congrArg₂ _ (eq a).2.1 (eq a).2.2
  refine ⟨Class.relImage _ (On.inr on) (On.inl (by simpa using (member a 0).choose_spec.1.on_value 0)), fun b mb ⟨ma, u₁, u₂⟩ K off q0 p => ?_⟩
  have near {a} (k : a ∈ linearAt 1) {η : ℝ} (l : counts ((constants L).incl e.rel) (e.input (modelOn L γ X m a) g) ≤ genericCount (matrices L) e.domain + genericCount (matrices L) e.kernel + η) :
      |Gauss.corank₃ (e.eval (constants L).incl (modelOn L γ X m a) g) - 1| ≤ η + 3 * (δ ^ 5 / 400) := by
    have := (e.abs_rank_sub_le (universal (matrices L) n).x.const (universal (matrices L) n).x.model (Sht.incl _ n A)).trans gap.le
    have low := low k
    rw [sum] at l; rw [← Gauss.corank_eq_exc_top] at rank
    simp only [Formula.rank, (universal (matrices L) n).x.isGeneric _, Emb.rk_eq, abs_le, Gauss.corank₃, (eq a).1, FarPoint.count] at this low l rank ⊢
    constructor <;> linarith
  refine obeys_of_general (V := fun a => e.input (modelOn L γ X m a) g) (g := 1) (fun a b => (member a b).imp fun _ k => k.1.mono Set.subset_union_left le_rfl le_rfl) (On.inr on)
    (count.union count') (by positivity) d0 d1 (N' := ν' * X ^ n) (r := genericCount (matrices L) e.domain + genericCount (matrices L) e.kernel)
    (one_le_mul_of_one_le_of_one_le n₁ (one_le_pow₀ (mod_cast X0))) ((size.and_eventually ((directions_mem 1).and (directions_congr same ▸ most))).mono fun a ⟨often, ma, _, _⟩ =>
      (often.and_eventually (directions_mem 1)).mono fun b ⟨size, mb⟩ => ?_) (by simp only [← mul_assoc]; gcongr ?_ * _)
    (by grw [← m₃]; exact le_of_eq (by field_simp)) (fun a k => by rw [sum]; linarith [low k]) (fun a k l => (near k l).trans (by nlinarith))
    (same.le ma.2) (same.le mb) (by rw [sum]; linarith) off q0 p
  obtain ⟨Y, k, lim⟩ := member a b
  refine IsAxisPencil.of_size k count _ (ε := δ ^ 4 / 48) ((ModelUltralimit.hasSize_of_eventually (ModelUltralimit.to_relImage ((huge _).to_emb _) lim) (size m m0)).mono
    (by nlinarith [show 0 < δ ^ 5 * (t * X ^ n * m) by positivity]) (by linarith)) ?_ e0 (by positivity) (by positivity) (le_of_eq (by ring))
    (by rw [← mul_assoc _ ν']; grw [← n₂]; exact le_of_eq (by field_simp)) (by rw [← mul_assoc _ ν']; grw [← n₃]; exact le_of_eq (by field_simp))
  obtain ⟨θ, q, l⟩ := exists_pos_mul_lt z (3 * (h / m))
  obtain ⟨c, top⟩ := (eventually_counts_le ((constants L).incl e.rel) k z).exists
  have x := (abs_rk_sub_le ..).trans ((distAt_eq ((axis (matrices L)).posDiv 0 q) _ _).ge.trans (dist_image_le ((constants L).incl e.rel) k q 0))
  have y := near ma (η := 2 * (δ ^ 5 / 400)) (by rw [sum]; linarith)
  have := low (add_mem ma (Submodule.smul_mem _ c mb))
  simp only [Spec.rk_eq, Emb.rk_eq, zero_smul, add_zero, sum, abs_le, Gauss.corank₃, Formula.eval] at x y top ⊢
  constructor <;> linarith

end FormsAsCovers.Blur.Thick.Lines
