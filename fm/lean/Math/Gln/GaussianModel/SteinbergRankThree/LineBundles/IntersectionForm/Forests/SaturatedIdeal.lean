import Gln.GaussianModel.SteinbergRankThree.LineBundles.IntersectionForm.Forests.LabelledDivision
import Gln.GaussianModel.SteinbergRankThree.Lamination.ExactSequences.Solvability

noncomputable section
namespace SteinbergRankThree.Bundles
open GaussianFoundations Maass RankTwoForms Half Lam MeasureTheory Function Filter MulOpposite
open scoped NNReal

variable [Datum] {σ : Scale} {K : Lin} [Tensor K] [ValuedField K] [AdicField σ K] {P Δ H ι : Type} [Leaf P] [Group Δ] [MulAction Δ P]
  [TopologicalSpace H] [MeasureSpace H] [MulAction Δ H] [IsLamination P Δ H] {e : ι → Branch P Δ H} {d : ι → ℕ} {p : Polarisation P Δ}

theorem _root_.SteinbergRankThree.Lam.Label.Divides.of_close {L : Label K P Δ H} {j ρ τ} {E : Finset ι} {w}
    (h : ∀ δ > 0, ∃ ρ', Close δ ρ ρ' ∧ L.Divides j ρ' τ E w) : L.Divides j ρ τ E w := by
  lamination_instances P Δ H
  rintro s ⟨m, t, o, l⟩ x
  obtain ⟨ρ', cl, h⟩ := h (-t / 3) (by linarith)
  have move {ρ ρ' τ : σ → H → P → ℝ≥0} {s a b} (cl : Close (-t / 3) ρ ρ') (r) (l : L.Le s fun i g z => size a i * (ρ * τ) i g z) (e : r + a + -t / 3 = b) :
      L.Le (op (dilate K r) • s) fun i g z => size b i * (ρ' * τ) i g z :=
    (Cuts.le_dilate.2 l).mono fun _ => Eventually.mono cl fun i cl g _ z _ => by
      dsimp; grw [(cl g z).1]; simp only [← e, size_add, mul_assoc, le_rfl]
  have y : ⨆ c ∈ E, L.T j (ρ * w c) ≤ ⨆ c ∈ E, L.T j (ρ' * w c) := iSup₂_mono fun c _ => inf_le_inf_left _ (Submodule.span_le.2 fun s l =>
    Cuts.mem_span_le.2 ⟨_, by simpa only [dilate_zero, op_one, one_smul] using move (a := 0) (τ := w c) cl 0 (Cuts.Le.trans l fun _ _ _ => by simp) rfl⟩)
  obtain ⟨v, e⟩ := (Submodule.mem_iSup_finset_iff_exists_sum ..).1 (h (op (dilate K (-(t / 3))) • s)
    ⟨Submodule.smul_mem _ _ m, t / 3, by linarith, move cl _ l (by ring)⟩ (Submodule.smul_mem _ _ (y x)))
  rw [show s = op (dilate K (t / 3)) • ∑ c ∈ E, (v c).1 by rw [e, smul_smul, ← op_mul, ← dilate_add]; simp, Finset.smul_sum]
  refine Submodule.sum_mem_biSup fun c _ => ⟨Submodule.smul_mem _ _ (v c).2.1, (v c).2.2.imp fun a k => ⟨k.1, ?_⟩⟩
  exact (move (τ := τ * w c) (a := a) (b := a) (Eventually.mono cl fun _ h g z => (h g z).symm) _ (k.2.trans (by simp [mul_assoc])) (by ring)).trans (by simp [mul_assoc])

theorem Trees.level_shade {W} (C : Colouring p W) (c) {b : Map P Δ H Hs Γ G} (m : b.Slide) (g : H) : m.Level (C.net.shade c g) := fun z y l => by
  lamination_instances P Δ H
  have u (γ) : IsUnitFn (C.net.θ c γ) := ((p.line H).unit γ).mul ((C.peak c).choose_spec.isUnitFn.comp (LeafAction.isFn γ⁻¹))
  have x (γ) := (IsTrop.lg (u γ)).level m z y l
  have w : C.net.ω (m.toFun z y) = C.net.ω z := by simpa using (p.line H).level_ω m g z y l
  rw [Net.shade, Net.shade, w]; congr! 4 with a
  rw [← rpow_logNorm ((u a).3 z), ← rpow_logNorm ((u a).3 _)]; exact congrArg _ (x a)

theorem _root_.SteinbergRankThree.Lam.Label.exists_sum_of_shades (L : Label K P Δ H) {κ : Type} [Fintype κ] {j : Cocycle σ P Δ} {ρ} {τ : κ → σ → H → P → ℝ≥0}
    (w : IsWide p.ω ρ) (w' : ∀ c, IsWide p.ω (τ c)) (kp : j.Keeps ρ) (kp' : ∀ c, j.Keeps (τ c)) (le : ∀ c, τ c ≤ ρ) {M : L.Sub}
    (sec : M ≤ L.sections j) (mem : ∀ c, L.T j (τ c) ≤ M)
    (h : ∀ᶠ ε in nhdsWithin 0 (.Ioi 0), ∀ μ, IsShade σ Δ p.ω μ → (∀ c g, (e c).slide.Level (μ g)) → ∀ s ∈ M,
      (L.Le s fun i g z => ρ i g z * μ g z ^ expo ε i) → ∃ x : κ → L.Fun, (∀ c, L.Le (x c) fun i g z => τ c i g z * μ g z ^ expo ε i) ∧ ∑ c, x c = s)
    {s} (m : s ∈ M) (l : L.Le s ρ) : ∃ x : κ → L.Fun, (∀ c, x c ∈ L.sections j ∧ L.Le (x c) (τ c)) ∧ ∑ c, x c = s := by
  lamination_instances P Δ H
  obtain ⟨C, R, pk, near⟩ := L.exists_near p
  obtain ⟨ε, ⟨h, o : 0 < ε⟩, n, n'⟩ := ((h.and self_mem_nhdsWithin).and ((w.shade (Γ := Δ) p.ample).and
    (eventually_all.2 fun c => (w' c).shade (Γ := Δ) p.ample))).exists
  replace mem {x : κ → L.Fun} (h : ∀ c, x c ∈ L.sections j ∧ L.Le (x c) (τ c)) : ∑ c, x c ∈ M :=
    sum_mem fun c _ => mem c ⟨(h c).1, Submodule.subset_span (h c).2⟩
  have step (s) (m : s ∈ M) (l : L.Le s ρ) := C.net.shade_induction p.ample.isMetric (h := .least (σ := σ) C.net.nef)
    (Q := fun μ => (∀ c g, (e c).slide.Level (μ g)) → ∃ x : κ → L.Fun, (∀ c, x c ∈ L.sections j ∧ L.Le (x c) (τ c)) ∧
      L.Le (s - ∑ c, x c) fun i g z => ρ i g z * μ g z ^ expo ε i)
    (fun μ o _ => ⟨0, fun _ => ⟨zero_mem _, .zero⟩, by
      simpa using l.trans fun i g z => le_mul_of_one_le_right' (one_le_pow₀ (n := expo ε i) (o g z))⟩) (fun c μ sh q lev => by
    have lev' (k g) := (lev k g).sup (Trees.level_shade C c _ g)
    obtain ⟨x, hx, r⟩ := q lev'
    have sh' := sh.sup (C.net.isShade p.ample.isMetric c)
    obtain ⟨φ, a, r⟩ := h _ sh' lev' _ (sub_mem m (mem hx)) r
    choose y hy d using fun b => near ε o c _ _ _ (w' b).1 (kp' b) sh' (n' b _ sh').2 _ (a b)
    have hs (b) : x b + y b ∈ L.sections j ∧ L.Le (x b + y b) (τ b) := ⟨add_mem (hx b).1 (hy b), (hx b).2.add (sub_sub_cancel (φ b) (y b) ▸
      ((a b).trans fun i g z => mul_le_of_le_one_right' (pow_le_one' (sh'.le g z) _)).sub
        ((d b).trans fun i g z => mul_le_of_le_one_right' (pow_le_one' ((sh'.loweredWeight_le ..).trans (sh'.le g z)) _)))⟩
    refine ⟨_, hs, L.section_le_translates_of_le_peak C (pk c) kp sh (n _ sh).1 (sec (sub_mem m (mem hs))) ?_⟩
    rw [Finset.sum_add_distrib, ← sub_sub, ← r, ← Finset.sum_sub_distrib]
    exact .sum fun b _ => (d b).trans fun i g z => mul_le_mul_left (le b i g z) _) fun _ _ => .const _
  choose! X hX r using step
  obtain ⟨δ, lo, neg⟩ := exists_between (neg_lt_zero.2 o)
  let u (t : ℕ) := (fun s => op (dilate K (-δ)) • (s - ∑ c, X s c))^[t] s
  have succ (t) : u (t + 1) = op (dilate K (-δ)) • (u t - ∑ c, X (u t) c) := iterate_succ_apply' ..
  have hu (t) : u t ∈ M ∧ L.Le (u t) ρ := t.rec ⟨m, l⟩ fun t k => succ t ▸ ⟨M.smul_mem _ (sub_mem k.1 (mem (hX _ k.1 k.2))),
    (Cuts.le_dilate.2 (r _ k.1 k.2)).mono fun _ => (inv_pow_exponent_le_size lo).mono fun i l _ _ _ _ => by grw [l, mul_left_comm]; simp [size_neg]⟩
  replace hX (t) := hX _ (hu t).1 (hu t).2
  have lim : Tendsto (fun t : ℕ => t * δ) atTop atBot := tendsto_natCast_atTop_atTop.atTop_mul_const_of_neg neg
  have b (c) (t : ℕ) := (Cuts.le_dilate (t := t * δ)).2 (hX t c).2
  have sum (c) := NonarchimedeanAddGroup.summable_of_tendsto_cofinite_zero (Nat.cofinite_eq_atTop ▸ Cuts.tendsto_zero_of_le (w' c).1 (b c) lim)
  refine ⟨_, fun c => ?_, tendsto_nhds_unique (hasSum_sum fun c _ => (sum c).hasSum).tendsto_sum_nat ?_⟩
  · have m := tsum_mem L.isClosed_sections fun t : ℕ => (L.sections j).smul_mem (op (dilate K (t * δ))) (hX t c).1
    obtain ⟨𝕜, h⟩ := L.exists_field ((w' c).isNef p.ample)
    exact ⟨m, (L.mem_sections.1 m).1, 𝕜, Cuts.leOver_tsum fun t => (h _ _ (b c t)).mono fun _ => .of_forall fun i _ _ _ _ =>
      mul_le_of_le_one_left' (size_le_one.2 (mul_nonpos_of_nonneg_of_nonpos t.cast_nonneg neg.le))⟩
  let y (t : ℕ) := op (dilate K (t * δ)) • u t
  have x (t : ℕ) : ∑ c, op (dilate K (t * δ)) • X (u t) c = y t - y (t + 1) := by
    simp only [y, succ, smul_smul, ← op_mul, ← dilate_add, show -δ + (t + 1 : ℕ) * δ = t * δ by push_cast; ring]
    rw [smul_sub, sub_sub_cancel, Finset.smul_sum]
  simp only [x, Finset.sum_range_sub']
  simpa [y, show u 0 = s from rfl] using (Cuts.tendsto_zero_of_le w.1 (fun t => Cuts.le_dilate.2 (hu t).2) lim).const_sub s

theorem IsForest.divides [Fintype ι] (h : IsForest e d) (t : ∀ c, (e c).a.TameCanon p ∧ (e c).b.TameCanon p) :
    ∃ ν ∈ powers H p, ∀ (L : Label K P Δ H) (j ρ), IsMetric ρ → (∀ c i g, (e c).slide.Level (ρ i g)) →
      (∀ U : Finset ι, IsNef (ρ * ∏ c ∈ U, (e c).weight)) → ∀ ε > 0, Cocycle.Keeps j (ρ * ν.weight ε) →
        ∀ S E : Finset ι, (∀ c ∈ E, ∀ k ∈ S, k ≠ c ∧ d k ≤ d c) →
          L.Divides j (ρ * ν.weight ε) (∏ c ∈ S, (e c).weight) E fun c => (e c).weight := by
  classical
  lamination_instances P Δ H
  choose ξ pow res using fun c => (e c).exists_division (t c).1 (t c).2
  refine ⟨∑ c, ξ c + p.line H, add_mem (sum_mem fun c _ => pow c) (line_mem_powers p), fun L j ρ met lev nef ε o kp S E above s ⟨sec, a, neg, le⟩ mem => ?_⟩
  replace res (c) : (e c).Resolves (∑ c, ξ c) := res c _ (Finset.sum_erase_eq_sub (f := ξ) (Finset.mem_univ c) ▸ .sum fun c _ => (pow c).1)
  have pos : (∑ c, ξ c).Nef := .sum fun c _ => (pow c).1
  generalize ∑ c, ξ c = ν at *
  rw [Line.add_weight, weight_line] at kp le mem ⊢
  have wp : IsWide p.ω (p.weight (σ := σ) (H := H) ε) := p.ample.isWide o
  let W (U : Finset ι) := ρ * (ν.weight ε * p.weight ε) * ∏ c ∈ U, (e c).weight
  have wide (U) : IsWide p.ω (W U) := by convert wp.mul_right ((nef U).mul (pos.isNef ε)); simp [W]; ring
  have keeps (U) : j.Keeps (W U) := kp.mul_right (.of_invariant (by simp [Branch.weight]))
  have ins (c) (m : c ∈ E) : W (insert c S) = W S * (e c).weight := by
    simp only [W, Finset.prod_insert fun h => (above c m c h).1 rfl]; ring
  obtain ⟨x, k, sum⟩ := L.exists_sum_of_shades (e := e) (τ := fun c : E => W S * (e c).weight) (wide S) (fun c => ins c c.2 ▸ wide _) (keeps S)
    (fun c => ins c c.2 ▸ keeps _) (fun _ _ _ _ => mul_le_of_le_one_right' (logWeight_le_one ..))
    (M := ⨆ c ∈ E, L.T j (ρ * (ν.weight ε * p.weight ε) * (e c).weight)) (iSup₂_le fun _ _ => inf_le_left)
    (fun c => le_iSup₂_of_le c.1 c.2 (inf_le_inf_left _ (Submodule.span_mono fun _ l => Cuts.Le.trans l (mul_le_mul_left
      (mul_le_of_le_one_right' (Finset.prod_le_one fun _ _ _ _ _ => logWeight_le_one ..)) _)))) (by
    filter_upwards [wp.shade (Γ := Δ) p.ample] with η n μ sh flat s m l
    obtain ⟨u, rfl⟩ := (Submodule.mem_iSup_finset_iff_exists_sum ..).1 m
    choose C b using fun c => Cuts.mem_span_le.1 (u c).2.2
    obtain ⟨D, top⟩ := Finite.exists_le C
    obtain ⟨B, low⟩ := (IsCount.expo (σ := σ) η).size_le_pow (inv_pos.2 ell_pos)
    refine (h.exists_sum res (ρ := fun i g z => ρ i g z * (p.weight ε i g z * μ g z ^ expo η i)) (u := (u ·)) (C := D - B)
      (met.mul ((p.ample.isMetric.power (.expo ε)).mul (sh.isMetric.power (.expo η))))
      (fun c i g z y l => by simp [lev c i g z y l, flat c g z y l, ← weight_line, Line.level _ _ _ i g z y l])
      (fun U => by convert (nef U).mul (n μ sh).1; exact mul_right_comm ..) o above (l.trans fun _ _ _ => le_of_eq (by simp [W]; ring))
      fun c => (b c).mono fun _ => low.mono fun i low g _ z _ => ?_).elim fun v k =>
        ⟨(v ·), fun c => (k.1 c).trans fun _ _ _ => le_of_eq (by simp [W]; ring), (E.sum_coe_sort v).trans k.2⟩
    grw [size_le_size.2 ((top c).trans (sub_add_cancel D B).ge), size_add, low, sh.ge g z]
    exact le_of_eq (by dsimp; ring))
    (Submodule.smul_mem _ (op (dilate K (-a))) mem) ((Cuts.le_dilate.2 le).trans fun i _ _ => by
      dsimp only; rw [← mul_assoc (size ..), ← size_add]; simp [W])
  rw [show s = op (dilate K a) • ∑ c, x c by rw [sum, smul_smul, ← op_mul, ← dilate_add]; simp, Finset.smul_sum]
  rw [iSup_subtype']; exact Submodule.sum_mem_iSup fun c => ⟨Submodule.smul_mem _ _ (k c).1, a, neg, Cuts.le_dilate.2 (k c).2⟩

end SteinbergRankThree.Bundles
