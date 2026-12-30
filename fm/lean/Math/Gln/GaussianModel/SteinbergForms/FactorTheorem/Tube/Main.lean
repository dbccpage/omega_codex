import Gln.GaussianModel.SteinbergForms.FactorTheorem.Koszul.SectionCount
import Gln.GaussianModel.SteinbergForms.FactorTheorem.Koszul.PatchingInverses
import Gln.GaussianModel.SteinbergForms.FactorTheorem.Tube.FinerMetric
import Gln.GaussianModel.SteinbergForms.FactorTheorem.Tube.SumOfSolutions
import Gln.GaussianModel.SteinbergForms.Lamination.Cells.NefWeight
import Gln.GaussianModel.SteinbergForms.Variety.Cell

namespace SteinbergForms.Lam.Tube

open GaussianFoundations Maass RankTwoForms SteinbergRankThree.Half SteinbergRankThree.Lam Factor Factor.Koszul Filter Topology Set
open SteinbergRankThree (AdicField)
open scoped NNReal

variable [Datum]

theorem exists_spaced {A : Set Hs₂} (h : ∀ y ∈ region Hs₂ 0, (A ∩ disc y (ℓ : ℝ≥0)⁻¹).Nonempty) (n) :
    ∃ c : Fin n → Hs₂, (∀ k, c k ∈ A) ∧ ∀ j, Spaced (c · j) := by
  induction n with
  | zero => exact ⟨nofun, nofun, fun _ => ⟨nofun, nofun⟩⟩
  | succ n i =>
    obtain ⟨c, a, s⟩ := i
    choose y o one l using fun j => Hs.exists_orth (∏ p : Fin n × Fin m, (.X p.2 - .C ((c p.1 j).vec p.2.castSucc))) 0 (r := 1) (by simp)
    have r (j) : y j ∈ region _ 0 := mem_region_zero_iff_orth.2 ⟨o j, Fin.lastCases (by simp [Hs.vec_last]) (by simp [one])⟩
    have u (k j) := Hs.nnnorm_vec_eq_one ((s j).mem k)
    obtain ⟨z, b, d⟩ := h y (mem_region_pi.2 r)
    have near (j) (i : Fin m) : ‖(z j).vec i.castSucc - (y j).vec i.castSucc‖₊ < 1 := (d ⟨j, i⟩).trans_lt (inv_lt_one_of_one_lt₀ one_lt_ell)
    have far (j k) (i : Fin m) : ‖(z j).vec i.castSucc - (c k j).vec i.castSucc‖₊ = 1 := by
      have le (p : Fin n × Fin m) := nnnorm_sub_le_of (Hs.nnnorm_vec_eq_one (r j) p.2.castSucc).le (u p.1 j p.2.castSucc).le
      have := (le (k, i)).antisymm (le_trans (by simpa [← MvPolynomial.constantCoeff_eq, u] using l j)
        ((Finset.prod_le_prod_of_subset_of_le_one (Finset.subset_univ {(k, i)}) fun p _ _ => le p).trans (by simp)))
      simpa [this, (near j i).le] using IsUltrametricDist.nnnorm_add_eq_max_of_nnnorm_ne_nnnorm ((near j i).ne.trans_eq this.symm)
    refine ⟨Fin.cons z c, Fin.cases b a, fun j => ⟨Fin.cases (mem_of_vec_sub (r j) ((pi_nnnorm_lt_iff one_pos).2 (Fin.lastCases (by simp [Hs.vec_last])
      fun i => by rw [← nnnorm_neg]; simpa using near j i))) (s j).mem, pairwise_fin_succ_iff.2 ⟨fun k i => ?_, far j, (s j).apart⟩⟩⟩
    rw [← nnnorm_neg]; simpa using far j k i

theorem exists_polarisation {r : ℝ≥0} (h : 1 < r) : ∃ p : Polarisation ProductSquare (Fin 2 → Γ), Fine p.ω fun y z => z ∈ ball₂ r y := by
  obtain ⟨D, φ, e, f⟩ := exists_fine m h
  refine ⟨.pi fun _ => ⟨_, (f.pi (Fin 2)).ample, fun γ z => ∏ j, jacobian j γ z ^ D, fun _ => by is_fn, by simp,
    fun _ _ _ => by simp only [jacobian_mul, mul_pow, Finset.prod_mul_distrib], fun γ z => ?_⟩, (f.pi _).pi _⟩
  simp only [nnnorm_prod, nnnorm_pow, ← Finset.prod_mul_distrib, mul_left_comm _ (φ _), ← mul_pow, canon_inv_smul]
  simp only [smul_eq_unitMat, Pi.smul_apply', e]

section

variable {σ : Scale} {K : Lin} [Tensor K] [ValuedField K] [AdicField σ K] {L : Label K ProductSquare (Fin 2 → Γ) TubeGroup} {w v s : Fin 2 → Width}

theorem same_add_nsmul (a : 0 ≤ w) (b : 0 ≤ v) (n : ℕ) : (canonical₂ (σ := σ) (w + n • v)).Same (canonical₂ w * canonical₂ v ^ n) := by
  induction n with
  | zero => simpa using .refl _
  | succ n i => rw [succ_nsmul, ← add_assoc, pow_succ, ← mul_assoc]; exact (same_add (add_nonneg a (nsmul_nonneg b n)) b).trans (i.mul (.refl _))

theorem isWide₂ (h : ∀ k, (w k).Pos) : IsWide (Polarisation.pi fun _ => polarisation).ω (metric₂ (σ := σ) w) := .pi fun k => isWide_metric (h k)

theorem sum_fibres_le {n R r p W B V Δ B₀} {X : Row L n (canonical₂ s) (metric₂ s)} {C : Colouring p W} (h : Setting X C B R r) (T : IsTube R V B Δ)
    (win : B ⊆ L.window) {ι κ : Type} [Fintype ι] [Fintype κ] {P : κ → Piece R} (cover : ⋃ k, (P k).set = V) (b : Thin 1 B₀) (one : 1 ∈ B₀)
    (lies : ∀ g ∈ B₀, ∀ k, (P k).Over g) (sub : ∀ k, strip B₀ (P k).set (P k).δ ⊆ L.window) {c : ι → Hs₂} (spaced : ∀ j, Spaced (c · j)) {η e : Width}
    (pos : η.Pos) (l : ∀ j, peakDeg m * (7 * η j) ≤ (w + n • s) 0 j) (o : ∀ k j, η j < w k j) (o' : 0 ≤ s) (q : e.Pos) {A N : ι → L.Sub}
    (z : ∀ x, ∀ G ∈ A x, ∀ k, L.only (strip B₀ (P k).set (P k).δ) G ∈
      box L.toCuts (· 1) (unitMat (P k).δ • c x) fun j => (2 + (Fintype.card ι - 1) * 3 : ℕ) * η j)
    (ideal : ∀ x, ∃ J : σ → TubeGroup → ProductSquare → ℝ≥0, IsWeight J ∧ J ≤ 1 ∧ (∀ (γ : Fin 2 → Γ) i g y, J i (γ • g) (γ • y) = J i g y) ∧
      (IsNef fun i g y => metric η i (g 0) (y 0) * J i g y) ∧ (∀ s, L.only univ s = s →
        s ∈ Edge.ker ⟨.inr (1, c x), 0⟩ L.toCuts (((fun g => (LeafGroup.toTranslationGroup g)⁻¹) '' B₀) ×ˢ Iic η) → s ∈ L.vanish J) ∧ L.vanish J ≤ N x) :
    ∑ x, dim ((L.sections (canonical₂ (w + n • s + ![0, peakDeg m • e])) ⊓ X.target ⊓ A x).map
      (X.image (canonical₂ (w + ![0, peakDeg m • e] + (n - 1) • s)) ⊔ N x).mkQ) ≤
        Fintype.card (Σ k, (P k).cover.peaks) * dim (L.sections (canonical₂ (w + n • s)) ⊓ X.target) := by
  choose J weight le inv nef into out using ideal
  have wide (k) : (w k).Pos := fun j => (pos j).trans (o k j)
  have a : 0 ≤ w := fun k j => (wide k j).le
  have S := same_add_nsmul (σ := σ) a o' n
  have S' (n) := (same_add_nsmul (σ := σ) (add_nonneg a (nonneg_second q)) o' n).trans ((same_add a (nonneg_second q)).mul (.refl _))
  rw [Label.sections_congr S]
  refine le_trans (Finset.sum_le_sum fun x _ => dim_quot_anti _ (sup_le_sup_left (inf_le_right.trans (out x)) _))
    (sum_dim_le (isMetric₂ _) (keeps₂ _) (N := fun x => _ ⊔ L.sections (canonical₂ (w + n • s + ![0, peakDeg m • e])) ⊓ L.vanish (J x))
      (fun a : Σ k, (P k).cover.peaks => theta L (P a.1).Z a.2 e) (fun x => sup_le (inf_le_left.trans inf_le_left) (sup_le ?_ inf_le_left)) fun G g => ?_)
  · rw [add_right_comm w (n • s), Row.image, Label.sections_congr (S' _), Label.sections_congr (S' _), ← pow_sub_one_mul h.many.ne_bot, ← mul_assoc]
    exact iSup_le fun a => Submodule.map_le_iff_le_comap.2 fun s m => (X.form a).choose_spec.mem m.1
  have := h.solve (isWide₂ wide) (keeps₂ w) (keeps₂ _) (.pi fun _ => isNef_metric _) (isMetric₂ _) (isMetric₂ _) (isMetric₂ _)
    (fun a : Σ k, (P k).cover.peaks => isForm_theta (P a.1).thin q a.2) (fun a b => ⟨(X.form b).choose_spec.commute_scalar (isScalar_theta (P a.1).thin q _),
      (X.proj b).commute_scalar (isScalar_theta (P a.1).thin q _)⟩) (J := J) (fun x => ⟨?_, .of_invariant (inv x), le x⟩) (G := G) (fun x => ?_) fun u => ?_
  · simpa only [add_right_comm w (n • s), Row.image, Label.sections_congr (S' _)] using this
  · refine (((isWide₂ (w := ![w 0 - η, w 1]) (Fin.forall_fin_two.2 ⟨fun j => sub_pos.2 (o 0 j), wide 1⟩)).mul_right (nef x)).mul_right
      (τ := metric₂ ![0, peakDeg m • e]) (.pi fun _ => isNef_metric _)).congr (Polarisation.ample _) (((isMetric₂ _).mul (isMetric₂ _)).1.mul (weight x))
      fun _ g => (metric_add (v := w 0 - η) (w := η) (fun j => (sub_pos.2 (o 0 j)).le) fun j => (pos j).le).mono fun i k z _ => ?_
    rw [sub_add_cancel] at k; simp [metric₂, piWeight, k]; ring
  · simpa only [add_right_comm w (n • s), Label.sections_congr (S' _)] using (Submodule.mem_inf.1 (g x)).1
  obtain ⟨φ, f, k⟩ := exists_locals T win cover b one lies sub spaced pos l (add_nonneg a (nsmul_nonneg o' n)) q (fun x => (g x).1.1) (fun k x => z x _ (g x).2 k) u
  rw [locals_congr S] at f; rw [add_right_comm, locals_congr (S' n)] at k
  exact ⟨φ, f, fun x => (k x).imp fun ψ k => ⟨⟨k.1, into x ψ k.2.1 k.2.2.1⟩, k.2.2.2⟩⟩

end

theorem exists_cell {S V : Set Gd} (c : IsCompact S) (l : S ⊆ interior V) (T : ℝ) :
    ∃ ψ : Cell 𝔾, ψ.supp ⊆ V ∧ ∀ u ∈ S, ∀ a : Width, a.Pos → (∀ j, a j ≤ T) → (u, a) ∈ ψ := by
  obtain ⟨C, k, a, b⟩ := exists_compact_between c isOpen_interior l
  obtain ⟨F, e, s, -⟩ := exists_profile (G := 𝔾) c isOpen_interior a
  refine ⟨(T + 1) • Cell.cube F, (Cell.supp_smul_subset _ _).trans ((Cell.supp_cube_subset F).trans
    ((closure_minimal (s.trans interior_subset) k.isClosed).trans (b.trans interior_subset))), fun u x a p h => ?_⟩
  have : 0 < T + 1 := by linarith [p 0, h 0]
  exact Cell.mem_smul.2 ⟨this, fun j => div_pos (p j) this, fun j => ((div_lt_one this).2 (by linarith [h j])).trans_eq (e u x).symm⟩

theorem _root_.SteinbergForms.Factor.exists_lies : ∃ (R₀ : ℕ) (W₀ : Set (Fin 2 → LeafGroup)), IsCompact W₀ ∧ ∀ r > (1 : ℝ≥0), ∃ n > (0 : ℕ), ∀ (Δ : Finset D'ˣ) (V₀ : Set Gd),
    IsCompact V₀ → Embeds V₀ → ∀ V ∈ 𝓝ˢ V₀, ∃ V' ∈ 𝓝ˢ V₀, ∃ W, IsCompact W ∧ ∀ s > (0 : ℝ), ∀ w > n * s, ∀ᶠ β in 𝔾.thin, ∀ ε > 0,
      ∃ ψ : Cell 𝔾, ψ.supp ⊆ V ∧ ∀ w' > w, ∀ (σ : Scale) (K : Lin) [Tensor K] [ValuedField K] [AdicField σ K] (t : Width), t.Pos →
        ∀ L : Label K (Fin 2 → Hs₂) (Fin 2 → Γ) (Fin 2 → LeafGroup), W ⊆ L.window → ∀ R : Row L n (canonical₂ fun _ => s • t) (metric₂ fun _ => s • t),
          (∀ g ∈ W₀, (∀ δ ∈ Δ, shift (g 0) (g 1) δ ∉ V') → ∀ y ∈ region _ R₀, ∃ Z ∈ 𝓝 g, MeasurableSet Z ∧ R.Onto Z (ball₂ r y)) →
            ∀ A : Set Hs₂, (∀ y ∈ region Hs₂ 0, (A ∩ disc y (ℓ : ℝ≥0)⁻¹).Nonempty) →
              ∃ z ∈ A, R.Lies z (t • β) (t • ψ) (s • t) (w • t) (w' • t) ε := by
  obtain ⟨O, open', x, bounded⟩ := exists_isOpen_mem_isCompact_closure (1 : TubeGroup)
  obtain ⟨R₀, net⟩ := exists_fine_colouring ProductSquare (Fin 2 → Γ) open' ⟨_, x⟩ bounded
  refine ⟨R₀, _, bounded, fun r h => ?_⟩
  obtain ⟨p, fine⟩ := exists_polarisation h
  obtain ⟨M, R₁, net⟩ := net p _ fine
  refine ⟨M + 1, by simp, fun Δ₀ V₀ c₀ embeds V₁ n => ?_⟩
  obtain ⟨R, meets, big⟩ := ((Δ₀.eventually_all.2 fun δ _ => eventually_meets δ).and (eventually_ge_atTop R₁)).exists
  obtain ⟨S, compact, inner, outer⟩ := exists_compact_between c₀ isOpen_interior (subset_interior_iff_mem_nhdsSet.2 n)
  obtain ⟨V, v, sub, cV, B, Δ, T, inside, bad⟩ := exists_isTube c₀ embeds (isOpen_interior.mem_nhdsSet.2 inner) bounded R
  obtain ⟨κ, _, P, cover, lies⟩ := exists_pieces cV R
  obtain ⟨C, one, U, u, ideal⟩ := exists_cellWeight
  have E : IsOpenEmbedding fun g : LeafGroup => (LeafGroup.toTranslationGroup g)⁻¹ := (Homeomorph.inv Gd).isOpenEmbedding.comp LeafGroup.isOpenEmbedding_groupInclusion
  obtain ⟨B₀, b, small, cB, thin⟩ := exists_thin 1 ((eventually_all.2 lies).and (((E.continuous.tendsto' 1 1 (by simp)).eventually u).and
    (cV.eventually_forall_of_forall_eventually (P := fun g u => u * (LeafGroup.toTranslationGroup g)⁻¹ ∈ S) fun u x =>
      Continuous.tendsto' (f := fun p : LeafGroup × Gd => p.2 * (LeafGroup.toTranslationGroup p.1)⁻¹) (by fun_prop) _ u (by simp) (mem_interior_iff_mem_nhds.1 (sub x)))))
  refine ⟨_, isOpen_interior.mem_nhdsSet.2 (subset_interior_iff_mem_nhdsSet.2 v), _, bounded.union (isCompact_iUnion fun k => isCompact_univ_pi fun _ => cB.union (P k).thin.2), fun s s0 w wide => ?_⟩
  have D : (1 : ℝ) ≤ peakDeg m := Nat.one_le_cast.2 (show 0 < peakDeg m by unfold peakDeg; positivity)
  obtain ⟨η, pos, e⟩ : ∃ η > 0, peakDeg m * (7 * (C * η)) = s := ⟨s / (peakDeg m * 7 * C), by positivity, by field_simp⟩
  have Cη : 0 < C * η := by positivity
  have w0 : 0 < w := lt_trans (by positivity) wide
  filter_upwards [Cell.thin_forall (G := 𝔾) (prod_mem_nhds (by simpa using E.image_mem_nhds.2 b) (pi_Iic_mem_nhds (a := fun _ => η) (x := 0) fun _ => pos))]
    with β thin' ε ε0
  obtain ⟨N, many⟩ := exists_nat_gt (Fintype.card (Σ k, (P k).cover.peaks) / ε)
  obtain ⟨ψ, supp, thick⟩ := exists_cell compact outer ((2 + (Fintype.card (Fin N) - 1) * 3 : ℕ) * (C * η))
  refine ⟨ψ, supp, fun w' wider σ K _ _ _ t t0 L win X onto A dense => ?_⟩
  obtain ⟨Q, rfl, colour⟩ := net B T.1
  have set : Setting X Q B R (ℓ : ℝ≥0)⁻¹ := by
    refine ⟨.pi fun _ => isNef_metric _, poly₂ _, keeps₂ _, by simp,
      fun g x => win (.inl (subset_closure x)), T.1, inv_lt_one_of_one_lt₀ one_lt_ell, fun a z x => region_mono big ((colour a).2.choose_spec.2 z x).1,
      fun a n => ?_⟩
    obtain ⟨side, y, r, near⟩ := colour a
    exact Row.onto_of_compact (bounded.diff (isOpen_biUnion (s := (Δ₀ : Set D'ˣ)) fun δ _ =>
      (isOpen_interior (s := V)).preimage (show Continuous fun g : TubeGroup => shift (g 0) (g 1) δ by fun_prop)))
      (fun g x => onto g x.1 (fun δ d k => x.2 (mem_biUnion d k)) y r) (Q.measurable a) (fun g x => ⟨subset_closure (Q.subset a x), fun k =>
        let ⟨δ, d, k⟩ := mem_iUnion₂.1 k
        side.resolve_left n x (bad g (subset_closure (Q.subset a x)) δ (meets δ d) (interior_subset (s := V) k))⟩) fun z x => (near z x).2
  obtain ⟨c, good, spaced⟩ := exists_spaced dense N
  have := sum_fibres_le set T (fun g x => win (.inl (inside x))) cover thin (mem_of_mem_nhds b) (fun g x => (small x).1)
    (fun k g x => win (.inr (mem_iUnion.2 ⟨k, mem_univ_pi.2 (Fin.forall_fin_two.2 ⟨.inl x.1, .inr (subset_closure (((small x.1).1 k).mem x.2))⟩)⟩))) spaced
    (w := fun _ => (w - Q.m * s) • t) (η := C • η • t) (e := ((w' - w) / peakDeg m) • t) (A := fun x => fibreKer L.toCuts 1 (c x) (t • ψ))
    (N := fun x => fibreKer L.toCuts 0 (c x) (t • β)) (fun j => by simpa [mul_assoc] using mul_pos Cη (t0 j))
    (fun j => by simp; nlinarith [t0 j, congrArg (· * t j) e])
    (fun _ j => by simp only [Pi.smul_apply, smul_eq_mul, ← mul_assoc]; push_cast at wide; exact mul_lt_mul_of_pos_right (by nlinarith) (t0 j))
    (fun _ j => (mul_pos s0 (t0 j)).le) (fun j => mul_pos (div_pos (sub_pos.2 wider) (by positivity)) (t0 j))
    (fun x G h k => Edge.mem_ker.1 h (P k).δ _ _ (measurable_strip thin.1 (P k).measurable _) fun g y => Cell.mem_scale.2 ⟨t0, thick _
      (by simpa [Edge.addr, shift] using (small y.1).2.2 _ (cover.le (mem_iUnion.2 ⟨k, y.2⟩))) _
      (fun j => by have := t0 j; simp only [Pi.div_apply, Pi.smul_apply, smul_eq_mul]; positivity)
      fun j => (div_le_iff₀ (t0 j)).2 (by simp [mul_assoc])⟩) fun x =>
    (ideal _ (image_subset_iff.2 fun g x => (small x).2.1) (cB.image E.continuous) σ (η • t) (fun j => mul_pos pos (t0 j)) (c x)).imp
      fun J ⟨a, b, c, d, e⟩ => ⟨a, b, c, d, (e K _).1, (e K _).2.trans fun s h => Edge.mem_ker.2 fun δ τ Z z k => Edge.mem_ker.1 h δ τ Z z fun g x =>
        (thin' _ (Cell.mem_scale.1 (k g x)).2).imp id fun l j => (div_le_iff₀ (t0 j)).1 (l j)⟩
  have N0 : (0 : ℝ) < N := lt_of_le_of_lt (by positivity) many
  have _ : NeZero N := ⟨mod_cast N0.ne'⟩
  have fin := dim_ne_top (A := L.sections (canonical₂ fun _ => w • t + s • t) ⊓ X.target) (isMetric₂ _) (keeps₂ _) inf_le_left
  rw [show (fun _ : Fin 2 => (w - Q.m * s) • t) + (Q.m + 1) • (fun _ => s • t) = fun _ => w • t + s • t by ext; simp; ring,
    show (fun _ => w • t + s • t) + ![0, peakDeg m • ((w' - w) / peakDeg m) • t] = ![w • t + s • t, w' • t + s • t] by
      ext k; fin_cases k <;> simp; field_simp; ring,
    show (fun _ => (w - Q.m * s) • t) + ![0, peakDeg m • ((w' - w) / peakDeg m) • t] + (Q.m + 1 - 1) • (fun _ => s • t) = ![w • t, w' • t] by
      ext k; simp only [Pi.add_apply]; fin_cases k <;> simp <;> field_simp <;> ring] at this
  have top := ENNReal.mul_ne_top (ENNReal.natCast_ne_top (Fintype.card (Σ k, (P k).cover.peaks))) fin
  have sum := ENNReal.toReal_mono top this
  grw [ENNReal.toReal_sum (ENNReal.sum_ne_top.1 (ne_top_of_le_ne_top top this)), ENNReal.toReal_mul, ENNReal.toReal_natCast, ((div_lt_iff₀ ε0).1 many).le,
    mul_assoc, ← nsmul_eq_mul, ← Fin.sum_const] at sum
  obtain ⟨x, -, l⟩ := Finset.exists_le_of_sum_le Finset.univ_nonempty sum
  exact ⟨_, good x, l⟩

end SteinbergForms.Lam.Tube
