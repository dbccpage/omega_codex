import Gln.GaussianModel.SteinbergForms.Canonical.Twins.WideLines

noncomputable section
namespace SteinbergForms.Canonical.PairedFactors
open GaussianFoundations GaussianFoundations.Galois Maass RankTwoForms ValuedField Lin.Sub Filling Filter Topology
open Cover.Lengths (Reads value)

variable [SteinbergRankThree.Datum] {n : ℕ} [n.AtLeastTwo] {K : Lin} [Tensor K] [ValuedField K] {Y : Fibre n K} {X : Target Y} {ι : Type} [Fintype ι]
  {U : Set Site} {c e : ℝ} {u v w : Width} {σ : Scales} {A B : Y.Pt → K.Sub ι} {T : Stalk K X.G X.P}
set_option linter.unusedSectionVars false

abbrev divisorCoordinateFunction (p : X.Pack v (σ.div v)) (E : Filling.Divisor n) : Reader X := ⟨p, E, (act_mono _ (lat_le_ball _)).trans (σ.jet_ball ..)⟩

theorem few_pow_div_of_mean_excess_le (p : X.Pack v (σ.div v)) (b : Fam Y U B) (u : U.Countable) (d : Disjoint p.R.sites U) {C : K.Sub Unit} {Γ} (o : On U C)
    (null : ∀ E, Γ ≤ (divisorCoordinateFunction p E).null B) (l : exc ((p.R.space ⊓ C).pow ι) Γ ≤ rk p.Q * c) (near : (Y.gauss.mean fun y => exc (B y) (A y)) ≤ e) :
    HasFewSections₂ Y (C.pow ι) A (σ.div v) c e := by
  refine ⟨B, _, ⨅ E, ((Y.gauss.jet _ E).right ι).preimage ((value Y B).left _), b.reads, near, ?_, fun E => Lin.Map.image_le_iff.2 (iInf_le _ E)⟩
  have := p.on_Q; have := p.disjoint; have := p.sites_eq.ge; have := Y.on_frame (σ.div v); have := p.R.on_space; have := p.on_φ
  have oΓ : On (Y.sites ∪ U) (⨅ E, ((Y.gauss.jet (σ.div v) E).right ι).preimage ((value Y B).left _)) := on_iInf fun E =>
    Class.HasMap.preimage (.right (On.inl (Y.gauss.on_jet ..))) (Class.left _ (b.reads.on u b.on))
  have le : (wide ι p.φ).image Γ ≤ ⨅ E, ((Y.gauss.jet _ E).right ι).preimage ((value Y B).left _) := le_iInf fun E =>
    Lin.Map.image_le_iff.2 ((null E).trans fun x => by simp [Reader.null, Reader.ρ, wide_apply])
  generalize ⨅ E, ((Y.gauss.jet (σ.div v) E).right ι).preimage ((value Y B).left _) = Δ at oΓ le ⊢
  have k := congr(span $(act_wide (M := sub (C.pow ι)) p.on_φ))
  have s := inf_pow_sup (X := C.pow ι) (Q := p.R.space) (Q' := p.φ.ker) (by sites) (by sites)
  rw [span_act, span_product, p.onto, span_sub, span_lat] at k
  rw [p.compl.sup_eq_top, pow_top, inf_top_eq, inf_comm, ← pow_inf] at s
  have z : (wide ι p.φ).image (C.pow ι ⊓ p.φ.ker.pow ι) = ⊥ := le_bot_iff.1 <| Lin.Map.image_le_iff.2 fun x => by simp +contextual [funext_iff, wide_apply]
  nth_rw 1 [s, Lin.Map.image_sup, z, sup_bot_eq] at k
  refine le_of_mul_le_mul_left ?_ (pos_of_mul_pos_left (Scales.unit_eq p ▸ p.R.unit_pos) (σ.unit_pos Y).le)
  grw [← l, ← (wide ι p.φ).excess_image_le₄ _ Γ, le, k, show (C.pow ι).tens (Y.frame (σ.div v) ⊓ p.Q.pow _) = (C.pow ι).tens (Y.frame _) ⊓ p.Q.pow _ by
    ext; simp [forall_and, and_assoc], excess_eq_rank_sub_rank_inf₂, excess_eq_rank_sub_rank_inf₂, inf_right_comm, rk_inf_pow (by sites), rk_inf_pow (by sites)]
  linarith

theorem eventually_vol (X : Target Y) (w : Width) (z : 0 < e) : ∀ᶠ η in 𝓝 (0 : ℝ), (1 + η) * X.G.vol (w + fun _ => 3 * η) ≤ X.G.vol w + e :=
  (Continuous.tendsto (f := fun η : ℝ => (1 + η) * X.G.vol (w + fun _ => 3 * η)) (by fun_prop) 0).eventually_le_const (by simpa [← Pi.zero_def])

theorem thin_vol (X : Target Y) (w : Width) (l : X.G.vol w < c) : ∀ᶠ β : Cell X.G in X.G.thin, X.G.vol (w + X.V.bound • β.peak) ≤ c :=
  ((X.G.continuous_vol.tendsto _).comp ((Cell.tendsto_peak_thin.const_smul _).const_add w)).eventually_le_const (by simpa)

theorem _root_.SteinbergForms.Canonical.Star.le_one {R β Γ} (h : Star X.V R ![T] ![β] Γ) :
    exc (R.space ⊓ T.space) Γ ≤ R.unit * X.G.vol (R.width + T.width + X.V.bound • β.peak) * (T.unit * β.area) := by simpa [add_assoc] using h.le

variable (packs : X.Packs σ.div)
include packs

theorem hasFewSections_single_fibre (m : T ∈ X.V.frames) (d : Disjoint Y.sites T.sites) (v₀ : v.Pos) (e₀ : 0 < e) : ∀ᶠ β in X.G.thin,
    HasFewSections₂ Y T.space (fun y => T.K (X.pt y) β) (σ.div v) (T.unit * β.area * (rk (Y.frame (σ.div (v + T.width))) + e)) (T.unit * β.area * e) := by
  obtain ⟨p, off⟩ := packs v v₀ _ T.countable
  replace off : Disjoint p.R.sites T.sites := p.sites_eq ▸ d.union_left off.symm
  have := σ.unit_pos Y; have := T.unit_pos; have := p.R.unit_pos
  filter_upwards [X.thin_fits m, X.thin_fits p.mem, thin_vol X (v + T.width) (lt_add_of_pos_right _ (show 0 < e / σ.unit Y by positivity))]
    with β f f' l
  have := β.area_nonneg
  rw [← pow_unit T.space]
  obtain ⟨Γ, s, j⟩ := X.root (N := ![T]) (χ := ![β]) p.is ⟨p.mem, by simpa using f'.wide, by simpa, by simpa, Subsingleton.pairwise⟩
  refine few_pow_div_of_mean_excess_le (Γ := Γ) p (X.fam f) T.countable off T.on_space (fun E => (divisorCoordinateFunction p E).of_jets (by simpa using j) (X.fam f) (X.fam f) fun _ => le_rfl) ?_
    (by simp; positivity)
  grw [pow_unit, s.le_one, p.width_eq, l, Scales.unit_eq, σ.rk_frame X (w := v + _) fun i => add_pos (v₀ i) (T.width_pos i)]
  exact le_of_eq (by field_simp)

theorem product_line_bound (u₀ : u.Pos) (v₀ : v.Pos) (w₀ : w.Pos) (e₀ : 0 < e) : ∀ᶠ η in 𝓝[>] 0, ∀ T ∈ X.V.frames, T.width = u → Disjoint Y.sites T.sites →
    ∀ {ι : Type} [Fintype ι] (B : Y.Pt → K.Sub ι) U, X.IsLine w η B → Fam Y U B → U.Countable → Disjoint (Y.sites ∪ T.sites) U → ∀ᶠ β in X.G.thin,
      HasFewSections₂ Y (T.space.pow ι) (fun y => B y ⊔ (T.K (X.pt y) β).pow ι) (σ.div v) (T.unit * β.area * (rk (Y.frame (σ.div (w + (v + u)))) + e)) (T.unit * β.area * e) ∧
      ∃ G, exc (T.space.pow ι) G ≤ (rk (Y.frame (σ.div (w + u))) / rk (Y.frame (σ.div u)) + 1) * rk T.space ∧
        (Y.gauss.mean fun y => exc G (B y ⊔ (T.K (X.pt y) β).pow ι)) ≤ T.unit * β.area * e := by
  have := σ.unit_pos Y; have c₀ := X.G.vol_pos u₀
  rw [eventually_nhdsWithin_iff]
  filter_upwards [eventually_vol X (w + (v + u)) (show 0 < e / σ.unit Y by positivity), eventually_vol X (w + u) c₀, eventually_le_nhds (half_pos e₀),
    eventually_all.2 fun i => eventually_lt_nhds (u₀ i), eventually_all.2 fun i => eventually_lt_nhds (v₀ i)] with η big big' small ltu ltv (η₀ : 0 < η)
  rintro T m rfl d ι _ B U line b cU dU
  obtain ⟨V, A, ℓ, dV, le, -, near⟩ := line.exists_line b cU (Y.countable.union T.countable) dU (by simp) η₀
  obtain ⟨p, off⟩ := packs v v₀ _ (ℓ.countable.union T.countable)
  obtain ⟨G, -, rG, box⟩ := ℓ.exists_box (u := w + T.width + fun _ => 3 * η) m (ltu · |>.le) (by sites) fun i => by simp; linarith
  replace off : Disjoint p.R.sites (V ∪ T.sites) := by rw [p.sites_eq]; sites
  filter_upwards [X.thin_fits m, X.thin_fits p.mem, thin_peak X ltv, thin_peak X (a := 0) fun _ => η₀, box] with β f f' wide thin box
  have := T.unit_pos; have := p.R.unit_pos; have := β.area_nonneg; have := T.on_K; have := T.on_space; have := ℓ.fam.on; have := b.on; have := rk_nonneg p.Q
  have z := X.fam f
  have a := ℓ.fam.inl.sup (z.pow (ι := ι)).inr
  have o : On (V ∪ T.sites) (T.space.pow ι) := by sites
  have close : (Y.gauss.mean fun y => exc (T.space.pow ι ⊓ (A y ⊔ (T.K (X.pt y) β).pow ι)) (B y ⊔ (T.K (X.pt y) β).pow ι)) ≤ T.unit * β.area * e := by
    refine (Y.gauss.mean.mono (g := fun y => T.unit * β.area * exc (A y) (B y)) fun y => ?_).trans (by rw [Weight.const_mul]; gcongr; linarith)
    rw [inf_comm, sup_comm, sup_inf_assoc_of_le _ (pow_mono (T.K_le ..)), mul_comm, ← X.exc_K f (X.pt y)]
    grw [excess_sup_le₂, excess_eq_zero₂.2 le_sup_right, zero_add, ← HodgeMetricFramesVote.excess_mul_pow (by sites) (by sites) T.on_space (T.on_K ..)]; gcongr <;> simp
  have cut {C C' : K.Sub ι} (l : C ≤ C') (Γ) : exc C (C' ⊓ Γ) = exc C Γ := by rw [excess_eq_rank_sub_rank_inf₂, excess_eq_rank_sub_rank_inf₂, ← inf_assoc, inf_eq_left.2 l]
  have := ℓ.subset
  have root : ∀ i, Disjoint (p.R.sites ∪ V) (![T] i).sites := Fin.forall_fin_one.2 (show Disjoint _ T.sites by sites)
  have is := (ℓ.isStar p.mem ![T] ![β] (by simpa) (by sites) root Subsingleton.pairwise (by simpa [p.width_eq] using wide))
  obtain ⟨Δ, star, jets⟩ := X.root p.is is
  refine ⟨few_pow_div_of_mean_excess_le (Γ := T.space.pow ι ⊓ ℓ.Γ Δ) p ((Fam.const o (by sites)).inf a) (ℓ.countable.union T.countable) off (by sites) (fun E => ?_) ?_ close,
    T.space.pow ι ⊓ G, ?_, le_trans (Y.gauss.mean.mono fun y => ?_) close⟩
  · have s := (divisorCoordinateFunction p E).sections off
    refine le_trans (inf_le_inf (s.const o) (ℓ.le_sections s z ?_)) (s.inf (.const o s.disjoint) a)
    refine (divisorCoordinateFunction p E).of_jets (S := .univ) jets (.finsetSup fun j _ => (X.fam (is.fits j) ((is.root j).mono_left (divisorCoordinateFunction p E).subset)).mono (by simp))
      ((ℓ.fam_ker (by sites)).inl.sup z.inr) fun y => Finset.sup_le (Fin.addCases (by simp) fun j _ => ?_)
    simp only [Fin.append_right]; exact le_sup_of_le_left (((ℓ.L j).K_anti _ (Cell.lower_le_self ..)).trans (ℓ.le_ker j y))
  · have y := ℓ.star (u := w + (v + T.width) + fun _ => 3 * η) star (by sites) root fun i => by have := thin i; simp [p.width_eq] at this ⊢; linarith
    simp only [Finset.univ_unique, Finset.inf_singleton, Finset.prod_singleton, Matrix.cons_val_fin_one] at y
    rw [cut (pow_mono inf_le_right), σ.rk_frame X (w := w + (v + _)) fun i => add_pos (w₀ i) (add_pos (v₀ i) (u₀ i))]
    rw [Scales.unit_eq] at y
    linear_combination y + rk p.Q * (T.unit * β.area) * (σ.unit Y * big + mul_div_cancel₀ e (σ.unit_pos Y).ne')
  · rw [cut le_rfl, σ.rk_frame X (w := w + _) fun i => add_pos (w₀ i) (u₀ i), σ.rk_frame X u₀, T.rk_space]
    field_simp; linear_combination rG + T.unit * big'
  · grw [box y]

end SteinbergForms.Canonical.PairedFactors
