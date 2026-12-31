import Gln.GaussianModel.SteinbergForms.Deformation.Chow.LowJets
import Gln.GaussianModel.SteinbergForms.Deformation.Grid.VertexCover

noncomputable section
namespace SteinbergForms.Deform
open Filter Topology GaussianFoundations Maass RankTwoForms SteinbergRankThree.Half SteinbergRankThree.Lam Matrix MeasureTheory
open SteinbergRankThree (AdicField ordOp Ordinary Bop on_ordOp ordOp_mul)
open MvPowerSeries (coeff)
open scoped NNReal Pointwise

attribute [-instance] NumberField.IsCMField.starRing

variable [Datum] {σ : Scale} {K : Lin} [Tensor K] [ValuedField K] [AdicField σ K] {x : Width} {β : ℝ} {y z : Hs₂} {Z : Set LeafGroup}

theorem spread_of_mem_disc {r} (h : r * height z < 1) (d : y ∈ disc z r) (j) : Lam.spread (y j) (z j) = 1 := Lam.spread_eq_one.2 fun a => by
  obtain rfl | n := eq_or_ne a 0
  · simp
  have k := (z j).le_height_mul_form a
  have : ‖(y j).form a - (z j).form a‖₊ < ‖(z j).form a‖₊ := calc
    _ ≤ ‖a‖₊ * r := by
      simp only [Hs.form_apply, ← Finset.sum_sub_distrib, ← smul_sub]
      exact IsUltrametricDist.nnnorm_sum_le_of_forall_le fun i _ => (nnnorm_smul ..).trans_le <|
        mul_le_mul' (nnnorm_le_pi_nnnorm ..) (Fin.lastCases (by simp) (fun i => d ⟨j, i⟩) i)
    _ ≤ r * height z * ‖(z j).form a‖₊ := by grw [k, (height_pi_le.1 (le_refl (height z))).2 j, mul_comm, mul_assoc]
    _ < _ := mul_lt_of_lt_one_left (pos_of_mul_pos_right ((nnnorm_pos.2 n).trans_le k) zero_le) h
  simpa [this.le] using IsUltrametricDist.nnnorm_add_eq_max_of_nnnorm_ne_nnnorm this.ne

theorem pole_congr {y z : Hs m} (h : Lam.spread y z = 1) : pole y = pole z := by
  simp only [pole, Lam.canon_congr h, Lam.standardVertexPeak, Lam.bump, nnnorm_pow, nnnorm_prod, Lam.nnnorm_logForm, Lam.spread_eq_one.1 h]

def poles (x : Width) (z : Hs₂) : ℝ := ∑ j, x j * Real.logb ℓ (pole (z j))

def power (x : Width) (f : Fin 2 → Hs m → Cl) (i : σ) (z : Hs₂) : Cl := ∏ j, f j (z j) ^ expo (x j) i

theorem isMult_power (x) {f : Fin 2 → Hs m → Cl} (h : ∀ j, IsFn ⊥ (f j)) : IsMult (power (σ := σ) x f) :=
  .prod fun j _ => ((h j).comp (isFn_apply j)).isMult_pow (.expo _)

def view (x : Width) (k : LocalGL₂) (i : σ) (f : Hs₂ → Cl) (z : Hs₂) : Cl :=
  power x (fun j z => Lam.slash (Lam.peakDeg m) (k j) 1 z / Lam.standardVertexPeak z) i z * f (k • z)

theorem isMult_view (x) (k : LocalGL₂) : IsMult (power (σ := σ) x fun j z => Lam.slash (Lam.peakDeg m) (k j) 1 z / Lam.standardVertexPeak z) :=
  isMult_power x fun j => .div (by simp only [Pi.one_def]; is_fn) polar.isInv

theorem isOper_view (x k) : IsOper (view (σ := σ) x k) := (Lam.isFn_pair_smul (𝕜 := ⊥) isFn_id k).isOper.mul_left (isMult_view x k)

def viewInv (x : Width) (k : LocalGL₂) (i : σ) (f : Hs₂ → Cl) (z : Hs₂) : Cl := power x (fun j => Lam.slash (Lam.peakDeg m) (k j)⁻¹ Lam.standardVertexPeak) i z * f (k⁻¹ • z)

theorem isFn_slash_spike (k) : IsFn ⊥ (Lam.slash (m := m) (Lam.peakDeg m) k Lam.standardVertexPeak) := by have := polar.isFn; is_fn

theorem isOper_viewInv (x k) : IsOper (viewInv (σ := σ) x k) := (Lam.isFn_pair_smul (𝕜 := ⊥) isFn_id k⁻¹).isOper.mul_left (isMult_power x fun _ => isFn_slash_spike _)

theorem viewInv_view (x k) (i : σ) (f) : viewInv x k i (view x k i f) = f := funext fun w => by
  simp only [viewInv, view, power, smul_inv_smul, ← mul_assoc, ← Finset.prod_mul_distrib, ← mul_pow]
  rw [Finset.prod_eq_one fun j _ => ?_, one_mul]
  have s (k) (f : Hs m → Cl) (z) : Lam.slash (Lam.peakDeg m) k f z = Lam.slash (Lam.peakDeg m) k 1 z * f (k • z) := by simp [Lam.slash]
  rw [s, mul_assoc, Pi.smul_apply', Pi.inv_apply, mul_div_cancel₀ _ (polar.ne_zero _), ← s, ← Lam.slash_mul]; simp

variable (L : Label K Hs₂ Γ LeafGroup)

def cell (Z : Set LeafGroup) (β : ℝ) : Bop K := ordOp K L.chart (trunc L.toJets β) * L.cut Z

theorem cell_mul (Z β) (s : L.Fun) (z) : cell L Z β * s z = ordOp K L.chart (trunc L.toJets β) * L.only Z s z := by rw [cell, Cuts.only_apply, mul_assoc]

theorem on_cell (Z β) : (cell L Z β).On (L.sites ∪ L.chart.sites) := ((on_ordOp ..).mono (by simp)).mul ((L.on_cut Z).mono (by simp))

theorem norm_cell (Z β) : ‖cell L Z β‖ ≤ 1 := by grw [cell, norm_mul_le, (isInt_trunc _ β).norm_le, L.norm_cut, one_mul]

theorem cell_mul_cell (h : MeasurableSet Z) (β) : cell L Z β * cell L Z β = cell L Z β := by
  rw [cell, (L.off_cut Z _).symm.mul_mul_mul_comm, ← L.cut_inter h h, ← ordOp_mul _]; simp

theorem rank_cell (h : MeasurableSet Z) (l : Z ⊆ L.window) (p : 0 < β) (b : β < 1) :
    (cell L Z β).rank = L.unit * volume.real Z * (β ^ (2 * m) / (2 * m).factorial) := by
  classical
  have t := SteinbergRankThree.tendsto_ordRank_of_regular (a := trunc L.toJets β) (b := fun _ => 1) (.of_forall fun _ => inferInstance) (by simp) (ordinary_trunc ..)
  rw [cell, (on_ordOp ..).rank_mul (L.on_cut Z) L.disjoint.symm, SteinbergRankThree.rank_ordOp _ (ordinary_trunc ..), L.chart_one, Bop.rank_one, one_mul, ← card_var]
  refine tendsto_nhds_unique (t.mul (L.rank_cut h)) (((tendsto_card_jet (P := Hs₂) ((tendsto_nat_ceil_mul_div_atTop p.le).comp σ.tendsto_cast) p).const_mul _).congr fun i => ?_)
  have : (trunc L.toJets β i).rank = Fintype.card (SteinbergRankThree.Jet Hs₂ ⌈β * σ.N i⌉₊) := by
    rw [trunc, rank_diagonal]
    refine Fintype.card_of_bijective (f := fun u => ⟨L.deg i u, by simpa [Nat.lt_ceil] using u.2⟩) ⟨fun _ _ e => Subtype.ext ((L.deg i).injective congr($e.1)), fun d => ?_⟩
    have k := Nat.lt_ceil.1 d.2
    obtain ⟨u, e⟩ := L.exists_deg i (mod_cast k.trans_le (mul_le_of_le_one_left (by positivity) b.le))
    exact ⟨⟨u, by simpa [e]⟩, Subtype.ext e⟩
  have p : (Fintype.card (L.Idx i) : ℝ) ≠ 0 := by simp
  rw [this, Set.inter_eq_left.2 l]; field_simp

theorem eventually_power_le (p : 0 ≤ x) (b : 0 < β) (γ : Γ) (k k' : LocalGL₂) (y : Hs₂) : ∀ᶠ i : σ in σ.𝒰, ∀ w : Hs₂, (∀ j, Lam.spread (w j) (y j) = 1) →
    ‖view x k i (Lam.canonical ((Lam.peakDeg m : ℝ) • x) γ i) w‖₊ * ‖power x (fun j => Lam.slash (Lam.peakDeg m) (k' j)⁻¹ Lam.standardVertexPeak) i (γ⁻¹ • k • w)‖₊ ≤
      size (poles x y + β) i := by
  filter_upwards [Lam.keeps_metric ((Lam.peakDeg m : ℝ) • x) γ, eventually_all.2 fun j => eventually_exponent_nat_mul (Lam.peakDeg m) (x j),
    (tendsto_finsetSum .univ fun j _ => (tendsto_exponent_div (p j)).mul_const (Real.logb ℓ (pole (y j)))).eventually_le_const (lt_add_of_pos_right _ b)] with i keeps ex big w one
  have met (g w) : Lam.metric ((Lam.peakDeg m : ℝ) • x) i g w = ∏ j, (Lam.canon (w j) ^ Lam.peakDeg m) ^ expo (x j) i := by
    simp only [Lam.metric, Pi.smul_apply, smul_eq_mul, ex, pow_mul]
  have le (w) : ‖power x (fun j => Lam.slash (Lam.peakDeg m) (k' j)⁻¹ Lam.standardVertexPeak) i w‖₊ ≤ Lam.metric ((Lam.peakDeg m : ℝ) • x) i (γ⁻¹ • (1 : LeafGroup)) w := by
    simp only [met, power, nnnorm_prod, nnnorm_pow, Lam.nnnorm_slash]; gcongr
    exact mul_le_of_le_one_left' (div_le_one_of_le₀ (Lam.spike_le _) zero_le)
  grw [le, view, nnnorm_mul, mul_assoc, keeps, met, power, nnnorm_prod, ← Finset.prod_mul_distrib, poles, ← big, size_sum]
  refine (Finset.prod_congr rfl fun j _ => NNReal.eq ?_).le
  have := Lam.canon_pos (k j • w j)
  rw [nnnorm_pow, ← mul_pow, show ‖_ / _‖₊ * _ = pole (w j) by simp [Lam.nnnorm_slash, pole]; field_simp, pole_congr (one j),
    coe_size, mul_right_comm, div_mul_cancel₀ _ (mod_cast (σ.N_pos i).ne'), mul_comm, Real.rpow_mul_natCast (by positivity),
    Real.rpow_logb ell_pos_real Bop.one_lt.ne' (NNReal.coe_pos.2 (one_pos.trans_le (polar.one_le (y j)))), NNReal.coe_pow]

theorem exists_transport (p : 0 ≤ x) (b : β ∈ Set.Ioc 0 1) (h : MeasurableSet Z) (l : Z ⊆ L.window) {γ : Γ} {k k' : LocalGL₂} (hy : y ∈ region Hs₂ 1)
    (hz : z ∈ region Hs₂ 0) (e : γ • k' • z = k • y) {s} (sec : s ∈ L.sections (Lam.canonical ((Lam.peakDeg m : ℝ) • x))) :
    ∃ u : Bop K, u.On (L.sites ∪ L.chart.sites) ∧ ‖u‖ ≤ (ℓ : ℝ) ^ (poles x y + 3 * β) ∧
      cell L (γ • Z) β * L.app (view x k) s y = u * (cell L Z β * L.app (view x k') s z) := by
  set j := Lam.canonical (σ := σ) ((Lam.peakDeg m : ℝ) • x)
  have fn {𝕜} (k : LocalGL₂) : IsFn 𝕜 fun z : Hs₂ => k • z := Lam.isFn_pair_smul isFn_id k
  have back : IsMult (power (σ := σ) x fun j => Lam.slash (Lam.peakDeg m) (k' j)⁻¹ Lam.standardVertexPeak) := isMult_power x fun _ => isFn_slash_spike _
  have ob := (fn (𝕜 := ⊥) k'⁻¹).isOper.mul_left back
  obtain ⟨q, o, a, A⟩ := exists_matrix L.toJets b.2 ((isOper_view x k).isMult (j.isMult γ)) (fn k) y
  obtain ⟨q', o', a', A'⟩ := exists_matrix L.toJets b.2 back (fn k'⁻¹) (k' • z)
  set E := ordOp K L.chart (trunc L.toJets β)
  have oE := ordinary_trunc L.toJets β
  obtain ⟨R, r⟩ := exists_region (k' • z)
  have low {i 𝕜 f g g'} (a : IsFn ⊥ f) (c : IsFn 𝕜 g) (d : IsFn 𝕜 g') (e : trunc L.toJets β i *ᵥ L.jet i (k' • z) g = trunc L.toJets β i *ᵥ L.jet i (k' • z) g') :=
    have p : IsFn 𝕜 fun z : Hs₂ => γ⁻¹ • z := Lam.isFn_gamma_smul isFn_id _
    trunc_subst L.toJets (i := i) (y := γ • k' • z) b.2 c d (IsFn.comp (g := (f : Hs₂ → Cl)) (a.mono bot_le) p) p (by rwa [inv_smul_smul])
  refine ⟨ordOp K L.chart q * E * (L.move γ (k' • z) * (ordOp K L.chart q' * E)), by have := L.on_move γ (k' • z); unfold E; sites, ?_, ?_⟩
  · rw [← ordOp_mul _ o oE, ← ordOp_mul _ o' oE]
    refine norm_move_le L γ R (o.mul oE) (o'.mul oE) (by positivity) ?_
    obtain ⟨𝕜₀, lin⟩ := ob.linear
    obtain ⟨𝕜₁, lin'⟩ := ((fn (𝕜 := ⊥) k).isOper.mul_left ((isOper_view x k).isMult (j.isMult γ))).linear
    filter_upwards [a, a', lin, lin', eventually_power_le p b.1 γ k k' y] with i a a' lin lin' big v
    obtain ⟨𝕜, c, c', has, g⟩ := ((eventually_ge_atTop 𝕜₀).and ((eventually_ge_atTop 𝕜₁).and ((Coef.eventually_has z).and
      (eventually_isFn_poly L.toJets (k' • z) ((q' i * trunc L.toJets β i) · v))))).exists
    have mon := isFn_monomial has (L.deg i v)
    have g' := (lin 𝕜 c).isFn mon
    refine ⟨𝕜, _, g, jet_poly .., fun f int => ?_⟩
    have g₂ := ((int.1.mono bot_le).mul g').comp (Lam.isFn_gamma_smul isFn_id γ⁻¹)
    simp only [Pi.mul_apply]
    rw [← mulVec_mulVec, low int.1 g g', e, a 𝕜 _ g₂, ← size_eq_pow]
    swap
    · have := a' 𝕜 _ mon
      rw [inv_smul_smul, jet_monomial, mulVec_mulVec, mulVec_single_one] at this
      rw [jet_poly]; exact (congrArg _ this).trans (by simp)
    have sm : (ℓ : ℝ≥0)⁻¹ ^ 2 * height y < 1 := inv_pow_mul_height_lt hy one_lt_two
    have cauchy := (((lin' 𝕜 c').isFn g₂).cauchy (B := size (poles x y + β) i) sm).1 fun w d => by
      have one := spread_of_mem_disc sm d
      have two (j) : Lam.spread ((γ⁻¹ • k • w) j) ((k' • z) j) = 1 := by
        rw [eq_inv_smul_iff.2 e]; simpa [Lam.smul_eq_unitMat] using one j
      have three : k'⁻¹ • γ⁻¹ • k • w ∈ region Hs₂ 0 := mem_region_pi.2 fun j =>
        (Lam.mem_region_congr (by rw [← Lam.spread_smul (k' j)]; simpa using two j)).2 (mem_region_pi.1 hz j)
      simp only [nnnorm_mul]
      grw [monomial_le_one hz three, int.2 _ (mem_region_pi.2 fun j => (Lam.mem_region_congr (two j)).2 (mem_region_pi.1 r j)), ← big w one]
      simp only [Pi.one_apply, one_mul, mul_one, j, le_refl]
    refine pi_nnnorm_le_iff.2 fun u => ?_
    rw [trunc_mulVec]; split_ifs with l
    · have := one_pos.trans one_lt_ell
      refine ((le_div_iff₀ (by positivity)).2 (cauchy _)).trans ?_
      rw [inv_pow, inv_pow, div_inv_eq_mul, ← pow_mul, size, ← NNReal.rpow_add_natCast this.ne']
      exact NNReal.rpow_le_rpow_of_exponent_le one_lt_ell.le (by push_cast; linarith)
    · simp
  have zero := norm_move_le (z := k' • z) L γ R (o.mul oE) (Ordinary.one.sub oE) le_rfl <| .of_forall fun i v => by
    obtain ⟨𝕜, g⟩ := (eventually_isFn_poly L.toJets (k' • z) ((1 - trunc L.toJets β i) · v)).exists
    refine ⟨𝕜, _, g, jet_poly .., fun f int => ?_⟩
    simp only [Pi.mul_apply]
    rw [← mulVec_mulVec, low int.1 g isFn_zero]
    · simp [← Pi.zero_def, Jets.jet_zero]
    · ext u; by_cases e : u = v <;> simp +contextual [trunc, mulVec_diagonal, ← Pi.zero_def, Jets.jet_zero, e]
  rw [norm_le_zero_iff, ordOp_mul _ o oE, SteinbergRankThree.ordOp_sub _, L.chart_one, mul_sub, mul_sub, mul_one, sub_eq_zero] at zero
  have inv := A' (L.app (view x k') (L.only Z s))
  rw [← Module.End.mul_apply, ← Jets.app_comp ob (isOper_view ..), Jets.app_congr (ob.comp (isOper_view ..)) .id (.of_forall fun i f _ => viewInv_view x k' i f),
    Jets.app_id, inv_smul_smul, Module.End.one_apply] at inv
  have act : L.app (view x k) (L.only (γ • Z) s) = L.app (fun i f z => view x k i (j γ i) z * f (k • z)) (L.push γ (L.only Z s)) := by
    rw [← Label.act_only_of_mem sec γ h l, Label.act, Module.End.mul_apply, ← Module.End.mul_apply, Jets.mul, ← Jets.app_comp (isOper_view ..) (j.isMult γ).isOper]
    congr 2; ext; simp [view, mul_assoc]
  have EE : E * E = E := by rw [← ordOp_mul _]; simp [E]
  rw [cell_mul, cell_mul, Cuts.only_app _ (isOper_view ..), Cuts.only_app _ (isOper_view ..), act, A, ← e, Label.push_apply, inv_smul_smul, ← mul_assoc, ← mul_assoc,
    zero]
  simp only [mul_assoc]; rw [inv, ← mul_assoc E E, EE]

end SteinbergForms.Deform
