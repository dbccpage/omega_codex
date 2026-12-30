import Gln.GaussianModel.SteinbergForms.Cycles.Graphs.MonomialIdealKoszul
import Gln.GaussianModel.SteinbergRankThree.Picard.Nets.Sections.Main

namespace SteinbergForms.Lam.Graphs
open GaussianFoundations Maass RankTwoForms SteinbergRankThree.Half SteinbergRankThree.Lam SteinbergRankThree.Lam.Cuts Filter Topology MeasureTheory Function
open SteinbergRankThree (AdicField ℓ Bop)
open scoped NNReal Pointwise
open Finset
open SteinbergRankThree.Picard

noncomputable section

variable [SteinbergRankThree.Datum] {σ : Scale} {P Γ H : Type} [Leaf P] [TopologicalSpace H] [MeasureSpace H] {K : Lin} [Tensor K] [ValuedField K] [AdicField σ K]
  [Group Γ] [MulAction Γ P] [MulAction Γ H] (L : Label K P Γ H) (μ : Line P Γ H) (w : ℝ) (Ψ q : σ → H → P → Cl)

def orb (γ : Γ) (i : σ) (g : H) (z : P) : Cl := μ.factor γ z ^ expo w i * Ψ i (γ⁻¹ • g) (γ⁻¹ • z)

structure Sums : Prop where
  isTimes : IsTimes Ψ
  supp {g} : g ∉ L.window → ∀ i, Ψ i g = 0
  hasSum (s) : HasSum (fun γ => L.times (orb μ w Ψ γ) s) (L.times q s)

theorem sum_pow_sub_le {x : Γ → Cl} {b η : ℝ≥0} (l : ∀ γ, ‖x γ‖₊ ≤ b) (o : η ≤ 1) (h : {γ | η * b < ‖x γ‖₊}.Subsingleton) (F : Finset Γ) {n : ℕ} (p : n ≠ 0) :
    ‖∑ γ ∈ F, x γ ^ n - (∑ γ ∈ F, x γ) ^ n‖₊ ≤ η * b ^ n := by
  let y γ := if η * b < ‖x γ‖₊ then x γ else 0
  have a (γ) : ‖x γ - y γ‖₊ ≤ η * b := by simp only [y]; split_ifs with k <;> simp; exact not_lt.1 k
  have c (γ) : ‖y γ‖₊ ≤ b := by simp only [y]; split_ifs <;> simp [l]
  rw [← sub_sub_sub_cancel_right _ _ ((∑ γ ∈ F, y γ) ^ n)]
  refine ultra_sub ?_ (pow_sub_pow_le (by rw [← sum_sub_distrib]; exact ultra_sum fun γ _ => a γ) (ultra_sum fun γ _ => c γ) o n)
  rw [sum_pow_of_subsingleton (t := y) (h.anti fun γ k => by_contra fun n => k (ite_eq_right_iff.2 (absurd · n))) F p, ← sum_sub_distrib]
  exact ultra_sum fun γ _ => pow_sub_pow_le (a γ) (c γ) o n

variable {L μ w Ψ q} [IsLamination P Γ H] {j j' : Cocycle σ P Γ} {ν : Line P Γ H} {f : σ → H → P → Cl} {Z : Set H}

theorem isTimes_orb (h : IsTimes Ψ) (γ) : IsTimes (orb μ w Ψ γ) := by
  lamination_instances P Γ H
  exact (IsTimes.of_pow (μ.unit γ).1 w).mul (h.comp (continuous_const_smul γ⁻¹) (continuous_const_smul γ⁻¹).measurable (SteinbergRankThree.LeafAction.isFn γ⁻¹))

theorem act_times_orb (h : IsTimes Ψ) (e : j'.Same (j * μ.cocycle w)) (γ s) : L.act j' γ (L.times Ψ s) = L.times (orb μ w Ψ γ) (L.act j γ s) := by
  lamination_instances P Γ H
  have m := (continuous_const_smul (T := H) γ⁻¹).measurable
  have k := isTimes_orb (μ := μ) (w := w) h γ
  have c : Tendsto (fun π : SimpleFunc H H => (π.comp _ m).map (γ • ·)) (steps H) (steps H) := tendsto_iInf.2 fun Y =>
    tendsto_principal.2 <| (steps_mem ((continuous_const_smul γ).measurable Y.2)).mono fun π k g => by simpa using k (γ⁻¹ • g)
  refine tendsto_nhds_unique (((Label.continuous_act γ).tendsto _).comp (h.tendsto_approx s)) (((k.tendsto_approx _).comp c).congr fun π => ?_)
  trans L.mix (π.comp _ m) fun g => L.act j' γ (L.mul (Ψ · g) s)
  · refine mix_congr fun g _ => ?_
    have a := k.isMult (γ • π (γ⁻¹ • g))
    have b := (h.isMult (π (γ⁻¹ • g))).smul γ⁻¹
    change L.mul (orb μ w Ψ γ · (γ • π (γ⁻¹ • g))) _ = L.act j' γ (L.mul (Ψ · (π (γ⁻¹ • g))) s)
    rw [Label.act_eq, Label.act_eq, Label.push_mul γ (h.isMult _), ← Module.End.mul_apply, ← Jets.mul_mul a (j.isMult γ),
      ← Module.End.mul_apply (L.mul (j' γ)), ← Jets.mul_mul (j'.isMult γ) b]
    refine LinearMap.congr_fun (Jets.mul_congr (a.mul (j.isMult γ)) ((e γ).mono fun i e => funext fun z => ?_)) _
    simp [e, orb]; ring
  · refine .trans (Finset.sum_congr (Finset.coe_injective ?_) fun g _ => ?_) (map_sum ..).symm
    · simp only [SimpleFunc.coe_range]; exact (MulAction.surjective γ⁻¹).range_comp π
    · rw [Label.act_only γ (π.measurableSet_fiber g), ← Set.preimage_smul_inv]; rfl

theorem times_only (h : IsTimes f) (m : MeasurableSet Z) (e : ∀ g ∉ Z, ∀ i, f i g = 0) (s) : L.times f (L.only Z s) = L.times f s := by
  lamination_instances P Γ H
  obtain ⟨b, l⟩ := exists_le (only_univ_cut .univ s)
  have := (h.le_times l (isMetric_stair b).1 fun _ _ => .of_forall fun _ _ _ => le_rfl).only m.compl (τ := 0) fun _ => .of_forall fun i g m => by simp [e g m.1]
  rw [← only_times h .univ, h.only_univ_times] at this
  conv_rhs => rw [← h.only_univ_times, ← Z.union_compl_self, only_union m m.compl disjoint_compl_right]
  rw [LinearMap.add_apply, this.eq_zero, add_zero, only_times h m]

theorem Sums.mul (h : Sums L μ w Ψ q) (t : IsTimes q) (k : IsSect 0 ν w f) : Sums L (μ + ν) w (Ψ * f) (q * f) := by
  lamination_instances P Γ H
  refine ⟨h.1.mul k.1, fun m i => by simp [h.supp m], fun s => ?_⟩
  rw [t.times_mul k.1]; convert h.hasSum (L.times f s) using 2 with γ
  rw [show orb (μ + ν) w (Ψ * f) γ = orb μ w Ψ γ * orb ν w f γ by ext; simp [orb]; ring, (isTimes_orb h.1 γ).times_mul (isTimes_orb k.1 γ),
      k.1.times_eq_of_null (isTimes_orb k.1 γ) (by simpa [orb] using k.smul γ)]; rfl

theorem Sums.series_sub (h : Sums L μ w Ψ q) (e : j'.Same (j * μ.cocycle w)) {x y} (d : L.Decays j' (L.times Ψ x)) {I : L.Sub} (c : IsClosed (I : Set L.Fun))
    (k : ∀ γ : Γ, L.times (orb μ w Ψ γ) (L.act j γ x - L.only (γ • L.window) y) ∈ I) : L.series j' (L.times Ψ x) - L.times q y ∈ I := by
  refine (d.hasSum.sub (h.hasSum y)).tsum_eq ▸ tsum_mem c fun γ => ?_
  rw [act_times_orb h.1 e, ← times_only (isTimes_orb h.1 γ) (L.measurable_smul_window γ) (fun g m i => ?_) y, ← map_sub]; exact k γ
  ext; simp [orb, h.supp (mt Set.mem_smul_set_iff_inv_smul_mem.2 m)]

theorem exists_power (o : 0 < w) (pos : ∀ g z, 0 < μ.ω g z) {u : P → Cl} (fn : IsFn ⊥ u) {d : P → ℝ≥0} (one : ∀ z, d z ≤ 1)
    (decay : ∀ η > 0, ∀ᶠ R in atTop, ∀ z ∉ region P R, d z ≤ η) (top : ∀ g z, ‖u z‖₊ ≤ d z * μ.ω g z) {R} (far : ∀ z ∉ region P R, d z ≤ (ℓ : ℝ≥0)⁻¹)
    (sub : Z ⊆ L.window) (apart : ∀ γ : Γ, ∀ g ∈ Z, γ • g ∈ Z → ∀ z ∈ region P R, γ • z ∈ region P R → γ = 1) (t : IsTimes Ψ) (supp : ∀ g ∉ Z, (Ψ · g) = 0)
    (le : ∀ R g, (Ψ · g) ∈ bounded σ w R fun z => d z * μ.ω g z)
    (near : ∀ g ∈ Z, (Ψ · g) - (u ^ expo w ·) ∈ bounded σ w R ((ℓ : ℝ≥0)⁻¹ • μ.ω g)) :
    ∃ q, IsPower 0 μ w q ∧ Sums L μ w Ψ q ∧ ∀ g z (γ : Γ), γ⁻¹ • g ∈ Z → ‖u (γ⁻¹ • z)‖₊ = μ.ω (γ⁻¹ • g) (γ⁻¹ • z) → (g, z) ∈ units 0 μ w q := by
  classical
  lamination_instances P Γ H
  obtain ⟨q, sect, conv⟩ := Line.exists_series (φ := fun g i => Ψ i g) o t L.bounded (fun g n => supp g fun m => n (subset_closure (sub m))) one decay le
  choose r maps using fun γ : Γ => (SteinbergRankThree.LeafAction.isFn (P := P) γ⁻¹).exists_mapsTo
  let U g z (γ : Γ) := if γ⁻¹ • g ∈ Z then μ.factor γ z * u (γ⁻¹ • z) else 0
  have bound (g z γ) : ‖U g z γ‖₊ ≤ d (γ⁻¹ • z) * μ.ω g z := by
    simp only [U]; split_ifs; swap; simp
    grw [nnnorm_mul, top (γ⁻¹ • g), mul_left_comm, μ.keeps]
  have below (g z γ) := (bound g z γ).trans (mul_le_of_le_one_left' (one _))
  have large {g z γ} (l : (ℓ : ℝ≥0)⁻¹ * μ.ω g z < ‖U g z γ‖₊) : γ⁻¹ • g ∈ Z ∧ γ⁻¹ • z ∈ region P R :=
    ⟨by_contra fun n => by simp [U, n] at l, by_contra fun n => l.not_ge (by grw [bound, far _ n])⟩
  have single (g z) : {γ | (ℓ : ℝ≥0)⁻¹ * μ.ω g z < ‖U g z γ‖₊}.Subsingleton := fun γ a δ b => inv_mul_eq_one.1 <|
    apart _ _ (large b).1 (by simpa [mul_smul] using (large a).1) _ (large b).2 (by simpa [mul_smul] using (large a).2)
  replace near (g) (m : g ∈ Z) (R') : (Ψ · g) - (u ^ expo w ·) ∈ bounded σ w R' ((ℓ : ℝ≥0)⁻¹ • μ.ω g) := by
    filter_upwards [near g m, le R' g] with i a b z r
    by_cases k : z ∈ region P R; exact a z k
    exact (ultra_sub (b z r) (by simpa using pow_le_pow_left' (top g z) _)).trans (pow_le_pow_left' (mul_le_mul_left (far z k) _) _)
  have key (R g) : ∀ᶠ F : Finset Γ in atTop, ∀ᶠ i in σ.𝒰, ∀ z ∈ region P R, ‖q i g z - (∑ γ ∈ F, U g z γ) ^ expo w i‖₊ ≤ (ℓ : ℝ≥0)⁻¹ * μ.ω g z ^ expo w i := by
    filter_upwards [conv R g _ inv_ell_pos] with F a
    have p := (tendsto_exponent_atTop (σ := σ) o).eventually_ne_atTop 0
    have this (γ : Γ) : μ.move w γ (Ψ · (γ⁻¹ • g)) - (fun i z => U g z γ ^ expo w i) ∈ bounded σ w R ((ℓ : ℝ≥0)⁻¹ • μ.ω g) := by
      by_cases m : γ⁻¹ • g ∈ Z
      · refine Set.mem_of_eq_of_mem ?_ (μ.move_mem (d := fun _ => (ℓ : ℝ≥0)⁻¹) (maps γ R) (near _ m _))
        ext; simp [U, m, mul_pow, mul_sub]
      · exact p.mono fun i p => by simp [U, m, supp _ m, p]
    filter_upwards [mem_bounded.1 (add_mem a (sum_mem (t := F) fun γ _ => this γ)), p] with i l p z r
    rw [← sub_add_sub_cancel _ (∑ γ ∈ F, U g z γ ^ expo w i)]
    refine ultra_add (le_trans (by simpa using l z r) ((mul_pow ..).trans_le (mul_le_mul_left (pow_le_of_le_one zero_le inv_ell_lt_one.le p) _)))
      (sum_pow_sub_le (below g z) inv_ell_lt_one.le (single g z) F p)
  refine ⟨q, ⟨sect, fun R g => ?_⟩, ⟨t, fun m => congrFun (supp _ (mt (sub ·) m)), fun s => ?_⟩, fun g z γ m e => ?_⟩
  · obtain ⟨F, l⟩ := (key R g).exists
    refine ⟨1, one_pos, _, inv_ell_lt_one, fun z => ∑ γ ∈ F, U g z γ, .sum fun γ _ => ?_, by simpa using l⟩
    simp only [U]; split_ifs; exacts [(μ.unit γ).1.mul (fn.comp (SteinbergRankThree.LeafAction.isFn γ⁻¹)), isFn_zero]
  · refine tendsto_sub_nhds_zero_iff.1 (Jets.tendsto_zero.2 fun R a => ?_)
    obtain ⟨b, l⟩ := s.exists_bdd (R + 1)
    obtain ⟨η, p, small⟩ := exists_small (μ.isWeight_ω (σ := σ)) o L.bounded R (a - b)
    obtain ⟨R', far⟩ := (decay η p).exists
    filter_upwards [eventually_ge_atTop (IsLamination.proper (P := P) (Γ := Γ) (R ⊔ R') L.bounded).toFinset] with F big
    have k := IsTimes.sum (s := F) fun γ _ => isTimes_orb (μ := μ) (w := w) t γ
    rw [← LinearMap.sum_apply, ← times_sum fun γ _ => isTimes_orb t γ, ← LinearMap.sub_apply, ← k.times_sub sect.1]
    suffices _ by simpa using (k.sub sect.1).times_sub_mix (s := s) (R := R) (t := b + (a - b)) (π := .const H ()) (x := fun _ => 0) this
    intro g m; rw [sub_zero]
    refine l.mul_of_le ((k.sub sect.1).isMult g) (small g (subset_closure m) _ ?_)
    obtain ⟨F', x, y⟩ := ((conv R g η p).and (eventually_ge_atTop F)).exists
    convert neg_mem (add_mem x (sum_mem (t := F' \ F) (f := fun γ => μ.move w γ (Ψ · (γ⁻¹ • g))) fun γ n => ?_)) using 1
    · rw [sum_sdiff_eq_sub y]; ext; simp [orb]
    by_cases e : γ⁻¹ • g ∈ Z; swap; simp [supp _ e]
    refine bounded_mono le_rfl (fun z r => mul_le_mul' (far _ fun x => (mem_sdiff.1 n).2 (big ?_)) le_rfl) (μ.move_mem (g := g) (maps γ R) (le _ _))
    exact (Set.Finite.mem_toFinset _).2 ⟨⟨_, subset_closure (sub e), by simpa using subset_closure m⟩, _, region_mono le_sup_right x,
      by simpa using region_mono (le_max_left R R') r⟩
  · obtain ⟨R, r⟩ := exists_region z
    obtain ⟨F, l, k⟩ := ((key R g).and (eventually_ge_atTop {γ})).exists
    replace e : ‖U g z γ‖₊ = μ.ω g z := by simp only [U, m, ite_true, nnnorm_mul, e, μ.keeps]
    have a : ‖∑ γ ∈ F, U g z γ - U g z γ‖₊ ≤ (ℓ : ℝ≥0)⁻¹ * μ.ω g z := by
      rw [← sum_erase_eq_sub (k (mem_singleton_self γ))]
      exact ultra_sum fun δ n => not_lt.1 fun l => ne_of_mem_erase n (single g z l ((mul_lt_of_lt_one_left (pos g z) inv_ell_lt_one).trans_eq e.symm))
    filter_upwards [l] with i l
    have lt := (ultra_add (l z r) (pow_sub_pow_le a e.le inv_ell_lt_one.le _)).trans_lt (mul_lt_of_lt_one_left (pow_pos (pos g z) _) inv_ell_lt_one)
    rw [sub_add_sub_cancel, ← e, ← nnnorm_pow] at lt
    simpa [e] using (IsUltrametricDist.nnnorm_add_eq_max_of_nnnorm_ne_nnnorm lt.ne).trans (max_eq_right lt.le)

end

end SteinbergForms.Lam.Graphs
