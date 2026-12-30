import Gln.GaussianModel.Ramanujan.Labels.Mixtures.Rounding
import Gln.GaussianModel.Ramanujan.Labels.States.Levels
import Gln.GaussianModel.Ramanujan.Pigeonhole.Grading

noncomputable section

namespace RamanujanBound.Labels

open GaussianFoundations Maass MeasureTheory Finset Filter Topology Real

variable {L : Lin} [Tensor L] [Complete L] [IsRich L] {Γ Ω G κ Y : Type} [Group Γ] [MulAction Γ Ω] [MeasurableSpace Ω] [Group G] [Fintype κ] [Fintype Y]
  {a : Γ → Ω → G} {μ : Measure Ω} {ε : ℝ}

omit [IsRich L] in
theorem gibbs_diag (μ : Measure Ω) [IsFiniteMeasure μ] (α : SimpleFunc Ω (Y → Whole L)) {N : ℕ} (l : ∀ ω y, (α ω y).N ≤ N) :
    gibbs (massOf μ (α.map fun α (r : Fin N) => RamanujanBound.diag fun y => (α y).step r)) = ∑ y, gibbs fun Z => ∫ ω, (α ω y).mass Z ∂μ := by
  let : LinearOrder Y := .lift' _ (Fintype.equivFin Y).injective
  let P : Grading L Y := Pigeon.gradingOfOrder
  have sum (Z) : ∑ y, rk (P.piece y Z) = rk Z := by simpa using P.grades.2 Z
  let ψ (y) := α.map fun α (r : Fin N) => (α y).step r
  have e (y) : (fun Z => ∫ ω, (α ω y).mass Z ∂μ) = massOf μ (ψ y) := by simp only [fun ω Z => (α ω y).mass_eq (Z := Z) (l ω y), sum_range]; rfl
  have int (X : Y → L.Sub Unit) : ∑ y, massOf μ (ψ y) (X y) = ∫ ω, ∑ r : Fin N, ∑ y, rk ((α ω y).step r ⊓ X y) ∂μ :=
    (integral_finsetSum _ fun y _ => integrable_step μ (ψ y) fun A => ∑ r, rk (A r ⊓ X y)).symm.trans (integral_congr_ae (.of_forall fun _ => sum_comm))
  have f := isMass_massOf μ (α.map fun α (r : Fin N) => RamanujanBound.diag fun y => (α y).step r)
  have on (X) : massOf μ (α.map fun α (r : Fin N) => RamanujanBound.diag fun y => (α y).step r) (RamanujanBound.diag X) = ∑ y, massOf μ (ψ y) (X y) := by
    rw [int, massOf]; congr! 3; rw [← rk_diag]; congr 1; ext; simp [forall_and]
  simp only [e]
  refine f.integrates.unique (.sum univ fun y => (isMass_massOf μ (ψ y)).integrates) fun s => ?_
  rw [sum_sub_distrib]; congr 1; swap
  · split_ifs; exacts [.trans (congrArg _ (by ext; simp)) (on fun _ => ⊤), by simp]
  refine le_antisymm ?_ (le_trans (by simp [on, peak, mul_sum]) (f.le_peak _ (RamanujanBound.diag fun y => mixture (massOf μ (ψ y)) (exp s))))
  rw [peak]; generalize mixture (L := L) (ι := Y) _ _ = Z
  refine le_trans ?_ (sum_le_sum fun y _ => (isMass_massOf μ (ψ y)).le_peak _ (P.piece y Z))
  rw [sum_sub_distrib, ← mul_sum, sum, int, sub_le_sub_iff_right]
  refine integral_mono (integrable_step μ _ fun A : Fin N → L.Sub Y => ∑ r, rk (A r ⊓ Z))
    (integrable_step μ α fun α => ∑ r : Fin N, ∑ y, rk ((α y).step r ⊓ P.piece y Z)) fun ω => sum_le_sum fun r _ => (sum _).ge.trans (sum_le_sum fun y _ => ?_)
  exact rk_mono (le_inf (((P.piece y).mono' inf_le_left).trans (P.piece_diag y _).le) ((P.piece y).mono' inf_le_right))

variable [IsProbabilityMeasure μ]

theorem HasLogarithmicTests.exists_wholeSheaves (h : HasLogarithmicTests L a μ) (S : Finset G) (P : SimpleFunc Ω κ) (pos : 0 < ε) :
    ∃ (Ω₀ : Set Ω) (Y : Type) (_ : Fintype Y) (_ : Nonempty Y) (act : G → Equiv.Perm Y) (α : SimpleFunc Ω (Y → Whole L)), ∃ M > 0,
      MeasurableSet Ω₀ ∧ μ.real Ω₀ᶜ ≤ ε ∧ (∀ g ∈ S, ∀ h ∈ S, g * h ∈ S → act (g * h) = act g * act h) ∧ (∀ ω y, (α ω y).mass ⊤ ≤ M) ∧
        (∀ ω ∈ Ω₀, ∀ y, (1 - ε) * M ≤ (α ω y).mass ⊤) ∧
          (∀ γ ω y, ω ∈ Ω₀ → γ • ω ∈ Ω₀ → a γ ω ∈ S → ∀ N ≥ (α (γ • ω) (act (a γ ω) y)).N,
            ∑ r ∈ range N, exc ((α ω y).step r) ((α (γ • ω) (act (a γ ω) y)).step r) ≤ 2 * ε * M) ∧
              ∑ y, (gibbs (fun Z => ∫ ω, (α ω y).mass Z ∂μ) - ∑ A, gibbs fun Z => ∫ ω in P ⁻¹' {A}, (α ω y).mass Z ∂μ) ≤ M * (Fintype.card Y * ε) := by
  classical
  obtain ⟨Ω₀, κ', _, Q, r, meas, small, h⟩ := h S κ P ε pos
  have := Fintype.ofFinite κ'
  have ne := nonempty_of_isProbabilityMeasure μ
  have := ne.map Q; have := ne.map P
  have E : (1 : ℝ) ≤ Fintype.card (κ' × κ') := Nat.one_le_cast.2 Fintype.card_pos
  obtain ⟨K, hK⟩ := (((tendsto_pow_atTop_nhds_zero_of_lt_one (r := 1 - 1 / (18 * Fintype.card (κ' × κ') : ℝ)) (sub_nonneg.2 (div_le_one_of_le₀ (by linarith) (by linarith)))
    (sub_lt_self _ (by positivity))).const_mul (Fintype.card (κ' × κ') * (2 * Fintype.card κ) : ℝ)).eventually_le_const (u := ε / 2) (by simpa)).exists
  obtain ⟨n, Φ, big, tells⟩ := h ((2 / ε + 1) * (1 + log (Fintype.card (κ' × κ))) * (K * r))
  have := Fintype.ofFinite Φ.U; have := Fintype.ofFinite Φ.Y; have := ne.map Φ.u
  let u := Φ.u.pair (Q.pair P)
  obtain ⟨V, _, v, inj, range⟩ : ∃ (V : Type) (_ : Fintype V) (v : V → Φ.U × κ' × κ), v.Injective ∧ Set.range v = u '' Ω₀ :=
    ⟨u '' Ω₀, inferInstance, _, Subtype.val_injective, Subtype.range_val⟩
  let p (w : V) := μ.real (Ω₀ ∩ u ⁻¹' {v w})
  have int (s : Set κ) (F : Φ.U → ℝ) : ∫ ω in P ⁻¹' s, (if ω ∈ Ω₀ then F (Φ.u ω) else 0) ∂μ = ∑ w with (v w).2.2 ∈ s, p w * F (v w).1 := by
    have m (w) := meas.inter (u.measurableSet_fiber (v w))
    simp only [p, ← smul_eq_mul, ← integral_indicator_const _ (m _)]
    rw [← integral_finsetSum _ fun w _ => (integrable_const _).indicator (m w), ← integral_indicator (P.measurableSet_preimage s)]; congr with ω
    by_cases i : ω ∈ Ω₀; swap; · simp [i]
    obtain ⟨w, e⟩ := range.ge ⟨ω, i, rfl⟩
    simp [Set.indicator_apply, i, ← e, inj.eq_iff]; rw [e]; rfl
  obtain ⟨c, ⟨c0, c1⟩, near⟩ := (Eventually.and (Ioo_mem_nhdsLT (one_pos (α := ℝ)))
    ((((continuous_pow n).tendsto 1).eventually_const_le (u := 1 - ε) (by simpa)).filter_mono nhdsWithin_le_nhds)).exists
  obtain ⟨m, m0, fine⟩ := ((eventually_gt_atTop 0).and (eventually_all.2 fun x : Φ.Y × Φ.U × Fin n => (Φ.ψ x.1 x.2.1 x.2.2).eventually_round c1)).exists
  have logV := log_natCast_nonneg (Fintype.card V)
  obtain ⟨j, le, gain⟩ := Φ.exists_power m0 (fun w => (v w).1) (fun w => (v w).2.2) (fun w => (v w).2.1) (r := r) (K := K)
    (B := ⌈2 / ε * (1 + log (Fintype.card V))⌉₊) (by positivity) (by
      have : 1 + log (Fintype.card V) ≤ (1 + log (Fintype.card (κ' × κ))) * (1 + log (Nat.card Φ.U)) := by
        have : log (Fintype.card V) ≤ log (Fintype.card (Φ.U × κ' × κ)) := by
          obtain e | e := (Fintype.card V).eq_zero_or_pos
          · rw [e, Nat.cast_zero, log_zero]; positivity
          · gcongr; exact Fintype.card_le_of_injective v inj
        rw [Fintype.card_prod, Nat.cast_mul, log_mul (by positivity) (by positivity)] at this; rw [Nat.card_eq_fintype_card]
        nlinarith [log_natCast_nonneg (Fintype.card Φ.U), log_natCast_nonneg (Fintype.card (κ' × κ))]
      rw [← Nat.cast_le (α := ℝ)]; push_cast
      grw [← big, mul_right_comm _ (K * r : ℝ), mul_assoc (2 / ε + 1), ← this, Nat.ceil_lt_add_one (by positivity)]; gcongr ?_ * _; linarith)
    (fun w w' ne y j l => by
      choose ω mem e using fun w => range.le ⟨w, rfl⟩
      simp only [← e] at ne ⊢
      obtain ⟨i, m, T, o, yes, no⟩ := tells _ (mem w) _ (mem w') ne y j l
      exact ⟨i, m, T, o, fun x e => yes _ ⟨mem x, e⟩, fun x e => no _ ⟨mem x, e⟩⟩) (p := p) (fun _ => measureReal_nonneg) (by
      have := (int .univ fun _ => 1).ge.trans (integral_mono_of_nonneg (.of_forall fun _ => ite_nonneg zero_le_one le_rfl) (integrable_const 1)
        (.of_forall fun _ => by dsimp only; split_ifs <;> simp))
      simpa using this)
  have large (y u) : (1 - ε) * m ^ j ≤ (Φ.power m y u j).mass ⊤ := by
    grw [near, pow_le_pow_of_le_one c0.le c1.le le, ← mul_pow, Φ.power_mass m y u le, pow_eq_prod_const]; gcongr with i h
    exact fine (y, u, ⟨i, (mem_range.1 h).trans_le le⟩)
  obtain ⟨α, on, mass⟩ : ∃ α : SimpleFunc Ω (Φ.Y → Whole L), (∀ ω ∈ Ω₀, ∀ y, α ω y = Φ.power m y (Φ.u ω) j) ∧
      ∀ ω y Z, (α ω y).mass Z = if ω ∈ Ω₀ then (Φ.power m y (Φ.u ω) j).mass Z else 0 :=
    ⟨.piecewise Ω₀ meas (Φ.u.map fun u y => Φ.power m y u j) (.const _ fun _ => ⟨⊥, antitone_const, 0, rfl⟩), by simp +contextual,
      fun ω y Z => by split_ifs with i <;> simp [i, Whole.mass]⟩
  refine ⟨Ω₀, Φ.Y, ‹_›, inferInstance, Φ.act, α, m ^ j, by positivity, meas, small, Φ.act_mul, fun ω y => ?_, fun ω i y => on ω i y ▸ large .., fun γ ω y i k s => ?_, ?_⟩
  · rw [mass]; split_ifs; exacts [Φ.power_mass_le y _ m0 le, by positivity]
  · rw [on _ i, on _ k]; intro N l
    grw [Density.sum_excess_step_le _ _ (by positivity) (Φ.power_le _ _ m0 le) (Φ.power_le _ _ m0 le) l, Φ.move γ ω y i k s j le, ← large]; linarith
  refine le_trans (le_of_eq ?_) (gain.trans ?_)
  · simp only [mass]; congr! 4 with y _ Z A
    · simpa using int .univ fun u => (Φ.power m y u j).mass Z
    · ext Z; simpa using int {A} fun u => (Φ.power m y u j).mass Z
  gcongr _ * (_ * ?_); grw [hK, ← Nat.le_ceil]; exact le_of_eq (by field_simp; ring)

theorem exists_step_pi {α : Type} (s : Y → SimpleFunc Ω α) : ∃ t : SimpleFunc Ω (Y → α), ∀ ω y, t ω y = s y ω :=
  ⟨⟨fun ω y => s y ω, fun x => by convert MeasurableSet.iInter fun y => (s y).measurableSet_fiber (x y); ext; simp [funext_iff],
    (Set.Finite.pi fun y => (s y).finite_range).subset (by rintro _ ⟨ω, rfl⟩; simp)⟩, fun _ _ => rfl⟩

variable [MeasurableConstSMul Γ Ω] [SMulInvariantMeasure Γ Ω μ] [Countable G]

theorem HasLogarithmicTests.exists_densities (h : HasLogarithmicTests L a μ) (meas : ∀ γ g, MeasurableSet {ω | a γ ω = g}) (cocycle : ∀ γ δ ω, a (γ * δ) ω = a γ (δ • ω) * a δ ω)
    {T : Finset Γ} (one : 1 ∈ T) {D : Finset (Set Ω)} (colours : ∀ C ∈ D, MeasurableSet C) {δ : ℝ} (pos : 0 < δ) :
    ∃ (κ Y : Type) (_ : Fintype κ) (_ : Fintype Y) (N : ℕ) (P : SimpleFunc Ω κ) (ψ ψ' : SimpleFunc Ω (Fin N → L.Sub Y)) (g : _) (m : ℝ),
      Densities μ P ψ ψ' T g m δ ∧ (∀ C ∈ D, ∃ s, C = P ⁻¹' s) ∧ m ≤ N * Fintype.card Y := by
  classical
  have := nonempty_of_isProbabilityMeasure μ
  obtain ⟨ε, ε0, tiny⟩ := exists_pos_mul_lt pos (1 + 4 * #T)
  have tame (S : Finset G) : MeasurableSet {ω | ∀ γ ∈ T, a γ ω ∈ S} := by
    convert T.measurableSet_biInter fun γ _ => S.measurableSet_biUnion fun g _ => meas γ g; ext; simp
  obtain ⟨S, S1, rare⟩ : ∃ S : Finset G, 1 ∈ S ∧ μ.real {ω | ∀ γ ∈ T, a γ ω ∈ S}ᶜ ≤ ε := by
    have := tendsto_measure_iInter_atTop (μ := μ) (fun S => (tame S).compl.nullMeasurableSet)
      (fun S S' l => Set.compl_subset_compl.2 fun ω h γ m => mem_of_subset l (h γ m)) ⟨∅, measure_ne_top _ _⟩
    rw [Set.iInter_eq_empty_iff.2 fun ω => ⟨T.image (a · ω), by simp; grind⟩, measure_empty] at this
    obtain ⟨S, l, k⟩ := ((eventually_ge_atTop {1}).and (this.eventually_le_const (ENNReal.ofReal_pos.2 ε0))).exists
    exact ⟨S, by simpa using l, ENNReal.toReal_le_of_le_ofReal ε0.le k⟩
  obtain ⟨κ, _, P, cells, const⟩ : ∃ (κ : Type) (_ : Fintype κ) (P : SimpleFunc Ω κ), (∀ C ∈ D, ∃ s, C = P ⁻¹' s) ∧
      ∀ γ ∈ T, ∀ ω, a γ ω ∈ S → a γ (Function.invFun P (P ω)) = a γ ω := by
    obtain ⟨P, e⟩ := exists_step_pi fun C : D => .piecewise C.1 (colours C C.2) (.const _ true) (.const _ false)
    obtain ⟨Q, f⟩ := exists_step_pi fun x : T × S => .piecewise _ (meas x.1 x.2) (.const _ true) (.const _ false)
    refine ⟨_, inferInstance, P.pair Q, fun C m => ⟨{x | x.1 ⟨C, m⟩}, by ext; simp [e, Set.piecewise]⟩, fun γ i ω k => ?_⟩
    simpa [f, Set.piecewise] using congrArg (·.2 (⟨γ, i⟩, ⟨_, k⟩)) (Function.apply_invFun_apply (f := P.pair Q) (a := ω))
  obtain ⟨Ω₀, Y, _, _, act, α, M, M0, m0, small, mul, le, large, move, gain⟩ := h.exists_wholeSheaves S P ε0
  obtain ⟨N, room, bound⟩ := ((tendsto_natCast_atTop_atTop.eventually_ge_atTop M).and
    (α.range.eventually_all.2 fun α _ => eventually_all.2 fun y => eventually_ge_atTop (α y).N)).exists
  rw [SimpleFunc.forall_mem_range] at bound
  obtain ⟨Ω₁, m1, few, good⟩ : ∃ Ω₁, MeasurableSet Ω₁ ∧ μ.real Ω₁ᶜ ≤ #T * (ε + ε) ∧ ∀ ω ∈ Ω₁, ∀ η ∈ T, η • ω ∈ Ω₀ ∩ {ω | ∀ γ ∈ T, a γ ω ∈ S} := by
    refine ⟨_, T.measurableSet_biInter fun η _ => measurable_const_smul η (m0.inter (tame S)), ?_, fun _ => Set.mem_iInter₂.1⟩
    rw [Set.compl_iInter₂, ← nsmul_eq_mul]; refine (measureReal_biUnion_finset_le ..).trans (sum_le_card_nsmul _ _ _ fun η _ => ?_)
    rw [← Set.preimage_compl, Measure.real, measure_preimage_smul, Set.compl_inter]; exact (measureReal_union_le ..).trans (add_le_add small rare)
  have good1 (ω i) := good ω i 1 one; simp only [one_smul] at good1
  obtain ⟨α', shift⟩ := exists_step_pi fun γ : T => α.comp (γ.1 • ·) (measurable_const_smul _)
  obtain ⟨ψ', on, off⟩ : ∃ ψ' : SimpleFunc Ω (Fin N → L.Sub Y),
      (∀ ω ∈ Ω₁, ∀ r, ψ' ω r = RamanujanBound.diag fun y => ⨅ γ : T, (α (γ.1 • ω) (act (a γ ω) y)).step r) ∧ ∀ ω ∉ Ω₁, ψ' ω = ⊥ :=
    ⟨.piecewise Ω₁ m1 ((P.pair α').map fun x r => RamanujanBound.diag fun y => ⨅ γ : T, (x.2 γ (act (a γ (Function.invFun P x.1)) y)).step r) (.const _ ⊥),
      fun ω i r => by simp [i, shift, fun γ : T => const γ γ.2 ω ((good1 ω i).2 γ γ.2)], by simp +contextual⟩
  have act1 : act 1 = 1 := by simpa using mul 1 S1 1 S1 (by simpa)
  have a1 (ω) : a 1 ω = 1 := by simpa using cocycle 1 1 ω
  have mass (ω y) : ∑ r : Fin N, rk ((α ω y).step r) = (α ω y).mass ⊤ := by simp [(α ω y).mass_eq (bound ω y), sum_range]
  refine ⟨κ, Y, ‹_›, ‹_›, N, P, α.map fun α r => RamanujanBound.diag fun y => (α y).step r, ψ', fun γ A => .ofMat (.pull ⇑(act (a γ (Function.invFun P A)))⁻¹), Fintype.card Y * M,
    ⟨by positivity, fun ω => ?_, ?_, ?_, one, by ext; simp [a1, act1], fun γ A v w e => ?_, fun γ m ω r v k => ?_, fun γ m η n k ω r v l => ?_⟩, cells, by grw [room, mul_comm]⟩
  · simp only [SimpleFunc.map_apply, rk_diag]; rw [sum_comm]; simpa [mass] using sum_le_sum (s := univ) fun y _ => le ω y
  · have this (ω) : Fintype.card Y * M * (1 - ε - #T * (2 * ε) - Ω₁ᶜ.indicator 1 ω) ≤ ∑ r, rk (ψ' ω r ⊓ ⊤) := by
      by_cases i : ω ∈ Ω₁; swap
      · exact (mul_nonpos_of_nonneg_of_nonpos (by positivity) (by simp [i]; nlinarith [(#T).cast_nonneg (α := ℝ)])).trans (sum_nonneg fun _ _ => rk_nonneg _)
      simp only [on ω i, inf_top_eq, rk_diag]; rw [sum_comm, mul_assoc, ← nsmul_eq_mul]; refine card_nsmul_le_sum _ _ _ fun y _ => ?_
      have A := sum_le_sum (s := univ) fun (r : Fin N) _ => (sub_le_iff_le_add'.2 (rk_le_rk_add_excess ((α ω y).step r) _)).trans
        (excess_iInf_le_sum (X := fun γ : T => (α (γ.1 • ω) (act (a γ ω) y)).step r) (fun _ => le_rfl) (hasSum_fintype _))
      have B := sum_le_sum (s := univ) fun (γ : T) _ => move γ ω y (good1 ω i).1 (good ω i γ γ.2).1 ((good1 ω i).2 γ γ.2) N (bound ..)
      simp only [sum_range, sum_const, card_univ, Fintype.card_coe, nsmul_eq_mul] at B
      rw [sum_sub_distrib, mass, sum_comm] at A; rw [Set.indicator_of_notMem (by simpa)]; linarith [large ω (good1 ω i).1 y]
    have i := (integrable_const (μ := μ) (1 : ℝ)).indicator m1.compl
    refine le_trans ?_ (integral_mono (((integrable_const _).sub i).const_mul _) (integrable_step μ ψ' fun X => ∑ r, rk (X r ⊓ ⊤)) this)
    rw [integral_const_mul, integral_sub' (integrable_const _) i, integral_indicator_const _ m1.compl, ← one_sub_mul δ, mul_comm]
    exact mul_le_mul_of_nonneg_left (by simp; linarith) (by positivity)
  · simp only [gibbs_diag _ α bound]; rw [sum_comm, ← sum_sub_distrib]
    grw [gain, show ε ≤ δ by nlinarith [(#T).cast_nonneg (α := ℝ)]]; linarith
  · exact (Equiv.surjective (act (a γ (Function.invFun P A)))⁻¹).injective_comp_right (by simpa [Function.comp_def] using e)
  · by_cases i : ω ∈ Ω₁; swap; · rw [off ω i] at k; rw [Lin.Sub.mem_bot.1 k, map_zero]; exact zero_mem _
    rw [on ω i, RamanujanBound.mem_diag] at k; rw [const γ m ω ((good1 ω i).2 γ m)]
    exact RamanujanBound.mem_diag.2 fun y => by simpa using iInf_le (α := L.Sub Unit) _ ⟨γ, m⟩ (k ((act (a γ ω))⁻¹ y))
  · by_cases i : ω ∈ Ω₁; swap; · rw [off ω i] at l; simp only [Lin.Sub.mem_bot.1 l, map_zero]
    have x := (good ω i η n).2 γ m; have y := (good1 ω i).2 η n; have z := (good1 ω i).2 _ k
    rw [const _ m _ x, const _ n _ y, const _ k _ z, cocycle, mul _ x _ y (cocycle .. ▸ z)]; simp

end RamanujanBound.Labels
