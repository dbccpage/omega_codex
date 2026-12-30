import Gln.GaussianModel.SteinbergForms.Cycles.ScalarSections.LaminationAxioms
import Gln.GaussianModel.SteinbergForms.Cycles.ScalarSections.Module.RegularSequences
import Gln.GaussianModel.SteinbergForms.Minors.Nets.PartialKoszulComplex

noncomputable section

namespace SteinbergForms.Scalar

open GaussianFoundations Maass RankTwoForms SteinbergRankThree.Half SteinbergRankThree.Lam SteinbergForms.Lam Filter Topology Function
open SteinbergRankThree (AdicField Bop ℓ)
open SteinbergRankThree.Picard (IsTimes IsSect IsNet)

variable [SteinbergForms.Datum] {σ : Scale} {K : Lin} [Tensor K] [ValuedField K] [AdicField σ K] {V E ι : Type} [Fintype V] [Fintype ι]
  {v w : V → Width} {f g : σ → (V → LeafGroup) → (V → Hs₂) → Cl}

variable (σ V) in
def functions : Subalgebra ℚ_[ℓ] (σ → (V → LeafGroup) → (V → Hs₂) → Cl) where
  carrier := {f | IsTimes f}
  mul_mem' := IsTimes.mul
  add_mem' := IsTimes.add
  algebraMap_mem' t := IsTimes.of_isMult (.const (algebraMap _ _ t)) fun _ => isFn_const ((⊥ : Coef).1.algebraMap_mem t)

theorem isTimes (f : functions σ V) : IsTimes f.1 := f.2

variable (σ) in
def within (e : ι → V) : Subalgebra ℚ_[ℓ] (functions σ V) where
  carrier := {f | ∃ a : functions σ ι, f.1 = fun i g z => a.1 i (g ∘ e) (z ∘ e)}
  mul_mem' := fun ⟨a, p⟩ ⟨b, q⟩ => ⟨a * b, congr($p * $q)⟩
  add_mem' := fun ⟨a, p⟩ ⟨b, q⟩ => ⟨a + b, congr($p + $q)⟩
  algebraMap_mem' t := ⟨algebraMap _ _ t, rfl⟩

variable (σ) in
abbrev bundle (w : V → Width) : Cocycle σ (V → Hs₂) (V → Γ) := .pi fun a => Lam.canonical ((Lam.rate⁻¹ • w) a)

theorem bundle_add (a : 0 ≤ w) (b : 0 ≤ v) : (bundle σ (w + v)).Same (bundle σ w * bundle σ v) := fun γ =>
  have p := (inv_pos.2 Lam.rate_pos).le
  (eventually_all.2 fun x => Lam.canonical_add (smul_nonneg p (a x)) (smul_nonneg p (b x)) (γ x)).mono fun i e => funext fun z => by
    simp only [Cocycle.pi, Cocycle.mul_apply, ← Finset.prod_mul_distrib]
    exact Finset.prod_congr rfl fun x _ => by rw [smul_add]; exact congrFun (e x) (z x)

variable (v f) in
structure HasWidth : Prop where
  nonneg : 0 ≤ v
  smul (γ g) : IsNull fun i z => f i g z - bundle σ v γ i z * f i (γ⁻¹ • g) (γ⁻¹ • z)

theorem HasWidth.mul (a : HasWidth w f) (b : HasWidth v g) (s : IsTimes f) (t : IsTimes g) : HasWidth (w + v) (f * g) := ⟨add_nonneg a.1 b.1, fun γ x =>
  (((a.smul γ x).mul_left (t.isMult x)).add ((b.smul γ x).mul_left (((bundle σ w).isMult γ).mul ((s.isMult (γ⁻¹ • x)).smul γ⁻¹)))).congr <|
    (bundle_add a.1 b.1 γ).mono fun i e => funext fun z => by simp only [e, Cocycle.mul_apply, Pi.mul_apply]; ring⟩

theorem HasWidth.add (a : HasWidth v f) (b : HasWidth v g) : HasWidth v (f + g) :=
  ⟨a.1, fun γ x => ((a.smul γ x).add (b.smul γ x)).congr (.of_forall fun i => funext fun z => by simp only [Pi.add_apply]; ring)⟩

theorem HasWidth.const (t : ℚ_[ℓ]) : HasWidth (σ := σ) (0 : V → Width) (algebraMap _ _ t) :=
  ⟨le_rfl, fun _ _ => by simpa [Cocycle.pi, Lam.canonical] using IsNull.zero⟩

theorem HasWidth.maps (a : HasWidth v f) (p : 0 ≤ w) (γ g) :
    IsNull fun i z => bundle σ w γ i z * f i g z - bundle σ (w + v) γ i z * f i (γ⁻¹ • g) (γ⁻¹ • z) :=
  ((a.smul γ g).mul_left ((bundle σ w).isMult γ)).congr ((bundle_add p a.1 γ).mono fun i e => funext fun z => by simp only [e, Cocycle.mul_apply]; ring)

theorem HasWidth.of_isSect {n u} (h : IsSect 0 (Minors.canonicalPowerProduct₂ V n).1 u f) (p : 0 < u) (e : Lam.rate⁻¹ • v = fun a j => n a j * u) : HasWidth v f :=
  ⟨nonneg_of_smul_nonneg_of_pos_left (e ▸ fun _ _ => by dsimp; positivity) (inv_pos.2 Lam.rate_pos), fun γ g => (h.smul γ g).congr <|
    (Minors.Degrees.same (Minors.canonicalPowerProduct₂ V n) u γ).mono fun i k => funext fun z => by
      simp only [Minors.degree_canons] at k; rw [bundle, e, ← k]; simp⟩

variable [DecidableEq V] (R : Minors.Roots K V)

abbrev cox : Cox K R.pi.Fun (V → Width) where
  k := ℚ_[ℓ]
  R := functions σ V
  uncountable := Cardinal.aleph0_lt_mk_iff.1 (Cardinal.aleph0_lt_continuum.trans_le (continuum_le_cardinal_of_nontriviallyNormedField _))
  act := ⟨⟨fun f => R.pi.times f.1, fun f g => (isTimes f).times_mul g.2⟩, Cuts.times_zero, fun f g => (isTimes f).times_add g.2⟩
  Deg v f := HasWidth v f.1
  IsNet v q := ∃ (n : V → Fin 2 → ℕ) (u : ℝ), 0 < u ∧ (Lam.rate⁻¹ • v = fun a j => n a j * u) ∧ IsNet (Minors.canonicalPowerProduct₂ V n).1 u fun c => (q c).1
  nonneg h := h.1
  one := by simpa using HasWidth.const 1
  mul {_ _ f g} a b := a.mul b f.2 g.2
  const := .const
  net := fun ⟨n, u, p, e, h⟩ f m => by
    induction m using Submodule.span_induction with
    | mem _ m => obtain ⟨c, rfl⟩ := m; exact .of_isSect (h.power c).1 p e
    | zero => exact .of_isSect .zero p e
    | add f g _ _ a b => exact HasWidth.add a b
    | smul t f _ a => simpa [Algebra.smul_def] using (HasWidth.const t).mul a ((functions σ V).algebraMap_mem t) f.2

variable {R} {e : ι → V}

theorem free_single (a : ι) {t : Width} (p : t.Pos) : (cox R).Free (within σ e).toSubmonoid (Pi.single (e a) t) := by
  have net (n : Fin 2 → ℕ) (l : 1 ≤ n) {u : ℝ} (p : 0 < u) : (cox R).Free (within σ e).toSubmonoid (Pi.single (e a) (Lam.rate • fun j => n j * u)) := by
    obtain ⟨h, k⟩ := (Minors.wide_canons (k := fun _ : Unit => n) fun _ => l).exists_isNet σ
    obtain ⟨q, k⟩ := k u p
    have t := k.comap (φ := Minors.Stars.restrict fun _ => e a)
    refine (Cox.free_net (C := cox R) (q := fun c => ⟨_, (t.power c).1.1⟩) ⟨Pi.single (e a) n, u, p, ?_, ?_⟩).mono
      (Submodule.span_le (p := (within σ e).toSubmodule) |>.2 (Set.range_subset_iff.2 fun c => by
        exact ⟨⟨_, ((k.comap (φ := Minors.Stars.restrict fun _ => a)).power c).1.1⟩, rfl⟩))
    · ext b j; by_cases h : b = e a <;> simp [h, Lam.rate_pos.ne']
    · convert t using 1
      simp only [Minors.canons_single]; simp only [Minors.coe_canons, map_sum, map_nsmul, Finset.univ_unique, Finset.sum_singleton]; rfl
  obtain ⟨n, l⟩ := exists_nat_gt (t 0 / t 1 ⊔ t 1 / t 0 ⊔ 1)
  simp only [sup_lt_iff, div_lt_iff₀ (p _)] at l
  have one : 1 ≤ n := by exact_mod_cast l.2.le
  have d : 0 < (n : ℝ) ^ 2 - 1 := by nlinarith
  have r := Lam.rate_pos
  convert (net ![n, 1] (by simpa [Pi.le_def]) (div_pos (sub_pos.2 l.1.2) (mul_pos r d))).add
    (net ![1, n] (by simpa [Pi.le_def]) (div_pos (sub_pos.2 l.1.1) (mul_pos r d))) using 1
  rw [← Pi.single_add]; congr 1; ext j; fin_cases j <;> simp <;> field_simp <;> ring

theorem free (h : ∀ a, v a = 0 ∨ (v a).Pos) : (cox R).Free (⊤ : Submonoid (cox R).R) v := by
  rw [← Finset.univ_sum_single v]
  exact Finset.sum_induction _ _ (fun _ _ => .add) (.zero _) fun a _ =>
    (h a).elim (fun e => by simpa [e] using Cox.Free.zero ⊤) fun p => (free_single (e := id) a p).mono (by simp)

instance : (cox R).Ample := ⟨fun n _ _ => n, fun w =>
  (eventually_all.2 fun a => eventually_all.2 fun j => tendsto_natCast_atTop_atTop.eventually_gt_atTop (w a j)).exists.imp fun _ l =>
    free fun a => .inr fun j => sub_pos.2 (l a j)⟩

variable (R) in
def coxTopSubspace (w : V → Width) : R.pi.Sub := ⨆ _ : 0 ≤ w, sec R (Lam.rate⁻¹ • w)

theorem scalarSections_le_sec_smul (w) : coxTopSubspace R w ≤ sec R (Lam.rate⁻¹ • w) := iSup_const_le

theorem scalarSections_eq_sec_of_nonneg (p : 0 ≤ w) : coxTopSubspace R w = sec R (Lam.rate⁻¹ • w) := iSup_pos p

theorem dim_scalarSections_ne_top (w) : dim (coxTopSubspace R w) ≠ ⊤ := by
  lamination_instances (V → Hs₂) (V → Γ) (V → LeafGroup)
  exact dim_ne_top_of_le (Label.dim_sections_ne_top _ _) (scalarSections_le_sec_smul w)

theorem full_scalarSections (w) : SteinbergRankThree.Lam.Full (coxTopSubspace R w) := by
  by_cases p : 0 ≤ w
  exacts [scalarSections_eq_sec_of_nonneg (R := R) p ▸ R.pi.full_sections _, by rw [coxTopSubspace, iSup_neg p]; exact SteinbergRankThree.Lam.Full.ker (J := R.pi.toJets) .id]

theorem act_one {s} (m : s ∈ coxTopSubspace R w) : (cox R).act 1 s = s := (LinearMap.congr_fun Cuts.times_one _).trans (Label.mem_sections.1 (scalarSections_le_sec_smul _ m)).1

theorem cox_acts_scalarSections : (cox R).Acts (coxTopSubspace R) := fun v f w s (d : HasWidth _ _) m => by
  by_cases p : 0 ≤ w
  swap; simp [show s = 0 by simpa [coxTopSubspace, p] using m]
  lamination_instances (V → Hs₂) (V → Γ) (V → LeafGroup)
  refine (scalarSections_eq_sec_of_nonneg (add_nonneg p d.1)).ge (Label.mem_sections.2 ⟨(isTimes f).only_univ_times s, fun γ => ?_⟩)
  refine ((isTimes f).act_times (d.maps p γ) s).trans ?_
  rw [(Label.mem_sections.1 (scalarSections_le_sec_smul w m)).2]
  exact LinearMap.congr_fun ((isTimes f).commute_times_only (R.pi.isOpen_window.smul γ).measurableSet) s

theorem times_mem_null (h : IsTimes f) {e : E → Lam.Edge V} (o : ∀ k, (e k).start ≠ .inl (e k).tip) {α s} (m : s ∈ null R e α) :
    R.pi.times f s ∈ null R e α := by
  simp only [null, Lam.jointKer, Submodule.mem_iInf, Submodule.mem_comap] at m ⊢
  intro δ t Z z l
  rw [← Module.End.mul_apply, ← h.commute_times_only z]
  refine (iSup₂_le fun k j s a => Submodule.mem_iSup_of_mem k (Cuts.vanishTo_le_boxIdeal _ _ j ?_) :
    ⨆ k, R.pi.boxIdeal ((e k).dist (δ k)) (t k) ≤ .comap (R.pi.times f) (⨆ k, R.pi.boxIdeal ((e k).dist (δ k)) (t k))) (m δ t Z z l)
  have x := (e k).isAxis (o k) (δ k) j
  refine (x.mem_iff (h.only_univ_times s)).2 <| (isClosed_eq (Jets.continuous_app (x.isOper _)) continuous_const).mem_of_tendsto (h.tendsto_approx s) <|
    .of_forall fun π => x.along_eq_zero ?_ le_rfl
  exact Cuts.mix_mem (A := (R.pi.vanishTo ((e k).dist (δ k) j) (t k j)).toAddSubgroup) fun g _ => Cuts.only_mem_vanish (π.measurableSet_preimage _)
    (Cuts.mul_mem_vanish (h.isMult _) a (isWeight_of_le_one fun _ _ => pow_le_one' (x.le_one _) _))

theorem HasWidth.comap [DecidableEq ι] {e : ι ↪ V} {f : σ → (ι → LeafGroup) → (ι → Hs₂) → Cl} (h : HasWidth v fun i g z => f i (g ∘ e) (z ∘ e)) : HasWidth (v ∘ e) f := by
  classical
  refine ⟨fun _ => h.1 _, fun γ g r t => ?_⟩
  let S := Minors.TwoBlocks.of e
  obtain ⟨y⟩ : Nonempty ({v // v ∉ Set.range e} → Hs₂) := inferInstance
  obtain ⟨r', m⟩ := exists_region y
  refine (h.smul (S.glue γ 1) (S.glue g 1) (r ⊔ r') t).mono fun i l z k => ?_
  have l := l _ (S.glue_mem k m)
  simp only [bundle, Cocycle.pi, S.prod_eq] at l ⊢
  simpa [comp_def, show ∀ a, e a = S.l a from fun _ => rfl, Cocycle.one] using! l

end SteinbergForms.Scalar
