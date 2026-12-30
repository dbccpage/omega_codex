import Gln.GaussianModel.SteinbergForms.Frames.Wronskians.NarrowExtension
import Gln.GaussianModel.SteinbergForms.Lamination.Diagonals.ProductsOfCells
import Gln.GaussianModel.SteinbergForms.Lamination.Forests.InvariantFamilies
import Gln.GaussianModel.SteinbergRankThree.Frames.Forms.Wronskians.LocalGeneration

noncomputable section
namespace SteinbergForms.Lam.Wronskian
open GaussianFoundations Maass RankTwoForms SteinbergRankThree.Half SteinbergRankThree.Lam SteinbergRankThree.Lam.Cuts Function Filter Topology SteinbergForms.Lam.Lists
open SteinbergRankThree (AdicField Bop)
open MvPowerSeries (coeff)
open SteinbergRankThree.Lam.Wronskian (Fills decays_only only_mem_ball)
open scoped NNReal Pointwise
variable [Datum] {σ : Scale} {K : Lin} [Tensor K] [ValuedField K] [AdicField σ K] {V : Type} [Fintype V] [DecidableEq V] {𝕜 : Coef}
  {x : V → LeafGroup × Hs₂} {y : V → Hs₂} {t : V → Width} {T : V → Finset Width} {A : V → Cell 𝔾} {Z : Set (V → LeafGroup)}

theorem coeff_onFactor_of {P : Type} [Leaf P] {B : (P → Cl) → P → Cl} {f : (V → P) → Cl} {d : Var (V → P) →₀ ℕ} {b} {y : V → P} (h : IsFn 𝕜 f)
    (k : IsFn 𝕜 (onFactor b B f)) (e : ∀ᶠ 𝕜 in atTop, ∀ g, IsFn 𝕜 g → coeff (d.split b) (taylor (y b) (B g)) = coeff (d.split b) (taylor (y b) g)) :
    coeff d (taylor y (onFactor b B f)) = coeff d (taylor y f) := by
  rw [← coeff_onFactor k (Finset.mem_singleton_self (d.split b)), ← coeff_onFactor h (Finset.mem_singleton_self (d.split b)), onFactor_onFactor]
  congr 2; ext z
  obtain ⟨_, a, e⟩ := ((h.eventually_slice z b).and e).exists
  exact congrFun (expand_eq_iff.2 (by simpa using e _ a)) _

def cells (x : V → LeafGroup × Hs₂) (a : V) : Edge V := ⟨.inr (x a), a⟩

def boxOp (y : V → Hs₂) (T : V → Finset Width) (i : σ) := expand (piJets fun a => staircaseJets m (T a) i) y

theorem isProjection_boxOp (y : V → Hs₂) (T) : IsProjection (boxOp (σ := σ) y T) (∏ a, mass 𝔾 (T a) / m.factorial ^ 2) :=
  (IsShape.pi fun a => isShape_stair 𝔾 (T a)).isProjection y

theorem isOper_boxOp (y : V → Hs₂) (T) : IsOper (boxOp (σ := σ) y T) := (isProjection_boxOp y T).isOper

section
variable (L : Cuts K (V → Hs₂) (V → LeafGroup))

def pointsIdeal (y : V → Hs₂) (t : V → Width) : L.Sub := ⨆ a, L.boxIdeal (fun j z => gap (y a j) (z a j)) (t a)

def cellsKer (x : V → LeafGroup × Hs₂) (A : V → Cell 𝔾) : L.Sub := jointKer L (cells x) fun a => SetLike.coe (A a)

variable {L} {s : L.Fun}

omit [DecidableEq V] in
theorem ideal_cells (δ t) : ideal L (cells x) δ t = pointsIdeal L (fun a => unitMat (δ a) • (x a).2) t := rfl

omit [DecidableEq V] in
theorem mem_cellsKer : s ∈ cellsKer L x A ↔ ∀ (δ : V → D'ˣ) t Z, MeasurableSet Z → (∀ g ∈ Z, ∀ a, (shift (x a).1 (g a) (δ a), t a) ∈ A a) →
    L.only Z s ∈ pointsIdeal L (fun a => unitMat (δ a) • (x a).2) t := by
  simp only [cellsKer, jointKer, Submodule.mem_iInf]; rfl

omit [DecidableEq V] in
theorem mem_pointsIdeal (a j) (h : s ∈ L.vanishTo (fun z => gap (y a j) (z a j)) (t a j)) : s ∈ pointsIdeal L y t :=
  Submodule.mem_iSup_of_mem a (Submodule.mem_iSup_of_mem j h)

omit [DecidableEq V] in
theorem map_mem {M : L.Sub} (Φ : L.End) (h : s ∈ pointsIdeal L y t) (k : ∀ a j, ∀ s ∈ L.vanishTo (fun z => gap (y a j) (z a j)) (t a j), Φ s ∈ M) : Φ s ∈ M :=
  (iSup₂_le k : pointsIdeal L y t ≤ M.comap Φ) h

omit [DecidableEq V] in
theorem only_mem (m : MeasurableSet Z) (h : s ∈ pointsIdeal L y t) : L.only Z s ∈ pointsIdeal L y t :=
  map_mem _ h fun a j _ k => mem_pointsIdeal a j (only_mem_vanish m k)

omit [DecidableEq V] in
theorem mul_mem {θ} (p : IsMult θ) (h : s ∈ pointsIdeal L y t) : L.mul θ s ∈ pointsIdeal L y t :=
  map_mem _ h fun a j _ k => mem_pointsIdeal a j (mul_mem_vanish p k (isWeight_of_le_one fun _ _ => pow_le_one' (by simp) _))

theorem isClosed_pointsIdeal (y t) : IsClosed (pointsIdeal L y t : Set L.Fun) := by
  have f : IsForest (cells fun a => (1, y a)) := ⟨injective_id, 0, nofun⟩
  convert (f.isAxes 1 .univ (f := fun _ => ()) fun _ _ _ => rfl).isClosed (L := L) (uncurry t)
  simp only [Finset.mem_univ, iSup_pos, iSup_prod]
  exact ((ideal_cells (x := fun a => (1, y a)) 1 t).trans (by simp)).symm

theorem app_eq_zero {B} {a j y r} (o : IsOper B) (k : s ∈ L.vanishTo (fun z => gap y (z a j)) r) (h : ∀ᶠ i : σ in σ.𝒰, ∀ f g,
    (∀ x : V → Hs₂, x a j = y → ∀ d : Var (V → Hs₂) →₀ ℕ, orders (d.split a) j < expo r i → coeff d (taylor x f) = coeff d (taylor x g)) → B i f = B i g) :
    L.app B s = 0 := by
  have ax := (Diag.isBox_point a fun _ => y).axis j
  rw [← map_zero (L.app B), ← ax.along_eq_zero k le_rfl, Slot.along, ← Module.End.mul_apply, ← L.app_comp o (ax.isOper r), L.app_congr (o.comp (ax.isOper r)) o]
  refine h.mono fun i h f F => h _ _ ?_
  rintro x rfl d l
  obtain ⟨𝕜, p⟩ := (Coef.eventually_has (x a j)).exists
  have k := (((Slot.pi a).comp (.pi j)).isLinear (isFn_point p) (expo r i)).isFn (F.mono bot_le)
  have e : ((Slot.pi a).comp (.pi j)).poly (expo r i) (fun _ => x a j) f = onFactor a (onFactor j (expand (lowJets _ (expo r i)) (x a j))) f := by
    ext; simp [Slot.poly, Slot.pi, onFactor, expand_low]
  rw [e] at k ⊢
  exact coeff_onFactor_of (F.mono bot_le) k (.of_forall fun _ g G => coeff_onFactor G (mem_lowJets.2 l) (x a))

theorem box_eq_zero (h : ∀ t : V → Width, (∀ a, t a ∈ T a) → s ∈ pointsIdeal L y t) : L.app (boxOp y T) s = 0 := by
  classical
  let D (S : Finset (V → Width)) (i : σ) := S.biUnion fun t => piJets fun a => staircaseJets m {t a} i
  have E (i) : D (Fintype.piFinset T) i = piJets fun a => staircaseJets m (T a) i := by
    ext; simp only [D, Finset.mem_biUnion, mem_piJets, mem_staircaseJets, Finset.mem_singleton, exists_eq_left, Fintype.mem_piFinset, Classical.skolem, forall_and]
  suffices ∀ S ⊆ Fintype.piFinset T, (IsOper fun i => expand (D S i) y) ∧ L.app (fun i => expand (D S i) y) s = 0 by
    unfold boxOp; simpa only [E] using (this _ le_rfl).2
  intro S
  induction S using Finset.induction with
  | empty => exact fun _ => ⟨.zero, LinearMap.congr_fun L.app_zero s⟩
  | insert t S _ ih =>
    rw [Finset.insert_subset_iff]; rintro ⟨a, l⟩
    obtain ⟨o, z⟩ := ih l
    have b := isOper_boxOp (σ := σ) y ({t ·})
    have e : (fun i => expand (D (insert t S) i) y) = fun i f => boxOp y ({t ·}) i f + expand (D S i) y f - boxOp y ({t ·}) i (expand (D S i) y f) := by
      ext i f z
      rw [Pi.sub_apply, boxOp, show expand _ y (expand (D S i) y f) = expand ((piJets fun a => staircaseJets m {t a} i) ∩ D S i) y f by
        ext; simp [expand.eq_1 (piJets _), expand.eq_1 (_ ∩ _), taylor_expand, MvPowerSeries.coeff_monomial],
        show D (insert t S) i = _ ∪ D S i from Finset.biUnion_insert]
      exact eq_sub_of_add_eq Finset.sum_union_inter
    erw [e, L.app_sub (b.add o) (b.comp o), L.app_add b o, L.app_comp b o]
    refine ⟨(b.add o).sub (b.comp o), ?_⟩
    simpa [z] using map_mem (M := ⊥) (L.app (boxOp y ({t ·}))) (h t (Fintype.mem_piFinset.1 a)) fun a j s k => app_eq_zero b k <| .of_forall fun i f g e =>
      expand_eq_iff.2 fun d p => e y rfl d (by obtain ⟨_, e, l⟩ := mem_staircaseJets.1 (mem_piJets.1 p a); exact Finset.mem_singleton.1 e ▸ l j)

theorem box_single (h : s ∈ pointsIdeal L y t) : L.app (boxOp y ({t ·})) s = 0 :=
  box_eq_zero fun u e => funext (fun a => Finset.mem_singleton.1 (e a)) ▸ h

variable (L Z y t s) in
def Generates : Prop := ∀ u, ∃ a : (Bop K)ᵐᵒᵖ, L.only Z (a • s - u) ∈ pointsIdeal L y t

theorem Generates.fills (h : Generates y t Z L s) : Fills L Z (L.app (boxOp y ({t ·}))) s := fun u => (h u).imp fun a k => by
  simpa [sub_eq_zero, L.only_app _ (isOper_boxOp ..)] using box_single k

omit [DecidableEq V] in
theorem Generates.congr {u} (h : Generates y t Z L s) (e : L.only Z (u - s) ∈ pointsIdeal L y t) : Generates y t Z L u := fun v => (h v).imp fun a k => by
  simpa [smul_sub] using add_mem (Submodule.smul_mem _ a e) k

omit [DecidableEq V] in
theorem Generates.mul {θ θ'} (h : Generates y t Z L s) (p : IsMult θ) (q : IsMult θ') (e : ∀ i, θ i * θ' i = 1) : Generates y t Z L (L.mul θ s) :=
  fun u => (h (L.mul θ' u)).imp fun a k => by
    convert mul_mem p k using 1
    rw [← L.only_mul _ p, map_sub (L.mul θ), ← Module.End.mul_apply, ← L.mul_mul p q]; simp [e]

end

variable {L : Label K (V → Hs₂) (V → Γ) (V → LeafGroup)} {j : Cocycle σ (V → Hs₂) (V → Γ)} {s F : L.Fun}

omit [DecidableEq V] in
theorem act_mem (γ : V → Γ) (h : s ∈ pointsIdeal L.toCuts (γ⁻¹ • y) t) : L.act j γ s ∈ pointsIdeal L.toCuts y t :=
  map_mem _ h fun a e _ k => mem_pointsIdeal a e <| act_mem_vanishTo j γ (by simp) <| by
    convert k using 3; rw [← gap_smul (unitMat (γ a).1 e)⁻¹]; simp [smul_eq_unitMat]

theorem series_mem_cellsKer (d : L.Decays j s) (h : s ∈ cellsKer L.toCuts x A) : L.series j s ∈ cellsKer L.toCuts x A := mem_cellsKer.2 fun δ t Z z k => by
  rw [← (d.hasSum.map (L.only Z) (L.continuous_only Z)).tsum_eq]
  refine tsum_mem (isClosed_pointsIdeal ..) fun γ => ?_
  rw [comp_apply, ← smul_inv_smul γ Z, ← L.act_only γ (L.measurable_smul z _)]
  refine act_mem γ ?_
  convert mem_cellsKer.1 h (fun a => (γ a).1⁻¹ * δ a) t _ (L.measurable_smul z γ⁻¹) ?_ using 2
  · ext1; simp [smul_eq_unitMat, mul_smul]
  · rintro _ ⟨g, b, rfl⟩ a; convert k g b a using 2; simp [shift, smul_G, mul_assoc]

theorem fills_series {B r W e} {l : Filter (Set (V → LeafGroup))} (h : IsProjection B r) (d : L.Decays j F) (w : MeasurableSet W) (f : Fills L.toCuts W (L.app B) (F + e))
    (k : ∀ γ ≠ (1 : V → Γ), ∀ᶠ Z in l, (Z ∩ γ • Z).Nonempty → L.app B (L.act j γ F) = 0) :
    ∀ᶠ Z in l, MeasurableSet Z → Z ⊆ W → Fills L.toCuts Z (L.app B) (L.series j (L.only Z F) + e) := by
  classical
  obtain ⟨⟨R, t⟩, -, b⟩ := L.hasBasis_ball.mem_iff.1 (f.eventually h)
  filter_upwards [(eventually_all_finite (Jets.summable_iff.1 d R t)).2 fun γ _ => eventually_imp_distrib_left.2 (k γ)] with Z k z le u
  let E := {γ | γ ≠ 1 ∧ L.act j γ F ∈ L.ball R t}
  have D := decays_only d z
  have S := (D.indicator E).hasSum
  refine (Fills.mono (b (tsum_mem (f := E.indicator fun γ => L.act j γ (L.only Z F))
    (AddSubgroup.isClosed_of_isOpen _ (AddSubgroup.isOpen_of_mem_nhds _ (L.ball_mem_nhds R t))) fun γ => ?_)) w z le u).imp fun a q => ?_
  · rw [Set.indicator_apply]; split_ifs with c; exacts [L.act_only γ z F ▸ only_mem_ball c.2 _, zero_mem _]
  rw [← q, ← sub_eq_zero, ← smul_sub, ← map_sub, ← map_sub, add_right_comm, add_sub_add_right_eq_sub, ← smul_zero a, L.only_app _ h.isOper]
  refine congrArg _ (((D.hasSum.sub ((hasSum_ite_eq 1 F).add S)).map (L.app B * L.only Z)
    ((Jets.continuous_app h.isOper).comp (L.continuous_only Z))).unique (hasSum_zero.congr_fun fun γ => ?_))
  obtain rfl | n := eq_or_ne γ 1
  · simp [E, Label.act_one, L.only_only, z]
  by_cases c : γ ∈ E
  · simp [c, n]
  simp only [comp_apply, n, ite_false, Set.indicator_of_notMem c, add_zero, sub_zero, Module.End.mul_apply]
  rw [L.act_only γ z, L.only_only z (L.measurable_smul z γ), ← L.only_app _ h.isOper]
  obtain e | e := (Z ∩ γ • Z).eq_empty_or_nonempty
  · simp [e]
  · rw [k γ (fun x => c ⟨n, x⟩) n e, map_zero]

variable (V) in
theorem exists_generator {s : ℝ} (q : 0 < s) : ∃ B, ∀ {σ : Scale} {K : Lin} [Tensor K] [ValuedField K] [AdicField σ K]
    (y : V → Hs₂) {Δ} {t : Width} {w : V → Width} {L : Label K (V → Hs₂) (V → Γ) (V → LeafGroup)}
    (T : L.Source (bundle w)) {Z}, Distant B Δ → 1 ∈ Δ → t.Pos → (∀ v, s • t ≤ w v) → MeasurableSet Z →
      (∀ γ : V → Γ, ∀ g ∈ Z, γ • g ∈ Z → ∀ a, (γ a).1⁻¹ ∈ Δ) → Generates y (fun _ => t) Z L.toCuts T.sec ∧ ∃ F, L.Decays (bundle w) F ∧
        Generates y (fun _ => t) Z L.toCuts (L.series (bundle w) (L.only Z F)) ∧
          ∀ δ : V → D'ˣ, δ ≠ 1 → (∀ a, δ a ∈ Δ) → F ∈ pointsIdeal L.toCuts (fun a => unitMat (δ a) • y a) fun _ => t := by
  classical
  refine (exists_lift V V q).imp fun B H σ K _ _ _ y Δ t w L T Z d o p wide z ret => ?_
  have key (u) : ∃ F, L.Decays (bundle w) F ∧ (L.only Z (L.series (bundle w) (L.only Z F) - u) ∈ pointsIdeal L.toCuts y fun _ => t) ∧
      ∀ δ : V → D'ˣ, δ ≠ 1 → (∀ a, δ a ∈ Δ) → F ∈ pointsIdeal L.toCuts (fun a => unitMat (δ a) • y a) fun _ => t := by
    obtain ⟨τ, W, l⟩ := mem_vanish_one.2 (only_univ_cut z u)
    choose b k using fun R => (W.eventually_le R L.bounded).exists
    have M : IsWeight (stair b : σ → (V → LeafGroup) → (V → Hs₂) → _) := (isMetric_stair b).1
    obtain ⟨R, r⟩ := pow_unbounded_of_one_lt (B * height y) one_lt_ell
    obtain ⟨F, D, a, b⟩ := H (cells fun a => (1, y a)) (δ := 1) (ρ := fun i => stair b i (1 : V → LeafGroup)) (fun _ => d) (fun _ => o) p wide
      (l.mono fun R => ((Set.finite_Iic R).eventually_all.2 fun R _ => k R).mono fun i k g c z r =>
        (mul_one _).trans_le (k _ (SteinbergRankThree.Lam.level_le.2 r) g (subset_closure c) z (SteinbergRankThree.Lam.level_le.1 le_rfl))) M (by
      obtain ⟨C, c⟩ := ((M.mul ((nef_height ⊥).isNef.1.power (.expo 1))).div (IsMetric.pi fun a => isMetric_metric (w a))).le R 1
      have e : (1 : ℝ≥0) ≤ ℓ ^ R := one_le_pow₀ one_lt_ell.le
      refine ⟨1, one_pos, C, c.mono fun i c z k => (div_le_iff₀ (wt_pos ..)).1 (c z (mem_region_iff_height.2 ?_))⟩
      refine height_pi_le.2 ⟨e, fun a => height_pi_le.2 ⟨e, fun j => ?_⟩⟩
      grw [← r, ← k a j, ← height_slot y a j]; simpa [cells, Edge.base] using height_le_spread (y a j) (z a j))
    refine ⟨F, D, ?_, b⟩
    rw [← (((decays_only D z).hasSum.sub (hasSum_ite_eq 1 u)).map (L.only Z) (L.continuous_only Z)).tsum_eq]
    refine tsum_mem (isClosed_pointsIdeal ..) fun γ => ?_
    obtain rfl | n := eq_or_ne γ 1
    · rw [ideal_cells] at a; simpa [Label.act_one, L.only_only, z] using neg_mem (only_mem z a)
    simp only [comp_apply, n, ite_false, sub_zero]
    rw [L.act_only γ z, L.only_only z (L.measurable_smul z γ)]
    obtain e | ⟨_, u, g, v, rfl⟩ := (Z ∩ γ • Z).eq_empty_or_nonempty
    · simp [e]
    · exact only_mem (z.inter (L.measurable_smul z γ)) (act_mem γ (b (fun a => (γ a).1⁻¹) (by simpa [funext_iff] using n) (ret γ g v u)))
  have G : Generates y (fun _ => t) Z L.toCuts T.sec := fun u => let ⟨F, _, k, _⟩ := key u; ⟨_, (T.code_smul_sec (L.series_mem (L.only Z F))).symm ▸ k⟩
  exact ⟨G, (key T.sec).imp fun F k => ⟨k.1, G.congr k.2.1, k.2.2⟩⟩

end SteinbergForms.Lam.Wronskian
