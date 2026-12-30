import Gln.GaussianModel.SteinbergForms.Cycles.Graphs.PoincareSeries

namespace SteinbergForms.Lam.Graphs
open GaussianFoundations Maass RankTwoForms SteinbergRankThree.Half SteinbergRankThree.Lam SteinbergRankThree.Lam.Cuts Filter Topology MeasureTheory Function
open SteinbergRankThree (AdicField ℓ Bop)
open scoped NNReal Pointwise
open Finset
open SteinbergRankThree.Picard (IsTimes)

noncomputable section

variable [Datum] {σ : Scale} {K : Lin} [Tensor K] [ValuedField K] [AdicField σ K] {V E : Type} [Fintype V]

section

variable (L : Cuts K (V → Hs₂) (V → LeafGroup)) (e : E → Edge V) (δ : E → D'ˣ) (t : E → Width) (Y : Set (V → LeafGroup))

def sized (R : ℕ) (Q : (V → Hs₂) → Prop) (c : ℝ) : AddSubgroup L.Fun where
  carrier := {s | ∃ τ, IsWeight τ ∧ L.Le s τ ∧ ∀ᶠ i in σ.𝒰, ∀ g, ∀ z ∈ region _ R, Q z → τ i g z ≤ size c i}
  zero_mem' := ⟨_, .const 0, .zero, by simp⟩
  add_mem' := fun ⟨_, a, b, h⟩ ⟨_, c, d, k⟩ => ⟨_, a.sup c, (b.trans fun _ _ _ => le_sup_left).add (d.trans fun _ _ _ => le_sup_right),
    (h.and k).mono fun _ h g z r q => sup_le (h.1 g z r q) (h.2 g z r q)⟩
  neg_mem' := fun ⟨τ, a, b, h⟩ => ⟨τ, a, b.neg, h⟩

def component : L.Sub := (⨆ k, L.boxIdeal ((e k).dist (δ k)) (t k)).comap (L.only Y)

variable {L e δ t Y} {s : L.Fun} {Z : Set (V → LeafGroup)}

theorem mem_component {Φ : L.End} (c : ∀ s, L.only Y (Φ s) = Φ (L.only Y s)) (h : ∀ θ t, (∀ z, θ z ≤ 1) → ∀ s ∈ L.vanishTo θ t, Φ s ∈ L.vanishTo θ t)
    (m : s ∈ component L e δ t Y) : Φ s ∈ component L e δ t Y := by
  rw [component, Submodule.mem_comap, c, ← Submodule.mem_comap]
  exact (iSup_le fun k => iSup_le fun j s l => Submodule.mem_iSup_of_mem k (vanishTo_le_boxIdeal _ _ j (h _ _ (by simp) s l)) :
    ⨆ k, L.boxIdeal ((e k).dist (δ k)) (t k) ≤ Submodule.comap _ _) m

theorem only_mem_component (y : MeasurableSet Y) (z : MeasurableSet Z) : s ∈ component L e δ t Y → L.only Z s ∈ component L e δ t Y :=
  mem_component (fun s => by rw [only_only y z, only_only z y, Set.inter_comm]) fun _ _ _ _ => only_mem_vanish z

theorem mul_mem_component {f} (h : IsMult f) : s ∈ component L e δ t Y → L.mul f s ∈ component L e δ t Y :=
  mem_component (only_mul Y h) fun _ _ o _ m => mul_mem_vanish h m (isWeight_of_le_one fun _ z => pow_le_one' (o z) _)

theorem times_mem_component (y : MeasurableSet Y) {f} (h : IsTimes f) : s ∈ component L e δ t Y → L.times f s ∈ component L e δ t Y :=
  mem_component (only_times h y) fun _ _ o _ => times_mem_vanishTo h o

variable [DecidableEq V]

theorem isClosed_component [Fintype E] (h : IsForest e) : IsClosed (component L e δ t Y : Set L.Fun) := (isClosed_boxes h δ t).preimage (continuous_only Y)

theorem sub_jets {e : Edge V} (ne : e.start ≠ .inl e.tip) (o : L.only .univ s = s) (δ t) : s - jets L e δ t s ∈ L.boxIdeal (e.dist δ) t := by
  have ax := e.isAxis ne δ
  rw [(Diag.isBox ne δ).app_eq, ← sub_add_sub_cancel _ ((e.slot 0).along L (e.base δ · 0) (t 0) _)]
  exact add_mem (vanishTo_le_boxIdeal _ _ 0 ((ax 0).sub_along_mem o _)) (vanishTo_le_boxIdeal _ _ 1 ((ax 1).sub_along_mem (by rw [(ax 0).only_along, o]) _))

variable (L) in
theorem small_jets {e : Edge V} (ne : e.start ≠ .inl e.tip) (δ t R) {Q Q' : (V → Hs₂) → Prop}
    (h : ∀ z (y : Hs₂), Q' z → (∀ j, spread (e.base δ z j) (y j) = 1) → Q (update z e.tip y)) :
    ∃ R' C, ∀ c, ∀ s ∈ sized L R' Q (c - C), jets L e δ t s ∈ sized L R Q' c := by
  classical
  obtain ⟨𝕜, fn⟩ := e.exists_isFn
  replace fn : IsFn 𝕜 (e.base δ) := isFn_pair_smul fn _
  have this (R) : ∃ R', ∀ z ∈ region _ R, ∀ y : Hs₂, (∀ j, spread (e.base δ z j) (y j) = 1) → update z e.tip y ∈ region _ R' :=
    let ⟨R', maps⟩ := fn.exists_mapsTo R
    ⟨R ⊔ R', fun z r y near => update_mem_region (region_mono le_sup_left r) (mem_region_pi.2 fun j => by
      rw [mem_region_iff_height, ← height_congr (near j)]; exact mem_region_iff_height.1 (region_mono le_sup_right (mem_region_pi.1 (maps r) j)))⟩
  choose r maps using this
  have W : IsNef fun (i : σ) (_ : V → LeafGroup) => loss e δ t i := .prod fun j _ => .power (by
    simpa [Pi.mul_def, Pi.pow_def] using (((Nef.ell 1).mul (((nef_height 𝕜).comp ((isFn_apply j).comp fn)).pow 2)).mul
      ((nef_height 𝕜).comp ((isFn_apply j).comp (isFn_apply (A := fun _ => Hs₂) e.tip)))).isNef (σ := σ) (H := V → LeafGroup)) (.expo _)
  choose C lose using fun R => (W.1.eventually_le R L.bounded).exists
  refine ⟨r R, C R, fun c s ⟨τ, w, l, low⟩ => ?_⟩
  choose b top using fun R => (w.eventually_le (r R) L.bounded).exists
  refine ⟨fun i _ z => if z ∈ region _ R ∧ Q' z then size c i else size ((b + C) (SteinbergRankThree.Lam.level z)) i, ⟨fun _ => .const _, fun R g =>
    (((IsMetric.size c).1.sup (isMetric_stair (σ := σ) (P := V → Hs₂) (b + C)).1).le R g).imp fun _ h => h.mono fun i h z r => (ite_le_sup ..).trans (h z r)⟩,
    le_jets ne l w fun R' => ?_, by simp +contextual⟩
  filter_upwards [low, lose R, (Iic R').eventually_all.2 fun R _ => (top R).and (lose R)] with i low lose top g m z k y near
  replace m := subset_closure m
  split_ifs with q
  · grw [low g _ (maps R z q.1 y near) (h z y q.2 near), lose g m z q.1, ← size_add, sub_add_cancel]
  have ⟨a, b⟩ := top _ (mem_Iic.2 (SteinbergRankThree.Lam.level_le.2 k))
  exact (mul_le_mul' (a g m _ (maps _ z (SteinbergRankThree.Lam.level_le.1 le_rfl) y near)) (b g m z (SteinbergRankThree.Lam.level_le.1 le_rfl))).trans (size_add ..).ge

namespace Mover

variable (M : Mover σ V)

def Near (δ : D'ˣ) (γ : Γ) (z : V → Hs₂) : Prop := γ⁻¹ • z M.a ∈ region _ 0 ∧ ∀ j, spread (M.edge.base δ z j) (z M.b j) = 1

theorem exists_sized_le {A : AddSubgroup L.Fun} (n : (A : Set L.Fun) ∈ 𝓝 0) {δ t g y} {γ : Γ} (r : y ∈ region Hs₂ 0) (a : ∀ s ∈ L.boxIdeal (M.edge.dist δ) t, s ∈ A)
    (b : ∀ s ∈ L.boxIdeal (Edge.dist ⟨.inr (g, y), M.a⟩ γ) 1, s ∈ A) : ∃ R c, sized L R (M.Near δ γ) c ≤ A := by
  have ne : M.edge.start ≠ .inl M.b := by simpa using M.ne
  obtain ⟨⟨R₀, c⟩, -, ball⟩ := L.hasBasis_ball.mem_iff.1 n
  obtain ⟨R₁, C₁, one⟩ := small_jets L (e := ⟨.inr (g, y), M.a⟩) (by simp) γ 1 R₀ (Q := fun z => γ⁻¹ • z M.a ∈ region _ 0) (Q' := fun _ => True) fun z x _ near =>
    mem_region_pi.2 fun j => mem_region_iff_height.2 <| le_trans (le_of_eq (by
      simpa [Edge.base, smul_eq_unitMat] using (height_congr ((spread_smul (unitMat γ.1 j)⁻¹ ..).trans (near j))).symm)) (mem_region_iff_height.1 (mem_region_pi.1 r j))
  obtain ⟨R, C, two⟩ := small_jets L ne δ t R₁ (Q := M.Near δ γ) (Q' := fun z => γ⁻¹ • z M.a ∈ region _ 0) fun z x a b => by
    simpa only [Near, M.edge.base_update ne, update_of_ne M.ne, update_self] using And.intro a b
  have this {R Q c s} : s ∈ sized L R Q c → L.only .univ s = s := fun ⟨_, _, l, _⟩ => l.1
  refine ⟨R, c - C₁ - C, fun x m => ?_⟩
  obtain ⟨τ, -, l, low⟩ := one _ _ (two _ x m)
  simpa only [sub_add_sub_cancel, sub_add_cancel] using A.add_mem (A.add_mem (a _ (sub_jets ne (this m) δ t)) (b _ (sub_jets (by simp) (this (two _ x m)) _ _)))
    (ball (Jets.mem_ball.2 (l.bdd (low.mono fun i h g _ z r => h g z r trivial))))

omit [DecidableEq V] in
theorem mem_sized {δ γ η R c} (n : η ≠ γ) (z : MeasurableSet Y) (a : Y ⊆ M.leaves γ) (b : Y ⊆ M.leaves η) (mult : IsMult fun i z => (M.factor δ γ i z)⁻¹ * M.factor δ η i z)
    (m : s ∈ sized L R (M.Near δ γ) c) : L.only Y (L.mul (fun i z => (M.factor δ γ i z)⁻¹ * M.factor δ η i z) s) ∈ sized L R (M.Near δ γ) (-1 + c) := by
  classical
  obtain ⟨τ, w, l, low⟩ := m
  refine ⟨_, .ite z (mult.isWeight.mul w) (.const 0), (l.mul w mult).only z fun _ => .of_forall fun i g m z _ => by simp only [m.1, ite_true, le_rfl], ?_⟩
  filter_upwards [low, M.small, M.nnnorm_factor] with i low far norm g z r q
  split_ifs with m; swap; exact zero_le
  rw [size_add]; refine mul_le_mul' ?_ (low g z r q)
  rw [nnnorm_mul, nnnorm_inv, ← div_eq_inv_mul]; refine div_le_of_le_mul₀ zero_le zero_le ?_
  rw [norm _ η z q.2, norm _ γ z q.2, show falls _ i (γ⁻¹ • z M.a) = 1 by simp only [falls, fall_eq_one (mem_region_pi.1 q.1 _), one_pow, prod_const_one], one_mul]
  have := far (η⁻¹ * γ) (mt inv_mul_eq_one.1 n) (γ⁻¹ • g M.a) (a m) (by rw [mul_smul, smul_inv_smul]; exact b m) _ q.1
  rw [mul_smul, smul_inv_smul] at this; exact mul_le_mul_left this _

theorem mem_closure {k γ g y} (ends : e k = M.edge) (z : MeasurableSet Y) (sub : Y ⊆ M.leaves γ) (h : Conv (component L e δ t Y) (M.term L (δ k) · s) 0)
    (r : y ∈ region Hs₂ 0) :
    L.only Y s ∈ ((⨆ k, L.boxIdeal ((e k).dist (δ k)) (t k)) ⊔ L.boxIdeal (Edge.dist ⟨.inr (g, y), M.a⟩ γ) 1).topologicalClosure := by
  classical
  have inv : IsMult fun i z => (M.factor (δ k) γ i z)⁻¹ := by simp only [factor, mul_inv, ← graphPoincareFactor_neg]; exact (isMult_spikes ..).mul (isMult_spikes ..)
  have mult (η) := inv.mul (M.isMult (δ k) η)
  have meas (η) := z.inter (M.measurable η)
  obtain ⟨Φ, hΦ⟩ : ∃ Φ : Γ → L.End, ∀ η s, Φ η s = L.only (Y ∩ M.leaves η) (L.mul (fun i z => (M.factor (δ k) γ i z)⁻¹ * M.factor (δ k) η i z) s) :=
    ⟨fun _ => _ * _, fun _ _ => Module.End.mul_apply ..⟩
  have eq (η) : L.only Y (L.mul (fun i z => (M.factor (δ k) γ i z)⁻¹) (M.term L (δ k) η s)) = Φ η (L.only Y s) := by
    simp only [hΦ, term, Module.End.mul_apply, only_mul _ inv, only_mul _ (M.isMult ..), only_mul _ (mult _), only_only z (M.measurable η), only_only (meas η) z,
      Set.inter_eq_left.2 Set.inter_subset_left]
    rw [← Module.End.mul_apply, ← Jets.mul_mul inv (M.isMult ..)]; simp only [Pi.mul_def]
  have first : Φ γ (L.only Y s) = L.only Y s := by
    simp only [hΦ, factor, inv_mul_cancel₀ (mul_ne_zero (graphPoincareFactor_ne_zero _ _ _ _) (graphPoincareFactor_ne_zero _ _ _ _)), Set.inter_eq_left.2 sub]
    erw [Jets.mul_one']; simp [only_only z z]
  replace h := (h.map (I' := component L e δ t Y) (L.mul _) (Jets.continuous_mul inv) fun _ => mul_mem_component inv).map (L.only Y) (continuous_only Y)
    fun _ => Submodule.mem_comap.1
  have ideal (η s m) := Submodule.mem_comap.1 (mul_mem_component (L := L) (e := e) (δ := δ) (t := t) (mult η)
    (Submodule.mem_comap.2 (only_mem_iSup (fun _ _ => only_mem_boxIdeal (meas η)) s m)))
  have box := le_iSup (fun k => L.boxIdeal ((e k).dist (δ k)) (t k)) k
  generalize ⨆ k, L.boxIdeal ((e k).dist (δ k)) (t k) = J at h ideal box ⊢
  simp only [eq, map_zero] at h; simp only [← hΦ] at ideal; simp only [ends] at box
  refine mem_closure_of_nhds fun A n le => ?_
  obtain ⟨R, c, small⟩ := M.exists_sized_le n r (fun _ m => le (Submodule.mem_sup_left (box m))) fun _ m => le (Submodule.mem_sup_right m)
  let H (c) := (sized L R (M.Near (δ k) γ) c ⊔ J.toAddSubgroup).topologicalClosure
  refine AddSubgroup.topologicalClosure_minimal _ (sup_le small fun _ m => le (Submodule.mem_sup_left m)) (A.isClosed_of_isOpen (A.isOpen_of_mem_nhds n)) (?_ : _ ∈ H c)
  have step (c) (m : L.only Y s ∈ H c) : L.only Y s ∈ H (-1 + c) := by
    have rest (η) (n : η ≠ γ) : Φ η (L.only Y s) ∈ H (-1 + c) := by
      refine map_mem_closure (f := Φ η) (((continuous_only _).comp (Jets.continuous_mul (mult η))).congr (hΦ η · |>.symm)) m fun x m => ?_
      obtain ⟨a, l, b, o, rfl⟩ := AddSubgroup.mem_sup.1 m
      rw [map_add]
      exact AddSubgroup.add_mem_sup (by rw [hΦ]; exact M.mem_sized n (meas η) (fun _ m => sub m.1) Set.inter_subset_right (mult η) l) (ideal η b o)
    refine (AddSubgroup.isClosed_topologicalClosure _).closure_subset (mem_closure_of_nhds' (I := H _) fun A n le => ?_)
    obtain ⟨F, a, b⟩ := ((h A n ((le_sup_right.trans (AddSubgroup.le_topologicalClosure _)).trans le)).and (eventually_ge_atTop {γ})).exists
    rw [sub_zero, ← sum_erase_add F _ (b (mem_singleton_self γ))] at a
    simpa only [first] using (A.add_mem_cancel_left (sum_mem fun η m => le (rest η (ne_of_mem_erase m)))).1 a
  obtain ⟨b, l⟩ := exists_le (only_univ_cut z s)
  obtain ⟨B, top⟩ := (isMetric_stair (σ := σ) (P := V → Hs₂) b).1.le R (1 : V → LeafGroup)
  obtain ⟨N, big⟩ := exists_nat_ge (B - c)
  clear small
  induction N generalizing c with
  | zero => exact subset_closure (AddSubgroup.mem_sup_left ⟨_, (isMetric_stair b).1, l, top.mono fun i h g z r _ => (h z r).trans (size_mono (by simpa using big))⟩)
  | succ N ih => simpa using step _ (ih (1 + c) (by push_cast at big; linarith))

variable [Fintype E]

theorem injective {k} (forest : IsForest e) (start : ∀ k, ∃ a, (e k).start = .inl a) (ends : e k = M.edge) (y : MeasurableSet Y)
    (h : Conv (component L e δ t Y) (M.term L (δ k) · s) 0) : s ∈ component L e δ t Y := by
  obtain ⟨S, cover⟩ := L.bounded.elim_finite_subcover _ M.isOpen_leaves fun g _ => by
    obtain ⟨_, k⟩ := IsLamination.cocompact (P := Hs₂) (Γ := Γ) M.isOpen M.nonempty
    obtain ⟨γ, a, -⟩ := k (g M.a) (Classical.arbitrary _)
    exact Set.mem_iUnion.2 ⟨γ⁻¹, by simpa [leaves]⟩
  refine only_mem_of_fine (M := ⨆ k, L.boxIdeal ((e k).dist (δ k)) (t k)) y ?_
  filter_upwards [S.eventually_all.2 fun γ _ => fine_mem (M.measurable γ)] with Z same sub
  obtain ⟨γ, a, b⟩ := Set.mem_iUnion₂.1 (cover (subset_closure (Z.subset Z.mem)))
  obtain ⟨x, r⟩ := exists_vertex (m := m)
  refine mem_of_boxes (g := 1) forest start ⟨fun _ => x, mem_region_pi.2 fun _ => r⟩ (fun _ => one_pos) (only_univ_cut Z.measurable s) fun _ r =>
    almost_iff_le.1 (.of_le le_rfl) (M.mem_closure ends Z.measurable (fun g m => (same γ a g m).2 b) (h.mono fun s m => ?_) r)
  rw [component, Submodule.mem_comap, ← Set.inter_eq_left.2 sub, ← only_only Z.measurable y]
  exact only_mem_iSup (fun _ _ => only_mem_boxIdeal Z.measurable) _ m

variable (L e) in
def rel (α : E → Cell 𝔾) (k : E) : Submodule (Bop K)ᵐᵒᵖ (L.Fun × L.Fun) where
  carrier := {x | ∀ δ t Y, MeasurableSet Y → (∀ g ∈ Y, ∀ k, ((e k).addr (δ k) g, t k) ∈ α k) → Conv (component L e δ t Y) (M.term L (δ k) · x.1) x.2}
  zero_mem' _ _ _ _ _ := by simp [Conv]
  add_mem' a b δ t Y y m := by simpa using (a δ t Y y m).add (b δ t Y y m)
  smul_mem' c x a δ t Y y m := by
    simpa using (a δ t Y y m).map (DistribSMul.toAddMonoidHom L.Fun c) (continuous_const_smul c) fun _ => (component L e δ t Y).smul_mem c

variable {M} {α : E → Cell 𝔾} {k : E}

omit [DecidableEq V] [Fintype E] in
theorem times_mem_rel {f} (h : IsTimes f) {x} (m : x ∈ M.rel L e α k) : (L.times f x.1, L.times f x.2) ∈ M.rel L e α k := fun δ t Y y mem => by
  have this (γ s) : L.times f (M.term L (δ k) γ s) = M.term L (δ k) γ (L.times f s) :=
    LinearMap.congr_fun ((h.commute_times_only (M.measurable γ)).mul_right (h.commute_times_mul (M.isMult ..))).eq s
  simpa only [this] using (m δ t Y y mem).map (I' := component L e δ t Y) (L.times f) h.continuous_times fun _ => times_mem_component y h

theorem mem_iff (forest : IsForest e) (start : ∀ k, ∃ a, (e k).start = .inl a) (ends : e k = M.edge) {x} (m : (s, x) ∈ M.rel L e α k) :
    s ∈ jointKer L e (α ·) ↔ x ∈ jointKer L e (α ·) := by
  simp only [mem_jointKer]
  refine forall₅_congr fun δ t Y y mem => ⟨fun h => ?_, fun h => M.injective forest start ends y ((m δ t Y y mem).congr (by rwa [sub_zero]))⟩
  exact sub_zero x ▸ (m δ t Y y mem).unique (.of_hasSum (s := 0) hasSum_zero
    (fun γ => by rw [sub_zero]; exact only_mem_component y (M.measurable γ) (mul_mem_component (M.isMult ..) h)) (by simp)) (isClosed_component forest)

end Mover

end

variable [DecidableEq V] [Fintype E] {L : Label K (V → Hs₂) (V → Γ) (V → LeafGroup)} {e : E → Edge V} {α : E → Cell 𝔾} {w w' : V → Width}

theorem Mover.Takes.exists_rel {M : Mover σ V} {k s} (h : M.Takes w w') (wide : Roomy w' e α) (ends : e k = M.edge) (mem : s ∈ L.sections (bundle w)) :
    ∀ᶠ d in denominators K, ∃ t ∈ L.sections (bundle w'), (MulOpposite.op d • s, t) ∈ M.rel L.toCuts e α k := by
  have ne : M.edge.start ≠ .inl M.b := by simpa using M.ne
  have this (j) : ∃ p : ℕ, 0 < p ∧ w' M.b j ≤ p * 1 ∧ 2 * (α k).peak j ≤ p * 1 := by
    simpa using ((eventually_gt_atTop 0).and (tendsto_natCast_atTop_atTop.eventually ((eventually_ge_atTop (w' M.b j)).and (eventually_ge_atTop (2 * (α k).peak j))))).exists
  choose p pos big peak using this
  choose S tame conv using h.exists_conv big (t := (α k).peak) (fun j => by linarith [peak j, (α k).peak_nonneg j]) mem
  obtain ⟨l, q, net, seed⟩ := exists_seeds L (degrees M.edge p) (e := M.edge) rfl pos one_pos ne (α k).isCompact_supp (wide.sparse k)
  generalize peakDeg m • (2 • (degrees M.edge p + 1) + twists M.edge p) + twists M.edge p = n at *
  choose δ₀ Ψ seed using seed
  have fn (c) := (net.power c).1.1
  let T (c) := L.series (bundle (w' + fun a j => n a j * (1 : ℝ))) (L.times (Ψ c) (S (δ₀ c)))
  have local' {δ t Y} (y : MeasurableSet Y) (m : ∀ g ∈ Y, (M.edge.addr δ g, t) ∈ α k) : L.boxIdeal (M.edge.dist δ) (α k).peak ≤ (L.boxIdeal (M.edge.dist δ) t).comap (L.only Y) := by
    obtain rfl | ⟨g, o⟩ := Y.eq_empty_or_nonempty; simp
    exact fun _ h => only_mem_boxIdeal y (boxIdeal_anti (by simp) (Cell.le_peak (m g o)) h)
  have near (c) {δ : E → D'ˣ} {t : E → Width} {Y} (y : MeasurableSet Y) (m : ∀ g ∈ Y, ∀ k, ((e k).addr (δ k) g, t k) ∈ α k) :
      T c - L.times (q c) (S (δ k)) ∈ component L.toCuts e δ t Y := by
    replace m := (m · · k)
    refine Submodule.mem_iSup_of_mem k ?_
    rw [ends] at m ⊢
    refine (seed c).extend ne one_pos pos peak (bundle_canons wide.nonneg n zero_le_one) (tame _) y m fun η eq => ?_
    have a := (conv (pull M.edge η (δ k))).map (L.act (bundle w') η) (Label.continuous_act η) fun _ h => local' y m (act_mem_box h)
    have z := L.measurable_smul_window η
    have b := (conv (δ k)).map (L.only (η • L.window)) (continuous_only _) fun _ h => local' y m (only_mem_boxIdeal z h)
    refine eq ▸ Conv.unique (.of_comp (.mulLeft (η M.a)) ?_) b (isClosed_box ne y _ _)
    convert a using 2 with γ
    rw [h.act_term, (Label.mem_sections.1 mem).2]
    simp only [Mover.term, Module.End.mul_apply, only_mul _ (M.isMult ..), only_only z (M.measurable _), only_only (M.measurable _) z, Set.inter_comm]; rfl
  let f (A : Finset (Fin l)) := ∑ c ∈ A, (-1 : ℤ) ^ #(A.filter (· < c)) • if A.erase c = ∅ then T c else 0
  refine (wide.koszul L net one_pos f (fun A => sum_mem fun c m => zsmul_mem ?_ _) fun A => mem_jointKer.2 fun δ t Y y m => ?_).mono fun d ⟨x, spec⟩ =>
    ⟨x ∅, by simpa using (spec ∅).1, fun δ t Y y m => ?_⟩
  · split_ifs with e; swap; exact zero_mem _
    rw [← card_erase_add_one m, e, card_empty, zero_add, one_nsmul]; exact L.series_mem _
  · let x (A : Finset (Fin l)) := if A = ∅ then S (δ k) else 0
    rw [← sub_zero (kos _ f), ← kos_kos (fun c d => (fn c).commute_times (fn d)) x, ← kos_sub]
    refine kos_mem (N := component L.toCuts e δ t Y) fun c _ => times_mem_component y (fn c) ?_
    simp only [Pi.sub_apply, f, kos, ← sum_sub_distrib, ← smul_sub, x]
    exact sum_mem fun c _ => zsmul_mem (by split_ifs; exacts [near c y m, by simp]) _
  have := (conv (δ k)).map (I' := component L.toCuts e δ t Y) (DistribSMul.toAddMonoidHom L.Fun (MulOpposite.op d)) (continuous_const_smul _) fun _ h =>
    Submodule.smul_mem _ _ (Submodule.mem_iSup_of_mem k (ends ▸ local' y (fun g o => ends ▸ m g o k) h))
  refine Conv.congr (by simpa using this) ?_
  rw [component, Submodule.mem_comap, ← Y.inter_univ, ← only_only y .univ]
  refine mem_of_net (I := component L.toCuts e δ t Y) net one_pos (Minors.canons_pos n) (Minors.piPolar V).ample (isClosed_component wide.forest)
    (fun f h Z z s m => only_mem_component y z (times_mem_component y h m)) fun c => ?_
  simpa [f, smul_sub, filter_singleton] using (component L.toCuts e δ t Y).sub_mem (mem_jointKer.1 (spec {c}).2 δ t Y y m) (Submodule.smul_mem _ (MulOpposite.op d) (near c y m))

variable (L α) in
theorem exists_move {k a b} (ends : e k = ⟨.inl a, b⟩ ∨ e k = ⟨.inl b, a⟩) {v ε : Width} (l : ε.Pos) :
    ∃ M : Submodule (Bop K)ᵐᵒᵖ (L.Fun × L.Fun), (∀ f, IsTimes f → ∀ x ∈ M, (L.times f x.1, L.times f x.2) ∈ M) ∧
      ∀ w w', 0 ≤ w → Roomy w' e α → w' + Pi.single a v = w + Pi.single b (v + ε) → ∀ s ∈ L.sections (bundle w),
        (∀ᶠ d in denominators K, ∃ t ∈ L.sections (bundle w'), (MulOpposite.op d • s, t) ∈ M) ∧
          ∀ t, (s, t) ∈ M → (s ∈ jointKer L.toCuts e (α ·) ↔ t ∈ jointKer L.toCuts e (α ·)) := by
  obtain rfl | n := eq_or_ne a b
  · exact ⟨⊤, by simp, fun _ _ _ h => (h.forest.ne k (by rw [or_self_iff.1 ends])).elim⟩
  have o : (0 : ℝ) < peakDeg m := by unfold peakDeg; positivity
  obtain ⟨M, eq, takes⟩ : ∃ M : Mover σ V, e k = M.edge ∧ ∀ x j, peakDeg m * ((if x = M.a then M.P j else 0) + if x = M.b then M.Q j else 0) =
      (Pi.single b (v + ε) : V → Width) x j - (Pi.single a v : V → Width) x j := by
    have p : Width.Pos ((fun j => -v j / peakDeg m) + fun j => (v j + ε j) / peakDeg m) := fun j => (div_pos (l j) o).trans_eq (by dsimp; ring)
    obtain h | h := ends <;> [obtain ⟨M, x, y, p, q⟩ := exists_mover σ n p; obtain ⟨M, x, y, p, q⟩ := exists_mover σ n.symm (add_comm (G := Width) .. ▸ p)] <;>
      refine ⟨M, by rw [h, Mover.edge, x, y], fun u j => ?_⟩ <;> simp only [x, y, p, q, Pi.single_apply] <;> split_ifs <;> dsimp <;> field
  refine ⟨M.rel L.toCuts e α k, fun f h x => Mover.times_mem_rel h, fun w w' p h sum s m => ⟨Mover.Takes.exists_rel ⟨p, h.nonneg, fun x j => ?_⟩ h eq m,
    fun t => Mover.mem_iff h.forest h.start eq⟩⟩
  have := congrFun₂ sum x j
  rw [takes]; simp only [Pi.add_apply] at this; linarith

end

end SteinbergForms.Lam.Graphs
