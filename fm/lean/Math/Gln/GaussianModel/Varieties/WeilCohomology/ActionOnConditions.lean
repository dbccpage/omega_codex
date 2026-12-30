import Gln.GaussianModel.Varieties.Tate.DefectContinuity
import Gln.GaussianModel.Varieties.Transfer.Main
import Gln.GaussianModel.Varieties.CycleClasses.ProblemProducts
import Gln.GaussianModel.Varieties.CycleClasses.Countable

noncomputable section
namespace GaussianVarieties.Weil
open GaussianCohomology Filter Topology GaussianFoundations.Laurent Problem
open Tate (family)

variable {S T : Blocks} {F R α β : Type} {σ τ : Qbar →+* Qbar} {s t : ℝ}

def Implies (W V : Problem S F α) : Prop := ∀ c ∈ V, ∃ m, (m, c.2) ∈ W ∧ ∀ u, (∀ i, 0 < u i) → m.ideal u ≤ c.1.ideal u

theorem Implies.union {W V : Problem S F α} (h : Implies W V) : Implies W (W ∪ V) := fun c m => m.elim (⟨_, ·, by simp⟩) (h c)

theorem move_move (φ ψ : F → F) (W : Problem S F α) : (W.move τ s ψ).move σ t φ = W.move (σ.comp τ) (t * s) (φ ∘ ψ) := by
  refine (Set.image_image ..).trans (Set.image_congr' fun c => Prod.ext (funext fun i => ?_) rfl)
  by_cases h : S.moving i <;> simp [Blocks.Mark.move, h, Set.image_image, MvPolynomial.map_map, mul_assoc]

theorem move_id (W : Problem S F α) : W.move (.id _) 1 id = W :=
  Set.EqOn.image_eq_self fun c _ => Prod.ext (funext fun i => by simp [Blocks.Mark.move, MvPolynomial.map_id]) rfl

theorem move_reindex (φ : F → F) (e : S.Iso T) (W : Problem T F α) : (W.reindex e).move σ t φ = (W.move σ t φ).reindex e := by
  refine Set.image_comm fun c => Prod.ext (funext fun i => ?_) rfl
  have {P Q : Factor} (h : Q = P) (m : Q.Mark) (b : Bool) : (if b then (h ▸ m : P.Mark).map fun p => (MvPolynomial.map σ '' p.1, t * p.2) else h ▸ m) =
    h ▸ (if b then m.map fun p => (MvPolynomial.map σ '' p.1, t * p.2) else m : Q.Mark) := by subst h; rfl
  simpa only [Prod.map, Blocks.Mark.move, Blocks.Iso.mark, e.moving] using this (e.factor i) (c.1 _) (S.moving i)

theorem ideal_move_zero (p : 0 < t) (i : S.ι) {u} (h : 0 < u) : (Blocks.Mark.zero.move σ t i).ideal u = (Blocks.Mark.zero i).ideal u := by
  unfold Blocks.Mark.move; split_ifs <;> simp [Blocks.Mark.zero, Factor.Mark.ideal, Factor.Mark.product]
  rw [Ideal.bot_pow h.ne', Ideal.bot_pow (by positivity)]

variable [OpField F] [Algebra Qbar F] [OpField R] [Algebra Qbar R] [Fintype α] (γ : Germs F R) {W V : Problem S F α}

omit [Fintype α] in
theorem move_box (p : 0 < t) (φ : F →ₒ[Qbar] F) (W : Problem S F α) (V : Problem T F β) :
    Implies ((W.box V).move σ t φ) ((W.move σ t φ).box (V.move σ t φ)) ∧ Implies ((W.move σ t φ).box (V.move σ t φ)) ((W.box V).move σ t φ) := by
  have l (m : S.Mark) (u) (h : ∀ i, 0 < u i) : ((m.inl T).move σ t).ideal u = ((m.move σ t).inl T).ideal u :=
    iSup_congr fun | .inl _ => rfl | .inr i => congrArg _ (ideal_move_zero p i (h _))
  have r (m : T.Mark) (u) (h : ∀ i, 0 < u i) : ((m.inr S).move σ t).ideal u = ((m.move σ t).inr S).ideal u :=
    iSup_congr fun | .inr _ => rfl | .inl i => congrArg _ (ideal_move_zero p i (h _))
  have k (e) (x : F) : φ (RamanujanBound.copyAlong e x) = RamanujanBound.copyAlong e (φ x) := by
    obtain ⟨_, c, l⟩ := exists_lies x
    obtain ⟨g, h⟩ := GaussianFoundations.Site.exists_extend c e.injective.injOn
    rw [RamanujanBound.copyAlong_eq l h, RamanujanBound.copyAlong_eq (l.of fun g e => by rw [← φ.map_copy, e]) h, φ.map_copy]
  have a (x) : φ ((Pairing.sites Qbar F).left x) = (Pairing.sites Qbar F).left (φ x) := k _ x
  have b (x) : φ ((Pairing.sites Qbar F).right x) = (Pairing.sites Qbar F).right (φ x) := k _ x
  constructor
  · rintro _ (⟨_, ⟨_, ⟨c, m, rfl⟩, rfl⟩, k, -, rfl⟩ | ⟨_, ⟨_, ⟨c, m, rfl⟩, rfl⟩, k, -, rfl⟩)
    · exact ⟨_, ⟨_, .inl ⟨_, ⟨c, m, rfl⟩, k, trivial, rfl⟩, Prod.ext rfl (by ext; simp [apply_ite φ, a])⟩, (l _ · · |>.le)⟩
    · exact ⟨_, ⟨_, .inr ⟨_, ⟨c, m, rfl⟩, k, trivial, rfl⟩, Prod.ext rfl (by ext; simp [apply_ite φ, b])⟩, (r _ · · |>.le)⟩
  · rintro _ ⟨_, ⟨_, ⟨c, m, rfl⟩, k, -, rfl⟩ | ⟨_, ⟨c, m, rfl⟩, k, -, rfl⟩, rfl⟩
    · exact ⟨_, .inl ⟨_, ⟨_, ⟨c, m, rfl⟩, rfl⟩, k, trivial, Prod.ext rfl (by ext; simp [apply_ite φ, a])⟩, (l _ · · |>.ge)⟩
    · exact ⟨_, .inr ⟨_, ⟨_, ⟨c, m, rfl⟩, rfl⟩, k, trivial, Prod.ext rfl (by ext; simp [apply_ite φ, b])⟩, (r _ · · |>.ge)⟩

theorem Implies.dim_le (h : Implies W V) (a) : γ.dim W a ≤ γ.dim V a := ge_of_tendsto' (γ.tendsto_dim_part V a) fun s => by
  choose! m mem le using h
  have {φ : F → R} {u} (p : ∀ i, 0 < u i) (g) : (Problem.map φ ((fun c => (m c, c.2)) '' V.part s)).sol u g ≤ ((V.part s).map φ).sol u g := fun x h => by
    rw [mem_sol] at h ⊢
    refine ⟨h.1, ?_⟩
    rintro _ ⟨c, k, rfl⟩
    have := h.2 (m c, φ ∘ c.2) ⟨_, ⟨c, k, rfl⟩, rfl⟩
    exact Submodule.baseChange_mono R (Submodule.restrictScalars_mono Qbar (Ideal.map_mono (f := S.reduce) (le c (V.part_subset s k) u p))) this
  exact (γ.dim_anti (W := (fun c => (m c, c.2)) '' V.part s) (Set.image_subset_iff.2 fun c h => mem c (V.part_subset s h))).trans <|
    le_of_tendsto_of_tendsto' (γ.tendsto_dim_lift ((V.part_finite s).image _) a) (γ.tendsto_dim_lift (V.part_finite s) a) fun i =>
      div_le_div_of_nonneg_right (realModuleDim_mono (this (S.units_pos (γ.pos i)) _)) (γ.vol_pos S i).le

theorem Implies.dim_union (h : Implies W V) (a) : γ.dim (W ∪ V) a = γ.dim W a := (γ.dim_anti Set.subset_union_left).antisymm (h.union.dim_le γ a)
theorem Implies.dim_eq (h : Implies W V) (k : Implies V W) (a) : γ.dim W a = γ.dim V a := (h.dim_le γ a).antisymm (k.dim_le γ a)

theorem Implies.defect_eq (h : Implies W V) (k : Implies V W) (a) : γ.defect W a = γ.defect V a := by
  have {W V : Problem S F α} (h : Implies W V) : γ.defect W a = γ.defect (W ∪ V) a := by
    simpa [h.dim_union, sub_eq_zero] using γ.abs_defect_sub (a := a) (W.subset_union_left (t := V))
  rw [this h, this k, Set.union_comm]

theorem gap_nonneg [Fintype β] (g : Matrix α β F) {V : Problem S F β} (f : W.Finite) (f' : V.Finite) (a) : 0 ≤ γ.gap W g V a := by
  rw [Germs.gap]; linarith [γ.dim_anti (a := a) (W.subset_union_left (t := V.comap g)), γ.dim_comap_le g f f' a]

variable {γ} {σ : Qbar ≃+* Qbar} {φ : F →ₒ[Qbar] F}

def Killed {ι : Type*} {α : ι → Type} [∀ i, Fintype (α i)] (γ : Germs F R) (s : Finset ι) (c : ι → ℝ) (W : ∀ i, Problem S F (α i)) : Prop :=
  ∃ a, ∀ μ grid C, (∀ b ∈ grid, a ≤ b) → γ.IsTest μ grid C → ∑ i ∈ s, c i * limUnder atTop (fun s => μ ((W i).part s)) = 0

theorem exists_move (h : γ.IsSymmetry σ t φ) (a₀ : S.ι → ℝ) : ∃ ρ : S.Mark → S.Mark,
    (∀ α (W : Problem S F α), Implies (Prod.map ρ (φ ∘ ·) '' W) (W.move σ t φ) ∧ Implies (W.move σ t φ) (Prod.map ρ (φ ∘ ·) '' W)) ∧
    ∃ a, ∀ μ grid C, (∀ b ∈ grid, a ≤ b) → γ.IsTest μ grid C → ∃ grid C, (∀ b ∈ grid, a₀ ≤ b) ∧ γ.IsTest (fun _ _ W => μ (Prod.map ρ (φ ∘ ·) '' W)) grid C := by
  classical
  let ρ := Function.update (Blocks.Mark.move (S := S) σ t) .zero .zero
  have e (m u) (p : ∀ i, 0 < u i) : (m.move σ t).ideal u = (ρ m).ideal u := by
    obtain rfl | n := eq_or_ne m .zero <;> simp [ρ, *]
    exact iSup_congr fun i => congrArg _ (ideal_move_zero h.pos i (p i))
  have i (α) (W : Problem S F α) : Implies (Prod.map ρ (φ ∘ ·) '' W) (W.move σ t φ) ∧ Implies (W.move σ t φ) (Prod.map ρ (φ ∘ ·) '' W) :=
    ⟨Set.forall_mem_image.2 fun c m => ⟨_, ⟨c, m, rfl⟩, (e _ · · |>.ge)⟩, Set.forall_mem_image.2 fun c m => ⟨_, ⟨c, m, rfl⟩, (e _ · · |>.le)⟩⟩
  refine ⟨ρ, i, (eventually_atTop.1 ((γ.defect_move h.pos t a₀).and (eventually_ge_atTop (1 ⊔ S.units t * a₀)))).imp fun a high μ grid C l T => ?_⟩
  choose! g D le defect using fun b m => (high b (l b m)).1 σ t φ h (by simp)
  have dim (b) (m : b ∈ grid) (α) [Fintype α] (W : Problem S F α) : γ.dim (Prod.map ρ (φ ∘ ·) '' W) b = S.vol (S.units t) * γ.dim W (b / S.units t) := by
    rw [(i α W).1.dim_eq γ (i α W).2, ← h.dim_move _ (b / S.units t) fun j => div_pos (one_pos.trans_le (le_sup_left.trans ((high b (l b m)).2 j))) (S.units_pos h.pos j)]
    exact congrArg _ (funext fun j => (mul_div_cancel₀ _ (S.units_pos h.pos j).ne').symm)
  let G := grid.biUnion fun b => insert (b / S.units t) (g b)
  have sub (b) (m : b ∈ grid) := Finset.insert_subset_iff.1 (Finset.subset_biUnion_of_mem (fun b => insert (b / S.units t) (g b)) m)
  have v := S.vol_pos (S.units_pos h.pos)
  have one (b) (m : b ∈ grid) {f : _ → ℝ} (p : ∀ a, 0 ≤ f a) : S.vol (S.units t) * f (b / S.units t) ≤ (|D b| + S.vol (S.units t)) * ∑ a ∈ G, f a :=
    mul_le_mul (by simp) (Finset.single_le_sum (fun a _ => p a) (sub b m).1) (p _) (by positivity)
  have two (b) (m : b ∈ grid) {α} [Fintype α] (W : Problem S F α) : γ.defect (Prod.map ρ (φ ∘ ·) '' W) b ≤ (|D b| + S.vol (S.units t)) * ∑ a ∈ G, γ.defect W a :=
    ((i α W).1.defect_eq γ (i α W).2 b).trans_le <| (defect b m α W).trans <| mul_le_mul (le_add_of_le_of_nonneg (le_abs_self _) v.le)
      (Finset.sum_le_sum_of_subset_of_nonneg (sub b m).2 fun _ _ _ => γ.defect_nonneg) (Finset.sum_nonneg fun _ _ => γ.defect_nonneg) (by positivity)
  have sum {f : _ → ℝ} {x} (h : ∀ b ∈ grid, 0 ≤ f b ∧ f b ≤ (|D b| + S.vol (S.units t)) * x) : C * ∑ b ∈ grid, f b ≤ (|C| * ∑ b ∈ grid, (|D b| + S.vol (S.units t))) * x := by
    rw [mul_assoc, Finset.sum_mul]; exact mul_le_mul (le_abs_self C) (Finset.sum_le_sum (h · · |>.2)) (Finset.sum_nonneg (h · · |>.1)) (abs_nonneg C)
  refine ⟨G, _, fun c k => ?_, fun {α} _ W f => (T.bounded (f.image _)).trans (sum fun b m => ⟨γ.dim_nonneg, (dim b m ..).trans_le (one b m fun _ => γ.dim_nonneg)⟩),
    fun {α β} _ _ W V k f f' => ?_⟩
  · obtain ⟨b, m, k⟩ := Finset.mem_biUnion.1 k
    obtain rfl | k := Finset.mem_insert.1 k
    exacts [fun j => (le_div_iff₀' (S.units_pos h.pos j)).2 (le_sup_right.trans ((high b (l b m)).2 j)), le b m c k]
  have p : Problem.ker (k.map φ) = Prod.map ρ (φ ∘ ·) '' Problem.ker k := by simp [Problem.ker, ← Set.range_comp, Function.comp_def, ρ]
  have q : comap (k.map φ) (Prod.map ρ (φ ∘ ·) '' V) = Prod.map ρ (φ ∘ ·) '' V.comap k :=
    Set.image_comm fun c => Prod.ext rfl (by ext; simp [Matrix.mulVec, dotProduct])
  have := T.additive (k.map φ) (f.image (Prod.map ρ (φ ∘ ·))) (f'.image (Prod.map ρ (φ ∘ ·)))
  rw [p, ← Set.image_union] at this
  refine this.trans (sum fun b m => ⟨add_nonneg (add_nonneg (add_nonneg γ.defect_nonneg γ.defect_nonneg) γ.defect_nonneg) (gap_nonneg γ _ (f.image _) (f'.image _) b), ?_⟩)
  simp only [Finset.sum_add_distrib, mul_add]
  refine add_le_add (add_le_add_three (two b m _) (two b m _) (two b m _)) (.trans (le_of_eq ?_) (one b m (gap_nonneg γ k f f')))
  simp only [Germs.gap, p, q, ← Set.image_union, dim b m]; ring

theorem eventually_near {Z : Type} {l : Filter Z} {σ : Z → Qbar ≃+* Qbar} {t : Z → ℝ} (hσ : ∀ x, ∀ᶠ z in l, σ z x = x) (ht : Tendsto t l (𝓝 1)) (m : S.Mark) {η : ℝ} (p : 0 < η) :
    ∀ᶠ z in l, m.Near η (m.move (.id _) (t z)) ∧ ∀ u, (m.move (σ z) (t z)).ideal u = (m.move (.id _) (t z)).ideal u := by
  have fix {ι : Type} [Finite ι] (s : Set (MvPolynomial ι Qbar)) :
      ∀ᶠ z in l, Ideal.span {f ∈ MvPolynomial.map (σ z : Qbar →+* Qbar) '' s | ∃ n, f.IsHomogeneous n} = .span {f ∈ s | ∃ n, f.IsHomogeneous n} := by
    obtain ⟨g, e⟩ : (Ideal.span {f ∈ s | ∃ n, f.IsHomogeneous n}).FG := IsNoetherian.noetherian _
    filter_upwards [g.eventually_all.2 fun f _ => f.induction_on (motive := fun f => ∀ᶠ z in l, f.map (σ z : Qbar →+* Qbar) = f) (by simpa)
      (fun _ _ a b => (a.and b).mono (by simp +contextual)) fun _ _ a => a.mono (by simp +contextual)] with z h
    rw [← e, ← Set.EqOn.image_eq_self (f := MvPolynomial.map (σ z : Qbar →+* Qbar)) (s := SetLike.coe g) h, ← Ideal.map_span, e, Ideal.map_span]
    exact congrArg _ (Set.ext fun _ => ⟨fun ⟨⟨f, m, e⟩, n, h⟩ => ⟨f, ⟨m, n, .of_map (σ z).injective (e ▸ h)⟩, e⟩, fun ⟨f, ⟨m, n, h⟩, e⟩ => ⟨⟨f, m, e⟩, n, e ▸ h.map _⟩⟩)
  filter_upwards [ht.eventually_const_lt one_pos, eventually_all.2 fun i => (m i).finite_toSet.eventually_all.2 fun c _ =>
    (fix c.1).and ((ht.mul_const c.2).eventually (Metric.closedBall_mem_nhds _ p))] with z pos h
  refine ⟨fun i => ?_, fun u => iSup_congr fun i => congrArg _ ?_⟩ <;> unfold Blocks.Mark.move <;> split_ifs
  · exact List.forall₂_map_right_iff.2 (List.forall₂_same.2 fun c k => ⟨by simp [MvPolynomial.map_id], by simp [pos], by simpa [Real.dist_eq, abs_sub_comm] using (h i c k).2⟩)
  · exact List.forall₂_same.2 (by simp)
  · simp only [Factor.Mark.ideal, Factor.Mark.product, List.map_map]; congr 3
    exact (List.map_congr_left fun c k => by simp only [Function.comp, (h i c k).1, MvPolynomial.map_id, Set.image_id'])
  · rfl

theorem tendsto_dim_move {Z : Type} {l : Filter Z} {σ : Z → Qbar ≃+* Qbar} {t : Z → ℝ} {φ : Z → F →ₒ[Qbar] F} (h : ∀ z, γ.IsSymmetry (σ z) (t z) (φ z))
    (hσ : ∀ x, ∀ᶠ z in l, σ z x = x) (ht : Tendsto t l (𝓝 1)) (hφ : ∀ x, Tendsto (φ · x) l (𝓝 x)) (W : Problem S F α) {a : S.ι → ℝ} (pos : ∀ i, 0 < a i)
    (c : ContinuousAt (fun t => γ.dim W (a / S.units t)) 1) :
    Tendsto (fun z => γ.dim W a + γ.dim (W.move (σ z) (t z) (φ z)) a - 2 * γ.dim (W ∪ W.move (σ z) (t z) (φ z)) a) l (𝓝 0) := by
  have fin {A V : Problem S F α} (f : A.Finite) (f' : V.Finite) : Tendsto (fun z => γ.dim (A ∪ V.move (σ z) (t z) (φ z)) a) l (𝓝 (γ.dim (A ∪ V) a)) := by
    have := f.fintype; have := f'.fintype
    let m : A ⊕ V → S.Mark := Sum.elim (·.1.1) (·.1.1)
    have x := ((Tate.continuous_dim γ m (a := a)).tendsto (Sum.elim (·.1.2) (·.1.2))).comp (f := fun z => Sum.elim (·.1.2) (φ z ∘ ·.1.2))
      (tendsto_pi_nhds.2 (Sum.rec (fun _ => tendsto_const_nhds) fun _ => tendsto_pi_nhds.2 fun _ => hφ _))
    rw [show family m _ = A ∪ V by simp [m, Set.ext_iff, family]] at x
    refine x.congr_dist (Metric.nhds_basis_closedBall.tendsto_right_iff.2 fun ε p => ?_)
    obtain ⟨η, q, near⟩ := γ.exists_dim_near (α := α) m pos p
    filter_upwards [eventually_all.2 fun c : V => eventually_near hσ ht c.1.1 q] with z e
    have := near (Sum.elim (·.1.1) (·.1.1.move (.id _) (t z))) (Sum.elim (·.1.2) (φ z ∘ ·.1.2)) a
      (Sum.rec (fun _ k => List.forall₂_same.2 (by split_ifs <;> simp [q.le])) (e · |>.1)) (by simp [q])
    rw [mem_closedBall_zero_iff, Real.norm_of_nonneg dist_nonneg, dist_comm, Real.dist_eq]
    refine le_of_eq_of_le (congrArg (|· - _|) ?_) this
    refine Implies.dim_eq γ (Set.forall_mem_range.2 (Sum.rec (fun c => ⟨_, .inl c.2, by simp⟩) fun c => ⟨_, .inr ⟨c, c.2, rfl⟩, fun u _ => ((e c).2 u).le⟩)) ?_ a
    rintro c (m | ⟨c, m, rfl⟩)
    exacts [⟨_, ⟨.inl ⟨c, m⟩, rfl⟩, by simp⟩, ⟨_, ⟨.inr ⟨c, m⟩, rfl⟩, fun u _ => ((e _).2 u).ge⟩]
  have u : Tendsto (fun z => S.units (t z)) l (𝓝 1) := tendsto_pi_nhds.2 fun i => by unfold Blocks.units; split_ifs; exacts [ht, tendsto_const_nhds]
  have all : Tendsto (fun z => γ.dim (W.move (σ z) (t z) (φ z)) a) l (𝓝 (γ.dim W a)) := by
    convert (tendsto_finsetProd .univ fun i _ => (u.apply_nhds i).pow (S.factor i).d).mul (c.tendsto.comp ht) using 2 with z
    · exact .trans (congrArg _ (funext fun j => (mul_div_cancel₀ _ (S.units_pos (h z).pos j).ne').symm)) ((h z).dim_move W _ fun j => div_pos (pos j) (S.units_pos (h z).pos j))
    · simp [show S.units (1 : ℝ) = 1 from funext fun _ => ite_self _]
  suffices Tendsto (fun z => γ.dim (W ∪ W.move (σ z) (t z) (φ z)) a) l (𝓝 (γ.dim W a)) by simpa [two_mul] using (all.const_add (γ.dim W a)).sub (this.const_mul 2)
  refine tendsto_order.2 ⟨fun b lt => ?_, fun b lt => .of_forall fun z => (γ.dim_anti Set.subset_union_left).trans_lt lt⟩
  obtain ⟨s, k⟩ := ((γ.tendsto_dim_part W a).eventually_lt_const (u := 2 * γ.dim W a - b) (by linarith)).exists
  filter_upwards [(((fin (W.part_finite s) (W.part_finite s)).sub (fin Set.finite_empty (W.part_finite s))).add all).eventually_const_lt
    (u := b + γ.dim (W.part s) a - γ.dim W a) (by rw [Set.empty_union, Set.union_self]; linarith)] with z e
  have p := Tate.dim_modular γ (a := a) ((W.part s).subset_union_left (t := W.move (σ z) (t z) (φ z))) W
  have q := Tate.dim_modular γ (a := a) ((W.part s).subset_union_right (t := (W.part s).move (σ z) (t z) (φ z))) (W.move (σ z) (t z) (φ z))
  rw [Set.union_right_comm, Set.union_eq_right.2 (W.part_subset s)] at p
  rw [Set.union_assoc, Set.union_eq_right.2 (show Problem.move _ _ _ _ ⊆ Problem.move _ _ _ _ from Set.image_mono (W.part_subset s))] at q
  rw [Set.empty_union] at e; linarith

end GaussianVarieties.Weil
