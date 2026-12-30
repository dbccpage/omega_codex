import Gln.GaussianModel.MaassForms.Curve.Group

noncomputable section

namespace Maass

open MeasureTheory Filter Topology Pointwise Function MulAction

variable {G : HaarGroup} {P : Type} [MulAction G P] {I : Type*}

theorem exists_profile {K V : Set G} (c : IsCompact K) (o : IsOpen V) (h : K ⊆ V) :
    ∃ ψ : Profile G, (∀ g ∈ K, ψ g = 1) ∧ support ψ ⊆ V ∧ ∀ g, ψ g ≤ 1 := by
  obtain ⟨f, a, b, s, r⟩ := exists_continuous_one_zero_of_isCompact c o.isClosed_compl (Set.disjoint_compl_right_iff_subset.2 h)
  exact ⟨.ofFun f (fun g => (r g).1) f.continuous s, a, support_subset_iff'.2 b, fun g => (r g).2⟩

theorem exists_profile_nhds {V : Set G} (h : V ∈ 𝓝 1) : ∃ ψ : Profile G, (∀ᶠ g in 𝓝 1, ψ g = 1) ∧ support ψ ⊆ V ∧ ∀ g, ψ g ≤ 1 := by
  obtain ⟨K, n, l, c⟩ := local_compact_nhds (interior_mem_nhds.2 h)
  obtain ⟨ψ, a, b, r⟩ := exists_profile c isOpen_interior l
  exact ⟨ψ, mem_of_superset n a, b.trans interior_subset, r⟩

theorem eventually_thin {p : Profile G → Prop} :
    (∀ᶠ α in thin G, p α) ↔ ∃ V ∈ 𝓝 (1 : G), ∃ δ > 0, ∀ α : Profile G, α ≠ 0 → support α ⊆ V → (∀ g, α g ≤ δ) → p α := by
  have k (V : Set G) {δ : ℝ} (h : 0 < δ) (α : Profile G) :
      (fun g => (g, α g)) '' support α ⊆ V ×ˢ Metric.closedBall 0 δ ↔ support α ⊆ V ∧ ∀ g, α g ≤ δ := by
    rw [Set.image_subset_iff]
    simp only [Set.subset_def, ← forall_and]
    refine forall_congr' fun g => ?_
    by_cases z : α g = 0 <;> simp [z, h.le, abs_of_nonneg]
  rw [thin, ((((𝓝 (1 : G)).basis_sets.prod_nhds Metric.nhds_basis_closedBall).smallSets.comap _).inf_principal _).eventually_iff]
  exact ⟨fun ⟨(V, δ), ⟨n, d⟩, h⟩ => ⟨V, n, δ, d, fun α z a b => h ⟨(k V d α).2 ⟨a, b⟩, z⟩⟩,
    fun ⟨V, n, δ, d, h⟩ => ⟨(V, δ), ⟨n, d⟩, fun α m => ((k V d α).1 m.1).elim (h α m.2)⟩⟩

instance : (thin G).NeBot := by
  refine forall_mem_nonempty_iff_neBot.1 fun s h => ?_
  obtain ⟨V, n, δ, d, h⟩ := eventually_thin.1 h
  obtain ⟨ψ, a, b, r⟩ := exists_profile_nhds n
  exact ⟨δ • ψ, h _ (DFunLike.ne_iff.2 ⟨1, by simpa [a.self_of_nhds]⟩) (fun g m => b (right_ne_zero_of_mul m))
    fun g => by simpa [d, d.le] using r g⟩

instance : (thin G).IsCountablyGenerated := by
  obtain ⟨s, b⟩ := (𝓝 ((1, 0) : G × ℝ)).exists_antitone_basis
  have := b.1.smallSets.isCountablyGenerated
  unfold thin; infer_instance

theorem thin_ne_zero : ∀ᶠ α in thin G, α ≠ 0 := mem_inf_of_right (mem_principal_self _)

theorem thin_le {δ : ℝ} (h : 0 < δ) : ∀ᶠ α : Profile G in thin G, ∀ g, α g ≤ δ := eventually_thin.2 ⟨_, univ_mem, δ, h, fun _ _ _ => id⟩

theorem thin_support {V : Set G} (h : V ∈ 𝓝 1) : ∀ᶠ α : Profile G in thin G, tsupport α ⊆ V := by
  obtain ⟨W, n, c, l⟩ := exists_mem_nhds_isClosed_subset h
  exact eventually_thin.2 ⟨W, n, 1, one_pos, fun α _ s _ => (closure_minimal s c).trans l⟩

theorem tendsto_star_thin : Tendsto Divisor.star (thin G) (thin G) := fun s h => by
  obtain ⟨V, n, δ, d, h⟩ := eventually_thin.1 h
  refine eventually_thin.2 ⟨V⁻¹, inv_mem_nhds_one G n, δ, d, fun α z a b => h _ (fun e => z ?_) (fun g m => by simpa using a m) fun g => b _⟩
  ext g; simpa using DFunLike.congr_fun e g⁻¹

theorem exists_net {s : Set P} (h : sᶜ ∈ far G P) {V : Set G} (n : V ∈ 𝓝 1) :
    ∃ t : Finset P, ↑t ⊆ s ∧ ∀ y ∈ s, ∃ x ∈ t, ∃ u ∈ V, u • x = y := by
  classical
  obtain ⟨K, F, c, f, h⟩ := h
  have k (y : P) : ∃ t : Finset {u : G // u • y ∈ s}, K ∩ closure {u | u • y ∈ s} ⊆ ⋃ v ∈ t, (· / v.1) ⁻¹' interior V := by
    refine (c.inter_right isClosed_closure).elim_finite_subcover _ (fun v => isOpen_interior.preimage (by fun_prop)) fun u m => ?_
    obtain ⟨v, a, b⟩ := mem_closure_iff.1 m.2 ((u / ·) ⁻¹' interior V) (isOpen_interior.preimage (by fun_prop))
      (by simpa [mem_interior_iff_mem_nhds])
    exact Set.mem_iUnion.2 ⟨⟨v, b⟩, a⟩
  choose t k using k
  refine ⟨f.toFinset.biUnion fun y => (t y).image (·.1 • y), fun x m => ?_, fun x m => ?_⟩
  · obtain ⟨y, -, m⟩ := Finset.mem_biUnion.1 m
    obtain ⟨v, -, rfl⟩ := Finset.mem_image.1 m
    exact v.2
  · obtain ⟨u, hu, y, hy, rfl⟩ := h (not_not.2 m)
    obtain ⟨v, a, b⟩ := Set.mem_iUnion₂.1 (k y ⟨hu, subset_closure m⟩)
    exact ⟨v.1 • y, Finset.mem_biUnion.2 ⟨y, by simpa, Finset.mem_image_of_mem _ a⟩, _, interior_subset b, by simp [smul_smul]⟩

namespace Divisor

variable {E E' A B : Divisor G P} {ψ φ : Profile G} {x y : P} {g u : G} {c : ℝ}

instance : IsOrderedCancelAddMonoid (Divisor G P) :=
  Function.Injective.isOrderedCancelAddMonoid (fun E : Divisor G P => (E : P → ℝ)) (fun _ _ => rfl) .rfl

instance : CanonicallyOrderedAdd (Divisor G P) where
  exists_add_of_le {E E'} h := ⟨E' - E, ext fun x => by simp [le_def.1 h x]⟩
  le_add_self _ _ := le_def.2 (by simp)
  le_self_add _ _ := le_def.2 (by simp)

instance instOrderedSub : OrderedSub (Divisor G P) := ⟨fun _ _ _ => by simp [le_def]⟩

@[simp] theorem sum_apply (s : Finset I) (E : I → Divisor G P) : (∑ i ∈ s, E i) x = ∑ i ∈ s, E i x :=
  map_sum (⟨⟨fun E => E x, rfl⟩, fun _ _ => rfl⟩ : Divisor G P →+ ℝ) E s

theorem apply_pos : 0 < E x ↔ E x ≠ 0 := (E.nonneg x).lt_iff_ne'

theorem disjoint_def : Disjoint E E' ↔ ∀ x, E x = 0 ∨ E' x = 0 := by simp [disjoint_iff_inf_le, le_def, (nonneg _ _).ge_iff_eq', -le_bot_iff, -nonpos_iff_eq_zero]

theorem sup_eq_add (h : Disjoint E E') : E ⊔ E' = E + E' := ext fun x => by obtain h | h := disjoint_def.1 h x <;> simp [h]

theorem add_sup (A E E' : Divisor G P) : A + (E ⊔ E') = (A + E) ⊔ (A + E') := ext fun _ => add_max ..

@[simp] theorem disjoint_add_left : Disjoint (E + E') A ↔ Disjoint E A ∧ Disjoint E' A := by
  simp [disjoint_def, add_eq_zero_iff_of_nonneg, and_or_right, forall_and]

@[simp] theorem disjoint_add_right : Disjoint A (E + E') ↔ Disjoint A E ∧ Disjoint A E' := by simp only [disjoint_comm (a := A), disjoint_add_left]

theorem disjoint_sum_left {s : Finset I} {E : I → Divisor G P} : Disjoint (∑ i ∈ s, E i) A ↔ ∀ i ∈ s, Disjoint (E i) A := by
  induction s using Finset.cons_induction with
  | empty => simp [disjoint_def]
  | cons i s h ih => simp [ih]

theorem disjoint_sum_right {s : Finset I} {E : I → Divisor G P} : Disjoint A (∑ i ∈ s, E i) ↔ ∀ i ∈ s, Disjoint A (E i) := by
  simp only [disjoint_comm (a := A), disjoint_sum_left]

@[simp] theorem star_star (ψ : Profile G) : ψ.star.star = ψ := ext (by simp)

@[simp] theorem about_group_apply (ψ : Profile G) (g u : G) : ψ.about g u = ψ (u * g⁻¹) := by
  simp only [about_apply, smul_eq_mul, ← eq_mul_inv_iff_mul_eq, finsum_cond_eq_left]

theorem exists_apply_le (E : Divisor G P) : ∃ c, ∀ x, E x ≤ c := by
  obtain ⟨K, F, c, f, h⟩ := E.eventually_zero
  obtain ⟨b, l⟩ := f.bddAbove_biUnion.2 fun y _ => (c.image (E.continuous_orbit y)).bddAbove
  refine ⟨max 0 b, fun x => le_max_iff.2 ((em (E x = 0)).imp Eq.le fun n => ?_)⟩
  obtain ⟨u, hu, y, hy, rfl⟩ := h n
  exact l (Set.mem_biUnion hy ⟨u, hu, rfl⟩)

theorem eventually_le_add (E : Divisor G P) {δ : ℝ} (d : 0 < δ) : ∀ᶠ g : G in 𝓝 1, ∀ x, E x ≤ E (g • x) + δ := by
  obtain ⟨K, F, c, f, h⟩ := E.eventually_zero
  have k (y : P) : ∀ᶠ g : G in 𝓝 1, ∀ u ∈ K, E (u • y) < E ((g * u) • y) + δ :=
    c.eventually_forall_of_forall_eventually fun u _ => ((E.continuous_orbit y).comp continuous_snd).continuousAt.eventually_lt
      (((E.continuous_orbit y).comp continuous_mul).add continuous_const).continuousAt (by simpa)
  filter_upwards [f.eventually_all.2 fun y _ => k y] with g k x
  by_cases n : E x = 0
  · exact n.le.trans (add_nonneg (E.nonneg _) d.le)
  · obtain ⟨u, hu, y, hy, rfl⟩ := h n
    simpa [mul_smul] using (k y hy u hu).le

def weigh (ψ : Profile G) (E : Divisor G P) (x : P) : Profile G :=
  ofFun (fun u => ψ u * E (u • x)) (fun _ => mul_nonneg (nonneg ..) (nonneg ..)) (ψ.continuous.mul (E.continuous_orbit x)) ψ.hasCompactSupport.mul_right

@[simp] theorem weigh_apply : ψ.weigh E x u = ψ u * E (u • x) := rfl

theorem integrable (ψ : Profile G) : Integrable ψ := ψ.continuous.integrable_of_hasCompactSupport ψ.hasCompactSupport

variable [LocallyFree G P]

theorem finite_about (ψ : Profile G) (x y : P) : ({u : G | u • x = y} ∩ support ψ).Finite :=
  (finite_smul_eq ψ.hasCompactSupport x y).subset fun _ m => ⟨subset_tsupport ψ m.2, m.1⟩

theorem about_eq_sum {K : Set G} (c : IsCompact K) (h : support ψ ⊆ K) (x y : P) : ψ.about x y = ∑ u ∈ (finite_smul_eq c x y).toFinset, ψ u :=
  finsum_cond_eq_sum_of_cond_iff _ fun n => by simp [h n]

@[simp] theorem about_zero (x : P) : (0 : Profile G).about x = 0 := ext fun y => by simp [about_apply]

theorem about_add (ψ φ : Profile G) (x : P) : (ψ + φ).about x = ψ.about x + φ.about x :=
  ext fun y => finsum_mem_add_distrib' (ψ.finite_about x y) (φ.finite_about x y)

theorem about_sum (s : Finset I) (ψ : I → Profile G) (x : P) : (∑ i ∈ s, ψ i).about x = ∑ i ∈ s, (ψ i).about x :=
  map_sum (⟨⟨fun ψ => ψ.about x, about_zero x⟩, fun _ _ => about_add ..⟩ : Profile G →+ Divisor G P) ψ s

theorem about_smul (c : ℝ) (ψ : Profile G) (x : P) : (c • ψ).about x = c • ψ.about x := ext fun y => (mul_finsum_mem (s := {u : G | u • x = y}) ψ _).symm

@[gcongr] theorem about_mono (h : ψ ≤ φ) (x : P) : ψ.about x ≤ φ.about x := by
  obtain ⟨χ, rfl⟩ := exists_add_of_le h
  rw [about_add]; exact le_self_add

theorem about_apply_smul (ψ : Profile G) (g : G) (x y : P) : ψ.about x (g • y) = (g⁻¹ • ψ).about x y := by
  simp [about_apply, finsum_smul_eq]

theorem translate_about (g : G) (ψ : Profile G) (x : P) : g • ψ.about x = (g • ψ).about x := ext fun y => by simp [about_apply_smul]

theorem about_about (ψ : Profile G) (g : G) (x : P) : (ψ.about g).about x = ψ.about (g • x) := ext fun y => by
  rw [about_apply, about_apply, ← finsum_comp_equiv (.mulRight g)]; simp [mul_smul]

theorem le_about (ψ : Profile G) (u : G) (x : P) : ψ u ≤ ψ.about x (u • x) := by
  rw [about_eq_sum (ψ.hasCompactSupport.insert u) ((subset_tsupport ψ).trans (Set.subset_insert ..))]
  exact Finset.single_le_sum (f := ψ) (fun _ _ => ψ.nonneg _) (by rw [Set.Finite.mem_toFinset]; exact ⟨.inl rfl, rfl⟩)

theorem about_star (ψ : Profile G) (x y : P) : ψ.star.about y x = ψ.about x y := by
  rw [about_apply, about_apply, ← finsum_comp_equiv (.inv G)]; simp only [Equiv.inv_apply, star_apply, inv_inv, inv_smul_eq_iff, eq_comm (a := y)]

theorem about_pos : 0 < ψ.about x y ↔ ∃ u, 0 < ψ u ∧ u • x = y := by
  refine ⟨fun h => ?_, fun ⟨u, p, e⟩ => e ▸ p.trans_le (le_about ..)⟩
  obtain ⟨u, e, n⟩ := exists_ne_zero_of_finsum_mem_ne_zero (s := {u : G | u • x = y}) h.ne'
  exact ⟨u, apply_pos.2 n, e⟩

theorem support_about (ψ : Profile G) (x : P) : support (ψ.about x) ⊆ orbit G x := fun _ h => (about_pos.1 (apply_pos.2 h)).imp fun _ => And.right

theorem about_eq_single (h : ∀ v, 0 < ψ v → v • x = u • x → v = u) : ψ.about x (u • x) = ψ u := by
  refine (finsum_cond_eq_sum_of_cond_iff ψ (p := (· • x = u • x)) ?_).trans (Finset.sum_singleton ψ u)
  exact fun {v} n => Iff.trans ⟨h v (apply_pos.2 n), fun e => by rw [e]⟩ Finset.mem_singleton.symm

variable (G P) in
theorem _root_.Maass.exists_injOn_smul : ∃ V ∈ 𝓝 (1 : G), ∀ x : P, V.InjOn (· • x) := by
  obtain ⟨V, n, h⟩ := exists_nhds_split_inv (LocallyFree.free (G := G) (P := P))
  exact ⟨V, n, fun x u a v b (e : u • x = v • x) => div_eq_one.1 (h u a v b (v • x) (by simp [smul_smul, e]))⟩

theorem thin_about : ∀ᶠ α : Profile G in thin G, ∀ (u : G) (x : P), 0 < α u → α.about x (u • x) = α u := by
  obtain ⟨V, n, h⟩ := exists_injOn_smul G P
  exact eventually_thin.2 ⟨V, n, 1, one_pos, fun α _ s _ u x p => about_eq_single fun v q => h x (s q.ne') (s p.ne')⟩

@[simp] theorem about_weigh : (ψ.weigh E x).about x y = ψ.about x y * E y := by
  refine .trans ?_ (finsum_mem_mul (s := {u : G | u • x = y}) ψ _).symm
  exact finsum_congr fun u => finsum_congr fun e => by rw [← e]; rfl

theorem exists_cells (E : Divisor G P) {s : Set (Profile G)} (h : s ∈ thin G) :
    ∃ (n : ℕ) (α : Fin n → Profile G) (x : Fin n → P), (∀ i, α i ∈ s ∧ 0 < E (x i)) ∧ ∑ i, (α i).about (x i) = E := by
  obtain ⟨V, n, δ, d, h⟩ := eventually_thin.1 h
  obtain ⟨β, one, sub, le⟩ := exists_profile_nhds n
  obtain ⟨t, l, k⟩ := exists_net (s := support E) (E.eventually_zero.mono fun _ => not_not.2) one
  obtain ⟨c, b⟩ := E.exists_apply_le
  obtain ⟨N, r⟩ := exists_nat_ge (max (c / δ) 1)
  have p : (0 : ℝ) < N := one_pos.trans_le (le_of_max_le_right r)
  let F := ∑ x ∈ t, β.about x
  let f := map₂ (fun a b => a / max b 1 / N) E F (c := by fun_prop (disch := intros; positivity))
  have e : ∑ i : Fin N × t, (β.weigh f i.2.1).about i.2.1 = E := ext fun y => by
    simp only [sum_apply, about_weigh, ← Finset.sum_mul, Fintype.sum_prod_type, Finset.sum_coe_sort t (β.about · y)]
    rw [← sum_apply t]; change (∑ _ : Fin N, F y) * (E y / max (F y) 1 / N) = _
    by_cases z : E y = 0; · simp [z]
    obtain ⟨x, m, u, (e : β u = 1), rfl⟩ := k y z
    have : 1 ≤ F (u • x) := e ▸ (le_about β u x).trans (Finset.single_le_sum (f := β.about) (by simp) m _)
    rw [max_eq_left this]; simp; field_simp
  have m (x : t) : β.weigh f x.1 ∈ s := by
    have := apply_pos.2 (l x.2)
    refine h _ (DFunLike.ne_iff.2 ⟨1, ?_⟩) (fun g m => sub (left_ne_zero_of_mul m)) fun g => ?_
    · rw [weigh_apply, one.self_of_nhds, one_smul]; change 1 * (E x / max _ 1 / N) ≠ 0; positivity
    · refine (mul_le_of_le_one_left (f.nonneg _) (le g)).trans ((div_le_comm₀ p d).2 (le_trans ?_ (le_of_max_le_left r)))
      gcongr; exact (div_le_self (E.nonneg _) (le_max_right ..)).trans (b _)
  let j := (Fintype.equivFin (Fin N × t)).symm
  exact ⟨_, fun i => β.weigh f (j i).2.1, fun i => (j i).2, fun i => ⟨m _, apply_pos.2 (l (j i).2.2)⟩, (j.sum_comp _).trans e⟩

theorem exists_about (h : support E ⊆ orbit G x) : ∃ ψ : Profile G, ψ.about x = E := by
  obtain ⟨n, α, y, p, e⟩ := E.exists_cells univ_mem
  choose g k using fun i => mem_orbit_iff.1 (h (p i).2.ne')
  exact ⟨∑ i, (α i).about (g i), by simpa [about_sum, about_about, k]⟩

theorem exists_eq_one {s : Set P} (h : sᶜ ∈ far G P) : ∃ A : Divisor G P, (∀ x ∈ s, A x = 1) ∧ ∀ x, A x ≤ 1 := by
  obtain ⟨β, one, -⟩ := exists_profile_nhds (G := G) univ_mem
  obtain ⟨t, -, k⟩ := exists_net h one
  refine ⟨map₂ (fun a _ => min a 1) (∑ x ∈ t, β.about x) 0, fun y m => min_eq_right ?_, fun _ => min_le_right ..⟩
  obtain ⟨x, r, u, (e : β u = 1), rfl⟩ := k y m
  exact e ▸ (le_about β u x).trans (Finset.single_le_sum (f := β.about) (by simp) r _)

theorem exists_cutoff (E : Divisor G P) : ∃ A : Divisor G P, ∀ x, 0 < E x → A x = 1 :=
  (exists_eq_one (s := {x | 0 < E x}) (E.eventually_zero.mono fun _ h => h.not_gt)).imp fun _ => And.left

theorem integral_about_comm (ψ φ : Profile G) (x y : P) : ∫ u, ψ u * φ.about y (u • x) = ∫ u, φ u * ψ.about x (u • y) := by
  have k (ψ φ : Profile G) (x y : P) : ∫ u, ψ u * φ.about y (u • x) =
      ∑ w ∈ (finite_smul_eq (ψ.hasCompactSupport.isCompact.inv.mul φ.hasCompactSupport) y x).toFinset, ∫ u, ψ u * φ (u * w) := by
    rw [← integral_finsetSum _ (f := fun w u => ψ u * φ (u * w)) fun w _ => (ψ.weigh φ w).integrable]
    congr with u
    by_cases z : ψ u = 0; · simp [z]
    rw [about_apply_smul, about_eq_sum (ψ.hasCompactSupport.isCompact.inv.mul φ.hasCompactSupport), Finset.mul_sum]; · simp
    exact fun w m => ⟨u⁻¹, by simpa using subset_tsupport ψ z, _, subset_tsupport φ m, by simp⟩
  rw [k, k]
  refine Finset.sum_equiv (.inv G) (fun w => ?_) fun w _ => ?_
  · simp only [Set.Finite.mem_toFinset, Set.mem_sep_iff, Equiv.inv_apply]
    rw [← Set.mem_inv, mul_inv_rev, inv_inv, inv_smul_eq_iff, eq_comm]
  · rw [← integral_mul_right_eq_self _ w⁻¹]; simp [mul_comm]

theorem sum_integral_eq {n} {φ : Fin n → Profile G} {y : Fin n → P} (h : ∀ z, 0 < E z → (∑ j, (φ j).about (y j)) z = 1)
    {s : Finset I} {ψ : I → Profile G} {x : I → P} (e : ∑ i ∈ s, (ψ i).about (x i) = E) :
    ∑ i ∈ s, ∫ u, ψ i u = ∑ j, ∫ u, φ j u * E (u • y j) := by
  have k (i) (m : i ∈ s) (u) : ψ i u = ∑ j, ψ i u * (φ j).about (y j) (u • x i) := by
    by_cases z : ψ i u = 0; · simp [z]
    rw [← Finset.mul_sum, ← sum_apply, h, mul_one]
    exact e ▸ ((apply_pos.2 z).trans_le (le_about ..)).trans_le (Finset.single_le_sum (f := fun i => (ψ i).about (x i)) (by simp) m _)
  trans ∑ i ∈ s, ∑ j, ∫ u, ψ i u * (φ j).about (y j) (u • x i)
  · exact Finset.sum_congr rfl fun i m => (congrArg _ (funext (k i m))).trans (integral_finsetSum _ fun j _ => (weigh ..).integrable)
  · rw [Finset.sum_comm]; congr with j
    simp only [integral_about_comm (ψ _), ← e, sum_apply, Finset.mul_sum]
    exact (integral_finsetSum _ fun i _ => (weigh ..).integrable).symm

theorem mass_sum_about (s : Finset I) (ψ : I → Profile G) (x : I → P) : (∑ i ∈ s, (ψ i).about (x i)).mass = ∑ i ∈ s, ∫ u, ψ i u := by
  generalize e : ∑ i ∈ s, (ψ i).about (x i) = E
  obtain ⟨A, h⟩ := E.exists_cutoff
  obtain ⟨n, φ, y, -, rfl⟩ := A.exists_cells univ_mem
  obtain ⟨m, χ, z, -, f⟩ := E.exists_cells univ_mem
  rw [mass, sum_integral_eq h e]
  exact IsGreatest.csSup_eq ⟨⟨m, χ, z, f, sum_integral_eq h f⟩, fun _ ⟨_, _, _, f, r⟩ => r ▸ (sum_integral_eq h f).le⟩

theorem mass_eq_integral (ψ : Profile G) : ψ.mass = ∫ g, ψ g := by
  simpa [show ψ.about 1 = ψ from ext (by simp)] using mass_sum_about {()} (fun _ => ψ) fun _ => (1 : G)

@[simp] theorem mass_about (ψ : Profile G) (x : P) : (ψ.about x).mass = ψ.mass := by
  simpa [mass_eq_integral] using mass_sum_about {()} (fun _ => ψ) fun _ => x

@[simp] theorem mass_zero : (0 : Divisor G P).mass = 0 := by simpa using mass_sum_about (G := G) (P := P) ∅ Empty.elim Empty.elim

@[simp] theorem mass_add (E E' : Divisor G P) : (E + E').mass = E.mass + E'.mass := by
  obtain ⟨n, ψ, x, -, rfl⟩ := E.exists_cells univ_mem
  obtain ⟨m, φ, y, -, rfl⟩ := E'.exists_cells univ_mem
  rw [mass_sum_about, mass_sum_about]
  simpa using mass_sum_about .univ (Sum.elim ψ φ) (Sum.elim x y)

@[simp] theorem mass_sum (s : Finset I) (E : I → Divisor G P) : (∑ i ∈ s, E i).mass = ∑ i ∈ s, (E i).mass :=
  map_sum (AddMonoidHom.mk' mass mass_add) E s

@[simp] theorem mass_smul (c : ℝ) (E : Divisor G P) : (c • E).mass = max c 0 * E.mass := by
  obtain ⟨n, ψ, x, -, rfl⟩ := E.exists_cells univ_mem
  have : c • ∑ i, (ψ i).about (x i) = ∑ i, (c • ψ i).about (x i) := ext fun y => by simp [about_smul, Finset.mul_sum]
  simp only [this, mass_sum_about, smul_apply, integral_const_mul, Finset.mul_sum]

@[simp] theorem mass_nsmul (n : ℕ) (E : Divisor G P) : (n • E).mass = n * E.mass :=
  (map_nsmul (AddMonoidHom.mk' mass mass_add) n E).trans (nsmul_eq_mul ..)

@[simp] theorem mass_translate (g : G) (E : Divisor G P) : (g • E).mass = E.mass := by
  obtain ⟨n, ψ, x, -, rfl⟩ := E.exists_cells univ_mem
  simp only [Finset.smul_sum, translate_about, mass_sum_about, translate_apply, smul_eq_mul, integral_mul_left_eq_self]

@[simp] theorem mass_nonneg (E : Divisor G P) : 0 ≤ E.mass := by
  obtain ⟨n, ψ, x, -, rfl⟩ := E.exists_cells univ_mem
  rw [mass_sum_about]; exact Finset.sum_nonneg fun i _ => integral_nonneg (ψ i).nonneg

@[gcongr] theorem mass_mono (h : E ≤ E') : E.mass ≤ E'.mass := by obtain ⟨A, rfl⟩ := exists_add_of_le h; simp

@[simp] theorem mass_eq_zero : E.mass = 0 ↔ E = 0 := by
  refine ⟨fun h => ?_, fun h => h ▸ mass_zero⟩
  obtain ⟨n, ψ, x, p, rfl⟩ := E.exists_cells thin_ne_zero
  rw [mass_sum, Finset.sum_eq_zero_iff_of_nonneg (by simp)] at h
  refine Finset.sum_eq_zero fun i m => absurd (h i m) ?_
  obtain ⟨u, z⟩ := DFunLike.ne_iff.1 (p i).1
  rw [mass_about, mass_eq_integral]
  exact ((ψ i).continuous.integral_pos_of_hasCompactSupport_nonneg_nonzero (ψ i).hasCompactSupport (ψ i).nonneg z).ne'

theorem mass_pos : 0 < E.mass ↔ E ≠ 0 := E.mass_nonneg.lt_iff_ne'.trans mass_eq_zero.not

@[simp] theorem mass_star (ψ : Profile G) : ψ.star.mass = ψ.mass := by
  have k (ψ : Profile G) : ψ.star.mass = Measure.haarScalarFactor (volume : Measure G).inv volume * ψ.mass := by
    have := Measure.integral_isMulLeftInvariant_eq_smul_of_hasCompactSupport (volume : Measure G).inv volume ψ.continuous ψ.hasCompactSupport
    rw [integral_smul_nnreal_measure] at this
    rw [mass_eq_integral, mass_eq_integral]
    exact (integral_map_equiv (.inv G) ψ).symm.trans this
  have a := k ψ; have b := k ψ.star
  rw [star_star] at b
  exact (sq_eq_sq₀ (mass_nonneg _) (mass_nonneg _)).1 (by linear_combination ψ.star.mass * a - ψ.mass * b)

theorem mass_sub (h : E' ≤ E) : (E - E').mass = E.mass - E'.mass := by rw [eq_sub_iff_add_eq, ← mass_add, tsub_add_cancel_of_le h]

theorem mass_sup_add_inf (E E' : Divisor G P) : (E ⊔ E').mass + (E ⊓ E').mass = E.mass + E'.mass := by
  rw [← mass_add, ← mass_add]; exact congrArg _ (ext fun _ => max_add_min ..)

theorem tendsto_mass_of_uniform {l : Filter I} {A : I → Divisor G P} (b : ∀ᶠ i in l, A i ≤ E) (h : ∀ δ > 0, ∀ᶠ i in l, ∀ x, A i x ≤ δ) :
    Tendsto (fun i => (A i).mass) l (𝓝 0) := by
  obtain ⟨F, one⟩ := E.exists_cutoff
  refine tendsto_order.2 ⟨fun _ p => .of_forall fun _ => p.trans_le (mass_nonneg _), fun ε p => ?_⟩
  obtain ⟨δ, d, r⟩ := exists_pos_mul_lt p F.mass
  filter_upwards [b, h δ d] with i b h
  refine (mass_mono (E' := δ • F) (le_def.2 fun x => ?_)).trans_lt (by simpa [d.le, mul_comm] using r)
  obtain z | z := (E.nonneg x).eq_or_lt
  · exact (b x).trans (z.ge.trans (nonneg ..))
  · simp [one x z, h x]

theorem tendsto_mass_lower (E : Divisor G P) : Tendsto (fun δ => (E.lower δ).mass) (𝓝 0) (𝓝 E.mass) := by
  have l (δ) : E.lower δ ≤ E := le_def.2 (by simp)
  have : Tendsto (fun δ => (E - E.lower δ).mass) (𝓝 0) (𝓝 0) := tendsto_mass_of_uniform (.of_forall fun _ => tsub_le_self) fun ε p => by
    filter_upwards [gt_mem_nhds p] with δ d x
    simp only [sub_apply, lower_apply]; grind
  simpa [mass_sub (l _)] using this.const_sub E.mass

theorem tendsto_mass_translate (E : Divisor G P) : Tendsto (fun g : G => (E - g • E).mass) (𝓝 1) (𝓝 0) :=
  tendsto_mass_of_uniform (.of_forall fun _ => tsub_le_self) fun δ d => by
    filter_upwards [inv_mem_nhds_one G (E.eventually_le_add d)] with g h x
    exact max_le (sub_le_iff_le_add'.2 (h x)) d.le

theorem tendsto_mass_about (ψ : Profile G) : Tendsto (fun g : G => (ψ - ψ.about g).mass) (𝓝 1) (𝓝 0) := by
  refine (ψ.star.tendsto_mass_translate.comp (continuous_inv.tendsto' 1 1 inv_one)).congr fun g => ?_
  rw [← mass_star]; exact congrArg mass (ext (by simp))

theorem isBox_star : IsBox ψ.star B A ↔ IsBox ψ A B := by
  simp only [IsBox, about_star, add_comm (B _)]
  exact ⟨fun h y x a b => h x y b a, fun h y x a b => h x y b a⟩

theorem _root_.Maass.Margin.isBox {γ : Profile G} (h : Margin γ φ ψ) (y : P)
    (f : ∀ u, 0 < γ u → γ.about y (u • y) = γ u) : IsBox ψ (γ.about y) (φ.star.about y) := by
  intro z x a b
  rw [about_star] at b ⊢
  obtain ⟨u, p, rfl⟩ := about_pos.1 a
  obtain ⟨v, q, e⟩ := about_pos.1 b
  have l : φ ≤ u⁻¹ • ψ := le_def.2 fun w => by
    obtain z | z := (φ.nonneg w).eq_or_lt
    · simp [← z]
    · have := h u w p z
      rw [translate_apply, inv_inv]; linarith
  rw [f u p, about_apply_smul, ← tsub_add_cancel_of_le l, about_add, add_apply, add_le_add_iff_right, ← e]
  refine le_trans ?_ (le_about _ v x)
  exact le_max_of_le_left (le_sub_iff_add_le.2 (by simpa using h u v p q))

theorem thin_margin (E : Divisor G P) {δ : ℝ} (h : 0 < δ) : ∀ᶠ γ in thin G, Margin γ (E.lower δ) E := by
  refine eventually_thin.2 ⟨_, E.eventually_le_add (half_pos h), _, half_pos h, fun γ _ s b u x p q => ?_⟩
  have := s p.ne' x; have := b u
  rw [lower_apply] at q ⊢; grind

theorem thin_isBox (ψ : Profile G) {δ : ℝ} (h : 0 < δ) : ∀ᶠ β in thin G, ∀ x : P, IsBox ψ ((ψ.lower δ).about x) (β.about x) := by
  filter_upwards [ψ.star.thin_margin h, thin_about (P := P)] with β m f x
  rw [← isBox_star, ← star_star (ψ.lower δ)]
  exact m.isBox x (f · x)

theorem eventually_disjoint (ψ : Profile G) (E : Divisor G P) : ∀ᶠ x in far G P, Disjoint (ψ.about x) E := by
  obtain ⟨K, F, c, f, h⟩ := E.eventually_zero
  refine ⟨(tsupport ψ)⁻¹ * K, F, ψ.hasCompactSupport.isCompact.inv.mul c, f, fun x m => ?_⟩
  obtain ⟨y, a, b⟩ : ∃ y, ψ.about x y ≠ 0 ∧ E y ≠ 0 := by simpa [disjoint_def] using m
  obtain ⟨u, p, rfl⟩ := about_pos.1 (apply_pos.2 a)
  obtain ⟨v, hv, z, hz, (e : v • z = _)⟩ := h b
  exact ⟨u⁻¹ * v, Set.mul_mem_mul (by simpa using subset_tsupport ψ p.ne') hv, z, hz, by simp [mul_smul, e]⟩

theorem exists_disjoint_cells (ψ : Profile G) {p : P → Prop} (h : ∃ᶠ x in far G P, p x) :
    ∃ x : ℕ → P, (∀ n, p (x n)) ∧ Pairwise fun m n => Disjoint (ψ.about (x m)) (ψ.about (x n)) := by
  obtain ⟨x, a, b⟩ := exists_seq_of_forall_finset_exists p (fun x y => Disjoint (ψ.about y) (ψ.about x)) fun s _ =>
    (h.and_eventually (s.eventually_all.2 fun x _ => eventually_disjoint ψ _)).exists
  exact ⟨x, a, fun m n h => h.lt_or_gt.elim (fun l => (b m n l).symm) (b n m)⟩

end Divisor

theorem thin_mass_pos : ∀ᶠ α in thin G, 0 < α.mass := thin_ne_zero.mono fun _ => Divisor.mass_pos.2

theorem thin_le_profile {ψ : Profile G} (h : 0 < ψ 1) : ∀ᶠ α in thin G, α ≤ ψ := by
  refine eventually_thin.2 ⟨_, ψ.continuous.continuousAt (le_mem_nhds (half_lt_self h)), _, half_pos h, fun α _ s b g => ?_⟩
  by_cases z : α g = 0
  exacts [z.le.trans (ψ.nonneg g), (b g).trans (s z)]

theorem tendsto_mass_thin : Tendsto Divisor.mass (thin G) (𝓝 0) := by
  obtain ⟨ψ, a, -⟩ := exists_profile_nhds (G := G) univ_mem
  exact Divisor.tendsto_mass_of_uniform (thin_le_profile (one_pos.trans_eq a.self_of_nhds.symm)) fun _ => thin_le

theorem exists_thin_mass {s : Set (Profile G)} (h : s ∈ thin G) : ∀ᶠ m in 𝓝[>] 0, ∃ α ∈ s, α.mass = m := by
  obtain ⟨V, n, δ, d, h⟩ := eventually_thin.1 h
  obtain ⟨α, p, a, b⟩ := (thin_mass_pos.and ((thin_support n).and (thin_le d))).exists
  filter_upwards [Ioc_mem_nhdsGT p] with m ⟨q, l⟩
  have e : ((m / α.mass) • α).mass = m := by rw [Divisor.mass_smul, max_eq_left (by positivity)]; field_simp
  exact ⟨_, h _ (Divisor.mass_pos.1 (q.trans_eq e.symm)) (fun g z => a (subset_tsupport α (right_ne_zero_of_mul z)))
    fun g => (mul_le_of_le_one_left (α.nonneg g) (max_le ((div_le_one p).2 l) zero_le_one)).trans (b g), e⟩

variable (G) in
theorem exists_profile_mass {m : ℝ} (h : 0 ≤ m) : ∃ ψ : Profile G, ψ.mass = m := by
  obtain ⟨α, p⟩ := (thin_mass_pos (G := G)).exists
  exact ⟨(m / α.mass) • α, by rw [Divisor.mass_smul, max_eq_left (by positivity)]; field_simp⟩

theorem exists_compact_of_far {s : Set P} (h : s ∈ far G P) (x : P) : ∃ K : Set G, IsCompact K ∧ orbit G x \ s ⊆ (· • x) '' K := by
  obtain ⟨K, F, c, f, h⟩ := h
  refine ⟨K * invFun (· • x : G → P) '' F, c.mul (f.image _).isCompact, ?_⟩
  rintro _ ⟨⟨g, rfl⟩, m⟩
  obtain ⟨u, hu, y, hy, (e : u • y = g • x)⟩ := h m
  have : invFun (· • x : G → P) y • x = y := invFun_eq (f := (· • x : G → P)) ⟨u⁻¹ * g, by simp [mul_smul, ← e]⟩
  exact ⟨_, Set.mul_mem_mul hu ⟨y, hy, rfl⟩, by simp only [mul_smul, this, e]⟩

variable [Points G P]

instance : (far G P).NeBot := (Points.nonempty G (P := P)).elim fun x => frequently_true_iff_neBot _ |>.1 ((Points.unbounded x).mono fun _ _ => trivial)

variable (G) in
theorem exists_tendsto_far (x : P) : ∃ g : ℕ → G, Tendsto (fun n => g n • x) atTop (far G P) := by
  let K := CompactExhaustion.choice G
  have (n : ℕ) : ∃ g : G, g • x ∉ K n • ({x} : Set P) := by
    obtain ⟨_, ⟨g, rfl⟩, h⟩ := ((Points.unbounded (G := G) x).and_eventually
      (mem_far.2 ⟨K n, {x}, K.isCompact n, by simp, (compl_compl _).le⟩)).exists
    exact ⟨g, h⟩
  choose g h using this
  refine ⟨g, fun s m => ?_⟩
  obtain ⟨L, c, l⟩ := exists_compact_of_far m x
  obtain ⟨n, k⟩ := K.exists_superset_of_isCompact c
  refine mem_atTop_sets.2 ⟨n, fun i r => by_contra fun z => h i ?_⟩
  obtain ⟨u, hu, e⟩ := l ⟨mem_orbit x (g i), z⟩
  exact ⟨u, K.subset r (k hu), x, rfl, e⟩

theorem Divisor.exists_disjoint (E : Divisor G P) (x : P) {m : ℝ} (h : 0 ≤ m) : ∃ ψ : Profile G, ψ.mass = m ∧ Disjoint (ψ.about x) E := by
  obtain ⟨ψ, e⟩ := exists_profile_mass G h
  obtain ⟨_, ⟨g, rfl⟩, d⟩ := ((Points.unbounded x).and_eventually (eventually_disjoint ψ E)).exists
  exact ⟨ψ.about g, by simpa, by rwa [about_about]⟩

end Maass
