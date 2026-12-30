import Gln.GaussianModel.Varieties.CycleClasses.CycleClass

set_option backward.isDefEq.respectTransparency false

noncomputable section

namespace GaussianVarieties.Germs
open Filter Topology GaussianCohomology GaussianFoundations.Laurent RamanujanBound RamanujanBound.Variety Function GaussianVarieties.Class TensorProduct

variable {F R α : Type} [OpField F] [Algebra Qbar F] [OpField R] [Algebra Qbar R] {S T : Blocks} [Fintype α] {X Y : Variety Qbar} [e : Embedded X S] [e' : Embedded Y T]
  {γ : Germs F R} {W : Problem T F α}

variable (γ W) in
theorem tendsto_images {J β : Type} [Fintype J] [Fintype β] {f} {b : J → S.ι → ℝ} (t : Problem.Tame f b) (φ : _ → S.Mark × (β → F)) :
    Tendsto (fun s => γ.limit f (φ '' W.part s)) atTop (𝓝 (γ.limit f (φ '' W))) :=
  γ.tendsto_limit_of_subset t (fun _ => Set.image_mono (W.part_subset _)) <| Set.forall_mem_image.2 fun c m =>
    (eventually_finset_mem_atTop (⟨c, m⟩ : W)).mono fun _ h => ⟨c, ⟨_, h, rfl⟩, rfl⟩

theorem defect_along (g : GaussianFoundations.Site ↪ GaussianFoundations.Site) (a) : γ.defect (W.map (copyAlong g)) a = γ.defect W a := by
  have key {κ : Type} [Finite κ] (m : κ → T.Mark) (x : κ → α → R) (u d) :
      Problem.homology (.range fun k => (m k, fun a => copyAlong g (x k a))) u d = Problem.homology (.range fun k => (m k, x k)) u d := by
    obtain ⟨c, h⟩ := Marked.exists_conj_copy g (uncurry x)
    choose ι r using fun x : κ → α → R => realises_rep (T.var Qbar) u (Set.finite_range fun k => (m k, x k))
    have k (x y : κ → α → R) (c : R) (h : ∀ k a, c * y k a = x k a * c) := (r x).exists_hom (r y) ((LinearMap.mulRight R (c ⊗ₜ 1)).compLeft α)
      (fun _ _ _ => by simp [mul_assoc]) fun _ v l => ⟨fun k _ => Blocks.mul_mem_baseChange _ (l.1 k trivial), (mem_sols u).2 <| Set.forall_mem_range.2 fun k => by
        simpa [Finset.sum_mul, mul_assoc, h] using Blocks.mul_mem_baseChange c ((mem_sols u).1 l.2 _ ⟨k, rfl⟩)⟩
    obtain ⟨p, hp⟩ := k _ x c fun k a => h (k, a)
    obtain ⟨q, hq⟩ := k x _ _ fun k a => SemiconjBy.units_inv_symm_left (h (k, a))
    rw [← defect_rep (X := T.var Qbar) u (Set.finite_range _), ← defect_rep (X := T.var Qbar) u (Set.finite_range _)]
    exact defect_congr _ p (bijective_iff_has_inverse.2 ⟨q.hom,
      fun v => (r _).inj ((hq _).trans ((congrArg _ (hp v)).trans (funext <| by simp [mul_assoc, ← Algebra.TensorProduct.one_def]))),
      fun v => (r _).inj ((hp _).trans ((congrArg _ (hq v)).trans (funext <| by simp [mul_assoc, ← Algebra.TensorProduct.one_def])))⟩) _
  refine tendsto_nhds_unique (γ.tendsto_images W (Problem.tame_homology a) _) ((γ.tendsto_defect_part W a).congr fun s => ?_)
  rw [Problem.part, Set.image_eq_range Subtype.val, ← Set.range_comp]
  exact tendsto_nhds_unique (γ.tendsto_defect (fun c : s => c.1.1.1) (·.1.1.2) _ (fun _ _ => γ.mk_lift _) a)
    ((γ.tendsto_defect (fun c : s => c.1.1.1) _ _ (fun c a => HasGerm.copy (γ.mk_lift (c.1.1.2 a)) g) a).congr fun i => congrArg (· / _) (key ..))

theorem exists_isMap (σ : S.Iso T) : ∃ (f : Map X Y) (_ : f.Linear), σ.IsMap f := by
  obtain @⟨ι, _, _, factor, moving⟩ := S
  obtain ⟨i : ι ≃ T.ι, h, _⟩ := σ
  obtain rfl : (T.factor <| i ·) = factor := funext h
  let s : ∀ k, X.System (T.factor k).Var := i.piCongrLeft _ e.system
  have k (j) : s (i j) = e.system j := Equiv.piCongrLeft_apply_apply ..
  exact ⟨e'.lift s (i.surjective.forall.2 fun j => k j ▸ e.aeval_system j), inferInstance,
    fun v => (e'.lift_reduce ..).trans ((MvPolynomial.aeval_X ..).trans congr($(k v.1).val v.2)), fun g => by
      rw [e'.lift_degree, ← i.sum_comp, ← Finset.univ_sum_single (g ∘ _), map_sum]
      exact Finset.sum_congr rfl fun j _ => by rw [k]; exact (map_zsmul e.degree ..).symm.trans (congrArg _ (by simp [← Pi.single_smul]))⟩

theorem dim_reindex (σ : S.Iso T) (a) : γ.dim (W.reindex σ) (a ∘ σ.equiv) = γ.dim W a := by
  obtain ⟨f, _, m⟩ := exists_isMap (X := S.var Qbar) (Y := T.var Qbar) σ
  have : Tendsto (fun s => γ.dim ((W.part s).reindex σ) (a ∘ σ.equiv)) atTop (𝓝 (γ.dim (W.reindex σ) (a ∘ σ.equiv))) :=
    γ.tendsto_images W (Problem.tame_size (a ∘ σ.equiv)) (Prod.map σ.mark id)
  refine tendsto_nhds_unique this ((γ.tendsto_dim_part W a).congr fun s => ?_)
  refine tendsto_nhds_unique (γ.tendsto_dim_lift (W.part_finite s) a)
    ((γ.tendsto_dim_lift (W := (W.part s).reindex σ) ((W.part_finite s).image _) (a ∘ σ.equiv)).congr fun i => ?_)
  refine congrArg₂ (· / ·) ?_ (volAt_eq σ (γ.n i)).symm
  obtain ⟨_, r⟩ := realises_rep (S.var Qbar) (S.units (γ.n i)) (W := ((W.part s).map (γ.lift · i)).reindex σ) (((W.part_finite s).image _).image _)
  refine Eq.trans ?_ ((r.push m).choose_spec.dim _)
  rw [dim_push, m.deg, r.dim]
  exact congrArg₂ (fun P d => rdim R (Problem.sol P _ d)) (Set.image_comm fun _ => rfl) (funext fun _ => by simp only [comp_apply, units_equiv])

theorem defect_reindex (σ : S.Iso T) {a₀ : ℝ} (h : ∀ a : T.ι → ℝ, (∀ k, a₀ ≤ a k) → γ.defect W a = 0) :
    ∀ a : S.ι → ℝ, (∀ k, a₀ + (T.width + 1) ≤ a k) → γ.defect (W.reindex σ) a = 0 := by
  obtain ⟨f, _, m⟩ := exists_isMap (X := S.var Qbar) (Y := T.var Qbar) σ
  refine σ.equiv.injective.surjective_comp_right.forall.2 fun a l => le_antisymm ?_ γ.defect_nonneg
  let J := Finset.Icc (-(T.width + 1) : ℤ) (T.width + 1 + (S.width + 1))
  let C := Jets.loss (Fin (T.width + 1)) 1 * (2 * 2 ^ Fintype.card (Fin (S.width + 1)))
  refine (le_of_tendsto_of_tendsto' (γ.tendsto_images W (Problem.tame_homology _) _) ((tendsto_finsetSum J fun j _ => γ.tendsto_defect_part W (a · + j)).const_mul C) fun s =>
    le_of_tendsto_of_tendsto' (γ.tendsto_lift (Problem.tame_homology _) ((W.part_finite s).image _))
      ((tendsto_finsetSum J fun j _ => γ.tendsto_lift (Problem.tame_homology _) (W.part_finite s)).const_mul C) fun i => ?_).trans_eq
    (mul_eq_zero_of_right _ (Finset.sum_eq_zero fun j k => h _ (σ.equiv.surjective.forall.2 fun i => by
      linarith [show (a₀ + (T.width + 1) : ℝ) ≤ a (σ.equiv i) from l i, show (-(T.width + 1) : ℝ) ≤ j from mod_cast (Finset.mem_Icc.1 k).1])))
  have fin : ((W.part s).map (γ.lift · i)).Finite := (W.part_finite s).image _
  obtain ⟨u, b⟩ := ((realises_rep (S.var Qbar) (S.units (γ.n i)) (fin.image _)).choose_spec.push m).choose_spec.exists_bijective (realises_rep _ _ fin).choose_spec fun _ => rfl
  rw [← Finset.sum_div, ← mul_div_assoc, show T.vol _ = _ from volAt_eq σ _, mul_assoc, mul_assoc,
    show Problem.map _ (_ '' W.part s) = ((W.part s).map (γ.lift · i)).reindex σ from Set.image_comm fun _ => rfl]
  refine div_le_div_of_nonneg_right ((defect_rep (X := S.var Qbar) _ (fin.image _) _).ge.trans (defect_le_of_subset _ _ (((T.embedded Qbar).axes (T.units (γ.n i))).along f)
    (fun k => ?_) fun q c U => le_of_eq_of_le ?_ (Finset.single_le_sum (a := q + U.card) (fun _ _ => Problem.homology_nonneg) ?_))) (γ.vol_pos S i).le
  · obtain ⟨t, h⟩ := S.axis_surjective fun i => (T.axis k (σ.equiv i)).cast (by rw [σ.factor])
    refine ⟨t, show (S.embedded Qbar).reduce _ = f.ring ((T.embedded Qbar).reduce _) from ?_⟩
    simp only [Blocks.axes, map_prod, map_pow, ← m.ring, ← σ.equiv.prod_comp, h, units_equiv]; rfl
  · rw [← defect_rep (X := T.var Qbar) _ fin, ← defect_congr _ u b, defect_push, m.deg]
    refine congrArg _ ?_
    erw [Finset.sum_const (b := (S.embedded Qbar).unit _), show (((T.embedded Qbar).axes (T.units (γ.n i))).along f).deg = _ from deg_unit m (γ.n i)]
    refine funext fun k => show ⌈a (σ.equiv k) * (S.units (γ.n i) k : ℕ)⌉ + q * (S.units (γ.n i) k : ℕ) + U.card * (S.units (γ.n i) k : ℕ) =
      ⌈(a (σ.equiv k) + (q + U.card : ℤ)) * (T.units (γ.n i) (σ.equiv k) : ℕ)⌉ from ?_
    rw [← Int.ceil_add_intCast, ← Int.ceil_add_intCast, units_equiv]
    exact congrArg Int.ceil (by push_cast; ring)
  · have := U.card_le_univ; simp [J] at c this ⊢; grind

theorem IsCycle.reindex (h : γ.IsCycle W) (σ : S.Iso T) : γ.IsCycle (W.reindex σ) := eventually_atTop.2 ⟨_, defect_reindex σ h.exists_nat.choose_spec⟩

theorem RegularFrom.reindex {a₀} (h : γ.RegularFrom a₀ W) (σ : S.Iso T) : γ.RegularFrom (a₀ + (T.width + 1)) (W.reindex σ) :=
  ⟨h.countable.image _, mod_cast defect_reindex σ h.defect⟩

theorem IsCycle.cl_reindex [IsHard (lin R)] [AlgClosed R] (h : γ.IsCycle W) {σ : S.Iso T} {f : Map X Y} [f.Linear] [f.Moderate] (m : σ.IsMap f) :
    γ.cl X (W.reindex σ) = Λ.pull f (γ.cl Y W) := by
  obtain ⟨V, s, c, d⟩ := γ.exists_countable W
  obtain ⟨k, eq⟩ := h.subset (X := Y) s d
  rw [eq, ((h.reindex σ).subset (V := V.reindex σ) (Set.image_mono s) (σ.equiv.injective.surjective_comp_right.forall.2 fun a p => by
    rw [dim_reindex, dim_reindex, d a (σ.equiv.surjective.forall.2 p)])).2]
  obtain ⟨a, P, p⟩ := k.exists_follows Y c
  obtain ⟨a₀, z⟩ := (k.reindex σ).exists_nat
  have q : Follows (X := X) γ (a ⊔ a₀) (V.reindex σ) fun i => (P i).reindex σ := by
    refine ⟨fun i => (p.finite i).image _, Set.forall_mem_image.2 fun c m => (p.mem c m).imp fun _ => .imp_right (·.mono fun _ m => ⟨_, m, rfl⟩), fun j l => ?_,
      fun j l => z _ fun _ => mod_cast by omega⟩
    erw [dim_reindex σ fun _ => j]
    refine (p.tendsto j (by omega)).congr fun i => congrArg₂ _ ?_ (volAt_eq σ _)
    obtain ⟨u, b⟩ := (realises_rep Y _ (p.finite i)).choose_spec.exists_bijective ((realises_rep X (S.units (γ.n i)) ((p.finite i).image _)).choose_spec.push m).choose_spec fun _ => rfl
    exact (dim_congr (Rep.isoOfBijective u b) _).trans ((dim_push ..).trans (congrArg _ ((map_zsmul ..).trans (congrArg _ (deg_unit m _)))))
  obtain ⟨g, _, a, b⟩ := exists_inverse_map m
  rw [(p.hasClass k).unique (eventually_atTop.2 ⟨_, fun _ => (Has.rename m p.finite (q.hasClass (k.reindex σ)).exists.choose_spec).mono⟩)]
  exact (Λ.lim _).unique (((Λ.lim _).push f).pull f) fun _ => by rw [ClassSpace.push_eq_pull a b]; simp [b, volAt_eq σ]

end GaussianVarieties.Germs
