import Gln.GaussianModel.Varieties.CycleClasses.CycleClass
import Gln.GaussianModel.Varieties.CycleClasses.Countable
import Gln.GaussianModel.Varieties.CycleClasses.Ideal
import Gln.GaussianModel.Varieties.CycleClasses.BoundedFamilies
import Gln.GaussianModel.Varieties.Tate.DefectContinuity
import Gln.GaussianModel.Varieties.Transfer.Main
import Gln.GaussianModel.Varieties.MarkedSpace.RationalSections

namespace GaussianVarieties.Germs
open Filter Topology GaussianCohomology GaussianFoundations.Laurent RamanujanBound RamanujanBound.Variety GaussianVarieties.Class

variable {F F' R α : Type} [OpField F] [Algebra Qbar F] [OpField F'] [Algebra Qbar F'] [OpField R] [Algebra Qbar R] {X : Variety Qbar} {S : Blocks} [e : Embedded X S]
  {γ : Germs F R} [Fintype α] {V W : Problem S F α}

theorem _root_.GaussianVarieties.Problem.tendsto_image {F F' α : Type} {W : Problem S F α} (f : _ → S.Mark × (α → F')) (μ : Problem S F' α → ℝ) {l}
    (h : Tendsto (fun s => μ (Problem.part (f '' W) s)) atTop l) : Tendsto (fun s => μ (f '' W.part s)) atTop l := by
  classical
  exact (h.comp (tendsto_finset_image_atTop_atTop (Function.surjInv_eq Set.imageFactorization_surjective))).congr fun _ => by
    simp [Problem.part, Set.image_image, Set.imageFactorization]

theorem defect_of_subset (l : V ⊆ W) (d : ∀ a, (∀ k, 0 < a k) → γ.dim V a = γ.dim W a) {a} (p : ∀ k, 0 < a k) : γ.defect V a = γ.defect W a := by
  simpa [fun n : ℕ => d (a · + n) fun k => add_pos_of_pos_of_nonneg (p k) n.cast_nonneg, sub_eq_zero] using γ.abs_defect_sub (a := a) l

theorem eventually_pos : ∀ᶠ a : S.ι → ℝ in atTop, ∀ k, 0 < a k := (eventually_ge_atTop 1).mono fun _ l k => one_pos.trans_le (l k)

theorem IsTest.limit_of_subset {μ grid C} (t : γ.IsTest (S := S) μ grid C) (l : V ⊆ W) (d : ∀ a, (∀ k, 0 < a k) → γ.dim V a = γ.dim W a)
    (h : ∀ a ∈ grid, γ.defect W a = 0 ∧ ∀ k, 0 < a k) : limUnder atTop (fun s => μ (V.part s)) = limUnder atTop fun s => μ (W.part s) := by
  classical
  have z (a m) := (defect_of_subset l d (h a m).2).trans (h a m).1
  have := Tate.test_sub t (t.tendsto z) (t.tendsto (h · · |>.1)) (fun a m => ⟨z a m, (h a m).1⟩) isUnit_one
  rw [Finset.sum_eq_zero fun a m => by simp [Problem.comap, Prod.map, Set.union_eq_right.2 l, d a (h a m).2, two_mul]] at this
  simpa [sub_eq_zero] using this

variable [IsHard (lin R)] [AlgClosed R]

variable (X) in
theorem IsCycle.of_subset (h : γ.IsCycle W) (l : V ⊆ W) (d : ∀ a, (∀ k, 0 < a k) → γ.dim V a = γ.dim W a) : γ.IsCycle V ∧ γ.cl X V = γ.cl X W := by
  obtain ⟨a, h⟩ := eventually_atTop.1 (h.and eventually_pos)
  have z (b m) := (defect_of_subset l d (h b m).2).trans (h b m).1
  refine ⟨eventually_atTop.2 ⟨a, z⟩, Module.eval_apply_injective ℝ (LinearMap.ext fun ℓ => ?_)⟩
  obtain ⟨μ, grid, C, t, g, k⟩ := γ.exists_test ℓ a
  exact (k α V z).limUnder_eq.symm.trans ((t.limit_of_subset l d fun b m => h b (g b m)).trans (k α W (h · · |>.1)).limUnder_eq)

variable (X) in
theorem IsCycle.cl_copy (h : γ.IsCycle W) (g : GaussianFoundations.Site ↪ GaussianFoundations.Site) : γ.IsCycle (W.map (copyAlong g)) ∧ γ.cl X (W.map (copyAlong g)) = γ.cl X W := by
  classical
  obtain ⟨b, d⟩ := (Blocks.eventually_divides (S := S)).exists
  have fin (s : Finset W) (a : S.ι → ℝ) (l : ∀ k, b < a k) :
      γ.dim ((W.part s).map (copyAlong g)) a = γ.dim (W.part s) a ∧ γ.defect ((W.part s).map (copyAlong g)) a = γ.defect (W.part s) a := by
    obtain ⟨_, c, o⟩ := exists_lies fun c : s => c.1.1.2
    obtain ⟨p, k⟩ := GaussianFoundations.Site.exists_extend c g.injective.injOn
    have (c : s) (i) : copyAlong g (c.1.1.2 i) = p • c.1.1.2 i := copyAlong_eq (o.of fun _ e => congr($e c i)) k
    simp only [Problem.part, Set.image_eq_range Subtype.val, Problem.map_range, this, Transfer.defect_eq d l, Transfer.expected]
    exact ⟨Transfer.dim_copy γ _ p _, congr(2 * $(.trans (by congr! 4; exact funext fun _ => (Transfer.map_cycleCoefs (MulSemiringAction.toRingHom _ F p) ..).symm)
      (Transfer.dim_copy γ _ p _)) -
      ∑ _, $(Transfer.dim_copy γ _ p _))⟩
  obtain ⟨a, h⟩ := eventually_atTop.1 (h.and ((eventually_ge_atTop fun _ => (b : ℝ) + 1).mono fun _ l k => (lt_add_one _).trans_le (l k)))
  have z (c) (l : a ≤ c) : γ.defect (W.map (copyAlong g)) c = 0 := tendsto_nhds_unique (Problem.tendsto_image _ (γ.defect · c) (γ.tendsto_defect_part _ c))
    ((h c l).1 ▸ (γ.tendsto_defect_part W c).congr fun s => (fin s c (h c l).2).2.symm)
  refine ⟨eventually_atTop.2 ⟨a, z⟩, Module.eval_apply_injective ℝ (LinearMap.ext fun ℓ => ?_)⟩
  obtain ⟨μ, grid, C, t, l, k⟩ := γ.exists_test ℓ a
  refine tendsto_nhds_unique (Problem.tendsto_image _ (μ (α := α)) (k α _ z)) ((k α W (h · · |>.1)).congr_dist (squeeze_zero (fun _ => dist_nonneg) (fun s => ?_)
    (g := fun s => C * ∑ c ∈ grid, 2 * γ.defect (W.part s) c) ?_))
  · obtain ⟨u, e⟩ := Marked.exists_conj_copy g fun p : s × α => p.1.1.1.2 p.2
    have o : μ ((W.part s).map (copyAlong g) ∪ .ker (.diagonal fun _ => u.1)) = 0 := by
      simpa [Tate.dim_ker γ u.isUnit] using t.bounded (W := (W.part s).map (copyAlong g) ∪ .ker (.diagonal fun _ => u.1)) (((W.part_finite _).image _).union (Set.finite_range _))
    have := t.additive (W := (W.part s).map (copyAlong g)) (.diagonal fun _ => u.1) ((W.part_finite s).image _) (W.part_finite s)
    rw [o, sub_zero, abs_sub_comm] at this
    refine this.trans_eq (congrArg _ (Finset.sum_congr rfl fun c m => ?_))
    have d (V : Problem S F α) : γ.defect (V ∪ .ker (.diagonal fun _ => u.1)) c = 0 := (γ.defect_le.trans (by simp [Tate.dim_ker γ u.isUnit])).antisymm γ.defect_nonneg
    have : γ.dim ((W.part s).map (copyAlong g) ∪ (W.part s).comap (.diagonal fun _ => u.1)) c = γ.dim ((W.part s).map (copyAlong g)) c := by
      simp only [Problem.part, Set.image_eq_range Subtype.val, Problem.map_range, Problem.comap, ← Set.range_comp]
      refine .trans ?_ (Tate.dim_multiples γ _ _ (θ := fun _ => u.1) fun _ => .inr rfl)
      congr 3; exact funext fun j => Prod.ext rfl (funext fun i => (Matrix.mulVec_diagonal ..).trans (e (j, i)))
    simp [gap, d, this, fin s c (h c (l c m)).2, Tate.dim_ker γ u.isUnit, two_mul]
  · convert (tendsto_finsetSum grid fun c _ => (γ.tendsto_defect_part W c).const_mul 2).const_mul C
    rw [Finset.sum_eq_zero fun c m => by rw [(h c (l c m)).1, mul_zero], mul_zero]

variable (X) in
theorem IsCycle.cl_map (h : γ.IsCycle W) {γ' : Germs F' R} (φ : γ.Hom γ') : γ'.cl X (W.map φ.emb) = Λ.cast γ γ' (γ.cl X W) := by
  wlog c : W.Countable generalizing W
  · obtain ⟨V, l, c, d⟩ := γ.exists_countable W
    rw [← (h.of_subset X l d).2, ← this (h.of_subset X l d).1 c]
    exact (((φ.isCycle_map W).2 h).of_subset (V := V.map φ.emb) X (Set.image_mono l) (by simpa using d)).2.symm
  obtain ⟨g, P, f⟩ := h.exists_follows X c
  have dim := φ.dim_map W; have defect := φ.defect_map W; have h' := (φ.isCycle_map W).2 h
  obtain ⟨U, n, pos, top, emb, const, k⟩ := γ'
  obtain ⟨φ, p, t, e, comm⟩ := φ
  obtain rfl : n = fun i => γ.n (p i) := funext e
  set γ' : Germs F' R := ⟨U, _, pos, top, emb, const, k⟩
  have f' : Follows (X := X) γ' g (W.map φ) (P ∘ p) := ⟨fun _ => f.finite _, Set.forall_mem_image.2 fun c m => have ⟨x, a, b⟩ := f.mem c m
    ⟨(x · ∘ p), fun j => ((comm _).trans (a j ▸ UltraPower.reindex_mk _)).symm, t.eventually b⟩,
    fun j l => (dim _).symm ▸ (f.tendsto j l).comp t, fun j l => (defect _).trans (f.defect j l)⟩
  obtain ⟨j, a, b⟩ := ((f.hasClass h).and (f'.hasClass h')).exists
  have cast (x : Λ X γ) : ray X γ' j * Λ.cast γ γ' x = Λ.cast γ γ' (ray X γ j * x) :=
    (limCl_ray (γ := γ') (c := x.lift ∘ p) (Tendsto.comp x.lim t) j).unique (Tendsto.comp (limCl_ray x.lim j) t) fun _ => rfl
  suffices ray X γ' j * γ'.cl X (W.map φ) = ray X γ' j * Λ.cast γ γ' (γ.cl X W) by simpa [ray_ray] using congr(ray X γ' (-j) * $this)
  rw [cast]
  refine Module.eval_apply_injective ℝ (LinearMap.ext fun L => ?_)
  have C := computes_coord (L ∘ₗ (Λ.cast γ γ').toLinearMap)
  let q (c : Case R X) : Case R X := { c with stage := p c.stage }
  refine tendsto_nhds_unique (b.tendsto (L := L) (μ := coord (L ∘ₗ (Λ.cast γ γ').toLinearMap) ∘ p)
    ⟨⟨fun o => C.gauge.bounded (o.along q), fun o b k r r' s => ?_⟩, fun E w x _ good _ l => ?_⟩) ((a.tendsto C).comp t)
  · exact (C.gauge.additive (o.along q) (b.along q) (fun _ _ l z => k (l.comp t) fun i => z (p i)) r r' s).imp id fun ⟨_, a, b⟩ => ⟨_, a, fun c => b (q c)⟩
  · exact ((L.continuous_of_finiteDimensional.tendsto _).comp l).congr fun i => ((coord_div ..).trans (by rw [ρ_eq (p i) _ (good i)]; rfl)).symm

section
variable {s : Set S.Mark} {I : ℕ → Ideal X.A} [∀ i, X.Homog (I i)] {x : Λ X γ}

noncomputable abbrev _root_.GaussianVarieties.Blocks.round (S : Blocks) (a : S.ι → ℝ) (j : S.ι) : ℝ := if S.moving j then a j else ⌈a j⌉

variable (γ X) in
theorem limCl_line (a : S.ι → ℝ) : γ.LimCl (fun i => ClassSpace.twist (e.degree fun j => ⌈a j * (S.units (γ.n i) j : ℕ)⌉) 1) (Λ.line X γ (S.round a)) := γ.limCl_twist fun j => by
  have := Transfer.degrees_ceil γ a j
  by_cases h : S.moving j <;> simp_all [Blocks.round, Blocks.units]

theorem tendsto_share_chi {a : S.ι → ℝ} (l : γ.LimCl (fun i => ClassSpace.ord R (X.O.sub (I i))) x) (g : ∀ i, (X.O.sub (I i)).Good (e.degree fun j => ⌈a j * (S.units (γ.n i) j : ℕ)⌉)) :
    Tendsto (fun i => share γ (I i) a i) γ.filter (𝓝 (Λ.chi (Λ.line X γ (S.round a) * x))) := ((γ.limCl_line X a).mul l).chi.congr fun i => by
  rw [ClassSpace.twist_mul, one_mul, ClassSpace.twist_ord, ClassSpace.chi_ord .of_finite, Mod.euler_twist, zero_add, (g i).euler]
  exact congrArg (fun n : ℕ => (n : ℝ) / _) (LinearEquiv.finrank_eq ⟨⟨⟨fun v => ⟨v.1.1, v.1.2, v.2⟩, fun _ _ => rfl⟩, fun _ _ => rfl⟩,
    fun v => ⟨⟨v.1, v.2.1⟩, v.2.2⟩, fun _ => rfl, fun _ => rfl⟩)

theorem _root_.GaussianVarieties.Class.CutsOut.cl_eq (h : CutsOut γ s I) (lim : γ.LimCl (fun i => ClassSpace.ord R (X.O.sub (I i))) x) : γ.cl (α := Unit) X ((·, 1) '' s) = x := by
  obtain ⟨V, l, c, d⟩ := γ.exists_countable (α := Unit) ((·, 1) '' s)
  rw [← (h.isCycle.of_subset X l d).2]
  obtain ⟨t, le, rfl⟩ := Set.subset_image_iff.1 l
  have k : CutsOut γ t I := ⟨fun m k => h.sub m (le k), (h.tendsto.and eventually_pos).mono fun a h => (d a h.2).symm ▸ h.1, h.good⟩
  obtain ⟨P, f⟩ := k.exists_follows (Set.countable_of_injective_of_countable_image (Prod.mk_left_injective _).injOn c)
  obtain ⟨g, ⟨⟨f, fill⟩, a⟩, good⟩ := ((f.and (f.exists.choose_spec.1.hasClass k.isCycle)).and (tendsto_const_atTop.eventually_forall_ge_atTop h.good)).exists
  let E : Family X R ℕ := ⟨fun i => (X.O.sub (I i)).times R R⟩
  have b : Has (E.twist (axesAt X γ id) g) 1 (ray X γ g * x) := has_of_good (by simp)
    (fun i j p => Mod.good_twist.2 (by rw [← add_smul]; exact (zsmul_unit (X := X) ..).symm ▸ Rep.Present.good (good (fun _ => (j + g : ℤ)) (fun _ => by simpa) i) R))
    (fun j p => ⟨_, f.small (j + g) (by omega), fun i => by
      beta_reduce; rw [Pi.one_apply, one_mul, (fill.choose_spec.1 i).dim, add_smul]; exact (dim_twist ..).trans_le (le_add_of_nonneg_right (Class.dim_nonneg ..))⟩)
    ((limCl_ray lim g).congr fun i => by simp [ClassSpace.ord, ClassSpace.twist_cl, E])
  suffices ray X γ g * γ.cl (α := Unit) X ((·, 1) '' t) = ray X γ g * x by simpa [ray_ray] using congr(ray X γ (-g) * $this)
  refine Module.eval_apply_injective ℝ (LinearMap.ext fun L => sub_eq_zero.1 ?_)
  have C := computes_coord L
  exact tendsto_nhds_unique ((a.tendsto C).sub (b.tendsto C)) ((nul_abs_iff_tendsto.1 (C.gauge.sub absorbs fill f.regular f.small)).congr (by simp [sub_div, E]))

end

variable (γ X) in
theorem cutsOut_empty : CutsOut (X := X) γ ∅ fun _ => ⊤ := ⟨by simp, .of_forall fun a => (tendsto_share X γ Set.finite_empty a).congr fun _ => by rw [meet, iInf_emptyset], by
  obtain ⟨b, h⟩ := (Jets.eventually_goodFrom X (X.O.sub ⊤)).exists
  filter_upwards [eventually_ge_atTop fun _ => (b : ℝ)] with a l i
  have (j : S.ι) : (b * S.units (γ.n i) j : ℕ) ≤ ⌈a j * (S.units (γ.n i) j : ℕ)⌉ := (Int.cast_le (R := ℝ)).1 (by grw [← Int.le_ceil, ← l j]; simp [-Blocks.cast_units])
  convert h _ (S.units_pos (γ.pos i)) fun j => (⌈a j * (S.units (γ.n i) j : ℕ)⌉ - (b * S.units (γ.n i) j : ℕ)).toNat
  exact e.degree.symm.injective (funext fun j => by have := this j; simp [Embedded.unit, -Blocks.cast_units] at this ⊢; omega)⟩

variable (γ X) in
theorem limCl_top : γ.LimCl (fun _ => ClassSpace.ord R (X.O.sub (⊤ : Ideal X.A))) 1 :=
  LimCl.one.congr fun _ => ((ClassSpace.isAdditive_ord R).of_bijective (.of_finite (by simp)) (X.O.incl ⊤) Submodule.topEquiv.bijective).symm

end GaussianVarieties.Germs
