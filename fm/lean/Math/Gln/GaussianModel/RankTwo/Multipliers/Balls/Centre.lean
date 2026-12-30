import Gln.GaussianModel.RankTwo.Multipliers.Balls.Defs
import Gln.GaussianModel.RankTwo.Multipliers.Balls.Local.Basic

noncomputable section
namespace RankTwoForms
open GaussianFoundations GaussianFoundations.Galois Maass Lin.Sub Filter Topology Surf SubsystemClass

variable {K K' L M : Ground} {N A : (Fun K.k).Sub Unit} {X Y : Sys (Fun K.k)}

namespace Balls

theorem map_const (f : SitedFieldEmbedding K.k L.k) {ι : Type} [Finite ι] (C : K.k.Sub ι) : Fun.map f (Fun.const _ C) = Fun.const _ (f C) := by simp

theorem map_comp (g : SitedFieldEmbedding L.k M.k) {k : Lin} [Tensor k] (f : SitedFieldEmbedding k L.k) : Fun.map (g.comp f) = (Fun.map g).comp (Fun.map f) := SitedFieldEmbedding.ext fun _ _ Y => by
  obtain ⟨Y, _, rfl⟩ := exists_ultralimit_eq Y
  simp

theorem sysMap_comp {Ω Ω' Ω'' : Lin} [Tensor Ω] [Tensor Ω'] [Tensor Ω''] (τ : SitedFieldEmbedding Ω' Ω'') (σ : SitedFieldEmbedding Ω Ω') (X) : (τ.comp σ).sysMap X = τ.sysMap (σ.sysMap X) := by
  obtain ⟨N, A, rfl⟩ := X.exists_rep; simp

theorem over_map (f : K.Hom L) (x : X.Over K.S.V.const K.S.V.field) : ((Fun.map f.emb).sysMap X).Over L.S.V.const L.S.V.field := by
  simpa using f.change.overSub (over_full.2 x)

theorem cls_map (f : K.Hom L) (x : K.S.Fixed X) : L.S.cls ((Fun.map f.emb).sysMap X) = f.cl (K.S.cls X) := sysMap_eq f.emb X ▸ (f.change.cl_cls x).symm

theorem fixed_map (f : K.Hom L) (x : K.S.Fixed X) : L.S.Fixed ((Fun.map f.emb).sysMap X) := sysMap_eq f.emb X ▸ f.change.fixed x

theorem subsystemClassMk_comp (g : L.Hom M) (f : K.Hom L) (X) : (g.comp f).subsystemClassMap X = g.subsystemClassMap (f.subsystemClassMap X) := by
  simp only [Ground.Hom.subsystemClassMap, Ground.Hom.comp_emb, map_comp, SitedFieldEmbedding.subsystemMap_comp]

end Balls

namespace Centre
variable (z : Centre K L)

theorem vanishing_sys (n : K.S.V.field N) (a : K.S.V.field A) :
    z.vanishing (sys N A) = subsystemClassMk (Fun.const _ (z.value (N ⊓ A))) (Fun.map z.emb N) (Fun.map z.emb A) := by
  obtain ⟨g, p, q⟩ := Sys.exists_perm N A
  rw [vanishing, p, q, ← Hom.map_inf, z.value.map_perm g (Class.inf _ n a)]
  simp only [SitedFieldEmbedding.map_perm, subsystemClassMk_perm]

theorem const_value (n : K.S.V.const N) : Fun.const _ (z.value N) = Fun.map z.emb N := by
  obtain ⟨N, -, rfl⟩ := K.S.const_eq ▸ n
  exact (congrArg _ (z.value_const N)).trans (Balls.map_const ..).symm

@[simp] theorem whole_vanishing (X) : (z.vanishing X).whole = (Fun.map z.emb).sysMap X := by rw [vanishing, whole_subsystemClassMk, ← SitedFieldEmbedding.sysMap_sys, Sys.sys_source]

theorem over_vanishing (x : X.Over K.S.V.const K.S.V.field) : (z.vanishing X).Over L.S.V.const L.S.V.field := by
  refine over_subsystemClassMk.2 ⟨L.S.const_eq ▸ SitedFieldEmbedding.range_self _ _, ?_, Sys.over_sys.1 (Balls.over_map z.toHom x)⟩
  rw [← z.const_value x.source]
  exact (Fun.const _).mono (z.value.mono (Class.inf _ (K.S.V.le x.source) x.kernel) (K.S.V.le x.source) inf_le_left)

theorem fixed_vanishing (x : K.S.Fixed X) : L.S.FixedSub (z.vanishing X) := ⟨z.over_vanishing x.isOver, by rw [whole_vanishing]; exact Balls.fixed_map _ x⟩

theorem vanishing_mul (x : X.Over K.S.V.const K.S.V.field) (y : Y.Over K.S.V.const K.S.V.field) : z.vanishing (X * Y) = z.vanishing X + z.vanishing Y := by
  obtain ⟨N, A, N', A', S, -, n, a, n', a', rfl, rfl⟩ := X.exists_pair Y
  obtain ⟨c, f, -⟩ := Sys.over_sys.1 x
  obtain ⟨c', f', -⟩ := Sys.over_sys.1 y
  have d := K.S.V.le c; have d' := K.S.V.le c'
  have i := Class.inf _ d f; have i' := Class.inf _ d' f'
  rw [sys_mul n a n' a', z.vanishing_sys d f, z.vanishing_sys d' f', z.vanishing_sys (Class.inf _ d d') (Class.sup _ f f'), kernel_inf_sup n a n' a',
    z.value.map_sup (Class.inf _ i d') (Class.inf _ d i'), z.value.map_inf i d', z.value.map_inf d i', subsystemClassMk_add (S := S)]
  · simp only [Hom.map_sup, Hom.map_inf, z.const_value c, z.const_value c']
  all_goals apply SitedFieldEmbedding.on
  exacts [z.value.toPPoint.on i (Class.inf _ n a), n, a, z.value.toPPoint.on i' (Class.inf _ n' a'), n', a']

theorem vanishing_push (f : L.Hom M) (X) : (z.push f).vanishing X = f.subsystemClassMap (z.vanishing X) := by
  simp only [vanishing, SitedFieldEmbedding.subsystemMap_subsys, Balls.map_const, push, Ground.Hom.comp_emb, Balls.map_comp]; rfl

def restrict (z : Centre K' L) (f : K.Hom K') : Centre K L :=
  ⟨z.toHom.comp f, z.value.comp ((Fun.map f.emb).toPartialFieldEmb _) (by obtain ⟨⟨_, _, a, _⟩, rfl⟩ := f.change; exact @a),
    fun X => (congrArg (z.value ·) (Balls.map_const f.emb X)).trans (z.value_const _)⟩

theorem vanishing_restrict (z : Centre K' L) (f : K.Hom K') (x : X.Over K.S.V.const K.S.V.field) :
    (z.restrict f).vanishing X = z.vanishing ((Fun.map f.emb).sysMap X) := by
  obtain ⟨n, a, -⟩ := Sys.over_sys.1 (Balls.over_map f x)
  refine .trans ?_ (z.vanishing_sys (N := Fun.map f.emb X.source) (A := Fun.map f.emb X.kernel) (K'.S.V.le n) a).symm
  simp only [vanishing, ← Hom.map_inf, restrict, Ground.Hom.comp_emb, Balls.map_comp]; rfl

theorem exists_least (K : Ground) : ∃ (L : _) (z : Centre K L), ∀ (M : _) (w : Centre K M), ∃ f : L.Hom M, f.comp z.toHom = w.toHom ∧
    ∀ X : Sys (Fun K.k), X.Over K.S.V.const K.S.V.field → f.subsystemClassMap (z.vanishing X) = w.vanishing X := by
  have := SubField.Rich.isRich_lin (k := K.S.V.field) ⟨K.S.V.packings.mono K.S.V.le, K.S.V.swaps.mono K.S.V.le le_rfl⟩
  have c {ι : Type} [Finite ι] (X : K.k.Sub ι) : K.S.V.field (Fun.const _ X) := K.S.V.le (K.S.const_eq ▸ SitedFieldEmbedding.range_self _ _)
  obtain ⟨j, e⟩ := K.S.V.field.incl.exists_lift (Fun.const K.k) (by rw [SubField.range_incl]; exact @c)
  let z : Centre K (K.map j) := ⟨K.toMap j, K.S.V.field.toLin, fun X => K.S.V.field.incl.eq_iff.1 ((SubField.incl_toLin (c X)).trans (e X).symm)⟩
  refine ⟨_, z, fun M w => ?_⟩
  have h : w.value.toSitedFieldEmbedding.comp j = w.emb := SitedFieldEmbedding.ext fun _ _ X => (congrArg (w.value ·) (e X)).trans (w.value_const X)
  refine ⟨⟨w.value.toSitedFieldEmbedding, z.change.cancel w.change h⟩, Ground.Hom.ext h, fun X x => ?_⟩
  exact (z.vanishing_push _ X).symm.trans (congrArg₂ (fun Y σ => subsystemClassMk (Fun.const _ (w.value Y)) (Fun.map σ X.source) (Fun.map σ X.kernel))
    (K.S.V.field.incl_toLin (Class.inf _ (K.S.V.le x.source) x.kernel)) h)

theorem share_vanishing (w : Centre K M) (x : X.Over K.S.V.const K.S.V.field) : (z.vanishing X).share = (w.vanishing X).share := by
  obtain ⟨_, y, h⟩ := exists_least K
  obtain ⟨f, -, a⟩ := h _ z
  obtain ⟨g, -, b⟩ := h _ w
  simp [← a X x, ← b X x]

theorem degrees_eq_zero (x : K.S.Fixed X) (h : (z.vanishing X).share = 0) : (K.S.cls X).1 = 0 := by
  obtain ⟨c, l, n, a, p⟩ := over_subsystemClassMk.1 (z.over_vanishing x.isOver)
  rw [vanishing, share_subsys, div_eq_zero_iff, or_iff_left p.ne', excess_eq_zero₂] at h
  rw [eq_of_le_of_rk_le (le_inf l h) (by
    rw [← Hom.map_inf, Emb.rk_eq, Emb.rk_eq, z.value.rk_eq (Class.inf _ (K.S.V.le x.isOver.source) x.isOver.kernel)])] at c
  have := poles_const c
  rw [poles_kernel n a, smul_eq_zero, or_iff_right p.ne', ← SitedFieldEmbedding.sysMap_sys, Sys.sys_source, Balls.cls_map _ x] at this
  exact congr($(this).1)

end Centre

namespace Origin
variable (O : Origin K) (z : Centre K L) (B : Ball) (n : ℕ)

theorem prod_add (s t) : O.prod (s + t) = O.prod s * O.prod t := by simp [prod]

theorem fixed_single (m) : K.S.Fixed (O.prod {m}) ∧ (K.S.cls (O.prod {m})).1 = m.scale := by
  have s : O.G.surf.V.Subsheaf (O.G.toFun (O.G.member m)) :=
    ⟨⟨_, trivial, rfl⟩, fun i => by rw [O.G.surf_height]; exact (O.G.subsheaf (O.G.formula_member m)).2 i⟩
  have f : O.G.surf.Fixed (sys ⊤ (O.G.toFun (O.G.member m))) := fixed_sys.2 ⟨Class.top _, s.1, by norm_num [excess_of_ge₂], by rwa [top_inf_eq]⟩
  have e : O.prod {m} = Fun.sys O.base.toPoint (sys ⊤ (O.G.toFun (O.G.member m))) := by
    rw [prod, emb, Balls.sysMap_comp, Members.prod_singleton, Members.sys, SitedFieldEmbedding.sysMap_sys, Balls.sysMap_eq]; simp
  refine ⟨e ▸ O.change.fixed f, funext fun i => ?_⟩
  rw [e, ← O.change.cl_cls f, IsChange.cl_fst, f.cls_fst_sys, top_inf_eq, O.G.surf_height]
  exact (congrArg (· / _) O.G.height_member).trans (by norm_num [excess_of_ge₂]; ring)

theorem fixed_prod (s) : K.S.Fixed (O.prod s) := by
  induction s using Multiset.induction with
  | empty => simp [prod]
  | cons m s h => rw [← Multiset.singleton_add, prod_add]; exact (O.fixed_single m).1.mul h

theorem prod_map (f : K.Hom K') (s) : (O.map f).prod s = (Fun.map f.emb).sysMap (O.prod s) := by simp only [prod, emb, Balls.map_comp, Balls.sysMap_comp]
@[simp] theorem whole_hamming₃ : (O.ham z B n).whole = (Fun.map z.emb).sysMap (O.prod B.members) ^ n := by simp [ham]
theorem fixed_hamming : L.S.FixedSub (O.ham z B n) := (z.fixed_vanishing (O.fixed_prod _)).hamming ..
theorem isIdeal : L.S.Ideal (O.ideal z B n) := (O.fixed_hamming z B n).ideal
theorem hamming_le_ideal : O.ham z B n ≤ O.ideal z B n := (O.fixed_hamming z B n).le_complete
@[simp] theorem div_ideal : L.S.div (O.ideal z B n) = L.S.div (O.ham z B n) := (O.fixed_hamming z B n).div_complete
@[simp] theorem whole_ideal : (O.ideal z B n).whole = (Fun.map z.emb).sysMap (O.prod B.members) ^ n := by rw [← whole_eq_of_le (O.hamming_le_ideal z B n), whole_hamming₃]
theorem hamming_push (f : L.Hom M) : O.ham (z.push f) B n = f.subsystemClassMap (O.ham z B n) := by simp [ham, z.vanishing_push]

theorem hamming_restrict (z : Centre K' L) (f : K.Hom K') : O.ham (z.restrict f) B n = (O.map f).ham z B n := by
  rw [ham, ham, prod_map, z.vanishing_restrict f (O.fixed_prod _).isOver]

variable {O B} in
theorem Proper.mono {B'} (h : O.Proper B) (l : B ≤ B') : O.Proper B' := by
  obtain ⟨t, e⟩ := Multiset.le_iff_exists_add.1 l.1
  have x (s) := (O.fixed_prod s).isOver
  have y (s) := K.centre.over_vanishing (x s)
  unfold Proper at h ⊢
  rw [e, prod_add, Centre.vanishing_mul _ (x _) (x _), (y _).share_add (y _)]
  linarith [l.2, mul_nonneg (sub_nonneg.2 (y B.members).share_le_one) (K.centre.vanishing (O.prod t)).share_nonneg]

theorem eventually_proper : ∀ᶠ B in atTop, O.Proper B := by
  obtain ⟨f, d⟩ := O.fixed_single 1
  have p := (share_nonneg _).lt_of_ne' fun h => by simpa using congr($(d.symm.trans (K.centre.degrees_eq_zero f h)) 0)
  exact eventually_atTop.2 ⟨⟨{1}, _, div_pos p (by norm_num : (0 : ℝ) < 5)⟩, fun _ => Proper.mono (by unfold Proper; linarith)⟩

variable {O B}

theorem Proper.lt (h : O.Proper B) : 4 * B.radius < (z.vanishing (O.prod B.members)).share := lt_of_lt_of_eq h (Centre.share_vanishing _ z (O.fixed_prod _).isOver)

@[simp] theorem proper_map (f : K.Hom K') : (O.map f).Proper B ↔ O.Proper B := by
  have x := (O.fixed_prod B.members).isOver
  rw [Proper, Proper, prod_map, ← Centre.vanishing_restrict _ f x, Centre.share_vanishing _ K.centre x]

end Origin
end RankTwoForms
