import Gln.GaussianModel.FormsAsCovers.MainTheorem.Products.Spans.TwistedMaps
import Mathlib.LinearAlgebra.Matrix.Kronecker

set_option backward.isDefEq.respectTransparency false
namespace FormsAsCovers.Summit.Products.Spans
open CategoryTheory RamanujanBound Finset Kronecker
variable {G B S R α β μ ν : Type} [AddCommGroup G] [DecidableEq G] [Ring B] [SetLike S B] [AddSubgroupClass S B] {𝒜 : G → S} [GradedRing 𝒜] [Ring R]
  {M N : GrMod 𝒜 (ModuleCat.{0} R)} {a b : G} {r W W' : ℕ} {C : AddSubmonoid G} [Fintype α] [Fintype β] [Fintype μ] [Fintype ν]
  {z : Coords 𝒜 C r} {F F' : GrMod 𝒜 (ModuleCat.{0} R) ⥤ GrMod 𝒜 (ModuleCat.{0} R)} {c : Fin (r + 1) → Fin (r + 1) → Matrix μ μ (Pol r)}

structure Local (z : Coords 𝒜 C r) (F : GrMod 𝒜 (ModuleCat.{0} R) ⥤ GrMod 𝒜 (ModuleCat.{0} R)) (W : ℕ) (c : Fin (r + 1) → Fin (r + 1) → Matrix μ μ (Pol r)) where
  into (M : GrMod 𝒜 (ModuleCat.{0} R)) (i : Fin (r + 1)) : Slide (power M μ) (F.obj M) (W • z.h)
  out (M : GrMod 𝒜 (ModuleCat.{0} R)) (i : Fin (r + 1)) : Slide (F.obj M) (power M μ) (W • z.h)
  natural {M N : GrMod 𝒜 (ModuleCat.{0} R)} (f : M ⟶ N) (i a b v) : (into N i).app a b (fun p => f.app a (v p)) = (F.map f).app b ((into M i).app a b v)
  into_out {M i : _} {a b e : G} : a + W • z.h = b → b + W • z.h = e → ∀ v, (into M i).app b e ((out M i).app a b v) = (F.obj M).act a e ((z.x i).1 ^ (2 * W)) v
  out_into {M i j : _} {a b e : G} : a + W • z.h = b → b + W • z.h = e → ∀ v, (out M j).app b e ((into M i).app a b v) = (z.mat M (c j i) 0).app a e v
  regular {r' : ℕ} {z' : Coords 𝒜 C r'} {M} {a : G} : z.From M a → z'.From M a → z'.From (F.obj M) (a + (3 * (r + 1) * W) • z.h)

open Classical in
noncomputable def relation (W : ℕ) (c : Fin (r + 1) → Fin (r + 1) → Matrix μ μ (Pol r)) (i : Fin (r + 1)) : Matrix (Fin (r + 1) × μ) (Fin (r + 1) × μ) (Pol r) :=
  (.X i ^ (2 * W) : Pol r) • 1 - .of fun p q => if p.1 = i then c i q.1 p.2 q.2 else 0

omit [Fintype μ] in
theorem relation_forms (h : ∀ i j, Forms (2 * W) (c i j)) (i) : Forms (2 * W) (relation W c i) := by
  classical
  exact Forms.sub (.scalar i _) fun p q => by rw [Matrix.of_apply]; split; exacts [h _ _ _ _, MvPolynomial.isHomogeneous_zero ..]

noncomputable def Coords.base (z : Coords 𝒜 C r) (M : GrMod 𝒜 (ModuleCat.{0} R)) (k : Fin (r + 1) → Matrix α α (Pol r)) (e : G) : GradedSubmodules (power M α) :=
  ⨆ i, (z.mat M (k i) e).range

theorem Coords.base_apply {k : Fin (r + 1) → Matrix α α (Pol r)} {e} (h : a + e = b) : (z.base M k e).1 b = ⨆ i, ((z.mat M (k i) e).app a b).range := by
  simp [Coords.base, Slide.range_apply _ h]

namespace Local

protected def id : Local (R := R) z (𝟭 _) 0 fun _ _ => (1 : Matrix Unit Unit _) where
  into M _ := ⟨fun a b => (Slide.ofHom (𝟙 M)).app a b ∘ₗ .proj (φ := fun _ => M.obj a) (), fun _ _ _ _ p q x v => (Slide.ofHom (𝟙 M)).comm (by simpa using p) (by simpa using q) x (v ())⟩
  out M _ := ⟨fun a b => .pi fun _ => (Slide.ofHom (𝟙 M)).app a b, fun _ _ _ _ p q x v => funext fun _ => (Slide.ofHom (𝟙 M)).comm (by simpa using p) (by simpa using q) x v⟩
  natural f _ _ _ v := (hom_act f 1 (v ())).symm
  into_out p q _ := by rw [zero_smul, add_zero] at p q; subst p q; simp
  out_into p q _ := by rw [zero_smul, add_zero] at p q; subst p q; funext _; simp [Coords.mat_apply, Coords.eval]
  regular _ h := by simpa

variable (L : Local z F W c)

def comp {c' : _ → _ → Matrix ν ν _} (L' : Local z F' W' c') (h : ∀ i j, Forms (2 * W) (c i j)) : Local z (F ⋙ F') (W + W') fun i j => c' i j ⊗ₖ c i j where
  into M i := ⟨fun a b => (L'.into _ i).app _ b ∘ₗ ((L.into M i).app a (a + W • z.h)).compLeft ν ∘ₗ (LinearEquiv.curry R (M.obj a) ν μ).1, fun a b _ _ p q x v =>
    (congrArg _ (funext fun j => (L.into M i).comm rfl rfl x (v ⟨j, ·⟩))).trans
      ((L'.into _ i).comm (a := a + W • z.h) (b := b + W • z.h) (by rw [← p]; module) (by rw [← q]; module) x _)⟩
  out M i := ⟨fun a b => (LinearEquiv.curry R (M.obj b) ν μ).symm.1 ∘ₗ ((L.out M i).app _ b).compLeft ν ∘ₗ (L'.out _ i).app a (a + W' • z.h), fun a b a' b' p q x v =>
    funext fun j => congr((L.out M i).app _ b' ($((L'.out (F.obj M) i).comm (a := a) (b := b) rfl rfl x v) j.1) j.2).trans
      (congrFun ((L.out M i).comm (a := a + W' • z.h) (a' := a') (by rw [← p]; module) (by rw [← q]; module) x _) j.2)⟩
  natural f i a b v := (congrArg _ (funext fun j => L.natural f i a _ (v ⟨j, ·⟩))).trans (L'.natural (F.map f) i (a + W • z.h) b _)
  into_out {M i a b e} p q v := by
    subst p q
    refine (congrArg ((L'.into _ i).app _ _) (funext fun j => L.into_out (by module) rfl ((L'.out _ i).app a (a + W' • z.h) v j))).trans <|
      ((L'.into _ i).comm rfl (by module) _ _).trans ?_
    rw [L'.into_out rfl rfl, act_act (z.pow_mem ..) (by module), ← pow_add, mul_add]; rfl
  out_into {M i j a b e} p q v := funext fun k => by
    subst p q
    refine congr((L.out M j).app _ _ ($(L'.out_into (i := i) (j := j) (a := a + W • z.h) (b := a + (W + W') • z.h) (by module) rfl
      fun j => (L.into M i).app a _ (v ⟨j, ·⟩)) k.1) k.2).trans ?_
    simp only [Coords.mat_apply, map_sum, Fintype.sum_prod_type, Finset.sum_apply]
    refine sum_congr rfl fun p _ => ?_
    rw [(L.out M j).comm rfl (by module), L.out_into rfl rfl]
    simp only [AddMonoidHom.mk'_apply, ModuleCat.hom_ofHom, LinearMap.compLeft_apply, Function.comp_apply, Coords.mat_apply, map_sum]
    exact sum_congr rfl fun q _ => (act_act (z.eval_mem (h ..)) (by module) ..).trans (by simp [Coords.eval])
  regular h k := (L'.regular (L.regular h h) (L.regular h k)).mono (z.up C.zero_mem 0)

def cover (M) : Slide (power M (Fin (r + 1) × μ)) (F.obj M) (W • z.h) :=
  ⟨fun a b => ⟨⟨fun v => ∑ i, (L.into M i).app a b (v ⟨i, ·⟩), fun v w => (Fintype.sum_congr _ _ fun i => ((L.into M i).app a b).map_add (v ⟨i, ·⟩) (w ⟨i, ·⟩)).trans sum_add_distrib⟩,
    fun k v => (Fintype.sum_congr _ _ fun i => ((L.into M i).app a b).map_smul k (v ⟨i, ·⟩)).trans smul_sum.symm⟩,
    fun _ _ _ _ p q x v => by exact (Fintype.sum_congr _ _ fun i => (L.into M i).comm p q x (v ⟨i, ·⟩)).trans (map_sum ..).symm⟩

theorem cover_apply (v) : (L.cover M).app a b v = ∑ i, (L.into M i).app a b (v ⟨i, ·⟩) := rfl
theorem cover_natural (f : M ⟶ N) (v) : (L.cover N).app a b (fun p => f.app a (v p)) = (F.map f).app b ((L.cover M).app a b v) :=
  by exact (Fintype.sum_congr _ _ fun i => L.natural f i a b (v ⟨i, ·⟩)).trans (map_sum ..).symm
theorem cover_single (i) (v : μ → M.obj a) : (L.cover M).app a b (fun p => if p.1 = i then v p.2 else 0) = (L.into M i).app a b v := by
  rw [cover_apply, Fintype.sum_eq_single i fun j ne => by simp only [ne, ite_false]; exact map_zero _]; simp

theorem relation_apply {e i} (p : a + W • z.h = b) (q : b + W • z.h = e) (v) : (z.mat M (relation W c i) ((2 * W) • z.h)).app a e v =
    (power M _).act a e ((z.x i).1 ^ (2 * W)) v - fun p => if p.1 = i then (L.out M i).app b e ((L.cover M).app a b v) p.2 else 0 := by
  classical
  refine eq_sub_of_add_eq (.trans (congrArg _ (funext fun k => ?_)) ((z.mat_add ..).symm.trans
    ((congrArg (fun x => (z.mat M x _).app a e v) (sub_add_cancel ..)).trans (z.mat_scalar i v))))
  rw [z.mat_apply, cover_apply, map_sum, sum_congr rfl fun j _ => L.out_into p q _]
  split <;> simp [*, Coords.mat_apply, Coords.eval, Fintype.sum_prod_type]

variable (h : z.From M a) (pos : 0 < W)
include h pos

theorem cover_onto (high : b - (a + (6 * (r + 1) * W) • z.h) ∈ C) : Function.Surjective ((L.cover M).app b (b + W • z.h)) := by
  obtain ⟨W, rfl⟩ := Nat.exists_eq_add_one.2 pos
  refine (L.regular h h).onto (D := 2 * (W + 1)) (z.up high ((r + 2) * W + 2)) (LinearMap.range _) fun i e p w => ?_
  exact ⟨_, (L.cover_single i _).trans (L.into_out (by linear_combination (norm := module) p) rfl w)⟩

theorem from_ker {r' : ℕ} {z' : Coords 𝒜 C r'} (k : z'.From M a) : z'.From (GradedSubmodules.mod (L.cover M).ker) (a + (6 * (r + 1) * W) • z.h) :=
  (Coords.From.sub (fun _ m => ((k.mono (z.up C.zero_mem (6 * (r + 1) * W))) m).power) _ (L.cover M) fun _ m => ⟨rfl, L.cover_onto h pos m⟩).2
    ((L.regular h k).mono (z.up C.zero_mem (3 * (r + 1) * W + W)))

theorem ker_cover (high : b - (a + (9 * (r + 1) * W) • z.h) ∈ C) : ((L.cover M).app b (b + W • z.h)).ker = (z.base M (relation W c) ((2 * W) • z.h)).1 b := by
  refine le_antisymm (fun v m => ?_) ?_
  · have k := L.from_ker h pos h
    obtain ⟨W, rfl⟩ := Nat.exists_eq_add_one.2 pos
    refine k.onto (D := 2 * (W + 1)) (c := b) (z.up high ((r + 1) * W + 1)) (((z.base M (relation (W + 1) c) ((2 * (W + 1)) • z.h)).1 b).comap (Submodule.subtype _))
      (fun i e p w => ?_) ⟨v, m⟩
    rw [Submodule.mem_comap, z.base_apply p]
    refine Submodule.mem_iSup_of_mem i ⟨w.1, (L.relation_apply rfl (by rw [← p]; module) _).trans (sub_eq_self.2 (funext fun _ => ?_))⟩
    rw [show (L.cover M).app _ _ w.1 = 0 from w.2, map_zero]; exact ite_self _
  rw [z.base_apply (sub_add_cancel ..)]
  refine iSup_le fun i _ ⟨v, e⟩ => ?_
  have q : b - (2 * W) • z.h + W • z.h + W • z.h = b := by module
  rw [← e, L.relation_apply rfl q, LinearMap.mem_ker, map_sub, L.cover_single, L.into_out q rfl, (L.cover M).comm rfl rfl, sub_self]

include L in
theorem from_quot {r' : ℕ} {z' : Coords 𝒜 C r'} (k : z'.From M a) : z'.From (GradedSubmodules.quot (z.base M (relation W c) ((2 * W) • z.h))) (a + (9 * (r + 1) * W) • z.h) := by
  have p : z'.From (power M (Fin (r + 1) × μ)) (a + (9 * (r + 1) * W) • z.h) := fun _ m => ((k.mono (z.up C.zero_mem (9 * (r + 1) * W))) m).power
  exact p.quot ((p.sub _ (L.cover M) fun _ m => ⟨(L.ker_cover h pos m).symm, L.cover_onto h pos (z.up m (3 * (r + 1) * W))⟩).2
    ((L.regular h k).mono (z.up C.zero_mem (6 * (r + 1) * W + W))))

end Local
end FormsAsCovers.Summit.Products.Spans
