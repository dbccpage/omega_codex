import Gln.GaussianModel.FormsAsCovers.MainTheorem.NearSheaf.SecondLift.OddMaps
import Gln.GaussianModel.FormsAsCovers.MainTheorem.NearSheaf.Lift.ConstantExtension.Defs
import Gln.GaussianModel.FormsAsCovers.MainTheorem.Products.Correspondences.TwistedExtension
import Gln.GaussianModel.FormsAsCovers.MainTheorem.Transport.FreeAction.Matrices
import Gln.GaussianModel.FormsAsCovers.MainTheorem.Transport.ThinSheafRoofs.MonomialCombinations

set_option linter.unusedSectionVars false

noncomputable section

namespace FormsAsCovers.Summit.Near.Second

open CategoryTheory QuaternionForms Grand Grand.Limit RamanujanBound Matrix Finset Model Model.Over Tests.Filtration
open Products (Shifted)
open Transport (mapRank fixed)

variable {P : Type} [Divisors P] {d : ℕ} {X : Model P d} {Y Y' : X.Over} {H : (convex P).Convex} {M N Q : Y.Mod H} {a b c t : Deg H}

def IsTrue (t : Deg H) (u : ∀ a b, M.obj a →ₗ[Y.Cᵐᵒᵖ] N.obj b) : Prop :=
  ∀ ⦃a b a' b' : Deg H⦄, a + t = a' → b + t = b' → ∀ x v, u b b' (M.act a b x v) = N.act a' b' x (u a a' v)

theorem IsTrue.mul {u : ∀ a b, M.obj a →ₗ[Y.Cᵐᵒᵖ] N.obj b} (h : IsTrue t u) (s v) : u b (b + t) (Over.mul M a b s v) = Over.mul N (a + t) (b + t) s (u a (a + t) v) := by
  rw [Over.mul, Over.mul, add_sub_add_right_eq_sub, h rfl rfl]

structure Shadow (Θ : Y.C →+* Y'.C) (A : Shown M) where
  R : Matrices Y'.all Y'.C A.n
  one (a : Deg H) : R.act a a 1 = (A.frame a).copy (A.frame a) Θ .id

namespace Shadow

variable {Θ : Y.C →+* Y'.C} {A : Shown M} {B : Shown N} {C : Shown Q} (S : Shadow Θ A) (T : Shadow Θ B) (U : Shadow Θ C)

def lim : (M.obj a →ₗ[Y.Cᵐᵒᵖ] N.obj b) →+ S.R.module.obj a →ₗ[Y'.Cᵐᵒᵖ] T.R.module.obj b :=
  .mk' (fun u => (Mx.lin ((A.frame a).copy (B.frame b) Θ u)).restrict fun v _ => Mx.mem_img.2 ⟨(A.frame a).copy (B.frame b) Θ u *ᵥ v, by
    rw [mulVec_mulVec, T.one, Frame.copy_mul]; rfl⟩) fun u w => LinearMap.ext fun v => Subtype.ext
      ((congrArg (· *ᵥ v.1) (((A.frame a).copy (B.frame b) Θ).map_add u w)).trans (add_mulVec ..))

theorem val_lim (u : M.obj a →ₗ[Y.Cᵐᵒᵖ] N.obj b) (v) : (S.lim T u v).1 = (A.frame a).copy (B.frame b) Θ u *ᵥ v.1 := rfl

theorem lim_lim (u : M.obj a →ₗ[Y.Cᵐᵒᵖ] N.obj b) (w : _ →ₗ[Y.Cᵐᵒᵖ] Q.obj c) (v) : T.lim U w (S.lim T u v) = S.lim U (w ∘ₗ u) v :=
  Subtype.ext (by rw [val_lim, val_lim, val_lim, mulVec_mulVec, Frame.copy_mul])

theorem lim_id (v : S.R.module.obj a) : S.lim S .id v = v := Subtype.ext (by rw [val_lim, ← S.one]; exact (S.R.of_module.shows a).fix v)

theorem dim_eq (a) : dim S.R.module a = dim M a := by
  rw [← reach_one, S.R.of_module.reach (Y'.all.one_mem_sub a), S.one, Frame.rk_copy, LinearMap.range_id]; rfl

def Maps : Prop := ∀ ⦃t⦄ ⦃u : ∀ a b, M.obj a →ₗ[Y.Cᵐᵒᵖ] N.obj b⦄, IsTrue t u → IsTrue (M := S.R.module) (N := T.R.module) t fun a b => S.lim T (u a b)

def copy {n₀} (h : S.Maps S) (unit : ∀ {a b : Deg H} {φ}, (∀ p, X.val n₀ p φ ≤ (b - a).1 p) → S.R.act a b (fixed Y' ((X.chart n₀).x φ)) =
    (A.frame a).copy (A.frame b) Θ (Over.mul M a b (fixed Y ((X.chart n₀).x φ))).hom) : Products.Copy n₀ M S.R.module where
  map _ _ := .mk' (fun u => ModuleCat.ofHom (S.lim S u.hom)) fun u v => ModuleCat.hom_ext ((S.lim S).map_add u.hom v.hom)
  comp _ _ u v := ModuleCat.hom_ext (LinearMap.ext fun x => (S.lim_lim S S u.hom v.hom x).symm)
  rank {_ _ _ _ a b} _ _ u := by
    refine .trans ?_ ((Frame.pi (A.frame <| a ·)).rk_copy (.pi (A.frame <| b ·)) Θ _)
    rw [S.R.of_module.mapRank_eq, Frame.copy_eq, Frame.mat_pi _ _ (fun j i => (u j i).hom) fun _ _ => LinearMap.sum_apply ..]
    have this (j i) : S.R.of_module.mat (a := a i) (b := b j) (ModuleCat.ofHom (S.lim S (u j i).hom)) = (A.frame (a i)).copy (A.frame (b j)) Θ (u j i).hom :=
      S.R.of_module.mat_eq _ (by rw [S.one, Frame.copy_mul]; rfl) fun v => (S.val_lim S _ v).symm
    simp only [AddMonoidHom.mk'_apply, this]; rfl
  scalar _ l := ModuleCat.hom_ext (LinearMap.ext fun v => Subtype.ext ((congrArg (· *ᵥ v.1) (unit l).symm).trans (S.R.of_module.comm (Transport.Seeds.scalar_mem Y' l) v)))
  hom g := Shifted.toHom ⟨_, h (Shifted.ofHom g).comm⟩
  app {t a} g _ := congrArg (fun u : M.obj a ⟶ M.obj (a + t) => ModuleCat.ofHom (S.lim S u.hom)) ((congrArg (g.app a ≫ ·) (M.act_one _)).trans (Category.comp_id _))

end Shadow

variable {L : Type} [GaussianFoundations.Laurent.OpField L] {T : Y.C →+* L} (C : Conversion H T) (A : Shown M) (B : Shown N) (h : Tidy M) (k : Tidy N)

def shadow : Shadow (C.κ.comp (T.comp (regroupRingHom Y))) A :=
  ⟨C.R (A.spread h), fun a => (C.one (A.spread h) le_rfl).trans (by rw [Frame.copy_eq, A.mat_id]; exact congrArg (A.R.act a a · |>.map (C.κ.comp (T.comp (regroupRingHom Y)))) Y.toEven.map_one)⟩

variable (odd : ∀ {x}, GaussianFoundations.Laurent.Lies (.range GaussianFoundations.TestsBoundedBy.odd) x → GaussianFoundations.Laurent.Lies (.range GaussianFoundations.TestsBoundedBy.odd) (T x))

include odd

theorem shadow_maps : (shadow C A h).Maps (shadow C B k) := fun t u real a b _ _ p q x v => by
  subst p q
  obtain ⟨s, m, e⟩ := exists_part a b x
  have key := C.map (A.spread h) (B.spread k) (t := t) (u := fun a => (A.frame a).copy (B.frame (a + t)) (T.comp (regroupRingHom Y)) (u a (a + t)))
    (fun a i j => odd (A.lies_mat B (fun _ => real.mul _) i j)) (fun {a b s} m => by
      have := congrArg ((A.frame a).copy (B.frame (b + t)) (T.comp (regroupRingHom Y)))
        (LinearMap.ext (real.mul (Y.toEven s)) : u b (b + t) ∘ₗ (Over.mul M a b (Y.toEven s)).hom = (Over.mul N _ _ (Y.toEven s)).hom ∘ₗ u a (a + t))
      rwa [← Frame.copy_mul _ (A.frame b), ← Frame.copy_mul _ (B.frame (a + t)) _ _ (u a (a + t)), Frame.copy_eq _ (A.frame b), Frame.copy_eq (B.frame _), A.mat_mul (toEven_mem m),
        B.mat_mul (toEven_mem (by rwa [add_sub_add_right_eq_sub]))] at this) m
  have twist : (shadow C B k).R.module.act (a + t) (b + t) x = Over.mul (shadow C B k).R.module (a + t) (b + t) s := by
    rw [Over.mul, add_sub_add_right_eq_sub]; exact e ((shadow C B k).R.module.twist t)
  rw [e, twist]
  exact Subtype.ext ((congrArg (_ *ᵥ ·) ((shadow C A h).R.of_module.comm m v).symm).trans ((mulVec_mulVec ..).trans ((congrArg (· *ᵥ v.1) key).trans
    ((mulVec_mulVec ..).symm.trans ((shadow C B k).R.of_module.comm (by rwa [add_sub_add_right_eq_sub]) ((shadow C A h).lim _ (u a (a + t)) v))))))

variable [NeZero d]

omit odd

theorem shadow_kernels {u : Deg H} {θ B : ℝ} (p : IsConvex a.1) (q : IsConvex u.1) (amp : ∃ δ > (0 : ℝ), δ • H.1 ≤ u) (z : 0 < θ) (l : θ ≤ 1) (pos : 0 < B) (x : dim M a ≤ B)
    (y : dim M (a + (θ + θ ^ 3) • u) ≤ B) : Over.Kernels (shadow C A h).R.module a (θ ^ 3 • u) ((d + 1) * (thin M a (θ • u) + thin M a ((θ + θ ^ 3) • u) + 3 ^ d * θ * B)) :=
  (C.kernels (A.spread h) h.spread.regular (h.spread.steady p) p q amp z l pos (dim_spread.trans_le x) (dim_spread.trans_le y)).mono <| by
    grw [thin_spread h.plain (b := θ • u) (Divisors.smul_mem z.le q), thin_spread h.plain (b := (θ + θ ^ 3) • u) (Divisors.smul_mem (by positivity) q)]

open Filter Topology in
theorem shadow_thick (ε) (p : ε > 0) : ∃ θ > (0 : ℝ), Over.Kernels (shadow C A h).R.module ((convex P).polar H) (θ • (convex P).polar H) ε := by
  have up : Tendsto (fun θ : ℝ => θ + θ ^ 3) (𝓝[>] 0) (𝓝[>] 0) := tendsto_nhdsWithin_iff.2
    ⟨((by fun_prop : Continuous fun θ : ℝ => θ + θ ^ 3).tendsto' 0 0 (by simp)).mono_left nhdsWithin_le_nhds, eventually_mem_nhdsWithin.mono fun θ (_ : 0 < θ) => show 0 < θ + θ ^ 3 by positivity⟩
  have lim := ((h.sheaf.thick.add (h.sheaf.thick.comp up)).add (((tendsto_id.mono_left nhdsWithin_le_nhds).const_mul ((3 : ℝ) ^ d)).mul_const (dim M ((convex P).polar H) + 1))).const_mul (d + 1 : ℝ)
  obtain ⟨θ, o, small, l⟩ := (Eventually.and (Ioo_mem_nhdsGT one_pos) ((lim.eventually_le_const (u := ε) (by simpa)).and
    (((h.steady (h := (convex P).polar H) H.2).3.comp up).eventually_le_const (lt_add_one _)))).exists
  exact ⟨_, pow_pos o.1 3, (shadow_kernels C A h (a := (convex P).polar H) (u := (convex P).polar H) H.2 H.2
    ⟨1, one_pos, (one_smul ..).le⟩ o.1 o.2.le (add_pos_of_nonneg_of_pos dim_nonneg one_pos) (lt_add_one _).le l).mono small⟩

abbrev shadowSheaf : C.Y'.Sheaf H := ⟨(shadow C A h).R.module, C.plain (A.spread h), C.regular (A.spread h) h.spread.regular,
  (C.regular (A.spread h) h.spread.regular).thick ((C.plain (A.spread h)).isOver · |>.finite) (shadow_thick C A h)⟩

theorem thin_of_iso (f : M ⟶ N) {v} (fin : ∀ a, elen (M.obj a) ≠ ⊤) (fin' : ∀ a, elen (N.obj a) ≠ ⊤) (iso : ∀ a : Deg H, IsConvex a.1 → IsIso (f.app a)) (p : IsConvex a.1)
    (q : IsConvex (v : Deg H).1) : thin N a v ≤ thin M a v := by
  have i := iso (a + v) (Divisors.add_mem p q)
  have := (kernels_iff (fin' _) (fin' _) q).1 (((kernels_iff (fin _) (fin _) q (r := (thin M a v - (dim M (a + v) - dim M a)) / 2)).2 (by linarith)).of_iso f (iso a p) i)
  rw [dim_of_iso f i, dim_of_iso f (iso a p)] at this; linarith

abbrev double {n₀} {E : Y.Sheaf H} {f : E.M ⟶ M} (tidy : E.IsTidy f) (first : Products.Copy n₀ E.M M) : Double n₀ E where
  Y' := C.Y'
  F := shadowSheaf C A h
  copy := first.trans <| (shadow C A h).copy (shadow_maps C A A h h odd) fun {a b φ} l => (C.unit (A.spread h) (fun p => le_sub_iff_add_le'.1 (l p))).trans <| by
    rw [Frame.copy_eq, A.mat_mul (Transport.Seeds.scalar_mem Y l)]
    exact congrArg (A.R.act a b · |>.map (C.κ.comp (T.comp (regroupRingHom Y)))) (toEven_central ⟨_, Subring.mem_center_iff.2 fun s => (Transport.Seeds.commute_scalar Y φ s).symm⟩)
  hilbert := polyFun_ext fun g c => (Over.Sheaf.hilbert_eq _ c).trans (((shadow C A h).dim_eq g).trans ((dim_of_iso f (tidy.iso g c)).trans (E.hilbert_eq c).symm))
  kills p z a b l := by
    have le : a.1 ≤ b.1 := (le_add_of_nonneg_right p).trans l
    refine eq_zero_of_reach (((shadow C A h).R.of_module.reach (C.Y'.all.one (sub_nonneg.2 le))).trans ((congrArg Mx.rk (C.one (A.spread h) le)).trans ?_))
    change Mx.rk (((A.R.act a b (Y.toEven 1)).map (regroupRingHom Y)).map (C.κ.comp T)) = 0
    rw [Y.toEven.map_one, ← A.mat_mul (Y.all.one (sub_nonneg.2 le)), tidy.kills z a b l]; simp
  kernels {a u θ _} p q amp z l pos x y := by
    have k : IsConvex ((θ + θ ^ 3) • u).1 := Divisors.smul_mem (by positivity) q
    refine (shadow_kernels C A h p q amp z l pos ((dim_of_iso f (tidy.iso a p)).trans_le x) ((dim_of_iso f (tidy.iso (a + (θ + θ ^ 3) • u) (Divisors.add_mem p k))).trans_le y)).mono ?_
    grw [thin_of_iso f E.finite h.finite tidy.iso p k, thin_of_iso (v := θ • u) f E.finite h.finite tidy.iso p (Divisors.smul_mem z.le q)]

end FormsAsCovers.Summit.Near.Second
