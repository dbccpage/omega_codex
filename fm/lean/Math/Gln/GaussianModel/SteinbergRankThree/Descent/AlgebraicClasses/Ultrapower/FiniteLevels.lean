import Gln.GaussianModel.SteinbergRankThree.Descent.BaseChange.Model
import Gln.GaussianModel.SteinbergRankThree.Descent.BaseChange.NefAdjoint

noncomputable section

namespace SteinbergRankThree.Descent.Ultra
open GaussianFoundations GaussianFoundations.Galois Maass Filter Topology Hodge Variety Base Surface.Var
open scoped RealInnerProductSpace

variable [Datum] (A : Base 𝔾)

structure Floor where
  stage : A.v.Stage
  finite : ∃ N n, G.toLevel N n ≤ stage.level

instance : Preorder (Floor A) := .lift fun s => OrderDual.toDual s.stage.level

theorem toLevel_le {N M m n} (h : N ∣ M) : G.toLevel M m ≤ G.toLevel N n := Subgroup.map_mono (f := G.toGt) fun _ m => by exact level_le h m

theorem exists_floor (N n) : ∃ s : Floor A, s.stage.level ≤ G.toLevel N n :=
  have ⟨M, m, u⟩ := G.exists_toLevel A.S.nhd_mem
  ⟨⟨A.v.stage (G.toLevel (M * N) (mul_ne_zero m n)) (nhdsSet_mono (toLevel_le (dvd_mul_right ..)) u), _, mul_ne_zero m n, le_rfl⟩,
    toLevel_le (m := mul_ne_zero m n) (dvd_mul_left ..)⟩

instance : Nonempty (Floor A) := (exists_floor A 1 one_ne_zero).nonempty

instance : IsDirectedOrder (Floor A) := ⟨fun ⟨_, N, n, a⟩ ⟨_, M, m, b⟩ => (exists_floor A (N * M) (mul_ne_zero n m)).imp fun _ l =>
  ⟨l.trans ((toLevel_le (dvd_mul_right ..)).trans a), l.trans ((toLevel_le (dvd_mul_left ..)).trans b)⟩⟩

variable {A} {X : Sys A.Ω} {y : A.SurfaceClass}

theorem good_iff : A.Good X ↔ ∀ᶠ s : Floor A in atTop, s.stage.variety.Finite X :=
  ⟨fun ⟨s, f, x⟩ => (eventually_ge_atTop ⟨s, f⟩).mono fun _ l => Stage.finite_of_le l x, fun h => have ⟨s, x⟩ := h.exists; ⟨_, s.finite, x⟩⟩

variable (A) in
def good : Submonoid (Sys A.Ω) where
  carrier := {X | A.Good X}
  one_mem' := good_iff.2 (.of_forall fun _ => .one)
  mul_mem' x y := good_iff.2 (((good_iff.1 x).and (good_iff.1 y)).mono fun _ h => h.1.mul h.2)

theorem frequently_good (η) (w : 0 < η) : ∃ᶠ p in A.V.pads η, p.1 ∈ good A := fun no => by
  obtain ⟨T, m, e⟩ := A.v.exists_frame w
  obtain ⟨α, ⟨N, n, fix⟩, no, f⟩ := (G.frequently_fixes.and_eventually
    (Level.thin_bot ▸ (A.v.tower.eventually_pads.1 no T m e).and (A.v.tower.thin_fits m))).exists
  obtain ⟨s, l⟩ := exists_floor A N n
  exact no ⟨_, s.finite, Stage.Fits.finite { f with fixes := fix.anti l }⟩

namespace Floor
variable (s : Floor A)

theorem le : A.v.tower.level ≤ s.stage.level := bot_le

abbrev incl : Variety.Hom s.stage.variety A.V := Stage.incl s.le

def proj : A.SurfaceClass →L[ℝ] A.SurfaceClass := s.incl.cl.comp s.incl.exists_adjoint.choose

theorem proj_dot (y a) : s.proj y ⬝ s.incl.cl a = y ⬝ s.incl.cl a := by simp [proj, s.incl.exists_adjoint.choose_spec]

@[simp] theorem proj_H : s.proj A.H = A.H := by
  refine (congrArg s.incl.cl (ext_dot fun X => ?_)).trans (Stage.incl_H s.le)
  rw [ContinuousLinearMap.coe_coe, s.incl.exists_adjoint.choose_spec, Base.H, Surface.Var.H, ← Stage.incl_H s.le, Hom.cl_dot, Stage.scale_incl, one_mul]

theorem proj_mem (n : Nef y) : s.proj y ∈ closure {ξ | ∃ X, A.Good X ∧ ∃ t ≥ (0 : ℝ), t • A.V.cls X = ξ} := by
  change s.incl.cl (s.incl.exists_adjoint.choose y) ∈ _
  exact (s.incl.nef_of_adjoint n (s.incl.exists_adjoint.choose_spec y)).induction (P := (s.incl.cl · ∈ closure _)) (isClosed_closure.preimage s.incl.cl.continuous)
    fun X x t p => subset_closure ⟨X, ⟨_, s.finite, x⟩, t, p, by rw [map_smul, Stage.incl_cls _ x]⟩

end Floor

theorem exists_tendsto_proj (p : A.H ⬝ y = 0) :
    ∃ z, Tendsto (fun s : Floor A => s.proj y) atTop (𝓝 z) ∧ A.H ⬝ z = 0 ∧ ∀ X, A.Good X → z ⬝ A.V.cls X = y ⬝ A.V.cls X := by
  let U (s : Floor A) := (s.incl.cl.range.comap (Prim.val (h := A.H)).toLinearMap).topologicalClosure
  have mono : Monotone U := fun s t (l : t.stage.level ≤ s.stage.level) => Submodule.topologicalClosure_mono <| Submodule.comap_mono <| by
    rw [show s.incl.cl = t.incl.cl.comp (Stage.incl l).cl from ext_cls fun X x => by
      rw [ContinuousLinearMap.comp_apply, Stage.incl_cls _ x, Stage.incl_cls l x, Stage.incl_cls _ (Stage.finite_of_le l x)]]
    exact LinearMap.range_comp_le_range ..
  have e (s : Floor A) : Prim.val ((U s).starProjection (Prim.proj A.H y)) = s.proj y := by
    have v : Prim.val (Prim.proj A.H (s.proj y)) = s.proj y := by
      have := s.proj_dot y s.stage.H
      simp only [Stage.incl_H, dot_comm _ A.v.tower.H] at this
      simp [Prim.val_proj, this.trans p]
    rw [Submodule.eq_starProjection_of_mem_orthogonal (v := Prim.proj A.H (s.proj y)) (K := U s) (Submodule.le_topologicalClosure _ ⟨_, v.symm⟩), v]
    rw [Submodule.orthogonal_closure]
    rintro x ⟨a, (e : s.incl.cl a = Prim.val x)⟩
    rw [Prim.inner_eq, map_sub, v, ← e, dot_comm]
    simp [Prim.val_proj, p, s.proj_dot]
  have t := ((Prim.val.continuous.tendsto _).comp (Submodule.starProjection_tendsto_closure_iSup U mono (Prim.proj A.H y))).congr e
  refine ⟨_, t, Prim.dot_val _, fun X x => (isClosed_eq (f := (· ⬝ A.V.cls X)) (by fun_prop) continuous_const).mem_of_tendsto t ((good_iff.1 x).mono fun s x => ?_)⟩
  exact Stage.incl_cls s.le x ▸ s.proj_dot ..

theorem finite_of_good (x : A.Good X) : A.V.Finite X := have ⟨s, x⟩ := (good_iff.1 x).exists; Stage.finite_of_le s.le x

end SteinbergRankThree.Descent.Ultra
