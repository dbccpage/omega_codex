import Gln.GaussianModel.RationalPoints.Scalars.Basic

noncomputable section
namespace GaussianFoundations
open Lin.Sub Points Module
variable {k : Type} [Field k] {ι κ : Type} {L : Lin} [Module k L.M] [Linear k L]

variable (k) in
def Class.ops (C : Class L) [C.HasScalars k] : Subalgebra k (End k L.M) where
  carrier := {r | ∃ F : L.Map Unit Unit, C.HasMap F ∧ ∀ x, F x = fun i => r (x i)}
  mul_mem' := fun ⟨F, a, b⟩ ⟨G, c, d⟩ => ⟨F.comp G, a.comp c, by simp [b, d]⟩
  add_mem' := fun ⟨F, a, b⟩ ⟨G, c, d⟩ => ⟨F + G, a.add c, by simp [b, d, Pi.add_def]⟩
  algebraMap_mem' a := ⟨.ofScalar a, by simp, fun _ => rfl⟩

variable (k) in
def Lin.Sub.stabilizerSubalgebra (X : L.Sub ι) [Finite ι] : Subalgebra k (End k L.M) where
  carrier := {r | ∀ x ∈ X, (fun i => r (x i)) ∈ X}
  mul_mem' h h' x m := h _ (h' x m)
  add_mem' h h' x m := fun_add_mem (h x m) (h' x m)
  algebraMap_mem' a _ := X.smul_mem a

theorem Lin.Sub.mem_keepers [Finite ι] {X : L.Sub ι} {r} : r ∈ X.stabilizerSubalgebra k ↔ ∀ x ∈ X, (fun i => r (x i)) ∈ X := .rfl

theorem Class.ops_mono {C D : Class L} [C.HasScalars k] [D.HasScalars k] (l : C ≤ D) : C.ops k ≤ D.ops k := fun _ ⟨F, a, b⟩ => ⟨F, a.mono l, b⟩

namespace Points.Construction
variable [Fintype ι] [Fintype κ]

structure Param (A : L.Sub ι) (ℓ : ι → k) (u : ι → End k L.M) : Prop where
  mem (w) : (fun i => u i w) ∈ A
  sum (w) : ∑ i, ℓ i • u i w = w
  eq {v} : v ∈ A → ∀ i, u i (∑ j, ℓ j • v j) = v i

variable {A : L.Sub ι} {B : L.Sub κ} {ℓ : ι → k} {m : κ → k} {u : ι → End k L.M} {v : κ → End k L.M} {G : L.Sub Unit}

theorem Param.mem_ops (h : Param A ℓ u) {C : Class L} [C.HasScalars k] (c : C A) (i) : u i ∈ C.ops k := by
  let F : L.Map ι (Unit ⊕ Unit) := .pair (.ofMatrix (.of fun _ => ℓ)) (.ofMat (.pull fun _ => i))
  have e x y : (F.image A).Rel x y ↔ (fun a => u i (x a)) = y := by
    simp [Lin.Sub.Rel, F, funext_iff, act_apply, Unique.forall_iff]
    exact ⟨fun ⟨v, m, a, b⟩ => by rw [← a, ← b, h.eq m], fun e => ⟨_, h.mem _, h.sum _, e⟩⟩
  refine ⟨⟨fun x a => u i (x a), _, e⟩, ?_, fun _ => rfl⟩
  have : C (F.image A) := Class.HasMap.image (.pair (by simp) (by simp)) c
  unfold Class.HasMap; convert this; ext z
  rw [Lin.Map.mem_graph]; exact (e _ _).symm.trans (iff_of_eq (congrArg (· ∈ _) (Sum.elim_comp_inl_inr z)))

theorem Param.mem_keepers (h : Param A ℓ u) {r} : r ∈ A.stabilizerSubalgebra k ↔ ∀ i, Commute (u i) r :=
  ⟨fun p i => LinearMap.ext fun w => by simpa only [← r.map_smul, ← map_sum r, h.sum, End.mul_apply] using h.eq (p _ (h.mem w)) i, fun c x m => by
    convert h.mem (r (∑ j, ℓ j • x j)) using 2 with i
    rw [← End.mul_apply, c i, End.mul_apply, h.eq m]⟩

theorem Param.keepers_le (h : Param A ℓ u) (G : L.Sub Unit) {w} (m : (fun i => u i w) ∈ G.pow ι) : (fun _ => w) ∈ G :=
  h.sum w ▸ fun_sum_mem fun i _ => G.smul_mem (ℓ i) (mem_pow.1 m i)

variable [Ranked L]

theorem exists_param (r : rk A = 1) (h : ∀ v ∈ A, ∑ i, ℓ i • v i = 0 → v = 0) : ∃ u, Param A ℓ u := by
  let f : A.toSubmodule k →ₗ[k] L.M := (∑ i, ℓ i • .proj i) ∘ₗ Submodule.subtype _
  have top : A.scalarMap₂ (.of fun _ : Unit => ℓ) = ⊤ := eq_of_le_of_rk_le le_top <| by
    rw [rank_scalarMap_eq_of_injOn fun v m e => h v m (by simpa [act_apply] using congrFun e ())]; simp [r]
  let e := LinearEquiv.ofBijective f ⟨(injective_iff_map_eq_zero _).2 fun v e => Subtype.ext (h v v.2 (by simpa [f] using e)), fun w => by
    obtain ⟨v, m, e⟩ := mem_scalarMap.1 (top.ge (mem_top (x := fun _ => w)))
    exact ⟨⟨v, m⟩, by simpa [f, act_apply] using congrFun e ()⟩⟩
  have a v : e v = ∑ i, ℓ i • v.1 i := by change f v = _; simp [f]
  exact ⟨fun i => .proj i ∘ₗ Submodule.subtype _ ∘ₗ e.symm.toLinearMap, fun w => (e.symm w).2, fun w => (a _).symm.trans (e.apply_symm_apply w),
    fun {v} m i => by rw [← a ⟨v, m⟩]; simp⟩

theorem Param.commute (h : Param A ℓ u) (h' : Param B m v) (r : rk (A.tens B) = 1) (i j) : Commute (u i) (v j) := by
  have a {z} (t : z ∈ A.tens B) i j : u i (v j (∑ p : ι × κ, (ℓ p.1 * m p.2) • z p)) = z (i, j) := by
    have := h'.eq (fun_sum_mem (s := .univ) fun a _ => B.smul_mem (ℓ a) ((mem_tens.1 t).2 a)) j
    refine .trans (congrArg _ (.trans (congrArg _ ?_) this)) (h.eq ((mem_tens.1 t).1 j) i)
    simp [Fintype.sum_prod_type_right, Finset.smul_sum, smul_smul, mul_comm]
  have b {z} (t : z ∈ A.tens B) i j : v j (u i (∑ p : ι × κ, (ℓ p.1 * m p.2) • z p)) = z (i, j) := by
    have := h.eq (fun_sum_mem (s := .univ) fun a _ => A.smul_mem (m a) ((mem_tens.1 t).1 a)) i
    refine .trans (congrArg _ (.trans (congrArg _ ?_) this)) (h'.eq ((mem_tens.1 t).2 i) j)
    simp [Fintype.sum_prod_type, Finset.smul_sum, smul_smul]
  obtain ⟨z, p⟩ := exists_param (ℓ := fun p : ι × κ => ℓ p.1 * m p.2) r fun z t e => funext fun ⟨i, j⟩ => by rw [← a t, e]; simp
  ext w; simpa only [p.sum, End.mul_apply] using (a (p.mem w) i j).trans (b (p.mem w) i j).symm

theorem Param.rk_inf_le (h : Param A ℓ u) (G : L.Sub Unit) :
    rk ((A ⊓ G.pow ι).scalarMap₂ (.of fun _ : Unit => ℓ)) = rk (A ⊓ G.pow ι) ∧ (A ⊓ G.pow ι).scalarMap₂ (.of fun _ : Unit => ℓ) ≤ G :=
  ⟨rank_scalarMap_eq_of_injOn fun v m e => funext fun i => by
    have : ∑ j, ℓ j • v j = 0 := by simpa [act_apply] using congrFun e ()
    rw [← h.eq m.1, this]; simp,
  scalarMap_le_iff_le_scalarComap.2 fun v m => by rw [mem_scalarComap, act_eq]; exact fun_sum_mem fun i _ => G.smul_mem (ℓ i) (mem_pow.1 m.2 i)⟩

theorem Param.rk_inf_eq (h : Param A ℓ u) : rk (A ⊓ G.pow ι) = rk G ↔ ∀ i, u i ∈ G.stabilizerSubalgebra k := by
  obtain ⟨r, l⟩ := h.rk_inf_le G
  rw [← r]
  refine ⟨fun e i x m => ?_, fun p => congrArg rk (l.antisymm fun x m => ?_)⟩
  · obtain ⟨v, n, rfl⟩ := mem_scalarMap.1 ((eq_of_le_of_rk_le l e.ge).ge m)
    simpa only [act_apply, Matrix.of_apply, h.eq n.1] using mem_pow.1 n.2 i
  · exact mem_scalarMap.2 ⟨_, ⟨h.mem (x ()), mem_pow.2 fun i => p i x m⟩, by simp [act_eq, h.sum]⟩

end Points.Construction
end GaussianFoundations
