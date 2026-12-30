import Gln.GaussianModel.Ramanujan.Cycles.ChernClass
import Gln.GaussianModel.Ramanujan.Variety.Smooth.VectorBundle
import Gln.GaussianModel.Ramanujan.Variety.Points.TensorExactness
import Gln.GaussianModel.Ramanujan.Variety.GradedModule.Basic

noncomputable section
namespace RamanujanBound.Variety
open Function CategoryTheory Test
variable {k : Type} [Field k] {X Y W : Variety k} [X.Projective] [Y.Projective] [W.Projective] {Γ M : Type} [Group Γ] [AddCommGroup M]
  [Module ℂ M] {C : X.Covering Γ} {D : Y.Covering Γ} {E : W.Covering Γ} {ρ : Representation ℂ Γ M} {c : X.Point → M} {V N N' N'' : X.Mod} {j : ℕ} {t : C.Test ρ}
open TensorProduct Covering

theorem IsAdditive.tensor {B : Type*} [AddCommGroup B] {S : Set X.Point} {l : X.Mod → B} (h : IsAdditive S l) (co : X.Coherent N) (fl : X.FlatOn S N) :
    IsAdditive S fun V => l (V.tensor N) := by
  refine ⟨fun {V} n => h.null (V := V.tensor N) n.tensor_left, fun {U V W} f g o i e s => ?_⟩
  refine h.of_exactOn (o.tensor_right co) (Mod.tensorMap f (𝟙 N)) (Mod.tensorMap g (𝟙 N)) (injOn_iff_disjoint.2 ?_) (.of_exact (rTensor_exact N e s))
    (.of_surjective (LinearMap.rTensor_surjective N s))
  exact Set.disjoint_right.2 fun x m _ => (injOn_iff_disjoint.1 (fl.injOn_rTensor (.of_injective i))).notMem_of_mem_right m
    (((o.of_injective f i).tensor_right co).2 (supp_sub _ m))

theorem IsAdditive.of_exactOn_supp {B : Type*} [AddCommGroup B] {S : Set X.Point} {l : X.Mod → B} (h : IsAdditive S l) (o' : N'.IsCoherentSupportedIn S) (o : N.IsCoherentSupportedIn S)
    (o'' : N''.IsCoherentSupportedIn S) (f : N' ⟶ N) (g : N ⟶ N'') (i : X.InjOn S f.hom) (e : X.ExactOn S f.hom g.hom) (s : X.SurjOn S g.hom) : l N = l N' + l N'' := by
  have z {V : X.Mod} (o : V.IsCoherentSupportedIn S) {x} (n : x ∉ S) := notMem_supp_iff_stalk.1 fun m => n (o.2 m)
  refine h.of_exactOn o f g ?_ ?_ ?_ <;> intro x _ <;> by_cases m : x ∈ S
  exacts [i x m, have := z o' m; injective_of_subsingleton _, e x m,
    have := z o m; fun v => by rw [Subsingleton.elim v 0]; exact iff_of_true (map_zero _) ⟨0, map_zero _⟩, s x m, have := z o'' m; surjective_to_subsingleton _]

theorem IsAdditive.of_isoOn_supp {B : Type*} [AddCommGroup B] {S : Set X.Point} {l : X.Mod → B} (h : IsAdditive S l) (o : N.IsCoherentSupportedIn S) (o' : N'.IsCoherentSupportedIn S)
    (f : N ⟶ N') (i : X.IsoOn S f.hom) : l N = l N' := h.of_isoOn o f fun x _ => by
  by_cases m : x ∈ S
  · exact i x m
  have := notMem_supp_iff_stalk.1 fun s => m (o.2 s)
  have := notMem_supp_iff_stalk.1 fun s => m (o'.2 s)
  exact ⟨injective_of_subsingleton _, surjective_to_subsingleton _⟩

namespace Test

theorem times_of (co : X.Coherent N) (fl : X.FlatOn C.Z N) (o : V.IsCoherentSupportedIn (C.dom ρ c)) : times N (C.of ρ c V) = C.of ρ c (V.tensor N) :=
  IsRule.extend_of ⟨fun c => (C.isAdditive_of ρ c).tensor co (fl.mono fun _ => And.left),
    fun a b h h' e => isRule_of.linear a b (h.tensor_right co) (h'.tensor_right co) fun x m => e x (supp_tensor_subset m).1⟩ o

theorem of_tensor_eq {V' : X.Mod} (o : (V.tensor N).IsCoherentSupportedIn (C.dom ρ c)) (e : V ⊗[X.A] N ≃ₗ[X.A] V')
    (h : ∀ a b, ∀ v ∈ V.deg a, ∀ n ∈ N.deg b, e (v ⊗ₜ n) ∈ V'.deg (a + b)) : C.of ρ c (V.tensor N) = C.of ρ c V' := by
  refine (C.isAdditive_of ρ c).of_bijective o ⟨e.toLinearMap, fun {g _} m => ?_⟩ e.bijective
  refine (Submodule.span_le (p := (V'.deg g).comap (e.toLinearMap.restrictScalars k))).2 ?_ m
  rintro _ ⟨a, b, v, hv, n, hn, rfl, rfl⟩
  exact h a b v hv n hn

@[simp] theorem times_O : (times X.O : Module.End ℂ (C.Test ρ)) = 1 := hom_ext fun _ V _ o =>
  (times_of .of_finite flatOn_of_flat o).trans <| of_tensor_eq (o.tensor_right .of_finite) (TensorProduct.rid X.A V) fun _ _ _ a _ b => V.smul_mem' b a

section
variable (co : X.Coherent N) (fl : X.FlatOn C.Z N)
include co fl

theorem times_twist (g : X.G) (t : C.Test ρ) : times N (twist g t) = twist g (times N t) := by
  refine induction (by simp) (fun _ _ p q => by simp [p, q]) (fun c _ V _ _ o => ?_) t
  rw [twist_of o, times_of co fl o, times_of co fl (o.twist g), twist_of (o.tensor_right co)]
  exact of_tensor_eq (V' := (V.tensor N).twist g) ((o.twist g).tensor_right co) (.refl ..) fun _ _ _ a _ b => V.tmul_mem N a b

theorem times_chern (g : X.G) (t : C.Test ρ) : times N (chern g t) = chern g (times N t) := map_chern _ (times_twist co fl g) t

theorem times_twisted (g : X.G) : (times (N.twist g) : Module.End ℂ (C.Test ρ)) = twist g * times N := hom_ext fun c V _ o => by
  rw [Module.End.mul_apply, times_of co fl o, times_of (N := N.twist g) co fl o, twist_of (o.tensor_right co)]
  exact of_tensor_eq (N := N.twist g) (V' := (V.tensor N).twist g) (o.tensor_right co) (.refl ..) fun _ _ _ a _ b => V.tmul_mem N a b

theorem times_mem_below (h : t ∈ C.below ρ j) : times N t ∈ C.below ρ j := by
  refine (Submodule.span_le (p := (C.below ρ j).comap (times N))).2 ?_ h
  rintro _ ⟨c, V, h, d, rfl⟩
  simpa [times_of co fl h] using of_mem_below (h.tensor_right co) fun x m => d x (supp_tensor_subset m).1

theorem times_congr (co' : X.Coherent N') (f : N ⟶ N') (i : X.IsoOn C.Z f.hom) : (times N : Module.End ℂ (C.Test ρ)) = times N' :=
  hom_ext fun c V _ o => by
    rw [times_of co fl o, times_of co' (i.flatOn_iff.1 fl) o]
    exact (C.isAdditive_of ρ c).of_isoOn_supp (o.tensor_right co) (o.tensor_right co') (Mod.tensorMap (𝟙 V) f) ((i.lTensor V).mono fun _ => And.left)

theorem times_exact (co' : X.Coherent N') (co'' : X.Coherent N'') (fl'' : X.FlatOn C.Z N'') (f : N' ⟶ N) (g : N ⟶ N'') (i : X.InjOn C.Z f.hom)
    (e : X.ExactOn C.Z f.hom g.hom) (s : X.SurjOn C.Z g.hom) : (times N : Module.End ℂ (C.Test ρ)) = times N' + times N'' := hom_ext fun c V _ o => by
  have l : C.dom ρ c ⊆ C.Z := fun _ => And.left
  rw [LinearMap.add_apply, times_of co fl o, times_of co' (fl.kernel fl'' i e s) o, times_of co'' fl'' o]
  exact (C.isAdditive_of ρ c).of_exactOn_supp (o.tensor_right co') (o.tensor_right co) (o.tensor_right co'') (Mod.tensorMap (𝟙 V) f)
    (Mod.tensorMap (𝟙 V) g) ((fl''.injOn_lTensor_of_coker i e s).mono l) ((e.lTensor V s).mono l) ((s.lTensor V).mono l)

variable (co' : X.Coherent N') (fl' : X.FlatOn C.Z N')
include co' fl'

theorem times_comm (t : C.Test ρ) : times N' (times N t) = times N (times N' t) := by
  refine induction (by simp) (fun _ _ p q => by simp [p, q]) (fun c _ V _ _ o => ?_) t
  rw [times_of co fl o, times_of co' fl' o, times_of co fl (o.tensor_right co'), times_of co' fl' (o.tensor_right co)]
  refine of_tensor_eq (V' := (V.tensor N').tensor N) ((o.tensor_right co).tensor_right co') (rightComm X.A V N N') fun a b v m n hn => ?_
  refine (Submodule.span_le (p := (((V.tensor N').tensor N).deg (a + b)).comap
    (((rightComm X.A V N N').toLinearMap ∘ₗ (TensorProduct.mk X.A _ _).flip n).restrictScalars k))).2 ?_ m
  rintro _ ⟨a, b, v, hv, w, hw, rfl, rfl⟩
  exact (V.tensor N').tmul_mem N (V.tmul_mem N' hv hn rfl) hw

theorem times_tensor : (times (N.tensor N') : Module.End ℂ (C.Test ρ)) = times N * times N' := hom_ext fun c V _ o => by
  rw [Module.End.mul_apply, ← times_comm co fl co' fl', times_of co fl o, times_of co' fl' (o.tensor_right co),
    times_of (N := N.tensor N') (co.tensor co') (fl.tensor fl') o]
  refine (of_tensor_eq (V' := V.tensor (N.tensor N')) ((o.tensor_right co).tensor_right co') (TensorProduct.assoc X.A V N N') fun a b v m n hn => ?_).symm
  refine (Submodule.span_le (p := ((V.tensor (N.tensor N')).deg (a + b)).comap
    (((TensorProduct.assoc X.A V N N').toLinearMap ∘ₗ (TensorProduct.mk X.A _ _).flip n).restrictScalars k))).2 ?_ m
  rintro _ ⟨a, b, v, hv, w, hw, rfl, rfl⟩
  exact V.tmul_mem (N.tensor N') hv (N.tmul_mem N' hw hn rfl)

end

theorem times_pi {ι : Type} [Fintype ι] {N : ι → X.Mod} (co : ∀ i, X.Coherent (N i)) (fl : ∀ i, X.FlatOn C.Z (N i)) :
    (times (.pi N) : Module.End ℂ (C.Test ρ)) = ∑ i, times (N i) := hom_ext fun c V _ o => by
  classical
  simp only [LinearMap.sum_apply, times_of (co _) (fl _) o]
  rw [times_of (N := .pi N) (.pi co) (.pi fl) o, ← (C.isAdditive_of ρ c).pi fun i => o.tensor_right (co i)]
  exact of_tensor_eq (N := .pi N) (V' := .pi fun i => V.tensor (N i)) (o.tensor_right (.pi co)) (piRight X.A X.A V fun i => N i)
    fun _ _ _ a _ b i m => V.tmul_mem (N i) a (b i m)

theorem times_free {ι : Type} [Fintype ι] (d : ι → X.G) : (times (X.free d) : Module.End ℂ (C.Test ρ)) = ∑ i, twist (d i) := by
  let e := Finsupp.linearEquivFunOnFinite X.A X.A ι
  rw [times_congr (N := X.free d) (N' := .pi fun i => X.O.twist (d i)) .of_finite flatOn_of_flat .of_finite
    ⟨e.toLinearMap, fun m i _ => (Submodule.mem_iInf _).1 m i⟩ (.of_bijective e.bijective), times_pi (fun _ => .of_finite) fun _ => flatOn_of_flat]
  simp [times_twisted (N := X.O) .of_finite flatOn_of_flat]

theorem times_sub_mem [Module.Finite X.A N] (fl : X.FlatOn C.Z N) {r : ℕ} (rk : ∀ x ∈ C.Z, x.freeRank N = r) (h : t ∈ C.below ρ (j + 1)) :
    times N t - r • t ∈ C.below ρ j := by
  suffices C.below ρ (j + 1) ≤ (C.below ρ j).comap (times N - r • 1 : Module.End ℂ (C.Test ρ)) from this h
  refine below_le fun x z l m => below_mono (Nat.le_of_lt_succ l) (?_ : times N (C.gen ρ x m) - r • C.gen ρ x m ∈ _)
  obtain ⟨s, n, ⟨F⟩⟩ := rk x z ▸ fl.exists_frame z
  have key {c} {V : X.Mod} (d : x ∈ C.dom ρ c) (o : V.Over x) : times N (C.of ρ c V) - ∑ i, twist (-F.deg i) (C.of ρ c V) ∈ C.below ρ x.dim := by
    simp only [times_of .of_finite fl (o.on_dom d), twist_of (o.on_dom d)]
    rw [← (C.isAdditive_of ρ c).pi fun i => (o.on_dom d).twist _]
    let f : (Fin r → V) →ₗ[X.A] V ⊗[X.A] N := ∑ i, (TensorProduct.mk X.A V N).flip (F.vec i) ∘ₗ .proj i
    let g : V ⊗[X.A] N →ₗ[X.A] Fin r → V := .pi fun i => (TensorProduct.rid X.A V).toLinearMap ∘ₗ (F.coord i).lTensor V
    have a v : g (f v) = s.val • v := funext fun i => by
      simpa [f, g, F.coord_self] using Fintype.sum_eq_single (f := fun j => F.coord i (F.vec j) • v j) i fun j h => by simp [F.coord_ne h.symm]
    have b : f ∘ₗ g = s.val • .id := ext' fun v w => by simpa [f, g, tmul_sum] using congrArg (v ⊗ₜ[X.A] ·) (F.sum_coord w)
    refine of_sub_of_mem (V := .pi fun i => V.twist (-F.deg i)) d (.pi fun i => o.on.twist _) (o.on.tensor_right .of_finite) ⟨f, fun {e v} h => ?_⟩
      fun y (e : y = x) => ⟨Point.injective_iff.2 fun v (h : f v = 0) => ⟨s.val, e ▸ n, by rw [← a, h, map_zero]⟩,
        Point.surjective_iff.2 fun v => ⟨s.val, e ▸ n, _, LinearMap.congr_fun b v⟩⟩
    rw [LinearMap.sum_apply]
    exact sum_mem fun i _ => V.tmul_mem N (g := e + -F.deg i) (h i trivial) (F.vec_mem i)
  simpa [← gen_eq_of z] using add_mem (key (mem_dom_spread z m) x.over) (sum_mem (t := .univ) fun i _ => twist_gen_sub (C := C) (ρ := ρ) (-F.deg i) x m)

end Test
end RamanujanBound.Variety
