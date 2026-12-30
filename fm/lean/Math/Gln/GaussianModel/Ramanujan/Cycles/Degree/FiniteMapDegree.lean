import Gln.GaussianModel.Ramanujan.Cycles.Degree.DirectImage
import Gln.GaussianModel.Ramanujan.Variety.CechCohomology.HigherDirectImages
import Gln.GaussianModel.Ramanujan.Variety.Dimension.FiniteMaps
import Gln.GaussianModel.Ramanujan.Variety.Dimension.FlatMaps
import Gln.GaussianModel.Ramanujan.Variety.Smooth.Bundles.Rank
import Gln.GaussianModel.Ramanujan.Variety.Points.TensorExactness

noncomputable section
namespace RamanujanBound.Variety
open Function CategoryTheory TensorProduct
variable {k : Type} [Field k] {X Y : Variety k} {x : X.Point} {y : Y.Point} {S : Set X.Point} {F : Type} [AddCommGroup F] [Module X.A F]

theorem FlatOn.mult_tensor [Module.Finite X.A F] (h : X.FlatOn S F) (hx : x ∈ S) : x.mult ((X.A ⧸ x.ideal) ⊗[X.A] F) = x.freeRank F := by
  obtain ⟨u, i⟩ := h.exists_isoOn hx
  rw [← Point.mult_of_isoOn (i.lTensor (X.A ⧸ x.ideal)) rfl,
    Point.mult_congr (finsuppScalarRight X.A X.A _ _ ≪≫ₗ Finsupp.linearEquivFunOnFinite ..), Point.mult, (x.stalkPi fun _ => X.A ⧸ x.ideal).length_eq,
    Module.length_pi_of_fintype]
  simp [Point.length_sheaf]

variable (X S) in
theorem isoOn_generic_mkQ [X.Integral] : X.IsoOn S (Submodule.mkQ X.generic.ideal) :=
  isoOn_mkQ.2 (by simp [(null_submodule.2 X.generic_ideal.le).supp_eq])

private theorem injective_of_square {A P P' N N' : Type} [CommRing A] (T : Submonoid A) [AddCommGroup P] [Module A P] [AddCommGroup P'] [Module A P']
    [AddCommGroup N] [Module A N] [AddCommGroup N'] [Module A N'] {j : P →ₗ[A] P'} {g : N →ₗ[A] N'} [IsLocalizedModule T j] [IsLocalizedModule T g]
    {μ : P' →ₗ[A] N'} {ν : P →ₗ[A] N} (e : μ ∘ₗ j = g ∘ₗ ν) (h : ∀ w, ν w = 0 → ∃ a ∈ T, a • w = 0) : Injective μ := by
  refine IsLocalizedModule.injective_of_map_zero T j fun w z => ?_
  obtain ⟨s, hs⟩ := (IsLocalizedModule.eq_zero_iff T g).1 ((LinearMap.congr_fun e w).symm.trans z)
  obtain ⟨a, n, ha⟩ := h (s.1 • w) (by rw [map_smul]; exact hs)
  exact (IsLocalizedModule.eq_zero_iff T j).2 ⟨⟨a, n⟩ * s, (mul_smul a s.1 w).trans ha⟩

private theorem injective_localised {A R N N' I I' : Type} [CommRing A] [CommRing R] [Algebra A R] (T : Submonoid A) [AddCommGroup N] [Module A N]
    [AddCommGroup N'] [Module A N'] [Module R N'] [IsScalarTower A R N'] [AddCommGroup I] [Module A I] [AddCommGroup I'] [Module A I'] [Module R I']
    [IsScalarTower A R I'] (g : N →ₗ[A] N') [IsLocalizedModule T g] (i : I →ₗ[A] I') [IsLocalizedModule T i] (u : I →ₗ[A] A) (u' : I' →ₗ[R] R)
    (c : ∀ a, u' (i a) = algebraMap A R (u a)) (h : ∀ w, u.rTensor N w = 0 → ∃ a ∈ T, a • w = 0) : Injective (u'.rTensor N') := by
  let π := mapOfCompatibleSMul R A A I' N'
  let μ := ((TensorProduct.lid R N').1 ∘ₗ u'.rTensor N').restrictScalars A ∘ₗ π
  have e : μ ∘ₗ TensorProduct.map i g = g ∘ₗ (TensorProduct.lid A N).1 ∘ₗ u.rTensor N := TensorProduct.ext' fun a m => by simp [μ, π, c]
  suffices Injective μ by
    simp only [μ, LinearMap.coe_comp, LinearMap.coe_restrictScalars] at this
    exact (this.of_comp_right (mapOfCompatibleSMul_surjective R A A I' N')).of_comp
  exact injective_of_square T e fun w z => h w (by simpa using z)

variable [X.Projective] [Y.Projective]

theorem Point.flatOn_of_injOn [Module.Finite X.A F] (h : X.InjOn {x} (x.ideal.subtype.rTensor F)) : X.FlatOn {x} F := by
  rintro x rfl
  have := Module.finitePresentation_of_finite x.Ring (x.Stalk F)
  suffices Module.Free x.Ring (x.Stalk F) from inferInstance
  apply Module.free_of_maximalIdeal_rTensor_injective
  rw [← Localization.AtPrime.map_eq_maximalIdeal]
  exact injective_localised (I := x.ideal) (I' := x.ideal.map (algebraMap X.A x.Ring)) x.ideal.primeCompl (LocalizedModule.mkLinearMap x.ideal.primeCompl F)
    (Algebra.idealMap x.Ring x.ideal) x.ideal.subtype _ (fun _ => rfl) (injOn_iff.1 h x rfl)

theorem Coherent.mult_tensor [X.Integral] (c : X.Coherent F) (h : X.InjOn {x} (x.ideal.subtype.rTensor F)) :
    x.mult ((X.A ⧸ x.ideal) ⊗[X.A] F) = X.generic.mult F := by
  obtain ⟨R, fg, n⟩ := c
  have : Module.Finite X.A R := .of_fg fg
  have i (z) : X.IsoOn {z} R.subtype := isoOn_subtype.2 (by simp [n.supp_eq])
  have flat : X.FlatOn {x} R := Point.flatOn_of_injOn <| .of_comp (g := R.subtype.lTensor X.A) <| by
    simpa using h.comp ((i x).lTensor x.ideal).inj
  rw [← Point.mult_of_isoOn ((i x).lTensor _) rfl, flat.mult_tensor rfl, ← flat.freeRank_of_le rfl (generic_le x),
    ← (flat.generise (T := {X.generic}) (by simp)).mult_tensor rfl, ← Point.mult_of_isoOn ((X.isoOn_generic_mkQ .univ).rTensor R) trivial,
    Point.mult_congr (TensorProduct.lid ..), Point.mult_of_isoOn (i _) rfl]

namespace Map
variable (f : Map Y X) {V V' : Y.Mod}

def degreeAt (y : Y.Point) : ℕ := (f.pt y).mult (f.push y.sheaf)

omit [X.Projective] [Y.Projective] in
theorem injOn_pushMap (u : V ⟶ V') (h : Disjoint S (X.supp (f.push (Mod.ker u)))) : X.InjOn S (f.pushMap u).hom :=
  (ExactOn.of_exact (f.pushMap_exact (u := V.incl u.hom.ker) u.hom.exact_subtype_ker_map)).inj h

omit [X.Projective] [Y.Projective] in
theorem injOn_rTensor_push {U U' : X.Mod} (u : U ⟶ U') (h : X.InjOn S (f.pushMap (Mod.tensorMap (f.pullMap u) (𝟙 V))).hom) :
    X.InjOn S (u.hom.rTensor (f.push V)) := by
  have e : f.projection V U ≫ f.pushMap (Mod.tensorMap (f.pullMap u) (𝟙 V)) = Mod.tensorMap u (𝟙 _) ≫ f.projection V U' := f.push_ext fun v => by
    induction v using TensorProduct.inductionOn with
    | tmul a n => exact (f.fromPush_pushMap _ _).trans ((congrArg _ (f.fromPush_projection V U a n)).trans (f.fromPush_projection V U' (u a) n).symm)
    | add u v a b => simp only [map_add, a, b]
  have j := h.comp (.of_injective (f.projection_bijective V U).1)
  rw [← Mod.hom_comp, e, Mod.hom_comp] at j
  exact j.of_comp

variable [f.Finite]

theorem exists_pow_mem_sup (y : Y.Point) {a : X.A} (h : a ∈ X.irr) : ∃ n : ℕ, f.ring a ^ n ∈ Y.irr ⊔ y.ideal := by
  have A := (f.comp (Y.cutMap y.ideal)).affine_of_finite fun b t => by
    obtain ⟨s, m, n⟩ := y.exists_form
    obtain ⟨i, e⟩ := t _ (Ideal.mem_map_of_mem _ m)
    rw [(mul_eq_zero (M₀ := Y.A ⧸ y.ideal).1 e).resolve_left (pow_ne_zero _ (Ideal.Quotient.eq_zero_iff_mem.not.2 n))]
    exact zero_mem _
  exact (A.out (Ideal.mem_map_of_mem _ h)).imp fun _ => Ideal.mem_quotient_iff_mem_sup.1

theorem null_push_of_over (o : V.Over y) (h : Y.Null V) : X.Null (f.push V) :=
  (f.push V).null_iff.2 <| Set.eq_empty_of_forall_notMem fun x => (f.push V).notMem_supp_of_deg fun g v hv => by
    obtain ⟨s, m, n⟩ := x.exists_form
    obtain ⟨i, e⟩ := f.exists_pow_mem_sup y m
    obtain ⟨j, z⟩ := Ideal.mem_radical_of_pow_mem <|
      sup_le (mem_torsion_iff_radical.1 (h (f.fromPush V v))) (fun a ha => Ideal.le_radical (o.kills a ha _) : y.ideal ≤ _) e
    exact ⟨s.val ^ j, fun m => n (x.isPrime.mem_of_pow_mem j m),
      f.push_eq ((f.push V).smul_mem (X.pow_mem s.mem j) hv) (zero_mem _) (by rwa [map_smulₛₗ, map_pow, map_zero])⟩

theorem same_push_of_over (o : V.Over y) : f.Same (f.push V) V := Tight.same_push <| f.tight_of_support fun P m l =>
  Ideal.map_le_iff_le_comap.2 fun _ h => (f.exists_pow_mem_sup y h).elim fun n e => P.2.mem_of_pow_mem n <|
    sup_le l (fun a ha => Module.annihilator_le_of_mem_support m (Module.mem_annihilator.2 (o.kills a ha)) : y.ideal ≤ _) e

variable [f.Linear]

theorem on_push_of_over (o : V.Over y) : (f.push V).IsCoherentSupportedIn (f.pt '' Y.supp V) :=
  Mod.IsCoherentSupportedIn.of_injOn ⟨o.on.coherent.push_H f 0, o.on.coherent.supp_push_H f 0⟩ (f.pushMap V.toH) <| f.injOn_pushMap _ <| by
    rw [(f.null_push_of_over (o.of_injective (V.incl V.toH.hom.ker) Subtype.val_injective) (null_submodule.2 ker_toH.le)).supp_eq]
    exact Set.disjoint_empty _

theorem on_push_Ici (o : V.Over y) : (f.push V).IsCoherentSupportedIn (.Ici (f.pt y)) :=
  (f.on_push_of_over o).mono (Set.image_subset_iff.2 fun _ m => f.pt_mono (o.on.supp m))

theorem degreeAt_pos (y : Y.Point) : 0 < f.degreeAt y := by
  refine Point.mult_pos (f.on_push_Ici y.over).coherent (fun _ m => ((f.on_push_Ici y.over).supp m).not_gt) (by_contra fun n => ?_)
  have one : (1 : Y.A ⧸ y.ideal) ∈ y.sheaf.deg (f.deg 0) := ⟨_, f.map_mem X.one_mem, by simp⟩
  obtain ⟨s, n, e⟩ := (f.push y.sheaf).notMem_supp.1 n (f.toPush y.sheaf 0 ⟨1, one⟩)
  replace e := congrArg (f.fromPush y.sheaf) e
  rw [map_smulₛₗ, fromPush_toPush, LinearMap.map_zero] at e
  exact n ((f.mem_pt s.mem).2 (by simpa using (Ideal.Quotient.eq_zero_iff_mem.1 e : f.ring s.val * 1 ∈ y.ideal)))

theorem number_map {l : List X.G} (e : y.dim ≤ l.length) : y.number (l.map f.deg) = f.degreeAt y * (f.pt y).number l := by
  rw [degreeAt, ← (f.on_push_Ici y.over).fwdDiff_euler_eq (by rwa [f.dim_pt]), ← (f.same_push_of_over y.over).fwdDiff_euler, map_zero, Point.number]

omit [Y.Projective] in
private theorem over_tensor (U : Y.Mod) [Module.Finite Y.A U] : (U.tensor y.sheaf).Over y := ⟨inferInstance, fun a h v => by
  induction v using TensorProduct.inductionOn with
  | tmul u n => rw [← tmul_smul, y.over.kills a h, tmul_zero]
  | add u v a b => rw [smul_add, a, b, add_zero]⟩

theorem injOn_push_of_over (o : V.Over y) (u : V ⟶ V') (i : Y.InjOn (f.pt ⁻¹' S) u.hom) : X.InjOn S (f.pushMap u).hom :=
  f.injOn_pushMap u <| (Set.disjoint_image_right.2 (injOn_iff_disjoint.1 i)).mono_right
    (f.on_push_of_over (o.of_injective (V.incl u.hom.ker) Subtype.val_injective)).supp

variable [Y.Integral]

theorem euler_pull_eq_tensor (U : X.Mod) [Module.Finite X.A U] : (f.pull U).euler 0 = (U.tensor (f.push Y.generic.sheaf)).euler 0 := by
  have b := (f.same_push_of_over (over_tensor (y := Y.generic) (f.pull U))).euler 0
  have e (V : Y.Mod) : (V.tensor Y.generic.sheaf).euler = V.euler :=
    (Mod.euler_congr (Mod.tensorMap (𝟙 V) (Y.O.toQuot Y.generic.ideal)) ((Y.isoOn_generic_mkQ _).lTensor V)).symm.trans
      (Mod.euler_congr V.tensorRid.hom (.of_bijective (Mod.equiv V.tensorRid).bijective))
  rwa [map_zero, ← Mod.euler_congr (f.projection _ U) (.of_bijective (f.projection_bijective _ U)), e] at b

theorem euler_pull_sheaf [X.Integral] (s : Surjective f.pt) (c : IsMax x) (flat : f.FlatOn (f.pt ⁻¹' {x})) :
    (f.pull x.sheaf).euler 0 = f.degreeAt Y.generic * x.sheaf.euler 0 := by
  have i {U U' : X.Mod} [Module.Finite X.A U] (u : U ⟶ U') (i : Function.Injective u) := f.injOn_rTensor_push (S := {x}) u <|
    f.injOn_push_of_over (over_tensor (y := Y.generic) _) _ ((flat u i).rTensor ((Y.isoOn_generic_mkQ _).flatOn_iff.1 flatOn_of_flat))
  have C := (f.on_push_of_over Y.generic.over).coherent
  rw [f.euler_pull_eq_tensor, degreeAt, f.pt_generic s, ← C.mult_tensor (i (X.O.incl x.ideal) Subtype.val_injective)]
  simpa only [List.foldr_nil, Point.number] using (x.over.on.tensor_right C).fwdDiff_euler_eq (l := []) (Point.dim_eq_zero.2 c).le

end Map
end RamanujanBound.Variety
