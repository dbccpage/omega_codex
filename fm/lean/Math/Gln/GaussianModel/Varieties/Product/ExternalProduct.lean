import Gln.GaussianModel.Varieties.Product.KernelMatrices
import Gln.GaussianModel.Varieties.CycleClasses.Convolution

noncomputable section

set_option backward.isDefEq.respectTransparency false
namespace GaussianVarieties.Product
open GaussianCohomology GaussianFoundations.Laurent RamanujanBound RamanujanBound.Variety TensorProduct Function Jets GaussianVarieties.Class CategoryTheory
open scoped GaussianVarieties.Class.Scalars GaussianCohomology.ClassSpace

variable {R ι σ : Type} [OpField R] [Algebra Qbar R] [Fintype ι] [DecidableEq ι] {X Y Z : Variety Qbar} (M : X.Rep R) (F : Y.Mod)

abbrev ordinary : Y.Rep Qbar := ⟨F, Algebra.ofId .., fun c _ _ => Submodule.smul_mem _ c⟩

def ext : (X.prod Y).Rep R := (M.pull (X.fst Y)).tensor ((X.snd Y).pull F)

def extEquiv : M ⊗[Qbar] F ≃ₗ[R] ext M F :=
  let μ : M ⊗[Qbar] F ≃+ ext M F := (M.isBox F).equiv.toAddEquiv
  μ.toLinearEquiv fun r z => z.inductionOn (fun m f => congrArg (fun m : M.pull (X.fst Y) => m ⊗ₜ[(X.prod Y).A] (X.snd Y).toPull F f) (M.act_toPull _ r m).symm)
    fun _ _ a b => by simp only [smul_add, map_add, a, b]

theorem ext_left (a : X.A) (m f) : extEquiv M F ((a • m) ⊗ₜ f) = (X.fst Y).ring a • extEquiv M F (m ⊗ₜ f) := (M.isBox F).smul_left a m f

theorem ext_right (a : Y.A) (m f) : extEquiv M F (m ⊗ₜ (a • f)) = (X.snd Y).ring a • extEquiv M F (m ⊗ₜ f) := (M.isBox F).smul_right a m f

variable {M F} in
theorem ext_mem {g h m f} (a : m ∈ M.deg g) (b : f ∈ F.deg h) : extEquiv M F (m ⊗ₜ f) ∈ (ext M F).deg (g, h) := (M.isBox F).mem a b

variable {M F} in
theorem good_ext {g h} (a : M.Good g) (b : F.Good h) : (ext M F).Good (g, h) := (M.isBox F).good a b

attribute [irreducible] ext extEquiv

theorem boxes_ext : (scalars Qbar R).Boxes M (ordinary F) (ext M F) fun m f => extEquiv M F (m ⊗ₜ f) := by
  refine ⟨⟨⟨by simp [add_tmul], by simp [tmul_add], fun r m f => map_smul (extEquiv M F) r (m ⊗ₜ f), fun c m f => ?_⟩, fun T _ _ f h => ?_,
    fun A e => (extEquiv M F).surjective.forall.2 fun z => z.inductionOn e (by simp +contextual [add_mem])⟩, ext_left M F, ext_right M F, ext_mem⟩
  · exact (congrArg _ ((tmul_smul c m (show F from f)).trans (algebraMap_smul R ..).symm)).trans (map_smul ..)
  let g : M ⊗[Qbar] F →+ T := liftAddHom (.mk' (fun m => .mk' (f m) (h.2 m)) fun _ _ => AddMonoidHom.ext (h.1 _ _)) fun c m n =>
    (congrArg (f · n) (algebraMap_smul R c m).symm).trans ((h.3 _ m n).trans (h.4 c m n).symm)
  exact ⟨(⟨g, fun r z => z.inductionOn (h.3 r) (by simp +contextual)⟩ : _ →ₗ[R] T) ∘ₗ (extEquiv M F).symm.toLinearMap, fun _ _ => congrArg g (LinearEquiv.symm_apply_apply ..)⟩

theorem like_ordinary : (F.times Qbar Qbar).Like (ordinary F) :=
  Rep.like_of_isoOn (E := F.times Qbar Qbar) ⟨⟨(AlgebraTensorModule.rid Qbar Y.A F).toLinearMap, fun m => Mod.times_induction m (fun _ m c => Submodule.smul_mem _ c m)
    fun _ _ a b => by rw [map_add]; exact add_mem a b⟩, fun c z => TensorProduct.inductionOn z (fun f r => mul_smul c r f) fun _ _ a b => by simp only [map_add, a, b]⟩
    (.of_bijective (AlgebraTensorModule.rid Qbar Y.A F).bijective)

section
variable [X.Projective] [Y.Projective] [Module.Finite Y.A F]

instance : Spaced (ordinary F) := ⟨fun g => Rep.Space.congr (A := F.deg g) ⟨Module.Finite.iff_fg.2 (F.fg_deg g), inferInstance⟩
  { toFun m := ⟨m.1, m.2⟩, invFun m := ⟨m.1, m.2⟩, map_add' _ _ := rfl, map_smul' _ _ := rfl }⟩

instance [Spaced M] : Spaced (ext M F) := Boxes.spaced (boxes_ext M F)

variable {M} in
theorem cl_ext (s : M.IsSheaf) : (ext M F).IsSheaf ∧ (ext M F).cl = M.cl ⊠ ClassSpace.ord R F := by
  have c : Y.Coherent F := .of_finite
  have t := (like_ordinary F).isSheaf (Rep.isSheaf_times (R := Qbar) Qbar c)
  refine ⟨(boxes_ext M F).like_box.isSheaf (ClassSpace.isSheaf_box (scalars Qbar R) s t), ?_⟩
  rw [← (boxes_ext M F).cl s t, ← (like_ordinary F).cl, ClassSpace.box_of_lies _ (Set.disjoint_empty .univ) (fun _ => Nominal.lies _) fun _ => .of_fixed (by simp [scalars])]
  exact congr($(ClassSpace.map_id M.cl) ⊠ $(ClassSpace.map_ord _ c))

end

variable (g : X.G)

variable (ι) in
def unfold : (ι → M.Part g) ⊗[Qbar] F →ₗ[R] ι → ext M F :=
  .pi fun v => (extEquiv M F).toLinearMap ∘ₗ AlgebraTensorModule.rTensor Qbar F ⟨⟨fun t => (t v).1, fun _ _ => rfl⟩, fun _ _ => rfl⟩

variable (ι) in
def fold : (ι → ext M F) →ₗ[R] (ι → M.Part g) ⊗[Qbar] F :=
  ∑ v, AlgebraTensorModule.rTensor Qbar F (.single R (fun _ => M.Part g) v ∘ₗ M.component g) ∘ₗ (extEquiv M F).symm.toLinearMap ∘ₗ .proj v

@[simp] theorem unfold_tmul (t f v) : unfold ι M F g (t ⊗ₜ f) v = extEquiv M F ((t v).1 ⊗ₜ f) := rfl

@[simp] theorem fold_unfold (s) : fold ι M F g (unfold ι M F g s) = s := by
  have (m : M.Part g) : M.component g m.1 = m := Rep.Part.ext (M.proj_of_mem m.2)
  exact s.inductionOn (by simp [fold, this, ← sum_tmul, Finset.univ_sum_single]) (by simp +contextual)

theorem mem_unfold {d} {z : ι → ext M F} : (∀ v, z v ∈ (ext M F).deg (g, d)) ↔ ∃ s : _ ⊗[Qbar] F.deg d, unfold ι M F g (onto R _ (F.deg d).subtype s) = z := by
  refine ⟨fun h => (isTensor_pi fun _ : ι => (boxes_ext M F).part g d).span ((unfold ι M F g ∘ₗ onto R _ (F.deg d).subtype).range.comap
    (⟨⟨fun z v => (z v).1, fun _ _ => rfl⟩, fun _ _ => rfl⟩ : (ι → (ext M F).Part (g, d)) →ₗ[R] ι → ext M F)) (fun t f => ⟨t ⊗ₜ ⟨f.1, f.2⟩, rfl⟩) fun v => ⟨_, h v⟩, ?_⟩
  rintro ⟨s, rfl⟩ v
  exact s.inductionOn (fun t f => ext_mem (t v).2 f.2) (by simp +contextual [add_mem])

variable {x : Y.System σ} {tw : ℕ → ℤ} (L : Cx x.scale tw) (q : Map Z Y)

theorem maps_along {κ μ : Type} {a b} {f : Matrix κ μ Y.A} (h : x.scale.Maps a b f) : (x.along q).scale.Maps a b (f.map q.ring) :=
  maps_iff.2 fun i j => map_zsmul q.deg .. ▸ q.map_mem (h i j)

abbrev along : Cx (x.along q).scale tw := ⟨L.V, fun p => (L.d p).map q.ring, fun p => maps_along q (L.maps p), fun p => by rw [← Matrix.map_mul, L.d_d]; simp⟩

variable {L}

theorem split_along {c n} (h : L.Split c n) : (along L q).Split c n := fun j =>
  have ⟨h, m, e⟩ := h j
  ⟨fun p => (h p).map q.ring, fun p => maps_along q (m p), fun p l => by simpa [Scale.pow, Matrix.map_add, System.along] using congr($(e p l).map q.ring)⟩

theorem presents_along {v} (h : L.Presents F v) : (along L q).Presents (q.pull F) (q.toPull F <| v ·) := by
  let _ := q.ring.toAlgebra
  let i (p) := piScalarRight Y.A Z.A Z.A (L.V p)
  let π : (term (plain Y) L 0).toMod ⟶ F := ⟨Fintype.linearCombination Y.A v, fun m => Submodule.sum_mem _ fun j _ => F.smul_mem' (Mod.mem_pi.1 m j) (h.mem j) (by module)⟩
  have d : (step (plain Y) L 0).mod.hom = (L.d 0).vecMulLinear := LinearMap.ext fun m => funext fun j => (mulMat_apply ..).trans (Finset.sum_congr rfl fun _ _ => mul_comm (G := Y.A) ..)
  have ex := ExactOn.pull q (u := (step (plain Y) L 0).mod) (v := π) (d ▸ h.exact) h.onto
  have a : ((L.d 0).map q.ring).vecMulLinear ∘ₗ (i 1).1 = (i 0).1 ∘ₗ (L.d 0).vecMulLinear.baseChange Z.A := AlgebraTensorModule.ext fun r m => funext fun j => by
    simp [i, Matrix.vecMul, dotProduct, Algebra.smul_def, Finset.sum_mul, mul_right_comm, RingHom.algebraMap_toAlgebra]
  have b : Fintype.linearCombination Z.A (fun j => (1 : Z.A) ⊗ₜ[Y.A] v j) ∘ₗ (i 0).1 = .id ∘ₗ (Fintype.linearCombination Y.A v).baseChange Z.A :=
    AlgebraTensorModule.ext fun r m => by simp [i, Fintype.linearCombination_apply, tmul_sum, smul_tmul']
  have iso (p) : Z.IsoOn .univ (i p).1 := .of_bijective (i p).bijective
  have one : Z.IsoOn .univ (.id : Z.A ⊗[Y.A] F →ₗ[Z.A] _) := .of_bijective bijective_id
  rw [d] at ex
  exact ⟨fun j => map_zsmul q.deg .. ▸ q.toPull_mem (h.mem j), fun r => by simpa using congr(q.toPull F $(h.zero r)),
    (surjOn_congr (iso 0).surj one b).1 (SurjOn.pull q (u := π) h.onto), (exactOn_congr (iso 1).surj (iso 0) one.inj a b).1 ex⟩

end GaussianVarieties.Product
