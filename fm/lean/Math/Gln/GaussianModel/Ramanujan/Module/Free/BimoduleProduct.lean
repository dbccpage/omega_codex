import Gln.GaussianModel.Ramanujan.Module.Free.TotalModule

noncomputable section
namespace RamanujanBound.Free
open CategoryTheory Axes MvPolynomial Function TensorProduct Tot

variable {G B σ : Type} [AddCommGroup G] [DecidableEq G] [Ring B] [SetLike σ B] [AddSubgroupClass σ B] {𝒜 : G → σ} [GradedRing 𝒜]
  {G' B' σ' : Type} [AddCommGroup G'] [DecidableEq G'] [Ring B'] [SetLike σ' B'] [AddSubgroupClass σ' B'] {𝒜' : G' → σ'} [GradedRing 𝒜']
  {p r : ℕ} {R : Type} [Ring R] [Algebra (ZMod p) R] {M N P : GradedModules r R} {a b : G} {n : ℤ} {V W U Z : Type}
  [AddCommGroup V] [Module (Poly p r) V] [AddCommGroup W] [Module (Poly p r) W] [AddCommGroup U] [Module (Poly p r) U] [AddCommGroup Z]

@[elab_as_elim] theorem tensor_induction {C : Tot p M ⊗[Poly p r] V → Prop} (tmul : ∀ n m v, C (of p M n m ⊗ₜ v))
    (add : ∀ x y, C x → C y → C (x + y)) (z) : C z := by
  induction z with
  | add x y a b => exact add x y a b
  | tmul m v => exact Tot.induction (tmul · · v) (fun x y a b => by simpa only [add_tmul] using add _ _ a b) m

def both (f : M ⟶ N) (u : V →ₗ[Poly p r] W) : Tot p M ⊗[Poly p r] V →ₗ[R] Tot p N ⊗[Poly p r] W where
  toFun := TensorProduct.map (Tot.map p f) u
  map_add' := map_add _
  map_smul' c z := by
    induction z using tensor_induction with
    | tmul n m v => simp only [smul_tmul', map_tmul, Tot.map_smul', RingHom.id_apply]
    | add x y a b => simp only [smul_add, map_add, a, b]

@[simp] theorem both_tmul (f : M ⟶ N) (u : V →ₗ[Poly p r] W) (m v) : both f u (of p M n m ⊗ₜ v) = of p N n (f.app n m) ⊗ₜ u v :=
  congrArg (· ⊗ₜ u v) (map_of f m)

theorem both_id (u : V →ₗ[Poly p r] W) (z) : both (𝟙 M) u z = u.lTensor _ z := by
  induction z using tensor_induction <;> simp [*]

theorem exists_balanced (f : ∀ n, M.obj n →+ V →+ Z) (h : ∀ i n m v, f (n + 1) (M.act n _ (X i) m) v = f n m (red p (X i) • v)) :
    ∃ F : Tot p M ⊗[Poly p r] V →+ Z, ∀ n m v, F (of p M n m ⊗ₜ v) = f n m v := by
  refine ⟨liftAddHom (desc p M f) fun x m v => ?_, by simp⟩
  obtain ⟨x, rfl⟩ := red_surjective p x
  induction x using MvPolynomial.induction_on generalizing m v with
  | C c => simp only [eq_intCast, map_intCast, Int.cast_smul_eq_zsmul, map_zsmul, AddMonoidHom.zsmul_apply]
  | add x y hx hy => simp only [add_smul, map_add, AddMonoidHom.add_apply, hx, hy]
  | mul_X x i hx =>
    rw [map_mul, mul_smul, hx, mul_comm, mul_smul]
    induction m using Tot.induction with
    | of n m => rw [X_smul rfl, desc_of, desc_of, h]
    | add x y a b => simp only [smul_add, map_add, AddMonoidHom.add_apply, a, b]

variable (𝒜 p r V) in
structure Factor where
  act : B →+* Module.End (Poly p r) V
  deg : G → ℤ → Set V
  mem {a b : G} {n : ℤ} {x : B} {v : V} : x ∈ 𝒜 (b - a) → v ∈ deg a n → act x v ∈ deg b n

namespace Factor
variable (K : Factor 𝒜 p r V) (L : Factor 𝒜' p r W) {c : G'}

variable (M) in
def piece (g : G) : Submodule R (Tot p M ⊗[Poly p r] V) where
  __ := AddSubmonoid.closure {z | ∃ n m, ∃ v ∈ K.deg g n, of p M n m ⊗ₜ[Poly p r] v = z}
  smul_mem' c z h := by
    refine (AddSubmonoid.closure_le (S := (AddSubmonoid.closure _).comap (DistribSMul.toAddMonoidHom _ c))).2 ?_ h
    rintro _ ⟨n, m, v, hv, rfl⟩
    exact AddSubmonoid.subset_closure ⟨n, c • m, v, hv, by simp [smul_tmul']⟩

theorem tmul_mem (m) {v} (h : v ∈ K.deg a n) : of p M n m ⊗ₜ v ∈ K.piece M a := AddSubmonoid.subset_closure ⟨n, m, v, h, rfl⟩

variable {K} in
@[elab_as_elim] theorem piece_induction {C : ∀ z, z ∈ K.piece M a → Prop} (zero : C 0 (zero_mem _))
    (tmul : ∀ n m v (h : v ∈ K.deg a n), C _ (K.tmul_mem m h)) (add : ∀ x y hx hy, C x hx → C y hy → C _ (add_mem hx hy)) {z} (h) : C z h :=
  AddSubmonoid.closure_induction (motive := C) (by rintro _ ⟨n, m, v, hv, rfl⟩; exact tmul n m v hv) zero add h

variable {K L} in
theorem both_mem (f : M ⟶ N) {u : V →ₗ[Poly p r] W} (h : ∀ n, ∀ v ∈ K.deg a n, u v ∈ L.deg c n) (z) (hz : z ∈ K.piece M a) :
    both f u z ∈ L.piece N c := by
  induction hz using piece_induction with
  | zero => rw [map_zero]; exact zero_mem _
  | tmul n m v hv => rw [both_tmul]; exact L.tmul_mem _ (h n v hv)
  | add x y _ _ a b => rw [map_add]; exact add_mem a b

variable (M) in
def obj : GrMod 𝒜 (ModuleCat.{0} R) :=
  .mk' (fun g => .of R (K.piece M g)) (fun _ _ x hx => ModuleCat.ofHom ((both (𝟙 M) (K.act x)).restrict (both_mem _ fun _ _ => K.mem hx)))
    (fun a b x y _ _ => ModuleCat.hom_ext <| LinearMap.ext fun z => Subtype.ext <| by
      change both _ _ z.1 = both _ _ z.1 + both _ _ z.1
      simp [both_id])
    (fun a _ => ModuleCat.hom_ext <| LinearMap.ext fun z => Subtype.ext <| by
      change both _ _ z.1 = z.1
      simp [both_id, Module.End.one_eq_id])
    fun a b c x y _ _ _ => ModuleCat.hom_ext <| LinearMap.ext fun z => Subtype.ext <| by
      change both _ _ z.1 = both _ _ (both _ _ z.1)
      simp [both_id, LinearMap.lTensor_mul]

variable (R) in
def tensorFunctor₂ : GradedModules r R ⥤ GrMod 𝒜 (ModuleCat.{0} R) where
  obj := K.obj
  map f := ⟨fun a => ModuleCat.ofHom ((both f .id).restrict (both_mem (K := K) (L := K) f fun _ _ => id)), fun a b x =>
    ModuleCat.hom_ext <| LinearMap.ext fun ⟨z, h⟩ => Subtype.ext <| by
      change both f .id (both _ _ z) = both _ _ (both f .id z)
      clear h; induction z using tensor_induction <;> simp [*]⟩
  map_id M := GrMod.hom_ext fun a => ModuleCat.hom_ext <| LinearMap.ext fun ⟨z, _⟩ => Subtype.ext <| by
    change both _ _ z = z
    simp [both_id]
  map_comp f g := GrMod.hom_ext fun a => ModuleCat.hom_ext <| LinearMap.ext fun ⟨z, h⟩ => Subtype.ext <| by
    change both _ _ z = both g _ (both f _ z)
    clear h; induction z using tensor_induction <;> simp [*]

variable (M) in
def val (g : G) : ((K.tensorFunctor₂ R).obj M).obj g →ₗ[R] Tot p M ⊗[Poly p r] V := (K.piece M g).subtype

variable (M) in
def tm {v : V} (h : v ∈ K.deg a n) : M.obj n →ₗ[R] ((K.tensorFunctor₂ R).obj M).obj a where
  toFun m := ⟨_, K.tmul_mem m h⟩
  map_add' x y := Subtype.ext <| show _ ⊗ₜ _ = _ ⊗ₜ _ + _ ⊗ₜ _ by rw [map_add, add_tmul]
  map_smul' c x := Subtype.ext <| show _ ⊗ₜ _ = c • _ ⊗ₜ _ by rw [map_smul, smul_tmul']

variable {K L}

theorem val_injective : Injective (K.val M a) := Subtype.val_injective

theorem val_mem (z) : K.val M a z ∈ K.piece M a := z.2

theorem exists_val {z} (h : z ∈ K.piece M a) : ∃ y, K.val M a y = z := ⟨⟨z, h⟩, rfl⟩

@[simp] theorem val_tensorElement {v : V} (h : v ∈ K.deg a n) (m) : K.val M a (K.tm M h m) = of p M n m ⊗ₜ v := rfl

@[simp] theorem val_map (f : M ⟶ N) (z) : K.val N a (((K.tensorFunctor₂ R).map f).app a z) = both f .id (K.val M a z) := rfl

theorem val_act {x : B} (hx : x ∈ 𝒜 (b - a)) (z) : K.val M b (((K.tensorFunctor₂ R).obj M).act a b x z) = (K.act x).lTensor _ (K.val M a z) :=
  (both_id _ _).trans (by rw [DirectSum.decompose_of_mem_same 𝒜 hx]; rfl)

@[elab_as_elim] theorem induction {C : ((K.tensorFunctor₂ R).obj M).obj a → Prop} (zero : C 0) (tm : ∀ n m v (h : v ∈ K.deg a n), C (K.tm M h m))
    (add : ∀ x y, C x → C y → C (x + y)) (z) : C z :=
  piece_induction (C := fun z h => C ⟨z, h⟩) zero tm (fun x y hx hy => add ⟨x, hx⟩ ⟨y, hy⟩) z.2

variable (K L M) in
def app (u : V →ₗ[Poly p r] W) (h : ∀ n, ∀ v ∈ K.deg a n, u v ∈ L.deg c n) : ((K.tensorFunctor₂ R).obj M).obj a ⟶ ((L.tensorFunctor₂ R).obj M).obj c :=
  ModuleCat.ofHom ((both (𝟙 M) u).restrict (both_mem _ h))

@[simp] theorem val_app (u : V →ₗ[Poly p r] W) (h : ∀ n, ∀ v ∈ K.deg a n, u v ∈ L.deg c n) (z) :
    L.val M c (app M K L u h z) = u.lTensor _ (K.val M a z) := both_id ..

attribute [irreducible] tensorFunctor₂ val tm app

theorem hom_ext_tensorElement {Z : ModuleCat R} {f g : ((K.tensorFunctor₂ R).obj M).obj a ⟶ Z} (h : ∀ n m v (h : v ∈ K.deg a n), f (K.tm M h m) = g (K.tm M h m)) : f = g :=
  ModuleCat.hom_ext <| LinearMap.ext <| induction (by simp only [map_zero]) h fun x y a b => by simp only [map_add, a, b]

@[simp] theorem map_tensorElement (f : M ⟶ N) {v : V} (h : v ∈ K.deg a n) (m) : ((K.tensorFunctor₂ R).map f).app a (K.tm M h m) = K.tm N h (f.app n m) :=
  val_injective (by simp)

theorem act_tensorElement {x : B} (hx : x ∈ 𝒜 (b - a)) {v : V} (h : v ∈ K.deg a n) (m) :
    ((K.tensorFunctor₂ R).obj M).act a b x (K.tm M h m) = K.tm M (K.mem hx h) m := val_injective (by simp [val_act hx])

@[simp] theorem app_tensorElement (u : V →ₗ[Poly p r] W) (e : ∀ n, ∀ v ∈ K.deg a n, u v ∈ L.deg c n) {v : V} (h : v ∈ K.deg a n) (m) :
    app M K L u e (K.tm M h m) = L.tm M (e n v h) m := val_injective (by simp)

instance : (K.tensorFunctor₂ R).Additive := ⟨GrMod.hom_ext fun _ => hom_ext_tensorElement (by simp)⟩

theorem exists_desc {Z : ModuleCat R} (f : ∀ n, V →+ (M.obj n ⟶ Z)) (h : ∀ i n v, M.act n _ (X i) ≫ f (n + 1) v = f n (red p (X i) • v)) (a : G) :
    ∃ F : ((K.tensorFunctor₂ R).obj M).obj a ⟶ Z, ∀ n m v (h : v ∈ K.deg a n), F (K.tm M h m) = f n v m := by
  obtain ⟨F, e⟩ := exists_balanced (p := p) (M := M) (fun n => (AddMonoidHom.mk' (fun v => (f n v).hom.toAddMonoidHom) fun _ _ => by ext; simp).flip)
    fun i n m v => congr($(h i n v) m)
  replace e (n m v) : F (of p M n m ⊗ₜ v) = f n v m := e n m v
  refine ⟨ModuleCat.ofHom ⟨⟨fun z => F (K.val M a z), by simp⟩, fun c z => ?_⟩, fun n m v h => (congrArg F (val_tensorElement h m)).trans (e ..)⟩
  induction z using induction with
  | zero => simp
  | tm n m v h => simp only [← map_smul, val_tensorElement, e, RingHom.id_apply]
  | add x y a b => simp_all

variable (R) in
def hom {L : Factor 𝒜 p r W} (u : V →ₗ[Poly p r] W) (h : ∀ a n, ∀ v ∈ K.deg a n, u v ∈ L.deg a n) (e : ∀ x v, u (K.act x v) = L.act x (u v)) :
    K.tensorFunctor₂ R ⟶ L.tensorFunctor₂ R where
  app M := GrMod.homMk (fun a => app M K L u (h a)) fun a b x hx => hom_ext_tensorElement fun n m v hv => val_injective (by simp [val_act hx, e])
  naturality _ _ _ := GrMod.hom_ext fun _ => hom_ext_tensorElement (by simp)

@[simp] theorem hom_app {L : Factor 𝒜 p r W} (u : V →ₗ[Poly p r] W) (h e) : ((hom R (K := K) (L := L) u h e).app M).app a = app M K L u (h a) := rfl

end Factor
end RamanujanBound.Free
