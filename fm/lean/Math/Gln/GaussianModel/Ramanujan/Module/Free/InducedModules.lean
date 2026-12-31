import Gln.GaussianModel.Ramanujan.Module.Free.BimoduleProduct
import Gln.GaussianModel.Ramanujan.Variety.GradedModule.Basic
import Gln.GaussianModel.Ramanujan.Variety.Points.Coherent

noncomputable section
namespace RamanujanBound.Free
open CategoryTheory Limits Axes MvPolynomial Function TensorProduct Tot Factor

variable {p r : ℕ} {R : Type} [Ring R] [Algebra (ZMod p) R] {M : GradedModules r R} {a b n : ℤ} {U V W : (Sp p r).Mod} {ι : Type}

variable (p M a b) in
def actMod : Poly p r →+ (M.obj a ⟶ M.obj b) :=
  .mk' (fun x => ModuleCat.ofHom (part p M b ∘ₗ DistribSMul.toLinearMap R _ x ∘ₗ Tot.of p M a)) fun x y => by ext; simp [add_smul]

theorem actMod_apply (x m) : actMod p M a b x m = part p M b (x • Tot.of p M a m) := rfl

theorem of_actMod {x} (h : x ∈ (Sp p r).deg (b - a)) (m) : Tot.of p M b (actMod p M a b x m) = x • Tot.of p M a m := by
  obtain ⟨n, e⟩ := exists_smul_of (M := M) h m
  rw [actMod_apply, ← e, part_of]

theorem actMod_red {x} (h : x ∈ spaceDeg r (b - a)) : actMod p M a b (red p x) = M.act a b x := by
  ext m; exact (actMod_apply ..).trans (by rw [← of_act h, part_of])

theorem act_actMod (i x) : M.act n _ (X i) ≫ actMod p M (n + 1) b x = actMod p M n b (red p (X i) * x) := by
  ext m; simp [actMod_apply, mul_comm _ x, mul_smul, X_smul rfl]

def ord (V : (Sp p r).Mod) : Factor (spaceDeg r) p r V where
  act := (Module.toModuleEnd (Poly p r) V).comp (red p)
  deg g n := V.deg (g - n : ℤ)
  mem hx hv := V.smul_mem' (red_mem p hx) hv (sub_add_sub_cancel (G := ℤ) ..)

@[simp] theorem ord_act (x) (v : V) : (ord V).act x v = red p x • v := rfl

theorem val_ord_act {x} (hx : x ∈ spaceDeg r (b - a)) (z) : (ord V).val M b ((((ord V).tensorFunctor₂ R).obj M).act a b x z) = red p x • (ord V).val M a z := by
  rw [val_act hx]
  induction (ord V).val M a z using tensor_induction <;> simp [*]

variable (R) in
def ordMap (f : V ⟶ W) : (ord V).tensorFunctor₂ R ⟶ (ord W).tensorFunctor₂ R := hom R f.hom (fun _ _ _ => f.map_mem) fun _ _ => f.hom.map_smul ..

@[simp] theorem val_ordMap (f : V ⟶ W) (z) : (ord W).val M a (((ordMap R f).app M).app a z) = f.hom.lTensor _ ((ord V).val M a z) := val_app ..

variable (R) in
def ordRetract (h : Retract V W) : Retract ((ord V).tensorFunctor₂ R) ((ord W).tensorFunctor₂ R) :=
  ⟨ordMap R h.i, ordMap R h.r, NatTrans.ext <| funext fun M => GrMod.hom_ext fun a => hom_ext_tensorElement fun n m v _ => val_injective <| by
    simp [show h.r (h.i v) = v from congr($h.retract v)]⟩

theorem ordMap_comp {f : U ⟶ V} {g : V ⟶ W} (e : Function.Exact f.hom g.hom) : ordMap R f ≫ ordMap R g = 0 :=
  NatTrans.ext <| funext fun M => GrMod.hom_ext fun a => hom_ext_tensorElement fun n m v _ => val_injective <| by simp [e.apply_apply_eq_zero]

variable (M) in
theorem ord_shortExact [Module.Projective (Poly p r) (Tot p M)] {f : U ⟶ V} {g : V ⟶ W} (i : Injective f.hom) (e : Function.Exact f.hom g.hom)
    (s : Surjective g.hom) : (ShortComplex.mk ((ordMap R f).app M) ((ordMap R g).app M) (NatTrans.congr_app (ordMap_comp e) M)).ShortExact := by
  have mem (V : (Sp p r).Mod) (a : ℤ) (z) : z ∈ (ord V).piece M a ↔ z ∈ ((tot p M).tensor V).deg a := by
    refine ⟨fun h => ?_, fun h => ?_⟩
    · exact piece_induction (zero_mem _) (fun n m v h => (tot p M).tmul_mem V (g := n) ⟨m, rfl⟩ h (add_sub_cancel n a)) (fun _ _ _ _ => add_mem) h
    · refine (Submodule.span_le (p := AddSubgroup.toZModSubmodule p ((ord V).piece M a).toAddSubgroup)).2 ?_ h
      rintro _ ⟨n, c, _, ⟨m, rfl⟩, v, hv, e, rfl⟩
      exact (ord V).tmul_mem m (V.mem_of_eq hv (eq_sub_of_add_eq' e))
  have pre {V W : (Sp p r).Mod} (f : V ⟶ W) (a : ℤ) (z) (h : ∃ y, f.hom.lTensor _ y = (ord W).val M a z) : ∃ y, ((ordMap R f).app M).app a y = z := by
    obtain ⟨y, hy, e⟩ := Variety.Mod.exists_preimage (Variety.Mod.tensorMap (𝟙 (tot p M)) f) ((mem ..).1 (val_mem z)) h
    obtain ⟨y, rfl⟩ := exists_val ((mem ..).2 hy)
    exact ⟨y, val_injective ((val_app ..).trans e)⟩
  refine (GrMod.shortExact_iff _).2 fun a => .mk' ((ShortComplex.moduleCat_exact_iff _).2 fun z h => pre f a z ?_)
    ((ModuleCat.mono_iff_injective _).2 fun x y h => ?_) ((ModuleCat.epi_iff_surjective _).2 fun z => pre g a z (g.hom.lTensor_surjective _ s _))
  · exact (lTensor_exact _ e s _).1 ((val_app ..).symm.trans ((congrArg ((ord W).val M a) h).trans (map_zero _)))
  · exact val_injective (Module.Flat.lTensor_preserves_injective_linearMap _ i
      ((val_app ..).symm.trans ((congrArg ((ord V).val M a) h).trans (val_app ..))))

theorem ord_torsion (h : (Sp p r).Null V) (z : (((ord V).tensorFunctor₂ R).obj M).obj a) (i : Fin (r + 1)) (hi : red p (X i) ∈ (Sp p r).irr) :
    ∃ n : ℕ, ∀ b, (((ord V).tensorFunctor₂ R).obj M).act a b (X i ^ n) z = 0 :=
  (h.tensor_right ((ord V).val M a z) _ hi).imp fun n e b => by
    have m : X i ^ n ∈ spaceDeg r (n • 1) := SetLike.pow_mem_graded n ((space r).mem i)
    by_cases q : n • 1 + a = b
    · exact val_injective (by rw [val_ord_act (eq_sub_of_add_eq q ▸ m), map_pow, e, map_zero])
    · rw [GrMod.act_of_ne _ m q]; rfl

theorem single_mem (d : ι → ℤ) (i : ι) (a : ℤ) : Finsupp.single i 1 ∈ (ord ((Sp p r).free d)).deg a (a + d i) := by
  refine (Submodule.mem_iInf _).2 fun j => ?_
  obtain rfl | n := eq_or_ne i j
  · exact (Sp p r).O.mem_of_eq (m := Finsupp.single i (1 : Poly p r) i) (g := 0) (by simpa using (Sp p r).one_mem) (show 0 = a - (a + d i) + d i by ring)
  · simp [n]

variable (p r R) in
def freeIncl (d : ι → ℤ) (i : ι) : GrMod.twistF (spaceDeg r) (ModuleCat.{0} R) (d i) ⟶ (ord ((Sp p r).free d)).tensorFunctor₂ R where
  app M := GrMod.homMk (fun a => ModuleCat.ofHom (tm M _ (single_mem d i a))) fun a b x hx => ModuleCat.hom_ext <| LinearMap.ext fun m =>
    val_injective <| (val_tensorElement ..).trans <| .trans (by
      refine (congrArg (· ⊗ₜ _) (of_act (p := p) (M := M) (a := a + d i) (b := b + d i) (by simpa using hx) m)).trans ((smul_tmul' ..).symm.trans ?_)
      exact congrArg _ (val_tensorElement ..).symm) (val_ord_act hx _).symm
  naturality _ _ f := GrMod.hom_ext fun a => ModuleCat.hom_ext <| LinearMap.ext fun m => (map_tensorElement f ..).symm

variable (p M) in
def freeIsColimit (d : ι → ℤ) : IsColimit (Cofan.mk _ fun i => (freeIncl p r R d i).app M) := by
  refine GrMod.isColimit fun a => (isColimitMapCoconeCofanMkEquiv ..).symm ?_
  have ex {Z : ModuleCat R} (s : ∀ i, M.obj (a + d i) ⟶ Z) : ∃ F, ∀ i, ((freeIncl p r R d i).app M).app a ≫ F = s i := by
    obtain ⟨F, e⟩ := exists_desc (K := ord ((Sp p r).free d)) (M := M)
      (fun n => Finsupp.liftAddHom fun i => (Preadditive.rightComp _ (s i)).comp (actMod p M n _)) (fun j n v => by
        induction v using Finsupp.induction_linear with
        | zero => simp
        | add x y a b => simp only [smul_add, map_add, Preadditive.comp_add, a, b]
        | single i x =>
          simp only [Finsupp.smul_single, Finsupp.liftAddHom_apply_single]
          exact (Category.assoc ..).symm.trans (act_actMod j x =≫ s i)) a
    refine ⟨F, fun i => ModuleCat.hom_ext <| LinearMap.ext fun (m : M.obj (a + d i)) => (e _ m _ (single_mem d i a)).trans ?_⟩
    rw [Finsupp.liftAddHom_apply_single]
    exact congrArg (s i) (show actMod p M _ _ 1 m = m by simp [actMod_apply])
  refine Cofan.IsColimit.mk _ (fun s => (ex s.inj).choose) (fun s => (ex s.inj).choose_spec) fun s F h => hom_ext_tensorElement fun n m v hv => ?_
  have e : tm M _ hv m = ∑ i ∈ v.support, tm M _ (single_mem d i a) (actMod p M n _ (v i) m) := val_injective <| by
    conv_lhs => rw [val_tensorElement, ← v.sum_single, Finsupp.sum, tmul_sum]
    rw [map_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [val_tensorElement, of_actMod ((Sp p r).O.mem_of_eq (m := v i) ((Submodule.mem_iInf _).1 hv i) (sub_add_eq_add_sub a n (d i))), smul_tmul,
      Finsupp.smul_single_one]
  rw [e]
  refine (map_sum ..).trans (.trans ?_ (map_sum ..).symm)
  exact Finset.sum_congr rfl fun i _ => congr($((h i).trans ((ex s.inj).choose_spec i).symm) _)

variable (p r) in
def ind : Factor (spaceDeg r) p r (Poly p r ⊗[ZMod p] Poly p r) where
  act := (Algebra.lmul (Poly p r) _).toRingHom.comp (Algebra.TensorProduct.includeRight.toRingHom.comp (red p))
  deg g n := {v | ∃ x ∈ spaceDeg r (g - n), 1 ⊗ₜ red p x = v}
  mem {a b n x _} hx := by
    rintro ⟨y, hy, rfl⟩
    exact ⟨x * y, sub_add_sub_cancel b a n ▸ SetLike.mul_mem_graded hx hy, by simp⟩

@[simp] theorem ind_act (x v) : (ind p r).act x v = 1 ⊗ₜ red p x * v := rfl

theorem one_mem_ind (n : ℤ) : 1 ⊗ₜ 1 ∈ (ind p r).deg n n := ⟨1, sub_self n ▸ SetLike.one_mem_graded _, by simp⟩

variable (p r R) in
theorem exists_indCounit : ∃ ε : (ind p r).tensorFunctor₂ R ⟶ 𝟭 _, ∀ M, Epi (ε.app M) := by
  choose F e using fun M : GradedModules r R => fun a => exists_desc (K := ind p r) (M := M)
    (fun n => (actMod p M n a).comp (Algebra.TensorProduct.lmul'' (ZMod p) (S := Poly p r)).toAddMonoidHom) (fun i n v => by
      simp [act_actMod]) a
  replace e (M : GradedModules r R) (a n m v h) {x} (hx : x ∈ spaceDeg r (a - n)) (q : 1 ⊗ₜ red p x = v) :
      F M a (tm M _ (n := n) (v := v) h m) = M.act n a x m := by
    rw [e, ← q, ← actMod_red (p := p) hx]; exact congrArg (actMod p M n a · m) (one_mul _)
  refine ⟨⟨fun M => GrMod.homMk (F M) fun a b x hx => hom_ext_tensorElement fun n m v h => ?_, fun M N f => GrMod.hom_ext fun a => hom_ext_tensorElement fun n m v h => ?_⟩,
    fun M => (GrMod.epi_iff _).2 fun a => (ModuleCat.epi_iff_surjective _).2 fun (m : M.obj a) => ⟨tm M _ (one_mem_ind a) m, ?_⟩⟩
  · obtain ⟨y, hy, q⟩ := id h
    change F M b ((((ind p r).tensorFunctor₂ R).obj M).act a b x _) = M.act a b x (F M a _)
    rw [act_tensorElement hx, e _ _ _ _ _ _ hy q, e _ _ _ _ _ _ (sub_add_sub_cancel b a n ▸ SetLike.mul_mem_graded hx hy) (by simp [← q]), ← M.act_comp hy]
    rfl
  · obtain ⟨y, hy, q⟩ := id h
    change F N a ((((ind p r).tensorFunctor₂ R).map f).app a _) = f.app a (F M a _)
    rw [map_tensorElement, e _ _ _ _ _ _ hy q, e _ _ _ _ _ _ hy q]
    exact congr($(f.comm n a y) m).symm
  · exact (e M a a m _ _ (sub_self a ▸ SetLike.one_mem_graded _) (by simp)).trans congr($(M.act_one a) m)

instance [Fact p.Prime] : Module.Projective (Poly p r) (Tot p (((ind p r).tensorFunctor₂ R).obj M)) := by
  obtain ⟨θ, e⟩ : ∃ θ : Tot p M ⊗[Poly p r] (Poly p r ⊗[ZMod p] Poly p r) →+ Poly p r ⊗[ZMod p] Tot p M, ∀ m x, θ (m ⊗ₜ (1 ⊗ₜ x)) = x ⊗ₜ m :=
    ⟨(TensorProduct.comm ..).toAddMonoidHom.comp (AlgebraTensorModule.cancelBaseChange (ZMod p) (Poly p r) (Poly p r) _ _).toAddMonoidHom, by simp⟩
  refine .of_split (Tot.lift (fun a => θ.comp ((ind p r).val M a).toAddMonoidHom) fun i a z => ?_)
    (((desc p M fun n => (Tot.of p _ n ∘ₗ tm M _ (one_mem_ind n)).toAddMonoidHom).toZModLinearMap p).liftBaseChange _) (LinearMap.ext fun z => ?_)
  · induction z using Factor.induction with
    | zero => simp only [map_zero, smul_zero]
    | add x y a b => simp only [map_add, smul_add, a, b]
    | tm n m v h => obtain ⟨x, -, rfl⟩ := id h; simp [val_act (X_mem i rfl), e, smul_tmul']
  · induction z using Tot.induction with
    | add x y a b => simp only [map_add, a, b]
    | of a z =>
      induction z using Factor.induction with
      | zero => simp only [map_zero]
      | add x y a b => simp only [map_add, a, b]
      | tm n m v h => obtain ⟨x, hx, rfl⟩ := id h; simp [e, ← of_act hx, act_tensorElement hx]

end RamanujanBound.Free
