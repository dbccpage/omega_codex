import Gln.GaussianModel.FormsAsCovers.ShearedStability.ProductOfLines.Segre
import Gln.GaussianModel.FormsAsCovers.ShearedStability.GradedRows.Embedding
import Gln.GaussianModel.FormsAsCovers.ShearedStability.StableValues.Defs

noncomputable section

set_option backward.isDefEq.respectTransparency false

attribute [local instance] HasDerivedCategory.standard

namespace FormsAsCovers.Shear.Segre
open CategoryTheory Limits RamanujanBound RamanujanBound.Axes RamanujanBound.Axes.Large TensorProduct Paths

variable {G A α : Type} [AddCommGroup G] [DecidableEq G] [Ring A] [SetLike α A] [AddSubgroupClass α A] (𝒜 : G → α) [GradedRing 𝒜]
  {H B β : Type} [AddCommGroup H] [DecidableEq H] [Ring B] [SetLike β B] [AddSubgroupClass β B] (ℬ : H → β) [GradedRing ℬ] {r s : ℕ}
  (R : Type) [Ring R]

abbrev toValues := curry 𝒜 ℬ (ModuleCat.{0} R) ⋙ GrMod.mapCoefficientsFunctor ℬ (whole 𝒜 R)

abbrev ofValues := GrMod.mapCoefficientsFunctor ℬ (split 𝒜 R) ⋙ uncurry 𝒜 ℬ _

instance : PreservesFiniteLimits (toValues 𝒜 ℬ R) := comp_preservesFiniteLimits ..

instance : PreservesFiniteColimits (toValues 𝒜 ℬ R) := comp_preservesFiniteColimits ..

instance : PreservesFiniteLimits (split 𝒜 R) := (split 𝒜 R).preservesFiniteLimits_of_preservesHomology

instance : PreservesFiniteLimits (ofValues 𝒜 ℬ R) := comp_preservesFiniteLimits ..

instance : PreservesFiniteColimits (ofValues 𝒜 ℬ R) := comp_preservesFiniteColimits ..

instance (b) : PreservesFiniteLimits (slice 𝒜 ℬ (ModuleCat.{0} R) b) := comp_preservesFiniteLimits (curry 𝒜 ℬ _) (GrMod.eval ℬ _ b)

instance (b) : PreservesFiniteColimits (slice 𝒜 ℬ (ModuleCat.{0} R) b) := comp_preservesFiniteColimits (curry 𝒜 ℬ _) (GrMod.eval ℬ _ b)

def mapAdj {C D : Type*} [Category C] [Preadditive C] [Category D] [Preadditive D] {S : C ⥤ D} {T : D ⥤ C} [S.Additive] [T.Additive] (j : S ⊣ T) :
    GrMod.mapCoefficientsFunctor ℬ S ⊣ GrMod.mapCoefficientsFunctor ℬ T :=
  ⟨GrMod.mapFNat ℬ j.unit, GrMod.mapFNat ℬ j.counit, fun _ => GrMod.hom_ext fun _ => j.left_triangle_components _,
    fun N => GrMod.hom_ext fun b => j.right_triangle_components (N.obj b)⟩

variable {𝒜 ℬ R} (𝔸 : Axes 𝒜 r) (𝔹 : Axes ℬ s)

theorem inverts_both (x : Form 𝒜) (y : Form ℬ) {M : GrMod (deg 𝒜 ℬ) (ModuleCat.{0} R)} (h : Inverts (form x y).g (form x y).x M) :
    Inverts (form x (one (𝒜 := ℬ))).g (form x (one (𝒜 := ℬ))).x M ∧ Inverts (form (one (𝒜 := 𝒜)) y).g (form (one (𝒜 := 𝒜)) y).x M := by
  rw [inverts_iff (form x y).mem] at h
  rw [inverts_iff (form x one).mem, inverts_iff (form one y).mem]
  have e z := Module.End.isUnit_iff (Pairing.Tot.act M z)
  refine ((((form x (one (𝒜 := ℬ))).central (1 ⊗ₜ y.x)).map (Pairing.Tot.act M)).isUnit_mul_iff.1 ?_).imp (e _).1 (e _).1
  rw [← map_mul, Algebra.TensorProduct.tmul_mul_tmul, mul_one, one_mul]; exact (e _).2 h

theorem saturated_cech_map {R' : Type} [Ring R'] (T : GrMod 𝒜 (ModuleCat.{0} R) ⥤ GrMod ℬ (ModuleCat.{0} R')) [T.Additive] [PreservesFiniteLimits T]
    [PreservesFiniteColimits T] (j : Fin (r + 1) → Fin (s + 1)) (h : ∀ i (M : GrMod 𝒜 (ModuleCat.{0} R)), Inverts 𝔸.h (𝔸.x i) M → Inverts 𝔹.h (𝔹.x (j i)) (T.obj M)) (K b) :
    𝔹.Saturated ((T.mapHomologicalComplex _).obj ((𝔸.cech R).obj K)) b :=
  have i K := (𝔹.loc R').prop_iff_of_iso (T.mapDerivedCategoryFactors.app K)
  𝔹.saturated_of_loc ((i _).1 (𝔸.cech_induction ((𝔹.loc R').inverseImage T.mapDerivedCategory)
    (fun k _ c => (i _).2 (𝔹.loc_of_inverts (𝔹.form (j k)) (fun _ t => t _) fun n => h k _ (c n))) K)) b

theorem saturated_slice (K : GradedComplex (deg 𝒜 ℬ) R) (b a) : 𝔸.Saturated (((slice 𝒜 ℬ _ b).mapHomologicalComplex _).obj (((axes 𝔸 𝔹).cech R).obj K)) a :=
  saturated_cech_map _ _ _ (fun i => (index i).1)
    (fun _ _ h a a' e => (inverts_both (𝔸.form _) (𝔹.form _) h).1 (a, b) (a', b) (Prod.ext e (zero_add b))) K a

theorem saturated_toValues (K : GradedComplex (deg 𝒜 ℬ) R) (b) : 𝔹.Saturated (((toValues 𝒜 ℬ R).mapHomologicalComplex _).obj (((axes 𝔸 𝔹).cech R).obj K)) b :=
  saturated_cech_map _ _ _ (fun i => (index i).2) (fun _ M h b b' e => @Functor.map_isIso _ _ _ _ _ _ (whole 𝒜 R) (((curry 𝒜 ℬ _).obj M).act b b' _) <|
    (GrMod.isIso_iff _).2 fun a => (inverts_both (𝔸.form _) (𝔹.form _) h).2 (a, b) (a, b') (Prod.ext (zero_add a) e)) K b

variable [BigLength R]

theorem mlen_quotient_eq_zero_of_le {W : Type} [AddCommGroup W] [Module R W] {P Q : Submodule R W} (h : moduleLength R (W ⧸ P) = 0) (l : P ≤ Q) : moduleLength R (W ⧸ Q) = 0 :=
  le_zero_iff.1 ((moduleLength_le_of_surjective _ (Submodule.factor_surjective l)).trans h.le)

theorem faint_of_nilp (x : Form 𝒜) {M} (h : nilp R x.x M) : Pairing.faint 𝒜 R x.x M := x.faint_iff.2 fun a =>
  mlen_quotient_eq_zero_of_le (P := ⊤) (by simp) fun v _ => have ⟨n, e⟩ := h a v; Submodule.mem_iSup_of_mem n (e _)

section
variable (x : Form 𝒜) (y : Form ℬ)

omit [BigLength R] in
theorem act_pow (M : GrMod (deg 𝒜 ℬ) (ModuleCat.{0} R)) (n : ℕ) (a b) :
    M.act (a, b) (n • (form x y).g + (a, b)) ((form x y).x ^ n) = M.act (a, b) (n • x.g + a, n • y.g + b) ((x.x ^ n) ⊗ₜ (y.x ^ n)) :=
  congrArg _ (Algebra.TensorProduct.tmul_pow ..)

theorem faint_ofValues {N} (h : Pairing.faint ℬ (Paths 𝒜 R) y.x N) : Pairing.faint _ R (form x y).x ((ofValues 𝒜 ℬ R).obj N) := by
  refine (form x y).faint_iff.2 fun ⟨a, b⟩ => ?_
  have z := ENNReal.tsum_eq_zero.1 (y.faint_iff.1 h b) a
  refine mlen_quotient_eq_zero_of_le ((moduleLength_congr (LinearMap.quotKerEquivOfSurjective _ (pmap_surjective (Submodule.mkQ_surjective _)))).trans z)
    fun (v : piece 𝒜 R a (N.obj b)) m => ?_
  let p : N.obj b →+ piece 𝒜 R a (N.obj b) := .mk' (fun w => ⟨_, path_mem (a := a) (x := 1) w⟩) fun _ _ => Subtype.ext (smul_add ..)
  rw [← show p v = v from Subtype.ext v.2]
  refine Submodule.iSup_induction _ (motive := fun w => p w ∈ _) ((Submodule.Quotient.mk_eq_zero _).1 (congrArg Subtype.val m))
    (fun n w e => Submodule.mem_iSup_of_mem n ?_) (p.map_zero ▸ Submodule.zero_mem _) fun _ _ a b => p.map_add .. ▸ Submodule.add_mem _ a b
  rw [act_pow]
  refine Subtype.ext (show (N.act b _ (y.x ^ n)).hom (_ • _ • w) = 0 from ?_)
  rw [map_smul, map_smul, e, smul_zero, smul_zero]

theorem faint_of_slices {M} (h : ∀ b, Pairing.faint 𝒜 R x.x ((slice 𝒜 ℬ _ b).obj M)) : Pairing.faint _ R (form x y).x M :=
  (form x y).faint_iff.2 fun ⟨a, b⟩ => mlen_quotient_eq_zero_of_le (x.faint_iff.1 (h b) a) <| iSup_mono fun n => by
    rw [act_pow, ← act_tmul]; exact LinearMap.ker_le_ker_comp ..

theorem faint_slice {M} (h : Pairing.faint _ R (form x y).x M) (i : Inverts (form (one (𝒜 := 𝒜)) y).g (form (one (𝒜 := 𝒜)) y).x M) (b) :
    Pairing.faint 𝒜 R x.x ((slice 𝒜 ℬ _ b).obj M) :=
  x.faint_iff.2 fun a => mlen_quotient_eq_zero_of_le ((form x y).faint_iff.1 h (a, b)) <| iSup_mono fun n v e => by
    rw [act_pow, ← act_tmul] at e
    refine (totPart_of (M := M) (a := (_, b)) _).symm.trans (.trans (congrArg _ (i.eq_zero (form one y).mem n ?_)) (map_zero _))
    refine smul_of_eq_zero.2 fun g => ?_
    obtain rfl | k := eq_or_ne (n • x.g + a, n • y.g + b) g
    · rw [Algebra.TensorProduct.tmul_pow, one_pow]; exact e
    · rw [M.act_of_ne ((form one y).pow_mem n rfl) (by simpa using k)]; rfl

theorem faint_away {N} (h : Pairing.faint _ R (form x y).x ((ofValues 𝒜 ℬ R).obj N)) (b) :
    Pairing.faint 𝒜 R x.x ((slice 𝒜 ℬ _ b).obj ((ofValues 𝒜 ℬ R).obj ((y.away _).obj N))) := by
  refine faint_slice x y (ObjectProperty.prop_X₂_of_exact _ ((ShortComplex.exact_cokernel (y.toAway N)).map (ofValues 𝒜 ℬ R)) h
    (faint_ofValues x y (faint_of_nilp y (y.isoModSerre_toAway N).2))) ?_ b
  rintro ⟨a, b⟩ ⟨a', b'⟩ e
  obtain ⟨rfl, k⟩ : a = a' ∧ y.g + b = b' := by simpa using e
  have := y.inverts_away N b b' k
  change IsIso (((split 𝒜 R).obj _).act a a 1 ≫ ((split 𝒜 R).map (((y.away _).obj N).act b b' y.x)).app a)
  rw [GrMod.act_one, Category.id_comp]; exact (split 𝒜 R ⋙ GrMod.eval 𝒜 _ a).map_isIso _

end

instance : Derives 𝔹 (axes 𝔸 𝔹) (ofValues 𝒜 ℬ R) := derives_of_exact _ _ _ fun _ h _ => faint_ofValues (𝔸.form _) (𝔹.form _) (h _)

variable (R)

@[irreducible] def pushRight (b : H) : Right (axes 𝔸 𝔹) 𝔸 (slice 𝒜 ℬ (ModuleCat.{0} R) b) := (nonempty_right _ _ _ fun _ h _ => h _).some

def push (b : H) : (axes 𝔸 𝔹).Large R ⥤ 𝔸.Large R := (pushRight R 𝔸 𝔹 b).F

instance (b) : (push R 𝔸 𝔹 b).CommShift ℤ := (pushRight R 𝔸 𝔹 b).shift

instance (b) : (push R 𝔸 𝔹 b).IsTriangulated := (pushRight R 𝔸 𝔹 b).tri

@[irreducible] def spreadRight : Right (axes 𝔸 𝔹) 𝔹 (toValues 𝒜 ℬ R) := (nonempty_right _ _ _ fun M h b =>
  ENNReal.tsum_eq_zero.2 fun a => (moduleLength_congr (pieceEquiv ((slice 𝒜 ℬ _ b).obj M) a)).trans (h _)).some

def spread : (axes 𝔸 𝔹).Large R ⥤ 𝔹.Large (Paths 𝒜 R) := (spreadRight R 𝔸 𝔹).F

instance : (spread R 𝔸 𝔹).CommShift ℤ := (spreadRight R 𝔸 𝔹).shift

instance : (spread R 𝔸 𝔹).IsTriangulated := (spreadRight R 𝔸 𝔹).tri

theorem exists_spreadAdj : ∃ j : derive 𝔹 (axes 𝔸 𝔹) (ofValues 𝒜 ℬ R) ⊣ spread R 𝔸 𝔹, IsIso j.counit := by
  obtain ⟨j, h, -⟩ := (spreadRight R 𝔸 𝔹).exists_adj (S := ofValues 𝒜 ℬ R) ((mapAdj ℬ (splitAdj 𝒜 R)).comp (equiv 𝒜 ℬ _).toAdjunction)
  refine ⟨j, h fun M => ?_⟩
  rw [Adjunction.comp_counit_app]
  exact IsIso.comp_isIso' (@Functor.map_isIso _ _ _ _ _ _ _ _ ((GrMod.isIso_iff _).2 fun _ => ((splitWhole 𝒜 R).app _).isIso_hom))
    ((equiv 𝒜 ℬ _).counitIso.app M).isIso_hom

instance : (spread R 𝔸 𝔹).Full := have ⟨j, _⟩ := exists_spreadAdj R 𝔸 𝔹; j.fullyFaithfulROfIsIsoCounit.full

instance : (spread R 𝔸 𝔹).Faithful := have ⟨j, _⟩ := exists_spreadAdj R 𝔸 𝔹; j.fullyFaithfulROfIsIsoCounit.faithful

variable {R 𝔸 𝔹}

def cechIso (E : 𝔸.Large R) : E ≅ (𝔸.Q R).obj ((𝔸.cech R).obj E.cx) := E.complexIso ≪≫ asIso ((𝔸.Q R).map ((𝔸.toCech R).app _))

def rightIso {R' : Type} [Ring R'] [BigLength R'] {T : GrMod 𝒜 (ModuleCat.{0} R) ⥤ GrMod ℬ (ModuleCat.{0} R')} [T.Additive] (D : Right 𝔸 𝔹 T) {E K}
    (e : E ≅ (𝔸.Q R).obj K) (h : ∀ a, 𝔸.Saturated K a) : D.F.obj E ≅ (𝔹.Q R').obj ((T.mapHomologicalComplex _).obj K) :=
  D.F.mapIso e ≪≫ (@asIso _ _ _ _ _ (D.isIso h)).symm

def pushIso (b : H) (E : (axes 𝔸 𝔹).Large R) :
    (push R 𝔸 𝔹 b).obj E ≅ (𝔸.Q R).obj (((slice 𝒜 ℬ _ b).mapHomologicalComplex _).obj (((axes 𝔸 𝔹).cech R).obj E.cx)) :=
  rightIso _ (cechIso E) (saturated_cech _ _)

theorem homologyLength_pushforward (E : (axes 𝔸 𝔹).Large R) (a b) : ((push R 𝔸 𝔹 b).obj E).hl a = E.hl (a, b) := funext fun j => by
  rw [cohomologyLength_congr₂ (pushIso b E), cohomologyLength_congr₂ (cechIso E), cohomologyLength_of_saturated₂ (saturated_slice _ _ _ _ _), cohomologyLength_of_saturated₂ (saturated_cech _ _ _)]; rfl

def rowSpread (b : H) (E : (axes 𝔸 𝔹).Large R) : (row 𝔹 _ b).obj ((spread R 𝔸 𝔹).obj E) ≅ (embed 𝔸 R).obj ((push R 𝔸 𝔹 b).obj E) :=
  rowIso (rightIso (spreadRight R 𝔸 𝔹) (cechIso E) (saturated_cech _ _)) (saturated_toValues _ _ _ _) ≪≫
    (rightIso (embedRight 𝔸 R) (pushIso b E) (saturated_slice _ _ _ _)).symm

theorem isZero_embedLeftAdjoint {X : 𝔹.Large (Paths 𝒜 R)} (h : IsZero ((derive 𝔹 (axes 𝔸 𝔹) (ofValues 𝒜 ℬ R)).obj X)) (b) :
    IsZero ((embedLeftAdjoint 𝔸 R).obj ((row 𝔹 _ b).obj X)) := by
  let T b := ofValues 𝒜 ℬ R ⋙ slice 𝒜 ℬ _ b
  have i₁ b : PreservesFiniteLimits (T b) := comp_preservesFiniteLimits ..
  have i₂ b : PreservesFiniteColimits (T b) := comp_preservesFiniteColimits ..
  let P : ObjectProperty _ := fun N => ∀ b, 𝔸.negligible R ((T b).obj N)
  have : P.IsSerreClass := isSerreClass_of_exact (fun b => ObjectProperty.prop_of_isZero _ ((T b).map_isZero (isZero_zero _)))
    fun e h k b => ObjectProperty.prop_X₂_of_exact _ (e.map (T b)) (h b) (k b)
  have z j := ObjectProperty.prop_of_iso _ ((Serre.homologyIso (ofValues 𝒜 ℬ R) j).app X.cx)
    (isZero_Q_iff.1 (h.of_iso ((model ..).on X.complexIso).symm) j)
  have w : Serre.Within P ((𝔹.cech _).obj X.cx) := fun _ => 𝔹.prop_cech P
    (fun y _ h b i => faint_away (𝔸.form i) y (faint_of_slices _ _ (h · i)) b)
    fun j m _ _ b i => faint_away (𝔸.form i) (𝔹.form j) (by simpa using z m (index.symm (i, j))) b
  exact (isZero_Q_iff.2 (w.map (P' := 𝔸.negligible R) (GrMod.eval ℬ _ b ⋙ split 𝒜 R) fun N h => ObjectProperty.prop_of_iso _
    ((GrMod.eval ℬ _ b).mapIso ((equiv 𝒜 ℬ _).unitIso.app (N.map (split 𝒜 R)))).symm (h b))).of_iso
      ((model ..).on (rowIso (cechIso X) (saturated_cech _ _ _)))

theorem mem_essImage {X : 𝔹.Large (Paths 𝒜 R)} (h : ∀ n : ℤ, (embed 𝔸 R).essImage ((row 𝔹 _ (n • 𝔹.h)).obj X)) : (spread R 𝔸 𝔹).essImage X := by
  obtain ⟨j, _⟩ := exists_spreadAdj R 𝔸 𝔹
  obtain ⟨Y, _, t⟩ := IsTri.cone (j.unit.app X)
  have z (n : ℕ) : ∀ k, Y.hl (n • 𝔹.h) k = 0 := isZero_row.1 <| by
    obtain ⟨W, ⟨e⟩⟩ := mem₃ (embed 𝔸 R).essImage (t.isExt.map (row 𝔹 _ (n • 𝔹.h))) (by simpa using h n) ⟨_, ⟨(rowSpread ..).symm⟩⟩
    exact ((embed 𝔸 R).map_isZero ((isZero_embedLeftAdjoint ((t.map (derive 𝔹 (axes 𝔸 𝔹) (ofValues 𝒜 ℬ R))).isIso_left.1 inferInstance) _).of_iso
      ((asIso ((embedAdj 𝔸 R).counit.app W)).symm ≪≫ (embedLeftAdjoint 𝔸 R).mapIso e))).of_iso e.symm
  obtain ⟨e⟩ := t.isExt.nonempty_iso₁₂ (Large.isZero_iff.2 fun a k => have ⟨C, l⟩ := 𝔹.exists_cohomologyLength_le_sum a; by simpa [z] using l _ Y k)
  exact ⟨_, ⟨e.symm⟩⟩

end FormsAsCovers.Shear.Segre
