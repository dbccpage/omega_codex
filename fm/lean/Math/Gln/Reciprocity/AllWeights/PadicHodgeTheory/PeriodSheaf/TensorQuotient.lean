import Mathlib

noncomputable section

open CategoryTheory Limits TensorProduct

namespace ReciprocityAllWeights.EtaleCohomologyOfVarieties.DeRhamComparison.TensorA

variable {C : Type 1} [Category.{0} C] (R : C ⥤ CommRingCat.{0}) (E : C ⥤ AddCommGrpCat.{1})

abbrev SectionTensorProduct (c : C) : Type 1 := R.obj c ⊗[ℤ] E.obj c

def mc {c c' : C} (u : c ⟶ c') : SectionTensorProduct R E c →+ SectionTensorProduct R E c' :=
  (TensorProduct.map (R.map u).hom.toAddMonoidHom.toIntLinearMap (E.map u).hom.toIntLinearMap).toAddMonoidHom

variable {E} in
def mE {E' : C ⥤ AddCommGrpCat.{1}} (φ : E ⟶ E') (c : C) : SectionTensorProduct R E c →ₗ[R.obj c] SectionTensorProduct R E' c :=
  LinearMap.baseChange (R.obj c) (φ.app c).hom.toIntLinearMap

variable {R E} {E' E'' : C ⥤ AddCommGrpCat.{1}} {c c' c'' : C}

theorem mc_tmul (u : c ⟶ c') (a : R.obj c) (m : E.obj c) :
    mc R E u (a ⊗ₜ m) = (R.map u).hom a ⊗ₜ (E.map u).hom m := rfl

theorem mE_tmul_eq_tmul_app (φ : E ⟶ E') (a : R.obj c) (m : E.obj c) : mE R φ c (a ⊗ₜ m) = a ⊗ₜ (φ.app c).hom m := rfl

theorem smul_tmul_eq_mul_tmul (a b : R.obj c) (m : E.obj c) : a • (b ⊗ₜ m : SectionTensorProduct R E c) = (a * b) ⊗ₜ m := rfl

theorem mc_id (t : SectionTensorProduct R E c) : mc R E (𝟙 c) t = t := by
  induction t using TensorProduct.induction_on with
  | zero => exact map_zero _
  | add x y hx hy => rw [map_add, hx, hy]
  | tmul a m => rw [mc_tmul, R.map_id, E.map_id]; rfl

theorem mc_comp (u : c ⟶ c') (v : c' ⟶ c'') (t : SectionTensorProduct R E c) : mc R E (u ≫ v) t = mc R E v (mc R E u t) := by
  induction t using TensorProduct.induction_on with
  | zero => simp only [map_zero]
  | add x y hx hy => simp only [map_add, hx, hy]
  | tmul a m => rw [mc_tmul, R.map_comp, E.map_comp]; rfl

theorem mc_smul (u : c ⟶ c') (a : R.obj c) (t : SectionTensorProduct R E c) : mc R E u (a • t) = (R.map u).hom a • mc R E u t := by
  induction t using TensorProduct.induction_on with
  | zero => simp only [map_zero, smul_zero]
  | add x y hx hy => simp only [map_add, smul_add, hx, hy]
  | tmul b m => rw [smul_tmul_eq_mul_tmul, mc_tmul, mc_tmul, smul_tmul_eq_mul_tmul, map_mul]

theorem sectionTensorProduct_map_comm (φ : E ⟶ E') (u : c ⟶ c') (t : SectionTensorProduct R E c) : mc R E' u (mE R φ c t) = mE R φ c' (mc R E u t) := by
  induction t using TensorProduct.induction_on with
  | zero => simp only [map_zero]
  | add x y hx hy => simp only [map_add, hx, hy]
  | tmul a m =>
    rw [mE_tmul_eq_tmul_app, mc_tmul, mc_tmul, mE_tmul_eq_tmul_app]
    exact congrArg _ (ConcreteCategory.congr_hom (φ.naturality u) m).symm

def Good (t : SectionTensorProduct R E c) (ε : R.obj c) : Prop :=
  IsIdempotentElem ε ∧ ∀ (c' : C) (u : c ⟶ c'), (R.map u).hom ε = 1 → mc R E u t = 0

theorem eq_one_of_mul {A : Type*} [CommRing A] {e f : A} (he : IsIdempotentElem e) (h : e * f = 1) : e = 1 := by
  have := congrArg (e * ·) h
  simp only [← mul_assoc, he.eq, mul_one] at this
  rw [← this, h]

variable (R E c) in
def Loc : Submodule (R.obj c) (SectionTensorProduct R E c) where
  carrier := {t | ∀ q : Ideal (R.obj c), q.IsPrime → ∃ ε, ε ∉ q ∧ Good t ε}
  zero_mem' q hq := ⟨1, (Ideal.ne_top_iff_one q).1 hq.ne_top, IsIdempotentElem.one, fun _ _ _ => map_zero _⟩
  add_mem' {s t} hs ht q hq := by
    obtain ⟨e, he, he1, he2⟩ := hs q hq
    obtain ⟨f, hf, hf1, hf2⟩ := ht q hq
    refine ⟨e * f, fun h => (hq.mem_or_mem h).elim he hf, he1.mul hf1, fun c' u hu => ?_⟩
    rw [map_mul] at hu
    rw [map_add, he2 c' u (eq_one_of_mul (he1.map _) hu), hf2 c' u (eq_one_of_mul (hf1.map _) (by rwa [mul_comm])),
      add_zero]
  smul_mem' a t ht q hq := by
    obtain ⟨e, he, he1, he2⟩ := ht q hq
    exact ⟨e, he, he1, fun c' u hu => by rw [mc_smul, he2 c' u hu, smul_zero]⟩

theorem Good.smul_mem {t : SectionTensorProduct R E c} {ε : R.obj c} (h : Good t ε) : ε • t ∈ Loc R E c := by
  intro q hq
  by_cases he : ε ∈ q
  · refine ⟨1 - ε, fun h1 => hq.ne_top ((Ideal.eq_top_iff_one q).2 (by simpa using q.add_mem h1 he)), h.1.one_sub,
      fun c' u hu => ?_⟩
    rw [map_sub, map_one, sub_eq_self] at hu
    rw [mc_smul, hu, zero_smul]
  · exact ⟨ε, he, h.1, fun c' u hu => by rw [mc_smul, h.2 c' u hu, smul_zero]⟩

theorem mem_of_loc {M : Type*} [AddCommGroup M] [Module (R.obj c) M] (P : Submodule (R.obj c) M) (x : M) {t : SectionTensorProduct R E c}
    (ht : t ∈ Loc R E c) (h : ∀ ε, Good t ε → ε • x ∈ P) : x ∈ P := by
  by_contra hx
  have hne : P.comap (LinearMap.toSpanSingleton (R.obj c) M x) ≠ ⊤ := fun h1 => hx (by
    simpa using (Ideal.eq_top_iff_one _).1 h1)
  obtain ⟨q, hq, hle⟩ := Ideal.exists_le_maximal _ hne
  obtain ⟨ε, he, hg⟩ := ht q hq.isPrime
  exact he (hle (h ε hg))

theorem mc_mem (u : c ⟶ c') {t : SectionTensorProduct R E c} (ht : t ∈ Loc R E c) : mc R E u t ∈ Loc R E c' := by
  intro q hq
  obtain ⟨ε, he, he1, he2⟩ := ht (q.comap (R.map u).hom) (hq.comap _)
  refine ⟨(R.map u).hom ε, he, he1.map _, fun d v hv => ?_⟩
  rw [← mc_comp]
  exact he2 d _ (by rw [R.map_comp]; exact hv)

theorem mE_mem_Loc (φ : E ⟶ E') {t : SectionTensorProduct R E c} (ht : t ∈ Loc R E c) : mE R φ c t ∈ Loc R E' c := by
  intro q hq
  obtain ⟨ε, he, he1, he2⟩ := ht q hq
  exact ⟨ε, he, he1, fun d v hv => by rw [sectionTensorProduct_map_comm, he2 d v hv, map_zero]⟩

variable (R E c) in
abbrev Q : Type 1 := SectionTensorProduct R E c ⧸ Loc R E c

variable (R E) in
def qc (u : c ⟶ c') : Q R E c →+ Q R E c' :=
  QuotientAddGroup.map (Loc R E c).toAddSubgroup (Loc R E c').toAddSubgroup (mc R E u) fun _ ht => mc_mem u ht

variable (R c) in
def tensorQuotientMap (φ : E ⟶ E') : Q R E c →+ Q R E' c :=
  QuotientAddGroup.map (Loc R E c).toAddSubgroup (Loc R E' c).toAddSubgroup (mE R φ c).toAddMonoidHom fun _ ht => mE_mem_Loc φ ht

theorem Q.ext {N : Type*} [AddCommGroup N] {l l' : Q R E c →+ N}
    (h : ∀ a m, l ((Loc R E c).mkQ (a ⊗ₜ m)) = l' ((Loc R E c).mkQ (a ⊗ₜ m))) : l = l' := by
  refine AddMonoidHom.ext fun x => ?_
  obtain ⟨t, rfl⟩ := (Loc R E c).mkQ_surjective x
  induction t using TensorProduct.induction_on with
  | zero => simp only [map_zero]
  | add x y hx hy => simp only [map_add, hx, hy]
  | tmul a m => exact h a m

variable (R) in
def T : (C ⥤ AddCommGrpCat.{1}) ⥤ (C ⥤ AddCommGrpCat.{1}) where
  obj E :=
    { obj c := AddCommGrpCat.of (Q R E c)
      map u := AddCommGrpCat.ofHom (qc R E u)
      map_id c := AddCommGrpCat.hom_ext (Q.ext fun _ _ => congrArg (Loc R E c).mkQ (mc_id _))
      map_comp u v := AddCommGrpCat.hom_ext (Q.ext fun _ _ => congrArg (Loc R E _).mkQ (mc_comp u v _)) }
  map φ :=
    { app c := AddCommGrpCat.ofHom (tensorQuotientMap R c φ)
      naturality _ _ u := AddCommGrpCat.hom_ext (Q.ext fun a m => congrArg (Loc R _ _).mkQ (sectionTensorProduct_map_comm φ u (a ⊗ₜ m)).symm) }
  map_id _ := NatTrans.ext (funext fun _ => AddCommGrpCat.hom_ext (Q.ext fun _ _ => rfl))
  map_comp _ _ := NatTrans.ext (funext fun _ => AddCommGrpCat.hom_ext (Q.ext fun _ _ => rfl))

instance : (T R).Additive where
  map_add {_ E' φ ψ} := NatTrans.ext (funext fun c => AddCommGrpCat.hom_ext (Q.ext fun a m =>
    (congrArg (Loc R E' c).mkQ (TensorProduct.tmul_add a ((φ.app c).hom m) ((ψ.app c).hom m))).trans (map_add _ _ _)))

theorem flat_int_of_torsionFree {A : Type} [AddCommGroup A] (tf : ∀ (n : ℕ) (a : A), n ≠ 0 → n • a = 0 → a = 0) : Module.Flat ℤ A := by
  rw [IsDedekindDomain.flat_iff_torsion_eq_bot, eq_bot_iff]
  rintro a ⟨⟨n, hn⟩, h⟩
  exact tf n.natAbs a (Int.natAbs_ne_zero.2 (nonZeroDivisors.ne_zero hn)) (natAbs_nsmul_eq_zero.2 h)

theorem exists_ker [Module.Flat ℤ (R.obj c)] {u : c ⟶ c'} {ε : R.obj c} (he : IsIdempotentElem ε)
    (surj : Function.Surjective (R.map u).hom) (ker : RingHom.ker (R.map u).hom = Ideal.span {1 - ε})
    {t : SectionTensorProduct R E c} (ht : mc R E u t = 0) :
    ∃ s : R.obj c ⊗[ℤ] LinearMap.ker (E.map u).hom.toIntLinearMap, (Submodule.subtype _).lTensor _ s = ε • t := by
  refine (Module.Flat.lTensor_exact (R.obj c) (LinearMap.exact_subtype_ker_map (E.map u).hom.toIntLinearMap) _).1 ?_
  let σ : R.obj c' →+ R.obj c := (R.map u).hom.toAddMonoidHom.liftOfSurjective surj ⟨AddMonoidHom.mulLeft ε, fun a ha => by
    have : a ∈ Ideal.span {1 - ε} := ker ▸ ha
    obtain ⟨b, rfl⟩ := Ideal.mem_span_singleton'.1 this
    change ε * (b * (1 - ε)) = 0
    rw [mul_left_comm, he.mul_one_sub_self, mul_zero]⟩
  have hσ : ∀ a, σ ((R.map u).hom a) = ε * a := fun a =>
    AddMonoidHom.liftOfRightInverse_comp_apply (R.map u).hom.toAddMonoidHom _ _ _ a
  have key : ∀ t : SectionTensorProduct R E c, (E.map u).hom.toIntLinearMap.lTensor _ (ε • t) = σ.toIntLinearMap.rTensor _ (mc R E u t) := by
    intro t
    induction t using TensorProduct.induction_on with
    | zero => simp only [map_zero, smul_zero]
    | add x y hx hy => simp only [map_add, smul_add, hx, hy]
    | tmul a m => rw [smul_tmul_eq_mul_tmul, mc_tmul, ← hσ]; rfl
  rw [key, ht, map_zero]

theorem qE_injective_of_flat (fl : ∀ c, Module.Flat ℤ (R.obj c)) (φ : E ⟶ E') (h : ∀ c, Function.Injective (φ.app c).hom) :
    Function.Injective (tensorQuotientMap R c φ) := by
  refine (injective_iff_map_eq_zero _).2 fun x hx => ?_
  obtain ⟨t, rfl⟩ := (Loc R E c).mkQ_surjective x
  have h1 : mE R φ c t ∈ Loc R E' c := (Submodule.Quotient.mk_eq_zero _).1 hx
  refine (Submodule.Quotient.mk_eq_zero _).2 fun q hq => ?_
  obtain ⟨ε, he, he1, he2⟩ := h1 q hq
  refine ⟨ε, he, he1, fun d v hv => ?_⟩
  have h2 : Function.Injective (mE R φ d) :=
    Module.Flat.lTensor_preserves_injective_linearMap (M := R.obj d) (φ.app d).hom.toIntLinearMap (h d)
  exact h2 (by rw [← sectionTensorProduct_map_comm, he2 d v hv, map_zero])

theorem qE_surjective_of_surjective_app (φ : E ⟶ E') (h : Function.Surjective (φ.app c).hom) : Function.Surjective (tensorQuotientMap R c φ) := by
  intro x
  obtain ⟨t, rfl⟩ := (Loc R E' c).mkQ_surjective x
  obtain ⟨s, rfl⟩ := LinearMap.lTensor_surjective (R.obj c) (g := (φ.app c).hom.toIntLinearMap) h t
  exact ⟨(Loc R E c).mkQ s, rfl⟩

end ReciprocityAllWeights.EtaleCohomologyOfVarieties.DeRhamComparison.TensorA
