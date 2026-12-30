import Gln.GaussianModel.Varieties.Product.KernelMatrices
import Gln.GaussianModel.Varieties.Relation.Syzygy
import Gln.GaussianModel.Varieties.CycleClasses.ProblemProducts

noncomputable section

set_option backward.isDefEq.respectTransparency false
namespace GaussianVarieties
open GaussianCohomology GaussianFoundations.Laurent RamanujanBound TensorProduct Module Function MulOpposite

variable {S T : Blocks}

def Blocks.Mark.sum (m : S.Mark) (m' : T.Mark) : (S.prod T).Mark
  | .inl i => m i
  | .inr i => m' i

variable (T) in
def Problem.inl {F α : Type} (W : Problem S F α) : Problem (S.prod T) F α := Prod.map (·.sum .zero) id '' W

variable (S) in
def Problem.inr {F α : Type} (W : Problem T F α) : Problem (S.prod T) F α := Prod.map (.sum .zero) id '' W

namespace Product

variable (S T) in
@[irreducible] def iso : S.Ring ⊗[Qbar] T.Ring ≃ₐ[Qbar] (S.prod T).Ring := (Class.exists_ringEquiv ((S.var Qbar).prod (T.var Qbar))).choose

theorem iso_reduce (f) : iso S T ((S.embedded Qbar).prodReduce (T.embedded Qbar) f) = (S.prod T).reduce f := by
  rw [iso]; exact (Class.exists_ringEquiv ((S.var Qbar).prod (T.var Qbar))).choose_spec f

variable (S) in
@[irreducible] def cut : Dual Qbar T.Ring →ₗ[Qbar] (S.prod T).Ring →ₗ[Qbar] S.Ring :=
  ((LinearMap.lTensorHom S.Ring).compr₂ (TensorProduct.rid Qbar S.Ring).toLinearMap).compl₂ (iso S T).symm.toLinearMap

@[simp] theorem cut_tmul (φ x y) : cut S φ (iso S T (x ⊗ₜ y)) = φ y • x := by simp [cut]

@[elab_as_elim] theorem iso_induction {P : (S.prod T).Ring → Prop} (f) (tmul : ∀ x y, P (iso S T (x ⊗ₜ y))) (add : ∀ f g, P f → P g → P (f + g)) : P f :=
  (iso S T).surjective.forall.2 (fun f => f.inductionOn tmul fun _ _ a b => by rw [map_add]; exact add _ _ a b) f

theorem mem_twoSided {I : Ideal S.Ring} {J : Ideal T.Ring} {f} : f ∈ I.map (Algebra.TensorProduct.includeLeft (S := Qbar)) ⊔ J.map Algebra.TensorProduct.includeRight ↔
    ∀ φ : Dual Qbar T.Ring, (∀ y ∈ J, φ y = 0) → cut S φ (iso S T f) ∈ I := by
  have k := Algebra.TensorProduct.map_ker (Ideal.Quotient.mkₐ Qbar I) (Ideal.Quotient.mkₐ Qbar J) Ideal.Quotient.mk_surjective Ideal.Quotient.mk_surjective
  rw [show RingHom.ker (Ideal.Quotient.mkₐ Qbar I) = I from Ideal.mk_ker, show RingHom.ker (Ideal.Quotient.mkₐ Qbar J) = J from Ideal.mk_ker] at k
  let π := TensorProduct.map (Ideal.Quotient.mkₐ Qbar I).toLinearMap (Ideal.Quotient.mkₐ Qbar J).toLinearMap
  have this (μ) (φ : Dual Qbar (T.Ring ⧸ J)) : φ (left μ (π f)) = μ (Ideal.Quotient.mkₐ Qbar I (cut S (φ ∘ₗ (Ideal.Quotient.mkₐ Qbar J).toLinearMap) (iso S T f))) :=
    f.inductionOn (by simp [π, mul_comm, -Ideal.Quotient.mkₐ_eq_mk]) (by simp +contextual)
  refine (SetLike.ext_iff.1 k f).symm.trans (show π f = 0 ↔ _ from ⟨fun z φ h => ?_, fun h => left_ext fun μ => eval_apply_injective Qbar (LinearMap.ext fun φ => ?_)⟩)
  · exact Ideal.Quotient.eq_zero_iff_mem.1 ((forall_dual_apply_eq_zero_iff Qbar _).1 fun μ => (this μ ((J.restrictScalars Qbar).liftQ φ h)).symm.trans (by simp [z]))
  · simp [this, Ideal.Quotient.eq_zero_iff_mem.2 (h (φ ∘ₗ (Ideal.Quotient.mkₐ Qbar J).toLinearMap) fun y m => by simp [Ideal.Quotient.eq_zero_iff_mem.2 m])]

theorem eq_zero_of_cut {f : (S.prod T).Ring} (h : ∀ φ, cut S φ f = 0) : f = 0 := by
  simpa using (mem_twoSided (I := ⊥) (J := ⊥) (f := (iso S T).symm f)).2 (by simp [h])

theorem iso_mem_mark {m : (S.prod T).Mark} {u f} : iso S T f ∈ (m.ideal u).map (S.prod T).reduce ↔
    f ∈ ((Blocks.Mark.ideal (S := S) (m <| .inl ·) (u ∘ .inl)).map S.reduce).map (Algebra.TensorProduct.includeLeft (S := Qbar)) ⊔
      ((Blocks.Mark.ideal (S := T) (m <| .inr ·) (u ∘ .inr)).map T.reduce).map Algebra.TensorProduct.includeRight := by
  refine .trans (SetLike.ext_iff.1 (show _ = Ideal.map (iso S T).toAlgHom _ from ?_) _) (Ideal.apply_mem_of_equiv_iff (f := (iso S T).toRingEquiv))
  simp only [Blocks.Mark.ideal, iSup_sum, Ideal.map_sup, Ideal.map_iSup, Ideal.map_mapₐ]
  refine congrArg₂ _ (iSup_congr fun i => ?_) (iSup_congr fun i => ?_) <;> refine congrArg (Ideal.map · _) (MvPolynomial.algHom_ext fun j => ?_) <;>
    refine (iso_reduce _).symm.trans (congrArg _ (((congrArg _ (MvPolynomial.rename_X ..)).trans (MvPolynomial.aeval_X ..)).trans ?_))
  exacts [congrArg (S.reduce · ⊗ₜ 1) (MvPolynomial.rename_X ..).symm, congrArg (1 ⊗ₜ T.reduce ·) (MvPolynomial.rename_X ..).symm]

theorem sections_prod (g) : (S.prod T).sections g = (Submodule.map₂ (mk ..) (S.sections (g ∘ .inl)) (T.sections (g ∘ .inr))).map (iso S T).toLinearMap :=
  .trans (.trans (congrArg (Submodule.map · _) (LinearMap.ext iso_reduce).symm) (Submodule.map_comp ..))
    (congrArg _ ((Embedded.prod (e := S.embedded Qbar) (e' := T.embedded Qbar)).deg_eq g).symm)

variable (T) in
def dual (h : T.ι → ℤ) (p : T.Index h) : Dual Qbar T.Ring := Subspace.dualLift _ ((T.basis h).coord p)

@[simp] theorem dual_apply {h} (p : T.Index h) (y : T.sections h) : dual T h p y = (T.basis h).repr y p := by simp [dual]

theorem eq_sum {V : Type} [AddCommGroup V] [Module Qbar V] {h} (f : Dual Qbar T.Ring →ₗ[Qbar] V) (z : ∀ φ : Dual Qbar _, (∀ y ∈ T.sections h, φ y = 0) → f φ = 0) (φ) :
    f φ = ∑ p, φ (T.basis h p) • f (dual T h p) := by
  have : (φ - ∑ p, φ (T.basis h p) • dual T h p) ∘ₗ (T.sections h).subtype = 0 := (T.basis h).ext (by simp [Finsupp.single_apply])
  simpa [sub_eq_zero] using z (φ - ∑ p, φ (T.basis h p) • dual T h p) fun y m => LinearMap.congr_fun this ⟨y, m⟩

theorem mem_sections {g} {f : (S.prod T).Ring} : f ∈ (S.prod T).sections g ↔ ∀ φ, cut S φ f ∈ S.sections (g ∘ .inl) ∧ ((∀ y ∈ T.sections (g ∘ .inr), φ y = 0) → cut S φ f = 0) := by
  rw [sections_prod]
  refine ⟨?_, fun h => ⟨∑ p, cut S (dual T (g ∘ .inr) p) f ⊗ₜ (T.basis _ p).1, sum_mem fun p _ => Submodule.apply_mem_map₂ (mk ..) (h _).1 (T.basis _ p).2,
    sub_eq_zero.1 (eq_zero_of_cut fun φ => by simpa [sub_eq_zero] using (eq_sum ((cut S).flip f) (h · |>.2) φ).symm)⟩⟩
  rintro ⟨f, m, rfl⟩ φ
  have this (U) := (Submodule.map₂_le (r := .comap (cut S φ ∘ₗ (iso S T).toLinearMap) U) (f := mk ..) (p := S.sections (g ∘ .inl)) (q := T.sections (g ∘ .inr))).2
  exact ⟨this (S.sections _) (fun x a y _ => Set.mem_of_eq_of_mem (s := S.sections _) (cut_tmul φ x y) (Submodule.smul_mem _ _ a)) m, fun z => this ⊥ (fun x _ y b => by simp [z y b]) m⟩

variable {R V E α : Type} [OpField R] [Algebra Qbar R] [AddCommGroup V] [Module R V] [Module Qbar V] [IsScalarTower Qbar R V] [AddCommGroup E] [Module R E]

variable (T R V E) in
structure Frame where
  c : Dual Qbar T.Ring →ₗ[Qbar] E →ₗ[R] V
  ins : T.Ring → V →ₗ[R] E
  mul : T.Ring → End R E
  inj {t} : (∀ φ, c φ t = 0) → t = 0
  coeff_insert_eq_smul (φ y v) : c φ (ins y v) = φ y • v
  c_mul (φ y t) : c φ (mul y t) = c (φ ∘ₗ .mulRight Qbar y) t

namespace Frame
attribute [simp] coeff_insert_eq_smul c_mul

variable (T R) in
@[simps] def self : Frame T R R (R ⊗[Qbar] T.Ring) where
  c := ⟨⟨right, fun _ _ => AlgebraTensorModule.ext (by simp [add_smul])⟩, fun _ _ => AlgebraTensorModule.ext (by simp [mul_smul])⟩
  ins y := .toSpanSingleton R _ (1 ⊗ₜ y)
  mul y := .mulRight R (1 ⊗ₜ y)
  inj h := by simpa using (mem_baseChange (U := ⊥)).2 fun φ _ => h φ
  coeff_insert_eq_smul := by simp
  c_mul φ y t := t.inductionOn (by simp) (by simp +contextual [add_mul])

variable (S T R) in
@[simps] def prod : Frame T R (R ⊗[Qbar] S.Ring) (R ⊗[Qbar] (S.prod T).Ring) where
  c := AlgebraTensorModule.lTensor R R ∘ₗ cut S
  ins y := onto R R ((iso S T).toLinearMap ∘ₗ (TensorProduct.mk ..).flip y)
  mul y := .mulRight R (1 ⊗ₜ iso S T (1 ⊗ₜ y))
  inj {t} h := left_ext fun μ => (eq_zero_of_cut fun φ => (left_over (R := R) ..).symm.trans ((congrArg _ (h φ)).trans (map_zero _))).trans (map_zero _).symm
  coeff_insert_eq_smul φ y v := v.inductionOn (by simp) (by simp +contextual)
  c_mul φ y t := t.inductionOn (fun r f => iso_induction f (by simp [← map_mul]) (by simp +contextual [add_mul, tmul_add])) (by simp +contextual [add_mul])

variable (Φ : Frame T R V E) (h : T.ι → ℤ)

variable (α) in
@[simps mul] def pi : Frame T R (α → V) (α → E) where
  c := ⟨⟨fun φ => (Φ.c φ).compLeft α, fun _ _ => by ext; simp⟩, fun _ _ => by ext; simp⟩
  ins y := (Φ.ins y).compLeft α
  mul y := (Φ.mul y).compLeft α
  inj h := funext fun a => Φ.inj fun φ => congrFun (h φ) a
  coeff_insert_eq_smul _ _ _ := funext fun _ => Φ.coeff_insert_eq_smul ..
  c_mul _ _ _ := funext fun _ => Φ.c_mul ..

@[simp] theorem pi_c (φ t a) : (Φ.pi α).c φ t a = Φ.c φ (t a) := rfl

def emb : (T.Index h → V) →ₗ[R] E := ∑ p, Φ.ins (T.basis h p) ∘ₗ .proj p

theorem c_emb (φ v) : Φ.c φ (Φ.emb h v) = ∑ p, φ (T.basis h p) • v p := by simp [emb]

theorem dual_emb (p v) : Φ.c (dual T h p) (Φ.emb h v) = v p := by simp [c_emb, Finsupp.single_apply]

theorem emb_injective : Injective (Φ.emb h) := fun u v e => funext fun p => by rw [← Φ.dual_emb h p u, e, dual_emb]

def times (A : Submodule R V) : Submodule R E := ⨅ φ, A.comap (Φ.c φ) ⊓ ⨅ _ : ∀ y ∈ T.sections h, φ y = 0, (Φ.c φ).ker

theorem mem_times {A t} : t ∈ Φ.times h A ↔ ∀ φ, Φ.c φ t ∈ A ∧ ((∀ y ∈ T.sections h, φ y = 0) → Φ.c φ t = 0) := by
  simp only [times, Submodule.mem_iInf, Submodule.mem_inf]; rfl

theorem times_eq (A) : Φ.times h A = (Submodule.pi .univ fun _ => A).map (Φ.emb h) := Submodule.ext fun t => (Φ.mem_times h).trans <| by
  refine ⟨fun m => ⟨fun p => Φ.c (dual T h p) t, fun _ _ => (m _).1, sub_eq_zero.1 (Φ.inj fun φ => ?_)⟩, ?_⟩
  · rw [map_sub, c_emb, sub_eq_zero]; exact (eq_sum (Φ.c.flip t) (m · |>.2) φ).symm
  rintro ⟨v, m, rfl⟩ φ
  rw [c_emb]
  exact ⟨sum_mem fun p _ => A.smul_of_tower_mem _ (m p trivial), fun z => Finset.sum_eq_zero fun p _ => by rw [z _ (T.basis h p).2, zero_smul]⟩

instance (A : Submodule R V) [FinDim R A] : FinDim R (Φ.times h A) := by rw [times_eq]; infer_instance

theorem rdim_times_eq_finrank_mul (A : Submodule R V) [FinDim R A] : rdim R (Φ.times h A) = finrank Qbar (T.sections h) * rdim R A := by
  rw [times_eq, ← realModuleDim_congr (Submodule.equivMapOfInjective _ (Φ.emb_injective h) _), GaussianVarieties.rdim_pi_univ_eq_sum]; simp

variable {J K ι κ : Type} [Fintype α]

def part (x : Marked R R J V) (j : K → Option J) (M : K → Ideal T.Ring) (f : K → α → R) : Submodule R (α → E) :=
  (Φ.pi α).times h (.pi .univ fun _ => x.top) ⊓ ⨅ (k) (φ : Dual Qbar T.Ring) (_ : ∀ y ∈ M k, φ y = 0), (x.cond (j k)).comap (x.form (f k) ∘ₗ (Φ.pi α).c φ)

theorem mem_part {x : Marked R R J V} {j : K → _} {M f t} : t ∈ Φ.part (α := α) h x j M f ↔ (∀ a φ, Φ.c φ (t a) ∈ x.top ∧ ((∀ y ∈ T.sections h, φ y = 0) → Φ.c φ (t a) = 0)) ∧
    ∀ k (φ : Dual Qbar T.Ring), (∀ y ∈ M k, φ y = 0) → ∑ a, x.act (op (f k a)) (Φ.c φ (t a)) ∈ x.cond (j k) := by
  simp only [part, Submodule.mem_inf, mem_times, Submodule.mem_iInf, Submodule.mem_comap, LinearMap.comp_apply, Marked.form_apply, Submodule.mem_pi, funext_iff, pi_c]
  exact and_congr_left' ⟨fun h a φ => ⟨(h φ).1 a trivial, ((h φ).2 · a)⟩, fun h φ => ⟨fun a _ => (h a φ).1, fun z a => (h a φ).2 z⟩⟩

instance (x : Marked R R J V) [FinDim R x.top] (j : K → _) (M f) : FinDim R (Φ.part (α := α) h x j M f) := Marked.finDim_inf

end Frame

theorem exists_conds {J K ι κ : Type} [Fintype α] [Fintype ι] [Finite κ] [Finite K] (h : ι → T.ι → ℤ) (d : κ → ι → T.Ring) {s : Finset J} {j : K → Option J}
    (hj : ∀ k, j k ∈ s.insertNone) (M : K → Ideal T.Ring) (f : K → α → R) : ∃ Q : Marked.Conds J R (Σ i, T.Index (h i) × α), Q.Uses s ∧
      ∀ {V E : Type} [AddCommGroup V] [Module R V] [Module Qbar V] [IsScalarTower Qbar R V] [AddCommGroup E] [Module R E] (Φ : Frame T R V E) (x : Marked R R J V),
        (∀ c v, x.act (op (algebraMap Qbar R c)) v = c • v) → ∀ A : Submodule R (ι → α → E),
          (∀ t, t ∈ A ↔ (∀ i, t i ∈ Φ.part (h i) x j M f) ∧ ∀ k a, ∑ i, Φ.mul (d k i) (t i a) = 0) → rdim R A = x.dim Q := by
  classical
  let w : ι × K ⊕ κ × α → Dual Qbar T.Ring → (Σ i, T.Index (h i) × α) → Qbar := Sum.elim (fun k φ p => if p.1 = k.1 then φ (T.basis _ p.2.1) else 0)
    fun k φ p => if p.2.2 = k.2 then φ (T.basis _ p.2.1 * d k.1 p.1) else 0
  choose t sub gen using fun k => (Submodule.fg_span_iff_fg_span_finset_subset (R := Qbar) (w k '' k.elim (fun k => {φ | ∀ y ∈ M k.2, φ y = 0}) fun _ => .univ)).1 (IsNoetherian.noetherian _)
  let g (k : ι × K ⊕ κ × α) (a) : R := k.elim (f ·.2 a) fun _ => 1
  refine ⟨⋃ k, (fun w : (Σ i, T.Index (h i) × α) → Qbar => (k.elim (j ·.2) fun _ => none, fun p => w p • g k p.2.2)) '' t k, Marked.Conds.uses_iff.2 ⟨Set.toFinite _, ?_⟩, fun {V E} _ _ _ _ _ _ Φ x lin A hA => ?_⟩
  · rintro _ ⟨_, ⟨k | k, rfl⟩, w, -, rfl⟩; exacts [hj _, by simp]
  let e : ((Σ i, T.Index (h i) × α) → V) →ₗ[R] ι → α → E := .pi fun i => (Φ.pi α).emb (h i) ∘ₗ .pi fun p => .pi fun a => .proj ⟨i, p, a⟩
  have he (v i a φ) : Φ.c φ (e v i a) = ∑ p, φ (T.basis _ p) • v ⟨i, p, a⟩ := (congrFun ((Φ.pi α).c_emb (h i) φ _) a).trans (by simp)
  have fin (v k) (U : Submodule R V) : (∀ w ∈ t k, x.form (fun p => w p • g k p.2.2) v ∈ U) ↔
      ∀ φ ∈ k.elim (fun k => {φ | ∀ y ∈ M k.2, φ y = 0}) fun _ => .univ, ∑ p, w k φ p • x.act (op (g k p.2.2)) (v p) ∈ U := by
    have := congr($(gen k) ≤ (U.restrictScalars Qbar).comap (Fintype.linearCombination Qbar fun p => x.act (op (g k p.2.2)) (v p)))
    rw [Submodule.span_le, Submodule.span_le, Set.image_subset_iff] at this
    simp only [Marked.form_apply, Algebra.smul_def (A := R), Algebra.commutes (A := R), op_mul, map_mul, End.mul_apply, lin]
    exact this.symm.to_iff
  have key (v) : v ∈ x.sol (⋃ k, (fun w : (Σ i, T.Index (h i) × α) → Qbar => (k.elim (j ·.2) fun _ => none, fun p => w p • g k p.2.2)) '' t k) ↔ e v ∈ A := by
    simp only [Marked.mem_sol, Set.forall_mem_iUnion, Set.forall_mem_image, Finset.mem_coe, fin, hA, Frame.mem_part, forall_and (α := ι), Sum.forall, Prod.forall, and_assoc]
    refine .and ⟨fun m i a φ => ?_, fun m ⟨i, p, a⟩ => by simpa [he, Finsupp.single_apply] using (m i a (dual T _ p)).1⟩ (.and (forall₄_congr fun i k φ _ => ?_) (forall₂_congr fun k a => ?_))
    · rw [he]; exact ⟨sum_mem fun p _ => x.top.smul_of_tower_mem _ (m _), fun z => Finset.sum_eq_zero fun p _ => by rw [z _ (T.basis _ p).2, zero_smul]⟩
    · simp [w, g, he, Fintype.sum_sigma, Fintype.sum_prod_type_right]
    · rw [show _ = (0 : E) ↔ _ from ⟨fun z φ => z ▸ map_zero (Φ.c φ), Φ.inj⟩]; simp [w, g, he, Fintype.sum_sigma, Fintype.sum_prod_type]
  rw [Marked.dim, realModuleDim_congr (Submodule.equivMapOfInjective e (fun u v z => funext fun ⟨i, p, a⟩ => congr($((Φ.pi α).emb_injective _ (congrFun z i)) p a)) _),
    show x.sol _ = A.comap e from Submodule.ext key, Submodule.map_comap_eq_self fun t m => ?_]
  choose v _ z using fun i => ((Φ.pi α).times_eq ..).le (((hA t).1 m).1 i).1
  exact ⟨fun p => v p.1 p.2.1 p.2.2, funext z⟩

end Product
end GaussianVarieties
