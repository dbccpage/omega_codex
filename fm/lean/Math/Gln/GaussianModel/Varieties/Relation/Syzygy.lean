import Gln.GaussianModel.Varieties.Relation.ThickDiagonalSolutions
import Gln.GaussianModel.Varieties.Jets.Omega

noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace GaussianVarieties.Omega
open GaussianCohomology GaussianFoundations.Laurent Marked TensorProduct
open Jets (kos kos_apply GradedSubspaceAction)
variable {S : Blocks} {R α β κ σ V V' : Type} [OpField R] [Algebra Qbar R] [Fintype α] [Fintype β] [Fintype κ] [AddCommGroup V] [Module R V] [AddCommGroup V'] [Module R V']
  {g h : S.ι → ℤ} {n : ℕ}

def hom [LinearOrder σ] (x : σ → Module.End R V) (A : Finset σ → Submodule R V) : ℝ := homology (kos x) (.pi .univ A)

theorem homology_map {d d'} {j : V →ₗ[R] V'} (inj : Function.Injective j) (c : ∀ v, d' (j v) = j (d v)) (A : Submodule R V) :
    homology (d' : Module.End R V') (A.map j) = homology (d : Module.End R V) A := by
  rw [homology, ← Submodule.map_comp, show d' ∘ₗ j = j ∘ₗ d from LinearMap.ext c, Submodule.map_comp, realDim_map_eq₂ fun _ _ => (map_eq_zero_iff _ inj).1,
    realDim_map_eq₂ fun _ _ => (map_eq_zero_iff _ inj).1, homology]

theorem hom_map [LinearOrder σ] {x : σ → Module.End R V} {x' : σ → Module.End R V'} {j : V →ₗ[R] V'} (inj : Function.Injective j) (c : ∀ i v, x' i (j v) = j (x i v))
    (A : _ → Submodule R V) : hom x' (fun T => (A T).map j) = hom x A :=
  by rw [hom, hom, ← homology_map (d := kos x) (d' := kos x') (j := j.compLeft _) inj.comp_left fun _ => by ext; simp [kos_apply, c]]
     exact congrArg _ (SetLike.coe_injective (Set.piMap_image_univ_pi (fun _ => j) (A ·)).symm)

variable (R α) in
def mul {A : Type} [CommRing A] [Algebra Qbar A] : A →+* Module.End R (α → R ⊗[Qbar] A) where
  toFun f := (LinearMap.mulRight R (1 ⊗ₜ f)).compLeft α
  map_one' := LinearMap.ext fun _ => funext fun _ => mul_one _
  map_mul' _ _ := LinearMap.ext fun _ => funext fun _ => by simp [mul_assoc, mul_comm]
  map_zero' := LinearMap.ext fun _ => funext fun _ => by simp
  map_add' _ _ := LinearMap.ext fun _ => funext fun _ => by simp [tmul_add, mul_add]

omit [Fintype α] in
@[simp] theorem mul_apply {A : Type} [CommRing A] [Algebra Qbar A] (f : A) (v a) : mul R α f v a = v a * 1 ⊗ₜ f := rfl

variable (S n) in
abbrev axis (j : Fin (S.width + 1)) : S.Ring := S.reduce (S.axes Qbar (S.units n) j)

variable (n) in
abbrev terms (X : Submodule R (α → R ⊗[Qbar] S.Ring)) (g : S.ι → ℤ) (T : Finset (Fin (S.width + 1))) := rows S R α (fun k => g k + T.card * (S.units n k : ℕ)) ⊓ X

theorem koszul_eq : Problem.koszul S R α (S.units n) = kos (mul R α <| axis S n ·) := by
  refine LinearMap.ext fun v => funext fun U => funext fun a => ?_
  simp only [Problem.koszul_apply, RamanujanBound.Koszul.coef, map_sum, tmul_sum, Finset.mul_sum]; rw [Finset.sum_comm]
  simp [kos_apply, apply_ite S.reduce, tmul_ite, -zsmul_eq_mul]

theorem homology_eq (P : Problem S R α) (θ) : (P.map θ).homology (S.units n) g = hom (mul R α <| axis S n ·) (terms n (solutions n θ P) g) := by
  unfold hom terms; simp only [rows_inf]; rw [← koszul_eq]; rfl

section
variable (n) (A : Finset (Fin (S.width + 1)) → Submodule R (κ → R ⊗[Qbar] S.Ring)) [∀ T, FinDim R (A T)]

def strand (b : Bool) : Submodule R (Finset (Fin (S.width + 1)) × κ → R ⊗[Qbar] S.Ring) :=
  (Submodule.pi .univ A ⊓ (bif b then kos (mul R κ <| axis S n ·) else 0).ker).map (LinearEquiv.curry ..).symm.toLinearMap

instance (b) : FinDim R (strand n A b) := inferInstanceAs (FinDim R (Submodule.map ..))

theorem hom_cross (Z : Submodule R (β → R ⊗[Qbar] S.Ring)) :
    hom (fun j => (mul R κ (axis S n j)).compLeft β) (fun T => cross (A T) Z) = 2 * rdim R (cross (strand n A true) Z) - rdim R (cross (strand n A false) Z) := by
  let e : (β → Finset (Fin (S.width + 1)) × κ → R ⊗[Qbar] S.Ring) ≃ₗ[R] Finset (Fin (S.width + 1)) → β → κ → R ⊗[Qbar] S.Ring :=
    { toFun r T b k := r b (T, k), invFun r b p := r p.1 b p.2, map_add' _ _ := rfl, map_smul' _ _ := rfl }
  have key (b) : rdim R (cross (strand n A b) Z) = rdim R ↥(Submodule.pi .univ (fun T => cross (A T) Z) ⊓ (bif b then kos fun j => (mul R κ (axis S n j)).compLeft β else 0).ker) := by
    refine .trans (congrArg (fun A : Submodule R _ => rdim R A) (Submodule.ext fun r => ?_)) (realModuleDim_congr (e.ofSubmodule' _))
    simp only [mem_cross, strand, Submodule.mem_map_equiv, Submodule.mem_comap, Submodule.mem_inf, Submodule.mem_pi, Set.mem_univ, true_imp_iff, forall_and]
    refine and_right_comm.trans (and_congr (and_congr forall_comm Prod.forall) ?_)
    cases b; exacts [by simp, by simpa [funext_iff, kos_apply, e] using forall_comm]
  rw [key, key, hom, homology, ← exc_ker_eq_rdim_map, exc, Bool.cond_false, LinearMap.ker_zero, inf_top_eq, Bool.cond_true]; ring

end

variable (S R α) in
abbrev BivariateModule := α → R ⊗[Qbar] (S.Ring ⊗[Qbar] S.Ring)

def swap : BivariateModule S R α ≃ₗ[R] BivariateModule S R α := .piCongrRight fun _ => (TensorProduct.comm ..).baseChange ..

def first (φ : S.Ring →ₗ[Qbar] Qbar) : BivariateModule S R α →ₗ[R] α → R ⊗[Qbar] S.Ring := ((slice φ).baseChange R).compLeft α

def spread (g) : (α × S.Index g → R ⊗[Qbar] S.Ring) →ₗ[R] BivariateModule S R α := .pi (expand g)

def box (Y Y' : Submodule R (α → R ⊗[Qbar] S.Ring)) (I : Ideal (S.Ring ⊗[Qbar] S.Ring)) : Submodule R (BivariateModule S R α) :=
  (⨅ φ, Y.comap (first φ ∘ₗ swap.toLinearMap)) ⊓ ((⨅ φ, Y'.comap (first φ)) ⊓ .pi .univ fun _ => (I.restrictScalars Qbar).baseChange R)

variable {X Y Y' : Submodule R (α → R ⊗[Qbar] S.Ring)} {I : Ideal (S.Ring ⊗[Qbar] S.Ring)}

section
omit [Fintype α]

theorem mem_box {z} : z ∈ box Y Y' I ↔ (∀ φ, first φ (swap z) ∈ Y) ∧ (∀ φ, first φ z ∈ Y') ∧ ∀ a, z a ∈ (I.restrictScalars Qbar).baseChange R := by simp [box]

theorem first_spread (φ v) : first φ (spread (R := R) (α := α) g v) = contract g φ v := funext fun a => by
  simp only [first, spread, LinearMap.compLeft_apply, Function.comp, LinearMap.pi_apply, expand_apply, map_sum, contract_apply, ← LinearMap.comp_apply, ← LinearMap.baseChange_comp]; rfl

theorem first_swap (φ v) : first φ (swap (spread (R := R) (α := α) g v)) = ∑ p, φ (S.basis g p) • unpack v p := funext fun a => by
  simp only [first, swap, spread, LinearMap.compLeft_apply, Function.comp, LinearEquiv.piCongrRight_apply, LinearMap.pi_apply, expand_apply, map_sum, Finset.sum_apply]
  exact Finset.sum_congr rfl fun p _ => by rw [Pi.smul_apply, show unpack v p a = v (a, p) from rfl]; induction v (a, p) <;> simp [*]

theorem exists_dual (p : S.Index g) : ∃ φ, ∀ v, first φ (swap (spread (R := R) (α := α) g v)) = unpack v p := ((S.basis g).coord p).exists_extend.imp fun φ e v => by
  simp [first_swap, show ∀ x : S.sections g, φ x = _ from LinearMap.congr_fun e, Finsupp.single_apply]

theorem spread_injective : Function.Injective (spread (R := R) (α := α) g) := fun v w e => funext fun p =>
  let ⟨_, h⟩ := exists_dual (R := R) (α := α) p.2; congrFun (show unpack v p.2 = unpack w p.2 by rw [← h, e, h]) p.1

theorem exists_spread {z : BivariateModule S R α} (m : ∀ φ, first φ z ∈ rows S R α g) : ∃ v, spread g v = z := by
  obtain ⟨ψ, e⟩ := exists_coordinates (R := R) g
  refine ⟨fun p => first (ψ p.2) (swap z) p.1, sub_eq_zero.1 (funext fun a => ?_)⟩
  have zero {B M : Type} [Ring B] [Algebra Qbar B] [AddCommGroup M] [Module Qbar M] {v : B ⊗[Qbar] M} (h : ∀ l, slice l v = 0) : v = 0 := by simpa using (mem_baseChange (A := ⊥)).2 h
  have comm (l φ) (z : BivariateModule S R α) : slice φ (slice l (z a)) = slice l (first φ z a) := by
    simp only [first, LinearMap.compLeft_apply, Function.comp]; induction z a with | tmul => simp | add _ _ p q => simp only [map_add, p, q]
  refine zero fun l => zero fun φ => ?_
  rw [comm, map_sub, Pi.sub_apply, first_spread, contract_eq, combo_apply, ← e _ (m φ a trivial), sub_eq_zero.2 (Finset.sum_congr rfl fun p _ => congrArg (· ⊗ₜ _) ?_), map_zero]
  simp only [first, swap, LinearMap.compLeft_apply, Function.comp, LinearEquiv.piCongrRight_apply]
  induction z a with
  | add _ _ p q => simp only [map_add, p, q]
  | tmul r f => induction f with | tmul => simp [smul_smul, mul_comm] | add _ _ p q => simp only [tmul_add, map_add, p, q]

theorem box_eq : box Y (rows S R α g ⊓ X) I = ((Submodule.pi .univ fun _ => Y).comap unpack ⊓ omega g I X).map (spread g) := by
  have mem (v) : spread g v ∈ box Y (rows S R α g ⊓ X) I ↔ v ∈ (Submodule.pi .univ fun _ => Y).comap unpack ⊓ omega g I X := by
    rw [mem_box, Submodule.mem_inf, mem_omega]
    exact and_congr ⟨fun h p _ => let ⟨φ, e⟩ := exists_dual (R := R) (α := α) p; e v ▸ h φ, fun h φ => first_swap φ v ▸ sum_mem fun p _ => Y.smul_of_tower_mem _ (h p trivial)⟩
      (and_congr_left' (forall_congr' fun φ => by rw [first_spread]; exact and_iff_right fun a _ => (range_combo _).le ⟨_, (contract_eq ..).symm⟩))
  refine le_antisymm (fun z m => ?_) (Submodule.map_le_iff_le_comap.2 fun v => (mem v).2)
  obtain ⟨v, rfl⟩ := exists_spread fun φ => ((mem_box.1 m).2.1 φ).1
  exact ⟨v, (mem v).1 m, rfl⟩

theorem swap_swap (z : BivariateModule S R α) : swap (swap z) = z := funext fun a => by
  simp only [swap, LinearEquiv.piCongrRight_apply]; induction z a <;> simp_all

theorem swap_mem {δ f} (m : f ∈ S.thick n δ) : TensorProduct.comm Qbar _ _ f ∈ S.thick n δ := by
  refine (show (((S.var Qbar).snd (S.var Qbar)).pair ((S.var Qbar).fst (S.var Qbar))).ring f = TensorProduct.comm Qbar _ _ f from ?_) ▸ Jets.swap_mem_thick (S.var Qbar) m
  clear m
  induction f with
  | tmul a b => exact show (1 : S.Ring) ⊗ₜ[Qbar] a * b ⊗ₜ 1 = b ⊗ₜ a by simp
  | add _ _ a b => exact (map_add ..).trans ((congrArg₂ _ a b).trans (map_add ..).symm)

theorem box_swap (δ) : box Y Y' (S.thick n δ) = (box Y' Y (S.thick n δ)).map swap.toLinearMap := by
  have key {Y Y' : Submodule R (α → _)} {z} (m : z ∈ box Y Y' (S.thick n δ)) : swap z ∈ box Y' Y (S.thick n δ) := by
    obtain ⟨a, b, c⟩ := mem_box.1 m
    refine mem_box.2 ⟨by rwa [swap_swap], a, fun k => ?_⟩
    obtain ⟨y, e⟩ := c k
    simp only [swap, LinearEquiv.piCongrRight_apply, ← e]; clear e
    induction y with
    | add _ _ a b => simpa using add_mem a b
    | tmul r f =>
      exact Submodule.tmul_mem_baseChange_of_mem r (p := (S.thick n δ).restrictScalars Qbar) (swap_mem f.2)
  exact le_antisymm (fun z m => ⟨_, key m, swap_swap z⟩) (Submodule.map_le_iff_le_comap.2 fun _ => key)

end

@[elab_as_elim] theorem prod_induction {p : S.Ring ⊗[Qbar] S.Ring → Prop} {f} (m : f ∈ Submodule.map₂ (mk ..) (S.sections g) (S.sections h)) (zero : p 0)
    (tmul : ∀ a b, a ∈ S.sections g → b ∈ S.sections h → p (a ⊗ₜ b)) (add : ∀ x y, p x → p y → p (x + y)) : p f := by
  obtain ⟨f, rfl⟩ := (map₂_eq_range_lift_comp_mapIncl ..).le m; clear m zero
  induction f with | tmul a b => exact tmul _ _ a.2 b.2 | add _ _ a b => rw [map_add]; exact add _ _ a b

variable (X) in
def rowGradedModule (h : ∀ f, ∀ v ∈ X, mul R α f v ∈ X) : GradedSubspaceAction (fun g => ((S.var Qbar).deg g : Set (S.var Qbar).A)) R (α → R ⊗[Qbar] S.Ring) :=
  ⟨(rows S R α · ⊓ X), mul R α (A := S.Ring), fun d m => ⟨fun a t => Blocks.mul_mem_values _ (m.1 a t) d fun _ => rfl, h _ _ m.2⟩, fun _ => FinDim.ne_top⟩

set_option maxHeartbeats 400000 in
theorem exists_syzygy (h) (I) : ∃ (N : _) (e : BivariateModule S R α ≃ₗ[R] _), Jets.IsSyzygy (X := S.var Qbar) I (rowGradedModule X h) N ∧ (∀ (f : S.Ring ⊗[Qbar] S.Ring) z, N.act f (e z) = e (mul R α f z)) ∧
    ∀ g h, N.deg (g, h) = (box (rows S R α g ⊓ X) (rows S R α h ⊓ ⊤) I).map e.toLinearMap := by
  classical
  let e : (α → R ⊗[Qbar] S.Ring) ⊗[Qbar] S.Ring ≃ₗ[R] BivariateModule S R α := .ofBijective (.pi fun a => (AlgebraTensorModule.assoc Qbar Qbar R R S.Ring S.Ring).toLinearMap ∘ₗ
    AlgebraTensorModule.map (.proj a) .id) <| by
      convert ((TensorProduct.comm ..).trans ((piRight Qbar Qbar S.Ring fun _ : α => R ⊗[Qbar] S.Ring).trans
        (.piCongrRight fun _ => (TensorProduct.comm ..).trans (TensorProduct.assoc ..)))).bijective
      funext z; induction z with | tmul => rfl | add _ _ a b => rw [map_add, map_add, a, b]
  have ev (v y a) : e (v ⊗ₜ y) a = ((mk Qbar S.Ring S.Ring).flip y).baseChange R (v a) := show AlgebraTensorModule.assoc Qbar Qbar R R _ _ (v a ⊗ₜ y) = _ by
    induction v a <;> simp_all [add_tmul]
  have act (a b v y) : mul R α (a ⊗ₜ[Qbar] b) (e (v ⊗ₜ y)) = e (mul R α a v ⊗ₜ (b * y)) := funext fun k => by
    simp only [mul_apply, ev]; induction v k <;> simp [add_mul, mul_comm y, *]
  have span (g h) : (Submodule.span R (.image2 (· ⊗ₜ ·) ↑(rows S R α g ⊓ X) ↑(S.sections h))).map e.toLinearMap = box (rows S R α g ⊓ X) (rows S R α h ⊓ ⊤) ⊤ := by
    have sum (v) : spread h v = e (∑ p, unpack v p ⊗ₜ (S.basis h p).1) := funext fun a => by simp [ev, spread, expand_apply, unpack]
    rw [box_eq]
    refine le_antisymm (Submodule.map_le_iff_le_comap.2 (Submodule.span_le.2 (Set.image2_subset_iff.2 fun v m y d => ?_))) (Submodule.map_le_iff_le_comap.2 fun v m =>
      ⟨_, sum_mem fun p _ => Submodule.subset_span (Set.mem_image2_of_mem (m.1 p trivial) (S.basis h p).2), (sum v).symm⟩)
    refine ⟨fun p => (S.basis h).repr ⟨y, d⟩ p.2 • v p.1, ⟨fun p _ => Submodule.smul_of_tower_mem _ ((S.basis h).repr ⟨y, d⟩ p) m, by simp [mem_omega]⟩, (sum _).trans (congrArg e ?_)⟩
    refine .trans ?_ congr(v ⊗ₜ ($((S.basis h).sum_repr ⟨y, d⟩)).1)
    simp only [Submodule.coe_sum, tmul_sum, Submodule.coe_smul, ← smul_tmul]; rfl
  have single (r : R) (f : S.Ring ⊗[Qbar] S.Ring) (a) : e.symm (mul R α f (e (e.symm (Pi.single a (r ⊗ₜ 1))))) = e.symm (Pi.single a (r ⊗ₜ f)) := by
    rw [e.apply_symm_apply]; exact congrArg _ (funext fun k => by simp [Pi.single_apply])
  clear_value e
  have split (Y Y' : Submodule R (α → _)) (z) : z ∈ box Y Y' I ↔ z ∈ box Y Y' ⊤ ∧ ∀ a, z a ∈ (Submodule.restrictScalars Qbar (I : Ideal (S.Ring ⊗[Qbar] S.Ring))).baseChange R := by
    simp [mem_box, and_assoc]
  have ideal {f : S.Ring ⊗[Qbar] S.Ring} {z : BivariateModule S R α} (a) (k : ∀ l, slice l (z a) * f ∈ I) :
    mul R α f z a ∈ (Submodule.restrictScalars Qbar (I : Ideal (S.Ring ⊗[Qbar] S.Ring))).baseChange R := mem_baseChange.2 fun l => (slice_mul l (z a) f).symm ▸ k l
  refine ⟨⟨fun p => (box (rows S R α p.1 ⊓ X) (rows S R α p.2 ⊓ ⊤) I).comap e.toLinearMap, e.symm.conjRingEquiv.toRingHom.comp (mul R α (A := S.Ring ⊗[Qbar] S.Ring)),
    fun {p q f z} d m => ?_, fun p => ?_⟩, e.symm, ⟨fun a b v y => e.symm_apply_eq.2 (act ..), fun c v => funext fun k => ?_, fun g h => ?_⟩, fun f z => congrArg (e.symm <| mul R α f ·) (e.apply_symm_apply z),
    fun _ _ => Submodule.comap_equiv_eq_map_symm ..⟩
  · obtain ⟨⟨z, s, eq⟩, i⟩ := (span ..).symm ▸ (split ..).1 m
    obtain rfl := e.injective eq
    show e (e.symm (mul R α (A := S.Ring ⊗[Qbar] S.Ring) f (e z))) ∈ box ..
    rw [e.apply_symm_apply, split, ← span]
    refine ⟨?_, fun a => ideal a fun l => Ideal.mul_mem_right _ _ (mem_baseChange.1 (i a) l)⟩
    refine (Submodule.span_le (p := .comap (mul R α (A := S.Ring ⊗[Qbar] S.Ring) f ∘ₗ e.toLinearMap) (.map e.toLinearMap (.span R _)))).2
      (Set.image2_subset_iff.2 fun v m y k => ?_) s
    refine prod_induction d (by simp) (fun a b x w => ⟨_, Submodule.subset_span (Set.mem_image2_of_mem ((rowGradedModule X h).act_mem x m)
      (Blocks.mul_mem_sections w k fun _ => add_comm ..)), (act ..).symm⟩) fun _ _ a b => ?_
    rw [SetLike.mem_coe, Submodule.mem_comap, map_add]; exact add_mem (Submodule.mem_comap.1 a) (Submodule.mem_comap.1 b)
  · have : FinDim R ↥((Submodule.pi .univ fun _ => rows S R α p.1 ⊓ X).comap unpack ⊓ omega p.2 I ⊤) := finDim_of_le (B := rows S R _ p.1) fun v m k _ => (m.1 k.2 trivial).1 k.1 trivial
    rw [Submodule.comap_equiv_eq_map_symm, box_eq]; exact FinDim.ne_top
  · show v k * 1 ⊗ₜ algebraMap Qbar S.Ring c = c • v k; simp [Algebra.algebraMap_eq_smul_one, ← Algebra.TensorProduct.one_def]
  · refine Submodule.ext fun z => (split ..).trans (and_congr (by rw [← span]; exact e.injective.mem_set_image) ⟨fun m => ?_, fun m a => ?_⟩)
    · rw [← e.symm_apply_apply z, ← Finset.univ_sum_single (e z), map_sum]
      refine sum_mem fun a _ => ?_
      obtain ⟨y, k⟩ := m a
      erw [← k]; clear k
      induction y with
      | add _ _ a b => simpa only [map_add, Pi.single_add] using add_mem a b
      | tmul r f =>
        refine Submodule.mem_iSup_of_mem f.1 (Submodule.mem_iSup_of_mem f.2 ⟨e.symm (Pi.single a (r ⊗ₜ 1)), ?_⟩)
        exact single r f.1 a
    · refine (iSup₂_le ?_ : _ ≤ Submodule.comap (LinearMap.proj (R := R) (φ := fun _ => R ⊗[Qbar] (S.Ring ⊗[Qbar] S.Ring)) a ∘ₗ e.toLinearMap)
        ((Submodule.restrictScalars Qbar (I : Ideal (S.Ring ⊗[Qbar] S.Ring))).baseChange R)) m
      rintro f m _ ⟨z, rfl⟩
      exact (congrFun (e.apply_symm_apply _) a).symm.subst (motive := (· ∈ Submodule.baseChange R _)) (ideal a fun _ => Ideal.mul_mem_left _ _ m)

end GaussianVarieties.Omega
