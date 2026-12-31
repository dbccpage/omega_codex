import Gln.GaussianModel.Ramanujan.Averaging.DescentVariety.GraphEquations
import Gln.GaussianModel.Ramanujan.Variety.GradedModule.GradedPieces

namespace RamanujanBound.Average.Roots

open CategoryTheory Limits Variety Function Stage

noncomputable section

variable {k : Type} [Field k] {P : Variety k} {B : P.Params} {R : Roots B} {n : ℕ} {I : Ideal P.A} {G : Graph (horizontal B I) n}
  {C D : Type} [SmallCategory C] [Abelian C] [SmallCategory D] [Abelian D]
  (F : C ⥤ D) [F.Additive] [PreservesFiniteLimits F] [PreservesFiniteColimits F]

theorem toProd_fst (a) : (R.toProd n).ring ((P.fst _).ring a) = (R.toBase n).ring a := Algebra.TensorProduct.productMap_left_apply ..
theorem toProd_coord (j) : (R.toProd n).ring (coord P j).val = (coord R.Q j).val := Algebra.TensorProduct.productMap_right_apply ..

theorem deg_injective : Injective (R.toBase n).deg := fun g h e => by
  rw [← R.retract_deg g, ← R.retract_deg h]; exact congr(R.retract $(e).1)

theorem aeval_lines (q : MvPolynomial (Fin R.s × Fin 2) k) :
    q.aeval (fun p => (R.lines n p.1).val p.2) = (R.Q.fst _).ring (q.aeval fun p => (R.L p.1).val p.2) :=
  (MvPolynomial.comp_aeval_apply _ (R.Q.fst _).alg q).symm

theorem aeval_mem (q : (spaces k (Prod.fst : Fin R.s × Fin 2 → _)).Form) :
    MvPolynomial.aeval (fun p : Fin R.s × Fin 2 => (R.L p.1).val p.2) q.val ∈ R.Q.deg (∑ i, q.deg i • (R.L i).deg) := by
  obtain ⟨d : Fin R.s → ℤ, q : MvPolynomial _ k, h⟩ := q
  change q.aeval _ ∈ R.Q.deg (∑ i, d i • (R.L i).deg)
  rw [q.as_sum, map_sum]
  refine sum_mem fun m hm => ?_
  rw [MvPolynomial.aeval_monomial, ← Algebra.smul_def, Finsupp.prod_pow]
  refine Submodule.smul_mem _ _ ?_
  convert SetLike.prod_pow_mem_graded R.Q.deg (fun p : Fin R.s × Fin 2 => (R.L p.1).deg) _ m fun p _ => (R.L p.1).mem p.2
  obtain rfl : Finsupp.weight (fun p : Fin R.s × Fin 2 => (Pi.single p.1 1 : Fin R.s → ℤ)) m = d := h (MvPolynomial.mem_support_iff.1 hm)
  simp only [Finsupp.weight_eq_sum, Finset.sum_apply, Finset.sum_smul]
  rw [Finset.sum_comm]
  simp [Pi.single_apply]

theorem generic_lines (y : (R.stage n).Point) : Generic (R.lines n) y ↔ (family B).Horizontal ((R.toBase n).pt y) := by
  rw [Map.pt_comp, ← R.generic_iff]
  exact forall_congr' fun q => by rw [Map.mem_pt _ (aeval_mem q), ← aeval_lines]

theorem irr_le [P.Homog I] {J : Ideal (R.stage n).A} (l : I ≤ (J.comap (R.toBase n).ring).radical)
    (h : ∀ z ∈ horizontal B I, ∃ c : P.Form, c.val ∉ z.ideal ∧ (R.toBase n).ring c.val ∈ J)
    (cancel : ∀ q : (spaces k (Prod.fst : Fin R.s × Fin 2 → _)).Form, q.val ≠ 0 → ∀ x,
      MvPolynomial.aeval (fun p : Fin R.s × Fin 2 => (R.lines n p.1).val p.2) q.val * x ∈ J → x ∈ J) :
    P.irr.map (R.toBase n).ring ≤ J.radical := by
  let J' := (I ⊔ P.core (J.comap (R.toBase n).ring)).map R.π.ring
  have le : J' ≤ J.radical.comap (R.Q.fst _).ring := Ideal.map_le_iff_le_comap.2 <|
    (sup_le l (core_le.trans Ideal.le_radical)).trans (Ideal.comap_radical ..).ge
  obtain ⟨t, ht⟩ := exists_finset_generic (isClosed_zeros J')
  have (w : t) : ¬ Generic R.L w := fun g => by
    have m := sup_le_iff.1 ((R.π.le_pt).2 ((ht w).2 ⟨w, w.2, le_rfl⟩))
    obtain ⟨c, n, e⟩ := h _ ⟨m.1, (R.generic_iff w).1 g⟩
    exact n (m.2 ((mem_core c.mem).2 e))
  simp only [Generic, not_forall] at this
  choose q m ne using this
  refine Ideal.map_le_iff_le_comap.2 fun a ha => ?_
  have z : R.Q.zeros J' ⊆ R.Q.zeros (.span {MvPolynomial.aeval (fun p : Fin R.s × Fin 2 => (R.L p.1).val p.2) (∏ w, q w).val}) := fun y hy => by
    obtain ⟨w, hw, l⟩ := (ht y).1 hy
    rw [mem_zeros, Ideal.span_singleton_le_iff_mem, Form.val_prod]
    exact l (Ideal.mem_of_dvd _ (map_dvd _ (Finset.dvd_prod_of_mem (q · |>.val) (Finset.mem_univ ⟨w, hw⟩))) (m ⟨w, hw⟩))
  obtain ⟨i, hi⟩ := R.affine.out (Ideal.mem_map_of_mem _ ha)
  obtain ⟨j, hj⟩ := ((Ideal.radical_isRadical J).comap _).radical_le_iff.2 le
    (zeros_subset_iff.1 z (Ideal.mul_mem_mul (Ideal.mem_span_singleton_self _) hi))
  have : IsDomain (spaces k (Prod.fst : Fin R.s × Fin 2 → _)).A := inferInstanceAs (IsDomain (MvPolynomial _ k))
  refine ⟨i * j, cancel ((∏ w, q w) ^ j) (pow_ne_zero _ (Form.val_prod _ q ▸ Finset.prod_ne_zero_iff.2 fun w _ => ne w)) _ ?_⟩
  rw [map_mul, mul_pow, map_pow, ← pow_mul, ← aeval_lines, ← map_pow] at hj
  exact hj

section
variable {M N W : Type} [AddCommGroup M] [Module (R.stage n).A M] [AddCommGroup N] [Module (R.stage n).A N] [AddCommGroup W]
  [Module (R.stage n).A W]

theorem Lies.annihilator (h : R.Lies G M) : G.ideal.map (R.toProd n).ring ≤ Module.annihilator _ M :=
  Ideal.map_le_iff_le_comap.2 fun a m => Module.mem_annihilator.2 (h.kills a m)

theorem Lies.of_exact (h : R.Lies G M) (h' : R.Lies G W) {f : N →ₗ[(R.stage n).A] M} {g : M →ₗ[(R.stage n).A] W} (i : Injective f)
    (e : Exact f g) : R.Lies G N := ⟨fun a ha m => i (by rw [map_smul, h.kills a ha, map_zero]), h.saturated.of_exact h'.saturated i e⟩

theorem Lies.of_equiv (h : R.Lies G M) (e : N ≃ₗ[(R.stage n).A] M) : R.Lies G N :=
  ⟨fun a ha m => e.injective (by rw [map_smul, h.kills a ha, map_zero]), h.saturated.of_equiv e⟩

theorem Lies.pi {ι : Type} {M : ι → Type} [∀ i, AddCommGroup (M i)] [∀ i, Module (R.stage n).A (M i)] (h : ∀ i, R.Lies G (M i)) :
    R.Lies G (∀ i, M i) := ⟨fun a ha m => funext fun i => (h i).kills a ha (m i), saturated_pi fun i => (h i).saturated⟩

theorem Lies.bijective_lines (h : R.Lies G M) (q : (spaces k (Prod.fst : Fin R.s × Fin 2 → _)).Form) (hq : q.val ≠ 0) :
    Bijective fun m : M => MvPolynomial.aeval (fun p : Fin R.s × Fin 2 => (R.lines n p.1).val p.2) q.val • m :=
  bijective_smul h.saturated ⟨_, _, aeval_lines (n := n) q.val ▸ (R.Q.fst _).map_mem (aeval_mem q)⟩ fun y hy m =>
    (hq ((generic_lines y).2 hy.2 q m)).elim

end

variable {M N : (R.stage n).Sheaf C}

theorem _root_.RamanujanBound.Average.Stage.act_eq_zero {X : Variety k} {M : X.Sheaf C} {x} (h : x ∈ Module.annihilator X.A M.el) (a b) : M.act a b x = 0 := by
  rw [← show M.act a b (X.O.proj (b - a) x) = M.act a b x by rw [X.O.proj_apply]; convert M.act_decompose a b x; exact Subsingleton.elim ..]
  refine (FreydMitchellEmbedding C).map_injective (ModuleCat.hom_ext (LinearMap.ext fun m => M.of_injective (FreydMitchellEmbedding C) b ?_))
  rw [M.of_act _ (X.O.proj_mem _ x), Module.mem_annihilator.1 (X.O.proj_mem_of_mem h _)]
  simp

theorem _root_.RamanujanBound.Average.Stage.isIso_act {X : Variety k} {M : X.Sheaf C} {a b x} (m : x ∈ X.deg (b - a))
    (h : Bijective fun m : M.el => x • m) : IsIso (M.act a b x) := by
  refine (isIso_iff_of_reflects_iso _ (FreydMitchellEmbedding C)).1 ((ConcreteCategory.isIso_iff_bijective _).2 ⟨fun u v e => M.of_injective (FreydMitchellEmbedding C) a (h.1 ?_), fun v => ?_⟩)
  · simp only [← M.of_act _ m]; exact congrArg _ e
  · obtain ⟨u, e : x • u = _⟩ := h.2 (M.of (FreydMitchellEmbedding C) b v)
    refine ⟨M.part _ a u, M.of_injective (FreydMitchellEmbedding C) b ((M.of_act _ m _).trans ?_)⟩
    rw [M.of_part, ← Mod.proj_add_smul _ m, e, sub_add_cancel, Mod.proj_of_mem _ (M.of_mem ..)]

theorem Lies.mod (h : R.Lies G M.el) {D : Type*} [Category D] [Abelian D] (F : C ⥤ D) [F.Additive] [PreservesFiniteLimits F]
    [PreservesFiniteColimits F] {S : Type*} [Ring S] (U : D ⥤ ModuleCat.{0} S) [U.Additive] [PreservesFiniteLimits U]
    [PreservesFiniteColimits U] : R.Lies G ((M.map F).mod U) := by
  have : Module.annihilator (R.stage n).A M.el ≤ Module.annihilator _ ((M.map F).mod U) := le_of_forms fun s z => Module.mem_annihilator.2 fun m => by
    induction m using GrMod.mod_induction with
    | of a m => rw [GrMod.smul_of _ _ s.mem rfl, GrMod.map_act, act_eq_zero z]; simp
    | add _ _ a b => rw [smul_add, a, b, add_zero]
  exact ⟨fun a ha => Module.mem_annihilator.1 (this (Module.mem_annihilator.2 (h.kills a ha))), GrMod.saturated_mod h.saturated F U⟩

theorem Lies.map (h : R.Lies G M.el) : R.Lies G (M.map F).el := h.mod F (FreydMitchellEmbedding D)

theorem Lies.of_iso (h : R.Lies G M.el) (e : N ≅ M) : R.Lies G N.el :=
  h.of_equiv (.ofBijective e.hom.el.hom ((GrMod.isIso_iff_mod (FreydMitchellEmbedding C) e.hom).1 inferInstance))

theorem Lies.twist (h : R.Lies G M.el) (b) : R.Lies G (M.twist b).el := by
  let u := (M.twist b).descHom (FreydMitchellEmbedding C) (M.el.twist b) (fun a => M.of (FreydMitchellEmbedding C) (a + b)) (fun a c x hx => M.of_act _ (by simpa using hx))
    fun a => M.of_mem (FreydMitchellEmbedding C)
  have e (a m) : u ((M.twist b).of (FreydMitchellEmbedding C) a m) = M.of (FreydMitchellEmbedding C) (a + b) m := GrMod.descHom_of ..
  refine h.of_equiv (.ofBijective u.hom ⟨(Mod.injective_iff u).2 fun g m hm z => ?_, (Mod.surjective_iff u).2 fun g m hm => ?_⟩)
  · obtain ⟨m, rfl⟩ := (GrMod.mem_deg ..).1 hm
    exact (GrMod.of_eq_zero ..).2 ((M.of_eq_zero (FreydMitchellEmbedding C)).1 ((e g m).symm.trans z))
  · obtain ⟨m, rfl⟩ := (M.mem_deg (FreydMitchellEmbedding C)).1 hm
    exact ⟨_, e g m⟩

theorem Lies.of_shortComplex {S : ShortComplex ((R.stage n).Sheaf C)} (e : S.Exact) (m : Mono S.f) (h : R.Lies G S.X₂.el) (h' : R.Lies G S.X₃.el) :
    R.Lies G S.X₁.el := h.of_exact h' ((GrMod.mono_iff_mod (FreydMitchellEmbedding C) _).1 m) ((GrMod.exact_iff_mod (FreydMitchellEmbedding C) S).1 e)

theorem Lies.kernel (h : R.Lies G M.el) (h' : R.Lies G N.el) (f : M ⟶ N) : R.Lies G (kernel f).el :=
  .of_shortComplex (ShortComplex.exact_kernel f) (inferInstanceAs (Mono (kernel.ι f))) h h'

theorem Lies.biproduct {ι : Type} [Finite ι] {M : ι → (R.stage n).Sheaf C} [HasBiproduct M] (h : ∀ i, R.Lies G (M i).el) :
    R.Lies G (⨁ M).el := by
  classical
  have := Fintype.ofFinite ι
  have sum {N W : (R.stage n).Sheaf C} (f : ι → (N ⟶ W)) (m) : (∑ i, f i).el m = ∑ i, (f i).el m :=
    map_sum (AddMonoidHom.mk' (fun f : N ⟶ W => f.el m) (by simp)) ..
  have comp {N W U : (R.stage n).Sheaf C} (f : N ⟶ W) (g : W ⟶ U) (m) : g.el (f.el m) = (f ≫ g).el m := by simp
  refine (Lies.pi h).of_equiv ⟨.pi fun i => (biproduct.π M i).el.hom, fun m => ∑ i, (biproduct.ι M i).el (m i), fun m => ?_, fun m => funext fun j => ?_⟩
  · change ∑ i, (biproduct.ι M i).el ((biproduct.π M i).el m) = m
    simp only [comp, ← sum, biproduct.total]; simp
  · change (biproduct.π M j).el _ = _
    simp only [map_sum, comp]
    rw [Fintype.sum_eq_single j fun i n => by rw [biproduct.ι_π_ne _ n]; simp, biproduct.ι_π_self]; simp

theorem Lies.of_isLimit {J : Type} [SmallCategory J] [FinCategory J] {K : J ⥤ (R.stage n).Sheaf C} {c : Cone K} (l : IsLimit c)
    (h : ∀ j, R.Lies G (K.obj j).el) : R.Lies G c.pt.el := by
  have : HasFiniteBiproducts ((R.stage n).Sheaf C) := .of_hasFiniteProducts
  let Q (f : Σ p : J × J, p.1 ⟶ p.2) := K.obj f.1.2
  let s : ⨁ K.obj ⟶ ⨁ Q := biproduct.lift fun f => biproduct.π K.obj f.1.1 ≫ K.map f.2
  let t : ⨁ K.obj ⟶ ⨁ Q := biproduct.lift fun f => biproduct.π K.obj f.1.2
  exact ((Lies.biproduct h).kernel (.biproduct fun _ => h _) (s - t)).of_iso <| l.conePointUniqueUpToIso <|
    HasLimitOfHasProductsOfHasEqualizers.buildIsLimit (c₁ := (biproduct.bicone K.obj).toCone) (c₂ := (biproduct.bicone Q).toCone) s t
      (biproduct.lift_π _) (biproduct.lift_π _) (biproduct.isLimit _) (biproduct.isLimit _)
      (Preadditive.isLimitForkOfKernelFork (kernelIsKernel (s - t)))

theorem Lies.isIso_lines (h : R.Lies G M.el) (q : (spaces k (Prod.fst : Fin R.s × Fin 2 → _)).Form) (hq : q.val ≠ 0) {a b}
    (m : MvPolynomial.aeval (fun p : Fin R.s × Fin 2 => (R.lines n p.1).val p.2) q.val ∈ (R.stage n).deg (b - a)) :
    IsIso (M.act a b (MvPolynomial.aeval (fun p : Fin R.s × Fin 2 => (R.lines n p.1).val p.2) q.val)) := isIso_act m (h.bijective_lines q hq)

variable (R M)

def restrictionElements : (R.res M).el →ₛₗ[(R.toBase n).ring] M.el :=
  Mod.linearOf _ _ ((R.res M).desc (FreydMitchellEmbedding C) fun g => M.of (FreydMitchellEmbedding C) ((R.toBase n).deg g)) fun g h a ha m hm => by
    obtain ⟨m, rfl⟩ := (GrMod.mem_deg ..).1 hm
    rw [GrMod.smul_of _ _ ha rfl, GrMod.desc_of, GrMod.desc_of, GrMod.restrict_act _ _ _ _ (by simpa)]
    exact (M.smul_of (FreydMitchellEmbedding C) ((R.toBase n).map_mem ha) (map_add ..).symm m).symm

variable {M} in
theorem restrictionElements_of (g m) : R.restrictionElements M ((R.res M).of (FreydMitchellEmbedding C) g m) = M.of (FreydMitchellEmbedding C) ((R.toBase n).deg g) m := GrMod.desc_of ..

theorem bijOn_restrictionElements (g) : Set.BijOn (R.restrictionElements M) ((R.res M).el.deg g) (M.el.deg ((R.toBase n).deg g)) := by
  refine ⟨fun m hm => ?_, fun m hm m' hm' e => ?_, fun m hm => ?_⟩ <;> obtain ⟨m, rfl⟩ := (GrMod.mem_deg ..).1 hm
  · rw [restrictionElements_of]; exact M.of_mem ..
  · obtain ⟨m', rfl⟩ := (GrMod.mem_deg ..).1 hm'
    rw [restrictionElements_of, restrictionElements_of] at e
    exact congrArg _ (M.of_injective _ _ e)
  · exact ⟨_, (R.res M).of_mem (FreydMitchellEmbedding C) (a := g) m, R.restrictionElements_of g m⟩

end

end RamanujanBound.Average.Roots
