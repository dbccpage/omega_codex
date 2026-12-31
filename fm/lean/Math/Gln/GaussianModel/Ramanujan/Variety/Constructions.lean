import Gln.GaussianModel.Ramanujan.Variety.Points.ProjectivityCriteria

noncomputable section
namespace RamanujanBound.Variety
open TensorProduct
variable {k k' : Type} [CommRing k] [CommRing k'] (X Y : Variety k)

abbrev gradedOf {G A : Type} [AddCommGroup G] [DecidableEq G] [CommRing A] [Algebra k A] {deg : G → Submodule k A}
    (h : SetLike.GradedMonoid deg ∧ DirectSum.IsInternal deg) : GradedAlgebra deg := { h.1, h.2.chooseDecomposition with }

theorem isHomogeneous_map {G A : Type} [AddCommGroup G] [DecidableEq G] [CommRing A] [Algebra k' A] {deg : G → Submodule k' A} {_ : GradedAlgebra deg}
    (f : X.A →+* A) (e : X.G → G) (h : ∀ g, ∀ a ∈ X.deg g, f a ∈ deg (e g)) : (X.irr.map f).IsHomogeneous deg := by
  obtain ⟨n, s, q⟩ := exists_forms X.irr_fg
  rw [← q, Ideal.map_span, ← Set.range_comp]
  exact Ideal.homogeneous_span _ _ (Set.forall_mem_range.2 fun i => ⟨_, h _ _ (s i).mem⟩)

@[instance_reducible] def cut (I : Ideal X.A) [X.Homog I] : Variety k where
  G := X.G
  A := X.A ⧸ I
  deg g := (X.deg g).map (Ideal.Quotient.mkₐ k I).toLinearMap
  graded := gradedOf ⟨{
    one_mem := ⟨1, X.one_mem, rfl⟩
    mul_mem := by rintro _ _ _ _ ⟨a, ha, rfl⟩ ⟨b, hb, rfl⟩; exact ⟨_, X.mul_mem ha hb rfl, rfl⟩ }, (X.O.quot I).internal⟩
  irr := X.irr.map (Ideal.Quotient.mk I)
  irr_fg := X.irr_fg.map _
  irr_homog := X.isHomogeneous_map _ id fun _ a h => ⟨a, h, rfl⟩

instance (I : Ideal X.A) [X.Homog I] : Algebra X.A (X.cut I).A := Ideal.Quotient.algebra X.A
instance (I : Ideal X.A) [X.Homog I] : IsScalarTower k X.A (X.cut I).A := .of_algebraMap_eq fun _ => rfl
instance (I : Ideal X.A) [X.Homog I] : Module.Finite X.A (X.cut I).A := inferInstanceAs (Module.Finite X.A (X.A ⧸ I))

@[simps] def cutMap (I : Ideal X.A) [X.Homog I] : Map (X.cut I) X := ⟨Ideal.Quotient.mk I, .id _, fun h => ⟨_, h, rfl⟩, Ideal.le_radical⟩

instance (I : Ideal X.A) [X.Homog I] : (X.cutMap I).Linear := ⟨fun _ => rfl⟩

instance (I : Ideal X.A) [X.Homog I] [X.Projective] : (X.cut I).Projective :=
  .of_finite (X.cutMap I) (.of_surjective _ Ideal.Quotient.mk_surjective) Function.bijective_id Ideal.le_radical

variable {X} in
theorem Polarises.cut {h : X.G} (hh : X.Polarises h) (I : Ideal X.A) [X.Homog I] : (X.cut I).Polarises h :=
  hh.comap (X.cutMap I) (RingHom.isIntegral_of_surjective _ Ideal.Quotient.mk_surjective) Function.injective_id Ideal.le_radical
    (hh.ample.comap (X.cutMap I) Function.surjective_id)

@[instance_reducible] def extend (K : Type) [CommRing K] [Algebra k K] : Variety K where
  G := X.G
  A := K ⊗[k] X.A
  deg g := (X.deg g).baseChange K
  irr := X.irr.map Algebra.TensorProduct.includeRight.toRingHom
  irr_fg := X.irr_fg.map _
  irr_homog := X.isHomogeneous_map _ id fun _ _ => Submodule.tmul_mem_baseChange_of_mem 1

instance (K : Type) [CommRing K] [Algebra k K] : Algebra k (X.extend K).A := Algebra.TensorProduct.leftAlgebra
instance (K : Type) [CommRing K] [Algebra k K] : IsScalarTower k K (X.extend K).A := .of_algebraMap_eq fun _ => rfl

@[simps] def extendMap (K : Type) [CommRing K] [Algebra k K] : Map (X.extend K) X :=
  ⟨Algebra.TensorProduct.includeRight.toRingHom, .id _, fun h => Submodule.tmul_mem_baseChange_of_mem 1 h, Ideal.le_radical⟩

instance (K : Type) [CommRing K] [Algebra k K] : (X.extendMap K).Linear := ⟨(Algebra.TensorProduct.includeRight (A := K)).commutes⟩

variable {X} in
theorem Polarises.extend {h : X.G} (hh : X.Polarises h) (K : Type) [CommRing K] [Algebra k K] : (X.extend K).Polarises h := by
  refine ⟨hh.ample.comap (X.extendMap K) Function.surjective_id, fun {n a} pos ha => ?_⟩
  refine (Submodule.span_le (p := (X.extend K).irr.radical.restrictScalars K)).2 ?_ ((Submodule.baseChange_eq_span ..).le ha)
  rintro _ ⟨a, ha, rfl⟩
  exact Ideal.map_radical_le (X.extendMap K).ring (Ideal.mem_map_of_mem _ (hh.irrelevant pos ha))

instance (K : Type) [CommRing K] [Algebra k K] [IsNoetherianRing K] [X.Projective] : (X.extend K).Projective where
  noetherian := ‹_›
  finiteType := inferInstanceAs (Algebra.FiniteType K (K ⊗[k] X.A))
  fg_zero := Submodule.fg_range ((X.deg 0).subtype.baseChange K)
  fg_group := Projective.fg_group (X := X)
  exists_polarises := (Projective.exists_polarises (X := X)).imp fun _ h => Polarises.extend h K

variable {X Y} in
@[elab_as_elim] theorem prod_induction {g : X.G × Y.G} {C : X.A ⊗[k] Y.A → Prop} {x : X.A ⊗[k] Y.A}
    (hx : x ∈ Submodule.map₂ (TensorProduct.mk k _ _) (X.deg g.1) (Y.deg g.2))
    (tmul : ∀ a ∈ X.deg g.1, ∀ b ∈ Y.deg g.2, C (a ⊗ₜ b)) (add : ∀ x y, C x → C y → C (x + y)) : C x := by
  rw [Submodule.map₂_eq_span_image2] at hx
  refine Submodule.closure_induction (p := fun x _ => C x) (by simpa using tmul 0 (zero_mem _) 0 (zero_mem _)) (fun x y _ _ => add x y) ?_ hx
  rintro c _ ⟨a, ha, b, hb, rfl⟩
  exact tmul _ (Submodule.smul_mem _ c ha) b hb

theorem prod_graded : let deg (g : X.G × Y.G) := Submodule.map₂ (TensorProduct.mk k _ _) (X.deg g.1) (Y.deg g.2)
    SetLike.GradedMonoid deg ∧ DirectSum.IsInternal deg := by
  refine ⟨{ one_mem := Submodule.apply_mem_map₂ _ X.one_mem Y.one_mem, mul_mem := fun g h x y hx hy => ?_ },
    isInternal_of_proj ?_ fun g => ⟨(map (X.O.proj g.1) (Y.O.proj g.2)).toAddMonoidHom, fun h x hx => ?_⟩⟩
  · refine prod_induction hx (fun a ha b hb => prod_induction hy (fun c hc d hd => ?_) (by simp +contextual [mul_add, add_mem]))
      (by simp +contextual [add_mul, add_mem])
    rw [Algebra.TensorProduct.tmul_mul_tmul]
    exact Submodule.apply_mem_map₂ (TensorProduct.mk k X.A Y.A) (X.mul_mem ha hc rfl) (Y.mul_mem hb hd rfl)
  · simp only [iSup_prod, ← Submodule.map₂_iSup_right, ← Submodule.map₂_iSup_left]
    rw [X.O.iSup_deg, Y.O.iSup_deg, map₂_mk_top_top_eq_top]
  · refine prod_induction hx (fun a ha b hb => ?_) fun x y a b => by rw [map_add, a, b, ite_add_zero]
    simp only [LinearMap.toAddMonoidHom_coe, map_tmul, X.O.proj_eq_ite ha, Y.O.proj_eq_ite hb, Prod.ext_iff]
    split_ifs <;> simp_all

@[instance_reducible] def prod : Variety k where
  G := X.G × Y.G
  A := X.A ⊗[k] Y.A
  deg g := .map₂ (TensorProduct.mk k _ _) (X.deg g.1) (Y.deg g.2)
  graded := gradedOf (X.prod_graded Y)
  irr := X.irr.map Algebra.TensorProduct.includeLeftRingHom * Y.irr.map Algebra.TensorProduct.includeRight.toRingHom
  irr_fg := (X.irr_fg.map _).mul (Y.irr_fg.map _)
  irr_homog := letI := gradedOf (X.prod_graded Y)
    .mul (X.isHomogeneous_map _ (·, 0) fun _ _ h => Submodule.apply_mem_map₂ _ h Y.one_mem)
      (Y.isHomogeneous_map _ (0, ·) fun _ _ => Submodule.apply_mem_map₂ _ X.one_mem)

@[simps] def fst : Map (X.prod Y) X := ⟨Algebra.TensorProduct.includeLeftRingHom, .inl .., fun h => Submodule.apply_mem_map₂ _ h Y.one_mem, Ideal.mul_le_inf.trans (inf_le_left.trans Ideal.le_radical)⟩
@[simps] def snd : Map (X.prod Y) Y := ⟨Algebra.TensorProduct.includeRight.toRingHom, .inr .., Submodule.apply_mem_map₂ _ X.one_mem, Ideal.mul_le_inf.trans (inf_le_right.trans Ideal.le_radical)⟩

instance : (X.fst Y).Linear := ⟨fun _ => rfl⟩
instance : (X.snd Y).Linear := ⟨(Algebra.TensorProduct.includeRight (A := X.A)).commutes⟩

variable {X Y} in
theorem Generated.prod {g : X.G} {h : Y.G} (hg : X.Generated g) (hh : Y.Generated h) : (X.prod Y).Generated (g, h) := by
  convert (hg.comap (X.fst Y)).add (hh.comap (X.snd Y))
  exact Prod.ext (add_zero g).symm (zero_add h).symm

variable {X Y} in
theorem Ample.prod {g : X.G} {h : Y.G} (hg : X.Ample g) (hh : Y.Ample h) : (X.prod Y).Ample (g, h) := fun z l => by
  filter_upwards [hg ((X.fst Y).pt z) l.1, hh ((X.snd Y).pt z) l.2] with n a b
  convert add_mem ((X.fst Y).mem_cone a) ((X.snd Y).mem_cone b) using 1
  exact Prod.ext (add_zero _).symm (zero_add _).symm

variable {X Y} in
theorem Polarises.prod {g : X.G} {h : Y.G} (hg : X.Polarises g) (hh : Y.Polarises h) : (X.prod Y).Polarises (g, h) := by
  refine ⟨Ample.prod hg.ample hh.ample, fun {n a} pos ha => ?_⟩
  refine (Submodule.map₂_le (r := (X.prod Y).irr.radical.restrictScalars k)).2 (fun a ha b hb => ?_) ha
  have := Ideal.mul_le_inf (Ideal.mul_mem_mul (Ideal.map_radical_le (X.fst Y).ring (Ideal.mem_map_of_mem _ (hg.irrelevant pos ha)))
    (Ideal.map_radical_le (X.snd Y).ring (Ideal.mem_map_of_mem _ (hh.irrelevant pos hb))))
  rwa [← Ideal.radical_mul, show (X.fst Y).ring a * (X.snd Y).ring b = a ⊗ₜ b from
    (Algebra.TensorProduct.tmul_mul_tmul ..).trans (by rw [mul_one, one_mul])] at this

instance [X.Projective] [Y.Projective] : (X.prod Y).Projective where
  noetherian := Projective.noetherian X
  finiteType := Algebra.FiniteType.trans (S := X.A) (A := X.A ⊗[k] Y.A) inferInstance inferInstance
  fg_zero := (X.fg_deg 0).map₂ _ (Y.fg_deg 0)
  fg_group := inferInstanceAs (AddGroup.FG (X.G × Y.G))
  exists_polarises := ⟨_, Polarises.prod Projective.exists_polarises.choose_spec Projective.exists_polarises.choose_spec⟩

variable {X Y} in
def Map.alg (f : Map Y X) [h : f.Linear] : X.A →ₐ[k] Y.A := ⟨f.ring, h.commutes⟩

variable {X Y} in
@[simp] theorem Map.alg_apply (f : Map Y X) [f.Linear] (a : X.A) : f.alg a = f.ring a := rfl

variable {X Y} in
@[simps] def Map.pair {W : Variety k} (f : Map W X) (g : Map W Y) [f.Linear] [g.Linear] : Map W (X.prod Y) :=
  ⟨(Algebra.TensorProduct.productMap f.alg g.alg).toRingHom, f.deg.coprod g.deg,
    fun h => prod_induction h (fun _ a _ b => W.mul_mem (f.map_mem a) (g.map_mem b))
      fun _ _ => ((W.deg _).comap (Algebra.TensorProduct.productMap f.alg g.alg).toLinearMap).add_mem, by
    change _ ≤ (Ideal.map (Algebra.TensorProduct.productMap f.alg g.alg).toRingHom (X.irr.map _ * Y.irr.map _)).radical
    rw [Ideal.map_mul, Ideal.radical_mul, Ideal.map_map, Ideal.map_map]
    convert le_inf f.irr_le g.irr_le <;> ext <;> simp⟩

instance {W : Variety k} (f : Map W X) (g : Map W Y) [f.Linear] [g.Linear] : (f.pair g).Linear :=
  ⟨(Algebra.TensorProduct.productMap f.alg g.alg).commutes⟩

variable (k) in
@[instance_reducible] def toric {σ β G : Type} [Finite σ] [Fintype β] [AddCommGroup G] [DecidableEq G] [IsAddTorsionFree G] (w : σ → G) (block : β → Set σ) :
    Variety k where
  G := G
  A := MvPolynomial σ k
  deg := MvPolynomial.weightedHomogeneousSubmodule k w
  graded := MvPolynomial.weightedGradedAlgebra k w
  irr := ∏ b, Ideal.span (MvPolynomial.X '' block b)
  irr_fg := Finset.prod_induction _ Ideal.FG (fun _ _ => .mul) (Ideal.one_eq_top (R := MvPolynomial σ k) ▸ Ideal.fg_top _) fun _ _ => Submodule.fg_span (Set.toFinite _)
  irr_homog := letI := MvPolynomial.weightedGradedAlgebra k w
    Finset.prod_induction _ (Ideal.IsHomogeneous (MvPolynomial.weightedHomogeneousSubmodule k w)) (fun _ _ => .mul) (by rw [Ideal.one_eq_top]; exact .top _)
      fun _ _ => Ideal.homogeneous_span _ _ (Set.forall_mem_image.2 fun s _ => ⟨_, MvPolynomial.isWeightedHomogeneous_X k w s⟩)

variable (k) in
abbrev space (σ : Type) [Finite σ] : Variety k := toric k (fun _ : σ => (1 : ℤ)) fun _ : Unit => .univ

variable (k) in
abbrev spaces {σ ι : Type} [Finite σ] [Fintype ι] [DecidableEq ι] (b : σ → ι) : Variety k :=
  toric k (fun s => (Pi.single (b s) 1 : ι → ℤ)) fun i => b ⁻¹' {i}

variable (k) in
theorem ordinary_space (σ : Type) [Finite σ] : (space k σ).Ordinary (1 : ℤ) (MvPolynomial.X : σ → MvPolynomial σ k) where
  bijective := by convert Function.bijective_id (α := ℤ); exact mul_one (M := ℤ) _
  mem := MvPolynomial.isWeightedHomogeneous_X k _
  finite := .of_surjective _ fun p => ⟨p, MvPolynomial.aeval_X_left_apply p⟩
  irr := congrArg Ideal.radical (show ∏ _ : Unit, Ideal.span (MvPolynomial.X (R := k) (σ := σ) '' .univ) = _ by simp; rfl)

instance [IsNoetherianRing k] (σ : Type) [Finite σ] : (space k σ).Projective := (ordinary_space k σ).projective

section
variable (k) {σ ι : Type} [Finite σ] [Fintype ι] [DecidableEq ι] (b : σ → ι) {g : ι → ℤ}

theorem generated_spaces (h : ∀ i, 0 ≤ g i) : (spaces k b).Generated g := by
  lift g to ι → ℕ using h
  have one (i : ι) : (spaces k b).Generated (Pi.single i 1 : ι → ℤ) := generated_iff.2 <|
    (Ideal.prod_le_inf.trans (Finset.inf_le (Finset.mem_univ i))).trans <| Ideal.span_le.2 <| by
      rintro _ ⟨s, rfl, rfl⟩
      exact Ideal.le_radical (Ideal.subset_span (MvPolynomial.isWeightedHomogeneous_X k _ s))
  convert Generated.sum (t := .univ) fun i _ => (one i).nsmul (g i) using 1
  exact show (fun i => (g i : ℤ)) = ∑ i, g i • (Pi.single i 1 : ι → ℤ) by ext; simp [Pi.single_apply]

omit [Finite σ] in
private theorem mem_prod_span (h : ∀ i, g i ≠ 0) {a : MvPolynomial σ k} (ha : a.IsWeightedHomogeneous (fun s => (Pi.single (b s) 1 : ι → ℤ)) g) :
    a ∈ ∏ i, Ideal.span (MvPolynomial.X (R := k) '' (b ⁻¹' {i})) := by
  classical
  rw [a.as_sum]
  refine Ideal.sum_mem _ fun d hd => ?_
  have (i : ι) : ∃ s ∈ d.support, b s = i := by
    by_contra! c
    apply h i
    rw [← ha (MvPolynomial.mem_support_iff.1 hd), Finsupp.weight_apply, Finsupp.sum, Finset.sum_apply]
    exact Finset.sum_eq_zero fun s m => by simp [(c s m).symm]
  choose s mem eq using this
  refine Ideal.mem_of_dvd _ (a := ∏ s ∈ Finset.univ.image s, MvPolynomial.X (R := k) s ^ d s) ?_ ?_
  · rw [MvPolynomial.monomial_eq]
    exact (Finset.prod_dvd_prod_of_subset _ d.support _ (Finset.image_subset_iff.2 fun i _ => mem i)).mul_left _
  rw [Finset.prod_image (Function.LeftInverse.injective eq).injOn]
  exact Ideal.prod_mem_prod fun i _ =>
    Ideal.pow_mem_of_mem _ (Ideal.subset_span (Set.mem_image_of_mem _ (by exact eq i))) _ (Nat.pos_of_ne_zero (Finsupp.mem_support_iff.1 (mem i)))

theorem polarises_spaces (h : ∀ i, 0 < g i) : (spaces k b).Polarises g := by
  refine ⟨fun x (l : ι → ℤ) => ?_, fun {n a} pos ha => Ideal.le_radical (mem_prod_span k b (g := n • g) (fun i => ?_) ha)⟩
  · filter_upwards [Filter.eventually_all.2 fun i => tendsto_natCast_atTop_atTop.eventually_ge_atTop (-l i)] with n H
    exact generated_spaces k b (g := l + n • g) (fun i => by simp; nlinarith [H i, h i]) x
  · simp [pos.ne', (h i).ne']

instance [IsNoetherianRing k] : (spaces k b).Projective where
  noetherian := ‹_›
  finiteType := inferInstanceAs (Algebra.FiniteType k (MvPolynomial σ k))
  fg_group := Module.Finite.iff_addGroup_fg.1 (inferInstanceAs (Module.Finite ℤ (ι → ℤ)))
  exists_polarises := ⟨_, polarises_spaces k b (g := 1) fun _ => one_pos⟩
  fg_zero := (Submodule.fg_span_singleton (R := k) (1 : MvPolynomial σ k)).of_le fun (a : MvPolynomial σ k) ha => by
    refine a.as_sum ▸ sum_mem fun d hd => ?_
    have e : Finsupp.weight (fun s => (Pi.single (b s) 1 : ι → ℤ)) d = 0 := ha (MvPolynomial.mem_support_iff.1 hd)
    rw [Finsupp.weight_apply, Finsupp.sum, Finset.sum_eq_zero_iff_of_nonneg fun s _ => nsmul_nonneg (by simp) _] at e
    obtain rfl : d = 0 := Finsupp.ext fun s => by_contra fun n => n (by simpa using congrFun (e s (by simpa using n)) (b s))
    exact Submodule.mem_span_singleton.2 ⟨_, MvPolynomial.C_eq_smul_one.symm⟩

end

structure System (σ : Type) where
  deg : X.G
  val : σ → X.A
  mem (s : σ) : val s ∈ X.deg deg
  irr_le : X.irr ≤ (Ideal.span (.range val)).radical

variable {X}

@[simps] def System.form {σ : Type} (S : X.System σ) (s : σ) : X.Form := ⟨S.deg, S.val s, S.mem s⟩

theorem aeval_mem {σ G : Type} [AddCommGroup G] {w : σ → G} (e : G →+ X.G) {v : σ → X.A} (hv : ∀ s, v s ∈ X.deg (e (w s))) {p : MvPolynomial σ k} {g : G}
    (h : p.IsWeightedHomogeneous w g) : p.aeval v ∈ X.deg (e g) := by
  rw [MvPolynomial.aeval_def, MvPolynomial.eval₂_eq]
  exact sum_mem fun d hd => X.mul_mem (SetLike.algebraMap_mem_graded ..) (SetLike.prod_pow_mem_graded X.deg _ v d fun s _ => hv s) <| by
    simp [← h (MvPolynomial.mem_support_iff.1 hd), Finsupp.weight_apply, Finsupp.sum]

@[simps] def System.map {σ : Type} [Finite σ] (S : X.System σ) : Map X (space k σ) :=
  ⟨(MvPolynomial.aeval S.val).toRingHom, zmultiplesHom _ S.deg, aeval_mem (zmultiplesHom _ S.deg) (by simpa using S.mem), by
    change _ ≤ (Ideal.map (MvPolynomial.aeval (R := k) S.val).toRingHom (∏ _ : Unit, Ideal.span (MvPolynomial.X '' .univ))).radical
    simpa [Ideal.map_span, ← Set.range_comp, Function.comp_def] using S.irr_le⟩

instance {σ : Type} [Finite σ] (S : X.System σ) : S.map.Linear := ⟨(MvPolynomial.aeval S.val).commutes⟩

end RamanujanBound.Variety
