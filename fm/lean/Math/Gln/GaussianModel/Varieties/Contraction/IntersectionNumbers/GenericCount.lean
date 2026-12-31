import Gln.GaussianModel.Varieties.Contraction.IntersectionNumbers.SolutionLength
import Gln.GaussianModel.Varieties.Contraction.Limit
import Gln.GaussianModel.Varieties.Transfer.UnitMultiples

set_option linter.unusedSectionVars false
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace GaussianVarieties.Contract
open Filter Topology Module RamanujanBound Function Finset TensorProduct GaussianCohomology GaussianFoundations.Laurent

local notation "slice" => Marked.slice (k := Qbar)

variable {A α F R : Type} [CommRing A] [IsDomain A] [IsPrincipalIdealRing A] [Algebra A Qbar] [Flat A Qbar] {S : Blocks} [Fintype α] [DecidableEq α] [OpField F] [Algebra Qbar F]
  [OpField R] [Algebra Qbar R] (X : Variety A) [e : Embedded X S] [Jets.Base X] {w : List ℕ} {b : ℕ} {u s : S.ι → ℕ}

theorem rdim_inf_sub_mem_Icc {M : Type} [AddCommGroup M] [Module R M] (N : Submodule R M) {P Q : Submodule R M} [FinDim R P] [FinDim R Q] (l : P ≤ Q) :
    rdim R ↥(N ⊓ Q) - rdim R ↥(N ⊓ P) ∈ Set.Icc 0 (rdim R Q - rdim R P) := by
  have : FinDim R ↥(N ⊓ Q) := inf_comm Q N ▸ inferInstance
  have := realModuleDim_sup_add_inf (N ⊓ Q) P
  rw [inf_assoc, inf_eq_right.2 l] at this
  exact ⟨sub_nonneg.2 (realModuleDim_mono (inf_le_inf_left N l)), by linarith [realModuleDim_mono (sup_le (inf_le_right (a := N)) l)]⟩

theorem exists_ring : ∃ θ : S.Ring ≃ₐ[Qbar] Qbar ⊗[A] X.A, (∀ f, θ (S.reduce f) = e.bar f) ∧ (∀ u (m : S.Mark) x, x ∈ (m.ideal u).map S.reduce ↔ θ x ∈ baseChangeToQbar X u m) ∧
    ∀ g x, x ∈ S.sections g ↔ θ x ∈ (X.deg (e.degree g)).baseChange Qbar := by
  obtain ⟨θ, h, -, mk, deg⟩ := exists_model X (S.var Qbar)
  let t := Class.toRing (S.var Qbar)
  refine ⟨t.symm.trans θ.symm, fun f => by simp [t, ← Class.toRing_reduce (X := S.var Qbar), ← h, -Class.toRing_reduce], fun u m x => ?_, fun g x => ?_⟩
  · rw [mk, AlgEquiv.trans_apply, θ.apply_symm_apply, ← show t.toAlgHom.comp Embedded.reduce = S.reduce from AlgHom.ext Class.toRing_reduce, ← Ideal.map_mapₐ]
    exact (Ideal.symm_apply_mem_of_equiv_iff (f := t.toRingEquiv)).symm
  · rw [deg, AlgEquiv.trans_apply, θ.apply_symm_apply, ← Class.map_toRing (X := S.var Qbar)]; exact Submodule.mem_map_equiv (e := t.toLinearEquiv) _

def ofRing := (exists_ring X).choose

variable {X} {W : Problem S R α}

theorem mem_problem {g x} : x ∈ W.sol u g ↔ ∀ l, (∀ a, ofRing X (slice l (x a)) ∈ (X.deg (e.degree g)).baseChange Qbar) ∧
    ∀ c ∈ W, ∑ a, ofRing X (slice (l ∘ₗ .mulRight Qbar (c.2 a)) (x a)) ∈ baseChangeToQbar X u c.1 := by
  have k l c (x : R ⊗[Qbar] S.Ring) : slice (l ∘ₗ .mulRight Qbar c) x = slice l (x * c ⊗ₜ 1) := by induction x <;> simp [add_mul, *]
  simp only [forall_and, k, ← map_sum, ofRing, ← (exists_ring X).choose_spec.2]
  refine and_congr (Set.mem_univ_pi.trans ((forall_congr' fun _ => Marked.mem_baseChange).trans forall_comm)) ?_
  simp [Marked.mem_baseChange, -Prod.forall, -map_sum]; exact ⟨fun h _ _ m => h _ m _, fun h _ m _ => h _ _ m⟩

variable (R X u w) in
def widening : R ⊗[Qbar] (Word X u w → Qbar ⊗[A] X.A) ≃ₗ[R] Word X u w → R ⊗[Qbar] S.Ring :=
  let f := (LinearEquiv.piCongrRight fun _ : Word X u w => (ofRing X).symm.toLinearEquiv).lTensor R ≪≫ₗ piRight Qbar Qbar R fun _ => S.Ring
  f.toAddEquiv.toLinearEquiv fun c x => by induction x with | tmul => rfl | add _ _ a b => simp only [smul_add, map_add, a, b]

variable (R) in
def widen (V : Submodule Qbar (Word X u w → Qbar ⊗[A] X.A)) := (V.baseChange R).map (widening R X w u).toLinearMap

variable {V V' : Submodule Qbar (Word X u w → Qbar ⊗[A] X.A)}

theorem mem_widen {x} : x ∈ widen R V ↔ ∀ l, (fun i => ofRing X (slice l (x i))) ∈ V := by
  obtain ⟨x, rfl⟩ := (widening R X w u).surjective x
  simp only [widen, Submodule.mem_map_equiv, LinearEquiv.symm_apply_apply, Marked.mem_baseChange]
  refine forall_congr' fun l => .of_eq (congrArg _ (funext fun i => ?_))
  induction x with | tmul c f => exact ((map_smul (ofRing X) (l c) _).trans (congrArg _ ((ofRing X).apply_symm_apply (f i)))).symm | add _ _ a b => simp only [map_add, Pi.add_apply, a, b]

theorem finDim_congr {M N : Type} [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N] [h : FinDim R M] (f : M ≃ₗ[R] N) : FinDim R N := ⟨moduleLength_congr f ▸ h.1⟩

theorem realDim_baseChange₂ [FiniteDimensional Qbar V] : FinDim R (widen R V) ∧ rdim R (widen R V) = finrank Qbar V :=
  have f := (widening R X w u).submoduleMap (V.baseChange R); ⟨finDim_congr (M := V.baseChange R) (N := widen R V) f, (realModuleDim_congr f.symm).trans (rdim_baseChange_eq_finrank _)⟩

theorem degree_times (b : ℕ) (u : S.ι → ℕ) : (e.degree fun k => b * u k) = b • e.unit u := height_nil X u b

variable (W V b) in
abbrev inside := Submodule.pi .univ (fun _ => W.sol u fun k => b * u k) ⊓ ⨅ a, (widen R V).comap ((LinearMap.proj (φ := fun _ : α => R ⊗[Qbar] S.Ring) a).compLeft _)

theorem realDim_columns [FiniteDimensional Qbar V] : letI P := ⨅ a, (widen R V).comap ((LinearMap.proj (φ := fun _ : α => R ⊗[Qbar] S.Ring) a).compLeft _)
    FinDim R ↥P ∧ rdim R ↥P = Fintype.card α * finrank Qbar V := by
  obtain ⟨_, q⟩ := realDim_baseChange₂ (R := R) (V := V)
  have i : (α → widen R V) ≃ₗ[R] ↥(⨅ a, (widen R V).comap ((LinearMap.proj (φ := fun _ : α => R ⊗[Qbar] S.Ring) a).compLeft _)) :=
    { toFun x := ⟨fun i a => (x a).1 i, (Submodule.mem_iInf _).2 (x · |>.2)⟩, invFun x a := ⟨_, (Submodule.mem_iInf _).1 x.2 a⟩, map_add' _ _ := rfl, map_smul' _ _ := rfl }
  exact ⟨finDim_congr i, by simp [← realModuleDim_congr i, q]⟩

theorem rdim_inside_sub_mem_Icc [FiniteDimensional Qbar V'] (l : V ≤ V') :
    rdim R (inside b W V') - rdim R (inside b W V) ∈ Set.Icc 0 (Fintype.card α * (finrank Qbar V' - finrank Qbar V : ℝ)) := by
  have := Submodule.finiteDimensional_of_le l
  obtain ⟨⟨_, p⟩, _, q⟩ := And.intro (realDim_columns (R := R) (α := α) (V := V)) (realDim_columns (R := R) (α := α) (V := V'))
  rw [mul_sub, ← p, ← q]
  exact rdim_inf_sub_mem_Icc _ (iInf_mono fun _ => Submodule.comap_mono fun _ m => mem_widen.2 fun k => l (mem_widen.1 m k))

theorem rdim_inside_empty_eq_finrank {T} (l : V ≤ Ord.marked X u w b T) : rdim R (inside b (∅ : Problem S R Unit) V) = finrank Qbar V := by
  have := Submodule.finiteDimensional_of_le l
  rw [inside, inf_eq_right.2, realDim_columns.2]; · simp
  exact fun x m i k => (mem_problem (X := X)).2 fun f => ⟨fun a => degree_times (X := X) b u ▸ (l (mem_widen.1 (Submodule.mem_comap.1 ((Submodule.mem_iInf _).1 m a :)) f)).1 i k, by simp⟩

set_option maxHeartbeats 600000 in
theorem rdim_sol_raised_eq_rdim_inside (pos : ∀ k, 0 < u k) (T) : rdim R ((raised w W T).sol (u ∘ fold) fun k => degrees b w k * u (fold k)) = rdim R (inside b W (Ord.marked X u w b T)) := by
  have lift {B C B' C' : Type} [Ring B] [Algebra Qbar B] [Ring C] [Algebra Qbar C] [Ring B'] [Algebra Qbar B'] [Ring C'] [Algebra Qbar C'] (i : B ≃ₐ[Qbar] B') (j : C ≃ₐ[Qbar] C')
      (f : B' →ₗ[Qbar] C') : ∃ g : R ⊗[Qbar] B →ₗ[R] R ⊗[Qbar] C, ∀ l x, j (slice l (g x)) = f (i (slice l x)) :=
    ⟨(j.symm.toLinearMap ∘ₗ f ∘ₗ i.toLinearMap).baseChange R, fun l x => by induction x <;> simp [*]⟩
  choose g hg using fun r => lift (ofRing (tower X w)) (ofRing X) ((get X u w r).baseChange Qbar)
  choose p hp using fun r => lift (ofRing X) (ofRing (tower X w)) ((put X u w r).baseChange Qbar)
  have ext {B B' : Type} [Ring B] [Algebra Qbar B] [Ring B'] [Algebra Qbar B'] (i : B ≃ₐ[Qbar] B') {x y : R ⊗[Qbar] B} (h : ∀ l, i (slice l x) = i (slice l y)) : x = y :=
    sub_eq_zero.1 ((Submodule.baseChange_bot (A := R)).le (Marked.mem_baseChange.2 fun l => by simp [i.injective (h l)]))
  have gp r q x : (get X u w r).baseChange Qbar ((put X u w q).baseChange Qbar x) = if r = q then x else 0 := by induction x <;> simp [get_put, tmul_ite, ite_add_ite, *]
  have pg y (m : y ∈ ((tower X w).deg (height X u b w)).baseChange Qbar) : ∑ r, (put X u w r).baseChange Qbar ((get X u w r).baseChange Qbar y) = y := by
    obtain ⟨y, rfl⟩ := m; induction y <;> simp [← tmul_sum, (get_mem X u w _ (Subtype.prop _)).2, sum_add_distrib, *]
  have deg {M N : Type} [AddCommGroup M] [Module A M] [AddCommGroup N] [Module A N] (f : M →ₗ[A] N) {P : Submodule A M} {Q : Submodule A N} {x} (m : x ∈ P.baseChange Qbar)
      (h : ∀ x ∈ P, f x ∈ Q) : f.baseChange Qbar x ∈ Q.baseChange Qbar := m.elim fun y q => ⟨(f.restrict h).baseChange Qbar y, q ▸ by clear q; induction y <;> simp [*]⟩
  have one (l : Dual Qbar R) a (x : α → R ⊗[Qbar] (blocks S w).Ring) :
      ∑ c, ofRing (tower X w) (slice (l ∘ₗ .mulRight Qbar ((Pi.single a 1 : α → R) c)) (x c)) = ofRing _ (slice l (x a)) := by rw [sum_eq_single a] <;> simp +contextual [Marked.slice]
  refine realModuleDim_congr (.ofBijective ((LinearMap.pi fun r => (g r).compLeft α).restrict fun x m => ?_) ⟨fun x y q => Subtype.ext (funext fun a => ext (ofRing (tower X w)) fun l => ?_), ?_⟩)
  · replace m := (mem_problem (X := tower X w)).1 m
    have d l a r := deg (get X u w r) ((m l).1 a) fun y m => (get_mem X u w y m).1 r
    have first l c (k : c ∈ W) r : ∑ a, ofRing X (slice (l ∘ₗ .mulRight Qbar (c.2 a)) (g r (x a))) ∈ baseChangeToQbar X u c.1 := by
      simp only [hg]; rw [← map_sum]; exact get_first pos ((m l).2 (stack c.1 w fun _ => .zero, c.2) (.inl ⟨c, k, rfl⟩)) r
    refine ⟨fun r _ => (mem_problem (X := X)).2 fun l => ⟨fun a => degree_times (X := X) b u ▸ Set.mem_of_eq_of_mem (hg r l (x a)) (d l a r),
      fun c k => first l c k r⟩,
      (Submodule.mem_iInf _).2 fun a => mem_widen.2 fun l => Set.mem_of_eq_of_mem (funext fun r => hg r l (x a)) (mem_marked.2 ⟨d l a, fun n k => get_baseChangeToQbar (m := n.1) w n.2 (ofRing _ (slice l (x a))) ?_⟩)⟩
    rw [← one l a x]; exact ((m l).2 (stack n.1 w n.2, Pi.single a 1) (.inr ⟨n, k, a, trivial, rfl⟩) :)
  · have k r : g r (x.1 a) = g r (y.1 a) := congrFun₂ (Subtype.mk.inj q) r a
    exact (pg _ (((mem_problem (X := tower X w)).1 x.2 l).1 a)).symm.trans ((sum_congr rfl fun r _ => by rw [← hg, ← hg, k]).trans (pg _ (((mem_problem (X := tower X w)).1 y.2 l).1 a)))
  rintro ⟨y, m, k⟩
  replace m r := (mem_problem (X := X)).1 (m r trivial)
  refine ⟨⟨fun a => ∑ r, p r (y r a), (mem_problem (X := tower X w)).2 fun l => ⟨fun a => ?_, ?_⟩⟩, Subtype.ext (funext₂ fun r a => ext (ofRing X) fun l => by simp [hg, hp, gp])⟩
  · simp only [map_sum, hp]; exact sum_mem fun r _ => deg _ ((m r l).1 a) fun _ m => tensorInsert_mem X u (degree_times (X := X) b u ▸ m) w r
  rintro _ (⟨c, n, rfl⟩ | ⟨c, n, a, -, rfl⟩)
  · simp only [map_sum, hp]; rw [sum_comm]; exact sum_mem fun r _ => by simpa using put_baseChange_mem_markBaseChange ((m r l).2 c n) r
  · rw [one]; simp only [map_sum, hp]; exact sum_put_mem_tower_stack _ _ _ ((mem_marked.1 (mem_widen.1 ((Submodule.mem_iInf _).1 k a) l)).2 c n)

variable (γ : Germs F R) (E : Ord X)

variable (b) in
def Ord.share (W : Problem S R α) (u : S.ι → ℕ) : ℝ := rdim R (inside b W (E.baseChangeToQbar u b)) / S.vol (u ·) ^ E.word.length

theorem Ord.generic_eq (W : Problem S F α) : E.generic s γ W b = γ.limit (fun W u => E.share b W (s * u)) W / S.vol (s ·) := by
  have k u : widen R (E.baseChangeToQbar u b) = .span R ((fun f i => (1 : R) ⊗ₜ S.reduce (.map (algebraMap A Qbar) (f i))) '' {f : _ → S.Poly A | e.reduce ∘ f ∈ E.deg u b}) := by
    rw [widen, Submodule.baseChange_span, Submodule.map_span]
    conv_lhs => rw [← Set.image_preimage_eq (E.deg u b) e.surjective.comp_left]
    simp only [Set.image_image]
    exact congrArg _ (Set.image_congr fun f _ => funext fun i => congrArg ((1 : R) ⊗ₜ[Qbar] ·) ((ofRing X).symm_apply_eq.2 (((exists_ring X).choose_spec.1 _).trans (bar_map ..)).symm))
  unfold generic share inside; congr! 2 with W; ext u; rw [k]

end GaussianVarieties.Contract
