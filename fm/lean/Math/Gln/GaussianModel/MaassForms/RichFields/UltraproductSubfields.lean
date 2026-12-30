import Gln.GaussianModel.MaassForms.RichFields.Ultraproduct

noncomputable section

namespace GaussianFoundations.Galois
open Maass Lin.Sub Filter Topology
variable {I ι : Type} [Finite ι] {𝒰 : Ultrafilter I} {K K' K'' : I → Lin} {L L' : Lin}
  [∀ i, Tensor (K i)] [∀ i, Tensor (K' i)] [∀ i, Tensor (K'' i)] {k F F' : ∀ i, SubField (K i)} {X : ∀ i, (K i).Sub ι}

namespace SubField

theorem exists_near_family (F : ∀ i, SubField (K i)) (X : ∀ i, (K i).Sub ι) [HasLim X] :
    ∃ Y : ∀ i, (K i).Sub ι, HasLim Y ∧ (∀ i, F i (Y i)) ∧ ∀ i Z, F i Z → dist (X i) (Y i) ≤ 2 * dist (X i) Z := by
  have (i : I) : ∃ Y, F i Y ∧ ∀ Z, F i Z → dist (X i) Y ≤ 2 * dist (X i) Z := by
    by_cases m : F i (X i)
    · exact ⟨_, m, by simp⟩
    have n : {Z : (K i).Sub ι | F i Z}.Nonempty := ⟨⊤, (F i).top⟩
    obtain ⟨Y, y, d⟩ := (Metric.infDist_lt_iff n).1 (lt_two_mul_self ((((F i).closed ι).notMem_iff_infDist_pos n).1 m))
    exact ⟨Y, y, fun Z z => d.le.trans (by gcongr; exact Metric.infDist_le_dist_of_mem z)⟩
  choose Y y d using this
  obtain ⟨S, c, o⟩ := HasLim.exists_on X
  obtain ⟨g, f, s⟩ := Nullstellensatz.exists_supported_copy c Y
  refine ⟨_, ⟨s⟩, fun i => (F i).perm_mem _ (y i), fun i Z z => le_trans ?_ (d i Z z)⟩
  rw [← (perm (g i)).dist_eq (X i) (Y i), On.fixed (o i) (f i)]

variable (𝒰 F) in
def uprod : SubField (FieldUltraproduct 𝒰 K) where
  Mem Y := ∃ X, HasLim X ∧ (∀ i, F i (X i)) ∧ ulim 𝒰 X = Y
  top := ⟨fun _ => ⊤, inferInstance, by simp⟩
  inf := by rintro _ _ _ _ ⟨X, _, x, rfl⟩ ⟨Y, _, y, rfl⟩; exact ⟨_, inferInstance, fun i => (F i).inf (x i) (y i), ultralimit_inf X Y⟩
  map := by rintro _ _ _ _ f _ ⟨X, _, x, rfl⟩; exact ⟨_, inferInstance, fun i => (F i).map (x i), ultralimit_map₂ X f⟩
  comap := by rintro _ _ _ _ f _ ⟨X, _, x, rfl⟩; exact ⟨_, inferInstance, fun i => (F i).comap (x i), ultralimit_comap X f⟩
  perm_mem := by rintro _ _ g _ ⟨X, _, x, rfl⟩; exact ⟨_, inferInstance, fun i => (F i).perm_mem g (x i), ultralimit_perm X g⟩
  closed ι _ := isClosed_of_closure_subset fun Z h => by
    obtain ⟨X, _, rfl⟩ := exists_ultralimit_eq Z
    obtain ⟨Y, s, y, d⟩ := exists_near_family F X
    refine ⟨Y, s, y, (eq_of_forall_dist_le fun ε p => ?_).symm⟩
    obtain ⟨_, ⟨Z, _, z, rfl⟩, l⟩ := Metric.mem_closure_iff.1 h _ (half_pos p)
    exact dist_ultralimit_le (((tendsto_dist_ultralimit 𝒰 X Z).eventually_le_const l).mono fun i l => by linarith [d i _ (z i)])

abbrev upow [Tensor L] (F : SubField L) (𝒰 : Ultrafilter I) : SubField (FieldUltrapower 𝒰 L) := uprod 𝒰 fun _ => F

theorem uprod_apply {Y : (FieldUltraproduct 𝒰 K).Sub ι} : uprod 𝒰 F Y ↔ ∃ X, HasLim X ∧ (∀ i, F i (X i)) ∧ ulim 𝒰 X = Y := .rfl

theorem uprod_ultralimit [HasLim X] (h : ∀ᶠ i in 𝒰, F i (X i)) : uprod 𝒰 F (ulim 𝒰 X) :=
  let ⟨Y, s, y, d⟩ := exists_near_family F X
  ⟨Y, s, y, ultralimit_congr₄ (h.mono fun i h => by simpa [eq_comm] using d i _ h)⟩

theorem uprod_ultralimit_iff [HasLim X] : uprod 𝒰 F (ulim 𝒰 X) ↔ ∀ ε > 0, ∀ᶠ i in 𝒰, ∃ Y, F i Y ∧ dist (X i) Y < ε := by
  refine ⟨fun ⟨Y, _, y, e⟩ ε p => ((ultralimit_eq_iff.1 e.symm).eventually_lt_const p).mono fun i l => ⟨_, y i, l⟩, fun h => ?_⟩
  obtain ⟨Y, s, y, d⟩ := exists_near_family F X
  exact ⟨Y, s, y, (eq_of_forall_dist_le fun ε p => dist_ultralimit_le ((h _ (half_pos p)).mono fun i ⟨Z, z, l⟩ => by linarith [d i Z z])).symm⟩

theorem uprod_mono (h : ∀ᶠ i in 𝒰, F i ≤ F' i) : uprod 𝒰 F ≤ uprod 𝒰 F' := by
  rintro ι _ _ ⟨X, _, x, rfl⟩; exact uprod_ultralimit (h.mono fun i l => l (x i))

@[gcongr] theorem ultrapower_mono [Tensor L] {F F' : SubField L} (h : F ≤ F') : F.upow 𝒰 ≤ F'.upow 𝒰 := uprod_mono (.of_forall fun _ => h)

@[simp] theorem uprod_top : uprod 𝒰 (fun i => (⊤ : SubField (K i))) = ⊤ :=
  top_unique fun _ _ Y _ => let ⟨X, s, e⟩ := exists_ultralimit_eq Y; ⟨X, s, fun _ => trivial, e⟩

@[simp] theorem subfieldUltrapower_udiag_iff [Tensor L] {F : SubField L} {X : L.Sub ι} : F.upow 𝒰 (udiag 𝒰 L X) ↔ F X :=
  ⟨fun ⟨_, _, y, e⟩ => F.closed.of_tendsto (ultralimit_eq_diagonal_iff.1 e) (.of_forall y), fun h => ⟨fun _ => X, inferInstance, fun _ => h, rfl⟩⟩

@[simp] theorem preimage_diagonal_ultrapower [Tensor L] (F : SubField L) : (F.upow 𝒰).preimage (udiag 𝒰 L) = F := by ext; simp

theorem image_udiag_le [Tensor L] [Complete L] (F : SubField L) : F.image (udiag 𝒰 L) ≤ F.upow 𝒰 := (gc _ _ _).2 (by simp)

theorem ultrapower_inf_range_diagonal [Tensor L] [Complete L] (F : SubField L) : F.upow 𝒰 ⊓ (udiag 𝒰 L).range = F.image (udiag 𝒰 L) := by
  ext ι _ Y; constructor
  · rintro ⟨h, X, -, rfl⟩; exact ⟨X, subfieldUltrapower_udiag_iff.1 h, rfl⟩
  · rintro ⟨X, h, rfl⟩; exact ⟨subfieldUltrapower_udiag_iff.2 h, SitedFieldEmbedding.range_self ..⟩

theorem HasPackings.uprod (h : ∀ i, (k i).HasPackings) : (uprod 𝒰 k).HasPackings := fun ι _ _ => by
  choose Φ p m using fun i => h i ι
  obtain ⟨g, -, s⟩ := Nullstellensatz.exists_supported_copy Set.countable_empty Φ
  have := HasLim.mk s
  exact ⟨_, isPacking_ultralimit fun i => (p i).perm (g i), _, this, fun i => (k i).perm_mem _ (m i), rfl⟩

theorem Swaps.uprod (h : ∀ i, (k i).Swaps (F i)) : (uprod 𝒰 k).Swaps (uprod 𝒰 F) := by
  rintro g R r f ι _ _ ⟨X, _, x, rfl⟩ ε pos
  obtain ⟨S, c, o⟩ := HasLim.exists_on X
  choose Θ m off p d using fun i => h i g R r f (x i) _ (half_pos pos)
  obtain ⟨q, fix, s⟩ := Nullstellensatz.exists_supported_copy (r.union (c.union (c.image g))) Θ
  have := HasLim.mk s
  refine ⟨_, ⟨_, this, fun i => (k i).perm_mem _ (m i), rfl⟩, on_ultralimit (.of_forall fun i => ?_), isPacking_ultralimit fun i => (p i).perm _, ?_⟩
  · simpa only [(q i).image_compl, Site.image_of_fix fun s m => fix i s (.inl m)] using On.image (off i) (q i)
  rw [← ultralimit_turn, ← ultralimit_perm]
  refine (dist_ultralimit_le (.of_forall fun i => ?_)).trans_lt (half_lt_self pos)
  have := (d i).le
  rwa [← (perm (q i)).dist_eq, map_turn, On.fixed (o i) fun s m => fix i s (.inr (.inl m)),
    On.fixed (On.image (o i) g) fun s m => fix i s (.inr (.inr m))] at this

theorem Rich.uprod (h : ∀ i, (k i).Rich) : (uprod 𝒰 k).Rich := ⟨.uprod fun i => (h i).packings, .uprod fun i => (h i).swaps⟩

theorem HasPackings.upow [Tensor L] {k : SubField L} (h : k.HasPackings) (𝒰 : Ultrafilter I) : (k.upow 𝒰).HasPackings := .uprod fun _ => h
theorem Swaps.upow [Tensor L] {k F : SubField L} (h : k.Swaps F) (𝒰 : Ultrafilter I) : (k.upow 𝒰).Swaps (F.upow 𝒰) := .uprod fun _ => h
theorem Rich.upow [Tensor L] {k : SubField L} (h : k.Rich) (𝒰 : Ultrafilter I) : (k.upow 𝒰).Rich := .uprod fun _ => h

variable (𝒰 F) in
theorem exists_uprod_fun (f : ∀ i {ι : Type} [Finite ι], (K i).Sub ι → (K' i).Sub ι)
    (d : ∀ i {ι : Type} [Finite ι] {X Y : (K i).Sub ι}, F i X → F i Y → dist (f i X) (f i Y) ≤ dist X Y)
    (s : ∀ {ι : Type} [Finite ι] (X : ∀ i, (K i).Sub ι) [HasLim X], (∀ i, F i (X i)) → HasLim fun i => f i (X i)) :
    ∃ φ : ∀ {ι : Type} [Finite ι], (FieldUltraproduct 𝒰 K).Sub ι → (FieldUltraproduct 𝒰 K').Sub ι,
      ∀ {ι : Type} [Finite ι] (X : ∀ i, (K i).Sub ι) [HasLim X], (∀ i, F i (X i)) → φ (ulim 𝒰 X) = ulim 𝒰 fun i => f i (X i) := by
  have (ι : Type) [Finite ι] (Y : (FieldUltraproduct 𝒰 K).Sub ι) :
      ∃ Z, ∀ X, HasLim X → (∀ i, F i (X i)) → ulim 𝒰 X = Y → Z = ulim 𝒰 fun i => f i (X i) := by
    by_cases m : uprod 𝒰 F Y
    · obtain ⟨Y, _, y, rfl⟩ := m
      refine ⟨ulim 𝒰 fun i => f i (Y i), fun X _ x e => ?_⟩
      have := s X x; have := s Y y
      exact ultralimit_eq_iff.2 (squeeze_zero (fun _ => dist_nonneg) (fun i => d i (y i) (x i)) (ultralimit_eq_iff.1 e.symm))
    · exact ⟨⊥, fun X a b c => (m ⟨X, a, b, c⟩).elim⟩
  choose φ h using this
  exact ⟨fun {ι} _ => φ ι, fun X a x => h _ _ X a x rfl⟩

end SubField

section
variable [Sited L] {N : SubField L} (𝒰)

protected def SitedFieldEmbedding.ulim (σ : ∀ i, SitedFieldEmbedding L (K i)) : SitedFieldEmbedding L (FieldUltraproduct 𝒰 K) := (FieldUltraproduct.ultra 𝒰 K).into σ

protected def Point.ulim (x : ∀ i, Point L (K i)) : Point L (FieldUltraproduct 𝒰 K) :=
  ⟨(FieldUltraproduct.ultra 𝒰 K).limSpec (fun i => (x i).toSpec) fun X => (HasLim.point (X := fun _ => X) x).out,
    fun g X => show ulim 𝒰 (fun i => x i (perm g X)) = perm g (ulim 𝒰 fun i => x i X) by simp⟩

theorem PartialFieldEmb.hasLim (σ : ∀ i, PartialFieldEmb N (K i)) {X : L.Sub ι} (h : N X) : HasLim fun i => σ i X := .partialFieldEmb_apply (X := fun _ => X) σ fun _ => h

protected def PartialFieldEmb.ulim (σ : ∀ i, PartialFieldEmb N (K i)) : PartialFieldEmb N (FieldUltraproduct 𝒰 K) where
  toFun X := ulim 𝒰 fun i => σ i X
  map_inf x y := by have := PartialFieldEmb.hasLim σ x; have := PartialFieldEmb.hasLim σ y; simp [PHom.map_inf _ x y]
  map_map f _ x := by have := PartialFieldEmb.hasLim σ x; simp [PHom.map_map _ f x]
  map_comap f _ x := by have := PartialFieldEmb.hasLim σ x; simp [PHom.map_comap _ f x]
  rk_eq x := have := PartialFieldEmb.hasLim σ x; rk_ultralimit_eq (by simp [PartialRankEmbedding.rk_eq _ x])
  map_perm g _ x := by have := PartialFieldEmb.hasLim σ x; simp [PartialFieldEmb.map_perm _ g x]

@[simp] theorem SitedFieldEmbedding.ultralimit_apply (σ : ∀ i, SitedFieldEmbedding L (K i)) (X : L.Sub ι) : SitedFieldEmbedding.ulim 𝒰 σ X = ulim 𝒰 fun i => σ i X := rfl
@[simp] theorem Point.ultralimit_apply (x : ∀ i, Point L (K i)) (X : L.Sub ι) : Point.ulim 𝒰 x X = ulim 𝒰 fun i => x i X := rfl
@[simp] theorem PartialFieldEmb.ultralimit_apply (σ : ∀ i, PartialFieldEmb N (K i)) (X : L.Sub ι) : PartialFieldEmb.ulim 𝒰 σ X = ulim 𝒰 fun i => σ i X := rfl

end

namespace SitedFieldEmbedding

variable (𝒰) in
def uprod (σ : ∀ i, SitedFieldEmbedding (K i) (K' i)) : SitedFieldEmbedding (FieldUltraproduct 𝒰 K) (FieldUltraproduct 𝒰 K') := (FieldUltraproduct.ultra 𝒰 K).fEmb (FieldUltraproduct.ultra 𝒰 K') σ

abbrev upow [Tensor L] [Tensor L'] (σ : SitedFieldEmbedding L L') (𝒰 : Ultrafilter I) : SitedFieldEmbedding (FieldUltrapower 𝒰 L) (FieldUltrapower 𝒰 L') := uprod 𝒰 fun _ => σ

variable (σ : ∀ i, SitedFieldEmbedding (K i) (K' i))

@[simp] theorem uprod_ultralimit (X : ∀ i, (K i).Sub ι) [HasLim X] : uprod 𝒰 σ (ulim 𝒰 X) = ulim 𝒰 fun i => σ i (X i) :=
  (FieldUltraproduct.ultra 𝒰 K).fEmb_lim _ σ HasLim.out

@[simp] theorem uprod_udiag [Tensor L] (σ : ∀ i, SitedFieldEmbedding L (K i)) (X : L.Sub ι) : uprod 𝒰 σ (udiag 𝒰 L X) = ulim 𝒰 fun i => σ i X :=
  uprod_ultralimit σ fun _ => X

theorem ext_ultralimit [Sited L] {σ τ : SitedFieldEmbedding (FieldUltraproduct 𝒰 K) L}
    (h : ∀ (ι : Type) [Finite ι] (X : ∀ i, (K i).Sub ι) [HasLim X], σ (ulim 𝒰 X) = τ (ulim 𝒰 X)) : σ = τ :=
  ext fun ι _ Y => by obtain ⟨X, _, rfl⟩ := exists_ultralimit_eq Y; exact h ι X

@[simp] theorem uprod_id : uprod 𝒰 (fun i => .id (K i)) = .id _ := ext_ultralimit fun _ _ _ _ => by simp

theorem uprod_comp (τ : ∀ i, SitedFieldEmbedding (K' i) (K'' i)) : uprod 𝒰 (fun i => (τ i).comp (σ i)) = (uprod 𝒰 τ).comp (uprod 𝒰 σ) :=
  ext_ultralimit fun _ _ _ _ => by simp

theorem uprod_congr {σ τ : ∀ i, SitedFieldEmbedding (K i) (K' i)} (h : ∀ᶠ i in 𝒰, σ i = τ i) : uprod 𝒰 σ = uprod 𝒰 τ :=
  ext_ultralimit fun _ _ _ _ => by rw [uprod_ultralimit, uprod_ultralimit]; exact ultralimit_congr₄ (h.mono fun i e => by rw [e])

@[simp] theorem uprod_comp_ultralimit [Sited L] (j : ∀ i, SitedFieldEmbedding L (K i)) : (uprod 𝒰 σ).comp (.ulim 𝒰 j) = .ulim 𝒰 fun i => (σ i).comp (j i) :=
  ext fun _ _ _ => by simp

@[simp] theorem uprod_comp_udiag [Tensor L] (σ : ∀ i, SitedFieldEmbedding L (K i)) : (uprod 𝒰 σ).comp (udiag 𝒰 L) = .ulim 𝒰 σ := ext fun _ _ _ => by simp

@[simp] protected theorem ulim_const_eq_udiag_comp [Sited L] [Tensor L'] (σ : SitedFieldEmbedding L L') : SitedFieldEmbedding.ulim 𝒰 (fun _ => σ) = (udiag 𝒰 L').comp σ :=
  ext fun _ _ _ => rfl

variable (𝒰 K) in
@[simps] def ultraproductHom : (∀ i, SitedFieldEmbedding (K i) (K i)) →* SitedFieldEmbedding (FieldUltraproduct 𝒰 K) (FieldUltraproduct 𝒰 K) where
  toFun := uprod 𝒰
  map_one' := uprod_id
  map_mul' σ τ := uprod_comp σ τ

theorem _root_.Maass.HasLim.of_fEmb (h : HasLim fun i => σ i (X i)) : HasLim X := .of_imp (fun i => σ i (X i)) fun i _ => (σ i).on_iff.1

theorem surjective_uprod {σ : ∀ i, SitedFieldEmbedding (K i) (K' i)} (h : ∀ i, (σ i).Surjective) : (uprod 𝒰 σ).Surjective := fun Z => by
  obtain ⟨Y, s, rfl⟩ := exists_ultralimit_eq Z
  choose X e using fun i => h i (Y i)
  obtain rfl := funext e
  have := s.of_fEmb σ
  exact ⟨_, uprod_ultralimit σ X⟩

theorem image_uprod [∀ i, Complete (K i)] (F : ∀ i, SubField (K i)) :
    (SubField.uprod 𝒰 F).image (uprod 𝒰 σ) = .uprod 𝒰 fun i => (F i).image (σ i) := by
  ext ι _ Z; constructor
  · rintro ⟨_, ⟨X, _, x, rfl⟩, rfl⟩; exact ⟨_, inferInstance, fun i => ⟨_, x i, rfl⟩, (uprod_ultralimit σ X).symm⟩
  rintro ⟨Y, s, y, rfl⟩
  choose X x e using y
  obtain rfl := funext e
  have := HasLim.of_fEmb σ s
  exact ⟨_, ⟨X, this, x, rfl⟩, uprod_ultralimit σ X⟩

theorem range_uprod [∀ i, Complete (K i)] : (uprod 𝒰 σ).range = .uprod 𝒰 fun i => (σ i).range := by
  simp only [range, ← image_uprod, SubField.uprod_top]

end SitedFieldEmbedding

namespace Point
variable (x : ∀ i, Point (K i) (K' i))

variable (𝒰) in
theorem exists_uprod : ∃ y : Point (FieldUltraproduct 𝒰 K) (FieldUltraproduct 𝒰 K'),
    ∀ {ι : Type} [Finite ι] (X : ∀ i, (K i).Sub ι) [HasLim X], y (ulim 𝒰 X) = ulim 𝒰 fun i => x i (X i) := by
  obtain ⟨y, h⟩ := (FieldUltraproduct.ultra 𝒰 K).exists_spec (FieldUltraproduct.ultra 𝒰 K') (fun i => (x i).toSpec) fun ⟨S, c, o⟩ => ⟨S, c, fun i => (x i).on (o i)⟩
  replace h {ι : Type} [Finite ι] (X : ∀ i, (K i).Sub ι) [HasLim X] : y (ulim 𝒰 X) = ulim 𝒰 fun i => x i (X i) := h HasLim.out
  refine ⟨⟨y, fun g Y => ?_⟩, h⟩
  obtain ⟨X, _, rfl⟩ := exists_ultralimit_eq Y
  rw [← ultralimit_perm, h, h]; simp

variable (𝒰) in
def uprod : Point (FieldUltraproduct 𝒰 K) (FieldUltraproduct 𝒰 K') := (exists_uprod 𝒰 x).choose

abbrev upow [Tensor L] [Tensor L'] (x : Point L L') (𝒰 : Ultrafilter I) : Point (FieldUltrapower 𝒰 L) (FieldUltrapower 𝒰 L') := uprod 𝒰 fun _ => x

@[simp] theorem uprod_ultralimit (X : ∀ i, (K i).Sub ι) [HasLim X] : uprod 𝒰 x (ulim 𝒰 X) = ulim 𝒰 fun i => x i (X i) :=
  (exists_uprod 𝒰 x).choose_spec X

@[simp] theorem uprod_udiag [Tensor L] (x : ∀ i, Point L (K i)) (X : L.Sub ι) : uprod 𝒰 x (udiag 𝒰 L X) = ulim 𝒰 fun i => x i X :=
  uprod_ultralimit x fun _ => X

end Point

namespace PartialFieldEmb
variable (σ : ∀ i, PartialFieldEmb (F i) (K' i))

variable (𝒰) in
theorem exists_uprod : ∃ τ : PartialFieldEmb (.uprod 𝒰 F) (FieldUltraproduct 𝒰 K'),
    ∀ {ι : Type} [Finite ι] (X : ∀ i, (K i).Sub ι) [HasLim X], (∀ i, F i (X i)) → τ (ulim 𝒰 X) = ulim 𝒰 fun i => σ i (X i) := by
  obtain ⟨φ, h⟩ := SubField.exists_uprod_fun 𝒰 F (fun i _ _ X => σ i X) (fun i _ _ _ _ x y => ((σ i).dist_eq x y).le) fun _ _ => .partialFieldEmb_apply σ
  refine ⟨⟨⟨⟨φ, ?_, ?_, ?_⟩, ?_⟩, ?_⟩, h⟩
  · rintro ι _ _ _ ⟨X, _, x, rfl⟩ ⟨Y, _, y, rfl⟩
    have := HasLim.partialFieldEmb_apply σ x; have := HasLim.partialFieldEmb_apply σ y
    rw [← ultralimit_inf, h _ fun i => (F i).inf (x i) (y i), h X x, h Y y]; simp [x, y]
  · rintro ι κ _ _ f _ ⟨X, _, x, rfl⟩
    have := HasLim.partialFieldEmb_apply σ x
    rw [← ultralimit_map₂, h _ fun i => (F i).map (f := f) (x i), h X x]; simp [x]
  · rintro ι κ _ _ f _ ⟨X, _, x, rfl⟩
    have := HasLim.partialFieldEmb_apply σ x
    rw [← ultralimit_comap, h _ fun i => (F i).comap (f := f) (x i), h X x]; simp [x]
  · rintro ι _ _ ⟨X, _, x, rfl⟩
    have := HasLim.partialFieldEmb_apply σ x
    exact (congrArg rk (h X x)).trans (rk_ultralimit_eq (by simpa [x] using tendsto_rk_ultralimit 𝒰 X))
  · rintro ι _ g _ ⟨X, _, x, rfl⟩
    have := HasLim.partialFieldEmb_apply σ x
    dsimp only
    rw [← ultralimit_perm, h _ fun i => (F i).perm_mem g (x i), h X x]; simp [map_perm _ g (x _)]

variable (𝒰) in
def uprod : PartialFieldEmb (.uprod 𝒰 F) (FieldUltraproduct 𝒰 K') := (exists_uprod 𝒰 σ).choose

abbrev upow [Tensor L] [Tensor L'] {F : SubField L} (σ : PartialFieldEmb F L') (𝒰 : Ultrafilter I) : PartialFieldEmb (F.upow 𝒰) (FieldUltrapower 𝒰 L') := uprod 𝒰 fun _ => σ

@[simp] theorem uprod_ultralimit [HasLim X] (h : ∀ i, F i (X i)) : uprod 𝒰 σ (ulim 𝒰 X) = ulim 𝒰 fun i => σ i (X i) :=
  (exists_uprod 𝒰 σ).choose_spec X h

@[simp] theorem uprod_udiag [Tensor L] {F : I → SubField L} (σ : ∀ i, PartialFieldEmb (F i) (K i)) {X : L.Sub ι} (h : ∀ i, F i X) :
    uprod 𝒰 σ (udiag 𝒰 L X) = ulim 𝒰 fun i => σ i X := uprod_ultralimit (X := fun _ => X) σ h

end PartialFieldEmb
end GaussianFoundations.Galois
