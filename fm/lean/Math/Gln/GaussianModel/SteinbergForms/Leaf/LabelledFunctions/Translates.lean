import Gln.GaussianModel.SteinbergForms.Leaf.LabelledFunctions.Sections
import Gln.GaussianModel.SteinbergForms.ConstantLabels.RingLabels

noncomputable section
namespace SteinbergForms.Leaf.Setting
open GaussianFoundations Maass RankTwoForms Filter MeasureTheory MulOpposite Labelled
open SteinbergRankThree (Bop AdicField ordOp scalarOp)
open SteinbergRankThree.Datum (ℓ)
open SteinbergRankThree.Half (Cl)
open scoped NNReal Pointwise MatrixGroups

variable [SteinbergRankThree.Datum] {σ : Scale} {K : Lin} [Tensor K] [ValuedField K] [AdicField σ K] {n : ℕ} {Γ G : Type} [Group Γ] [Group G]
  [TopologicalSpace G] [MeasureSpace G] {L : Setting K n Γ G} {φ ψ : L.Fun} {Z Z' : Set G} {Y V : Set (Pt n)} {v w : Pt n → ℝ≥0} {s t : Stage}
  {f : ∀ i, L.Idx i → Pt n → Cl} {q : ∀ i, (Pt n → Cl) → L.Idx i → Cl} {c x : Bop K} {S T : Set Site} {θ : ℝ} {α : Type*}

protected def Fun.On (S : Set Site) (φ : L.Fun) : Prop := ∀ q, (L.test q φ).On (S ∪ L.sites)

theorem on_label (h : x.On L.label.sites) : x.On (S ∪ L.sites) := h.mono fun _ h => .inr (.inl h)

namespace Fun

theorem labelledRow_on_sites {γ} : (L.raw γ f).On S := fun q => by
  obtain ⟨s, r⟩ | h := em (∃ s, IsRow s f); swap; · simp [labelledRow_eq_zero_of_not_isRow h]
  refine (Bop.isClosed_on _).mem_of_tendsto (hasSum_test_labelledRow r γ q) (.of_forall fun _ => Bop.On.sum fun a _ => ?_)
  split; exacts [(on_label (L.label.on_move a)).mul ((SteinbergRankThree.on_ordOp ..).mono fun _ h => .inr (.inr h)), .zero]

namespace On
theorem zero : (0 : L.Fun).On S := fun _ => .zero
theorem mono (h : φ.On S) (l : S ⊆ T ∪ L.sites) : φ.On T := fun q => (h q).mono (by simpa)
theorem inter (h : φ.On S) (k : φ.On T) : φ.On (S ∩ T) := fun q => ((h q).inter (k q)).mono (by grind)
theorem add (h : φ.On S) (k : ψ.On S) : (φ + ψ).On S := fun q => (h q).add (k q)
theorem sub (h : φ.On S) (k : ψ.On S) : (φ - ψ).On S := fun q => (h q).sub (k q)
theorem sum {t : Finset α} {φ : α → L.Fun} (h : ∀ j ∈ t, (φ j).On S) : (∑ j ∈ t, φ j).On S := t.sum_induction φ (·.On S) (fun _ _ => add) zero h
theorem smul (h : φ.On S) (k : x.On (S ∪ L.sites)) : (op x • φ).On S := fun q => (h q).mul k
theorem left (h : φ.On S) (o : c.On L.sitesᶜ) (k : c.On S) : (L.left c φ).On S := fun q => test_left o ▸ (k.mono (by simp)).mul (h q)
theorem only (h : φ.On S) (m : MeasurableSet Z) : (L.only Z φ).On S := fun q => test_only (φ := φ) m ▸ (on_label (L.label.on_cut _)).mul (h q)
theorem act (h : φ.On S) (γ) : (L.act γ φ).On S := fun q => (L.test_act γ).elim fun _ e => e.2 φ q ▸ .sum fun a _ => (on_label (L.label.on_move a)).mul (h _)
theorem mul {F : σ → Pt n → Cl} (h : φ.On S) (r : IsRow s fun i (_ : Unit) => F i) : (L.mul F φ).On S := fun _ => test_mul (φ := φ) ⟨_, r⟩ ▸ h _
theorem read (h : φ.On S) (s q) : (L.read s q φ).On (S ∪ L.sites) := (on_label on_cut).mul (h _)
theorem left_eq (h : φ.On S) (o : c.On (S ∪ L.sites)ᶜ) : L.left c φ = op c • φ := ext fun q => (test_left (o.mono (by simp))).trans (o.commute (h q) disjoint_compl_left)
end On

theorem on_ofRow : (L.ofRow s f).On S := labelledRow_on_sites.smul (on_label on_cut)

theorem exists_on (φ : L.Fun) : ∃ S : Set Site, S.Countable ∧ φ.On S := φ.induction (fun _ _ _ _ => ⟨∅, by simp, labelledRow_on_sites⟩)
  (fun _ _ ⟨S, a, h⟩ ⟨T, b, k⟩ => ⟨_, a.union b, (h.mono (by grind)).add (k.mono (by grind))⟩)
  fun x _ ⟨S, a, h⟩ => x.exists_on.elim fun T k => ⟨_, a.union k.1, (h.mono (by grind)).smul (k.2.mono (by grind))⟩

end Fun

structure Transport (L L' : Setting K n Γ G) (p : Equiv.Perm Site) (g : G) (b : SL(n, ℚ_[ℓ])) where
  map : L.Fun ≃+ L'.Fun
  toG_eq : L'.toG = L.toG
  toSL_eq : L'.toSL = L.toSL
  window_eq : L'.window = (· * g) ⁻¹' L.window
  sites_eq : L'.sites = p '' L.sites
  smul (x : Bop K) (φ) : map (op x • φ) = op (p • x) • map φ
  act (γ φ) : map (L.act γ φ) = L'.act γ (map φ)
  only {Z : Set G} (φ) : MeasurableSet Z → map (L.only Z φ) = L'.only ((· * g) ⁻¹' Z) (map φ)
  left {c : Bop K} (φ) : c.On L.sitesᶜ → map (L.left c φ) = L'.left (p • c) (map φ)
  le_iff {φ : L.Fun} {Z Y w} : (map φ).IsBoundedByPow ((· * g) ⁻¹' Z) ((·.translate b.1) ⁻¹' Y) (fun z => w (z.translate b.1)) ↔ φ.IsBoundedByPow Z Y w
  analytic_iff {φ : L.Fun} {Y} : (map φ).Analytic ((·.translate b.1) ⁻¹' Y) ↔ φ.Analytic Y
  on_iff {φ : L.Fun} {S} : (map φ).On (p '' S) ↔ φ.On S

structure Link (L L' : Setting K n Γ G) (p : Equiv.Perm Site) (g : G) (b : SL(n, ℚ_[ℓ])) where
  idx (i : σ) : L'.Idx i ≃ L.Idx i
  test : Test n L'.Idx ≃ Test n L.Idx
  toG_eq : L'.toG = L.toG
  toSL_eq : L'.toSL = L.toSL
  window_eq : L'.window = (· * g) ⁻¹' L.window
  sites_eq : L'.sites = p '' L.sites
  part (Z : Set G) : L'.part ((· * g) ⁻¹' Z) = p • L.part Z
  series (γ : Γ) (f : L.Row) (q) : L'.test q (L'.raw γ fun i u z => f i (idx i u) (z.translate b.1)) = p • L.test (test q) (L.raw γ f)

variable {L' : Setting K n Γ G} {p p' : Equiv.Perm Site} {g : G} {b : SL(n, ℚ_[ℓ])}

attribute [-simp] Matrix.SpecialLinearGroup.coe_inv

@[local simp] theorem translate_inv (z : Pt n) : (z.translate b.1).translate b⁻¹.1 = z := by simp [← Shtuka.translate_mul, ← Matrix.SpecialLinearGroup.coe_mul]
@[local simp] theorem translate_inv' (z : Pt n) : (z.translate b⁻¹.1).translate b.1 = z := by simpa using translate_inv (b := b⁻¹) z

private theorem affinoid_translate [NeZero n] (h : Affinoid Y) (b : SL(n, ℚ_[ℓ])) : Affinoid ((·.translate b.1) ⁻¹' Y) := by
  classical
  have T {Y : Set (Pt n)} (h : Bounded Y) : Bounded (Shtuka.transpose ⁻¹' Y) := by
    obtain ⟨r, l, c, p, h⟩ := h
    refine ⟨r, l, c, p, fun z m => (h _ m).imp ?_ (by simp)⟩
    simp only [pi_norm_le_iff_of_nonempty]; exact fun h i j => h j i
  obtain ⟨c, s, d, m, t, k, e⟩ := h
  obtain ⟨u, H⟩ := s.exists_comp_mem 1 b.1
  simp only [one_smul] at H
  exact ⟨(T ((T c).smul b.transpose⁻¹)).subset fun _ m => Set.mem_inv_smul_set_iff.2 m,
    u, _, H d m, t.image fun g z => g (z.translate b.1), Finset.forall_mem_image.2 fun g m => H g (k g m), by simp [e]⟩

namespace Link
variable (k : L.Link L' p g b)

def symm : L'.Link L p⁻¹ g⁻¹ b⁻¹ where
  idx i := (k.idx i).symm
  test := k.test.symm
  toG_eq := k.toG_eq.symm
  toSL_eq := k.toSL_eq.symm
  window_eq := by ext; simp [k.window_eq]
  sites_eq := by simp [k.sites_eq]
  part Z := by simp [eq_inv_smul_iff, ← k.part, Set.preimage_preimage]
  series γ f q := by simpa [eq_inv_smul_iff] using (k.series γ (fun i u z => f i ((k.idx i).symm u) (z.translate b⁻¹.1)) (k.test.symm q)).symm

def map : L.Fun →+ L'.Fun := .mk' (fun φ => ⟨fun q => p • L.test (k.test q) φ,
    φ.induction (fun γ _ f _ => Submodule.subset_span ⟨γ, _, funext (k.series γ f)⟩) (fun _ _ a b => by simpa [Pi.add_def] using add_mem a b)
      fun x _ h => by simpa [Pi.smul_def] using L'.funs.smul_mem (op (p • x)) h⟩) fun a b => Fun.ext fun q => smul_add p (L.test (k.test q) a) (L.test (k.test q) b)

theorem test_map (q) : L'.test q (k.map φ) = p • L.test (k.test q) φ := rfl

@[simp] theorem symm_map : k.symm.map (k.map φ) = φ := Fun.ext (by simp only [test_map]; simp [symm])
theorem smul (x : Bop K) (φ) : k.map (op x • φ) = op (p • x) • k.map φ := Fun.ext (by simp [test_map])

theorem only (φ) (m : MeasurableSet Z) : k.map (L.only Z φ) = L'.only ((· * g) ⁻¹' Z) (k.map φ) :=
  have := L.borel; have := L.topGroup; Fun.ext (by simp [test_map, test_only m, test_only (measurable_mul_const g m), k.part])

theorem act (γ φ) : k.map (L.act γ φ) = L'.act γ (k.map φ) := by
  refine φ.induction (fun δ _ f _ => ?_) (by simp +contextual) (by simp +contextual [smul])
  have e (γ) : k.map (L.raw γ f) = _ := Fun.ext fun q => (k.series γ f q).symm
  rw [act_ofRow₂, only _ _ (L.measurable_smul L.measurable_window _), e, e, act_ofRow₂]; congr 2
  ext; simp [k.toG_eq, k.window_eq, Set.mem_smul_set_iff_inv_smul_mem, mul_assoc]

theorem exists_mem {A} (h : φ ∈ L.span s A) (u : Stage) : ∃ t ≥ u, ∀ B : σ → Set (Pt n → Cl),
    (∀ i, ∀ f ∈ A i, ∀ c ∈ box n t.2, (Shtuka.mono c * fun z => f (z.translate b.1)) ∈ B i) → k.map φ ∈ L'.span t B := by
  obtain ⟨s', -, m⟩ := exists_comp_translate_mem_functions s 1 b.1
  obtain ⟨t, l, a, o⟩ := (L'.eventually_level.and ((eventually_ge_atTop s').and (eventually_ge_atTop u))).exists
  simp only [one_smul] at m
  refine ⟨t, o, fun B e => span_induction h (by simp) (fun _ _ => by simpa using add_mem) fun f x r i j => ?_⟩
  have w : IsRow s' fun i u (z : Pt n) => f i (k.idx i u) (z.translate b.1) := ⟨r.1.mono fun _ h _ => m _ (h _), r.2.imp fun _ h => h.mono fun _ h _ _ => h _ _⟩
  have := raw_mem_span (A := B) l 1 w
  rw [turn_one, map_one] at this
  rw [ofRow, smul, smul, show k.map (L.raw 1 f) = _ from Fun.ext fun q => (k.series 1 f q).symm]
  exact smul_mem (smul_mem (this (w.mono a) (i.mono fun i h _ => e i _ (h _))) (by simp [norm_cut])) (by simpa)

theorem le (h : φ.IsBoundedByPow Z Y w) : (k.map φ).IsBoundedByPow ((· * g) ⁻¹' Z) ((·.translate b.1) ⁻¹' Y) fun z => w (z.translate b.1) := fun ε o => by
  have := L.borel; have := L.topGroup
  obtain ⟨s, X, l, m, h⟩ := h ε o
  obtain ⟨t, -, h⟩ := k.exists_mem h ⊥
  exact ⟨t, _, Set.preimage_mono l, measurable_mul_const g m, k.only φ m ▸ h _ fun _ _ h _ _ _ m => by simpa using h _ m⟩

theorem analytic (h : φ.Analytic Y) : (k.map φ).Analytic ((·.translate b.1) ⁻¹' Y) := by
  obtain ⟨s, h⟩ := h
  obtain ⟨u, a⟩ := s.exists_comp 1 b.1
  simp only [one_smul] at a
  exact (k.exists_mem h u).imp fun _ h => h.2 _ fun _ f i _ m => (Stage.analytic_mono m).mul ((a Y f i).mono h.1)

theorem «on» (h : φ.On S) : (k.map φ).On (p '' S) := fun _ => by rw [k.sites_eq, ← Set.image_union]; exact (h _).perm p

def transport : L.Transport L' p g b where
  __ := k
  map := ⟨⟨k.map, k.symm.map, fun _ => k.symm_map, fun _ => Fun.ext (by simp only [test_map]; simp [symm])⟩, k.map.map_add⟩
  smul := k.smul
  act := k.act
  only := k.only
  left φ o := Fun.ext fun q => by simp [test_map, test_left o, test_left (L := L') (k.sites_eq ▸ p.image_compl _ ▸ o.perm p)]
  le_iff := ⟨fun h => by simpa [Set.preimage_preimage] using k.symm.le h, k.le⟩
  analytic_iff := ⟨fun h => by simpa [Set.preimage_preimage] using k.symm.analytic h, k.analytic⟩
  on_iff := ⟨fun h => by simpa using k.symm.on h, k.on⟩

end Link

namespace Transport
variable (e : L.Transport L' p g b)

theorem near_iff : (e.map φ).Near ((·.translate b.1) ⁻¹' Y) (fun z => w (z.translate b.1)) ↔ φ.Near Y w :=
  e.map.surjective.exists.trans (exists_congr fun _ => e.analytic_iff.and (by rw [← map_sub]; exact e.le_iff (Z := .univ)))

theorem invariant_iff : (e.map φ).Invariant ((·.translate b.1) ⁻¹' Y) (fun z => w (z.translate b.1)) ↔ φ.Invariant Y w := forall_congr' fun γ => by
  rw [← e.le_iff, map_sub, e.act, e.toG_eq, e.toSL_eq, e.window_eq]
  congr! 1 <;> ext <;> simp [Set.mem_smul_set_iff_inv_smul_mem, mul_assoc, Shtuka.sl_smul, Shtuka.translate_smul]

theorem isSection_iff [NeZero n] : (e.map φ).IsSection ((·.translate b.1) ⁻¹' Y) θ ↔ φ.IsSection Y θ := by
  have i := e.invariant_iff (φ := φ) (Y := Y) (w := fun _ => pw θ)
  have j (Ω) := e.near_iff (φ := φ) (Y := Ω) (w := fun _ => pw θ)
  refine ⟨fun h => ⟨fun Ω l a => (j Ω).1 (h.1 _ (Set.preimage_mono l) (affinoid_translate a b)), i.1 h.2⟩, fun h => ⟨fun Ω l a => ?_, i.2 h.2⟩⟩
  simpa [Set.preimage_preimage] using (j _).2 (h.1 ((·.translate b⁻¹.1) ⁻¹' Ω) (fun _ m => by simpa using l m) (affinoid_translate a b⁻¹))

end Transport

variable (L)

def translate (p : Equiv.Perm Site) (g : G) (b : SL(n, ℚ_[ℓ])) : Setting K n Γ G :=
  have := L.borel; have := L.topGroup; have := L.rightInvariant
  let E : LabelExponent n ≃ₜ LabelExponent n := ⟨⟨(b.1 * ·), (b⁻¹.1 * ·), fun _ => by simp [← mul_assoc, ← Matrix.SpecialLinearGroup.coe_mul],
    fun _ => by simp [← mul_assoc, ← Matrix.SpecialLinearGroup.coe_mul]⟩, continuous_const_mul _, continuous_const_mul _⟩
  have i (c : LabelExponent n) : b⁻¹.1 * (b.1 * c) = c := E.left_inv c
  have l := exists_box (E.symm.isCompact_preimage.2 (isCompact_box (k := L.level)))
  { L with
    window := (· * g) ⁻¹' L.window
    isOpen_window := L.isOpen_window.preimage (by fun_prop)
    nonempty_window := L.nonempty_window.preimage (mul_right_surjective g)
    isCompact_window := (Homeomorph.mulRight g).preimage_closure _ ▸ (Homeomorph.mulRight g).isCompact_preimage.2 L.isCompact_window
    chart := L.chart.move p
    chart_one := by simpa using congr(p • $L.chart_one)
    level := l.choose
    expo a := b.1 * L.expo a
    exponentMatrixMul := by simp [L.exponentMatrixMul, mul_add, mul_assoc]
    dense := Set.image_image E .. ▸ E.surjective.denseRange.dense_image E.continuous L.dense
    leaf x := L.leaf x * g⁻¹
    measurable_leaf := L.measurable_leaf.mul_const _
    leaf_smul := by simp [L.leaf_smul, mul_assoc]
    exists_domain Λ c o := L.exists_domain (Λ.comap (.mulLeft b.1)) (E.isCompact_preimage.2 c) (o.preimage E.continuous)
    base := L.base.comap (.mulLeft b⁻¹.1)
    base_le _ m := l.choose_spec (L.base_le _ m)
    isOpen_base := L.isOpen_base.preimage E.symm.continuous
    leaf_mem := by simpa using L.leaf_mem
    unique := by simpa [i] using L.unique
    volume_leaf m := (L.volume_leaf (measurable_mul_const g⁻¹ m)).trans <| by
      rw [ProbabilityTheory.cond_apply' m, ProbabilityTheory.cond_apply L.measurable_window, ← measure_preimage_mul_right _ g (_ ∩ _)]; simp [Set.preimage_preimage]
    finite γ _ c := L.finite γ (E.isCompact_preimage.2 c)
    label := L.label.perm p
    disjoint := by simpa [Set.disjoint_image_iff p.injective] using L.disjoint }

def transport (p g b) : L.Transport (L.translate p g b) p g b :=
  have o : ∃ s, IsRow s fun (_ : σ) (_ : Unit) => (1 : Pt n → Cl) := ⟨⊥, .const (one_mem _)⟩
  have i (b) (q : Test n L.Idx) : (q.comp o 1 b).comp o 1 b⁻¹ = q := by ext : 3; simp [Test.comp_app]
  Link.transport
  { idx _ := .refl _
    test := ⟨(·.comp o 1 b), (·.comp o 1 b⁻¹), i b, fun q => by have := i b⁻¹ q; rwa [inv_inv] at this⟩
    toG_eq := rfl
    toSL_eq := rfl
    window_eq := rfl
    sites_eq := (congrArg (p '' L.label.sites ∪ ·) Finset.coe_image).trans (Set.image_union ..).symm
    part Z := congrArg (p • L.label.cut ·) (Set.ext fun x => show L.leaf x * g⁻¹ * g ∈ Z ↔ L.leaf x ∈ Z by simp)
    series γ f q := by
      obtain ⟨s, r⟩ | h := em (∃ s, IsRow s f); swap
      · rw [labelledRow_eq_zero_of_not_isRow h, labelledRow_eq_zero_of_not_isRow fun ⟨_, r⟩ => h (by simpa using IsRow.pull (f := fun i u z => f i u (z.translate b.1)) r 1 b⁻¹.1)]
        exact (smul_zero p).symm
      obtain ⟨t, k⟩ := r.pull 1 b.1
      simp only [one_smul] at k
      refine (hasSum_test_labelledRow (L := L.translate p g b) k γ q).unique (((hasSum_test_labelledRow r γ _).const_smul p).congr_fun fun (a : L.Aff) => ?_)
      classical
      rw [smul_ite, smul_zero, smul_mul', pair, pair, SteinbergRankThree.perm_ordOp]
      refine if_congr .rfl (congrArg (p • L.label.move a * ordOp K (L.chart.move p) ·) (funext fun i => Matrix.ext fun u v => congrArg (q.app i · u) (funext fun z => ?_))) rfl
      show z.mono (b.1 * L.expo a) * f i v (((L.toSL (L.proj a))⁻¹ • z).translate b.1) = _
      simp [turn, Shtuka.mono_translate, Shtuka.sl_smul, Shtuka.translate_smul] }

def copy (p : Equiv.Perm Site) (h : ∀ s ∈ L.sites, p s = s) : L.Transport L p 1 1 :=
  Link.transport ⟨fun _ => .refl _, .refl _, rfl, rfl, by simp, (Set.EqOn.image_eq_self h).symm,
    fun Z => by simpa [part] using ((L.label.on_cut (L.leaf ⁻¹' Z)).fixed fun s m => h s (.inl m)).symm,
    fun γ f q => by simpa using ((Fun.labelledRow_on_sites (S := ∅) (γ := γ) (f := f) q).fixed (g := p) (by simpa)).symm⟩

variable {L}

theorem test_copy (h q) : L.test q ((L.copy p h).map φ) = p • L.test q φ := rfl

theorem Fun.On.copy_eq (o : φ.On S) (h) (k : ∀ s ∈ S, p s = s) : (L.copy p h).map φ = φ := ext fun q => (o q).fixed (g := p) (by grind)
theorem Fun.On.copy_congr (o : φ.On S) (h h') (k : ∀ s ∈ S, p s = p' s) : (L.copy p h).map φ = (L.copy p' h').map φ := ext fun q => (o q).congr (g := p) (g' := p') (by grind)
theorem copy_ofRow (h) : (L.copy p h).map (L.ofRow s f) = L.ofRow s f := (Fun.on_ofRow (S := ∅)).copy_eq h (by simp)

theorem read_copy (h) : L.read s q ((L.copy p h).map φ) = p • L.read s q φ := by
  rw [read_apply, read_apply, test_copy, smul_mul', on_cut.fixed fun s m => h s (.inl m)]

theorem le_copy (h) : ((L.copy p h).map φ).IsBoundedByPow Z Y w ↔ φ.IsBoundedByPow Z Y w := by simpa using (L.copy p h).le_iff
theorem isSection_copy [NeZero n] (h) : ((L.copy p h).map φ).IsSection Y θ ↔ φ.IsSection Y θ := by simpa using (L.copy p h).isSection_iff

theorem Fun.On.exists_sum {A} (h : φ.On Sᶜ) (c : S.Countable) (d : Disjoint S L.sites) (m : φ ∈ L.span s A) : ∃ (J : Type) (_ : Fintype J) (f : J → _) (x : J → Bop K),
    (∀ j, IsRow s (f j) ∧ (∀ᶠ i in σ.𝒰, ∀ u, f j i u ∈ A i) ∧ ‖x j‖ ≤ 1 ∧ (x j).On Sᶜ) ∧ φ = ∑ j, op (x j) • L.ofRow s (f j) := by
  obtain ⟨J, _, f, x, k, e⟩ := mem_span_iff.1 m
  obtain ⟨⟨T, t, o⟩, U, u, v⟩ := And.intro φ.exists_on (Bop.exists_on_family x)
  obtain ⟨p, a, b⟩ := exists_perm_disjoint ((t.mono (Set.inter_subset_left (t := Sᶜ))).union L.countable) u c (by grind)
  refine ⟨J, ‹_›, f, (p • x ·), fun j => ⟨(k j).1, (k j).2.1, by simpa using (k j).2.2, ((v j).perm p).mono (by grind)⟩, ?_⟩
  rw [← (o.inter h).copy_eq (fun s m => a s (.inr m)) fun s m => a s (.inl m), e]; simp [Transport.smul, copy_ofRow]

end SteinbergForms.Leaf.Setting
