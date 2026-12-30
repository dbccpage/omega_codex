import Gln.GaussianModel.QuaternionForms.Threefold.OrdinaryLines.Hermitian
import Gln.GaussianModel.QuaternionForms.Threefold.Results
import Gln.GaussianModel.QuaternionForms.Threefold.Subalgebra
import Gln.GaussianModel.QuaternionForms.Threefold.Algebra.Frobenius
import Gln.GaussianModel.QuaternionForms.Threefold.OrdinaryLines.Span

noncomputable section
namespace QuaternionForms.Threefold
open Walls Variety Set Filter MeasureTheory
open scoped Quaternion

variable {E E' : Type} [VField E] [VField E']

theorem ground_comap (j : E →ᵥ E') : (Pt.ground E').comap j.int = .ground E := j.pt_comp (.id _)

theorem eq_map {B B' R R' ι ι' : Type} [NRing B] [NRing B'] [NRing R] [NRing R'] [Fintype ι] [Fintype ι'] {Z : Variety B R ι} {P : Variety B' R' ι'}
    {π : Z.Hom P} {y y'} (e : Pt.comap π.base y' = y) {p : P.space y' → Z.space y} (h : ∀ x, (p x).1 = x.1.comap π.ring) : p = π.map e :=
  funext fun x => Subtype.ext (h x)

theorem theorem52 : Theorem52 where
  isInter Z := Z.isInter _
  unique _ _ _ _ h := h.unique
  rules Z := Z.rules _
  depths _ := inter_depths
  enlarge π j p _ _ b h s t := by rw [eq_map (b ▸ ground_comap j) h, π.inter_map _ s t]
  product π p _ _ k b h t := by
    obtain rfl := funext fun j => eq_map (Hom.comap_eq (b j) _) (h j)
    exact k.inter_prod _ t
  legs π p _ _ c l b h := by rw [eq_map (Hom.comap_eq b _) h]; exact π.inter_legs _ c l

namespace Curve
variable {Y : Curve E} {φ f g : Y.Fn}

theorem Smooth.weight (a : Y.Smooth φ f) : SmoothOn (Y.Z.coords _) f (tsupport (φ * Y.w)) := fun x m => a x (tsupport_mul_subset_left m)

theorem Test.tests_mul_of_test (t : Y.Test φ) : Tests (Y.Z.coords _) (φ * Y.w) Y.c :=
  ⟨t.1.mul_smoothOn fun x m => Y.smooth_weight x (t.2 m), fun q k x m => (Y.positive q k x (t.2 (tsupport_mul_subset_left m))).smoothAt⟩

theorem Test.testCondition_mul (t : Y.Test φ) (a : Y.Smooth φ f) (b : Y.Smooth φ g) : Tests (Y.Z.coords _) (φ * Y.w) (.mul f g ::ₘ Y.c) :=
  tests_cons_iff.2 ⟨fun x m => ⟨a.weight x m, b.weight x m⟩, t.tests_mul_of_test⟩

variable (Y) in
theorem isHermitian : Y.IsHermitian fun φ => Y.Z.Ω _ Y.c (φ * Y.w) := by
  obtain ⟨C, e, e', k⟩ := (Y.Z.cut Y.isRegion Y.positive).exists_weighted Y.smooth_weight Y.weight_nonneg
  have s {φ} (t : TestOn φ Y.U) : Y.Smooth φ Y.w := fun x m => Y.smooth_weight x (t.subset m)
  replace k := k (Y.Z.isCurve_cut _ _ Y.hessians) fun φ t => Cut.Ω_eq_zero _ Y.smooth_weight (fun ψ u _ _ => by
    rw [cut_Ω, re_Ω, Y.energy_weight ψ u.1 u.2]
    exact tests_cons_iff.2 ⟨fun x m => ⟨s u x m, s u x m⟩, u.1, fun q k x m => (Y.positive q k x (u.2 m)).smoothAt⟩) t (s t)
  simp only [cut_Ω, cut_Δ] at e e'
  rw [← funext₃ e]
  refine ⟨C.measure_Ω, fun f => by simpa only [e', Δ] using C.measure_Δ f,
    fun t a b => by rw [e, Y.Z.re_Ω (Test.testCondition_mul t a b)]; rfl, fun t => C.star_Ω ⟨t.1, t.2⟩,
    fun t a b d h => (C.chain ⟨t.1, t.2⟩ a d h).1 _ b, fun c t => C.nonneg c ⟨t.1, t.2⟩, fun t c b => by rw [k c t.2 b, e']; rfl, fun c u a g b => ?_⟩
  obtain ⟨φ, h, k⟩ := Walls.exists_carries c a fun x m => inter_mem (Y.isRegion x (u m)) (isRegion_smoothAt x (b x m))
  exact ⟨φ, ⟨k.1, fun x m => (h.tsupport_subset m).1⟩, k, fun x m => (h.tsupport_subset m).2⟩

def plain {R ι : Type} [NRing R] [Fintype ι] (Z : Variety (𝒪 E) R ι) {U} (o : IsRegion (Z.coords (.ground E)) U) (c : Multiset (Form (Z.space (.ground E))))
    (n : c.card + 1 = Fintype.card ι) : Curve E :=
  ⟨Z, _, c, 1, o.inter ((isRegion_posForms (c := c)).inter (isRegion_hessianForms (c := c))), n, fun q k _ m => m.2.1 q k, fun q k _ m => m.2.2 q k,
    fun _ _ => smoothAt_const, by simp, fun _ u s => (Z.rules _).mul_const ⟨u, fun q k _ m => ((s m).2.1 q k).smoothAt⟩ fun _ _ => smoothAt_const⟩

variable (Y) in
theorem exists_extends (j : E →ᵥ E') : ∃ Y' p, Y.Extends j Y' p := by
  obtain ⟨_, _, P, π, b, l⟩ := Y.Z.exists_baseChange j.int (.refl _)
  have e : (Pt.ground E').comap π.base = .ground E := b ▸ ground_comap j
  have s : Function.Surjective π.line := l ▸ Function.surjective_id
  have p := π.pulls e
  have pos : IsCut (P.coords _) (Y.c.map (.comap (π.map e))) (π.map e ⁻¹' Y.U) :=
    Multiset.forall_mem_map_iff.2 fun q k x m => (Y.positive q k _ m).comap p
  have w : SmoothOn (P.coords _) (Y.w ∘ π.map e) (π.map e ⁻¹' Y.U) := fun x m => p.smoothAt (Y.smooth_weight _ m)
  refine ⟨⟨P, _, _, _, p.isRegion Y.isRegion, by simpa using Y.card, pos, Multiset.forall_mem_map_iff.2 fun q k x m => (Y.hessians q k _ m).comap p, w,
    fun x => Y.weight_nonneg _, fun φ t u => ?_⟩, π.map e, ⟨π, b, s, fun _ => rfl⟩, rfl, rfl, rfl⟩
  replace pos := Brackets.isCut_cons w pos
  have k := (Brackets.testOn_indicator (IsCompact.image t.compact p.1)).mono (image_subset_iff.2 u)
  obtain ⟨C, le⟩ := t.bounded
  have z := (π.inter_map e s (Brackets.tests_of_isCut k.1 fun q n x m => Brackets.isCut_cons Y.smooth_weight Y.positive q n x (k.2 m))).trans
    (Y.energy_weight _ k.1 k.2)
  rw [Multiset.map_cons] at z
  refine abs_nonpos_iff.1 ((Brackets.abs_apply_le (C := C) (((P.rules _).measure _).mono fun x m q k => (pos q k x m).smoothAt)
    (fun φ t p => (P.rules _).nonneg t.1 p fun q k x m => pos q k x (t.2 m)) ⟨t, u⟩
    ⟨k.1.comp (π.isProperMap e s), (tsupport_comp_subset_preimage _ p.1).trans (preimage_mono k.2)⟩ fun x => ?_).trans_eq (mul_eq_zero_of_right _ z))
  by_cases m : x ∈ tsupport φ
  · rw [Function.comp_apply, indicator_of_mem (mem_image_of_mem _ m)]; simpa using le x
  · rw [image_eq_zero_of_notMem_tsupport m, abs_zero]; exact mul_nonneg ((abs_nonneg _).trans (le x)) (indicator_nonneg (by simp) _)

variable {j : E →ᵥ E'} {Y' : Curve E'} {p : Y'.Z.space (.ground E') → Y.Z.space (.ground E)}

theorem Extends.pull (h : Y.Extends j Y' p) (t : Y.Test φ) (a : Y.Smooth φ f) (b : Y.Smooth φ g) :
    Y'.Test (φ ∘ p) ∧ Y'.Smooth (φ ∘ p) (f ∘ p) ∧ Y'.Smooth (φ ∘ p) (g ∘ p) ∧
      Y'.Z.Ω _ Y'.c (φ ∘ p * Y'.w) (f ∘ p) (g ∘ p) = (Pt.ground E').rot j.int (Y.Z.Ω _ Y.c (φ * Y.w) f g) := by
  obtain ⟨⟨π, base, s, e⟩, U, c, w⟩ := h
  have k : (Pt.ground E').comap π.base = .ground E := base ▸ ground_comap j
  obtain rfl := eq_map k e
  have l := tsupport_comp_subset_preimage φ (π.continuous_map k)
  exact ⟨⟨t.1.comp (π.isProperMap k s), U ▸ l.trans (preimage_mono t.2)⟩, fun x m => (π.pulls k).smoothAt (a _ (l m)),
    fun x m => (π.pulls k).smoothAt (b _ (l m)), by rw [c, w, ← base]; exact π.Ω_map k s (t.testCondition_mul a b)⟩

theorem Extends.trans {E'' : Type} [VField E''] {j' : E' →ᵥ E''} {Y'' p'} :
    Y.Extends j Y' p → Y'.Extends j' Y'' p' → Y.Extends (j'.comp j) Y'' (p ∘ p') := fun ⟨⟨π, b, s, e⟩, U, c, w⟩ ⟨⟨σ, b', s', e'⟩, U', c', w'⟩ =>
  ⟨⟨σ.comp π, by rw [Hom.comp_base, b, b']; rfl, s'.comp s, fun x => (e _).trans (congrArg _ (e' x))⟩, by rw [U', U]; rfl,
    by rw [c', c, Circles.map_comap], by rw [w', w]; rfl⟩

end Curve

theorem Product.map_eq {n} {Y : Fin n → Curve E} (P : Product Y) : P.map = fun j => (P.π j).map (Hom.comap_eq (P.base j) _) :=
  funext fun j => eq_map _ (P.coe_map j)

theorem nonempty_product {n} (Y : Fin n → Curve E) : Nonempty (Product Y) :=
  let ⟨_, _, P, π, h, b, _⟩ := exists_product (fun j => (Y j).Z) (.refl _)
  ⟨⟨P, π, h, b, fun j => (π j).map (Hom.comap_eq (b j) _), fun _ _ => rfl⟩⟩

variable (E) in
def forms : Forms E where
  D := (Pt.ground E).algebra
  Ω Y φ := Y.Z.Ω _ Y.c (φ * Y.w)
  threefold := subalgebra_cases _
  isHermitian := Curve.isHermitian
  span := by
    refine le_antisymm (Submodule.span_le.2 ?_) ?_
    · rintro _ ⟨Y, φ, f, g, -, -, -, rfl⟩
      exact Y.Z.Ω_mem
    let F : SeriesFamily (𝒪 E) Unit Empty := ⟨nofun, nofun⟩
    let _ := F.model.ring
    refine Pt.algebra_le F.model.variety fun R ι _ _ Z c φ f g n t p h a b => Submodule.subset_span ?_
    exact ⟨.plain Z isRegion_univ c n, φ, f, g, ⟨t, fun x m => ⟨trivial, fun q k => p q k x m, fun q k => h q k x m⟩⟩, a, b, congrArg (Z.Ω _ c · f g) (mul_one φ)⟩
  moore {n Y} P _ _ t a := by
    rw [Product.inter, P.map_eq]
    exact P.isProduct.inter_moore P.base _ (fun j => (Y j).card) (fun j => (t j).tests_mul_of_test) fun i j => (a i j).weight
  circle P _ _ _ t := by
    rw [Product.inter, P.map_eq]
    exact P.isProduct.inter_circle P.base _ fun j => (t j).1.testCondition_mul (t j).2.1 (t j).2.2

theorem Forms.unique (A A' : Forms E) : ∃ θ : ℍ ≃ₐ[ℝ] ℍ, A.D.map θ = A'.D ∧
    ∀ (Y : Curve E) (φ f g), Y.Test φ → Y.Smooth φ f → Y.Smooth φ g → θ (A.Ω Y φ f g) = A'.Ω Y φ f g := by
  let T : Set (ℍ × ℍ) := {p | ∃ (Y : Curve E) (φ f g : Y.Fn), (Y.Test φ ∧ Y.Smooth φ f ∧ Y.Smooth φ g) ∧ p = (A.Ω Y φ f g, A'.Ω Y φ f g)}
  have words n (p : Fin n → ℍ × ℍ) (h : ∀ j, p j ∈ T) : (List.ofFn p).prod.1.re = (List.ofFn p).prod.2.re := by
    obtain _ | n := n
    · rfl
    choose Y φ f g t e using h
    obtain ⟨P⟩ := nonempty_product Y
    have k := (A.circle P t).trans (A'.circle P t).symm
    rw [← MonoidHom.coe_fst, ← MonoidHom.coe_snd, map_list_prod, map_list_prod, List.map_ofFn, List.map_ofFn, funext e]
    exact k
  obtain ⟨θ, h⟩ := Circles.exists_automorphism (Submonoid.closure T) (fun _ a _ b => mul_mem a b) fun p m => by
    obtain ⟨l, h, rfl⟩ := Submonoid.exists_list_of_mem_closure m
    simpa only [List.ofFn_get] using words _ l.get fun j => h _ (l.get_mem j)
  have k (Y : Curve E) (φ f g t a b) : θ (A.Ω Y φ f g) = A'.Ω Y φ f g := h _ (Submonoid.subset_closure ⟨Y, φ, f, g, ⟨t, a, b⟩, rfl⟩)
  refine ⟨θ, Subalgebra.toSubmodule_injective ?_, k⟩
  rw [Subalgebra.map_toSubmodule, ← A.span, ← A'.span, Submodule.map_span]
  refine congrArg _ (Subset.antisymm ?_ ?_)
  · rintro _ ⟨_, ⟨Y, φ, f, g, t, a, b, rfl⟩, rfl⟩
    exact ⟨Y, φ, f, g, t, a, b, (k Y φ f g t a b).symm⟩
  · rintro _ ⟨Y, φ, f, g, t, a, b, rfl⟩
    exact ⟨_, ⟨Y, φ, f, g, t, a, b, rfl⟩, k Y φ f g t a b⟩

theorem Forms.equiv (A : Forms E) : Nonempty (A.D ≃ₐ[ℝ] (Pt.ground E).algebra) :=
  let ⟨θ, h, _⟩ := A.unique (forms E)
  ⟨(θ.subalgebraMap A.D).trans (Subalgebra.equivOfEq _ _ h)⟩

namespace Forms
variable (A : Forms E) (A' : Forms E')

theorem mem {Y : Curve E} {φ f g} (t : Y.Test φ) (a : Y.Smooth φ f) (b : Y.Smooth φ g) : A.Ω Y φ f g ∈ A.D :=
  A.span.le (Submodule.subset_span ⟨Y, φ, f, g, t, a, b, rfl⟩)

theorem hom_ext {θ θ' : A.D →ₐ[ℝ] A'.D} (h : ∀ (Y : Curve E) (φ f g) (a : A.D), Y.Test φ → Y.Smooth φ f → Y.Smooth φ g → a = A.Ω Y φ f g →
    (θ a : ℍ) = θ' a) : θ = θ' := AlgHom.ext fun a => by
  obtain ⟨b, m, e⟩ := (A.span.ge.trans (Submodule.span_le.2 (by
    rintro _ ⟨Y, φ, f, g, t, a, b, rfl⟩
    exact ⟨⟨_, A.mem t a b⟩, Subtype.ext (h Y φ f g _ t a b rfl), rfl⟩)) : _ ≤ ((θ.equalizer θ').map A.D.val).toSubmodule) a.2
  exact Subtype.ext e ▸ m

theorem exists_induces (j : E →ᵥ E') : ∃ θ, A.Induces A' j θ := by
  obtain ⟨θ, d, h⟩ := A.unique (forms E)
  obtain ⟨θ', d', h'⟩ := (forms E').unique A'
  refine ⟨((θ.trans (((Pt.ground E').rot j.int).trans θ')).toAlgHom.comp A.D.val).codRestrict _ fun a =>
    d'.le ⟨_, Pt.rot_mem (ground_comap j) (d.le ⟨a, a.2, rfl⟩), rfl⟩, fun Y Y' p φ f g x k t a b e => ?_⟩
  obtain ⟨t', a', b', r⟩ := k.pull t a b
  exact (congrArg θ' ((congrArg _ ((congrArg θ e).trans (h Y φ f g t a b))).trans r.symm)).trans (h' _ _ _ _ t' a' b')

theorem inter_mixed {n} {Y : Fin n → Curve E} (P : Product Y) {φ} {f g : Fin n → ∀ j, (Y j).Fn} (t : ∀ j, (Y j).Test (φ j))
    (a : ∀ i j, (Y j).Smooth (φ j) (f i j)) (b : ∀ i j, (Y j).Smooth (φ j) (g i j)) :
    P.inter φ (fun i => .mul (∑ j, f i j ∘ P.map j) (∑ j, g i j ∘ P.map j)) = A.mixed φ f g := by
  have e j := Hom.comap_eq (P.base j) (.ground E)
  have S {f : ∀ j, (Y j).Fn} (a : ∀ j, (Y j).Smooth (φ j) (f j)) :
      SmoothOn (P.Z.coords _) (∑ j, f j ∘ P.map j) (tsupport (∏ j, (φ j * (Y j).w) ∘ P.map j)) := by
    rw [P.map_eq, Finset.sum_fn]
    exact fun x m => .sum fun j _ => ((P.π j).pulls (e j)).smoothAt ((a j).weight _ ((P.isProduct.isTest e fun j => (t j).tests_mul_of_test.1).2 x m j))
  refine (polarise (P.Z.rules _).1 (P.map_eq ▸ Walls.Product.tests_prod_comp_projection P.isProduct e fun j => (t j).tests_mul_of_test) (fun i => S (a i)) fun i => S (b i)).trans
    (Finset.sum_congr rfl fun s _ => congrArg _ (.trans ?_ (A.moore P (f := fun i j => f i j + (s i : ℝ) • g i j) t fun i j x m =>
      (a i j x m).add (smoothAt_const.smul (b i j x m)))))
  simp only [Product.inter, Finset.smul_sum, ← Finset.sum_add_distrib]; rfl

end Forms

theorem theoremA : ThreefoldWayTheorem where
  exists_forms E _ := ⟨forms E⟩
  exists_product := nonempty_product
  unique := Forms.unique
  extension A A' j := (A.exists_induces A' j).nonempty
  ordinary {E} _ A := by
    refine le_antisymm (Submodule.span_le.2 ?_) ?_
    · rintro _ ⟨Y, φ, f, g, -, -, t, -, a, rfl⟩
      exact A.mem t (fun x m => (a x (t.2 m)).1.smoothAt) fun x m => (a x (t.2 m)).2.smoothAt
    obtain ⟨θ, d, h⟩ := (forms E).unique A
    let F : SeriesFamily (𝒪 E) Unit Empty := ⟨nofun, nofun⟩
    rw [← d, Subalgebra.map_toSubmodule, Submodule.map_le_iff_le_comap]
    refine algebra_le F.variety fun R ι _ _ Z c φ f g o n s => Submodule.subset_span ?_
    let Y := Curve.plain Z ((isRegion_affineAt (f := f)).inter (isRegion_affineAt (f := g))) c n
    have t : Y.Test φ := ⟨s.tests_cons_mul.1, fun x m => ⟨s.affine x m, fun q k => (s.forms q k x m).1, fun q k => (s.forms q k x m).2⟩⟩
    exact ⟨Y, φ, f, g, o, rfl, t, s.smooth, fun x m => m.1, (h Y φ f g t (fun x m => (s.affine x m).1.smoothAt)
      fun x m => (s.affine x m).2.smoothAt).symm.trans (congrArg (fun φ => θ (Z.Ω _ c φ f g)) (mul_one φ))⟩
  determine {E} _ A n Y P f g S := by
    let _ := borel (∀ j, (Y j).Z.space (.ground E))
    have : BorelSpace (∀ j, (Y j).Z.space (.ground E)) := ⟨rfl⟩
    intro U I
    have e j := Hom.comap_eq (P.base j) (.ground E)
    have p j : Pulls (P.map j) (P.Z.coords _) ((Y j).Z.coords _) := P.map_eq ▸ (P.π j).pulls (e j)
    have M : IsMeasureOn I U := by
      refine IsMeasureOn.map_proper (τ := fun x j => P.map j x) (L := fun Φ => P.Z.inter _ (Φ * fun x => ∏ j, (Y j).w (P.map j x)) _)
        (IsMeasureOn.mul_continuousOn (((P.Z.rules _).measure _).mono fun x m q k => ?_)
          (Brackets.continuousOn fun x m => .prod fun j _ => (p j).smoothAt ((Y j).smooth_weight _ (m j trivial)))) (P.map_eq ▸ P.isProduct.isProperMap e)
      simp only [Multiset.mem_add, Multiset.mem_sum, Multiset.mem_map, Finset.sum_fn] at k
      obtain ⟨i, -, rfl⟩ | ⟨j, -, q, k, rfl⟩ := k
      exacts [⟨.sum fun j _ => (p j).smoothAt ((S i j).1 _ (m j trivial)), .sum fun j _ => (p j).smoothAt ((S i j).2 _ (m j trivial))⟩,
        ((Y j).positive q k _ (m j trivial)).smoothAt.comap (p j)]
    have k (φ : ∀ j, (Y j).Fn) (t : ∀ j, (Y j).Test (φ j)) : I (fun x => ∏ j, φ j (x j)) = A.mixed φ f g := by
      rw [← A.inter_mixed P t (fun i j x m => (S i j).1 x ((t j).2 m)) fun i j x m => (S i j).2 x ((t j).2 m)]
      exact congrArg (P.Z.inter _ · _) (by ext; simp [Finset.prod_mul_distrib])
    refine ⟨M, fun L m => ⟨fun h φ t => (h _ ?_).trans (k φ t), fun h Φ t =>
      eq_of_products (fun j => (Y j).isRegion.isOpen) m M (fun φ t => (h φ t).trans (k φ t).symm) t.1 t.2⟩⟩
    exact (isTest_product fun j => (t j).1).imp id (·.trans (pi_mono fun j _ => (t j).2))
  support Z U Γ Δ Ω φ f g o h t a b z := (h.isAdditive b).parts_support (h.measure_green b) o
    (fun φ f k s => h.green ⟨k.1, s⟩ k fun x m => b x (s m)) ⟨t.1, t.2⟩ a fun x m n k => by
      have := mt (fun s => z x ⟨m, s⟩ n) k
      push Not at this
      refine this.imp fun V => .imp id fun h ψ t l => ?_
      have G x (m : x ∈ tsupport ψ) := b x (t.2 m)
      exact ⟨by simp [(h ψ g g ⟨t.1, subset_inter t.2 l⟩ G G).2], fun f F => (h ψ f g ⟨t.1, subset_inter t.2 l⟩ F G).1⟩
  exists_extends j Y := Y.exists_extends j
  induces A A' j := existsUnique_of_exists_of_unique (A.exists_induces A' j) fun _ _ h k => A.hom_ext A' fun Y φ f g x t a b e =>
    let ⟨Y', p, s⟩ := Y.exists_extends j; (h Y Y' p φ f g x s t a b e).trans (k Y Y' p φ f g x s t a b e).symm
  induces_id {E} _ A Y Y' p φ f g x k t a b e := by
    obtain ⟨θ, -, h⟩ := (forms E).unique A
    obtain ⟨t', a', b', r⟩ := k.pull t a b
    rw [show (ValuedFieldHom.id E).int = .id _ from rfl, Pt.rot_id] at r
    exact e.trans ((h _ _ _ _ t a b).symm.trans ((congrArg θ r.symm).trans (h _ _ _ _ t' a' b')))
  induces_comp {_ _ _} _ _ _ A _ A'' j j' θ θ' h k := by
    obtain ⟨ρ, l⟩ := A.exists_induces A'' (j'.comp j)
    refine A.hom_ext A'' (θ := ρ) (θ' := θ'.comp θ) (fun Y φ f g x t a b e => ?_) ▸ l
    obtain ⟨Y', p, s⟩ := Y.exists_extends j
    obtain ⟨Y'', p', s'⟩ := Y'.exists_extends j'
    obtain ⟨t', a', b', -⟩ := s.pull t a b
    exact (l _ _ _ _ _ _ x (s.trans s') t a b e).trans (k _ _ _ _ _ _ _ s' t' a' b' (h _ _ _ _ _ _ x s t a b e)).symm

end QuaternionForms.Threefold
