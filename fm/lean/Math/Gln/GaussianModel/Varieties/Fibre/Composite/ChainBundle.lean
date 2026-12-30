import Gln.GaussianModel.Varieties.Fibre.Composite.DirectImage
import Gln.GaussianModel.Varieties.WeilCohomology.MapsDefinedByForms
import Gln.GaussianModel.Varieties.WeilCohomology.IdealPowerPolynomial

noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace GaussianVarieties.Fibre.Generic
open RamanujanBound RamanujanBound.Variety Finset Contract Function GaussianCohomology GaussianFoundations.Laurent Jets
open Fintype (card)

variable {R α ι : Type} [OpField R] [Algebra Qbar R] [Fintype α] [Fintype ι] {S S' T : Blocks}

section
open CategoryTheory hiding Mod
variable {Y Y' : Variety Qbar} [e : Embedded Y S] [Embedded Y' S'] {s t : Set (ι → Y.A)}

theorem ordSpan_congr {σ : Type} (x : Y.System σ) (a : ∀ v ∈ s, ∃ g, ∀ i, v i ∈ Y.deg g) (b : ∀ v ∈ t, ∃ g, ∀ i, v i ∈ Y.deg g) (l : s ⊆ Submodule.span Y.A t) {c : ℕ}
    (h : ∀ j, ∀ v ∈ t, x.val j ^ c • v ∈ Submodule.span Y.A s) : ordSpan R s = ordSpan R t := by
  let O : Y.Mod := .pi fun _ : ι => Y.O
  have := O.homog_span (s := s) (a · · |>.imp fun _ => Mod.mem_pi.2); have := O.homog_span (s := t) (b · · |>.imp fun _ => Mod.mem_pi.2)
  rw [ordSpan, ordSpan, Weil.ordSub_eq R O, Weil.ordSub_eq R O]
  exact ClassSpace.ord_of_isoOn ⟨Submodule.inclusion (Submodule.span_le.2 l), id⟩ <| isoOn_iff.2 <| .intro (.of_injective (Submodule.inclusion_injective (Submodule.span_le.2 l))) <| Mod.surjOn_of_deg _ fun y _ _ v _ =>
    have ⟨j, o⟩ := x.exists_pow_notMem y; ⟨_, o c, ⟨_, (Submodule.span_le (p := .comap (.lsmul Y.A _ _) (.span Y.A s))).2 (h j) v.2⟩, rfl⟩

theorem pull_ordSpan (f : Map Y' Y) [f.Linear] (flat : f.FlatOn .univ) (a : ∀ v ∈ s, ∃ g, ∀ i, v i ∈ Y.deg g) :
    ClassSpace.pull f (ordSpan R s) = ordSpan R ((f.ring ∘ ·) '' s) := by
  classical
  let O : Y.Mod := .pi fun _ : ι => Y.O; let O' : Y'.Mod := .pi fun _ : ι => Y'.O
  have := O.homog_span (s := s) (a · · |>.imp fun _ => Mod.mem_pi.2)
  have := O'.homog_span (s := (f.ring ∘ ·) '' s) (Set.forall_mem_image.2 fun v m => ⟨_, Mod.mem_pi.2 fun i => f.map_mem ((a v m).choose_spec i)⟩)
  let μ := f.pullMap (O.incl (.span Y.A s)) ≫ (f.pullPi _).hom
  let θ : f.pull (O.sub (.span Y.A s)) ⟶ O' := ⟨f.pullStructureSheafIso.hom.hom.compLeft ι ∘ₗ μ.hom, fun m => Mod.mem_pi.2 fun p => f.pullStructureSheafIso.hom.map_mem (Mod.mem_pi.1 (μ.map_mem m) p)⟩
  have inj : Y'.InjOn .univ θ.hom := (InjOn.of_injective (f := f.pullStructureSheafIso.hom.hom.compLeft ι ∘ₗ (f.pullPi _).hom.hom)
    ((bijective_hom f.pullStructureSheafIso).1.comp_left.comp (bijective_hom (f.pullPi _)).1)).comp (flat (O.incl _) Subtype.val_injective)
  have k (m) : θ (f.toPull _ m) = f.ring ∘ m.1 := funext fun i => f.pullStructureSheafIso_toPull (m.1 i)
  clear_value θ
  have : θ.hom.range = .span Y'.A ((f.ring ∘ ·) '' s) := le_antisymm (by
      rw [LinearMap.range_eq_map, ← f.span_toPull, Submodule.map_span_le]
      exact Set.forall_mem_range.2 fun m => Set.mem_of_eq_of_mem (k m) ((Submodule.span_le (p := .comap (⟨⟨(f.ring ∘ ·), fun _ _ => funext fun _ => map_add ..⟩,
        fun _ _ => funext fun _ => map_mul ..⟩ : (ι → Y.A) →ₛₗ[f.ring] ι → Y'.A) (.span _ ((f.ring ∘ ·) '' s)))).2
          (fun v m => Submodule.subset_span (Set.mem_image_of_mem (f.ring ∘ ·) m)) m.2))
    (Submodule.span_le.2 (Set.image_subset_iff.2 fun v m => ⟨_, k ⟨v, Submodule.subset_span m⟩⟩))
  rw [ordSpan, ordSpan, Weil.ordSub_eq R O, Weil.ordSub_eq R O', ClassSpace.pull_ord_of_acyclic f .of_finite (flat.acyclic _)]
  exact ClassSpace.ord_of_isoOn ⟨θ.hom.codRestrict _ fun m => this.le ⟨m, rfl⟩, θ.map_mem⟩ <| isoOn_iff.2
    ⟨(Mod.injOn_iff _).2 fun x t m z => (Mod.injOn_iff θ).1 inj x t m congr($z.1), .of_surjective fun a => (this.ge a.2).imp fun _ => Subtype.ext⟩

theorem exists_axes (f : ∀ k, (S.factor k).Var) : ∃ j, ∀ u, (e.axes u).val j = ∏ k, (e.system k).val (f k) ^ u k :=
  (S.axis_surjective f).imp fun j o u => by simp [Embedded.axes, Blocks.axes, o, Embedded.system]

theorem axes_val (u j) : (e.axes u).val j = ∏ k, (e.system k).val (S.axis j k) ^ u k := by simp [Embedded.axes, Blocks.axes, Embedded.system]

theorem Retract.kept_eq [DecidableEq ι] {α κ : Type} [Fintype κ] {v c ρ} (_ : Retract ι Y v c ρ) {g : Matrix ι κ Y.A} {h : _ → Matrix κ ι Y.A} (z : ∀ j, ρ j * g = 0)
    (sum : ∀ j, ρ j = (e.axes v).val j ^ c • 1 - g * h j) : kept R α v c ρ = (times g).ker := by
  classical
  refine Submodule.ext fun x => (Submodule.mem_iInf _).trans ⟨fun k => funext₂ fun p a => (val_ext Y).2 fun l => ?_, fun (k : _ = _) j => ?_⟩
  · have : times (scalar ((e.axes v).val 0 ^ c)) (times g x) = times (ρ 0 * g) x := by rw [← times_times, show times (ρ 0) x = _ from k 0]; simp [times_times]
    refine (mul_cancel_right_mem_nonZeroDivisors (pow_mem (axes_val (Y := Y) v 0 ▸ prod_mem fun k _ => pow_mem (Weil.coord_regular e k _) _) c)).1 ?_
    rw [← val_mul, ← congrFun₂ (times_scalar _ (times g x)), this, z]; simp [times_apply]
  have : times (g * h j) x = 0 := by rw [← times_times, k, map_zero]
  exact funext₂ fun p a => by simpa [sum, times_apply, TensorProduct.tmul_sub, mul_sub] using congrFun₂ this p a

theorem defect_map {M N σ A B G H : Type} [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N] [CommRing A] [CommRing B] [AddCommGroup G] [AddCommGroup H] [LinearOrder σ]
    {s : G → Set A} {t : H → Set B} (P : GradedSubspaceAction s R M) (Q : GradedSubspaceAction t R N) (j : M →ₗ[R] N) (inj : Injective j) {x : σ → A} {y v w g h}
    (comm : ∀ p m, j (P.act (x p) m) = Q.act (y p) (j m)) (deg : ∀ U : Finset σ, (P.deg (g + ∑ p ∈ U, v p)).map j = Q.deg (h + ∑ p ∈ U, w p)) : P.defect x v g = Q.defect y w h := by
  have k (U : Submodule R _) : rlen R (U.map (j.compLeft (Finset σ))) = rlen R U := (realModuleDim_congr (Submodule.equivMapOfInjective (j.compLeft _) inj.comp_left U)).symm
  have : strand Q.deg w h = (strand P.deg v g).map (j.compLeft _) := by
    simp only [strand, ← deg]; exact SetLike.ext' (Set.piMap_image_univ_pi (fun _ => j) _).symm
  rw [GradedSubspaceAction.defect, GradedSubspaceAction.defect, this, ← Submodule.map_comp, ← show j.compLeft _ ∘ₗ _ = _ ∘ₗ j.compLeft _ from LinearMap.ext (Jets.kos_comp comm), Submodule.map_comp, k, k]

end

variable {A : Type} [CommRing A] [IsDomain A] [IsPrincipalIdealRing A] [Algebra A Qbar] {Z : Variety A} [e : Embedded Z T] [Base Z] {tw : ℕ → ℤ} {c d d' : ℕ}
  (X X' C : Variety Qbar) [Embedded X S] [Embedded X' S'] [e' : Embedded C T] (B : Chain Z 1 tw c)

variable {X X' C} in
theorem ends_deg (g) : (ends X X' C).deg g = degree₄ C 0 0 g := show (((g.1, 0), 0) + (0, 0, g.2) : (X.G × C.G) × C.G × X'.G) = ((_, _), _, _) by simp

variable {X X' C} in
theorem unit_join (u) : (ends X X' C).deg (Embedded.unit .prod u) + (mid X X' C).deg (Embedded.unit .prod (Sum.elim 1 1)) = Embedded.unit (X := four X X' C) inferInstance (join T u 1 1) :=
  have (a : X.G) (b c : C.G) (d : X'.G) : ((a, 0), 0) + (0, 0, d) + (((0, b), 0) + (0, c, 0)) = ((a, b), c, d) := by simp
  this ..

omit [Embedded X S] [Embedded X' S'] e' in
variable {X X'} in
theorem flat_prodMap {Y Y' : Variety Qbar} {f : Map Y X} {g : Map Y' X'} [f.Linear] [g.Linear] (a : f.ring.Flat) (b : g.ring.Flat) : (f.prodMap g).ring.Flat := by
  convert! RingHom.Flat.tensorProductMap (f := f.alg) (g := g.alg) a b
  exact RingHom.ext fun z => TensorProduct.inductionOn z (prodMap_tmul _ _) fun _ _ a b => by rw [map_add, map_add, a, b]

theorem split_axes (j) : ∃ p q, ∀ u, (Embedded.axes (X := four X X' C) inferInstance (join T u 1 1)).val j =
    (ends X X' C).ring ((Embedded.axes (X := X.prod X') .prod u).val p) * (mid X X' C).ring ((Embedded.axes (X := C.prod C) .prod (Sum.elim 1 1)).val q) := by
  obtain ⟨p, a⟩ := exists_axes (S := S.prod S') (Y := X.prod X') (Sum.rec ((Four S S' T).axis j <| .inl <| .inl ·) ((Four S S' T).axis j <| .inr <| .inr ·))
  obtain ⟨q, b⟩ := exists_axes (S := T.prod T) (Y := C.prod C) (Sum.rec ((Four S S' T).axis j <| .inl <| .inr ·) ((Four S S' T).axis j <| .inr <| .inl ·))
  have l {X Y : Variety Qbar} {S T} [e : Embedded X S] [e' : Embedded Y T] (i j) : ((Embedded.prod (e := e) (e' := e')).system (.inl i)).val j = (X.fst Y).ring ((e.system i).val j) :=
    MvPolynomial.aeval_X ..
  have r {X Y : Variety Qbar} {S T} [e : Embedded X S] [e' : Embedded Y T] (i j) : ((Embedded.prod (e := e) (e' := e')).system (.inr i)).val j = (X.snd Y).ring ((e'.system i).val j) :=
    MvPolynomial.aeval_X ..
  refine ⟨p, q, fun u => ?_⟩
  rw [a, b, axes_val]; erw [Fintype.prod_sum_type, Fintype.prod_sum_type, Fintype.prod_sum_type, Fintype.prod_sum_type, Fintype.prod_sum_type]
  simp only [inferInstance, l, r, map_mul, map_prod, map_pow, Map.prodMap, pair_fst, pair_snd]
  exact (congrArg (_ * ·) (mul_comm ..)).trans (mul_mul_mul_comm ..)

variable (R) in
def chainClass : ClassSpace (C.prod C) R := ordSpan R (.range ((B.d 1).map (change₂ Z C).ring))

variable (R) in
structure Represents (v : (Four S S' T).ι → ℕ) (ρ : _ → Matrix (B.V 1) (B.V 1) (four X X' C).A) : Prop where
  retract : Retract _ _ v c ρ
  kept (α : Type) : kept R α v c ρ = (times (onFour X X' C (B.d 0))).ker
  ord : ordSpan R (.range (stack ρ)) = ClassSpace.pull (mid X X' C) (chainClass R C B)

set_option maxHeartbeats 600000 in
variable (R) in
theorem exists_represents (u) : ∃ ρ, Represents R X X' C B (join T u 1 1) ρ := by
  choose p q ax using split_axes X X' C
  choose h h' _ deg eq using (B.splits 0).out
  let π := (mid X X' C).ring.comp (change₂ Z C).ring
  let x := Embedded.axes (X := four X X' C) inferInstance (join T u 1 1)
  let y (j) := (ends X X' C).ring ((Embedded.axes (X := X.prod X') .prod u).val (p j)) ^ c
  let f := onFour X X' C (B.d 1); let g := onFour X X' C (B.d 0)
  let ρ (j) := (y j • (h' (q j)).map π) * f
  have z : f * g = 0 := Matrix.map_mul.symm.trans (by rw [(B.splits 0).zero, Matrix.map_zero _ (map_zero _)])
  have sum (j) : ρ j = x.val j ^ c • 1 - g * (y j • (h (q j)).map π) := by
    have := congr(y j • Matrix.map $(eq (q j)) π)
    rw [Matrix.map_add _ (map_add π), Matrix.map_mul, Matrix.map_mul, smul_add, Scale.pow, Matrix.diagonal_map (map_zero _), ← Matrix.smul_one_eq_diagonal, smul_smul] at this
    rw [eq_sub_iff_add_eq', Matrix.mul_smul, ax, mul_pow, ← Embedded.change_axes (X := Z.prod Z) .prod]
    exact (congrArg _ (Matrix.smul_mul ..)).trans (this.trans (by rw [map_pow]; rfl))
  have fix (j) : f * ρ j = x.val j ^ c • f := by rw [sum, Matrix.mul_sub, ← Matrix.mul_assoc, z, Matrix.zero_mul, sub_zero, Matrix.mul_smul, Matrix.mul_one]
  have r : Retract _ _ (join T u 1 1) c ρ := ⟨fun j a b => by
      simp only [ρ, f, onFour, Matrix.smul_mul]; rw [← Matrix.map_mul]
      refine Variety.mul_mem _ (Variety.pow_mem _ ((ends ..).map_mem (System.mem ..)) c) ((mid ..).map_mem ((change₂ Z C).map_mem (((deg _).mul
        ((B.splits 0).left.cast (a' := tw (0 + 2) + c) (b' := tw (0 + 1) + c))) a b))) ?_
      rw [add_sub_cancel_left, natCast_zsmul, map_nsmul, map_nsmul, ← smul_add]
      erw [Embedded.change_unit]
      exact congrArg _ (unit_join u),
    fun i j => by rw [Matrix.mul_assoc, fix, Matrix.mul_smul]⟩
  have hom : ∀ v ∈ Set.range ((B.d 1).map (change₂ Z C).ring), ∃ g, ∀ i, v i ∈ (C.prod C).deg g :=
    Set.forall_mem_range.2 fun a => ⟨_, fun b => (change₂ Z C).map_mem ((B.splits 0).left a b)⟩
  refine ⟨ρ, r, fun α => r.kept_eq (fun j => by rw [Matrix.mul_assoc, z, Matrix.mul_zero]) sum, ?_⟩
  rw [chainClass, pull_ordSpan _ (Map.flatOn_of_ring (flat_prodMap (flat_snd ..) (flat_fst ..))) hom]
  refine ordSpan_congr (c := c) x (Set.forall_mem_range.2 fun _ => ⟨_, r.mem _ _⟩) (Set.forall_mem_image.2 fun v m => ⟨_, fun i => (mid ..).map_mem ((hom v m).choose_spec i)⟩)
    (Set.range_subset_iff.2 fun a => Set.mem_of_eq_of_mem (Matrix.vecMul_eq_sum _ f) (sum_mem fun b _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨_, ⟨b, rfl⟩, rfl⟩))) ?_
  rintro j _ ⟨_, ⟨a, rfl⟩, rfl⟩
  exact Set.mem_of_eq_of_mem ((congrFun (fix j) a).symm.trans (Matrix.vecMul_eq_sum _ (ρ j))) (sum_mem fun b _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨(j, b), rfl⟩))

variable {X X' C B} {s : Row R (α × B.Middle d d') (S.prod S')}

omit [Fintype α] in
theorem spread_injective : Injective (spread (R := R) (α := α) (d := d) (d' := d') X X' C B) := fun s t h => funext fun r => (val_ext (X.prod X')).2 fun l => by
  simpa only [val_spread, middle_glue] using congr(middle (covector C r.2.2) (val (four X X' C) l ($h r.2.1 r.1)))

omit [Fintype α] in
theorem spread_mul (y) : spread X X' C B (s · * 1 ⊗ₜ Class.toRing (X.prod X') y) = fun v a => spread X X' C B s v a * 1 ⊗ₜ Class.toRing _ ((ends X X' C).ring y) :=
  funext₂ fun v a => (val_ext (four X X' C)).2 fun l => by
    rw [val_mul, val_spread, val_spread, glue, glue, sum_mul]; exact sum_congr rfl fun _ _ => by rw [val_mul, map_mul, mul_right_comm]

theorem degree_join (g) : Embedded.degree (X := four X X' C) (join T g d d') = degree₄ C d d' (Embedded.degree (X := X.prod X') g) :=
  have (d : ℕ) : e'.degree (fun _ => d) = d • e'.unit 1 := .trans (congrArg _ (funext (by simp))) (map_nsmul ..)
  Prod.ext (Prod.ext rfl (this d)) (Prod.ext (this d') rfl)

omit [Fintype α] in
theorem exists_spread {x : B.V 1 → Row R α _} {g} (h : ∀ v a l, val (four X X' C) l (x v a) ∈ (four X X' C).deg (degree₄ C d d' g)) :
    letI s (r : α × B.Middle d d') := withCoefs R (middle (X := X) (X' := X') (covector C r.2.2)) (x r.2.1 r.1)
    (∀ r l, val (X.prod X') l (s r) ∈ (X.prod X').deg g) ∧ spread X X' C B s = x := by
  choose f m k using fun v a l => exists_glue (Z := Z) (h v a l)
  have (v : B.V 1) (a l p) : val (X.prod X') l (withCoefs R (middle (X := X) (X' := X') (covector C p)) (x v a)) = f v a l p := by
    simpa only [← Algebra.TensorProduct.one_def, mul_one, ← k, middle_glue] using val_over (middle (X := X) (X' := X') (covector C p)) l (x v a) 1
  exact ⟨fun _ _ => Set.mem_of_eq_of_mem (this ..) (m _ _ _ _), funext₂ fun v a => (val_ext (four X X' C)).2 fun l =>
    (val_spread ..).trans ((congrArg _ (funext (this v a l))).trans (k v a l))⟩

variable {F : Type} [Ring F] [Algebra Qbar F] {V : Problem (Four S S' T) F α} {W : Problem (S.prod S') F (α × B.Middle d d')} {θ : F →ₗ[Qbar] R}

theorem Through.map_sol (h : Through R X X' C B V W) (one : θ 1 = 1) {u} (pos : ∀ k, 0 < u k) (g) :
    ((W.map θ).sol u g).map (spread X X' C B) = all _ ((V.map θ).sol (join T u 1 1) (join T g d d')) ⊓ (times (onFour X X' C (B.d 0))).ker := by
  have iff (s) := (h θ one u s pos).trans (and_congr_right' (satisfiesEquations_iff (X := X) (X' := X') (C := C)))
  have four (x) := mem_sol_iff (four X X' C) (θ := θ) (u := join T u 1 1) (W := V) (g := join T g d d') (s := x)
  rw [degree_join] at four
  refine le_antisymm (Submodule.map_le_iff_le_comap.2 fun s m => ?_) fun x m => ?_
  · obtain ⟨a, b⟩ := (mem_sol_iff (X.prod X')).1 m
    exact ⟨fun v _ => (four _).2 ⟨fun p l => Set.mem_of_eq_of_mem (val_spread l v p) (glue_mem fun _ => a _ _), ((iff s).1 b).1 v⟩, ((iff s).1 b).2⟩
  have k (v) := (four _).1 (m.1 v trivial)
  obtain ⟨s, a, rfl⟩ : ∃ s : Row R (α × B.Middle d d') _, (∀ r l, val (X.prod X') l (s r) ∈ (X.prod X').deg (Embedded.degree g)) ∧ spread X X' C B s = x := ⟨_, exists_spread (k · |>.1)⟩
  exact ⟨s, (mem_sol_iff (X.prod X')).2 ⟨a, (iff s).2 ⟨(k · |>.2), m.2⟩⟩, rfl⟩

set_option maxHeartbeats 800000 in
variable (R X X' C B) in
theorem exists_defect_through : ∃ N : ℕ, ∃ K ≥ (0 : ℝ), ∀ {α : Type} [Fintype α] {d d' V} {W : Problem _ F (α × B.Middle d d')} {θ : F →ₗ[Qbar] R} {u v : _ → ℕ} {g : _ → ℤ} {ε},
    Through R X X' C B V W → θ 1 = 1 → (∀ k, 0 < u k) →
    (∀ δ : _ → ℤ, (∀ k, |δ k| ≤ N) → defectFor (join T v 1 1) (V.map θ) (join T u 1 1) (join T g d d' + δ * intCastVector₂ (join T v 1 1)) ≤ ε) → defectFor v (W.map θ) u g ≤ K * ε := by
  let w := (Four S S' T).width; let n := (S.prod S').width
  refine ⟨n + 1 + (w + 1) + (w + 2) * (c + 2), loss (Fin (w + 1)) 1 * 2 ^ (n + 1) * loss (Fin (w + 1)) (c + 1) * 2 ^ (w + 1) * (w + 2) * card (B.V 1),
    by have := @loss_pos (Fin (w + 1)) _ 1; have := @loss_pos (Fin (w + 1)) _ (c + 1); positivity, fun {α _ d d' V W θ u v g ε} h one pos small => ?_⟩
  obtain ⟨ρ, r⟩ := exists_represents R X X' C B v
  let P := r.retract.inside (V.map θ) (join T u 1 1)
  let z (p) := Class.toRing _ ((ends X X' C).ring ((Embedded.axes (X := X.prod X') .prod v).val p))
  have raise {y g h} (m : y ∈ (four X X' C).deg h) (k : h = Embedded.degree g) : P.Raises g (Class.toRing _ y) := P.raises ((Class.map_toRing g).le ⟨y, k ▸ m, rfl⟩)
  refine le_of_eq_of_le ?_ ((P.defect_le (c := 1) (g := join T g d d') (u := intCastVector₂ (join T v 1 1)) (z := z) (w := fun _ => join T (intCastVector₂ v) 0 0)
    (fun j => P.raises ((((Four S S' T).embedded Qbar).axes _).mem j)) (fun p => raise ((ends ..).map_mem (System.mem ..)) ?_) (fun j => ?_)
    fun U q l => r.retract.defect_le fun q' l' => le_of_eq_of_le (congrArg _ ?_) (small (fun k => join T (fun _ => (#U : ℤ)) 0 0 k + q + q') ?_)).trans_eq
      (by simp only [Fintype.card_fin]; ring))
  · refine defect_map _ P (spread X X' C B) spread_injective (fun p s => ?_) fun U => ?_
    · exact .trans (congrArg (fun y => spread X X' C B (s · * 1 ⊗ₜ y)) (Class.toRing_reduce (X := X.prod X') _).symm)
        (spread_mul (s := s) ((Embedded.axes (X := X.prod X') .prod v).val p))
    rw [show (Transfer.solutionGradedModule _ u).deg _ = Problem.sol .. from rfl, h.map_sol one pos, ← r.kept]
    exact congrArg P.deg (by ext ((k | k) | k | k) <;> simp)
  · exact (ends_deg _).trans (degree_join (d := 0) (d' := 0) (intCastVector₂ v)).symm
  · obtain ⟨p, q, k⟩ := split_axes X X' C j
    refine ⟨p, _, raise ((mid X X' C).map_mem ((Embedded.axes (X := C.prod C) .prod (Sum.elim 1 1)).mem q)) ?_, by rw [pow_one, ← map_mul, ← k]; exact (Class.toRing_reduce _).symm⟩
    rw [one_smul, map_sub, eq_sub_iff_add_eq']
    exact (congrArg (· + _) ((degree_join (d := 0) (d' := 0) (intCastVector₂ v)).trans (ends_deg _).symm)).trans (unit_join v)
  · ext ((k | k) | k | k) <;> simp [intCastVector₂] <;> ring
  have := U.card_le_univ; rw [Fintype.card_fin] at this l; rw [abs_le] at l'
  rintro ((k | k) | k | k) <;> simp only [abs_le, Sum.elim_inl, Sum.elim_inr, n, w] <;> push_cast <;> omega

end GaussianVarieties.Fibre.Generic
