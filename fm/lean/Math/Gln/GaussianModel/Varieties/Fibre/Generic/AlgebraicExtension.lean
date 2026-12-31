import Gln.GaussianModel.Varieties.Fibre.Generic.SubbundleSolutions
import Gln.GaussianModel.Varieties.Fibre.FormalJets.Main
import Gln.GaussianModel.Varieties.Jets.DiagonalClass
import Gln.GaussianModel.Cohomology.Classes.LineBundles.Product

noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace GaussianVarieties.Fibre.Generic
open GaussianCohomology GaussianFoundations.Laurent RamanujanBound RamanujanBound.Variety TensorProduct Function Jets Module
open CategoryTheory hiding Mod

variable {A R ι : Type} [CommRing A] [Algebra A Qbar] [OpField R] [Algebra Qbar R] {S : Blocks} {X : Variety A} {Y : Variety Qbar} [e : Embedded X S] [e' : Embedded Y S]

theorem bijective_hom {M N : Y.Mod} (i : M ≅ N) : Bijective i.hom.hom := bijective_iff_has_inverse.2 ⟨i.inv.hom, fun m => congr($i.hom_inv_id m), fun m => congr($i.inv_hom_id m)⟩

variable (X Y) in
theorem exists_barEquiv : ∃ i : Qbar ⊗[A] X.A ≃ₐ[Qbar] Y.A, (∀ f, i (e.bar f) = e'.reduce f) ∧ ∀ c a, i (c ⊗ₜ a) = c • (e.change e').ring a := by
  let := Algebra.compHom Y.A (algebraMap A Qbar); have : IsScalarTower A Qbar Y.A := .of_algebraMap_eq' rfl
  let f := Algebra.TensorProduct.productLeftAlgHom (Algebra.ofId Qbar Y.A) (⟨(e.change e').ring, Map.Linear.commutes⟩ : X.A →ₐ[A] Y.A)
  have b (p : S.Poly A) : e.bar (p.map (algebraMap A Qbar)) = 1 ⊗ₜ e.reduce p := AlgHom.congr_fun (φ₁ := (e.bar.restrictScalars A).comp (MvPolynomial.mapAlgHom (Algebra.ofId A Qbar)))
    (φ₂ := Algebra.TensorProduct.includeRight.comp e.reduce) (by ext; simp [Embedded.bar]) p
  let g := e'.desc e.bar (Blocks.map_ideal (A := A) (k := Qbar) (S := S) ▸ Ideal.map_le_iff_le_comap.2 fun p m => by simp [b, e.reduce_eq_zero.2 m])
  have k : f.comp e.bar = e'.reduce := by ext; simp [f, Embedded.bar]
  exact ⟨.ofAlgHom f g (AlgHom.ext (e'.surjective.forall.2 fun p => by simpa [g] using congr($k p)))
    (Algebra.TensorProduct.ext_ring (AlgHom.ext (e.surjective.forall.2 (by simp [f, g, b])))), AlgHom.congr_fun k, fun _ _ => (Algebra.smul_def ..).symm⟩

variable (Y) in
theorem bijective_scalars (M : X.Mod) : Bijective ((e.change e').scalars ((e.change e').toPull M)) := by
  let := Algebra.compHom Y.A (algebraMap A Qbar); have : IsScalarTower A Qbar Y.A := .of_algebraMap_eq' rfl
  let := (e.change e').ring.toAlgebra; have : IsScalarTower A X.A Y.A := .of_algebraMap_eq fun c => (Map.Linear.commutes (f := e.change e') c).symm
  obtain ⟨i, -, h⟩ := exists_barEquiv X Y
  have : Algebra.IsPushout A Qbar X.A Y.A := ⟨.of_equiv i.toLinearEquiv fun a => (h 1 a).trans (one_smul ..)⟩
  convert! (Algebra.IsPushout.cancelBaseChange A Qbar X.A Y.A M).symm.bijective using 1
  exact funext fun x => x.inductionOn (fun c m => .trans (by
    rw [Map.scalars_tmul, ← algebraMap_smul Y.A]; exact (tmul_eq_smul_one_tmul ..).symm) (Algebra.IsPushout.cancelBaseChange_symm_tmul ..).symm) fun _ _ a b => by
      rw [map_add, map_add, a, b]

variable (Y) in
def extension (M : X.Mod) : (e.change e').Extends M ((e.change e').pull M) := ⟨(e.change e').toPull M, fun _ _ => (e.change e').toPull_mem, bijective_scalars Y M,
  le_trans (by rw [e.irr_eq, e'.irr_eq, ← Ideal.mapHom_apply, map_prod]; simp [Ideal.map_span, ← Set.range_comp, comp_def]) Ideal.le_radical,
  e.degree.surjective.forall₂.2 (by simp)⟩

variable [Flat A Qbar]

variable (Y) in
theorem injective_pull {M N : X.Mod} {u : M ⟶ N} (h : Injective u.hom) : Injective ((e.change e').pullMap u).hom := by
  refine .of_comp_right ?_ (bijective_scalars Y M).2
  convert (bijective_scalars Y N).1.comp (Flat.lTensor_preserves_injective_linearMap (M := Qbar) (u.hom.restrictScalars A) h) using 1
  exact funext fun x => x.inductionOn (fun c m => (LinearMap.map_smul_of_tower ((e.change e').pullMap u).hom c ((e.change e').toPull M m)).trans rfl)
    (by simp +contextual)

variable (R Y) in
abbrev lift (M : X.Mod) : ClassSpace Y R := ClassSpace.ord R ((e.change e').pull M)

variable {E F G M : X.Mod}

theorem lift_add {i : E ⟶ F} {π : F ⟶ G} (z : ∀ m, π (i m) = 0) (h : X.ShortExact i.hom π.hom) (c : X.Coherent F) : lift R Y F = lift R Y E + lift R Y G :=
  have flat : (e.change e').FlatOn .univ := fun _ _ _ h => .of_injective (injective_pull Y h)
  ord_short (.of_on (f := (e.change e').pullMap i) (g := (e.change e').pullMap π)
    (flat.injOn (Set.mapsTo_univ ..) ((Mod.injOn_iff i).2 fun x _ m k => have ⟨s, a, b⟩ := x.exists_form; have ⟨r, k⟩ := h.inj m k _ a; ⟨s ^ r, x.ideal.primeCompl.pow_mem b r, k⟩))
    (flat.exactOn (Set.mapsTo_univ ..) ((exactOn_iff z).2 fun x _ m k => have ⟨s, a, b⟩ := x.exists_form; have ⟨r, k⟩ := h.exact m k _ a; ⟨_, x.ideal.primeCompl.pow_mem b r, k⟩))
    (((Mod.surjOn_iff (S := .univ) π).2 fun x _ m => have ⟨s, a, b⟩ := x.exists_form; have ⟨r, k⟩ := h.surj m _ a; ⟨s ^ r, x.ideal.primeCompl.pow_mem b r, k⟩).pull _)) (c.pull _)

theorem lift_twist (g) : lift R Y (M.twist g) = ClassSpace.twist ((e.change e').deg g) (lift R Y M) := (ClassSpace.ord_congr (Map.pullTwist ..)).trans (ClassSpace.twist_ord ..).symm
theorem lift_O : lift R Y X.O = 1 := ClassSpace.ord_congr (Map.pullStructureSheafIso _)

theorem chi_lift [Nontrivial A] [Module.Finite X.A M] {g} (h : M.Good g) [Module.Free A (M.deg g)] : ClassSpace.chi (ClassSpace.twist ((e.change e').deg g) (lift R Y M)) = finrank A (M.deg g) := by
  rw [ClassSpace.twist_ord, ClassSpace.chi_ord .of_finite, Mod.euler_twist, zero_add, ((extension Y M).good h).euler, ← ((extension Y M).part g).finrank_eq, finrank_baseChange]; rfl

theorem range_pull_incl {B C : Type} [CommRing B] [CommRing C] {X : Variety B} {Y : Variety C} (f : Map Y X) (I : Ideal X.A) [X.Homog I] :
    (f.pullMap (X.O.incl I) ≫ f.pullStructureSheafIso.hom).hom.range = I.map f.ring := by
  rw [LinearMap.range_eq_map, ← f.span_toPull, Submodule.map_span, ← Set.range_comp, Ideal.map, Set.image_eq_range]
  exact congrArg (fun g => Submodule.span Y.A (Set.range g)) (funext fun m => f.pullStructureSheafIso_toPull m.1)

theorem exists_pull_ideal (I : Ideal X.A) [X.Homog I] (J : Ideal Y.A) [Y.Homog J] (h : I.map (e.change e').ring = J) :
    ∃ u : (e.change e').pull (X.O.sub I) ⟶ Y.O.sub J, Bijective u.hom := by
  let u := (e.change e').pullMap (X.O.incl I) ≫ (e.change e').pullStructureSheafIso.hom
  have : u.hom.range = J := (range_pull_incl ..).trans h
  exact ⟨⟨u.hom.codRestrict J fun m => this.le ⟨m, rfl⟩, u.map_mem⟩,
    .of_comp (f := Subtype.val) ((bijective_hom (e.change e').pullStructureSheafIso).1.comp (injective_pull Y Subtype.val_injective)), fun a => (this.ge a.2).imp fun _ => Subtype.ext⟩

omit [Flat A Qbar] in
theorem lift_self (I : Ideal Y.A) [Y.Homog I] : lift R Y (Y.O.sub I) = .ord R (Y.O.sub I) :=
  have : (e'.change e').ring = .id _ := RingHom.ext (e'.surjective.forall.2 (by simp [MvPolynomial.map_id]))
  have ⟨u, b⟩ := exists_pull_ideal (e := e') I I (this ▸ I.map_id); ClassSpace.ord_of_isoOn u (.of_bijective b)

theorem lift_layer (s) : lift R Y (e.layer s) = ClassSpace.ord R (e'.layer s) := by
  let χ := Embedded.change (X := X.prod X) (Y := Y.prod Y) inferInstance inferInstance
  have sys {A : Type} [CommRing A] (X : Variety A) [e : Embedded X S] (i j) : ((Embedded.prod (e := e) (e' := e)).system (.inl i)).val j = (X.fst X).ring ((e.system i).val j) ∧
      ((Embedded.prod (e := e) (e' := e)).system (.inr i)).val j = (X.snd X).ring ((e.system i).val j) := ⟨MvPolynomial.aeval_X .., MvPolynomial.aeval_X ..⟩
  have l (i j) : χ.ring ((X.fst X).ring ((e.system i).val j)) = (Y.fst Y).ring ((e'.system i).val j) := by rw [← (sys ..).1, ← (sys ..).1, Embedded.change_system]
  have r (i j) : χ.ring ((X.snd X).ring ((e.system i).val j)) = (Y.snd Y).ring ((e'.system i).val j) := by rw [← (sys ..).2, ← (sys ..).2, Embedded.change_system]
  obtain ⟨u, b⟩ := exists_pull_ideal (e.power s) (e'.power s) (by
    rw [Embedded.power, ← Ideal.mapHom_apply, map_prod]
    simp only [Ideal.mapHom_apply, Ideal.map_pow, Embedded.power, Embedded.diag, Ideal.map_span, ← Set.range_comp, comp_def, Embedded.minor, map_sub, map_mul, ← l, ← r, χ])
  have : χ.comp (diagonal Y) = (diagonal X).comp (e.change e') := by
    refine Map.ext ((RingHom.cancel_right (f := (Embedded.reduce (X := X.prod X)).toRingHom) (Embedded.surjective _)).1 (MvPolynomial.ringHom_ext (fun c => ?_) ?_))
      (AddMonoidHom.ext ((Embedded.degree (X := X.prod X)).surjective.forall.2 fun g => ?_))
    · change (diagonal Y).ring (χ.ring (Embedded.reduce (algebraMap A _ c))) = (e.change e').ring ((diagonal X).ring (Embedded.reduce (algebraMap A _ c)))
      simp only [AlgHom.commutes, Map.Linear.commutes]; rfl
    · intro ⟨i, j⟩
      change (diagonal Y).ring (χ.ring ((Embedded.system _ i).val j)) = (e.change e').ring ((diagonal X).ring ((Embedded.system _ i).val j))
      cases i <;> simp only [sys, l, r, pair_fst, pair_snd] <;> exact (e.change_system ..).symm
    · exact (congrArg (diagonal Y).deg (Embedded.change_degree ..)).trans ((map_add (e.change e').deg ..).trans congr($(e.change_degree ..) + $(e.change_degree ..))).symm
  exact (ClassSpace.ord_congr (((diagonal X).pullComp _ (e.change e')).symm ≪≫ χ.pullComp _ (diagonal Y) this)).trans
    (ClassSpace.ord_of_isoOn ((diagonal Y).pullMap u) ((IsoOn.of_bijective (S := .univ) b).pull _))

variable [IsDomain A] [IsPrincipalIdealRing A] [Base X] {u : S.ι → ℕ} {a b c : ℕ}

theorem _root_.GaussianVarieties.Fibre.Roomy.lift_jet (h : Roomy X a) (p : ∀ i, 0 < u i) (l : a ≤ b) (n : Nice M) :
    lift R Y ((jetOf X u a b).obj M) = ClassSpace.twist ((a + b) • e'.unit u) (lift R Y M * ClassSpace.ord R (layers Y u)) := by
  have := n.finite
  rw [layers, ord_pi, Finset.sum_coe_sort _ fun s => ClassSpace.ord R (e'.layer s), Finset.mul_sum, map_sum]
  refine (h.filtration p l n (fun F x => X.Coherent F ∧ lift R Y F = x) _ (fun F z => ⟨z.coherent, (ClassSpace.isAdditive_ord R).null (z.pull _)⟩)
    (fun F G f x i => and_congr ⟨Mod.coherent_of_surjOn f i.surj, Mod.coherent_of_injOn f i.inj⟩
      (ClassSpace.ord_of_isoOn ((e.change e').pullMap f) (i.pull _)).congr_left)
    (fun F G H i π x y z s a b => have c := s.coherent₂ a.1 b.1; ⟨c, a.2 ▸ b.2 ▸ lift_add z s c⟩) fun s => ⟨.of_finite, ?_⟩).2
  rw [lift_twist, map_nsmul, e.change_unit, ← lift_layer (X := X), ClassSpace.ord_mul_bundle .of_finite ((bundleOfRank_layer X s).1.pull _), lift, ClassSpace.ord_congr (Map.pullTensor ..)]

variable [Fintype ι] {E : Set (ι → X.A)} {ν : M ⟶ .pi fun _ : ι => X.O.twist (a • e.unit u)}

variable (Y u E b) in
def sections : Set (ι → Y.A) := ((e.change e').ring ∘ ·) '' {f ∈ E | ∀ i, f i ∈ X.deg ((b : ℤ) • e.unit u)}

omit [Flat A Qbar] [IsDomain A] [IsPrincipalIdealRing A] [Base X] [Fintype ι] in
theorem sections_mem {v} (h : v ∈ sections Y u b E) (i) : v i ∈ Y.deg (b • e'.unit u) := by
  obtain ⟨f, m, rfl⟩ := h; simpa using (e.change e').map_mem (m.2 i)

variable (Y) in
theorem _root_.GaussianVarieties.Fibre.Models.exists_extend (h : Models u a E ν) : ∃ μ : (e.change e').pull M ⟶ (Mod.pi fun _ : ι => Y.O).twist (a • e'.unit u), Injective μ.hom ∧
    ∀ b : ℕ, (((e.change e').pull M).deg (b • e'.unit u)).map (μ.hom.restrictScalars Qbar) = .span Qbar (sections Y u (b + a) E) := by
  classical
  let χ := e.change e'
  let i := χ.pullTwist X.O (a • e.unit u) ≪≫ (Mod.twistFunctor _).mapIso χ.pullStructureSheafIso
  let μ := χ.pullMap ν ≫ (χ.pullPi _).hom
  rw [show a • e'.unit u = χ.deg (a • e.unit u) by simp [χ]]
  let θ : χ.pull M ⟶ (Mod.pi fun _ : ι => Y.O).twist (χ.deg (a • e.unit u)) := ⟨i.hom.hom.compLeft ι ∘ₗ μ.hom, fun m => Mod.mem_pi.2 fun p => i.hom.map_mem (Mod.mem_pi.1 (μ.map_mem m) p)⟩
  have k (m) : θ (χ.toPull M m) = χ.ring ∘ ν m := funext fun i => χ.pullStructureSheafIso_toPull (ν m i)
  have inj : Injective θ.hom := (bijective_hom i).1.comp_left.comp ((bijective_hom (χ.pullPi _)).1.comp (injective_pull Y h.inj))
  clear_value θ
  refine ⟨θ, inj, fun b => ?_⟩
  rw [sections, h.image, ← e.change_unit e', ← map_nsmul]
  refine le_antisymm (Submodule.map_le_iff_le_comap.2 fun m o => ?_) (Submodule.span_le.2 fun _ ⟨_, ⟨m, o, p⟩, q⟩ => ⟨_, χ.toPull_mem o, q ▸ p ▸ k m⟩)
  suffices ∀ m : (χ.pull M).deg (χ.deg (b • e.unit u)), θ m ∈ Submodule.span Qbar ((χ.ring ∘ ·) '' (ν.hom '' M.deg (b • e.unit u))) from this ⟨m, o⟩
  refine ((extension Y M).part _).surjective.forall.2 fun x => x.inductionOn (fun c m => ?_) fun _ _ a b => by rw [map_add, Submodule.coe_add, map_add]; exact add_mem a b
  exact Set.mem_of_eq_of_mem (LinearMap.map_smul_of_tower θ.hom c (χ.toPull M m)) (Submodule.smul_mem _ c (Submodule.subset_span ⟨_, ⟨m, m.2, rfl⟩, (k m).symm⟩))

theorem _root_.GaussianVarieties.Fibre.Models.saturated (h : Models u a E ν) (good : e.GoodFrom X.O (a • e.unit u)) (l : a ≤ b) (l' : a ≤ c) {v : ι → Y.A} (m : ∀ i, v i ∈ Y.deg (b • e'.unit u))
    {w} (sat : ∀ j, ∃ n : ℕ, (e'.axes w).val j ^ n • v ∈ Submodule.span Y.A (sections Y u c E)) : v ∈ Submodule.span Qbar (sections Y u b E) := by
  obtain ⟨μ, inj, k⟩ := h.exists_extend Y
  obtain ⟨⟨b, rfl⟩, c, rfl⟩ := And.intro (Nat.exists_eq_add_of_le' l) (Nat.exists_eq_add_of_le' l')
  have le : Submodule.span Y.A (sections Y u (c + a) E) ≤ μ.hom.range := Submodule.span_le.2 fun v m => ((k c).ge (Submodule.subset_span m)).imp fun _ => And.right
  refine (k b).le (Mod.Good.exact' (f := μ) (g := Mod.toQuot _ μ.hom.range) (.of_exact inj (LinearMap.exact_map_mkQ_range _) (Submodule.mkQ_surjective _)) ?_
    (Mod.good_twist.2 (Mod.good_pi.2 fun _ => ?_)) (Mod.mem_pi.2 (add_smul b a (e'.unit u) ▸ m)) fun x i => ?_)
  · simpa [-nsmul_eq_mul, Class.unit_nsmul] using (extension Y M).good (h.nice.good (b • u))
  · simpa [-nsmul_eq_mul, Class.unit_nsmul, add_comm] using (Mod.good_congr _ (bijective_hom (e.change e').pullStructureSheafIso)).1 ((extension Y X.O).good (good (b • u)))
  · exact (e'.axes w).irr_le.trans (Ideal.radical_le_radical_iff (J := (LinearMap.toSpanSingleton Y.A _ (μ.hom.range.mkQ v)).ker) |>.2 <| Ideal.span_le.2 <|
      Set.range_subset_iff.2 fun j => (sat j).imp fun _ m => (Submodule.Quotient.mk_eq_zero _).2 (le m)) i

theorem _root_.GaussianVarieties.Fibre.Models.lift_eq (h : Models u a E ν) (pos : ∀ i, 0 < u i) {T} (sub : ∀ v ∈ T, ∃ b ≥ a, v ∈ sections Y u b E)
    (gen : ∀ b ≥ c, ∀ v ∈ sections Y u b E, ∀ j, (e'.axes u).val j ^ c • v ∈ Submodule.span Y.A T) : lift R Y M = ClassSpace.twist (a • e'.unit u) (ordSpan R T) := by
  obtain ⟨μ, inj, k⟩ := h.exists_extend Y
  let O : Y.Mod := .pi fun _ : ι => Y.O
  have := O.homog_span (s := T) fun v m => have ⟨_, _, m⟩ := sub v m; ⟨_, Mod.mem_pi.2 (sections_mem m)⟩
  have le : Submodule.span Y.A T ≤ μ.hom.range := Submodule.span_le.2 fun v m =>
    have ⟨b, l, m⟩ := sub v m; ((k (b - a)).ge (Submodule.subset_span (by rwa [Nat.sub_add_cancel l]))).imp fun _ => And.right
  rw [ordSpan, Weil.ordSub_eq R O, ClassSpace.twist_ord]
  refine (ClassSpace.ord_of_isoOn (M := (e.change e').pull M) (N := (O.twist (a • e'.unit u)).sub μ.hom.range) ⟨μ.hom.rangeRestrict, μ.map_mem⟩ (.of_bijective (LinearEquiv.ofInjective _ inj).bijective)).trans <| .symm <|
    ClassSpace.ord_of_isoOn ⟨Submodule.inclusion le, id⟩ <| isoOn_iff.2 ⟨.of_injective (Submodule.inclusion_injective le), Mod.surjOn_of_deg _ fun x _ g v m => ?_⟩
  obtain ⟨g, rfl⟩ := e'.degree.surjective g
  obtain ⟨b, l, o⟩ := ((Filter.eventually_ge_atTop c).and (Filter.eventually_all.2 fun i => tendsto_natCast_atTop_atTop.eventually_ge_atTop (g i))).exists
  let y := e'.axes fun i => (b * u i - g i).toNat
  obtain ⟨⟨i, p⟩, j, q⟩ := And.intro (y.exists_pow_notMem x) ((e'.axes u).exists_pow_notMem x)
  have d : y.deg + e'.degree g = b • e'.unit u := e'.degree.symm.injective <| funext fun i => by
    simp [y, Embedded.axes, Embedded.unit, (o i).trans (le_mul_of_one_le_right b.cast_nonneg (Nat.one_le_cast.2 (pos i)))]
  obtain ⟨w, m, z⟩ : ∃ w ∈ ((e.change e').pull M).deg (e'.degree g), μ w = v.1 :=
    have ⟨w, h⟩ := v.2; ⟨_, Mod.proj_mem _ _ w, (Mod.induction (P := fun w => μ (Mod.proj _ (e'.degree g) w) = (O.twist (a • e'.unit u)).proj (e'.degree g) (μ w)) _ (fun d w m => by
      by_cases k : d = e'.degree g
      exacts [by rw [← k, Mod.proj_of_mem _ m, Mod.proj_of_mem _ (μ.map_mem m)], by rw [Mod.proj_of_ne _ m k, Mod.proj_of_ne _ (μ.map_mem m) k, map_zero]])
      (fun _ _ a b => by simp only [map_add, a, b]) w).trans ((congrArg _ h).trans (Mod.proj_of_mem (O.twist _) m))⟩
  exact ⟨_, x.isPrime.mul_notMem (q c) (p 1), ⟨_, (Submodule.span_le (p := ((Submodule.span Y.A T).comap (.lsmul Y.A _ ((e'.axes u).val j ^ c))).restrictScalars Qbar)).2
    (gen _ (by omega) · · j) ((k b).le ⟨_, Mod.smul_mem' _ (y.mem i) m d, rfl⟩)⟩, Subtype.ext (by simp [z, mul_smul]; exact smul_comm ..)⟩

end GaussianVarieties.Fibre.Generic
