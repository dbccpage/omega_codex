import Gln.GaussianModel.Ramanujan.Averaging.Edge.ProductOfLines
import Gln.GaussianModel.Ramanujan.Averaging.Edge.FractionAction
import Gln.GaussianModel.Ramanujan.Variety.Points.LargeDegrees
import Gln.GaussianModel.Ramanujan.Variety.Dimension.FibreDimension
import Gln.GaussianModel.Ramanujan.Variety.Dimension.Constructions

noncomputable section
namespace RamanujanBound.Average.Edge
open Variety TensorProduct Filter

variable {k : Type} [Field k] {X : Variety k} {s : ℕ} {L : Fin s → X.System (Fin 2)} {I : Ideal X.A}

variable (L I) in
theorem exists_fibre : ∃ (R : Type) (_ : CommRing R) (_ : Algebra k R) (ι : X.A →ₐ[k] R), IsFibre L I (ι : X.A →+* R) := by
  let S : Submonoid (X.A ⧸ I) := (units L I).map (⟨⟨fun a => Ideal.Quotient.mk I a.val, rfl⟩, fun _ _ => rfl⟩ : X.Form →* X.A ⧸ I)
  let ι := (IsScalarTower.toAlgHom k _ (Localization S)).comp (Ideal.Quotient.mkₐ k I)
  refine ⟨_, _, _, ι, ι.commutes, fun {a} h => IsLocalization.map_units (M := S) _ ⟨_, a, h, rfl⟩, fun r => ?_, fun {x} => ?_⟩
  · obtain ⟨⟨⟨x⟩, _, a, h, rfl⟩, e⟩ := IsLocalization.surj S r
    exact ⟨a, h, x, (mul_comm ..).trans e⟩
  · refine (IsLocalization.map_eq_zero_iff S (Localization S) (Ideal.Quotient.mk I x)).trans ⟨?_, fun ⟨a, h, e⟩ => ⟨⟨_, a, h, rfl⟩, Ideal.Quotient.eq_zero_iff_mem.2 e⟩⟩
    rintro ⟨⟨_, a, h, rfl⟩, e⟩
    exact ⟨a, h, Ideal.Quotient.eq_zero_iff_mem.1 e⟩

theorem exists_coords {R : Type} [CommRing R] [Algebra k R] {ι : X.A →ₐ[k] R} (h : IsFibre L I (ι : X.A →+* R)) :
    ∃ τ : Fin s → R, (∀ j, ι ((L j).val 1) = τ j * ι ((L j).val 0)) ∧ ∀ p : MvPolynomial (Fin s) k, p ≠ 0 → IsUnit (p.aeval τ) := by
  have unit (q : (lines k (Fin s)).Form) (n : q.val ≠ 0) : IsUnit (q.val.aeval fun p => ι ((L p.1).val p.2)) := by
    rw [← MvPolynomial.comp_aeval_apply]
    exact h.unit (a := (toLines L).form q) fun z _ g m => n (g q m)
  choose τ hτ using fun j => dvd_iff_exists_eq_mul_left.1 ((unit (coord (j, 0)) (MvPolynomial.X_ne_zero _)).dvd (a := ι ((L j).val 1)))
  simp only [coord_val, MvPolynomial.aeval_X] at hτ
  refine ⟨τ, hτ, fun p n => ?_⟩
  obtain ⟨q, rfl⟩ := exists_dehom p
  exact isUnit_of_mul_isUnit_right (aeval_form q (fun p => ι ((L p.1).val p.2)) τ hτ ▸ unit q fun z => n (by simp [z]))

theorem generic_of_le {y z : X.Point} (h : Generic L z) (l : y ≤ z) : Generic L y := fun q m => h q (l m)

theorem dim_of_over {σ : Type} [Fintype σ] [DecidableEq σ] {L : σ → X.System (Fin 2)} {z : X.Point} (h : Over L z) :
    ((toLines L).pt z).dim = Fintype.card σ := by
  have := integral_spaces (k := k) (Prod.fst_surjective (α := σ) (β := Fin 2))
  have d := dim_spaces (k := k) (Prod.fst_surjective (α := σ) (β := Fin 2))
  rw [← (generic_le ((toLines L).pt z)).antisymm (Point.le_def.2 ((over_iff.1 h).trans_le bot_le)), dim_generic]
  rw [Fintype.card_prod, Fintype.card_fin] at d
  unfold lines; omega

variable [X.Projective]

theorem not_over (i : Fin s) {z w y : X.Point} (hz : Maximal (Generic L) z) (l : z < w) (l' : w < y) : ¬ Over (fun j : {j // j ≠ i} => L j) y := by
  intro h
  have a := (toLines L).dim_pt_eq_iff.2 fun p l e => hz.eq_of_ge (over_iff.2 (e ▸ over_iff.1 hz.1)) l
  have b := (toLines fun j : {j // j ≠ i} => L j).dim_pt_le y
  rw [dim_of_over hz.1, Fintype.card_fin] at a
  rw [dim_of_over h, Fintype.card_subtype_compl, Fintype.card_fin, Fintype.card_subtype_eq] at b
  have := Point.dim_lt l
  have := Point.dim_lt l'
  omega

theorem finite_generic (hI : FiniteOver L I) : {z ∈ X.zeros I | Generic L z}.Finite :=
  (finite_minimal (isClosed_zeros I)).subset fun _ hz =>
    let ⟨_, l, m⟩ := exists_minimal_le (isClosed_zeros I) hz.1
    hI.eq ⟨m.1, generic_of_le hz.2 l⟩ hz l ▸ m

theorem eventually_unit (hI : FiniteOver L I) {h : X.G} (hh : X.Ample h) {T : Set X.Point} (hT : T.Finite) (g : X.G) :
    ∀ᶠ n : ℕ in atTop, ∃ x ∈ X.deg (g + n • h), UnitOn L I x ∧ ∀ y ∈ T, x ∉ y.ideal :=
  (hh.avoid (I := ⊤) ((finite_generic hI).union hT) (by simp) g).mono fun _ ⟨x, m, _, h⟩ =>
    ⟨x, m, fun z a b => h z (.inl ⟨a, b⟩), fun y a => h y (.inr a)⟩

variable [X.Homog I]

theorem exists_generic_le (hI : FiniteOver L I) {y : X.Point} (hy : ∀ u ∈ units L I, ∀ x : X.Form, u.val * x.val ∈ I → x.val ∈ y.ideal) :
    ∃ z ∈ {z ∈ X.zeros I | Generic L z}, z ≤ y := by
  by_contra! n
  have := (finite_generic hI).fintype
  choose x m hx using fun z : {z ∈ X.zeros I | Generic L z} => exists_form (I := z.1.ideal) (n z z.2)
  obtain ⟨h, hh⟩ := X.exists_ample
  have cl := ((finite_minimal (isClosed_zeros I)).inter_of_left {w | ¬ Generic L w}).isClosed_biUnion fun w _ => isClosed_Ici (a := w)
  obtain ⟨_, u, -, irr, hu, hu'⟩ := (hh.exists_chart (finite_generic hI) cl.isOpen_compl fun z hz m =>
    let ⟨_, hw, l⟩ := Set.mem_iUnion₂.1 m; hw.2 (generic_of_le hz.2 l)).exists
  have : X.zeros I ⊆ X.zeros (.span {u.val * (∏ z, x z).val}) := fun p hp => by
    obtain ⟨w, l, hw⟩ := exists_minimal_le (isClosed_zeros I) hp
    rw [mem_zeros, Ideal.span_singleton_le_iff_mem, Form.val_prod]
    by_cases g : Generic L w
    · exact Ideal.mul_mem_left _ _ (Ideal.prod_mem _ (Finset.mem_univ ⟨w, hw.1, g⟩) (l (m ⟨w, hw.1, g⟩)))
    · exact Ideal.mul_mem_right _ _ (not_not.1 fun c => hu' c (Set.mem_iUnion₂.2 ⟨w, ⟨hw, g⟩, l⟩))
  obtain ⟨e, he⟩ := zeros_subset_iff.1 this (Ideal.mul_mem_mul (Ideal.mem_span_singleton_self _) irr)
  have unit : u ∈ units L I := fun z a b => hu ⟨a, b⟩
  have := y.isPrime.mem_of_pow_mem e <| hy ((u * u) ^ e) (Submonoid.pow_mem _ (Submonoid.mul_mem _ unit unit) e) ((∏ z, x z) ^ e)
    (by rwa [Form.val_pow, Form.val_pow, ← mul_pow, Form.val_mul, mul_right_comm])
  obtain ⟨z, -, hz⟩ := Ideal.IsPrime.prod_mem_iff.1 (Form.val_prod _ x ▸ this)
  exact hx z hz

theorem exists_pair (hI : FiniteOver L I) (i : Fin s) : ∃ a ∈ units L I, ∃ b ∈ units L I, b.deg = a.deg ∧ X.Polarises a.deg ∧
    ∀ z ∈ {z ∈ X.zeros I | Generic L z}, ∀ y ≥ z, Over (fun j : {j // j ≠ i} => L j) y → a.val ∈ y.ideal → b.val ∉ y.ideal := by
  obtain ⟨h, hh⟩ := Projective.exists_polarises (X := X)
  obtain ⟨n, n0, x, m, hx, -⟩ := ((eventually_ne_atTop 0).and (eventually_unit hI hh.ample Set.finite_empty 0)).exists
  let a : X.Form := ⟨n • h, x, by simpa using m⟩
  obtain ⟨e, e0, b, m, hb, hT⟩ := ((eventually_ne_atTop 0).and (eventually_unit hI (hh.nsmul n0).ample
    ((finite_generic hI).biUnion fun z _ => finite_minimal (isClosed_zeros (z.ideal ⊔ .span {x}))) 0)).exists
  refine ⟨a ^ e, Submonoid.pow_mem _ (x := a) hx e, ⟨_, b, m⟩, hb, zero_add _, (hh.nsmul n0).nsmul e0, fun z hz y l g ma mb => ?_⟩
  obtain ⟨w, l', hw⟩ := exists_minimal_le (x := y) (isClosed_zeros (z.ideal ⊔ .span {x}))
    (sup_le (Point.le_def.1 l) ((Ideal.span_singleton_le_iff_mem _).2 (y.isPrime.mem_of_pow_mem e ma)))
  obtain ⟨zw, xw⟩ := sup_le_iff.1 (X.mem_zeros.1 hw.1)
  refine not_over i ⟨hz.2, fun p g l => (hI.eq hz ⟨mem_zeros_of_le hz.1 l, g⟩ l).ge⟩ (lt_of_le_of_ne (b := w) zw ?_) (l'.lt_of_ne ?_) g <;> rintro rfl
  · exact hx _ hz.1 hz.2 (xw (Ideal.mem_span_singleton_self x))
  · exact hT _ (Set.mem_biUnion hz hw) mb

omit [X.Projective] [X.Homog I]

theorem polarises_extend {h : X.G} (hh : X.Polarises h) (F : Type) [Field F] [Algebra k F] : (X.extend F).Polarises h where
  ample := hh.ample.comap (X.extendMap F) Function.surjective_id
  irrelevant {n a} pos m := by
    refine (Submodule.span_le (p := (X.extend F).irr.radical.restrictScalars F)).2 ?_ ((Submodule.baseChange_eq_span ..).le m)
    rintro _ ⟨x, hx, rfl⟩
    exact Ideal.map_radical_le _ (Ideal.mem_map_of_mem _ (hh.irrelevant pos hx))

section
variable {F R : Type} [Field F] [Algebra k F] [CommRing R] {Y : Variety F}

theorem exists_field [Algebra k R] {ι : X.A →ₐ[k] R} (h : IsFibre L I (ι : X.A →+* R)) (i : Fin s) :
    ∃ (F : Type) (_ : Field F) (_ : Algebra k F) (_ : Algebra F R) (_ : IsScalarTower k F R) (τ : {j // j ≠ i} → F),
      (∀ j : {j // j ≠ i}, ι ((L j).val 1) = τ j • ι ((L j).val 0)) ∧ AlgebraicIndependent k τ ∧ ∀ d, d ∈ IntermediateField.adjoin k (.range τ) := by
  obtain ⟨t, ht, unit⟩ := exists_coords h
  let P := MvPolynomial {j // j ≠ i} k
  let e := IsScalarTower.toAlgHom k P (FractionRing P)
  obtain ⟨f, hf⟩ : ∃ f : FractionRing P →ₐ[k] R, ∀ p : MvPolynomial {j // j ≠ i} k, f (e p) = (p.rename Subtype.val).aeval t :=
    ⟨IsLocalization.liftAlgHom (M := nonZeroDivisors P) (f := (MvPolynomial.aeval t).comp (MvPolynomial.rename Subtype.val)) fun p => unit _
      ((map_ne_zero_iff _ (MvPolynomial.rename_injective _ Subtype.val_injective)).2 (nonZeroDivisors.coe_ne_zero p)), fun _ => IsLocalization.lift_eq ..⟩
  refine ⟨FractionRing P, inferInstance, inferInstance, f.toAlgebra, .of_algHom f, e ∘ MvPolynomial.X, fun j => ?_, ?_, fun d => ?_⟩
  · change _ = f (e _) * _
    rw [hf, ht, MvPolynomial.rename_X, MvPolynomial.aeval_X]
  · rw [AlgebraicIndependent, ← MvPolynomial.aeval_unique]; exact IsFractionRing.injective P _
  · obtain ⟨p, q, -, rfl⟩ := IsFractionRing.div_surjective (A := P) d
    exact (IntermediateField.mem_adjoin_range_iff ..).2 ⟨p, q, by rw [← MvPolynomial.aeval_unique]; rfl⟩

theorem over_pt {σ : Type} [Fintype σ] [DecidableEq σ] {L : σ → X.System (Fin 2)} [Algebra k Y.A] [IsScalarTower k F Y.A] (π : Map Y X) [π.Linear]
    {τ : σ → F} (ind : AlgebraicIndependent k τ) {y : Y.Point} (h : ∀ j, π.ring ((L j).val 1) - τ j • π.ring ((L j).val 0) ∈ y.ideal) :
    Over L (π.pt y) := fun q m => by
  let v : X.A →ₐ[k] Y.A ⧸ y.ideal :=
    (Ideal.Quotient.mkₐ k y.ideal).comp ⟨π.ring, fun c => (Map.Linear.commutes c).trans (IsScalarTower.algebraMap_apply ..).symm⟩
  have zero {g x} (m : x ∈ X.deg g) : v x = 0 ↔ x ∈ (π.pt y).ideal := Ideal.Quotient.eq_zero_iff_mem.trans (π.mem_pt m).symm
  have e (j) : v ((L j).val 1) = algebraMap F _ (τ j) * v ((L j).val 0) := by rw [← Algebra.smul_def]; exact Ideal.Quotient.eq.2 (h j)
  have ne (j) : v ((L j).val 0) ≠ 0 := fun z => (π.pt y).relevant <| (L j).irr_le.trans <| (π.pt y).isPrime.radical_le_iff.2 <|
    Ideal.span_le.2 <| Set.range_subset_iff.2 fun c => (zero ((L j).mem c)).1 (by fin_cases c <;> simp [e, z])
  have := aeval_form q (fun p => v ((L p.1).val p.2)) (algebraMap F _ ∘ τ) e
  rw [← MvPolynomial.comp_aeval_apply, MvPolynomial.aeval_algebraMap_apply] at this
  exact eq_zero_of_dehom <| ind.eq_zero_of_aeval_eq_zero _ <| (map_eq_zero _).1 <| eq_zero_of_ne_zero_of_mul_left_eq_zero
    (Finset.prod_ne_zero_iff.2 fun j _ => pow_ne_zero _ (ne j)) (this.symm.trans ((zero ((toLines L).map_mem q.mem)).2 m))

theorem eventually_step [Y.Projective] [Algebra F R] (ψ : Y.A →ₐ[F] R) {h : Y.G} (pol : Y.Polarises h) {a b : Y.A} (ha : a ∈ Y.deg h)
    (hb : b ∈ Y.deg h) (H : ∀ y : Y.Point, (∀ {g x}, x ∈ Y.deg g → ψ x = 0 → x ∈ y.ideal) → a ∈ y.ideal → b ∉ y.ideal) (g : Y.G) :
    ∀ᶠ n : ℕ in atTop, ∀ x ∈ Y.deg (g + n • h + h), ∃ y ∈ Y.deg (g + n • h), ∃ z ∈ Y.deg (g + n • h), ψ x = ψ a * ψ y + ψ b * ψ z := by
  have : Y.Homog (.span {a, b}) := Y.homog_span (by rintro _ (rfl | rfl) <;> exists h)
  have empty : Y.zeros (Y.core (RingHom.ker ψ) ⊔ .span {a, b}) = ∅ := Set.eq_empty_of_forall_notMem fun y hy =>
    let ⟨l, l'⟩ := sup_le_iff.1 (Y.mem_zeros.1 hy)
    H y (fun m z => l ((mem_core m).2 z)) (l' (Ideal.subset_span (.inl rfl))) (l' (Ideal.subset_span (.inr rfl)))
  filter_upwards [pol.eventually_mem Y.O (S := Y.core (RingHom.ker ψ) ⊔ Ideal.span {a, b})
    (null_quotient.2 fun m x hx => (zeros_eq_empty_iff.1 empty hx).imp fun _ => Ideal.mul_mem_right m _) (g + h)] with n hn x hx
  obtain ⟨c, hc, _, m, e⟩ := Submodule.mem_sup.1 (hn x (add_right_comm g _ h ▸ hx))
  obtain ⟨y, z, rfl⟩ := Ideal.mem_span_pair.1 m
  refine ⟨_, Y.O.proj_mem _ y, _, Y.O.proj_mem _ z, ?_⟩
  have p {u} (m : u ∈ Y.deg h) (w : Y.A) : Y.O.proj (g + n • h + h) (w * u) = u * Y.O.proj (g + n • h) w := by
    simpa [mul_comm] using Y.O.proj_smul m (g + n • h + h) w
  have c0 (g) : ψ (Y.O.proj g c) = 0 := core_le (Y.O.proj_mem_of_mem hc g)
  rw [← Y.O.proj_of_mem hx, ← e]
  simp [p ha, p hb, c0]

theorem forms_eq [Algebra F R] {ι : X.A →+* R} {ψ : (X.extend F).A →ₐ[F] R} (h : ∀ x, ψ ((X.extendMap F).ring x) = ι x) (g : X.G) :
    forms F ι g = ((X.deg g).baseChange F).map ψ.toLinearMap := by
  rw [Submodule.baseChange_eq_span, Submodule.map_span, Submodule.map_coe, Set.image_image]
  exact congrArg (Submodule.span F) (Set.image_congr fun x _ => (h x).symm)

end

theorem nonempty_model [X.Projective] [X.Homog I] (hI : FiniteOver L I) (i : Fin s) : Nonempty (Model L I i) := by
  obtain ⟨R, _, _, ι, h⟩ := exists_fibre L I
  obtain ⟨F, _, _, _, _, τ, line, ind, gen⟩ := exists_field h i
  obtain ⟨a, ha, b, hb, deg, pol, pair⟩ := exists_pair hI i
  obtain ⟨ψ, hψ⟩ : ∃ ψ : (X.extend F).A →ₐ[F] R, ∀ x, ψ ((X.extendMap F).ring x) = ι x :=
    ⟨AlgHom.liftEquiv k F _ _ ι, fun x => (AlgHom.liftEquiv_tmul ι (1 : F) x).trans (one_smul ..)⟩
  have eq := forms_eq (ι := (ι : X.A →+* R)) hψ
  have step := eventually_step ψ (polarises_extend pol F) ((X.extendMap F).map_mem a.mem) ((X.extendMap F).map_mem (deg ▸ b.mem)) fun y ker ma mb => by
    obtain ⟨z, hz, l⟩ := exists_generic_le hI (y := (X.extendMap F).pt y) fun u hu x m =>
      (Map.mem_pt _ x.mem).2 (ker ((X.extendMap F).map_mem x.mem) ((hψ _).trans (h.ker.2 ⟨u, hu, m⟩)))
    refine pair z hz _ l (over_pt _ ind fun j => ?_) ((Map.mem_pt _ a.mem).2 ma) ((Map.mem_pt _ b.mem).2 mb)
    refine ker (sub_mem ((X.extendMap F).map_mem ((L j).mem 1)) (Submodule.smul_mem _ (τ j) ((X.extendMap F).map_mem ((L j).mem 0)))) ?_
    rw [map_sub, map_smul, hψ, hψ, line, sub_self]
  refine ⟨F, R, ι, h, τ, line, gen, ⟨a, b, deg, pol.mem_radical a.mem, pol.mem_radical (deg ▸ b.mem), h.unit ha, h.unit hb,
    fun g => eq g ▸ ((X.extend F).fg_deg g).map _, fun g => eventually_atTop.1 ((step g).mono fun n hn r hr => ?_)⟩,
    fun g => (eventually_unit hI pol.ample Set.finite_empty g).mono fun _ ⟨x, m, u, _⟩ => ⟨x, m, u⟩⟩
  obtain ⟨x, hx, rfl⟩ := (eq _).le hr
  obtain ⟨y, hy, z, hz, e⟩ := hn x hx
  rw [hψ, hψ] at e
  exact ⟨_, (eq _).ge ⟨y, hy, rfl⟩, _, (eq _).ge ⟨z, hz, rfl⟩, e⟩

end RamanujanBound.Average.Edge
