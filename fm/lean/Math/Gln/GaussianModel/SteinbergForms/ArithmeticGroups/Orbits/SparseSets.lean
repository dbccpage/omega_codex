import Gln.GaussianModel.SteinbergForms.ArithmeticGroups.Orbits.InvariantSets
import Gln.GaussianModel.SteinbergForms.ArithmeticGroups.AlgebraGroups

noncomputable section

namespace SteinbergForms

open Filter Topology Set Module MeasureTheory IsLattice
open Matrix.SpecialLinearGroup (transvection transvection_coe transvection_inv toGL)
open scoped MatrixGroups Pointwise

set_option linter.unusedSectionVars false

variable [Base] {B : Type} [DivisionRing B] [Algebra F B] [Cyclic B] {X K : Type} [NontriviallyNormedField K]

theorem scalar_of_bounded {a : Mat K} {C : Set (Mat K)} (c : IsCompact C) (h : ∀ g : SL(n, K), g⁻¹.1 * a * g.1 ∈ C) : ∃ z, a = algebraMap K _ z := by
  have flat {i j : Fin n} (n : i ≠ j) (k l d) (e : ∀ t : K, ((transvection n (-t)).1 * a * (transvection n t).1) k l = a k l + t * d) : d = 0 := by
    obtain ⟨r, le⟩ := c.exists_bound_of_continuousOn (continuous_id.matrix_elem k l).continuousOn
    obtain ⟨x, lt⟩ := NormedField.exists_lt_norm K r
    by_contra z
    have := le _ (h (transvection n ((x - a k l) / d)))
    rw [transvection_inv] at this
    exact lt.not_ge (by simpa [e, z] using this)
  have off {i j} (n : i ≠ j) : a j i = 0 := flat n j j _ fun t => by simp [transvection_coe, mul_add, add_mul, n, n.symm, mul_comm]
  have on {i j} (n : i ≠ j) : a i i - a j j = 0 := flat n i j _ fun t => by simp [transvection_coe, mul_add, add_mul, off n]; ring
  refine ⟨a 0 0, Matrix.ext fun i j => ?_⟩
  rw [Matrix.algebraMap_matrix_apply]
  split_ifs with e
  · subst e; obtain rfl | n := eq_or_ne i 0; exacts [rfl, sub_eq_zero.1 (on n)]
  · exact off (Ne.symm e)

theorem sum_mul_mul_injective {a b : Fin (n ^ 2) → B} (h : ∀ x, ∑ i, a i * x * basisD B i = ∑ i, b i * x * basisD B i) : a = b := by
  let L : (Fin (n ^ 2) → B) →ₗ[F] B →ₗ[F] B := ∑ i, ((LinearMap.mul F B).compr₂ (.mulRight F (basisD B i))) ∘ₗ .proj i
  have e (a x) : L a x = ∑ i, a i * x * basisD B i := by simp [L]
  exact (LinearMap.injective_iff_surjective_of_finrank_eq_finrank (f := L) (by simp [finrank_pi_fintype, finrank_linearMap, Cyclic.finrank_eq])).2
    (fun f => (exists_sum_mul_mul f).imp fun a h => LinearMap.ext fun x => by rw [e, h]) (LinearMap.ext fun x => by rw [e, e, h])

theorem exists_inner (φ : B →ₗ[F] B) (one : φ 1 ≠ 0) (mul : ∀ x y, φ (x * y) = φ x * φ y) : ∃ δ : Bˣ, ∀ x, δ * x = φ x * δ := by
  obtain ⟨a, h⟩ := exists_sum_mul_mul φ
  obtain ⟨i, z⟩ : ∃ i, a i ≠ 0 := by contrapose! one; simp [h, one]
  refine ⟨.mk0 _ z, fun x => congrFun (sum_mul_mul_injective (a := (a · * x)) (b := (φ x * a ·)) fun y => ?_) i⟩
  simpa only [h (x * y), h y, Finset.mul_sum, mul_assoc] using mul x y

theorem subalgebra_eq_top {A : Subalgebra F B} (h : ∀ c, (∀ a ∈ A, Commute c a) → ∀ b, Commute c b) : A = ⊤ := by
  let := divisionRingOfFiniteDimensional F A
  obtain ⟨π, e⟩ := (LinearMap.toSpanSingleton A B 1).exists_leftInverse_of_injective (LinearMap.ker_toSpanSingleton _ one_ne_zero)
  replace e : π 1 = 1 := by simpa using LinearMap.congr_fun e 1
  obtain ⟨a, k⟩ := exists_sum_mul_mul (A.val.toLinearMap ∘ₗ π.restrictScalars F)
  replace k (x) : (π x).1 = _ := k x
  have c (i) := h (a i) fun x m => congrFun (sum_mul_mul_injective (a := (a · * x)) (b := (x * a ·)) fun y => by
    simpa only [k, Finset.mul_sum, mul_assoc] using show (π (x * y)).1 = x * (π y).1 from congrArg Subtype.val (π.map_smul ⟨x, m⟩ y)) i
  refine Algebra.eq_top_iff.2 fun x => ?_
  convert (π x).2
  simpa only [k x, (c _ x).eq, e, Finset.mul_sum, mul_assoc, A.coe_one, mul_one] using congrArg (x * ·) (k 1)

variable [Group X] [TopologicalSpace X]

variable (K) in
structure SplitFactor (d : Gamma B →* X) extends DirectFactor X SL(n, K) where
  emb : F →+* K
  mat : B →+* Mat K
  mat_algebraMap (a) : mat (algebraMap F B a) = algebraMap K _ (emb a)
  proj_eq (γ) : (proj (d γ)).1 = mat γ.1.1

namespace SplitFactor

variable {d : Gamma B →* X} (s : SplitFactor K d)

def unit : Bˣ →* GL (Fin n) K := Units.map s.mat.toMonoidHom
def gl : X →* GL (Fin n) K := toGL.comp s.proj

@[simp] theorem gl_lattice (γ) : s.gl (d γ) = s.unit γ := Units.ext (s.proj_eq γ)
@[simp] theorem gl_incl (u) : s.gl (s.incl u) = toGL u := by simp [gl]
@[fun_prop] theorem continuous_gl : Continuous s.gl := Matrix.SpecialLinearGroup.continuous_toGL.comp s.continuous_proj

def Near (δ : Bˣ) (x y : X) : Prop := ∃ z, ((s.gl y)⁻¹ * s.unit δ * s.gl x).1 = algebraMap K _ z

private theorem conj_scalar {a g : GL (Fin n) K} {z} : (g * a * g⁻¹).1 = algebraMap K _ z ↔ a.1 = algebraMap K _ z := by
  rw [Units.val_mul, Units.mul_inv_eq_iff_eq_mul, Algebra.commutes, Units.val_mul, Units.mul_right_inj]

theorem near_iff {δ x y} : s.Near δ x y ↔ ∃ z, (s.unit δ * s.gl (x * y⁻¹)).1 = algebraMap K _ z :=
  exists_congr fun _ => by rw [← conj_scalar (g := s.gl y)]; simp only [mul_assoc, mul_inv_cancel_left, map_mul, map_inv]

theorem commute {c : B} (h : ∃ z, s.mat c = algebraMap K _ z) (b) : Commute c b :=
  h.elim fun _ e => s.mat.injective (by rw [map_mul, map_mul, e, Algebra.commutes])

theorem scalar {a : Mat K} (h : ∀ b, Commute (s.mat b) a) : ∃ z, a = algebraMap K _ z := by
  let := s.emb.toAlgebra
  let r : B →ₐ[F] Mat K := ⟨s.mat, fun a => (s.mat_algebraMap a).trans (IsScalarTower.algebraMap_apply F K _ a).symm⟩
  have : ∀ b, Commute b a := (Alg.equivOf r).surjective.forall.2 <|
    Alg.induction (fun t b => by rw [map_smul, Alg.equivOf_of]; exact (h b).smul_left t) fun _ _ => by rw [map_add]; exact .add_left
  exact (Matrix.mem_range_scalar_of_commute_single fun _ _ _ => this _).imp fun _ => Eq.symm

variable [IsTopologicalGroup X] [T2Space X] [LocallyCompactSpace X] [SecondCountableTopology X] [MeasureSpace X] [BorelSpace X]
  [(volume : Measure X).IsHaarMeasure] [(volume : Measure X).IsMulRightInvariant] [IsLattice d] [ProperSpace K] {C : Set (X × X)}
  (i : Orbits.Invariant d s.1 C) (mix : Mixing d ((cocompact _).comap s.proj)) (ne : C ≠ univ)

include i mix ne

theorem exists_near {x y} (mem : (x, y) ∈ C) : ∃ δ, s.Near δ x y := by
  let g := s.gl (x * y⁻¹)
  have scalar (r : F) : SemiconjBy g.1 (s.mat (algebraMap F B r)) (s.mat (algebraMap F B r)) := by rw [s.mat_algebraMap]; exact (Algebra.commutes ..).symm
  let A : Subalgebra F B :=
    { carrier := {x | ∃ y, SemiconjBy g.1 (s.mat x) (s.mat y)}
      mul_mem' := fun ⟨x, p⟩ ⟨y, q⟩ => ⟨x * y, by simpa only [map_mul] using p.mul_right q⟩
      add_mem' := fun ⟨x, p⟩ ⟨y, q⟩ => ⟨x + y, by simpa only [map_add] using p.add_right q⟩
      algebraMap_mem' := fun r => ⟨_, scalar r⟩ }
  have all : ∀ x, ∃ y, SemiconjBy g.1 (s.mat x) (s.mat y) := Algebra.eq_top_iff.1 <| subalgebra_eq_top (A := A) fun c h => by
    obtain ⟨V, v, red⟩ := IsLattice.cocompact (d := d)
    choose γ red using red
    let r (u) := Orbits.ratio s.1 (d (γ (x * s.incl u)) * x, d (γ (y * s.incl u)) * y)
    let f (u) := (γ (y * s.incl u)).1.1 * c * (γ (y * s.incl u)).1⁻¹.1
    have fin : (range r).Finite := (i.finite_image mix ne (v.prod v)).subset <| range_subset_iff.2 fun u =>
      ⟨(_, _), ⟨⟨red (x * s.incl u), red (y * s.incl u)⟩, i.left _ _ (i.right u mem)⟩, by simp [r, Orbits.ratio, mul_assoc]⟩
    have : f.FactorsThrough r := fun u w e => by
      dsimp only [r, f] at e ⊢
      generalize γ (x * s.incl u) = a, γ (x * s.incl w) = a', γ (y * s.incl u) = b, γ (y * s.incl w) = b' at e ⊢
      replace e : s.gl (_ * _) = s.gl (_ * _) := congrArg toGL e
      have : SemiconjBy g (s.unit (b.1⁻¹ * b')) (s.unit (a.1⁻¹ * a')) := by
        simpa [SemiconjBy, g, mul_assoc] using congrArg ((s.unit a)⁻¹ * · * s.unit b') e
      simpa [mul_assoc] using congrArg (b.1.1 * · * b'.1⁻¹.1) (h (b.1⁻¹ * b').1 ⟨_, this.units_val⟩).eq
    refine s.commute (scalar_of_bounded (((fin.image (s.mat ∘ r.extend f 0)).isCompact.prod v).image
      (f := fun p => (s.gl p.2)⁻¹.1 * p.1 * (s.gl p.2).1) (by fun_prop)) fun u => ⟨(_, _), ⟨⟨_, ⟨(s.proj y)⁻¹ * u, rfl⟩, rfl⟩, red (y * s.incl ((s.proj y)⁻¹ * u))⟩, ?_⟩)
    rw [this.extend_apply]
    dsimp only [f]; generalize γ _ = b
    rw [show s.gl (d b * (y * s.incl ((s.proj y)⁻¹ * u))) = s.unit b * toGL u by rw [map_mul, gl_lattice]; simp [gl], map_mul s.mat, map_mul s.mat, mul_inv_rev]
    show u⁻¹.1 * (s.unit b)⁻¹.1 * ((s.unit b).1 * _ * (s.unit b)⁻¹.1) * ((s.unit b).1 * u.1) = _
    simp only [mul_assoc, Units.inv_mul_cancel_left]
  choose φ h using all
  have eq {x y} (k : SemiconjBy g.1 (s.mat x) (s.mat y)) : φ x = y := s.mat.injective (g.mul_left_inj.1 ((h x).eq.symm.trans k))
  obtain ⟨δ, e⟩ := exists_inner ⟨⟨φ, fun x y => eq (by simpa only [map_add] using (h x).add_right (h y))⟩,
      fun r x => eq (by simpa only [Algebra.smul_def, map_mul, RingHom.id_apply] using (scalar r).mul_right (h x))⟩
    ((eq (x := 1) (y := 1) (by simp)).trans_ne one_ne_zero) fun x y => eq (y := φ x * φ y) (by simpa only [map_mul] using (h x).mul_right (h y))
  exact ⟨δ⁻¹, s.near_iff.2 (s.scalar fun x => (((SemiconjBy.units_inv_symm_left (e x)).map s.mat).mul_left (h x)).eq.symm)⟩

theorem exists_finite {V} (v : IsCompact V) : ∃ T : Set Bˣ, T.Finite ∧ ∀ p ∈ V ∩ C, ∃ δ ∈ T, s.Near δ p.1 p.2 := by
  have : ∀ r ∈ Orbits.ratio s.1 '' (V ∩ C), ∃ δ z, (s.unit δ * toGL r).1 = algebraMap K _ z :=
    forall_mem_image.2 fun p h => (s.exists_near i mix ne h.2).imp fun _ => s.near_iff.1
  choose! δ h using fun r m => (this r m).imp fun _ => not_not_intro
  exact ⟨_, (i.finite_image mix ne v).image δ, fun p m => ⟨_, ⟨_, ⟨p, m, rfl⟩, rfl⟩, s.near_iff.2 (not_not.1 (h _ ⟨p, m, rfl⟩))⟩⟩

theorem near_of_near {L : Type} [NontriviallyNormedField L] (t : SplitFactor L d) {δ x y} (h : s.Near δ x y)
    (mem : ∀ u, (x * t.incl u, y * t.incl u) ∈ C) : t.Near δ x y := by
  obtain ⟨V, v, red⟩ := IsLattice.cocompact (d := d)
  obtain ⟨T, fin, k⟩ := s.exists_finite i mix ne (v.prod v)
  have f := fin.biUnion fun ε _ => (Polynomial.nthRootsFinset n (baseReducedNorm δ.1 / baseReducedNorm ε.1)).finite_toSet.image fun a => t.mat (a • ε.1)
  refine scalar_of_bounded ((f.isCompact.prod (v.prod v)).image (f := fun p => (t.gl p.2.2)⁻¹.1 * p.1 * (t.gl p.2.1).1) (by fun_prop)) fun u => ?_
  obtain ⟨a, p⟩ := red (x * t.incl u)
  obtain ⟨b, q⟩ := red (y * t.incl u)
  obtain ⟨ε, m, e⟩ := k (_, _) ⟨⟨p, q⟩, i.left a b (mem u)⟩
  obtain ⟨z, h⟩ := s.near_iff.1 h
  obtain ⟨w, e⟩ := s.near_iff.1 e
  obtain ⟨c, e⟩ := (Algebra.IsCentral.mem_center_iff F (x := (b.1 * δ * a.1⁻¹ * ε⁻¹).1)).1 <| Subalgebra.mem_center_iff.2 fun r => s.mat.injective <| by
    have h := (conj_scalar (g := s.unit b)).2 h ▸ Algebra.commute_algebraMap_right z (s.mat r)
    have e := h.mul_right (Commute.units_inv_right (e ▸ Algebra.commute_algebraMap_right w (s.mat r)))
    rw [← Units.val_mul] at e
    rw [map_mul, map_mul s.mat _ r]; show Commute _ (s.unit _).1
    convert e using 2; simp [mul_assoc]
  rw [Units.val_mul, Units.mul_inv_eq_iff_eq_mul] at e
  refine ⟨(_, _, _), ⟨mem_biUnion m ⟨c, ?_, rfl⟩, p, q⟩, ?_⟩
  · simpa [eq_div_iff, -Units.val_inv_eq_inv_val, mem_Γ.1 (inv_mem a.2)] using congrArg baseReducedNorm e.symm
  · dsimp only; rw [Algebra.smul_def, ← e]
    exact congrArg Units.val (show _ * t.unit _ * _ = (toGL u)⁻¹ * _ * toGL u by simp [mul_assoc])

end SteinbergForms.SplitFactor
