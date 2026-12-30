import Gln.Motives.AbelianVarieties.Shtukas.Abelian.ReferenceVariety.ClassicalStatements
import Gln.Motives.AbelianVarieties.Shtukas.Abelian.Prime
import Gln.Motives.AbelianVarieties.Shtukas.Galois.SmallIntegerTraces
import Gln.Motives.AbelianVarieties.Shtukas.Galois.SmallPrimesSpan
import Gln.Motives.AbelianVarieties.Weights.Examples.Cyclotomic

set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace ShtukaTheory.Abelian
open Filter Topology Matrix Polynomial TensorProduct

variable {ℓ : ℕ} [Fact ℓ.Prime]

namespace Reference
export Weights.Examples (cyc)

theorem continuous_cyc : Continuous (cyc ℓ) := Units.continuous_val.comp (cyclotomicCharacter.continuous ℓ ℚ Qbar)

theorem cyc_frob {v : AlgebraicPrime} {σ : GalQ} (h : v.IsFrob σ) (ne : v.p ≠ ℓ) : cyc ℓ σ = v.p :=
  Weights.Examples.cyc_frobenius h.1 ne h.isFrobenius

theorem cyc_inertia {v : AlgebraicPrime} {σ : GalQ} (h : v.IsInertia σ) (ne : v.p ≠ ℓ) : cyc ℓ σ = 1 :=
  Weights.Examples.cyc_inertia h.1 ne h.isInertia

theorem exists_subgroup {U : Set GalQ} (h : U ∈ 𝓝 1) : ∃ N : Subgroup GalQ, N.Normal ∧ IsOpen (N : Set GalQ) ∧ ↑N ⊆ U := by
  obtain ⟨K, fin, hK⟩ := (krullTopology_mem_nhds_one_iff ℚ Qbar U).1 h
  exact ⟨_, inferInstance, Galois.isOpen_normalCore K.fixingSubgroup_isOpen, fun _ m => hK (Subgroup.normalCore_le _ m)⟩

theorem exists_frob [Chebotarev] {U : Set GalQ} {g : GalQ} (h : U ∈ 𝓝 g) (n : ℕ) :
    ∃ (v : AlgebraicPrime) (σ : GalQ), n ≤ v.p ∧ v.IsFrob σ ∧ σ ∈ U := by
  obtain ⟨N, -, o, hN⟩ := exists_subgroup (U := (g * ·) ⁻¹' U) ((continuous_const_mul g).continuousAt (by simpa))
  obtain ⟨S, hS⟩ := Galois.exists_unram o
  obtain ⟨C, -, k⟩ := Galois.exists_frob_coset
  obtain ⟨σ, ⟨v, w, f⟩, m⟩ := k N (S ∪ .range n) _ o (hS.mono Finset.subset_union_left le_rfl) le_rfl g
  exact ⟨v, σ, by have := (Galois.mem_window.1 w).2.1; simp_all, f, by simpa using hN m⟩

theorem mem_mults_iff {M : Type} [AddCommGroup M] [Module ℤ_[ℓ] M] {n : ℕ} {x : M} :
    x ∈ mults ℤ_[ℓ] M n ↔ ∃ y, x = ℓ ^ n • y := by
  simp only [mem_mults, ← Nat.cast_smul_eq_nsmul ℤ_[ℓ], Nat.cast_pow, eq_comm (a := x)]
  rfl

theorem sub_mem_mults {Γ O : Type} [Group Γ] [Ring O] [Algebra ℤ_[ℓ] O] {ρ : Γ →* O} {n : ℕ} {g h : Γ} :
    ρ h - ρ g ∈ mults ℤ_[ℓ] O n ↔ g⁻¹ * h ∈ Galois.level ρ (ℓ ^ n) := by
  simp only [mem_mults_iff, Galois.inv_mul_mem_level, sub_eq_iff_eq_add']

theorem matrix_mem_mults {ι : Type} {n : ℕ} {A : Matrix ι ι ℤ_[ℓ]} :
    A ∈ mults ℤ_[ℓ] _ n ↔ ∀ i j, ‖A i j‖ ≤ (ℓ : ℝ) ^ (-n : ℤ) := by
  simp only [PadicInt.norm_le_pow_iff_mem_span_pow, Ideal.mem_span_singleton]
  refine ⟨fun ⟨y, h⟩ i j => ⟨y i j, h ▸ rfl⟩, fun h => ?_⟩
  choose y hy using h
  exact ⟨of y, Matrix.ext fun i j => (hy i j).symm⟩

open scoped Matrix.Norms.Elementwise in
theorem basis_mults {ι : Type} [Fintype ι] (A : Matrix ι ι ℤ_[ℓ]) :
    (𝓝 A).HasBasis (fun _ : ℕ => True) fun n => {B | B - A ∈ mults ℤ_[ℓ] _ n} := by
  have l : (1 : ℝ) < ℓ := mod_cast (Fact.out : ℓ.Prime).one_lt
  convert! Metric.nhds_basis_closedBall_pow (x := A) (r := (ℓ : ℝ)⁻¹) (by positivity) (inv_lt_one_of_one_lt₀ l) using 2 with n
  ext B
  rw [Metric.mem_closedBall, dist_eq_norm, Matrix.norm_le_iff (by positivity)]
  simp [matrix_mem_mults]

theorem exists_trace {Γ ι : Type} [Group Γ] [TopologicalSpace Γ] [CompactSpace Γ] [Fintype ι] [DecidableEq ι]
    {π : Γ →* Matrix ι ι ℚ_[ℓ]} (h : Continuous π) :
    ∃ (D : Galois.Order ℓ π) (tr : D.O →ₗ[ℤ_[ℓ]] ℤ_[ℓ]), ∀ x, tr x = (D.ι x).trace := by
  obtain ⟨D⟩ := Galois.exists_order (ℓ := ℓ) π fun l => l.continuous_of_finiteDimensional.comp h
  let e := (toLinAlgEquiv' : Matrix ι ι ℚ_[ℓ] ≃ₐ[ℚ_[ℓ]] _)
  obtain ⟨D'⟩ := Galois.exists_order (ℓ := ℓ) (e.toMonoidHom.comp π) fun l =>
    (l ∘ₗ e.toLinearMap).continuous_of_finiteDimensional.comp h
  refine ⟨D, D.exists_form (traceLinearMap ι ℚ_[ℓ] ℚ_[ℓ]) fun g => ?_⟩
  have := D'.norm_trace_le (D'.rep g)
  rw [D'.ι_rep] at this
  exact (congrArg norm (trace_toLin'_eq (π g))).ge.trans this

theorem coeff_one_weil {P : ℤ[X]} {q : ℕ} (m : P.Monic) (h : ∀ z : ℂ, aeval z P = 0 → ‖z‖ ^ 2 = q) :
    q * P.coeff 1 = P.nextCoeff * P.coeff 0 := by
  have k (s : Multiset ℂ) (h : ∀ z ∈ s, ‖z‖ ^ 2 = q) : q * (s.map (X - C ·)).prod.coeff 1 =
      -(starRingEnd ℂ) s.sum * (s.map (X - C ·)).prod.coeff 0 := by
    induction s using Multiset.induction with
    | empty => simp [coeff_one]
    | cons z s ih =>
      have e : z * (starRingEnd ℂ) z = q := by rw [Complex.mul_conj']; exact_mod_cast h z (by simp)
      simp only [Multiset.map_cons, Multiset.prod_cons, Multiset.sum_cons, sub_mul, coeff_sub, coeff_X_mul,
        coeff_C_mul, coeff_X_mul_zero, map_add]
      linear_combination -(s.map (X - C ·)).prod.coeff 0 * e - z * ih fun z m => h z (by simp [m])
  have sp := IsAlgClosed.splits (P.map (algebraMap ℤ ℂ))
  have := k (P.aroots ℂ) fun z hz => h z (mem_aroots.1 hz).2
  rw [← sp.eq_prod_roots_of_monic (m.map _), ← map_neg, ← sp.nextCoeff_eq_neg_sum_roots_of_monic (m.map _),
    nextCoeff_map Int.cast_injective] at this
  exact Int.cast_injective (α := ℂ) (by simpa using this)

theorem trace_inv_weil {ι : Type} [Fintype ι] [DecidableEq ι] {A B : Matrix ι ι ℚ_[ℓ]} {P : ℤ[X]} {q : ℕ} (e : A * B = 1)
    (c : A.charpoly = P.map (Int.castRingHom _)) (h : ∀ z : ℂ, aeval z P = 0 → ‖z‖ ^ 2 = q) : q * B.trace = A.trace := by
  have m : P.Monic := monic_of_injective Int.cast_injective (c ▸ A.charpoly_monic)
  have k := congrArg (Int.castRingHom ℚ_[ℓ]) (coeff_one_weil m h)
  rw [map_mul, map_mul, map_natCast, ← coeff_map, ← coeff_map, ← nextCoeff_map Int.cast_injective, ← c] at k
  have u : IsUnit B := .of_mul_eq_one_right _ e
  have r := charpoly_inv B u
  rw [inv_eq_left_inv e, ← C_1, ← C_neg, ← C_pow, ← C_mul] at r
  rw [trace_eq_neg_charpoly_nextCoeff A]
  generalize A.charpoly.nextCoeff = t at k
  rw [r, coeff_C_mul, coeff_C_mul, coeff_charpolyRev_eq_neg_trace, coeff_zero_eq_eval_zero, eval_charpolyRev] at k
  refine mul_left_cancel₀ (a := (-1) ^ Fintype.card ι * Ring.inverse B.det) ?_ (by linear_combination -k)
  simpa using ((isUnit_iff_isUnit_det B).1 u).ne_zero

end Reference

namespace WeightOne
open Reference
variable (V : WeightOne ℓ)

instance compactSpace_H : CompactSpace V.H :=
  isCompact_iff_compactSpace.1 (V.H.isClosed_of_isOpen V.isOpen).isCompact

def order : Galois.Order ℓ V.ρ := (exists_trace V.continuous).choose

abbrev O := V.order.O

def tr : V.O →ₗ[ℤ_[ℓ]] ℤ_[ℓ] := (exists_trace V.continuous).choose_spec.choose

theorem coe_tr (x : V.O) : V.tr x = (V.order.ι x).trace := (exists_trace V.continuous).choose_spec.choose_spec x

instance : Nontrivial V.O :=
  have : Nonempty (Fin V.d) := ⟨⟨0, V.pos⟩⟩
  V.order.ι.domain_nontrivial

def toMatrices : V.O →ₐ[ℤ_[ℓ]] Matrix (Fin V.d) (Fin V.d) ℚ_[ℓ] := .mk' V.order.ι V.order.ι_smul

theorem order_mem_E (x : V.O) : V.order.ι x ∈ V.E := Algebra.span_le_adjoin _ _ (V.order.ι_mem x)

theorem isTrace : IsTrace V.tr := by
  refine ⟨fun x y => Subtype.ext (by rw [coe_tr, coe_tr, map_mul, map_mul, trace_mul_comm]), fun x h => ?_⟩
  have k (y) (hy : y ∈ V.E) : (V.order.ι x * y).trace = 0 := by
    rw [← Subalgebra.mem_toSubmodule, Algebra.adjoin_eq_span, ← MonoidHom.coe_mrange, Submonoid.closure_eq] at hy
    induction hy using Submodule.span_induction with
    | mem y m => obtain ⟨g, rfl⟩ := m; rw [← V.order.ι_rep g, ← map_mul, ← coe_tr, h]; rfl
    | zero => simp
    | add y z _ _ a b => simp [mul_add, a, b]
    | smul c y _ a => simp [a]
  have := V.semisimple
  let a : V.E := ⟨_, V.order_mem_E x⟩
  obtain ⟨e, idem, he⟩ := IsSemisimpleRing.ideal_eq_span_idempotent (Ideal.span {a})
  obtain ⟨b, hb⟩ := Ideal.mem_span_singleton'.1 (he.ge (Ideal.mem_span_singleton_self e))
  have e0 : e = 0 := by
    refine Subtype.ext (toLinAlgEquiv'.injective (Eq.trans ?_ (map_zero _).symm))
    refine (LinearMap.IsIdempotentElem.trace_eq_zero_iff ((idem.map V.E.val).map toLinAlgEquiv')).1
      ((trace_toLin'_eq _).trans ?_)
    rw [← hb]
    exact (trace_mul_comm _ _).trans (k _ b.2)
  have : a = 0 := by simpa [e0] using he
  exact V.order.injective ((congrArg Subtype.val this).trans (map_zero _).symm)

theorem order_ext {M : Type} [AddCommGroup M] [Module ℤ_[ℓ] M] {f f' : V.O →ₗ[ℤ_[ℓ]] M}
    (h : ∀ g, f (V.order.rep g) = f' (V.order.rep g)) (x : V.O) : f x = f' x :=
  LinearMap.congr_fun (LinearMap.ext_on_range V.order.span h) x

open Classical in
def rep (σ : GalQ) : V.O := if h : σ ∈ V.H then V.order.rep ⟨σ, h⟩ else 1

theorem rep_eq {σ : GalQ} (h : σ ∈ V.H) : V.rep σ = V.order.rep ⟨σ, h⟩ := by simp [rep, h]

theorem ι_rep {σ : GalQ} (h : σ ∈ V.H) : V.order.ι (V.rep σ) = V.ρ ⟨σ, h⟩ := by rw [V.rep_eq h, V.order.ι_rep]

theorem rep_one : V.rep 1 = 1 := (V.rep_eq V.H.one_mem).trans (map_one _)

theorem rep_mul {σ τ : GalQ} (h : σ ∈ V.H) (k : τ ∈ V.H) : V.rep (σ * τ) = V.rep σ * V.rep τ := by
  rw [V.rep_eq h, V.rep_eq k, V.rep_eq (mul_mem h k), ← map_mul]; rfl

def dag : V.O →ₗ[ℤ_[ℓ]] V.O :=
  Classical.epsilon fun f : V.O →ₗ[ℤ_[ℓ]] V.O => ∀ g : V.H, f (V.order.rep g) = cyc ℓ g • V.order.rep g⁻¹

section
variable [Chebotarev]

theorem cyc_mul_tr (g : V.H) : cyc ℓ g * V.tr (V.order.rep g⁻¹) = V.tr (V.order.rep g) := by
  by_contra ne
  have c := V.order.continuous V.tr
  have o := V.isOpen.isOpenMap_subtype_val _
    (isOpen_ne_fun ((continuous_cyc.comp continuous_subtype_val).mul (c.comp (continuous_inv (G := V.H)))) c)
  obtain ⟨v, _, le, f, σ, n, rfl⟩ := exists_frob (o.mem_nhds ⟨g, ne, rfl⟩) V.p₀
  obtain ⟨P, hP, w⟩ := V.weil (f := 1) (σ := σ) (v.isPrimeOver f.1) le (by simpa using f.toAbs)
  refine n (Subtype.ext ?_)
  change (cyc ℓ σ : ℚ_[ℓ]) * V.tr (V.order.rep (σ : V.H)⁻¹) = V.tr (V.order.rep σ)
  rw [cyc_frob f (V.lt_p₀.trans_le le).ne', coe_tr, coe_tr, V.order.ι_rep, V.order.ι_rep, PadicInt.coe_natCast]
  exact trace_inv_weil (by simp [← map_mul]) hP (by simpa using w)

theorem involution_order_rep (g : V.H) : V.dag (V.order.rep g) = cyc ℓ g • V.order.rep g⁻¹ := by
  refine Classical.epsilon_spec
    (p := fun f : V.O →ₗ[ℤ_[ℓ]] V.O => ∀ g : V.H, f (V.order.rep g) = cyc ℓ g • V.order.rep g⁻¹) ?_ g
  obtain ⟨s, hs⟩ := (Finsupp.linearCombination ℤ_[ℓ] V.order.rep).exists_rightInverse_of_surjective
    ((Finsupp.range_linearCombination _).trans V.order.span)
  let L := Finsupp.linearCombination ℤ_[ℓ] fun g : V.H => cyc ℓ g • V.order.rep g⁻¹
  have one (g h : V.H) : V.tr (cyc ℓ g • V.order.rep g⁻¹ * V.order.rep h) =
      cyc ℓ h * V.tr (V.order.rep h⁻¹ * V.order.rep g) := by
    rw [← map_mul, ← V.cyc_mul_tr (h⁻¹ * g), ← mul_assoc, ← map_mul]
    simp
  have all (c) (h : V.H) : V.tr (L c * V.order.rep h) =
      cyc ℓ h * V.tr (V.order.rep h⁻¹ * Finsupp.linearCombination ℤ_[ℓ] V.order.rep c) := by
    induction c using Finsupp.induction_linear with
    | zero => simp
    | add a b x y => simp only [map_add, add_mul, mul_add, x, y]
    | single g c =>
      rw [Finsupp.linearCombination_single, Finsupp.linearCombination_single, smul_mul_assoc, map_smul, one,
        mul_smul_comm, map_smul, mul_smul_comm]
  refine ⟨L ∘ₗ s, fun g => sub_eq_zero.1 (V.isTrace.nondeg _ (V.order_ext (f := V.tr ∘ₗ .mulLeft _ _) (f' := 0) fun h => ?_))⟩
  change V.tr ((L _ - _) * _) = 0
  rw [sub_mul, map_sub, all, one, ← LinearMap.comp_apply _ s, hs, LinearMap.id_apply, sub_self]

theorem involution_rep {σ : GalQ} (h : σ ∈ V.H) : V.dag (V.rep σ) = cyc ℓ σ • V.rep σ⁻¹ := by
  rw [V.rep_eq h, V.rep_eq (inv_mem h), involution_order_rep]; rfl

theorem trace_involution₂ (x : V.O) : V.tr (V.dag x) = V.tr x :=
  V.order_ext (f := V.tr ∘ₗ V.dag) (fun g => by simpa [involution_order_rep] using V.cyc_mul_tr g) x

theorem dagger_dagger₂ (x : V.O) : V.dag (V.dag x) = x :=
  V.order_ext (f := V.dag ∘ₗ V.dag) (f' := .id) (fun g => by simp [involution_order_rep, smul_smul, ← map_mul]) x

theorem dagger_mul₂ (x y : V.O) : V.dag (x * y) = V.dag y * V.dag x := by
  refine V.order_ext (f := V.dag ∘ₗ .mulRight _ y) (f' := .mulLeft _ (V.dag y) ∘ₗ V.dag) (fun g => ?_) x
  refine V.order_ext (f := V.dag ∘ₗ .mulLeft _ (V.order.rep g)) (f' := .mulRight _ (V.dag (V.order.rep g)) ∘ₗ V.dag) (fun h => ?_) y
  change V.dag (_ * _) = V.dag _ * _
  rw [← map_mul, involution_order_rep, involution_order_rep, involution_order_rep]
  simp [smul_smul]

end

def galRep (G : Subgroup GalQ) (S : Finset ℕ) (o : IsOpen (G : Set GalQ)) (large : ∀ {p}, p ∉ S → 3 < p ∧ V.p₀ ≤ p)
    (u : Galois.Unram S G) : GalRep ℤ_[ℓ] V.O where
  G := V.H ⊓ G
  ρ := V.rep
  map_one := V.rep_one
  map_mul _ h _ k := V.rep_mul h.1 k.1
  cont n := by
    have := V.isOpen.isOpenMap_subtype_val _ (Galois.isOpen_level V.order.rep n V.order.continuous)
    filter_upwards [this.mem_nhds (x := 1) ⟨1, one_mem _, rfl⟩, o.mem_nhds G.one_mem] with _ ⟨g, h, e⟩ m
    subst e
    refine ⟨⟨g.2, m⟩, ?_⟩
    rw [V.rep_eq g.2, ← map_one V.order.rep, sub_mem_mults]
    simpa using h
  S := S
  unram v σ n i := by
    obtain ⟨h, e⟩ := V.unramified (v.isPrimeOver i.1) (large n).2 i.toAbs
    exact ⟨⟨h, u v n σ i⟩, V.order.injective (by rw [V.ι_rep h, e, map_one])⟩
  two := by by_contra n; have := large n; omega
  three := by by_contra n; have := large n; omega

def base : GalRep ℤ_[ℓ] V.O := V.galRep ⊤ (.range (V.p₀ + 4)) isOpen_univ (by simp; omega) fun _ _ _ _ => trivial

@[simp] theorem base_G : V.base.G = V.H := inf_top_eq _

end WeightOne

namespace Reference
variable {g : ℕ}

structure Point (V : WeightOne ℓ) (X : Family ℓ g) where
  basic : X.Basic
  x : Fin X.m → Qbar
  on : X.IsPointOfBase x
  S : Finset ℕ
  large {p} : p ∉ S → X.p₀ ≤ p ∧ 3 < p ∧ V.p₀ ≤ p
  integral (v : AlgebraicPrime) : v.p.Prime → v.p ∉ S → ∀ k, v.abs (x k) ≤ 1
  unram : Galois.Unram S (MulAction.stabilizer GalQ x)

theorem isOpen_stabilizer {m : ℕ} (x : Fin m → Qbar) : IsOpen (MulAction.stabilizer GalQ x : Set GalQ) :=
  Subgroup.isOpen_of_mem_nhds _ (g := 1) (eventually_fixed x)

variable (ℓ g) in
def adjoint : Matrix (HomologyBasisIndex g) (HomologyBasisIndex g) ℤ_[ℓ] →ₗ[ℤ_[ℓ]] Matrix (HomologyBasisIndex g) (HomologyBasisIndex g) ℤ_[ℓ] where
  toFun A := -J (Fin g) ℤ_[ℓ] * Aᵀ * J (Fin g) ℤ_[ℓ]
  map_add' _ _ := by simp only [transpose_add, mul_add, add_mul]
  map_smul' _ _ := by simp

namespace Point
variable {V : WeightOne ℓ} {X : Family ℓ g} (A : Point V X)

def G : Subgroup GalQ := V.H ⊓ MulAction.stabilizer GalQ A.x

theorem mem_G {σ : GalQ} : σ ∈ A.G ↔ σ ∈ V.H ∧ σ ∘ A.x = A.x := Iff.rfl

theorem isOpen : IsOpen (A.G : Set GalQ) := V.isOpen.inter (isOpen_stabilizer _)

def galoisRepOverStabilizer : GalRep ℤ_[ℓ] V.O := V.galRep _ A.S (isOpen_stabilizer A.x) (fun h => (A.large h).2) A.unram

def tateModuleGaloisRep : GalRep ℤ_[ℓ] (Matrix (HomologyBasisIndex g) (HomologyBasisIndex g) ℤ_[ℓ]) where
  G := A.G
  ρ σ := X.gal σ A.x
  map_one := A.basic.gal_one A.on
  map_mul σ _ τ h := by rw [A.basic.gal_mul A.on, (A.mem_G.1 h).2]
  cont n := Filter.Eventually.and (A.isOpen.mem_nhds A.G.one_mem) <|
    (A.basic.continuous_gal A.on).tendsto' 1 1 (A.basic.gal_one A.on) ((basis_mults 1).mem_of_mem (i := n) trivial)
  S := A.S
  unram v σ n i := ⟨(A.galoisRepOverStabilizer.unram v σ n i).1,
    A.basic.gal_eq_one (v.isPrimeOver i.1) (A.large n).1 A.on (A.integral v i.1 n) i.toAbs (A.unram v n σ i)⟩
  two := A.galoisRepOverStabilizer.two
  three := A.galoisRepOverStabilizer.three

def rep : GalRep ℤ_[ℓ] (V.O ⊗[ℤ_[ℓ]] Matrix (HomologyBasisIndex g) (HomologyBasisIndex g) ℤ_[ℓ]) where
  G := A.G
  ρ σ := V.rep σ ⊗ₜ X.gal σ A.x
  map_one := by rw [V.rep_one, A.basic.gal_one A.on]; rfl
  map_mul σ h τ k := by
    rw [Algebra.TensorProduct.tmul_mul_tmul]
    exact congrArg₂ _ (V.rep_mul h.1 k.1) (A.tateModuleGaloisRep.map_mul σ h τ k)
  cont n := by
    filter_upwards [A.galoisRepOverStabilizer.cont n, A.tateModuleGaloisRep.cont n] with σ ⟨m, a, ha⟩ ⟨_, b, hb⟩
    refine ⟨m, a ⊗ₜ X.gal σ A.x + 1 ⊗ₜ b, ?_⟩
    simp only [LinearMap.smul_apply, LinearMap.id_apply] at ha hb ⊢
    rw [smul_add, smul_tmul', ← tmul_smul, ha, hb, sub_tmul, tmul_sub]
    exact sub_add_sub_cancel _ _ _
  S := A.S
  unram v σ n i := ⟨(A.galoisRepOverStabilizer.unram v σ n i).1, congrArg₂ (tmul _) (A.galoisRepOverStabilizer.unram v σ n i).2 (A.tateModuleGaloisRep.unram v σ n i).2⟩
  two := A.galoisRepOverStabilizer.two
  three := A.galoisRepOverStabilizer.three

end Point
end Reference
end ShtukaTheory.Abelian
