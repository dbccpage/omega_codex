import Gln.Reciprocity.RegularWeight.PadicHodgeTheory.DeRhamFamilies.CoefficientDescent
import Gln.Reciprocity.RegularWeight.PadicHodgeTheory.DeRhamClasses.FirstOrderPoints
import Gln.Reciprocity.RegularWeight.PadicHodgeTheory.RefinedPoints.Statements
section

open scoped Matrix
open PadicHodge Matrix PowerSeries

set_option linter.unusedSectionVars false

namespace PhiModuleTheory.T
noncomputable section
variable {p : ℕ} [Fact p.Prime]

namespace DualNumberComponents
open FixedFieldOpenStabilizer FamilyPointFixedElements ClearingDenominatorsNorm

section
variable {R R' : Type} [CommRing R] [CommRing R']

def dualComponent (b : Bool) : DualNumber R →+ R :=
  AddMonoidHom.mk' (fun z => cond b z.snd z.fst) (by intro x y; cases b <;> simp)

theorem dualComponent_false (z : DualNumber R) : dualComponent false z = z.fst := rfl

theorem dualComponent_true (z : DualNumber R) : dualComponent true z = z.snd := rfl

theorem dualComponent_inl_mul (b : Bool) (r : R) (z : DualNumber R) :
    dualComponent b (TrivSqZeroExt.inl r * z) = r * dualComponent b z := by
  cases b
  · simp [dualComponent_false]
  · simp [dualComponent_true, TrivSqZeroExt.snd_mul]

theorem dualComponent_inl (b : Bool) (r : R) : dualComponent b (TrivSqZeroExt.inl r : DualNumber R) = cond b 0 r := by
  cases b <;> rfl

theorem dual_ext {z w : DualNumber R} (h : ∀ b, dualComponent b z = dualComponent b w) : z = w :=
  TrivSqZeroExt.ext (h false) (h true)

def dMap (f : R →+* R') : DualNumber R →+* DualNumber R' where
  toFun z := TrivSqZeroExt.inl (f z.fst) + TrivSqZeroExt.inr (f z.snd)
  map_one' := TrivSqZeroExt.ext (by simp) (by simp)
  map_mul' x y := TrivSqZeroExt.ext (by simp) (by simp [TrivSqZeroExt.snd_mul])
  map_zero' := TrivSqZeroExt.ext (by simp) (by simp)
  map_add' x y := TrivSqZeroExt.ext (by simp) (by simp)

theorem dualComponent_dualNumberMap (f : R →+* R') (b : Bool) (z : DualNumber R) : dualComponent b (dMap f z) = f (dualComponent b z) := by
  cases b <;> simp [dualComponent_false, dualComponent_true, dMap]

theorem dMap_inl (f : R →+* R') (r : R) : dMap f (TrivSqZeroExt.inl r) = TrivSqZeroExt.inl (f r) :=
  TrivSqZeroExt.ext (by simp [dMap]) (by simp [dMap])

theorem dMap_inj {f : R →+* R'} (hf : Function.Injective f) : Function.Injective (dMap f) :=
  fun z w h => dual_ext fun b => hf (by rw [← dualComponent_dualNumberMap, ← dualComponent_dualNumberMap, h])

theorem upperBlockMatrix_map {S : Type} [CommRing S] {n : ℕ} (f : R → S) (hf : f 0 = 0)
    (X₀ X₁ : Matrix (Fin n) (Fin n) R) : (upperBlockMatrix X₀ X₁).map f = upperBlockMatrix (X₀.map f) (X₁.map f) := by
  simp only [upperBlockMatrix, Matrix.reindex_apply]
  rw [← Matrix.submatrix_map, Matrix.fromBlocks_map, Matrix.map_zero _ hf]
end

theorem ap_inv (g : Γ p) (x : Qp p) : g (g⁻¹ x) = x := g.apply_symm_apply x

section
variable {Λ : Type} [NormedCommRing Λ] [NormedAlgebra ℂ_[p] Λ]
  {A : Type} [CommRing A] [Algebra ℤ_[p] A] [TopologicalSpace (BdRPlusWithCoefficients p A)]

def IsExplicitExtraction (θ : BdRPlusWithCoefficients p A →+* Λ) {E : PadicCoeffField p} (o : OE E →ₐ[ℤ_[p]] A) (δ : Γ p) {N : ℕ} (b : Fin N → Qp p)
    (y : Λ) (D : ℕ) (a' : Fin N → A) : Prop :=
  ∃ (d K D0 : ℕ) (k : Fin d → Qp p) (a1 : Fin d → A) (cf : Fin d → Fin N → E)
    (cc : Fin d → Fin N → OE E),
    (p : Λ) ^ K * y = ∑ l, algebraMap ℂ_[p] Λ (iq (k l)) * θ (coeffAinfToBdRPlus p A (aR p A (a1 l))) ∧
    (∀ l, δ (k l) = ∑ i, (cf l i : Qp p) * b i) ∧
    (∀ l i, (cc l i : Qp p) = (p : Qp p) ^ D0 * (cf l i : Qp p)) ∧
    D = D0 + K ∧ ∀ i, a' i = ∑ l, o (cc l i) * a1 l

theorem exists_isExplicitExtraction {θ : BdRPlusWithCoefficients p A →+* Λ} {d N : ℕ} {k : Fin d → Qp p} (δ : Γ p) (E : PadicCoeffField p)
    (o : OE E →ₐ[ℤ_[p]] A) {b : Fin N → Qp p} {cf : Fin d → Fin N → E}
    (hcf : ∀ l, δ (k l) = ∑ i, (cf l i : Qp p) * b i) {y : Λ} {w : Fin d → Λ}
    (hy : y = ∑ l, ((k l : Qp p) : ℂ_[p]) • w l)
    (top : ∀ l, ∃ (K : ℕ) (a : A), (p : Λ) ^ K * w l = θ (coeffAinfToBdRPlus p A (aR p A a))) :
    ∃ D a', IsExplicitExtraction θ o δ b y D a' := by
  choose κ a hκ using top
  let K := ∑ l, κ l
  have hK : ∀ l, κ l ≤ K := fun l =>
    Finset.single_le_sum (f := κ) (fun _ _ => Nat.zero_le _) (Finset.mem_univ l)
  let a1 : Fin d → A := fun l => (p : A) ^ (K - κ l) * a l
  have hw : ∀ l, (p : Λ) ^ K * w l = θ (coeffAinfToBdRPlus p A (aR p A (a1 l))) := fun l => by
    simp only [a1, map_mul, map_pow, map_natCast]
    rw [← hκ l, ← mul_assoc, ← pow_add, Nat.sub_add_cancel (hK l)]
  obtain ⟨D0, hD⟩ := clr (fun z : Fin d × Fin N => (cf z.1 z.2 : Qp p))
  refine ⟨D0 + K, fun i => ∑ l, o (cO D0 (cf l i) (hD (l, i))) * a1 l, d, K, D0, k, a1, cf,
    fun l i => cO D0 (cf l i) (hD (l, i)), ?_, hcf, fun l i => rfl, rfl, fun i => rfl⟩
  rw [hy, Finset.mul_sum]
  refine Finset.sum_congr rfl fun l _ => ?_
  rw [← hw, Algebra.smul_def]
  show (p : Λ) ^ K * (algebraMap ℂ_[p] Λ ((k l : Qp p) : ℂ_[p]) * w l) =
    algebraMap ℂ_[p] Λ ((k l : Qp p) : ℂ_[p]) * ((p : Λ) ^ K * w l)
  ring

theorem IsExplicitExtraction.lin {θ : BdRPlusWithCoefficients p A →+* Λ} {E : PadicCoeffField p} {o : OE E →ₐ[ℤ_[p]] A} {δ : Γ p} {N : ℕ}
    {b : Fin N → Qp p} {y : Λ} {D : ℕ} {a' : Fin N → A} (hx : IsExplicitExtraction θ o δ b y D a')
    (φ : Λ →+ ℂ_[p]) (hs : ∀ z u, φ (algebraMap ℂ_[p] Λ z * u) = z * φ u) (χ : A →+ Qp p)
    {β : Γ p} (hβ : FixE E β) (hθ : ∀ a, φ (θ (coeffAinfToBdRPlus p A (aR p A a))) = iq ((β * δ)⁻¹ (χ a)))
    (ho : ∀ (c : OE E) a, χ (o c * a) = (c : Qp p) * χ a) {q : Qp p} (hq : iq q = φ y) :
    (p : Qp p) ^ D * (β * δ) q = ∑ i, χ (a' i) * β (b i) := by
  obtain ⟨d, K, D0, k, a1, cf, cc, h1, hcf, hcc, rfl, ha'⟩ := hx
  have e1 : iq ((p : Qp p) ^ K * q) = iq (∑ l, k l * (β * δ)⁻¹ (χ (a1 l))) := by
    have e2 := congrArg φ h1
    have hp : (p : Λ) ^ K = algebraMap ℂ_[p] Λ (iq ((p : Qp p) ^ K)) := by simp
    rw [hp, hs, ← hq] at e2
    rw [map_mul, e2, map_sum, map_sum]
    refine Finset.sum_congr rfl fun l _ => ?_
    rw [hs, hθ, map_mul]
  have e3 := congrArg (β * δ) (algClosure_to_padicComplex_injective e1)
  simp only [map_mul, map_pow, map_natCast, map_sum, ap_inv] at e3
  have h2 : ∀ l, (β * δ) (k l) = ∑ i, (cf l i : Qp p) * β (b i) := fun l => by
    rw [AlgEquiv.mul_apply, hcf l, map_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [map_mul, hβ _ (cf l i).2]
  rw [pow_add, mul_assoc, e3]
  simp only [h2, ha', map_sum, ho, hcc, Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun l _ => ?_
  ring
end

end DualNumberComponents
end
end PhiModuleTheory.T
end
section

open scoped Matrix
open PadicHodge Matrix PowerSeries

set_option linter.unusedSectionVars false

namespace PhiModuleTheory.T
noncomputable section
variable {p : ℕ} [Fact p.Prime]

namespace FirstOrderPoints
open FixedFieldOpenStabilizer FamilyPointFixedElements DeRhamCriterionEquations DualNumberComponents

section
variable {Λ : Type} [NormedCommRing Λ] [NormedAlgebra ℂ_[p] Λ]
  {A : Type} [CommRing A] [Algebra ℤ_[p] A] [TopologicalSpace (BdRPlusWithCoefficients p A)]

structure IsFirstOrderPoint (θ : BdRPlusWithCoefficients p A →+* Λ) (E : PadicCoeffField p) (y : A →ₐ[ℤ_[p]] DualNumber (OE E)) (δ : Γ p)
    (ev : BdRPlusWithCoefficients p A →+* DualNumber (BdRPlus p)) (eL : Λ →+* DualNumber ℂ_[p]) : Prop where
  th : ∀ b u, thD p (dualComponent b (ev u)) = dualComponent b (eL (θ u))
  j : ∀ c, ev (jD p A c) = TrivSqZeroExt.inl c
  r : ∀ b a, dualComponent b (ev (coeffAinfToBdRPlus p A (aR p A a))) = G.fD p (δ⁻¹ ((dualComponent b (y a) : OE E) : Qp p))
  nrm : ∀ b u, ‖dualComponent b (eL u)‖ ≤ ‖u‖
  alg : ∀ z : ℂ_[p], eL (algebraMap _ _ z) = TrivSqZeroExt.inl z
  eqv : ∀ g : Γ p, (∀ a ∈ E, g (δ⁻¹ a) = δ⁻¹ a) → ∀ b u,
    dualComponent b (ev (gD A g u)) = σDp g (dualComponent b (ev u))

variable {θ : BdRPlusWithCoefficients p A →+* Λ} {E : PadicCoeffField p} {y : A →ₐ[ℤ_[p]] DualNumber (OE E)} {δ : Γ p}
  {ev : BdRPlusWithCoefficients p A →+* DualNumber (BdRPlus p)} {eL : Λ →+* DualNumber ℂ_[p]} {n : ℕ}
  {σ : Γ p → Λ →+* Λ} {ℓ : Λ → BdRPlusWithCoefficients p A}
  {ρ : Γ p → GL (Fin n) A} {U : Subgroup (Γ p)} {γ : Γ p} {M : GL (Fin n) (BdRPlusWithCoefficients p A)}
  {V : Γ p → Matrix (Fin n) (Fin n) (BdRPlusWithCoefficients p A)} {Y : Γ p → Matrix (Fin n) (Fin n) Λ⟦X⟧}
  {Q : Γ p → Matrix (Fin n) (Fin n) (DualNumber (Qp p))⟦X⟧}

theorem IsFirstOrderPoint.equiv (P : IsFirstOrderPoint θ E y δ ev eL) (hs : Function.Surjective θ)
    (hθ : ∀ g u, θ (gD A g u) = σ g (θ u)) {g : Γ p} (hg : g ∈ conjugateFieldStabilizer E δ) (b : Bool) (u : Λ) :
    dualComponent b (eL (σ g u)) = σC g (dualComponent b (eL u)) := by
  obtain ⟨v, rfl⟩ := hs u
  rw [← hθ, ← P.th, P.eqv g (apply_inv_apply_eq_of_mem_stb hg), G.thetaBdR_galois, P.th]

theorem IsFirstOrderPoint.fixed (P : IsFirstOrderPoint θ E y δ ev eL) (F : Fam σ θ ℓ ρ U γ M V Y) {u : Λ} (hu : Fxd σ U u)
    {g : Γ p} (hg : g ∈ StabilizerInter U E δ) (b : Bool) : σC g (dualComponent b (eL u)) = dualComponent b (eL u) := by
  rw [← P.equiv F.dif.surj F.dif.θτ hg.2, hu g hg.1]

theorem IsFirstOrderPoint.alg_of (P : IsFirstOrderPoint θ E y δ ev eL) (F : Fam σ θ ℓ ρ U γ M V Y)
    (hE : FiniteDimensional ℚ_[p] E) {u : Λ} (hu : Fxd σ U u) (b : Bool) :
    ∃ a : Qp p, iq a = dualComponent b (eL u) := by
  obtain ⟨a, -, e⟩ := (tate (p := p) _ (isOpen_stabilizerInter F.psc.op hE δ) (dualComponent b (eL u))).1
    fun g hg => P.fixed F hu hg b
  exact ⟨a, e.symm⟩

theorem IsFirstOrderPoint.exists_dualNumber_algebraic_of_fixed (P : IsFirstOrderPoint θ E y δ ev eL) (F : Fam σ θ ℓ ρ U γ M V Y)
    (hE : FiniteDimensional ℚ_[p] E) {u : Λ} (hu : Fxd σ U u) :
    ∃ a : DualNumber (Qp p), dMap iq a = eL u := by
  obtain ⟨a0, h0⟩ := P.alg_of F hE hu false
  obtain ⟨a1, h1⟩ := P.alg_of F hE hu true
  refine ⟨TrivSqZeroExt.inl a0 + TrivSqZeroExt.inr a1, dual_ext fun b => ?_⟩
  rw [dualComponent_dualNumberMap]
  cases b
  · rw [← h0]
    simp [dualComponent_false]
  · rw [← h1]
    simp [dualComponent_true]

def IsDualNumberImage (U : Subgroup (Γ p)) (eL : Λ →+* DualNumber ℂ_[p]) (Y : Γ p → Matrix (Fin n) (Fin n) Λ⟦X⟧)
    (Q : Γ p → Matrix (Fin n) (Fin n) (DualNumber (Qp p))⟦X⟧) : Prop :=
  ∀ g ∈ U, ∀ κ i k, dMap iq (coeff κ (Q g i k)) = eL (coeff κ (Y g i k))

theorem exists_isDualNumberImage (P : IsFirstOrderPoint θ E y δ ev eL) (F : Fam σ θ ℓ ρ U γ M V Y) (hE : FiniteDimensional ℚ_[p] E) :
    ∃ Q, IsDualNumberImage U eL Y Q := by
  have h : ∀ (g : Γ p) (i k : Fin n) (κ : ℕ), ∃ a : DualNumber (Qp p),
      g ∈ U → dMap iq a = eL (coeff κ (Y g i k)) := fun g i k κ => by
    by_cases hg : g ∈ U
    · obtain ⟨a, ha⟩ := P.exists_dualNumber_algebraic_of_fixed F hE (F.fx g hg κ i k)
      exact ⟨a, fun _ => ha⟩
    · exact ⟨0, fun h => absurd h hg⟩
  choose a ha using h
  exact ⟨fun g i k => PowerSeries.mk (a g i k), fun g hg κ i k => by
    simpa using ha g i k κ hg⟩

theorem IsDualNumberImage.map_eq (R : IsDualNumberImage U eL Y Q) {g : Γ p} (hg : g ∈ U) :
    (Q g).map (PowerSeries.map (dMap iq)) = (Y g).map (PowerSeries.map eL) := by
  refine Matrix.ext fun i k => PowerSeries.ext fun κ => ?_
  simpa [coeff_map] using R g hg κ i k

abbrev dualCyclotomicUnit (g : Γ p) : (DualNumber (Qp p))ˣ :=
  Units.map (algebraMap (Qp p) (DualNumber (Qp p))).toMonoidHom (epsL g)

theorem map_cyclotomicUnit_dualNumber (P : IsFirstOrderPoint θ E y δ ev eL) (g : Γ p) :
    Units.map (eL : Λ →* DualNumber ℂ_[p]) (chU Λ g) =
      Units.map (dMap (iq (p := p)) : DualNumber (Qp p) →* DualNumber ℂ_[p]) (dualCyclotomicUnit g) := by
  apply Units.ext
  change eL (((algebraMap ℂ_[p] Λ).comp (algebraMap (Qp p) ℂ_[p])) (epsL g : Qp p)) =
    dMap iq (algebraMap (Qp p) (DualNumber (Qp p)) (epsL g : Qp p))
  rw [RingHom.comp_apply, P.alg, TrivSqZeroExt.algebraMap_eq_inl, dMap_inl]
  rfl

theorem IsFirstOrderPoint.eqn_eq (P : IsFirstOrderPoint θ E y δ ev eL) (F : Fam σ θ ℓ ρ U γ M V Y) (R : IsDualNumberImage U eL Y Q) (a : ℤ)
    (k : ℕ) (z : (Fin n × Fin n) ⊕ (Fin n × Fin n × Fin k × Fin k)) :
    dMap iq (eqn (Q γ) (dualCyclotomicUnit γ) a k z) = eL (eqn (Y γ) (chU Λ γ) a k z) := by
  rw [eqn_map, eqn_map, R.map_eq F.psc.mem, map_cyclotomicUnit_dualNumber P]

theorem IsFirstOrderPoint.ev_ell (P : IsFirstOrderPoint θ E y δ ev eL) (F : Fam σ θ ℓ ρ U γ M V Y) (hE : FiniteDimensional ℚ_[p] E)
    {u : Λ} (hu : Fxd σ U u) (b : Bool) {q : Qp p} (hq : iq q = dualComponent b (eL u)) :
    dualComponent b (ev (ℓ u)) = G.fD p q := by
  have hs := F.dif.sec U F.psc.op u hu
  have hfix : ∀ g ∈ StabilizerInter U E δ, g q = q := fun g hg => by
    apply algClosure_to_padicComplex_injective
    rw [iq_galois_equivariant, hq, P.fixed F hu hg b]
  rw [← sub_eq_zero]
  refine bdRPlus_eq_zero_of_fixed_of_theta_eq_zero _ (isOpen_stabilizerInter F.psc.op hE δ) _ (fun g hg => ?_) ?_
  · rw [map_sub, ← P.eqv g (apply_inv_apply_eq_of_mem_stb hg.2), hs.2 g hg.1, G.galois_algClosureToBdRPlus, hfix g hg]
  · rw [map_sub, P.th, hs.1, G.thetaBdR_algClosureToBdRPlus, ← hq]
    exact sub_eq_zero.2 rfl

end
end FirstOrderPoints
end
end PhiModuleTheory.T
end
section

open scoped Matrix
open PadicHodge Matrix PowerSeries

set_option linter.unusedSectionVars false

namespace PhiModuleTheory.T
noncomputable section
variable {p : ℕ} [Fact p.Prime]

namespace DualNumberBlockEntries
open FixedFieldOpenStabilizer FamilyPointFixedElements DeRhamCriterionEquations DualNumberComponents FirstOrderPoints

section
variable {R : Type} [CommRing R] {n : ℕ}

theorem dualNumberBlockMatrix_entry_cases (i j : Fin (n + n)) :
    (∀ Z : Matrix (Fin n) (Fin n) (DualNumber R), dualNumberBlockMatrix Z i j = 0) ∨
      ∃ (s t : Fin n) (b : Bool), ∀ Z : Matrix (Fin n) (Fin n) (DualNumber R), dualNumberBlockMatrix Z i j = dualComponent b (Z s t) := by
  obtain ⟨s, rfl⟩ := finSumFinEquiv.surjective i
  obtain ⟨t, rfl⟩ := finSumFinEquiv.surjective j
  simp only [dualNumberBlockMatrix, upperBlockMatrix, Matrix.reindex_apply, Matrix.submatrix_apply, Equiv.symm_apply_apply]
  rcases s with s | s <;> rcases t with t | t
  · exact Or.inr ⟨s, t, false, fun Z => by simp [dualComponent_false]⟩
  · exact Or.inr ⟨s, t, true, fun Z => by simp [dualComponent_true]⟩
  · exact Or.inl fun Z => by simp
  · exact Or.inr ⟨s, t, false, fun Z => by simp [dualComponent_false]⟩

theorem upperBlockMatrix_sub (X₀ X₁ Y₀ Y₁ : Matrix (Fin n) (Fin n) R) :
    upperBlockMatrix X₀ X₁ - upperBlockMatrix Y₀ Y₁ = upperBlockMatrix (X₀ - Y₀) (X₁ - Y₁) := by
  ext i j
  simp only [upperBlockMatrix, Matrix.reindex_apply, Matrix.submatrix_apply, Matrix.sub_apply]
  generalize finSumFinEquiv.symm i = s
  generalize finSumFinEquiv.symm j = t
  rcases s with s | s <;> rcases t with t | t <;> simp

theorem dualNumberBlockMatrix_sub (Z Z' : Matrix (Fin n) (Fin n) (DualNumber R)) : dualNumberBlockMatrix (Z - Z') = dualNumberBlockMatrix Z - dualNumberBlockMatrix Z' := by
  simp only [dualNumberBlockMatrix, upperBlockMatrix_sub]
  congr 1

theorem dualSeriesBlockMatrix_map_coeff (W : Matrix (Fin n) (Fin n) (DualNumber R)⟦X⟧) (k : ℕ) :
    (dualSeriesBlockMatrix W).map (coeff k) = dualNumberBlockMatrix (W.map (coeff k)) := by
  simp only [dualSeriesBlockMatrix, dualNumberBlockMatrix]
  rw [upperBlockMatrix_map _ (map_zero _)]
  congr 1 <;> ext i j <;> simp [coeff_mk]

theorem dualSeriesBlockMatrix_map_constantCoeff (W : Matrix (Fin n) (Fin n) (DualNumber R)⟦X⟧) :
    (dualSeriesBlockMatrix W).map constantCoeff = dualNumberBlockMatrix (W.map constantCoeff) := by
  have h := dualSeriesBlockMatrix_map_coeff W 0
  simp only [coeff_zero_eq_constantCoeff] at h
  exact h
end

section
variable {Λ : Type} [NormedCommRing Λ] [NormedAlgebra ℂ_[p] Λ]
  {A : Type} [CommRing A] [Algebra ℤ_[p] A] [TopologicalSpace (BdRPlusWithCoefficients p A)]
  {θ : BdRPlusWithCoefficients p A →+* Λ} {E : PadicCoeffField p} {y : A →ₐ[ℤ_[p]] DualNumber (OE E)} {δ : Γ p}
  {ev : BdRPlusWithCoefficients p A →+* DualNumber (BdRPlus p)} {eL : Λ →+* DualNumber ℂ_[p]} {n : ℕ}
  {σ : Γ p → Λ →+* Λ} {ℓ : Λ → BdRPlusWithCoefficients p A}
  {ρ : Γ p → GL (Fin n) A} {U : Subgroup (Γ p)} {γ : Γ p} {M : GL (Fin n) (BdRPlusWithCoefficients p A)}
  {V : Γ p → Matrix (Fin n) (Fin n) (BdRPlusWithCoefficients p A)} {Y : Γ p → Matrix (Fin n) (Fin n) Λ⟦X⟧}
  {Q : Γ p → Matrix (Fin n) (Fin n) (DualNumber (Qp p))⟦X⟧}

theorem IsFirstOrderPoint.ev_V (P : IsFirstOrderPoint θ E y δ ev eL) (F : Fam σ θ ℓ ρ U γ M V Y) (hE : FiniteDimensional ℚ_[p] E)
    (R : IsDualNumberImage U eL Y Q) {e : (Qp p)⟦X⟧ →+* BdRPlus p} (he : IsEv p e) {g : Γ p} (hg : g ∈ U)
    (i k : Fin n) (b : Bool) :
    dualComponent b (ev (V g i k)) = e (mk fun κ => dualComponent b (coeff κ (Q g i k))) := by
  refine he.2.1 _ _ fun κ => ?_
  obtain ⟨c, hc⟩ := F.ex g hg i k κ
  refine ⟨dualComponent b (ev c), ?_⟩
  have h1 := congrArg (fun u => dualComponent b (ev u)) hc
  simp only [map_sub, map_sum, map_mul, map_pow, P.j] at h1
  have e2 : ∀ j ∈ Finset.range κ,
      dualComponent b (ev (ℓ (coeff j (Y g i k))) * TrivSqZeroExt.inl (W.tD p) ^ j) =
        G.fD p (coeff j (mk fun κ => dualComponent b (coeff κ (Q g i k)))) * W.tD p ^ j := fun j _ => by
    rw [TrivSqZeroExt.inl_pow, mul_comm, dualComponent_inl_mul, coeff_mk,
      IsFirstOrderPoint.ev_ell P F hE (F.fx g hg j i k) b (by rw [← dualComponent_dualNumberMap, R g hg j i k]), mul_comm]
  rw [Finset.sum_congr rfl e2, TrivSqZeroExt.inl_pow, dualComponent_inl_mul] at h1
  exact h1

theorem dualSeriesMatrix_map_injective : Function.Injective fun Z : Matrix (Fin n) (Fin n) (DualNumber (Qp p))⟦X⟧ =>
    Z.map (PowerSeries.map (dMap (iq (p := p)))) :=
  Matrix.map_injective (PowerSeries.map_injective _ (dMap_inj algClosure_to_padicComplex_injective))

theorem matrix_map_rescale_map₂ {S S' : Type} [CommRing S] [CommRing S'] (f : S →+* S') (u : S)
    (Z : Matrix (Fin n) (Fin n) S⟦X⟧) :
    (Z.map (rescale u)).map (PowerSeries.map f) = (Z.map (PowerSeries.map f)).map (rescale (f u)) := by
  refine Matrix.ext fun i k => ?_
  simp only [Matrix.map_apply]
  exact PowerSeriesVectorOperators.map_rescale f u _

theorem IsDualNumberImage.mul (P : IsFirstOrderPoint θ E y δ ev eL) (F : Fam σ θ ℓ ρ U γ M V Y) (R : IsDualNumberImage U eL Y Q) {g h : Γ p}
    (hg : g ∈ U) (hh : h ∈ U) :
    Q (g * h) = Q g * (Q h).map (rescale (dualCyclotomicUnit g : DualNumber (Qp p))) := by
  apply dualSeriesMatrix_map_injective
  have e : eL (chU Λ g : Λ) = dMap iq (dualCyclotomicUnit g : DualNumber (Qp p)) := congrArg Units.val (map_cyclotomicUnit_dualNumber P g)
  simp only
  rw [R.map_eq (U.mul_mem hg hh), F.psc.mul g hg h hh, Matrix.map_mul, Matrix.map_mul, R.map_eq hg,
    matrix_map_rescale_map₂, matrix_map_rescale_map₂, R.map_eq hh, e]

theorem IsDualNumberImage.inf (F : Fam σ θ ℓ ρ U γ M V Y) (R : IsDualNumberImage U eL Y Q) {h : Γ p} (hh : h ∈ CyclotomicKernelSubgroup₃ U) :
    Q h = 1 := by
  apply dualSeriesMatrix_map_injective
  simp only
  rw [R.map_eq (cyclotomicKernelSubgroup_le₂ U hh), F.psc.inf h hh, Matrix.map_one _ (map_zero _) (map_one _),
    Matrix.map_one _ (map_zero _) (map_one _)]

theorem dualCyclotomicUnit_val (g : Γ p) : (dualCyclotomicUnit g : DualNumber (Qp p)) = TrivSqZeroExt.inl (epsL g : Qp p) := by
  change algebraMap (Qp p) (DualNumber (Qp p)) (epsL g : Qp p) = _
  rw [TrivSqZeroExt.algebraMap_eq_inl]

theorem IsFirstOrderPoint.cont (P : IsFirstOrderPoint θ E y δ ev eL) {f : Γ p → Λ} {S : Set (Γ p)} (hf : ContinuousOn f S)
    (b : Bool) : ContinuousOn (fun g => dualComponent b (eL (f g))) S := by
  have h1 : Continuous fun u => dualComponent b (eL u) :=
    AddMonoidHomClass.continuous_of_bound ((dualComponent b).comp eL.toAddMonoidHom) 1 fun u => by
      simpa using P.nrm b u
  exact h1.comp_continuousOn hf

theorem coeff_blk (k : ℕ) (i j : Fin (n + n)) (Z : Matrix (Fin n) (Fin n) (DualNumber (Qp p))⟦X⟧) :
    coeff k (dualSeriesBlockMatrix Z i j) = dualNumberBlockMatrix (Z.map (coeff k)) i j := by
  rw [← dualSeriesBlockMatrix_map_coeff]
  rfl

end
end DualNumberBlockEntries
end
end PhiModuleTheory.T
end
section

open scoped Matrix
open PadicHodge Matrix PowerSeries

set_option linter.unusedSectionVars false

namespace PhiModuleTheory.T
noncomputable section
variable {p : ℕ} [Fact p.Prime]

namespace DualNumberBlockUnits
open FixedFieldOpenStabilizer FamilyPointFixedElements DeRhamCriterionEquations DualNumberComponents FirstOrderPoints DualNumberBlockEntries

section
variable {Λ : Type} [NormedCommRing Λ] [NormedAlgebra ℂ_[p] Λ]
  {A : Type} [CommRing A] [Algebra ℤ_[p] A] [TopologicalSpace (BdRPlusWithCoefficients p A)]
  {θ : BdRPlusWithCoefficients p A →+* Λ} {E : PadicCoeffField p} {y : A →ₐ[ℤ_[p]] DualNumber (OE E)} {δ : Γ p}
  {ev : BdRPlusWithCoefficients p A →+* DualNumber (BdRPlus p)} {eL : Λ →+* DualNumber ℂ_[p]} {n : ℕ}
  {σ : Γ p → Λ →+* Λ} {ℓ : Λ → BdRPlusWithCoefficients p A}
  {ρ : Γ p → GL (Fin n) A} {U : Subgroup (Γ p)} {γ : Γ p} {M : GL (Fin n) (BdRPlusWithCoefficients p A)}
  {V : Γ p → Matrix (Fin n) (Fin n) (BdRPlusWithCoefficients p A)} {Y : Γ p → Matrix (Fin n) (Fin n) Λ⟦X⟧}
  {Q : Γ p → Matrix (Fin n) (Fin n) (DualNumber (Qp p))⟦X⟧}

theorem IsFirstOrderPoint.psc (BL : DualNumberBlockProperties) (P : IsFirstOrderPoint θ E y δ ev eL) (F : Fam σ θ ℓ ρ U γ M V Y) (R : IsDualNumberImage U eL Y Q) :
    IsPowerSeriesCocycle U γ epsL fun g => dualSeriesBlockMatrix (Q g) where
  op := F.psc.op
  mem := F.psc.mem
  ne := F.psc.ne
  two := F.psc.two
  gen := F.psc.gen
  mul g hg h hh := by
    rw [DualNumberBlockEntries.IsDualNumberImage.mul P F R hg hh, BL.mulP, dualCyclotomicUnit_val, BL.res]
  inf h hh := by
    rw [DualNumberBlockEntries.IsDualNumberImage.inf F R hh, BL.oneP]
  cont k i j := by
    simp only [coeff_blk]
    rcases dualNumberBlockMatrix_entry_cases (R := Qp p) i j with h0 | ⟨s, t, b, h1⟩
    · simp only [h0]
      exact continuousOn_const
    · simp only [h1, Matrix.map_apply]
      have h3 : Isometry (iq (p := p)) := AddMonoidHomClass.isometry_of_norm _ fun a =>
        PadicComplex.norm_extends p a
      refine (h3.isEmbedding.isInducing.continuousOn_iff).2
        ((DualNumberBlockEntries.IsFirstOrderPoint.cont P (F.psc.cont k s t) b).congr fun g hg => ?_)
      simp only [Function.comp_apply]
      rw [← dualComponent_dualNumberMap, R g hg k s t]
  sm g hg i j := by
    have hc : (dualSeriesBlockMatrix (Q g)).map constantCoeff - 1 = dualNumberBlockMatrix ((Q g).map constantCoeff - 1) := by
      rw [dualSeriesBlockMatrix_map_constantCoeff, dualNumberBlockMatrix_sub, BL.oneD]
    rw [hc]
    rcases dualNumberBlockMatrix_entry_cases (R := Qp p) i j with h0 | ⟨s, t, b, h1⟩
    · rw [h0, norm_zero]
      positivity
    · rw [h1]
      have key : dMap iq (((Q g).map constantCoeff - 1) s t) =
          eL (((Y g).map constantCoeff - 1) s t) := by
        simp only [Matrix.sub_apply, Matrix.map_apply, map_sub, ← coeff_zero_eq_constantCoeff_apply,
          R g hg 0 s t]
        congr 1
        rcases eq_or_ne s t with rfl | hst
        · simp
        · simp [Matrix.one_apply_ne hst]
      have h4 : ‖iq (dualComponent b (((Q g).map constantCoeff - 1) s t))‖ =
          ‖dualComponent b (((Q g).map constantCoeff - 1) s t)‖ := PadicComplex.norm_extends p _
      rw [← h4, ← dualComponent_dualNumberMap, key]
      exact (P.nrm b _).trans (F.psc.sm g hg s t)

theorem IsFirstOrderPoint.cof (P : IsFirstOrderPoint θ E y δ ev eL) (F : Fam σ θ ℓ ρ U γ M V Y) (R : IsDualNumberImage U eL Y Q) {g : Γ p}
    (hg : g ∈ U) : CoF (StabilizerInter U E δ) (dualSeriesBlockMatrix (Q g)) := fun z hz κ i j => by
  rw [coeff_blk]
  rcases dualNumberBlockMatrix_entry_cases (R := Qp p) i j with h0 | ⟨s, t, b, h1⟩
  · rw [h0, map_zero]
  · rw [h1, Matrix.map_apply]
    apply algClosure_to_padicComplex_injective
    rw [iq_galois_equivariant, ← dualComponent_dualNumberMap, R g hg κ s t, P.fixed F (F.fx g hg κ s t) hz b]

def dualNumberBlockGL (BL : DualNumberBlockProperties) (ev : BdRPlusWithCoefficients p A →+* DualNumber (BdRPlus p)) (M : GL (Fin n) (BdRPlusWithCoefficients p A)) :
    GL (Fin (n + n)) (BdRPlus p) :=
  ⟨dualNumberBlockMatrix (M.val.map ev), dualNumberBlockMatrix (M⁻¹.val.map ev),
    by rw [← BL.mulD, ← Matrix.map_mul, Units.mul_inv, Matrix.map_one _ (map_zero _) (map_one _), BL.oneD],
    by rw [← BL.mulD, ← Matrix.map_mul, Units.inv_mul, Matrix.map_one _ (map_zero _) (map_one _), BL.oneD]⟩

def HasDualBlockForm (y : A →ₐ[ℤ_[p]] DualNumber (OE E)) (ρ : Γ p → GL (Fin n) A) (B : LRep p (n + n)) (g : Γ p) :
    Prop :=
  (B g).val = upperBlockMatrix (((ρ g).val.map (PeriodModule.prE E ∘ y)).map (OE E).val)
    (((ρ g).val.map (PeriodModule.epsP ∘ y)).map (OE E).val)

theorem IsFirstOrderPoint.crit_eq (BL : DualNumberBlockProperties) (P : IsFirstOrderPoint θ E y δ ev eL) (F : Fam σ θ ℓ ρ U γ M V Y)
    (hE : FiniteDimensional ℚ_[p] E) (R : IsDualNumberImage U eL Y Q) {e : (Qp p)⟦X⟧ →+* BdRPlus p} (he : IsEv p e)
    {B : LRep p (n + n)} {g : Γ p} (hg : g ∈ StabilizerInter U E δ) (hB : HasDualBlockForm y ρ B g) :
    (B g).val.map (fun x => G.fD p (δ⁻¹ x)) * (dualNumberBlockGL BL ev M).val.map (σDp g) =
      (dualNumberBlockGL BL ev M).val * (dualSeriesBlockMatrix (Q g)).map e := by
  have h := congrArg (fun Z => dualNumberBlockMatrix (Z.map ev)) (F.eq g hg.1)
  simp only [Matrix.map_mul, BL.mulD] at h
  have h1 : dualNumberBlockMatrix (((ρ g).val.map fun a => coeffAinfToBdRPlus p A (aR p A a)).map ev) =
      (B g).val.map (fun x => G.fD p (δ⁻¹ x)) := by
    rw [hB, upperBlockMatrix_map _ (by simp)]
    simp only [dualNumberBlockMatrix]
    congr 1 <;> ext i k
    · exact P.r false _
    · exact P.r true _
  have h2 : dualNumberBlockMatrix ((M.val.map (gD A g)).map ev) = (dualNumberBlockMatrix (M.val.map ev)).map (σDp g) := by
    simp only [dualNumberBlockMatrix]
    rw [upperBlockMatrix_map _ (map_zero _)]
    congr 1 <;> ext i k
    · exact P.eqv g (apply_inv_apply_eq_of_mem_stb hg.2) false _
    · exact P.eqv g (apply_inv_apply_eq_of_mem_stb hg.2) true _
  have h3 : dualNumberBlockMatrix ((V g).map ev) = (dualSeriesBlockMatrix (Q g)).map e := by
    simp only [dualNumberBlockMatrix, dualSeriesBlockMatrix]
    rw [upperBlockMatrix_map _ (map_zero _)]
    congr 1 <;> ext i k
    · exact DualNumberBlockEntries.IsFirstOrderPoint.ev_V P F hE R he hg.1 i k false
    · exact DualNumberBlockEntries.IsFirstOrderPoint.ev_V P F hE R he hg.1 i k true
  rw [h1, h2, h3] at h
  exact h

theorem IsFirstOrderPoint.crit (BL : DualNumberBlockProperties) (hC : EigenbasisCriterionAtPoint p) (P : IsFirstOrderPoint θ E y δ ev eL) (F : Fam σ θ ℓ ρ U γ M V Y)
    (hE : FiniteDimensional ℚ_[p] E) (R : IsDualNumberImage U eL Y Q) {e : (Qp p)⟦X⟧ →+* BdRPlus p} (he : IsEv p e)
    {H : Subgroup (Γ p)} (hH : IsOpen (H : Set (Γ p))) {B : LRep p (n + n)}
    (hB : ∀ g ∈ H, HasDualBlockForm y ρ B g) (a : ℤ) (k : ℕ) :
    (∃ w : Fin (n + n) → ℤ, (∀ l, a ≤ w l ∧ w l < a + k) ∧ DBs B δ w) ↔
      ∀ z, eqn (dualSeriesBlockMatrix (Q γ)) (epsL γ) a k z = 0 :=
  hC (n + n) U (StabilizerInter U E δ ⊓ H) (StabilizerInter U E δ) γ (fun g => dualSeriesBlockMatrix (Q g)) e B δ (dualNumberBlockGL BL ev M) a k he
    (IsFirstOrderPoint.psc BL P F R) ((isOpen_stabilizerInter F.psc.op hE δ).inter hH) (fun _ hg => hg.1.1)
    (isOpen_stabilizerInter F.psc.op hE δ) (fun _ hg => IsFirstOrderPoint.cof P F R hg)
    fun _ hg => IsFirstOrderPoint.crit_eq BL P F hE R he hg.1 (hB _ hg.2)

end
end DualNumberBlockUnits
end
end PhiModuleTheory.T
end
section

open scoped Matrix Topology
open PadicHodge Matrix PowerSeries Filter

set_option linter.unusedSectionVars false

namespace PhiModuleTheory.T
noncomputable section
variable {p : ℕ} [Fact p.Prime]

namespace FirstOrderBlockRep
open FixedFieldOpenStabilizer FamilyPointFixedElements DeRhamCriterionEquations ClearingDenominatorsNorm SenFamilyExistence DualNumberComponents FirstOrderPoints DualNumberBlockEntries DualNumberBlockUnits

theorem dualComponent_natCast_mul {R : Type} [CommRing R] (b : Bool) (m : ℕ) (z : DualNumber R) :
    dualComponent b ((m : DualNumber R) * z) = m * dualComponent b z := by
  cases b
  · simp [dualComponent_false]
  · simp [dualComponent_true, TrivSqZeroExt.snd_mul]

section
variable {Λ : Type} [NormedCommRing Λ] [NormedAlgebra ℂ_[p] Λ]
  {A : Type} [CommRing A] [Algebra ℤ_[p] A] [TopologicalSpace (BdRPlusWithCoefficients p A)]
  {θ : BdRPlusWithCoefficients p A →+* Λ} {E : PadicCoeffField p} {y : A →ₐ[ℤ_[p]] DualNumber (OE E)} {δ : Γ p}
  {ev : BdRPlusWithCoefficients p A →+* DualNumber (BdRPlus p)} {eL : Λ →+* DualNumber ℂ_[p]} {n : ℕ}
  {H : Subgroup (Γ p)} {ρ : Γ p → GL (Fin n) A}

theorem isFirstOrderPoint_mk
    (h1 : ∀ u, thD p (ev u).fst = (eL (θ u)).fst ∧ thD p (ev u).snd = (eL (θ u)).snd)
    (h2 : ∀ c, ev (jD p A c) = TrivSqZeroExt.inl c)
    (h3 : ∀ a, (ev (coeffAinfToBdRPlus p A (aR p A a))).fst = G.fD p (δ⁻¹ ((y a).fst : OE E)) ∧
      (ev (coeffAinfToBdRPlus p A (aR p A a))).snd = G.fD p (δ⁻¹ ((y a).snd : OE E)))
    (h4 : ∀ u, ‖(eL u).fst‖ ≤ ‖u‖ ∧ ‖(eL u).snd‖ ≤ ‖u‖)
    (h5 : ∀ z : ℂ_[p], eL (algebraMap _ _ z) = TrivSqZeroExt.inl z)
    (h6 : ∀ g : Γ p, (∀ a ∈ E, g (δ⁻¹ a) = δ⁻¹ a) → ∀ u,
      (ev (gD A g u)).fst = σDp g (ev u).fst ∧ (ev (gD A g u)).snd = σDp g (ev u).snd) :
    IsFirstOrderPoint θ E y δ ev eL where
  th b u := by cases b; exacts [(h1 u).1, (h1 u).2]
  j := h2
  r b a := by cases b; exacts [(h3 a).1, (h3 a).2]
  nrm b u := by cases b; exacts [(h4 u).1, (h4 u).2]
  alg := h5
  eqv g hg b u := by cases b; exacts [(h6 g hg u).1, (h6 g hg u).2]

theorem cont_chi (hh : BreuilKisin.Hom H ρ) (hc : BreuilKisin.IsPadicContinuousAtOne H ρ) (χ : A →+ Qp p)
    (hχ : ∀ (k : ℕ) c, ‖χ ((p : A) ^ k * c)‖ ≤ (p : ℝ)⁻¹ ^ k) (s t : Fin n) :
    ContinuousOn (fun g => χ ((ρ g).val s t)) H := by
  intro g hg
  refine Metric.continuousWithinAt_iff'.2 fun ε hε => ?_
  have hp : (1 : ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).one_lt
  obtain ⟨k, hk⟩ := exists_pow_lt_of_lt_one hε (inv_lt_one_of_one_lt₀ hp)
  filter_upwards [ev_dvd hh hc hg k] with h hd
  obtain ⟨c, hc'⟩ := hd s t
  rw [dist_eq_norm, ← map_sub, hc']
  exact (hχ k c).trans_lt hk

def pointDualComponent (y : A →ₐ[ℤ_[p]] DualNumber (OE E)) (b : Bool) : A →+ Qp p :=
  (OE E).val.toRingHom.toAddMonoidHom.comp ((dualComponent b).comp y.toRingHom.toAddMonoidHom)

theorem pointDualComponent_apply (b : Bool) (a : A) : pointDualComponent y b a = ((dualComponent b (y a) : OE E) : Qp p) := rfl

theorem norm_pointDualComponent_pow_mul_le (b : Bool) (k : ℕ) (c : A) : ‖pointDualComponent y b ((p : A) ^ k * c)‖ ≤ (p : ℝ)⁻¹ ^ k := by
  have e : pointDualComponent y b ((p : A) ^ k * c) = (p : Qp p) ^ k * pointDualComponent y b c := by
    rw [pointDualComponent_apply, pointDualComponent_apply, map_mul, map_pow, map_natCast, ← Nat.cast_pow, dualComponent_natCast_mul]
    simp
  rw [e, norm_mul, norm_pow, algClosure_norm_prime]
  have h1 : ‖pointDualComponent y b c‖ ≤ 1 := (dualComponent b (y c)).2.2
  have h2 : 0 ≤ (p : ℝ)⁻¹ ^ k := by positivity
  nlinarith [norm_nonneg (pointDualComponent y b c)]
end

section
variable {Λ : Type} [NormedCommRing Λ] [NormedAlgebra ℂ_[p] Λ]
  {A : Type} [CommRing A] [Algebra ℤ_[p] A] [TopologicalSpace (BdRPlusWithCoefficients p A)]
  {θ : BdRPlusWithCoefficients p A →+* Λ} {E E' : PadicCoeffField p} {y : A →ₐ[ℤ_[p]] DualNumber (OE E')} {δ : Γ p}
  {ev : BdRPlusWithCoefficients p A →+* DualNumber (BdRPlus p)} {eL : Λ →+* DualNumber ℂ_[p]} {n : ℕ}
  {H : Subgroup (Γ p)} {ρ : Γ p → GL (Fin n) A}
  {σ : Γ p → Λ →+* Λ} {ℓ : Λ → BdRPlusWithCoefficients p A} {U : Subgroup (Γ p)} {γ : Γ p} {M : GL (Fin n) (BdRPlusWithCoefficients p A)}
  {V : Γ p → Matrix (Fin n) (Fin n) (BdRPlusWithCoefficients p A)} {Y : Γ p → Matrix (Fin n) (Fin n) Λ⟦X⟧}

theorem eq_dualNumberBlockMatrix_of_hasDualBlockForm {B : LRep p (n + n)} {g : Γ p} (hB : HasDualBlockForm y ρ B g) :
    (B g).val = dualNumberBlockMatrix ((ρ g).val.map ((dMap (OE E').val.toRingHom).comp y.toRingHom)) := by
  rw [hB]
  simp only [dualNumberBlockMatrix]
  congr 1 <;> ext i j <;> simp [dMap, PeriodModule.epsP]

theorem isRep_of_hasDualBlockForm (BL : DualNumberBlockProperties) (hH : IsOpen (H : Set (Γ p))) (hh : BreuilKisin.Hom H ρ) (hc : BreuilKisin.IsPadicContinuousAtOne H ρ)
    {B : LRep p (n + n)} (hB : ∀ g ∈ H, HasDualBlockForm y ρ B g) : IsRepL H B := by
  refine ⟨hH, fun a ha b hb => Units.ext ?_, ?_⟩
  · rw [Units.val_mul, eq_dualNumberBlockMatrix_of_hasDualBlockForm (hB _ (H.mul_mem ha hb)), eq_dualNumberBlockMatrix_of_hasDualBlockForm (hB a ha), eq_dualNumberBlockMatrix_of_hasDualBlockForm (hB b hb), ← BL.mulD,
      ← Matrix.map_mul, hh a ha b hb, Units.val_mul]
  · refine ContinuousOn.congr (f := fun g =>
      dualNumberBlockMatrix ((ρ g).val.map ((dMap (OE E').val.toRingHom).comp y.toRingHom))) ?_
      fun g hg => eq_dualNumberBlockMatrix_of_hasDualBlockForm (hB g hg)
    refine continuousOn_pi.2 fun i => continuousOn_pi.2 fun j => ?_
    rcases dualNumberBlockMatrix_entry_cases (R := Qp p) i j with h0 | ⟨s, t, b, h1⟩
    · simp only [h0]
      exact continuousOn_const
    · simp only [h1, Matrix.map_apply, RingHom.comp_apply, dualComponent_dualNumberMap]
      exact cont_chi hh hc (pointDualComponent y b) (norm_pointDualComponent_pow_mul_le b) s t

theorem kill (P : IsFirstOrderPoint θ E' y δ ev eL) (F : Fam σ θ ℓ ρ U γ M V Y) (hE : FiniteDimensional ℚ_[p] E')
    {o : OE E →ₐ[ℤ_[p]] A} {h : E ≤ E'} (hyo : y.comp o = (PeriodModule.inE E').comp (inc h)) {u : Λ}
    (hu : Fxd σ U u) {N D : ℕ} {b' : Fin N → Qp p} {a' : Fin N → A} (hx : IsExplicitExtraction θ o δ b' u D a')
    (h0 : ∀ i, y (a' i) = 0) : eL u = 0 := by
  refine dual_ext fun b => ?_
  obtain ⟨q, hq⟩ := P.alg_of F hE hu b
  have hs : ∀ z v, ((dualComponent b).comp eL.toAddMonoidHom) (algebraMap ℂ_[p] Λ z * v) =
      z * ((dualComponent b).comp eL.toAddMonoidHom) v := fun z v => by
    simp only [AddMonoidHom.coe_comp, Function.comp_apply, RingHom.toAddMonoidHom_eq_coe,
      AddMonoidHom.coe_coe, map_mul, P.alg, dualComponent_inl_mul]
  have hθ : ∀ a, ((dualComponent b).comp eL.toAddMonoidHom) (θ (coeffAinfToBdRPlus p A (aR p A a))) =
      iq ((1 * δ)⁻¹ (pointDualComponent y b a)) := fun a => by
    rw [one_mul]
    show dualComponent b (eL (θ _)) = _
    rw [← P.th, P.r, G.thetaBdR_algClosureToBdRPlus]
    rfl
  have ho : ∀ (c : OE E) a, pointDualComponent y b (o c * a) = (c : Qp p) * pointDualComponent y b a := fun c a => by
    have e1 : y (o c) = TrivSqZeroExt.inl (inc h c) := congrArg (fun f => f c) hyo
    rw [pointDualComponent_apply, pointDualComponent_apply, map_mul, e1, dualComponent_inl_mul]
    rfl
  have hl := hx.lin _ hs (pointDualComponent y b) (β := 1) (fun _ _ => rfl) hθ ho hq
  have e2 : ∑ i, pointDualComponent y b (a' i) * (1 : Γ p) (b' i) = 0 := Finset.sum_eq_zero fun i _ => by
    rw [pointDualComponent_apply, h0, map_zero]
    simp
  rw [e2, one_mul] at hl
  have hp : (p : Qp p) ^ D ≠ 0 := pow_ne_zero _ (Nat.cast_ne_zero.2 (Fact.out : p.Prime).ne_zero)
  have hq0 : q = 0 := (map_eq_zero_iff _ (AlgEquiv.injective δ)).1 ((mul_eq_zero.1 hl).resolve_left hp)
  rw [map_zero]
  change dualComponent b (eL u) = 0
  rw [← hq, hq0, map_zero]
end

end FirstOrderBlockRep
end
end PhiModuleTheory.T
end
section

open scoped Matrix Topology
open PadicHodge Matrix PowerSeries Filter

set_option linter.unusedSectionVars false

namespace PhiModuleTheory.T
noncomputable section
variable {p : ℕ} [Fact p.Prime]

namespace FirstOrderSpecialization
open FixedFieldOpenStabilizer FamilyPointFixedElements DeRhamCriterionEquations ClearingDenominatorsNorm SenOperatorAtPoint SenFamilyExistence FixedCharpolyEquations SpecializationConjugacy DualNumberComponents FirstOrderPoints DualNumberBlockEntries DualNumberBlockUnits FirstOrderBlockRep

section
variable {Λ : Type} [NormedCommRing Λ] [NormedAlgebra ℂ_[p] Λ]
  {A : Type} [CommRing A] [Algebra ℤ_[p] A] [TopologicalSpace (BdRPlusWithCoefficients p A)]
  {θ : BdRPlusWithCoefficients p A →+* Λ} {n : ℕ} {σ : Γ p → Λ →+* Λ} {ℓ : Λ → BdRPlusWithCoefficients p A}
  {ρ : Γ p → GL (Fin n) A} {U : Subgroup (Γ p)} {γ : Γ p} {M : GL (Fin n) (BdRPlusWithCoefficients p A)}
  {V : Γ p → Matrix (Fin n) (Fin n) (BdRPlusWithCoefficients p A)} {Y : Γ p → Matrix (Fin n) (Fin n) Λ⟦X⟧}
  {H : Subgroup (Γ p)} {E : PadicCoeffField p} {δ : Γ p} {o : OE E →ₐ[ℤ_[p]] A} {N : ℕ} {b : Fin N → Qp p}
  {e : (Qp p)⟦X⟧ →+* BdRPlus p}

theorem ext_of {u : Λ} {D : ℕ} {a' : Fin N → A} (hx : IsExplicitExtraction θ o δ b u D a') : Ext θ E o δ b u D a' :=
  fun _ _ x _ _ eL hxo hβ P _ hq => hx.lin eL.toAddMonoidHom
    (fun z v => by
      show eL (algebraMap ℂ_[p] Λ z * v) = z * eL v
      rw [map_mul, P.alg])
    (pointToAlgebraicClosure x).toAddMonoidHom hβ (fun a => Point₃.val P a)
    (fun c a => by
      show pointToAlgebraicClosure x (o c * a) = _
      rw [map_mul, xq_apply_of_comp_eq_inc hxo]
      rfl) hq

def HasFirstOrderPoints (θ : BdRPlusWithCoefficients p A →+* Λ) : Prop := ∀ (E' : PadicCoeffField p) (y : A →ₐ[ℤ_[p]] DualNumber (OE E')) (δ' : Γ p),
  FiniteDimensional ℚ_[p] E' → ∃ ev eL, IsFirstOrderPoint θ E' y δ' ev eL

open Classical in
theorem boxD (BL : DualNumberBlockProperties) (hD : DeRhamBasisLaws p) (hC : EigenbasisCriterionAtPoint p) (hH : IsOpen (H : Set (Γ p))) (hh : BreuilKisin.Hom H ρ)
    (hc : BreuilKisin.IsPadicContinuousAtOne H ρ) (F : Fam σ θ ℓ ρ U γ M V Y) (he : IsEv p e) (sp : Spc θ) (spD : HasFirstOrderPoints θ)
    (hb : ∀ β, FixE E β → δ⁻¹ * β * δ ∈ H)
    (dec : ∀ u, Fxd σ U u → ∃ D a', IsExplicitExtraction θ o δ b u D a')
    (nd : ∀ v : Fin N → Qp p, (∀ β, FixE E β → ∑ i, v i * β (b i) = 0) → ∀ i, v i = 0) (a c : ℤ) :
    ∃ S : Finset A, (∀ (E' : PadicCoeffField p) (h : E ≤ E') (x : A →ₐ[ℤ_[p]] OE E'),
      FiniteDimensional ℚ_[p] E' → x.comp o = inc h →
      (IsTauDeRham H (spc x ρ) δ a c ↔ ∀ s ∈ S, x s = 0)) ∧
    ∀ (E' : PadicCoeffField p) (h : E ≤ E') (y : A →ₐ[ℤ_[p]] DualNumber (OE E')) (B : LRep p (n + n)),
      FiniteDimensional ℚ_[p] E' → y.comp o = (PeriodModule.inE E').comp (inc h) → (∀ s ∈ S, y s = 0) →
      (∀ g ∈ H, HasDualBlockForm y ρ B g) → IsTauDeRham H B δ a c := by
  let k := (c - a + 1).toNat
  choose D a' hx using fun z => dec _ (eqn_fix F a k z)
  have hb' : ∀ w : ℤ, (a ≤ w ∧ w ≤ c) ↔ (a ≤ w ∧ w < a + k) := fun w => by
    simp only [k]
    omega
  refine ⟨Finset.univ.image fun zi : ((Fin n × Fin n) ⊕ (Fin n × Fin n × Fin k × Fin k)) × Fin N =>
    a' zi.1 zi.2, fun E' h x fd hxo => ?_, fun E' h y B fd hyo hy hB => ?_⟩
  · have rep := isRepL_spc hH hh hc x
    have key : ∀ β, FixE E β →
        ((∃ w : Fin n → ℤ, (∀ l, a ≤ w l ∧ w l < a + k) ∧ DBs (spc x ρ) (β * δ) w) ↔
          ∀ z, ∑ i, pointToAlgebraicClosure x (a' z i) * β (b i) = 0) := fun β hβ => by
      obtain ⟨ev, eL, P⟩ := sp E' x (β * δ) fd
      obtain ⟨Q, R⟩ := ex_Q P F fd
      rw [Point₂.crit hC P F fd R he a k]
      refine forall_congr' fun z => ?_
      rw [← ext_of (hx z) E' h x β ev eL hxo hβ P _ (Point₂.eqn_eq P F R a k z)]
      constructor
      · intro h0
        rw [h0]
        simp
      · intro h0
        have hp : (p : Qp p) ^ D z ≠ 0 :=
          pow_ne_zero _ (Nat.cast_ne_zero.2 (Fact.out : p.Prime).ne_zero)
        have h1 := (mul_eq_zero.1 h0).resolve_left hp
        exact (map_eq_zero_iff _ (AlgEquiv.injective _)).1 h1
    have dep : ∀ β, FixE E β →
        ((∃ w : Fin n → ℤ, (∀ l, a ≤ w l ∧ w l < a + k) ∧ DBs (spc x ρ) (β * δ) w) ↔
          ∃ w : Fin n → ℤ, (∀ l, a ≤ w l ∧ w l < a + k) ∧ DBs (spc x ρ) δ w) := fun β hβ => by
      rw [conj_eq δ β]
      exact exists_congr fun w => and_congr_right fun _ => hD.dep n H _ δ w rep _ (hb β hβ)
    have e0 : IsTauDeRham H (spc x ρ) δ a c ↔
        ∃ w : Fin n → ℤ, (∀ l, a ≤ w l ∧ w l < a + k) ∧ DBs (spc x ρ) δ w := by
      simp only [IsTauDeRham, hb']
      exact and_iff_right rep
    rw [e0]
    constructor
    · intro hw s hs
      obtain ⟨⟨z, i⟩, -, rfl⟩ := Finset.mem_image.1 hs
      have := nd (fun i => pointToAlgebraicClosure x (a' z i)) (fun β hβ => (key β hβ).1 ((dep β hβ).2 hw) z) i
      exact Subtype.ext this
    · intro hs
      have h1 : FixE E (1 : Γ p) := fun _ _ => rfl
      refine (dep 1 h1).1 ((key 1 h1).2 fun z => Finset.sum_eq_zero fun i _ => ?_)
      have : x (a' z i) = 0 := hs _ (Finset.mem_image.2 ⟨(z, i), Finset.mem_univ _, rfl⟩)
      have e2 : pointToAlgebraicClosure x (a' z i) = 0 := congrArg Subtype.val this
      rw [e2, zero_mul]
  · obtain ⟨ev, eL, P⟩ := spD E' y δ fd
    obtain ⟨Q, R⟩ := exists_isDualNumberImage P F fd
    have e0 : IsTauDeRham H B δ a c ↔
        ∃ w : Fin (n + n) → ℤ, (∀ l, a ≤ w l ∧ w l < a + k) ∧ DBs B δ w := by
      simp only [IsTauDeRham, hb']
      exact and_iff_right (isRep_of_hasDualBlockForm BL hH hh hc hB)
    rw [e0, IsFirstOrderPoint.crit BL hC P F fd R he hH hB a k]
    refine BL.eqn (Qp p) n (Q γ) (epsL γ) a k fun z => ?_
    apply dMap_inj algClosure_to_padicComplex_injective
    rw [map_zero]
    change dMap iq (eqn (Q γ) (dualCyclotomicUnit γ) a k z) = 0
    rw [IsFirstOrderPoint.eqn_eq P F R a k z]
    exact kill P F fd hyo (eqn_fix F a k z) (hx z) fun i =>
      hy _ (Finset.mem_image.2 ⟨(z, i), Finset.mem_univ _, rfl⟩)

end
end FirstOrderSpecialization
end
end PhiModuleTheory.T
end
section

open scoped Matrix Topology
open PadicHodge Matrix PowerSeries Filter

namespace PhiModuleTheory.T
noncomputable section

open FixedFieldOpenStabilizer FamilyPointFixedElements SenFamilyExistence SpecializationConjugacy DualNumberComponents FirstOrderBlockRep FirstOrderSpecialization in
theorem clAe (p : ℕ) [Fact p.Prime] : NormalisedTracesExist p → TateSenCoordinatewise p → DecompletionOverAdicThickening p → EvP p → EigenbasisCriterionAtPoint p → FirstOrderSpecialization₂ p → DualNumberBlockProperties →
    DeRhamBasisLaws p → PeriodModule.ClAe p := by
  intro hT hL hD hEv hCr hSp BL hLD n H E δ A _ _ o ρ hH _ hf hA hh hc
  obtain ⟨e, he⟩ := hEv
  obtain ⟨Λ, _, _, _, _, _, σ, I, c, θ, ℓ, act, crd, dif, gfix, nr, top, cn, pts, ptsD⟩ := hSp A hA
  have sp : Spc θ := fun E' x δ' fd => by
    obtain ⟨ev, eL, h1, h2, h3, h4, h5, h6⟩ := pts E' x δ' fd
    exact ⟨ev, eL, h1, h2, h3, h4, h5, h6⟩
  have spD : HasFirstOrderPoints θ := fun E' y δ' fd => by
    obtain ⟨ev, eL, h1, h2, h3, h4, h5, h6⟩ := ptsD E' y δ' fd
    exact ⟨ev, eL, isFirstOrderPoint_mk h1 h2 h3 h4 h5 h6⟩
  obtain ⟨U, γ, M, V, Y, F⟩ := fam_ex hT hL hD hH hh hc act crd dif gfix nr cn
  obtain ⟨d, kk, π, -, -, hπ⟩ := (hL Λ σ I c act crd).2 U F.psc.op
  obtain ⟨N, b, cf, τ, h1, h2, h3⟩ := fld E d fun l => δ (kk l)
  have hb : ∀ β, FixE E β → δ⁻¹ * β * δ ∈ H := fun β hβ => mem_H H hH δ E hf β hβ
  have dec : ∀ u, Fxd σ U u → ∃ D a', IsExplicitExtraction θ o δ b u D a' := fun u hu =>
    exists_isExplicitExtraction δ E o h1 (hπ u hu).2 fun l => top _ ((hπ u hu).1 l)
  intro a c'
  obtain ⟨S, hS1, hS2⟩ := boxD BL hLD hCr hH hh hc F he sp spD hb dec h2 a c'
  exact ⟨S, hS1, fun E' h y B fd hyo hy hB => hS2 E' h y B fd hyo hy fun g hg => hB g hg⟩

end
end PhiModuleTheory.T
end
