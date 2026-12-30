import Gln.Reciprocity.RegularWeight.PadicHodgeTheory.CrystallineBox.Statements
section
open scoped Matrix Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement LarsenPink PadicHodge

noncomputable section
namespace FramedDeformation.CrystallineBox.ModuleAlgebraBox
open BoxOfQuotient₂
variable {p : ℕ} [Fact p.Prime] {N n s : ℕ} {k : Fld} {P : Ideal Zb} {j : Qb →+* Ql p}

theorem modBox (hT : ∀ (p : ℕ) [Fact p.Prime], TorsionCrystallineLiu p) : ModBox := by
  intro p _ N lo hi k P r d hle a hr hd h
  obtain ⟨j, hj⟩ := (PadicHodge.trans p).ex P a.2.1 a.2.2
  have hd' : (d : Ql p) ≠ 0 := fun e => hd (Subtype.ext e)
  refine box_of_quot hT hle a hr hj fun m s x hx => ?_
  obtain ⟨e, he⟩ := pow_le_norm hd'
  obtain ⟨J, _, n, σ, U, D, hD, hc, hb, hrel⟩ := h (m + e)
  let x' : Fin s → Fin N → Ol p := fun i a => ⟨x i a, AutomorphyLiftingStatement.mem_padicClosureIntegers_iff_norm_le_one₂.2 (hx i a)⟩
  refine ⟨J, inferInstance, n, fun i => localPullbackRep j (σ i), fun i l => co _ (U i *ᵥ x' l), res j ⁻¹' D,
    fun g hg => hD hg, dense_pre hj hD hc,
    fun i => ⟨WeightBoxEquivalence₂.wt_of_box hj (hb i), int_pull _ _, fun l a => norm_co _ _⟩, fun c hc' hz t => ?_⟩
  obtain ⟨w, hw⟩ := hrel (cm j x' c) (cm_support x' c hc')
    (fun i => co_inj (by rw [cm_sum]; exact (hz i).trans (map_zero _).symm)) t
  have e1 := congrFun (cm_sum (j := j) x' c r 1) t
  simp only [Matrix.one_mulVec] at e1
  have e2 : (fun l => co N (x' l)) = x := rfl
  have e3 : (c.sum fun g y => (localPullbackRep j r g).val *ᵥ ∑ l, y l • x l) t =
      (((cm j x' c).sum fun g v => (r g).val *ᵥ v) t : Ol p) := e1.symm
  rw [e3]
  refine norm_cancel hd' he ?_
  have e4 := congrArg (Subtype.val) hw
  have e5 : (d : Ql p) * (((cm j x' c).sum fun g v => (r g).val *ᵥ v) t : Ol p) =
      (p : Ql p) ^ (m + e) * (w : Ql p) := by simpa using e4
  rw [e5, norm_mul, ← norm_pow]
  exact mul_le_of_le_one_right (norm_nonneg _) (AutomorphyLiftingStatement.mem_padicClosureIntegers_iff_norm_le_one₂.1 w.2)

def cz (j : Qb →+* Ql p) (c : Γ p →₀ (Fin s → ℤ_[p])) (l : Fin s) : G →₀ ℤ_[p] :=
  Finsupp.mapDomain (res j) (c.mapRange (fun y => y l) rfl)

theorem cz_support_subset (c : Γ p →₀ (Fin s → ℤ_[p])) (l : Fin s) {D : Set G}
    (h : ∀ g ∈ c.support, g ∈ res j ⁻¹' D) : ∀ g ∈ (cz j c l).support, g ∈ D := by
  intro g hg
  obtain ⟨g', h1, rfl⟩ := Finset.mem_image.1 (Finsupp.mapDomain_support hg)
  exact h g' (Finsupp.support_mapRange h1)

theorem cz_sum_smul_eq (c : Γ p →₀ (Fin s → ℤ_[p])) (l : Fin s) (τ : Rep n (Ol p)) :
    ((cz j c l).sum fun g a => a • (gen τ g).val) = c.sum fun g y => y l • (localPullbackRep j τ g).val := by
  rw [cz, Finsupp.sum_mapDomain_index (by simp) (by simp [add_smul]),
    Finsupp.sum_mapRange_index (by simp)]
  rfl

theorem sum_mv {ι : Type} (S : Finset ι) (f : ι → Matrix (Fin n) (Fin N) (Ql p)) (v : Fin N → Ql p) :
    (∑ i ∈ S, f i) *ᵥ v = ∑ i ∈ S, f i *ᵥ v := by
  induction S using Finset.induction_on with
  | empty => simp
  | insert a S ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, Matrix.add_mulVec, ih]

theorem expand (c : Γ p →₀ (Fin s → ℤ_[p])) (ρ : Γ p → Matrix (Fin n) (Fin N) (Ql p))
    (x : Fin s → Fin N → Ql p) :
    (c.sum fun g y => ρ g *ᵥ ∑ l, y l • x l) = ∑ l, (c.sum fun g y => y l • ρ g) *ᵥ x l := by
  simp only [Finsupp.sum, sum_mv]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun g _ => ?_
  rw [Matrix.mulVec_sum]
  refine Finset.sum_congr rfl fun l _ => ?_
  rw [Matrix.mulVec_smul, Matrix.smul_mulVec]

theorem u_sum (y : Fin s → ℤ_[p]) (l : Fin s) (b : Fin n) :
    (∑ l', y l' • (if l' = l then (Pi.single b 1 : Fin n → Ql p) else 0)) = y l • Pi.single b 1 := by
  simp [smul_ite]

theorem algBox (hT : ∀ (p : ℕ) [Fact p.Prime], TorsionCrystallineLiu p) : AlgBox := by
  intro p _ N lo hi k P r d hle a hr hd h
  obtain ⟨j, hj⟩ := (PadicHodge.trans p).ex P a.2.1 a.2.2
  refine box_of_quot hT hle a hr hj fun m s x hx => ?_
  obtain ⟨e, he⟩ := pow_le_norm hd
  obtain ⟨J, _, n, σ, D, hD, hc, hb, hrel⟩ := h (m + e)
  refine ⟨Σ i : J, Fin s × Fin (n i), inferInstance, fun q => n q.1, fun q => localPullbackRep j (σ q.1),
    fun q l => if l = q.2.1 then Pi.single q.2.2 1 else 0, res j ⁻¹' D,
    fun g hg => hD hg, dense_pre hj hD hc,
    fun q => ⟨WeightBoxEquivalence₂.wt_of_box hj (hb q.1), int_pull _ _, fun l t => ?_⟩, fun c hc' hz t => ?_⟩
  · dsimp only
    split_ifs
    · by_cases e' : t = q.2.2
      · subst e'; simp
      · simp [Pi.single_eq_of_ne e']
    · simp
  have W : ∀ l a b, ‖(c.sum fun g y => y l • (localPullbackRep j r g).val) a b‖ ≤ ‖(p : Ql p)‖ ^ m := by
    intro l a b
    refine norm_cancel hd he ?_
    have hz' : ∀ i, (c.sum fun g y => y l • (localPullbackRep j (σ i) g).val) = 0 := by
      intro i
      ext a' b'
      have := congrFun (hz ⟨i, l, b'⟩) a'
      simp only [u_sum, Matrix.mulVec_smul, Matrix.mulVec_single_one] at this
      simpa [Finsupp.sum, Matrix.sum_apply, Finset.sum_apply] using this
    have := hrel (cz j c l) (cz_support_subset c l hc') (fun i => by rw [cz_sum_smul_eq]; exact hz' i) a b
    rw [cz_sum_smul_eq] at this
    simpa [Small] using this
  have hC : (0 : ℝ) ≤ ‖(p : Ql p)‖ ^ m := by positivity
  rw [expand c (fun g => (localPullbackRep j r g).val) x, Finset.sum_apply]
  refine IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg hC fun l _ => ?_
  rw [Matrix.mulVec, dotProduct]
  refine IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg hC fun b _ => ?_
  rw [norm_mul]
  simpa using mul_le_mul (W l t b) (hx l b) (norm_nonneg _) hC
end FramedDeformation.CrystallineBox.ModuleAlgebraBox
end
end
section
namespace FramedDeformation.CrystallineBox
theorem placeBoxAndLocalBox_holds : PlaceBoxAndLocalBox := fun p _ N lo hi k P r a _ j hj =>
  ⟨WeightBoxEquivalence₂.wt_of_box hj, WeightBoxEquivalence₂.box_of_wt a hj⟩
theorem moduleBoxOfTorsionLiu_holds : ModuleBoxOfTorsionLiu := fun hT _ => ⟨ModuleAlgebraBox.modBox hT, ModuleAlgebraBox.algBox hT⟩
end FramedDeformation.CrystallineBox
end
section
open scoped Matrix Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement
noncomputable section
namespace FramedDeformation.CrystallineBox.TraceLatticeStep
variable {p : ℕ} [Fact p.Prime]

theorem p_le : ‖(p : Ql p)‖ ≤ 1 := by
  have h : ‖(algebraMap ℚ_[p] (Ql p)) (p : ℚ_[p])‖ = ‖(p : ℚ_[p])‖ := norm_algebraMap' _ _
  rw [map_natCast] at h
  rw [h]; simpa using PadicInt.norm_le_one (p : ℤ_[p])

theorem smul_le (a : ℤ_[p]) (x : Ql p) : ‖a • x‖ ≤ ‖x‖ := by
  have h : a • x = (a : ℚ_[p]) • x := rfl
  rw [h, norm_smul]
  exact mul_le_of_le_one_left (norm_nonneg _) (PadicInt.norm_le_one a)

theorem sum_le {ι R : Type} [Zero R] (c : ι →₀ R) (f : ι → R → Ql p) {B : ℝ} (hB : 0 ≤ B)
    (h : ∀ x ∈ c.support, ‖f x (c x)‖ ≤ B) : ‖c.sum f‖ ≤ B :=
  IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg hB h

theorem trace_le {N m : ℕ} {X : Matrix (Fin N) (Fin N) (Ql p)} (h : Small m X) :
    ‖X.trace‖ ≤ ‖(p : Ql p)‖ ^ m :=
  IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg (by positivity) fun i _ => h i i

theorem mul_small {N m n : ℕ} {X Y : Matrix (Fin N) (Fin N) (Ql p)} (h : Small m X) (k : Small n Y) :
    Small (m + n) (X * Y) := fun i j => by
  rw [Matrix.mul_apply]
  refine IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg (by positivity) fun l _ => ?_
  rw [norm_mul, pow_add]
  exact mul_le_mul (h i l) (k l j) (norm_nonneg _) (by positivity)

theorem span_small {Δ : Type} {N : ℕ} (c : Δ →₀ ℤ_[p]) (ρ : Δ → Matrix (Fin N) (Fin N) (Ql p))
    (h : ∀ x, Small 0 (ρ x)) : Small 0 (c.sum fun x a => a • ρ x) := fun i j => by
  simp only [Finsupp.sum, Matrix.sum_apply, Matrix.smul_apply]
  exact IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg (by positivity)
    fun x _ => (smul_le _ _).trans (h x i j)

theorem tr_sum {Δ R : Type} {N : ℕ} [Semiring R] [Module R (Ql p)] [SMulCommClass R (Ql p) (Ql p)]
    [IsScalarTower R (Ql p) (Ql p)]
    (c : Δ →₀ R) (A : Matrix (Fin N) (Fin N) (Ql p))
    (M : Δ → Matrix (Fin N) (Fin N) (Ql p)) :
    (A * c.sum fun x a => a • M x).trace = c.sum fun x a => a • (A * M x).trace := by
  simp only [Finsupp.sum, Matrix.mul_sum, Matrix.trace_sum, Matrix.mul_smul, Matrix.trace_smul]

theorem tr_sum' {Δ R : Type} {N : ℕ} [Semiring R] [Module R (Ql p)] [SMulCommClass R (Ql p) (Ql p)]
    [IsScalarTower R (Ql p) (Ql p)]
    (c : Δ →₀ R) (A : Matrix (Fin N) (Fin N) (Ql p))
    (M : Δ → Matrix (Fin N) (Fin N) (Ql p)) :
    ((c.sum fun x a => a • M x) * A).trace = c.sum fun x a => a • (M x * A).trace := by
  simp only [Finsupp.sum, Matrix.sum_mul, Matrix.trace_sum, Matrix.smul_mul, Matrix.trace_smul]

theorem single_tr {N : ℕ} (i j : Fin N) (Y : Matrix (Fin N) (Fin N) (Ql p)) :
    (Matrix.single j i (1 : Ql p) * Y).trace = Y i j := by
  simp [Matrix.trace, Matrix.mul_apply, Matrix.single_apply, ite_and, Finset.sum_ite_eq]

theorem step {N m : ℕ} {Δ : Type} [Monoid Δ] {J : Type} {n : J → ℕ}
    (R : ∀ j, Δ →* Matrix (Fin (n j)) (Fin (n j)) (Ql p))
    (ρ : Δ → Matrix (Fin N) (Fin N) (Ql p)) (d : Ql p) (hd : ‖d‖ ≤ 1)
    (hm : ∀ x y, Small m (ρ (x * y) - ρ x * ρ y))
    (ht : ∀ c : Δ →₀ ℤ_[p], (∀ j, (c.sum fun x a => a • (R j x).trace) = 0) →
      ‖d * c.sum fun x a => a • (ρ x).trace‖ ≤ ‖(p : Ql p)‖ ^ m)
    (c : Δ →₀ ℤ_[p]) (hc : ∀ j, (c.sum fun x a => a • R j x) = 0) (x : Δ) :
    ‖d * (ρ x * c.sum fun g a => a • ρ g).trace‖ ≤ ‖(p : Ql p)‖ ^ m := by
  have B0 : (0 : ℝ) ≤ ‖(p : Ql p)‖ ^ m := by positivity
  have map : ∀ {K : ℕ} (T : Δ → Matrix (Fin K) (Fin K) (Ql p)),
      ((Finsupp.mapDomain (x * ·) c).sum fun y a => a • (T y).trace) =
        c.sum fun g a => a • (T (x * g)).trace := fun T =>
    Finsupp.sum_mapDomain_index (fun _ => zero_smul _ _) (fun _ _ _ => add_smul _ _ _)
  have h1 := ht (Finsupp.mapDomain (x * ·) c) fun j => by
    rw [map (R j)]
    simp only [map_mul]
    rw [← tr_sum, hc j]; simp
  rw [map ρ] at h1
  have h2 : d * (ρ x * c.sum fun g a => a • ρ g).trace =
      d * (c.sum fun g a => a • (ρ (x * g)).trace) -
        d * c.sum fun g a => a • (ρ (x * g) - ρ x * ρ g).trace := by
    rw [tr_sum, ← mul_sub]
    congr 1
    simp only [Finsupp.sum, ← Finset.sum_sub_distrib, Matrix.trace_sub, smul_sub, sub_sub_cancel]
  rw [h2, sub_eq_add_neg]
  refine (IsUltrametricDist.norm_add_le_max _ _).trans (max_le h1 ?_)
  rw [norm_neg, norm_mul]
  refine (mul_le_of_le_one_left (norm_nonneg _) hd).trans (sum_le _ _ B0 fun g _ => ?_)
  exact (smul_le _ _).trans (trace_le (hm x g))

theorem tq : TracesToMatrices := by
  intro p _ N m Δ _ J n R ρ d hd h0 hm hs ht c hc i j
  have B0 : (0 : ℝ) ≤ ‖(p : Ql p)‖ ^ m := by positivity
  set Y := c.sum fun g a => a • ρ g with hY
  have hY0 : Small 0 Y := span_small c ρ h0
  have st := step R ρ d hd hm ht c hc
  obtain ⟨c2, hc1, hc2⟩ := hs (Matrix.single j i 1) fun a b => by
    simp only [Matrix.single_apply, pow_zero]
    split_ifs <;> simp
  set S := c2.sum fun x a => a • ρ x with hS
  have e : (d ^ 2 • Y) i j = d * ((d • Matrix.single j i (1 : Ql p) - S) * Y).trace +
      c2.sum fun x a => a * (d * (ρ x * Y).trace) := by
    have e1 : (S * Y).trace = c2.sum fun x a => a • (ρ x * Y).trace := tr_sum' c2 Y ρ
    rw [Matrix.sub_mul, Matrix.trace_sub, Matrix.smul_mul, Matrix.trace_smul, single_tr, e1]
    have e2 : (c2.sum fun x a => a * (d * (ρ x * Y).trace)) =
        d * c2.sum fun x a => a • (ρ x * Y).trace := by
      simp only [Finsupp.sum, smul_eq_mul, Finset.mul_sum]
      exact Finset.sum_congr rfl fun _ _ => by ring
    rw [e2, Matrix.smul_apply, smul_eq_mul, smul_eq_mul]
    ring
  rw [e]
  refine (IsUltrametricDist.norm_add_le_max _ _).trans (max_le ?_ (sum_le _ _ B0 fun x _ => ?_))
  · rw [norm_mul]
    refine (mul_le_of_le_one_left (norm_nonneg _) hd).trans (trace_le ?_)
    simpa using mul_small hc2 hY0
  · rw [norm_mul]
    exact (mul_le_of_le_one_left (norm_nonneg _) (hc1 x)).trans (st x)

end FramedDeformation.CrystallineBox.TraceLatticeStep
end
end
section
open scoped Matrix Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement AutomorphyLifting.X
noncomputable section
namespace FramedDeformation.CrystallineBox.PointInBox
open FramedDeformation.CrystallineBox.TraceLatticeStep

theorem pointBox_of_algebraBox (A : AlgBox) (T : TracesToMatrices) : PtBox := by
  intro p _ N lo hi k P r d hlo hAt hrep hd0 hd1 h
  refine A p N lo hi k P r (d ^ 2) hlo hAt hrep (pow_ne_zero _ hd0) fun m => ?_
  obtain ⟨Δ, _, J, _, n, R, ρ, σ, D, hD, hcl, hbox, hx, h0, hmul, hspan, htr⟩ := h m
  refine ⟨J, inferInstance, n, σ, D, hD, hcl, hbox, fun c hcD hcσ => ?_⟩
  have ex : ∀ g, ∃ x : Δ, g ∈ D → (∀ j, R j x = (gen (σ j) g).val) ∧ Small m (ρ x - (gen r g).val) := fun g => by
    by_cases hg : g ∈ D
    · obtain ⟨x, hx⟩ := hx g hg
      exact ⟨x, fun _ => hx⟩
    · exact ⟨1, fun h => absurd h hg⟩
  choose x hx' using ex
  have map : ∀ {K : ℕ} (M : Δ → Matrix (Fin K) (Fin K) (Ql p)),
      ((Finsupp.mapDomain x c).sum fun y a => a • M y) = c.sum fun g a => a • M (x g) := fun M =>
    Finsupp.sum_mapDomain_index (fun _ => zero_smul _ _) (fun _ _ _ => add_smul _ _ _)
  have h1 := T p N m Δ J n R ρ d hd1 h0 hmul hspan htr (Finsupp.mapDomain x c) fun j => by
    rw [map (R j), ← hcσ j]
    exact Finsupp.sum_congr fun g hg => by rw [((hx' g (hcD g hg)).1 j)]
  rw [map ρ] at h1
  have B0 : (0 : ℝ) ≤ ‖(p : Ql p)‖ ^ m := by positivity
  intro i j
  have e : (d ^ 2 • c.sum fun g a => a • (gen r g).val) i j =
      (d ^ 2 • c.sum fun g a => a • ρ (x g)) i j +
        -(d ^ 2 * c.sum fun g a => a • (ρ (x g) - (gen r g).val) i j) := by
    simp only [Finsupp.sum, Matrix.smul_apply, Matrix.sum_apply, Matrix.sub_apply, smul_eq_mul,
      smul_sub, Finset.sum_sub_distrib]
    ring
  rw [e]
  refine (IsUltrametricDist.norm_add_le_max _ _).trans (max_le (h1 i j) ?_)
  rw [norm_neg, norm_mul, norm_pow]
  refine (mul_le_of_le_one_left (norm_nonneg _) (pow_le_one₀ (norm_nonneg _) hd1)).trans
    (sum_le _ _ B0 fun g hg => ?_)
  exact (smul_le _ _).trans ((hx' g (hcD g hg)).2 i j)

end FramedDeformation.CrystallineBox.PointInBox
end
end
section
open scoped NumberField Matrix Classical
open NumberField Polynomial Filter
open AdelicSymplecticBasics (Pl Fv)
open UnitaryLift (cP)
open AutomorphicRepresentationsGL (Cusp)
open CharactersWithLocalConditions WeilDeligneTheory
open AutomorphyLiftingStatement hiding Pl
open UnitaryBaseChange UnitaryTraceFormula
set_option linter.unusedVariables false
noncomputable section
namespace FramedDeformation.CrystallineBox
def CrystallineWeightLimit : Prop := AllL fun k _ _ p _ ι => ∀ (n : ℕ) (a : (k →+* ℂ) → Fin (n + 1) → ℤ) (r : Rep (n + 1) (Ol p))
  (w : Pl k) (v : UnitarySimilitudeShimura.Over k w), UnitaryLift.Unr k → w ∈ ovP k p → (∀ τ, Antitone (a τ)) →
  (∀ τ i, a (ComplexEmbedding.conjugate τ) i = -a τ i.rev) → IsRep (Gal k) r → AutomorphicRepresentationsGL.IsSemisimpleOn₂ (Gal k) (gen r) →
  (∀ m : ℕ, ∃ (J : Type) (_ : Fintype J) (ρ : J → Rep (n + 1) (Ol p)) (D : Set G), D ⊆ Gal k ∧ (Gal k : Set G) ⊆ closure D ∧
    (∀ j, IsRep (Gal k) (ρ j) ∧ _root_.Crystallinity.IsCrystallineInWeightRange ι a v.P (ρ j)) ∧ ∀ Q : MvPolynomial D (Ol p),
      (∀ j, MvPolynomial.eval (fun g : D => (ρ j g).val.trace) Q = 0) →
      (p : Ol p) ^ m ∣ MvPolynomial.eval (fun g : D => (r g).val.trace) Q) → _root_.Crystallinity.IsCrystallineInWeightRange ι a v.P r
def CrystallineDefiniteBox : Prop := AllL fun k _ _ p _ ι => ∀ n (l : AlgebraicWeight₂ (A0 k n)) (D : DefiniteUnitaryForms₂ l) Y (r : Rep (n + 1) (Ol p)), 0 < n →
  IsLargeCMField k (n + 1) → (∀ w ∈ ovP k p, cP (E := k) w ≠ w) → IsIrreducibleSubrepresentation D.M Y → IsSphericalAtInertPlaces D.q D.M Y →
  IsRep (Gal k) r → AutomorphicRepresentationsGL.IsSemisimpleOn₂ (Gal k) (gen r) →
  (∀ᶠ w in cofinite, ∀ (v : UnitarySimilitudeShimura.Over k w) ρ, cP w ≠ w → IsSplitLocalComponent D.q D.M Y w ρ → ρ.Sph →
    UnitarySimilitudeShimura.HasFrobeniusCharpoly ι k v.P r (NormalizedHeckePolynomial (n + 1) w (AutomorphicTensorProduct.sat ρ))) →
  ∀ (w : Pl k) (v : UnitarySimilitudeShimura.Over k w), w ∈ ovP k p → (∃ ρ, IsSplitLocalComponent D.q D.M Y w ρ ∧ ρ.Sph) →
    (∃ w₀ ∈ ovP k p, w₀ ≠ w ∧ w₀ ≠ cP w) → _root_.Crystallinity.IsCrystallineInWeightRange ι l.a v.P r
def CrystallineWeightLimitOf : Prop := CharactersUnramifiedAtPlaces → ExistsHeckeCharacter → CrystallineSemisimpleLimit → CrystallineWeightLimit
def CrystallineDefiniteBoxOf : Prop := SpectralInputs → ConjugatePlaceComponent → Up → _root_.Crystallinity.FsE → WeakGaloisRepresentationsOfCuspForms → CrystallineAnyWeight → CrystallineWeightLimit → CrystallineDefiniteBox
end FramedDeformation.CrystallineBox
end
end
