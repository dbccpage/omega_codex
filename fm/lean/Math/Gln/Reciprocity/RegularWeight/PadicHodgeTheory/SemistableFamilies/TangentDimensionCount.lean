import Gln.Functoriality.SmallRank.PadicHodgeTheory.CrystallineLiftingRings.TateTheorem
import Gln.Reciprocity.RegularWeight.PadicHodgeTheory.SemistablePeriods.SemistableImpliesDeRham
import Gln.Functoriality.SmallRank.PadicHodgeTheory.CrystallineLiftingRings.Dimension
section

open Module PerfectRingCohomology.CrystallineLiftingDimension

namespace SemistableCompatibility.SemistableTangentDimensionCount
variable {F A B T G ι V : Type} [Field F] [Ring A] [Ring B] [Ring T] [Algebra F A] [Algebra F B]
  [Algebra F T] [Group G] [AddCommGroup V] [Module F V]
  (H : Subgroup G) (a : A →ₐ[F] B) (σ : G → B →ₐ[F] B) (r : G → Aˣ) (P : B)

def MonodromyFrobeniusRelation₂ (φ : B →ₗ[F] B) (δ : B →ₗ[F] B) (N : B) (A0 : Bˣ) (pp : F) : Submodule F (B × B) :=
  LinearMap.ker ((LinearMap.mulRight F N + δ) ∘ₗ LinearMap.fst F B B -
    (pp • (LinearMap.mulRight F (A0⁻¹ : Bˣ).val ∘ₗ φ) - LinearMap.id) ∘ₗ LinearMap.snd F B B)

theorem mem_monodromyFrobeniusRelation {φ δ : B →ₗ[F] B} {N : B} {A0 : Bˣ} {pp : F} {x : B × B} :
    x ∈ MonodromyFrobeniusRelation₂ φ δ N A0 pp ↔ δ x.1 + x.1 * N = pp • (φ x.2 * (A0⁻¹ : Bˣ)) - x.2 := by
  change _ - _ = (0 : B) ↔ _
  simp only [LinearMap.add_apply, LinearMap.mulRight_apply, LinearMap.comp_apply, LinearMap.fst_apply,
    LinearMap.snd_apply, LinearMap.sub_apply, LinearMap.smul_apply, LinearMap.id_apply, sub_eq_zero]
  rw [add_comm]

theorem finrank_range_le_add {W Z D Bt A' : Type} [AddCommGroup W] [Module F W] [AddCommGroup Z] [Module F Z]
    [AddCommGroup D] [Module F D] [AddCommGroup Bt] [Module F Bt] [AddCommGroup A'] [Module F A']
    [Module.Finite F D] [Module.Finite F V] [Module.Finite F A']
    (κ : W →ₗ[F] Z) (α : W →ₗ[F] D × D) (L : D × D →ₗ[F] Bt) (β : W →ₗ[F] V) (ψ : A' →ₗ[F] W)
    (j : D →ₗ[F] W) (i : D →ₗ[F] Bt) (hα : ∀ w, L (α w) = 0) (hj : Function.Injective j)
    (hκ : ∀ d, κ (j d) = 0) (hi : Function.Injective i) (hr : ∀ d, ∃ x, L x = i d)
    (hker : ∀ w, α w = 0 → β w = 0 → ∃ x, ψ x = w) :
    Module.Finite F (LinearMap.range κ) ∧
      finrank F (LinearMap.range κ) ≤ finrank F A' + finrank F V := by
  let α' : W →ₗ[F] LinearMap.ker L := α.codRestrict _ hα
  let γ : W →ₗ[F] LinearMap.ker L × V := α'.prod β
  have kerle : LinearMap.ker γ ≤ LinearMap.range ψ := fun w hw => by
    have h0 : γ w = 0 := hw
    exact hker w (congrArg (fun x : LinearMap.ker L × V => (x.1 : D × D)) h0) (congrArg Prod.snd h0)
  have fK : Module.Finite F (LinearMap.ker γ) :=
    Module.Finite.of_injective (Submodule.inclusion kerle) (Submodule.inclusion_injective _)
  have fW : Module.Finite F W := by
    have := Module.Finite.equiv γ.quotKerEquivRange.symm
    exact Module.Finite.of_submodule_quotient (LinearMap.ker γ)
  have h1 := κ.finrank_range_add_finrank_ker
  have h2 := γ.finrank_range_add_finrank_ker
  have h3 := (LinearMap.range γ).finrank_le
  rw [Module.finrank_prod] at h3
  have h4 : finrank F (LinearMap.ker γ) ≤ finrank F A' :=
    (LinearMap.finrank_le_finrank_of_injective (Submodule.inclusion_injective kerle)).trans
      (LinearMap.finrank_range_le ψ)
  have h5 : finrank F D ≤ finrank F (LinearMap.ker κ) :=
    LinearMap.finrank_le_finrank_of_injective (f := j.codRestrict _ hκ) fun x y h =>
      hj (congrArg Subtype.val h)
  have h6 := L.finrank_range_add_finrank_ker
  rw [Module.finrank_prod] at h6
  have h7 : finrank F D ≤ finrank F (LinearMap.range L) :=
    LinearMap.finrank_le_finrank_of_injective (f := i.codRestrict _ fun d => hr d) fun x y h =>
      hi (congrArg Subtype.val h)
  exact ⟨inferInstance, by omega⟩

theorem semistable_cocycle_dimension_count [Module.Finite F A] [Module.Finite F V] [Module.Finite F (DD H a σ r)]
    (φ : B →ₐ[F] B) (δ : B →ₗ[F] B) (N : B) (pp : F) (c : G → B →ₐ[F] T) (A0 : Bˣ) (γ : ι → G)
    (β : B →ₗ[F] V)
    (σa : ∀ g x, σ g (a x) = a x) (φa : ∀ x, φ (a x) = a x) (σφ : ∀ g x, σ g (φ x) = φ (σ g x))
    (δm : ∀ x y, δ (x * y) = δ x * y + x * δ y) (δa : ∀ x, δ (a x) = 0)
    (σδ : ∀ g x, σ g (δ x) = δ (σ g x)) (σN : ∀ g ∈ H, σ g N = N) (δP : δ P = -(P * N))
    (cσ : ∀ s g x, c s (σ g x) = c (s * g) x) (hP : P ∈ DD H a σ r) (φP : φ P = P * A0)
    (σA : ∀ g ∈ H, σ g A0 = A0) (inj : ∀ x, a x * P = 0 → x = 0)
    (cov : ∀ s, ∃ i, ∃ g ∈ H, s = γ i * g)
    (ker : ∀ Z, φ Z = Z * A0 → δ Z + Z * N = 0 → (∀ s, ∃ X, c s Z = X * c s P) → ∃ x, Z = a x * P)
    (β1 : ∀ w ∈ WW H a σ r P, β w.2 = 0 → ∀ i, ∃ X, c (γ i) w.2 = X * c (γ i) P)
    (sur : ∀ d ∈ DD H a σ r, ∃ d₁ ∈ DD H a σ r, ∃ d₂ ∈ DD H a σ r,
      d = (δ d₁ + d₁ * N) - (pp • (φ d₂ * (A0⁻¹ : Bˣ)) - d₂))
    (rel : ∀ Y, δ (φ Y * (A0⁻¹ : Bˣ) - Y) + (φ Y * (A0⁻¹ : Bˣ) - Y) * N =
      pp • (φ (δ Y + Y * N) * (A0⁻¹ : Bˣ)) - (δ Y + Y * N)) :
    Module.Finite F (TrivializableCocycles H a σ r P) ∧ finrank F (TrivializableCocycles H a σ r P) ≤ finrank F A + finrank F V := by
  classical
  have σA' : ∀ g ∈ H, σ g (A0⁻¹ : Bˣ) = (A0⁻¹ : Bˣ) := fun g hg =>
    (Units.eq_inv_of_mul_eq_one_left (by rw [← σA g hg, ← map_mul]; simp))
  have ri : ∀ g, a ((r g)⁻¹ : Aˣ) * a (r g) = 1 := fun g => by rw [← map_mul]; simp
  have gP : ∀ g ∈ H, σ g P = a ((r g)⁻¹ : Aˣ) * P := fun g hg => by
    conv_rhs => rw [← hP g hg, ← mul_assoc, ri, one_mul]
  have δaM : ∀ x y, δ (a x * y) = a x * δ y := fun x y => by rw [δm, δa, zero_mul, zero_add]
  let α₁ : B →ₗ[F] B := LinearMap.mulRight F (A0⁻¹ : Bˣ).val ∘ₗ φ.toLinearMap - LinearMap.id
  let α₂ : B →ₗ[F] B := δ + LinearMap.mulRight F N
  have e1 : ∀ Y, α₁ Y = φ Y * (A0⁻¹ : Bˣ) - Y := fun _ => rfl
  have e2 : ∀ Y, α₂ Y = δ Y + Y * N := fun _ => rfl
  have hY : ∀ w ∈ WW H a σ r P, ∀ g : H, a (r g) * σ g w.2 = w.2 - a (w.1 g) * P := fun w hw g => by
    rw [← hw g, sub_sub_cancel]
  have m1 : ∀ w ∈ WW H a σ r P, α₁ w.2 ∈ DD H a σ r := fun w hw g hg => by
    have k : a (r g) * φ (σ g w.2) = φ w.2 - a (w.1 ⟨g, hg⟩) * (P * A0) := by
      rw [← φa (r g), ← map_mul, hY w hw ⟨g, hg⟩, map_sub, map_mul, φa, φP]
    rw [e1, map_sub, map_mul, σφ, σA' g hg, mul_sub, ← mul_assoc, k, hY w hw ⟨g, hg⟩, sub_mul,
      ]
    simp only [mul_assoc, Units.mul_inv, mul_one]
    abel
  have m2 : ∀ w ∈ WW H a σ r P, α₂ w.2 ∈ DD H a σ r := fun w hw g hg => by
    have k : a (r g) * δ (σ g w.2) = δ w.2 - a (w.1 ⟨g, hg⟩) * δ P := by
      rw [← δaM, hY w hw ⟨g, hg⟩, map_sub, δaM]
    rw [e2, map_add, map_mul, σδ, σN g hg, mul_add, k, ← mul_assoc, hY w hw ⟨g, hg⟩, δP, sub_mul,
      mul_assoc (a _) P N]
    noncomm_ring
  have d0 : ∀ Y ∈ DD H a σ r, ((0 : H → A), Y) ∈ WW H a σ r P := fun Y hY g => by
    change Y - _ * σ g Y = a (0 : A) * P
    rw [map_zero, zero_mul, hY g g.2, sub_self]
  let κ : (WW H a σ r P) →ₗ[F] (H → A) := LinearMap.fst _ _ _ ∘ₗ (WW H a σ r P).subtype
  let α₀ : (WW H a σ r P) →ₗ[F] (DD H a σ r) × (DD H a σ r) := LinearMap.prod
    ((α₁ ∘ₗ LinearMap.snd _ _ _ ∘ₗ (WW H a σ r P).subtype).codRestrict _ fun w => m1 w.1 w.2)
    ((α₂ ∘ₗ LinearMap.snd _ _ _ ∘ₗ (WW H a σ r P).subtype).codRestrict _ fun w => m2 w.1 w.2)
  let L : (DD H a σ r) × (DD H a σ r) →ₗ[F] B := α₂ ∘ₗ (DD H a σ r).subtype ∘ₗ LinearMap.fst _ _ _ -
    (pp • (LinearMap.mulRight F (A0⁻¹ : Bˣ).val ∘ₗ φ.toLinearMap) - LinearMap.id) ∘ₗ
      (DD H a σ r).subtype ∘ₗ LinearMap.snd _ _ _
  have hL : ∀ x, L x = (δ x.1 + x.1 * N) - (pp • (φ x.2 * (A0⁻¹ : Bˣ)) - x.2) := fun _ => rfl
  let β' : (WW H a σ r P) →ₗ[F] V := β ∘ₗ LinearMap.snd _ _ _ ∘ₗ (WW H a σ r P).subtype
  have ext : ∀ w : (WW H a σ r P), w.1.2 = 0 → w = 0 := fun w h => Subtype.ext (Prod.ext
    (funext fun g => inj _ (by rw [← w.2 g, h]; simp)) h)
  let ψ : A →ₗ[F] (WW H a σ r P) := (LinearMap.prod (LinearMap.pi fun g : H => LinearMap.id -
      LinearMap.mulRight F ((r g)⁻¹ : Aˣ).val ∘ₗ LinearMap.mulLeft F (r g).val)
      (LinearMap.mulRight F P ∘ₗ a.toLinearMap)).codRestrict _ fun x g => by
    change a x * P - a (r g) * σ g (a x * P) = a (x - (r g).val * x * ((r g)⁻¹ : Aˣ)) * P
    simp only [map_mul, map_sub, σa, gP g g.2, sub_mul, mul_assoc]
  have e' : LinearMap.range κ = TrivializableCocycles H a σ r P := by
    rw [LinearMap.range_comp, Submodule.range_subtype]; rfl
  rw [← e']
  refine finrank_range_le_add κ α₀ L β' ψ ((LinearMap.inr F (H → A) B ∘ₗ (DD H a σ r).subtype).codRestrict _
    fun Y => d0 Y.1 Y.2) (DD H a σ r).subtype (fun w => by
      rw [hL]; exact sub_eq_zero.2 (rel w.1.2)) (fun x y h => Subtype.ext
      (congrArg (fun z : (WW H a σ r P) => z.1.2) h)) (fun _ => rfl) Subtype.val_injective
      (fun d => by
        obtain ⟨d₁, k1, d₂, k2, e⟩ := sur d.1 d.2
        exact ⟨(⟨d₁, k1⟩, ⟨d₂, k2⟩), (hL _).trans e.symm⟩) fun w h0 hc => ?_
  have ha : α₁ w.1.2 = 0 := congrArg (fun x : (DD H a σ r) × (DD H a σ r) => (x.1 : B)) h0
  have hb : α₂ w.1.2 = 0 := congrArg (fun x : (DD H a σ r) × (DD H a σ r) => (x.2 : B)) h0
  rw [e1, sub_eq_zero, Units.mul_inv_eq_iff_eq_mul] at ha
  rw [e2] at hb
  obtain ⟨x, hx⟩ := ker w.1.2 ha hb fun s => by
    obtain ⟨i, g, hg, rfl⟩ := cov s
    obtain ⟨X, hX⟩ := β1 w.1 w.2 hc i
    have h4 : σ g w.1.2 = a ((r g)⁻¹ : Aˣ) * (w.1.2 - a (w.1.1 ⟨g, hg⟩) * P) := by
      rw [← w.2 ⟨g, hg⟩, sub_sub_cancel, ← mul_assoc, ri, one_mul]
    refine ⟨c (γ i) (a ((r g)⁻¹ : Aˣ)) * (X - c (γ i) (a (w.1.1 ⟨g, hg⟩))) * c (γ i) (a (r g)), ?_⟩
    rw [← cσ, ← cσ, h4, mul_assoc, ← map_mul (c _) (a _) (σ g P), hP g hg]
    simp only [map_mul, map_sub, hX, sub_mul, mul_assoc]
  exact ⟨x, sub_eq_zero.1 (ext (ψ x - w) (sub_eq_zero.2 hx.symm))⟩
end SemistableCompatibility.SemistableTangentDimensionCount
end
section

open scoped Matrix
open PadicHodge PadicHodge.Z PadicHodge.G BreuilKisin Polynomial Module PerfectRingCohomology.CrystallineLiftingDimension

namespace SemistableCompatibility.SemistableRingOperators
noncomputable section
variable {p : ℕ} [Fact p.Prime] {F : PadicCoeffField p}
attribute [local instance] algebraBdRPlus algB

theorem gSp_C (g : Γ p) (b) : galoisActionPolynomial (OE F) g (C b) = C (gB _ g b) := eval₂_C _ _
theorem gSp_X (g : Γ p) : galoisActionPolynomial (OE F) g X = X + C (logKummerCocycle (OE F) g) := eval₂_X _ _
theorem fSp_C (b) : fSp p (OE F) (C b) = C (fB _ b) := eval₂_C _ _
theorem fSp_X : fSp p (OE F) X = (p : SemistablePeriodRing₂ p (OE F)) * X := eval₂_X _ _
def semistableGaloisAlgHom (g : Γ p) : SemistablePeriodRing₂ p (OE F) →ₐ[F] SemistablePeriodRing₂ p (OE F) :=
  ⟨galoisActionPolynomial (OE F) g, fun x => by
    rw [Polynomial.algebraMap_apply]; exact (gSp_C g _).trans (congrArg C ((gF F g).commutes x))⟩
def semistableFrobeniusAlgHom : SemistablePeriodRing₂ p (OE F) →ₐ[F] SemistablePeriodRing₂ p (OE F) :=
  ⟨fSp p (OE F), fun x => by
    rw [Polynomial.algebraMap_apply]; exact (fSp_C _).trans (congrArg C ((fF F).commutes x))⟩
theorem semistableGaloisAlgHom_apply (g : Γ p) (y) : semistableGaloisAlgHom g y = galoisActionPolynomial (OE F) g y := rfl
theorem fS_apply (y) : semistableFrobeniusAlgHom y = fSp p (OE F) y := rfl
def semistableDerivative : SemistablePeriodRing₂ p (OE F) →ₗ[F] SemistablePeriodRing₂ p (OE F) where
  toFun := derivative
  map_add' := fun _ _ => derivative_add
  map_smul' := fun c y => by
    rw [Algebra.smul_def, Algebra.smul_def, Polynomial.algebraMap_apply, derivative_C_mul]; rfl
theorem semistableDerivative_apply (y : SemistablePeriodRing₂ p (OE F)) : semistableDerivative y = derivative y := rfl

variable [FiniteDimensional ℚ_[p] F]
def semistableToDeRham₂ (F : PadicCoeffField p) [FiniteDimensional ℚ_[p] F] (l : BdRPlus p) (γ : Γ p) : SemistablePeriodRing₂ p (OE F) →ₐ[F] BdRPlus p :=
  eval₂AlgHom (cF F γ) (σDp γ l) fun _ => Commute.all _ _
theorem cS_C (l : BdRPlus p) (γ : Γ p) (b) : semistableToDeRham₂ F l γ (C b) = cF F γ b := eval₂_C _ _
theorem cS_X (l : BdRPlus p) (γ : Γ p) : semistableToDeRham₂ F l γ X = σDp γ l := eval₂_X _ _
theorem cS_ext {l : BdRPlus p} {γ γ' : Γ p} {f : SemistablePeriodRing₂ p (OE F) →+* SemistablePeriodRing₂ p (OE F)} {σ : BdRPlus p →+* BdRPlus p}
    (h1 : ∀ b, semistableToDeRham₂ F l γ (f (C b)) = σ (semistableToDeRham₂ F l γ' (C b))) (h2 : semistableToDeRham₂ F l γ (f X) = σ (semistableToDeRham₂ F l γ' X)) (y) :
    semistableToDeRham₂ F l γ (f y) = σ (semistableToDeRham₂ F l γ' y) := by
  have : (semistableToDeRham₂ F l γ).toRingHom.comp f = σ.comp (semistableToDeRham₂ F l γ').toRingHom := ringHom_ext h1 h2
  exact RingHom.congr_fun this y
variable {l : BdRPlus p} (hl : ∀ g, gD (OE F) g (jD p _ l) = jD p _ l + iota p _ (logKummerCocycle (OE F) g))
include hl in
theorem cS_g (s g : Γ p) (y) : semistableToDeRham₂ F l s (semistableGaloisAlgHom g y) = semistableToDeRham₂ F l (s * g) y := by
  have k := congrArg (cD F s) (hl g)
  rw [cD_gD, cD_jD, map_add, cD_jD, ← coe_bmaxToDeRham_eq_iota (integers_isCoefficientRing F), ← crystallineComponent_eq_deRhamComponent] at k
  refine cS_ext (f := galoisActionPolynomial (OE F) g) (σ := RingHom.id _) (fun b => ?_) ?_ y
  · rw [gSp_C, cS_C, cS_C, cF_gB]; rfl
  · rw [gSp_X, map_add, cS_X, cS_C, cS_X, k]; rfl
theorem cS_u {u : Γ p} (hu : u ∈ F.fixingSubgroup) (γ : Γ p) (y) :
    semistableToDeRham₂ F l (u * γ) y = σDp u (semistableToDeRham₂ F l γ y) := by
  refine cS_ext (f := RingHom.id _) (fun b => ?_) ?_ y
  · rw [RingHom.id_apply, cS_C, cS_C, crystallineComponent_eq_deRhamComponent, crystallineComponent_eq_deRhamComponent, cD_fixing_mul hu]
  · rw [RingHom.id_apply, cS_X, cS_X, σDp_mul]
include hl in
theorem cS_conj {u : Γ p} (hu : u ∈ F.fixingSubgroup) (γ : Γ p) (y) :
    semistableToDeRham₂ F l γ (semistableGaloisAlgHom (γ⁻¹ * u * γ) y) = σDp u (semistableToDeRham₂ F l γ y) := by
  rw [cS_g hl, ← cS_u hu]; congr 2; group
theorem cS_t (γ : Γ p) : semistableToDeRham₂ F l γ (tSp p _) = fD p (epsL γ) * Z.tD p := by
  rw [cS_C, cF_tB]
end
end SemistableCompatibility.SemistableRingOperators
end
section

open scoped Matrix
open PadicHodge PadicHodge.Z PadicHodge.G BreuilKisin Polynomial Module PerfectRingCohomology.CrystallineLiftingDimension

namespace SemistableCompatibility.PeriodMatrixInverseRelations
noncomputable section
section gen
variable {R : Type} [CommRing R] {n : ℕ}
theorem C_mem_nonZeroDivisors_of_mem {t : R} (ht : t ∈ nonZeroDivisors R) : C t ∈ nonZeroDivisors R[X] :=
  Polynomial.mem_nonZeroDivisors_iff.2 fun a h => by
    rw [smul_C, smul_eq_mul, C_eq_zero] at h
    exact (mem_nonZeroDivisors_iff.1 ht).2 a h
theorem map_derivative_mul {m k : ℕ} (A : Matrix (Fin n) (Fin m) R[X]) (B : Matrix (Fin m) (Fin k) R[X]) :
    (A * B).map (fun f => derivative f) = A.map (fun f => derivative f) * B + A * B.map fun f => derivative f := by
  ext i j
  simp only [Matrix.map_apply, Matrix.mul_apply, Matrix.add_apply, derivative_sum, derivative_mul,
    Finset.sum_add_distrib]
theorem map_C_map_derivative {m : ℕ} (A : Matrix (Fin n) (Fin m) R) : (A.map C).map (fun f => derivative f) = 0 := by
  ext i j; simp
theorem const_of (hR : ∀ k : ℕ, IsUnit ((k + 1 : ℕ) : R)) {y : R[X]} (h : derivative y = 0) :
    y = C (y.coeff 0) := by
  ext k
  rcases k with _ | k
  · simp
  · have := congrArg (fun f => coeff f k) h
    simp only [coeff_derivative, coeff_zero] at this
    rw [coeff_C, if_neg (Nat.succ_ne_zero k)]
    have e : ((k : R) + 1) = ((k + 1 : ℕ) : R) := by push_cast; ring
    rw [e] at this
    exact (hR k).mul_left_eq_zero.1 this
theorem eq_zero_of_derivative_eq_neg_mul_of_coeff_zero (hR : ∀ k : ℕ, IsUnit ((k + 1 : ℕ) : R)) {m : ℕ} {D : Matrix (Fin m) (Fin n) R[X]}
    {N : Matrix (Fin n) (Fin n) R} (h : D.map (fun f => derivative f) = -(D * N.map C))
    (h0 : ∀ i j, (D i j).coeff 0 = 0) : D = 0 := by
  have key : ∀ k, ∀ i j, (D i j).coeff k = 0 := by
    intro k
    induction k with
    | zero => exact h0
    | succ k ih =>
      intro i j
      have := congrArg (fun f => coeff f k) (congrFun (congrFun h i) j)
      simp only [Matrix.map_apply, coeff_derivative, Matrix.neg_apply, Matrix.mul_apply, coeff_neg,
        finsetSum_coeff, coeff_mul_C, ih, zero_mul, Finset.sum_const_zero, neg_zero] at this
      have e : ((k : R) + 1) = ((k + 1 : ℕ) : R) := by push_cast; ring
      rw [e] at this
      exact (hR k).mul_left_eq_zero.1 this
  ext i j k
  simp [key]
end gen

section sp
variable {p : ℕ} [Fact p.Prime] {A : Type} [CommRing A] [Algebra ℤ_[p] A]
theorem gSp_comp (g : Γ p) (y : SemistablePeriodRing₂ p A) : galoisActionPolynomial A g y = (y.map (gB A g)).comp (X + C (logKummerCocycle A g)) := by
  rw [comp, eval₂_map]; rfl
theorem fSp_comp (y : SemistablePeriodRing₂ p A) : fSp p A y = (y.map (fB A)).comp ((p : SemistablePeriodRing₂ p A) * X) := by
  rw [comp, eval₂_map]; rfl
theorem dSp_g (g : Γ p) (y : SemistablePeriodRing₂ p A) : derivative (galoisActionPolynomial A g y) = galoisActionPolynomial A g (derivative y) := by
  rw [gSp_comp, gSp_comp, derivative_comp, derivative_map]
  simp
theorem dSp_f (y : SemistablePeriodRing₂ p A) : derivative (fSp p A y) = (p : SemistablePeriodRing₂ p A) * fSp p A (derivative y) := by
  rw [fSp_comp, fSp_comp, derivative_comp, derivative_map]
  simp
theorem c0_f (y : SemistablePeriodRing₂ p A) : (fSp p A y).coeff 0 = fB A (y.coeff 0) := by
  rw [fSp_comp, coeff_zero_eq_eval_zero, eval_comp, coeff_zero_eq_eval_zero]
  simp [eval_map, ← coeff_zero_eq_eval_zero, coeff_map]
end sp
section ker
open SemistableCompatibility.SemistableRingOperators BreuilKisin.ART
variable {p : ℕ} [Fact p.Prime] {F : PadicCoeffField p} [FiniteDimensional ℚ_[p] F] {n : ℕ}
attribute [local instance] algebraBdRPlus algB
theorem unitS (k : ℕ) : IsUnit ((k + 1 : ℕ) : BmaxPlusWithCoefficients p (OE F)) := by
  have h : ((k + 1 : ℕ) : F) ≠ 0 := Nat.cast_ne_zero.2 (Nat.succ_ne_zero k)
  have := (IsUnit.mk0 _ h).map (coefficientFieldToPeriodRing₂ F)
  simpa using this
theorem tSp_pow_mem_nonZeroDivisors (c : ℕ) : tSp p (OE F) ^ c ∈ nonZeroDivisors (SemistablePeriodRing₂ p (OE F)) := by
  rw [← map_pow]; exact C_mem_nonZeroDivisors_of_mem (pow_mem (max _ (integers_isCoefficientRing F)).t_nzd c)
variable {P Q : Matrix (Fin n) (Fin n) (SemistablePeriodRing₂ p (OE F))} {c : ℕ} {a : GL (Fin n) (BmaxPlusWithCoefficients p (OE F))}
  {N : Matrix (Fin n) (Fin n) (BmaxPlusWithCoefficients p (OE F))}
theorem derivative_quasiInverse_eq (PQ : P * Q = tSp p (OE F) ^ c • 1) (dP : P.map (fun f => derivative f) = -(P * N.map C)) :
    Q.map (fun f => derivative f) = N.map C * Q := by
  refine matrix_left_cancel_of_mul_eq_smul_one (tSp_pow_mem_nonZeroDivisors c) PQ ?_
  have := map_derivative_mul P Q
  rw [PQ, dP] at this
  have e : ((tSp p (OE F) ^ c • (1 : Matrix (Fin n) (Fin n) (SemistablePeriodRing₂ p (OE F)))).map fun f => derivative f) = 0 := by
    ext i j; by_cases h : i = j <;> simp [h, Matrix.one_apply, ← map_pow]
  rw [e, neg_mul] at this
  rw [← Matrix.mul_assoc]; exact (neg_add_eq_zero.1 this.symm).symm
theorem frobenius_quasiInverse_eq (PQ : P * Q = tSp p (OE F) ^ c • 1) (φP : P.map (fSp p _) = P * a.val.map C) :
    a.val.map C * Q.map (fSp p _) = (p : SemistablePeriodRing₂ p (OE F)) ^ c • Q := by
  refine matrix_left_cancel_of_mul_eq_smul_one (tSp_pow_mem_nonZeroDivisors c) PQ ?_
  have e : fSp p (OE F) (tSp p (OE F)) = (p : SemistablePeriodRing₂ p (OE F)) * tSp p (OE F) := by
    rw [fSp_C, (max _ (integers_isCoefficientRing F)).t_phi, map_mul, map_natCast]
  rw [← Matrix.mul_assoc, ← φP, ← Matrix.map_mul, PQ, Matrix.mul_smul, PQ, smul_smul, ← mul_pow, ← e,
    ← map_pow]
  ext i j; by_cases h : i = j <;> simp [h, Matrix.one_apply]
end ker
end
end SemistableCompatibility.PeriodMatrixInverseRelations
end
section

open scoped Matrix
open PadicHodge PadicHodge.Z PadicHodge.G BreuilKisin BreuilKisin.ART Polynomial Module PerfectRingCohomology.CrystallineLiftingDimension SemistableCompatibility.SemistableRingOperators SemistableCompatibility.PeriodMatrixInverseRelations

namespace SemistableCompatibility.DeRhamImagePeriodKernel
noncomputable section
variable {p : ℕ} [Fact p.Prime] {F : PadicCoeffField p} [FiniteDimensional ℚ_[p] F] {n : ℕ}
attribute [local instance] algebraBdRPlus algB
variable {P Q : Matrix (Fin n) (Fin n) (SemistablePeriodRing₂ p (OE F))} {c : ℕ} {a : GL (Fin n) (BmaxPlusWithCoefficients p (OE F))}
  {N : Matrix (Fin n) (Fin n) (BmaxPlusWithCoefficients p (OE F))} {l : BdRPlus p}

theorem deRham_image_mul_quasiInverse (PQ : P * Q = tSp p (OE F) ^ c • 1) (s : Γ p) :
    P.map (semistableToDeRham₂ F l s) * Q.map (semistableToDeRham₂ F l s) = (fD p (epsL s) * Z.tD p) ^ c • 1 := by
  rw [← Matrix.map_mul, PQ, ← cS_t (F := F) (l := l), ← map_pow]
  ext i j; by_cases e : i = j <;> simp [e]

theorem exists_eq_map_mul_of_deRham (PQ : P * Q = tSp p (OE F) ^ c • 1) (φP : P.map (fSp p _) = P * a.val.map C)
    (dP : P.map (fun f => derivative f) = -(P * N.map C)) (Y : Matrix (Fin n) (Fin n) (SemistablePeriodRing₂ p (OE F)))
    (h1 : Y.map (fSp p _) = Y * a.val.map C) (h0 : Y.map (fun f => derivative f) + Y * N.map C = 0)
    (h2 : ∀ s, ∃ X, Y.map (semistableToDeRham₂ F l s) = X * P.map (semistableToDeRham₂ F l s)) :
    ∃ x : Matrix (Fin n) (Fin n) F, Y = x.map (algebraMap F (SemistablePeriodRing₂ p (OE F))) * P := by
  have QP := mul_comm_of_smul (tSp_pow_mem_nonZeroDivisors c) PQ
  have dM : (Y * Q).map (fun f => derivative f) = 0 := by
    rw [map_derivative_mul, derivative_quasiInverse_eq PQ dP, eq_neg_of_add_eq_zero_left h0, neg_mul, ← Matrix.mul_assoc, neg_add_cancel]
  have cM : ∀ i j, (Y * Q) i j = C (((Y * Q) i j).coeff 0) := fun i j =>
    const_of unitS (congrFun (congrFun dM i) j)
  have fM : ∀ i j, fB _ (((Y * Q) i j).coeff 0) = (p : BmaxPlusWithCoefficients p (OE F)) ^ c * ((Y * Q) i j).coeff 0 :=
    fun i j => by
      have e : (Y * Q).map (fSp p _) = (p : SemistablePeriodRing₂ p (OE F)) ^ c • (Y * Q) := by
        rw [Matrix.map_mul, h1, Matrix.mul_assoc, frobenius_quasiInverse_eq PQ φP, Matrix.mul_smul]
      have := congrArg (fun f => coeff f 0) (congrFun (congrFun e i) j)
      simp only [Matrix.map_apply, c0_f, Matrix.smul_apply, smul_eq_mul] at this
      rw [this, ← map_natCast C, ← map_pow, coeff_C_mul]
  have dv : ∀ i j s, Z.tD p ^ c ∣ cF F s (((Y * Q) i j).coeff 0) := fun i j s => by
    obtain ⟨X, hX⟩ := h2 s
    have e : (Y * Q).map (semistableToDeRham₂ F l s) = (fD p (epsL s) * Z.tD p) ^ c • X := by
      rw [Matrix.map_mul, hX, Matrix.mul_assoc, deRham_image_mul_quasiInverse PQ, Matrix.mul_smul, Matrix.mul_one]
    have := congrFun (congrFun e i) j
    rw [Matrix.map_apply, cM, cS_C, Matrix.smul_apply, smul_eq_mul, mul_pow] at this
    rw [this, mul_comm (fD p (epsL s) ^ c), mul_assoc]
    exact dvd_mul_right _ _
  choose y hy using fun i j => eq_t_pow_mul_of_frobenius_eigen (fM i j) (dv i j)
  have e : Y * Q = tSp p (OE F) ^ c • (Matrix.of y).map (algebraMap F (SemistablePeriodRing₂ p (OE F))) := by
    ext i j
    rw [cM, hy, Matrix.smul_apply, Matrix.map_apply, Matrix.of_apply, Polynomial.algebraMap_apply,
      smul_eq_mul, map_mul, map_pow]
    rfl
  refine ⟨Matrix.of y, Matrix.ext fun i j => ?_⟩
  have k : tSp p (OE F) ^ c • Y = tSp p (OE F) ^ c • ((Matrix.of y).map (algebraMap F _) * P) := by
    rw [← Matrix.smul_mul, ← e, Matrix.mul_assoc, QP, Matrix.mul_smul, Matrix.mul_one]
  have := congrFun (congrFun k i) j
  simp only [Matrix.smul_apply, smul_eq_mul] at this
  exact sub_eq_zero.1 ((mem_nonZeroDivisors_iff.1 (tSp_pow_mem_nonZeroDivisors c)).1 _ (by rw [mul_sub, this, sub_self]))
end
end SemistableCompatibility.DeRhamImagePeriodKernel
end
section

open scoped Matrix
open PadicHodge PadicHodge.Z PadicHodge.G BreuilKisin BreuilKisin.ART Polynomial Module PerfectRingCohomology.CrystallineLiftingDimension SemistableCompatibility.SemistableRingOperators SemistableCompatibility.PeriodMatrixInverseRelations

namespace SemistableCompatibility.InvariantColumnSpan
noncomputable section
variable {p : ℕ} [Fact p.Prime] {n d : ℕ} {A : Type} [CommRing A] [Algebra ℤ_[p] A]
theorem semistable_galois_apply_C (g : Γ p) (b : BmaxPlusWithCoefficients p A) : galoisActionPolynomial A g (C b) = C (gB A g b) := eval₂_C _ _
theorem invariant_eq_period_mul_const {K : PadicCoeffField p} (hI : SemistableCompatibility.T.PeriodInvariants₂ p) (hA : Coef p A) (hF : FF p A) (hK : FiniteDimensional ℚ_[p] K)
    {ρ : Γ p → GL (Fin n) A} {c : ℕ} {P Q : Matrix (Fin n) (Fin n) (SemistablePeriodRing₂ p A)}
    (hP : HasInvariantPeriodColumns K.fixingSubgroup ρ P) (h : P * Q = tSp p A ^ c • 1) {X : Matrix (Fin n) (Fin d) (SemistablePeriodRing₂ p A)}
    (hX : HasInvariantPeriodColumns K.fixingSubgroup ρ X) :
    ∃ r : Matrix (Fin n) (Fin d) (BmaxPlusWithCoefficients p A), (∀ i j, r i j ∈ K0 A K) ∧ X = P * r.map C := by
  have ht : tSp p A ^ c ∈ nonZeroDivisors (SemistablePeriodRing₂ p A) := by
    rw [← map_pow]; exact C_mem_nonZeroDivisors_of_mem (pow_mem (max A hA).t_nzd c)
  have : ∀ i j, ∃ b ∈ K0 A K, (Q * X) i j = C (tB p A ^ c * b) := fun i j =>
    hI.inv A K c _ hF hK fun g hg => by
      have e1 : P.map (galoisActionPolynomial A g) * (Q * X).map (galoisActionPolynomial A g) =
          (C (W.zB p A (chi g)) ^ c * tSp p A ^ c) • X.map (galoisActionPolynomial A g) := by
        rw [← Matrix.map_mul, ← Matrix.mul_assoc, h, Matrix.smul_mul, Matrix.one_mul]
        ext i j
        simp only [Matrix.map_apply, Matrix.smul_apply, smul_eq_mul, map_mul, map_pow, semistable_galois_apply_C]
        rw [show gB A g (tB p A) = W.zB p A (chi g) * tB p A from W.σ_t g, map_mul]
        ring
      have e2 : P * (Q * X).map (galoisActionPolynomial A g) = (C (W.zB p A (chi g)) ^ c * tSp p A ^ c) • X := by
        calc P * (Q * X).map (galoisActionPolynomial A g)
            = ((ρ g).val.map (coeffToPolynomialPeriods p A) * P.map (galoisActionPolynomial A g)) * (Q * X).map (galoisActionPolynomial A g) := by rw [hP g hg]
          _ = (ρ g).val.map (coeffToPolynomialPeriods p A) * (P.map (galoisActionPolynomial A g) * (Q * X).map (galoisActionPolynomial A g)) := Matrix.mul_assoc _ _ _
          _ = _ := by rw [e1, Matrix.mul_smul, hX g hg]
      have : (Q * X).map (galoisActionPolynomial A g) = C (W.zB p A (chi g)) ^ c • (Q * X) := matrix_left_cancel_of_mul_eq_smul_one ht h (by
        rw [e2, Matrix.mul_smul, ← Matrix.mul_assoc, h, Matrix.smul_mul, Matrix.one_mul, smul_smul])
      exact congrFun (congrFun this i) j
  choose r h1 h2 using this
  refine ⟨.of r, h1, Matrix.ext fun i j => (mul_cancel_left_mem_nonZeroDivisors ht).1 ?_⟩
  have : P * (Q * X) = P * (tSp p A ^ c • (Matrix.of r).map C) :=
    congrArg _ (Matrix.ext fun i j => by
      rw [h2, Matrix.smul_apply, Matrix.map_apply, Matrix.of_apply, smul_eq_mul, map_mul, map_pow])
  rw [← Matrix.mul_assoc, h, Matrix.smul_mul, Matrix.one_mul, Matrix.mul_smul] at this
  exact congrFun (congrFun this i) j

theorem invP_mul_map_C {K : PadicCoeffField p} (hF : FF p A) (hK : FiniteDimensional ℚ_[p] K) {ρ : Γ p → GL (Fin n) A}
    {P : Matrix (Fin n) (Fin n) (SemistablePeriodRing₂ p A)} (hP : HasInvariantPeriodColumns K.fixingSubgroup ρ P) {r : Matrix (Fin n) (Fin d) (BmaxPlusWithCoefficients p A)}
    (hr : ∀ i j, r i j ∈ K0 A K) : HasInvariantPeriodColumns K.fixingSubgroup ρ (P * r.map C) := fun g hg => by
  rw [Matrix.map_mul, ← Matrix.mul_assoc, hP g hg]
  congr 1
  refine Matrix.ext fun i j => ?_
  exact (semistable_galois_apply_C g _).trans (congrArg C (((iv' p A K hF hK).fix _ (hr i j)).2.2 g hg))
end
end SemistableCompatibility.InvariantColumnSpan
end
section

open scoped Matrix
open PadicHodge PadicHodge.Z PadicHodge.G BreuilKisin BreuilKisin.ART Polynomial Module PerfectRingCohomology.CrystallineLiftingDimension SemistableCompatibility.SemistableRingOperators SemistableCompatibility.PeriodMatrixInverseRelations SemistableCompatibility.InvariantColumnSpan

namespace SemistableCompatibility.InvariantModuleFiniteness
noncomputable section
variable {p : ℕ} [Fact p.Prime] {F : PadicCoeffField p} [FiniteDimensional ℚ_[p] F] {n : ℕ}
attribute [local instance] algebraBdRPlus algB
abbrev semistableMatrixAlgHom (F : PadicCoeffField p) (n : ℕ) : Matrix (Fin n) (Fin n) F →ₐ[F] Matrix (Fin n) (Fin n) (SemistablePeriodRing₂ p (OE F)) :=
  (Algebra.ofId F (SemistablePeriodRing₂ p (OE F))).mapMatrix
theorem semistableMatrixAlgHom_r (ρ : Γ p → GL (Fin n) (OE F)) (g : Γ p) :
    semistableMatrixAlgHom F n (rF ρ g).val = (ρ g).val.map (coeffToPolynomialPeriods p _) := Matrix.ext fun _ _ => by
  change C (coefficientFieldToPeriodRing₂ F _) = C (aB _ _); rw [← aF_toE F]; rfl
def kZero : Matrix (Fin n) (Fin n) (SemistablePeriodRing₂ p (OE F)) →ₗ[F] Matrix (Fin n) (Fin n) (BmaxPlusWithCoefficients p (OE F)) where
  toFun M := M.map fun f => f.coeff 0
  map_add' _ _ := Matrix.ext fun _ _ => coeff_add _ _ _
  map_smul' c M := Matrix.ext fun _ _ => by
    change (c • M _ _).coeff 0 = c • (M _ _).coeff 0
    rw [Algebra.smul_def, Algebra.smul_def, Polynomial.algebraMap_apply, coeff_C_mul]

variable {P Q : Matrix (Fin n) (Fin n) (SemistablePeriodRing₂ p (OE F))} {c : ℕ} {ρ : Γ p → GL (Fin n) (OE F)}
theorem finite_semistable_invariants (hI : SemistableCompatibility.T.PeriodInvariants₂ p) {K : PadicCoeffField p} (hK : FiniteDimensional ℚ_[p] K)
    (hH : ∀ γ : Γ p, ∀ u ∈ F.fixingSubgroup, γ⁻¹ * u * γ ∈ K.fixingSubgroup)
    (iP : HasInvariantPeriodColumns K.fixingSubgroup ρ P) (PQ : P * Q = tSp p (OE F) ^ c • 1) :
    Module.Finite F (DD K.fixingSubgroup (semistableMatrixAlgHom F n) (fun g => (semistableGaloisAlgHom g).mapMatrix) (rF ρ)) := by
  have hO := integers_isCoefficientRing F
  have ffO := PointClosedness.ffO (E := F) inferInstance
  have I := iv' p _ K ffO hK
  have QP := mul_comm_of_smul (tSp_pow_mem_nonZeroDivisors c) PQ
  have rep : ∀ Y ∈ DD K.fixingSubgroup (semistableMatrixAlgHom F n) (fun g => (semistableGaloisAlgHom g).mapMatrix) (rF ρ),
      ∃ r : Matrix (Fin n) (Fin n) (BmaxPlusWithCoefficients p (OE F)), (∀ i j, r i j ∈ K0 (OE F) K) ∧
        Q * Y = tSp p (OE F) ^ c • r.map C := fun Y hY => by
    obtain ⟨r, r1, r2⟩ := invariant_eq_period_mul_const hI hO ffO hK iP PQ (X := Y) fun g hg => by
      rw [← semistableMatrixAlgHom_r]; exact hY g hg
    exact ⟨r, r1, by rw [r2, ← Matrix.mul_assoc, QP, Matrix.smul_mul, Matrix.one_mul]⟩
  choose s hs using ex_γ (F := F)
  let θ : Matrix (Fin n) (Fin n) (SemistablePeriodRing₂ p (OE F)) →ₗ[F] (Sg F → Fin n → Fin n → BdRPlus p) :=
    LinearMap.pi fun σ => (cF F (s σ)).mapMatrix.toLinearMap ∘ₗ kZero ∘ₗ LinearMap.mulLeft F Q
  let L : (Sg F → Fin n → Fin n → F) →ₗ[F] (Sg F → Fin n → Fin n → BdRPlus p) :=
    LinearMap.pi fun σ => LinearMap.pi fun i => LinearMap.pi fun j =>
      LinearMap.toSpanSingleton F _ (cF F (s σ) (tB p _ ^ c)) ∘ₗ LinearMap.proj j ∘ₗ LinearMap.proj i ∘ₗ
        LinearMap.proj σ
  have hθ : ∀ Y σ i j, θ Y σ i j = cF F (s σ) (((Q * Y) i j).coeff 0) := fun _ _ _ _ => rfl
  refine .of_injective ((θ ∘ₗ Submodule.subtype _).codRestrict (LinearMap.range L) fun Y => ?_)
    ((injective_iff_map_eq_zero _).2 fun Y h => Subtype.ext ?_)
  · obtain ⟨r, r1, r2⟩ := rep Y.1 Y.2
    choose x x1 x2 using fun σ i j => BreuilKisin.GaloisInvariantsOfPeriods.exists_eq_of_invariant_BdR F.fixingSubgroup_isOpen (x := cF F (s σ) (r i j))
      fun u hu => by rw [← cF_gB_conj hu, (I.fix _ (r1 i j)).2.2 _ (hH _ u hu)]
    refine ⟨fun σ i j => ⟨x σ i j, fix_F (x1 σ i j)⟩, funext fun σ => funext fun i => funext fun j => ?_⟩
    change (⟨x σ i j, fix_F (x1 σ i j)⟩ : F) • cF F (s σ) (tB p _ ^ c) = θ Y.1 σ i j
    rw [hθ, r2, Matrix.smul_apply, Matrix.map_apply, smul_eq_mul, ← map_pow, ← map_mul, coeff_C_zero,
      map_mul, x2, mul_comm, Algebra.smul_def]
    rfl
  · obtain ⟨r, -, r2⟩ := rep Y.1 Y.2
    have : Q * Y.1 = Q * 0 := by
      rw [Matrix.mul_zero, r2]
      refine Matrix.ext fun i j => ?_
      rw [Matrix.smul_apply, Matrix.map_apply, smul_eq_mul, ← map_pow, ← map_mul, Matrix.zero_apply,
        C_eq_zero]
      refine bmaxToDeRham_injective hO (deRhamProj_ext fun σ => ?_)
      have h0 : θ Y.1 σ i j = 0 := congrFun (congrFun (congrFun (congrArg Subtype.val h) σ) i) j
      rw [hθ, r2, Matrix.smul_apply, Matrix.map_apply, smul_eq_mul, ← map_pow, ← map_mul,
        coeff_C_zero] at h0
      have := congrArg (σDp (s σ)⁻¹) h0
      rw [crystallineComponent_eq_deRhamComponent, cD_eq_piD, ← σDp_mul, inv_mul_cancel, σDp_one, map_zero, hs] at this
      rw [this, map_zero, map_zero]
    exact matrix_left_cancel_of_mul_eq_smul_one (tSp_pow_mem_nonZeroDivisors c) QP this
end
end SemistableCompatibility.InvariantModuleFiniteness
end
section

open scoped Matrix
open PadicHodge PadicHodge.Z PadicHodge.G BreuilKisin Polynomial Module Matrix.GeneralLinearGroup PerfectRingCohomology.CrystallineLiftingDimension SemistableCompatibility.SemistableRingOperators SemistableCompatibility.DeRhamImagePeriodKernel

namespace SemistableCompatibility.SemistableCocycleShape
noncomputable section
variable {p : ℕ} [Fact p.Prime] {F : PadicCoeffField p} [FiniteDimensional ℚ_[p] F] {n : ℕ}
attribute [local instance] algebraBdRPlus algB
variable {P Q : Matrix (Fin n) (Fin n) (SemistablePeriodRing₂ p (OE F))} {c : ℕ} {H : Subgroup (Γ p)}
  {ρ : Γ p → GL (Fin n) (OE F)} {l : BdRPlus p}
  (hl : ∀ g, gD (OE F) g (jD p _ l) = jD p _ l + iota p _ (logKummerCocycle (OE F) g))
include hl in
theorem map_semistableToDeRham_galoisAction (γ : Γ p) {u : Γ p} (hu : u ∈ F.fixingSubgroup) (x : Matrix (Fin n) (Fin n) (OE F))
    (Y : Matrix (Fin n) (Fin n) (SemistablePeriodRing₂ p (OE F))) :
    (x.map (coeffToPolynomialPeriods p _) * Y.map (galoisActionPolynomial (OE F) (γ⁻¹ * u * γ))).map (semistableToDeRham₂ F l γ) =
      x.map ((fD p).comp (OE F).val.toRingHom) * (Y.map (semistableToDeRham₂ F l γ)).map (σDp u) := by
  rw [Matrix.map_mul]
  congr 1 <;> ext i j
  exacts [(cS_C l γ _).trans (cF_aB γ _), cS_conj hl hu γ _]
include hl in
theorem shapeS (γ : Γ p) (hH : ∀ u ∈ F.fixingSubgroup, γ⁻¹ * u * γ ∈ H) (inv : HasInvariantPeriodColumns H ρ P)
    (PQ : P * Q = tSp p (OE F) ^ c • 1) (ht : IsHodgeTateLocal H (toL ρ)) (hom : Hom H ρ) :
    ∃ (lam : Fin n → ℕ) (G M : GL (Fin n) (BdRPlus p)),
      (∀ u ∈ F.fixingSubgroup, G.val.map (σDp u) = G.val) ∧
      P.map (semistableToDeRham₂ F l γ) * G.val = M.val * Matrix.diagonal (fun l => Z.tD p ^ lam l) ∧
      (∀ u ∈ F.fixingSubgroup, (ρ (γ⁻¹ * u * γ)).val.map ((fD p).comp (OE F).val.toRingHom) *
        M.val.map (σDp u) * Matrix.diagonal (fun l => fD p (epsL u) ^ lam l) = M.val) ∧
      HasHT H (toL ρ) γ (Finset.univ.val.map fun l => (lam l : ℤ)) := by
  have o := F.fixingSubgroup_isOpen
  have h1 : ∀ u ∈ F.fixingSubgroup, (ρ (γ⁻¹ * u * γ)).val.map ((fD p).comp (OE F).val.toRingHom) *
      (P.map (semistableToDeRham₂ F l γ)).map (σDp u) = P.map (semistableToDeRham₂ F l γ) := fun u hu => by
    rw [← map_semistableToDeRham_galoisAction hl γ hu, inv _ (hH u hu)]
  obtain ⟨v, hv⟩ := ((associated_unit_mul_left _ _ (eps_unit γ)).trans associated_tBdRPlus_xi).pow_pow (n := c)
  obtain ⟨G, M₀, lam, -, g1, g2⟩ := core (bdRPlusProperties_holds p) n c _ (P.map (semistableToDeRham₂ F l γ)) (v.val • Q.map (semistableToDeRham₂ F l γ)) o
    (by rw [Matrix.mul_smul, deRham_image_mul_quasiInverse PQ, smul_smul, mul_comm, hv]) fun u hu => ⟨map _ (ρ _), h1 u hu⟩
  obtain ⟨w, hw⟩ := associated_tBdRPlus_xi (p := p)
  let D : GL (Fin n) (BdRPlus p) := ⟨.diagonal fun l => w.val ^ lam l, .diagonal fun l => w⁻¹.val ^ lam l,
    by simp [← mul_pow], by simp [← mul_pow]⟩
  have g1' : ∀ u ∈ F.fixingSubgroup, (map (fD p) G).val.map (σDp u) = (map (fD p) G).val :=
    fun u hu => Matrix.ext fun i j =>
      (galois_algClosureToBdRPlus u _).trans (congrArg (fD p) (congrFun (congrFun (g1 u hu) i) j))
  have g2' : P.map (semistableToDeRham₂ F l γ) * (map (fD p) G).val =
      (M₀ * D).val * Matrix.diagonal (fun l => Z.tD p ^ lam l) := by
    rw [← coe_algClosureToBdRPlus] at g2
    rw [Units.val_mul, Matrix.mul_assoc, Matrix.diagonal_mul_diagonal]
    simp only [← mul_pow, mul_comm w.val, hw]
    exact g2
  generalize M₀ * D = M at g2'
  have g3 : ∀ u ∈ F.fixingSubgroup, (ρ (γ⁻¹ * u * γ)).val.map ((fD p).comp (OE F).val.toRingHom) *
      M.val.map (σDp u) * Matrix.diagonal (fun l => fD p (epsL u) ^ lam l) = M.val := fun u hu => by
    have := congrArg (· * (map (fD p) G).val) (h1 u hu)
    rw [g2', Matrix.mul_assoc, ← g1' u hu, ← Matrix.map_mul, g2', Matrix.map_mul, ← Matrix.mul_assoc,
      Matrix.diagonal_map (map_zero _)] at this
    ext i l
    have e := congrFun (congrFun this i) l
    rw [Matrix.mul_diagonal, Matrix.mul_diagonal, map_pow, galois_tBdRPlus_eq_cyclotomic_mul, mul_pow, ← mul_assoc] at e
    rw [Matrix.mul_diagonal]
    exact mul_right_cancel₀ (pow_ne_zero _ tBdRPlus_ne_zero) e
  refine ⟨lam, _, M, g1', g2', g3, ?_⟩
  have := (((local_admissibility_laws p).res n H _ (toL ρ) (fun u => toL ρ (γ⁻¹ * u * γ)) 1 γ o hH (by simp)).2.2.2.1 ht).2 1
  rw [one_mul] at this
  refine (this _).2 (hasHT_of_invariant_columns 1 o (fun a ha b hb => ?_) o (fun v hv g _ => Matrix.ext fun i j =>
    (IntermediateField.mem_fixingSubgroup_iff _ _).1 hv _ ((ρ _).val i j).2.1) o le_rfl
    (M.val.map (thD p)) (M.isUnit.map (thD p).mapMatrix) _ fun g hg l => ?_)
  · rw [show γ⁻¹ * (a * b) * γ = γ⁻¹ * a * γ * (γ⁻¹ * b * γ) by group]
    simp only [toL, hom _ (hH a ha) _ (hH b hb), map_mul]
  · ext i
    have e6 := congrArg (thD p) (congrFun (congrFun (g3 g hg) i) l)
    rw [Matrix.mul_diagonal, mul_comm] at e6
    simp only [map_mul, map_pow, thetaBdR_algClosureToBdRPlus, Matrix.mul_apply, map_sum, Matrix.map_apply, thetaBdR_galois,
      RingHom.comp_apply] at e6
    simp only [twistedSemilinearAction, zpow_natCast, Pi.smul_apply, smul_eq_mul, Matrix.mulVec, dotProduct]
    exact e6

end
end SemistableCompatibility.SemistableCocycleShape
end
section

open scoped Matrix
open PadicHodge PadicHodge.Z BreuilKisin Polynomial Module PerfectRingCohomology.CrystallineLiftingDimension SemistableCompatibility.SemistableRingOperators

namespace SemistableCompatibility.SemistableCocycleSpace
noncomputable section
variable {p : ℕ} [Fact p.Prime]
attribute [local instance] algebraBdRPlus algB
abbrev SemistableCocycles (F : PadicCoeffField p) [FiniteDimensional ℚ_[p] F] {n : ℕ} (H : Subgroup (Γ p))
    (ρ : Γ p → GL (Fin n) (OE F)) (P : Matrix (Fin n) (Fin n) (SemistablePeriodRing₂ p (OE F))) :
    Submodule F (H → Matrix (Fin n) (Fin n) F) :=
  TrivializableCocycles H (Algebra.ofId F (SemistablePeriodRing₂ p (OE F))).mapMatrix (fun g => (semistableGaloisAlgHom g).mapMatrix) (rF ρ) P
variable (p) in
def SemistableCocycleDimBound : Prop := ∀ (F K : PadicCoeffField p) [FiniteDimensional ℚ_[p] F] (n c : ℕ) (ρ : Γ p → GL (Fin n) (OE F))
  (P Q : Matrix (Fin n) (Fin n) (SemistablePeriodRing₂ p (OE F))) (ι : Type) [Fintype ι] (γ : ι → Γ p) (μ : ι → Multiset ℤ),
  FiniteDimensional ℚ_[p] K → (∀ γ : Γ p, ∀ u ∈ F.fixingSubgroup, γ⁻¹ * u * γ ∈ K.fixingSubgroup) →
  HasInvariantPeriodColumns K.fixingSubgroup ρ P → P * Q = tSp p (OE F) ^ c • (1 : Matrix (Fin n) (Fin n) _) →
  IsHodgeTateLocal K.fixingSubgroup (toL ρ) → Hom K.fixingSubgroup ρ → IsRepL K.fixingSubgroup (toL ρ) →
  IsWeilDeligneGeneric K.fixingSubgroup (toL ρ) → (∀ s, ∃ i, ∃ g ∈ K.fixingSubgroup, s = γ i * g) →
  (∀ i i', ∀ g ∈ K.fixingSubgroup, γ i = γ i' * g → i = i') →
  (∀ i, HasHT K.fixingSubgroup (toL ρ) (γ i) (μ i)) →
  Module.Finite F (SemistableCocycles F K.fixingSubgroup ρ P) ∧
    finrank F (SemistableCocycles F K.fixingSubgroup ρ P) ≤ n ^ 2 + ∑ i, PerfectRingCohomology.inv (μ i)
end
end SemistableCompatibility.SemistableCocycleSpace
end
section

open scoped Matrix
open PadicHodge PadicHodge.Z PadicHodge.G BreuilKisin BreuilKisin.ART Polynomial Module PerfectRingCohomology.CrystallineLiftingDimension

namespace SemistableCompatibility.PolynomialPeriodLift
noncomputable section
section gen
variable {B B' : Type} [CommRing B] [CommRing B']
def polynomialDualLift (f : B →+* B') (S : B →+ B') (h : ∀ a b, S (a * b) = f a * S b + S a * f b) :
    B[X] →+* DualNumber (B'[X]) :=
  (eval₂RingHom (dmap C) (TrivSqZeroExt.inl X)).comp (mapRingHom (dlift f S h))
variable {f : B →+* B'} {S : B →+ B'} {h : ∀ a b, S (a * b) = f a * S b + S a * f b}
theorem polynomialDualLift_C (b : B) : polynomialDualLift f S h (C b) = dmap C (dlift f S h b) := by
  simp [polynomialDualLift]
theorem polynomialDualLift_X : polynomialDualLift f S h X = TrivSqZeroExt.inl X := by
  simp [polynomialDualLift]
theorem polynomialDualLift_fst (y : B[X]) : (polynomialDualLift f S h y).fst = map f y := by
  have : (TrivSqZeroExt.fstHom B'[X] B'[X] B'[X]).toRingHom.comp (polynomialDualLift f S h) = mapRingHom f :=
    Polynomial.ringHom_ext (fun b => by simp [polynomialDualLift_C]; rfl) (by simp [polynomialDualLift_X])
  exact congrArg (fun φ : B[X] →+* B'[X] => φ y) this
def polynomialDerivation (f : B →+* B') (S : B →+ B') (h : ∀ a b, S (a * b) = f a * S b + S a * f b) : B[X] →+ B'[X] :=
  (TrivSqZeroExt.sndHom B'[X] B'[X]).toAddMonoidHom.comp (polynomialDualLift f S h).toAddMonoidHom
theorem polynomialDerivation_apply (y : B[X]) : polynomialDerivation f S h y = (polynomialDualLift f S h y).snd := rfl
theorem polynomialDerivation_C (b : B) : polynomialDerivation f S h (C b) = C (S b) := by
  rw [polynomialDerivation_apply, polynomialDualLift_C]; rfl
theorem polynomialDerivation_mul (a b : B[X]) : polynomialDerivation f S h (a * b) = map f a * polynomialDerivation f S h b + polynomialDerivation f S h a * map f b := by
  rw [polynomialDerivation_apply, map_mul, DualNumber.snd_mul, polynomialDualLift_fst, polynomialDualLift_fst]; rfl
theorem dualNumberMap_fst {O L : Type} [CommRing O] [CommRing L] (φ : O →+* L) (x : DualNumber O) :
    (dmap φ x).fst = φ x.fst := rfl
theorem dualNumberMap_snd {O L : Type} [CommRing O] [CommRing L] (φ : O →+* L) (x : DualNumber O) :
    (dmap φ x).snd = φ x.snd := rfl
theorem polynomialDerivation_eval2RingHom {g : B →+* B} {g' : B' →+* B'} {c : B} {c' : B'} (hf : ∀ b, f (g b) = g' (f b))
    (hS : ∀ b, S (g b) = g' (S b)) (hc : f c = c') (hc0 : S c = 0) (y : B[X]) :
    polynomialDerivation f S h (eval₂RingHom (C.comp g) (X + C c) y) = eval₂RingHom (C.comp g') (X + C c') (polynomialDerivation f S h y) := by
  have key : (polynomialDualLift f S h).comp (eval₂RingHom (C.comp g) (X + C c)) =
      (dmap (eval₂RingHom (C.comp g') (X + C c'))).comp (polynomialDualLift f S h) := by
    refine Polynomial.ringHom_ext (fun b => ?_) ?_
    · simp only [RingHom.comp_apply, coe_eval₂RingHom, eval₂_C, polynomialDualLift_C]
      refine TrivSqZeroExt.ext ?_ ?_
      · simp only [dualNumberMap_fst, coe_eval₂RingHom, eval₂_C]; exact congrArg C (hf b)
      · simp only [dualNumberMap_snd, coe_eval₂RingHom, eval₂_C]; exact congrArg C (hS b)
    · simp only [RingHom.comp_apply, coe_eval₂RingHom, eval₂_X, map_add, polynomialDualLift_X, polynomialDualLift_C]
      refine TrivSqZeroExt.ext ?_ ?_
      · simp only [TrivSqZeroExt.fst_add, TrivSqZeroExt.fst_inl, dualNumberMap_fst, coe_eval₂RingHom, eval₂_X]
        exact congrArg (X + C ·) hc
      · simp only [TrivSqZeroExt.snd_add, TrivSqZeroExt.snd_inl, dualNumberMap_snd, map_zero, zero_add]
        exact (congrArg C hc0).trans C_0
  exact congrArg TrivSqZeroExt.snd (DFunLike.congr_fun key y)
end gen
section spec
variable {p : ℕ} [Fact p.Prime] {n d : ℕ} {A A' : Type} [CommRing A] [Algebra ℤ_[p] A] [CommRing A']
  [Algebra ℤ_[p] A']
theorem xSp_C (x : A →ₐ[ℤ_[p]] A') (b : BmaxPlusWithCoefficients p A) : xSp x (C b) = C ((mx x).B b) := map_C _
theorem xSp_a (x : A →ₐ[ℤ_[p]] A') (a : A) : xSp x (coeffToPolynomialPeriods p A a) = coeffToPolynomialPeriods p A' (x a) :=
  (xSp_C x _).trans (congrArg C (x_aB x a))
theorem xSp_g (hC : SemistableCompatibility.T.LogCocycleLaws p) (x : A →ₐ[ℤ_[p]] A') (g : Γ p) (y : SemistablePeriodRing₂ p A) :
    xSp x (galoisActionPolynomial A g y) = galoisActionPolynomial A' g (xSp x y) := by
  have : (xSp x).comp (galoisActionPolynomial A g) = (galoisActionPolynomial A' g).comp (xSp x) := Polynomial.ringHom_ext (fun b => by
      simp only [RingHom.comp_apply, SemistableCompatibility.InvariantColumnSpan.semistable_galois_apply_C, xSp_C]
      exact congrArg C (coeffMap_galois_comm x g b)) (by
      have hX : xSp x (X : SemistablePeriodRing₂ p A) = X := map_X _
      simp only [RingHom.comp_apply, galoisActionPolynomial, coe_eval₂RingHom, eval₂_X, map_add, xSp_C, hC.map A A' x g, hX])
  exact DFunLike.congr_fun this y
theorem invP_map (hC : SemistableCompatibility.T.LogCocycleLaws p) {H : Subgroup (Γ p)} {ρ : Γ p → GL (Fin n) A}
    {P : Matrix (Fin n) (Fin d) (SemistablePeriodRing₂ p A)} (h : HasInvariantPeriodColumns H ρ P) (x : A →ₐ[ℤ_[p]] A') :
    HasInvariantPeriodColumns H (psh x.toRingHom ρ) (P.map (xSp x)) := fun g hg => by
  conv_rhs => rw [← h g hg, Matrix.map_mul]
  congr 1
  · exact Matrix.ext fun i j => (xSp_a x _).symm
  · exact Matrix.ext fun i j => (xSp_g hC x g _).symm
theorem exists_invariant_lift_semistable (hC : SemistableCompatibility.T.LogCocycleLaws p) (hI : SemistableCompatibility.T.PeriodInvariants₂ p) {K : PadicCoeffField p} (hK : FiniteDimensional ℚ_[p] K)
    (hA' : Coef p A') (hF' : FF p A') {d' : ℕ} {e' : Basis (Fin d') ℤ_[p] A'} (F' : T.FiniteFlatCoefficientCoordinates p A' e')
    (x : A →ₐ[ℤ_[p]] A') (o : A' →ₐ[ℤ_[p]] A) (xo : x.comp o = AlgHom.id _ _)
    {ρ : Γ p → GL (Fin n) A} {h c : ℕ} (h1 : IsSpannedByInvariantPeriods K.fixingSubgroup ρ h)
    {P Q : Matrix (Fin n) (Fin n) (SemistablePeriodRing₂ p A')} (hP : HasInvariantPeriodColumns K.fixingSubgroup (psh x.toRingHom ρ) P)
    (hQ : P * Q = tSp p A' ^ c • 1) :
    ∃ P' : Matrix (Fin n) (Fin n) (SemistablePeriodRing₂ p A), HasInvariantPeriodColumns K.fixingSubgroup ρ P' ∧ P'.map (xSp x) = P := by
  obtain ⟨d, P₁, Q₁, a1, a2⟩ := h1
  obtain ⟨r, r1, r2⟩ := SemistableCompatibility.InvariantColumnSpan.invariant_eq_period_mul_const hI hA' hF' hK hP hQ (invP_map hC a1 x)
  obtain ⟨l, l1, l2, l3⟩ := exists_invariant_linear_map_tB_pow_eq_one K hK h
  have hl : ∀ s b, l (aB ℤ_[p] s * b) = aB ℤ_[p] s * l b := fun s b => by
    have : aB ℤ_[p] s = iB ℤ_[p] (algebraMap _ (Ainf p) s) := congrArg (rB p _) ((coord _ coef_padicInt₂).alg s)
    rw [this]; exact l1 _ (algebraMap_padicInt_mem_Wk K s) b
  let Λ := (periodRingTensor F').ex l
  have lin : ∀ s ∈ K0 A' K, ∀ t, Λ (s * t) = s * Λ t := fun s ⟨c, hc⟩ t =>
    (isUnit_p_bmaxPlusWithCoefficients.pow c).mul_left_cancel (by
      rw [← mul_assoc, ← (periodRingTensor F').ex_lin hl (by
        rintro s ⟨a, w, hw, e⟩
        exact ⟨a, iB _ w, e.trans (congrArg _ (mx_B_iB _ w).symm), l1 w hw⟩) hc t, mul_assoc, ← Nat.cast_pow,
        ← nsmul_eq_mul, ← nsmul_eq_mul, map_nsmul])
  have Λ1 : Λ (tB p A' ^ h) = 1 := by
    have := (periodRingTensor F').ex_pure hl 1 (tB p _ ^ h)
    rw [l3, map_one, one_mul, one_mul, map_one, map_pow] at this
    rwa [← coeffMap_period_t (Algebra.ofId ℤ_[p] A')]
  have ht : tSp p A' ^ c ∈ nonZeroDivisors (SemistablePeriodRing₂ p A') := by
    rw [← map_pow]; exact SemistableCompatibility.PeriodMatrixInverseRelations.C_mem_nonZeroDivisors_of_mem (pow_mem (max A' hA').t_nzd c)
  have xt : xSp x (tSp p A) = tSp p A' := (xSp_C x _).trans (congrArg C (coeffMap_period_t x))
  have e1 : r.map C * (Q₁.map (xSp x) * P) = tSp p A' ^ h • 1 := matrix_left_cancel_of_mul_eq_smul_one ht hQ (by
    rw [← Matrix.mul_assoc, ← r2, ← Matrix.mul_assoc, ← Matrix.map_mul, a2, map_smul_one, map_pow, xt]
    simp)
  have e2' : ∀ M : Matrix (Fin d) (Fin n) (SemistablePeriodRing₂ p A'), r.map C * M = tSp p A' ^ h • 1 →
      r * M.map (fun y => Λ (y.coeff 0)) = 1 := fun M e1 => Matrix.ext fun i j => by
    have := congrArg (fun y : SemistablePeriodRing₂ p A' => Λ (y.coeff 0)) (congrFun (congrFun e1 i) j)
    simp only [Matrix.mul_apply, finsetSum_coeff, Matrix.map_apply, coeff_C_mul, map_sum] at this
    simp only [lin _ (r1 _ _)] at this
    rw [Matrix.mul_apply]
    refine this.trans ?_
    by_cases e : i = j <;> simp [e, Λ1, Matrix.one_apply, tSp, coeff_C_zero, -map_pow, ← C_pow]
  have e2 := e2' _ e1
  refine ⟨P₁ * (((Q₁.map (xSp x) * P).map fun y => Λ (y.coeff 0)).map (mx o).B).map C, fun g hg => ?_, ?_⟩
  · rw [Matrix.map_mul, ← Matrix.mul_assoc, a1 g hg]
    congr 1
    refine Matrix.ext fun i j => ?_
    exact (SemistableCompatibility.InvariantColumnSpan.semistable_galois_apply_C g _).trans (congrArg C ((coeffMap_galois_comm o g _).symm.trans
      (congrArg _ ((periodRingTensor F').ex_fix (l2 g hg) _))))
  · have e3 : ((((Q₁.map (xSp x) * P).map fun y => Λ (y.coeff 0)).map (mx o).B).map C).map (xSp x) =
        ((Q₁.map (xSp x) * P).map fun y => Λ (y.coeff 0)).map C := Matrix.ext fun i j => by
      simp only [Matrix.map_apply, xSp_C, mx_B_mx_B_eq_comp, xo, coeffMap_id_apply]
    rw [Matrix.map_mul, r2, Matrix.mul_assoc, e3, ← Matrix.map_mul, e2, Matrix.map_one _ C_0 C_1,
      Matrix.mul_one]
end spec
end
end SemistableCompatibility.PolynomialPeriodLift
end
section

open scoped Matrix
open PadicHodge PadicHodge.Z PadicHodge.G BreuilKisin BreuilKisin.ART Polynomial Module PerfectRingCohomology.CrystallineLiftingDimension SemistableCompatibility.PolynomialPeriodLift SemistableCompatibility.SemistableCocycleSpace

namespace SemistableCompatibility.DeformationCocycleSemistable
noncomputable section
section gen
variable {G R A A' T₀ T T' : Type} [Group G] [CommRing R] [CommRing A] [Algebra R A] [CommRing T₀]
  [CommRing A'] [Algebra R A'] [CommRing T] [CommRing T'] {d d' : ℕ}
  {e : Basis (Fin d) R A} {e' : Basis (Fin d') R A'} {z : R →+* T₀} {σ₀ : G → T₀ →+* T₀}
theorem ex_S' {X : TensorByCoordinates e z σ₀ T} {X' : TensorByCoordinates e' z σ₀ T'} {x : A →+* A'} {f : T →+* T'}
    (h : X.IsTensorOneMorphism X' x f) (l : A →ₗ[R] A') (hl : ∀ a b, l (a * b) = x a * l b + l a * x b) :
    ∃ S : T →+ T', (∀ a, S (X.a a) = X'.a (l a)) ∧ (∀ g t, S (X.σ g t) = X'.σ g (S t)) ∧
      (∀ t t', S (t * t') = f t * S t' + S t * f t') ∧ ∀ a b, S (X.a a * X.j b) = X'.a (l a) * X'.j b := by
  let S : T →+ T' := (AddMonoidHom.mk' (fun b : Fin d → T₀ => ∑ i, X'.a (l (e i)) * X'.j (b i))
    fun b b' => by simp [mul_add, Finset.sum_add_distrib]).comp X.co.symm.toAddMonoidHom
  have hS : ∀ a b, S (X.a a * X.j b) = X'.a (l a) * X'.j b := fun a b => by
    rw [X.co_pure]
    conv_rhs => rw [← e.sum_repr a]
    simp only [map_sum, map_smul]
    simp only [S, AddMonoidHom.comp_apply, AddEquiv.coe_toAddMonoidHom, AddEquiv.symm_apply_apply,
      AddMonoidHom.mk'_apply, Algebra.smul_def, map_mul, X'.alg, Finset.sum_mul]
    exact Finset.sum_congr rfl fun i _ => by ring
  refine ⟨S, fun a => by simpa using hS a 1, fun g => X.ext (f := S.comp (X.σ g).toAddMonoidHom)
    (g := (X'.σ g).toAddMonoidHom.comp S) fun a b => by simp [hS, TensorByCoordinates.σa, TensorByCoordinates.σj], fun t t' => ?_, hS⟩
  obtain ⟨b, rfl⟩ := X.co.surjective t
  obtain ⟨b', rfl⟩ := X.co.surjective t'
  simp only [TensorByCoordinates.co_eq, Finset.sum_mul, Finset.mul_sum, map_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  rw [mul_mul_mul_comm, ← map_mul X.a, ← map_mul X.j, hS, hS, hS, hl]
  simp only [map_mul, map_add, h.1, h.2]
  ring
end gen
variable {p : ℕ} [Fact p.Prime] {n : ℕ} {F : PadicCoeffField p} [FiniteDimensional ℚ_[p] F]
attribute [local instance] algebraBdRPlus algB
omit [FiniteDimensional ℚ_[p] F] in
theorem alg_o (a : OE F) : algebraMap F (SemistablePeriodRing₂ p (OE F)) (toE F a) = coeffToPolynomialPeriods p (OE F) a :=
  (Polynomial.algebraMap_apply _).trans (congrArg C (aF_toE F a))
omit [FiniteDimensional ℚ_[p] F] in
theorem mapMatrix_eq_map_coeffToPolynomialPeriods (M : Matrix (Fin n) (Fin n) (OE F)) :
    (Algebra.ofId F (SemistablePeriodRing₂ p (OE F))).mapMatrix (M.map (toE F)) = M.map (coeffToPolynomialPeriods p (OE F)) :=
  Matrix.ext fun _ _ => alg_o _

omit [FiniteDimensional ℚ_[p] F] in
theorem semistableMatrixAlgHom_r (τ : Γ p → GL (Fin n) (OE F)) (g : Γ p) :
    (Algebra.ofId F (SemistablePeriodRing₂ p (OE F))).mapMatrix (rF τ g).val = (τ g).val.map (coeffToPolynomialPeriods p (OE F)) :=
  mapMatrix_eq_map_coeffToPolynomialPeriods _

theorem cocycle_mem_semistableCocycles (hC : SemistableCompatibility.T.LogCocycleLaws p) (hI : SemistableCompatibility.T.PeriodInvariants₂ p) {K : PadicCoeffField p} (hK : FiniteDimensional ℚ_[p] K)
    {ρ : Γ p → GL (Fin n) (IntegerDualNumber F)} {h : ℕ} (a : IsSpannedByInvariantPeriods K.fixingSubgroup ρ h)
    {P Q : Matrix (Fin n) (Fin n) (SemistablePeriodRing₂ p (OE F))} {c : ℕ}
    (iP : HasInvariantPeriodColumns K.fixingSubgroup (psh (yD F).toRingHom ρ) P) (PQ : P * Q = tSp p (OE F) ^ c • 1) :
    (fun g : K.fixingSubgroup => firstOrderDeformationCocycle ρ g) ∈ SemistableCompatibility.SemistableCocycleSpace.SemistableCocycles F K.fixingSubgroup (psh (yD F).toRingHom ρ) P := by
  have th := integerDualNumber_thickening F
  have ffO := PointClosedness.ffO (E := F) inferInstance
  have := th.ff.1
  have := th.ff.2
  have F1 := (fn p _ th.ff).2 _ (Module.finBasis ℤ_[p] (IntegerDualNumber F))
  have F2 := (fn p _ ffO).2 _ (Module.finBasis ℤ_[p] (OE F))
  obtain ⟨P', p1, p2⟩ := exists_invariant_lift_semistable hC hI hK (integers_isCoefficientRing F) ffO F2 (yD F) (integerDualNumberInl F) th.sec a iP PQ
  obtain ⟨S, s1, s2, s3, s4⟩ := ex_S' (mrB F1 F2 (yD F)) (sD F) (sD_mul F)
  let SP := polynomialDerivation (mx (yD F)).B S s3
  have hm : ∀ y y' : SemistablePeriodRing₂ p (IntegerDualNumber F), SP (y * y') = xSp (yD F) y * SP y' + SP y * xSp (yD F) y' :=
    polynomialDerivation_mul
  have hA : ∀ a, SP (coeffToPolynomialPeriods p (IntegerDualNumber F) a) = coeffToPolynomialPeriods p (OE F) (sD F a) := fun a =>
    (polynomialDerivation_C _).trans (congrArg C (s1 a))
  have hc : ∀ g, S (logKummerCocycle (IntegerDualNumber F) g) = 0 := fun g => by
    rw [← hC.map ℤ_[p] (IntegerDualNumber F) (Algebra.ofId ℤ_[p] (IntegerDualNumber F)) g]
    have := s4 1 (logKummerCocycle ℤ_[p] g)
    rw [map_one, one_mul] at this
    refine this.trans ?_
    rw [show sD F 1 = 0 from rfl, map_zero, zero_mul]
  have hG : ∀ g y, SP (galoisActionPolynomial (IntegerDualNumber F) g y) = galoisActionPolynomial (OE F) g (SP y) := fun g y =>
    polynomialDerivation_eval2RingHom (fun b => coeffMap_galois_comm (yD F) g b) (s2 g) (hC.map _ _ (yD F) g) (hc g) y
  refine (mem_trivializableCocycles _ _ _ _ _).2 ⟨P'.map SP, fun g => ?_⟩
  have e := congrArg (·.map SP) (p1 g g.2)
  simp only [S_mul hm] at e
  have e1 : ((ρ g).val.map (coeffToPolynomialPeriods p (IntegerDualNumber F))).map (xSp (yD F)) = (psh (yD F).toRingHom ρ g).val.map (coeffToPolynomialPeriods p _) :=
    Matrix.ext fun i j => xSp_a _ _
  have e2 : (P'.map (galoisActionPolynomial (IntegerDualNumber F) g)).map SP = (P'.map SP).map (galoisActionPolynomial (OE F) g) :=
    Matrix.ext fun i j => hG g _
  have e3 : ((ρ g).val.map (coeffToPolynomialPeriods p (IntegerDualNumber F))).map SP = ((ρ g).val.map (sD F)).map (coeffToPolynomialPeriods p _) :=
    Matrix.ext fun i j => hA _
  have e4 : (P'.map (galoisActionPolynomial (IntegerDualNumber F) g)).map (xSp (yD F)) = P.map (galoisActionPolynomial (OE F) g) := by
    rw [← p2]; exact Matrix.ext fun i j => xSp_g hC _ g _
  rw [e1, e2, e3, e4] at e
  have e5 : (Algebra.ofId F (SemistablePeriodRing₂ p (OE F))).mapMatrix (rF (psh (yD F).toRingHom ρ) g)⁻¹.val * P =
      P.map (galoisActionPolynomial (OE F) g) := by
    conv_lhs => rw [← iP g g.2]
    rw [← Matrix.mul_assoc, ← semistableMatrixAlgHom_r, ← map_mul, Units.inv_mul, map_one, Matrix.one_mul]
  have e6 : (Algebra.ofId F (SemistablePeriodRing₂ p (OE F))).mapMatrix (firstOrderDeformationCocycle ρ g) * P =
      ((ρ g).val.map (sD F)).map (coeffToPolynomialPeriods p _) * P.map (galoisActionPolynomial (OE F) g) := by
    rw [firstOrderDeformationCocycle, map_mul, Matrix.mul_assoc, e5]
    congr 1
    exact Matrix.ext fun _ _ => alg_o _
  have e7 : (SemistableCompatibility.SemistableRingOperators.semistableGaloisAlgHom (F := F) (g : Γ p)).mapMatrix (P'.map SP) = (P'.map SP).map (galoisActionPolynomial (OE F) g) :=
    Matrix.ext fun _ _ => rfl
  rw [sub_eq_iff_eq_add', e6, semistableMatrixAlgHom_r, e7]
  exact e.symm
end
end SemistableCompatibility.DeformationCocycleSemistable
end
