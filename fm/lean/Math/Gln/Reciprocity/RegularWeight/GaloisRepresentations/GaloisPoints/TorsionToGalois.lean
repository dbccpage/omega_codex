import Gln.Reciprocity.RegularWeight.GaloisRepresentations.PolarisedLifting.Statement
import Gln.Functoriality.SmallRank.EtaleCohomology.Lefschetz.ArithmeticFrobenius
import Gln.Functoriality.SmallRank.GaloisRepresentations.LocalLiftingRings.InertialType
import Gln.Functoriality.SmallRank.GaloisRepresentations.TensorProductLifting.IrreducibleFactors
import Gln.Functoriality.SmallRank.GroupTheory.LarsenPink.TypeAStatement
import Gln.Functoriality.SmallRank.NumberFields.SUnits.Hermite
import Gln.Functoriality.SmallRank.AutomorphicForms.LocalComponents.UnlinkedPrincipalSeries
import Gln.Reciprocity.RegularWeight.Algebra.Patching.NilpotentTwist
import Gln.Reciprocity.RegularWeight.Algebra.Patching.TruncatedPowerSeries
section

open scoped Matrix Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing PolarisedDeformation IsLocalRing NumberField Filter
open FramedDeformation (BlockMatrix₃ Trc HasRepresentativeNear GlobalLiftingData TaylorWilesPrimes IsBlockInducedHom UnrO GalPt TrLim AutIn OPt dgp BlockLocalCondition)
set_option linter.unusedVariables false

noncomputable section
namespace NormFunctor
variable {l : ℕ} [Fact l.Prime] {E : Cf l} {m : ℕ}
abbrev mkT (E' : Cf l) (K : ℕ) : OE E' →+* Trc E' K := Ideal.Quotient.mk _
def Cmn {E' : Cf l} {K K' : ℕ} (x : Trc E' K') (y : Trc E' K) : Prop := ∃ o : OE E', mkT E' K' o = x ∧ mkT E' K o = y
abbrev TorsionLocalCondition (l : ℕ) [Fact l.Prime] (κ : Type) : Type :=
  Fld → Ideal Zb → ∀ (E' : Cf l) (K : ℕ), (G → Matrix κ κ (Trc E' K)) → Prop
def LimitClosureCondition (𝒯 : TorsionLocalCondition l (Fin m ⊕ Fin m)) (C : BlockLocalCondition l m) (pol : Prop) (F L : Fld) (a : G → Ql l) : Prop :=
  ∀ (P : Ideal Zb) (E' : Cf l) (σ : G → BlockMatrix₃ m (OE E')), FiniteDimensional ℚ_[l] E' → P.IsMaximal → (l : Zb) ∈ P →
    AutomorphyLiftingStatement.loc F P ≤ Gal L → IsBlockInducedHom pol L (AutomorphyLiftingStatement.loc F P) a (fun g => (σ g).map ((↑) : OE E' → Ql l)) →
    ContinuousOn (fun g => (σ g).map ((↑) : OE E' → Ql l)) (AutomorphyLiftingStatement.loc F P) →
    (∀ K, ∃ K' ≥ K, ∃ r, 𝒯 L P E' K' r ∧ ∀ g ∈ AutomorphyLiftingStatement.loc F P, ∀ i j, Cmn (r g i j) (mkT E' K (σ g i j))) →
    C L P fun g => (σ g).map ((↑) : OE E' → Ql l)
structure TorsionPointOfLevel (D : GlobalLiftingData l E m) (𝒯 : TorsionLocalCondition l (Fin m ⊕ Fin m)) {q : ℕ} (Q : TaylorWilesPrimes q) (ε : ℝ) {E' : Cf l} (hE : E ≤ E') {K : ℕ}
    (t δ : Fin q × Fin m → Trc E' K) (r : G → BlockMatrix₃ m (Trc E' K)) : Prop where
  gh : IsBlockInducedHom D.pol D.L (Gal D.F) (fun g => Ideal.Quotient.mk _ ⟨D.a g, hE (D.a g).2.1, (D.a g).2.2⟩) r
  sm : Sm (Gal D.F) r
  unr : UnrO D.F D.T Q.P r
  near : ∀ g ∈ Gal D.F, ∀ i j, HasRepresentativeNear ε (r g i j) (D.R' g i j)
  frob : ∀ i, (r (Q.φ i)⁻¹).toBlocks₁₁.charpoly = ∏ s, (Polynomial.X - Polynomial.C (t (i, s)))
  tame : ∀ i (j : ℕ), ((r (Q.τ i)).toBlocks₁₁ * (r (Q.φ i)⁻¹).toBlocks₁₁ ^ j).trace = ∑ s, δ (i, s) * t (i, s) ^ j
  conj : ¬ D.pol → ∀ i, (r (Q.τ i)).toBlocks₂₂ = 1
  box : ∀ P ∈ D.T, (l : Zb) ∈ P → 𝒯 D.L P E' K r
structure AutInW (D : GlobalLiftingData l E m) (U : Ultrafilter ℕ) {q k : ℕ} (ex : Fin k → ℕ) (Q : ℕ → TaylorWilesPrimes q) (L₁ : Fld)
    (Dn : ℕ → Set G) (B : CompleteNoetherianLocalAlgebra E) (η : Fin q → Fin k → B.R) (X : (ℕ → G) → B.R) (z₀ : OPt B) (D₀ : ℕ) : Prop where
  free : (U : Filter ℕ) ≤ atTop
  fin : FiniteDimensional ℚ L₁
  norm : GalOver D.L L₁
  three : ∀ γ ∈ Gal D.L, ∃ σ ∈ Gal D.L, σ ∉ Gal L₁ ∧ σ * γ ∉ Gal L₁
  irr : Submodule.span (Ql l) {Y | ∃ g ∈ Gal L₁, Y = (D.R' g).toBlocks₁₁.map ((↑) : OE E → Ql l)} = ⊤
  den : ∀ n, Dn n ⊆ Gal D.L ∧ (Gal D.L : Set G) \ Gal L₁ ⊆ closure (Dn n)
  dom : IsDomain B.R
  dim : (D₀ + 1 : ℕ) ≤ quotientKrullDim B ⊥
  eta : ∀ i b, z₀ (η i b) = 0
  seed : TrLim U Dn D.R' fun γ => z₀ (X γ)
  iso : ∀ P : Ideal B.R, P.IsPrime → P ≤ RingHom.ker z₀ → (∀ i b, η i b ∈ P) → P = RingHom.ker z₀
  gal : ∀ ε > (0 : ℝ), ∃ ε' > (0 : ℝ), ∀ z : Pt B, (∀ s, z₀ s = 0 → ‖z s‖ ≤ ε') →
    GalPt D U ex Q Dn ε (fun i b => z (η i b)) fun γ => z (X γ)

namespace C
def TameInertiaCommutesFrobenius : Prop := ∀ (l n : ℕ) (F : Fld) (P : Ideal Zb) (φ τ : G) (Δ : Type) [Monoid Δ] (f : G → Δ), l.Prime →
  FiniteDimensional ℚ F → P.IsMaximal → (l : Zb) ∉ P → AutomorphyLiftingStatement.loc F P ≤ Gal (cyc (l ^ (n + 2))) → IsFrob F P φ →
  FramedDeformation.TameGen l F P τ → IsHom (AutomorphyLiftingStatement.loc F P) f → f 1 = 1 → Sm (AutomorphyLiftingStatement.loc F P) f →
  (∀ g ∈ Ine P ⊓ Gal F, f g ^ l ^ n = 1) → f φ * f τ = f τ * f φ
def TwLin : Prop := ∀ (l : ℕ) [Fact l.Prime] (E' : Cf l) (m : ℕ) (t : Fin m → (OE E')ˣ), FiniteDimensional ℚ_[l] E' →
  Function.Injective t → ∃ c : ℕ, ∀ (K : ℕ) (Φ Ψ τ : Matrix (Fin m) (Fin m) (Trc E' (K + c))) (η : OE E'),
  Φ * Ψ = 1 → τ * Φ = Φ * τ → Ψ.charpoly = ∏ s, (Polynomial.X - Polynomial.C (mkT E' _ (t s))) →
  (∀ j : ℕ, (τ * Ψ ^ j).trace = ∑ s, mkT E' _ (1 + η * ((t s)⁻¹ : (OE E')ˣ)) * mkT E' _ (t s) ^ j) →
  ∀ i j, Cmn ((τ - (1 + mkT E' (K + c) η • Φ) : Matrix (Fin m) (Fin m) (Trc E' (K + c))) i j) (0 : Trc E' K)
def GalOf : Prop := ∀ (l : ℕ) [Fact l.Prime] (E : Cf l) (m q : ℕ) (D : GlobalLiftingData l E m) (𝒯 : TorsionLocalCondition l (Fin m ⊕ Fin m))
  (C : BlockLocalCondition l m) (U : Ultrafilter ℕ) (Q : ℕ → TaylorWilesPrimes q) (Dn : ℕ → Set G) (ε : ℝ) (E' : Cf l) (hE : E ≤ E')
  (t : Fin q × Fin m → (OE E')ˣ) (η : Fin q → OE E') (x : (ℕ → G) → OE E'), D.Ok → FiniteDimensional ℚ_[l] E' →
  (U : Filter ℕ) ≤ atTop → (∀ n, (Q n).Ok l n D.F D.L D.T) → ε < 1 → LimitClosureCondition 𝒯 C D.pol D.F D.L (fun g => D.a g) →
  (∀ y : Pt D.R₀, y ∈ V D.R₀ D.J ↔ ∀ P : D.T, (l : Zb) ∈ P.1 → C D.L P.1 fun g => (D.ρ (Sum.inl P) g).map y) →
  (∀ i, Function.Injective fun s => t (i, s)) →
  (∀ K, ∃ r : ℕ → G → BlockMatrix₃ m (Trc E' K), (∀ᶠ n in (U : Filter ℕ), TorsionPointOfLevel D 𝒯 (Q n) ε hE (fun s => mkT E' K (t s))
      (fun s => mkT E' K (1 + η s.1 * ((t s)⁻¹ : (OE E')ˣ))) (r n)) ∧
    ∀ γ : ℕ → G, (∀ n, γ n ∈ Dn n) → ∀ᶠ n in (U : Filter ℕ), (r n (γ n)).toBlocks₁₁.trace = mkT E' K (x γ)) →
  GalPt D U (fun _ : Fin 1 => 1) Q Dn ε (fun i _ => η i) fun γ => x γ
def Appr : Prop := ∀ (F : Fld) (T : Finset (Ideal Zb)) (q : ℕ) (P : Fin q → Ideal Zb) (n : ℕ), FiniteDimensional ℚ F →
  (∀ P' ∈ T, P'.IsMaximal) → (∀ i, (P i).IsMaximal) → ∃ N : Fld, FiniteDimensional ℚ N ∧ GalOver F N ∧
    ∀ (Δ : Type) [Monoid Δ] [Finite Δ] (f : G → Δ), Nat.card Δ ≤ n → IsHom (Gal F) f → f 1 = 1 → Sm (Gal F) f →
      (∀ P' : Ideal Zb, P'.IsMaximal → GreenbergWilesCohomology.Out F T P' → (∀ i, ¬ Same F (P i) P') → ∀ g ∈ Ine P' ⊓ Gal F, f g = 1) →
      ∀ g ∈ Gal N, f g = 1
def TracesExistOnDilation : Prop := ∀ (l : ℕ) [Fact l.Prime] (E : Cf l) (m q k : ℕ) (D : GlobalLiftingData l E m) (U : Ultrafilter ℕ) (ex : Fin k → ℕ)
  (Q : ℕ → TaylorWilesPrimes q) (L₁ : Fld) (Dn : ℕ → Set G) (B₀ : CompleteNoetherianLocalAlgebra E) (η : Fin q → Fin k → B₀.R) (X : (ℕ → G) → B₀.R)
  (z₀ : OPt B₀) (D₀ : ℕ), D.Ok → (∀ n i, ((Q n).P i).IsMaximal) → AutInW D U ex Q L₁ Dn B₀ η X z₀ D₀ →
  ∃ (B : CompleteNoetherianLocalAlgebra E) (ι : B₀.R →ₐ[OE E] B.R) (X' : (ℕ → G) → B.R) (z' : OPt B),
    AutIn D U ex Q (fun _ => Gal D.L) B (fun i b => ι (η i b)) X' z' D₀ ∧
    ∀ γ, (∀ n, γ n ∈ Dn n) → X' γ = ι (X γ)
end C
end NormFunctor
end
end
section

open scoped Matrix Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing PolarisedDeformation IsLocalRing NumberField Filter
open FramedDeformation (BlockMatrix₃ Trc)

set_option linter.unusedSectionVars false

noncomputable section
namespace NormFunctor.CoefficientInclusionUnipotent
variable {l : ℕ} [Fact l.Prime] {E E' : Cf l}

theorem integers_mono (hE : E ≤ E') : OE E ≤ OE E' := fun _ hx => ⟨hE hx.1, hx.2⟩
def incl (hE : E ≤ E') : OE E →+* OE E' := Subring.inclusion (integers_mono hE)
@[simp] theorem incl_val (hE : E ≤ E') (o : OE E) : ((incl hE o : OE E') : Ql l) = o := rfl

theorem span_le {K K' : ℕ} (h : K ≤ K') :
    Ideal.span {(l : OE E') ^ K'} ≤ Ideal.span {(l : OE E') ^ K} :=
  Ideal.span_singleton_le_span_singleton.2 (pow_dvd_pow _ h)
def redL {K K' : ℕ} (h : K ≤ K') : Trc E' K' →+* Trc E' K := Ideal.Quotient.factor (span_le h)
theorem red_mk {K K' : ℕ} (h : K ≤ K') (o : OE E') : redL h (NormFunctor.mkT E' K' o) = NormFunctor.mkT E' K o :=
  Ideal.Quotient.factor_mk _ _
theorem red_red {K K' K'' : ℕ} (h1 : K ≤ K') (h2 : K' ≤ K'') (x : Trc E' K'') :
    redL h1 (redL h2 x) = redL (h1.trans h2) x := by
  obtain ⟨o, rfl⟩ := Ideal.Quotient.mk_surjective x
  exact (congrArg (redL h1) (red_mk h2 o)).trans ((red_mk h1 o).trans (red_mk _ o).symm)
theorem red_comp {K K' K'' : ℕ} (h1 : K ≤ K') (h2 : K' ≤ K'') :
    (redL (E' := E') h1).comp (redL h2) = redL (h1.trans h2) := RingHom.ext fun x => red_red h1 h2 x

theorem norm_lp (K : ℕ) : ‖(((l : OE E') ^ K : OE E') : Ql l)‖ = ‖(l : Ql l)‖ ^ K := by
  simp [norm_pow]
theorem mem_span_pow {K : ℕ} {o : OE E'} :
    o ∈ Ideal.span {(l : OE E') ^ K} ↔ ‖(o : Ql l)‖ ≤ ‖(l : Ql l)‖ ^ K := by
  rw [Ideal.mem_span_singleton]
  constructor
  · intro h; exact (norm_of_dvd h).trans (norm_lp K).le
  · intro h
    refine dvd_of_norm ?_ (h.trans (norm_lp K).ge)
    simpa using pow_ne_zero K (l_ne (l := l))
theorem mk_eq_zero {K : ℕ} {o : OE E'} : NormFunctor.mkT E' K o = 0 ↔ ‖(o : Ql l)‖ ≤ ‖(l : Ql l)‖ ^ K :=
  Ideal.Quotient.eq_zero_iff_mem.trans mem_span_pow

theorem eq_of_mk {a b : OE E'} (h : ∀ K, NormFunctor.mkT E' K a = NormFunctor.mkT E' K b) : a = b := by
  by_contra hne
  have h0 : 0 < ‖((a - b : OE E') : Ql l)‖ := by
    refine norm_pos_iff.2 fun h0 => hne ?_
    exact sub_eq_zero.1 (Subtype.ext (by simpa using h0))
  obtain ⟨K, hK⟩ := exists_pow_lt_of_lt_one h0 (norm_l (l := l))
  have := mk_eq_zero.1 (by rw [map_sub, h K, sub_self] : NormFunctor.mkT E' K (a - b) = 0)
  exact absurd (this.trans_lt hK) (lt_irrefl _)

theorem finite_truncation (fd : FiniteDimensional ℚ_[l] E') (K : ℕ) : Finite (Trc E' K) := by
  have hp : 0 < ‖(l : Ql l)‖ ^ K := pow_pos (norm_pos_iff.2 l_ne) K
  obtain ⟨T, hT⟩ := net fd hp
  refine Set.finite_univ_iff.1 ((T.finite_toSet.image (NormFunctor.mkT E' K)).subset fun x _ => ?_)
  obtain ⟨o, rfl⟩ := Ideal.Quotient.mk_surjective x
  obtain ⟨t, ht, h⟩ := hT o
  refine ⟨t, ht, ?_⟩
  rw [eq_comm, ← sub_eq_zero, ← map_sub]
  exact mk_eq_zero.2 h.le

theorem max_pow (fd : FiniteDimensional ℚ_[l] E') (K : ℕ) :
    ∃ M, maximalIdeal (OE E') ^ M ≤ Ideal.span {(l : OE E') ^ K} := by
  obtain ⟨ϖ, h0, h1, h2⟩ := unif fd
  have e : maximalIdeal (OE E') = Ideal.span {ϖ} := le_antisymm
    (fun o ho => Ideal.mem_span_singleton.2 (h2 o (mem_lam.1 ho)))
    ((Ideal.span_singleton_le_iff_mem _).2 (mem_lam.2 h1))
  obtain ⟨M, hM⟩ := exists_pow_lt_of_lt_one (pow_pos (norm_pos_iff.2 (l_ne (l := l))) K) h1
  refine ⟨M, ?_⟩
  rw [e, Ideal.span_singleton_pow, Ideal.span_singleton_le_iff_mem, mem_span_pow]
  simpa [norm_pow] using hM.le

def truncationMaximalIdeal (E' : Cf l) (K : ℕ) : Ideal (Trc E' K) := Ideal.map (NormFunctor.mkT E' K) (maximalIdeal (OE E'))

theorem exists_mIdl_pow_eq_bot (fd : FiniteDimensional ℚ_[l] E') (K : ℕ) : ∃ M, truncationMaximalIdeal E' K ^ M = ⊥ := by
  obtain ⟨M, hM⟩ := max_pow fd K
  refine ⟨M, le_bot_iff.1 ?_⟩
  rw [truncationMaximalIdeal, ← Ideal.map_pow]
  refine (Ideal.map_mono hM).trans ?_
  rw [Ideal.map_le_iff_le_comap]
  intro x hx
  exact Ideal.Quotient.eq_zero_iff_mem.2 hx
theorem mk_mem_truncationMaximalIdeal {K : ℕ} {w : OE E'} (h : ‖(w : Ql l)‖ < 1) : NormFunctor.mkT E' K w ∈ truncationMaximalIdeal E' K :=
  Ideal.mem_map_of_mem _ (mem_lam.2 h)
theorem prime_mem_truncationMaximalIdeal (K : ℕ) : ((l : ℕ) : Trc E' K) ∈ truncationMaximalIdeal E' K := by
  have := mk_mem_truncationMaximalIdeal (E' := E') (K := K) (w := (l : OE E')) norm_natCast_coefficientRing_lt_one
  simpa using this
theorem mem_truncationMaximalIdeal_iff {K : ℕ} {x : Trc E' K} : x ∈ truncationMaximalIdeal E' K ↔ ∃ w : OE E', ‖(w : Ql l)‖ < 1 ∧ NormFunctor.mkT E' K w = x := by
  rw [truncationMaximalIdeal, Ideal.mem_map_iff_of_surjective _ Ideal.Quotient.mk_surjective]
  exact exists_congr fun w => and_congr_left' mem_lam
theorem reduction_mem_truncationMaximalIdeal {K K' : ℕ} (h : K ≤ K') {x : Trc E' K'} (hx : x ∈ truncationMaximalIdeal E' K') : redL h x ∈ truncationMaximalIdeal E' K := by
  obtain ⟨w, hw, rfl⟩ := mem_truncationMaximalIdeal_iff.1 hx
  rw [red_mk]; exact mk_mem_truncationMaximalIdeal hw

section Unip
variable {B ι : Type} [CommRing B] [Fintype ι] [DecidableEq ι]
def EntriesMemIdeal (J : Ideal B) (X : Matrix ι ι B) : Prop := ∀ i j, X i j ∈ J

theorem entriesMemIdeal_mul {I J : Ideal B} {X Y : Matrix ι ι B} (hX : EntriesMemIdeal I X) (hY : EntriesMemIdeal J Y) : EntriesMemIdeal (I * J) (X * Y) :=
  fun i j => by rw [Matrix.mul_apply]; exact Ideal.sum_mem _ fun k _ => Ideal.mul_mem_mul (hX i k) (hY k j)
theorem entriesMemIdeal_mul_right {I : Ideal B} {X : Matrix ι ι B} (hX : EntriesMemIdeal I X) (A : Matrix ι ι B) : EntriesMemIdeal I (X * A) :=
  fun i j => by rw [Matrix.mul_apply]; exact Ideal.sum_mem _ fun k _ => I.mul_mem_right _ (hX i k)
theorem entriesMemIdeal_add₂ {I : Ideal B} {X Y : Matrix ι ι B} (hX : EntriesMemIdeal I X) (hY : EntriesMemIdeal I Y) : EntriesMemIdeal I (X + Y) :=
  fun i j => by rw [Matrix.add_apply]; exact add_mem (hX i j) (hY i j)
theorem entriesMemIdeal_mono {I J : Ideal B} (h : I ≤ J) {X : Matrix ι ι B} (hX : EntriesMemIdeal I X) : EntriesMemIdeal J X :=
  fun i j => h (hX i j)
theorem entriesMemIdeal_sum₂ {I : Ideal B} (s : Finset ℕ) {X : ℕ → Matrix ι ι B} (hX : ∀ k ∈ s, EntriesMemIdeal I (X k)) :
    EntriesMemIdeal I (∑ k ∈ s, X k) := fun i j => by
  rw [Matrix.sum_apply]; exact Ideal.sum_mem _ fun k hk => hX k hk i j
theorem entriesMemIdeal_nsmul {I : Ideal B} {X : Matrix ι ι B} (hX : EntriesMemIdeal I X) (c : ℕ) : EntriesMemIdeal I (c • X) :=
  fun i j => by rw [Matrix.smul_apply, nsmul_eq_mul]; exact I.mul_mem_left _ (hX i j)

theorem entriesMemIdeal_pow_sub_one {J : Ideal B} {Z : Matrix ι ι B} (hZ : EntriesMemIdeal J (Z - 1)) (k : ℕ) : EntriesMemIdeal J (Z ^ k - 1) := by
  induction k with
  | zero => intro i j; simp
  | succ k ih =>
    have e : Z ^ (k + 1) - 1 = (Z ^ k - 1) * Z + (Z - 1) := by rw [pow_succ]; noncomm_ring
    rw [e]; exact entriesMemIdeal_add₂ (entriesMemIdeal_mul_right ih Z) hZ

theorem unip_step {p : ℕ} {I : Ideal B} (hp : (p : B) ∈ I) {N : ℕ} {Z : Matrix ι ι B}
    (hZ : EntriesMemIdeal (I ^ (N + 1)) (Z - 1)) : EntriesMemIdeal (I ^ (N + 2)) (Z ^ p - 1) := by
  set W := ∑ i ∈ Finset.range p, (Z ^ i - 1)
  have hs : (∑ i ∈ Finset.range p, Z ^ i) = W + p • (1 : Matrix ι ι B) := by
    simp only [W, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_range]; abel
  have e : Z ^ p - 1 = p • (Z - 1) + W * (Z - 1) := by
    rw [← geom_sum_mul, hs, add_mul, smul_mul_assoc, one_mul, add_comm]
  rw [e]
  refine entriesMemIdeal_add₂ (fun i j => ?_) (entriesMemIdeal_mono ?_ (entriesMemIdeal_mul (entriesMemIdeal_sum₂ _ fun k _ => entriesMemIdeal_pow_sub_one hZ k) hZ))
  · rw [Matrix.smul_apply, nsmul_eq_mul, pow_succ' I (N + 1)]
    exact Ideal.mul_mem_mul hp (hZ i j)
  · rw [← pow_add]; exact Ideal.pow_le_pow_right (by omega)

theorem unip {p : ℕ} {I : Ideal B} (hp : (p : B) ∈ I) {Z : Matrix ι ι B} (hZ : EntriesMemIdeal I (Z - 1)) (N : ℕ) :
    EntriesMemIdeal (I ^ (N + 1)) (Z ^ (p ^ N) - 1) := by
  induction N with
  | zero => simpa using hZ
  | succ N ih =>
    have := unip_step hp ih
    rwa [← pow_mul, ← pow_succ] at this

theorem unip_one {p M : ℕ} {I : Ideal B} (hp : (p : B) ∈ I) (hM : I ^ M = ⊥) {Z : Matrix ι ι B}
    (hZ : EntriesMemIdeal I (Z - 1)) : Z ^ (p ^ M) = 1 := by
  have h := unip hp hZ M
  refine sub_eq_zero.1 (Matrix.ext fun i j => ?_)
  have := Ideal.pow_le_pow_right (I := I) (Nat.le_succ M) (h i j)
  rw [hM, Ideal.mem_bot] at this
  simpa using this
end Unip

end NormFunctor.CoefficientInclusionUnipotent

end
end
section

open scoped Matrix Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing PolarisedDeformation IsLocalRing NumberField Filter
open FramedDeformation (BlockMatrix₃ Trc HasRepresentativeNear GlobalLiftingData IsBlockInducedHom IsContinuousLift dgp SplitSymmetricForm)
open NormFunctor.CoefficientInclusionUnipotent
set_option linter.unusedSectionVars false

noncomputable section
namespace NormFunctor.ResidueSubringTruncation
variable {l : ℕ} [Fact l.Prime] {E E' : Cf l} {m : ℕ}

def ResiduallyRationalSubring (hE : E ≤ E') : Subring (OE E') where
  carrier := {x | ∃ o : OE E, x - incl hE o ∈ maximalIdeal (OE E')}
  mul_mem' := by
    rintro a b ⟨o, ho⟩ ⟨o', ho'⟩
    refine ⟨o * o', ?_⟩
    have e : a * b - incl hE (o * o') = (a - incl hE o) * b + incl hE o * (b - incl hE o') := by
      rw [map_mul]; ring
    rw [e]; exact add_mem (Ideal.mul_mem_right _ _ ho) (Ideal.mul_mem_left _ _ ho')
  one_mem' := ⟨1, by simp⟩
  add_mem' := by
    rintro a b ⟨o, ho⟩ ⟨o', ho'⟩
    exact ⟨o + o', by rw [map_add]; convert add_mem ho ho' using 1; ring⟩
  zero_mem' := ⟨0, by simp⟩
  neg_mem' := by
    rintro a ⟨o, ho⟩
    exact ⟨-o, by rw [map_neg]; convert neg_mem ho using 1; ring⟩

def ResiduallyRationalTruncation (hE : E ≤ E') (K : ℕ) : Subring (Trc E' K) := (ResiduallyRationalSubring hE).map (NormFunctor.mkT E' K)

theorem incl_mem (hE : E ≤ E') (o : OE E) : incl hE o ∈ ResiduallyRationalSubring hE := ⟨o, by simp⟩
def toResidueSubringTrunc (hE : E ≤ E') (K : ℕ) : OE E →+* ResiduallyRationalTruncation hE K :=
  ((NormFunctor.mkT E' K).comp (incl hE)).codRestrict (ResiduallyRationalTruncation hE K) fun o => ⟨incl hE o, incl_mem hE o, rfl⟩
instance algS (hE : E ≤ E') (K : ℕ) : Algebra (OE E) (ResiduallyRationalTruncation hE K) := (toResidueSubringTrunc hE K).toAlgebra
theorem alg_val (hE : E ≤ E') (K : ℕ) (o : OE E) :
    ((algebraMap (OE E) (ResiduallyRationalTruncation hE K) o : ResiduallyRationalTruncation hE K) : Trc E' K) = NormFunctor.mkT E' K (incl hE o) := rfl

def residueSubringTruncMaxIdeal (hE : E ≤ E') (K : ℕ) : Ideal (ResiduallyRationalTruncation hE K) := (truncationMaximalIdeal E' K).comap (ResiduallyRationalTruncation hE K).subtype

theorem bI_pow (fd' : FiniteDimensional ℚ_[l] E') (hE : E ≤ E') (K : ℕ) : ∃ M, residueSubringTruncMaxIdeal hE K ^ M = ⊥ := by
  obtain ⟨M, hM⟩ := exists_mIdl_pow_eq_bot fd' K
  refine ⟨M, le_bot_iff.1 fun x hx => ?_⟩
  have := Ideal.le_comap_pow (ResiduallyRationalTruncation hE K).subtype M hx
  rw [hM] at this
  exact (Ideal.mem_bot).2 (Subtype.ext ((Ideal.mem_bot).1 this))

theorem nontriv (hE : E ≤ E') {K : ℕ} (hK : 1 ≤ K) : Nontrivial (ResiduallyRationalTruncation hE K) := by
  refine ⟨⟨0, 1, fun h => ?_⟩⟩
  have h1 : NormFunctor.mkT E' K 1 = 0 := by
    have := congrArg Subtype.val h; simpa using this.symm
  have h2 := mk_eq_zero.1 h1
  have h3 : ‖(l : Ql l)‖ ^ K < 1 := pow_lt_one₀ (norm_nonneg _) norm_l (by omega)
  simp at h2
  linarith

theorem lam_bI (hE : E ≤ E') (K : ℕ) (o : OE E) (h : ‖(o : Ql l)‖ < 1) :
    algebraMap (OE E) (ResiduallyRationalTruncation hE K) o ∈ residueSubringTruncMaxIdeal hE K := mk_mem_truncationMaximalIdeal (w := incl hE o) h
theorem res_bI (hE : E ≤ E') (K : ℕ) (r : ResiduallyRationalTruncation hE K) : ∃ o : OE E, r - algebraMap (OE E) (ResiduallyRationalTruncation hE K) o ∈ residueSubringTruncMaxIdeal hE K := by
  obtain ⟨a, ⟨o, ho⟩, ha⟩ := Subring.mem_map.1 r.2
  refine ⟨o, ?_⟩
  change (r : Trc E' K) - NormFunctor.mkT E' K (incl hE o) ∈ truncationMaximalIdeal E' K
  rw [← ha, ← map_sub]
  exact Ideal.mem_map_of_mem _ ho

def truncationLocalRing (fd' : FiniteDimensional ℚ_[l] E') (hE : E ≤ E') (K : ℕ) (hK : 1 ≤ K) : CompleteNoetherianLocalAlgebra E :=
  have := finite_truncation fd' K
  have := nontriv hE hK
  have : IsNoetherianRing (ResiduallyRationalTruncation hE K) := isNoetherian_of_finite _ _
  LocalLiftingRing.A.artinianCompleteLocal (Classical.choose_spec (bI_pow fd' hE K)) (lam_bI hE K) (res_bI hE K)
theorem maximalIdeal_truncationLocalRing (fd' : FiniteDimensional ℚ_[l] E') (hE : E ≤ E') (K : ℕ) (hK : 1 ≤ K) :
    maximalIdeal (truncationLocalRing fd' hE K hK).R = residueSubringTruncMaxIdeal hE K :=
  have := finite_truncation fd' K
  have := nontriv hE hK
  have : IsNoetherianRing (ResiduallyRationalTruncation hE K) := isNoetherian_of_finite _ _
  LocalLiftingRing.A.artinianCompleteLocal_max (Classical.choose_spec (bI_pow fd' hE K)) (lam_bI hE K) (res_bI hE K)

def toResidueSubringMatrix (hE : E ≤ E') (K : ℕ) (X : BlockMatrix₃ m (Trc E' K)) : BlockMatrix₃ m (ResiduallyRationalTruncation hE K) :=
  Matrix.of fun i j => if h : X i j ∈ ResiduallyRationalTruncation hE K then ⟨X i j, h⟩ else 0
theorem toA_map {hE : E ≤ E'} {K : ℕ} {X : BlockMatrix₃ m (Trc E' K)} (hX : ∀ i j, X i j ∈ ResiduallyRationalTruncation hE K) :
    (toResidueSubringMatrix hE K X).map (ResiduallyRationalTruncation hE K).subtype = X := by
  ext i j; simp [toResidueSubringMatrix, hX i j]

theorem mem_residuallyRationalTruncation_of_approx (hE : E ≤ E') {K : ℕ} {x : Trc E' K} {o : OE E} {ε : ℝ} (hε : ε < 1)
    (h : HasRepresentativeNear ε x (o : Ql l)) : x ∈ ResiduallyRationalTruncation hE K ∧ x - NormFunctor.mkT E' K (incl hE o) ∈ truncationMaximalIdeal E' K := by
  obtain ⟨o', rfl, ho'⟩ := h
  have hw : ‖((o' - incl hE o : OE E') : Ql l)‖ < 1 := by simpa using ho'.trans_lt hε
  exact ⟨⟨o', ⟨o, mem_lam.2 hw⟩, rfl⟩, by rw [← map_sub]; exact mk_mem_truncationMaximalIdeal hw⟩

section GH
variable {A B : Type} [CommRing A] [CommRing B] {pol : Prop} {L : Fld}

theorem splitSymmetricForm_map (φ : A →+* B) : (SplitSymmetricForm m A).map φ = SplitSymmetricForm m B := by
  simp [SplitSymmetricForm, Matrix.fromBlocks_map]

theorem toBlocks12_map_ringHom (φ : A →+* B) (X : BlockMatrix₃ m A) : (X.map φ).toBlocks₁₂ = X.toBlocks₁₂.map φ := rfl
theorem toBlocks21_map_ringHom (φ : A →+* B) (X : BlockMatrix₃ m A) : (X.map φ).toBlocks₂₁ = X.toBlocks₂₁.map φ := rfl
theorem toBlocks11_map_ringHom₂ (φ : A →+* B) (X : BlockMatrix₃ m A) : (X.map φ).toBlocks₁₁ = X.toBlocks₁₁.map φ := rfl
theorem toBlocks22_map_ringHom₂ (φ : A →+* B) (X : BlockMatrix₃ m A) : (X.map φ).toBlocks₂₂ = X.toBlocks₂₂.map φ := rfl
theorem zero_matrix_map (φ : A →+* B) : (0 : Matrix (Fin m) (Fin m) A).map φ = 0 := Matrix.map_zero _ (map_zero φ)

theorem gradedHom_map (φ : A →+* B) {H : Subgroup G} {a : G → A} {r : G → BlockMatrix₃ m A} (h : IsBlockInducedHom pol L H a r) :
    IsBlockInducedHom pol L H (fun g => φ (a g)) (fun g => (r g).map φ) where
  hom x hx y hy := by simp only [h.hom x hx y hy, Matrix.map_mul]
  one := by simp [h.one]
  ev g hg hL := by
    obtain ⟨h1, h2⟩ := h.ev g hg hL
    exact ⟨by rw [toBlocks12_map_ringHom, h1, zero_matrix_map], by rw [toBlocks21_map_ringHom, h2, zero_matrix_map]⟩
  od g hg hL := by
    obtain ⟨h1, h2⟩ := h.od g hg hL
    exact ⟨by rw [toBlocks11_map_ringHom₂, h1, zero_matrix_map], by rw [toBlocks22_map_ringHom₂, h2, zero_matrix_map]⟩
  orth hp g hg := by
    show (r g).map φ * SplitSymmetricForm m B * ((r g).map φ)ᵀ = φ (a g) • SplitSymmetricForm m B
    rw [← splitSymmetricForm_map φ, ← Matrix.transpose_map, ← Matrix.map_mul, ← Matrix.map_mul, h.orth hp g hg]
    ext i j; simp

theorem gHom_of_map_eq (φ : A →+* B) (hφ : Function.Injective φ) {H H' : Subgroup G} (hH : H ≤ H')
    {a : G → A} {b : G → B} {s : G → BlockMatrix₃ m A} {r : G → BlockMatrix₃ m B} (hs : ∀ g ∈ H, (s g).map φ = r g)
    (ha : ∀ g ∈ H, φ (a g) = b g) (h : IsBlockInducedHom pol L H' b r) : IsBlockInducedHom pol L H a s := by
  have inj : Function.Injective fun X : BlockMatrix₃ m A => X.map φ := Matrix.map_injective hφ
  have inj' : Function.Injective fun X : Matrix (Fin m) (Fin m) A => X.map φ := Matrix.map_injective hφ
  refine ⟨fun x hx y hy => inj ?_, inj ?_, fun g hg hL => ⟨inj' ?_, inj' ?_⟩, fun g hg hL => ⟨inj' ?_, inj' ?_⟩,
    fun hp g hg => inj ?_⟩
  · simp only [Matrix.map_mul, hs x hx, hs y hy, hs _ (H.mul_mem hx hy)]
    exact h.hom x (hH hx) y (hH hy)
  · simp only [hs 1 H.one_mem, Matrix.map_one _ (map_zero φ) (map_one φ)]; exact h.one
  · simp only [← toBlocks12_map_ringHom, hs g hg, (h.ev g (hH hg) hL).1, zero_matrix_map]
  · simp only [← toBlocks21_map_ringHom, hs g hg, (h.ev g (hH hg) hL).2, zero_matrix_map]
  · simp only [← toBlocks11_map_ringHom₂, hs g hg, (h.od g (hH hg) hL).1, zero_matrix_map]
  · simp only [← toBlocks22_map_ringHom₂, hs g hg, (h.od g (hH hg) hL).2, zero_matrix_map]
  · show (s g * SplitSymmetricForm m A * (s g)ᵀ).map φ = (a g • SplitSymmetricForm m A).map φ
    rw [Matrix.map_mul, Matrix.map_mul, Matrix.transpose_map, splitSymmetricForm_map, hs g hg, h.orth hp g (hH hg),
      ← ha g hg, ← splitSymmetricForm_map φ]
    ext i j; simp
end GH

end NormFunctor.ResidueSubringTruncation

end
end
section

open scoped Matrix Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing PolarisedDeformation IsLocalRing NumberField Filter
open FramedDeformation (BlockMatrix₃ Trc HasRepresentativeNear GlobalLiftingData IsBlockInducedHom IsContinuousLift dgp FramedPlace)
open NormFunctor.CoefficientInclusionUnipotent NormFunctor.ResidueSubringTruncation
set_option linter.unusedSectionVars false

noncomputable section
namespace NormFunctor.LocalHomsToTruncation
variable {l : ℕ} [Fact l.Prime] {E E' : Cf l} {m : ℕ}

theorem decompositionGroup_le_gal₃ (F : Fld) (T : Finset (Ideal Zb)) (c : InfinitePlace F → Gal F) (v : FramedPlace F T) :
    dgp F T c v ≤ Gal F := by
  cases v with
  | inl P => exact inf_le_right
  | inr v => exact Subgroup.zpowers_le.2 (c v).2

theorem lift_of_approx (fd' : FiniteDimensional ℚ_[l] E') (hE : E ≤ E') {K : ℕ} (hK : 1 ≤ K) {pol : Prop} {L F : Fld}
    {a : G → OE E} {R' : G → BlockMatrix₃ m (OE E)} {H : Subgroup G} {ε : ℝ} (hε : ε < 1) {r : G → BlockMatrix₃ m (Trc E' K)}
    (hH : H ≤ Gal F) (gh : IsBlockInducedHom pol L (Gal F) (fun g => NormFunctor.mkT E' K (incl hE (a g))) r) (sm : Sm (Gal F) r)
    (near : ∀ g ∈ Gal F, ∀ i j, HasRepresentativeNear ε (r g i j) (R' g i j)) :
    IsContinuousLift pol L a R' H (truncationLocalRing fd' hE K hK) (fun g => toResidueSubringMatrix hE K (r g)) where
  gh := gHom_of_map_eq (ResiduallyRationalTruncation hE K).subtype Subtype.val_injective hH
    (fun g hg => toA_map fun i j => (mem_residuallyRationalTruncation_of_approx hE hε (near g (hH hg) i j)).1) (fun _ _ => rfl) gh
  cont K₀ := by
    obtain ⟨N, fdN, hN⟩ := sm
    refine ⟨N, fdN, fun g hg hgN i j => ?_⟩
    have h1 : toResidueSubringMatrix hE K (r g) = 1 := by
      apply Matrix.map_injective (f := ((ResiduallyRationalTruncation hE K).subtype : ResiduallyRationalTruncation hE K → Trc E' K)) Subtype.val_injective
      show (toResidueSubringMatrix hE K (r g)).map (ResiduallyRationalTruncation hE K).subtype = (1 : BlockMatrix₃ m (ResiduallyRationalTruncation hE K)).map (ResiduallyRationalTruncation hE K).subtype
      rw [toA_map fun i j => (mem_residuallyRationalTruncation_of_approx hE hε (near g (hH hg) i j)).1, hN g (hH hg) hgN,
        Matrix.map_one _ (map_zero _) (map_one _)]
    have h3 : (toResidueSubringMatrix hE K (r g) : BlockMatrix₃ m (truncationLocalRing fd' hE K hK).R) - 1 = 0 := sub_eq_zero.2 h1
    convert zero_mem (maximalIdeal (truncationLocalRing fd' hE K hK).R ^ K₀)
    exact congrFun (congrFun h3 i) j
  red g hg i j := by
    rw [maximalIdeal_truncationLocalRing]
    refine Ideal.mem_comap.2 ?_
    have hm := mem_residuallyRationalTruncation_of_approx hE hε (near g (hH hg) i j)
    change (toResidueSubringMatrix hE K (r g) i j : Trc E' K) - NormFunctor.mkT E' K (incl hE (R' g i j)) ∈ truncationMaximalIdeal E' K
    convert hm.2 using 2
    simp [toResidueSubringMatrix, hm.1]

def LocalLinearHomsToTruncation (R₀ : CompleteNoetherianLocalAlgebra E) (hE : E ≤ E') (K : ℕ) : Set (R₀.R →+* Trc E' K) :=
  {h | (∀ x ∈ maximalIdeal R₀.R, h x ∈ truncationMaximalIdeal E' K) ∧ ∀ o, h (algebraMap _ _ o) = NormFunctor.mkT E' K (incl hE o)}

theorem hom_of (fd' : FiniteDimensional ℚ_[l] E') (hE : E ≤ E') {K : ℕ} (hK : 1 ≤ K) (D : GlobalLiftingData l E m)
    (hok : D.Ok) {ε : ℝ} (hε : ε < 1) {r : G → BlockMatrix₃ m (Trc E' K)}
    (gh : IsBlockInducedHom D.pol D.L (Gal D.F) (fun g => NormFunctor.mkT E' K (incl hE (D.a g))) r) (sm : Sm (Gal D.F) r)
    (near : ∀ g ∈ Gal D.F, ∀ i j, HasRepresentativeNear ε (r g i j) (D.R' g i j)) :
    ∃ h ∈ LocalLinearHomsToTruncation D.R₀ hE K, ∀ v, ∀ g ∈ dgp D.F D.T D.c v, (D.ρ v g).map h = r g := by
  obtain ⟨f, hf, -⟩ := hok.locR.2 (truncationLocalRing fd' hE K hK) (fun _ g => toResidueSubringMatrix hE K (r g))
    (fun v => lift_of_approx fd' hE hK hε (decompositionGroup_le_gal₃ _ _ _ v) gh sm near)
  refine ⟨(ResiduallyRationalTruncation hE K).subtype.comp (f : D.R₀.R →+* (truncationLocalRing fd' hE K hK).R), ⟨fun x hx => ?_, fun o => ?_⟩,
    fun v g hg => ?_⟩
  · have := LocalLiftingRing.A.map_max f hx
    rw [maximalIdeal_truncationLocalRing] at this
    exact this
  · show (ResiduallyRationalTruncation hE K).subtype (f (algebraMap _ _ o)) = _
    rw [f.commutes]; rfl
  · have h1 := hf v g hg
    have h2 : (D.ρ v g).map (⇑((ResiduallyRationalTruncation hE K).subtype.comp (f : D.R₀.R →+* (truncationLocalRing fd' hE K hK).R))) =
        ((D.ρ v g).map f).map (ResiduallyRationalTruncation hE K).subtype := by ext; rfl
    rw [h2, h1]
    exact toA_map fun i j => (mem_residuallyRationalTruncation_of_approx hE hε (near g (decompositionGroup_le_gal₃ _ _ _ v hg) i j)).1

end NormFunctor.LocalHomsToTruncation

end
end
section

open scoped Matrix Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing PolarisedDeformation IsLocalRing NumberField Filter
open FramedDeformation (BlockMatrix₃ Trc)
open NormFunctor.CoefficientInclusionUnipotent NormFunctor.ResidueSubringTruncation NormFunctor.LocalHomsToTruncation
set_option linter.unusedSectionVars false

noncomputable section
namespace NormFunctor.LimitPointOfLocalHoms
variable {l : ℕ} [Fact l.Prime] {E E' : Cf l}

theorem exists_maximalIdeal_pow_le_ker (fd' : FiniteDimensional ℚ_[l] E') {R₀ : CompleteNoetherianLocalAlgebra E} {hE : E ≤ E'} (K : ℕ) :
    ∃ M, ∀ h ∈ LocalLinearHomsToTruncation R₀ hE K, ∀ x ∈ maximalIdeal R₀.R ^ M, h x = 0 := by
  obtain ⟨M, hM⟩ := exists_mIdl_pow_eq_bot fd' K
  refine ⟨M, fun h hh x hx => ?_⟩
  have h1 : maximalIdeal R₀.R ≤ (truncationMaximalIdeal E' K).comap h := fun y hy => hh.1 y hy
  have h2 := Ideal.le_comap_pow h M (Ideal.pow_right_mono h1 M hx)
  rw [hM] at h2
  exact (Ideal.mem_bot).1 h2

theorem finite_localLinearHomsToTruncation (fd : FiniteDimensional ℚ_[l] E) (fd' : FiniteDimensional ℚ_[l] E') (R₀ : CompleteNoetherianLocalAlgebra E)
    (hE : E ≤ E') (K : ℕ) : (LocalLinearHomsToTruncation R₀ hE K).Finite := by
  obtain ⟨M, hM⟩ := exists_maximalIdeal_pow_le_ker fd' (R₀ := R₀) (hE := hE) K
  have := PolarisedDeformation.ca2.fin_pow fd R₀ M
  have := finite_truncation fd' K
  let φ : LocalLinearHomsToTruncation R₀ hE K → (R₀.R ⧸ maximalIdeal R₀.R ^ M → Trc E' K) :=
    fun h => Ideal.Quotient.lift _ h.1 (hM h.1 h.2)
  have inj : Function.Injective φ := by
    intro h h' e
    apply Subtype.ext; ext x
    have := congrFun e (Ideal.Quotient.mk _ x)
    simpa [φ] using this
  exact Set.finite_coe_iff.1 (Finite.of_injective φ inj)

theorem ulim (U : Ultrafilter ℕ) {α : Type} {Z : Set α} (hZ : Z.Finite) {Q : ℕ → α → Prop}
    (h : ∀ᶠ n in (U : Filter ℕ), ∃ a ∈ Z, Q n a) : ∃ a ∈ Z, ∀ᶠ n in (U : Filter ℕ), Q n a := by
  by_contra hc
  simp only [not_exists, not_and] at hc
  have h1 : ∀ a ∈ Z, ∀ᶠ n in (U : Filter ℕ), ¬ Q n a := fun a ha => Ultrafilter.eventually_not.2 (hc a ha)
  have h2 := (Filter.eventually_all_finite hZ).2 h1
  obtain ⟨n, ⟨a, ha, hq⟩, hn⟩ := (h.and h2).exists
  exact hn a ha hq

theorem ylim (fd : FiniteDimensional ℚ_[l] E) (fd' : FiniteDimensional ℚ_[l] E') (hE : E ≤ E') (R₀ : CompleteNoetherianLocalAlgebra E)
    (U : Ultrafilter ℕ) (hU : (U : Filter ℕ) ≤ atTop) (F : ∀ j, R₀.R →+* Trc E' j) (hF : ∀ j, F j ∈ LocalLinearHomsToTruncation R₀ hE j) :
    ∃ Y : R₀.R →+* OE E', (∀ o, Y (algebraMap _ _ o) = incl hE o) ∧
      (∀ K, ∃ M, ∀ x ∈ maximalIdeal R₀.R ^ M, NormFunctor.mkT E' K (Y x) = 0) ∧
      ∀ K N, ∃ j, N ≤ j ∧ ∃ hKj : K ≤ j, ∀ x, redL hKj (F j x) = NormFunctor.mkT E' K (Y x) := by
  have ev : ∀ N, ∀ᶠ j in (U : Filter ℕ), N ≤ j := fun N => hU (eventually_ge_atTop N)
  have hZ : ∀ K, ∀ {j} (h : K ≤ j), (redL h).comp (F j) ∈ LocalLinearHomsToTruncation R₀ hE K := fun K j h =>
    ⟨fun x hx => reduction_mem_truncationMaximalIdeal h ((hF j).1 x hx), fun o => by
      show redL h (F j _) = _; rw [(hF j).2 o, red_mk]⟩
  have hg : ∀ K, ∃ a ∈ LocalLinearHomsToTruncation R₀ hE K, ∀ᶠ j in (U : Filter ℕ), ∃ h : K ≤ j, (redL h).comp (F j) = a := fun K =>
    ulim U (finite_localLinearHomsToTruncation fd fd' R₀ hE K) ((ev K).mono fun j hj => ⟨_, hZ K hj, hj, rfl⟩)
  choose g hgZ hgU using hg
  have comp : ∀ {a b} (hab : a ≤ b), (redL hab).comp (g b) = g a := by
    intro a b hab
    obtain ⟨j, ⟨h1, e1⟩, ⟨h2, e2⟩⟩ := ((hgU b).and (hgU a)).exists
    rw [← e1, ← e2, ← RingHom.comp_assoc, red_comp]
  have eI : ∀ n, Ideal.span {(l : OE E') ^ n} = Ideal.span {(l : OE E')} ^ n := fun n =>
    (Ideal.span_singleton_pow _ n).symm
  have : IsAdicComplete (Ideal.span {(l : OE E')}) (OE E') := complO fd' (by simpa using l_ne) norm_natCast_coefficientRing_lt_one
  let f : ∀ n, R₀.R →+* OE E' ⧸ Ideal.span {(l : OE E')} ^ n := fun n =>
    (Ideal.quotEquivOfEq (eI n) : Trc E' n →+* _).comp (g n)
  have hf : ∀ {a b : ℕ} (hab : a ≤ b), (Ideal.Quotient.factorPow _ hab).comp (f b) = f a := by
    intro a b hab; ext x
    obtain ⟨o, ho⟩ := Ideal.Quotient.mk_surjective (g b x)
    have ha : g a x = NormFunctor.mkT E' a o := by
      rw [← comp hab, RingHom.comp_apply, ← ho]; exact red_mk hab o
    show Ideal.Quotient.factorPow _ hab (Ideal.quotEquivOfEq (eI b) (g b x)) = Ideal.quotEquivOfEq (eI a) (g a x)
    rw [ha, ← ho, Ideal.quotEquivOfEq_mk, Ideal.quotEquivOfEq_mk]
    rfl
  let Y := IsAdicComplete.liftRingHom (Ideal.span {(l : OE E')}) f hf
  have hY : ∀ K x, NormFunctor.mkT E' K (Y x) = g K x := by
    intro K x
    have h1 := IsAdicComplete.mk_liftRingHom (Ideal.span {(l : OE E')}) f hf K x
    apply (Ideal.quotEquivOfEq (eI K)).injective
    rw [Ideal.quotEquivOfEq_mk]
    exact h1
  refine ⟨Y, fun o => eq_of_mk fun K => by rw [hY]; exact (hgZ K).2 o, fun K => ?_, fun K N => ?_⟩
  · obtain ⟨M, hM⟩ := exists_maximalIdeal_pow_le_ker fd' (R₀ := R₀) (hE := hE) K
    exact ⟨M, fun x hx => by rw [hY]; exact hM _ (hgZ K) x hx⟩
  · obtain ⟨j, ⟨hKj, e⟩, hj⟩ := ((hgU K).and (ev N)).exists
    exact ⟨j, hj, hKj, fun x => by rw [hY, ← e]; rfl⟩

def ptLim (hE : E ≤ E') {R₀ : CompleteNoetherianLocalAlgebra E} (Y : R₀.R →+* OE E') (hY : ∀ o, Y (algebraMap _ _ o) = incl hE o) :
    Pt R₀ where
  toRingHom := (OE E').subtype.comp Y
  commutes' o := by
    show ((Y (algebraMap _ _ o) : OE E') : Ql l) = _
    rw [hY]; rfl
theorem ptLim_apply (hE : E ≤ E') {R₀ : CompleteNoetherianLocalAlgebra E} (Y : R₀.R →+* OE E') (hY : ∀ o, Y (algebraMap _ _ o) = incl hE o)
    (x : R₀.R) : ptLim hE Y hY x = (Y x : Ql l) := rfl

end NormFunctor.LimitPointOfLocalHoms

end
end
section

open scoped Matrix Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing PolarisedDeformation IsLocalRing NumberField Filter Topology
open FramedDeformation (BlockMatrix₃ Trc GlobalLiftingData IsBlockInducedHom IsContinuousLift dgp FramedPlace BlockLocalCondition)
open NormFunctor.CoefficientInclusionUnipotent NormFunctor.ResidueSubringTruncation NormFunctor.LocalHomsToTruncation NormFunctor.LimitPointOfLocalHoms
set_option linter.unusedSectionVars false

noncomputable section
namespace NormFunctor.CommonReductionLimitPoint
variable {l : ℕ} [Fact l.Prime] {E E' : Cf l} {m : ℕ}

theorem cont_of {H : Subgroup G} {σ : G → BlockMatrix₃ m (OE E')} (hom : IsHom H σ)
    (hsm : ∀ ε > (0 : ℝ), ∃ N : Fld, FiniteDimensional ℚ N ∧ ∀ g ∈ H, g ∈ Gal N → ∀ i j,
      ‖(((σ g - 1) i j : OE E') : Ql l)‖ ≤ ε) :
    ContinuousOn (fun g => (σ g).map ((↑) : OE E' → Ql l)) H := by
  intro g₀ hg₀
  rw [ContinuousWithinAt]
  refine tendsto_pi_nhds.2 fun i => tendsto_pi_nhds.2 fun j => ?_
  rw [Metric.tendsto_nhds]; intro δ hδ
  set c : ℝ := (Fintype.card (Fin m ⊕ Fin m) : ℝ)
  have hc : 0 ≤ c := Nat.cast_nonneg _
  obtain ⟨N, fdN, hN⟩ := hsm (δ / (c + 1)) (by positivity)
  have hopen : IsOpen ((fun g => g₀⁻¹ * g) ⁻¹' (Gal N : Set G)) :=
    (isOpen_Gal N).preimage (continuous_const.mul continuous_id)
  have hmem : g₀ ∈ (fun g => g₀⁻¹ * g) ⁻¹' (Gal N : Set G) := by
    simp [(Gal N).one_mem]
  filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (hopen.mem_nhds hmem)] with g hg hg'
  have hh : g₀⁻¹ * g ∈ H := H.mul_mem (H.inv_mem hg₀) hg
  have e : σ g = σ g₀ * σ (g₀⁻¹ * g) := by rw [← hom g₀ hg₀ _ hh, mul_inv_cancel_left]
  have e2 : σ g i j - σ g₀ i j = ∑ k, σ g₀ i k * (σ (g₀⁻¹ * g) - 1) k j := by
    rw [e, ← Matrix.mul_apply, Matrix.mul_sub, mul_one, Matrix.sub_apply]
  rw [dist_eq_norm]
  have e3 : ((σ g).map ((↑) : OE E' → Ql l) i j - (σ g₀).map ((↑) : OE E' → Ql l) i j : Ql l) =
      ∑ k, ((σ g₀ i k : OE E') : Ql l) * (((σ (g₀⁻¹ * g) - 1) k j : OE E') : Ql l) := by
    have := congrArg (OE E').subtype e2
    simpa [map_sum, map_mul] using this
  rw [e3]
  calc ‖∑ k, ((σ g₀ i k : OE E') : Ql l) * (((σ (g₀⁻¹ * g) - 1) k j : OE E') : Ql l)‖
      ≤ ∑ k, ‖((σ g₀ i k : OE E') : Ql l) * (((σ (g₀⁻¹ * g) - 1) k j : OE E') : Ql l)‖ := norm_sum_le _ _
    _ ≤ ∑ _k : Fin m ⊕ Fin m, δ / (c + 1) := Finset.sum_le_sum fun k _ => by
        rw [norm_mul]
        calc _ ≤ 1 * (δ / (c + 1)) := mul_le_mul (nle _) (hN _ hh hg' k j) (norm_nonneg _) zero_le_one
          _ = _ := one_mul _
    _ = c * (δ / (c + 1)) := by simp [c]
    _ < δ := by
        rw [mul_div_assoc', div_lt_iff₀ (by positivity)]
        nlinarith

theorem common_of_reduction_eq {K K' : ℕ} (h : K ≤ K') {x : Trc E' K'} {y : Trc E' K} (e : redL h x = y) : NormFunctor.Cmn x y := by
  obtain ⟨o, rfl⟩ := Ideal.Quotient.mk_surjective x
  exact ⟨o, rfl, by rw [← e]; exact (red_mk h o).symm⟩

theorem y_mem (D : GlobalLiftingData l E m) (hok : D.Ok) (𝒯 : NormFunctor.TorsionLocalCondition l (Fin m ⊕ Fin m)) (C : BlockLocalCondition l m)
    (hcl : NormFunctor.LimitClosureCondition 𝒯 C D.pol D.F D.L (fun g => D.a g))
    (hV : ∀ y : Pt D.R₀, y ∈ V D.R₀ D.J ↔
      ∀ P : D.T, (l : Zb) ∈ P.1 → C D.L P.1 fun g => (D.ρ (Sum.inl P) g).map y)
    (fd' : FiniteDimensional ℚ_[l] E') (hE : E ≤ E') (Y : D.R₀.R →+* OE E')
    (hY1 : ∀ o, Y (algebraMap _ _ o) = incl hE o)
    (hY2 : ∀ K, ∃ M, ∀ x ∈ maximalIdeal D.R₀.R ^ M, NormFunctor.mkT E' K (Y x) = 0)
    (hY3 : ∀ K, ∃ K', ∃ hK : K ≤ K', ∃ r : G → BlockMatrix₃ m (Trc E' K'), (∀ P ∈ D.T, (l : Zb) ∈ P → 𝒯 D.L P E' K' r) ∧
      ∀ v, ∀ g ∈ dgp D.F D.T D.c v, ∀ i j, redL hK (r g i j) = NormFunctor.mkT E' K (Y (D.ρ v g i j))) :
    ptLim hE Y hY1 ∈ V D.R₀ D.J := by
  rw [hV]
  intro P hl
  let σ : G → BlockMatrix₃ m (OE E') := fun g => (D.ρ (Sum.inl P) g).map Y
  have key : (fun g => (D.ρ (Sum.inl P) g).map (ptLim hE Y hY1)) = fun g => (σ g).map ((↑) : OE E' → Ql l) :=
    funext fun g => by ext; rfl
  rw [key]
  have lf := hok.locR.1 (Sum.inl P)
  refine hcl P.1 E' σ fd' (hok.reps.1 P.1 P.2) hl (hok.split P.1 P.2) ?_ ?_ ?_
  · have h := gradedHom_map ((ptLim hE Y hY1 : D.R₀.R →ₐ[OE E] Ql l) : D.R₀.R →+* Ql l) lf.gh
    have ea : (fun g => ((ptLim hE Y hY1 : D.R₀.R →ₐ[OE E] Ql l) : D.R₀.R →+* Ql l)
        (algebraMap (OE E) D.R₀.R (D.a g))) = fun g => ((D.a g : OE E) : Ql l) :=
      funext fun g => (ptLim hE Y hY1).commutes (D.a g)
    rw [ea] at h
    exact h
  · refine cont_of (fun x hx y hy => by simp only [σ, lf.gh.hom x hx y hy, Matrix.map_mul]) fun ε hε => ?_
    obtain ⟨K, hK⟩ := exists_pow_lt_of_lt_one hε (norm_l (l := l))
    obtain ⟨M, hM⟩ := hY2 K
    obtain ⟨N, fdN, hN⟩ := lf.cont M
    refine ⟨N, fdN, fun g hg hgN i j => ?_⟩
    have e : σ g - 1 = (D.ρ (Sum.inl P) g - 1).map Y := by
      rw [Matrix.map_sub _ (map_sub Y), Matrix.map_one _ (map_zero Y) (map_one Y)]
    rw [e, Matrix.map_apply]
    exact (mk_eq_zero.1 (hM _ (hN g hg hgN i j))).trans hK.le
  · intro K
    obtain ⟨K', hK, r, hbox, hr⟩ := hY3 K
    exact ⟨K', hK, r, hbox P.1 P.2 hl, fun g hg i j => common_of_reduction_eq hK (hr (Sum.inl P) g hg i j)⟩

end NormFunctor.CommonReductionLimitPoint

end
end
section

open scoped Matrix Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing PolarisedDeformation IsLocalRing NumberField Filter
open FramedDeformation (BlockMatrix₃ Trc HasRepresentativeNear GlobalLiftingData IsBlockInducedHom TaylorWilesPrimes TaylorWilesRelation)
open NormFunctor.CoefficientInclusionUnipotent
set_option linter.unusedSectionVars false

noncomputable section
namespace NormFunctor.UniformTaylorWilesTameConstants
variable {l : ℕ} [Fact l.Prime] {E E' : Cf l} {m : ℕ}

theorem blk_mul {A : Type} [CommRing A] {X Y : BlockMatrix₃ m A} (h : X.toBlocks₁₂ = 0) :
    (X * Y).toBlocks₁₁ = X.toBlocks₁₁ * Y.toBlocks₁₁ := by
  rw [← Matrix.fromBlocks_toBlocks X, ← Matrix.fromBlocks_toBlocks Y, Matrix.fromBlocks_multiply,
    Matrix.toBlocks_fromBlocks₁₁, Matrix.toBlocks_fromBlocks₁₁, Matrix.toBlocks_fromBlocks₁₁, h, zero_mul, add_zero]
theorem blk_one {A : Type} [CommRing A] : (1 : BlockMatrix₃ m A).toBlocks₁₁ = 1 := by
  ext i j; simp [Matrix.toBlocks₁₁, Matrix.one_apply]

theorem cyc_le {a b : ℕ} (h : a ≤ b) : Gal (cyc (l ^ (b + 2))) ≤ Gal (cyc (l ^ (a + 2))) := by
  have hs : cyc (l ^ (a + 2)) ≤ cyc (l ^ (b + 2)) := by
    refine IntermediateField.adjoin.mono _ _ _ fun z (hz : z ^ l ^ (a + 2) = 1) => ?_
    obtain ⟨k, hk⟩ := pow_dvd_pow l (show a + 2 ≤ b + 2 by omega)
    show z ^ l ^ (b + 2) = 1
    rw [hk, pow_mul, hz, one_pow]
  exact IntermediateField.fixingSubgroup_antitone hs

theorem tw_const (hTW : NormFunctor.C.TwLin) (fd' : FiniteDimensional ℚ_[l] E') {q : ℕ} (t : Fin q × Fin m → (OE E')ˣ)
    (ht : ∀ i, Function.Injective fun s => t (i, s)) : ∃ c : ℕ, ∀ i (K K' : ℕ) (hK : K + c ≤ K')
    (Φ Ψ τ : Matrix (Fin m) (Fin m) (Trc E' K')) (η : OE E'),
    Φ * Ψ = 1 → τ * Φ = Φ * τ → Ψ.charpoly = ∏ s, (Polynomial.X - Polynomial.C (NormFunctor.mkT E' _ (t (i, s)))) →
    (∀ j : ℕ, (τ * Ψ ^ j).trace = ∑ s, NormFunctor.mkT E' _ (1 + η * ((t (i, s))⁻¹ : (OE E')ˣ)) * NormFunctor.mkT E' _ (t (i, s)) ^ j) →
    ∀ a b, redL (show K ≤ K' by omega) ((τ - (1 + NormFunctor.mkT E' K' η • Φ)) a b) = 0 := by
  choose c hc using fun i : Fin q => hTW l E' m (fun s => t (i, s)) fd' (ht i)
  refine ⟨Finset.univ.sup c, fun i K K' hK => ?_⟩
  have hci : c i ≤ Finset.univ.sup c := Finset.le_sup (Finset.mem_univ i)
  obtain ⟨d, rfl⟩ : ∃ d, K' = d + c i := ⟨K' - c i, by omega⟩
  intro Φ Ψ τ η h1 h2 h3 h4 a b
  obtain ⟨o, ho1, ho2⟩ := hc i d Φ Ψ τ η h1 h2 h3 h4 a b
  rw [← ho1, red_mk]
  have hdK : K ≤ d := by omega
  rw [← red_mk hdK, ho2, map_zero]

theorem tame_const (fd' : FiniteDimensional ℚ_[l] E') (K : ℕ) :
    ∃ n₀ : ℕ, ∀ X : BlockMatrix₃ m (Trc E' K), EntriesMemIdeal (truncationMaximalIdeal E' K) (X - 1) → X ^ (l ^ n₀) = 1 := by
  obtain ⟨M, hM⟩ := exists_mIdl_pow_eq_bot fd' K
  exact ⟨M, fun X hX => unip_one (prime_mem_truncationMaximalIdeal K) hM hX⟩

end NormFunctor.UniformTaylorWilesTameConstants

end
end
section

open scoped Matrix Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing PolarisedDeformation IsLocalRing NumberField Filter
open FramedDeformation (BlockMatrix₃ Trc HasRepresentativeNear GlobalLiftingData IsBlockInducedHom TaylorWilesPrimes TaylorWilesRelation)
open NormFunctor.CoefficientInclusionUnipotent NormFunctor.ResidueSubringTruncation NormFunctor.UniformTaylorWilesTameConstants
set_option linter.unusedSectionVars false

noncomputable section
namespace NormFunctor.TaylorWilesLevelGalois
variable {l : ℕ} [Fact l.Prime] {E E' : Cf l} {m : ℕ}

theorem tw_level (hTC : NormFunctor.C.TameInertiaCommutesFrobenius) (D : GlobalLiftingData l E m) (hok : D.Ok) (hE : E ≤ E') {𝒯 : NormFunctor.TorsionLocalCondition l (Fin m ⊕ Fin m)}
    {q : ℕ} (Q : TaylorWilesPrimes q) {ε : ℝ} (hε : ε < 1) (t : Fin q × Fin m → (OE E')ˣ) (η : Fin q → OE E')
    {K K' : ℕ} (hKK : K ≤ K')
    (hc : ∀ i (Φ Ψ τ : Matrix (Fin m) (Fin m) (Trc E' K')), Φ * Ψ = 1 → τ * Φ = Φ * τ →
      Ψ.charpoly = ∏ s, (Polynomial.X - Polynomial.C (NormFunctor.mkT E' _ (t (i, s)))) →
      (∀ j : ℕ, (τ * Ψ ^ j).trace =
        ∑ s, NormFunctor.mkT E' _ (1 + η i * ((t (i, s))⁻¹ : (OE E')ˣ)) * NormFunctor.mkT E' _ (t (i, s)) ^ j) →
      ∀ a b, redL hKK ((τ - (1 + NormFunctor.mkT E' K' (η i) • Φ)) a b) = 0)
    {n₀ n : ℕ} (hn₀ : ∀ X : BlockMatrix₃ m (Trc E' K'), EntriesMemIdeal (truncationMaximalIdeal E' K') (X - 1) → X ^ (l ^ n₀) = 1) (hn : n₀ ≤ n)
    (hQ : Q.Ok l n D.F D.L D.T) {r : G → BlockMatrix₃ m (Trc E' K')}
    (hr : NormFunctor.TorsionPointOfLevel D 𝒯 Q ε hE (fun s => NormFunctor.mkT E' K' (t s))
      (fun s => NormFunctor.mkT E' K' (1 + η s.1 * ((t s)⁻¹ : (OE E')ˣ))) r) :
    TaylorWilesRelation D.pol (fun _ : Fin 1 => 1) Q (fun g => (r g).map (redL hKK)) (fun i _ => NormFunctor.mkT E' K (η i)) := by
  intro i
  have hP : (Q.P i).IsMaximal := hQ.max i
  have hφ := hQ.frob i
  have φloc : Q.φ i ∈ AutomorphyLiftingStatement.loc D.F (Q.P i) := ⟨EtaleCohomologyTheory.Frob.frob_mem_dec hφ, hφ.1⟩
  have τI := (hQ.tame i).1
  have τloc : Q.τ i ∈ AutomorphyLiftingStatement.loc D.F (Q.P i) := ⟨Ideal.inertia_le_stabilizer (Q.P i) τI.1, τI.2⟩
  have φL := ((hQ.split i) φloc).1
  have τL := ((hQ.split i) τloc).1
  have φF := hφ.1
  have τF := τI.2
  have hL : ∀ g ∈ Gal D.F, g ∈ Gal D.L → (r g).toBlocks₁₂ = 0 := fun g hg hgL => (hr.gh.ev g hg hgL).1
  have uni : ∀ g ∈ Ine (Q.P i) ⊓ Gal D.F, EntriesMemIdeal (truncationMaximalIdeal E' K') (r g - 1) := fun g hg a b => by
    have h1 := hok.unr (Q.P i) hP (hQ.out i) (fun j => Fin.elim0 j) g hg
    have h2 := (mem_residuallyRationalTruncation_of_approx hE hε (hr.near g hg.2 a b)).2
    rw [h1] at h2
    have e : NormFunctor.mkT E' K' (incl hE ((1 : BlockMatrix₃ m (OE E)) a b)) = (1 : BlockMatrix₃ m (Trc E' K')) a b := by
      rw [Matrix.one_apply, Matrix.one_apply]; split_ifs <;> simp
    rw [e] at h2
    simpa [Matrix.sub_apply] using h2
  have hcomm : r (Q.φ i) * r (Q.τ i) = r (Q.τ i) * r (Q.φ i) :=
    hTC l n₀ D.F (Q.P i) (Q.φ i) (Q.τ i) (BlockMatrix₃ m (Trc E' K')) r Fact.out hok.cm.tr.1 hP
      (hok.ell (Q.P i) hP (hQ.out i)) ((hQ.split i).trans (inf_le_right.trans (cyc_le hn))) hφ (hQ.tame i)
      (fun x hx y hy => hr.gh.hom x hx.2 y hy.2) hr.gh.one
      (by obtain ⟨N, fdN, hN⟩ := hr.sm; exact ⟨N, fdN, fun g hg hgN => hN g hg.2 hgN⟩)
      (fun g hg => hn₀ _ (uni g hg))
  have hΦΨ : (r (Q.φ i)).toBlocks₁₁ * (r (Q.φ i)⁻¹).toBlocks₁₁ = 1 := by
    rw [← blk_mul (hL _ φF φL), ← hr.gh.hom _ φF _ (inv_mem φF), mul_inv_cancel, hr.gh.one, blk_one]
  have hτΦ : (r (Q.τ i)).toBlocks₁₁ * (r (Q.φ i)).toBlocks₁₁ =
      (r (Q.φ i)).toBlocks₁₁ * (r (Q.τ i)).toBlocks₁₁ := by
    rw [← blk_mul (hL _ τF τL), ← blk_mul (hL _ φF φL), hcomm]
  have hd := hc i _ _ _ hΦΨ hτΦ (hr.frob i) (hr.tame i)
  refine ⟨?_, fun hp => ?_⟩
  · ext a b
    have := hd a b
    rw [Matrix.sub_apply, map_sub, sub_eq_zero] at this
    simp only [Fin.sum_univ_one, pow_one]
    change redL hKK ((r (Q.τ i)).toBlocks₁₁ a b) =
      (1 + NormFunctor.mkT E' K (η i) • ((r (Q.φ i)).toBlocks₁₁.map (redL hKK))) a b
    rw [this]
    simp only [Matrix.add_apply, Matrix.smul_apply, Matrix.map_apply, smul_eq_mul, map_add, map_mul, red_mk,
      Matrix.one_apply]
    split_ifs <;> simp
  · show ((r (Q.τ i)).map (redL hKK)).toBlocks₂₂ = 1
    rw [toBlocks22_map_ringHom₂, hr.conj hp i, Matrix.map_one _ (map_zero _) (map_one _)]

end NormFunctor.TaylorWilesLevelGalois

end
end
section

open scoped Matrix Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing PolarisedDeformation IsLocalRing NumberField Filter
open FramedDeformation (BlockMatrix₃ Trc HasRepresentativeNear GlobalLiftingData IsBlockInducedHom TaylorWilesPrimes TaylorWilesRelation dgp)
open NormFunctor.CoefficientInclusionUnipotent NormFunctor.ResidueSubringTruncation NormFunctor.LocalHomsToTruncation NormFunctor.LimitPointOfLocalHoms
set_option linter.unusedSectionVars false

noncomputable section
namespace NormFunctor.C

theorem galOfM (h1 : NormFunctor.C.TameInertiaCommutesFrobenius) (h2 : NormFunctor.C.TwLin) : NormFunctor.C.GalOf := by
  intro l _ E m q D 𝒯 C U Q Dn ε E' hE t η x hok fd' hU hQ hε hcl hV ht hr
  choose R hRT hRx using hr
  have fd : FiniteDimensional ℚ_[l] E := hok.fd
  have hF : ∀ j, ∃ f ∈ LocalLinearHomsToTruncation D.R₀ hE (j + 1), ∀ᶠ n in (U : Filter ℕ),
      ∀ v, ∀ g ∈ dgp D.F D.T D.c v, (D.ρ v g).map f = R (j + 1) n g := fun j =>
    ulim U (finite_localLinearHomsToTruncation fd fd' D.R₀ hE (j + 1)) ((hRT (j + 1)).mono fun n hn =>
      hom_of fd' hE (by omega) D hok hε hn.gh hn.sm hn.near)
  choose F hFZ hFU using hF
  let Fa : ∀ j, D.R₀.R →+* Trc E' j := fun j => (redL (Nat.le_succ j)).comp (F j)
  have hFa : ∀ j, Fa j ∈ LocalLinearHomsToTruncation D.R₀ hE j := fun j =>
    ⟨fun x hx => reduction_mem_truncationMaximalIdeal (Nat.le_succ j) ((hFZ j).1 x hx), fun o => by
      show redL (Nat.le_succ j) (F j _) = _; rw [(hFZ j).2 o, red_mk]⟩
  obtain ⟨Y, hY1, hY2, hY3⟩ := ylim fd fd' hE D.R₀ U hU Fa hFa
  have hY4 : ∀ K N, ∃ j, N ≤ j ∧ ∃ h : K ≤ j + 1, ∀ x, redL h (F j x) = NormFunctor.mkT E' K (Y x) := fun K N => by
    obtain ⟨j, hj, hKj, e⟩ := hY3 K N
    exact ⟨j, hj, hKj.trans (Nat.le_succ j), fun x => by
      rw [← e x]; exact (red_red hKj (Nat.le_succ j) (F j x)).symm⟩
  refine ⟨E', hE, ptLim hE Y hY1, fd', ?_, fun K => ?_⟩
  · refine CommonReductionLimitPoint.y_mem D hok 𝒯 C hcl hV fd' hE Y hY1 hY2 fun K => ?_
    obtain ⟨j, -, hKj, e⟩ := hY4 K 0
    obtain ⟨n, hn1, hn2⟩ := ((hRT (j + 1)).and (hFU j)).exists
    exact ⟨j + 1, hKj, R (j + 1) n, fun P hP hl => hn1.box P hP hl, fun v g hg a b => by
      rw [← hn2 v g hg, Matrix.map_apply, e]⟩
  · obtain ⟨c, hc⟩ := UniformTaylorWilesTameConstants.tw_const h2 fd' t ht
    obtain ⟨j, hj, hKj, e⟩ := hY4 K (K + c)
    have hKK : K + c ≤ j + 1 := by omega
    obtain ⟨n₀, hn₀⟩ := UniformTaylorWilesTameConstants.tame_const (m := m) fd' (j + 1)
    refine ⟨fun n g => (R (j + 1) n g).map (redL hKj), fun i _ => NormFunctor.mkT E' K (η i),
      fun i _ => ⟨η i, rfl, by simp⟩, ?_, fun γ hγ => ?_⟩
    · filter_upwards [hRT (j + 1), hFU j, hU (eventually_ge_atTop n₀)] with n hn hf hnn
      refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
      · convert ResidueSubringTruncation.gradedHom_map (redL hKj) hn.gh using 1
        funext g; exact (red_mk hKj _).symm
      · obtain ⟨N, fdN, hN⟩ := hn.sm
        exact ⟨N, fdN, fun g hg hgN => by
          simp only [hN g hg hgN, Matrix.map_one _ (map_zero _) (map_one _)]⟩
      · intro P hP hout hne g hg
        simp only [hn.unr P hP hout hne g hg, Matrix.map_one _ (map_zero _) (map_one _)]
      · exact TaylorWilesLevelGalois.tw_level h1 D hok hE (Q n) hε t η hKj (fun i Φ Ψ τ => hc i K (j + 1) hKK Φ Ψ τ (η i)) hn₀ hnn (hQ n) hn
      · intro g hg a b
        obtain ⟨o, ho, hle⟩ := hn.near g hg a b
        exact ⟨o, by rw [Matrix.map_apply, ← ho]; exact (red_mk hKj o).symm, hle⟩
      · intro v g hg a b
        refine ⟨Y (D.ρ v g a b), ?_, by rw [ptLim_apply, sub_self, norm_zero]⟩
        rw [Matrix.map_apply, ← hf v g hg, Matrix.map_apply, e]
    · filter_upwards [hRx (j + 1) γ hγ] with n hn
      have e1 : ((R (j + 1) n (γ n)).map (redL hKj)).toBlocks₁₁.trace =
          redL hKj ((R (j + 1) n (γ n)).toBlocks₁₁.trace) := by
        rw [toBlocks11_map_ringHom₂]; simp [Matrix.trace, map_sum]
      exact ⟨x γ, by rw [e1, hn]; exact (red_mk hKj _).symm, by simp⟩

end NormFunctor.C

end
end
section

open CharactersWithLocalConditions AutomorphyLiftingStatement
open scoped Pointwise

noncomputable section
namespace NormFunctor.TameCommutation

lemma hom_pow {Δ : Type} [Monoid Δ] {H : Subgroup G} {f : G → Δ} (hf : IsHom H f) (h1 : f 1 = 1)
    {x : G} (hx : x ∈ H) : ∀ k : ℕ, f (x ^ k) = f x ^ k
  | 0 => by simp [h1]
  | k + 1 => by rw [pow_succ, hf _ (pow_mem hx k) _ hx, hom_pow hf h1 hx k, pow_succ]

lemma hom_inv {Δ : Type} [Monoid Δ] {H : Subgroup G} {f : G → Δ} (hf : IsHom H f) (h1 : f 1 = 1)
    {x : G} (hx : x ∈ H) : f x⁻¹ * f x = 1 := by
  rw [← hf _ (inv_mem hx) _ hx, inv_mul_cancel, h1]

lemma hom_inv' {Δ : Type} [Monoid Δ] {H : Subgroup G} {f : G → Δ} (hf : IsHom H f) (h1 : f 1 = 1)
    {x : G} (hx : x ∈ H) : f x * f x⁻¹ = 1 := by
  rw [← hf _ hx _ (inv_mem hx), mul_inv_cancel, h1]

theorem tameCom : NormFunctor.C.TameInertiaCommutesFrobenius := by
  intro l n F P φ τ Δ _ f hl hF hP hlP hcyc hφ hτ hf hf1 hsm hI
  have := hP
  have : Fact l.Prime := ⟨hl⟩
  have := CharactersWithLocalConditions.nf F
  obtain ⟨p, hp, hpP⟩ := CharactersWithLocalConditions.exists_prime_under P
  have hlp : l ≠ p := fun e => hlP (e ▸ hpP)
  have hφl : φ ∈ loc F P := LocalLiftingRing.frob_loc hF hP hφ
  have hτ1 : τ ∈ Ine P ⊓ Gal F := hτ.1
  have hτl : τ ∈ loc F P := LocalLiftingRing.mem_loc_of_mem_inertia_inf_gal hτ1
  obtain ⟨N, hN, hNf⟩ := hsm
  obtain ⟨j, hj⟩ := (LocalLiftingRing.tm p P N hp hP hpP hN).1 φ (GaloisComparison.qq F P) hφl.1 hφ.2 τ hτ1.1
  have hx := LocalLiftingRing.conj_mul_pow_inv_mem_inertia hφl hτ1 (GaloisComparison.qq F P)
  have hxl := LocalLiftingRing.mem_loc_of_mem_inertia_inf_gal hx
  set x := φ * τ * φ⁻¹ * (τ ^ GaloisComparison.qq F P)⁻¹ with hxd
  have e1 : f x ^ p ^ j = 1 := by rw [← hom_pow hf hf1 hxl]; exact hNf _ (pow_mem hxl _) hj
  have e2 : f x ^ l ^ n = 1 := hI x hx
  have cop : Nat.Coprime (p ^ j) (l ^ n) :=
    Nat.Coprime.pow _ _ ((Nat.coprime_primes hp hl).2 (Ne.symm hlp))
  have e3 : f x = 1 := by simpa [cop] using pow_gcd_eq_one.2 ⟨e1, e2⟩
  have hc : φ * τ * φ⁻¹ ∈ loc F P := mul_mem (mul_mem hφl hτl) (inv_mem hφl)
  have hq : τ ^ GaloisComparison.qq F P ∈ loc F P := pow_mem hτl _
  have e4 : f (φ * τ * φ⁻¹) = f τ ^ GaloisComparison.qq F P := by
    have : f x = f (φ * τ * φ⁻¹) * f (τ ^ GaloisComparison.qq F P)⁻¹ := hf _ hc _ (inv_mem hq)
    rw [← hom_pow hf hf1 hτl]
    calc f (φ * τ * φ⁻¹) = f (φ * τ * φ⁻¹) * (f (τ ^ GaloisComparison.qq F P)⁻¹ * f (τ ^ GaloisComparison.qq F P)) := by
          rw [hom_inv hf hf1 hq, mul_one]
      _ = f (τ ^ GaloisComparison.qq F P) := by rw [← mul_assoc, ← this, e3, one_mul]
  have hmod : GaloisComparison.qq F P ≡ 1 [MOD l ^ (n + 2)] := PolarisedDeformation.mk2.qq_modEq_one_of_loc_le_gal_cyc hP
    (fun h => hlP (hP.isPrime.mem_of_pow_mem _ (by exact_mod_cast h))) hcyc
  have hmod' : GaloisComparison.qq F P ≡ 1 [MOD l ^ n] := Nat.ModEq.of_dvd (pow_dvd_pow l (by omega)) hmod
  have hτI : f τ ^ l ^ n = 1 := hI τ hτ1
  have e5 : f τ ^ GaloisComparison.qq F P = f τ := by
    rw [pow_eq_pow_mod _ hτI, hmod', ← pow_eq_pow_mod _ hτI, pow_one]
  have e6 : f φ * f τ * f φ⁻¹ = f τ := by
    rw [← hf _ hφl _ hτl, ← hf _ (mul_mem hφl hτl) _ (inv_mem hφl), e4, e5]
  calc f φ * f τ = f φ * f τ * (f φ⁻¹ * f φ) := by rw [hom_inv hf hf1 hφl, mul_one]
    _ = f τ * f φ := by rw [← mul_assoc, e6]

lemma not_same {F : Fld} {Q P' : Ideal Zb} {p : ℕ} (hp : (p : Zb) ∈ Q) (h : (p : Zb) ∉ P') : ¬ Same F Q P' := by
  rintro ⟨g, -, rfl⟩
  apply h
  have := Ideal.smul_mem_pointwise_smul g (p : Zb) Q hp
  have e : g • (p : Zb) = p := map_natCast (MulSemiringAction.toRingHom G Zb g) p
  rwa [e] at this

theorem appr : NormFunctor.C.Appr := by
  intro F T q P n hF hT hPm
  classical
  have ex : ∀ Q : Ideal Zb, Q.IsMaximal → ∃ p : ℕ, p.Prime ∧ (p : Zb) ∈ Q := fun Q hQ =>
    @CharactersWithLocalConditions.exists_prime_under Q hQ
  let pr : Ideal Zb → ℕ := fun Q => if h : Q.IsMaximal then Classical.choose (ex Q h) else 0
  have hpr : ∀ Q : Ideal Zb, Q.IsMaximal → (pr Q).Prime ∧ ((pr Q : ℕ) : Zb) ∈ Q := fun Q hQ => by
    simp only [pr, dif_pos hQ]; exact Classical.choose_spec (ex Q hQ)
  let B : Finset ℕ := T.image pr ∪ Finset.univ.image (fun i => pr (P i))
  obtain ⟨NB, fNB, hNB⟩ := WeilDeligneTheory.hermite F B n hF
  have := fNB
  have := hF
  obtain ⟨L, hL, fL, gL⟩ := PolarisedDeformation.kb.gal_closure (NB ⊔ F)
  have hFL : F ≤ L := le_sup_right.trans hL
  refine ⟨L, fL, ⟨hFL, fun g _ h hh => gL.2 g (Gal_bot g) h hh⟩, ?_⟩
  intro Δ _ _ f hn hf hf1 hsm hun
  have u1 : ∀ g ∈ Gal F, f g * f g⁻¹ = 1 := fun g hg => hom_inv' hf hf1 hg
  have u2 : ∀ g ∈ Gal F, f g⁻¹ * f g = 1 := fun g hg => hom_inv hf hf1 hg
  let σ : G → Δˣ := fun g => if h : g ∈ Gal F then ⟨f g, f g⁻¹, u1 g h, u2 g h⟩ else 1
  have hσ : ∀ g ∈ Gal F, (σ g : Δ) = f g := fun g hg => by simp [σ, dif_pos hg]
  have hom : IsHom (Gal F) σ := fun a ha b hb => Units.ext (by
    rw [Units.val_mul, hσ _ (mul_mem ha hb), hσ _ ha, hσ _ hb]; exact hf a ha b hb)
  have : Finite Δˣ := Finite.of_injective _ Units.val_injective
  obtain ⟨N, fN, hN⟩ := hsm
  obtain ⟨Ω, fΩ, hle, hr, hΩ⟩ := LarsenPink.gal_cut (k := F) (N := N ⊔ F) inferInstance hom fun g hg => by
    have hg := AutomorphyLiftingStatement.mem_Gal_sup.1 hg
    exact ⟨hg.2, Units.ext (by rw [hσ _ hg.2, Units.val_one]; exact hN g hg.2 hg.1)⟩
  have hcard : Nat.card Δˣ ≤ Nat.card Δ := Nat.card_le_card_of_injective _ Units.val_injective
  have hΩB : Ω ≤ NB := hNB Ω fΩ hle (hr.trans (hcard.trans hn)) fun P' hP' hoff g hg => by
    refine (hΩ g hg.2).2 (Units.ext ?_)
    rw [hσ _ hg.2, Units.val_one]
    refine hun P' hP' (fun Q hQ => not_same (hpr Q (hT Q hQ)).2 (hoff _ ?_ (hpr Q (hT Q hQ)).1))
      (fun i => not_same (hpr _ (hPm i)).2 (hoff _ ?_ (hpr _ (hPm i)).1)) g hg
    · exact Finset.mem_union_left _ (Finset.mem_image_of_mem _ hQ)
    · exact Finset.mem_union_right _ (Finset.mem_image_of_mem _ (Finset.mem_univ i))
  intro g hg
  have gF : g ∈ Gal F := Gal_anti hFL hg
  have gΩ : g ∈ Gal Ω := Gal_anti (hΩB.trans (le_sup_left.trans hL)) hg
  have := congrArg Units.val ((hΩ g gF).1 gΩ)
  rwa [hσ _ gF, Units.val_one] at this

end NormFunctor.TameCommutation
end
end
section

open scoped Matrix Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing PolarisedDeformation IsLocalRing Filter
open FramedDeformation (BlockMatrix₃ Trc IsBlockInducedHom IsIntegralLift GlobalLiftingData UnrO HasRepresentativeNear)

noncomputable section
namespace NormFunctor.BlockTraceMatrixDivision
variable {l : ℕ} [Fact l.Prime] {m : ℕ}

theorem blk_mul {A : Type} [CommRing A] (X Y : BlockMatrix₃ m A) :
    (X * Y).toBlocks₁₁ = X.toBlocks₁₁ * Y.toBlocks₁₁ + X.toBlocks₁₂ * Y.toBlocks₂₁ := by
  ext i j
  simp [Matrix.toBlocks₁₁, Matrix.toBlocks₁₂, Matrix.toBlocks₂₁, Matrix.mul_apply, Fintype.sum_sum_type]

theorem fst_mul {A : Type} [CommRing A] {pol : Prop} {L : Fld} {H : Subgroup G} {a : G → A} {r : G → BlockMatrix₃ m A}
    (h : IsBlockInducedHom pol L H a r) (hL : Gal L ≤ H) {x y : G} (hx : x ∈ Gal L) (hy : y ∈ Gal L) :
    (r (x * y)).toBlocks₁₁ = (r x).toBlocks₁₁ * (r y).toBlocks₁₁ := by
  rw [h.hom x (hL hx) y (hL hy), blk_mul, (h.ev x (hL hx) hx).1]; simp

def traceGramMatrix₃ {A : Type} [CommRing A] (ρ : G → Matrix (Fin m) (Fin m) A) (σ : G) (g : Fin m × Fin m → G) :
    Matrix (Fin m × Fin m) (Fin m × Fin m) A := Matrix.of fun j i => (ρ (σ * (g j * g i))).trace

theorem keyR {A : Type} [CommRing A] {L : Fld} (ρ : G → Matrix (Fin m) (Fin m) A)
    (hρ : ∀ x ∈ Gal L, ∀ y ∈ Gal L, ρ (x * y) = ρ x * ρ y) {σ σ₀ y : G} {g : Fin m × Fin m → G}
    (hσ : σ ∈ Gal L) (hσ₀ : σ₀ ∈ Gal L) (hy : y ∈ Gal L) (hg : ∀ i, g i ∈ Gal L) :
    (traceGramMatrix₃ ρ σ g).det * (ρ y).trace = AdjugateTraceBilinear.adjugateBilinear (traceGramMatrix₃ ρ σ g) (fun i => (ρ (σ₀ * g i)).trace)
      (fun j => (ρ (σ * (g j * (σ₀⁻¹ * y)))).trace) := by
  have hy' : σ₀⁻¹ * y ∈ Gal L := mul_mem (inv_mem hσ₀) hy
  have e1 : traceGramMatrix₃ ρ σ g = AdjugateTraceBilinear.twistedTraceGramMatrix (ρ σ) (fun i => ρ (g i)) := by
    ext j i
    simp only [traceGramMatrix₃, AdjugateTraceBilinear.twistedTraceGramMatrix, Matrix.of_apply]
    rw [hρ _ hσ _ (mul_mem (hg j) (hg i)), hρ _ (hg j) _ (hg i)]
  have e2 : (fun i => (ρ (σ₀ * g i)).trace) = fun i => (ρ σ₀ * ρ (g i)).trace := by
    funext i; rw [hρ _ hσ₀ _ (hg i)]
  have e3 : (fun j => (ρ (σ * (g j * (σ₀⁻¹ * y)))).trace) =
      fun j => (ρ σ * (ρ (g j) * ρ (σ₀⁻¹ * y))).trace := by
    funext j; rw [hρ _ hσ _ (mul_mem (hg j) hy'), hρ _ (hg j) _ hy']
  have e4 : ρ y = ρ σ₀ * ρ (σ₀⁻¹ * y) := by rw [← hρ _ hσ₀ _ hy', mul_inv_cancel_left]
  rw [e1, e2, e3, e4]
  exact AdjugateTraceBilinear.keyId _ _ _ _

theorem norm_of_mk {E : Cf l} {j : ℕ} {a b : OE E} (h : NormFunctor.mkT E j a = NormFunctor.mkT E j b) :
    ‖((a : Ql l) - b)‖ ≤ ‖(l : Ql l)‖ ^ j := by
  have h1 : a - b ∈ Ideal.span {(l : OE E) ^ j} := Ideal.Quotient.eq.1 h
  have h2 := norm_of_dvd (Ideal.mem_span_singleton.1 h1)
  simpa using h2

theorem tr_map {A B : Type} [CommRing A] [CommRing B] (f : A →+* B) (X : Matrix (Fin m) (Fin m) A) :
    f X.trace = (X.map f).trace := by
  simp [Matrix.trace, map_sum]

theorem blk_map {A B : Type} [CommRing A] [CommRing B] (f : A →+* B) (X : BlockMatrix₃ m A) :
    (X.map f).toBlocks₁₁ = X.toBlocks₁₁.map f := by
  ext i j; rfl

theorem red_le (E' : Cf l) (K a : ℕ) :
    Ideal.span {(l : OE E') ^ (K + a)} ≤ Ideal.span {(l : OE E') ^ K} :=
  Ideal.span_singleton_le_span_singleton.2 (pow_dvd_pow _ (Nat.le_add_right K a))

def truncationFactor (E' : Cf l) (K a : ℕ) : Trc E' (K + a) →+* Trc E' K := Ideal.Quotient.factor (red_le E' K a)

theorem red_mk {E' : Cf l} {K a : ℕ} (o : OE E') : truncationFactor E' K a (NormFunctor.mkT E' (K + a) o) = NormFunctor.mkT E' K o :=
  Ideal.Quotient.factor_mk _ _

theorem truncation_cancel {E' : Cf l} {K a : ℕ} {d n x : OE E'} {t : Trc E' (K + a)} (hdx : d * x = n)
    (hd : ‖(l : Ql l)‖ ^ a ≤ ‖(d : Ql l)‖) (ht : NormFunctor.mkT E' (K + a) d * t = NormFunctor.mkT E' (K + a) n) :
    NormFunctor.mkT E' K x = truncationFactor E' K a t := by
  obtain ⟨t', rfl⟩ := Ideal.Quotient.mk_surjective t
  rw [show Ideal.Quotient.mk _ t' = NormFunctor.mkT E' (K + a) t' from rfl, red_mk]
  have hl : (0 : ℝ) < ‖(l : Ql l)‖ ^ a := pow_pos (norm_pos_iff.2 l_ne) a
  have hd0 : (d : Ql l) ≠ 0 := fun h0 => by rw [h0, norm_zero] at hd; linarith
  obtain ⟨w, hw⟩ : d ∣ (l : OE E') ^ a := dvd_of_norm hd0 (by simpa using hd)
  rw [← hdx, ← map_mul] at ht
  have h1 : d * t' - d * x ∈ Ideal.span {(l : OE E') ^ (K + a)} := Ideal.Quotient.eq.1 ht
  obtain ⟨c, hc⟩ := Ideal.mem_span_singleton.1 h1
  have hl0 : ((l : OE E') ^ a) ≠ 0 := pow_ne_zero _ (fun h0 => l_ne (by simpa using congrArg Subtype.val h0))
  have h2 : (l : OE E') ^ a * (t' - x) = (l : OE E') ^ a * ((l : OE E') ^ K * (w * c)) := by
    rw [hw]
    linear_combination w * hc + w * (l : OE E') ^ K * c * hw
  have h3 := mul_left_cancel₀ hl0 h2
  exact (Ideal.Quotient.eq.2 (Ideal.mem_span_singleton.2 ⟨w * c, h3⟩)).symm

theorem pow_lt_fin {T : Type} [Finite T] (f : T → ℝ) (hf : ∀ t, 0 < f t) {c : ℝ} (hc0 : 0 ≤ c) (hc : c < 1) :
    ∃ M : ℕ, ∀ t, c ^ M < f t := by
  have := Fintype.ofFinite T
  choose Mt hMt using fun t => exists_pow_lt_of_lt_one (hf t) hc
  refine ⟨∑ t, Mt t, fun t => lt_of_le_of_lt ?_ (hMt t)⟩
  exact pow_le_pow_of_le_one hc0 hc.le (Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ t))

theorem quot_ex {E : Cf l} (B : CompleteNoetherianLocalAlgebra E) {ϖ d e t : OE E} {M : ℕ} {x y : B.R} (hde : d * e = ϖ ^ M)
    (he : ‖(e : Ql l)‖ < 1) (hx : x - algebraMap _ B.R d ∈ FramedDeformation.spanAlgebraMapPow ϖ M B.R)
    (hy : y - algebraMap _ B.R (d * t) ∈ FramedDeformation.spanAlgebraMapPow ϖ M B.R) : ∃ q, x * q = y := by
  obtain ⟨b₁, hb₁⟩ := Ideal.mem_span_singleton'.1 hx
  obtain ⟨b₂, hb₂⟩ := Ideal.mem_span_singleton'.1 hy
  have hϖ : algebraMap (OE E) B.R ϖ ^ M = algebraMap _ B.R d * algebraMap _ B.R e := by
    rw [← map_pow, ← hde, map_mul]
  have hm : algebraMap (OE E) B.R e * b₁ ∈ maximalIdeal B.R := Ideal.mul_mem_right _ _ (B.lam e he)
  have hu : IsUnit (1 + algebraMap (OE E) B.R e * b₁) := by
    by_contra hn
    have h1 : 1 + algebraMap (OE E) B.R e * b₁ ∈ maximalIdeal B.R := hn
    exact (maximalIdeal.isMaximal B.R).ne_top (Ideal.eq_top_of_isUnit_mem _ (by
      simpa using Ideal.sub_mem _ h1 hm) isUnit_one)
  obtain ⟨u, hu'⟩ := hu
  refine ⟨(algebraMap _ B.R t + algebraMap _ B.R e * b₂) * ↑u⁻¹, ?_⟩
  have ex : x = algebraMap _ B.R d * ↑u := by rw [hu']; linear_combination -hb₁ + b₁ * hϖ
  have ey : y = algebraMap _ B.R d * (algebraMap _ B.R t + algebraMap _ B.R e * b₂) := by
    rw [map_mul] at hb₂; linear_combination -hb₂ + b₂ * hϖ
  rw [ex, ey]
  calc algebraMap _ B.R d * ↑u * ((algebraMap _ B.R t + algebraMap _ B.R e * b₂) * ↑u⁻¹)
      = algebraMap _ B.R d * (algebraMap _ B.R t + algebraMap _ B.R e * b₂) * (↑u * ↑u⁻¹) := by ring
    _ = _ := by rw [Units.mul_inv, mul_one]

end NormFunctor.BlockTraceMatrixDivision

end
end
section

open scoped Matrix Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing PolarisedDeformation IsLocalRing Filter Topology
open FramedDeformation (BlockMatrix₃ Trc IsBlockInducedHom IsIntegralLift GlobalLiftingData UnrO HasRepresentativeNear)

noncomputable section
namespace NormFunctor.TruncationKilling
variable {l : ℕ} [Fact l.Prime] {E : Cf l} {m : ℕ}

def Kill (F : Fld) (T : Finset (Ideal Zb)) {q : ℕ} (P : Fin q → Ideal Zb) (n : ℕ) (N : Fld) : Prop :=
  ∀ (Δ : Type) [Monoid Δ] [Finite Δ] (f : G → Δ), Nat.card Δ ≤ n → IsHom (Gal F) f → f 1 = 1 →
    Sm (Gal F) f → (∀ P' : Ideal Zb, P'.IsMaximal → GreenbergWilesCohomology.Out F T P' → (∀ i, ¬ Same F (P i) P') →
      ∀ g ∈ Ine P' ⊓ Gal F, f g = 1) → ∀ g ∈ Gal N, f g = 1

theorem gal_le {F N : Fld} (h : GalOver F N) : Gal N ≤ Gal F :=
  fun g hg => (IntermediateField.mem_fixingSubgroup_iff _ _).2 fun x hx =>
    (IntermediateField.mem_fixingSubgroup_iff _ _).1 hg x (h.1 hx)

theorem kill_shift {F N : Fld} {T : Finset (Ideal Zb)} {q : ℕ} {P : Fin q → Ideal Zb} {n : ℕ}
    (hK : Kill F T P n N) (hN : GalOver F N) {Δ : Type} [Monoid Δ] [Finite Δ] (f : G → Δ)
    (hc : Nat.card Δ ≤ n) (hh : IsHom (Gal F) f) (h1 : f 1 = 1) (hs : Sm (Gal F) f)
    (hu : ∀ P' : Ideal Zb, P'.IsMaximal → GreenbergWilesCohomology.Out F T P' → (∀ i, ¬ Same F (P i) P') →
      ∀ g ∈ Ine P' ⊓ Gal F, f g = 1) {x y : G} (hx : x ∈ Gal F) (hxy : x⁻¹ * y ∈ Gal N) : f y = f x := by
  have e : y = x * (x⁻¹ * y) := by group
  rw [e, hh x hx _ (gal_le hN hxy), hK Δ f hc hh h1 hs hu _ hxy, mul_one]

theorem finite_truncation_of_finiteDimensional (E : Cf l) (fd : FiniteDimensional ℚ_[l] E) (j : ℕ) : Finite (Trc E j) :=
  NormFunctor.FiniteLevelQuotient.fin_quot fd (pow_ne_zero _ fun h0 => l_ne (by simpa using congrArg Subtype.val h0))

theorem seed_mod (D : GlobalLiftingData l E m) (hD : D.Ok) (j : ℕ) :
    IsHom (Gal D.F) (fun g => (D.R' g).map (NormFunctor.mkT E j)) ∧ (fun g => (D.R' g).map (NormFunctor.mkT E j)) 1 = 1 ∧
    Sm (Gal D.F) (fun g => (D.R' g).map (NormFunctor.mkT E j)) ∧
    ∀ {q : ℕ} (P : Fin q → Ideal Zb), ∀ P' : Ideal Zb, P'.IsMaximal → GreenbergWilesCohomology.Out D.F D.T P' →
      (∀ i, ¬ Same D.F (P i) P') → ∀ g ∈ Ine P' ⊓ Gal D.F, (fun g => (D.R' g).map (NormFunctor.mkT E j)) g = 1 := by
  refine ⟨fun a ha b hb => ?_, ?_, ?_, fun P P' hP hO _ g hg => ?_⟩
  · simp only [hD.lift.gh.hom a ha b hb, Matrix.map_mul]
  · simp only [hD.lift.gh.one]; exact Matrix.map_one _ (map_zero _) (map_one _)
  · have hl : (0 : ℝ) < ‖(l : Ql l)‖ ^ j := pow_pos (norm_pos_iff.2 l_ne) j
    obtain ⟨N, hN, hN'⟩ := hD.lift.cont _ hl
    refine ⟨N, hN, fun g hg hgN => ?_⟩
    ext i k
    have h1 := hN' g hg hgN i k
    have hl0 : ((l : OE E) ^ j : Ql l) ≠ 0 := by simpa using pow_ne_zero j l_ne
    have h2 : (l : OE E) ^ j ∣ (D.R' g - 1) i k := dvd_of_norm hl0 (by simpa using h1)
    have h3 : NormFunctor.mkT E j ((D.R' g) i k) = NormFunctor.mkT E j ((1 : BlockMatrix₃ m (OE E)) i k) := by
      apply Ideal.Quotient.eq.2
      rw [Ideal.mem_span_singleton]; simpa using h2
    simp only [Matrix.map_apply, h3]
    rw [← Matrix.map_apply (f := NormFunctor.mkT E j), Matrix.map_one _ (map_zero _) (map_one _)]
  · simp only [hD.unr P' hP hO (fun i => i.elim0) g hg]
    exact Matrix.map_one _ (map_zero _) (map_one _)

theorem lim_near (D : GlobalLiftingData l E m) (hD : D.Ok) (U : Ultrafilter ℕ) (hU : (U : Filter ℕ) ≤ atTop) {q : ℕ}
    (Q : ℕ → Fin q → Ideal Zb) (N : ℕ → Fld) (hK : ∀ n, Kill D.F D.T (Q n) n (N n))
    (hN : ∀ n, GalOver D.F (N n)) (u v : ℕ → G) (hu : ∀ n, u n ∈ Gal D.F)
    (huv : ∀ n, (u n)⁻¹ * v n ∈ Gal (N n)) {w : Ql l}
    (hv : Tendsto (fun n => (((D.R' (v n)).toBlocks₁₁.trace : OE E) : Ql l)) U (𝓝 w)) :
    Tendsto (fun n => (((D.R' (u n)).toBlocks₁₁.trace : OE E) : Ql l)) U (𝓝 w) := by
  have h0 : Tendsto (fun n => (((D.R' (u n)).toBlocks₁₁.trace : OE E) : Ql l) -
      (((D.R' (v n)).toBlocks₁₁.trace : OE E) : Ql l)) U (𝓝 0) := by
    refine Metric.tendsto_nhds.2 fun ε hε => ?_
    obtain ⟨j, hj⟩ := exists_pow_lt_of_lt_one hε (norm_l (l := l))
    have := finite_truncation_of_finiteDimensional E hD.fd j
    obtain ⟨h1, h2, h3, h4⟩ := seed_mod D hD j
    filter_upwards [hU (eventually_ge_atTop (Nat.card (BlockMatrix₃ m (Trc E j))))] with n hn
    have e := kill_shift (hK n) (hN n) _ hn h1 h2 h3 (h4 (Q n)) (hu n) (huv n)
    have e2 : NormFunctor.mkT E j ((D.R' (v n)).toBlocks₁₁.trace) = NormFunctor.mkT E j ((D.R' (u n)).toBlocks₁₁.trace) := by
      rw [BlockTraceMatrixDivision.tr_map, BlockTraceMatrixDivision.tr_map, ← BlockTraceMatrixDivision.blk_map, ← BlockTraceMatrixDivision.blk_map]
      exact congrArg (fun X : BlockMatrix₃ m (Trc E j) => X.toBlocks₁₁.trace) e
    rw [dist_zero_right]
    exact lt_of_le_of_lt (BlockTraceMatrixDivision.norm_of_mk e2.symm) hj
  simpa using h0.add hv


theorem approx_truncationFactor {E' : Cf l} {K a : ℕ} {ε : ℝ} {x : Trc E' (K + a)} {w : Ql l} (h : HasRepresentativeNear ε x w) :
    HasRepresentativeNear ε (BlockTraceMatrixDivision.truncationFactor E' K a x) w := by
  obtain ⟨o, rfl, ho⟩ := h; exact ⟨o, BlockTraceMatrixDivision.red_mk (a := a) o, ho⟩

section
variable {A B : Type} [CommRing A] [CommRing B] (f : A →+* B) (X : BlockMatrix₃ m A)
theorem toBlocks12_map : (X.map f).toBlocks₁₂ = X.toBlocks₁₂.map f := by ext; rfl
theorem toBlocks21_map : (X.map f).toBlocks₂₁ = X.toBlocks₂₁.map f := by ext; rfl
theorem toBlocks22_map₃ : (X.map f).toBlocks₂₂ = X.toBlocks₂₂.map f := by ext; rfl
theorem splitSymmetricForm_map₆ : (FramedDeformation.SplitSymmetricForm m A).map f = FramedDeformation.SplitSymmetricForm m B := by
  simp [FramedDeformation.SplitSymmetricForm, Matrix.fromBlocks_map]
end

def Good (D : GlobalLiftingData l E m) {q k : ℕ} (ex : Fin k → ℕ) (Qn : FramedDeformation.TaylorWilesPrimes q) (E' : Cf l) (hE : E ≤ E') (y : Pt D.R₀)
    {K : ℕ} (ε : ℝ) (r : G → BlockMatrix₃ m (Trc E' K)) (η' : Fin q → Fin k → Trc E' K) : Prop :=
  IsBlockInducedHom D.pol D.L (Gal D.F) (fun g => Ideal.Quotient.mk _ ⟨D.a g, hE (D.a g).2.1, (D.a g).2.2⟩) r ∧
    Sm (Gal D.F) r ∧ UnrO D.F D.T Qn.P r ∧ FramedDeformation.TaylorWilesRelation D.pol ex Qn r η' ∧
    (∀ g ∈ Gal D.F, ∀ i j, HasRepresentativeNear ε (r g i j) (D.R' g i j)) ∧
    ∀ v, ∀ g ∈ FramedDeformation.dgp D.F D.T D.c v, ∀ i j, HasRepresentativeNear 0 (r g i j) (y (D.ρ v g i j))

theorem good_red (D : GlobalLiftingData l E m) {q k : ℕ} (ex : Fin k → ℕ) (Qn : FramedDeformation.TaylorWilesPrimes q) (E' : Cf l) (hE : E ≤ E')
    (y : Pt D.R₀) {K a : ℕ} (ε : ℝ) (r : G → BlockMatrix₃ m (Trc E' (K + a))) (η' : Fin q → Fin k → Trc E' (K + a))
    (h : Good D ex Qn E' hE y ε r η') :
    Good D ex Qn E' hE y ε (fun g => (r g).map (BlockTraceMatrixDivision.truncationFactor E' K a)) (fun i b => BlockTraceMatrixDivision.truncationFactor E' K a (η' i b)) := by
  set f := BlockTraceMatrixDivision.truncationFactor E' K a
  obtain ⟨hg, hs, hu, ht, hn, hl⟩ := h
  have m1 : (1 : BlockMatrix₃ m (Trc E' (K + a))).map f = 1 := Matrix.map_one _ (map_zero _) (map_one _)
  refine ⟨⟨fun x hx y hy => ?_, ?_, fun g h1 h2 => ?_, fun g h1 h2 => ?_, fun hp g h1 => ?_⟩,
    ?_, fun P hP hO hQ g hg' => ?_, fun i => ⟨?_, fun hp => ?_⟩, fun g h1 i j => approx_truncationFactor (hn g h1 i j),
    fun v g h1 i j => approx_truncationFactor (hl v g h1 i j)⟩
  · simp only [hg.hom x hx y hy, Matrix.map_mul]
  · simp only [hg.one, m1]
  · rw [toBlocks12_map, toBlocks21_map, (hg.ev g h1 h2).1, (hg.ev g h1 h2).2]; simp
  · rw [BlockTraceMatrixDivision.blk_map, toBlocks22_map₃, (hg.od g h1 h2).1, (hg.od g h1 h2).2]; simp
  · have e := congrArg (fun X => X.map f) (hg.orth hp g h1)
    simp only [Matrix.map_mul, Matrix.transpose_map, splitSymmetricForm_map₆] at e
    rw [e]
    ext i j
    simp only [Matrix.map_apply, Matrix.smul_apply, smul_eq_mul, map_mul, f, BlockTraceMatrixDivision.red_mk]
    congr 1
    exact congrArg (fun X => X i j) (splitSymmetricForm_map₆ f)
  · obtain ⟨N, hN, h⟩ := hs
    exact ⟨N, hN, fun g h1 h2 => by simp only [h g h1 h2, m1]⟩
  · simp only [hu P hP hO hQ g hg', m1]
  · rw [BlockTraceMatrixDivision.blk_map, BlockTraceMatrixDivision.blk_map, (ht i).1]
    simp only [← RingHom.mapMatrix_apply, map_add, map_one, map_sum, map_pow]
    congr 1
    refine Finset.sum_congr rfl fun b _ => ?_
    ext u v
    rw [← map_pow]
    show f ((η' i b • (r (Qn.φ i)).toBlocks₁₁ ^ ex b) u v) = f (η' i b) * f (((r (Qn.φ i)).toBlocks₁₁ ^ ex b) u v)
    rw [Matrix.smul_apply, smul_eq_mul, map_mul]
  · rw [toBlocks22_map₃, (ht i).2 hp]
    exact Matrix.map_one _ (map_zero _) (map_one _)

end NormFunctor.TruncationKilling

end
end
section

open scoped Matrix Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing PolarisedDeformation IsLocalRing Filter Topology
open FramedDeformation (BlockMatrix₃ Trc IsBlockInducedHom IsIntegralLift GlobalLiftingData UnrO HasRepresentativeNear OPt)

noncomputable section
namespace NormFunctor.ResidueApproximationSetup
variable {l : ℕ} [Fact l.Prime] {E : Cf l} {m : ℕ}

structure Setup (D : GlobalLiftingData l E m) (U : Ultrafilter ℕ) {q : ℕ} (Q : ℕ → FramedDeformation.TaylorWilesPrimes q) (L₁ : Fld) (Dn : ℕ → Set G)
    (N : ℕ → Fld) (g : Fin m × Fin m → G) (σ₀ : G) (σ : G ⧸ Gal L₁ → G) : Prop where
  ok : D.Ok
  free : (U : Filter ℕ) ≤ atTop
  fin : FiniteDimensional ℚ L₁
  norm : GalOver D.L L₁
  den : ∀ n, Dn n ⊆ Gal D.L ∧ (Gal D.L : Set G) \ Gal L₁ ⊆ closure (Dn n)
  kill : ∀ n, TruncationKilling.Kill D.F D.T (Q n).P n (N n)
  firstAuxCondition : ∀ n, FiniteDimensional ℚ (N n)
  nov : ∀ n, GalOver D.F (N n)
  galoisCondition : ∀ i, g i ∈ Gal L₁
  upperBlockLinearIndependent : LinearIndependent (Ql l) fun i => (D.R' (g i)).toBlocks₁₁.map ((↑) : OE E → Ql l)
  upperBlockSpanTop : Submodule.span (Ql l) (Set.range fun i => (D.R' (g i)).toBlocks₁₁.map ((↑) : OE E → Ql l)) = ⊤
  s0L : σ₀ ∈ Gal D.L
  s0 : σ₀ ∉ Gal L₁
  sL : ∀ t, σ t ∈ Gal D.L
  sG : ∀ t, σ t ∉ Gal L₁
  notMemGaloisSubgroup : ∀ t, σ t * (σ₀⁻¹ * ResidueApproximation.galoisCosetRepresentative D.L L₁ t) ∉ Gal L₁

theorem fix_le {F N : Fld} (h : F ≤ N) : Gal N ≤ Gal F :=
  fun g hg => (IntermediateField.mem_fixingSubgroup_iff _ _).2 fun x hx =>
    (IntermediateField.mem_fixingSubgroup_iff _ _).1 hg x (h hx)

abbrev firstBlockRep (D : GlobalLiftingData l E m) (x : G) : Matrix (Fin m) (Fin m) (OE E) := (D.R' x).toBlocks₁₁

theorem rho_mul {D : GlobalLiftingData l E m} (hD : D.Ok) {x y : G} (hx : x ∈ Gal D.L) (hy : y ∈ Gal D.L) :
    firstBlockRep D (x * y) = firstBlockRep D x * firstBlockRep D y :=
  BlockTraceMatrixDivision.fst_mul hD.lift.gh (fix_le hD.cm.le) hx hy

theorem rep_mem (L L₁ : Fld) (t : G ⧸ Gal L₁) : ResidueApproximation.galoisCosetRepresentative L L₁ t ∈ Gal L := by
  unfold ResidueApproximation.galoisCosetRepresentative; split_ifs with h
  · exact h.choose_spec.1
  · exact one_mem _

section
variable {D : GlobalLiftingData l E m} {U : Ultrafilter ℕ} {q : ℕ} {Q : ℕ → FramedDeformation.TaylorWilesPrimes q} {L₁ : Fld} {Dn : ℕ → Set G}
  {N : ℕ → Fld} {g : Fin m × Fin m → G} {σ₀ : G} {σ : G ⧸ Gal L₁ → G}

theorem ne_dn (S : Setup D U Q L₁ Dn N g σ₀ σ) (n : ℕ) : (Dn n).Nonempty := by
  by_contra h
  rw [Set.not_nonempty_iff_eq_empty] at h
  have := (S.den n).2 ⟨S.s0L, S.s0⟩
  rw [h, closure_empty] at this
  exact this

theorem lim_off (S : Setup D U Q L₁ Dn N g σ₀ σ) {B₀ : CompleteNoetherianLocalAlgebra E} {X : (ℕ → G) → B₀.R} {z₀ : OPt B₀}
    (hs : FramedDeformation.TrLim U Dn D.R' fun γ => z₀ (X γ)) (δ : ℕ → G) (hδ : ∀ n, δ n ∈ Gal D.L ∧ δ n ∉ Gal L₁) :
    Tendsto (fun n => ((firstBlockRep D (δ n)).trace : Ql l)) U (𝓝 (z₀ (X (ResidueApproximation.near Dn N δ)) : Ql l)) := by
  have := S.firstAuxCondition
  refine TruncationKilling.lim_near D S.ok U S.free (fun n => (Q n).P) N S.kill S.nov δ (ResidueApproximation.near Dn N δ)
    (fun n => fix_le S.ok.cm.le (hδ n).1) (fun n => ResidueApproximation.ap_near δ n ((S.den n).2 (hδ n))) ?_
  exact hs _ (ResidueApproximation.ap_mem (ne_dn S) δ)

theorem tr_off (S : Setup D U Q L₁ Dn N g σ₀ σ) {B₀ : CompleteNoetherianLocalAlgebra E} {X : (ℕ → G) → B₀.R} {z₀ : OPt B₀}
    (hs : FramedDeformation.TrLim U Dn D.R' fun γ => z₀ (X γ)) {c : G} (hc : c ∈ Gal D.L) (hc' : c ∉ Gal L₁) :
    (firstBlockRep D c).trace = z₀ (X (ResidueApproximation.near Dn N fun _ => c)) :=
  Subtype.ext (tendsto_nhds_unique tendsto_const_nhds (lim_off S hs (fun _ => c) fun _ => ⟨hc, hc'⟩))

def cosetSequence (L L₁ : Fld) (t : G ⧸ Gal L₁) (γ : ℕ → G) (n : ℕ) : G :=
  if ResidueApproximation.galoisCosetClass L₁ (γ n) = t ∧ γ n ∈ Gal L then γ n else ResidueApproximation.galoisCosetRepresentative L L₁ t

def translatedGaloisSeq (L L₁ : Fld) (σ : G ⧸ Gal L₁ → G) (σ₀ : G) (g : Fin m × Fin m → G) (t : G ⧸ Gal L₁) (γ : ℕ → G)
    (j : Fin m × Fin m) (n : ℕ) : G := σ t * (g j * (σ₀⁻¹ * cosetSequence L L₁ t γ n))

theorem translatedGaloisSeq_mem_and_not_mem (S : Setup D U Q L₁ Dn N g σ₀ σ) (t : G ⧸ Gal L₁) (γ : ℕ → G) (j) (n : ℕ) :
    translatedGaloisSeq D.L L₁ σ σ₀ g t γ j n ∈ Gal D.L ∧ translatedGaloisSeq D.L L₁ σ σ₀ g t γ j n ∉ Gal L₁ := by
  have hgs : cosetSequence D.L L₁ t γ n ∈ Gal D.L ∧ ResidueApproximation.galoisCosetClass L₁ (cosetSequence D.L L₁ t γ n) = ResidueApproximation.galoisCosetClass L₁ (ResidueApproximation.galoisCosetRepresentative D.L L₁ t) := by
    unfold cosetSequence; split_ifs with h
    · exact ⟨h.2, by rw [h.1, (ResidueApproximation.rep_spec ⟨γ n, h.2, h.1⟩).2]⟩
    · exact ⟨rep_mem _ _ _, rfl⟩
  refine ⟨mul_mem (S.sL t) (mul_mem (fix_le S.norm.1 (S.galoisCondition j)) (mul_mem (inv_mem S.s0L) hgs.1)), ?_⟩
  exact ResidueApproximation.coset_out S.norm S.s0L (rep_mem _ _ _) (S.notMemGaloisSubgroup t) (S.galoisCondition j) hgs.2

theorem coset_mul_mem_and_not_mem (S : Setup D U Q L₁ Dn N g σ₀ σ) (t : G ⧸ Gal L₁) (j i : Fin m × Fin m) :
    σ t * (g j * g i) ∈ Gal D.L ∧ σ t * (g j * g i) ∉ Gal L₁ := by
  have h : g j * g i ∈ Gal L₁ := mul_mem (S.galoisCondition j) (S.galoisCondition i)
  refine ⟨mul_mem (S.sL t) (fix_le S.norm.1 h), fun h' => S.sG t ?_⟩
  have e : σ t = σ t * (g j * g i) * (g j * g i)⁻¹ := by group
  rw [e]; exact mul_mem h' (inv_mem h)

theorem auxElement_mem (S : Setup D U Q L₁ Dn N g σ₀ σ) (i : Fin m × Fin m) :
    σ₀ * g i ∈ Gal D.L ∧ σ₀ * g i ∉ Gal L₁ := by
  refine ⟨mul_mem S.s0L (fix_le S.norm.1 (S.galoisCondition i)), fun h' => S.s0 ?_⟩
  have e : σ₀ = σ₀ * g i * (g i)⁻¹ := by group
  rw [e]; exact mul_mem h' (inv_mem (S.galoisCondition i))

theorem det_ne (S : Setup D U Q L₁ Dn N g σ₀ σ) (t : G ⧸ Gal L₁) :
    (((BlockTraceMatrixDivision.traceGramMatrix₃ (firstBlockRep D) (σ t) g).det : OE E) : Ql l) ≠ 0 := by
  have hD := S.ok
  let c : OE E →+* Ql l := (OE E).subtype
  let ρ' : G → Matrix (Fin m) (Fin m) (Ql l) := fun x => (firstBlockRep D x).map c
  have hρ' : ∀ x ∈ Gal D.L, ∀ y ∈ Gal D.L, ρ' (x * y) = ρ' x * ρ' y := fun x hx y hy => by
    simp only [ρ', rho_mul hD hx hy, Matrix.map_mul]
  have e1 : ((BlockTraceMatrixDivision.traceGramMatrix₃ (firstBlockRep D) (σ t) g).det : Ql l) = (AdjugateTraceBilinear.twistedTraceGramMatrix (ρ' (σ t)) fun i => ρ' (g i)).det := by
    have : ((BlockTraceMatrixDivision.traceGramMatrix₃ (firstBlockRep D) (σ t) g).det : Ql l) = c (BlockTraceMatrixDivision.traceGramMatrix₃ (firstBlockRep D) (σ t) g).det := rfl
    rw [this, RingHom.map_det]
    congr 1
    ext j i
    simp only [RingHom.mapMatrix_apply, Matrix.map_apply, BlockTraceMatrixDivision.traceGramMatrix₃, AdjugateTraceBilinear.twistedTraceGramMatrix, Matrix.of_apply]
    rw [BlockTraceMatrixDivision.tr_map, ← hρ' _ (fix_le S.norm.1 (S.galoisCondition j)) _ (fix_le S.norm.1 (S.galoisCondition i)),
      ← hρ' _ (S.sL t) _ (fix_le S.norm.1 (mul_mem (S.galoisCondition j) (S.galoisCondition i)))]
  rw [e1]
  have hσi : (σ t)⁻¹ ∈ Gal D.L := inv_mem (S.sL t)
  have h1 : ρ' (σ t) * ρ' (σ t)⁻¹ = 1 := by
    rw [← hρ' _ (S.sL t) _ hσi, mul_inv_cancel]
    have e1 : (1 : BlockMatrix₃ m (OE E)).toBlocks₁₁ = 1 := by ext i j; simp [Matrix.toBlocks₁₁, Matrix.one_apply]
    simp only [ρ', firstBlockRep, hD.lift.gh.one, e1]
    exact Matrix.map_one _ (map_zero _) (map_one _)
  have hu : IsUnit (ρ' (σ t)) := (Matrix.isUnit_iff_isUnit_det _).2
    (IsUnit.of_mul_eq_one (ρ' (σ t)⁻¹).det (by rw [← Matrix.det_mul, h1, Matrix.det_one]))
  exact AdjugateTraceBilinear.gam_det_ne _ hu _ S.upperBlockLinearIndependent S.upperBlockSpanTop
end

end NormFunctor.ResidueApproximationSetup

end
end
section

open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing PolarisedDeformation Filter

noncomputable section
namespace NormFunctor.UltrafilterUniformChoice
variable {l : ℕ} [Fact l.Prime] {E : Cf l} {m : ℕ}

theorem approx_mono₂ {E' : Cf l} {K : ℕ} {ε ε₂ : ℝ} (h : ε ≤ ε₂) {x : FramedDeformation.Trc E' K} {w : Ql l} (hx : FramedDeformation.HasRepresentativeNear ε x w) :
    FramedDeformation.HasRepresentativeNear ε₂ x w := by
  obtain ⟨o, ho, hn⟩ := hx
  exact ⟨o, ho, hn.trans h⟩

theorem galPt_mono (D : FramedDeformation.GlobalLiftingData l E m) (U : Ultrafilter ℕ) {q k : ℕ} (ex : Fin k → ℕ) (Q : ℕ → FramedDeformation.TaylorWilesPrimes q)
    (Dn : ℕ → Set G) {ε ε₂ : ℝ} (h : ε ≤ ε₂) (η : Fin q → Fin k → Ql l) (x : (ℕ → G) → Ql l)
    (hg : FramedDeformation.GalPt D U ex Q Dn ε η x) : FramedDeformation.GalPt D U ex Q Dn ε₂ η x := by
  obtain ⟨E', hE, y, hfd, hy, hK⟩ := hg
  refine ⟨E', hE, y, hfd, hy, fun K => ?_⟩
  obtain ⟨r, η', h1, h2, h3⟩ := hK K
  exact ⟨r, η', h1, h2.mono fun n hn => ⟨hn.1, hn.2.1, hn.2.2.1, hn.2.2.2.1,
    fun g hg i j => approx_mono₂ h (hn.2.2.2.2.1 g hg i j), hn.2.2.2.2.2⟩, h3⟩

theorem mk_lower {E' : Cf l} {K k : ℕ} (hK : K ≤ k) {o o' : OE E'}
    (h : Ideal.Quotient.mk (Ideal.span {(l : OE E') ^ k}) o = Ideal.Quotient.mk _ o') :
    Ideal.Quotient.mk (Ideal.span {(l : OE E') ^ K}) o = Ideal.Quotient.mk _ o' := by
  rw [Ideal.Quotient.eq] at h ⊢
  obtain ⟨c, hc⟩ := Ideal.mem_span_singleton'.1 h
  refine Ideal.mem_span_singleton'.2 ⟨c * (l : OE E') ^ (k - K), ?_⟩
  rw [← hc, mul_assoc, ← pow_add, Nat.sub_add_cancel hK]

theorem all_good (U : Ultrafilter ℕ) {ι : ℕ → Type} (hne : ∀ n, Nonempty (ι n)) (P : ∀ n, ι n → Prop)
    (h : ∀ a : ∀ n, ι n, ∀ᶠ n in (U : Filter ℕ), P n (a n)) : ∀ᶠ n in (U : Filter ℕ), ∀ a, P n a := by
  classical
  by_contra hc
  have hb : ∀ᶠ n in (U : Filter ℕ), ∃ a, ¬ P n a := by
    have := (Ultrafilter.eventually_not (f := U)).2 hc
    exact this.mono fun n hn => by simpa using hn
  let a : ∀ n, ι n := fun n => if hx : ∃ a, ¬ P n a then hx.choose else Classical.choice (hne n)
  have hbad : ∀ᶠ n in (U : Filter ℕ), ¬ P n (a n) := hb.mono fun n hn => by
    simp only [a, dif_pos hn]; exact hn.choose_spec
  obtain ⟨n, hn1, hn2⟩ := ((h a).and hbad).exists
  exact hn2 hn1

end NormFunctor.UltrafilterUniformChoice
end
end
