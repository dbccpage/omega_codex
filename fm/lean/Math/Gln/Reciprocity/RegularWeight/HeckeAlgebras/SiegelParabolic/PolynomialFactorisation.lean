import Gln.Reciprocity.RegularWeight.Statements.LocalGlobalCompatibility.TaylorWilesPlaces
import Gln.ForMathlib.Compatibility.MemLp
import Gln.Reciprocity.RegularWeight.GaloisRepresentations.AllWeights.RingComparison
import Gln.Functoriality.SmallRank.GaloisRepresentations.LocalLiftingRings.Statement
import Gln.Reciprocity.RegularWeight.GaloisRepresentations.WeightedPoints.Statement
import Gln.Functoriality.SmallRank.GaloisRepresentations.AutomorphyLifting.AuxiliaryPrimeChoice
import Gln.Reciprocity.RegularWeight.NumberFields.CMFields.ComplexConjugation
section
open NumberField MvPolynomial
open AdelicSymplecticBasics (Pl Fv)
open UnitaryLift (cP)
open CharactersWithLocalConditions WeilDeligneTheory
open AutomorphyLiftingStatement hiding Pl
open LocalLiftingRing (Cf OE)
open FramedDeformation (Trc)
set_option linter.unusedVariables false
open scoped Classical
noncomputable section
namespace UnitaryCusps.PolynomialUnitSpecialisation

def phi {A : Type} [CommRing A] (q m Ew : ℕ) (a V : Fin q → ℕ → A) (c : Fin q → ℕ → Fin (m + 1) → A)
    (B : Fin q × Fin (m + 1) → A) : A :=
  ∏ i : Fin q, ((∏ s : Fin m, V i (s + 1)) *
    (∏ s : Fin m, ∏ s' : Fin m, if s = s' then 1 else
      a i (s' : ℕ) * V i (s' + 1) * V i s - a i ((s : ℕ) + 1) * V i (s + 1) * V i s') *
    ∏ s : Fin m, ∏ e ∈ Finset.range (2 * Ew + 1), ∑ k : Fin (m + 1),
      c i e k * B (i, k) * (a i (s : ℕ) * V i (s + 1)) ^ (k : ℕ) * V i s ^ (m - k))

theorem phi_map {A A' : Type} [CommRing A] [CommRing A'] (f : A →+* A') (q m Ew : ℕ) (a V : Fin q → ℕ → A)
    (c : Fin q → ℕ → Fin (m + 1) → A) (B : Fin q × Fin (m + 1) → A) :
    f (phi q m Ew a V c B) = phi q m Ew (fun i n => f (a i n)) (fun i n => f (V i n)) (fun i e k => f (c i e k))
      (fun z => f (B z)) := by
  simp only [phi, map_prod, map_mul, map_sum, map_pow, map_sub, apply_ite f, map_one]

theorem unit_factor_eq (p : ℕ) [Fact p.Prime] {F : Fld} [NumberField F] [IsCMField F] (N q m Ew : ℕ) (S : Finset (Pl F))
    (w : Fin q → Pl F) : WeightedShifting.uU p N q m Ew S w = phi q m Ew (fun i n => C ((WeightedShifting.qu p (w i) : Ol p) ^ n))
      (fun i k => WeightedShifting.uOperatorVar p N q m S i k)
      (fun i e k => C ((-1) ^ (k : ℕ) * (WeightedShifting.qu p (w i) : Ol p) ^ ((k : ℕ) * ((k : ℕ) - 1) / 2) *
          ((WeightedShifting.qu p (w i) ^ ((e : ℤ) - Ew) : (Ol p)ˣ) : Ol p) ^ (m - k)))
      (fun z => X (Sum.inr (Sum.inr (Sum.inr z)))) := rfl


theorem isUnit_fprod {A : Type} [CommRing A] {ι : Type} (s : Finset ι) (f : ι → A) (h : ∀ x ∈ s, IsUnit (f x)) :
    IsUnit (∏ x ∈ s, f x) :=
  Finset.prod_induction f IsUnit (fun _ _ ha hb => ha.mul hb) isUnit_one h

theorem phi_one {A : Type} [CommRing A] (q m Ew : ℕ) (t : Fin q × Fin m → A) (T : Fin q → ℕ → A)
    (b2 : Fin q × Fin (m + 1) → A) (hT : ∀ i (s : Fin m), T i ((s : ℕ) + 1) = T i s * t (i, s)) :
    phi q m Ew (fun _ _ => 1) T (fun _ _ k => (-1) ^ (k : ℕ)) b2 = ∏ i, (((∏ s : Fin m, T i (s + 1)) *
      (∏ s : Fin m, ∏ s' : Fin m, if s = s' then 1 else T i s * T i s') *
      ∏ s : Fin m, ∏ e ∈ Finset.range (2 * Ew + 1), T i s ^ m) *
      (WeightedShifting.xiQ (fun _ => 1) t i * WeightedShifting.crossQ Ew (fun _ => 1) t b2 i)) := by
  simp only [phi, one_mul]
  refine Finset.prod_congr rfl fun i _ => ?_
  have hx : (∏ s : Fin m, ∏ s' : Fin m, if s = s' then (1 : A) else
      T i ((s' : ℕ) + 1) * T i s - T i ((s : ℕ) + 1) * T i s') =
      (∏ s : Fin m, ∏ s' : Fin m, if s = s' then 1 else T i s * T i s') * WeightedShifting.xiQ (fun _ => 1) t i := by
    simp only [WeightedShifting.xiQ, one_mul, ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun s _ => Finset.prod_congr rfl fun s' _ => ?_
    split_ifs
    · simp
    · rw [hT, hT]; ring
  have hc : (∏ s : Fin m, ∏ e ∈ Finset.range (2 * Ew + 1), ∑ k : Fin (m + 1),
      (-1) ^ (k : ℕ) * b2 (i, k) * T i ((s : ℕ) + 1) ^ (k : ℕ) * T i s ^ (m - k)) =
      (∏ s : Fin m, ∏ e ∈ Finset.range (2 * Ew + 1), T i s ^ m) * WeightedShifting.crossQ Ew (fun _ => 1) t b2 i := by
    simp only [WeightedShifting.crossQ, one_zpow, Units.val_one, one_pow, mul_one, ← Finset.prod_mul_distrib, Finset.sum_range,
      Fin.is_lt, dif_pos, Fin.eta, Finset.mul_sum]
    refine Finset.prod_congr rfl fun s _ => Finset.prod_congr rfl fun e _ => Finset.sum_congr rfl fun k _ => ?_
    have hk : (k : ℕ) ≤ m := Nat.lt_succ_iff.mp k.isLt
    rw [hT, mul_pow, show T i s ^ m = T i s ^ (k : ℕ) * T i s ^ (m - k) by rw [← pow_add, Nat.add_sub_cancel' hk]]
    ring
  rw [hx, hc]; ring

theorem exists_unit_eq_one_or_absNorm {p : ℕ} [Fact p.Prime] {F : Fld} [NumberField F] [IsCMField F] (E : Cf p) (w : Pl F) :
    ∃ u : (OE E)ˣ, WeightedShifting.integersInclusion E (u : OE E) = (WeightedShifting.qu p w : Ol p) ∧
      ((u : OE E) = 1 ∨ (u : OE E) = ((Ideal.absNorm w.asIdeal : ℕ) : OE E)) := by
  unfold WeightedShifting.qu
  split_ifs with h
  · set n := Ideal.absNorm w.asIdeal
    obtain ⟨v, hv2⟩ : ∃ v : Ol p, v * (n : Ol p) = 1 := ⟨((h.unit⁻¹ : (Ol p)ˣ) : Ol p), h.val_inv_mul⟩
    have hv : (v : Ql p) * (n : Ql p) = 1 := by
      have h3 := congrArg (fun x : Ol p => (x : Ql p)) hv2
      exact_mod_cast h3
    have hvE : (v : Ql p) ∈ E := by
      rw [eq_inv_of_mul_eq_one_left hv]
      exact E.inv_mem (E.natCast_mem n)
    have hvO : (v : Ql p) ∈ OE E := by
      unfold LocalLiftingRing.OE; exact Subring.mem_inf.2 ⟨hvE, v.2⟩
    have hu : IsUnit ((n : ℕ) : OE E) := IsUnit.of_mul_eq_one ⟨(v : Ql p), hvO⟩ (by
      apply Subtype.ext
      have h4 : (((n : ℕ) : OE E) : Ql p) = (n : Ql p) := map_natCast (OE E).subtype n
      show (((n : ℕ) : OE E) : Ql p) * (v : Ql p) = 1
      rw [h4, mul_comm, hv])
    refine ⟨hu.unit, ?_, Or.inr hu.unit_spec⟩
    rw [hu.unit_spec, map_natCast, h.unit_spec]
  · exact ⟨1, map_one _, Or.inl rfl⟩

def PartialProductValue {A : Type} [CommRing A] (m : ℕ) (t : Fin m → A) (k : ℕ) : A :=
  if k ≤ m then ∏ b ∈ Finset.univ.filter (fun b : Fin m => (b : ℕ) < k), t b else 0

theorem Tv_succ_eq_mul {A : Type} [CommRing A] (m : ℕ) (t : Fin m → A) (s : Fin m) :
    PartialProductValue m t ((s : ℕ) + 1) = PartialProductValue m t s * t s := by
  have hs := s.isLt
  unfold PartialProductValue
  rw [if_pos (by omega), if_pos (by omega),
    show Finset.univ.filter (fun b : Fin m => (b : ℕ) < (s : ℕ) + 1) =
      insert s (Finset.univ.filter (fun b : Fin m => (b : ℕ) < s)) by
        ext b; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, Fin.ext_iff]; omega,
    Finset.prod_insert (by simp), mul_comm]

theorem isUnit_Tv {A : Type} [CommRing A] (m : ℕ) (t : Fin m → A) (ht : ∀ b, IsUnit (t b)) (k : ℕ) (hk : k ≤ m) :
    IsUnit (PartialProductValue m t k) := by
  unfold PartialProductValue; rw [if_pos hk]; exact isUnit_fprod _ _ fun b _ => ht b

theorem norm_eq_one_of_isUnit_integers {l : ℕ} [Fact l.Prime] {E' : Cf l} {u : OE E'} (hu : IsUnit u) : ‖(u : Ql l)‖ = 1 := by
  obtain ⟨v, rfl⟩ := hu
  have h1 := congrArg (fun x : OE E' => ‖(x : Ql l)‖) v.mul_inv
  simp only [Subring.coe_mul, norm_mul, Subring.coe_one, norm_one] at h1
  have a := LocalLiftingRing.nle (v : OE E')
  have b := LocalLiftingRing.nle ((v⁻¹ : (OE E')ˣ) : OE E')
  nlinarith [norm_nonneg ((v : OE E') : Ql l), norm_nonneg (((v⁻¹ : (OE E')ˣ) : OE E') : Ql l)]

theorem norm_bound {l : ℕ} [Fact l.Prime] {E' : Cf l} (q m Ew δ : ℕ) (t : Fin q × Fin m → OE E')
    (b2 : Fin q × Fin (m + 1) → OE E') (ht : ∀ z, IsUnit (t z))
    (hxi : ∀ i, ‖(l : Ql l)‖ ^ δ ≤ ‖((WeightedShifting.xiQ (fun _ => (1 : OE E')) t i *
      WeightedShifting.crossQ Ew (fun _ => (1 : (OE E')ˣ)) t b2 i : OE E') : Ql l)‖) :
    ‖(l : Ql l)‖ ^ (δ * q) ≤ ‖((phi q m Ew (fun _ _ => 1) (fun i k => PartialProductValue m (fun b => t (i, b)) k)
      (fun _ _ k => (-1) ^ (k : ℕ)) b2 : OE E') : Ql l)‖ := by
  rw [phi_one q m Ew t _ b2 (fun i s => Tv_succ_eq_mul _ _ s)]
  have hp : ∀ f : Fin q → OE E', ((∏ i, f i : OE E') : Ql l) = ∏ i, ((f i : OE E') : Ql l) :=
    fun f => map_prod (OE E').subtype _ _
  rw [hp, norm_prod, pow_mul]
  have hc : (‖(l : Ql l)‖ ^ δ) ^ q = ∏ _i : Fin q, ‖(l : Ql l)‖ ^ δ := by simp
  rw [hc]
  refine Finset.prod_le_prod₀ (fun _ _ => pow_nonneg (norm_nonneg _) _) fun i _ => ?_
  have hT : ∀ k, k ≤ m → IsUnit (PartialProductValue m (fun b => t (i, b)) k) := fun k hk => isUnit_Tv _ _ (fun b => ht _) k hk
  have hU : IsUnit ((∏ s : Fin m, PartialProductValue m (fun b => t (i, b)) ((s : ℕ) + 1)) *
      (∏ s : Fin m, ∏ s' : Fin m, if s = s' then 1 else PartialProductValue m (fun b => t (i, b)) s * PartialProductValue m (fun b => t (i, b)) s') *
      ∏ s : Fin m, ∏ e ∈ Finset.range (2 * Ew + 1), PartialProductValue m (fun b => t (i, b)) s ^ m) := by
    refine ((isUnit_fprod _ _ fun s _ => hT _ s.isLt).mul (isUnit_fprod _ _ fun s _ => isUnit_fprod _ _ fun s' _ => ?_)).mul
      (isUnit_fprod _ _ fun s _ => isUnit_fprod _ _ fun e _ => (hT _ s.isLt.le).pow _)
    split_ifs
    · exact isUnit_one
    · exact (hT _ s.isLt.le).mul (hT _ s'.isLt.le)
  rw [Subring.coe_mul, norm_mul, norm_eq_one_of_isUnit_integers hU, one_mul]
  exact hxi i

abbrev TaylorWilesVariables (q m : ℕ) : Type := (Fin q × Fin m) ⊕ (Fin q × Fin m) ⊕ (Fin q × Fin (m + 1))

def eU (m : ℕ) (j : ℤ) (z2 : ℕ) : ℤ := (((z2 + 1) * m : ℕ) : ℤ) + j * ((z2 + 1 : ℕ) : ℤ)
def eB (m : ℕ) (j : ℤ) (z2 : ℕ) : ℤ := ((z2 * m : ℕ) : ℤ) + j * (z2 : ℤ)

section pieces
variable {l : ℕ} [Fact l.Prime] {E : Cf l} {q m : ℕ}

def aP (qE : Fin q → (OE E)ˣ) (i : Fin q) (n : ℕ) : MvPolynomial (TaylorWilesVariables q m) (OE E) := C ((qE i : OE E) ^ n)
def vP (j : ℤ) (qE : Fin q → (OE E)ˣ) (i : Fin q) (k : ℕ) : MvPolynomial (TaylorWilesVariables q m) (OE E) :=
  if k = 0 then 1 else if h : k - 1 < m then
    C (((qE i) ^ eU m j (k - 1) : (OE E)ˣ) : OE E) * X (Sum.inr (Sum.inl (i, ⟨k - 1, h⟩))) else 0
def cQ (Ew : ℕ) (qE : Fin q → (OE E)ˣ) (i : Fin q) (e : ℕ) (k : Fin (m + 1)) : MvPolynomial (TaylorWilesVariables q m) (OE E) :=
  C ((-1) ^ (k : ℕ) * (qE i : OE E) ^ ((k : ℕ) * ((k : ℕ) - 1) / 2) *
    ((qE i ^ ((e : ℤ) - Ew) : (OE E)ˣ) : OE E) ^ (m - k))
def bP (j : ℤ) (qE : Fin q → (OE E)ˣ) (z : Fin q × Fin (m + 1)) : MvPolynomial (TaylorWilesVariables q m) (OE E) :=
  C ((qE z.1 ^ eB m j z.2 : (OE E)ˣ) : OE E) * X (Sum.inr (Sum.inr z))
def uK (Ew : ℕ) (j : ℤ) (qE : Fin q → (OE E)ˣ) : MvPolynomial (TaylorWilesVariables q m) (OE E) :=
  phi q m Ew (aP qE) (vP j qE) (cQ Ew qE) (bP j qE)

end pieces

theorem map_integersInclusion_satakeTaylorWiles {l : ℕ} [Fact l.Prime] {L : Fld} [NumberField L] [IsCMField L] (E : Cf l) (q m Ew : ℕ) (j : ℤ)
    (S' : Finset (Pl L)) (w : Fin q → Pl L) (qE : Fin q → (OE E)ˣ)
    (hq : ∀ i, WeightedShifting.integersInclusion E (qE i : OE E) = (WeightedShifting.qu l (w i) : Ol l)) :
    (rename (Sum.inr : TaylorWilesVariables q m → WeightedShifting.TaylorWilesVariableIndexGL m q S') (uK Ew j qE)).map (WeightedShifting.integersInclusion E) =
      WeightedShifting.satakeTaylorWiles l m q S' w j (WeightedShifting.uU l (2 * m) q m Ew S' w) := by
  have hz : ∀ i (z : ℤ), WeightedShifting.integersInclusion E ((qE i ^ z : (OE E)ˣ) : OE E) = ((WeightedShifting.qu l (w i) ^ z : (Ol l)ˣ) : Ol l) := by
    intro i z
    have h1 : Units.map (WeightedShifting.integersInclusion E).toMonoidHom (qE i) = WeightedShifting.qu l (w i) := Units.ext (hq i)
    rw [← h1, ← map_zpow]; rfl
  let f := (MvPolynomial.map (WeightedShifting.integersInclusion E)).comp (rename (Sum.inr : TaylorWilesVariables q m → WeightedShifting.TaylorWilesVariableIndexGL m q S')).toRingHom
  have ha : (fun i n => f (aP qE i n)) = fun i n => WeightedShifting.satakeTaylorWiles l m q S' w j (C ((WeightedShifting.qu l (w i) : Ol l) ^ n)) := by
    funext i n; simp [f, aP, WeightedShifting.satakeTaylorWiles, map_pow, hq, MvPolynomial.algebraMap_eq]
  have hv : (fun i k => f (vP j qE i k)) = fun i k => WeightedShifting.satakeTaylorWiles l m q S' w j (WeightedShifting.uOperatorVar l (2 * m) q m S' i k) := by
    funext i k; simp only [f, vP, WeightedShifting.uOperatorVar]; split_ifs <;> simp [WeightedShifting.satakeTaylorWiles, eU, hz]
  have hc : (fun i e k => f (cQ Ew qE i e k)) = fun (i : Fin q) (e : ℕ) (k : Fin (m + 1)) => WeightedShifting.satakeTaylorWiles l m q S' w j
      (C ((-1) ^ (k : ℕ) * (WeightedShifting.qu l (w i) : Ol l) ^ ((k : ℕ) * ((k : ℕ) - 1) / 2) *
          ((WeightedShifting.qu l (w i) ^ ((e : ℤ) - Ew) : (Ol l)ˣ) : Ol l) ^ (m - k))) := by
    funext i e k; simp [f, cQ, WeightedShifting.satakeTaylorWiles, hq, hz, MvPolynomial.algebraMap_eq]
  have hb : (fun z => f (bP j qE z)) = fun z => WeightedShifting.satakeTaylorWiles l m q S' w j (X (Sum.inr (Sum.inr (Sum.inr z)))) := by
    funext z; simp [f, bP, WeightedShifting.satakeTaylorWiles, eB, hz]
  rw [unit_factor_eq]
  have e1 := phi_map f q m Ew (aP qE) (vP j qE) (cQ Ew qE) (bP j qE)
  have e2 := phi_map (WeightedShifting.satakeTaylorWiles l m q S' w j).toRingHom q m Ew (fun i n => C ((WeightedShifting.qu l (w i) : Ol l) ^ n))
    (fun i k => WeightedShifting.uOperatorVar l (2 * m) q m S' i k)
    (fun (i : Fin q) (e : ℕ) (k : Fin (m + 1)) => C ((-1) ^ (k : ℕ) * (WeightedShifting.qu l (w i) : Ol l) ^ ((k : ℕ) * ((k : ℕ) - 1) / 2) *
          ((WeightedShifting.qu l (w i) ^ ((e : ℤ) - Ew) : (Ol l)ˣ) : Ol l) ^ (m - k)))
    (fun z => X (Sum.inr (Sum.inr (Sum.inr z))))
  rw [ha, hv, hc, hb] at e1
  exact e1.trans e2.symm

theorem map_unit_factor_eq {l : ℕ} [Fact l.Prime] {L : Fld} [NumberField L] [IsCMField L] (E E' : Cf l) (hE : E ≤ E') (K q m Ew : ℕ)
    (j : ℤ) (S' : Finset (Pl L)) (qE : Fin q → (OE E)ˣ) (x : MvPolynomial (WeightedShifting.TaylorWilesVariableIndexGL m q S') (OE E) →+* Trc E' K)
    (t : Fin q × Fin m → OE E') (b2 : Fin q × Fin (m + 1) → OE E') (hx : WeightedShifting.IsIntegersAlgebraMap hE x)
    (hone : ∀ i, NormFunctor.mkT E' K (NormFunctor.incO hE (qE i : OE E)) = 1)
    (hxt : ∀ z : Fin q × Fin m, x (X (Sum.inr (Sum.inr (Sum.inl z)))) =
      NormFunctor.mkT E' K (∏ b ∈ (Finset.univ : Finset (Fin m)).filter (fun b => b ≤ z.2), t (z.1, b)))
    (hxb : ∀ z, x (X (Sum.inr (Sum.inr (Sum.inr z)))) = NormFunctor.mkT E' K (b2 z)) :
    x (rename (Sum.inr : TaylorWilesVariables q m → WeightedShifting.TaylorWilesVariableIndexGL m q S') (uK Ew j qE)) = NormFunctor.mkT E' K (phi q m Ew (fun _ _ => 1)
      (fun i k => PartialProductValue m (fun b => t (i, b)) k) (fun _ _ k => (-1) ^ (k : ℕ)) b2) := by
  have hx' : ∀ o, x (C o) = NormFunctor.mkT E' K (NormFunctor.incO hE o) := hx
  have hone' : ∀ i (z : ℤ), NormFunctor.mkT E' K (NormFunctor.incO hE ((qE i ^ z : (OE E)ˣ) : OE E)) = 1 := by
    intro i z
    have h1 : Units.map ((NormFunctor.mkT E' K).comp (NormFunctor.incO hE)).toMonoidHom (qE i) = 1 := Units.ext (by simpa using hone i)
    calc NormFunctor.mkT E' K (NormFunctor.incO hE ((qE i ^ z : (OE E)ˣ) : OE E))
        = ((Units.map ((NormFunctor.mkT E' K).comp (NormFunctor.incO hE)).toMonoidHom (qE i ^ z) : (Trc E' K)ˣ) : Trc E' K) := rfl
      _ = 1 := by rw [map_zpow, h1, one_zpow]; rfl
  let g := x.comp (rename (Sum.inr : TaylorWilesVariables q m → WeightedShifting.TaylorWilesVariableIndexGL m q S')).toRingHom
  have ha : (fun i n => g (aP qE i n)) = fun (_ : Fin q) (_ : ℕ) => NormFunctor.mkT E' K 1 := by
    funext i n; simp [g, aP, hx', map_pow, hone]
  have hv : (fun i k => g (vP j qE i k)) = fun i k => NormFunctor.mkT E' K (PartialProductValue m (fun b => t (i, b)) k) := by
    funext i k
    by_cases hk0 : k = 0
    · subst hk0; simp [g, vP, PartialProductValue]
    by_cases h : k - 1 < m
    · have hkm : k ≤ m := by omega
      simp only [g, vP, PartialProductValue, if_neg hk0, dif_pos h, if_pos hkm, RingHom.comp_apply, AlgHom.toRingHom_eq_coe,
        RingHom.coe_coe, rename_C, rename_X, map_mul, hx', hone', one_mul, hxt]
      congr 1
      apply Finset.prod_congr _ (fun _ _ => rfl)
      ext b; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Fin.le_def]; omega
    · simp [g, vP, PartialProductValue, hk0, h, show ¬ k ≤ m by omega]
  have hc : (fun i e k => g (cQ Ew qE i e k)) = fun (_ : Fin q) (_ : ℕ) (k : Fin (m + 1)) => NormFunctor.mkT E' K ((-1) ^ (k : ℕ)) := by
    funext i e k; simp [g, cQ, hx', hone, hone']
  have hb : (fun z => g (bP j qE z)) = fun z => NormFunctor.mkT E' K (b2 z) := by
    funext z; simp [g, bP, hx', hone', hxb]
  have e1 := phi_map g q m Ew (aP qE) (vP j qE) (cQ Ew qE) (bP j qE)
  have e2 := phi_map (NormFunctor.mkT E' K) q m Ew (fun _ _ => 1) (fun i k => PartialProductValue m (fun b => t (i, b)) k)
    (fun _ _ k => (-1) ^ (k : ℕ)) b2
  rw [ha, hv, hc, hb] at e1
  exact e1.trans e2.symm
end UnitaryCusps.PolynomialUnitSpecialisation
end
end
section
open NumberField MvPolynomial
open AdelicSymplecticBasics (Pl Fv)
open CharactersWithLocalConditions WeilDeligneTheory
open AutomorphyLiftingStatement hiding Pl
open LocalLiftingRing (Cf OE)
open FramedDeformation (Trc)
set_option linter.unusedVariables false
open scoped Classical
noncomputable section
namespace WeightedShifting

theorem unit_mul_prod_factorisation_holds : UBd := by
  intro l _ m δ hm
  refine ⟨fun q => δ * q, ?_⟩
  intro L _ _ E₀ q Ew S' w E E' K j hE x t b2 hx ht hw hxt hxb hxi
  choose qE hq hq' using fun i => UnitaryCusps.PolynomialUnitSpecialisation.exists_unit_eq_one_or_absNorm E (w i)
  have hone : ∀ i, NormFunctor.mkT E' K (NormFunctor.incO hE (qE i : OE E)) = 1 := by
    intro i
    rcases hq' i with h | h <;> rw [h]
    · simp
    · rw [map_natCast, map_natCast]; exact hw i
  refine ⟨rename Sum.inr (UnitaryCusps.PolynomialUnitSpecialisation.uK Ew j qE), UnitaryCusps.PolynomialUnitSpecialisation.map_integersInclusion_satakeTaylorWiles E q m Ew j S' w qE hq, ?_, _,
    (UnitaryCusps.PolynomialUnitSpecialisation.map_unit_factor_eq E E' hE K q m Ew j S' qE x t b2 hx hone hxt hxb).symm, UnitaryCusps.PolynomialUnitSpecialisation.norm_bound q m Ew δ t b2 ht hxi⟩
  intro v hv
  obtain ⟨v', _, rfl⟩ := Finset.mem_image.1 (vars_rename _ _ hv)
  simp [SpQ]

end WeightedShifting
end
end
section
open Polynomial
open AutomorphyLiftingStatement hiding Pl
open LocalLiftingRing (Cf OE)
set_option linter.unusedVariables false
noncomputable section
namespace UnitaryCusps
namespace ReversedPolynomialEstimate

section Res
variable {R : Type*} [CommRing R] [Nontrivial R]

lemma res_prod_left (s : Multiset R) (g : R[X]) (n : ℕ) (hg : g.natDegree ≤ n) :
    resultant (s.map fun a => X - C a).prod g (Multiset.card s) n = (s.map fun a => eval a g).prod := by
  induction s using Multiset.induction_on with
  | empty => simp
  | cons a s ih =>
    have h1 : (X - C a).natDegree = 1 := natDegree_X_sub_C a
    have h2 : ((s.map fun a => X - C a).prod).natDegree = Multiset.card s :=
      natDegree_multiset_prod_X_sub_C_eq_card s
    have := resultant_mul_left (X - C a) (s.map fun a => X - C a).prod g n hg
    rw [h1, h2, ih, resultant_X_sub_C_left (hg := hg)] at this
    rw [Multiset.map_cons, Multiset.prod_cons, Multiset.card_cons, add_comm, this, Multiset.map_cons,
      Multiset.prod_cons]

end Res

variable {l : ℕ} [Fact l.Prime]

def smallIdeal (l : ℕ) [Fact l.Prime] (r : ℝ) (hr : 0 ≤ r) : Ideal (Ol l) where
  carrier := {x | ‖(x : Ql l)‖ ≤ r}
  add_mem' {a b} ha hb := by
    simp only [Set.mem_ofPred_eq] at *
    push_cast
    exact (IsUltrametricDist.norm_add_le_max _ _).trans (max_le ha hb)
  zero_mem' := by simp [hr]
  smul_mem' c x hx := by
    simp only [Set.mem_ofPred_eq, smul_eq_mul] at *
    push_cast
    rw [norm_mul]
    exact (mul_le_of_le_one_left (norm_nonneg _) (mem_padicClosureIntegers_iff_norm_le_one₂.1 c.2)).trans hx

lemma mem_smallIdeal {r : ℝ} {hr : 0 ≤ r} {x : Ol l} : x ∈ smallIdeal l r hr ↔ ‖(x : Ql l)‖ ≤ r := Iff.rfl

lemma lift_int (p : (Ql l)[X]) (h : ∀ i, ‖p.coeff i‖ ≤ 1) :
    ∃ q : (Ol l)[X], q.map (algebraMap (Ol l) (Ql l)) = p := by
  have : p ∈ lifts (algebraMap (Ol l) (Ql l)) := by
    rw [lifts_iff_coeff_lifts]
    intro n
    exact ⟨⟨p.coeff n, mem_padicClosureIntegers_iff_norm_le_one₂.2 (h n)⟩, rfl⟩
  exact this

lemma res_close {r : ℝ} (hr : 0 ≤ r) (p₁ p₂ q₁ q₂ : (Ql l)[X]) (m n : ℕ)
    (h₁ : ∀ i, ‖p₁.coeff i‖ ≤ 1) (h₂ : ∀ i, ‖p₂.coeff i‖ ≤ 1) (h₃ : ∀ i, ‖q₁.coeff i‖ ≤ 1)
    (h₄ : ∀ i, ‖q₂.coeff i‖ ≤ 1) (hp : ∀ i, ‖p₁.coeff i - p₂.coeff i‖ ≤ r)
    (hq : ∀ i, ‖q₁.coeff i - q₂.coeff i‖ ≤ r) :
    ‖resultant p₁ q₁ m n - resultant p₂ q₂ m n‖ ≤ r := by
  obtain ⟨P₁, rfl⟩ := lift_int p₁ h₁
  obtain ⟨P₂, rfl⟩ := lift_int p₂ h₂
  obtain ⟨Q₁, rfl⟩ := lift_int q₁ h₃
  obtain ⟨Q₂, rfl⟩ := lift_int q₂ h₄
  have eP : P₁.map (Ideal.Quotient.mk (smallIdeal l r hr)) = P₂.map (Ideal.Quotient.mk (smallIdeal l r hr)) := by
    ext i
    rw [coeff_map, coeff_map, Ideal.Quotient.eq, mem_smallIdeal]
    have := hp i
    simp only [coeff_map] at this
    push_cast
    exact this
  have eQ : Q₁.map (Ideal.Quotient.mk (smallIdeal l r hr)) = Q₂.map (Ideal.Quotient.mk (smallIdeal l r hr)) := by
    ext i
    rw [coeff_map, coeff_map, Ideal.Quotient.eq, mem_smallIdeal]
    have := hq i
    simp only [coeff_map] at this
    push_cast
    exact this
  have e : Ideal.Quotient.mk (smallIdeal l r hr) (resultant P₁ Q₁ m n) =
      Ideal.Quotient.mk (smallIdeal l r hr) (resultant P₂ Q₂ m n) := by
    rw [← resultant_map_map, ← resultant_map_map, eP, eQ]
  rw [Ideal.Quotient.eq, mem_smallIdeal] at e
  rw [resultant_map_map, resultant_map_map]
  push_cast at e
  exact e

section Nm
variable {K : Type*} [NormedField K]

lemma norm_eq_of_sub_lt [IsUltrametricDist K] {x y : K} (h : ‖x - y‖ < ‖y‖) : ‖x‖ = ‖y‖ := by
  have h1 : ‖x‖ ≤ max ‖y‖ ‖x - y‖ := by
    have := IsUltrametricDist.norm_add_le_max y (x - y)
    rwa [add_sub_cancel] at this
  have h2 : ‖y‖ ≤ max ‖x‖ ‖x - y‖ := by
    have := IsUltrametricDist.norm_add_le_max x (-(x - y))
    have e : x + -(x - y) = y := by ring
    rwa [norm_neg, e] at this
  rcases le_total ‖x‖ ‖x - y‖ with h3 | h3
  · rw [max_eq_right h3] at h2; linarith
  · rw [max_eq_left h3] at h2; rw [max_eq_left h.le] at h1; linarith

lemma norm_le_one_of_close [IsUltrametricDist K] {x y : K} {r : ℝ} (hx : ‖x‖ ≤ 1) (h : ‖x - y‖ ≤ r) (hr : r ≤ 1) :
    ‖y‖ ≤ 1 := by
  have := IsUltrametricDist.norm_add_le_max x (-(x - y))
  have e : x + -(x - y) = y := by ring
  rw [norm_neg, e] at this
  exact this.trans (max_le hx (h.trans hr))

lemma norm_mprod_one (s : Multiset K) (h : ∀ x ∈ s, ‖x‖ = 1) : ‖s.prod‖ = 1 := by
  induction s using Multiset.induction_on with
  | empty => simp
  | cons a s ih =>
    rw [Multiset.prod_cons, norm_mul, h a (Multiset.mem_cons_self a s),
      ih (fun x hx => h x (Multiset.mem_cons_of_mem hx)), one_mul]

lemma deriv_le (hn : ∀ n : ℕ, ‖(n : K)‖ ≤ 1) (p : K[X]) (h : ∀ i, ‖p.coeff i‖ ≤ 1) (i : ℕ) :
    ‖p.derivative.coeff i‖ ≤ 1 := by
  rw [coeff_derivative, norm_mul]
  have := hn (i + 1)
  push_cast at this
  exact mul_le_one₀ (h _) (norm_nonneg _) this

lemma deriv_close (hn : ∀ n : ℕ, ‖(n : K)‖ ≤ 1) {r : ℝ} (p q : K[X]) (h : ∀ i, ‖p.coeff i - q.coeff i‖ ≤ r)
    (i : ℕ) : ‖p.derivative.coeff i - q.derivative.coeff i‖ ≤ r := by
  rw [coeff_derivative, coeff_derivative, ← sub_mul, norm_mul]
  have := hn (i + 1)
  push_cast at this
  exact (mul_le_of_le_one_right (norm_nonneg _) this).trans (h _)

end Nm

section Xi
variable {K : Type*} [NormedField K]

lemma xi_res {m : ℕ} (T : Fin m → K) :
    ‖∏ s : Fin m, ∏ s' : Fin m, (if s = s' then (1 : K) else T s' - T s)‖ =
      ‖resultant ((Finset.univ.val.map T).map fun a => X - C a).prod
        (((Finset.univ.val.map T).map fun a => X - C a).prod).derivative m (m - 1)‖ := by
  classical
  have hP : ((Finset.univ.val.map T).map fun a => X - C a).prod = Lagrange.nodal Finset.univ T := by
    rw [Lagrange.nodal, Finset.prod_eq_multiset_prod, Multiset.map_map]; rfl
  have hc : Multiset.card (Finset.univ.val.map T) = m := by simp
  have hd : (((Finset.univ.val.map T).map fun a => X - C a).prod).derivative.natDegree ≤ m - 1 := by
    refine (natDegree_derivative_le _).trans ?_
    rw [natDegree_multiset_prod_X_sub_C_eq_card, hc]
  have e := res_prod_left (Finset.univ.val.map T) _ (m - 1) hd
  rw [hc] at e
  rw [e, Multiset.map_map, ← Finset.prod_eq_multiset_prod, norm_prod, norm_prod]
  refine Finset.prod_congr rfl fun s _ => ?_
  simp only [Function.comp_apply, hP]
  rw [Lagrange.eval_nodal_derivative_eval_node_eq (Finset.mem_univ s), Lagrange.eval_nodal,
    ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ s), if_pos rfl, one_mul, norm_prod, norm_prod]
  refine Finset.prod_congr rfl fun j hj => ?_
  rw [if_neg (Ne.symm (Finset.ne_of_mem_erase hj)), norm_sub_rev]

end Xi

section Hb
variable {K : Type*} [Field K]

lemma rev_lin (a : K) : (X - C a).reverse = 1 - C a * X := by
  have h1 : (1 : K[X]).reverse = 1 := by simpa using reverse_C (1 : K)
  have hX : (X : K[X]).reverse = 1 := by simpa [h1] using reverse_mul_X (1 : K[X])
  rw [sub_eq_add_neg, ← C_neg, reverse_add_C, hX, natDegree_X, pow_one, C_neg]
  ring

lemma rev_prod (s : Multiset K) :
    ((s.map fun a => X - C a).prod).reverse = (s.map fun a => 1 - C a * X).prod := by
  induction s using Multiset.induction_on with
  | empty => simpa using reverse_C (1 : K)
  | cons a s ih =>
    rw [Multiset.map_cons, Multiset.prod_cons, reverse_mul_of_domain, ih, rev_lin, Multiset.map_cons,
      Multiset.prod_cons]

lemma eval_sum_coeff_eq_prod_roots [IsAlgClosed K] (B : K[X]) (hB : B.Monic) (m : ℕ) (hBd : B.natDegree = m) (ζ α : K) :
    eval α (∑ k ∈ Finset.range (m + 1), C (ζ ^ k * B.coeff (m - k)) * X ^ k) =
      (B.roots.map fun β => 1 - β * (ζ * α)).prod := by
  have hBf : (B.roots.map fun a => X - C a).prod = B :=
    prod_multiset_X_sub_C_of_monic_of_roots_card_eq hB IsAlgClosed.card_roots_eq_natDegree
  have e2 : eval (ζ * α) ((B.roots.map fun a => X - C a).prod).reverse =
      (B.roots.map fun β => 1 - β * (ζ * α)).prod := by
    rw [rev_prod, eval_multiset_prod, Multiset.map_map]
    congr 1
    refine Multiset.map_congr rfl fun β _ => ?_
    simp
  rw [hBf] at e2
  have hn : B.reverse.natDegree < m + 1 := by have := reverse_natDegree_le B; rw [hBd] at this; omega
  rw [← e2, eval_finsetSum, eval_eq_sum_range' hn (ζ * α)]
  refine Finset.sum_congr rfl fun k hk => ?_
  rw [Finset.mem_range] at hk
  rw [coeff_reverse, hBd, revAt_le (by omega)]
  simp only [eval_mul, eval_C, eval_pow, eval_X]
  ring

end Hb

end ReversedPolynomialEstimate
end UnitaryCusps

namespace WeightedShifting
open UnitaryCusps.ReversedPolynomialEstimate

theorem xi_resultant_bound_holds : XiBd := by
  intro l _ m δ₀ hm hδ₀
  obtain ⟨δ, hδ⟩ := exists_pow_lt_of_lt_one hδ₀ (LocalLiftingRing.norm_l (l := l))
  refine ⟨δ, min (δ₀ / 2) (1 / 2), by positivity, ?_⟩
  intro E' Ew A B t b2 ζ hA hB hAd hBd hdisc hζ hroots ht hb
  have hr0 : 0 ≤ min (δ₀ / 2) (1 / 2) := by positivity
  have hr1' : min (δ₀ / 2) (1 / 2) < 1 := (min_le_right _ _).trans_lt (by norm_num)
  have hr1 : min (δ₀ / 2) (1 / 2) ≤ 1 := hr1'.le
  have hrδ : min (δ₀ / 2) (1 / 2) < δ₀ := (min_le_left _ _).trans_lt (by linarith)
  generalize min (δ₀ / 2) (1 / 2) = r at *
  have hnat : ∀ n : ℕ, ‖(n : Ql l)‖ ≤ 1 := fun n => mem_padicClosureIntegers_iff_norm_le_one₂.1 (natCast_mem (Ol l) n)
  obtain ⟨T, hT⟩ : ∃ T : Fin m → Ql l, T = fun s => ((t s : OE E') : Ql l) := ⟨_, rfl⟩
  have hTle : ∀ s, ‖T s‖ ≤ 1 := fun s => by rw [hT]; exact LocalLiftingRing.nle (t s)
  obtain ⟨P, hP⟩ : ∃ P : (Ql l)[X], P = ((Finset.univ.val.map T).map fun a => X - C a).prod := ⟨_, rfl⟩
  have hPc : Multiset.card (Finset.univ.val.map T) = m := by simp
  have hPm : P.Monic := hP ▸ monic_multiset_prod_of_monic _ _ (fun a _ => monic_X_sub_C a)
  have hPd : P.natDegree = m := by rw [hP, natDegree_multiset_prod_X_sub_C_eq_card, hPc]
  have hPle : ∀ i, ‖P.coeff i‖ ≤ 1 := by
    let tO : Fin m → Ol l := fun s => ⟨T s, mem_padicClosureIntegers_iff_norm_le_one₂.2 (hTle s)⟩
    have hPO : P = (((Finset.univ.val.map tO).map fun a => X - C a).prod).map (algebraMap (Ol l) (Ql l)) := by
      rw [hP, Polynomial.map_multiset_prod, Multiset.map_map, Multiset.map_map, Multiset.map_map]
      congr 1
      refine Multiset.map_congr rfl fun s _ => ?_
      simp [tO]
    intro i
    rw [hPO, coeff_map]
    exact mem_padicClosureIntegers_iff_norm_le_one₂.1 (SetLike.coe_mem _)
  have hesy : ∀ j, ((NormFunctor.elementarySymmetricValue (fun s => (t s : OE E')) j : OE E') : Ql l) =
      ∑ S ∈ Finset.univ.powersetCard j, S.prod T := by
    intro j
    rw [hT]
    simp [NormFunctor.elementarySymmetricValue]
  have hPv : ∀ i, i < m → P.coeff i = (-1) ^ (m - i) * ∑ S ∈ Finset.univ.powersetCard (m - i), S.prod T := by
    intro i hi
    rw [hP, Multiset.prod_X_sub_C_coeff _ (by rw [hPc]; omega), hPc, Finset.esymm_map_val]
  have hPA : ∀ i, ‖P.coeff i - A.coeff i‖ ≤ r := by
    intro i
    rcases lt_trichotomy i m with hi | hi | hi
    · have h1 := ht ⟨m - 1 - i, by omega⟩
      have e1 : m - 1 - i + 1 = m - i := by omega
      have e2 : m - (m - i) = i := by omega
      simp only [e1, e2, hesy] at h1
      rw [hPv i hi]
      have hsq : ((-1 : Ql l) ^ (m - i)) ^ 2 = 1 := by rw [← pow_mul, mul_comm, pow_mul]; simp
      have e3 : (-1 : Ql l) ^ (m - i) * (∑ S ∈ Finset.univ.powersetCard (m - i), S.prod T) - A.coeff i =
          (-1) ^ (m - i) * ((∑ S ∈ Finset.univ.powersetCard (m - i), S.prod T) - (-1) ^ (m - i) * A.coeff i) := by
        linear_combination A.coeff i * hsq
      rw [e3, norm_mul, norm_pow, norm_neg, norm_one, one_pow, one_mul]
      exact h1
    · subst hi
      have c1 : P.coeff i = 1 := by rw [← hPd]; exact hPm.coeff_natDegree
      have c2 : A.coeff i = 1 := by rw [← hAd]; exact hA.coeff_natDegree
      simp [c1, c2, hr0]
    · rw [coeff_eq_zero_of_natDegree_lt (hPd ▸ hi), coeff_eq_zero_of_natDegree_lt (hAd ▸ hi)]
      simp [hr0]
  have hAle : ∀ i, ‖A.coeff i‖ ≤ 1 := fun i => norm_le_one_of_close (hPle i) (hPA i) hr1
  have hres1 := res_close hr0 P A P.derivative A.derivative m (m - 1) hPle hAle (deriv_le hnat P hPle)
    (deriv_le hnat A hAle) hPA (deriv_close hnat P A hPA)
  have hAres : ‖resultant A A.derivative m (m - 1)‖ = ‖A.discr‖ := by
    have := resultant_deriv (f := A) (by rw [← natDegree_pos_iff_degree_pos, hAd]; exact hm)
    rw [hAd, hA.leadingCoeff] at this
    rw [this, norm_mul, norm_mul, norm_pow, norm_neg, norm_one, one_pow, one_mul, one_mul]
  have hPolynomialPresentation : δ₀ ≤ ‖resultant P P.derivative m (m - 1)‖ := by
    rw [norm_eq_of_sub_lt (hres1.trans_lt (hrδ.trans_le (hdisc.trans_eq hAres.symm))), hAres]
    exact hdisc
  have hxi : ‖((xiQ (q := 1) (fun _ => (1 : OE E')) (fun z => t z.2) 0 : OE E') : Ql l)‖ =
      ‖resultant P P.derivative m (m - 1)‖ := by
    rw [hP, ← xi_res T]
    congr 1
    rw [hT]
    simp [xiQ]
    refine Finset.prod_congr rfl fun s _ => Finset.prod_congr rfl fun s' _ => ?_
    split_ifs <;> simp
  obtain ⟨bQ, hbQ⟩ : ∃ bQ : ℕ → Ql l, bQ = fun k => if h : k < m + 1 then ((b2 ⟨k, h⟩ : OE E') : Ql l) else 0 :=
    ⟨_, rfl⟩
  have hcs : ∀ (c : ℕ → Ql l) i, (∑ k ∈ Finset.range (m + 1), C (c k) * X ^ k).coeff i =
      if i < m + 1 then c i else 0 := by
    intro c i
    rw [finsetSum_coeff]
    simp
  have hdeg : ∀ c : ℕ → Ql l, (∑ k ∈ Finset.range (m + 1), C (c k) * X ^ k).natDegree ≤ m := by
    intro c
    refine natDegree_sum_le_of_forall_le _ _ fun k hk => (natDegree_C_mul_X_pow_le _ _).trans ?_
    rw [Finset.mem_range] at hk; omega
  obtain ⟨H, hH⟩ : ∃ H : (Ql l)[X], H = ∑ k ∈ Finset.range (m + 1), C ((-1) ^ k * bQ k) * X ^ k := ⟨_, rfl⟩
  obtain ⟨HB, hHB⟩ : ∃ HB : (Ql l)[X], HB = ∑ k ∈ Finset.range (m + 1), C (ζ ^ k * B.coeff (m - k)) * X ^ k :=
    ⟨_, rfl⟩
  have hHle : ∀ i, ‖H.coeff i‖ ≤ 1 := by
    intro i
    rw [hH, hcs]
    split_ifs with h
    · rw [norm_mul, norm_pow, norm_neg, norm_one, one_pow, one_mul, hbQ]
      simp only [dif_pos h]
      exact LocalLiftingRing.nle _
    · simp
  have hHc : ∀ i, ‖H.coeff i - HB.coeff i‖ ≤ r := by
    intro i
    rw [hH, hHB, hcs, hcs]
    split_ifs with h
    · have := hb ⟨i, h⟩
      rw [hbQ]
      simp only [dif_pos h]
      exact this
    · simp [hr0]
  have hHBle : ∀ i, ‖HB.coeff i‖ ≤ 1 := fun i => norm_le_one_of_close (hHle i) (hHc i) hr1
  have hres2 := res_close hr0 P A H HB m m hPle hAle hHle hHBle hPA hHc
  have hAH : ‖resultant A HB m m‖ = 1 := by
    have hAf : (A.roots.map fun a => X - C a).prod = A :=
      prod_multiset_X_sub_C_of_monic_of_roots_card_eq hA IsAlgClosed.card_roots_eq_natDegree
    have hcard : Multiset.card A.roots = m := by rw [IsAlgClosed.card_roots_eq_natDegree, hAd]
    have := res_prod_left A.roots HB m (hHB ▸ hdeg _)
    rw [hcard, hAf] at this
    rw [this]
    apply norm_mprod_one
    intro x hx
    obtain ⟨α, hα, rfl⟩ := Multiset.mem_map.1 hx
    rw [hHB, eval_sum_coeff_eq_prod_roots B hB m hBd ζ α]
    apply norm_mprod_one
    intro y hy
    obtain ⟨β, hβ, rfl⟩ := Multiset.mem_map.1 hy
    rw [norm_sub_rev, ← hroots α β ((mem_roots hA.ne_zero).1 hα) ((mem_roots hB.ne_zero).1 hβ)]
    congr 1
    ring
  have hPH : ‖resultant P H m m‖ = 1 := by
    rw [norm_eq_of_sub_lt (hres2.trans_lt (by rw [hAH]; exact hr1')), hAH]
  have hPHe : resultant P H m m = ∏ s, eval (T s) H := by
    have := res_prod_left (Finset.univ.val.map T) H m (hH ▸ hdeg _)
    rw [hPc] at this
    rw [hP, this, Multiset.map_map, ← Finset.prod_eq_multiset_prod]
    rfl
  have hcross : ((crossQ (q := 1) Ew (fun _ => (1 : (OE E')ˣ)) (fun z => t z.2) (fun z => b2 z.2) 0 : OE E') :
      Ql l) = (resultant P H m m) ^ (2 * Ew + 1) := by
    rw [hPHe, ← Finset.prod_pow]
    simp only [crossQ]
    push_cast
    refine Finset.prod_congr rfl fun s _ => ?_
    simp only [one_zpow, Units.val_one, one_pow, mul_one]
    rw [Finset.prod_const, Finset.card_range]
    congr 1
    rw [hH, eval_finsetSum]
    refine Finset.sum_congr rfl fun k hk => ?_
    rw [Finset.mem_range] at hk
    simp [hbQ, hT, hk]
    intro h
    omega
  push_cast
  rw [norm_mul, hcross, norm_pow, hPH, one_pow, mul_one, hxi]
  exact hδ.le.trans hPolynomialPresentation

end WeightedShifting
end
end
section
open NumberField MvPolynomial
open AdelicSymplecticBasics (Pl Fv)
open UnitaryLift (cP)
open CharactersWithLocalConditions WeilDeligneTheory
open AutomorphyLiftingStatement hiding Pl
open LocalLiftingRing (Cf OE)
open FramedDeformation (Trc HasRepresentativeNear TaylorWilesPrimes)
open NormFunctor (LvJ IxS TwOf placesOverSplitPrimes heckeComparisonPlaces₂ IsHyperspecialOutsideLevel AdmissibleFieldData IsHeckeEigenvalueOfRep TorsionRepOfLevel mkT incO elementarySymmetricValue Cmn)
set_option linter.unusedVariables false
open scoped Classical
noncomputable section
namespace UnitaryCusps
namespace IntegralUnitNorm
variable {l : ℕ} [Fact l.Prime]

theorem norm_le_of_mem {E : Cf l} (y : OE E) : ‖(y : Ql l)‖ ≤ 1 := by
  have h : (y : Ql l) ∈ (Ol l) := (Subring.mem_inf.mp y.2).2
  have h' : Valued.v (y : Ql l) ≤ 1 := h
  rw [PadicAlgCl.valuation_def] at h'
  rw [← coe_nnnorm]; exact_mod_cast h'

theorem inv_mem_of_norm {E : Cf l} (y : OE E) (hy : ‖(y : Ql l)‖ = 1) :
    (y : Ql l)⁻¹ ∈ OE E := by
  have hE : (y : Ql l) ∈ E.toSubring := (Subring.mem_inf.mp y.2).1
  have hEi : (y : Ql l)⁻¹ ∈ E.toSubring := E.inv_mem hE
  have hOi : (y : Ql l)⁻¹ ∈ (Ol l).toSubring := by
    show (y : Ql l)⁻¹ ∈ Ol l
    show Valued.v (y : Ql l)⁻¹ ≤ 1
    rw [PadicAlgCl.valuation_def, ← NNReal.coe_le_coe, coe_nnnorm, norm_inv, hy]; simp
  exact Subring.mem_inf.mpr ⟨hEi, hOi⟩

theorem norm_coe_integers_le_one₈ (x : Ol l) : ‖(x : Ql l)‖ ≤ 1 := by
  have h' : Valued.v (x : Ql l) ≤ 1 := x.2
  rw [PadicAlgCl.valuation_def] at h'
  rw [← coe_nnnorm]; exact_mod_cast h'

theorem norm_unit (u : (Ol l)ˣ) : ‖((u : Ol l) : Ql l)‖ = 1 := by
  have h1 := norm_coe_integers_le_one₈ (u : Ol l)
  have h2 := norm_coe_integers_le_one₈ ((u⁻¹ : (Ol l)ˣ) : Ol l)
  have h3 : ((u : Ol l) : Ql l) * (((u⁻¹ : (Ol l)ˣ) : Ol l) : Ql l) = 1 := by
    have := congrArg (fun z : Ol l => (z : Ql l)) (Units.mul_inv u)
    exact this
  have h4 : ‖((u : Ol l) : Ql l)‖ * ‖(((u⁻¹ : (Ol l)ˣ) : Ol l) : Ql l)‖ = 1 := by rw [← norm_mul, h3, norm_one]
  nlinarith [norm_nonneg ((u : Ol l) : Ql l), norm_nonneg (((u⁻¹ : (Ol l)ˣ) : Ol l) : Ql l)]


theorem tri_half (k : ℕ) : (k + 1) * k / 2 + (k + 1) = (k + 2) * (k + 1) / 2 := by
  have h : (k + 2) * (k + 1) = (k + 1) * k + 2 * (k + 1) := by ring
  rw [h, Nat.add_mul_div_left _ _ (by norm_num : 0 < 2)]

theorem ratio {m : ℕ} (k : ℕ) (hk : k + 2 = m) (B : GL (Fin m) (Ql l)) (N c₁ c₂ : Ql l)
    (h1 : N ^ ((k + 1) * k / 2) * c₁ = (-1) ^ (k + 1) * (B : Matrix (Fin m) (Fin m) (Ql l)).charpoly.coeff 1)
    (h2 : N ^ ((k + 2) * (k + 1) / 2) * c₂ = (-1) ^ (k + 2) * (B : Matrix (Fin m) (Fin m) (Ql l)).charpoly.coeff 0) :
    c₁ = c₂ * N ^ (k + 1) * ((B⁻¹ : GL (Fin m) (Ql l)) : Matrix (Fin m) (Fin m) (Ql l)).trace ∧
      N ^ ((k + 2) * (k + 1) / 2) * c₂ * ((B⁻¹ : GL (Fin m) (Ql l)) : Matrix (Fin m) (Fin m) (Ql l)).det = 1 := by
  subst hk
  set A : Matrix (Fin (k + 2)) (Fin (k + 2)) (Ql l) := ((B⁻¹ : GL (Fin (k + 2)) (Ql l)) : Matrix (Fin (k + 2)) (Fin (k + 2)) (Ql l)) with hA
  have hAu : IsUnit A := by rw [hA]; exact Units.isUnit _
  have hBA : (B : Matrix (Fin (k + 2)) (Fin (k + 2)) (Ql l)) = A⁻¹ := by
    rw [hA, Matrix.coe_units_inv, Matrix.nonsing_inv_nonsing_inv]
    exact (Matrix.isUnit_iff_isUnit_det _).1 (Units.isUnit B)
  have hd : A.det ≠ 0 := ((Matrix.isUnit_iff_isUnit_det _).1 hAu).ne_zero
  have hcp := Matrix.charpoly_inv A hAu
  rw [← hBA] at hcp
  have hC : ((-1 : Polynomial (Ql l)) ^ Fintype.card (Fin (k + 2)) * Polynomial.C (Ring.inverse A.det)) =
      Polynomial.C ((-1) ^ (k + 2) * (A.det)⁻¹) := by
    simp [Ring.inverse_eq_inv']
  rw [hC] at hcp
  have e1 : (B : Matrix (Fin (k + 2)) (Fin (k + 2)) (Ql l)).charpoly.coeff 1 = (-1) ^ (k + 2) * (A.det)⁻¹ * (-A.trace) := by
    rw [hcp, Polynomial.coeff_C_mul, Matrix.coeff_charpolyRev_eq_neg_trace]
  have e0 : (B : Matrix (Fin (k + 2)) (Fin (k + 2)) (Ql l)).charpoly.coeff 0 = (-1) ^ (k + 2) * (A.det)⁻¹ := by
    rw [hcp, Polynomial.coeff_C_mul, Polynomial.coeff_zero_eq_eval_zero, Matrix.eval_charpolyRev, mul_one]
  rw [e1] at h1
  rw [e0] at h2
  have s1 : ((-1 : Ql l) ^ (k + 1) * ((-1) ^ (k + 2) * (A.det)⁻¹ * -A.trace)) = (A.det)⁻¹ * A.trace := by
    rw [pow_succ (-1 : Ql l) (k + 1)]; ring_nf; simp
  have s2 : ((-1 : Ql l) ^ (k + 2) * ((-1) ^ (k + 2) * (A.det)⁻¹)) = (A.det)⁻¹ := by
    rw [← mul_assoc, ← mul_pow]; simp
  rw [s1] at h1
  rw [s2] at h2
  refine ⟨?_, by rw [h2]; field_simp⟩
  have hN : N ≠ 0 := by
    intro h0; rw [h0, zero_pow (by
      have : 1 ≤ (k + 2) * (k + 1) / 2 := by
        rw [← tri_half]; omega
      omega), zero_mul] at h2
    exact (inv_ne_zero hd) h2.symm
  rw [← tri_half, pow_add] at h2
  have hp : N ^ ((k + 1) * k / 2) ≠ 0 := pow_ne_zero _ hN
  apply mul_left_cancel₀ hp
  rw [h1, ← h2]; ring


theorem norm_l_lt : ‖(l : Ql l)‖ < 1 := by
  have h := (Fact.out : l.Prime)
  rw [← map_natCast (algebraMap ℚ_[l] (Ql l)), PadicAlgCl.norm_extends]
  exact Padic.norm_p_lt_one

theorem exists_quotient_norm_sub_div_le {E' : Cf l} {K M : ℕ} (hM : 0 < M) {r : ℝ} (hr : r ≤ ‖(l : Ql l)‖ ^ M) (c₁ c₂ : Ql l)
    (hc₁ : ‖c₁‖ ≤ 1) (hc₂ : ‖c₂‖ = 1) (y₁ y₂ : Trc E' K) (a₁ : HasRepresentativeNear r y₁ c₁) (a₂ : HasRepresentativeNear r y₂ c₂) :
    ∃ o : OE E', mkT E' K o = y₁ * Ring.inverse y₂ ∧ ‖(o : Ql l) - c₁ / c₂‖ ≤ ‖(l : Ql l)‖ ^ M := by
  obtain ⟨o₁, e₁, h₁⟩ := a₁
  obtain ⟨o₂, e₂, h₂⟩ := a₂
  have hlt : r < 1 := lt_of_le_of_lt hr (pow_lt_one₀ (norm_nonneg _) norm_l_lt hM.ne')
  have hn2 : ‖(o₂ : Ql l)‖ = 1 := by
    have : (o₂ : Ql l) = c₂ + ((o₂ : Ql l) - c₂) := by ring
    rw [this]
    have hs : ‖(o₂ : Ql l) - c₂‖ < ‖c₂‖ := by rw [hc₂]; linarith
    rw [IsUltrametricDist.norm_add_eq_max_of_norm_ne_norm (ne_of_gt hs), hc₂]
    exact max_eq_left (le_of_lt (by linarith))
  have hi := inv_mem_of_norm o₂ hn2
  set o₃ : OE E' := ⟨(o₂ : Ql l)⁻¹, hi⟩
  have h0 : (o₂ : Ql l) ≠ 0 := by intro h; rw [h, norm_zero] at hn2; exact zero_ne_one hn2
  have h23 : o₂ * o₃ = 1 := Subtype.ext (by show (o₂ : Ql l) * (o₂ : Ql l)⁻¹ = 1; exact mul_inv_cancel₀ h0)
  have hu : IsUnit o₂ := IsUnit.of_mul_eq_one _ h23
  have hinv : Ring.inverse y₂ = mkT E' K o₃ := by
    rw [← e₂]
    have hmu : IsUnit (mkT E' K o₂) := hu.map _
    have hm : mkT E' K o₂ * mkT E' K o₃ = 1 := by rw [← map_mul, h23, map_one]
    show Ring.inverse (mkT E' K o₂) = _
    calc Ring.inverse (mkT E' K o₂) = Ring.inverse (mkT E' K o₂) * (mkT E' K o₂ * mkT E' K o₃) := by rw [hm, mul_one]
      _ = _ := Ring.inverse_mul_cancel_left _ _ hmu
  refine ⟨o₁ * o₃, ?_, ?_⟩
  · rw [map_mul, hinv, ← e₁]
  · have hc0 : c₂ ≠ 0 := by intro h; rw [h, norm_zero] at hc₂; exact zero_ne_one hc₂
    have hq : ((o₁ * o₃ : OE E') : Ql l) - c₁ / c₂ = (((o₁ : Ql l) - c₁) * c₂ + c₁ * (c₂ - (o₂ : Ql l))) / ((o₂ : Ql l) * c₂) := by
      show (o₁ : Ql l) * (o₂ : Ql l)⁻¹ - c₁ / c₂ = _
      field_simp
      ring
    rw [hq, norm_div, norm_mul, hn2, hc₂, one_mul, div_one]
    refine le_trans (IsUltrametricDist.norm_add_le_max _ _) (max_le ?_ ?_)
    · rw [norm_mul, hc₂, mul_one]; exact le_trans h₁ hr
    · rw [norm_mul, norm_sub_rev]
      calc ‖c₁‖ * ‖(o₂ : Ql l) - c₂‖ ≤ 1 * r := mul_le_mul hc₁ h₂ (norm_nonneg _) zero_le_one
        _ ≤ _ := by rw [one_mul]; exact hr


theorem gen_inv {m : ℕ} {R : Rep m (Ol l)} {H : Subgroup G} (hR : IsRep H R) {g : G} (hg : g ∈ H) :
    (gen R g⁻¹)⁻¹ = gen R g := by
  have h1 : R 1 = 1 := by
    have := hR.1 1 H.one_mem 1 H.one_mem
    rw [mul_one] at this
    exact (mul_eq_left.1 this.symm)
  have h2 : R g⁻¹ * R g = 1 := by rw [← hR.1 _ (H.inv_mem hg) _ hg, inv_mul_cancel, h1]
  have h3 : gen R g⁻¹ * gen R g = 1 := by
    unfold gen; rw [← map_mul, h2, map_one]
  exact inv_eq_of_mul_eq_one_right h3

theorem norm_det_gen {m : ℕ} (R : Rep m (Ol l)) (g : G) : ‖(gen R g).val.det‖ = 1 := by
  obtain ⟨u, hu⟩ := (Matrix.isUnit_iff_isUnit_det _).1 (Units.isUnit (R g))
  have : (gen R g).val.det = ((u : Ol l) : Ql l) := by
    unfold gen
    have e : (Matrix.GeneralLinearGroup.map (algebraMap (Ol l) (Ql l)) (R g)).val =
        (algebraMap (Ol l) (Ql l)).mapMatrix (R g).val := rfl
    rw [e, ← RingHom.map_det, ← hu]; rfl
  rw [this, norm_unit]

section core
variable {L : Fld} [NumberField L] [IsCMField L] {m : ℕ} {a : ℕ} {δ₀ : ℝ} {D : WeightedShifting.WeightedPointData L l m a δ₀} {q : ℕ}
  {E' : Cf l} {K : ℕ}

theorem apx_tY_succ (V : WeightedShifting.WeightedPointLevelData D q) {r : ℝ} (hE : D.E ≤ E') (x : V.Y.T₁ →+* Trc E' K) {t δ} (hP : WeightedShifting.PP V r hE x t δ)
    {u : Pl L} (hu : u ∉ D.S) (hsp : UnitarySimilitudeShimura.SplitE D.E₀ u) (hc : ¬ l ^ (D.c + 1) ∣ Ideal.absNorm u.asIdeal ^ 2 - 1)
    (hne : ∀ i, u ≠ V.Y.w i) (j : Fin m) :
    HasRepresentativeNear r (x (WeightedShifting.tY V.Y u (j.val + 1))) (D.θ' (⟨u, hu⟩, j)) := by
  obtain ⟨b, hb⟩ := (V.tw.rng (⟨u, hu⟩, j)).2 ⟨hsp, hne⟩
  have h : ∃ a : V.Y.I, (V.Y.inj a).1.1 = u ∧ (V.Y.inj a).2.val + 1 = j.val + 1 := ⟨b, by rw [hb], by rw [hb]⟩
  have ht : WeightedShifting.tY V.Y u (j.val + 1) = X (Sum.inl h.choose) := by
    unfold WeightedShifting.tY; rw [if_neg (Nat.succ_ne_zero _), dif_pos h]
  have hc' : V.Y.inj h.choose = (⟨u, hu⟩, j) :=
    Prod.ext (Subtype.ext h.choose_spec.1) (Fin.ext (by have := h.choose_spec.2; show _ = j.val; omega))
  rw [ht]
  have := hP.near h.choose (Or.inl (by rw [hc']; exact ⟨hsp, hc⟩))
  rwa [hc'] at this


theorem minus_val (A : WeightedShifting.WeightedPointGaloisData D) (V : WeightedShifting.WeightedPointLevelData D q) {r : ℝ} (hE : D.E ≤ E') (x : V.Y.T₁ →+* Trc E' K) {t δ}
    (hP : WeightedShifting.PP V r hE x t δ) {M : ℕ} (hM : 0 < M) (hr : r ≤ ‖(l : Ql l)‖ ^ M) {w : Pl L} (hw : w ∉ D.S)
    (hcw : cP w ∉ D.S) (hsp : UnitarySimilitudeShimura.SplitE D.E₀ w) (hc : ¬ l ^ (D.c + 1) ∣ Ideal.absNorm w.asIdeal ^ 2 - 1)
    (hne : ∀ i, cP w ≠ V.Y.w i) {P : Ideal Zb} {φ : G} (hO : TameTaylorWilesSystems.Ov w P) (hF : IsFrob L P φ) :
    ∃ o : OE E', mkT E' K o = x (WeightedShifting.tY V.Y (cP w) (m - 1)) * Ring.inverse (x (WeightedShifting.tY V.Y (cP w) m)) ∧
      WeightedShifting.Cg l M (o : Ql l) (gen A.R₂ φ⁻¹).val.trace := by
  obtain ⟨k, hk⟩ : ∃ k, k + 2 = m := ⟨m - 2, by have := D.one; omega⟩
  have hsp' : UnitarySimilitudeShimura.SplitE D.E₀ (cP w) := WeightedShifting.ConjugatePlaceNorms.split_conjPlace A.base.1 hsp
  have hN : Ideal.absNorm (cP w).asIdeal = Ideal.absNorm w.asIdeal := WeightedShifting.ConjugatePlaceNorms.absNorm_conjPlace₂ w
  have hc' : ¬ l ^ (D.c + 1) ∣ Ideal.absNorm (cP w).asIdeal ^ 2 - 1 := by rw [hN]; exact hc
  let j₁ : Fin m := ⟨k, by omega⟩
  let j₂ : Fin m := ⟨k + 1, by omega⟩
  have a₁ := apx_tY_succ V hE x hP hcw hsp' hc' hne j₁
  have a₂ := apx_tY_succ V hE x hP hcw hsp' hc' hne j₂
  have e₁ : m - 1 = j₁.val + 1 := by show m - 1 = k + 1; omega
  have e₂ : m = j₂.val + 1 := by show m = k + 1 + 1; omega
  have hO' := WeightedShifting.FrobeniusConjugation.liesOver_complexConj_smul D.hcx hO
  have hF' := WeightedShifting.FrobeniusConjugation.isFrobenius_complexConj_conj D.hcx hF
  have T₁ := D.heckeValue₂ (⟨cP w, hcw⟩, j₁) _ _ hO' hF'
  have T₂ := D.heckeValue₂ (⟨cP w, hcw⟩, j₂) _ _ hO' hF'
  have i₁ : m - (j₁.val + 1) = 1 := by show m - (k + 1) = 1; omega
  have i₂ : m - (j₂.val + 1) = 0 := by show m - (k + 1 + 1) = 0; omega
  simp only [i₁, i₂] at T₁ T₂
  have f₁ : (j₁.val + 1) * (j₁.val + 1 - 1) / 2 = (k + 1) * k / 2 := by simp [j₁]
  have f₂ : (j₂.val + 1) * (j₂.val + 1 - 1) / 2 = (k + 2) * (k + 1) / 2 := by simp [j₂]
  have g₁ : (-1 : Ql l) ^ (j₁.val + 1) = (-1) ^ (k + 1) := rfl
  have g₂ : (-1 : Ql l) ^ (j₂.val + 1) = (-1) ^ (k + 2) := rfl
  rw [f₁, g₁] at T₁
  rw [f₂, g₂] at T₂
  obtain ⟨R1, R2⟩ := ratio k hk _ _ _ _ T₁ T₂
  rw [gen_inv D.rep hF'.1] at R1 R2
  have hl : (l : 𝓞 L) ∉ w.asIdeal := fun h => hw (A.base.2.2.1.2 h)
  have hχ := A.cyc.frob w P φ hl hO hF
  have hsQ : WeightedShifting.sQ A.χ φ⁻¹ = (Ideal.absNorm w.asIdeal : Ql l) := by
    unfold WeightedShifting.sQ; rw [hχ]; simp
  have hd := A.dual φ⁻¹ (Subgroup.inv_mem _ hF.1)
  rw [inv_inv] at hd
  have htr : (gen A.R₂ φ⁻¹).val.trace =
      (Ideal.absNorm w.asIdeal : Ql l) ^ (k + 1) * (gen D.R' (D.cx * φ * D.cx)).val.trace := by
    rw [hd, Matrix.trace_smul, Matrix.trace_transpose, hsQ, smul_eq_mul, show m - 1 = k + 1 by omega]
  rw [hN] at R1 R2
  set c₁ : Ql l := ((D.θ' (⟨cP w, hcw⟩, j₁) : OE D.E) : Ql l)
  set c₂ : Ql l := ((D.θ' (⟨cP w, hcw⟩, j₂) : OE D.E) : Ql l)
  have hNn : ‖(Ideal.absNorm w.asIdeal : Ql l)‖ ≤ 1 := by
    simpa using norm_coe_integers_le_one₈ ((Ideal.absNorm w.asIdeal : ℕ) : Ol l)
  have hc₂ : ‖c₂‖ = 1 := by
    have h1 := congrArg norm R2
    rw [norm_mul, norm_mul, norm_pow, norm_det_gen, mul_one, norm_one] at h1
    have hle : ‖c₂‖ ≤ 1 := norm_le_of_mem _
    have hp : ‖(Ideal.absNorm w.asIdeal : Ql l)‖ ^ ((k + 2) * (k + 1) / 2) ≤ 1 := pow_le_one₀ (norm_nonneg _) hNn
    nlinarith [norm_nonneg c₂, pow_nonneg (norm_nonneg (Ideal.absNorm w.asIdeal : Ql l)) ((k + 2) * (k + 1) / 2)]
  have hc0 : c₂ ≠ 0 := by intro h; rw [h, norm_zero] at hc₂; exact zero_ne_one hc₂
  obtain ⟨o, ho, hcg⟩ := exists_quotient_norm_sub_div_le hM hr c₁ c₂ (norm_le_of_mem _) hc₂ _ _ a₁ a₂
  have hx1 : WeightedShifting.tY V.Y (cP w) (m - 1) = WeightedShifting.tY V.Y (cP w) (j₁.val + 1) := by rw [← e₁]
  have hx2 : WeightedShifting.tY V.Y (cP w) m = WeightedShifting.tY V.Y (cP w) (j₂.val + 1) := by rw [← e₂]
  refine ⟨o, by rw [hx1, hx2, ho], ?_⟩
  have hq : c₁ / c₂ = (gen A.R₂ φ⁻¹).val.trace := by
    rw [htr, R1]; field_simp
  unfold WeightedShifting.Cg
  rw [← hq]; exact hcg


theorem evaluation_at_point (V : WeightedShifting.WeightedPointLevelData D q) (S₁ : Finset (Pl L)) (x : V.Y.T₁ →+* Trc E' K) {u : Pl L} (hu : u ∉ S₁)
    (hne : cP u ≠ u) :
    WeightedShifting.xv (WeightedShifting.yP V S₁ x) u false 1 = x (WeightedShifting.tY V.Y u (m - 1)) * Ring.inverse (x (WeightedShifting.tY V.Y u m)) := by
  have hm := D.one
  unfold WeightedShifting.xv
  rw [if_neg one_ne_zero, dif_pos ⟨hu, hne, by omega⟩]
  simp [WeightedShifting.yP, WeightedShifting.extendHeckePoint]

theorem apply_eq_mkT_mul_tY_mul_inverse (A : WeightedShifting.WeightedPointGaloisData D) (V : WeightedShifting.WeightedPointLevelData D q) {r : ℝ} (hE : D.E ≤ E') (x : V.Y.T₁ →+* Trc E' K) {t δ}
    (hP : WeightedShifting.PP V r hE x t δ) {u : Pl L} (hu : u ∉ V.S2) (hne : cP u ≠ u) :
    WeightedShifting.xv (WeightedShifting.twistedSphericalHeckePoint A V x) u false 1 = mkT E' K (incO hE ((A.cE u ^ (-1 : ℤ) : (OE D.E)ˣ) : OE D.E)) *
      (x (WeightedShifting.tY V.Y u (m - 1)) * Ring.inverse (x (WeightedShifting.tY V.Y u m))) := by
  have hm := D.one
  unfold WeightedShifting.xv
  rw [if_neg one_ne_zero, dif_pos ⟨hu, hne, by omega⟩]
  simp [WeightedShifting.twistedSphericalHeckePoint, WeightedShifting.twistedTaylorWilesHeckePoint, WeightedShifting.twE, WeightedShifting.extendHeckePoint, hP.lin]

end core

end IntegralUnitNorm
end UnitaryCusps
end
end
section
open NumberField MvPolynomial
open AdelicSymplecticBasics (Pl Fv)
open UnitaryLift (cP)
open CharactersWithLocalConditions WeilDeligneTheory
open AutomorphyLiftingStatement hiding Pl
open LocalLiftingRing (Cf OE)
open FramedDeformation (Trc HasRepresentativeNear TaylorWilesPrimes)
open NormFunctor (LvJ IxS TwOf placesOverSplitPrimes heckeComparisonPlaces₂ IsHyperspecialOutsideLevel AdmissibleFieldData IsHeckeEigenvalueOfRep TorsionRepOfLevel mkT incO elementarySymmetricValue Cmn)
set_option linter.unusedVariables false
open scoped Classical
noncomputable section
namespace UnitaryCusps
namespace IntegralUnitNorm
variable {l : ℕ} [Fact l.Prime]

theorem coe_inv_units_coeffIntegers {E : Cf l} (u : (OE E)ˣ) : (((u⁻¹ : (OE E)ˣ) : OE E) : Ql l) = ((u : OE E) : Ql l)⁻¹ := by
  symm; apply inv_eq_of_mul_eq_one_right
  have := congrArg (fun z : OE E => (z : Ql l)) (Units.mul_inv u)
  exact this

theorem coe_inv_units_padicClosureIntegers (u : (Ol l)ˣ) : (((u⁻¹ : (Ol l)ˣ) : Ol l) : Ql l) = ((u : Ol l) : Ql l)⁻¹ := by
  symm; apply inv_eq_of_mul_eq_one_right
  have := congrArg (fun z : Ol l => (z : Ql l)) (Units.mul_inv u)
  exact this

end IntegralUnitNorm
end UnitaryCusps

namespace WeightedShifting
namespace SignedVariableStatements
open UnitaryCusps.IntegralUnitNorm

theorem minusY_holds : MinusY := by
  intro L _ _ l m _ a δ₀ D A q V M r E' hE K x t δ hM hMK hr hP S₁ hS hO w hw P φ hOv hF
  obtain ⟨hwS, hne', hsp, hc⟩ := hw
  have hDS : D.S ⊆ S₁ := fun v hv => hS (by simp [WeightedShifting.addTaylorWilesPlaces, hv])
  have hwi : ∀ i, V.Y.w i ∈ S₁ := fun i => hS (by simp [WeightedShifting.addTaylorWilesPlaces])
  have hcw1 : cP w ∉ S₁ := fun h => hwS (by have := (hO.1 _ h).2; rwa [WeightedShifting.ConjugatePlaceNorms.conjPlace_conjPlace₄] at this)
  have hcw : cP w ∉ D.S := fun h => hcw1 (hDS h)
  have hne : ∀ i, cP w ≠ V.Y.w i := fun i h => hcw1 (h ▸ hwi i)
  have hcc : cP (cP w) ≠ cP w := by rw [WeightedShifting.ConjugatePlaceNorms.conjPlace_conjPlace₄]; exact hne'.symm
  simp only [Bool.false_eq_true, if_false]
  rw [evaluation_at_point V S₁ x hcw1 hcc]
  exact minus_val A V hE x hP hM hr (fun h => hwS (hDS h)) hcw hsp hc hne hOv hF

theorem minusZ_holds : MinusZ := by
  intro L _ _ l m _ a δ₀ D A q V M r E' hE K x t δ hM hMK hr hP w hw P φ hOv hF
  obtain ⟨hwS, hne', hsp, hc⟩ := hw
  have hq := D.hq₂
  have hS₂ : D.S₂ ⊆ V.S2 := fun v hv => by simp [WeightedShifting.WeightedPointLevelData.S2, WeightedShifting.addTaylorWilesPlaces, hv]
  have hDS : D.S ⊆ V.S2 := fun v hv => hS₂ (by rw [hq.2.2.2]; simp [hv])
  have hq2 : D.q₂ ∈ V.S2 := hS₂ (by rw [hq.2.2.2]; simp)
  have hwi : ∀ i, V.Y.w i ∈ V.S2 := fun i => by simp [WeightedShifting.WeightedPointLevelData.S2, WeightedShifting.addTaylorWilesPlaces]
  have hst : ∀ v ∈ V.S2, cP v ∈ V.S2 := by
    intro v hv
    simp only [WeightedShifting.WeightedPointLevelData.S2, WeightedShifting.addTaylorWilesPlaces, Finset.mem_union, Finset.mem_image, Finset.mem_univ, true_and] at hv ⊢
    rcases hv with (h | ⟨i, rfl⟩) | ⟨i, rfl⟩
    · left; left; exact (A.base.2.2.2.1 v h).2
    · right; exact ⟨i, rfl⟩
    · left; right; exact ⟨i, (WeightedShifting.ConjugatePlaceNorms.conjPlace_conjPlace₄ _).symm⟩
  have hcw1 : cP w ∉ V.S2 := fun h => hwS (by have := hst _ h; rwa [WeightedShifting.ConjugatePlaceNorms.conjPlace_conjPlace₄] at this)
  have hcw : cP w ∉ D.S := fun h => hcw1 (hDS h)
  have hne : ∀ i, cP w ≠ V.Y.w i := fun i h => hcw1 (h ▸ hwi i)
  have hcc : cP (cP w) ≠ cP w := by rw [WeightedShifting.ConjugatePlaceNorms.conjPlace_conjPlace₄]; exact hne'.symm
  have hcq : cP w ≠ D.q₂ := fun h => hcw1 (h ▸ hq2)
  simp only [Bool.false_eq_true, if_false]
  rw [apply_eq_mkT_mul_tY_mul_inverse A V hE x hP hcw1 hcc]
  obtain ⟨o, ho, hcg⟩ := minus_val A V hE x hP hM hr (fun h => hwS (hDS h)) hcw hsp hc hne hOv hF
  refine ⟨incO hE ((A.cE (cP w) ^ (-1 : ℤ) : (OE D.E)ˣ) : OE D.E) * o, by rw [map_mul, ho], ?_⟩
  have hO' := WeightedShifting.FrobeniusConjugation.liesOver_complexConj_smul D.hcx hOv
  have hF' := WeightedShifting.FrobeniusConjugation.isFrobenius_complexConj_conj D.hcx hF
  have hcv := D.cvθ (cP w) _ _ hcq hO' hF'
  have hcx : D.cx⁻¹ = D.cx := inv_eq_of_mul_eq_one_right A.conj.1
  have hψ : (D.cx * φ * D.cx)⁻¹ = D.cx * φ⁻¹ * D.cx := by
    rw [mul_inv_rev, mul_inv_rev, hcx, mul_assoc]
  rw [hψ] at hcv
  have hE1 := A.hcE (cP w)
  rw [hcv] at hE1
  have hu : (((incO hE ((A.cE (cP w) ^ (-1 : ℤ) : (OE D.E)ˣ) : OE D.E)) : OE E') : Ql l) =
      ((((D.θ (D.cx * φ⁻¹ * D.cx))⁻¹ : (Ol l)ˣ) : Ol l) : Ql l) := by
    rw [zpow_neg_one, coe_inv_units_padicClosureIntegers, ← hE1]
    show (((A.cE (cP w))⁻¹ : (OE D.E)ˣ) : OE D.E) = (((A.cE (cP w) : OE D.E) : Ql l))⁻¹
    exact coe_inv_units_coeffIntegers _
  have ht := A.tw2 φ⁻¹ (Subgroup.inv_mem _ hF.1)
  unfold WeightedShifting.Cg at hcg ⊢
  rw [ht, Matrix.trace_smul, smul_eq_mul]
  show ‖(((incO hE ((A.cE (cP w) ^ (-1 : ℤ) : (OE D.E)ˣ) : OE D.E)) : OE E') : Ql l) * (o : Ql l) - _‖ ≤ _
  rw [hu, ← mul_sub, norm_mul, norm_unit, one_mul]
  exact hcg

end SignedVariableStatements
end WeightedShifting
end
end
