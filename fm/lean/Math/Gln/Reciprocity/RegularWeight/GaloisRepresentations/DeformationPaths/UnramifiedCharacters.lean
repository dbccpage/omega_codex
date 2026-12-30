import Gln.Functoriality.SmallRank.GaloisRepresentations.LocalLiftingRings.UnramifiedQuotient
import Gln.Functoriality.SmallRank.GaloisRepresentations.LocalLiftingRings.UniversalProperty
import Gln.Functoriality.SmallRank.GaloisRepresentations.LocalLiftingRings.Statement
import Gln.Reciprocity.RegularWeight.Algebra.LiftingAlgebra.Defs
import Gln.Functoriality.SmallRank.Algebra.PatchingAlgebra.SupportAndPoints
import Gln.Functoriality.SmallRank.Algebra.PatchingAlgebra.Defs
section

open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing LocalLiftingRing.B

namespace FramedDeformation.UnramifiedCharacterFamily
variable {l : ℕ} [Fact l.Prime] {k : Fld} {P : Ideal Zb}

lemma xi_fam (hk : FiniteDimensional ℚ k) (hP : P.IsMaximal) {φ : G} (hφ : IsFrob k P φ) :
    ∃ (d : ℕ → G → ℕ) (F : ℕ → Fld), (∀ K, FiniteDimensional ℚ (F K)) ∧
      (∀ K, ∀ s ∈ Ine P ⊓ Gal k, ∀ a : ℕ, ∀ u ∈ loc k P, u ∈ Gal (F K) →
        d K (s * φ ^ a * u) ≡ a [MOD l ^ K]) ∧
      (∀ K, ∀ g ∈ loc k P, ∀ h ∈ loc k P, d K (g * h) ≡ d K g + d K h [MOD l ^ K]) := by
  have D0 : ∀ K, 0 < l ^ K := fun K => pow_pos (Fact.out : l.Prime).pos K
  choose ξ x1 x2 x3 x4 using fun K => (unr k P φ hk hP hφ).2 (l ^ K) (D0 K)
  choose F f1 f2 using x2
  have hf := frob_loc hk hP hφ
  refine ⟨fun K g => (ξ K g).toAdd.val, F, f1, fun K s hs a u hu hK => ?_, fun K g hg h hh => ?_⟩
  · have : NeZero (l ^ K) := ⟨(D0 K).ne'⟩
    have e : (ξ K (s * φ ^ a * u)).toAdd = (a : ZMod (l ^ K)) := by
      rw [x1 K _ (mul_mem (mem_loc_of_mem_inertia hs) (pow_mem hf a)) _ hu, x1 K _ (mem_loc_of_mem_inertia hs) _ (pow_mem hf a),
        x4 K s hs, f2 K u hu hK, (x1 K).pow hf, x3]
      simp
    rw [← ZMod.natCast_eq_natCast_iff, ZMod.natCast_zmod_val, e]
  · have : NeZero (l ^ K) := ⟨(D0 K).ne'⟩
    rw [← ZMod.natCast_eq_natCast_iff, Nat.cast_add, ZMod.natCast_zmod_val, ZMod.natCast_zmod_val,
      ZMod.natCast_zmod_val, x1 K g hg h hh, toAdd_mul]

omit [Fact l.Prime] in
lemma compat (hk : FiniteDimensional ℚ k) (hP : P.IsMaximal) {φ : G} (hφ : IsFrob k P φ)
    (d : ℕ → G → ℕ) (F : ℕ → Fld) (f1 : ∀ K, FiniteDimensional ℚ (F K))
    (hd : ∀ K, ∀ s ∈ Ine P ⊓ Gal k, ∀ a : ℕ, ∀ u ∈ loc k P, u ∈ Gal (F K) →
        d K (s * φ ^ a * u) ≡ a [MOD l ^ K])
    {K K' : ℕ} (hKK : K ≤ K') {g : G} (hg : g ∈ loc k P) : d K g ≡ d K' g [MOD l ^ K] := by
  obtain ⟨a, s, u, h1, h2, h3, rfl⟩ :=
    exists_eq_inertia_mul_pow_mul hk hP hφ _ (IntermediateField.finiteDimensional_sup (F K) (F K')) g hg
  exact (hd K s h1 a u h2 (Gal_sup_le_left h3)).trans
    ((hd K' s h1 a u h2 (Gal_sup_le_right h3)).of_dvd (pow_dvd_pow l hKK)).symm

end FramedDeformation.UnramifiedCharacterFamily
end
section

open CharactersWithLocalConditions AutomorphyLiftingStatement IsLocalRing MvPowerSeries LocalLiftingRing LocalLiftingRing.A

noncomputable section
namespace FramedDeformation.PowerSeriesDomainLift

variable {l : ℕ} [Fact l.Prime] {E : Cf l}

theorem lift (fd : FiniteDimensional ℚ_[l] E) (σ : Type) [Finite σ] (A : CompleteNoetherianLocalAlgebra E) (a : σ → A.R)
    (ha : ∀ i, a i ∈ maximalIdeal A.R) :
    ∃ f : (mvPowerSeriesCompleteLocal fd σ).R →ₐ[OE E] A.R, ∀ i, f (X i) = a i := by
  have := A.complete
  have hle : ∀ N, MvPolynomial.idealOfVars σ (OE E) ^ N ≤
      (maximalIdeal A.R ^ N).comap (MvPolynomial.aeval (R := OE E) a) := fun N =>
    le_trans (Ideal.pow_right_mono
      (Ideal.span_le.2 (Set.range_subset_iff.2 fun i => by simpa using ha i)) N)
      (Ideal.le_comap_pow _ N)
  let F : ∀ N, MvPowerSeries σ (OE E) →ₐ[OE E] A.R ⧸ maximalIdeal A.R ^ N := fun N =>
    (Ideal.quotientMapₐ _ _ (hle N)).comp ((truncTotalAlgHom σ (OE E) N).restrictScalars _)
  have hF : ∀ {m N : ℕ} (h : m ≤ N),
      (Ideal.Quotient.factorₐ (OE E) (Ideal.pow_le_pow_right h)).comp (F N) = F m :=
    fun {m N} h => AlgHom.ext fun p => Ideal.Quotient.eq.2 (by
      have := hle m (truncTotal_sub_truncTotal_mem_pow_idealOfVars h le_rfl p)
      simpa using this)
  refine ⟨IsAdicComplete.liftAlgHom _ F hF, fun i => haus_eq (I := maximalIdeal A.R) fun N => ?_⟩
  refine Ideal.Quotient.eq.1 ((IsAdicComplete.mk_liftAlgHom _ F hF N (X i)).trans ?_)
  have := (truncTotalAlgHom σ (OE E) N).commutes (MvPolynomial.X i)
  rw [alg_eq, MvPolynomial.coe_X] at this
  change Ideal.quotientMapₐ _ _ (hle N) (truncTotalAlgHom σ (OE E) N (X i)) = _
  rw [this]
  exact congrArg (Ideal.Quotient.mk _) (MvPolynomial.aeval_X a i)

theorem lift_pt (fd : FiniteDimensional ℚ_[l] E) (a : OE E) (ha : ‖(a : Ql l)‖ < 1) :
    ∃ f : (mvPowerSeriesCompleteLocal fd Unit).R →ₐ[OE E] OE E, f (X ()) = a :=
  (lift fd Unit (integersCompleteLocal E fd) (fun _ => a) fun _ => (integersCompleteLocal E fd).lam a ha).imp fun _ h => h ()

theorem psDom (fd : FiniteDimensional ℚ_[l] E) : IsDomain (mvPowerSeriesCompleteLocal fd Unit).R :=
  inferInstanceAs (IsDomain (MvPowerSeries Unit (OE E)))

end FramedDeformation.PowerSeriesDomainLift
end
end
section

open scoped Matrix
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing Polynomial

noncomputable section
namespace FramedDeformation.PolynomialMatrixLift

variable {l : ℕ} [Fact l.Prime] {E : Cf l} {m : ℕ}

lemma lift_poly (e : ℕ) (p : (Ql l)[X]) (h : ∀ n, (l : Ql l) ^ e * p.coeff n ∈ OE E) :
    ∃ q : (OE E)[X], q.map (algebraMap (OE E) (Ql l)) = C ((l : Ql l) ^ e) * p := by
  have : C ((l : Ql l) ^ e) * p ∈ lifts (algebraMap (OE E) (Ql l)) :=
    (lifts_iff_coeff_lifts _).2 fun n => ⟨⟨_, h n⟩, by rw [coeff_C_mul]; rfl⟩
  exact (mem_lifts _).1 this

lemma lift_mat (e : ℕ) (u : Matrix (Fin m) (Fin m) (Ql l)[X])
    (h : ∀ i j n, (l : Ql l) ^ e * (u i j).coeff n ∈ OE E) :
    ∃ q : Matrix (Fin m) (Fin m) (OE E)[X], ∀ i j,
      (q i j).map (algebraMap (OE E) (Ql l)) = C ((l : Ql l) ^ e) * u i j := by
  choose q hq using fun i j => lift_poly e (u i j) (h i j)
  exact ⟨q, hq⟩

variable {B : Type} [CommRing B] [Algebra (OE E) B]

def ev (t : B) (q : Matrix (Fin m) (Fin m) (OE E)[X]) : Matrix (Fin m) (Fin m) B :=
  (aeval t : (OE E)[X] →ₐ[OE E] B).toRingHom.mapMatrix q

lemma ev_mul (t : B) (q r : Matrix (Fin m) (Fin m) (OE E)[X]) : ev t (q * r) = ev t q * ev t r :=
  map_mul _ q r

lemma map_ev (t : B) (f : B →ₐ[OE E] Ql l) (e : ℕ) (u : Matrix (Fin m) (Fin m) (Ql l)[X])
    (q : Matrix (Fin m) (Fin m) (OE E)[X])
    (hq : ∀ i j, (q i j).map (algebraMap (OE E) (Ql l)) = C ((l : Ql l) ^ e) * u i j) :
    (ev t q).map f = (l : Ql l) ^ e • u.map (eval (f t)) := by
  ext i j
  simp only [ev, Matrix.map_apply, RingHom.mapMatrix_apply, AlgHom.toRingHom_eq_coe,
    AlgHom.coe_toRingHom, Matrix.smul_apply, smul_eq_mul]
  rw [← aeval_algHom_apply, aeval_def, ← eval_map, hq i j, eval_mul, eval_C]

lemma lift_mul (e : ℕ) (u v : Matrix (Fin m) (Fin m) (Ql l)[X]) (huv : u * v = 1)
    (q r : Matrix (Fin m) (Fin m) (OE E)[X])
    (hq : ∀ i j, (q i j).map (algebraMap (OE E) (Ql l)) = C ((l : Ql l) ^ e) * u i j)
    (hr : ∀ i j, (r i j).map (algebraMap (OE E) (Ql l)) = C ((l : Ql l) ^ e) * v i j) :
    q * r = ((l : (OE E)[X]) ^ (2 * e)) • 1 := by
  have inj : Function.Injective ((mapRingHom (algebraMap (OE E) (Ql l))).mapMatrix :
      Matrix (Fin m) (Fin m) (OE E)[X] → Matrix (Fin m) (Fin m) (Ql l)[X]) := by
    intro a b h
    ext i j : 1
    exact map_injective _ Subtype.val_injective (congrFun (congrFun h i) j)
  apply inj
  have e1 : (mapRingHom (algebraMap (OE E) (Ql l))).mapMatrix q = C ((l : Ql l) ^ e) • u := by
    ext i j : 1; simp [hq i j, smul_eq_C_mul]
  have e2 : (mapRingHom (algebraMap (OE E) (Ql l))).mapMatrix r = C ((l : Ql l) ^ e) • v := by
    ext i j : 1; simp [hr i j, smul_eq_C_mul]
  rw [map_mul, e1, e2, Matrix.smul_mul, Matrix.mul_smul, huv, smul_smul]
  ext i j : 1
  by_cases hij : i = j <;> simp [Matrix.one_apply, hij, pow_mul, ← C_mul, sq, mul_pow]

end FramedDeformation.PolynomialMatrixLift
end
end
section

open scoped Matrix Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing

noncomputable section
namespace FramedDeformation.DilatedDifferenceMatrices

variable {l : ℕ} [Fact l.Prime] {E : Cf l} {m : ℕ}

def DilatedRepDifference (e : ℕ) (σ : Rep m (Ol l)) (g : G) : Matrix (Fin m) (Fin m) (Ql l) :=
  ((l : Ql l) ^ (2 * e))⁻¹ • ((gen σ g).val - 1)

lemma gen_sub (σ : Rep m (Ol l)) (g : G) (i j : Fin m) :
    ((gen σ g).val - 1) i j = ((((σ g).val - 1) i j : Ol l) : Ql l) := by
  by_cases h : i = j <;> simp [gen, Matrix.one_apply, h]

lemma exists_dilatedRepDifference_eq_pow_mul (e c : ℕ) (σ : Rep m (Ol l)) (g : G) (hE : ∀ i j, (((σ g).val i j : Ol l) : Ql l) ∈ E)
    (hm : ∀ i j, ((σ g).val - 1) i j ∈ Ideal.span {(l : Ol l) ^ (2 * e + c)}) (i j : Fin m) :
    ∃ w : OE E, DilatedRepDifference e σ g i j = (l : Ql l) ^ c * (w : Ql l) := by
  obtain ⟨a, ha⟩ := Ideal.mem_span_singleton'.1 (hm i j)
  have hl : (l : Ql l) ≠ 0 := l_ne
  have ea : DilatedRepDifference e σ g i j = (l : Ql l) ^ c * (a : Ql l) := by
    simp only [DilatedRepDifference, Matrix.smul_apply, smul_eq_mul, gen_sub, ← ha]
    push_cast
    field_simp
    ring
  have aE : (a : Ql l) ∈ E := by
    have h1 : ((((σ g).val - 1) i j : Ol l) : Ql l) ∈ E := by
      rw [← gen_sub]
      by_cases h : i = j
      · simp only [Matrix.sub_apply, Matrix.one_apply, h, if_true]
        exact sub_mem (by simpa [gen] using hE j j) (one_mem E)
      · simp only [Matrix.sub_apply, Matrix.one_apply, h, if_false, sub_zero]
        simpa [gen] using hE i j
    have h2 : (a : Ql l) = ((((σ g).val - 1) i j : Ol l) : Ql l) / (l : Ql l) ^ (2 * e + c) := by
      rw [← ha]; push_cast; field_simp
    rw [h2]; exact div_mem h1 (pow_mem (natCast_mem E l) _)
  exact ⟨⟨a, mem_coefficientRing_iff.2 ⟨aE, mem_padicClosureIntegers_iff_norm_le_one₂.1 a.2⟩⟩, ea⟩

structure Hyp (e c : ℕ) (H : Subgroup G) (σ : Rep m (Ol l)) (E : Cf l) : Prop where
  hom : IsHom H σ
  val : ∀ g ∈ H, ∀ i j, (((σ g).val i j : Ol l) : Ql l) ∈ E
  md : ∀ g ∈ H, ∀ i j, ((σ g).val - 1) i j ∈ Ideal.span {(l : Ol l) ^ (2 * e + c)}

def DilatedDifference (e c : ℕ) (H : Subgroup G) (σ : Rep m (Ol l)) (E : Cf l) (g : G) : Matrix (Fin m) (Fin m) (OE E) :=
  fun i j => if h : Hyp e c H σ E ∧ g ∈ H then
    (l : OE E) ^ c * Classical.choose (exists_dilatedRepDifference_eq_pow_mul e c σ g (h.1.val g h.2) (h.1.md g h.2) i j) else 0

variable {e c : ℕ} {H : Subgroup G} {σ : Rep m (Ol l)}

lemma coe_integralDilatedDifference (hy : Hyp e c H σ E) {g : G} (hg : g ∈ H) (i j : Fin m) :
    ((DilatedDifference e c H σ E g i j : OE E) : Ql l) = DilatedRepDifference e σ g i j := by
  simp only [DilatedDifference, dif_pos (And.intro hy hg)]
  have hs := Classical.choose_spec (exists_dilatedRepDifference_eq_pow_mul e c σ g (hy.val g hg) (hy.md g hg) i j)
  push_cast
  exact hs.symm

lemma integralDilatedDifference_mem_span_pow (hy : Hyp e c H σ E) (g : G) (i j : Fin m) :
    DilatedDifference e c H σ E g i j ∈ Ideal.span {(l : OE E) ^ c} := by
  by_cases h : Hyp e c H σ E ∧ g ∈ H
  · simp only [DilatedDifference, dif_pos h]; exact Ideal.mul_mem_right _ _ (Ideal.mem_span_singleton_self _)
  · simp only [DilatedDifference, dif_neg h]; exact zero_mem _

lemma gen_eq (g : G) : (gen σ g).val = 1 + ((l : Ql l) ^ (2 * e)) • DilatedRepDifference e σ g := by
  simp [DilatedRepDifference, smul_smul, mul_inv_cancel₀ (pow_ne_zero _ (l_ne (l := l)))]

lemma inj_coe : Function.Injective ((OE E).subtype.mapMatrix :
    Matrix (Fin m) (Fin m) (OE E) → Matrix (Fin m) (Fin m) (Ql l)) := fun a b h =>
  Matrix.ext fun i j => Subtype.ext (congrFun (congrFun h i) j)

lemma mapMatrix_integralDilatedDifference (hy : Hyp e c H σ E) {g : G} (hg : g ∈ H) :
    (OE E).subtype.mapMatrix (DilatedDifference e c H σ E g) = DilatedRepDifference e σ g := by
  ext i j; exact coe_integralDilatedDifference hy hg i j

lemma integralDilatedDifference_mul (hy : Hyp e c H σ E) {g h : G} (hg : g ∈ H) (hh : h ∈ H) :
    DilatedDifference e c H σ E (g * h) = DilatedDifference e c H σ E g + DilatedDifference e c H σ E h +
      ((l : OE E) ^ (2 * e)) • (DilatedDifference e c H σ E g * DilatedDifference e c H σ E h) := by
  apply inj_coe
  have hs : ∀ (r : OE E) (M : Matrix (Fin m) (Fin m) (OE E)),
      (OE E).subtype.mapMatrix (r • M) = (r : Ql l) • (OE E).subtype.mapMatrix M := fun r M => by
    ext; simp
  rw [map_add, map_add, hs, map_mul, mapMatrix_integralDilatedDifference hy (H.mul_mem hg hh), mapMatrix_integralDilatedDifference hy hg, mapMatrix_integralDilatedDifference hy hh]
  have key := congrArg Units.val (congrArg (fun x => Matrix.GeneralLinearGroup.map
    (algebraMap (Ol l) (Ql l)) x) (hy.hom g hg h hh))
  have e1 : (gen σ (g * h)).val = (gen σ g).val * (gen σ h).val := by
    simpa [gen] using key
  rw [gen_eq (e := e) (σ := σ) (g * h), gen_eq (e := e) (σ := σ) g,
    gen_eq (e := e) (σ := σ) h] at e1
  have hL : ((l : Ql l) ^ (2 * e)) ≠ 0 := pow_ne_zero _ l_ne
  have e3 := eq_sub_of_add_eq' e1
  push_cast
  apply smul_right_injective _ hL
  simp only
  rw [e3]
  simp only [Matrix.add_mul, Matrix.mul_add, Matrix.one_mul, Matrix.mul_one, Matrix.smul_mul,
    Matrix.mul_smul, smul_add, smul_smul]
  abel

end FramedDeformation.DilatedDifferenceMatrices
end
end
section

open scoped Matrix Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing FramedDeformation.DilatedDifferenceMatrices

noncomputable section
namespace FramedDeformation.ConjugatedFamilyRepresentation

variable {l : ℕ} [Fact l.Prime] {E : Cf l} {m : ℕ} {e c : ℕ} {H : Subgroup G} {σ : Rep m (Ol l)}
variable {B : Type} [CommRing B] [Algebra (OE E) B]

def DilatedDifferenceInAlgebra (e c : ℕ) (H : Subgroup G) (σ : Rep m (Ol l)) (E : Cf l) (B : Type) [CommRing B] [Algebra (OE E) B]
    (g : G) : Matrix (Fin m) (Fin m) B := (algebraMap (OE E) B).mapMatrix (DilatedDifference e c H σ E g)

def OneAddDilatedDifference (e c : ℕ) (H : Subgroup G) (σ : Rep m (Ol l)) (E : Cf l) {B : Type} [CommRing B] [Algebra (OE E) B]
    (U V : Matrix (Fin m) (Fin m) B)
    (g : G) : Matrix (Fin m) (Fin m) B := 1 + U * DilatedDifferenceInAlgebra e c H σ E B g * V

lemma ab_mul (hy : Hyp e c H σ E) {g h : G} (hg : g ∈ H) (hh : h ∈ H) :
    DilatedDifferenceInAlgebra e c H σ E B (g * h) = DilatedDifferenceInAlgebra e c H σ E B g + DilatedDifferenceInAlgebra e c H σ E B h +
      ((l : B) ^ (2 * e)) • (DilatedDifferenceInAlgebra e c H σ E B g * DilatedDifferenceInAlgebra e c H σ E B h) := by
  have hs : ∀ (r : OE E) (M : Matrix (Fin m) (Fin m) (OE E)),
      (algebraMap (OE E) B).mapMatrix (r • M) = algebraMap (OE E) B r • (algebraMap (OE E) B).mapMatrix M :=
    fun r M => by ext; simp
  simp only [DilatedDifferenceInAlgebra, integralDilatedDifference_mul hy hg hh, map_add, hs, map_mul, map_pow, map_natCast]

lemma oneAddDilatedDifference_mul (hy : Hyp e c H σ E) (U V : Matrix (Fin m) (Fin m) B)
    (hVU : V * U = ((l : B) ^ (2 * e)) • 1) {g h : G} (hg : g ∈ H) (hh : h ∈ H) :
    OneAddDilatedDifference e c H σ E U V (g * h) = OneAddDilatedDifference e c H σ E U V g * OneAddDilatedDifference e c H σ E U V h := by
  have k1 : ∀ A A' : Matrix (Fin m) (Fin m) B,
      U * A * V * (U * A' * V) = ((l : B) ^ (2 * e)) • (U * (A * A') * V) := fun A A' => by
    rw [show U * A * V * (U * A' * V) = U * A * (V * U) * A' * V by simp only [Matrix.mul_assoc], hVU]
    simp only [Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one, Matrix.mul_assoc]
  simp only [OneAddDilatedDifference, ab_mul hy hg hh, Matrix.add_mul, Matrix.mul_add, Matrix.one_mul, Matrix.mul_one, k1,
    Matrix.mul_smul, Matrix.smul_mul]
  abel

lemma integralDilatedDifference_one (hy : Hyp e c H σ E) : DilatedDifference e c H σ E 1 = 0 := by
  have h1 : σ 1 = 1 := by
    have := hy.hom 1 H.one_mem 1 H.one_mem
    rw [one_mul] at this
    exact (mul_eq_left.1 this.symm)
  apply inj_coe
  rw [mapMatrix_integralDilatedDifference hy H.one_mem, map_zero]
  simp [DilatedRepDifference, gen, h1]

lemma dilatedFamily_one (hy : Hyp e c H σ E) (U V : Matrix (Fin m) (Fin m) B) : OneAddDilatedDifference e c H σ E U V 1 = 1 := by
  simp [OneAddDilatedDifference, DilatedDifferenceInAlgebra, integralDilatedDifference_one hy]

lemma dilatedFamily_map (hy : Hyp e c H σ E) (U V : Matrix (Fin m) (Fin m) B) (f : B →ₐ[OE E] Ql l)
    {g : G} (hg : g ∈ H) :
    (OneAddDilatedDifference e c H σ E U V g).map f = 1 + U.map f * DilatedRepDifference e σ g * V.map f := by
  have hA : (DilatedDifferenceInAlgebra e c H σ E B g).map f = DilatedRepDifference e σ g := by
    ext i j
    simp only [DilatedDifferenceInAlgebra, Matrix.map_apply, RingHom.mapMatrix_apply, AlgHom.commutes]
    exact coe_integralDilatedDifference hy hg i j
  rw [← hA]
  show (f : B →+* Ql l).mapMatrix (1 + U * DilatedDifferenceInAlgebra e c H σ E B g * V) = _
  rw [map_add, map_one, map_mul, map_mul]
  rfl

end FramedDeformation.ConjugatedFamilyRepresentation
end
end
section

open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing PolarisedDeformation IsLocalRing

noncomputable section
namespace FramedDeformation.GlobalPatchedRing
def DilInj : Prop := ∀ (l : ℕ) [Fact l.Prime] (E : Cf l) (ϖ : OE E) (A : CompleteNoetherianLocalAlgebra E) (z : OPt A)
  (D M : ℕ), FiniteDimensional ℚ_[l] E → Unif ϖ → IsDomain A.R → (D + 1 : ℕ) ≤ quotientKrullDim A ⊥ →
  ∃ (B : CompleteNoetherianLocalAlgebra E) (ι : A.R →ₐ[OE E] B.R) (z' : OPt B), IsDomain B.R ∧ z'.comp ι = z ∧ Function.Injective ι ∧
    (D + 1 : ℕ) ≤ quotientKrullDim B ⊥ ∧ (∀ a, z a = 0 → ι a ∈ spanAlgebraMapPow ϖ M B.R) ∧
    ∀ P : Ideal B.R, P.IsPrime → P ≤ RingHom.ker z' → (RingHom.ker z).map ι ≤ P → P = RingHom.ker z'

theorem dilInj_of (hD : T.Dilate) (hF : T.FibDim) : DilInj := by
  intro l _ E ϖ A z D M fd hϖ hA hd
  have inj : Function.Injective (Algebra.ofId (OE E) (Ql l)) := Subtype.val_injective
  have ker : ∀ {C : CompleteNoetherianLocalAlgebra E} (y : OPt C), RingHom.ker y.pt = RingHom.ker y := fun y => by
    ext r
    exact ⟨fun h => inj (h.trans (map_zero _).symm), fun h => by
      change Algebra.ofId (OE E) (Ql l) (y r) = 0
      rw [show y r = 0 from h, map_zero]⟩
  have hl : (l : A.R) ∉ (⊥ : Ideal A.R) := fun h => by
    have := congrArg z.pt (Ideal.mem_bot.1 h)
    rw [map_natCast, map_zero] at this
    exact l_ne this
  obtain ⟨e, φ, -, -, he, -⟩ := PolarisedDeformation.C.norm l E A ⊥ fd Ideal.isPrime_bot hl
  obtain ⟨B, ι, z', h1, h2, -, h4, h5, h6⟩ := hD l E ϖ A ⊥ z e M fd hϖ Ideal.isPrime_bot bot_le he.ge
  have h7 := hF l E A B ι z'.pt e fd h1 h4 fun P hP hle hm => by
    rw [ker] at hle ⊢
    refine h6 P hP hle (le_trans (le_of_eq ?_) hm)
    rw [← h2, ← ker (z'.comp ι)]; rfl
  refine ⟨B, ι, z', h1, h2, ?_, le_trans (hd.trans he.le) h4, h5, h6⟩
  rw [RingHom.injective_iff_ker_eq_bot]
  by_contra hne
  obtain ⟨x, hx, hx0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hne
  have k1 := ringKrullDim_quotient_succ_le_of_nonZeroDivisor (R := A.R) (mem_nonZeroDivisors_of_ne_zero hx0)
  have k2 : quotientKrullDim A (RingHom.ker ι) ≤ ringKrullDim (A.R ⧸ Ideal.span {x}) :=
    ringKrullDim_le_of_surjective (Ideal.Quotient.factor ((Ideal.span_singleton_le_iff_mem _).2 hx))
      (Ideal.Quotient.factor_surjective _)
  have k3 : ringKrullDim A.R = quotientKrullDim A ⊥ := (ringKrullDim_eq_of_ringEquiv (RingEquiv.quotientBot A.R)).symm
  have k4 : (((e + 1 : ℕ) : WithBot ℕ∞)) + 1 ≤ ((e + 1 : ℕ) : WithBot ℕ∞) :=
    (add_le_add_left (h7.trans k2) 1).trans (k1.trans (k3.trans he).le)
  have : e + 1 + 1 ≤ e + 1 := by exact_mod_cast k4
  omega
end FramedDeformation.GlobalPatchedRing
end
end
section

open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing PolarisedDeformation IsLocalRing

noncomputable section
namespace FramedDeformation.NewtonIdempotentLifting

section Newt
variable {B : Type} [CommRing B] [IsLocalRing B] [IsNoetherianRing B]

theorem mem_pow_of_dvd {w x : B} (hw : w ∈ maximalIdeal B) {k m : ℕ} (hk : m ≤ k) (h : w ^ k ∣ x) :
    x ∈ maximalIdeal B ^ m := by
  obtain ⟨c, rfl⟩ := h
  exact Ideal.mul_mem_right _ _ (Ideal.pow_le_pow_right hk (Ideal.pow_mem_pow hw k))

theorem eq_zero_of_dvd [IsHausdorff (maximalIdeal B) B] {w x : B} (hw : w ∈ maximalIdeal B)
    (h : ∀ k, w ^ k ∣ x) : x = 0 :=
  haus_eq (I := maximalIdeal B) fun n => by
    simpa using mem_pow_of_dvd hw le_rfl (h n)

theorem step {I : Type} {w : B} {Φ : (I → B) → I → B} {ρ b : ℕ}
    (H : ∀ k, ρ ≤ k → ∀ y y' : I → B, (∀ i, w ^ ρ ∣ y i) → (∀ i, w ^ k ∣ y' i - y i) →
      ∀ i, w ^ (k + b + 1) ∣ Φ y' i - Φ y i - w ^ b * (y' i - y i))
    (m : ℕ) (y : I → B) (hy : (∀ i, w ^ ρ ∣ y i) ∧ ∀ i, w ^ (ρ + m + b) ∣ Φ y i) :
    ∃ y' : I → B, ((∀ i, w ^ ρ ∣ y' i) ∧ ∀ i, w ^ (ρ + (m + 1) + b) ∣ Φ y' i) ∧
      ∀ i, w ^ (ρ + m) ∣ y' i - y i := by
  choose c hc using hy.2
  have hd : ∀ i, (fun i => y i - w ^ (ρ + m) * c i) i - y i = -(w ^ (ρ + m) * c i) := fun i => by
    simp
  refine ⟨fun i => y i - w ^ (ρ + m) * c i, ⟨fun i => ?_, fun i => ?_⟩, fun i => ?_⟩
  · exact dvd_sub (hy.1 i) (Dvd.dvd.mul_right (pow_dvd_pow w (Nat.le_add_right _ _)) _)
  · have h1 := H (ρ + m) (Nat.le_add_right _ _) y (fun i => y i - w ^ (ρ + m) * c i) hy.1
      (fun i => by rw [hd]; exact (Dvd.intro _ rfl).neg_right) i
    have h2 : Φ (fun i => y i - w ^ (ρ + m) * c i) i - Φ y i -
        w ^ b * ((fun i => y i - w ^ (ρ + m) * c i) i - y i) =
        Φ (fun i => y i - w ^ (ρ + m) * c i) i := by
      rw [hd, hc i, pow_add (w) (ρ + m) b]; ring
    rw [h2] at h1
    have e : ρ + (m + 1) + b = ρ + m + b + 1 := by omega
    rwa [e]
  · rw [hd]; exact (Dvd.intro _ rfl).neg_right

theorem newton_core [IsDomain B] [IsAdicComplete (maximalIdeal B) B] {I : Type} (w : B)
    (hw : w ∈ maximalIdeal B) (hw0 : w ≠ 0) (Φ : (I → B) → I → B) (ρ b : ℕ)
    (H : ∀ k, ρ ≤ k → ∀ y y' : I → B, (∀ i, w ^ ρ ∣ y i) → (∀ i, w ^ k ∣ y' i - y i) →
      ∀ i, w ^ (k + b + 1) ∣ Φ y' i - Φ y i - w ^ b * (y' i - y i))
    (h0 : ∀ i, w ^ (ρ + b) ∣ Φ 0 i) : ∃! y, (∀ i, w ^ ρ ∣ y i) ∧ Φ y = 0 := by
  classical
  let Good : ℕ → (I → B) → Prop := fun m y => (∀ i, w ^ ρ ∣ y i) ∧ ∀ i, w ^ (ρ + m + b) ∣ Φ y i
  have st : ∀ m y, Good m y → ∃ y', Good (m + 1) y' ∧ ∀ i, w ^ (ρ + m) ∣ y' i - y i :=
    fun m y hy => step H m y hy
  have g0 : Good 0 (0 : I → B) := ⟨fun i => by simp, fun i => by simpa using h0 i⟩
  let f : ∀ m, {y // Good m y} := fun m =>
    Nat.rec ⟨0, g0⟩ (fun m y => ⟨(st m y.1 y.2).choose, (st m y.1 y.2).choose_spec.1⟩) m
  have hf : ∀ m i, w ^ (ρ + m) ∣ (f (m + 1)).1 i - (f m).1 i := fun m =>
    (st m (f m).1 (f m).2).choose_spec.2
  have hc : ∀ i m n, m ≤ n → w ^ (ρ + m) ∣ (f n).1 i - (f m).1 i := fun i m n h => by
    induction n, h using Nat.le_induction with
    | base => simp
    | succ n h ih =>
      have := dvd_add ih ((pow_dvd_pow w (by omega : ρ + m ≤ ρ + n)).trans (hf n i))
      simpa using this
  have hL : ∀ i, ∃ L, ∀ n, (f n).1 i - L ∈ maximalIdeal B ^ n := fun i =>
    prec_ex (I := maximalIdeal B) (fun n => (f n).1 i) fun m n h => by
      have := mem_pow_of_dvd hw (by omega : m ≤ ρ + m) (hc i m n h)
      rw [← neg_sub]; exact neg_mem this
  choose L hL using hL
  have hLk : ∀ k i, w ^ (ρ + k) ∣ L i - (f k).1 i := fun k i => by
    rw [← Ideal.mem_span_singleton]
    refine PolarisedDeformation.ca2.mem_of_sup fun n => ?_
    have h1 := hL i (max n k)
    have h2 := Ideal.mem_span_singleton.2 (hc i k (max n k) (le_max_right _ _))
    have e : L i - (f k).1 i = ((f (max n k)).1 i - (f k).1 i) - ((f (max n k)).1 i - L i) := by ring
    rw [e]
    exact sub_mem (Ideal.mem_sup_left h2)
      (Ideal.mem_sup_right (Ideal.pow_le_pow_right (le_max_left _ _) h1))
  have hL0 : Φ L = 0 := by
    funext i
    refine eq_zero_of_dvd hw fun k => (pow_dvd_pow w (by omega : k ≤ ρ + k + b)).trans ?_
    have hball' := hLk k
    have h1 := H (ρ + k) (Nat.le_add_right _ _) (f k).1 L (f k).2.1 hball' i
    have e : Φ L i = (Φ L i - Φ (f k).1 i - w ^ b * (L i - (f k).1 i)) + Φ (f k).1 i +
        w ^ b * (L i - (f k).1 i) := by ring
    rw [e]
    refine dvd_add (dvd_add ((pow_dvd_pow w (by omega)).trans h1) ((f k).2.2 i)) ?_
    rw [show ρ + k + b = b + (ρ + k) by omega, pow_add]
    exact mul_dvd_mul_left _ (hLk k i)
  have hball : ∀ i, w ^ ρ ∣ L i := fun i => by
    have h1 := hLk 0 i
    have e : L i = (L i - (f 0).1 i) + (f 0).1 i := by ring
    rw [e]
    exact dvd_add (by simpa using h1) ((f 0).2.1 i)
  refine ⟨L, ⟨hball, ?_⟩, ?_⟩
  · exact hL0
  · rintro y ⟨hy, hy0⟩
    have key : ∀ k i, w ^ (ρ + k) ∣ y i - L i := fun k => by
      induction k with
      | zero => exact fun i => dvd_sub (hy i) (hball i)
      | succ k ih =>
        intro i
        have h1 := H (ρ + k) (Nat.le_add_right _ _) L y hball ih i
        rw [hy0, hL0] at h1
        have h2 : w ^ b * w ^ (ρ + (k + 1)) ∣ w ^ b * (y i - L i) := by
          have e : w ^ b * w ^ (ρ + (k + 1)) = w ^ (ρ + k + b + 1) := by
            rw [← pow_add]; congr 1; omega
          rw [e]
          simpa using h1
        exact (mul_dvd_mul_iff_left (pow_ne_zero _ hw0)).1 h2
    funext i
    exact sub_eq_zero.1 (eq_zero_of_dvd hw fun k =>
      (pow_dvd_pow w (Nat.le_add_left _ _)).trans (key k i))
end Newt

section Alg
variable {A : Type} [Ring A]
def IdempotentCorrectionEquation (ε h : A) : A := h - ε - h * h - (ε + ε + ε + ε) * (h * h - h)

theorem Fm_add_sub_Fm_sub_eq (ε a d : A) : IdempotentCorrectionEquation ε (a + d) - IdempotentCorrectionEquation ε a - d =
    -(a * d + d * a + d * d) - (ε + ε + ε + ε) * (a * d + d * a + d * d) + (ε + ε + ε + ε) * d := by
  simp only [IdempotentCorrectionEquation]; noncomm_ring

theorem comm_alg (p h ε : A) (hpe : p * ε = ε * p) (hF : IdempotentCorrectionEquation ε h = 0) :
    p * h - h * p = (p * h - h * p) * h + h * (p * h - h * p) + (ε + ε + ε + ε) *
      ((p * h - h * p) * h + h * (p * h - h * p) - (p * h - h * p)) := by
  have e : p * IdempotentCorrectionEquation ε h - IdempotentCorrectionEquation ε h * p = (p * h - h * p) - ((p * h - h * p) * h + h * (p * h - h * p)) -
      (ε + ε + ε + ε) * ((p * h - h * p) * h + h * (p * h - h * p) - (p * h - h * p)) -
      (p * ε - ε * p) - (p * ε - ε * p + (p * ε - ε * p) + (p * ε - ε * p) + (p * ε - ε * p)) *
        (h * h - h) := by
    simp only [IdempotentCorrectionEquation]; noncomm_ring
  rw [hF, hpe, sub_self] at e
  simp only [mul_zero, zero_mul, sub_self, add_zero, sub_zero] at e
  exact sub_eq_zero.1 (by rw [sub_add_eq_sub_sub]; exact e.symm)

theorem idem_alg (p h β ε : A) (hβp : β * p = p * β) (hβh : β * h = h * β) (hph : p * h = h * p)
    (R1 : p * p - β * p = β * β * ε) (hF : IdempotentCorrectionEquation ε h = 0) :
    (p + (β - p - p) * h) * (p + (β - p - p) * h) = β * (p + (β - p - p) * h) := by
  have hqh : (β - p - p) * h = h * (β - p - p) := by
    simp only [sub_mul, mul_sub, hβh, hph]
  have hqp : (β - p - p) * p = p * (β - p - p) := by
    simp only [sub_mul, mul_sub, hβp]
  have s1 : (β - p - p) * (β - p - p) = β * β + β * β * (ε + ε + ε + ε) := by
    have e : (β - p - p) * (β - p - p) = β * β + ((p * p - β * p) + (p * p - β * p) + (p * p - β * p) +
        (p * p - β * p)) + (β * p - p * β) + (β * p - p * β) := by noncomm_ring
    rw [e, R1, hβp, sub_self]; noncomm_ring
  have s2 : (p + (β - p - p) * h) * (p + (β - p - p) * h) = p * p + p * ((β - p - p) * h) +
      (β - p - p) * (h * p) + (β - p - p) * (h * (β - p - p)) * h := by noncomm_ring
  rw [s2, ← hqh, ← hph]
  have s3 : p * p + p * ((β - p - p) * h) + (β - p - p) * (p * h) +
      (β - p - p) * ((β - p - p) * h) * h - β * (p + (β - p - p) * h) =
      (p * p - β * p) + ((β - p - p) * p - p * (β - p - p)) * h
        - ((β - p - p) * (β - p - p)) * (h - h * h) := by noncomm_ring
  rw [hqp, sub_self, zero_mul, add_zero, R1, s1] at s3
  have s4 : β * β * ε - (β * β + β * β * (ε + ε + ε + ε)) * (h - h * h) = -(β * β * IdempotentCorrectionEquation ε h) := by
    simp only [IdempotentCorrectionEquation]; noncomm_ring
  rw [s4, hF, mul_zero, neg_zero] at s3
  exact sub_eq_zero.1 s3
end Alg

section Mat
variable {B : Type} [CommRing B] {n : ℕ}
def EntriesDvdPow (w : B) (k : ℕ) (m : Matrix (Fin n) (Fin n) B) : Prop := ∀ i j, w ^ k ∣ m i j

variable {w : B} {k k' : ℕ} {m m' : Matrix (Fin n) (Fin n) B}
theorem EntriesDvdPow.add (h : EntriesDvdPow w k m) (h' : EntriesDvdPow w k m') : EntriesDvdPow w k (m + m') := fun i j => dvd_add (h i j) (h' i j)
theorem EntriesDvdPow.sub (h : EntriesDvdPow w k m) (h' : EntriesDvdPow w k m') : EntriesDvdPow w k (m - m') := fun i j => dvd_sub (h i j) (h' i j)
theorem EntriesDvdPow.neg (h : EntriesDvdPow w k m) : EntriesDvdPow w k (-m) := fun i j => (h i j).neg_right
theorem EntriesDvdPow.mul (h : EntriesDvdPow w k m) (h' : EntriesDvdPow w k' m') : EntriesDvdPow w (k + k') (m * m') := fun i j => by
  rw [Matrix.mul_apply, pow_add]
  exact Finset.dvd_sum fun x _ => mul_dvd_mul (h i x) (h' x j)
theorem EntriesDvdPow.mono (hk : k ≤ k') (h : EntriesDvdPow w k' m) : EntriesDvdPow w k m := fun i j =>
  (pow_dvd_pow w hk).trans (h i j)
theorem EntriesDvdPow.any (m : Matrix (Fin n) (Fin n) B) : EntriesDvdPow w 0 m := fun i j => by simp

theorem idem_core [IsLocalRing B] [IsNoetherianRing B] [IsDomain B]
    [IsAdicComplete (maximalIdeal B) B] (w : B) (hw : w ∈ maximalIdeal B) (hw0 : w ≠ 0) (b M : ℕ)
    (p : Matrix (Fin n) (Fin n) B) (hM : 1 ≤ M)
    (h : ∀ i j, w ^ (2 * b + M) ∣ (p * p - w ^ b • p) i j) :
    ∃ p' : Matrix (Fin n) (Fin n) B, p' * p' = w ^ b • p' ∧ ∀ i j, w ^ M ∣ (p' - p) i j := by
  choose c hc using h
  set ε : Matrix (Fin n) (Fin n) B := w ^ M • Matrix.of c with hεd
  set β : Matrix (Fin n) (Fin n) B := w ^ b • (1 : Matrix (Fin n) (Fin n) B) with hβd
  have hβ : ∀ x, β * x = w ^ b • x := fun x => by simp [hβd]
  have hβ' : ∀ x, x * β = w ^ b • x := fun x => by simp [hβd]
  have R1 : p * p - β * p = β * β * ε := by
    rw [hβ p, mul_assoc, hβ, hβ]
    ext i j
    simp only [hc, hεd, Matrix.smul_apply, Matrix.of_apply, smul_eq_mul]
    ring
  have hε : EntriesDvdPow w M ε := fun i j => by simp [hεd]
  have hε4 : EntriesDvdPow w M (ε + ε + ε + ε) := ((hε.add hε).add hε).add hε
  have hpe : p * ε = ε * p := by
    have e1 : β * β * (p * ε) = β * β * (ε * p) := by
      have e2 : (β * β) * (p * ε) = p * (β * β * ε) := by
        simp only [hβ, Matrix.smul_mul, Matrix.mul_smul]
      have e3 : (β * β) * (ε * p) = (β * β * ε) * p := (mul_assoc _ _ _).symm
      rw [e2, e3, ← R1, mul_sub, sub_mul, hβ, Matrix.mul_smul, Matrix.smul_mul, mul_assoc]
    have b2 : ∀ x, β * β * x = (w ^ b * w ^ b) • x := fun x => by rw [mul_assoc, hβ, hβ, smul_smul]
    rw [b2, b2] at e1
    ext i j
    have := congrArg (fun m : Matrix (Fin n) (Fin n) B => m i j) e1
    simp only [Matrix.smul_apply, smul_eq_mul] at this
    exact mul_left_cancel₀ (mul_ne_zero (pow_ne_zero _ hw0) (pow_ne_zero _ hw0)) this
  let toM : (Fin n × Fin n → B) → Matrix (Fin n) (Fin n) B := fun y => Matrix.of fun i j => y (i, j)
  let Φ : (Fin n × Fin n → B) → Fin n × Fin n → B := fun y ij => IdempotentCorrectionEquation ε (toM y) ij.1 ij.2
  have hN : ∃! y, (∀ i, w ^ M ∣ y i) ∧ Φ y = 0 := by
    refine newton_core w hw hw0 Φ M 0 (fun k hk y y' hy hd ij => ?_) fun ij => ?_
    · have ha : EntriesDvdPow w M (toM y) := fun i j => hy (i, j)
      have hdd : EntriesDvdPow w k (toM y' - toM y) := fun i j => hd (i, j)
      have e : toM y' = toM y + (toM y' - toM y) := by abel
      have e2 := Fm_add_sub_Fm_sub_eq ε (toM y) (toM y' - toM y)
      rw [← e] at e2
      have hq : EntriesDvdPow w (k + 1) (toM y * (toM y' - toM y) + (toM y' - toM y) * toM y +
          (toM y' - toM y) * (toM y' - toM y)) :=
        (((ha.mul hdd).mono (by omega)).add ((hdd.mul ha).mono (by omega))).add
          ((hdd.mul hdd).mono (by omega))
      have hr : EntriesDvdPow w (k + 1) (IdempotentCorrectionEquation ε (toM y') - IdempotentCorrectionEquation ε (toM y) - (toM y' - toM y)) := by
        rw [e2]
        exact (hq.neg.sub ((((EntriesDvdPow.any _).mul hq)).mono (by omega))).add
          ((hε4.mul hdd).mono (by omega))
      have := hr ij.1 ij.2
      simpa [Φ, toM] using this
    · have : IdempotentCorrectionEquation ε (toM 0) = -ε := by
        have : toM 0 = 0 := by ext i j; simp [toM]
        rw [this]; simp [IdempotentCorrectionEquation]
      simpa [Φ, this] using (hε ij.1 ij.2).neg_right
  obtain ⟨y, ⟨hy, hy0⟩, -⟩ := hN
  set hh := toM y with hhd
  have hF : IdempotentCorrectionEquation ε hh = 0 := by
    ext i j
    exact congrFun hy0 (i, j)
  have hD : EntriesDvdPow w M hh := fun i j => hy (i, j)
  have hph : p * hh = hh * p := by
    have key : ∀ k, EntriesDvdPow w k (p * hh - hh * p) := fun k => by
      induction k with
      | zero => exact EntriesDvdPow.any _
      | succ k ih =>
        have h1 : EntriesDvdPow w (k + 1) ((p * hh - hh * p) * hh + hh * (p * hh - hh * p)) :=
          ((ih.mul hD).mono (by omega)).add ((hD.mul ih).mono (by omega))
        rw [comm_alg p hh ε hpe hF]
        exact h1.add ((hε4.mul ((h1.mono (Nat.le_succ k)).sub ih)).mono (by omega))
    ext i j
    exact sub_eq_zero.1 (eq_zero_of_dvd hw fun k => key k i j)
  refine ⟨p + (β - p - p) * hh, ?_, fun i j => ?_⟩
  · rw [idem_alg p hh β ε (by rw [hβ, hβ']) (by rw [hβ, hβ']) hph R1 hF, hβ]
  · have : EntriesDvdPow w M ((β - p - p) * hh) := by simpa using (EntriesDvdPow.any _).mul hD
    simpa using this i j
end Mat

theorem newton_all : FramedDeformation.UltralimitQuotients.Newton := fun l _ E B w I _ Φ ρ b hd hw hw0 H h0 => by
  have := B.complete
  exact newton_core w hw hw0 Φ ρ b H h0

theorem idem_all : FramedDeformation.UltralimitQuotients.Idem := fun l _ E B w n b M p hd hw hw0 hM h => by
  have := B.complete
  exact idem_core w hw hw0 b M p hM h
end FramedDeformation.NewtonIdempotentLifting

end
end
section

open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing PolarisedDeformation IsLocalRing

noncomputable section
namespace FramedDeformation.DenseKernelGenerators
variable {l : ℕ} [Fact l.Prime] {E : Cf l}

section Gen
variable {P : Type} [CommRing P]

theorem dens_pow (W : Subring P) (a : Ideal P) (G : Set P) (hG : G ⊆ W) (ha : a = Ideal.span G)
    (h0 : ∀ p, ∃ q ∈ W, p - q ∈ a) (k : ℕ) :
    ∀ x ∈ a ^ k, ∃ q ∈ W, q ∈ a ^ k ∧ x - q ∈ a ^ (k + 1) := by
  induction k with
  | zero =>
    intro x _
    obtain ⟨q, hq, h⟩ := h0 x
    exact ⟨q, hq, by simp, by simpa using h⟩
  | succ k ih =>
    have key : ∀ v ∈ a, ∀ u ∈ a ^ k, ∃ q ∈ W, q ∈ a ^ (k + 1) ∧ u * v - q ∈ a ^ (k + 1 + 1) := by
      intro v hv
      rw [ha] at hv
      induction hv using Submodule.span_induction with
      | mem g hg =>
        intro u hu
        obtain ⟨q, hq, hq', h⟩ := ih u hu
        have hga : g ∈ a := ha ▸ Ideal.subset_span hg
        refine ⟨q * g, W.mul_mem hq (hG hg), ?_, ?_⟩
        · rw [pow_succ]; exact Ideal.mul_mem_mul hq' hga
        · rw [← sub_mul, pow_succ _ (k + 1)]; exact Ideal.mul_mem_mul h hga
      | zero => intro u _; exact ⟨0, W.zero_mem, zero_mem _, by simp⟩
      | add x y _ _ hx hy =>
        intro u hu
        obtain ⟨q, hq, hq', h⟩ := hx u hu
        obtain ⟨q₂, hq₂, hq₂', h₂⟩ := hy u hu
        refine ⟨q + q₂, W.add_mem hq hq₂, add_mem hq' hq₂', ?_⟩
        have : u * (x + y) - (q + q₂) = (u * x - q) + (u * y - q₂) := by ring
        rw [this]; exact add_mem h h₂
      | smul c x _ hx =>
        intro u hu
        obtain ⟨q, hq, hq', h⟩ := hx (u * c) (Ideal.mul_mem_right _ _ hu)
        refine ⟨q, hq, hq', ?_⟩
        have : u * c • x - q = u * c * x - q := by rw [smul_eq_mul]; ring
        rw [this]; exact h
    intro x hx
    rw [pow_succ] at hx
    refine Submodule.mul_induction_on hx (fun u hu v hv => key v hv u hu) ?_
    rintro x y ⟨q, hq, hq', h⟩ ⟨q₂, hq₂, hq₂', h₂⟩
    refine ⟨q + q₂, W.add_mem hq hq₂, add_mem hq' hq₂', ?_⟩
    have : x + y - (q + q₂) = (x - q) + (y - q₂) := by ring
    rw [this]; exact add_mem h h₂

theorem dens (W : Subring P) (a : Ideal P) (G : Set P) (hG : G ⊆ W) (ha : a = Ideal.span G)
    (h0 : ∀ p, ∃ q ∈ W, p - q ∈ a) (k : ℕ) (p : P) : ∃ q ∈ W, p - q ∈ a ^ k := by
  induction k with
  | zero => exact ⟨0, W.zero_mem, by simp⟩
  | succ k ih =>
    obtain ⟨q, hq, h⟩ := ih
    obtain ⟨q₂, hq₂, _, h₂⟩ := dens_pow W a G hG ha h0 k _ h
    refine ⟨q + q₂, W.add_mem hq hq₂, ?_⟩
    have : p - (q + q₂) = p - q - q₂ := by ring
    rw [this]; exact h₂

theorem max_pow_le {Λ : Type} [CommRing Λ] [Finite Λ] [IsLocalRing P] (x : P →+* Λ) :
    ∃ K, maximalIdeal P ^ K ≤ RingHom.ker x := by
  by_cases h : RingHom.ker x = ⊤
  · exact ⟨0, by simp [h]⟩
  have : Nontrivial (P ⧸ RingHom.ker x) := Ideal.Quotient.nontrivial_iff.2 h
  have : Finite (P ⧸ RingHom.ker x) := Finite.of_injective _ (RingHom.kerLift_injective x)
  have : IsLocalRing (P ⧸ RingHom.ker x) := .of_surjective' _ Ideal.Quotient.mk_surjective
  have : IsArtinianRing (P ⧸ RingHom.ker x) := inferInstance
  obtain ⟨K, hK⟩ := IsArtinianRing.isNilpotent_jacobson_bot (R := P ⧸ RingHom.ker x)
  refine ⟨K, ?_⟩
  rw [IsLocalRing.jacobson_eq_maximalIdeal ⊥ bot_ne_top,
    ← map_maximalIdeal_of_surjective _ Ideal.Quotient.mk_surjective, ← Ideal.map_pow] at hK
  have h2 := (Ideal.map_eq_bot_iff_le_ker _).1 hK
  rwa [Ideal.mk_ker] at h2

end Gen

section Ser
variable {R₀ : CompleteNoetherianLocalAlgebra E} {n : ℕ} (S : FramedDeformation.UltralimitQuotients.Ser R₀ n)

def pol : Subalgebra (OE E) S.P.R := Algebra.adjoin (OE E) (Set.range S.ι ∪ Set.range S.Y)

theorem ι_mem (r : R₀.R) : S.ι r ∈ pol S := Algebra.subset_adjoin (Or.inl ⟨r, rfl⟩)
theorem Y_mem (j : Fin n) : S.Y j ∈ pol S := Algebra.subset_adjoin (Or.inr ⟨j, rfl⟩)

theorem D_alg (j : Fin n) (o : OE E) : S.D j (algebraMap _ _ o) = 0 := by
  rw [← S.ι.commutes o]; exact S.base j _

theorem D_pow (j : Fin n) (a : Ideal S.P.R) (k : ℕ) : ∀ t ∈ a ^ (k + 1), S.D j t ∈ a ^ k := by
  induction k with
  | zero => intro t _; simp
  | succ k ih =>
    intro t ht
    rw [pow_succ] at ht
    refine Submodule.mul_induction_on ht (fun u hu v hv => ?_) (fun x y hx hy => ?_)
    · rw [S.mul]
      refine add_mem (Ideal.mul_mem_right _ _ hu) ?_
      rw [pow_succ']; exact Ideal.mul_mem_mul hv (ih u hu)
    · rw [map_add]; exact add_mem hx hy

theorem dens_max (k : ℕ) (p : S.P.R) : ∃ q ∈ pol S, p - q ∈ maximalIdeal S.P.R ^ k := by
  refine dens (pol S).toSubring _ ((S.ι '' (maximalIdeal R₀.R : Set R₀.R) ∪ Set.range S.Y) ∪
    {r | ∃ o : OE E, ‖(o : Ql l)‖ < 1 ∧ r = algebraMap _ S.P.R o}) ?_ ?_ ?_ k p
  · rintro r ((⟨r, _, rfl⟩ | ⟨j, rfl⟩) | ⟨o, _, rfl⟩)
    · exact ι_mem S r
    · exact Y_mem S j
    · exact (pol S).algebraMap_mem o
  · rw [PolarisedDeformation.ca1.cop_max S.cop, Ideal.span_union, Ideal.span_union]
    simp only [loI, iSup_const]
    rfl
  · intro p
    obtain ⟨o, ho⟩ := S.P.res p
    exact ⟨_, (pol S).algebraMap_mem o, ho⟩

theorem ker_gen (ξ : OPt S.P) : RingHom.ker ξ = Ideal.span
    (S.ι '' (RingHom.ker (ξ.comp S.ι) : Set R₀.R) ∪
      Set.range fun j => S.Y j - algebraMap _ S.P.R (ξ (S.Y j))) := by
  set G := S.ι '' (RingHom.ker (ξ.comp S.ι) : Set R₀.R) ∪
      Set.range fun j => S.Y j - algebraMap _ S.P.R (ξ (S.Y j)) with hGd
  have hGk : Ideal.span G ≤ RingHom.ker ξ := by
    refine Ideal.span_le.2 ?_
    rintro r (⟨r, hr, rfl⟩ | ⟨j, rfl⟩)
    · exact hr
    · simp [RingHom.mem_ker]
  have hker : RingHom.ker ξ ≤ maximalIdeal S.P.R := by
    refine le_maximalIdeal fun h => ?_
    have : (1 : S.P.R) ∈ RingHom.ker ξ := h ▸ Submodule.mem_top
    simp [RingHom.mem_ker] at this
  refine le_antisymm ?_ hGk
  have hJ := hGk.trans hker
  let T := LocalLiftingRing.A.quotientCompleteLocal S.P (Ideal.span G) hJ
  let p : S.P.R →ₐ[OE E] T.R := Ideal.Quotient.mkₐ (OE E) (Ideal.span G)
  let c : S.P.R →ₐ[OE E] T.R := (Algebra.ofId (OE E) T.R).comp ξ
  have hp : ∀ r, p r = 0 ↔ r ∈ Ideal.span G := fun r => Ideal.Quotient.eq_zero_iff_mem
  have hpc : ∀ r, p r - c r = p (r - algebraMap _ _ (ξ r)) := fun r => by
    simp only [map_sub, AlgHom.commutes]; rfl
  have hY : ∀ i, c (S.Y i) = p (S.Y i) := fun i => by
    refine (sub_eq_zero.1 ?_).symm
    rw [hpc, hp]
    exact Ideal.subset_span (Or.inr ⟨i, rfl⟩)
  have e : p = c := (S.cop.up T (fun _ => p.comp S.ι) (fun i => p (S.Y i))
    fun i => LocalLiftingRing.A.map_max p (S.cop.mem i)).unique ⟨fun _ => rfl, fun _ => rfl⟩
    ⟨fun _ => AlgHom.ext fun r => ?_, hY⟩
  · intro r hr
    have h1 : c r = 0 := by
      have : ξ r = 0 := hr
      simp [c, this]
    exact (hp r).1 (e ▸ h1)
  · refine (sub_eq_zero.1 ?_).symm
    have := hpc (S.ι r)
    simp only [AlgHom.comp_apply]
    rw [this, hp]
    refine Ideal.subset_span (Or.inl ⟨r - algebraMap _ _ (ξ (S.ι r)), ?_, ?_⟩)
    · simp [RingHom.mem_ker]
    · simp

theorem dens_ker (ξ : OPt S.P) (k : ℕ) (p : S.P.R) : ∃ q ∈ pol S, p - q ∈ RingHom.ker ξ ^ k := by
  refine dens (pol S).toSubring _ _ ?_ (ker_gen S ξ) ?_ k p
  · rintro r (⟨r, _, rfl⟩ | ⟨j, rfl⟩)
    · exact ι_mem S r
    · exact (pol S).sub_mem (Y_mem S j) ((pol S).algebraMap_mem _)
  · intro p
    exact ⟨_, (pol S).algebraMap_mem (ξ p), by simp [RingHom.mem_ker]⟩

end Ser
end FramedDeformation.DenseKernelGenerators
end
end
section

open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing PolarisedDeformation IsLocalRing FramedDeformation.DenseKernelGenerators

noncomputable section
namespace FramedDeformation.FirstOrderTaylorFormula
variable {l : ℕ} [Fact l.Prime] {E : Cf l}

section Tay
variable {R₀ : CompleteNoetherianLocalAlgebra E} {n : ℕ} (S : FramedDeformation.UltralimitQuotients.Ser R₀ n) {C : Type} [CommRing C] [Algebra (OE E) C]
  (ψ ψ' : S.P.R →ₐ[OE E] C)

def dd (p : S.P.R) : C := ∑ j, ψ (S.D j p) * (ψ' (S.Y j) - ψ (S.Y j))
def er (p : S.P.R) : C := ψ' p - ψ p - dd S ψ ψ' p

theorem firstOrderTerm_add (p q : S.P.R) : dd S ψ ψ' (p + q) = dd S ψ ψ' p + dd S ψ ψ' q := by
  simp only [dd, map_add, add_mul, Finset.sum_add_distrib]
theorem firstOrderTerm_mul (p q : S.P.R) : dd S ψ ψ' (p * q) = ψ p * dd S ψ ψ' q + ψ q * dd S ψ ψ' p := by
  simp only [dd, S.mul, map_add, map_mul, add_mul, Finset.sum_add_distrib, Finset.mul_sum, mul_assoc]
theorem taylorRemainder_add (p q : S.P.R) : er S ψ ψ' (p + q) = er S ψ ψ' p + er S ψ ψ' q := by
  simp only [er, firstOrderTerm_add, map_add]; ring
theorem taylorRemainder_mul (p q : S.P.R) : er S ψ ψ' (p * q) = ψ p * er S ψ ψ' q + dd S ψ ψ' p * dd S ψ ψ' q
    + dd S ψ ψ' p * er S ψ ψ' q + er S ψ ψ' p * ψ q + er S ψ ψ' p * dd S ψ ψ' q
    + er S ψ ψ' p * er S ψ ψ' q := by
  simp only [er, firstOrderTerm_mul, map_mul]; ring

variable {ψ ψ'} {I : Ideal C}

theorem firstOrderTerm_mem (hz : ∀ j, ψ' (S.Y j) - ψ (S.Y j) ∈ I) (p : S.P.R) : dd S ψ ψ' p ∈ I :=
  Ideal.sum_mem _ fun j _ => Ideal.mul_mem_left _ _ (hz j)

theorem er_mem_sq_of_mem_pol (hι : ψ.comp S.ι = ψ'.comp S.ι) (hz : ∀ j, ψ' (S.Y j) - ψ (S.Y j) ∈ I) :
    ∀ p ∈ pol S, er S ψ ψ' p ∈ I ^ 2 := by
  intro p hp
  have h2 : ∀ x ∈ I, ∀ y ∈ I, x * y ∈ I ^ 2 := fun x hx y hy => by
    rw [pow_two]; exact Ideal.mul_mem_mul hx hy
  induction hp using Algebra.adjoin_induction with
  | mem x hx =>
    rcases hx with ⟨r, rfl⟩ | ⟨i, rfl⟩
    · have h1 : ψ (S.ι r) = ψ' (S.ι r) := DFunLike.congr_fun hι r
      have : er S ψ ψ' (S.ι r) = 0 := by simp [er, dd, S.base, h1]
      rw [this]; exact zero_mem _
    · have : er S ψ ψ' (S.Y i) = 0 := by simp [er, dd, S.var, apply_ite]
      rw [this]; exact zero_mem _
  | algebraMap o =>
    have : er S ψ ψ' (algebraMap _ _ o) = 0 := by simp [er, dd, D_alg]
    rw [this]; exact zero_mem _
  | add x y _ _ hx hy => rw [taylorRemainder_add]; exact add_mem hx hy
  | mul x y _ _ hx hy =>
    rw [taylorRemainder_mul]
    have dx := firstOrderTerm_mem S hz x
    have dy := firstOrderTerm_mem S hz y
    exact add_mem (add_mem (add_mem (add_mem (add_mem (Ideal.mul_mem_left _ _ hy) (h2 _ dx _ dy))
      (Ideal.mul_mem_left _ _ hy)) (Ideal.mul_mem_right _ _ hx)) (Ideal.mul_mem_right _ _ hx))
      (Ideal.mul_mem_right _ _ hx)

theorem er_mem_sq_sup_pow (hι : ψ.comp S.ι = ψ'.comp S.ι) (hz : ∀ j, ψ' (S.Y j) - ψ (S.Y j) ∈ I)
    (a : Ideal S.P.R) (J : Ideal C) (ha : a ≤ J.comap ψ) (ha' : a ≤ J.comap ψ')
    (hd : ∀ k p, ∃ q ∈ pol S, p - q ∈ a ^ k) (k : ℕ) (p : S.P.R) :
    er S ψ ψ' p ∈ I ^ 2 ⊔ J ^ k := by
  obtain ⟨q, hq, ht⟩ := hd (k + 1) p
  have e : p = q + (p - q) := by ring
  rw [e, taylorRemainder_add]
  refine add_mem (Ideal.mem_sup_left (er_mem_sq_of_mem_pol S hι hz q hq)) (Ideal.mem_sup_right ?_)
  have m1 : ∀ (φ : S.P.R →ₐ[OE E] C), a ≤ J.comap φ → ∀ m, ∀ t ∈ a ^ m, φ t ∈ J ^ m :=
    fun φ h m t ht => Ideal.le_comap_pow (φ : S.P.R →+* C) m (Ideal.pow_right_mono h m ht)
  have m2 : ∀ t ∈ a ^ (k + 1), dd S ψ ψ' t ∈ J ^ k := fun t ht =>
    Ideal.sum_mem _ fun j _ => Ideal.mul_mem_right _ _ (m1 ψ ha k _ (D_pow S j a k t ht))
  have m3 : J ^ (k + 1) ≤ J ^ k := Ideal.pow_le_pow_right k.le_succ
  exact sub_mem (sub_mem (m3 (m1 ψ' ha' _ _ ht)) (m3 (m1 ψ ha _ _ ht))) (m2 _ ht)

theorem fin_of (hz : ∀ j, ψ' (S.Y j) - ψ (S.Y j) ∈ I) (p : S.P.R) (h : er S ψ ψ' p ∈ I ^ 2) :
    ψ' p - ψ p ∈ I ∧ ψ' p - ψ p - ∑ j, ψ (S.D j p) * (ψ' (S.Y j) - ψ (S.Y j)) ∈ I ^ 2 := by
  refine ⟨?_, h⟩
  have e : ψ' p - ψ p = er S ψ ψ' p + dd S ψ ψ' p := by simp [er]
  rw [e]
  exact add_mem (Ideal.pow_le_self two_ne_zero h) (firstOrderTerm_mem S hz p)

end Tay

section Der
variable {R₀ : CompleteNoetherianLocalAlgebra E} {n : ℕ} (S : FramedDeformation.UltralimitQuotients.Ser R₀ n) {Λ : Type} [CommRing Λ] [Algebra (OE E) Λ]
  (x : S.P.R →ₐ[OE E] Λ) {M : Type} [AddCommGroup M] [Module Λ M]

theorem der_core (δ : S.P.R → M)
    (hδ : δ ∈ FramedDeformation.DerivationsAlong (S.ι : R₀.R →+* S.P.R) (x : S.P.R →+* Λ) M)
    (a : Ideal S.P.R) (ha : a ≤ RingHom.ker x) (hd : ∀ p, ∃ q ∈ pol S, p - q ∈ a ^ 2) (p : S.P.R) :
    δ p = ∑ j, x (S.D j p) • δ (S.Y j) := by
  obtain ⟨hadd, hmul₀, hbase⟩ := hδ
  have hmul : ∀ u v, δ (u * v) = x u • δ v + x v • δ u := hmul₀
  let c : S.P.R → M := fun p => δ p - ∑ j, x (S.D j p) • δ (S.Y j)
  have cadd : ∀ p q, c (p + q) = c p + c q := fun p q => by
    simp only [c, hadd, map_add, add_smul, Finset.sum_add_distrib]; abel
  have cmul : ∀ p q, c (p * q) = x p • c q + x q • c p := fun p q => by
    simp only [c, hmul, S.mul, map_add, map_mul, add_smul, Finset.sum_add_distrib, smul_sub,
      Finset.smul_sum, mul_smul]
    abel
  have c0 : c 0 = 0 := by
    have := cadd 0 0
    rw [add_zero] at this
    exact left_eq_add.1 this
  have cι : ∀ r, c (S.ι r) = 0 := fun r => by
    have : δ (S.ι r) = 0 := hbase r
    simp [c, S.base, this]
  have cpol : ∀ q ∈ pol S, c q = 0 := by
    intro q hq
    induction hq using Algebra.adjoin_induction with
    | mem y hy =>
      rcases hy with ⟨r, rfl⟩ | ⟨i, rfl⟩
      · exact cι r
      · simp [c, S.var, apply_ite]
    | algebraMap o => rw [← S.ι.commutes o]; exact cι _
    | add y z _ _ hy hz => rw [cadd, hy, hz, add_zero]
    | mul y z _ _ hy hz => rw [cmul, hy, hz, smul_zero, smul_zero, add_zero]
  have csq : ∀ t ∈ a ^ 2, c t = 0 := by
    intro t ht
    rw [pow_two] at ht
    refine Submodule.mul_induction_on ht (fun u hu v hv => ?_) (fun y z hy hz => ?_)
    · have h1 : x u = 0 := ha hu
      have h2 : x v = 0 := ha hv
      rw [cmul, h1, h2, zero_smul, zero_smul, add_zero]
    · rw [cadd, hy, hz, add_zero]
  obtain ⟨q, hq, ht⟩ := hd p
  have e : c p = 0 := by
    have e : p = q + (p - q) := by ring
    rw [e, cadd, cpol q hq, csq _ ht, add_zero]
  exact sub_eq_zero.1 e

end Der
end FramedDeformation.FirstOrderTaylorFormula
end
end
section

open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing PolarisedDeformation IsLocalRing FramedDeformation.DenseKernelGenerators FramedDeformation.FirstOrderTaylorFormula

noncomputable section

theorem FramedDeformation.UltralimitQuotients.tayB_holds : FramedDeformation.UltralimitQuotients.TaylorFirstOrderComplete := by
  intro l _ E R₀ n S B ψ ψ' I _ hι hz p
  refine fin_of S hz p (PolarisedDeformation.ca2.mem_of_sup fun k => ?_)
  exact er_mem_sq_sup_pow S hι hz (maximalIdeal S.P.R) (maximalIdeal B.R) (fun _ h => LocalLiftingRing.A.map_max ψ h)
    (fun _ h => LocalLiftingRing.A.map_max ψ' h) (dens_max S) k p

theorem FramedDeformation.UltralimitQuotients.tayC_holds : FramedDeformation.UltralimitQuotients.TaylorFirstOrderNilpotent := by
  intro l _ E R₀ n S C _ _ π ξ ψ ψ' I _ hn hψ hψ' hι hz p
  obtain ⟨K, hK⟩ := hn
  have key : ∀ φ : S.P.R →ₐ[OE E] C, π.comp φ = ξ.pt →
      RingHom.ker ξ ≤ (RingHom.ker π).comap φ := fun φ h t ht => by
    have h1 : ξ t = 0 := ht
    have h2 : π (φ t) = ξ.pt t := DFunLike.congr_fun h t
    simp [RingHom.mem_ker, h2, OPt.pt, h1]
  have := er_mem_sq_sup_pow S hι hz (RingHom.ker ξ) (RingHom.ker π) (key ψ hψ) (key ψ' hψ') (dens_ker S ξ) K p
  rw [show RingHom.ker π ^ K = ⊥ from hK, sup_bot_eq] at this
  exact fin_of S hz p this

theorem FramedDeformation.UltralimitQuotients.derF_holds : FramedDeformation.UltralimitQuotients.DerivationsAlongPoint := by
  intro l _ E R₀ n S Λ _ _ x M _ _ _ hx δ hδ p
  rcases hx with hf | ⟨ξ, rfl⟩
  · obtain ⟨K, hK⟩ := max_pow_le (x : S.P.R →+* Λ)
    refine der_core S x δ hδ (maximalIdeal S.P.R ^ K) hK (fun p => ?_) p
    rw [← pow_mul]
    exact dens_max S _ p
  · refine der_core S _ δ hδ (RingHom.ker ξ) (fun t ht => ?_) (dens_ker S ξ 2) p
    have h1 : ξ t = 0 := ht
    simp [RingHom.mem_ker, h1]

end

end
section

open scoped Matrix
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing PolarisedDeformation IsLocalRing

noncomputable section
namespace FramedDeformation.LinearPowerEstimate
open FramedDeformation.UltralimitQuotients
variable {l : ℕ} [Fact l.Prime] {E : Cf l}

theorem mem_spanAlgebraMapPow_iff_dvd₂ {ϖ : OE E} {c : ℕ} {B : Type} [CommRing B] [Algebra (OE E) B] {x : B} :
    x ∈ spanAlgebraMapPow ϖ c B ↔ algebraMap (OE E) B ϖ ^ c ∣ x := Ideal.mem_span_singleton

theorem algHom_apply_mem_spanAlgebraMapPow {ϖ : OE E} {c : ℕ} {A B : Type} [CommRing A] [Algebra (OE E) A] [CommRing B]
    [Algebra (OE E) B] (e : A →ₐ[OE E] B) {x : A} (h : x ∈ spanAlgebraMapPow ϖ c A) : e x ∈ spanAlgebraMapPow ϖ c B := by
  obtain ⟨y, rfl⟩ := mem_spanAlgebraMapPow_iff_dvd₂.1 h
  exact mem_spanAlgebraMapPow_iff_dvd₂.2 ⟨e y, by simp⟩

theorem spanAlgebraMapPow_le_of_le₄ {ϖ : OE E} {c c' : ℕ} {B : Type} [CommRing B] [Algebra (OE E) B] (h : c ≤ c') :
    spanAlgebraMapPow ϖ c' B ≤ spanAlgebraMapPow ϖ c B := fun _ hx =>
  mem_spanAlgebraMapPow_iff_dvd₂.2 ((pow_dvd_pow _ h).trans (mem_spanAlgebraMapPow_iff_dvd₂.1 hx))

theorem spanAlgebraMapPow_le_maximalIdeal₂ {ϖ : OE E} (hϖ : ‖(ϖ : Ql l)‖ < 1) {c : ℕ} (hc : 1 ≤ c) (B : CompleteNoetherianLocalAlgebra E) :
    spanAlgebraMapPow ϖ c B.R ≤ maximalIdeal B.R := by
  refine (Ideal.span_singleton_le_iff_mem _).2 ?_
  exact Ideal.pow_mem_of_mem _ (B.lam ϖ hϖ) c (by omega)

theorem near_mono {ϖ : OE E} {k k' N : ℕ} {S A B : Type} [CommRing S] [Algebra (OE E) S] [CommRing A]
    [Algebra (OE E) A] [CommRing B] [Algebra (OE E) B] {xb : S →ₐ[OE E] A ⧸ spanAlgebraMapPow ϖ N A}
    {ψ : S →ₐ[OE E] B} {e : A →ₐ[OE E] B} (h : k ≤ k') (H : Near ϖ k' N xb ψ e) : Near ϖ k N xb ψ e :=
  fun s a ha => spanAlgebraMapPow_le_of_le₄ h (H s a ha)

theorem nearY_all : FramedDeformation.UltralimitQuotients.NearnessOnBaseAndVariables := by
  intro l _ E ϖ k N R₀ n S A B xP ψ e Yu hU h1 hkN hN hY hψ s a ha
  have hJ := spanAlgebraMapPow_le_maximalIdeal₂ hU.1 h1 B
  let Bq : CompleteNoetherianLocalAlgebra E := LocalLiftingRing.A.quotientCompleteLocal B (spanAlgebraMapPow ϖ k B.R) hJ
  let q : B.R →ₐ[OE E] Bq.R := Ideal.Quotient.mkₐ (OE E) (spanAlgebraMapPow ϖ k B.R)
  have hq : ∀ x y, q x = q y ↔ x - y ∈ spanAlgebraMapPow ϖ k B.R := fun x y => Ideal.Quotient.eq
  let e' : (A.R ⧸ spanAlgebraMapPow ϖ N A.R) →ₐ[OE E] Bq.R :=
    Ideal.Quotient.liftₐ (spanAlgebraMapPow ϖ N A.R) (q.comp e) fun x hx => by
      have := spanAlgebraMapPow_le_of_le₄ hkN (algHom_apply_mem_spanAlgebraMapPow e hx)
      exact Ideal.Quotient.eq_zero_iff_mem.2 this
  have he' : ∀ x, e' (Ideal.Quotient.mk _ x) = q (e x) := fun x => rfl
  have hi : (e'.comp xP).comp S.ι = (q.comp ψ).comp S.ι := by
    ext r
    obtain ⟨x, hx⟩ := Ideal.Quotient.mk_surjective (xP (S.ι r))
    have := (hq _ _).2 (hN r x hx)
    simp only [AlgHom.comp_apply] at this ⊢
    rw [← hx, he', this]
  have hv : ∀ i, (e'.comp xP) (S.Y i) = (q.comp ψ) (S.Y i) := fun i => by
    simp only [AlgHom.comp_apply]
    rw [← hY i, he', (hq _ _).2 (hψ i)]
  have hm : ∀ i, (q.comp ψ) (S.Y i) ∈ maximalIdeal Bq.R := fun i =>
    LocalLiftingRing.A.map_max (q.comp ψ) (S.cop.mem i)
  have huq := (S.cop.up Bq (fun _ => (q.comp ψ).comp S.ι) (fun i => (q.comp ψ) (S.Y i)) hm).unique
    (y₁ := e'.comp xP) (y₂ := q.comp ψ) ⟨fun _ => hi, hv⟩ ⟨fun _ => rfl, fun _ => rfl⟩
  have h2 : q (ψ s) = q (e a) := by
    have := congrArg (fun g : S.P.R →ₐ[OE E] Bq.R => g s) huq
    simp only [AlgHom.comp_apply] at this
    rw [← this, ← ha, he']
  exact (hq _ _).1 h2

section Lin
variable {B : Type} [CommRing B] {r n : ℕ}

theorem mv_dvd {w : B} {a c : ℕ} {M : Matrix (Fin n) (Fin r) B} {v : Fin r → B}
    (hM : ∀ i j, w ^ a ∣ M i j) (hv : ∀ j, w ^ c ∣ v j) (i : Fin n) : w ^ (a + c) ∣ (M *ᵥ v) i := by
  simp only [Matrix.mulVec, dotProduct, pow_add]
  exact Finset.dvd_sum fun x _ => mul_dvd_mul (hM i x) (hv x)

theorem pow_dvd_mulVec_sub_add_sub (w : B) (sg : Matrix (Fin n) (Fin r) B) (Jp Je : Matrix (Fin r) (Fin n) B)
    (Pj : Matrix (Fin n) (Fin n) B) (u v : Fin r → B) (d : Fin n → B) (b k : ℕ) (hk : 2 * b + 1 ≤ k)
    (hd : ∀ j, w ^ k ∣ d j) (ht : ∀ q, w ^ (2 * k) ∣ u q - v q - (Jp *ᵥ d) q)
    (hJ : ∀ q j, w ^ (2 * b + 1) ∣ (Jp - Je) q j)
    (hA : ∀ i j, w ^ (2 * b + 1) ∣ (sg * Je + Pj - w ^ b • (1 : Matrix (Fin n) (Fin n) B)) i j) (i : Fin n) :
    w ^ (k + b + 1) ∣ (sg *ᵥ u) i - (sg *ᵥ v) i + (Pj *ᵥ d) i - w ^ b * d i := by
  have e : (sg *ᵥ u) - (sg *ᵥ v) + (Pj *ᵥ d) - w ^ b • d = sg *ᵥ (u - v - Jp *ᵥ d) +
      sg *ᵥ ((Jp - Je) *ᵥ d) + (sg * Je + Pj - w ^ b • (1 : Matrix (Fin n) (Fin n) B)) *ᵥ d := by
    simp only [Matrix.mulVec_sub, Matrix.sub_mulVec, Matrix.add_mulVec, Matrix.mulVec_mulVec,
      Matrix.mul_sub, Matrix.smul_mulVec, Matrix.one_mulVec]
    abel
  have e2 := congrFun e i
  simp only [Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul] at e2
  rw [e2]
  have t0 : ∀ i j, w ^ 0 ∣ sg i j := fun i j => by simp
  refine dvd_add (dvd_add ?_ ?_) ?_
  · exact (pow_dvd_pow w (by omega)).trans (mv_dvd t0 ht i)
  · exact (pow_dvd_pow w (by omega)).trans (mv_dvd t0 (mv_dvd hJ hd) i)
  · exact (pow_dvd_pow w (by omega)).trans (mv_dvd hA hd i)
end Lin
end FramedDeformation.LinearPowerEstimate

end
end
section

open scoped Matrix
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing PolarisedDeformation IsLocalRing

noncomputable section
namespace FramedDeformation.ChartFixedPoints
open FramedDeformation.UltralimitQuotients FramedDeformation.LinearPowerEstimate
variable {l : ℕ} [Fact l.Prime] {E : Cf l}

theorem mem_maximalIdeal_of_mk_eq {ϖ : OE E} (hU : Unif ϖ) {N : ℕ} (hN : 1 ≤ N) {R A : CompleteNoetherianLocalAlgebra E}
    (xb : R.R →ₐ[OE E] A.R ⧸ spanAlgebraMapPow ϖ N A.R) {x : R.R} (hx : x ∈ maximalIdeal R.R) {a : A.R}
    (ha : Ideal.Quotient.mk _ a = xb x) : a ∈ maximalIdeal A.R := by
  let Aq : CompleteNoetherianLocalAlgebra E := LocalLiftingRing.A.quotientCompleteLocal A (spanAlgebraMapPow ϖ N A.R) (spanAlgebraMapPow_le_maximalIdeal₂ hU.1 hN A)
  let xq : R.R →ₐ[OE E] Aq.R := xb
  have h1 : xq x ∈ maximalIdeal Aq.R := LocalLiftingRing.A.map_max xq hx
  by_contra h
  have hu : IsUnit a := IsLocalRing.notMem_maximalIdeal.1 h
  let mq : A.R →+* Aq.R := Ideal.Quotient.mk (spanAlgebraMapPow ϖ N A.R)
  have h2 : IsUnit (mq a) := hu.map mq
  have h3 : mq a = xq x := ha
  rw [h3] at h2
  exact (IsLocalRing.mem_maximalIdeal _).1 h1 h2

theorem chart_map {ϖ : OE E} {b N G : ℕ} {R₀ R A : CompleteNoetherianLocalAlgebra E} {f : R₀.R →ₐ[OE E] R.R} {Q : Pres f}
    {xb : R.R →ₐ[OE E] A.R ⧸ spanAlgebraMapPow ϖ N A.R} (K : Cht ϖ b N G Q A xb)
    {B : Type} [CommRing B] [Algebra (OE E) B] (e : A.R →ₐ[OE E] B) (i j : Fin Q.n) :
    algebraMap (OE E) B ϖ ^ (2 * b + 1) ∣ (K.sg.map e * K.Jm.map e + K.Pj.map e -
      (algebraMap (OE E) B ϖ ^ b) • (1 : Matrix (Fin Q.n) (Fin Q.n) B)) i j := by
  have h := mem_spanAlgebraMapPow_iff_dvd₂.1 (algHom_apply_mem_spanAlgebraMapPow e (K.app i j))
  have e1 : e ((K.sg * K.Jm + K.Pj - (algebraMap _ A.R ϖ ^ b) •
      (1 : Matrix (Fin Q.n) (Fin Q.n) A.R) : Matrix (Fin Q.n) (Fin Q.n) A.R) i j) =
      (K.sg.map e * K.Jm.map e + K.Pj.map e -
      (algebraMap (OE E) B ϖ ^ b) • (1 : Matrix (Fin Q.n) (Fin Q.n) B)) i j := by
    simp only [Matrix.sub_apply, Matrix.add_apply, Matrix.mul_apply, Matrix.smul_apply,
      Matrix.one_apply, Matrix.map_apply, map_sub, map_add, map_sum, map_mul, smul_eq_mul, map_pow,
      AlgHom.commutes]
    split_ifs <;> simp
  rwa [e1] at h

theorem fix_all (hT : FramedDeformation.UltralimitQuotients.TaylorFirstOrderComplete) : FramedDeformation.UltralimitQuotients.Fix := by
  intro l _ E ϖ b N G R₀ R A f Q xb K B φ e X fd hU hN dom hl hφ hX
  have hwm : algebraMap (OE E) B.R ϖ ∈ maximalIdeal B.R := B.lam ϖ hU.1
  have hw0 : algebraMap (OE E) B.R ϖ ≠ 0 := fun h0 => by
    obtain ⟨c, hc⟩ := hU.2 (l : OE E) LocalLiftingRing.norm_natCast_coefficientRing_lt_one
    apply hl
    have := congrArg (algebraMap (OE E) B.R) hc
    rwa [map_natCast, map_mul, h0, zero_mul] at this
  generalize hw : algebraMap (OE E) B.R ϖ = w at hwm hw0
  have hYm : ∀ j, e (K.Yu j) ∈ maximalIdeal B.R := fun j =>
    LocalLiftingRing.A.map_max e (mem_maximalIdeal_of_mk_eq hU (by omega) xb (LocalLiftingRing.A.map_max Q.g (Q.S.cop.mem j)) (K.hY j))
  have hcomp : (xb.comp Q.g).comp Q.S.ι = xb.comp f := by rw [AlgHom.comp_assoc, Q.comp]
  have hex : ∀ y : Fin Q.n → B.R, ∃ ψ : Q.S.P.R →ₐ[OE E] B.R, (∀ j, y j ∈ maximalIdeal B.R) →
      ψ.comp Q.S.ι = φ ∧ ∀ j, ψ (Q.S.Y j) = e (K.Yu j) + y j := fun y => by
    by_cases h : ∀ j, y j ∈ maximalIdeal B.R
    · obtain ⟨ψ, ⟨h1, h2⟩, -⟩ := Q.S.cop.up B (fun _ => φ) (fun j => e (K.Yu j) + y j)
        fun j => add_mem (hYm j) (h j)
      exact ⟨ψ, fun _ => ⟨h1 (), h2⟩⟩
    · obtain ⟨ψ, -, -⟩ := Q.S.cop.up B (fun _ => φ) (fun j => e (K.Yu j)) hYm
      exact ⟨ψ, fun h' => absurd h' h⟩
  choose Ψ hΨ using hex
  have ballm : ∀ (c : ℕ), 1 ≤ c → ∀ y : Fin Q.n → B.R, (∀ j, w ^ c ∣ y j) →
      ∀ j, y j ∈ maximalIdeal B.R := fun c hc y hy j => by
    obtain ⟨d, hd⟩ := hy j
    rw [hd]
    exact Ideal.mul_mem_right _ _ (Ideal.pow_mem_of_mem _ hwm c (by omega))
  have hNr : ∀ (c : ℕ), 1 ≤ c → c ≤ 3 * b + 1 → ∀ y : Fin Q.n → B.R, (∀ j, w ^ c ∣ y j) →
      Near ϖ c N (xb.comp Q.g) (Ψ y) e := fun c h1 h2 y hy => by
    have hm := ballm c h1 y hy
    refine FramedDeformation.LinearPowerEstimate.nearY_all l E ϖ c N R₀ Q.n Q.S A B (xb.comp Q.g) (Ψ y) e K.Yu hU h1 (by omega)
      ?_ K.hY fun j => ?_
    · rw [(hΨ y hm).1, hcomp]; exact near_mono h2 hφ
    · rw [(hΨ y hm).2 j, add_sub_cancel_left]; exact mem_spanAlgebraMapPow_iff_dvd₂.2 (hw ▸ hy j)
  have est : ∀ k, 2 * b + 1 ≤ k → ∀ ψ ψ' : Q.S.P.R →ₐ[OE E] B.R,
      Near ϖ (2 * b + 1) N (xb.comp Q.g) ψ e → ψ.comp Q.S.ι = ψ'.comp Q.S.ι →
      (∀ j, w ^ k ∣ ψ' (Q.S.Y j) - ψ (Q.S.Y j)) → ∀ i, w ^ (k + b + 1) ∣
        (K.sg.map e *ᵥ fun q => ψ' (Q.F q)) i - (K.sg.map e *ᵥ fun q => ψ (Q.F q)) i +
        (K.Pj.map e *ᵥ fun j => ψ' (Q.S.Y j) - ψ (Q.S.Y j)) i -
        w ^ b * (ψ' (Q.S.Y i) - ψ (Q.S.Y i)) := fun k hk ψ ψ' hn hc hd i => by
    refine pow_dvd_mulVec_sub_add_sub w (K.sg.map e) (Matrix.of fun q j => ψ (Q.S.D j (Q.F q))) (K.Jm.map e) (K.Pj.map e)
      (fun q => ψ' (Q.F q)) (fun q => ψ (Q.F q)) (fun j => ψ' (Q.S.Y j) - ψ (Q.S.Y j)) b k hk hd
      (fun q => ?_) (fun q j => ?_) (fun i j => ?_) i
    · have := (hT l E R₀ Q.n Q.S B ψ ψ' (Ideal.span {w ^ k}) fd hc
        (fun j => Ideal.mem_span_singleton.2 (hd j)) (Q.F q)).2
      rw [Ideal.span_singleton_pow, Ideal.mem_span_singleton, ← pow_mul, mul_comm k 2] at this
      simpa [Matrix.mulVec, dotProduct] using this
    · have := mem_spanAlgebraMapPow_iff_dvd₂.1 (hn (Q.S.D j (Q.F q)) (K.Jm q j) (K.hJ q j))
      rw [hw] at this
      simpa using this
    · have := chart_map K e i j
      rwa [hw] at this
  have hcr : ∀ y : Fin Q.n → B.R, (∀ j, y j ∈ maximalIdeal B.R) → K.projectedCoordinate (Ψ y) e = K.Pj.map e *ᵥ y :=
    fun y hm => by
      unfold Cht.projectedCoordinate
      congr 1
      funext j
      rw [(hΨ y hm).2 j, add_sub_cancel_left]
  let Φ : (Fin Q.n → B.R) → Fin Q.n → B.R := fun y =>
    (K.sg.map e *ᵥ fun q => Ψ y (Q.F q)) + K.Pj.map e *ᵥ y - X
  have hH : ∀ k, 2 * b + 1 ≤ k → ∀ y y' : Fin Q.n → B.R, (∀ i, w ^ (2 * b + 1) ∣ y i) →
      (∀ i, w ^ k ∣ y' i - y i) →
      ∀ i, w ^ (k + b + 1) ∣ Φ y' i - Φ y i - w ^ b * (y' i - y i) := by
    intro k hk y y' hy hd i
    have hy' : ∀ j, w ^ (2 * b + 1) ∣ y' j := fun j => by
      have e1 : y' j = (y' j - y j) + y j := by ring
      rw [e1]
      exact dvd_add ((pow_dvd_pow w hk).trans (hd j)) (hy j)
    have hm := ballm _ (by omega) y hy
    have hm' := ballm _ (by omega) y' hy'
    have hd' : ∀ j, Ψ y' (Q.S.Y j) - Ψ y (Q.S.Y j) = y' j - y j := fun j => by
      rw [(hΨ y hm).2 j, (hΨ y' hm').2 j]; ring
    have h1 := est k hk (Ψ y) (Ψ y') (hNr _ (by omega) (by omega) y hy)
      (by rw [(hΨ y hm).1, (hΨ y' hm').1]) (fun j => by rw [hd']; exact hd j) i
    simp only [hd'] at h1
    have e2 : (K.Pj.map e *ᵥ fun j => y' j - y j) = K.Pj.map e *ᵥ y' - K.Pj.map e *ᵥ y :=
      Matrix.mulVec_sub _ _ _
    rw [e2] at h1
    simp only [Pi.sub_apply] at h1
    have e3 : Φ y' i - Φ y i - w ^ b * (y' i - y i) =
        (K.sg.map e *ᵥ fun q => Ψ y' (Q.F q)) i - (K.sg.map e *ᵥ fun q => Ψ y (Q.F q)) i +
        ((K.Pj.map e *ᵥ y') i - (K.Pj.map e *ᵥ y) i) - w ^ b * (y' i - y i) := by
      simp only [Φ, Pi.add_apply, Pi.sub_apply]; ring
    rw [e3]
    exact h1
  have h0 : ∀ i, w ^ (2 * b + 1 + b) ∣ Φ 0 i := fun i => by
    have hn := hNr (3 * b + 1) (by omega) le_rfl 0 (fun j => by simp)
    have hF : ∀ q, w ^ (3 * b + 1) ∣ Ψ 0 (Q.F q) := fun q => by
      have hg : Q.g (Q.F q) = 0 := by
        have : Q.F q ∈ RingHom.ker Q.g := by
          rw [Q.ker]; exact Ideal.subset_span ⟨q, rfl⟩
        exact this
      have := hn (Q.F q) 0 (by simp [hg])
      rw [map_zero, sub_zero] at this
      rw [← hw]
      exact mem_spanAlgebraMapPow_iff_dvd₂.1 this
    have hX' : w ^ (2 * b + 1 + b) ∣ X i := by
      rw [show 2 * b + 1 + b = 3 * b + 1 by omega, ← hw]
      exact mem_spanAlgebraMapPow_iff_dvd₂.1 (hX i)
    have t0 : ∀ i j, w ^ 0 ∣ (K.sg.map e) i j := fun i j => by simp
    have h1 := mv_dvd t0 hF i
    rw [zero_add, show 3 * b + 1 = 2 * b + 1 + b by omega] at h1
    simp only [Φ, Matrix.mulVec_zero, add_zero, Pi.sub_apply]
    exact dvd_sub h1 hX'
  obtain ⟨y, ⟨hy, hy0⟩, hyu⟩ := FramedDeformation.NewtonIdempotentLifting.newton_all l E B w (Fin Q.n) Φ (2 * b + 1) b dom hwm hw0 hH h0
  have hm := ballm _ (by omega) y hy
  refine ⟨Ψ y, ⟨(hΨ y hm).1, hNr _ (by omega) (by omega) y hy, ?_⟩, ?_⟩
  · rw [hcr y hm]
    exact sub_eq_zero.1 hy0
  · rintro ψ' ⟨h1, h2, h3⟩
    have hy' : ∀ j, w ^ (2 * b + 1) ∣ ψ' (Q.S.Y j) - e (K.Yu j) := fun j => by
      rw [← hw]
      exact mem_spanAlgebraMapPow_iff_dvd₂.1 (h2 (Q.S.Y j) (K.Yu j) (K.hY j))
    have hm' := ballm _ (by omega) _ hy'
    have hΨ' : Ψ (fun j => ψ' (Q.S.Y j) - e (K.Yu j)) = ψ' :=
      (Q.S.cop.up B (fun _ => φ) (fun j => e (K.Yu j) + (ψ' (Q.S.Y j) - e (K.Yu j)))
        fun j => add_mem (hYm j) (hm' j)).unique
        ⟨fun _ => (hΨ _ hm').1, (hΨ _ hm').2⟩ ⟨fun _ => h1, fun j => by ring⟩
    have hz : Φ (fun j => ψ' (Q.S.Y j) - e (K.Yu j)) = 0 := by
      simp only [Φ, hΨ']
      exact sub_eq_zero.2 h3
    have := hyu _ ⟨hy', hz⟩
    rw [← hΨ', this]
end FramedDeformation.ChartFixedPoints

end
end
section

namespace FramedDeformation.UltralimitQuotients

theorem newton_holds : FramedDeformation.UltralimitQuotients.Newton := FramedDeformation.NewtonIdempotentLifting.newton_all
theorem idem_holds : FramedDeformation.UltralimitQuotients.Idem := FramedDeformation.NewtonIdempotentLifting.idem_all
theorem nearY_holds : FramedDeformation.UltralimitQuotients.NearnessOnBaseAndVariables := FramedDeformation.LinearPowerEstimate.nearY_all
theorem fix_holds (hT : FramedDeformation.UltralimitQuotients.TaylorFirstOrderComplete) : FramedDeformation.UltralimitQuotients.Fix := FramedDeformation.ChartFixedPoints.fix_all hT

end FramedDeformation.UltralimitQuotients

end
