import Gln.Functoriality.SmallRank.GaloisRepresentations.LocalLiftingRings.Statement
import Gln.Functoriality.SmallRank.Algebra.PatchingAlgebra.Defs
import Gln.Functoriality.SmallRank.NumberFields.CharactersWithLocalConditions.InertiaLifting
import Gln.Functoriality.SmallRank.HeckeAlgebras.TaylorWilesSystems.AbstractAutomorphicData
import Gln.Reciprocity.RegularWeight.HeckeAlgebras.TaylorWilesLevel.PrincipalSeriesShape
import Gln.Reciprocity.RegularWeight.HeckeAlgebras.TaylorWilesLevel.CommonEigenvectors
import Gln.Reciprocity.RegularWeight.HeckeAlgebras.TaylorWilesLevel.GoodPlaces
import Gln.Reciprocity.RegularWeight.HeckeAlgebras.TaylorWilesLevel.LocalFactor
import Gln.Functoriality.SmallRank.PadicGroups.ParahoricTypes.LocalFieldParahorics
import Gln.Reciprocity.RegularWeight.HomologicalAlgebra.LevelCochains.FunctionSpaces
import Gln.Reciprocity.RegularWeight.HeckeAlgebras.TaylorWilesLevel.ChebotarevSplitPlaces
import Gln.Reciprocity.RegularWeight.HeckeAlgebras.TaylorWilesLevel.FreeModule
section

open scoped Matrix
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing IsLocalRing Filter

noncomputable section
namespace FramedDeformation.MatrixUltralimit

section Gen
variable {R : Type} [CommRing R] (I : Ideal R) (U : Ultrafilter ℕ)

theorem exists_adic_ultralimit [IsPrecomplete I R] (hfin : ∀ k, Finite (R ⧸ I ^ k)) (a : ℕ → R) :
    ∃ L, ∀ k, ∀ᶠ N in (U : Filter ℕ), L - a N ∈ I ^ k := by
  have h : ∀ n, ∃ b, ∀ᶠ N in (U : Filter ℕ), b - a N ∈ I ^ n := fun n => by
    have := hfin n
    obtain ⟨c, hc⟩ := (U.map fun N => Ideal.Quotient.mk (I ^ n) (a N)).eq_pure_of_finite
    obtain ⟨b, rfl⟩ := Ideal.Quotient.mk_surjective c
    have h1 : {Ideal.Quotient.mk (I ^ n) b} ∈ U.map fun N => Ideal.Quotient.mk (I ^ n) (a N) := by
      rw [hc]; simp
    exact ⟨b, Filter.mem_of_superset (Ultrafilter.mem_map.1 h1) fun N hN =>
      Ideal.Quotient.eq.1 (Eq.symm hN)⟩
  choose b hb using h
  obtain ⟨L, hL⟩ := prec_ex (I := I) b fun m n h => by
    obtain ⟨N, h1, h2⟩ := ((hb m).and (hb n)).exists
    simpa using sub_mem h1 (Ideal.pow_le_pow_right h h2)
  exact ⟨L, fun n => (hb n).mono fun N h => by simpa using sub_mem h (hL n)⟩

theorem lim_uniq [IsHausdorff I R] {a : ℕ → R} {x y : R} (hx : ∀ k, ∀ᶠ N in (U : Filter ℕ), x - a N ∈ I ^ k)
    (hy : ∀ k, ∀ᶠ N in (U : Filter ℕ), y - a N ∈ I ^ k) : x = y :=
  LocalLiftingRing.haus_eq (I := I) fun k => by
    obtain ⟨N, h1, h2⟩ := ((hx k).and (hy k)).exists
    simpa using sub_mem h1 h2

variable [IsPrecomplete I R] [IsHausdorff I R] (hfin : ∀ k, Finite (R ⧸ I ^ k))

def lf (a : ℕ → R) : R := Classical.choose (exists_adic_ultralimit I U hfin a)

theorem eventually_lf_sub_mem_pow (a : ℕ → R) (k : ℕ) : ∀ᶠ N in (U : Filter ℕ), lf I U hfin a - a N ∈ I ^ k :=
  Classical.choose_spec (exists_adic_ultralimit I U hfin a) k

theorem ultralimit_eq_of_eventually_sub_mem {a : ℕ → R} {x : R} (hx : ∀ k, ∀ᶠ N in (U : Filter ℕ), x - a N ∈ I ^ k) :
    lf I U hfin a = x := lim_uniq I U (eventually_lf_sub_mem_pow I U hfin a) hx

def lh : (ℕ → R) →+* R where
  toFun := lf I U hfin
  map_one' := ultralimit_eq_of_eventually_sub_mem I U hfin fun k => Filter.Eventually.of_forall fun N => by simp
  map_mul' := fun a b => ultralimit_eq_of_eventually_sub_mem I U hfin fun k => ((eventually_lf_sub_mem_pow I U hfin a k).and (eventually_lf_sub_mem_pow I U hfin b k)).mono
    fun N h => by
      have : lf I U hfin a * lf I U hfin b - (a * b) N =
          (lf I U hfin a - a N) * lf I U hfin b + a N * (lf I U hfin b - b N) := by simp; ring
      rw [this]
      exact add_mem (Ideal.mul_mem_right _ _ h.1) (Ideal.mul_mem_left _ _ h.2)
  map_zero' := ultralimit_eq_of_eventually_sub_mem I U hfin fun k => Filter.Eventually.of_forall fun N => by simp
  map_add' := fun a b => ultralimit_eq_of_eventually_sub_mem I U hfin fun k => ((eventually_lf_sub_mem_pow I U hfin a k).and (eventually_lf_sub_mem_pow I U hfin b k)).mono
    fun N h => by
      have : lf I U hfin a + lf I U hfin b - (a + b) N =
          (lf I U hfin a - a N) + (lf I U hfin b - b N) := by simp; ring
      rw [this]
      exact add_mem h.1 h.2

theorem lh_apply_eq_lf (a : ℕ → R) : lh I U hfin a = lf I U hfin a := rfl

theorem lh_const_eq_self (c : R) :
    lh I U hfin (fun _ => c) = c :=
  ultralimit_eq_of_eventually_sub_mem I U hfin fun k => Filter.Eventually.of_forall fun N => by simp

end Gen

section Mat
variable {R : Type} [CommRing R] (I : Ideal R) (U : Ultrafilter ℕ) [IsPrecomplete I R] [IsHausdorff I R]
  (hfin : ∀ k, Finite (R ⧸ I ^ k)) (d : ℕ)

def matrixUltralimitHom : (ℕ → Matrix (Fin d) (Fin d) R) →+* Matrix (Fin d) (Fin d) R where
  toFun A := Matrix.of fun i j => lh I U hfin fun n => A n i j
  map_one' := by
    ext i j
    exact lh_const_eq_self I U hfin _
  map_mul' A B := by
    ext i j
    simp only [Matrix.of_apply, Matrix.mul_apply]
    have : (fun n => (A * B) n i j) = ∑ k, (fun n => A n i k) * (fun n => B n k j) := by
      funext n; simp [Finset.sum_apply, Matrix.mul_apply, Pi.mul_apply]
    rw [this, map_sum]
    simp only [map_mul]
  map_zero' := by ext i j; exact lh_const_eq_self I U hfin 0
  map_add' A B := by
    ext i j
    exact map_add (lh I U hfin) (fun n => A n i j) (fun n => B n i j)

theorem matrixUltralimitHom_apply (A : ℕ → Matrix (Fin d) (Fin d) R) (i j : Fin d) :
    matrixUltralimitHom I U hfin d A i j = lf I U hfin fun n => A n i j := rfl

theorem matrixUltralimitHom_eq_of_eventually_eq (A : ℕ → Matrix (Fin d) (Fin d) R) (B : Matrix (Fin d) (Fin d) R)
    (h : ∀ᶠ n in (U : Filter ℕ), A n = B) : matrixUltralimitHom I U hfin d A = B := by
  ext i j
  exact ultralimit_eq_of_eventually_sub_mem I U hfin fun k => h.mono fun N hN => by simp [hN]

theorem matrixUltralimitHom_eq_zero_iff (A : ℕ → Matrix (Fin d) (Fin d) R) :
    matrixUltralimitHom I U hfin d A = 0 ↔ ∀ k, ∀ᶠ n in (U : Filter ℕ), ∀ i j, A n i j ∈ I ^ k := by
  constructor
  · intro h k
    refine Filter.eventually_all.2 fun i => Filter.eventually_all.2 fun j => ?_
    refine (eventually_lf_sub_mem_pow I U hfin (fun n => A n i j) k).mono fun N hN => ?_
    have h0 : lf I U hfin (fun n => A n i j) = 0 := by
      rw [← matrixUltralimitHom_apply, h]; rfl
    rw [h0, zero_sub, neg_mem_iff] at hN
    exact hN
  · intro h
    ext i j
    refine ultralimit_eq_of_eventually_sub_mem I U hfin fun k => (h k).mono fun N hN => ?_
    simpa using hN i j

end Mat
theorem finite_quotient_maximalIdeal_pow₄ {l : ℕ} [Fact l.Prime] {E : Cf l} (fd : FiniteDimensional ℚ_[l] E) (k : ℕ) :
    Finite (OE E ⧸ maximalIdeal (OE E) ^ k) :=
  PolarisedDeformation.ca2.fin_pow fd (integersCompleteLocal E fd) k

theorem exists_matrix_ultralimit (l : ℕ) [Fact l.Prime] (E : Cf l) (fd : FiniteDimensional ℚ_[l] E) (U : Ultrafilter ℕ) (d : ℕ) :
    ∃ Φ : (ℕ → Matrix (Fin d) (Fin d) (OE E)) →+* Matrix (Fin d) (Fin d) (OE E),
      (∀ A B, (∀ᶠ n in (U : Filter ℕ), A n = B) → Φ A = B) ∧
      ∀ A, Φ A = 0 ↔ ∀ k, ∀ᶠ n in (U : Filter ℕ), ∀ i j, A n i j ∈ maximalIdeal (OE E) ^ k := by
  haveI := complO' fd
  exact ⟨matrixUltralimitHom (maximalIdeal (OE E)) U (finite_quotient_maximalIdeal_pow₄ fd) d, fun A B h => matrixUltralimitHom_eq_of_eventually_eq _ U _ d A B h,
    fun A => matrixUltralimitHom_eq_zero_iff _ U _ d A⟩

end FramedDeformation.MatrixUltralimit
end
end
section

open scoped Matrix Topology
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing IsLocalRing Filter

noncomputable section
namespace FramedDeformation.EigenvalueLimit
variable {l : ℕ} [Fact l.Prime] {E : Cf l}

theorem norm_pow_max (fd : FiniteDimensional ℚ_[l] E) : ∃ ϖ : OE E, ‖(ϖ : Ql l)‖ < 1 ∧
    ∀ k, ∀ x ∈ maximalIdeal (OE E) ^ k, ‖(x : Ql l)‖ ≤ ‖(ϖ : Ql l)‖ ^ k := by
  obtain ⟨ϖ, h0, h1, h2⟩ := unif fd
  have hm : maximalIdeal (OE E) = Ideal.span {ϖ} := le_antisymm
    (fun o ho => Ideal.mem_span_singleton.2 (h2 o (mem_lam.1 ho)))
    ((Ideal.span_singleton_le_iff_mem _).2 (mem_lam.2 h1))
  refine ⟨ϖ, h1, fun k x hx => ?_⟩
  rw [hm, Ideal.span_singleton_pow, Ideal.mem_span_singleton] at hx
  obtain ⟨y, rfl⟩ := hx
  have : ((ϖ ^ k * y : OE E) : Ql l) = (ϖ : Ql l) ^ k * (y : Ql l) := by push_cast; rfl
  rw [this, norm_mul, norm_pow]
  exact mul_le_of_le_one_right (pow_nonneg (norm_nonneg _) _) (nle y)

theorem entries_tendsto (fd : FiniteDimensional ℚ_[l] E) (U : Ultrafilter ℕ) (a : ℕ → OE E) (b : OE E)
    (h : ∀ k, ∀ᶠ n in (U : Filter ℕ), a n - b ∈ maximalIdeal (OE E) ^ k) :
    Tendsto (fun n => ((a n : OE E) : Ql l)) (U : Filter ℕ) (𝓝 (b : Ql l)) := by
  obtain ⟨ϖ, h1, h2⟩ := norm_pow_max fd
  rw [Metric.tendsto_nhds]
  intro ε hε
  obtain ⟨k, hk⟩ := exists_pow_lt_of_lt_one hε h1
  refine (h k).mono fun n hn => ?_
  rw [dist_eq_norm]
  have : ((a n : Ql l) - b) = ((a n - b : OE E) : Ql l) := by push_cast; rfl
  rw [this]
  exact (h2 k _ hn).trans_lt hk

theorem eigLim (l : ℕ) [Fact l.Prime] (E : Cf l) (fd : FiniteDimensional ℚ_[l] E) (U : Ultrafilter ℕ) (d : ℕ)
    (Φ : (ℕ → Matrix (Fin d) (Fin d) (OE E)) →+* Matrix (Fin d) (Fin d) (OE E))
    (h1 : ∀ A B, (∀ᶠ n in (U : Filter ℕ), A n = B) → Φ A = B)
    (h2 : ∀ A, Φ A = 0 ↔ ∀ k, ∀ᶠ n in (U : Filter ℕ), ∀ i j, A n i j ∈ maximalIdeal (OE E) ^ k)
    (A : ℕ → Matrix (Fin d) (Fin d) (OE E)) (lam : ℕ → Ql l) (c : Fin d → Ql l) (hc : c ≠ 0)
    (hev : ∀ᶠ n in (U : Filter ℕ), (A n).map ((↑) : OE E → Ql l) *ᵥ c = lam n • c) :
    ∃ μ, Tendsto lam (U : Filter ℕ) (𝓝 μ) ∧ (Φ A).map ((↑) : OE E → Ql l) *ᵥ c = μ • c := by
  set B := Φ A
  have hz : Φ (A - fun _ => B) = 0 := by
    rw [map_sub, h1 (fun _ => B) B (Eventually.of_forall fun _ => rfl), sub_self]
  have hk := (h2 _).1 hz
  have hent : ∀ i j, Tendsto (fun n => ((A n i j : OE E) : Ql l)) (U : Filter ℕ) (𝓝 (B i j : Ql l)) :=
    fun i j => entries_tendsto fd U _ _ fun k => (hk k).mono fun n hn => by simpa using hn i j
  have hv : ∀ i, Tendsto (fun n => ((A n).map ((↑) : OE E → Ql l) *ᵥ c) i) (U : Filter ℕ)
      (𝓝 ((B.map ((↑) : OE E → Ql l) *ᵥ c) i)) := fun i => by
    simp only [Matrix.mulVec, dotProduct, Matrix.map_apply]
    exact tendsto_finsetSum _ fun j _ => (hent i j).mul_const _
  obtain ⟨i0, hi0'⟩ := Function.ne_iff.1 hc
  have hi0 : c i0 ≠ 0 := by simpa using hi0'
  set μ := (B.map ((↑) : OE E → Ql l) *ᵥ c) i0 / c i0
  have hlam : Tendsto lam (U : Filter ℕ) (𝓝 μ) := by
    refine ((hv i0).div_const (c i0)).congr' (hev.mono fun n hn => ?_)
    show ((A n).map ((↑) : OE E → Ql l) *ᵥ c) i0 / c i0 = lam n
    rw [hn, Pi.smul_apply, smul_eq_mul, mul_div_assoc, div_self hi0, mul_one]
  refine ⟨μ, hlam, funext fun i => ?_⟩
  refine tendsto_nhds_unique (hv i) ?_
  refine (hlam.mul_const (c i)).congr' (hev.mono fun n hn => ?_)
  show lam n * c i = ((A n).map ((↑) : OE E → Ql l) *ᵥ c) i
  rw [hn, Pi.smul_apply, smul_eq_mul]

end FramedDeformation.EigenvalueLimit
end
end
section

open scoped NumberField Pointwise Classical
open IsDedekindDomain CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing Polynomial

noncomputable section
namespace FramedDeformation.CongruentOneLimit

abbrev qc (k : Fld) (P : Ideal Zb) : ℕ := Nat.card (𝓞 k ⧸ P.under (𝓞 k))

theorem qc_mod {k : Fld} {P : Ideal Zb} [P.IsPrime] {N : ℕ} (hN : (N : Zb) ∉ P) {φ : G}
    (hφ : IsFrob k P φ) (hc : φ ∈ Gal (cyc N)) (q1 : 1 ≤ qc k P) : qc k P ≡ 1 [MOD N] := by
  have hN0 : N ≠ 0 := by rintro rfl; simp at hN
  have : NeZero N := ⟨hN0⟩
  obtain ⟨ζ, hζ⟩ := HasEnoughRootsOfUnity.exists_primitiveRoot Qb N
  let y : Zb := ⟨ζ, IsIntegral.of_pow (Nat.pos_of_ne_zero hN0) (hζ.pow_eq_one ▸ isIntegral_one)⟩
  have hy : y ^ N = 1 := NumberField.RingOfIntegers.ext (by
    simp only [map_pow, map_one]; exact hζ.pow_eq_one)
  have hfix : φ • y = y := NumberField.RingOfIntegers.ext (by
    rw [CharactersWithLocalConditions.coe_smul]; exact mem_Gal_cyc.1 hc ζ hζ.pow_eq_one)
  have hyP : y ∉ P := fun h => by
    have h1 : y ^ N ∈ P := P.pow_mem_of_mem h _ (Nat.pos_of_ne_zero hN0)
    rw [hy] at h1
    exact (Ideal.IsPrime.ne_top ‹P.IsPrime›) ((Ideal.eq_top_iff_one _).2 h1)
  have hd : y ^ qc k P - y ∈ P := by
    have := hφ.2 y
    rw [hfix] at this
    simpa using P.neg_mem this
  have e : y ^ qc k P = y := kummer_eq hN hyP
    (by rw [← pow_mul, mul_comm, pow_mul, hy, one_pow]) hd
  have e' : ζ ^ qc k P = ζ := congrArg (fun x : Zb => (x : Qb)) e
  have z0 : ζ ≠ 0 := hζ.ne_zero hN0
  have e2 : ζ ^ (qc k P - 1) = 1 := by
    apply mul_right_cancel₀ z0
    rw [one_mul, ← pow_succ, Nat.sub_add_cancel q1]
    exact e'
  exact ((Nat.modEq_iff_dvd' q1).2 ((hζ.pow_eq_one_iff_dvd _).1 e2)).symm

theorem fin_res (k : Fld) [NumberField k] (P : Ideal Zb) [P.IsMaximal] : Finite (𝓞 k ⧸ P.under (𝓞 k)) :=
  Ideal.finiteQuotientOfFreeOfNeBot _ (under_ne_bot k P)

theorem qc_le {F L : Fld} [NumberField L] {P : Ideal Zb} [P.IsMaximal] {φ : G}
    (hφ : IsFrob F P φ) (hL : φ ∈ Gal L) (q1 : 1 < qc F P) : qc L P ≤ qc F P := by
  have := fin_res L P
  letI := Ideal.Quotient.field (P.under (𝓞 L))
  let _ := Fintype.ofFinite (𝓞 L ⧸ P.under (𝓞 L))
  have hroot : ∀ t : 𝓞 L ⧸ P.under (𝓞 L), t ^ qc F P = t := by
    intro t
    obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective t
    rw [← map_pow, Ideal.Quotient.eq, Ideal.under, Ideal.mem_comap, map_sub, map_pow]
    have := hφ.2 (algebraMap (𝓞 L) Zb x)
    rw [smul_alg hL] at this
    simpa using P.neg_mem this
  have h0 : (X ^ qc F P - X : (𝓞 L ⧸ P.under (𝓞 L))[X]) ≠ 0 := FiniteField.X_pow_card_sub_X_ne_zero _ q1
  have := Polynomial.card_le_degree_of_subset_roots (p := (X ^ qc F P - X : (𝓞 L ⧸ P.under (𝓞 L))[X]))
    (Z := Finset.univ) (fun t _ => by
      rw [Polynomial.mem_roots h0, IsRoot, eval_sub, eval_pow, eval_X, hroot, sub_self])
  rw [FiniteField.X_pow_card_sub_X_natDegree_eq _ q1, Finset.card_univ] at this
  rw [qc, Nat.card_eq_fintype_card]; exact this

theorem qc_ge {F L : Fld} [NumberField L] (hFL : F ≤ L) (P : Ideal Zb) [P.IsMaximal] :
    qc F P ≤ qc L P := by
  let fF := Ideal.quotientMap P (algebraMap (𝓞 F) Zb) (le_refl (P.under (𝓞 F)))
  let fL := Ideal.quotientMap P (algebraMap (𝓞 L) Zb) (le_refl (P.under (𝓞 L)))
  have iF : Function.Injective fF := Ideal.quotientMap_injective
  have hsub : Set.range fF ⊆ Set.range fL := by
    rintro _ ⟨t, rfl⟩
    obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective t
    obtain ⟨y, hy⟩ := exists_alg (k := L) (algebraMap (𝓞 F) Zb x)
      (hFL (by rw [coe_alg]; exact ((x : F)).2))
    exact ⟨Ideal.Quotient.mk _ y, by simp only [fL, fF, Ideal.quotientMap_mk, hy]⟩
  have := fin_res L P
  calc qc F P = Nat.card (Set.range fF) := Nat.card_congr (Equiv.ofInjective fF iF)
    _ ≤ Nat.card (Set.range fL) := Nat.card_mono (Set.toFinite _) hsub
    _ ≤ qc L P := Nat.card_le_card_of_surjective _ Set.rangeFactorization_surjective

theorem one_lt_qc (k : Fld) [NumberField k] (P : Ideal Zb) [P.IsMaximal] : 1 < qc k P := by
  have := fin_res k P
  have : Nontrivial (𝓞 k ⧸ P.under (𝓞 k)) := Ideal.Quotient.nontrivial_iff.2 (under_max k P).ne_top
  exact Finite.one_lt_card

theorem frob_up {F L : Fld} [NumberField F] [NumberField L] (hFL : F ≤ L) {P : Ideal Zb} [P.IsMaximal]
    {φ : G} (hφ : IsFrob F P φ) (hL : φ ∈ Gal L) : qc L P = qc F P ∧ IsFrob L P φ := by
  have e : qc L P = qc F P := le_antisymm (qc_le hφ hL (one_lt_qc F P)) (qc_ge hFL P)
  exact ⟨e, hL, fun x => by rw [show Nat.card (𝓞 L ⧸ P.under (𝓞 L)) = qc F P from e]; exact hφ.2 x⟩

theorem same_of_ov' {L : Fld} [NumberField L] {w : TameTaylorWilesSystems.Pl L} {P P' : Ideal Zb} (o : TameTaylorWilesSystems.Ov w P)
    (o' : TameTaylorWilesSystems.Ov w P') : Same L P P' := by
  have := o.1; have := o'.1
  exact trans_primes L P P' (o.2.trans o'.2.symm)

theorem goodPlace_of_loc_le_gal {F L : Fld} [NumberField L] {T : Finset (Ideal Zb)} (le : F ≤ L) {w : TameTaylorWilesSystems.Pl L} {P : Ideal Zb}
    (o : TameTaylorWilesSystems.Ov w P) (ho : PolarisedDeformation.GreenbergWilesCohomology.Out F T P) (hs : loc F P ≤ Gal L) : TameTaylorWilesSystems.Gd F T w := by
  intro P' o'
  obtain ⟨g, hg, rfl⟩ := same_of_ov' o o'
  have hgF : g ∈ Gal F := Gal_anti le hg
  refine ⟨fun P0 h0 n => ho P0 h0 ?_, ?_⟩
  · obtain ⟨h, hh, e⟩ := n
    exact ⟨g⁻¹ * h, mul_mem (inv_mem hgF) hh, by rw [mul_smul, ← e, inv_smul_smul]⟩
  rintro h ⟨h1, h2⟩
  have h2' : h ∈ Gal F := h2
  have h4 : g⁻¹ * h * g ∈ Gal F := mul_mem (mul_mem (inv_mem hgF) h2') hgF
  have h3 : g⁻¹ * h * g ∈ loc F P :=
    ⟨MulAction.mem_stabilizer_iff.2 (by
      rw [mul_smul, mul_smul, MulAction.mem_stabilizer_iff.1 h1, inv_smul_smul]), h4⟩
  have := mul_mem (mul_mem hg (hs h3)) (inv_mem hg)
  simpa [mul_assoc] using this

theorem norm_nat_sub_one {l : ℕ} [Fact l.Prime] {N k : ℕ} (h : N ≡ 1 [MOD l ^ k]) (hN : 1 ≤ N) :
    ‖(N : Ql l) - 1‖ ≤ (l : ℝ) ^ (-(k : ℤ)) := by
  have e : (N : Ql l) - 1 = (((((N - 1 : ℕ) : ℤ)) : ℚ_[l]) : Ql l) := by
    simp [Nat.cast_sub hN]
  rw [e, PadicAlgCl.norm_extends, Padic.norm_int_le_pow_iff_dvd]
  have : l ^ k ∣ N - 1 := (Nat.modEq_iff_dvd' hN).1 h.symm
  exact_mod_cast this

theorem tendsto_one {l : ℕ} [Fact l.Prime] (N : ℕ → ℕ) (h : ∀ n, N n ≡ 1 [MOD l ^ (n + 2)])
    (h1 : ∀ n, 1 ≤ N n) (j : ℕ) :
    Filter.Tendsto (fun n => ((N n : Ql l)) ^ j) Filter.atTop (nhds 1) := by
  have hl : (1 : ℝ) < l := by exact_mod_cast (Fact.out : l.Prime).one_lt
  have hr0 : (0 : ℝ) ≤ (l : ℝ)⁻¹ := inv_nonneg.2 (by linarith)
  have hr1 : (l : ℝ)⁻¹ < 1 := inv_lt_one_of_one_lt₀ hl
  have t : Filter.Tendsto (fun n => (N n : Ql l)) Filter.atTop (nhds 1) := by
    rw [tendsto_iff_norm_sub_tendsto_zero]
    refine squeeze_zero (fun n => norm_nonneg _) (fun n => ?_)
      (tendsto_pow_atTop_nhds_zero_of_lt_one hr0 hr1)
    refine (norm_nat_sub_one (h n) (h1 n)).trans ?_
    rw [zpow_neg, zpow_natCast, ← inv_pow]
    exact pow_le_pow_of_le_one hr0 hr1.le (by omega)
  simpa using t.pow j

end FramedDeformation.CongruentOneLimit
end
end
section

open scoped NumberField Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing Filter

noncomputable section
namespace FramedDeformation.TaylorWilesPlaces₂

theorem key {l : ℕ} [Fact l.Prime] {E : Cf l} {m : ℕ} (D : GlobalLiftingData l E m) [NumberField D.L] {q : ℕ} (Q : TaylorWilesPrimes q)
    (n : ℕ) (hD : D.Ok) (hQ : Q.Ok l n D.F D.L D.T) (i : Fin q) :
    TameTaylorWilesSystems.Gd D.F D.T (FramedDeformation.DefiniteUnitaryForms.taylorWilesPlace (D := D) Q i) ∧ TameTaylorWilesSystems.Ov (FramedDeformation.DefiniteUnitaryForms.taylorWilesPlace (D := D) Q i) (Q.P i) ∧
      IsFrob D.L (Q.P i) (Q.φ i) ∧ Q.φ i ∈ Gal D.L ∧
      Ideal.absNorm (FramedDeformation.DefiniteUnitaryForms.taylorWilesPlace (D := D) Q i).asIdeal ≡ 1 [MOD l ^ (n + 2)] ∧
      1 ≤ Ideal.absNorm (FramedDeformation.DefiniteUnitaryForms.taylorWilesPlace (D := D) Q i).asIdeal := by
  have hFL : D.F ≤ D.L := hD.cm.le
  have := hD.cm.tr.1
  have := nf D.F
  have := hQ.max i
  have ov : TameTaylorWilesSystems.Ov (FramedDeformation.DefiniteUnitaryForms.taylorWilesPlace (D := D) Q i) (Q.P i) :=
    Classical.epsilon_spec (p := fun w : TameTaylorWilesSystems.Pl D.L => TameTaylorWilesSystems.Ov w (Q.P i)) ⟨placeUnderMaximalIdeal₃ D.L (Q.P i), hQ.max i, rfl⟩
  have hfrob := hQ.frob i
  have hloc : Q.φ i ∈ AutomorphyLiftingStatement.loc D.F (Q.P i) := ⟨frob_Dec hfrob, hfrob.1⟩
  have hs := hQ.split i hloc
  obtain ⟨e, hfL⟩ := FramedDeformation.CongruentOneLimit.frob_up hFL hfrob hs.1
  have hl : (l : Zb) ∉ Q.P i := hD.ell _ (hQ.max i) (hQ.out i)
  have hN : ((l ^ (n + 2) : ℕ) : Zb) ∉ Q.P i := by
    push_cast
    exact fun h => hl (Ideal.IsPrime.mem_of_pow_mem inferInstance _ h)
  have hmod := FramedDeformation.CongruentOneLimit.qc_mod hN hfrob hs.2 (FramedDeformation.CongruentOneLimit.one_lt_qc D.F (Q.P i)).le
  have hn : Ideal.absNorm (FramedDeformation.DefiniteUnitaryForms.taylorWilesPlace (D := D) Q i).asIdeal = FramedDeformation.CongruentOneLimit.qc D.L (Q.P i) := by
    rw [← ov.2, Ideal.absNorm_apply, Submodule.cardQuot_apply]
  refine ⟨FramedDeformation.CongruentOneLimit.goodPlace_of_loc_le_gal hFL ov (hQ.out i) fun g hg => (hQ.split i hg).1, ov, hfL, hs.1, ?_, ?_⟩
  · rw [hn, e]; exact hmod
  · rw [hn, e]; exact (FramedDeformation.CongruentOneLimit.one_lt_qc D.F (Q.P i)).le

theorem taylor_wiles_places_good : FramedDeformation.FormsPushforward.T.TaylorWilesPlacesGood := by
  intro l _ E m D _ q Q hD hQ n i
  obtain ⟨h1, h2, h3, h4, -, -⟩ := key D (Q n) n hD (hQ n) i
  refine ⟨h1, h2, h3, h4, fun j i' => ?_⟩
  exact FramedDeformation.CongruentOneLimit.tendsto_one _ (fun n => (key D (Q n) n hD (hQ n) (i' n)).2.2.2.2.1)
    (fun n => (key D (Q n) n hD (hQ n) (i' n)).2.2.2.2.2) j

end FramedDeformation.TaylorWilesPlaces₂
end
end
section

namespace FramedDeformation.UltralimitStatements

theorem mLim_holds : FramedDeformation.FormsPushforward.T.MatrixUltralimitExists := fun l _ E fd U d => FramedDeformation.MatrixUltralimit.exists_matrix_ultralimit l E fd U d

theorem smulTop_holds : FramedDeformation.FormsPushforward.T.SmulTop := FramedDeformation.CommonEigenvectorCharacter.smulTop_iff

theorem charOf_holds : FramedDeformation.FormsPushforward.T.CharOf := FramedDeformation.CommonEigenvectorCharacter.charOf

theorem eigLim_holds : FramedDeformation.FormsPushforward.T.EigLim := fun l _ E fd U d Φ h1 h2 A lam c hc hev =>
  FramedDeformation.EigenvalueLimit.eigLim l E fd U d Φ h1 h2 A lam c hc hev

theorem taylorWilesPlacesGood_holds : FramedDeformation.FormsPushforward.T.TaylorWilesPlacesGood := FramedDeformation.TaylorWilesPlaces₂.taylor_wiles_places_good

end FramedDeformation.UltralimitStatements

end
section

open scoped Matrix Classical NumberField
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing IsLocalRing NumberField Filter IsDedekindDomain
open PolarisedDeformation hiding IsAttachedIntegerExponent hp hf Rg Known Out Res
open AutomorphyLifting.E (IsAttachedHalfExponent hf)
open AutomorphicRepresentationsGL (Cusp)

noncomputable section
namespace FramedDeformation.FormComparisonAssembly
open FramedDeformation.DefiniteUnitaryForms FramedDeformation.AuxiliaryLevelStatements FramedDeformation.DefiniteLevelStatements FramedDeformation.LevelCoinductionStatements FramedDeformation.LevelFunctionStatements FramedDeformation.LevelFormCongruence

theorem formComparison_of (hB : FramedDeformation.LevelFunctionStatements.T.Bas) (hL : FramedDeformation.LevelFunctionStatements.T.Lvl) (hTC : FramedDeformation.LevelCoinductionStatements.T.TrivCoh) :
    FramedDeformation.FormComparisonStatements.T.BaseLevelFormsComparison := by
  intro l _ E m D _ C iw ι wt R' q Q _ 𝒜 bA n H ϖ e b k hD hm hQ hdec hlev hϖ he hle hk hkb hbn A _ σA hs hker nd
  intro M₀ _ _ ρ₀ e₀ hCc hXz0 hρ
  obtain ⟨hfix, hXi, hXz, hop⟩ :=
    hL l E m D C iw ι wt R' q Q 𝒜 bA n H ϖ e b k hD hm hQ hdec hlev hϖ he hle hk hkb hbn A σA hs hker nd
  obtain ⟨d, bs, hli, hsp, hbc⟩ := hB l E m D C iw ι wt R' 𝒜 hD hm
  obtain ⟨hliA, hspA⟩ := hbc A (σA.comp MvPowerSeries.C)
  have hliA' : LinearIndependent A fun i => pfH (σA.comp MvPowerSeries.C) (bs i) := hliA
  have hspA' : Submodule.span A (Set.range fun i => pfH (G := 𝒜.Γ) (ι := 𝒜.ι₀) (σA.comp MvPowerSeries.C) (bs i)) =
      TameTaylorWilesSystems.AlgebraicForms₃ 𝒜.Δ 𝒜.U (fun g => (𝒜.τ g).map (σA.comp MvPowerSeries.C)) := hspA
  let Φ : M₀ →+ (𝒜.Γ → 𝒜.ι₀ → A) :=
    { toFun := fun y => fnOf nd (e₀ y : nd.N)
      map_zero' := by rw [map_zero]; rfl
      map_add' := fun y y' => by rw [map_add, Submodule.coe_add]; rfl }
  have hΦi : Function.Injective Φ := fun y y' h => by
    apply e₀.injective; apply Subtype.ext; exact Subtype.ext h
  have hΦr : ∀ y, Φ y ∈ Submodule.span A (Set.range fun i => pfH (σA.comp MvPowerSeries.C) (bs i)) := fun y => by
    rw [hspA']; exact (hfix _).1 (e₀ y).2
  have hΦs : ∀ x ∈ Submodule.span A (Set.range fun i => pfH (σA.comp MvPowerSeries.C) (bs i)), ∃ y, Φ y = x := by
    intro x hx
    rw [hspA'] at hx
    have hx' : x ∈ FormsOfLevelOverRing 𝒜 Q (σA.comp MvPowerSeries.C) := ⟨hx.1, fun u hu z => hx.2 u (Subgroup.mem_inf.1 hu).1 z⟩
    let v : nd.N := (⟨x, hx'⟩ : FormsOfLevelOverRing 𝒜 Q (σA.comp MvPowerSeries.C))
    have hv : v ∈ NormFunctor.fixedVectors₂ nd.rho (NormFunctor.MaximalCompactAtQ (taylorWilesPlace (D := D) Q) m) := (hfix v).2 hx
    refine ⟨e₀.symm ⟨v, hv⟩, ?_⟩
    show fnOf nd ((e₀ (e₀.symm ⟨v, hv⟩) : nd.N)) = x
    rw [AddEquiv.apply_symm_apply]; rfl
  have hsA : ∀ (a : A) (v : nd.N), fnOf nd ((MvPolynomial.C a : MvPolynomial (PlacesAwayFromTaylorWiles D Q) A) • v) = a • fnOf nd v := by
    intro a v
    show ((nd.act (MvPolynomial.C a) v : FormsOfLevelOverRing 𝒜 Q (σA.comp MvPowerSeries.C)) : 𝒜.Γ → 𝒜.ι₀ → A) = _
    rw [← MvPolynomial.algebraMap_eq, AlgHom.commutes]; rfl
  have hΦC : ∀ (a : A) y, Φ (((MvPolynomial.C : MvPolynomial (PlacesAwayFromTaylorWiles D Q) A →+* MvPolynomial (Fin q × Fin m) _).comp
      MvPolynomial.C) a • y) = a • Φ y := by
    intro a y
    show fnOf nd ((e₀ ((MvPolynomial.C (MvPolynomial.C a) : MvPolynomial (Fin q × Fin m) (MvPolynomial (PlacesAwayFromTaylorWiles D Q) A)) • y) : nd.N)) = _
    rw [hCc, Submodule.coe_smul, hsA]; rfl
  have hT : ∀ x v (hv : v ∈ M0 𝒜) y, Φ y = pfH (σA.comp MvPowerSeries.C) v →
      Φ (phiA E q m (PlacesAwayFromTaylorWiles D Q) σA (MvPolynomial.X x) • y) =
        pfH (σA.comp MvPowerSeries.C) ((bA.act (bA.e (MvPolynomial.X x)) ⟨v, hv⟩ : M0 𝒜) : 𝒜.Γ → 𝒜.ι₀ → OE E) := by
    intro x v hv y hy
    cases x with
    | inl i =>
      have e1 : phiA E q m (PlacesAwayFromTaylorWiles D Q) σA (MvPolynomial.X (Sum.inl i)) = MvPolynomial.C (MvPolynomial.X i) := by
        simp [phiA]
      rw [e1, bA.eX i ⟨v, hv⟩]
      show fnOf nd ((e₀ ((MvPolynomial.C (MvPolynomial.X i) : MvPolynomial (Fin q × Fin m) (MvPolynomial (PlacesAwayFromTaylorWiles D Q) A)) • y) : nd.N)) = _
      rw [hCc, Submodule.coe_smul]
      have h1 := hXi i _ (e₀ y).2
      have h2 := hop (frobeniusPlace i.1) 1 (Or.inl ⟨i, rfl, rfl⟩) v hv
      change fnOf nd (nd.act (MvPolynomial.X i) (e₀ y : nd.N)) = TameTaylorWilesSystems.pf (σA.comp MvPowerSeries.C) (opT 𝒜 (frobeniusPlace i.1) 1 v)
      rw [h1, h2]
      change _ = TameTaylorWilesSystems.hk 𝒜.U 𝒜.U _ _ (pfH (σA.comp MvPowerSeries.C) v)
      rw [← hy]; rfl
    | inr z =>
      have e1 : phiA E q m (PlacesAwayFromTaylorWiles D Q) σA (MvPolynomial.X (Sum.inr z)) = MvPolynomial.X z := by
        simp [phiA]
      rw [e1, bA.eE z ⟨v, hv⟩]
      show fnOf nd ((e₀ ((MvPolynomial.X z : MvPolynomial (Fin q × Fin m) (MvPolynomial (PlacesAwayFromTaylorWiles D Q) A)) • y) : nd.N)) = _
      rw [hXz0, hXz z _ (e₀ y).2]
      change _ = TameTaylorWilesSystems.pf (σA.comp MvPowerSeries.C) (opT 𝒜 (taylorWilesPlace (D := D) Q z.1) (z.2.val + 1) v)
      rw [hop (taylorWilesPlace (D := D) Q z.1) (z.2.val + 1) (Or.inr ⟨z, rfl, rfl⟩) v hv]
      change _ = TameTaylorWilesSystems.hk 𝒜.U 𝒜.U _ _ (pfH (σA.comp MvPowerSeries.C) v)
      rw [← hy]; rfl
  have hϖm : ϖ ∈ maximalIdeal (OE E) := LocalLiftingRing.mem_lam.2 hϖ.1
  have hrb : ∀ r ≤ k, r ≤ e * b := fun r hr => hr.trans (hkb.trans (Nat.le_mul_of_pos_left b he))
  have hIr : ∀ r ≤ k, ∀ o, (σA.comp MvPowerSeries.C) o ∈ (NormFunctor.augmentationSupMaximalPow E (q * 1) r).map σA ↔
      o ∈ maximalIdeal (OE E) ^ r :=
    fun r hr o => LevelRingSurjectionMod.C_mem_iff hs hϖm hk (hrb r hr) hker o
  refine ⟨fun j => ?_, fun r hr j f => ?_⟩
  · obtain ⟨hH0, hHj, -, -⟩ := hTC _ M₀ ρ₀ (((NormFunctor.augmentationSupMaximalPow E (q * 1) 1).map σA).map
        ((MvPolynomial.C : MvPolynomial (PlacesAwayFromTaylorWiles D Q) A →+* MvPolynomial (Fin q × Fin m) _).comp MvPolynomial.C))
    cases j with
    | zero =>
      obtain ⟨eH⟩ := hH0
      have key := AnnihilatorQuotientEquiv.h0_equiv hli hliA' hΦi hΦs hΦr hΦC (I := maximalIdeal (OE E))
        (fun o => by rw [hIr 1 hk o, pow_one]) (LevelRingSurjectionMod.surj_mod hs 1)
      rw [hsp] at key
      obtain ⟨e2⟩ := key
      exact ⟨eH.toEquiv.trans e2⟩
    | succ j =>
      have := hHj (j + 1) (Nat.succ_pos j)
      exact ⟨Equiv.mk (fun _ => PUnit.unit) (fun _ => 0) (fun _ => Subsingleton.elim _ _) (fun _ => rfl)⟩
  · obtain ⟨-, -, hA0, hAj⟩ := hTC _ M₀ ρ₀ (((NormFunctor.augmentationSupMaximalPow E (q * 1) r).map σA).map
        ((MvPolynomial.C : MvPolynomial (PlacesAwayFromTaylorWiles D Q) A →+* MvPolynomial (Fin q × Fin m) _).comp MvPolynomial.C))
    cases j with
    | succ j =>
      rw [hAj (j + 1) (Nat.succ_pos j)]
      exact ⟨fun _ => Or.inl (Nat.succ_ne_zero j), fun _ => Set.mem_univ _⟩
    | zero =>
      rw [hA0]
      let Tf : (𝒜.Γ → 𝒜.ι₀ → OE E) → (𝒜.Γ → 𝒜.ι₀ → OE E) := fun w =>
        if h : w ∈ M0 𝒜 then ((bA.act (bA.e f) ⟨w, h⟩ : M0 𝒜) : 𝒜.Γ → 𝒜.ι₀ → OE E) else 0
      have hTfv : ∀ w (h : w ∈ M0 𝒜), Tf w = ((bA.act (bA.e f) ⟨w, h⟩ : M0 𝒜) : 𝒜.Γ → 𝒜.ι₀ → OE E) :=
        fun w h => dif_pos h
      have key := AnnihilatorQuotientEquiv.ann_iff (pushforward_smul_ringHom (σA.comp MvPowerSeries.C)) hli hliA' hΦi hΦs hΦr hΦC
        (hIr r hr) (phiA E q m (PlacesAwayFromTaylorWiles D Q) σA f) Tf
        (fun w hw => by
          rw [hsp] at hw ⊢; rw [hTfv w hw]; exact (bA.act (bA.e f) ⟨w, hw⟩).2)
        (fun w hw y hy => by
          rw [hsp] at hw
          rw [hTfv w hw]
          exact cong bA σA Φ _ r (fun v hv => IdealSmulMembership.map_mem_span_range_of_semilinear (pushforward_smul_ringHom _) (by rw [hsp]; exact hv))
            hΦC hT f w hw y hy)
      rw [key, hsp]
      unfold K0
      constructor
      · intro h; refine Or.inr fun v => ?_
        rw [Submodule.mem_smul_top_iff, ← hTfv v.1 v.2]; exact h v.1 v.2
      · rintro (h | h)
        · exact absurd rfl h
        · intro w hw; rw [hTfv w hw, ← Submodule.mem_smul_top_iff]; exact h ⟨w, hw⟩

end FramedDeformation.FormComparisonAssembly
end
end
section

open scoped Matrix Classical NumberField
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing IsLocalRing NumberField

set_option linter.unusedSectionVars false
noncomputable section
namespace FramedDeformation.FixedFormsProduct
open FramedDeformation.DefiniteUnitaryForms FramedDeformation.AuxiliaryLevelStatements FramedDeformation.LevelCoinductionStatements FramedDeformation.LevelFunctionStatements FramedDeformation.LevelProjectionHom

section gen
variable {Γ ι A : Type} [Group Γ] [Fintype ι] [CommRing A]
theorem tau_prod (τ : Γ → Matrix ι ι A) : ∀ (L : List Γ), (∀ a ∈ L, ∀ g, τ (g * a) = τ g) → ∀ g, τ (g * L.prod) = τ g
  | [], _, g => by simp
  | a :: t, h, g => by
    rw [List.prod_cons, ← mul_assoc, tau_prod τ t (fun b hb => h b (List.mem_cons_of_mem a hb)) (g * a),
      h a List.mem_cons_self g]
end gen

variable {l : ℕ} [Fact l.Prime] {m : ℕ} {E : Cf l} {D : GlobalLiftingData l E m} [NumberField D.L] {C : LocalRepCondition l m} {iw : Prop}
  {ι : Ql l ≃+* ℂ} {wt : (D.L →+* ℂ) → Fin m → ℤ} {R' : Rep m (Ol l)} {𝒜 : DefiniteAutomorphicForms E D C iw ι wt R'} {q : ℕ}
  {Q : TaylorWilesPrimes q}

theorem tau_prI (hg : ∀ i, TameTaylorWilesSystems.Gd D.F D.T (taylorWilesPlace (D := D) Q i)) (g : 𝒜.Γ) (k : NormFunctor.GQ (taylorWilesPlace (D := D) Q) m) :
    𝒜.τ (g * prI 𝒜 Q k) = 𝒜.τ g := by
  unfold prI
  refine tau_prod 𝒜.τ _ (fun a ha g' => ?_) g
  rw [List.mem_ofFn] at ha
  obtain ⟨i, rfl⟩ := ha
  exact 𝒜.A.inv _ (hg i) g' _

variable {A : Type} [CommRing A] {σ : OE E →+* A}

theorem fnOf_mem (nd : HeckeTranslationModule 𝒜 Q A σ) (v : nd.N) : fnOf nd v ∈ FormsOfLevelOverRing 𝒜 Q σ := (show FormsOfLevelOverRing 𝒜 Q σ from v).2

theorem fnOf_ext (nd : HeckeTranslationModule 𝒜 Q A σ) {v v' : nd.N} (h : fnOf nd v = fnOf nd v') : v = v' :=
  Subtype.ext h

theorem fix_iff (nd : HeckeTranslationModule 𝒜 Q A σ) (v : nd.N) : v ∈ NormFunctor.fixedVectors₂ nd.rho (NormFunctor.MaximalCompactAtQ (taylorWilesPlace (D := D) Q) m) ↔
    ∀ k ∈ NormFunctor.MaximalCompactAtQ (taylorWilesPlace (D := D) Q) m, ∀ x, fnOf nd v (x * prI 𝒜 Q k) = fnOf nd v x := by
  simp only [NormFunctor.fixedVectors₂, Submodule.mem_iInf, LinearMap.mem_ker, LinearMap.sub_apply, Module.End.one_apply, sub_eq_zero]
  refine forall_congr' fun k => forall_congr' fun _ => ?_
  constructor
  · intro h x
    have := congrArg (fun w : nd.N => fnOf nd w x) h
    exact (nd.eρ k v x).symm.trans this
  · intro h
    exact fnOf_ext nd (funext fun x => (nd.eρ k v x).trans (h x))

theorem fixed_form (hg : ∀ i, TameTaylorWilesSystems.Gd D.F D.T (taylorWilesPlace (D := D) Q i))
    (hap : ∀ i j, i ≠ j → TameTaylorWilesSystems.Apart D.F (taylorWilesPlace (D := D) Q i) (taylorWilesPlace (D := D) Q j)) (nd : HeckeTranslationModule 𝒜 Q A σ) (v : nd.N) :
    v ∈ NormFunctor.fixedVectors₂ nd.rho (NormFunctor.MaximalCompactAtQ (taylorWilesPlace (D := D) Q) m) ↔
      fnOf nd v ∈ TameTaylorWilesSystems.AlgebraicForms₃ 𝒜.Δ 𝒜.U fun g => (𝒜.τ g).map σ := by
  rw [fix_iff]
  have hv : fnOf nd v ∈ TameTaylorWilesSystems.AlgebraicForms₃ 𝒜.Δ (Ulv 𝒜 Q) (fun g => (𝒜.τ g).map σ) := fnOf_mem nd v
  have htau : ∀ g k, (𝒜.τ (g * prI 𝒜 Q k)).map σ = (𝒜.τ g).map σ := fun g k => by rw [tau_prI hg]
  constructor
  · intro h
    refine ⟨hv.1, fun u hu x => ?_⟩
    have hk : prG 𝒜 Q u ∈ NormFunctor.MaximalCompactAtQ (taylorWilesPlace (D := D) Q) m :=
      (Subgroup.mem_pi _).2 fun i _ => 𝒜.Fc.pU _ (hg i) u hu
    have hpr : prG 𝒜 Q (prI 𝒜 Q (prG 𝒜 Q u)) = prG 𝒜 Q u := funext fun j => prI_single hg hap _ j
    have hu' : u * (prI 𝒜 Q (prG 𝒜 Q u))⁻¹ ∈ Ulv 𝒜 Q := by
      refine (mem_Ulv_iff 𝒜 Q _).2 ⟨𝒜.U.mul_mem hu (𝒜.U.inv_mem (prI_mem hg _ hk)), ?_⟩
      rw [map_mul, map_inv, hpr, mul_inv_cancel]
    have e : u * (prI 𝒜 Q (prG 𝒜 Q u))⁻¹ * prI 𝒜 Q (prG 𝒜 Q u) = u := inv_mul_cancel_right _ _
    calc (𝒜.τ u).map σ *ᵥ fnOf nd v (x * u)
        = (𝒜.τ (u * (prI 𝒜 Q (prG 𝒜 Q u))⁻¹ * prI 𝒜 Q (prG 𝒜 Q u))).map σ *ᵥ
            fnOf nd v (x * (u * (prI 𝒜 Q (prG 𝒜 Q u))⁻¹ * prI 𝒜 Q (prG 𝒜 Q u))) := by rw [e]
      _ = (𝒜.τ (u * (prI 𝒜 Q (prG 𝒜 Q u))⁻¹)).map σ *ᵥ fnOf nd v (x * (u * (prI 𝒜 Q (prG 𝒜 Q u))⁻¹)) := by
          rw [htau, ← mul_assoc, h _ hk]
      _ = fnOf nd v x := hv.2 _ hu' x
  · intro h k hk x
    have := h.2 (prI 𝒜 Q k) (prI_mem hg k hk) x
    have h1 : (𝒜.τ (prI 𝒜 Q k)).map σ = 1 := by
      have := htau 1 k
      rw [one_mul] at this
      rw [this, 𝒜.A.rep.1, Matrix.map_one _ σ.map_zero σ.map_one]
    simp only [] at this
    rwa [h1, Matrix.one_mulVec] at this

end FramedDeformation.FixedFormsProduct
end
end
section

open scoped Matrix Classical NumberField
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing IsLocalRing NumberField

set_option linter.unusedSectionVars false
noncomputable section
namespace FramedDeformation.LocalLevelAction
open FramedDeformation.DefiniteUnitaryForms FramedDeformation.AuxiliaryLevelStatements FramedDeformation.LevelCoinductionStatements FramedDeformation.LevelFunctionStatements FramedDeformation.LevelProjectionHom FramedDeformation.FixedFormsProduct FramedDeformation.LocalFactorTranslation

section gen
variable {Γ ι A A' : Type} [Group Γ] [Fintype ι] [DecidableEq ι] [CommRing A] [CommRing A']

theorem pushforward_hecke (U : Subgroup Γ) (τ : Γ → Matrix ι ι A) (g : Γ) [hfin : Finite (U ⧸ TameTaylorWilesSystems.cap U U g)] (φ : A →+* A')
    (f : Γ → ι → A) : TameTaylorWilesSystems.pf φ (TameTaylorWilesSystems.hk U U τ g f) = TameTaylorWilesSystems.hk U U (fun x => (τ x).map φ) g (TameTaylorWilesSystems.pf φ f) := by
  have := Fintype.ofFinite (U ⧸ TameTaylorWilesSystems.cap U U g)
  simp only [TameTaylorWilesSystems.hk]
  rw [finsum_eq_sum_of_fintype, finsum_eq_sum_of_fintype, LinearMap.sum_apply, LinearMap.sum_apply]
  funext x j
  simp only [TameTaylorWilesSystems.pf, Finset.sum_apply, map_sum, TameTaylorWilesSystems.sh, LinearMap.coe_mk, AddHom.coe_mk]
  refine Finset.sum_congr rfl fun c _ => ?_
  exact RingHom.map_mulVec φ _ _ j
end gen

variable {l : ℕ} [Fact l.Prime] {m : ℕ} {E : Cf l} {D : GlobalLiftingData l E m} [NumberField D.L] {C : LocalRepCondition l m} {iw : Prop}
  {ι : Ql l ≃+* ℂ} {wt : (D.L →+* ℂ) → Fin m → ℤ} {R' : Rep m (Ol l)} {𝒜 : DefiniteAutomorphicForms E D C iw ι wt R'}

theorem locU {w : TameTaylorWilesSystems.Pl D.L} (hw : TameTaylorWilesSystems.Gd D.F D.T w) : LocalLevelFactor (𝒜.Fc.i w) (𝒜.Fc.p w) 𝒜.U (TameTaylorWilesSystems.Kx w m) :=
  ⟨𝒜.Fc.pi w hw, 𝒜.Fc.cm w hw, 𝒜.Fc.iU w hw, 𝒜.Fc.pU w hw⟩

theorem finite_maximalCompact_quotient_cap₂ (w : TameTaylorWilesSystems.Pl D.L) (d : TameTaylorWilesSystems.Gv w m) : Finite (TameTaylorWilesSystems.Kx w m ⧸ TameTaylorWilesSystems.cap (TameTaylorWilesSystems.Kx w m) (TameTaylorWilesSystems.Kx w m) d) :=
  (TameTaylorWilesSystems.finIdx (↥D.L) w m (fun _ => 0) (fun _ => 0) d).1

theorem finite_level_quotient_cap {w : TameTaylorWilesSystems.Pl D.L} (hw : TameTaylorWilesSystems.Gd D.F D.T w) (d : TameTaylorWilesSystems.Gv w m) :
    Finite (𝒜.U ⧸ TameTaylorWilesSystems.cap 𝒜.U 𝒜.U (𝒜.Fc.i w d)) := by
  have := finite_maximalCompact_quotient_cap₂ w d
  exact Finite.of_surjective _ (FramedDeformation.LocalFactorHecke.localToGlobalCosetMap_bijective (locU (𝒜 := 𝒜) hw) d).2

variable {A : Type} [CommRing A]

theorem repOn_map_of_le (σ : OE E →+* A) (V : Subgroup 𝒜.Γ) (hV : V ≤ 𝒜.U) : TameTaylorWilesSystems.RepOn V fun g => (𝒜.τ g).map σ := by
  refine ⟨by simp only; rw [𝒜.A.rep.1, Matrix.map_one _ σ.map_zero σ.map_one], fun a ha b hb => ?_⟩
  simp only
  rw [𝒜.A.rep.2 a (hV ha) b (hV hb), Matrix.map_mul]

theorem weight_map_mul_local (σ : OE E →+* A) {w : TameTaylorWilesSystems.Pl D.L} (hw : TameTaylorWilesSystems.Gd D.F D.T w) (g : 𝒜.Γ) (h : TameTaylorWilesSystems.Gv w m) :
    (fun g => (𝒜.τ g).map σ) (g * 𝒜.Fc.i w h) = (fun g => (𝒜.τ g).map σ) g := by
  simp only [𝒜.A.inv w hw g h]

theorem pushforward_diagonal_hecke (σ : OE E →+* A) {w : TameTaylorWilesSystems.Pl D.L} (hw : TameTaylorWilesSystems.Gd D.F D.T w) (j : ℕ) (f : 𝒜.Γ → 𝒜.ι₀ → OE E) :
    TameTaylorWilesSystems.pf σ (opT 𝒜 w j f) = TameTaylorWilesSystems.hk 𝒜.U 𝒜.U (fun g => (𝒜.τ g).map σ)
      (𝒜.Fc.i w (TameTaylorWilesSystems.diagonalPowerOnSet (uf 𝒜 w) (TameTaylorWilesSystems.firstS m j))) (TameTaylorWilesSystems.pf σ f) := by
  have := finite_level_quotient_cap (𝒜 := 𝒜) hw (TameTaylorWilesSystems.diagonalPowerOnSet (uf 𝒜 w) (TameTaylorWilesSystems.firstS m j))
  exact pushforward_hecke _ _ _ σ f

section X
variable (hD : D.Ok) {q : ℕ} {Q : TaylorWilesPrimes q} {n : ℕ} (hQ : Q.Ok l n D.F D.L D.T)
include hD hQ

theorem localDecomp_level (i : PlacesAwayFromTaylorWiles D Q) : LocalLevelFactor (𝒜.Fc.i (frobeniusPlace i.1)) (𝒜.Fc.p (frobeniusPlace i.1)) (Ulv 𝒜 Q) (TameTaylorWilesSystems.Kx (frobeniusPlace i.1) m) :=
  ⟨𝒜.Fc.pi _ (FramedDeformation.LevelTranslationCommutation.goodPlace_plc i), 𝒜.Fc.cm _ (FramedDeformation.LevelTranslationCommutation.goodPlace_plc i), fun k hk =>
    (mem_Ulv_iff 𝒜 Q _).2 ⟨𝒜.Fc.iU _ (FramedDeformation.LevelTranslationCommutation.goodPlace_plc i) k hk, funext fun j =>
      𝒜.Fc.po _ _ (FramedDeformation.LevelTranslationCommutation.goodPlace_plc i) (FramedDeformation.LevelTranslationCommutation.goodPlace_wQ hD hQ j) (FramedDeformation.LevelTranslationCommutation.heckePlace_apart_taylorWilesPlace hD hQ i j) k⟩,
    fun u hu => 𝒜.Fc.pU _ (FramedDeformation.LevelTranslationCommutation.goodPlace_plc i) u (Subgroup.mem_inf.1 hu).1⟩

theorem actX (σ : OE E →+* A) (nd : HeckeTranslationModule 𝒜 Q A σ) (i : PlacesAwayFromTaylorWiles D Q) (v : nd.N)
    (hv : v ∈ NormFunctor.fixedVectors₂ nd.rho (NormFunctor.MaximalCompactAtQ (taylorWilesPlace (D := D) Q) m)) :
    fnOf nd (nd.act (MvPolynomial.X i) v) =
      TameTaylorWilesSystems.hk 𝒜.U 𝒜.U (fun g => (𝒜.τ g).map σ)
        (𝒜.Fc.i (frobeniusPlace i.1) (TameTaylorWilesSystems.diagonalPowerOnSet (uf 𝒜 (frobeniusPlace i.1)) (TameTaylorWilesSystems.firstS m 1))) (fnOf nd v) := by
  have hU : fnOf nd v ∈ TameTaylorWilesSystems.AlgebraicForms₃ 𝒜.Δ 𝒜.U (fun g => (𝒜.τ g).map σ) :=
    (fixed_form (fun j => FramedDeformation.LevelTranslationCommutation.goodPlace_wQ hD hQ j) (fun _ _ h => FramedDeformation.LevelPlacesApart.taylorWilesPlace_apart_of_ne hD hQ h) nd v).1 hv
  have := finite_maximalCompact_quotient_cap₂ (frobeniusPlace i.1) (TameTaylorWilesSystems.diagonalPowerOnSet (uf 𝒜 (frobeniusPlace i.1)) (TameTaylorWilesSystems.firstS m 1))
  show (nd.act (MvPolynomial.X i) v : 𝒜.Γ → 𝒜.ι₀ → A) = _
  rw [nd.eX i v]
  exact (FramedDeformation.LocalFactorHecke.hk_eq (localDecomp_level hD hQ i) (repOn_map_of_le σ _ inf_le_left)
      (fun g h => weight_map_mul_local σ (FramedDeformation.LevelTranslationCommutation.goodPlace_plc i) g h) (fnOf_mem nd v) _).trans
    (FramedDeformation.LocalFactorHecke.hk_eq (locU (FramedDeformation.LevelTranslationCommutation.goodPlace_plc i)) (repOn_map_of_le σ _ le_rfl)
      (fun g h => weight_map_mul_local σ (FramedDeformation.LevelTranslationCommutation.goodPlace_plc i) g h) hU _).symm
end X

end FramedDeformation.LocalLevelAction
end
end
section

open scoped Matrix Classical NumberField
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing IsLocalRing NumberField

set_option linter.unusedSectionVars false
noncomputable section
namespace FramedDeformation.HeckeUniformizerOperators
open FramedDeformation.DefiniteUnitaryForms FramedDeformation.AuxiliaryLevelStatements FramedDeformation.LevelCoinductionStatements FramedDeformation.LevelFunctionStatements FramedDeformation.LevelProjectionHom FramedDeformation.FixedFormsProduct FramedDeformation.LocalLevelAction FramedDeformation.LocalFactorTranslation

section gen
variable {𝒢 T N : Type} [Group 𝒢] [CommRing T] [AddCommGroup N] [Module T N] (ρ : Representation T 𝒢 N)

theorem heckeOperator_mul_right₂ (K : Subgroup 𝒢) (g t : 𝒢) (ht : t ∈ K) (hfin : Finite (K ⧸ TameTaylorWilesSystems.cap K K g)) {x : N}
    (hx : x ∈ NormFunctor.fixedVectors₂ ρ K) : NormFunctor.hkG ρ K K (g * t) x = NormFunctor.hkG ρ K K g x := by
  obtain ⟨X, hX⟩ := NormFunctor.HeckeFixedSubmoduleBasics.reps_ex hfin
  have key : ∀ a : 𝒢, (g * t)⁻¹ * a * (g * t) ∈ K ↔ g⁻¹ * a * g ∈ K := fun a => by
    have e : (g * t)⁻¹ * a * (g * t) = t⁻¹ * (g⁻¹ * a * g) * t := by group
    rw [e]
    constructor
    · intro h
      have e2 : g⁻¹ * a * g = t * (t⁻¹ * (g⁻¹ * a * g) * t) * t⁻¹ := by group
      rw [e2]; exact K.mul_mem (K.mul_mem ht h) (K.inv_mem ht)
    · intro h; exact K.mul_mem (K.mul_mem (K.inv_mem ht) h) ht
  have hX' : NormFunctor.HeckeFixedSubmoduleBasics.IsHeckeCosetRepresentatives₂ K K (g * t) X := by
    refine ⟨hX.1, fun u hu => ?_⟩
    obtain ⟨y, ⟨hy1, hy2⟩, hy3⟩ := hX.2 u hu
    exact ⟨y, ⟨hy1, (key _).2 hy2⟩, fun z hz => hy3 z ⟨hz.1, (key _).1 hz.2⟩⟩
  rw [NormFunctor.HeckeFixedSubmoduleBasics.heckeOperator_eq_sum_representatives₂ ρ hX' hx, NormFunctor.HeckeFixedSubmoduleBasics.heckeOperator_eq_sum_representatives₂ ρ hX hx]
  refine Finset.sum_congr rfl fun y _ => ?_
  rw [← mul_assoc, map_mul, Module.End.mul_apply, (NormFunctor.HeckeFixedSubmoduleBasics.mem_fixedVectors_iff₂ ρ).1 hx t ht]
end gen

section loc
variable {K : Type} [Field K] [NumberField K] {v : IsDedekindDomain.HeightOneSpectrum (𝓞 K)} {a : ℕ}

theorem diagonalPowerOnSet_mul (ϖ u : (TameTaylorWilesSystems.Fv v)ˣ) (S : Finset (Fin a)) : TameTaylorWilesSystems.diagonalPowerOnSet (ϖ * u) S = TameTaylorWilesSystems.diagonalPowerOnSet ϖ S * TameTaylorWilesSystems.diagonalPowerOnSet u S := by
  apply Units.ext
  simp only [TameTaylorWilesSystems.diagonalPowerOnSet, TameTaylorWilesSystems.uniformiserDiagonal₂, Units.val_mul, Matrix.diagonal_mul_diagonal]
  congr 1
  funext i
  rw [mul_zpow, Units.val_mul]

theorem diagonalPowerOnSet_mem_of_valued_eq_one (u : (TameTaylorWilesSystems.Fv v)ˣ) (hu : Valued.v (u : TameTaylorWilesSystems.Fv v) = 1) (S : Finset (Fin a)) :
    TameTaylorWilesSystems.diagonalPowerOnSet u S ∈ TameTaylorWilesSystems.Kx v a := by
  have hz : ∀ n : ℤ, Valued.v (((u ^ n : (TameTaylorWilesSystems.Fv v)ˣ)) : TameTaylorWilesSystems.Fv v) = 1 := fun n => by
    rw [Units.val_zpow_eq_zpow_val, map_zpow₀, hu, one_zpow]
  refine Subgroup.subset_closure ⟨fun i j => ⟨?_, ?_⟩, fun i j h => (lt_irrefl 0 h).elim⟩
  · show Valued.v ((Matrix.diagonal _ : Matrix (Fin a) (Fin a) (TameTaylorWilesSystems.Fv v)) i j) ≤ 1
    by_cases h : i = j
    · subst h; rw [Matrix.diagonal_apply_eq, hz]
    · rw [Matrix.diagonal_apply_ne _ h, map_zero]; exact zero_le'
  · show Valued.v ((Matrix.diagonal _ : Matrix (Fin a) (Fin a) (TameTaylorWilesSystems.Fv v)) i j) ≤ 1
    by_cases h : i = j
    · subst h; rw [Matrix.diagonal_apply_eq, hz]
    · rw [Matrix.diagonal_apply_ne _ h, map_zero]; exact zero_le'

theorem unif_quot {ϖ ϖ' : (TameTaylorWilesSystems.Fv v)ˣ} (h : TameTaylorWilesSystems.Unif ϖ) (h' : TameTaylorWilesSystems.Unif ϖ') : Valued.v ((ϖ⁻¹ * ϖ' : (TameTaylorWilesSystems.Fv v)ˣ) : TameTaylorWilesSystems.Fv v) = 1 := by
  rw [Units.val_mul, map_mul, Units.val_inv_eq_inv_val, map_inv₀, h, h', inv_mul_cancel₀]
  exact WithZero.exp_ne_zero
end loc

variable {l : ℕ} [Fact l.Prime] {m : ℕ} {E : Cf l} {D : GlobalLiftingData l E m} [NumberField D.L] {C : LocalRepCondition l m} {iw : Prop}
  {ι : Ql l ≃+* ℂ} {wt : (D.L →+* ℂ) → Fin m → ℤ} {R' : Rep m (Ol l)} {𝒜 : DefiniteAutomorphicForms E D C iw ι wt R'}
  {A : Type} [CommRing A] {q : ℕ} {Q : TaylorWilesPrimes q}

theorem prI_single' {dq : DecidableEq (Fin q)} (i₀ : Fin q) (h : TameTaylorWilesSystems.Gv (taylorWilesPlace (D := D) Q i₀) m) :
    prI 𝒜 Q (@Pi.mulSingle _ _ _ dq i₀ h) = 𝒜.Fc.i (taylorWilesPlace (D := D) Q i₀) h := by
  have e : dq = instDecidableEqFin q := Subsingleton.elim _ _
  subst e
  unfold prI
  refine (FramedDeformation.LevelProjectionHom.ofFn_single _ i₀ (fun i hi => ?_)).trans ?_
  · rw [Pi.mulSingle_eq_of_ne hi, map_one]
  · rw [Pi.mulSingle_eq_same]

theorem mulSingle_mem {dq : DecidableEq (Fin q)} (i₀ : Fin q) (u : TameTaylorWilesSystems.Gv (taylorWilesPlace (D := D) Q i₀) m)
    (hu : u ∈ TameTaylorWilesSystems.Kx (taylorWilesPlace (D := D) Q i₀) m) : @Pi.mulSingle _ _ _ dq i₀ u ∈ NormFunctor.MaximalCompactAtQ (taylorWilesPlace (D := D) Q) m := by
  have e : dq = instDecidableEqFin q := Subsingleton.elim _ _
  subst e
  intro i _
  by_cases h : i = i₀
  · subst h; simpa using hu
  · rw [Pi.mulSingle_eq_of_ne h]; exact Subgroup.one_mem _

theorem fn_locR {σ : OE E →+* A} (nd : HeckeTranslationModule 𝒜 Q A σ) (i₀ : Fin q) (h : TameTaylorWilesSystems.Gv (taylorWilesPlace (D := D) Q i₀) m) (v : nd.N) :
    fnOf nd (NormFunctor.HeckeFixedSubmoduleBasics.locR nd.rho i₀ h v) = trGl (𝒜.Fc.i (taylorWilesPlace (D := D) Q i₀)) A 𝒜.ι₀ h (fnOf nd v) :=
  funext fun x => (nd.eρ _ v x).trans (congrArg (fun y => fnOf nd v (x * y)) (prI_single' (𝒜 := 𝒜) (dq := fun a b => Classical.propDecidable (a = b)) i₀ h))

theorem fn_sum {σ : OE E →+* A} (nd : HeckeTranslationModule 𝒜 Q A σ) {α : Type} (X : Finset α) (F : α → nd.N) :
    fnOf nd (∑ a ∈ X, F a) = ∑ a ∈ X, fnOf nd (F a) :=
  map_sum (FormsOfLevelOverRing 𝒜 Q σ).subtype F X

theorem hkG_loc {σ : OE E →+* A} (nd : HeckeTranslationModule 𝒜 Q A σ) (i₀ : Fin q) (d : TameTaylorWilesSystems.Gv (taylorWilesPlace (D := D) Q i₀) m) (v : nd.N)
    (hv : v ∈ NormFunctor.fixedVectors₂ nd.rho (NormFunctor.MaximalCompactAtQ (taylorWilesPlace (D := D) Q) m))
    (hf : fnOf nd v ∈ NormFunctor.fixedVectors₂ (trGl (𝒜.Fc.i (taylorWilesPlace (D := D) Q i₀)) A 𝒜.ι₀) (TameTaylorWilesSystems.Kx (taylorWilesPlace (D := D) Q i₀) m)) :
    fnOf nd (NormFunctor.hkG (NormFunctor.HeckeFixedSubmoduleBasics.locR nd.rho i₀) (TameTaylorWilesSystems.Kx _ m) (TameTaylorWilesSystems.Kx _ m) d v) =
      NormFunctor.hkG (trGl (𝒜.Fc.i (taylorWilesPlace (D := D) Q i₀)) A 𝒜.ι₀) (TameTaylorWilesSystems.Kx _ m) (TameTaylorWilesSystems.Kx _ m) d (fnOf nd v) := by
  obtain ⟨X, hX⟩ := NormFunctor.HeckeFixedSubmoduleBasics.reps_ex (finite_maximalCompact_quotient_cap₂ _ d)
  have hv' : v ∈ NormFunctor.fixedVectors₂ (NormFunctor.HeckeFixedSubmoduleBasics.locR nd.rho i₀) (TameTaylorWilesSystems.Kx (taylorWilesPlace (D := D) Q i₀) m) := by
    refine (NormFunctor.HeckeFixedSubmoduleBasics.mem_fixedVectors_iff₂ _).2 fun u hu => ?_
    simp only [NormFunctor.HeckeFixedSubmoduleBasics.locR, MonoidHom.coe_comp, Function.comp_apply]
    exact (NormFunctor.HeckeFixedSubmoduleBasics.mem_fixedVectors_iff₂ nd.rho).1 hv _ (mulSingle_mem (dq := fun a b => Classical.propDecidable (a = b)) i₀ u hu)
  rw [NormFunctor.HeckeFixedSubmoduleBasics.heckeOperator_eq_sum_representatives₂ _ hX hv', NormFunctor.HeckeFixedSubmoduleBasics.heckeOperator_eq_sum_representatives₂ _ hX hf, fn_sum]
  exact Finset.sum_congr rfl fun y _ => fn_locR nd i₀ _ v

theorem mulSingle_same {dq : DecidableEq (Fin q)} (i₀ : Fin q) (d : TameTaylorWilesSystems.Gv (taylorWilesPlace (D := D) Q i₀) m) :
    (@Pi.mulSingle _ (fun i => TameTaylorWilesSystems.Gv (taylorWilesPlace (D := D) Q i) m) _ dq i₀ d) i₀ = d := by
  have e : dq = instDecidableEqFin q := Subsingleton.elim _ _
  subst e; exact Pi.mulSingle_eq_same (M := fun i => TameTaylorWilesSystems.Gv (taylorWilesPlace (D := D) Q i) m) i₀ d

theorem mulSingle_update {dq dq' : DecidableEq (Fin q)} (i₀ : Fin q) (d : TameTaylorWilesSystems.Gv (taylorWilesPlace (D := D) Q i₀) m) :
    @Function.update _ (fun i => TameTaylorWilesSystems.Gv (taylorWilesPlace (D := D) Q i) m) dq' (@Pi.mulSingle _ _ _ dq i₀ d) i₀ 1 = 1 := by
  have e : dq = instDecidableEqFin q := Subsingleton.elim _ _
  have e' : dq' = instDecidableEqFin q := Subsingleton.elim _ _
  subst e e'
  funext i
  by_cases h : i = i₀
  · subst h; simp
  · rw [Function.update_of_ne h, Pi.mulSingle_eq_of_ne h]; rfl

theorem update_subgroup_self {dq : DecidableEq (Fin q)} (J : ∀ i, Subgroup (TameTaylorWilesSystems.Gv (taylorWilesPlace (D := D) Q i) m)) (i₀ : Fin q) :
    @Function.update _ _ dq J i₀ (J i₀) = J := by
  have e : dq = instDecidableEqFin q := Subsingleton.elim _ _
  subst e; exact Function.update_eq_self i₀ J

theorem chosenUniformizer_isUniformizer (w : TameTaylorWilesSystems.Pl D.L) : TameTaylorWilesSystems.Unif (uf 𝒜 w) := by
  unfold uf; exact Classical.choose_spec (𝒜.uni w)

theorem hkU (hD : D.Ok) {n : ℕ} (hQ : Q.Ok l n D.F D.L D.T) (hDec : ∀ i, Dec (Q.P i) ≤ Gal D.L)
    {σ : OE E →+* A} (nd : HeckeTranslationModule 𝒜 Q A σ) (z : Fin q × Fin m) (v : nd.N)
    (hv : v ∈ NormFunctor.fixedVectors₂ nd.rho (NormFunctor.MaximalCompactAtQ (taylorWilesPlace (D := D) Q) m)) :
    fnOf nd (NormFunctor.hkG nd.rho (NormFunctor.MaximalCompactAtQ (taylorWilesPlace Q) m) (NormFunctor.MaximalCompactAtQ (taylorWilesPlace Q) m)
      (NormFunctor.piQ (pQ (D := D) Q) z.1 (TameTaylorWilesSystems.firstS m (z.2.val + 1))) v) =
      TameTaylorWilesSystems.hk 𝒜.U 𝒜.U (fun g => (𝒜.τ g).map σ)
        (𝒜.Fc.i (taylorWilesPlace (D := D) Q z.1) (TameTaylorWilesSystems.diagonalPowerOnSet (uf 𝒜 (taylorWilesPlace (D := D) Q z.1)) (TameTaylorWilesSystems.firstS m (z.2.val + 1))))
        (fnOf nd v) := by
  have hg : ∀ j, TameTaylorWilesSystems.Gd D.F D.T (taylorWilesPlace (D := D) Q j) := fun j => FramedDeformation.LevelTranslationCommutation.goodPlace_wQ hD hQ j
  have hU : fnOf nd v ∈ TameTaylorWilesSystems.AlgebraicForms₃ 𝒜.Δ 𝒜.U (fun g => (𝒜.τ g).map σ) :=
    (fixed_form hg (fun _ _ h => FramedDeformation.LevelPlacesApart.taylorWilesPlace_apart_of_ne hD hQ h) nd v).1 hv
  have hL := locU (𝒜 := 𝒜) (hg z.1)
  have hf : fnOf nd v ∈ NormFunctor.fixedVectors₂ (trGl (𝒜.Fc.i (taylorWilesPlace (D := D) Q z.1)) A 𝒜.ι₀) (TameTaylorWilesSystems.Kx (taylorWilesPlace (D := D) Q z.1) m) :=
    (iso_fix _ _).1 (form_mem_isotypic_localLevel hL (repOn_map_of_le σ _ le_rfl) (fun g h => weight_map_mul_local σ (hg z.1) g h) hU)
  have hfin : ∀ i, Finite (TameTaylorWilesSystems.Kx (taylorWilesPlace (D := D) Q i) m ⧸ TameTaylorWilesSystems.cap (TameTaylorWilesSystems.Kx (taylorWilesPlace (D := D) Q i) m) (TameTaylorWilesSystems.Kx (taylorWilesPlace (D := D) Q i) m)
      ((NormFunctor.piQ (pQ (D := D) Q) z.1 (TameTaylorWilesSystems.firstS m (z.2.val + 1))) i)) := fun i => finite_maximalCompact_quotient_cap₂ _ _
  have hp : TameTaylorWilesSystems.Unif (pQ (D := D) Q z.1) :=
    (FramedDeformation.LevelCoinductionStatements.twEx_holds l E m D C iw ι wt R' q Q n 𝒜 hD hQ hDec z.1).unif
  rw [NormFunctor.HeckeFixedSubmoduleBasics.heckeOperator_pi_eq_local_comp_update nd.rho hfin z.1 hv]
  unfold NormFunctor.piQ
  rw [update_subgroup_self, mulSingle_update, mulSingle_same, NormFunctor.HeckeCompositionNormalizer.heckeOperator_one_apply nd.rho hv, hkG_loc nd z.1 _ v hv hf]
  have e : uf 𝒜 (taylorWilesPlace (D := D) Q z.1) = pQ (D := D) Q z.1 * ((pQ (D := D) Q z.1)⁻¹ * uf 𝒜 (taylorWilesPlace (D := D) Q z.1)) :=
    (mul_inv_cancel_left _ _).symm
  have := finite_maximalCompact_quotient_cap₂ (taylorWilesPlace (D := D) Q z.1) (TameTaylorWilesSystems.diagonalPowerOnSet (uf 𝒜 (taylorWilesPlace (D := D) Q z.1)) (TameTaylorWilesSystems.firstS m (z.2.val + 1)))
  rw [FramedDeformation.LocalFactorHecke.hk_eq hL (repOn_map_of_le σ _ le_rfl) (fun g h => weight_map_mul_local σ (hg z.1) g h) hU, heckeOp_trivial_char_eq_doubleCosetOp, e, diagonalPowerOnSet_mul,
    heckeOperator_mul_right₂ _ _ _ _ (diagonalPowerOnSet_mem_of_valued_eq_one _ (unif_quot hp (chosenUniformizer_isUniformizer _)) _) (finite_maximalCompact_quotient_cap₂ _ _) hf]

end FramedDeformation.HeckeUniformizerOperators
end
end
section

open scoped Matrix Classical NumberField
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing IsLocalRing NumberField

noncomputable section

theorem FramedDeformation.LevelFunctionStatements.lvl_holds : FramedDeformation.LevelFunctionStatements.T.Lvl := by
  intro l _ E m D _ C iw ι wt R' q Q _ 𝒜 bA n H ϖ e b k hD hm hQ hDec hLD hϖ he hle hk hkb hbn A _ σA hs hker nd
  have hg : ∀ j, TameTaylorWilesSystems.Gd D.F D.T (FramedDeformation.DefiniteUnitaryForms.taylorWilesPlace (D := D) Q j) := fun j => FramedDeformation.LevelTranslationCommutation.goodPlace_wQ hD hQ j
  refine ⟨fun v => FramedDeformation.FixedFormsProduct.fixed_form hg (fun _ _ h => FramedDeformation.LevelPlacesApart.taylorWilesPlace_apart_of_ne hD hQ h) nd v,
    fun i v hv => FramedDeformation.LocalLevelAction.actX hD hQ _ nd i v hv, fun z v hv => FramedDeformation.HeckeUniformizerOperators.hkU hD hQ hDec nd z v hv,
    fun w j hwj f _ => ?_⟩
  rcases hwj with ⟨i, rfl, rfl⟩ | ⟨z, rfl, rfl⟩
  · exact FramedDeformation.LocalLevelAction.pushforward_diagonal_hecke _ (FramedDeformation.LevelTranslationCommutation.goodPlace_plc i) 1 f
  · exact FramedDeformation.LocalLevelAction.pushforward_diagonal_hecke _ (hg z.1) _ f

end
end
section

theorem FramedDeformation.FormComparisonStatements.formComparison_holds : FramedDeformation.FormComparisonStatements.T.BaseLevelFormsComparison :=
  FramedDeformation.FormComparisonAssembly.formComparison_of FramedDeformation.bas_holds FramedDeformation.LevelFunctionStatements.lvl_holds FramedDeformation.LevelCoinductionStatements.trivCoh_holds

end
section

open scoped Matrix Classical NumberField
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing IsLocalRing NumberField
set_option linter.unusedSectionVars false
noncomputable section
namespace FramedDeformation.LocalLevelFiniteness
open FramedDeformation.DefiniteUnitaryForms FramedDeformation.AuxiliaryLevelStatements FramedDeformation.LevelCoinductionStatements FramedDeformation.LevelFunctionStatements FramedDeformation.LevelProjectionHom FramedDeformation.FixedFormsProduct FramedDeformation.LocalFactorTranslation

section gen
variable {Γ ι A A' : Type} [Group Γ] [Fintype ι] [DecidableEq ι] [CommRing A] [CommRing A']
theorem formSpace_anti {Δ U V : Subgroup Γ} (h : U ≤ V) (τ : Γ → Matrix ι ι A) : TameTaylorWilesSystems.AlgebraicForms₃ Δ V τ ≤ TameTaylorWilesSystems.AlgebraicForms₃ Δ U τ :=
  fun _ hf => ⟨hf.1, fun u hu x => hf.2 u (h hu) x⟩
theorem pushforward_mem_formSpace {Δ U : Subgroup Γ} {τ : Γ → Matrix ι ι A} (φ : A →+* A') {f : Γ → ι → A}
    (hf : f ∈ TameTaylorWilesSystems.AlgebraicForms₃ Δ U τ) : TameTaylorWilesSystems.pf φ f ∈ TameTaylorWilesSystems.AlgebraicForms₃ Δ U (fun g => (τ g).map φ) := by
  refine ⟨fun δ hδ x => ?_, fun u hu x => ?_⟩
  · funext j; simp only [TameTaylorWilesSystems.pf, hf.1 δ hδ x]
  · funext j
    have := congrFun (hf.2 u hu x) j
    simp only [TameTaylorWilesSystems.pf]
    rw [← this]
    exact (RingHom.map_mulVec φ _ _ j).symm
end gen

variable {l : ℕ} [Fact l.Prime] {m : ℕ} {E : Cf l} {D : GlobalLiftingData l E m} [NumberField D.L] {C : LocalRepCondition l m} {iw : Prop}
  {ι : Ql l ≃+* ℂ} {wt : (D.L →+* ℂ) → Fin m → ℤ} {R' : Rep m (Ol l)} {𝒜 : DefiniteAutomorphicForms E D C iw ι wt R'} {q : ℕ}
  {Q : TaylorWilesPrimes q} {M : ℕ}

theorem level_subgroup_le : Ulv 𝒜 Q ≤ KlQ 𝒜 Q M := by
  intro x hx
  have h2 := (Subgroup.mem_inf.1 hx).2
  rw [Subgroup.mem_iInf] at h2
  refine Subgroup.mem_inf.2 ⟨(Subgroup.mem_inf.1 hx).1, Subgroup.mem_iInf.2 fun i => ?_⟩
  rw [Subgroup.mem_comap, MonoidHom.mem_ker.1 (h2 i)]
  exact one_mem _

theorem iwahoriPowerSubgroupPi_kQ : NormFunctor.IwahoriPowerSubgroupPi (taylorWilesPlace (D := D) Q) m M ≤ NormFunctor.MaximalCompactAtQ (taylorWilesPlace (D := D) Q) m := fun k hk =>
  (Subgroup.mem_pi _).2 fun i _ => FramedDeformation.IwahoriPowerDiagonalHecke.iwahoriPowerSubgroup_le_maximalCompact₂ ((Subgroup.mem_pi _).1 hk i (Set.mem_univ i))

theorem prI_mulSingle (j : Fin q) (h : TameTaylorWilesSystems.Gv (taylorWilesPlace (D := D) Q j) m) :
    prI 𝒜 Q (Pi.mulSingle j h) = 𝒜.Fc.i (taylorWilesPlace (D := D) Q j) h := by
  unfold prI
  rw [ofFn_single _ j (fun i hi => by rw [Pi.mulSingle_eq_of_ne hi, map_one]), Pi.mulSingle_eq_same]

theorem prG_mem_iwahoriPowerSubgroupPi {u : 𝒜.Γ} (hu : u ∈ KlQ 𝒜 Q M) : prG 𝒜 Q u ∈ NormFunctor.IwahoriPowerSubgroupPi (taylorWilesPlace (D := D) Q) m M :=
  (Subgroup.mem_pi _).2 fun i _ => by
    have := Subgroup.mem_iInf.1 (Subgroup.mem_inf.1 hu).2 i
    simpa [prG] using this

section hg
variable (hg : ∀ i, TameTaylorWilesSystems.Gd D.F D.T (taylorWilesPlace (D := D) Q i))
  (hap : ∀ i j, i ≠ j → TameTaylorWilesSystems.Apart D.F (taylorWilesPlace (D := D) Q i) (taylorWilesPlace (D := D) Q j))
include hg hap

theorem prI_klQ (k : NormFunctor.GQ (taylorWilesPlace (D := D) Q) m) (hk : k ∈ NormFunctor.IwahoriPowerSubgroupPi (taylorWilesPlace (D := D) Q) m M) :
    prI 𝒜 Q k ∈ KlQ 𝒜 Q M := by
  have hk' : ∀ i, k i ∈ NormFunctor.IwahoriPowerSubgroup (taylorWilesPlace (D := D) Q i) m M := fun i => (Subgroup.mem_pi _).1 hk i (Set.mem_univ i)
  refine Subgroup.mem_inf.2 ⟨prI_mem hg k (iwahoriPowerSubgroupPi_kQ hk), Subgroup.mem_iInf.2 fun i => ?_⟩
  rw [Subgroup.mem_comap, prI_single hg hap]
  exact hk' i

omit hg hap in
theorem fix_iffJ {A : Type} [CommRing A] {σ : OE E →+* A} (nd : HeckeTranslationModule 𝒜 Q A σ)
    (J : Subgroup (NormFunctor.GQ (taylorWilesPlace (D := D) Q) m)) (v : nd.N) : v ∈ NormFunctor.fixedVectors₂ nd.rho J ↔
    ∀ k ∈ J, ∀ x, fnOf nd v (x * prI 𝒜 Q k) = fnOf nd v x := by
  simp only [NormFunctor.fixedVectors₂, Submodule.mem_iInf, LinearMap.mem_ker, LinearMap.sub_apply, Module.End.one_apply, sub_eq_zero]
  refine forall_congr' fun k => forall_congr' fun _ => ?_
  constructor
  · intro h x
    have := congrArg (fun w : nd.N => fnOf nd w x) h
    exact (nd.eρ k v x).symm.trans this
  · intro h
    exact fnOf_ext nd (funext fun x => (nd.eρ k v x).trans (h x))

theorem fixed_iwahoriPower_form {A : Type} [CommRing A] {σ : OE E →+* A} (nd : HeckeTranslationModule 𝒜 Q A σ) (v : nd.N) :
    v ∈ NormFunctor.fixedVectors₂ nd.rho (NormFunctor.IwahoriPowerSubgroupPi (taylorWilesPlace (D := D) Q) m M) ↔
      fnOf nd v ∈ TameTaylorWilesSystems.AlgebraicForms₃ 𝒜.Δ (KlQ 𝒜 Q M) fun g => (𝒜.τ g).map σ := by
  rw [fix_iffJ]
  have hv : fnOf nd v ∈ TameTaylorWilesSystems.AlgebraicForms₃ 𝒜.Δ (Ulv 𝒜 Q) (fun g => (𝒜.τ g).map σ) := fnOf_mem nd v
  have htau : ∀ g k, (𝒜.τ (g * prI 𝒜 Q k)).map σ = (𝒜.τ g).map σ := fun g k => by rw [tau_prI hg]
  constructor
  · intro h
    refine ⟨hv.1, fun u hu x => ?_⟩
    have hk := prG_mem_iwahoriPowerSubgroupPi hu
    have hpr : prG 𝒜 Q (prI 𝒜 Q (prG 𝒜 Q u)) = prG 𝒜 Q u := funext fun j => prI_single hg hap _ j
    have hu' : u * (prI 𝒜 Q (prG 𝒜 Q u))⁻¹ ∈ Ulv 𝒜 Q := by
      refine (mem_Ulv_iff 𝒜 Q _).2 ⟨𝒜.U.mul_mem (Subgroup.mem_inf.1 hu).1
        (𝒜.U.inv_mem (prI_mem hg _ (iwahoriPowerSubgroupPi_kQ hk))), ?_⟩
      rw [map_mul, map_inv, hpr, mul_inv_cancel]
    have e : u * (prI 𝒜 Q (prG 𝒜 Q u))⁻¹ * prI 𝒜 Q (prG 𝒜 Q u) = u := inv_mul_cancel_right _ _
    calc (𝒜.τ u).map σ *ᵥ fnOf nd v (x * u)
        = (𝒜.τ (u * (prI 𝒜 Q (prG 𝒜 Q u))⁻¹ * prI 𝒜 Q (prG 𝒜 Q u))).map σ *ᵥ
            fnOf nd v (x * (u * (prI 𝒜 Q (prG 𝒜 Q u))⁻¹ * prI 𝒜 Q (prG 𝒜 Q u))) := by rw [e]
      _ = (𝒜.τ (u * (prI 𝒜 Q (prG 𝒜 Q u))⁻¹)).map σ *ᵥ fnOf nd v (x * (u * (prI 𝒜 Q (prG 𝒜 Q u))⁻¹)) := by
          rw [htau, ← mul_assoc, h _ hk]
      _ = fnOf nd v x := hv.2 _ hu' x
  · intro h k hk x
    have := h.2 (prI 𝒜 Q k) (prI_klQ hg hap k hk) x
    have h1 : (𝒜.τ (prI 𝒜 Q k)).map σ = 1 := by
      have := htau 1 k
      rw [one_mul] at this
      rw [this, 𝒜.A.rep.1, Matrix.map_one _ σ.map_zero σ.map_one]
    simp only [] at this
    rwa [h1, Matrix.one_mulVec] at this

theorem locKlW (j : Fin q) :
    LocalLevelFactor (𝒜.Fc.i (taylorWilesPlace (D := D) Q j)) (𝒜.Fc.p (taylorWilesPlace (D := D) Q j)) (KlQ 𝒜 Q M) (NormFunctor.IwahoriPowerSubgroup (taylorWilesPlace (D := D) Q j) m M) := by
  refine ⟨𝒜.Fc.pi _ (hg j), 𝒜.Fc.cm _ (hg j), fun k hk => ?_, fun u hu => ?_⟩
  · rw [← prI_mulSingle]
    refine prI_klQ hg hap _ ((Subgroup.mem_pi _).2 fun i _ => ?_)
    by_cases h : i = j
    · subst h; rw [Pi.mulSingle_eq_same]; exact hk
    · rw [Pi.mulSingle_eq_of_ne h]; exact one_mem _
  · exact Subgroup.mem_iInf.1 (Subgroup.mem_inf.1 hu).2 j

theorem finKlW (j : Fin q) (d : TameTaylorWilesSystems.Gv (taylorWilesPlace (D := D) Q j) m) :
    Finite (KlQ 𝒜 Q M ⧸ TameTaylorWilesSystems.cap (KlQ 𝒜 Q M) (KlQ 𝒜 Q M) (𝒜.Fc.i (taylorWilesPlace (D := D) Q j) d)) := by
  have := FramedDeformation.IwahoriPowerDiagonalHecke.finite_iwahoriPowerSubgroup_quotient_cap (M := M) d
  exact Finite.of_surjective _ (FramedDeformation.LocalFactorHecke.localToGlobalCosetMap_bijective (locKlW hg hap j) d).2
end hg

section X
variable {n : ℕ} (hD : D.Ok) (hQ : Q.Ok l n D.F D.L D.T)
include hD hQ
theorem locKlX (i : PlacesAwayFromTaylorWiles D Q) :
    LocalLevelFactor (𝒜.Fc.i (frobeniusPlace i.1)) (𝒜.Fc.p (frobeniusPlace i.1)) (KlQ 𝒜 Q M) (TameTaylorWilesSystems.Kx (frobeniusPlace i.1) m) :=
  ⟨𝒜.Fc.pi _ (FramedDeformation.LevelTranslationCommutation.goodPlace_plc i), 𝒜.Fc.cm _ (FramedDeformation.LevelTranslationCommutation.goodPlace_plc i),
    fun k hk => level_subgroup_le ((FramedDeformation.LocalLevelAction.localDecomp_level (𝒜 := 𝒜) hD hQ i).iK k hk),
    fun u hu => 𝒜.Fc.pU _ (FramedDeformation.LevelTranslationCommutation.goodPlace_plc i) u (Subgroup.mem_inf.1 hu).1⟩

theorem finKlX (i : PlacesAwayFromTaylorWiles D Q) (d : TameTaylorWilesSystems.Gv (frobeniusPlace i.1) m) :
    Finite (KlQ 𝒜 Q M ⧸ TameTaylorWilesSystems.cap (KlQ 𝒜 Q M) (KlQ 𝒜 Q M) (𝒜.Fc.i (frobeniusPlace i.1) d)) := by
  have := FramedDeformation.LocalLevelAction.finite_maximalCompact_quotient_cap₂ (frobeniusPlace i.1) d
  exact Finite.of_surjective _ (FramedDeformation.LocalFactorHecke.localToGlobalCosetMap_bijective (locKlX hD hQ i) d).2
end X
end FramedDeformation.LocalLevelFiniteness
end
end
section

open scoped Matrix Classical NumberField
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing IsLocalRing NumberField
set_option linter.unusedSectionVars false
noncomputable section
namespace FramedDeformation.FormReductionSpan
open FramedDeformation.DefiniteUnitaryForms FramedDeformation.AuxiliaryLevelStatements FramedDeformation.LevelCoinductionStatements FramedDeformation.LevelFunctionStatements FramedDeformation.LevelProjectionHom FramedDeformation.FixedFormsProduct FramedDeformation.LocalLevelFiniteness

variable {l : ℕ} [Fact l.Prime] {m : ℕ} {E : Cf l} {D : GlobalLiftingData l E m} [NumberField D.L] {C : LocalRepCondition l m} {iw : Prop}
  {ι : Ql l ≃+* ℂ} {wt : (D.L →+* ℂ) → Fin m → ℤ} {R' : Rep m (Ol l)} {𝒜 : DefiniteAutomorphicForms E D C iw ι wt R'} {q : ℕ}
  {Q : TaylorWilesPrimes q} {M : ℕ} {HM : Type} [AddCommGroup HM] [Module (OE E) HM] {A : Type} [CommRing A]
  {σ : OE E →+* A}

def formReduction (e : HM ≃ₗ[OE E] M1 𝒜 Q M) (nd : HeckeTranslationModule 𝒜 Q A σ) (v : HM) : nd.N :=
  show FormsOfLevelOverRing 𝒜 Q σ from ⟨TameTaylorWilesSystems.pf σ (e v : 𝒜.Γ → 𝒜.ι₀ → OE E), formSpace_anti level_subgroup_le _ (pushforward_mem_formSpace σ (e v).2)⟩

theorem fnOf_formReduction (e : HM ≃ₗ[OE E] M1 𝒜 Q M) (nd : HeckeTranslationModule 𝒜 Q A σ) (v : HM) :
    fnOf nd (formReduction e nd v) = TameTaylorWilesSystems.pf σ (e v : 𝒜.Γ → 𝒜.ι₀ → OE E) := rfl

theorem fnOf_add (nd : HeckeTranslationModule 𝒜 Q A σ) (v w : nd.N) : fnOf nd (v + w) = fnOf nd v + fnOf nd w := rfl
theorem fnOf_zero (nd : HeckeTranslationModule 𝒜 Q A σ) : fnOf nd (0 : nd.N) = 0 := rfl

def phi (e : HM ≃ₗ[OE E] M1 𝒜 Q M) (nd : HeckeTranslationModule 𝒜 Q A σ) : HM →+ nd.N where
  toFun := formReduction e nd
  map_zero' := fnOf_ext nd (by rw [fnOf_formReduction, fnOf_zero, map_zero]; exact TameTaylorWilesSystems.IntegralEigenvalues₂.mapCoeff_zero σ)
  map_add' a b := fnOf_ext nd (by
    rw [fnOf_add, fnOf_formReduction, fnOf_formReduction, fnOf_formReduction, map_add]; exact TameTaylorWilesSystems.IntegralEigenvalues₂.mapCoeff_add σ _ _)

theorem fnOf_phi (e : HM ≃ₗ[OE E] M1 𝒜 Q M) (nd : HeckeTranslationModule 𝒜 Q A σ) (v : HM) :
    fnOf nd (phi e nd v) = TameTaylorWilesSystems.pf σ (e v : 𝒜.Γ → 𝒜.ι₀ → OE E) := rfl

theorem fnOf_sum (nd : HeckeTranslationModule 𝒜 Q A σ) {κ : Type} (s : Finset κ) (g : κ → nd.N) :
    fnOf nd (∑ k ∈ s, g k) = ∑ k ∈ s, fnOf nd (g k) :=
  map_sum (FormsOfLevelOverRing 𝒜 Q σ).subtype g s

theorem fnOf_C_smul (nd : HeckeTranslationModule 𝒜 Q A σ) (a : A) (v : nd.N) :
    fnOf nd ((MvPolynomial.C a : MvPolynomial (PlacesAwayFromTaylorWiles D Q) A) • v) = a • fnOf nd v := by
  show ((nd.act (MvPolynomial.C a) v : FormsOfLevelOverRing 𝒜 Q σ) : 𝒜.Γ → 𝒜.ι₀ → A) = a • fnOf nd v
  rw [← MvPolynomial.algebraMap_eq, AlgHom.commutes]; rfl

theorem phi_smul (e : HM ≃ₗ[OE E] M1 𝒜 Q M) (nd : HeckeTranslationModule 𝒜 Q A σ) (o : OE E) (v : HM) :
    phi e nd (o • v) = (MvPolynomial.C (σ o) : MvPolynomial (PlacesAwayFromTaylorWiles D Q) A) • phi e nd v := by
  refine fnOf_ext nd ?_
  rw [fnOf_C_smul, fnOf_phi, fnOf_phi, map_smul, Submodule.coe_smul]
  exact TameTaylorWilesSystems.IntegralEigenvalues₂.pf_smul σ o _

section hg
variable (hg : ∀ i, TameTaylorWilesSystems.Gd D.F D.T (taylorWilesPlace (D := D) Q i))
  (hap : ∀ i j, i ≠ j → TameTaylorWilesSystems.Apart D.F (taylorWilesPlace (D := D) Q i) (taylorWilesPlace (D := D) Q j))
include hg hap
theorem phi_fix (e : HM ≃ₗ[OE E] M1 𝒜 Q M) (nd : HeckeTranslationModule 𝒜 Q A σ) (v : HM) :
    phi e nd v ∈ NormFunctor.fixedVectors₂ nd.rho (NormFunctor.IwahoriPowerSubgroupPi (taylorWilesPlace (D := D) Q) m M) :=
  (fixed_iwahoriPower_form hg hap nd _).2 (pushforward_mem_formSpace σ (e v).2)

theorem phi_span {n : ℕ} (hD : D.Ok) (hQ : Q.Ok l n D.F D.L D.T) (e : HM ≃ₗ[OE E] M1 𝒜 Q M)
    (nd : HeckeTranslationModule 𝒜 Q A σ) (x : nd.N) (hx : x ∈ NormFunctor.fixedVectors₂ nd.rho (NormFunctor.IwahoriPowerSubgroupPi (taylorWilesPlace (D := D) Q) m M)) :
    ∃ (s : Finset HM) (c : HM → A),
      x = ∑ v ∈ s, (MvPolynomial.C (c v) : MvPolynomial (PlacesAwayFromTaylorWiles D Q) A) • phi e nd v := by
  obtain ⟨d, b, hb⟩ := TameTaylorWilesSystems.T.formsFreeBaseChange_holds 𝒜.Γ (OE E) 𝒜.ι₀ 𝒜.Δ (KlQ 𝒜 Q M) 𝒜.τ (FramedDeformation.TWLevelSubgroup.repOn_taylorWilesLevel 𝒜 Q M)
    (FramedDeformation.TWLevelSubgroup.small_taylorWilesLevel 𝒜 Q M n hD hQ)
  have hτ : (fun g => (𝒜.τ g).map (RingHom.id (OE E))) = 𝒜.τ := funext fun g => Matrix.map_id' _
  have hbM : ∀ i, b i ∈ M1 𝒜 Q M := fun i => by
    have := (hb (OE E) (RingHom.id _)).2
    rw [hτ] at this
    have h2 : TameTaylorWilesSystems.pf (RingHom.id (OE E)) (b i) ∈
        Submodule.span (OE E) (Set.range fun i => TameTaylorWilesSystems.pf (RingHom.id (OE E)) (b i)) :=
      Submodule.subset_span ⟨i, rfl⟩
    rw [this] at h2
    exact h2
  set vv : Fin d → HM := fun i => e.symm ⟨b i, hbM i⟩ with hvv
  have hphi : ∀ i, fnOf nd (phi e nd (vv i)) = TameTaylorWilesSystems.pf σ (b i) := fun i => by
    rw [fnOf_phi, hvv]; simp only [LinearEquiv.apply_symm_apply]
  have hx' : fnOf nd x ∈ Submodule.span A (Set.range fun i => TameTaylorWilesSystems.pf σ (b i)) := by
    rw [(hb A σ).2]; exact (fixed_iwahoriPower_form hg hap nd x).1 hx
  obtain ⟨c, hc⟩ := (Submodule.mem_span_range_iff_exists_fun A).1 hx'
  refine ⟨Finset.univ.image vv, fun v => ∑ i ∈ Finset.univ.filter (fun i => vv i = v), c i, fnOf_ext nd ?_⟩
  rw [fnOf_sum, ← hc]
  simp only [fnOf_C_smul, Finset.sum_smul]
  have key : ∀ v ∈ Finset.univ.image vv,
      ∑ i ∈ Finset.univ.filter (fun i => vv i = v), c i • fnOf nd (phi e nd v) =
        ∑ i ∈ Finset.univ.filter (fun i => vv i = v), c i • TameTaylorWilesSystems.pf σ (b i) := fun v _ =>
    Finset.sum_congr rfl fun i hi => by rw [← (Finset.mem_filter.1 hi).2, hphi]
  rw [Finset.sum_congr rfl key]
  exact (Finset.sum_fiberwise_of_maps_to (fun i _ => Finset.mem_image_of_mem vv (Finset.mem_univ i)) _).symm
end hg
end FramedDeformation.FormReductionSpan
end
end
section

open scoped Matrix Classical NumberField
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing IsLocalRing NumberField
set_option linter.unusedSectionVars false
noncomputable section
namespace FramedDeformation.ReductionDiamondCompatibility
open FramedDeformation.DefiniteUnitaryForms FramedDeformation.AuxiliaryLevelStatements FramedDeformation.LevelCoinductionStatements FramedDeformation.LevelFunctionStatements FramedDeformation.LevelProjectionHom FramedDeformation.FixedFormsProduct FramedDeformation.LocalLevelFiniteness FramedDeformation.FormReductionSpan FramedDeformation.LocalFactorTranslation

variable {l : ℕ} [Fact l.Prime] {m : ℕ} {E : Cf l} {D : GlobalLiftingData l E m} [NumberField D.L] {C : LocalRepCondition l m} {iw : Prop}
  {ι : Ql l ≃+* ℂ} {wt : (D.L →+* ℂ) → Fin m → ℤ} {R' : Rep m (Ol l)} {𝒜 : DefiniteAutomorphicForms E D C iw ι wt R'} {q : ℕ}
  {Q : TaylorWilesPrimes q} {M : ℕ} {HM : Type} [AddCommGroup HM] [Module (OE E) HM] {A : Type} [CommRing A]
  {σ : OE E →+* A}

theorem phi_diamondOperator (e : HM ≃ₗ[OE E] M1 𝒜 Q M) (nd : HeckeTranslationModule 𝒜 Q A σ) (z : Fin q × Fin m) (v w : HM)
    (hw : (e w : 𝒜.Γ → 𝒜.ι₀ → OE E) =
      𝒜.Fc.tr (taylorWilesPlace (D := D) Q z.1) (OE E) 𝒜.ι₀ (NormFunctor.diagonalUnitAt (uQ (D := D) Q z.1) z.2) (e v)) :
    phi e nd w = nd.rho (NormFunctor.diamondElementPi (uQ (D := D) Q) z) (phi e nd v) := by
  refine fnOf_ext nd (funext fun x => ?_)
  have h := nd.eρ (NormFunctor.diamondElementPi (uQ (D := D) Q) z) (phi e nd v) x
  rw [NormFunctor.diamondElementPi, prI_mulSingle] at h
  refine Eq.trans ?_ h.symm
  rw [fnOf_phi, hw]
  rfl

section X
variable {n : ℕ} (hD : D.Ok) (hQ : Q.Ok l n D.F D.L D.T)
include hD hQ
theorem phi_X (e : HM ≃ₗ[OE E] M1 𝒜 Q M) (nd : HeckeTranslationModule 𝒜 Q A σ) (i : PlacesAwayFromTaylorWiles D Q) (v w : HM)
    (hw : (e w : 𝒜.Γ → 𝒜.ι₀ → OE E) = TameTaylorWilesSystems.hk (KlQ 𝒜 Q M) (KlQ 𝒜 Q M) 𝒜.τ
        (𝒜.Fc.i (frobeniusPlace i.1) (TameTaylorWilesSystems.diagonalPowerOnSet (uf 𝒜 (frobeniusPlace i.1)) (TameTaylorWilesSystems.firstS m 1))) (e v)) :
    phi e nd w = (MvPolynomial.X i : MvPolynomial (PlacesAwayFromTaylorWiles D Q) A) • phi e nd v := by
  have := finKlX (𝒜 := 𝒜) (M := M) hD hQ i (TameTaylorWilesSystems.diagonalPowerOnSet (uf 𝒜 (frobeniusPlace i.1)) (TameTaylorWilesSystems.firstS m 1))
  have := FramedDeformation.LocalLevelAction.finite_maximalCompact_quotient_cap₂ (frobeniusPlace i.1) (TameTaylorWilesSystems.diagonalPowerOnSet (uf 𝒜 (frobeniusPlace i.1)) (TameTaylorWilesSystems.firstS m 1))
  refine fnOf_ext nd ?_
  have h : fnOf nd ((MvPolynomial.X i : MvPolynomial (PlacesAwayFromTaylorWiles D Q) A) • phi e nd v) =
      TameTaylorWilesSystems.hk (Ulv 𝒜 Q) (Ulv 𝒜 Q) (fun g => (𝒜.τ g).map σ)
        (𝒜.Fc.i (frobeniusPlace i.1) (TameTaylorWilesSystems.diagonalPowerOnSet (uf 𝒜 (frobeniusPlace i.1)) (TameTaylorWilesSystems.firstS m 1))) (fnOf nd (phi e nd v)) :=
    nd.eX i (phi e nd v)
  rw [h, fnOf_phi, fnOf_phi, hw, FramedDeformation.LocalLevelAction.pushforward_hecke,
    FramedDeformation.LocalFactorHecke.hk_eq (locKlX hD hQ i) (FramedDeformation.LocalLevelAction.repOn_map_of_le σ _ (FramedDeformation.TWLevelSubgroup.taylorWilesLevel_le_level 𝒜 Q M))
      (fun g h => FramedDeformation.LocalLevelAction.weight_map_mul_local σ (FramedDeformation.LevelTranslationCommutation.goodPlace_plc i) g h) (pushforward_mem_formSpace σ (e v).2) _,
    FramedDeformation.LocalFactorHecke.hk_eq (FramedDeformation.LocalLevelAction.localDecomp_level hD hQ i) (FramedDeformation.LocalLevelAction.repOn_map_of_le σ _ inf_le_left)
      (fun g h => FramedDeformation.LocalLevelAction.weight_map_mul_local σ (FramedDeformation.LevelTranslationCommutation.goodPlace_plc i) g h) (pushforward_mem_formSpace σ (e v).2 |> formSpace_anti level_subgroup_le _) _]
end X
end FramedDeformation.ReductionDiamondCompatibility
end
end
section

open scoped Matrix Classical NumberField
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing IsLocalRing NumberField
set_option linter.unusedSectionVars false
noncomputable section
namespace FramedDeformation.ReductionHeckeCompatibility
open FramedDeformation.DefiniteUnitaryForms FramedDeformation.AuxiliaryLevelStatements FramedDeformation.LevelCoinductionStatements FramedDeformation.LevelFunctionStatements FramedDeformation.LevelProjectionHom FramedDeformation.FixedFormsProduct FramedDeformation.LocalLevelFiniteness FramedDeformation.FormReductionSpan FramedDeformation.LocalFactorTranslation

variable {l : ℕ} [Fact l.Prime] {m : ℕ} {E : Cf l} {D : GlobalLiftingData l E m} [NumberField D.L] {C : LocalRepCondition l m} {iw : Prop}
  {ι : Ql l ≃+* ℂ} {wt : (D.L →+* ℂ) → Fin m → ℤ} {R' : Rep m (Ol l)} {𝒜 : DefiniteAutomorphicForms E D C iw ι wt R'} {q : ℕ}
  {Q : TaylorWilesPrimes q} {M : ℕ} {HM : Type} [AddCommGroup HM] [Module (OE E) HM] {A : Type} [CommRing A]
  {σ : OE E →+* A}

theorem localFactor_mulSingle (j : Fin q) :
    LocalLevelFactor (MonoidHom.mulSingle (fun i => TameTaylorWilesSystems.Gv (taylorWilesPlace (D := D) Q i) m) j)
      (Pi.evalMonoidHom (fun i => TameTaylorWilesSystems.Gv (taylorWilesPlace (D := D) Q i) m) j)
      (NormFunctor.IwahoriPowerSubgroupPi (taylorWilesPlace (D := D) Q) m M) (NormFunctor.IwahoriPowerSubgroup (taylorWilesPlace (D := D) Q j) m M) := by
  refine ⟨fun h => by simp, fun g h hg1 => ?_, fun k hk => ?_, fun u hu => ?_⟩
  · show g * Pi.mulSingle j h = Pi.mulSingle j h * g
    funext i
    by_cases hi : i = j
    · subst hi
      have : g i = 1 := hg1
      simp [this]
    · simp [Pi.mulSingle_eq_of_ne hi]
  · refine (Subgroup.mem_pi _).2 fun i _ => ?_
    by_cases h : i = j
    · subst h; simp only [MonoidHom.mulSingle_apply, Pi.mulSingle_eq_same]; exact hk
    · simp only [MonoidHom.mulSingle_apply, Pi.mulSingle_eq_of_ne h]; exact one_mem _
  · exact (Subgroup.mem_pi _).1 hu j (Set.mem_univ j)

section hg
variable (hg : ∀ i, TameTaylorWilesSystems.Gd D.F D.T (taylorWilesPlace (D := D) Q i))
  (hap : ∀ i j, i ≠ j → TameTaylorWilesSystems.Apart D.F (taylorWilesPlace (D := D) Q i) (taylorWilesPlace (D := D) Q j))
include hg hap

theorem term (nd : HeckeTranslationModule 𝒜 Q A σ) (y : nd.N) (hy : y ∈ NormFunctor.fixedVectors₂ nd.rho (NormFunctor.IwahoriPowerSubgroupPi (taylorWilesPlace (D := D) Q) m M))
    (g k P : NormFunctor.GQ (taylorWilesPlace (D := D) Q) m) (hk : P⁻¹ * k * P ∈ NormFunctor.IwahoriPowerSubgroupPi (taylorWilesPlace (D := D) Q) m M) (x : 𝒜.Γ) :
    fnOf nd (nd.rho (g * k * P) y) x = fnOf nd y (x * prI 𝒜 Q (g * P)) := by
  have h := nd.eρ (g * k * P) y x
  refine h.trans ?_
  have e : g * k * P = g * P * (P⁻¹ * k * P) := by group
  rw [e, prI_mul hg hap, ← mul_assoc]
  exact (fix_iffJ nd _ y).1 hy _ hk _

theorem phi_uOperator (e : HM ≃ₗ[OE E] M1 𝒜 Q M) (nd : HeckeTranslationModule 𝒜 Q A σ) (j : Fin q) (d : TameTaylorWilesSystems.Gv (taylorWilesPlace (D := D) Q j) m)
    (v w : HM)
    (hw : (e w : 𝒜.Γ → 𝒜.ι₀ → OE E) =
      TameTaylorWilesSystems.hk (KlQ 𝒜 Q M) (KlQ 𝒜 Q M) 𝒜.τ (𝒜.Fc.i (taylorWilesPlace (D := D) Q j) d) (e v)) :
    phi e nd w = NormFunctor.hkG nd.rho (NormFunctor.IwahoriPowerSubgroupPi (taylorWilesPlace (D := D) Q) m M) (NormFunctor.IwahoriPowerSubgroupPi (taylorWilesPlace (D := D) Q) m M)
      (MonoidHom.mulSingle (fun i => TameTaylorWilesSystems.Gv (taylorWilesPlace (D := D) Q i) m) j d) (phi e nd v) := by
  have LQ := localFactor_mulSingle (D := D) (Q := Q) (M := M) j
  have := FramedDeformation.IwahoriPowerDiagonalHecke.finite_iwahoriPowerSubgroup_quotient_cap (M := M) d
  letI := Fintype.ofFinite (NormFunctor.IwahoriPowerSubgroup (taylorWilesPlace (D := D) Q j) m M ⧸
    TameTaylorWilesSystems.cap (NormFunctor.IwahoriPowerSubgroup (taylorWilesPlace (D := D) Q j) m M) (NormFunctor.IwahoriPowerSubgroup (taylorWilesPlace (D := D) Q j) m M) d)
  let e' := Equiv.ofBijective _ (FramedDeformation.LocalFactorHecke.localToGlobalCosetMap_bijective LQ d)
  have : Finite (NormFunctor.IwahoriPowerSubgroupPi (taylorWilesPlace (D := D) Q) m M ⧸ TameTaylorWilesSystems.cap (NormFunctor.IwahoriPowerSubgroupPi (taylorWilesPlace (D := D) Q) m M)
      (NormFunctor.IwahoriPowerSubgroupPi (taylorWilesPlace (D := D) Q) m M) (MonoidHom.mulSingle (fun i => TameTaylorWilesSystems.Gv (taylorWilesPlace (D := D) Q i) m) j d)) :=
    Finite.of_equiv _ e'
  letI := Fintype.ofFinite (NormFunctor.IwahoriPowerSubgroupPi (taylorWilesPlace (D := D) Q) m M ⧸ TameTaylorWilesSystems.cap (NormFunctor.IwahoriPowerSubgroupPi (taylorWilesPlace (D := D) Q) m M)
      (NormFunctor.IwahoriPowerSubgroupPi (taylorWilesPlace (D := D) Q) m M) (MonoidHom.mulSingle (fun i => TameTaylorWilesSystems.Gv (taylorWilesPlace (D := D) Q i) m) j d))
  have := finKlW (𝒜 := 𝒜) (M := M) hg hap j d
  have hy := phi_fix hg hap e nd v
  refine fnOf_ext nd (funext fun x => ?_)
  rw [fnOf_phi, hw, FramedDeformation.LocalLevelAction.pushforward_hecke, FramedDeformation.LocalFactorHecke.hk_eq (locKlW hg hap j)
      (FramedDeformation.LocalLevelAction.repOn_map_of_le σ _ (FramedDeformation.TWLevelSubgroup.taylorWilesLevel_le_level 𝒜 Q M)) (fun g h => FramedDeformation.LocalLevelAction.weight_map_mul_local σ (hg j) g h) (pushforward_mem_formSpace σ (e v).2) d]
  simp only [TameTaylorWilesSystems.hkR, NormFunctor.hkG]
  rw [finsum_eq_sum_of_fintype, finsum_eq_sum_of_fintype, LinearMap.sum_apply, LinearMap.sum_apply, fnOf_sum,
    Finset.sum_apply, Finset.sum_apply, ← e'.sum_comp]
  refine Finset.sum_congr rfl fun c _ => ?_
  have h1 : (QuotientGroup.mk (e' c).out : NormFunctor.IwahoriPowerSubgroupPi (taylorWilesPlace (D := D) Q) m M ⧸ TameTaylorWilesSystems.cap _ _ _) =
      QuotientGroup.mk ⟨MonoidHom.mulSingle (fun i => TameTaylorWilesSystems.Gv (taylorWilesPlace (D := D) Q i) m) j (c.out : TameTaylorWilesSystems.Gv _ m),
        LQ.iK _ c.out.2⟩ :=
    QuotientGroup.out_eq' _
  have h2 := QuotientGroup.eq.mp h1.symm
  rw [mem_cap_iff_conj_mem] at h2
  set g0 := MonoidHom.mulSingle (fun i => TameTaylorWilesSystems.Gv (taylorWilesPlace (D := D) Q i) m) j (c.out : TameTaylorWilesSystems.Gv _ m) with hg0
  have e2 : ((e' c).out : NormFunctor.GQ (taylorWilesPlace (D := D) Q) m) = g0 * (g0⁻¹ * (e' c).out) := by group
  rw [e2, term hg hap nd _ hy g0 _ _ (by rw [hg0]; simpa [mul_assoc] using h2), hg0, ← map_mul,
    MonoidHom.mulSingle_apply, prI_mulSingle, fnOf_phi]
  simp only [Pi.one_apply, one_smul]
  rfl
end hg
end FramedDeformation.ReductionHeckeCompatibility
end
end
section

open scoped Matrix Classical NumberField

theorem FramedDeformation.LevelReduction.red_holds : FramedDeformation.LevelReduction.T.Red := by
  intro l _ E m D _ C iw ι wt R' q Q _ 𝒜 bA n H ϖ e0 b k0 hD hm hQ hDec hLev hϖ he hl hk hkb hbn A _ σA hσ hker nd
  obtain ⟨eL, hX, hdI, huI⟩ := hLev
  have hg := fun i => FramedDeformation.LevelTranslationCommutation.goodPlace_wQ hD hQ i
  have hap := fun i j (h : i ≠ j) => FramedDeformation.LevelPlacesApart.taylorWilesPlace_apart_of_ne hD hQ h
  exact ⟨FramedDeformation.FormReductionSpan.phi eL nd, fun v => FramedDeformation.FormReductionSpan.phi_fix hg hap eL nd v, fun o v => FramedDeformation.FormReductionSpan.phi_smul eL nd o v,
    fun x hx => FramedDeformation.FormReductionSpan.phi_span hg hap hD hQ eL nd x hx, fun i v => FramedDeformation.ReductionDiamondCompatibility.phi_X hD hQ eL nd i v _ (hX i v),
    fun z v => FramedDeformation.ReductionDiamondCompatibility.phi_diamondOperator eL nd z v _ (hdI z v), fun z v => FramedDeformation.ReductionHeckeCompatibility.phi_uOperator hg hap eL nd z.1 _ v _ (huI z v)⟩

end
section

open scoped Matrix Classical NumberField
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing IsLocalRing NumberField IsDedekindDomain

noncomputable section
namespace FramedDeformation.HeckeCommutationStatements
open FramedDeformation.DefiniteUnitaryForms FramedDeformation.AuxiliaryLevelStatements FramedDeformation.DefiniteLevelStatements FramedDeformation.LevelCoinductionStatements
variable {l : ℕ} [Fact l.Prime] {m : ℕ} {E : Cf l} {D : GlobalLiftingData l E m} [NumberField D.L] {C : LocalRepCondition l m} {iw : Prop}
  {ι : Ql l ≃+* ℂ} {wt : (D.L →+* ℂ) → Fin m → ℤ} {R' : Rep m (Ol l)}

def TaylorWilesCongruenceLevel (𝒜 : DefiniteAutomorphicForms E D C iw ι wt R') {q : ℕ} (Q : TaylorWilesPrimes q) (N : ℕ) : Subgroup 𝒜.Γ :=
  𝒜.Fc.levelAtPlaces (Finset.univ.image (taylorWilesPlace (D := D) Q)) fun w => TameTaylorWilesSystems.PrincipalCongruenceSubgroup₅ w m N
def hR (𝒜 : DefiniteAutomorphicForms E D C iw ι wt R') {q : ℕ} (Q : TaylorWilesPrimes q) (i : PlacesAwayFromTaylorWiles D Q) :
    Module.End (Ql l) (𝒜.Γ → 𝒜.ι₀ → Ql l) :=
  TameTaylorWilesSystems.hkR (𝒜.Fc.tr (frobeniusPlace i.1) (Ql l) 𝒜.ι₀) (TameTaylorWilesSystems.Kx (frobeniusPlace i.1) m) (TameTaylorWilesSystems.Kx (frobeniusPlace i.1) m) 1
    (TameTaylorWilesSystems.diagonalPowerOnSet (uf 𝒜 (frobeniusPlace i.1)) (TameTaylorWilesSystems.firstS m 1))

namespace T
def HeckeOperatorsCommuteOnQlForms : Prop := ∀ (l : ℕ) [Fact l.Prime] (E : Cf l) (m : ℕ) (D : GlobalLiftingData l E m) [NumberField D.L] (C : LocalRepCondition l m)
  (iw : Prop) (ι : Ql l ≃+* ℂ) (wt : (D.L →+* ℂ) → Fin m → ℤ) (R' : Rep m (Ol l)) (q : ℕ) (Q : TaylorWilesPrimes q) (n : ℕ)
  (𝒜 : DefiniteAutomorphicForms E D C iw ι wt R'), D.Ok → Q.Ok l n D.F D.L D.T → (∀ i, Dec (Q.P i) ≤ Gal D.L) →
  ∀ (N : ℕ) (i j : PlacesAwayFromTaylorWiles D Q), ∀ g ∈ TameTaylorWilesSystems.AlgebraicForms₃ 𝒜.Δ (TaylorWilesCongruenceLevel 𝒜 Q N) (fun x => (𝒜.τ x).map ((↑) : OE E → Ql l)),
    hR 𝒜 Q i (hR 𝒜 Q j g) = hR 𝒜 Q j (hR 𝒜 Q i g)
end T
end FramedDeformation.HeckeCommutationStatements
end
end
section

open scoped Matrix Classical NumberField
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing IsLocalRing NumberField

set_option linter.unusedSectionVars false
noncomputable section
namespace FramedDeformation.HeckeScalarAction
open FramedDeformation.DefiniteUnitaryForms FramedDeformation.HeckeCommutationStatements

variable {l : ℕ} [Fact l.Prime] {m : ℕ} {E : Cf l} {D : GlobalLiftingData l E m} [NumberField D.L] {C : LocalRepCondition l m} {iw : Prop}
  {ι : Ql l ≃+* ℂ} {wt : (D.L →+* ℂ) → Fin m → ℤ} {R' : Rep m (Ol l)} {𝒜 : DefiniteAutomorphicForms E D C iw ι wt R'}

theorem iso_of {w : TameTaylorWilesSystems.Pl D.L} (hw : TameTaylorWilesSystems.Gd D.F D.T w) {W : Subgroup 𝒜.Γ} (hiW : ∀ k ∈ TameTaylorWilesSystems.Kx w m, 𝒜.Fc.i w k ∈ W)
    {f : 𝒜.Γ → 𝒜.ι₀ → Ql l} (hf : f ∈ TameTaylorWilesSystems.AlgebraicForms₃ 𝒜.Δ W (fun x => (𝒜.τ x).map ((↑) : OE E → Ql l))) :
    f ∈ TameTaylorWilesSystems.Iso (𝒜.Fc.tr w (Ql l) 𝒜.ι₀) (TameTaylorWilesSystems.Kx w m) 1 := by
  refine (TameTaylorWilesSystems.IwahoriCharacters.mem_Iso _).2 fun k hk => ?_
  funext x
  have h1 := hf.2 _ (hiW k hk) x
  have h2 : 𝒜.τ (𝒜.Fc.i w k) = 1 := by
    rw [← one_mul (𝒜.Fc.i w k), 𝒜.A.inv w hw 1 k, 𝒜.A.rep.1]
  simp only [h2, Matrix.map_one _ (map_zero _) (map_one _), Matrix.one_mulVec] at h1
  show f (x * 𝒜.Fc.i w k) = ((1 : TameTaylorWilesSystems.Gv w m → Ql l) k • f) x
  simpa using h1

theorem unif_uf (w : TameTaylorWilesSystems.Pl D.L) : TameTaylorWilesSystems.Unif (uf 𝒜 w) := by
  unfold uf; exact Classical.choose_spec (𝒜.uni w)

variable (hD : D.Ok) {q : ℕ} {Q : TaylorWilesPrimes q} {n : ℕ} (hQ : Q.Ok l n D.F D.L D.T)
include hD hQ

theorem local_inclusion_mem (N : ℕ) (i : PlacesAwayFromTaylorWiles D Q) : ∀ k ∈ TameTaylorWilesSystems.Kx (frobeniusPlace i.1) m, 𝒜.Fc.i (frobeniusPlace i.1) k ∈ TaylorWilesCongruenceLevel 𝒜 Q N := by
  intro k hk
  refine Subgroup.mem_inf.2 ⟨𝒜.Fc.iU _ (FramedDeformation.LevelTranslationCommutation.goodPlace_plc i) k hk, Subgroup.mem_iInf.2 fun w' => Subgroup.mem_iInf.2 fun hw' => ?_⟩
  obtain ⟨b, -, rfl⟩ := Finset.mem_image.1 hw'
  rw [Subgroup.mem_comap, 𝒜.Fc.po _ _ (FramedDeformation.LevelTranslationCommutation.goodPlace_plc i) (FramedDeformation.LevelTranslationCommutation.goodPlace_wQ hD hQ b) (FramedDeformation.LevelTranslationCommutation.heckePlace_apart_taylorWilesPlace hD hQ i b) k]
  exact Subgroup.one_mem _

theorem exists_hR_eq_smul (N : ℕ) (x : 𝒜.A.X) (i : PlacesAwayFromTaylorWiles D Q) {f : 𝒜.Γ → 𝒜.ι₀ → Ql l} (hx : f ∈ 𝒜.A.V x)
    (hf : f ∈ TameTaylorWilesSystems.AlgebraicForms₃ 𝒜.Δ (TaylorWilesCongruenceLevel 𝒜 Q N) (fun x => (𝒜.τ x).map ((↑) : OE E → Ql l))) :
    ∃ c : Ql l, hR 𝒜 Q i f = c • f := by
  by_cases h0 : f = 0
  · exact ⟨0, by rw [h0, map_zero, smul_zero]⟩
  obtain ⟨P, hgood, hov, hfr⟩ := Classical.choose_spec i.1.2
  have hw : TameTaylorWilesSystems.Gd D.F D.T (frobeniusPlace i.1) := hgood.1
  have hiso := iso_of hw (local_inclusion_mem hD hQ N i) hf
  have hmem : f ∈ 𝒜.A.V x ⊓ TameTaylorWilesSystems.Iso (𝒜.Fc.tr (frobeniusPlace i.1) (Ql l) 𝒜.ι₀) (TameTaylorWilesSystems.Kx (frobeniusPlace i.1) m) 1 := ⟨hx, hiso⟩
  have hne : 𝒜.A.V x ⊓ TameTaylorWilesSystems.Iso (𝒜.Fc.tr (frobeniusPlace i.1) (Ql l) 𝒜.ι₀) (TameTaylorWilesSystems.Kx (frobeniusPlace i.1) m) 1 ≠ ⊥ := fun hb => by
    rw [hb] at hmem; exact h0 ((Submodule.mem_bot _).1 hmem)
  exact ⟨_, (𝒜.A.sph x (frobeniusPlace i.1) P hw hov hne).2 _ _ (unif_uf _) hfr f hmem⟩

omit hD hQ in

theorem _root_.FramedDeformation.HeckeCommutationStatements.heckeOperatorsCommuteOnQlForms_holds : FramedDeformation.HeckeCommutationStatements.T.HeckeOperatorsCommuteOnQlForms := by
  intro l _ E m D _ C iw ι wt R' q Q n 𝒜 hD hQ hDec N i j g hg
  have hadm : TameTaylorWilesSystems.IsAdmissibleOpenLevel D.F D.T (Finset.univ.image (taylorWilesPlace (D := D) Q)) (fun w => TameTaylorWilesSystems.PrincipalCongruenceSubgroup₅ w m N)
      (fun _ _ => (1 : Ql l)) := by
    refine ⟨fun w hw => ?_, fun w hw w' hw' hne => ?_⟩
    · obtain ⟨b, -, rfl⟩ := Finset.mem_image.1 hw
      exact ⟨FramedDeformation.LevelTranslationCommutation.goodPlace_wQ hD hQ b, FramedDeformation.LevelSubgroupSeparation.congruenceSubgroup_le_maximalCompact _ _ _, rfl, fun _ _ _ _ => (mul_one 1).symm, N, le_rfl,
        fun _ _ => rfl⟩
    · obtain ⟨a, -, rfl⟩ := Finset.mem_image.1 hw
      obtain ⟨b, -, rfl⟩ := Finset.mem_image.1 hw'
      exact FramedDeformation.LevelPlacesApart.taylorWilesPlace_apart_of_ne hD hQ fun h => hne (h ▸ rfl)
  have hsj : 𝒜.Fc.CharacterIsotypicForms 𝒜.Δ (fun g => (𝒜.τ g).map ((↑) : OE E → Ql l)) (Finset.univ.image (taylorWilesPlace (D := D) Q))
      (fun w => TameTaylorWilesSystems.PrincipalCongruenceSubgroup₅ w m N) (fun _ _ => (1 : Ql l)) =
      TameTaylorWilesSystems.AlgebraicForms₃ 𝒜.Δ (TaylorWilesCongruenceLevel 𝒜 Q N) (fun x => (𝒜.τ x).map ((↑) : OE E → Ql l)) := by
    unfold TameTaylorWilesSystems.Fac.CharacterIsotypicForms TaylorWilesCongruenceLevel
    congr 1
    funext x
    simp
  have hg' := 𝒜.A.spanJ _ _ _ hadm (hsj ▸ hg)
  refine Submodule.iSup_induction _ (motive := fun f => hR 𝒜 Q i (hR 𝒜 Q j f) = hR 𝒜 Q j (hR 𝒜 Q i f)) hg'
    (fun x f hf => ?_) (by simp only [map_zero]) (fun a b ha hb => by simp only [map_add, ha, hb])
  obtain ⟨hx, hfm⟩ := Submodule.mem_inf.1 hf
  rw [hsj] at hfm
  obtain ⟨ci, hci⟩ := exists_hR_eq_smul hD hQ N x i hx hfm
  obtain ⟨cj, hcj⟩ := exists_hR_eq_smul hD hQ N x j hx hfm
  rw [hcj, map_smul, hci, map_smul, hcj, smul_smul, smul_smul, mul_comm]

end FramedDeformation.HeckeScalarAction

end
end
