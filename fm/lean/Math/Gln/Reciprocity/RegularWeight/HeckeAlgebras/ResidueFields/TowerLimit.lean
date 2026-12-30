import Gln.Reciprocity.RegularWeight.HeckeAlgebras.ResidueFields.RootResidues
import Gln.Reciprocity.RegularWeight.HeckeAlgebras.TaylorWilesLevel.PatchedHeckeAlgebra
import Gln.Reciprocity.RegularWeight.PadicGroups.Iwahori.IdentityTheorem

open ChangeOfWeight Filter NumberField IsLocalRing
open AutomorphyLiftingStatement (Ql Ol)
open LocalLiftingRing (Cf OE)
open scoped Classical

set_option linter.unusedVariables false
noncomputable section
namespace Classicality
namespace DeterminantTrickNilpotent
open EsymmFrobeniusIterate

section
variable {R : ℕ → Type} [∀ n, CommRing (R n)] {U : Ultrafilter ℕ}

theorem comp_zero (T : ComplexTower₂ R) (j i : ℕ) (c : ∀ n, R n) (hc : ∀ᶠ n in (U : Filter ℕ), ∀ v : ComplexCohomology (T.X n i) j, c n • v = 0)
    (x : T.L U j) : (c • x).1 i = 0 := by
  show c • x.1 i = 0
  obtain ⟨v, hv⟩ := Submodule.Quotient.mk_surjective _ (x.1 i)
  rw [← hv]
  show (Submodule.Quotient.mk (c • v) : (∀ n, ComplexCohomology (T.X n i) j) ⧸ UPz U R (fun n => ComplexCohomology (T.X n i) j)) = 0
  rw [Submodule.Quotient.mk_eq_zero]
  show ∀ᶠ n in (U : Filter ℕ), (c • v) n = 0
  filter_upwards [hc] with n hn
  exact hn (v n)
end

theorem det_kill {M S : Type} [AddCommGroup M] [CommRing S] [Module S M] {s : ℕ} (A : Matrix (Fin s) (Fin s) S)
    (y : Fin s → M) (h : ∀ k, ∑ m, A k m • y m = 0) (i : Fin s) : A.det • y i = 0 := by
  have key : ∑ k, A.adjugate i k • ∑ m, A k m • y m = A.det • y i := by
    simp_rw [Finset.smul_sum, smul_smul]
    rw [Finset.sum_comm]
    simp_rw [← Finset.sum_smul]
    have e : ∀ m, ∑ k, A.adjugate i k * A k m = (A.adjugate * A) i m := fun m => rfl
    simp_rw [e, Matrix.adjugate_mul, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul, mul_ite, mul_one, mul_zero,
      ite_smul, zero_smul, Finset.sum_ite_eq, Finset.mem_univ, if_true]
  rw [← key]
  simp [h]

section
variable (l : ℕ) [Fact l.Prime]

theorem det_one_sub {s : ℕ} (N : Matrix (Fin s) (Fin s) (Ql l)) (hN : ∀ a b, ‖N a b‖ < 1) : (1 - N).det ≠ 0 := by
  let N' : Matrix (Fin s) (Fin s) (Ol l) := fun a b => ⟨N a b, mem_of_norm l (hN a b).le⟩
  have hm : (Ol l).subtype.mapMatrix (1 - N') = 1 - N := by
    rw [map_sub, map_one]; rfl
  have hr : (residue (Ol l)).mapMatrix (1 - N') = 1 := by
    rw [map_sub, map_one, sub_eq_self]
    ext a b
    exact (norm_lt_iff l (N' a b)).2 (hN a b)
  have h1 : residue (Ol l) (1 - N').det = 1 := by rw [RingHom.map_det, hr, Matrix.det_one]
  intro h0
  rw [← hm, ← RingHom.map_det] at h0
  have : (1 - N').det = 0 := Subtype.ext h0
  rw [this, map_zero] at h1
  exact zero_ne_one h1

theorem eig_le {s : ℕ} (u : Ql l) (N : Matrix (Fin s) (Fin s) (Ql l)) (ρ : ℝ) (hρ : 0 ≤ ρ) (hN : ∀ a b, ‖N a b‖ ≤ ρ)
    (h : (u • (1 : Matrix (Fin s) (Fin s) (Ql l)) - N).det = 0) : ‖u‖ ≤ ρ := by
  by_contra hlt
  rw [not_le] at hlt
  have hu : u ≠ 0 := by intro h0; rw [h0, norm_zero] at hlt; linarith
  have e : u • (1 : Matrix (Fin s) (Fin s) (Ql l)) - N = u • (1 - u⁻¹ • N) := by
    rw [smul_sub, smul_smul, mul_inv_cancel₀ hu, one_smul]
  rw [e, Matrix.det_smul] at h
  have h2 := det_one_sub l (u⁻¹ • N) (fun a b => by
    rw [Matrix.smul_apply, smul_eq_mul, norm_mul, norm_inv, inv_mul_lt_iff₀ (by linarith)]
    linarith [hN a b])
  exact h2 ((mul_eq_zero.1 h).resolve_left (pow_ne_zero _ hu))
end

section
variable {l : ℕ} [Fact l.Prime] {E : Cf l}

theorem norm_le_one (o : OE E) : ‖(o : Ql l)‖ ≤ 1 := norm_le_of_mem l (Subring.mem_inf.1 o.2).2

def spK {R : ℕ → Type} [∀ n, CommRing (R n)] {U : Ultrafilter ℕ} (T : ComplexTower₂ R) (j : ℕ) (α : OE E →+* ∀ n, R n) {r : ℕ}
    (y : Fin r → T.L U j) (w : OE E) : AddSubgroup (T.L U j) where
  carrier := {x | ∃ a : Fin r → OE E, x = ∑ k, α (a k) • (α w • y k)}
  add_mem' := by
    rintro _ _ ⟨a, rfl⟩ ⟨a', rfl⟩
    exact ⟨a + a', by simp only [Pi.add_apply, map_add, add_smul, Finset.sum_add_distrib]⟩
  zero_mem' := ⟨0, by simp⟩
  neg_mem' := by
    rintro _ ⟨a, rfl⟩
    exact ⟨-a, by simp only [Pi.neg_apply, map_neg, neg_smul, Finset.sum_neg_distrib]⟩

theorem norm_lt_one_of_nilpotent_on_cohomology (hD : T.TwDep) {R : ℕ → Type} [∀ n, CommRing (R n)] {U : Ultrafilter ℕ} [IsDiscreteValuationRing (OE E)]
    {ϖ : OE E} (α : OE E →+* ∀ n, R n) (T : ComplexTower₂ R) (j : ℕ) (ζ : (∀ n, R n) →+* Ql l) (b : ∀ n, R n)
    (hok : CoefficientRingConditions l (OE E) E ϖ) (hB : T.Bdd U) (hN : ∀ x ∈ maximalIdeal (OE E), T.Nil U (α x)) (hF : IsFiniteUpToPower α l (T.L U j))
    (hζ : ∀ o, ζ (α o) = o) (hz : ¬ ZeroAt (RingHom.ker ζ) (T.L U j))
    (hb : ∀ i, ∃ e : ℕ, ∀ᶠ n in (U : Filter ℕ), ∀ v : ComplexCohomology (T.X n i) j, b n ^ e • v = 0) : ‖ζ b‖ < 1 := by
  haveI := hok.cpl
  obtain ⟨c, r, y, hy⟩ := hF
  set lam : ∀ n, R n := (l : ∀ n, R n) ^ c with hlam
  have hlζ : ζ lam = (l : Ql l) ^ c := by rw [hlam, map_pow, map_natCast]
  have hlne : (l : Ql l) ≠ 0 := Nat.cast_ne_zero.2 (Fact.out : l.Prime).ne_zero
  have hl0 : (l : OE E) ≠ 0 := by
    intro h
    have h' := congrArg (fun o : OE E => (o : Ql l)) h
    simp only [Subring.coe_natCast, ZeroMemClass.coe_zero] at h'
    exact hlne h'
  obtain ⟨v, u₁, hlu⟩ := IsDiscreteValuationRing.eq_unit_mul_pow_irreducible hl0 hok.irr
  have hnl : ‖(l : Ql l)‖ = ‖(ϖ : Ql l)‖ ^ v := by
    have h' := congrArg (fun o : OE E => ‖(o : Ql l)‖) hlu
    simp only [Subring.coe_natCast, Subring.coe_mul, Subring.coe_pow, norm_mul, norm_pow, unit_norm l E u₁, one_mul] at h'
    exact h'
  have hl1 : ‖(l : Ql l)‖ < 1 := by
    have := (norm_lt_iff l (l : Ol l)).1 (by rw [map_natCast]; exact res_l l)
    simpa using this
  have hv : v ≠ 0 := by rintro rfl; rw [hnl, pow_zero] at hl1; exact lt_irrefl _ hl1
  have hϖ1 : ‖(ϖ : Ql l)‖ < 1 := (pow_lt_one_iff_of_nonneg (norm_nonneg _) hv).1 (hnl ▸ hl1)
  have hϖ0 : (ϖ : Ql l) ≠ 0 := fun h => hok.irr.ne_zero (Subtype.ext h)
  set K := v * c + 1 with hK
  let S₁ := spK T j α y (ϖ ^ K)
  have hdep := hD R U T j hB
  have hc1 : T.IsClosedInLimit U j S₁ := hdep.2.2.2.2 (OE E) α r (fun k => α (ϖ ^ K) • y k) hN
  let S₀ : AddSubgroup (T.L U j) := S₁.comap (DistribMulAction.toAddMonoidHom (T.L U j) lam)
  have hc0 : T.IsClosedInLimit U j S₀ := (hdep.2.2.2.1 lam S₁ hc1).2.1
  have hfinO : Finite (OE E ⧸ Ideal.span {ϖ ^ K}) := by
    haveI : Finite (OE E ⧸ Ideal.span {ϖ}) := by
      rw [← (IsDiscreteValuationRing.irreducible_iff_uniformizer ϖ).1 hok.irr]; exact hok.fin
    rw [← Ideal.span_singleton_pow]
    exact Ideal.finite_quotient_pow (Submodule.fg_span_singleton ϖ) K
  choose a ha using hy
  have hdiff : ∀ x x', (fun k => Ideal.Quotient.mk (Ideal.span {ϖ ^ K}) (a x k)) =
      (fun k => Ideal.Quotient.mk (Ideal.span {ϖ ^ K}) (a x' k)) → -x + x' ∈ S₀ := by
    intro x x' h
    have : ∀ k, ∃ d, d * ϖ ^ K = a x' k - a x k := fun k =>
      Ideal.mem_span_singleton'.1 (Ideal.Quotient.eq.1 (congrFun h k).symm)
    choose d hd using this
    refine ⟨d, ?_⟩
    show lam • (-x + x') = _
    rw [smul_add, smul_neg, ha, ha, neg_add_eq_sub, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [← sub_smul, ← map_sub, ← hd k, map_mul, mul_smul]
  let ψ : T.L U j → (Fin r → OE E ⧸ Ideal.span {ϖ ^ K}) := fun x k => Ideal.Quotient.mk _ (a x k)
  have hfinQ : Finite (T.L U j ⧸ S₀) := by
    let g : Set.range ψ → T.L U j ⧸ S₀ := fun w => (QuotientAddGroup.mk w.2.choose : T.L U j ⧸ S₀)
    refine Finite.of_surjective g fun q => ?_
    obtain ⟨x, rfl⟩ := QuotientAddGroup.mk_surjective q
    refine ⟨⟨ψ x, x, rfl⟩, ?_⟩
    exact QuotientAddGroup.eq.2 (hdiff _ _ (⟨ψ x, x, rfl⟩ : Set.range ψ).2.choose_spec)
  obtain ⟨i, hi⟩ := hdep.2.1 S₀ hc0 AddSubgroup.finiteIndex_of_finite_quotient
  obtain ⟨e, he⟩ := hb i
  have hbe : ∀ x : T.L U j, b ^ e • x ∈ S₀ := fun x =>
    hi _ (comp_zero T j i (b ^ e) (by simpa only [Pi.pow_apply] using he) x)
  have hd' : ∀ k, ∃ d : Fin r → OE E, lam • b ^ e • y k = ∑ m, α (d m) • (α (ϖ ^ K) • y m) := fun k => hbe (y k)
  choose d hd using hd'
  let A : Matrix (Fin r) (Fin r) (∀ n, R n) := fun k m => (if k = m then lam * b ^ e else 0) - α (d k m) * α (ϖ ^ K)
  have hA : ∀ k, ∑ m, A k m • y m = 0 := by
    intro k
    simp only [A, sub_smul, Finset.sum_sub_distrib, ite_smul, zero_smul, Finset.sum_ite_eq, Finset.mem_univ, if_true,
      mul_smul]
    rw [hd k, sub_self]
  have hdet : ∀ m, A.det • y m = 0 := det_kill A y hA
  have hdetL : ∀ x : T.L U j, (A.det * lam) • x = 0 := by
    intro x
    rw [mul_smul, ha x, Finset.smul_sum]
    refine Finset.sum_eq_zero fun k _ => ?_
    rw [smul_comm, hdet, smul_zero]
  have hker : ζ A.det = 0 := by
    by_contra hne
    apply hz
    intro x
    refine ⟨A.det * lam, ?_, hdetL x⟩
    rw [RingHom.mem_ker, map_mul, hlζ]
    exact mul_ne_zero hne (pow_ne_zero _ hlne)
  have hmat : ζ.mapMatrix A = ((l : Ql l) ^ c * ζ b ^ e) • (1 : Matrix (Fin r) (Fin r) (Ql l)) -
      Matrix.of fun k m => (d k m : Ql l) * (ϖ : Ql l) ^ K := by
    ext k m
    show ζ (A k m) = _
    simp only [A, Matrix.sub_apply, Matrix.smul_apply, Matrix.one_apply,
      map_sub, map_mul, hζ, apply_ite ζ, map_zero, smul_eq_mul, mul_ite, mul_one, mul_zero, hlζ, map_pow,
      Subring.coe_pow, Matrix.of_apply]
  have hdet0 : (((l : Ql l) ^ c * ζ b ^ e) • (1 : Matrix (Fin r) (Fin r) (Ql l)) -
      Matrix.of fun k m => (d k m : Ql l) * (ϖ : Ql l) ^ K).det = 0 := by
    rw [← hmat, ← RingHom.map_det, hker]
  have hle := eig_le l _ _ (‖(ϖ : Ql l)‖ ^ K) (by positivity) (fun k m => by
    rw [Matrix.of_apply, norm_mul, norm_pow]; exact mul_le_of_le_one_left (by positivity) (norm_le_one _)) hdet0
  rw [norm_mul, norm_pow, norm_pow, hnl, hK, pow_succ, pow_mul] at hle
  have hpos : 0 < (‖(ϖ : Ql l)‖ ^ v) ^ c := by have := norm_pos_iff.2 hϖ0; positivity
  have h2 : ‖ζ b‖ ^ e ≤ ‖(ϖ : Ql l)‖ := le_of_mul_le_mul_left hle hpos
  by_contra h3
  rw [not_lt] at h3
  linarith [one_le_pow₀ (n := e) h3]
end
end DeterminantTrickNilpotent
end Classicality

open ChangeOfWeight Filter NumberField IsLocalRing
open AdelicSymplecticBasics (Pl Fv)
open UnitaryLift (cP)
open CharactersWithLocalConditions (Fld)
open AutomorphyLiftingStatement (Ql Ol)
open LocalLiftingRing (Cf OE)
open ArithmeticGroupCohomology (GLa GLq)
open IwahoriModel (Rank)
open NormFunctor (LvJ IsHyperspecialOutsideLevel)
open scoped Classical

set_option linter.unusedVariables false
noncomputable section
namespace Classicality
namespace DiagonalUOperatorResidueFinite
section
variable [Rank] {l : ℕ} [Fact l.Prime] {E : Cf l} {L : Fld} [NumberField L] [IsCMField L] {q : ℕ} {U : Ultrafilter ℕ}
  {Λ : AuxiliaryLocalData L l q U} {𝒬 : GlobalLevelData Λ Rank.r (GLa L Rank.r)}

theorem exists_invariant_esymm₂ {A : Type} [CommRing A] (J : Ideal A) (n : ℕ) (i : Fin q) (k : ℕ) : ∃ y, 𝒬.IsElementarySymmetricInvariant J n i k y := by
  refine ⟨⟨NormFunctor.elementarySymmetricValue (fun a => (𝒬.t J n (i, a) : 𝒬.R J n)) k, fun w => ?_⟩, rfl⟩
  have h : ∀ a, w • (𝒬.t J n (i, a) : 𝒬.R J n) = (𝒬.t J n (i, w i a) : 𝒬.R J n) :=
    fun a => NormFunctor.DiamondLaurentRing.smul_t (NormFunctor.WQ q Rank.r) w (i, a)
  conv_rhs => rw [← NormFunctor.DiamondLaurentRing.esymm_comp_perm₂ (fun a => (𝒬.t J n (i, a) : 𝒬.R J n)) (w i) k]
  simp only [NormFunctor.elementarySymmetricValue, Finset.smul_sum, Finset.smul_prod', h, Function.comp_apply]

omit [Rank] in
theorem exG_anti {V : Type} {m : ℕ} (v : V × Bool) : StrictAnti (exG (Sum.inl () : IxG V m) v) := by
  intro a b hab
  have : a.val < b.val := hab
  simp only [exG]
  split_ifs <;> omega

theorem diag_of (hLI : T.LocalIwahoriFactorisation) {J₀ : LvJ L Rank.r} [IsDiscreteValuationRing (OE E)] (X : GLmLevelInput l E L Λ 𝒬) (hok : X.Ok J₀)
    {C : ℕ} {η₀ : X.Lc.dbl.Emb → Fin Rank.r → ℤ}
    (𝔟 : MonoidActionMatrices (PowerSeries (OE E)) X.PG.Δ (X.Lc.dbl.MonomialExponent Rank.r) (PowerSeries.C X.ϖ) LocalDataAtPrime.deg C) (hp : LocalDataAtPrime.Pts X.β η₀ 𝔟) :
    (∀ j i, j ≠ i → 𝔟.a (X.PG.t (Sum.inl ())) j i = 0) ∧
      ∀ j, PowerSeries.C X.ϖ ^ LocalDataAtPrime.deg j ∣ 𝔟.a (X.PG.t (Sum.inl ())) j j := by
  obtain ⟨-, -, -, -, h5⟩ := hLI l (OE E) E X.ϖ X.Lc.dbl hok.coefficientConditions Rank.r
  have gen : ∀ (Δ : Submonoid (X.Lc.dbl.G Rank.r)) (hΔ : Δ = X.Lc.dbl.IwahoriDominantMonoid Rank.r)
      (𝔟 : MonoidActionMatrices (PowerSeries (OE E)) Δ (X.Lc.dbl.MonomialExponent Rank.r) (PowerSeries.C X.ϖ) LocalDataAtPrime.deg C) (t : Δ),
      LocalDataAtPrime.Pts X.β η₀ 𝔟 → (t : X.Lc.dbl.G Rank.r) = X.Lc.dbl.tor (exG (Sum.inl () : IxG X.Lc.V Rank.r)) →
      (∀ j i, j ≠ i → 𝔟.a t j i = 0) ∧ ∀ j, PowerSeries.C X.ϖ ^ LocalDataAtPrime.deg j ∣ 𝔟.a t j j := by
    intro Δ hΔ
    subst hΔ
    intro 𝔟 t hp ht
    have hmem : X.Lc.dbl.tor (exG (Sum.inl () : IxG X.Lc.V Rank.r)) ∈ X.Lc.dbl.IwahoriDominantMonoid Rank.r := ht ▸ t.2
    have e : t = ⟨_, hmem⟩ := Subtype.ext ht
    subst e
    exact h5 C X.β η₀ 𝔟 hp ptsId_holds _ hmem (fun v => exG_anti v)
  exact gen X.PG.Δ hok.kg.2 𝔟 (X.PG.t (Sum.inl ())) hp (hok.tg _)

theorem heckeValuesResidueFinite_of (hBG : T.GeneralLinearCohomologyBounds) (hFO : T.FibreTowerFinite) (hLI : T.LocalIwahoriFactorisation) (hD : T.TwDep) (hTP : T.PointTowerBoundedNilpotent) (hHN : T.HeckeResiduallyFiniteField) :
    T.HeckeValuesResidueFinite := by
  intro _ l _ L _ _ J₀
  obtain ⟨f, hf, hH⟩ := hHN l L J₀
  refine ⟨f, hf, ?_⟩
  intro E q U _ Λ 𝒬 X S ix hr hok hgl hgood hw hk
  obtain ⟨C, η₀, 𝔟, M₀, hpts, hmono, j₀, hnz⟩ := hok.occ
  have hI : X.Pk.𝒟.I = Ideal.span {X.ϖ} := X.Pk.hD.I.trans (X.Pk.hE.I.trans X.Pk.hC.I)
  have hmax : maximalIdeal (OE E) = Ideal.span {X.ϖ} :=
    (IsDiscreteValuationRing.irreducible_iff_uniformizer X.ϖ).1 hok.coefficientConditions.irr
  have hlJ : ((l : ℕ) : OE E) ∈ Ideal.span {X.ϖ} := hmax ▸ hok.coefficientConditions.pm
  have hηJ : ∀ a, X.η a ∈ Ideal.span {X.ϖ} := fun a => Ideal.mem_span_singleton.2 (hok.eta a)
  have hbg := hBG L Rank.r l q q U Λ 𝒬 J₀ S ix (OE E) (OE E) (X.Lc.dbl.G Rank.r) (IxG X.Lc.V Rank.r) (Ideal.span {X.ϖ}) X.η
    (cStd (OE E) q Rank.r) X.Pk X.PG X.Gl.jG hr hgl hgood hok.generalLinearAtP₂ hηJ hlJ
  have hdg := diag_of hLI X hok 𝔟 hpts
  have hfo := hFO l E X.ϖ _ _ _ (GLLines L Rank.r) _ U _ X.Pk.𝒟 X.PG IntegralDuality.InvariantDownwardFamily.all IntegralDuality.InvariantDownwardFamily.emp _ LocalDataAtPrime.deg C 𝔟 M₀ (Sum.inl ()) X.h
    X.u₀ hok.coefficientConditions hI hbg.1 hmono hdg.1 hdg.2
  have hFU : IsFiniteUpToPower (X.Pk.𝒟.al (IxG X.Lc.V Rank.r)) l ((X.tT M₀).L U j₀) := hfo.2.1 j₀
  obtain ⟨hBd, hNl⟩ := hTP l L J₀ E q U Λ 𝒬 X S ix hr hok hgl hgood hw hk C η₀ 𝔟 M₀ hpts hmono
  have key : ∀ x, RootHeckeOperators X ix x → ‖X.ζ (x ^ l ^ f - x)‖ < 1 := fun x hx =>
    DeterminantTrickNilpotent.norm_lt_one_of_nilpotent_on_cohomology hD (X.Pk.𝒟.al _) (X.tT M₀) j₀ X.ζ (x ^ l ^ f - x) hok.coefficientConditions hBd hNl hFU hok.con hnz
      (fun i => (hH E q U Λ 𝒬 X S ix hr hok hgl hgood hw hk C η₀ 𝔟 M₀ hpts hmono x hx i).imp
        fun e he => he.mono fun n hn => hn j₀)
  refine ⟨fun i k a hva => ?_, fun i k j hk0 hj => ?_⟩
  · have hex : ∀ n, ∃ y, 𝒬.IsElementarySymmetricInvariant X.I n i k y := fun n => exists_invariant_esymm₂ X.I n i k
    choose y hy using hex
    have ha := hva y hy
    have := key _ (Or.inl ⟨i, k, y, hy, rfl⟩)
    rwa [map_sub, map_pow, ha] at this
  · have := key _ (Or.inr ⟨i, k, j, hk0, hj, rfl⟩)
    rwa [map_sub, map_pow] at this
end
end DiagonalUOperatorResidueFinite

theorem ResFldOfR_holds (hBG : T.GeneralLinearCohomologyBounds) (hFO : T.FibreTowerFinite) (hLI : T.LocalIwahoriFactorisation) (hD : T.TwDep) (hTP : T.PointTowerBoundedNilpotent) (hHN : T.HeckeResiduallyFiniteField) :
    T.ResFld :=
  residueField_of_heckeValues_residue (DiagonalUOperatorResidueFinite.heckeValuesResidueFinite_of hBG hFO hLI hD hTP hHN)
end Classicality
