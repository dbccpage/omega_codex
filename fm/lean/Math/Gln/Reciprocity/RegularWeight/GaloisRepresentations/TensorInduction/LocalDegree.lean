import Gln.Reciprocity.RegularWeight.GaloisRepresentations.SteinbergBlocks.Statements
import Gln.Functoriality.SmallRank.GaloisRepresentations.LocalLiftingRings.UnramifiedQuotient
import Gln.Functoriality.SmallRank.AutomorphicForms.DefiniteUnitaryGroups.PlaceRepresentatives
import Gln.Functoriality.SmallRank.GaloisRepresentations.UnitaryGroups.Places
import Gln.Functoriality.SmallRank.GaloisRepresentations.AutomorphyLifting.DoubleCosetCount
import Gln.Functoriality.SmallRank.GaloisRepresentations.SingleFactorLifting.QuadraticStep
import Gln.Functoriality.SmallRank.GaloisRepresentations.DworkMonodromy.CharacterSums
import Gln.Functoriality.SmallRank.GaloisRepresentations.Crystallinity.DefiniteGroupCongruences
import Gln.Functoriality.SmallRank.PadicHodgeTheory.AdmissibleRepresentations.DecompositionGroup
import Gln.Reciprocity.RegularWeight.GaloisRepresentations.SteinbergBlocks.StableEigenlines
import Gln.Reciprocity.RegularWeight.PadicHodgeTheory.SemistablePeriods.Defs
import Gln.Functoriality.SmallRank.PadicHodgeTheory.AdmissibleRepresentations.UnramifiedCrystalline
section

open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing Polynomial

namespace SemistableCompatibility.RootsOfUnityLocalDegree
variable {p : ℕ} [Fact p.Prime]

lemma pow_ne_norm_p {y : ℚ_[p]} (hy : y ≠ 0) {m : ℕ} (hm : 2 ≤ m) : ‖y‖ ^ m ≠ ‖(p : ℚ_[p])‖ := by
  intro e
  have hp : (1 : ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).one_lt
  rw [Padic.norm_eq_zpow_neg_valuation hy, Padic.norm_p, ← zpow_natCast, ← zpow_mul,
    ← zpow_neg_one] at e
  have e2 := zpow_right_injective₀ (by positivity : (0 : ℝ) < p) hp.ne' e
  have : (y.valuation) * (m : ℤ) = 1 := by linarith
  have h3 : (m : ℤ) ∣ 1 := ⟨y.valuation, by rw [← this]; ring⟩
  have : (m : ℤ) ≤ 1 := Int.le_of_dvd one_pos h3
  omega

lemma norm_one_sub_pow_le {x : ℚ_[p]} (hx : ‖x‖ ≤ 1) (k : ℕ) : ‖1 - x ^ k‖ ≤ ‖1 - x‖ := by
  rw [← mul_neg_geom_sum, norm_mul]
  refine mul_le_of_le_one_right (norm_nonneg _) ?_
  refine IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg zero_le_one fun i _ => ?_
  rw [norm_pow]; exact pow_le_one₀ (norm_nonneg _) hx

lemma norm_of_root {x : ℚ_[p]} {n : ℕ} (hn : 0 < n) (h : x ^ n = 1) : ‖x‖ = 1 := by
  have := congrArg norm h
  rw [norm_pow, norm_one] at this
  exact (pow_eq_one_iff_of_nonneg (norm_nonneg _) hn.ne').1 this

lemma no_prim (hp : p ≠ 2) {ζ : ℚ_[p]} (hζ : IsPrimitiveRoot ζ p) : False := by
  have pp := (Fact.out : p.Prime)
  have p0 : 0 < p := pp.pos
  have e := congrArg (fun f => ‖Polynomial.eval 1 f‖) (cyclotomic_eq_prod_X_sub_primitiveRoots hζ)
  simp only [eval_one_cyclotomic_prime, eval_prod, eval_sub, eval_X, eval_C, norm_prod] at e
  have key : ∀ μ ∈ primitiveRoots p ℚ_[p], ‖1 - μ‖ = ‖1 - ζ‖ := by
    intro μ hμ
    have hμ' := (mem_primitiveRoots p0).1 hμ
    obtain ⟨i, -, hi⟩ := hζ.eq_pow_of_pow_eq_one hμ'.pow_eq_one
    obtain ⟨k, -, hk⟩ := hμ'.eq_pow_of_pow_eq_one hζ.pow_eq_one
    refine le_antisymm ?_ ?_
    · rw [← hi]; exact norm_one_sub_pow_le (norm_of_root p0 hζ.pow_eq_one).le i
    · rw [← hk]; exact norm_one_sub_pow_le (norm_of_root p0 hμ'.pow_eq_one).le k
  rw [Finset.prod_congr rfl key, Finset.prod_const, hζ.card_primitiveRoots, Nat.totient_prime pp] at e
  have y0 : (1 : ℚ_[p]) - ζ ≠ 0 := sub_ne_zero.2 (Ne.symm (hζ.ne_one pp.one_lt))
  have h2 : 2 ≤ p - 1 := by have := pp.two_le; omega
  exact pow_ne_norm_p y0 h2 e.symm

lemma no_sqrt (a : ℚ_[2]) (h : a ^ 2 = -1) : False := by
  have e : (a + 1) ^ 2 = 2 * a := by linear_combination h
  have n1 : ‖a‖ = 1 := norm_of_root (n := 4) (by norm_num) (by rw [show 4 = 2 * 2 from rfl, pow_mul, h]; norm_num)
  have := congrArg norm e
  rw [norm_pow, norm_mul, n1, mul_one] at this
  have y0 : a + 1 ≠ 0 := fun c => by
    rw [c] at e; have : a = 0 := by simpa using e.symm
    rw [this] at n1; simp at n1
  exact pow_ne_norm_p (p := 2) y0 le_rfl (by exact_mod_cast this)

end SemistableCompatibility.RootsOfUnityLocalDegree

namespace SemistableCompatibility.RootsOfUnityLocalDegree
variable {p : ℕ} [Fact p.Prime]

lemma root_out (p : ℕ) [Fact p.Prime] : ∃ z : Qb, z ^ (2 * p) = 1 ∧
    ∀ (j : Qb →+* Ql p) (a : ℚ_[p]), j z ≠ algebraMap ℚ_[p] (Ql p) a := by
  by_cases h2 : p = 2
  · subst h2
    obtain ⟨z, hz⟩ := IsAlgClosed.exists_pow_nat_eq (-1 : Qb) two_pos
    refine ⟨z, by rw [pow_mul, hz]; norm_num, fun j a e => no_sqrt a ?_⟩
    apply (algebraMap ℚ_[2] (Ql 2)).injective
    rw [map_pow, ← e, ← map_pow, hz]; simp
  · have : NeZero p := ⟨(Fact.out : p.Prime).ne_zero⟩
    obtain ⟨ζ, hζ⟩ := HasEnoughRootsOfUnity.exists_primitiveRoot Qb p
    refine ⟨ζ, by rw [mul_comm, pow_mul, hζ.pow_eq_one, one_pow], fun j a e => no_prim h2 (ζ := a) ?_⟩
    have h1 := hζ.map_of_injective j.injective
    rw [e] at h1
    exact h1.of_map_of_injective (algebraMap ℚ_[p] (Ql p)).injective

lemma exists_move {x : Ql p} (hx : ∀ a : ℚ_[p], x ≠ algebraMap ℚ_[p] (Ql p) a) :
    ∃ γ : Ql p ≃ₐ[ℚ_[p]] Ql p, γ x ≠ x := by
  by_contra! H
  have : IsGalois ℚ_[p] (Ql p) := IsAlgClosure.isGalois _ _
  have hm : x ∈ (⊥ : IntermediateField ℚ_[p] (Ql p)) := by
    rw [← InfiniteGalois.fixedField_fixingSubgroup (⊥ : IntermediateField ℚ_[p] (Ql p)),
      IntermediateField.mem_fixedField_iff]
    exact fun γ _ => H γ
  obtain ⟨a, ha⟩ := IntermediateField.mem_bot.1 hm
  exact hx a ha.symm

lemma emb_finite (K : Fld) [FiniteDimensional ℚ K] : (PerfectRingCohomology.Emb p K P).Finite := by
  have : Finite (K →+* Ql p) := Finite.of_injective (fun f : K →+* Ql p => f.toRatAlgHom)
    fun f g h => RingHom.ext fun a => by simpa using congrArg (fun u : K →ₐ[ℚ] Ql p => u a) h
  exact Set.toFinite _

end SemistableCompatibility.RootsOfUnityLocalDegree

namespace SemistableCompatibility
open RootsOfUnityLocalDegree

theorem muDeg : SemistableCompatibility.T.MuDeg := by
  intro p _ K hK hMu P hP hpP
  obtain ⟨z, hz, hzn⟩ := root_out p
  obtain ⟨j, hj⟩ := LocalLiftingRing.B.exists_j hP hpP
  obtain ⟨γ, hγ⟩ := exists_move (hzn j)
  let τ₁ : K →+* Ql p := j.comp K.val.toRingHom
  let τ₂ : K →+* Ql p := ((γ : Ql p →+* Ql p).comp j).comp K.val.toRingHom
  have m1 : τ₁ ∈ PerfectRingCohomology.Emb p K P := ⟨j, hj, fun a => rfl⟩
  have m2 : τ₂ ∈ PerfectRingCohomology.Emb p K P := ⟨(γ : Ql p →+* Ql p).comp j,
    fun x => by rw [hj x]; simp [LocalLiftingRing.B.norm_gal], fun a => rfl⟩
  have ne : τ₁ ≠ τ₂ := fun e => hγ (congrArg (fun f : K →+* Ql p => f ⟨z, hMu z hz⟩) e).symm
  calc 2 = ({τ₁, τ₂} : Set (K →+* Ql p)).ncard := (Set.ncard_pair ne).symm
    _ ≤ _ := Set.ncard_le_ncard (by
        intro x hx; rcases hx with rfl | rfl
        · exact m1
        · exact m2) (emb_finite (P := P) K)

end SemistableCompatibility
end
section

open scoped Matrix Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement

noncomputable section
namespace SemistableCompatibility.SplitReducibleGalois

theorem mem_gal_sup {K₁ K₂ : Fld} {h : G} (h₁ : h ∈ Gal K₁) (h₂ : h ∈ Gal K₂) : h ∈ Gal (K₁ ⊔ K₂) := by
  have e1 : K₁ ≤ IntermediateField.fixedField (Subgroup.zpowers h) :=
    (IntermediateField.le_iff_le _ _).2 ((Subgroup.zpowers_le).2 h₁)
  have e2 : K₂ ≤ IntermediateField.fixedField (Subgroup.zpowers h) :=
    (IntermediateField.le_iff_le _ _).2 ((Subgroup.zpowers_le).2 h₂)
  exact (Subgroup.zpowers_le).1 ((IntermediateField.le_iff_le _ _).1 (sup_le e1 e2))

theorem gal_mono {K₁ K₂ : Fld} (hle : K₁ ≤ K₂) {h : G} (hh : h ∈ Gal K₂) : h ∈ Gal K₁ :=
  IntermediateField.fixingSubgroup_antitone hle hh

theorem conj_mem_gal (K : Fld) (g : G) {h : G} (hh : h ∈ Gal (K.map (g : Qb →ₐ[ℚ] Qb))) :
    g⁻¹ * h * g ∈ Gal K := by
  intro x
  have hx : (g : Qb →ₐ[ℚ] Qb) x.1 ∈ K.map (g : Qb →ₐ[ℚ] Qb) := ⟨x.1, x.2, rfl⟩
  have := hh ⟨_, hx⟩
  change (g⁻¹ * h * g) x.1 = x.1
  simp only [AlgEquiv.mul_apply]
  change h (g x.1) = g x.1 at this
  rw [this, ← AlgEquiv.mul_apply, inv_mul_cancel, AlgEquiv.one_apply]

theorem fd_map (K : Fld) (g : G) (hK : FiniteDimensional ℚ K) :
    FiniteDimensional ℚ (K.map (g : Qb →ₐ[ℚ] Qb)) :=
  LinearEquiv.finiteDimensional (IntermediateField.equivMap K (g : Qb →ₐ[ℚ] Qb)).toLinearEquiv

theorem fd_sup (K₁ K₂ : Fld) (h₁ : FiniteDimensional ℚ K₁) (h₂ : FiniteDimensional ℚ K₂) :
    FiniteDimensional ℚ (K₁ ⊔ K₂ : Fld) := inferInstance

theorem line_of {F : Type*} [Field F] {V : Submodule F (Fin 2 → F)} (h0 : V ≠ ⊥) (h1 : V ≠ ⊤) :
    ∃ v : Fin 2 → F, v ≠ 0 ∧ V = Submodule.span F {v} := by
  have hlt : Module.finrank F V < 2 := by
    have := Submodule.finrank_lt h1
    simpa using this
  have hne : Module.finrank F V ≠ 0 := by
    intro h; exact h0 (Submodule.finrank_eq_zero.1 h)
  have h1' : Module.finrank F V = 1 := by omega
  obtain ⟨v, hv, hsp⟩ := finrank_eq_one_iff'.1 h1'
  refine ⟨v.1, fun h => hv (Subtype.ext h), ?_⟩
  apply le_antisymm
  · intro x hx
    obtain ⟨c, hc⟩ := hsp ⟨x, hx⟩
    rw [Submodule.mem_span_singleton]
    exact ⟨c, congrArg Subtype.val hc⟩
  · rw [Submodule.span_le, Set.singleton_subset_iff]
    exact v.2

theorem eig_of {F : Type*} [Field F] {A : Matrix (Fin 2) (Fin 2) F} {v : Fin 2 → F}
    (h : A *ᵥ v ∈ Submodule.span F {v}) : ∃ c : F, A *ᵥ v = c • v := by
  obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.1 h
  exact ⟨c, hc.symm⟩

theorem gen_mul {p : ℕ} [Fact p.Prime] {H : Subgroup G} {r : Rep 2 (Ol p)} (hr : IsRep H r) {a b : G}
    (ha : a ∈ H) (hb : b ∈ H) : ((gen r (a * b) : GL (Fin 2) (Ql p)) : Matrix (Fin 2) (Fin 2) (Ql p)) =
      (gen r a : Matrix (Fin 2) (Fin 2) (Ql p)) * (gen r b : Matrix (Fin 2) (Fin 2) (Ql p)) := by
  simp only [gen, hr.1 a ha b hb, map_mul, Units.val_mul]

theorem rep_one {p : ℕ} [Fact p.Prime] {H : Subgroup G} {A : Rep 2 (Ol p)} (hA : IsRep H A) : A 1 = 1 := by
  have h := hA.1 1 (one_mem _) 1 (one_mem _)
  rw [one_mul] at h
  exact (mul_eq_left.mp h.symm)

theorem gen_one {p : ℕ} [Fact p.Prime] {H : Subgroup G} {A : Rep 2 (Ol p)} (hA : IsRep H A) : gen A 1 = 1 := by
  simp [gen, rep_one hA]

def Split {p : ℕ} [Fact p.Prime] (K : Fld) (r : Rep 2 (Ol p)) (v : Fin 2 → Fin 2 → Ql p) : Prop :=
  LinearIndependent (Ql p) v ∧ ∀ h ∈ Gal K, ∀ i, ∃ c : Ql p,
    (gen r h : Matrix (Fin 2) (Fin 2) (Ql p)) *ᵥ v i = c • v i

theorem split_of_red {p : ℕ} [Fact p.Prime] {k K' : Fld} {r : Rep 2 (Ol p)} (hrep : IsRep (Gal k) r)
    (hss : AutomorphicRepresentationsGL.IsSemisimpleOn₂ (Gal k) (gen r)) (hkK : k ≤ K') (hfd : FiniteDimensional ℚ K')
    (hred : ¬ Irr (Gal K') (gen r)) :
    ∃ (K : Fld) (v : Fin 2 → Fin 2 → Ql p), k ≤ K ∧ FiniteDimensional ℚ K ∧ Split K r v := by
  unfold Irr at hred
  push Not at hred
  obtain ⟨V, hVi, hV0, hV1⟩ := hred
  obtain ⟨v, hv0, rfl⟩ := line_of hV0 hV1
  by_cases hall : ∀ g ∈ Gal k, (gen r g : Matrix (Fin 2) (Fin 2) (Ql p)) *ᵥ v ∈ Submodule.span (Ql p) {v}
  · have hinv : ∀ g ∈ Gal k, ∀ u ∈ Submodule.span (Ql p) {v},
        (gen r g : Matrix (Fin 2) (Fin 2) (Ql p)) *ᵥ u ∈ Submodule.span (Ql p) {v} := by
      intro g hg u hu
      obtain ⟨a, rfl⟩ := Submodule.mem_span_singleton.1 hu
      rw [Matrix.mulVec_smul]
      exact Submodule.smul_mem _ _ (hall g hg)
    obtain ⟨V', hV'i, hc⟩ := hss _ hinv
    have h0' : V' ≠ ⊥ := by
      rintro rfl; exact hV1 (by simpa using hc.sup_eq_top)
    have h1' : V' ≠ ⊤ := by
      rintro rfl; exact hV0 (by simpa using hc.inf_eq_bot)
    obtain ⟨v', hv'0, rfl⟩ := line_of h0' h1'
    refine ⟨K', ![v, v'], hkK, hfd, ?_, ?_⟩
    · rw [LinearIndependent.pair_iff]
      intro s t hst
      have hs : s • v ∈ Submodule.span (Ql p) {v} := Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self v)
      have ht : s • v ∈ Submodule.span (Ql p) {v'} := by
        rw [eq_neg_of_add_eq_zero_left hst, ← neg_smul]
        exact Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self v')
      have h0 : s • v = 0 := by
        have := hc.inf_eq_bot
        rw [eq_bot_iff] at this
        exact (Submodule.mem_bot _).1 (this ⟨hs, ht⟩)
      have hs0 : s = 0 := by
        rcases smul_eq_zero.1 h0 with h | h
        · exact h
        · exact absurd h hv0
      refine ⟨hs0, ?_⟩
      rw [hs0, zero_smul, zero_add] at hst
      rcases smul_eq_zero.1 hst with h | h
      · exact h
      · exact absurd h hv'0
    · intro h hh i
      have hk : h ∈ Gal k := gal_mono hkK hh
      fin_cases i
      · exact eig_of (hall h hk)
      · exact eig_of (hV'i h hk v' (Submodule.mem_span_singleton_self v'))
  · push Not at hall
    obtain ⟨g, hg, hgv⟩ := hall
    set w := (gen r g : Matrix (Fin 2) (Fin 2) (Ql p)) *ᵥ v with hw
    refine ⟨K' ⊔ K'.map (g : Qb →ₐ[ℚ] Qb), ![v, w], le_trans hkK le_sup_left,
      fd_sup _ _ hfd (fd_map K' g hfd), ?_, ?_⟩
    · rw [LinearIndependent.pair_iff]
      intro s t hst
      by_cases ht : t = 0
      · rw [ht, zero_smul, add_zero] at hst
        refine ⟨?_, ht⟩
        rcases smul_eq_zero.1 hst with h | h
        · exact h
        · exact absurd h hv0
      · exfalso
        apply hgv
        have : w = (-(t⁻¹ * s)) • v := by
          have h2 : t • w = -(s • v) := eq_neg_of_add_eq_zero_right hst
          calc w = t⁻¹ • (t • w) := by rw [smul_smul, inv_mul_cancel₀ ht, one_smul]
            _ = _ := by rw [h2, smul_neg, smul_smul, neg_smul]
        rw [this]
        exact Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self v)
    · intro h hh i
      have hK' : h ∈ Gal K' := gal_mono le_sup_left hh
      have hk : h ∈ Gal k := gal_mono hkK hK'
      have hc : g⁻¹ * h * g ∈ Gal K' := conj_mem_gal K' g (gal_mono le_sup_right hh)
      have hck : g⁻¹ * h * g ∈ Gal k := gal_mono hkK hc
      fin_cases i
      · exact eig_of (hVi h hK' v (Submodule.mem_span_singleton_self v))
      · obtain ⟨c, hcv⟩ := eig_of (hVi _ hc v (Submodule.mem_span_singleton_self v))
        refine ⟨c, ?_⟩
        have e1 : h * g = g * (g⁻¹ * h * g) := by group
        show (gen r h : Matrix (Fin 2) (Fin 2) (Ql p)) *ᵥ w = c • w
        rw [hw, Matrix.mulVec_mulVec, ← gen_mul hrep hk hg, e1, gen_mul hrep hg hck, ← Matrix.mulVec_mulVec, hcv,
          Matrix.mulVec_smul]

end SemistableCompatibility.SplitReducibleGalois
end
end
section

open scoped Matrix Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement Polynomial

noncomputable section
namespace SemistableCompatibility.SplitCharacterCharpoly
open SplitReducibleGalois

variable {p : ℕ} [Fact p.Prime]

def xm (v : Fin 2 → Fin 2 → Ql p) : Matrix (Fin 2) (Fin 2) (Ql p) := Matrix.of fun a i => v i a

theorem isUnit_xm_of_linearIndependent {v : Fin 2 → Fin 2 → Ql p} (hv : LinearIndependent (Ql p) v) : IsUnit (xm v) := by
  rw [← Matrix.linearIndependent_cols_iff_isUnit]
  convert hv using 1
  ext i a; rfl

def am (r : Rep 2 (Ol p)) (h : G) : Matrix (Fin 2) (Fin 2) (Ql p) := (gen r h : Matrix (Fin 2) (Fin 2) (Ql p))

def cm (v : Fin 2 → Fin 2 → Ql p) (r : Rep 2 (Ol p)) (h : G) : Matrix (Fin 2) (Fin 2) (Ql p) :=
  (xm v)⁻¹ * am r h * xm v

def dd (v : Fin 2 → Fin 2 → Ql p) (r : Rep 2 (Ol p)) (i : Fin 2) (h : G) : Ql p := cm v r h i i

theorem exists_mul_eq_mul_diagonal_of_split {K : Fld} {r : Rep 2 (Ol p)} {v : Fin 2 → Fin 2 → Ql p} (hs : Split K r v) {h : G} (hh : h ∈ Gal K) :
    ∃ c : Fin 2 → Ql p, am r h * xm v = xm v * Matrix.diagonal c := by
  choose c hc using hs.2 h hh
  refine ⟨c, ?_⟩
  ext a i
  have := congrFun (hc i) a
  simp only [Matrix.mulVec, dotProduct] at this
  simp only [Matrix.mul_apply, am, xm, Matrix.of_apply, Matrix.diagonal, Pi.smul_apply, smul_eq_mul] at this ⊢
  rw [this]
  simp
  fin_cases i <;> simp [mul_comm]

theorem cm_diag {K : Fld} {r : Rep 2 (Ol p)} {v : Fin 2 → Fin 2 → Ql p} (hs : Split K r v) {h : G} (hh : h ∈ Gal K) :
    cm v r h = Matrix.diagonal fun i => dd v r i h := by
  obtain ⟨c, hc⟩ := exists_mul_eq_mul_diagonal_of_split hs hh
  have hu := isUnit_xm_of_linearIndependent hs.1
  have e : cm v r h = Matrix.diagonal c := by
    unfold cm
    rw [Matrix.mul_assoc, hc, ← Matrix.mul_assoc, Matrix.nonsing_inv_mul _ ((Matrix.isUnit_iff_isUnit_det _).1 hu),
      Matrix.one_mul]
  have : (fun i => dd v r i h) = c := by
    funext i; simp [dd, e]
  rw [this, e]

theorem cm_mul {K : Fld} {r : Rep 2 (Ol p)} {v : Fin 2 → Fin 2 → Ql p} (hv : LinearIndependent (Ql p) v)
    (hr : IsRep (Gal K) r) {a b : G} (ha : a ∈ Gal K) (hb : b ∈ Gal K) : cm v r (a * b) = cm v r a * cm v r b := by
  have hu := isUnit_xm_of_linearIndependent hv
  unfold cm am
  rw [gen_mul hr ha hb]
  simp only [Matrix.mul_assoc]
  congr 2
  rw [← Matrix.mul_assoc (xm v), Matrix.mul_nonsing_inv _ ((Matrix.isUnit_iff_isUnit_det _).1 hu), Matrix.one_mul]

theorem diagonalEntry_mul {K : Fld} {r : Rep 2 (Ol p)} {v : Fin 2 → Fin 2 → Ql p} (hs : Split K r v)
    (hr : IsRep (Gal K) r) {a b : G} (ha : a ∈ Gal K) (hb : b ∈ Gal K) (i : Fin 2) :
    dd v r i (a * b) = dd v r i a * dd v r i b := by
  have e := cm_mul hs.1 hr ha hb
  rw [cm_diag hs ha, cm_diag hs hb, cm_diag hs (mul_mem ha hb), Matrix.diagonal_mul_diagonal] at e
  exact congrFun (Matrix.diagonal_injective e) i

theorem diagonalEntry_one {K : Fld} {r : Rep 2 (Ol p)} {v : Fin 2 → Fin 2 → Ql p} (hs : Split K r v)
    (hr : IsRep (Gal K) r) (i : Fin 2) : dd v r i 1 = 1 := by
  have hu := isUnit_xm_of_linearIndependent hs.1
  have h1 : am r 1 = 1 := by
    unfold am; rw [gen_one hr]; rfl
  simp [dd, cm, h1, Matrix.nonsing_inv_mul _ ((Matrix.isUnit_iff_isUnit_det _).1 hu)]

theorem am_map (r : Rep 2 (Ol p)) (h : G) :
    am r h = (r h : Matrix (Fin 2) (Fin 2) (Ol p)).map (algebraMap (Ol p) (Ql p)) := rfl

theorem charpoly_eval_dd_eq_zero_of_split {K : Fld} {r : Rep 2 (Ol p)} {v : Fin 2 → Fin 2 → Ql p} (hs : Split K r v) {h : G} (hh : h ∈ Gal K)
    (i : Fin 2) : ((am r h).charpoly).eval (dd v r i h) = 0 := by
  have hu := isUnit_xm_of_linearIndependent hs.1
  have e1 : (cm v r h).charpoly = (am r h).charpoly := by
    unfold cm
    have := Matrix.charpoly_units_conj' hu.unit (am r h)
    simpa [IsUnit.unit_spec] using this
  rw [← e1, cm_diag hs hh, Matrix.charpoly_diagonal, eval_prod, Finset.prod_eq_zero_iff]
  exact ⟨i, Finset.mem_univ _, by simp⟩

theorem diagonalEntry_mem_integers {K : Fld} {r : Rep 2 (Ol p)} {v : Fin 2 → Fin 2 → Ql p} (hs : Split K r v) {h : G} (hh : h ∈ Gal K)
    (i : Fin 2) : dd v r i h ∈ Ol p := by
  have hI : IsIntegral (Ol p) (dd v r i h) := by
    refine ⟨(r h : Matrix (Fin 2) (Fin 2) (Ol p)).charpoly, Matrix.charpoly_monic _, ?_⟩
    rw [← Polynomial.eval_map, ← Matrix.charpoly_map, ← am_map]
    exact charpoly_eval_dd_eq_zero_of_split hs hh i
  have := (Valuation.valuationSubring.integers (Valued.v : Valuation (Ql p) _)).isIntegral_iff_v_le_one.1 hI
  exact (Valuation.mem_valuationSubring_iff _ _).2 this

theorem diagonalEntry_mul_inv {K : Fld} {r : Rep 2 (Ol p)} {v : Fin 2 → Fin 2 → Ql p} (hs : Split K r v) (hr : IsRep (Gal K) r)
    {h : G} (hh : h ∈ Gal K) (i : Fin 2) : dd v r i h * dd v r i h⁻¹ = 1 := by
  rw [← diagonalEntry_mul hs hr hh (inv_mem hh), mul_inv_cancel, diagonalEntry_one hs hr]

def psi {K : Fld} {r : Rep 2 (Ol p)} {v : Fin 2 → Fin 2 → Ql p} (hs : Split K r v) (hr : IsRep (Gal K) r)
    (i : Fin 2) (h : G) : (Ol p)ˣ :=
  if hh : h ∈ Gal K then
    ⟨⟨dd v r i h, diagonalEntry_mem_integers hs hh i⟩, ⟨dd v r i h⁻¹, diagonalEntry_mem_integers hs (inv_mem hh) i⟩,
      Subtype.ext (diagonalEntry_mul_inv hs hr hh i), Subtype.ext (by rw [mul_comm]; exact diagonalEntry_mul_inv hs hr hh i)⟩
  else 1

theorem psi_val {K : Fld} {r : Rep 2 (Ol p)} {v : Fin 2 → Fin 2 → Ql p} (hs : Split K r v) (hr : IsRep (Gal K) r)
    (i : Fin 2) {h : G} (hh : h ∈ Gal K) : (((psi hs hr i h : Ol p)) : Ql p) = dd v r i h := by
  simp [psi, hh]

theorem gen_c1 (ψ : G → (Ol p)ˣ) (g : G) :
    ((gen (PolarisedDeformation.c1 ψ) g : GL (Fin 1) (Ql p)) : Matrix (Fin 1) (Fin 1) (Ql p)) =
      Matrix.diagonal fun _ => (((ψ g : Ol p)) : Ql p) := by
  ext a b
  simp [gen, PolarisedDeformation.c1, TensorProductLifting.dg, Matrix.diagonal_apply]
  split_ifs <;> simp

theorem c1_val (ψ : G → (Ol p)ˣ) (g : G) (a b : Fin 1) :
    ((gen (PolarisedDeformation.c1 ψ) g : GL (Fin 1) (Ql p)) : Matrix (Fin 1) (Fin 1) (Ql p)) a b = ((ψ g : Ol p) : Ql p) := by
  rw [gen_c1]; simp [Subsingleton.elim a b]

theorem isRep_c1 {H : Subgroup G} (ψ : G → (Ol p)ˣ) (hm : ∀ a ∈ H, ∀ b ∈ H, ψ (a * b) = ψ a * ψ b)
    (hc : ContinuousOn (fun g => ((ψ g : Ol p) : Ql p)) H) : IsRep H (PolarisedDeformation.c1 ψ) := by
  refine ⟨fun a ha b hb => ?_, ?_⟩
  · ext x y
    simp [PolarisedDeformation.c1, TensorProductLifting.dg, Matrix.diagonal_apply, hm a ha b hb]
  · have : (fun g => ((gen (PolarisedDeformation.c1 ψ) g : GL (Fin 1) (Ql p)) : Matrix (Fin 1) (Fin 1) (Ql p))) =
        fun g => Matrix.diagonal fun _ => (((ψ g : Ol p)) : Ql p) := funext (gen_c1 ψ)
    rw [this]
    have hd : Continuous fun x : Ql p => Matrix.diagonal fun _ : Fin 1 => x :=
      (continuous_pi fun _ => continuous_id).matrix_diagonal
    exact hd.comp_continuousOn hc

theorem psi_mul {K : Fld} {r : Rep 2 (Ol p)} {v : Fin 2 → Fin 2 → Ql p} (hs : Split K r v) (hr : IsRep (Gal K) r)
    (i : Fin 2) : ∀ a ∈ Gal K, ∀ b ∈ Gal K, psi hs hr i (a * b) = psi hs hr i a * psi hs hr i b := by
  intro a ha b hb
  ext
  rw [psi_val hs hr i (mul_mem ha hb), diagonalEntry_mul hs hr ha hb i, Units.val_mul, MulMemClass.coe_mul,
    psi_val hs hr i ha, psi_val hs hr i hb]

theorem continuousOn_diagonalEntry {K : Fld} {r : Rep 2 (Ol p)} {v : Fin 2 → Fin 2 → Ql p} (hr : IsRep (Gal K) r) (i : Fin 2) :
    ContinuousOn (fun g => dd v r i g) (Gal K) := by
  have h1 : Continuous fun M : Matrix (Fin 2) (Fin 2) (Ql p) => ((xm v)⁻¹ * M * xm v) i i :=
    (continuous_apply i).comp ((continuous_apply i).comp
      ((continuous_const.matrix_mul continuous_id).matrix_mul continuous_const))
  exact h1.comp_continuousOn hr.2

theorem psi_cont {K : Fld} {r : Rep 2 (Ol p)} {v : Fin 2 → Fin 2 → Ql p} (hs : Split K r v) (hr : IsRep (Gal K) r)
    (i : Fin 2) : ContinuousOn (fun g => ((psi hs hr i g : Ol p) : Ql p)) (Gal K) :=
  (continuousOn_diagonalEntry hr i).congr fun _ hg => psi_val hs hr i hg

theorem psi_rep {K : Fld} {r : Rep 2 (Ol p)} {v : Fin 2 → Fin 2 → Ql p} (hs : Split K r v) (hr : IsRep (Gal K) r)
    (i : Fin 2) : IsRep (Gal K) (PolarisedDeformation.c1 (psi hs hr i)) :=
  isRep_c1 _ (psi_mul hs hr i) (psi_cont hs hr i)

theorem charpoly_eq {K : Fld} {r : Rep 2 (Ol p)} {v : Fin 2 → Fin 2 → Ql p} (hs : Split K r v) {h : G}
    (hh : h ∈ Gal K) : (am r h).charpoly = ∏ i, (X - C (dd v r i h)) := by
  have hu := isUnit_xm_of_linearIndependent hs.1
  have e1 : (cm v r h).charpoly = (am r h).charpoly := by
    unfold cm
    have := Matrix.charpoly_units_conj' hu.unit (am r h)
    simpa [IsUnit.unit_spec] using this
  rw [← e1, cm_diag hs hh, Matrix.charpoly_diagonal]

end SemistableCompatibility.SplitCharacterCharpoly
end
end
section

open scoped Classical
open NumberField
open AdelicSymplecticBasics (Pl Fv)
open UnitaryLift (cP)
open CharactersWithLocalConditions WeilDeligneTheory
open AutomorphyLiftingStatement hiding Pl
open UnitaryBaseChange UnitaryTraceFormula

noncomputable section
namespace SemistableCompatibility.CharacterUnramifiedOff

variable {k : Fld} [NumberField k] [IsCMField k]

theorem exists_place_under_of_isMaximal₂ (hfd : PolarisedDeformation.Fd k) {Q : Ideal Zb} (hQ : Q.IsMaximal) : ∃ u : Pl k, TameTaylorWilesSystems.Ov u Q :=
  ⟨(PolarisedDeformation.pt k Q hQ).v, ((TameTaylorWilesSystems.UnitaryDatumConstruction₂.dict k hfd).2.1 _ Q).2 ⟨hQ, rfl⟩⟩

def ovr {u : Pl k} {Q : Ideal Zb} (h : TameTaylorWilesSystems.Ov u Q) : UnitarySimilitudeShimura.Over k u := ⟨Q, h.1, h.2.symm⟩

theorem nat_mem_iff (hfd : PolarisedDeformation.Fd k) {u : Pl k} {Q : Ideal Zb} (h : TameTaylorWilesSystems.Ov u Q) (p : ℕ) :
    (p : Zb) ∈ Q ↔ u ∈ ovP k p :=
  (TameTaylorWilesSystems.UnitaryDatumConstruction₂.dict k hfd).2.2.2.2.2.1 p u Q h

theorem spl_iff (hfd : PolarisedDeformation.Fd k) {u : Pl k} {Q : Ideal Zb} (h : TameTaylorWilesSystems.Ov u Q) : PolarisedDeformation.Spl k Q ↔ cP u ≠ u :=
  (TameTaylorWilesSystems.UnitaryDatumConstruction₂.dict k hfd).2.2.2.2.1 u Q h

theorem conjPlace_mem_placesOver₂ {p : ℕ} {w : Pl k} (h : w ∈ ovP k p) : cP w ∈ ovP k p := (UnitarySimilitudeShimura.E.nat_mem_cPl w p).2 h

theorem unram_off {p : ℕ} [Fact p.Prime] {ι : Ql p ≃+* ℂ} {w : Pl k} {a : (k →+* ℂ) → Fin 2 → ℤ}
    {lam : Pl k → Multiset ℂ} {α : Fin 2 → ℂ} {r : Rep 2 (Ol p)} (hfd : PolarisedDeformation.Fd k) (hg : SemistableCompatibility.T.SteinbergPointRep ι w a lam α r)
    (hw : w ∈ ovP k p) {Q : Ideal Zb} (hQ : Q.IsMaximal) (hp : (p : Zb) ∉ Q) : Unram k Q r := by
  obtain ⟨u, hu⟩ := exists_place_under_of_isMaximal₂ hfd hQ
  have hu' : u ∉ ovP k p := fun h => hp ((nat_mem_iff hfd hu p).2 h)
  by_cases hc : cP u = u
  · exact hg.inert u (ovr hu) hc hu'
  · have h1 : u ≠ w := fun e => hu' (e ▸ hw)
    have h2 : u ≠ cP w := fun e => hu' (e ▸ conjPlace_mem_placesOver₂ hw)
    exact (hg.attachedAtPlaces u (ovr hu) h1 h2 hc hu').1

theorem psi_unram {K : Fld} {p : ℕ} [Fact p.Prime] {r : Rep 2 (Ol p)} {v : Fin 2 → Fin 2 → Ql p}
    (hs : SplitReducibleGalois.Split K r v) (hr : IsRep (Gal K) r) (hkK : k ≤ K) {Q : Ideal Zb} (hu : Unram k Q r) (i : Fin 2) :
    Unram K Q (PolarisedDeformation.c1 (SplitCharacterCharpoly.psi hs hr i)) := by
  intro g hg
  have hgI : g ∈ Ine Q := (Subgroup.mem_inf.1 hg).1
  have hgK : g ∈ Gal K := (Subgroup.mem_inf.1 hg).2
  have hgk : g ∈ Gal k := SplitReducibleGalois.gal_mono hkK hgK
  have h1 : r g = 1 := hu g (Subgroup.mem_inf.2 ⟨hgI, hgk⟩)
  have hd : SplitCharacterCharpoly.dd v r i g = 1 := by
    have hu' := SplitCharacterCharpoly.isUnit_xm_of_linearIndependent hs.1
    have ha : SplitCharacterCharpoly.am r g = 1 := by simp [SplitCharacterCharpoly.am, AutomorphyLiftingStatement.gen, h1]
    simp [SplitCharacterCharpoly.dd, SplitCharacterCharpoly.cm, ha, Matrix.nonsing_inv_mul _ ((Matrix.isUnit_iff_isUnit_det _).1 hu')]
  have hp : SplitCharacterCharpoly.psi hs hr i g = 1 := by
    ext; rw [SplitCharacterCharpoly.psi_val hs hr i hgK, hd]; rfl
  ext a b
  simp [PolarisedDeformation.c1, TensorProductLifting.dg, hp]

end SemistableCompatibility.CharacterUnramifiedOff
end
end
section

open scoped Classical
open NumberField Polynomial
open AdelicSymplecticBasics (Pl Fv)
open UnitaryLift (cP)
open CharactersWithLocalConditions WeilDeligneTheory
open AutomorphyLiftingStatement hiding Pl
open UnitaryBaseChange UnitaryTraceFormula

noncomputable section
namespace SemistableCompatibility.FrobeniusRatioNorm
open SplitReducibleGalois SplitCharacterCharpoly CharacterUnramifiedOff

variable {k : Fld} [NumberField k] [IsCMField k]

theorem pair_eq {α : Type*} {a b c d : α} (h : ({a, b} : Multiset α) = {c, d}) :
    (a = c ∧ b = d) ∨ (a = d ∧ b = c) := by
  rcases Multiset.cons_eq_cons.1 h with ⟨h1, h2⟩ | ⟨hne, s, h1, h2⟩
  · left; exact ⟨h1, by simpa using h2⟩
  · right
    have e1 : ({b} : Multiset α) = c ::ₘ s := h1
    have e2 : ({d} : Multiset α) = a ::ₘ s := h2
    have hs : s = 0 := by
      have hc := congrArg Multiset.card e1
      rw [Multiset.card_singleton, Multiset.card_cons] at hc
      exact Multiset.card_eq_zero.1 (by omega)
    subst hs
    simp at e1 e2
    exact ⟨e2.symm, e1⟩

theorem hp_pol (u : Pl k) (s : Multiset ℂ) :
    NormalizedHeckePolynomial 2 u s = AutomorphicRepresentationsGL.GaloisRepresentationBasics.pol (s.map fun z => (SymplecticTransfer.qv u : ℂ) ^ ((((2 : ℕ) : ℂ) - 1) / 2) * z) := by
  simp only [UnitaryTraceFormula.NormalizedHeckePolynomial, AutomorphicRepresentationsGL.GaloisRepresentationBasics.pol, Multiset.map_map, Function.comp_def]

def hq (u : Pl k) : ℂ := (SymplecticTransfer.qv u : ℂ) ^ ((((2 : ℕ) : ℂ) - 1) / 2)

theorem frob_split {p : ℕ} [Fact p.Prime] {ι : Ql p ≃+* ℂ} {w : Pl k} {a : (k →+* ℂ) → Fin 2 → ℤ}
    {lam : Pl k → Multiset ℂ} {α : Fin 2 → ℂ} {r : Rep 2 (Ol p)} (hfd : PolarisedDeformation.Fd k) (hg : SemistableCompatibility.T.SteinbergPointRep ι w a lam α r)
    (hw : w ∈ ovP k p) {K : Fld} {v : Fin 2 → Fin 2 → Ql p} (hs : Split K r v) (hkK : k ≤ K)
    (hKfd : FiniteDimensional ℚ K) {Q : Ideal Zb} (hQ : Q.IsMaximal) (hp : (p : Zb) ∉ Q) {u : Pl k}
    (hu : TameTaylorWilesSystems.Ov u Q) (hsp : cP u ≠ u) {z₁ z₂ : ℂ} (hl : lam u = {z₁, z₂}) {φ : G} (hφ : IsFrob K Q φ) {f : ℕ}
    (hf : GaloisComparison.qq K Q = GaloisComparison.qq k Q ^ f) :
    (ι (dd v r 0 φ⁻¹) = (hq u * z₁) ^ f ∧ ι (dd v r 1 φ⁻¹) = (hq u * z₂) ^ f) ∨
      (ι (dd v r 0 φ⁻¹) = (hq u * z₂) ^ f ∧ ι (dd v r 1 φ⁻¹) = (hq u * z₁) ^ f) := by
  have := hKfd
  have := hQ
  have hu' : u ∉ ovP k p := fun h => hp ((nat_mem_iff hfd hu p).2 h)
  have h1 : u ≠ w := fun e => hu' (e ▸ hw)
  have h2 : u ≠ cP w := fun e => hu' (e ▸ conjPlace_mem_placesOver₂ hw)
  have hF := hg.attachedAtPlaces u (ovr hu) h1 h2 hsp hu'
  rw [hp_pol] at hF
  have hhom : IsHom (Gal k) (gen r) := fun x hx y hy => by
    simp only [AutomorphyLiftingStatement.gen, hg.rep.1 x hx y hy, map_mul]
  have key := PolarisedDeformation.b6b.charpoly_frobenius_extension_eq_pow (ι := ι) hkK hhom hF hf hφ
  have hφK : φ⁻¹ ∈ Gal K := inv_mem hφ.1
  have hc := charpoly_eq hs hφK
  change (am r φ⁻¹).charpoly.map ι.toRingHom = _ at key
  rw [hc, Polynomial.map_prod] at key
  simp only [Polynomial.map_sub, Polynomial.map_X, Polynomial.map_C] at key
  have hr := congrArg Polynomial.roots key
  rw [AutomorphicRepresentationsGL.GaloisRepresentationBasics.pol, Polynomial.roots_multiset_prod_X_sub_C] at hr
  have hr' : (∏ i : Fin 2, (X - C (ι.toRingHom (dd v r i φ⁻¹)))).roots =
      ({ι (dd v r 0 φ⁻¹), ι (dd v r 1 φ⁻¹)} : Multiset ℂ) := by
    rw [Fin.prod_univ_two, Polynomial.roots_mul (mul_ne_zero (X_sub_C_ne_zero _) (X_sub_C_ne_zero _)), roots_X_sub_C, roots_X_sub_C]
    rfl
  rw [hr', hl] at hr
  simp only [Multiset.insert_eq_cons, Multiset.map_cons, Multiset.map_singleton] at hr
  rcases pair_eq hr with ⟨e1, e2⟩ | ⟨e1, e2⟩
  · left; exact ⟨by rw [e1, hq], by rw [e2, hq]⟩
  · right; exact ⟨by rw [e1, hq], by rw [e2, hq]⟩

theorem rpow_pow {q : ℝ} (hq : 0 < q) (T : ℝ) (f : ℕ) : (q ^ T) ^ f = (q ^ f) ^ T := by
  rw [← Real.rpow_natCast, ← Real.rpow_mul hq.le, ← Real.rpow_natCast q f, ← Real.rpow_mul hq.le, mul_comm]

theorem ratio_norm {q T : ℝ} (hq : 0 < q) {z₁ z₂ : ℂ} (hz₁ : z₁ ≠ 0) (hz₂ : z₂ ≠ 0)
    (hT : ‖z₁‖ = q ^ T * ‖z₂‖ ∨ ‖z₂‖ = q ^ T * ‖z₁‖) (f : ℕ) :
    (‖z₂‖ / ‖z₁‖) ^ f = (q ^ f) ^ T ∨ (‖z₂‖ / ‖z₁‖) ^ f = (q ^ f) ^ (-T) := by
  have n1 : 0 < ‖z₁‖ := norm_pos_iff.2 hz₁
  have n2 : 0 < ‖z₂‖ := norm_pos_iff.2 hz₂
  have hqT : 0 < q ^ T := Real.rpow_pos_of_pos hq T
  rcases hT with h | h
  · right
    have e : ‖z₂‖ / ‖z₁‖ = (q ^ T)⁻¹ := by rw [h]; field_simp
    rw [e, Real.rpow_neg (pow_nonneg hq.le f), inv_pow, rpow_pow hq]
  · left
    rw [h, mul_div_assoc, div_self n1.ne', mul_one, rpow_pow hq]

theorem ratio_abs {p : ℕ} [Fact p.Prime] {ι : Ql p ≃+* ℂ} {w : Pl k} {a : (k →+* ℂ) → Fin 2 → ℤ}
    {lam : Pl k → Multiset ℂ} {α : Fin 2 → ℂ} {r : Rep 2 (Ol p)} (hfd : PolarisedDeformation.Fd k) (hg : SemistableCompatibility.T.SteinbergPointRep ι w a lam α r)
    (hw : w ∈ ovP k p) {K : Fld} {v : Fin 2 → Fin 2 → Ql p} (hs : Split K r v) (hrK : IsRep (Gal K) r) (hkK : k ≤ K)
    (hKfd : FiniteDimensional ℚ K) {Q : Ideal Zb} (hQ : Q.IsMaximal) (hp : (p : Zb) ∉ Q) {u : Pl k}
    (hu : TameTaylorWilesSystems.Ov u Q) (hsp : cP u ≠ u) {z₁ z₂ : ℂ} (hl : lam u = {z₁, z₂}) (hz₁ : z₁ ≠ 0) (hz₂ : z₂ ≠ 0) {T : ℝ}
    (hT : ‖z₁‖ = SymplecticTransfer.qv u ^ T * ‖z₂‖ ∨ ‖z₂‖ = SymplecticTransfer.qv u ^ T * ‖z₁‖) {φ : G} (hφ : IsFrob K Q φ) :
    ‖ι (dd v r 0 φ / dd v r 1 φ)‖ = (GaloisComparison.qq K Q : ℝ) ^ T ∨
      ‖ι (dd v r 0 φ / dd v r 1 φ)‖ = (GaloisComparison.qq K Q : ℝ) ^ (-T) := by
  have := hKfd
  have := hQ
  obtain ⟨f, -, hf⟩ := DworkFamily.G.BaseFieldRootsOfUnity.exists_residueCard_eq_pow₂ hkK Q
  have hqq : ((GaloisComparison.qq K Q : ℕ) : ℝ) = (SymplecticTransfer.qv u) ^ f := by
    rw [hf, Nat.cast_pow]
    exact congrArg (· ^ f) (Crystallinity.HeckePolynomialFrobenius.residueCard_eq_placeNorm (ovr hu))
  have hφK : φ ∈ Gal K := hφ.1
  have i0 := diagonalEntry_mul_inv hs hrK hφK 0
  have i1 := diagonalEntry_mul_inv hs hrK hφK 1
  have hrw : dd v r 0 φ / dd v r 1 φ = dd v r 1 φ⁻¹ / dd v r 0 φ⁻¹ := by
    have a0 : dd v r 0 φ⁻¹ ≠ 0 := right_ne_zero_of_mul_eq_one i0
    have a1 : dd v r 1 φ⁻¹ ≠ 0 := right_ne_zero_of_mul_eq_one i1
    rw [eq_inv_of_mul_eq_one_left i0, eq_inv_of_mul_eq_one_left i1, inv_div_inv]
  have hqu : 0 < SymplecticTransfer.qv u := by
    unfold SymplecticTransfer.qv
    exact_mod_cast Nat.pos_of_ne_zero fun h => u.ne_bot (Ideal.absNorm_eq_zero_iff.1 h)
  have hh : hq u ≠ 0 := by
    unfold hq; exact (Complex.cpow_ne_zero_iff_of_exponent_ne_zero (by norm_num)).2 (by exact_mod_cast hqu.ne')
  rw [hrw, map_div₀, hqq, norm_div]
  rcases frob_split hfd hg hw hs hkK hKfd hQ hp hu hsp hl hφ hf with ⟨e1, e2⟩ | ⟨e1, e2⟩
  · rw [e1, e2, norm_pow, norm_pow, norm_mul, norm_mul, ← div_pow, mul_div_mul_left _ _ (norm_ne_zero_iff.2 hh)]
    exact ratio_norm hqu hz₁ hz₂ hT f
  · rw [e1, e2, norm_pow, norm_pow, norm_mul, norm_mul, ← div_pow, mul_div_mul_left _ _ (norm_ne_zero_iff.2 hh)]
    rcases ratio_norm hqu hz₁ hz₂ hT f with h | h
    · right
      rw [← one_div_div, one_div_pow, h, Real.rpow_neg (pow_nonneg hqu.le f), one_div]
    · left
      rw [← one_div_div, one_div_pow, h, Real.rpow_neg (pow_nonneg hqu.le f), one_div, inv_inv]

end SemistableCompatibility.FrobeniusRatioNorm
end
end
section

open scoped Classical
open NumberField Polynomial
open AdelicSymplecticBasics (Pl Fv)
open UnitaryLift (cP)
open CharactersWithLocalConditions WeilDeligneTheory
open AutomorphyLiftingStatement hiding Pl
open UnitaryBaseChange UnitaryTraceFormula

noncomputable section
namespace SemistableCompatibility.CharacterValueNorm
open SplitReducibleGalois SplitCharacterCharpoly CharacterUnramifiedOff FrobeniusRatioNorm

variable {p : ℕ} [Fact p.Prime]

def characterRatioTwist (ψ₀ ψ₁ θ : G → (Ol p)ˣ) (e : Bool) : G → (Ol p)ˣ :=
  fun g => (if e then ψ₀ g * (ψ₁ g)⁻¹ else ψ₁ g * (ψ₀ g)⁻¹) * (θ g)⁻¹

theorem val_inv (x : (Ol p)ˣ) : (((x⁻¹ : (Ol p)ˣ) : Ol p) : Ql p) = (((x : Ol p)) : Ql p)⁻¹ := by
  have h : (((x : Ol p)) : Ql p) * (((x⁻¹ : (Ol p)ˣ) : Ol p) : Ql p) = 1 := by
    rw [← MulMemClass.coe_mul, ← Units.val_mul, mul_inv_cancel]; rfl
  exact (eq_inv_of_mul_eq_one_right h)

theorem val_ne (x : (Ol p)ˣ) : (((x : Ol p)) : Ql p) ≠ 0 := by
  intro h
  have h' : (((x : Ol p)) : Ql p) * (((x⁻¹ : (Ol p)ˣ) : Ol p) : Ql p) = 1 := by
    rw [← MulMemClass.coe_mul, ← Units.val_mul, mul_inv_cancel]; rfl
  rw [h, zero_mul] at h'; exact zero_ne_one h'

theorem coe_psx_eq_ite_div_div (ψ₀ ψ₁ θ : G → (Ol p)ˣ) (e : Bool) (g : G) :
    (((characterRatioTwist ψ₀ ψ₁ θ e g : Ol p)) : Ql p) =
      (if e then ((ψ₀ g : Ol p) : Ql p) / ((ψ₁ g : Ol p) : Ql p)
        else ((ψ₁ g : Ol p) : Ql p) / ((ψ₀ g : Ol p) : Ql p)) / ((θ g : Ol p) : Ql p) := by
  cases e <;> simp [characterRatioTwist, val_inv, div_eq_mul_inv]

theorem cont_of {H : Subgroup G} {ψ : G → (Ol p)ˣ} (h : IsRep H (PolarisedDeformation.c1 ψ)) :
    ContinuousOn (fun g => ((ψ g : Ol p) : Ql p)) H := by
  have h2 := h.2
  have e : (fun g => ((ψ g : Ol p) : Ql p)) =
      (fun M : Matrix (Fin 1) (Fin 1) (Ql p) => M 0 0) ∘
        (fun g => ((gen (PolarisedDeformation.c1 ψ) g : GL (Fin 1) (Ql p)) : Matrix (Fin 1) (Fin 1) (Ql p))) := by
    funext g; simp [c1_val]
  rw [e]
  exact ((continuous_apply 0).comp (continuous_apply 0)).comp_continuousOn h2

theorem hom_of {H : Subgroup G} {ψ : G → (Ol p)ˣ} (h : IsRep H (PolarisedDeformation.c1 ψ)) :
    ∀ a ∈ H, ∀ b ∈ H, ψ (a * b) = ψ a * ψ b := by
  intro a ha b hb
  have := congrArg (fun M : GL (Fin 1) (Ol p) => (M : Matrix (Fin 1) (Fin 1) (Ol p)) 0 0) (h.1 a ha b hb)
  simp [PolarisedDeformation.c1, TensorProductLifting.dg] at this
  exact Units.ext this

theorem isRep_psx_of_isRep {H : Subgroup G} {ψ₀ ψ₁ θ : G → (Ol p)ˣ} (h0 : IsRep H (PolarisedDeformation.c1 ψ₀)) (h1 : IsRep H (PolarisedDeformation.c1 ψ₁))
    (hθ : IsRep H (PolarisedDeformation.c1 θ)) (e : Bool) : IsRep H (PolarisedDeformation.c1 (characterRatioTwist ψ₀ ψ₁ θ e)) := by
  refine isRep_c1 _ (fun a ha b hb => ?_) ?_
  · simp only [characterRatioTwist, hom_of h0 a ha b hb, hom_of h1 a ha b hb, hom_of hθ a ha b hb]
    cases e <;> simp only [if_true, if_false, Bool.false_eq_true, mul_inv] <;> ac_rfl
  · have c0 := cont_of h0
    have c1 := cont_of h1
    have cθ := cont_of hθ
    have e' : (fun g => (((characterRatioTwist ψ₀ ψ₁ θ e g : Ol p)) : Ql p)) = fun g => (if e then ((ψ₀ g : Ol p) : Ql p) /
        ((ψ₁ g : Ol p) : Ql p) else ((ψ₁ g : Ol p) : Ql p) / ((ψ₀ g : Ol p) : Ql p)) / ((θ g : Ol p) : Ql p) :=
      funext (coe_psx_eq_ite_div_div ψ₀ ψ₁ θ e)
    rw [e']
    cases e
    · exact (c1.div c0 fun g _ => val_ne _).div cθ fun g _ => val_ne _
    · exact (c0.div c1 fun g _ => val_ne _).div cθ fun g _ => val_ne _

theorem c1_eq_one {ψ : G → (Ol p)ˣ} {g : G} : PolarisedDeformation.c1 ψ g = 1 ↔ ψ g = 1 := by
  constructor
  · intro h
    have := congrArg (fun M : GL (Fin 1) (Ol p) => (M : Matrix (Fin 1) (Fin 1) (Ol p)) 0 0) h
    simpa [PolarisedDeformation.c1, TensorProductLifting.dg] using this
  · intro h
    ext a b
    simp [PolarisedDeformation.c1, TensorProductLifting.dg, h]

theorem unram_psx_of_unram {K : Fld} {Q : Ideal Zb} {ψ₀ ψ₁ θ : G → (Ol p)ˣ} (h0 : Unram K Q (PolarisedDeformation.c1 ψ₀))
    (h1 : Unram K Q (PolarisedDeformation.c1 ψ₁)) (hθ : Unram K Q (PolarisedDeformation.c1 θ)) (e : Bool) : Unram K Q (PolarisedDeformation.c1 (characterRatioTwist ψ₀ ψ₁ θ e)) := by
  intro g hg
  rw [c1_eq_one]
  have a0 := c1_eq_one.1 (h0 g hg)
  have a1 := c1_eq_one.1 (h1 g hg)
  have aθ := c1_eq_one.1 (hθ g hg)
  cases e <;> simp [characterRatioTwist, a0, a1, aθ]

theorem norm_psx_eq_pow_or_pow_neg (ι : Ql p ≃+* ℂ) {K : Fld} {r : Rep 2 (Ol p)} {v : Fin 2 → Fin 2 → Ql p} (hs : Split K r v)
    (hr : IsRep (Gal K) r) (θ : G → (Ol p)ˣ) (e : Bool) {φ : G} (hφ : φ ∈ Gal K)
    (hθ : ‖ι ((θ φ : Ol p) : Ql p)‖ = 1) {x t : ℝ} (hx : 0 < x)
    (h : ‖ι (dd v r 0 φ / dd v r 1 φ)‖ = x ^ t ∨ ‖ι (dd v r 0 φ / dd v r 1 φ)‖ = x ^ (-t)) :
    ‖ι (((characterRatioTwist (psi hs hr 0) (psi hs hr 1) θ e φ : Ol p)) : Ql p)‖ = x ^ t ∨
      ‖ι (((characterRatioTwist (psi hs hr 0) (psi hs hr 1) θ e φ : Ol p)) : Ql p)‖ = x ^ (-t) := by
  rw [coe_psx_eq_ite_div_div, psi_val hs hr 0 hφ, psi_val hs hr 1 hφ, map_div₀, norm_div, hθ, div_one]
  cases e
  · simp only [Bool.false_eq_true, if_false]
    rw [← inv_div, map_inv₀, norm_inv]
    rcases h with h | h
    · right; rw [h, Real.rpow_neg hx.le]
    · left; rw [h, Real.rpow_neg hx.le, inv_inv]
  · simpa using h

theorem prime_mem {k : Fld} [NumberField k] (u : Pl k) : ∃ l : ℕ, l.Prime ∧ (l : 𝓞 k) ∈ u.asIdeal := by
  have key : ∀ n : ℕ, (n : 𝓞 k) ∈ u.asIdeal → n ≠ 0 → ∃ l : ℕ, l.Prime ∧ (l : 𝓞 k) ∈ u.asIdeal := by
    intro n
    induction n using Nat.recOnMul with
    | zero => intro _ h; exact absurd rfl h
    | one => intro h _; exact absurd ((Ideal.eq_top_iff_one _).2 (by simpa using h)) u.isPrime.ne_top
    | prime q hq => intro h _; exact ⟨q, hq, h⟩
    | mul a b ha hb =>
      intro h hn
      rw [Nat.cast_mul] at h
      rcases u.isPrime.mem_or_mem h with h' | h'
      · exact ha h' (left_ne_zero_of_mul hn)
      · exact hb h' (right_ne_zero_of_mul hn)
  refine key (Ideal.absNorm u.asIdeal) (Ideal.absNorm_mem _) ?_
  intro h; exact u.ne_bot (Ideal.absNorm_eq_zero_iff.1 h)

end SemistableCompatibility.CharacterValueNorm
end
end
section

open scoped Classical
open NumberField Polynomial
open AdelicSymplecticBasics (Pl Fv)
open UnitaryLift (cP)
open CharactersWithLocalConditions WeilDeligneTheory
open AutomorphyLiftingStatement hiding Pl
open UnitaryBaseChange UnitaryTraceFormula

noncomputable section
namespace SemistableCompatibility.SteinbergIrreducibility
open SplitReducibleGalois SplitCharacterCharpoly CharacterUnramifiedOff FrobeniusRatioNorm CharacterValueNorm

variable {p : ℕ} [Fact p.Prime]

def Core (ι : Ql p ≃+* ℂ) (k : Fld) {K : Fld} {r : Rep 2 (Ol p)} {v : Fin 2 → Fin 2 → Ql p} (hs : Split K r v)
    (hr : IsRep (Gal K) r) : Prop :=
  ∃ (θ : G → (Ol p)ˣ) (e : Bool) (B : Finset ℕ) (N : Fld) (P : Ideal Zb) (φ : G),
    IsRep (Gal K) (PolarisedDeformation.c1 θ) ∧ (∀ Q : Ideal Zb, Q.IsMaximal → Off B Q → Unram K Q (PolarisedDeformation.c1 θ)) ∧
    (∀ Q : Ideal Zb, Q.IsMaximal → Off B Q → PolarisedDeformation.Spl k Q → ∀ φ, IsFrob K Q φ → ‖ι ((θ φ : Ol p) : Ql p)‖ = 1) ∧
    (∀ Q : Ideal Zb, Q.IsMaximal → (p : Zb) ∈ Q → ∀ j, PadicHodge.Ind j Q →
      PadicHodge.IsHodgeTateLocal (PadicHodge.localGaloisComap j K Q) (PadicHodge.localPullbackRep j (PolarisedDeformation.c1 (characterRatioTwist (psi hs hr 0) (psi hs hr 1) θ e)))) ∧
    K ≤ N ∧ FiniteDimensional ℚ N ∧ P.IsMaximal ∧ (p : Zb) ∈ P ∧
    Unram N P (PolarisedDeformation.c1 (characterRatioTwist (psi hs hr 0) (psi hs hr 1) θ e)) ∧ IsFrob N P φ ∧
    (‖ι (((characterRatioTwist (psi hs hr 0) (psi hs hr 1) θ e φ : Ol p)) : Ql p)‖ = (GaloisComparison.qq N P : ℝ) ∨
      ‖ι (((characterRatioTwist (psi hs hr 0) (psi hs hr 1) θ e φ : Ol p)) : Ql p)‖ = (GaloisComparison.qq N P : ℝ)⁻¹)

theorem isRep_mono {n : ℕ} {H H' : Subgroup G} {r : Rep n (Ol p)} (h : IsRep H r) (hle : H' ≤ H) :
    IsRep H' r :=
  ⟨fun a ha b hb => h.1 a (hle ha) b (hle hb), h.2.mono hle⟩

theorem one_lt_residueCard₆ (N : Fld) (hN : FiniteDimensional ℚ N) {P : Ideal Zb} (hP : P.IsMaximal) (hp : (p : Zb) ∈ P) :
    1 < (GaloisComparison.qq N P : ℝ) := by
  have : NumberField N := { to_charZero := inferInstance, to_finiteDimensional := hN }
  have e : GaloisComparison.qq N P = Ideal.absNorm (P.under (𝓞 N)) := by
    rw [GaloisComparison.qq, Ideal.absNorm_apply, Submodule.cardQuot_apply]
  have hpr : (P.under (𝓞 N)).IsPrime := Ideal.IsPrime.under _ _
  have h0 : Ideal.absNorm (P.under (𝓞 N)) ≠ 0 := by
    intro h
    have hb := Ideal.absNorm_eq_zero_iff.1 h
    have hm : ((p : ℕ) : 𝓞 N) ∈ P.under (𝓞 N) := by
      rw [Ideal.under, Ideal.mem_comap, map_natCast]; exact hp
    rw [hb, Ideal.mem_bot] at hm
    exact (Nat.cast_ne_zero.2 (Fact.out : p.Prime).ne_zero) hm
  have h1 : Ideal.absNorm (P.under (𝓞 N)) ≠ 1 := fun h => hpr.ne_top (Ideal.absNorm_eq_one_iff.1 h)
  rw [e]
  exact_mod_cast (by omega : 1 < Ideal.absNorm (P.under (𝓞 N)))

theorem rpow_inj' {q a b : ℝ} (hq : 1 < q) (h : q ^ a = q ^ b) : a = b := by
  rcases lt_trichotomy a b with hab | hab | hab
  · exact absurd h (Real.rpow_lt_rpow_of_exponent_lt hq hab).ne
  · exact hab
  · exact absurd h (Real.rpow_lt_rpow_of_exponent_lt hq hab).ne'

theorem stIrr_core (hGL : SemistableCompatibility.T.CharacterStatementSplitPlacesSign) (hSat : SemistableCompatibility.T.StSat) (k : Fld) [NumberField k] [IsCMField k]
    (ι : Ql p ≃+* ℂ) (w : Pl k) (m : ℕ) (l : AlgebraicWeight₂ (A0 k 1)) (D : DefiniteUnitaryForms₂ l) (Y : Submodule ℂ D.M.Y)
    (lam : Pl k → Multiset ℂ) (α : Fin 2 → ℂ) (r : Rep 2 (Ol p)) (hB : AutomorphyLifting.IsDefiniteUnitaryBaseField p 2 k) (hMu : DeRhamReciprocity.ContainsTwoPRootsOfUnity p k)
    (hw : w ∈ ovP k p) (hm : 0 < m) (hl : ∀ τ, l.a τ 0 = m ∧ l.a τ 1 = -m) (hirr : IsIrreducibleSubrepresentation D.M Y)
    (hsph : IsSphericalAtInertPlaces D.q D.M Y) (hoff : D.Off Y {w, cP w} lam) (hg : SemistableCompatibility.T.SteinbergPointRep ι w l.a lam α r)
    (hcore : ∀ (K : Fld) (v : Fin 2 → Fin 2 → Ql p) (hs : Split K r v) (hr : IsRep (Gal K) r), k ≤ K →
      FiniteDimensional ℚ K → Core ι k hs hr) : DeRhamReciprocity.StrIrr k r := by
  intro K' hkK' hfd
  by_contra hred
  obtain ⟨K, v, hkK, hKfd, hs⟩ := split_of_red hg.rep hg.ss hkK' hfd hred
  have hr : IsRep (Gal K) r := isRep_mono hg.rep fun x hx => gal_mono hkK hx
  obtain ⟨θ, e, B, N, P, φ, hθr, hθu, hθn, hHT, hKN, hNfd, hPm, hpP, hunr, hφ, hval⟩ := hcore K v hs hr hkK hKfd
  have hfd0 : PolarisedDeformation.Fd k := hB.fd
  obtain ⟨T, hT1, hTm1, hev⟩ := hSat k p ι w m l D Y lam hB hMu hw hm hl hirr hsph hoff
  have hS := Filter.eventually_cofinite.1 hev
  choose lp hlp using fun u : Pl k => prime_mem u
  set B' : Finset ℕ := B ∪ {p} ∪ hS.toFinset.image lp with hB'
  set ψ := characterRatioTwist (psi hs hr 0) (psi hs hr 1) θ e with hψ
  have hpB : ∀ Q : Ideal Zb, Off B' Q → (p : Zb) ∉ Q := fun Q hQ =>
    hQ p (by simp [hB']) (Fact.out : p.Prime)
  have hBB : ∀ Q : Ideal Zb, Off B' Q → Off B Q := fun Q hQ q hq => hQ q (by simp [hB', hq])
  have key := hGL p ι k K N ψ T B' P hKfd hkK hfd0 (isRep_psx_of_isRep (psi_rep hs hr 0) (psi_rep hs hr 1) hθr e) hHT
    (fun Q hQ hOff => unram_psx_of_unram (psi_unram hs hr hkK (unram_off hfd0 hg hw hQ (hpB Q hOff)) 0)
      (psi_unram hs hr hkK (unram_off hfd0 hg hw hQ (hpB Q hOff)) 1) (hθu Q hQ (hBB Q hOff)) e)
    (fun Q hQ hOff hspl φ' hφ' => by
      obtain ⟨u, hu⟩ := exists_place_under_of_isMaximal₂ hfd0 hQ
      have hp := hpB Q hOff
      have hu' : u ∉ ovP k p := fun h => hp ((nat_mem_iff hfd0 hu p).2 h)
      have hsp : cP u ≠ u := (spl_iff hfd0 hu).1 hspl
      have huS : u ∉ hS.toFinset := by
        intro huS
        have hmem : (lp u : Zb) ∈ Q := (nat_mem_iff hfd0 hu (lp u)).2 (hlp u).2
        exact hOff (lp u) (by simp only [hB', Finset.mem_union, Finset.mem_image]; exact Or.inr ⟨u, huS, rfl⟩)
          (hlp u).1 hmem
      have hgood : cP u ≠ u → ∃ z₁ z₂ : ℂ, lam u = {z₁, z₂} ∧
          (‖z₁‖ = SymplecticTransfer.qv u ^ T * ‖z₂‖ ∨ ‖z₂‖ = SymplecticTransfer.qv u ^ T * ‖z₁‖) := by
        by_contra hc
        exact huS (hS.mem_toFinset.2 hc)
      obtain ⟨z₁, z₂, hlu, hT⟩ := hgood hsp
      have h1 : u ≠ w := fun e => hu' (e ▸ hw)
      have h2 : u ≠ cP w := fun e => hu' (e ▸ conjPlace_mem_placesOver₂ hw)
      have hpr := (hg.lamU u h1 h2 hsp).2
      rw [hlu] at hpr
      simp only [Multiset.insert_eq_cons, Multiset.prod_cons, Multiset.prod_singleton] at hpr
      have hz : z₁ * z₂ ≠ 0 := by intro h0; rw [h0, norm_zero] at hpr; exact zero_ne_one hpr
      have hq0 : (0 : ℝ) < GaloisComparison.qq K Q := by
        have := hKfd
        have := hQ
        obtain ⟨f, -, hf⟩ := DworkFamily.G.BaseFieldRootsOfUnity.exists_residueCard_eq_pow₂ hkK Q
        have hqu : 0 < SymplecticTransfer.qv u := by
          unfold SymplecticTransfer.qv
          exact_mod_cast Nat.pos_of_ne_zero fun h => u.ne_bot (Ideal.absNorm_eq_zero_iff.1 h)
        rw [hf, Nat.cast_pow]
        have e := Crystallinity.HeckePolynomialFrobenius.residueCard_eq_placeNorm (ovr hu)
        change ((GaloisComparison.qq k Q : ℕ) : ℝ) = _ at e
        rw [e]
        exact pow_pos hqu f
      exact norm_psx_eq_pow_or_pow_neg ι hs hr θ e hφ'.1 (hθn Q hQ (hBB Q hOff) hspl φ' hφ') hq0
        (ratio_abs hfd0 hg hw hs hr hkK hKfd hQ hp hu hsp hlu (left_ne_zero_of_mul hz) (right_ne_zero_of_mul hz) hT hφ'))
    hPm hpP hKN hNfd hunr φ hφ
  have hq := one_lt_residueCard₆ N hNfd hPm hpP
  have e1 : (GaloisComparison.qq N P : ℝ) = (GaloisComparison.qq N P : ℝ) ^ (1 : ℝ) := (Real.rpow_one _).symm
  have e2 : (GaloisComparison.qq N P : ℝ)⁻¹ = (GaloisComparison.qq N P : ℝ) ^ (-1 : ℝ) := by rw [Real.rpow_neg_one]
  rcases hval with h | h <;> rcases key with k' | k' <;> rw [h] at k'
  · exact hT1 (rpow_inj' hq (a := T) (b := 1) (by rw [Real.rpow_one]; exact k'.symm))
  · exact hTm1 (by have := rpow_inj' hq (a := 1) (b := -T) (by rw [Real.rpow_one]; exact k'); linarith)
  · exact hTm1 (rpow_inj' hq (a := T) (b := -1) (by rw [Real.rpow_neg_one]; exact k'.symm))
  · exact hT1 (by have := rpow_inj' hq (a := -1) (b := -T) (by rw [Real.rpow_neg_one]; exact k'); linarith)

end SemistableCompatibility.SteinbergIrreducibility
end
end
section

open scoped Classical
open NumberField Polynomial
open CharactersWithLocalConditions WeilDeligneTheory
open AutomorphyLiftingStatement hiding Pl

noncomputable section
namespace SemistableCompatibility.LocalGroupConjugation
open SplitReducibleGalois SplitCharacterCharpoly

variable {p : ℕ} [Fact p.Prime]

theorem mem_localSubgroup_iff₂ {j : Qb →+* Ql p} {K : Fld} {P : Ideal Zb} {γ : PadicHodge.Γ p} :
    γ ∈ PadicHodge.localGaloisComap j K P ↔ PadicHodge.res j γ ∈ Dec P ∧ PadicHodge.res j γ ∈ Gal K := by
  simp [PadicHodge.localGaloisComap, AutomorphyLiftingStatement.loc, Subgroup.mem_inf]

theorem localSubgroup_antitone₂ {j : Qb →+* Ql p} {k K : Fld} (h : k ≤ K) {P : Ideal Zb} : PadicHodge.localGaloisComap j K P ≤ PadicHodge.localGaloisComap j k P :=
  fun γ hγ => mem_localSubgroup_iff₂.2 ⟨(mem_localSubgroup_iff₂.1 hγ).1, gal_mono h (mem_localSubgroup_iff₂.1 hγ).2⟩

def chL (j : Qb →+* Ql p) (ψ : G → (Ol p)ˣ) (γ : PadicHodge.Γ p) : (PadicHodge.Qp p)ˣ :=
  Units.map (Ol p).subtype.toMonoidHom (ψ (PadicHodge.res j γ))

theorem localCharacter_val₂ (j : Qb →+* Ql p) (ψ : G → (Ol p)ˣ) (γ : PadicHodge.Γ p) :
    ((chL j ψ γ : (PadicHodge.Qp p)ˣ) : PadicHodge.Qp p) = ((ψ (PadicHodge.res j γ) : Ol p) : Ql p) := rfl

theorem localPullback_character (j : Qb →+* Ql p) (ψ : G → (Ol p)ˣ) :
    PadicHodge.localPullbackRep j (PolarisedDeformation.c1 ψ) = PadicHodge.dgL fun _ : Fin 1 => chL j ψ := by
  funext γ
  ext a b
  simp [PadicHodge.localPullbackRep, PadicHodge.dgL, AutomorphyLiftingStatement.gen, PolarisedDeformation.c1, TensorProductLifting.dg, chL, Matrix.diagonal_apply]
  split_ifs <;> simp

def ym {v : Fin 2 → Fin 2 → Ql p} (hv : LinearIndependent (Ql p) v) : GL (Fin 2) (PadicHodge.Qp p) :=
  (isUnit_xm_of_linearIndependent hv).unit⁻¹

theorem ym_conj_pullL_eq_dgL {K : Fld} {r : Rep 2 (Ol p)} {v : Fin 2 → Fin 2 → Ql p} (hs : Split K r v) (hr : IsRep (Gal K) r)
    (j : Qb →+* Ql p) (P : Ideal Zb) {γ : PadicHodge.Γ p} (hγ : γ ∈ PadicHodge.localGaloisComap j K P) :
    ym hs.1 * PadicHodge.localPullbackRep j r γ * (ym hs.1)⁻¹ = PadicHodge.dgL (fun i => chL j (psi hs hr i)) γ := by
  have hK := (mem_localSubgroup_iff₂.1 hγ).2
  ext a b
  have e := congrFun (congrFun (cm_diag hs hK) a) b
  simp only [cm, am] at e
  simp only [ym, inv_inv, Units.val_mul, PadicHodge.localPullbackRep, PadicHodge.dgL, localCharacter_val₂, psi_val hs hr _ hK]
  rw [Matrix.coe_units_inv, IsUnit.unit_spec]
  exact e

end SemistableCompatibility.LocalGroupConjugation
end
end
section

open scoped Classical Kronecker
open PadicHodge

noncomputable section
namespace SemistableCompatibility.RankOneFrobeniusMatrix

variable {p : ℕ} [Fact p.Prime]

abbrev d1 (χ : Γ p → (Qp p)ˣ) : LRep p 1 := dgL fun _ : Fin 1 => χ

theorem d1_val (χ : Γ p → (Qp p)ˣ) (g : Γ p) : (d1 χ g).val = Matrix.diagonal fun _ : Fin 1 => (χ g : Qp p) := rfl

theorem d1_mul_eq_reindex_kronecker (χ χ' : Γ p → (Qp p)ˣ) (g : Γ p) :
    (d1 (χ * χ') g).val = Matrix.reindex finProdFinEquiv finProdFinEquiv ((d1 χ g).val ⊗ₖ (d1 χ' g).val) := by
  ext a b
  rw [Fin.fin_one_eq_zero a, Fin.fin_one_eq_zero b]
  simp [d1_val, Matrix.reindex_apply, Matrix.submatrix_apply, Matrix.kroneckerMap_apply]

theorem d1_inv (χ : Γ p → (Qp p)ˣ) (g : Γ p) : (d1 χ⁻¹ g).val = ((d1 χ g)⁻¹).val.transpose := by
  ext a b
  rw [Fin.fin_one_eq_zero a, Fin.fin_one_eq_zero b]
  simp [d1, dgL]

theorem bind_single (a b : ℤ) : (({a} : Multiset ℤ).bind fun x => ({b} : Multiset ℤ).map (x + ·)) = {a + b} := by
  simp

theorem mul_laws (hL : T.HodgeTateDeRhamProperties p) {H : Subgroup (Γ p)} {χ χ' : Γ p → (Qp p)ˣ} :
    (Crys H (d1 χ) → Crys H (d1 χ') → Crys H (d1 (χ * χ'))) ∧
    (DeR H (d1 χ) → DeR H (d1 χ') → DeR H (d1 (χ * χ'))) ∧
    (IsHodgeTateLocal H (d1 χ) → IsHodgeTateLocal H (d1 χ') → ∀ γ a b, HasHT H (d1 χ) γ {a} → HasHT H (d1 χ') γ {b} →
      HasHT H (d1 (χ * χ')) γ {a + b}) := by
  have h := hL.tens 1 1 H (d1 χ) (d1 χ') (d1 (χ * χ')) fun g _ => d1_mul_eq_reindex_kronecker χ χ' g
  refine ⟨h.1, h.2.1, fun h1 h2 γ a b ha hb => ?_⟩
  have := (h.2.2 h1 h2).2 γ {a} {b} ha hb
  rwa [bind_single] at this

theorem inv_laws (hL : T.HodgeTateDeRhamProperties p) {H : Subgroup (Γ p)} {χ : Γ p → (Qp p)ˣ} :
    (Crys H (d1 χ) → Crys H (d1 χ⁻¹)) ∧ (DeR H (d1 χ) → DeR H (d1 χ⁻¹)) ∧
    (IsHodgeTateLocal H (d1 χ) → IsHodgeTateLocal H (d1 χ⁻¹) ∧ ∀ γ a, HasHT H (d1 χ) γ {a} → HasHT H (d1 χ⁻¹) γ {-a}) := by
  have h := hL.dual 1 H (d1 χ) (d1 χ⁻¹) fun g _ => d1_inv χ g
  refine ⟨h.1, h.2.1, fun h1 => ⟨(h.2.2 h1).1, fun γ a ha => ?_⟩⟩
  have := (h.2.2 h1).2 γ {a} ha
  simpa using this

theorem one_scalar {K : Type*} [CommRing K] (A : Matrix (Fin 1) (Fin 1) K) : A = Matrix.scalar (Fin 1) (A 0 0) := by
  ext a b
  rw [Fin.fin_one_eq_zero a, Fin.fin_one_eq_zero b]
  simp

theorem frobeniusMatrix_char_unique (hR : EichlerShimuraIwahori.Laws p) {H : Subgroup (Γ p)} (hH : IsOpen (H : Set (Γ p))) {f : ℕ} (hf : EichlerShimuraIwahori.ResidueFieldDegreeDivides H f)
    {χ : Γ p → (Qp p)ˣ} {A A' : Matrix (Fin 1) (Fin 1) (Qp p)} (h : EichlerShimuraIwahori.HasFrobeniusMatrix H (d1 χ) f A) (h' : EichlerShimuraIwahori.HasFrobeniusMatrix H (d1 χ) f A') :
    A = A' := by
  obtain ⟨X, hX⟩ := hR.uniq 1 H (d1 χ) f A A' hH hf h h'
  have hy : X.val 0 0 ≠ 0 := by
    have := Matrix.isUnits_det_units X
    rw [Matrix.det_fin_one] at this
    exact this.ne_zero
  have e := congrFun (congrFun hX 0) 0
  simp only [Matrix.mul_apply, Fin.sum_univ_one] at e
  ext a b
  rw [Fin.fin_one_eq_zero a, Fin.fin_one_eq_zero b]
  exact (mul_right_cancel₀ hy (by rw [e, mul_comm])).symm

theorem frobeniusMatrix_scalar_mul (hR : EichlerShimuraIwahori.Laws p) {H : Subgroup (Γ p)} {f : ℕ} {χ χ' : Γ p → (Qp p)ˣ} {a b : Qp p}
    (h : EichlerShimuraIwahori.HasFrobeniusMatrix H (d1 χ) f (Matrix.scalar (Fin 1) a)) (h' : EichlerShimuraIwahori.HasFrobeniusMatrix H (d1 χ') f (Matrix.scalar (Fin 1) b)) :
    EichlerShimuraIwahori.HasFrobeniusMatrix H (d1 (χ' * χ)) f (Matrix.scalar (Fin 1) (b * a)) := by
  have := hR.tw 1 H (d1 χ) (d1 (χ' * χ)) (d1 χ') f (Matrix.scalar (Fin 1) a) b (fun g _ => by
    ext i j
    rw [Fin.fin_one_eq_zero i, Fin.fin_one_eq_zero j]
    simp [d1_val]) h h'
  convert this using 1
  ext i j
  rw [Fin.fin_one_eq_zero i, Fin.fin_one_eq_zero j]
  simp

end SemistableCompatibility.RankOneFrobeniusMatrix
end
end
section

open scoped Classical
open PadicHodge Polynomial

noncomputable section
namespace SemistableCompatibility.RankOneWeilDeligne
open RankOneFrobeniusMatrix

variable {p : ℕ} [Fact p.Prime]

theorem eq_zero_of_isNilpotent_fin_one {N : Matrix (Fin 1) (Fin 1) (Qp p)} (h : IsNilpotent N) : N = 0 := by
  have e : ∀ m : ℕ, (N ^ m) 0 0 = (N 0 0) ^ m := by
    intro m
    induction m with
    | zero => simp
    | succ m ih => rw [pow_succ, Matrix.mul_apply, Fin.sum_univ_one, ih, pow_succ]
  obtain ⟨m, hm⟩ := h
  have e' := e m
  rw [hm] at e'
  ext a b
  rw [Fin.fin_one_eq_zero a, Fin.fin_one_eq_zero b]
  exact (pow_eq_zero_iff'.1 e'.symm).1

theorem wd1 (hW : T.WeilDeligneLaws p) {H : Subgroup (Γ p)} {χ : Γ p → (Qp p)ˣ} (hs : SSt H (d1 χ)) :
    ∃ R : Γ p → Matrix (Fin 1) (Fin 1) (Qp p), IsWeilDeligneRepOf H (d1 χ) R 0 := by
  obtain ⟨R, J, h⟩ := hW.ex 1 H H (d1 χ) hs.1 le_rfl hs
  have h0 := eq_zero_of_isNilpotent_fin_one (hW.str 1 H _ R _ h).1
  exact ⟨R, h0 ▸ h⟩

theorem charpoly_blockSum_fin_one (A B : Matrix (Fin 1) (Fin 1) (Qp p)) :
    (reindexedBlockSum A B : Matrix (Fin 2) (Fin 2) (Qp p)).charpoly = (X - C (A 0 0)) * (X - C (B 0 0)) := by
  have e : (reindexedBlockSum A B : Matrix (Fin 2) (Fin 2) (Qp p)) = !![A 0 0, 0; 0, B 0 0] := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [reindexedBlockSum] <;> rfl
  rw [e, Matrix.charpoly_fin_two]
  simp [Matrix.trace_fin_two]
  ring

theorem wd_split (hN : T.SemistableRepLaws p) (hW : T.WeilDeligneLaws p) (hL : T.HodgeTateDeRhamProperties p) {H : Subgroup (Γ p)} (hH : IsOpen (H : Set (Γ p)))
    {ρ : LRep p 2} {R : Γ p → Matrix (Fin 2) (Fin 2) (Qp p)} {N : Matrix (Fin 2) (Fin 2) (Qp p)} (hs : SSt H ρ)
    (hwd : IsWeilDeligneRepOf H ρ R N) {Y : GL (Fin 2) (Qp p)} {χ : Fin 2 → Γ p → (Qp p)ˣ}
    (hY : ∀ g ∈ H, Y * ρ g * Y⁻¹ = dgL χ g) :
    ∃ R' : Fin 2 → Γ p → Matrix (Fin 1) (Fin 1) (Qp p), (∀ i, SSt H (d1 (χ i)) ∧ IsWeilDeligneRepOf H (d1 (χ i)) (R' i) 0) ∧
      ∀ g ∈ H, SemistableCompatibility.InWeilGroup g → (R g).charpoly = (X - C (R' 0 g 0 0)) * (X - C (R' 1 g 0 0)) := by
  have hres := hL.res 2 H H ρ (dgL χ) Y 1 hH (fun g hg => by simpa using hg) (fun g hg => by simpa using (hY g hg).symm)
  have hsD : SSt H (dgL χ) := hres.2.1 hs
  have hwdD : IsWeilDeligneRepOf H (dgL χ) R N := by simpa using hres.2.2.2.2 R N hwd
  have hsum := SemistableCompatibility.SemistableEigenlines.isSum_diagonalRep (H : Set (Γ p)) χ
  have hcomp := ((hN.sum 1 1 H _ _ (dgL χ) hsum).1).1 hsD
  obtain ⟨R0, h0⟩ := wd1 hW hcomp.1
  obtain ⟨R1, h1⟩ := wd1 hW hcomp.2
  have hs2 := hW.sum 1 1 H _ _ (dgL χ) R0 0 R1 0 hsum h0 h1
  obtain ⟨Yc, -, hYc⟩ := hW.uq 2 H (dgL χ) R N _ _ hwdD hs2
  refine ⟨![R0, R1], fun i => ?_, fun g hg hI => ?_⟩
  · fin_cases i
    · exact ⟨hcomp.1, h0⟩
    · exact ⟨hcomp.2, h1⟩
  · have e := hYc g hg hI
    have e2 : R g = Yc.val⁻¹ * reindexedBlockSum (R0 g) (R1 g) * Yc.val := by
      rw [Matrix.mul_assoc, e, ← Matrix.mul_assoc, Matrix.nonsing_inv_mul _ (by
        rw [← Matrix.isUnit_iff_isUnit_det]; exact Yc.isUnit), Matrix.one_mul]
    rw [e2, Matrix.charpoly_units_conj', charpoly_blockSum_fin_one]
    rfl

section cmp
variable {n : ℕ} {H : Subgroup (Γ p)} {r : Γ p → Matrix (Fin n) (Fin n) (Qp p)}

theorem r_pow' (hm : ∀ g ∈ H, ∀ h ∈ H, SemistableCompatibility.InWeilGroup g → SemistableCompatibility.InWeilGroup h → r (g * h) = r g * r h)
    (hI : ∀ g ∈ H, Deg g 0 0 → r g = 1) {g : Γ p} (hg : g ∈ H) {a b : ℕ} (hd : Deg g a b) (k : ℕ) :
    r (g ^ k) = r g ^ k := by
  induction k with
  | zero => simpa using hI 1 H.one_mem SemistableCompatibility.WeilGroupFrobeniusDegree.deg_one
  | succ k ih =>
    rw [pow_succ, hm _ (H.pow_mem hg k) _ hg ⟨_, _, PhiModuleTheory.G.DegreeDeterminantNorm.deg_pow hd k⟩ ⟨_, _, hd⟩, ih, pow_succ]

theorem r_cmp' (hm : ∀ g ∈ H, ∀ h ∈ H, SemistableCompatibility.InWeilGroup g → SemistableCompatibility.InWeilGroup h → r (g * h) = r g * r h)
    (hI : ∀ g ∈ H, Deg g 0 0 → r g = 1) {g g₀ : Γ p} (hg : g ∈ H) (hg₀ : g₀ ∈ H) {f f₀ : ℕ}
    (hd : Deg g 0 f) (hd₀ : Deg g₀ 0 f₀) : r g ^ f₀ = r g₀ ^ f := by
  have d1 := PhiModuleTheory.G.DegreeDeterminantNorm.deg_pow hd f₀
  have d2 := SemistableCompatibility.WeilGroupFrobeniusDegree.deg_inv (PhiModuleTheory.G.DegreeDeterminantNorm.deg_pow hd₀ f)
  have d3 : Deg (g ^ f₀ * (g₀ ^ f)⁻¹) 0 0 :=
    PhiModuleTheory.G.DegreeDeterminantNorm.deg_cancel (f * f₀) (by simpa [mul_comm] using SemistableCompatibility.WeilGroupFrobeniusDegree.deg_mul d1 d2)
  have hh : g ^ f₀ * (g₀ ^ f)⁻¹ ∈ H := H.mul_mem (H.pow_mem hg _) (H.inv_mem (H.pow_mem hg₀ _))
  have e : g ^ f₀ = g ^ f₀ * (g₀ ^ f)⁻¹ * g₀ ^ f := by group
  rw [← r_pow' hm hI hg hd, ← r_pow' hm hI hg₀ hd₀, e, hm _ hh _ (H.pow_mem hg₀ _) ⟨_, _, d3⟩
    ⟨_, _, PhiModuleTheory.G.DegreeDeterminantNorm.deg_pow hd₀ f⟩, hI _ hh d3, Matrix.one_mul]

end cmp

theorem wd_props (hW : T.WeilDeligneLaws p) {n : ℕ} {H : Subgroup (Γ p)} {ρ : LRep p n} {R : Γ p → Matrix (Fin n) (Fin n) (Qp p)}
    {N : Matrix (Fin n) (Fin n) (Qp p)} (hs : SSt H ρ) (hwd : IsWeilDeligneRepOf H ρ R N) :
    (∀ g ∈ H, ∀ h ∈ H, SemistableCompatibility.InWeilGroup g → SemistableCompatibility.InWeilGroup h → R (g * h) = R g * R h) ∧ (∀ g ∈ H, Deg g 0 0 → R g = 1) :=
  ⟨(hW.str n H ρ R N hwd).2.2.1, (PadicHodge.weilDeligne_laws.cris n H ρ R N hwd).2.1 hs⟩

theorem crystalline_of_semistable_character (hW : T.WeilDeligneLaws p) {H : Subgroup (Γ p)} (hH : IsOpen (H : Set (Γ p))) {χ : Γ p → (Qp p)ˣ}
    {R : Γ p → Matrix (Fin 1) (Fin 1) (Qp p)} (hs : SSt H (d1 χ)) (hwd : IsWeilDeligneRepOf H (d1 χ) R 0) : Crys H (d1 χ) :=
  (PadicHodge.weilDeligne_laws.cris 1 H _ R 0 hwd).2.2 rfl H le_rfl hH (wd_props hW hs hwd).2

end SemistableCompatibility.RankOneWeilDeligne
end
end
section

open scoped Classical
open PadicHodge Polynomial

noncomputable section
namespace SemistableCompatibility.HodgeTateSlopePair
open RankOneFrobeniusMatrix RankOneWeilDeligne

variable {p : ℕ} [Fact p.Prime]

theorem ht_uniq {n : ℕ} {H : Subgroup (Γ p)} {ρ : LRep p n} {γ : Γ p} {M M' : Multiset ℤ} (h : HasHT H ρ γ M)
    (h' : HasHT H ρ γ M') : M = M' :=
  Multiset.ext.2 fun i => (h i).trans (h' i).symm

def wtA (H : Subgroup (Γ p)) (ξ : Γ p → (Qp p)ˣ) (γ : Γ p) : ℤ :=
  if h : ∃ a, HasHT H (d1 ξ) γ {a} then h.choose else 0

theorem hasHodgeTate_characterWeight {H : Subgroup (Γ p)} {ξ : Γ p → (Qp p)ˣ} (h : IsHodgeTateLocal H (d1 ξ)) (γ : Γ p) :
    HasHT H (d1 ξ) γ {wtA H ξ γ} := by
  have hex : ∃ a, HasHT H (d1 ξ) γ {a} := by
    obtain ⟨M, hM, hT⟩ := h.2 γ
    obtain ⟨a, rfl⟩ := Multiset.card_eq_one.1 hM
    exact ⟨a, hT⟩
  rw [wtA, dif_pos hex]
  exact hex.choose_spec

theorem characterWeight_eq {H : Subgroup (Γ p)} {ξ : Γ p → (Qp p)ˣ} (h : IsHodgeTateLocal H (d1 ξ)) {γ : Γ p} {a : ℤ}
    (ha : HasHT H (d1 ξ) γ {a}) : wtA H ξ γ = a := by
  have := ht_uniq (hasHodgeTate_characterWeight h γ) ha
  simpa using this

theorem characterWeight_mul_of_mem (hL : T.HodgeTateDeRhamProperties p) {H : Subgroup (Γ p)} {ξ : Γ p → (Qp p)ˣ} (h : IsHodgeTateLocal H (d1 ξ)) (γ : Γ p)
    {g : Γ p} (hg : g ∈ H) : wtA H ξ (γ * g) = wtA H ξ γ := by
  apply characterWeight_eq h
  have e := hL.dep 1 H (d1 ξ) γ g hg
  intro i
  rw [e]
  exact hasHodgeTate_characterWeight h γ i

theorem norm_ne_norm_prime_pow_mul {a : Qp p} (ha : a ≠ 0) {f : ℕ} (hf : 0 < f) : ‖a‖ ≠ ‖(p : Qp p) ^ f * a‖ := by
  have hp : ‖((p : ℕ) : Qp p)‖ < 1 := by
    have e : ((p : ℕ) : Qp p) = (((p : ℚ_[p])) : PadicAlgCl p) := by simp
    rw [e, PadicAlgCl.norm_extends, Padic.norm_p]
    exact inv_lt_one_of_one_lt₀ (by exact_mod_cast (Fact.out : p.Prime).one_lt)
  rw [norm_mul, norm_pow]
  have h1 : ‖((p : ℕ) : Qp p)‖ ^ f < 1 := pow_lt_one₀ (norm_nonneg _) hp hf.ne'
  have h2 : 0 < ‖a‖ := norm_pos_iff.2 ha
  intro h
  have : ‖((p : ℕ) : Qp p)‖ ^ f * ‖a‖ < ‖a‖ := by nlinarith
  linarith

theorem eq_of_diagonalRep_eq {χ χ' : Fin 2 → Γ p → (Qp p)ˣ} {g : Γ p} (h : dgL χ g = dgL χ' g) (i : Fin 2) : χ i g = χ' i g := by
  have := congrArg (fun M : GL (Fin 2) (Qp p) => (M : Matrix (Fin 2) (Fin 2) (Qp p)) i i) h
  simp [dgL] at this
  exact Units.ext this

theorem roots_pair {a b c d : Qp p} (h : (X - C a) * (X - C b) = (X - C c) * (X - C d)) :
    (a = c ∧ b = d) ∨ (a = d ∧ b = c) := by
  have hr := congrArg Polynomial.roots h
  rw [Polynomial.roots_mul (mul_ne_zero (X_sub_C_ne_zero _) (X_sub_C_ne_zero _)),
    Polynomial.roots_mul (mul_ne_zero (X_sub_C_ne_zero _) (X_sub_C_ne_zero _))] at hr
  simp only [roots_X_sub_C] at hr
  exact FrobeniusRatioNorm.pair_eq hr

theorem slope (hN : T.SemistableRepLaws p) (hW : T.WeilDeligneLaws p) (hL : T.HodgeTateDeRhamProperties p) (hLS : SemistableCompatibility.T.LocSub2) {Hk HK : Subgroup (Γ p)}
    (hHk : IsOpen (Hk : Set (Γ p))) (hHK : IsOpen (HK : Set (Γ p))) (hle : HK ≤ Hk) {ρ : LRep p 2}
    (hs : SSt Hk ρ) (hd : DeR Hk ρ) {R : Γ p → Matrix (Fin 2) (Fin 2) (Qp p)} {N : Matrix (Fin 2) (Fin 2) (Qp p)}
    (hwd : IsWeilDeligneRepOf Hk ρ R N) {g₀ : Γ p} {f : ℕ} {a : Qp p} (hg₀ : g₀ ∈ Hk) (hf : 0 < f) (hd₀ : Deg g₀ 0 f)
    (ha : a ≠ 0) (hc : (R g₀).charpoly = (X - C a) * (X - C ((p : Qp p) ^ f * a))) {Y : GL (Fin 2) (Qp p)}
    {χ : Fin 2 → Γ p → (Qp p)ˣ} (hY : ∀ g ∈ HK, Y * ρ g * Y⁻¹ = dgL χ g) :
    ∃ (s : Fin 2) (A : Γ p → ℤ) (Rs Rb : Γ p → Matrix (Fin 1) (Fin 1) (Qp p)),
      (∀ γ, ∀ h ∈ Hk, A (γ * h) = A γ) ∧ IsHodgeTateLocal HK (d1 (χ s * (χ (1 - s))⁻¹)) ∧
      (∀ γ, HasHT HK (d1 (χ s * (χ (1 - s))⁻¹)) γ {A γ}) ∧
      Crys HK (d1 (χ s)) ∧ Crys HK (d1 (χ (1 - s))) ∧ IsWeilDeligneRepOf HK (d1 (χ s)) Rs 0 ∧ IsWeilDeligneRepOf HK (d1 (χ (1 - s))) Rb 0 ∧
      ∀ g ∈ HK, ∀ fN, Deg g 0 fN →
        Rs g ^ f = Matrix.scalar (Fin 1) (a ^ fN) ∧ Rb g ^ f = Matrix.scalar (Fin 1) (((p : Qp p) ^ f * a) ^ fN) := by
  obtain ⟨χ', hY'⟩ := hLS p Hk HK ρ R N Y χ g₀ f a ((p : Qp p) ^ f * a) hHK hle hs hwd hg₀ hf hd₀ hc
    (norm_ne_norm_prime_pow_mul ha hf) hY
  have hχ : ∀ g ∈ HK, ∀ i, χ' i g = χ i g := fun g hg i =>
    eq_of_diagonalRep_eq ((hY' g (hle hg)).symm.trans (hY g hg)) i
  obtain ⟨R', hR', hcp⟩ := wd_split hN hW hL hHk hs hwd hY'
  have hcp0 := hcp g₀ hg₀ ⟨0, f, hd₀⟩
  rw [hc] at hcp0
  have hex : ∃ s : Fin 2, R' s g₀ 0 0 = a ∧ R' (1 - s) g₀ 0 0 = (p : Qp p) ^ f * a := by
    rcases roots_pair hcp0 with ⟨e1, e2⟩ | ⟨e1, e2⟩
    · exact ⟨0, e1.symm, by simpa using e2.symm⟩
    · exact ⟨1, e1.symm, by simpa using e2.symm⟩
  obtain ⟨s, hsa, hsb⟩ := hex
  have hres := hL.res 2 Hk Hk ρ (dgL χ') Y 1 hHk (fun g hg => by simpa using hg)
    (fun g hg => by simpa using (hY' g hg).symm)
  have hdD : DeR Hk (dgL χ') := hres.2.2.1 hd
  have hdc := ((hL.diag 2 Hk χ' hHk).2.1).1 hdD
  have hξ : DeR Hk (d1 (χ' s * (χ' (1 - s))⁻¹)) :=
    (mul_laws hL).2.1 (hdc s) ((inv_laws hL).2.1 (hdc (1 - s)))
  have hHT := hL.hodgeTateOfDeRham 1 Hk _ hξ
  refine ⟨s, wtA Hk (χ' s * (χ' (1 - s))⁻¹), R' s, R' (1 - s), fun γ h hh => characterWeight_mul_of_mem hL hHT γ hh, ?_⟩
  have e1 : ∀ g ∈ HK, d1 (χ s * (χ (1 - s))⁻¹) g = (1 : GL (Fin 1) (Qp p)) * d1 (χ' s * (χ' (1 - s))⁻¹) (1⁻¹ * g * 1) *
      (1 : GL (Fin 1) (Qp p))⁻¹ := fun g hg => by
    have e := hχ g hg
    ext a b
    simp [d1, dgL, e]
  have hr1 := hL.res 1 Hk HK _ _ 1 1 hHK (fun g hg => by simpa using hle hg) e1
  have hHTK := (hr1.2.2.2.1 hHT)
  refine ⟨hHTK.1, fun γ => ?_, ?_⟩
  · have h1 := hasHodgeTate_characterWeight hHT γ
    rw [← mul_one γ] at h1
    exact (hHTK.2 γ {wtA Hk (χ' s * (χ' (1 - s))⁻¹) γ}).1 h1
  have eχ : ∀ i, ∀ g ∈ HK, d1 (χ i) g = (1 : GL (Fin 1) (Qp p)) * d1 (χ' i) (1⁻¹ * g * 1) *
      (1 : GL (Fin 1) (Qp p))⁻¹ := fun i g hg => by
    have e := hχ g hg
    ext a b
    simp [d1, dgL, e]
  have hri := fun i => hL.res 1 Hk HK (d1 (χ' i)) (d1 (χ i)) 1 1 hHK (fun g hg => by simpa using hle hg) (eχ i)
  have hsK : ∀ i, SSt HK (d1 (χ i)) := fun i => (hri i).2.1 (hR' i).1
  have hwK : ∀ i, IsWeilDeligneRepOf HK (d1 (χ i)) (R' i) 0 := fun i => by simpa using (hri i).2.2.2.2 (R' i) 0 (hR' i).2
  refine ⟨crystalline_of_semistable_character hW hHK (hsK s) (hwK s), crystalline_of_semistable_character hW hHK (hsK (1 - s)) (hwK (1 - s)), hwK s, hwK (1 - s), ?_⟩
  intro g hg fN hdg
  have hp := fun i => wd_props hW (hR' i).1 (hR' i).2
  have c1 := r_cmp' (hp s).1 (hp s).2 (hle hg) hg₀ hdg hd₀
  have c2 := r_cmp' (hp (1 - s)).1 (hp (1 - s)).2 (hle hg) hg₀ hdg hd₀
  rw [one_scalar (R' s g₀), hsa] at c1
  rw [one_scalar (R' (1 - s) g₀), hsb] at c2
  refine ⟨c1.trans ?_, c2.trans ?_⟩ <;> simp [Matrix.scalar_apply, Matrix.diagonal_pow]

end SemistableCompatibility.HodgeTateSlopePair
end
end
section

open scoped Classical
open PadicHodge Polynomial

noncomputable section
namespace SemistableCompatibility.LocalScalarCharacter
open RankOneFrobeniusMatrix RankOneWeilDeligne HodgeTateSlopePair

variable {p : ℕ} [Fact p.Prime]

theorem res_sub (hL : T.HodgeTateDeRhamProperties p) {n : ℕ} {H H' : Subgroup (Γ p)} (hH' : IsOpen (H' : Set (Γ p))) (hle : H' ≤ H)
    {ρ : LRep p n} :
    (Crys H ρ → Crys H' ρ) ∧ (SSt H ρ → SSt H' ρ) ∧ (DeR H ρ → DeR H' ρ) ∧
    (IsHodgeTateLocal H ρ → IsHodgeTateLocal H' ρ ∧ ∀ γ M, HasHT H ρ γ M → HasHT H' ρ γ M) ∧
    ∀ r N, IsWeilDeligneRepOf H ρ r N → IsWeilDeligneRepOf H' ρ r N := by
  have h := hL.res n H H' ρ ρ 1 1 hH' (fun g hg => by simpa using hle hg) (fun g _ => by simp)
  refine ⟨h.1, h.2.1, h.2.2.1, fun hh => ⟨(h.2.2.2.1 hh).1, fun γ M hM => ?_⟩, fun r N hw => by
    simpa using h.2.2.2.2 r N hw⟩
  have := (h.2.2.2.1 hh).2 γ M
  rw [mul_one] at this
  exact this.1 hM

def psiL (χs χb θL : Γ p → (Qp p)ˣ) : Γ p → (Qp p)ˣ := χs * χb⁻¹ * θL⁻¹

theorem crystalline_psiL (hL : T.HodgeTateDeRhamProperties p) {V : Subgroup (Γ p)} {χs χb θL : Γ p → (Qp p)ˣ} (hs : Crys V (d1 χs))
    (hb : Crys V (d1 χb)) (hθ : Crys V (d1 θL)) : Crys V (d1 (psiL χs χb θL)) :=
  (mul_laws hL).1 ((mul_laws hL).1 hs ((inv_laws hL).1 hb)) ((inv_laws hL).1 hθ)

theorem hasHodgeTate_psiL_zero (hL : T.HodgeTateDeRhamProperties p) {V : Subgroup (Γ p)} {χs χb θL : Γ p → (Qp p)ˣ} {A : Γ p → ℤ}
    (hq : IsHodgeTateLocal V (d1 (χs * χb⁻¹))) (hqA : ∀ γ, HasHT V (d1 (χs * χb⁻¹)) γ {A γ})
    (hθ : IsHodgeTateLocal V (d1 θL)) (hθA : ∀ γ, HasHT V (d1 θL) γ {A γ}) (γ : Γ p) :
    HasHT V (d1 (psiL χs χb θL)) γ {0} := by
  have hi := (inv_laws hL (χ := θL)).2.2 hθ
  have := (mul_laws hL (χ := χs * χb⁻¹) (χ' := θL⁻¹)).2.2 hq hi.1 γ (A γ) (-A γ) (hqA γ) (hi.2 γ (A γ) (hθA γ))
  simpa [psiL] using this

theorem pow_apply_fin_one {K : Type*} [CommRing K] (M : Matrix (Fin 1) (Fin 1) K) (m : ℕ) : (M ^ m) 0 0 = (M 0 0) ^ m := by
  induction m with
  | zero => simp
  | succ m ih => rw [pow_succ, Matrix.mul_apply, Fin.sum_univ_one, ih, pow_succ]

theorem d1_scalar (χ : Γ p → (Qp p)ˣ) (g : Γ p) : (d1 χ g).val = Matrix.scalar (Fin 1) ((χ g : (Qp p)ˣ) : Qp p) := by
  ext a b
  rw [Fin.fin_one_eq_zero a, Fin.fin_one_eq_zero b]
  simp [d1_val]

theorem norm_psiL_eq_inv_pow (hR : EichlerShimuraIwahori.Laws p) (ι : Qp p ≃+* ℂ) {V : Subgroup (Γ p)} (hV : IsOpen (V : Set (Γ p)))
    {χs χb θL : Γ p → (Qp p)ˣ} {Rs Rb Rθ : Γ p → Matrix (Fin 1) (Fin 1) (Qp p)} (hcs : Crys V (d1 χs))
    (hcb : Crys V (d1 χb)) (hcθ : Crys V (d1 θL)) (hcψ : Crys V (d1 (psiL χs χb θL)))
    (hws : IsWeilDeligneRepOf V (d1 χs) Rs 0) (hwb : IsWeilDeligneRepOf V (d1 χb) Rb 0) (hwθ : IsWeilDeligneRepOf V (d1 θL) Rθ 0)
    {f : ℕ} {a : Qp p} (hf : 0 < f) (ha : a ≠ 0) {g₁ : Γ p} {fN : ℕ} (hg₁ : g₁ ∈ V) (hd₁ : Deg g₁ 0 fN)
    (hRD : EichlerShimuraIwahori.ResidueFieldDegreeDivides V fN) (hs : Rs g₁ ^ f = Matrix.scalar (Fin 1) (a ^ fN))
    (hb : Rb g₁ ^ f = Matrix.scalar (Fin 1) (((p : Qp p) ^ f * a) ^ fN)) (hθn : ‖ι (Rθ g₁ 0 0)‖ = 1)
    (hunr : ∀ g ∈ V, Deg g 0 0 → d1 (psiL χs χb θL) g = 1) :
    ‖ι ((psiL χs χb θL g₁ : (Qp p)ˣ) : Qp p)‖ = ((p : ℝ) ^ fN)⁻¹ := by
  set ψ := psiL χs χb θL with hψ
  have Fψ := hR.unr 1 V (d1 ψ) fN g₁ hRD hcψ.1 hunr hg₁ hd₁
  rw [d1_scalar] at Fψ
  have Fθ := hR.wd 1 V (d1 θL) fN Rθ 0 g₁ hRD hcθ hwθ hg₁ hd₁
  rw [one_scalar (Rθ g₁)] at Fθ
  have Fb := hR.wd 1 V (d1 χb) fN Rb 0 g₁ hRD hcb hwb hg₁ hd₁
  rw [one_scalar (Rb g₁)] at Fb
  have Fs := hR.wd 1 V (d1 χs) fN Rs 0 g₁ hRD hcs hws hg₁ hd₁
  have m2 := frobeniusMatrix_scalar_mul hR (frobeniusMatrix_scalar_mul hR Fψ Fθ) Fb
  have e : χb * (θL * ψ) = χs := by
    funext g; apply Units.ext; simp only [hψ, psiL, Pi.mul_apply, Pi.inv_apply, Units.val_mul]
    rw [Units.val_inv_eq_inv_val, Units.val_inv_eq_inv_val]
    field_simp
  rw [e] at m2
  have heq := congrFun (congrFun (frobeniusMatrix_char_unique hR hV hRD Fs m2) 0) 0
  simp only [Matrix.scalar_apply, Matrix.diagonal_apply_eq] at heq
  have hs0 := congrFun (congrFun hs 0) 0
  have hb0 := congrFun (congrFun hb 0) 0
  rw [pow_apply_fin_one] at hs0 hb0
  simp only [Matrix.scalar_apply, Matrix.diagonal_apply_eq] at hs0 hb0
  rw [heq, mul_pow, mul_pow, hb0] at hs0
  have hn := congrArg (fun z => ‖ι z‖) hs0
  simp only [map_mul, map_pow, norm_mul, norm_pow, hθn, one_pow, mul_one, map_natCast, Complex.norm_natCast] at hn
  have hpa : 0 < ‖ι a‖ := norm_pos_iff.2 ((map_ne_zero ι).2 ha)
  have hp : (0 : ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).pos
  have key : (‖ι ((ψ g₁ : (Qp p)ˣ) : Qp p)‖ * (p : ℝ) ^ fN) ^ f = 1 := by
    have h1 : ((p : ℝ) ^ f) ^ fN * ‖ι a‖ ^ fN * ‖ι ((ψ g₁ : (Qp p)ˣ) : Qp p)‖ ^ f = ‖ι a‖ ^ fN := by
      calc ((p : ℝ) ^ f) ^ fN * ‖ι a‖ ^ fN * ‖ι ((ψ g₁ : (Qp p)ˣ) : Qp p)‖ ^ f
          = ((p : ℝ) ^ f * ‖ι a‖) ^ fN * (1 * ‖ι ((ψ g₁ : (Qp p)ˣ) : Qp p)‖ ^ f) := by ring
        _ = _ := hn
    have h2 : ‖ι a‖ ^ fN ≠ 0 := (pow_pos hpa fN).ne'
    rw [mul_pow, ← pow_mul, mul_comm fN f, pow_mul]
    field_simp at h1 ⊢
    nlinarith [h1]
  have hnn : 0 ≤ ‖ι ((ψ g₁ : (Qp p)ˣ) : Qp p)‖ * (p : ℝ) ^ fN := by positivity
  have := (pow_eq_one_iff_of_nonneg hnn hf.ne').1 key
  field_simp
  linarith

end SemistableCompatibility.LocalScalarCharacter
end
end
section

open scoped Classical
open PadicHodge

noncomputable section
namespace SemistableCompatibility.CrystallineCharacterHodgeTate
variable {p : ℕ} [Fact p.Prime]

theorem ch1_one : (ch1 (1 : Γ p → (Qp p)ˣ)) = (1 : LRep p 1) := by
  funext g
  apply Units.ext
  ext a b
  rw [Fin.fin_one_eq_zero a, Fin.fin_one_eq_zero b]
  simp [ch1, dgL]

theorem isHodgeTateLocal_of_crystalline₂ {H : Subgroup (Γ p)} {χ : Γ p → (Qp p)ˣ} (h : Crys H (ch1 χ)) : IsHodgeTateLocal H (ch1 χ) :=
  (local_admissibility_laws p).hodgeTateOfDeRham 1 H _ ((local_admissibility_laws p).cris_dR 1 H _ h)

theorem prod_laws {ι : Type} (s : Finset ι) {H : Subgroup (Γ p)} (ho : IsOpen (H : Set (Γ p)))
    (ψ : ι → Γ p → (Qp p)ˣ) (e : ι → Γ p → ℤ) (hc : ∀ i ∈ s, Crys H (ch1 (ψ i)))
    (ht : ∀ i ∈ s, ∀ γ, HasHT H (ch1 (ψ i)) γ {e i γ}) :
    Crys H (ch1 (∏ i ∈ s, ψ i)) ∧ ∀ γ, HasHT H (ch1 (∏ i ∈ s, ψ i)) γ {∑ i ∈ s, e i γ} := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    rw [Finset.prod_empty, ch1_one]
    refine ⟨((local_admissibility_laws p).triv 1 H ho).1, fun γ => ?_⟩
    simpa using ((local_admissibility_laws p).triv 1 H ho).2 γ
  | insert a s ha ih =>
    obtain ⟨c, h⟩ := ih (fun i hi => hc i (Finset.mem_insert_of_mem hi))
      (fun i hi => ht i (Finset.mem_insert_of_mem hi))
    have ca := hc a (Finset.mem_insert_self a s)
    have L := SemistableCompatibility.RankOneFrobeniusMatrix.mul_laws (local_admissibility_laws p) (H := H) (χ := ψ a) (χ' := ∏ i ∈ s, ψ i)
    rw [Finset.prod_insert ha]
    refine ⟨L.1 ca c, fun γ => ?_⟩
    rw [Finset.sum_insert ha]
    exact L.2.2 (isHodgeTateLocal_of_crystalline₂ ca) (isHodgeTateLocal_of_crystalline₂ c) γ _ _ (ht a (Finset.mem_insert_self a s) γ) (h γ)

theorem inv_ht {H : Subgroup (Γ p)} {χ : Γ p → (Qp p)ˣ} (h : Crys H (ch1 χ)) {γ : Γ p} {a : ℤ}
    (ha : HasHT H (ch1 χ) γ {a}) : Crys H (ch1 χ⁻¹) ∧ HasHT H (ch1 χ⁻¹) γ {-a} :=
  ⟨(SemistableCompatibility.RankOneFrobeniusMatrix.inv_laws (local_admissibility_laws p)).1 h, ((SemistableCompatibility.RankOneFrobeniusMatrix.inv_laws (local_admissibility_laws p)).2.2 (isHodgeTateLocal_of_crystalline₂ h)).2 γ a ha⟩

theorem build {T : Type} [Fintype T] {H : Subgroup (Γ p)} (ho : IsOpen (H : Set (Γ p))) (c : Γ p → T)
    (hc : ∀ γ γ', SameOn H γ γ' ↔ c γ = c γ') (dd : Γ p → ℕ) (hdd0 : ∀ γ, 0 < dd γ)
    (hdd : ∀ γ₀ (M : ℕ), dd γ₀ ∣ M → ∃ θ : Γ p → (Qp p)ˣ, Crys H (ch1 θ) ∧
      ∀ γ, HasHT H (ch1 θ) γ {if SameOn H γ γ₀ then (M : ℤ) else 0}) :
    ∃ d : ℕ, 0 < d ∧ ∀ δ : Γ p → ℤ, (∀ γ γ', c γ = c γ' → δ γ = δ γ') → (∀ γ, (d : ℤ) ∣ δ γ) →
      ∃ δc : Γ p → (Qp p)ˣ, Crys H (ch1 δc) ∧ ∀ γ, HasHT H (ch1 δc) γ {δ γ} := by
  classical
  let rep : T → Γ p := Function.invFun c
  refine ⟨∏ t : T, dd (rep t), Finset.prod_pos fun t _ => hdd0 _, fun δ hδ hdv => ?_⟩
  have key : ∀ t, ∃ ψ : Γ p → (Qp p)ˣ, Crys H (ch1 ψ) ∧
      ∀ γ, HasHT H (ch1 ψ) γ {if SameOn H γ (rep t) then δ (rep t) else 0} := fun t => by
    have h1 : (dd (rep t) : ℤ) ∣ δ (rep t) :=
      (Int.natCast_dvd_natCast.2 (Finset.dvd_prod_of_mem _ (Finset.mem_univ t))).trans (hdv _)
    obtain ⟨θ, hθc, hθ⟩ := hdd (rep t) _ (Int.ofNat_dvd_left.1 h1)
    rcases le_or_gt 0 (δ (rep t)) with h | h
    · refine ⟨θ, hθc, fun γ => ?_⟩
      have := hθ γ
      rwa [Int.natAbs_of_nonneg h] at this
    · refine ⟨θ⁻¹, (inv_ht hθc (hθ 1)).1, fun γ => ?_⟩
      have := (inv_ht hθc (hθ γ)).2
      convert this using 2
      split_ifs <;> simp [Int.ofNat_natAbs_of_nonpos h.le]
  choose ψ hψc hψ using key
  let s : Finset T := Finset.univ.filter fun t => ∃ γ, c γ = t
  have L := prod_laws s ho ψ (fun t γ => if SameOn H γ (rep t) then δ (rep t) else 0)
    (fun t _ => hψc t) (fun t _ => hψ t)
  refine ⟨∏ t ∈ s, ψ t, L.1, fun γ => ?_⟩
  convert L.2 γ using 2
  have hrep : ∀ t ∈ s, c (rep t) = t := fun t ht => Function.invFun_eq (Finset.mem_filter.1 ht).2
  have hm : c γ ∈ s := Finset.mem_filter.2 ⟨Finset.mem_univ _, γ, rfl⟩
  rw [Finset.sum_eq_single_of_mem (c γ) hm]
  · rw [if_pos ((hc _ _).2 (hrep _ hm).symm)]
    exact hδ _ _ (hrep _ hm).symm
  · intro t ht hne
    rw [if_neg]
    intro hs
    exact hne (((hc _ _).1 hs).trans (hrep t ht)).symm

end SemistableCompatibility.CrystallineCharacterHodgeTate
end
end
