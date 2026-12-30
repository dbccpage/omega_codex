import Gln.Results.AllFields.LanglandsGroupUniqueness.Steps
import Gln.Results.AllFields.SatoTateIndependence.PairOfSystems
import Gln.Results.AllFields.Lifts.Families
import Gln.AutomorphicForms.GeneralLinear.NumberFields.AutomorphicForms.LanglandsGroupIsogeny.ArtinHeckeCharacters

set_option autoImplicit false

noncomputable section

open NumberField Filter Function Topology
open GeneralLinearForms.MainStatements₂ (unitaryMatrixEigenvalues)
open GeneralLinearForms.Unique (Cpt)
open GeneralLinearForms.Unique.IsArtinParameterOf (rep rep_apply)
open Rat.HeightOneSpectrum (primesEquiv natGenerator_dvd_iff)

namespace SectionsAndComplements.Close.Gr.Two
open LocalLanglandsTheory MainClauses.ArithmeticGeometry
open CharactersWithLocalConditions (Fld Gal)
open Lift (U)
open Transfer (Grp)

section
variable {ι κ : Type} {Γ : Cpt} {X Y : Sys ι Γ} (e : κ ≃ ι)
abbrev Sys.index (X : Sys ι Γ) : Sys κ Γ := ⟨X.D, X.k, fun v => X.Fr (e v), X.γ⟩
theorem ae_index {P : ι → Prop} : (∀ᶠ v in cofinite, P (e v)) ↔ ∀ᶠ v in cofinite, P v :=
  ⟨fun h => (e.symm.injective.tendsto_cofinite.eventually h).mono fun v => (congrArg P (e.apply_symm_apply v)).mp, fun h => e.injective.tendsto_cofinite.eventually h⟩
theorem twins_reindex_iff {d : ℕ} {r : X.Z →ₜ* U d} {r' : Y.Z →ₜ* U d} : HasSameFrobeniusEigenvalues (X.index e) (Y.index e) r r' ↔ HasSameFrobeniusEigenvalues X Y r r' :=
  ae_index e (P := fun v => ∀ u u', X.Fr v u → Y.Fr v u' → unitaryMatrixEigenvalues (r u) = unitaryMatrixEigenvalues (r' u'))
theorem IsSys.index (S : IsSys X) : IsSys (X.index e) :=
  ⟨fun v => S.ex (e v), fun d r O z o m n => S.dense d r O z o m ((ae_index e).1 n), S.onto, S.finite⟩
theorem IsPair.index (P : IsPair X Y) : IsPair (X.index e) (Y.index e) :=
  ⟨P.left.index e, P.right.index e, fun d r => (P.forth d r).imp fun _ => (twins_reindex_iff e).2, fun d r => (P.back d r).imp fun _ => (twins_reindex_iff e).2, fun d a => (twins_reindex_iff e).2 (P.gal d a)⟩
end

abbrev ΓQ : Cpt := ⟨GaussianFoundations.Motives.GalQ⟩
def bot : (⊥ : Fld) ≃+* ℚ := (IntermediateField.botEquiv ℚ Qb).toRingEquiv
theorem hom_eq {R : Type} [Field R] (f g : (⊥ : Fld) →+* R) : f = g :=
  RingHom.ext (bot.symm.surjective.forall.2 (RingHom.congr_fun (Subsingleton.elim (f.comp bot.symm.toRingHom) (g.comp bot.symm.toRingHom))))

variable (D D' : Datum)
abbrev places : Sys (RamanujanSelberg.Pl ℚ) ΓQ := ⟨D, ⊥, Gb.IsFrobenius bot, ⟨D.gal.comp (Subgroup.subtype _), (WeilAux.gal_cont D).comp continuous_subtype_val⟩⟩
abbrev primes : Sys Nat.Primes ΓQ := (places D).index primesEquiv.symm
def whole : D.Z →ₜ* Grp D ⊥ := ⟨(MonoidHom.id _).codRestrict _ fun z => FunctorialLifts.mem_gal.2 (RingHom.congr_fun (hom_eq ((D.gal z : Qb →+* Qb).comp (inc ⊥)) (inc ⊥))), continuous_id.subtype_mk _⟩

variable {D D'}
theorem frobenius_iff (p : Nat.Primes) (z : Grp D ⊥) : (primes D).Fr p z ↔ ∃ σ c x, Deg (D.P p) p σ (-1) ∧ z.1 = x⁻¹ * (D.w p σ * D.s p c) * x := by
  let v : RamanujanSelberg.Pl ℚ := primesEquiv.symm p
  have m : ((p : ℕ) : 𝓞 ℚ) ∈ v.asIdeal := by
    obtain ⟨a, m, e⟩ := (Ideal.mem_map_of_equiv _ _).1 ((natGenerator_dvd_iff v (n := p)).1 (dvd_of_eq (congrArg Subtype.val (primesEquiv.apply_symm_apply p))))
    exact (EquivLike.injective _ (e.trans (map_natCast _ _).symm)) ▸ m
  have key {R : Type} [CommRing R] (f : 𝓞 ℚ →+* R) (P : Ideal R) (ne : P ≠ ⊤) (h : ((p : ℕ) : R) ∈ P) (a : 𝓞 ℚ) : a ∈ v.asIdeal ↔ f a ∈ P := by
    obtain ⟨n, rfl⟩ := Rat.ringOfIntegersEquiv.symm.surjective a
    rw [eq_intCast Rat.ringOfIntegersEquiv.symm n, map_intCast, WeilAux.int_mem_iff _ v.isPrime.ne_top p.2 m, WeilAux.int_mem_iff P ne p.2 h]
  have nm : Ideal.absNorm v.asIdeal = p := by
    rw [Ideal.ext (key (.id _) (.span {((p : ℕ) : 𝓞 ℚ)}) (ne_top_of_le_ne_top v.isPrime.ne_top ((Ideal.span_singleton_le_iff_mem _).2 m)) (Ideal.mem_span_singleton_self _)),
      Ideal.absNorm_span_natCast, RingOfIntegers.rank, Module.finrank_self, pow_one]
  refine ⟨fun ⟨q, x, g, c, w, e⟩ => ?_, fun ⟨σ, c, x, d, e⟩ => ⟨p, x, (D.gal x)⁻¹ * σ * (D.gal x)⁻¹⁻¹, c,
    ⟨key _ _ (WeilAux.prime_max D p x).1.ne_top (WeilAux.prime_max D p x).2, fun a => by rw [eq_ratCast, map_ratCast], ?_⟩, ?_⟩⟩
  · have : (((q : ℕ) : ℤ) : 𝓞 ℚ) ∈ v.asIdeal := (w.1 _).2 (by rw [Int.cast_natCast, map_natCast]; exact (WeilAux.prime_max D q x).2)
    obtain rfl : p = q := Subtype.ext ((Nat.prime_dvd_prime_iff_eq p.2 q.2).1 (Int.natCast_dvd_natCast.1 ((WeilAux.int_mem_iff _ v.isPrime.ne_top p.2 m _).1 this)))
    exact ⟨_, c, x, WeilAux.deg_conj _ (nm ▸ w.2.2), e⟩
  · rw [nm]
    refine WeilAux.deg_conj _ ?_
    convert d using 1
    exact Ideal.ext fun a => (show D.gal x • (D.gal x)⁻¹ • a ∈ D.P p ↔ _ by rw [smul_inv_smul])
  · rw [e, Datum.loc]
    congr 4
    group

variable (l : D.IsLanglands) (l' : D'.IsLanglands)
include l l'

theorem system : IsPair (places D) (places D') ∧ ∀ n ψ (ρ : Param.Rep D ⊥ n) ρ', Gb.IsParameter bot ψ ρ → (Gb.IsParameter bot ψ ρ' ↔ HasSameFrobeniusEigenvalues (places D) (places D') ρ ρ') := by
  obtain ⟨a, b, c, -⟩ := s_generic ℚ
  have lies : ∀ y : (⊥ : Fld), RingEquiv.refl Qb y = algebraMap ℚ _ (bot y) := RingHom.congr_fun (hom_eq (inc ⊥) ((algebraMap ℚ Qb).comp bot.toRingHom))
  let θ := (⊥ : Fld).fixingSubgroupEquiv.symm.trans (FunctorialLifts.galOf lies)
  have al (D : Datum) : @Along ℚ _ a b c D ⊥ bot θ (places D).γ := ⟨⟨.refl _, lies, fun g y => FunctorialLifts.galOf_apply lies _ y⟩, fun z => AlgEquiv.ext fun y => (FunctorialLifts.galOf_apply lies ⟨D.gal z, z.2⟩ y).symm⟩
  exact @s_system ℚ _ _ a b c D D' ⊥ ⊥ _ _ bot bot θ θ _ _ l l' (al D) (al D')

theorem pair : IsPair (primes D) (primes D') := (system l l').1.index _

theorem at_infinity {η : Grp D ⊥ →ₜ* Circle} {η' : Grp D' ⊥ →ₜ* Circle} (h : ∀ᶠ p in cofinite, ∀ z z', (primes D).Fr p z → (primes D').Fr p z' → η z = η' z') (u) :
    η (whole D (D.ι u)) = η' (whole D' (D'.ι u)) := by
  obtain ⟨a, ε, rec, L⟩ := models.2.1.2.2.1
  obtain ⟨P, -⟩ := (Gb.satoTate a ε rec L ℚ).2.2.2 D l ⊥ bot
  obtain ⟨ψ, q⟩ := P.automorphic 1 (rep η)
  obtain ⟨A', s', q'⟩ := ((system l l').2 1 ψ _ (rep η') q).2 ((twins_reindex_iff primesEquiv.symm).1 (h.mono fun p e z z' f f' =>
    congrArg (fun c : Circle => (Matrix.diagonal fun _ : Fin 1 => (c : ℂ)).charpoly.roots) (e z z' f f')))
  obtain ⟨A, s, q⟩ := q
  have := ((((globalCorrespondence.2.2 D l ⊥).twoGroups D' l' 1 1 A A' _ _ q q').2 (FunctorialLifts.LiftsAlongModels.has_unique s s') 1 1).2 (hom_eq _ _)).character (some u)
  simp only [inv_one, one_mul, mul_one, Matrix.trace_fin_one] at this
  exact Subtype.ext ((congrFun₂ (Param.mat_coe (rep η) (whole D (D.ι u))) 0 0).symm.trans (this.trans (congrFun₂ (Param.mat_coe (rep η') (whole D' (D'.ι u))) 0 0)))

omit l' in
theorem of_infinity {ξ : D.Z →ₜ* Circle} (h : ∀ u, ξ (D.ι u) = 1) {z} (g : D.gal z = 1) : ξ z = 1 := by
  obtain ⟨a, ε, rec, L⟩ := models.2.1.2.2.1
  obtain ⟨P, -⟩ := (Gb.satoTate a ε rec L ℚ).2.2.2 D l ⊥ bot
  let ρ : Param.Rep D ⊥ 1 := rep (ξ.comp (GeneralLinearForms.Unique.incl _))
  have val (y) : Param.mat ρ y = Matrix.diagonal fun _ => (ξ y : ℂ) := Param.mat_coe ρ (whole D y)
  obtain ⟨ψ, A, -, q⟩ := P.automorphic 1 ρ
  obtain ⟨-, -, one, two⟩ := (globalCorrespondence.2.2 D l ⊥).galois 1 A ρ q
  obtain ⟨r, -, e⟩ := two.1 (one.2 fun x u => by rw [val, map_mul, map_mul, h, mul_one, ← map_mul, inv_mul_cancel, map_one]; exact Matrix.diagonal_one)
  exact Subtype.ext (congrFun₂ ((val z).symm.trans ((e (whole D z)).trans ((congrArg r (Subtype.ext g)).trans (map_one r)))) 0 0)

end SectionsAndComplements.Close.Gr.Two
