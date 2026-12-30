import Gln.Results.Clauses.LFunctions.SerreFactors.Steps
import Gln.Results.Clauses.LFunctions.SerreFactors.InfinitePlaces
import Gln.Reciprocity.AllWeights.PadicHodgeTheory.LocalGlobalCompatibility.FormParameters
import Gln.Reciprocity.AllWeights.GaloisRepresentations.AutomorphicToGalois.InfinitesimalCharacter
import Gln.Functoriality.SmallRank.ClassFieldTheory.Reciprocity.Main

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open NumberField IsDedekindDomain Polynomial Matrix Filter Complex FontaineMazurTheory.Automorphy.CMFields

noncomputable section

namespace MainClauses.ArithmeticGeometry.Factor

variable {F : CharactersWithLocalConditions.Fld} [NumberField F] {ℓ r : ℕ} [Fact ℓ.Prime] {σ : PadicAlgCl ℓ ≃+* ℂ}
  {R : Gal(CharactersWithLocalConditions.Qb/F) →* GL (Fin r) (PadicAlgCl ℓ)} {A : AutomorphicTensorProduct.Isob F} {w : ℤ}

variable (A w) in
def twist : AutomorphicTensorProduct.Isob F := A.map fun π => AutomorphicTensorProduct.cf (π.f.twAbs ((w : ℂ) / 2)) π.2

theorem half (w : ℤ) : (((w : ℝ) / 2 : ℝ) : ℂ) = (w : ℂ) / 2 := by push_cast; rfl

theorem unit (h : IsExact σ R A fun _ => w) : AutomorphicTensorProduct.Unit (twist A w) := fun π' mem => by
  obtain ⟨π, hπ, rfl⟩ := Multiset.mem_map.1 mem
  obtain ⟨π₀, u, eq, -⟩ := h.tempered π hπ
  have : π.f.twAbs ((w : ℂ) / 2) = π₀ := Subtype.ext (by rw [AutomorphicRepresentationsGL.Cusp.twAbs_val, eq])
  exact (this ▸ u.2 : (π.f.twAbs ((w : ℂ) / 2)).Unitary)

theorem recF_twist (S : AutomorphicRepresentationsGL.SupercuspidalCorrespondenceExists) (v : HeightOneSpectrum (𝓞 F)) : LocalLanglandsTheory.finiteParameter (WeilDeligneTheory.ptV F v) (twist A w) =
    SymmetricPowerDeduction.Loc.shift (l := WeilDeligneTheory.locOf (WeilDeligneTheory.ptV F v)) ((w : ℝ) / 2) (LocalLanglandsTheory.finiteParameter (WeilDeligneTheory.ptV F v) A) := by
  refine (Multiset.bind_map ..).trans (.trans (Multiset.bind_congr fun π _ => ?_) (Multiset.map_bind ..).symm)
  have := ReciprocityAllWeights.LocalGlobalCompatibility.par_twAbs (P := π.f) S π.2 ((w : ℝ) / 2) v
  rw [half] at this
  exact this

theorem linv_twist_eq_shift (S : AutomorphicRepresentationsGL.SupercuspidalCorrespondenceExists) (v : HeightOneSpectrum (𝓞 F)) (z : ℂ) : LocalLanglandsTheory.localLFactorInv (twist A w) v z = LocalLanglandsTheory.localLFactorInv A v (z + w / 2) := by
  unfold LocalLanglandsTheory.localLFactorInv
  rw [recF_twist S]
  refine congrArg Multiset.prod ((Multiset.map_map ..).trans (Multiset.map_congr rfl fun a _ => congrArg ((WeilDeligneTheory.locOf _).Linv a.1) ?_))
  push_cast
  ring

theorem epsF_twist (S : AutomorphicRepresentationsGL.SupercuspidalCorrespondenceExists) (v : HeightOneSpectrum (𝓞 F)) (z : ℂ) : LocalLanglandsTheory.localEpsilonFactor (twist A w) v z = LocalLanglandsTheory.localEpsilonFactor A v (z + w / 2) := by
  unfold LocalLanglandsTheory.localEpsilonFactor
  rw [recF_twist S]
  refine congrArg Multiset.prod ((Multiset.map_map ..).trans (Multiset.map_congr rfl fun a _ => congrArg (WeilDeligneTheory.indecomposableEpsilon _ _ a.1) ?_))
  push_cast
  ring

theorem pE_twist_of_hasWeights (h : IsExact σ R A fun _ => w) {e : CharactersWithLocalConditions.Qb →+* PadicAlgCl ℓ} {a : Multiset ℤ} (k : ReciprocityAllWeights.LocalGlobalCompatibility.HasWeights R e a) :
    BaseChangeAndInduction.pE (twist A w) (σ.toRingHom.comp (e.comp (algebraMap F CharactersWithLocalConditions.Qb))) = a.map fun b => (w - 2 * b, (0 : ℂ)) := by
  obtain ⟨b, rfl, par⟩ := (h.weights e).2 a k
  refine (Multiset.bind_map ..).trans (.trans (Multiset.bind_congr fun π mem => ?_) (Multiset.map_bind ..).symm)
  refine (ReciprocityAllWeights.GaloisAwayFromEll.archimedeanParameter_twist_abs π.f _ _).trans ?_
  rw [par π mem, Multiset.map_map]
  exact Multiset.map_congr rfl fun c _ => Prod.ext rfl (show -(w : ℂ) / 2 + w / 2 = 0 by ring)

variable (A w) in
def hodge (τ : F →+* ℂ) : Multiset ℤ := (BaseChangeAndInduction.pE (twist A w) τ).map fun x => (w - x.1) / 2

theorem hodge_eq {τ : F →+* ℂ} {a : Multiset ℤ} (k : BaseChangeAndInduction.pE (twist A w) τ = a.map fun b => (w - 2 * b, (0 : ℂ))) : hodge A w τ = a := by
  rw [hodge, k, Multiset.map_map]
  exact (Multiset.map_congr rfl fun b _ => show (w - (w - 2 * b)) / 2 = b by omega).trans (Multiset.map_id' a)

theorem hasWeights (h : IsExact σ R A fun _ => w) (e : CharactersWithLocalConditions.Qb →+* PadicAlgCl ℓ) :
    ReciprocityAllWeights.LocalGlobalCompatibility.HasWeights R e (hodge A w (σ.toRingHom.comp (e.comp (algebraMap F CharactersWithLocalConditions.Qb)))) := by
  obtain ⟨a, k, -⟩ := (h.weights e).1
  rwa [hodge_eq (pE_twist_of_hasWeights h k)]

theorem pE_twist_eq_map_hodge (E : St_embeddings) (h : IsExact σ R A fun _ => w) (τ : F →+* ℂ) :
    (BaseChangeAndInduction.pE (twist A w) τ = (hodge A w τ).map fun b => (w - 2 * b, (0 : ℂ))) ∧ (hodge A w τ).card = r := by
  obtain ⟨e, rfl⟩ := (E F).1 ℓ σ τ
  refine ⟨pE_twist_of_hasWeights h (hasWeights h e), ?_⟩
  obtain ⟨-, a, eq, -⟩ := hasWeights h e
  rw [← eq, Multiset.card_map]
  exact Finset.card_fin r

theorem pE_real_eq_resRC_recR (U : AutomorphicTensorProduct.Isob F) (v : AutomorphicRepresentationsGL.RP F) : BaseChangeAndInduction.pE U v.1.embedding = AutomorphicRepresentationsGL.restrictRealParameterToComplex (LocalLanglandsTheory.realParameter U v) := by
  refine .trans (Multiset.bind_congr fun π _ => ?_) (Multiset.bind_assoc).symm
  have real : (InfinitePlace.mk v.1.embedding).IsReal := by rw [InfinitePlace.mk_embedding]; exact v.2
  rw [AutomorphicRepresentationsGL.GaloisRepresentationBasics.embeddingParam_real π.f real, show (⟨InfinitePlace.mk v.1.embedding, real⟩ : AutomorphicRepresentationsGL.RP F) = v from Subtype.ext (InfinitePlace.mk_embedding _)]
  rfl

theorem pE_complex_eq_recC (U : AutomorphicTensorProduct.Isob F) (v : AutomorphicRepresentationsGL.CP F) : BaseChangeAndInduction.pE U v.1.embedding = LocalLanglandsTheory.complexParameter U v :=
  Multiset.bind_congr fun π _ => AutomorphicRepresentationsGL.GaloisRepresentationBasics.embeddingParam_complex π.f v

theorem pE_conjugate (U : AutomorphicTensorProduct.Isob F) (τ : F →+* ℂ) : BaseChangeAndInduction.pE U (ComplexEmbedding.conjugate τ) = (BaseChangeAndInduction.pE U τ).map fun a => (-a.1, a.2) :=
  (Multiset.bind_congr fun π _ => AutomorphicRepresentationsGL.GaloisRepresentationBasics.embeddingParam_conj π.f τ).trans (Multiset.map_bind ..).symm

theorem trace_twist (v : AutomorphicRepresentationsGL.RP F) :
    (A.map fun π => I ^ w * ((π.f.parR v).map traceOfJ).sum).sum = I ^ w * ((LocalLanglandsTheory.realParameter (twist A w) v).map traceOfJ).sum := by
  rw [Multiset.sum_map_mul_left, LocalLanglandsTheory.realParameter, twist, Multiset.bind_map, Multiset.map_bind, Multiset.sum_bind]
  refine congrArg _ (congrArg _ (Multiset.map_congr rfl fun π _ => ?_))
  have := ReciprocityAllWeights.LocalGlobalCompatibility.traceOfJ_twAbs (P := π.f) π.2 ((w : ℝ) / 2) v
  rw [half] at this
  exact this.symm

theorem I_zpow {h : Multiset ℤ} {p m : ℕ} (k : p + m = h.countP (2 * · = w)) : I ^ w * ((p : ℂ) - m) = (-1) ^ (w / 2) * (p - m) := by
  rcases Int.even_or_odd' w with ⟨j, rfl | rfl⟩
  · rw [_root_.zpow_mul, zpow_ofNat, I_sq, show 2 * j / 2 = j by omega]
  · rw [Multiset.countP_eq_zero.2 fun a _ => by omega] at k
    obtain ⟨rfl, rfl⟩ : p = 0 ∧ m = 0 := by omega
    simp

theorem finite_eq (h : IsExact σ R A fun _ => w) (v) (V) (k : ReciprocityAllWeights.FrobeniusSemisimplicity₂.IsWeilDeligne R v V) : LocalLanglandsTheory.localLFactorInv A v = (V.map σ.toRingHom).InverseLFactor₂ ∧
    LocalLanglandsTheory.localEpsilonFactor A v = WeilDeligneTheory.WeilDeligneRep₂.eps (WeilDeligneTheory.ptV F v) (V.map σ.toRingHom) (WeilDeligneTheory.psi (WeilDeligneTheory.ptV F v)) := by
  unfold LocalLanglandsTheory.localLFactorInv LocalLanglandsTheory.localEpsilonFactor
  rw [← (h.finite v).2 V k]
  exact ⟨funext fun s => WeilDeligneTheory.monodromy_and_kummer_and_steinberg.2.2.2.2.1.L (WeilDeligneTheory.ptV F v) r _ s, funext fun s =>
    (WeilDeligneTheory.localFacts_localShape_weilDeligne ClassFieldsTheory.reciprocity_main_statements).2.2.2.2.2.2.2.2.2.1 (WeilDeligneTheory.ptV F v) r _ _ s (WeilDeligneTheory.monodromy_and_kummer_and_steinberg.2.2.2.2.2.2.2.2.1.std _).2⟩

theorem exists_factors (away : St_away) (inv : St_involution) (E : St_embeddings) (S : AutomorphicRepresentationsGL.SupercuspidalCorrespondenceExists) (root : LocalLanglandsTheory.RootNumber)
    (h : IsExact σ R A fun _ => w) : ∃ D : LocalFactors F, D.linv = LocalLanglandsTheory.localLFactorInv A ∧ D.eps = LocalLanglandsTheory.localEpsilonFactor A ∧
      (∀ (ℓ₁ : ℕ) [Fact ℓ₁.Prime] (σ₁ : PadicAlgCl ℓ₁ ≃+* ℂ) (R₁ : Gal(CharactersWithLocalConditions.Qb/F) →* GL (Fin r) (PadicAlgCl ℓ₁)),
        IsExact σ₁ R₁ A (fun _ => w) → IsSerreFactors σ₁ R₁ D w) ∧ ∀ T C η Λ,
      LocalLanglandsTheory.Completes (LocalLanglandsTheory.localLFactorInv (twist A w)) (LocalLanglandsTheory.shifts (twist A w)) T C η Λ → (∀ s, Λ s = 0 → s.re = 1 / 2) →
      IsCompleted D w T C η fun s => Λ (s - w / 2) := by
  choose p m gamma eps trace middle card using fun v : AutomorphicRepresentationsGL.RP F => real ((pE_real_eq_resRC_recR _ v).symm.trans (pE_twist_eq_map_hodge E h v.1.embedding).1)
  have cx (v : AutomorphicRepresentationsGL.CP F) := (pE_complex_eq_recC _ v).symm.trans (pE_twist_eq_map_hodge E h v.1.embedding).1
  refine ⟨⟨LocalLanglandsTheory.localLFactorInv A, LocalLanglandsTheory.localEpsilonFactor A, hodge A w, p, m⟩, rfl, rfl, fun ℓ _ σ R h => ⟨fun v => ⟨(h.finite v).1, finite_eq h v⟩, fun v no => ?_, hasWeights h, fun τ => ?_, middle,
    fun v e c place conj => ?_⟩, fun T C η Λ done zeros => ⟨⟨LocalLanglandsTheory.shifts (twist A w), fun z => ?_, ?_⟩, fun s k => ?_, ?_, fun s => ?_⟩⟩
  · obtain ⟨V, k⟩ := (h.finite v).1
    obtain ⟨Q, a, b⟩ := away F ℓ σ r R v V (k.elim And.right fun k => (no k.1).elim)
    exact ⟨Q, a, fun s => (congrFun (finite_eq h v V k).1 s).trans (b s)⟩
  · refine hodge_eq ?_
    rw [pE_conjugate, (pE_twist_eq_map_hodge E h τ).1, Multiset.map_map, Multiset.map_map]
    exact Multiset.map_congr rfl fun b _ => Prod.ext (show -(w - 2 * b) = w - 2 * (w - b) by ring) rfl
  · refine inv _ r _ _ _ _ (by rw [← _root_.mul_zpow]; simp) (by rw [← Units.val_mul, ← map_mul, (E F).2.2 e c conj, map_one, Units.val_one]) ?_ ?_
    · have := (card v).trans (pE_twist_eq_map_hodge E h v.1.embedding).2
      simp only [LocalFactors.lower]
      omega
    · apply σ.injective
      rw [h.sign v e c place conj, trace_twist, trace, I_zpow (middle v)]
      simp
  · rw [LocalLanglandsTheory.Arch.prod_shifts, LocalFactors.gamma]
    refine congrArg₂ _ (Finset.prod_congr (by congr) fun v _ => gamma v z) (Finset.prod_congr (by congr) fun v _ => ?_)
    rw [cx]
    exact (complex _ w).1 z
  · simp only [add_sub_cancel_right, ← linv_twist_eq_shift S]
    exact done
  · have := zeros _ k
    rw [← half, sub_re, ofReal_re] at this
    linarith
  · refine (root F _ (unit h)).1.mono fun v k => funext fun s => ?_
    have := congrFun k (s - w / 2)
    rwa [epsF_twist S, sub_add_cancel] at this
  · have := ((root F _ (unit h)).2.2 _ T C η Λ done).2 (s - w / 2)
    simp only [epsF_twist S, sub_add_cancel] at this
    rw [show (w + 1 : ℂ) / 2 - s = 1 / 2 - (s - w / 2) by ring, this, LocalLanglandsTheory.epsInf, LocalFactors.epsInf]
    refine congrArg₂ _ (congrArg₂ _ (Finset.prod_congr (by congr) fun v _ => eps v) (Finset.prod_congr (by congr) fun v _ => ?_)) rfl
    rw [cx]
    exact (complex _ w).2

theorem ofExact (away : St_away) (inv : St_involution) (E : St_embeddings) (one : St_unique) (S : AutomorphicRepresentationsGL.SupercuspidalCorrespondenceExists) (root : LocalLanglandsTheory.RootNumber)
    (grand : LocalLanglandsTheory.GrandRiemann) : SerreFactorsOfExact := fun F _ ℓ _ σ r R A w h => by
  obtain ⟨D, -, -, k, done⟩ := exists_factors away inv E S root h
  replace k := k ℓ σ R h
  have same (D') (k' : IsSerreFactors σ R D' w) : D' = D := (one F ℓ σ r R D' D w w k' k).2 rfl
  obtain ⟨T, C, η, Λ, a, b⟩ := grand F _ (unit h)
  exact ⟨⟨D, k, same⟩, fun D' k' => same D' k' ▸ ⟨T, C, η, _, done T C η Λ a b⟩⟩

theorem automorphic (away : St_away) (inv : St_involution) (E : St_embeddings) (one : St_unique) (S : AutomorphicRepresentationsGL.SupercuspidalCorrespondenceExists) (root : LocalLanglandsTheory.RootNumber) :
    SerreFactorsAreAutomorphic := fun F _ ℓ _ σ r R A w h D' k' => by
  obtain ⟨D, a, b, k, -⟩ := exists_factors away inv E S root h
  obtain rfl := (one F ℓ σ r R D' D w w k' (k ℓ σ R h)).2 rfl
  exact ⟨a, b, k⟩

theorem exponent (E : St_embeddings) {P : AutomorphicRepresentationsGL.Cusp F (Fin r)} (h : ReciprocityAllWeights.LocalGlobalCompatibility.IsExact σ R P w) (τ : F →+* ℂ) : ∀ x ∈ P.parameterAtEmbedding τ, x.2 = -(w : ℂ) / 2 := by
  obtain ⟨e, rfl⟩ := (E F).1 ℓ σ τ
  obtain ⟨⟨a, k, -⟩, par⟩ := h.weights e
  rw [par a k]
  intro x mem
  obtain ⟨b, -, rfl⟩ := Multiset.mem_map.1 mem
  rfl

theorem isExact_singleton {P : AutomorphicRepresentationsGL.Cusp F (Fin r)} (pos : 0 < r) (h : ReciprocityAllWeights.LocalGlobalCompatibility.IsExact σ R P w) (irr : IsIrreducible R)
    (good : ReciprocityAllWeights.LocalGlobalCompatibility.UnramifiedAway σ R P ∧ ReciprocityAllWeights.LocalGlobalCompatibility.CrystallineAbove σ R P) : IsExact σ R {AutomorphicTensorProduct.cf P pos} fun _ => w where
  rank := by simp [AutomorphicTensorProduct.rank]
  tempered π mem := by
    obtain rfl := Multiset.mem_singleton.1 mem
    exact h.tempered
  finite v := by
    have e : LocalLanglandsTheory.finiteParameter (WeilDeligneTheory.ptV F v) ({AutomorphicTensorProduct.cf P pos} : AutomorphicTensorProduct.Isob F) = AutomorphicRepresentationsGL.Cusp.par (WeilDeligneTheory.ptV F v) P := Multiset.singleton_bind ..
    rw [e]
    refine ⟨?_, fun V k => k.elim (fun k => (h.away v k.1).2 V k.2) fun k => (h.above v k.1).2 V k.2⟩
    by_cases mem : (ℓ : 𝓞 F) ∈ v.asIdeal
    · exact (h.above v mem).1.imp fun _ k => .inr ⟨mem, k⟩
    · exact (h.away v mem).1.imp fun _ k => .inl ⟨mem, k⟩
  weights e := ⟨(h.weights e).1, fun a k => ⟨fun _ => a, by rw [Multiset.singleton_bind], fun π mem => by
    obtain rfl := Multiset.mem_singleton.1 mem
    exact (h.weights e).2 a k⟩⟩
  sign v e c place conj := by
    rw [Multiset.map_singleton, Multiset.sum_singleton]
    exact h.sign v e c place conj
  summands := by
    classical
    refine ⟨Function.update (fun _ => 1) (AutomorphicTensorProduct.cf P pos) R, fun π mem => ?_, fun g => ?_⟩
    · obtain rfl := Multiset.mem_singleton.1 mem
      rw [Function.update_self]
      exact ⟨irr, h, good⟩
    · rw [Multiset.map_singleton, Multiset.prod_singleton, Function.update_self]

theorem exists_isExact (recip : ReciprocityAllWeights.GaloisAwayFromEll.Reciprocity) (un : ReciprocityAllWeights.LocalGlobalCompatibility.Untwisted) (good : ReciprocityAllWeights.LocalGlobalCompatibility.GoodPlaces) (i : CharactersWithLocalConditions.Qb ≃ₐ[F] AlgebraicClosure F)
    {ρ : Gal(AlgebraicClosure F/F) →* GL (Fin r) (PadicAlgCl ℓ)} {P : AutomorphicRepresentationsGL.Cusp F (Fin r)} (pos : 0 < r) (g : ReciprocityAllWeights.GaloisAwayFromEll.IsIrreducibleGeometric ρ)
    (k : ReciprocityAllWeights.GaloisAwayFromEll.Matches σ ρ P) : ∃ w, ReciprocityAllWeights.LocalGlobalCompatibility.IsExact σ (ρ.comp i.autCongr.toMonoidHom) P w ∧
      IsExact σ (ρ.comp i.autCongr.toMonoidHom) {AutomorphicTensorProduct.cf P pos} fun _ => w := by
  obtain ⟨w, h⟩ := un recip F i ℓ σ r ρ P pos g k
  refine ⟨w, h, isExact_singleton pos h ⟨pos, fun W hW => g.irreducible W fun s => ?_⟩ (good recip F i ℓ σ r ρ P pos g k)⟩
  obtain ⟨s, rfl⟩ := i.autCongr.surjective s
  exact hW s

theorem irreducible (E : St_embeddings) (one : St_unique) (deligne : LocalConstantsAreDeligne) (main : SerreFactorsOfExact)
    (aut : SerreFactorsAreAutomorphic) (recip : ReciprocityAllWeights.GaloisAwayFromEll.Reciprocity) (un : ReciprocityAllWeights.LocalGlobalCompatibility.Untwisted) (good : ReciprocityAllWeights.LocalGlobalCompatibility.GoodPlaces) :
    SerreFactors := ⟨deligne, fun F _ i ℓ _ σ r ρ pos g => by
  obtain ⟨P, alg, k⟩ := (recip.2 F i ℓ σ r pos).automorphic ρ g
  obtain ⟨w, h, ex⟩ := exists_isExact recip un good i pos g k
  have has := main F ℓ σ r _ _ w ex
  obtain ⟨D, k, -⟩ := has.1
  refine ⟨⟨w, has, fun w' has' => ?_⟩, fun ℓ₁ _ σ₁ => ?_⟩
  · obtain ⟨D', k', -⟩ := has'.1
    exact (one F ℓ σ r _ D' D w' w k' k).1 pos
  obtain ⟨ρ₁, g₁, k₁⟩ := (recip.2 F i ℓ₁ σ₁ r pos).galois P alg
  obtain ⟨w₁, h₁, ex₁⟩ := exists_isExact recip un good i pos g₁ k₁
  obtain ⟨τ⟩ : Nonempty (F →+* ℂ) := inferInstance
  obtain ⟨x, mem⟩ := Multiset.card_pos_iff_exists_mem.1 ((ReciprocityAllWeights.GaloisAwayFromEll.card_archimedeanParameter P τ).symm ▸ pos)
  obtain rfl : w₁ = w := by
    have := (exponent E h₁ τ x mem).symm.trans (exponent E h τ x mem)
    exact Int.cast_injective (α := ℂ) (by linear_combination -2 * this)
  refine ⟨ρ₁, g₁, fun D' w' k' => ?_⟩
  obtain rfl := (one F ℓ σ r _ D' D w' w₁ k' k).1 pos
  exact (aut F ℓ σ r _ _ w' ex D' k').2.2 ℓ₁ σ₁ _ ex₁⟩

end MainClauses.ArithmeticGeometry.Factor
