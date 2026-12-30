import Gln.Motives.AbelianVarieties.ClassicalResults.GaloisRepresentations.WeightOneSystems.WeightsAndEulerFactors
import Gln.Results.Clauses.AbelianVarieties.Modularity.LFunctionProduct

set_option autoImplicit false

noncomputable section

open IsDedekindDomain Polynomial
open NumberField hiding Place
open scoped Classical

namespace AbelianMotives.ClassicalResults₂.WeightOneSystems.Join

open MainClauses.ArithmeticGeometry MainClauses.ArithmeticGeometry.AbelianModularity ReciprocityAllWeights.LocalGlobalCompatibility SymmetricPowerDeduction.Loc
open MainClauses.AbelianCuspForms (AbelianVariety Pair Rep Constituent GaloisGroup Place CitedAbelianVarietyFacts)
open CharactersWithLocalConditions (Fld Qb)
open AutomorphicTensorProduct (CF)
open ReciprocityAllWeights.FrobeniusSemisimplicity₂ (IsWeilDeligne)

variable {k : Fld} [NumberField k] {A : AbelianVariety k} {g d : ℕ} {B : AutomorphicTensorProduct.Isob k} {U : ∀ v, WeilDeligneTheory.WeilDeligneRep₂ (WeilDeligneTheory.ptV k v).k (WeilDeligneTheory.ptV k v).P ℂ (2 * g)} {D : LocalFactors k}
  {P : Pair k ℂ} {π : CF k}

theorem map_iff {x : WeilDeligneTheory.Pt} {n : ℕ} (V : WeilDeligneTheory.WeilDeligneRep₂ x.k x.P ℂ n) (s : ℂ ≃+* ℂ) :
    (IsUnramifiedWeilDeligne (V.map s.toRingHom) ↔ IsUnramifiedWeilDeligne V) ∧ (TrivialOnInertia (V.map s.toRingHom) ↔ TrivialOnInertia V) :=
  have one (g) : (V.map s.toRingHom).ρ g = 1 ↔ V.ρ g = 1 := map_eq_one_iff s.mapMatrix s.mapMatrix.injective
  ⟨and_congr (map_eq_zero_iff s.mapMatrix s.mapMatrix.injective) (forall_congr' fun g => imp_congr_right fun _ => one g), forall_congr' fun g => imp_congr_right fun _ => one g⟩

theorem forall_sum {α I : Type} [Fintype I] [Nonempty I] {f : I → Multiset α} {p : α → Prop} {q : Prop} (pos : 0 < d) (h : ∀ i, q ↔ ∀ a ∈ f i, p a) :
    q ↔ ∀ a ∈ ∑ i, d • f i, p a := by
  refine ⟨fun x a m => ?_, fun x => (h (Classical.arbitrary I)).2 fun a m => x a (Multiset.mem_sum.2 ⟨_, Finset.mem_univ _, (Multiset.mem_nsmul_of_ne_zero pos.ne').2 m⟩)⟩
  obtain ⟨i, -, m⟩ := Multiset.mem_sum.1 m
  exact (h i).1 x a (Multiset.mem_of_mem_nsmul m)

theorem forTate (ss : Semisimplicity) (m : IsModular A g B U D) (C : ∀ (ℓ : ℕ) [Fact ℓ.Prime] (n : ℕ), (Gal(Qb/k) →* GL (Fin n) (PadicAlgCl ℓ)) → Prop)
    (each : ∀ (ℓ : ℕ) [Fact ℓ.Prime] (c H), (PadicAlgCl ℓ ≃+* ℂ) → (∀ σ, Projector.IsGaloisSide 1 B U D 0 c σ H) → C ℓ (2 * g) H) : ForTate A C := by
  intro ℓ _ c n ρ tate
  obtain rfl : n = 2 * g := by
    obtain ⟨T, e, -⟩ := tate
    exact e.symm.trans ((m.tate ℓ).2 T)
  obtain ⟨σ⟩ := Etale.nonempty_ringEquiv ℓ
  exact each ℓ c _ σ fun σ => ((m.galois ℓ c σ ρ tate).2.2 _ (ss k A ℓ c _ ρ tate)).main

variable (S : Steps)
include S

theorem exponent_congr {x : WeilDeligneTheory.Pt} {n m a : ℕ} {V : WeilDeligneTheory.WeilDeligneRep₂ x.k x.P ℂ n} {W : WeilDeligneTheory.WeilDeligneRep₂ x.k x.P ℂ m} (e : W.par = V.par) : IsArtinExponent V a → IsArtinExponent W a :=
  S.exponent.shift x n m a 0 V W (e.trans (ReciprocityAllWeights.LocalGlobalCompatibility.shift_zero _).symm)

theorem exponent_of (ss : Semisimplicity) (m : IsModular A g B U D) {v a} (h : IsArtinExponent (U v) a) : VarietyExponent A v a :=
  forTate ss m _ fun _ _ _ _ σ side => ⟨((side σ).compatible.finite v).1, fun V hV σ =>
    exponent_congr S ((((side σ).compatible.finite v).2 V hV).trans (m.main.main.parameter v).2.symm) h⟩

theorem factors (ss : Semisimplicity) (m : IsModular A g B U D) : ∃ Q, (∀ v s, D.linv v s = aeval ((Ideal.absNorm v.asIdeal : ℂ) ^ (-s)) (Q v)) ∧
    ∀ Q', IsEulerProduct A Q' ↔ Q' = Q := by
  have each (v : Place k) : ∃ Q : ℤ[X], ∀ s : ℂ, D.linv v s = aeval ((Ideal.absNorm v.asIdeal : ℂ) ^ (-s)) Q ∧
      D.linv v s = Q.eval₂ (Int.castRingHom ℂ) ((Ideal.absNorm v.asIdeal : ℂ) ^ (-s)) := by
    obtain ⟨R, hR⟩ := m.main.main.euler v
    obtain ⟨Z, hZ, int⟩ := m.main.euler v
    obtain ⟨Q, hQ⟩ := S.poly.integer R (S.poly.integral _ _ _ R Z (NumberField.HeightOneSpectrum.one_lt_absNorm v) (fun s => (hR s).symm.trans (hZ s)) fun α x => (int α x).1)
    exact ⟨Q, fun s => ⟨(hR s).trans (hQ _).1.symm, ((hR s).trans (hQ _).1.symm).trans (hQ _).2⟩⟩
  choose Q a b using each
  have own : IsEulerProduct A Q := fun v => forTate ss m _ fun ℓ _ c H σ side => euler_of S (side σ).factors (fun z => map_intCast σ z) (b v)
  refine ⟨Q, a, fun Q' => ⟨fun h => funext fun v => ?_, fun e => e ▸ own⟩⟩
  obtain ⟨ℓ, prime, away⟩ := Etale.exists_away v
  have : Fact ℓ.Prime := ⟨prime⟩
  obtain ⟨c⟩ := Etale.nonempty_equiv k
  obtain ⟨ρ, tate⟩ := (m.tate ℓ).1
  obtain ⟨x, 𝔓, max, lies, frob⟩ := Projector.exists_isFrobenius v
  obtain ⟨_, e⟩ := own v ℓ c _ ρ tate away 𝔓 max lies x frob
  obtain ⟨_, e'⟩ := h v ℓ c _ ρ tate away 𝔓 max lies x frob
  exact Polynomial.map_injective (Int.castRingHom (PadicAlgCl ℓ)) Int.cast_injective (Polynomial.funext fun T => (e' T).trans (e T).symm)

theorem hasseWeil (ss : Semisimplicity) (m : IsModular A g B U D) : HasseWeil A := by
  obtain ⟨Q, hQ, own⟩ := factors S ss m
  obtain ⟨C, η, Λ₀, done, sign, eq⟩ := m.equation
  obtain ⟨c⟩ := Etale.nonempty_equiv k
  obtain ⟨σ⟩ := Etale.nonempty_ringEquiv 2
  obtain ⟨ρ, tate⟩ := (m.tate 2).1
  have side := ((m.galois 2 c σ ρ tate).2.2 _ (ss k A 2 c _ ρ tate)).main
  obtain ⟨a, fin, ha, rfl⟩ := side.conductor C η Λ₀ done
  obtain ⟨j, hj, gamma⟩ := m.main.gamma
  obtain rfl : j = g * Module.finrank ℚ k := by rw [mul_assoc] at hj; omega
  obtain ⟨L, Λ, prod, entire, fe, zeros⟩ := S.analytic k D _ _ η Λ₀ gamma done eq
  refine ⟨g, Q, Finsupp.ofSupportFinite a fin, L, Λ, η, m.dimension, (own Q).2 rfl, fun v => ?_, ⟨B, side.compatible.rank, m.main.main.automorphic.1 ▸ hQ⟩,
    by simpa only [hQ] using prod, entire, sign, fun s => ?_, zeros⟩
  · obtain ⟨⟨V, hV⟩, par⟩ := side.compatible.finite v
    exact exponent_of S ss m (exponent_congr S ((m.main.main.parameter v).2.trans (par V hV).symm) (ha v V hV))
  · rw [fe s, mul_comm (_ ^ (2 * g)), finprod_eq_prod_of_mulSupport_subset (s := fin.toFinset) _ fun v x => fin.mem_toFinset.2 fun z => x (by simp [z]),
      Finsupp.prod, map_prod]
    simp only [map_pow]
    rfl

variable (res : AbelianModularity.Result) (pub : CitedAbelianVarietyFacts)
include res pub

theorem productFormula (P : Pair k ℂ) : ProductFormula P := fun d π Q index belongs h v s => by
  obtain ⟨g, B, U, D, m⟩ := res.modularity k P.A
  obtain ⟨_, hQ, own⟩ := factors S (res.semisimple pub) m
  obtain rfl := (own Q).1 h
  have shift : s - 1 / 2 = s + ((-1 : ℤ) : ℂ) / 2 := by push_cast; ring
  rw [← hQ, ((res.product pub k P d π g B U D index belongs m).2.2 v s).1, shift]
  simp only [← Factor.linv_twist_eq_shift LocalLanglandsCorrespondence.Top.localLanglands_supercuspidal, ← ProductAux.motivic_eq]

theorem tate [NumberField P.E] (h : Belongs P π) (index : P.Index d) (m : IsModular P.A g B U D) : ∃ s : (P.E →+* ℂ) → ℂ ≃+* ℂ, ∀ v W,
    IsRec (n := π.rk) (motivic π) v W → LocalLanglandsTheory.finiteParameter (WeilDeligneTheory.ptV k v) B = ∑ ψ, d • (W.map (s ψ).toRingHom).par := by
  have : Countable P.E := Finsupp.Countable.of_moduleFinite (R := ℚ)
  choose s hs using ReciprocityAllWeights.GaloisConjugates.extension P.E P.E.subtype
  choose π' belongs _ using fun ψ : P.E →+* ℂ => (res.automorphic pub k (conjugate P ψ)).2
  refine ⟨s, fun v W w => ?_⟩
  rw [(res.product pub k P d π' g B U D index belongs m).1, finsum_eq_sum_of_fintype]
  refine (ProductAux.bind_sum _ _ d).trans (Finset.sum_congr rfl fun ψ _ => congrArg (d • ·) ((Multiset.singleton_bind ..).trans ?_))
  have b := belongs ψ
  generalize π' ψ = π₁ at b
  rw [show ψ = (s ψ).toRingHom.comp P.E.subtype from RingHom.ext fun a => (hs ψ a).symm] at b
  exact ((conjugates res.pairs h S (s ψ) b).2 W w).2.symm

theorem everyPlace (con : MainClauses.AbelianCuspForms.St_constituent) : EveryPlace := fun k _ => by
  have ss := res.semisimple pub
  have field (P : Pair k ℂ) : NumberField P.E := (res.automorphic pub k P).2.elim fun π h => (res.pairs k P π h.1).1
  refine ⟨⟨res.choices.1 k, res.choices.2, fun v => ?_, S.above k, fun ℓ _ ι τ => ?_, fun P => ⟨field P, (res.automorphic pub k P).imp_right
    fun ⟨π, h, _⟩ => ⟨π, h, (res.pairs k P π h).2.2⟩⟩, fun P d ℓ _ index => ⟨(res.choices.2 ℓ).map fun σ => σ.symm.toRingHom.comp P.E.subtype, fun lam => ⟨?_, ?_⟩⟩,
    fun A ℓ _ => ?_⟩, fun P π h => ⟨fun v => ?_, weights res.pairs h S⟩, fun A => ?_, productFormula S res pub⟩
  · obtain ⟨x, 𝔓, y⟩ := Projector.exists_isFrobenius v
    exact ⟨𝔓, x, y⟩
  · obtain ⟨e, rfl⟩ := (Factor.embeddings k).1 ℓ ι.symm τ
    exact ⟨e, fun x => (ι.apply_symm_apply _).symm⟩
  · have := field P
    obtain ⟨σ, along⟩ := Projector.exists_ringEquiv lam P.E.subtype
    exact ⟨σ.symm, fun a => σ.eq_symm_apply.2 (along a)⟩
  · obtain ⟨n, t, x, -⟩ := con k ℓ P lam d index
    exact ⟨n, t, x⟩
  · obtain ⟨g, B, U, D, m⟩ := res.modularity k A
    exact ⟨_, (m.tate ℓ).1⟩
  · have := field P
    have : Nonempty (P.E →+* ℂ) := ⟨P.E.subtype⟩
    obtain ⟨g, B, U, D, m⟩ := res.modularity k P.A
    obtain ⟨W, w⟩ : ∃ W, IsRec (n := π.rk) (motivic π) v W := (S.loc.form k _ (motivic π).f v π.2).2.2
    have both : ForTate P.A fun _ _ _ H => GoodIff H v (π.f.loc v).Sph ∧ SemistableIff H v (IwahoriSpherical π.f v) := by
      obtain ⟨d, index⟩ := (res.automorphic pub k P).1
      obtain ⟨σ⟩ := res.choices.2 2
      obtain ⟨_, _, ⟨pos, -⟩, -⟩ := con k 2 P (σ.symm.toRingHom.comp P.E.subtype) d index
      obtain ⟨s, hs⟩ := tate S res pub h index m
      obtain ⟨a, b⟩ := form_iff S π v
      rw [← w.2] at a b
      refine forTate ss m _ fun ℓ _ c H σ side => places_of S (side σ).geometric (side σ).compatible ?_ ?_ <;> rw [hs v W w]
      · exact forall_sum pos fun ψ => ((a.trans (S.loc.unramified (WeilDeligneTheory.ptV k v) _ W).symm).trans (map_iff W (s ψ)).1.symm).trans (S.loc.unramified (WeilDeligneTheory.ptV k v) _ _)
      · exact forall_sum pos fun ψ => ((b.trans (S.loc.trivial (WeilDeligneTheory.ptV k v) _ W).symm).trans (map_iff W (s ψ)).2.symm).trans (S.loc.trivial (WeilDeligneTheory.ptV k v) _ _)
    refine ⟨⟨(euler res.pairs h S v).1, (parts res.pairs h S v).1, fun ℓ _ c n ρ x => (both ℓ c n ρ x).1, (euler res.pairs h S v).2⟩, weilDeligne res.pairs h S v,
      (parts res.pairs h S v).2, fun ℓ _ c n ρ x => (both ℓ c n ρ x).2, fun d index => ?_, fun s _ => conjugates res.pairs h S s⟩
    obtain ⟨s, hs⟩ := tate S res pub h index m
    obtain ⟨W₀, w₀⟩ : ∃ W₀, IsRec (n := π.rk) π v W₀ := (S.loc.form k _ π.f v π.2).2.2
    obtain ⟨a, ha, -⟩ := S.exponent.one (WeilDeligneTheory.ptV k v) _ W₀
    have tw := S.exponent.shift (WeilDeligneTheory.ptV k v) _ _ a (-1 / 2) W₀ W (by rw [w.2, w₀.2, motivic_f]; exact par_twAbs LocalLanglandsCorrespondence.Top.localLanglands_supercuspidal π.2 _ v) ha
    have sum := S.exponent.sum (WeilDeligneTheory.ptV k v) _ _ _ d (fun _ => a) _ (U v) ((m.main.main.parameter v).2.trans (hs v W w)) fun ψ => S.conjugate _ _ a (s ψ) W tw
    rw [Finset.sum_const, Finset.card_univ, Embeddings.card, smul_eq_mul, ← mul_assoc] at sum
    exact ⟨a, ⟨⟨W₀, w₀⟩, fun W₁ w₁ => exponent_congr S (w₁.2.trans w₀.2.symm) ha⟩, exponent_of S ss m sum⟩
  · obtain ⟨g, B, U, D, m⟩ := res.modularity k A
    exact hasseWeil S ss m

omit res pub in
theorem corollary5 (T : Correspondence k) : FontaineMazurWeightsZeroOne k := fun ℓ _ c n r geo irr range => by
  obtain ⟨σ⟩ := Etale.nonempty_ringEquiv ℓ
  refine (S.three k ℓ σ c n r geo irr range).imp_right (Or.imp_right fun pure => ?_)
  have geo' := DualFunctionalEquation.st_geometric k ℓ n r geo
  have I := isobaricReciprocity.2 k c ℓ σ
  have ss := semisimple_of (t := ⟨r, geo.continuous⟩) irr
  obtain ⟨B, -, m⟩ := I.automorphic n r geo ss
  have irr' := (I.compatible n _ _ geo' (Dict.isSemisimple_dual ss) (DualFunctionalEquation.matches_dual LocalLanglandsCorrespondence.Top.localLanglands_supercuspidal m)).2.1.2
    ((Multiset.card_map ..).trans ((I.compatible n r B geo ss m).2.1.1 irr))
  have back := Dict.dual_dual r
  rw [← back] at geo pure range
  obtain ⟨P, d, con⟩ := (T.fontaineMazur ℓ σ c n ⟨dual r, geo'.continuous⟩ irr').2 ⟨geo, pure, range⟩
  exact ⟨P, d, _, con, back.symm⟩

end AbelianMotives.ClassicalResults₂.WeightOneSystems.Join
