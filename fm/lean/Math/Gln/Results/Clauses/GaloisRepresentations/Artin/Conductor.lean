import Gln.Results.Clauses.GaloisRepresentations.Artin.Statement
import Gln.Results.Clauses.LFunctions.SerreFactors.Conductor
import Gln.Results.Clauses.LFunctions.RankinSelberg.ArchimedeanParameters
import Gln.Results.Clauses.LFunctions.LanglandsLifts.ContinuousParameters
import Gln.Reciprocity.LocalLanglands.Consequences.GlobalCorrespondence
import Gln.Reciprocity.LocalLanglands.Weights.CircleInSU2
import Gln.Reciprocity.LocalLanglands.Consequences.StrongArtin
import Gln.Reciprocity.AllWeights.GaloisRepresentations.AutomorphicToGalois.InfinitesimalCharacter
import Gln.Reciprocity.AllWeights.PadicHodgeTheory.LocalGlobalCompatibility.GoodPlaces
import Gln.Reciprocity.AllWeights.PadicHodgeTheory.LocalGlobalCompatibility.FormParameters
import Gln.Results.Clauses.LFunctions.LanglandsLifts.BrauerNesbittUnitary
import Gln.Results.Clauses.LFunctions.Poles.EulerProduct
import Gln.Reciprocity.LocalLanglands.Characters.HeckeTwists
import Gln.Functoriality.SmallRank.ClassFieldTheory.Reciprocity.Main

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open NumberField Filter Matrix Complex
open scoped Classical ComplexConjugate

noncomputable section
namespace MainClauses.ArithmeticGeometry.Artin
open LocalLanglandsTheory AutomorphicRepresentationsGL WeilDeligneTheory SymmetricPowerDeduction.Loc
open CharactersWithLocalConditions (Fld Gal)
open AutomorphicTensorProduct (CF Isob)

theorem par_eq {x : Pt} {n : ℕ} (V : WeilDeligneRep₂ x.k x.P ℂ n) (h0 : V.N = 0) (u : ∀ g, (V.ρ g)ᴴ * V.ρ g = 1) {φ : Par x} (t : ∀ a ∈ φ, a.2 = 0)
    (e : ∀ (g : x.W) c, boundedParameterCharacter x φ g c = (V.ρ g).trace) : φ = V.par := by
  have b : Bdd V.ρ := ⟨1, fun g i j => entry_norm_bound_of_unitary (mem_unitaryGroup_iff'.2 (u g)) i j⟩
  have e0 := character_decomposition.ex0 x n V.ρ V.smooth b
  have d : dec x.k x.P (WeilDeligneTheory.ch V.ρ) = (boundedConstituents x.k x.P (WeilDeligneTheory.ch V.ρ)).map fun a => (a, (0 : ℝ)) := character_decomposition.inj x (by
    refine (character_decomposition.ex x n _ ⟨V.ρ, V.smooth, rfl⟩).trans (e0.symm.trans ?_)
    show _ = (Multiset.map _ (Multiset.map _ _)).sum
    rw [Multiset.map_map]
    refine congrArg _ (Multiset.map_congr rfl fun a _ => funext fun g => ?_)
    simp)
  have p : V.par = (boundedConstituents x.k x.P (WeilDeligneTheory.ch V.ρ)).map fun a => ((a, 0), (0 : ℝ)) := by
    rw [P.par_N0 V h0, WeilDeligneTheory.parameterOfCharacter, d, Multiset.map_map]
    rfl
  have t' : ∀ a ∈ V.par, a.2 = 0 := fun a ha => by
    rw [p] at ha
    obtain ⟨c, -, rfl⟩ := Multiset.mem_map.1 ha
    rfl
  refine LocalLanglandsCorrespondence.exP x _ _ (fun a ha => by rw [t a ha]; norm_num) (fun a ha => by rw [t' a ha]; norm_num)
    ((LocalLanglandsCorrespondence.recs.paramChar_eq_iff_support_eq _ _).1 (GlobalCorrespondence₂.chP_eq_of_boundedParameterCharacter_eq s_circle x (q_ne weil x) t t' ?_))
  funext σ c
  by_cases k : σ ∈ WW x.k x.P
  · have s : (TotallyRealAndCMFunctoriality.symPowerMatrix 0 c.val).trace = 1 := by simp [TotallyRealAndCMFunctoriality.symPowerMatrix, Matrix.trace]
    have := congrFun e0 σ
    rw [show WeilDeligneTheory.ch V.ρ σ = (V.ρ ⟨σ, k⟩).trace from dif_pos k] at this
    rw [e ⟨σ, k⟩ c, ← this, boundedParameterCharacter, p, Multiset.map_map, Pi.multiset_sum_apply, Multiset.map_map]
    exact congrArg _ (Multiset.map_congr rfl fun a _ => by simp [s])
  · simp [boundedParameterCharacter, fun a : BoundedIrreducibleWeilCharacter x.k x.P => BoundedIrreducibleWeilCharacter.not_mem a k]

variable {k : Fld} [NumberField k] {n : ℕ} {r : Gal k →* LocalLanglandsTheory.Mat n} {A : Isob k} {D : Datum}

omit [NumberField k] in
theorem sq {w : RP k} {c : Gal k} (h : IsConjugation w c) : r c * r c = 1 := by
  obtain ⟨e, -, h⟩ := h
  have : c * c = 1 := Subtype.ext (AlgEquiv.ext fun a => e.injective ((h _).trans ((congrArg conj (h a)).trans (conj_conj _))))
  rw [← map_mul, this, map_one]

theorem pE_eq_replicate_zero (B : Base D) (m : LocalLanglandsTheory.Matches r A) (τ : k →+* ℂ) : BaseChangeAndInduction.pE A τ = Multiset.replicate n (0, 0) := by
  obtain ⟨e, rfl⟩ := Lift.exists_over B τ
  exact Arch.complex_parameter_eq_of_character_eq _ _ fun u => (m.2 e u).1.trans (by simp [chC])

theorem isArtinType (B : Base D) (m : LocalLanglandsTheory.Matches r A) : IsArtinType A := fun π mem τ => by
  have : π.f.parameterAtEmbedding τ = Multiset.replicate π.rk (0, 0) := Multiset.eq_replicate.2 ⟨ReciprocityAllWeights.GaloisAwayFromEll.card_archimedeanParameter π.f τ, fun b hb =>
    Multiset.eq_of_mem_replicate (n := n) (by rw [← pE_eq_replicate_zero B m τ]; exact Multiset.mem_bind.2 ⟨π, mem, hb⟩)⟩
  rw [Inf.inf_eq, this]
  simp [pz]

omit [NumberField k] in
theorem res_apply (h : IsArtin r) (P : Ideal (𝓞 Qb)) (g : WW k P) : ∃ a : Gal k, (a : GQ) = g ∧ (restriction h P).ρ g = r a := ⟨_, rfl, rfl⟩

omit [NumberField k] in
theorem res_unitary (h : IsArtin r) (P : Ideal (𝓞 Qb)) (g : WW k P) : ((restriction h P).ρ g)ᴴ * (restriction h P).ρ g = 1 := by
  obtain ⟨a, -, e⟩ := res_apply h P g
  rw [e]
  exact h.1 a

theorem res_character (h : IsArtin r) (m : LocalLanglandsTheory.Matches r A) {P : Ideal (𝓞 Qb)} (hP : P.IsMaximal) (g : WW k P) (s : SU2) :
    finiteParameterCharacter A P g s = ((restriction h P).ρ g).trace := by
  obtain ⟨a, b, e⟩ := res_apply h P g
  rw [e, ← b]
  exact m.1 P s a hP (by rw [b]; exact g.2)

theorem finite (B : Base D) (h : IsArtin r) (t : TemperedFin A) (m : LocalLanglandsTheory.Matches r A) (v : AutomorphicTensorProduct.Pl k) : finiteParameter (ptV k v) A = (atPlace h v).par := by
  refine par_eq (x := ptV k v) (atPlace h v) rfl (res_unitary h _) (((s_small B.prerequisites₃ k A).2 v).2.2 t) fun g s => ?_
  rw [← ((s_small B.prerequisites₃ k A).2 v).2.1]
  exact res_character h m (ptV k v).max g s

theorem prime (h : IsArtin r) (t : TemperedFin A) (m : LocalLanglandsTheory.Matches r A) (P hP) : finiteParameter (ptP k inferInstance P hP) A = (restriction h P).par := by
  refine par_eq (x := ptP k inferInstance P hP) (restriction h P) rfl (res_unitary h P) (t P hP) fun g s => ?_
  have := res_character h m hP g s
  rw [finiteParameterCharacter, dif_pos hP] at this
  exact this

theorem real (R : St_roots) (B : Base D) (m : LocalLanglandsTheory.Matches r A) :
    ∃ p m, IsSignature r p m ∧ ∀ w, realParameter A w = Multiset.replicate (p w) (realSignCharacter false) + Multiset.replicate (m w) (realSignCharacter true) := by
  have ex (w : RP k) : ∃ c, IsConjugation w c := by
    obtain ⟨e, he⟩ := Lift.exists_over B w.1.embedding
    obtain ⟨c, hc⟩ := Lift.exists_conj B e (by rw [he]; exact InfinitePlace.isReal_iff.1 w.2)
    exact ⟨c, e, he, hc⟩
  have tr (w : RP k) (c) (hc : IsConjugation w c) (s : ℝ) : Inf.tR (realParameter A w) s = (r c).trace := by
    obtain ⟨e, he, hc⟩ := hc
    rw [← Inf.characterOnNontrivialCoset_eq A w (Units.mk0 _ (exp_ne_zero (s : ℂ))) s (norm_exp_ofReal s), ← he]
    exact (m.2 e _).2 c hc
  choose c hc using ex
  refine ⟨fun w => Module.finrank ℂ (Module.End.eigenspace (r (c w)).mulVecLin 1), fun w => Module.finrank ℂ (Module.End.eigenspace (r (c w)).mulVecLin (-1)),
    fun w => ⟨⟨_, hc w⟩, fun d hd => ?_⟩, fun w => ?_⟩
  · obtain ⟨a1, a2, -⟩ := R.2.1 n _ (sq (r := r) (hc w))
    obtain ⟨b1, b2, -⟩ := R.2.1 n _ (sq (r := r) hd)
    have := a2.symm.trans (((tr w _ (hc w) 0).symm.trans (tr w _ hd 0)).trans b2)
    rw [sub_eq_sub_iff_add_eq_add] at this
    norm_cast at this
    constructor <;> (beta_reduce; omega)
  · obtain ⟨a1, a2, -⟩ := R.2.1 n _ (sq (r := r) (hc w))
    refine Arch.parR_ext _ _ ?_ fun s => ?_
    · have e (j : ℕ) (b) : restrictRealParameterToComplex (Multiset.replicate j (realSignCharacter b)) = Multiset.replicate j (0, 0) := by
        induction j with
        | zero => rfl
        | succ j ih =>
          rw [Multiset.replicate_succ, restrictRealParameterToComplex, Multiset.cons_bind, ← restrictRealParameterToComplex, ih]
          simp [realSignCharacter, Multiset.replicate_succ]
      rw [← Inf.pE_real_eq_resRC_recR₂, pE_eq_replicate_zero B m, restrictRealParameterToComplex, Multiset.add_bind, ← restrictRealParameterToComplex, ← restrictRealParameterToComplex, e, e, ← Multiset.replicate_add, a1]
    · rw [tr w _ (hc w), a2]
      simp [Inf.tR, realSignCharacter, sub_eq_add_neg]

theorem corresponds (R : St_roots) (B : Base D) (cA : Compatibility D) (h : IsArtin r) (u : AutomorphicTensorProduct.Unit A) (m : LocalLanglandsTheory.Matches r A) : Corresponds h A := by
  obtain ⟨ρ, at'⟩ := (B.lawsA k).par A u
  have c := (cA k A _ ρ at').temperedFin
  exact ⟨u, finite B h c m, prime h c m, real R B m, fun w => (Inf.pE_complex_eq_recC₂ A w).symm.trans (pE_eq_replicate_zero B m _)⟩

theorem unramified (S : SupercuspidalCorrespondenceExists) : Unramified := fun k _ n r h A c => by
  refine ⟨(eventually_all_finite (I := {π | π ∈ A}) (Multiset.finite_toSet A)).2 fun π _ =>
    (LocalHarmonicAnalysis.flathAll _ _ π.f).unr.mono fun w j => j _ (LocalCoefficients.locF_holds _ _ π.f w).1, fun v => ⟨?_, fun s π mem => ?_⟩⟩
  · have one (π : CF k) := (LocalCoefficients.Det.parOps S π.rk (ptV k v) π.f).2.2.2.2.2.1
    have e := (c.finite v).symm
    have a : AutomorphicTensorProduct.SphI A v ↔ ReciprocityAllWeights.LocalGlobalCompatibility.IsUnramifiedWeilDeligne (x := ptV k v) (atPlace h v) := by
      refine ⟨fun s => GaloisRepresentationBasics.of_unr _ fun a ha => ?_, fun u π mem => (one π).2 fun a ha => (GaloisRepresentationBasics.unr_of _ u.1 u.2).1 a ?_⟩
      · obtain ⟨π, mem, ha⟩ := Multiset.mem_bind.1 (Multiset.mem_of_le e.le ha)
        exact (one π).1 (s π mem) a ha
      · exact Multiset.mem_of_le e.ge (Multiset.mem_bind.2 ⟨π, mem, ha⟩)
    refine a.trans ⟨fun u g hg => ?_, fun u => ⟨rfl, fun g hg => ?_⟩⟩
    · obtain ⟨b, b1, b2⟩ := res_apply h (ptV k v).P ⟨g, (weil.le (ptV k v)).1 hg⟩
      obtain rfl : b = g := Subtype.ext b1
      exact b2.symm.trans (u.2 _ hg)
    · obtain ⟨b, b1, b2⟩ := res_apply h (ptV k v).P g
      exact b2.trans (u b (by rw [b1]; exact hg))
  · obtain ⟨α, a⟩ := ReciprocityAllWeights.LocalGlobalCompatibility.exists_heckeM (s π mem)
    exact Classical.epsilon_spec (p := fun t => ∃ α, HeckeM (π.f.loc v) α ∧ t = ms α) ⟨_, α, a, rfl⟩

theorem components : Components :=
  fun _ _ π => ⟨fun v => (LocalCoefficients.locF_holds _ _ π.f v).1, fun v => (((LocalCoefficients.locInf _ _ π.f).1 v).1 _).2 rfl, fun v => (((LocalCoefficients.locInf _ _ π.f).2 v).1 _).2 rfl⟩

theorem conductor (art : TotallyRealModularity.EllipticConductor.EpsilonExponentArtinConductor) (V : ∀ v : AutomorphicTensorProduct.Pl k, WeilDeligneRep₂ (ptV k v).k (ptV k v).P ℂ n) {C : ℝ} {η c : ℂ} (pos : 0 < C) (unit : ‖η‖ = 1)
    (ae : ∀ᶠ v in cofinite, WeilDeligneRep₂.eps (ptV k v) (V v) (psi (ptV k v)) = 1)
    (root : ∀ s, η * (C : ℂ) ^ (1 / 2 - s) = c * ∏ᶠ v, WeilDeligneRep₂.eps (ptV k v) (V v) (psi (ptV k v)) s) :
    ∃ a : AutomorphicTensorProduct.Pl k → ℕ, (Function.support a).Finite ∧ (∀ v, IsArtinExponent (V v) (a v)) ∧
      C = ((discr k).natAbs ^ n * ∏ᶠ v, Ideal.absNorm v.asIdeal ^ a v : ℕ) := by
  obtain ⟨ε, hε⟩ : ∃ ε : AutomorphicTensorProduct.Pl k → ℂ → ℂ, ∀ v, WeilDeligneRep₂.eps (ptV k v) (V v) (psi (ptV k v)) = ε v := ⟨_, fun _ => rfl⟩
  simp only [hε] at ae root
  have ex (v) : ∃ a : ℕ, Factor.HasExponent (ptV k v).q (ε v) (a + n * TotallyRealModularity.nP v) := by
    obtain ⟨N, l⟩ := Factor.exists_isLevel (x := ptV k v) (V v)
    rw [← hε]
    exact (Factor.exponent_at _ art l).imp fun _ => And.right
  choose a ha using ex
  have lt (v) : 1 < (ptV k v).q := (weil.phi _).2.2.1
  have norm (v) : (ptV k v).q = Ideal.absNorm v.asIdeal := (weil.phi _).2.2.2
  obtain ⟨S, hS⟩ : ∃ S : Finset (AutomorphicTensorProduct.Pl k), ∀ v ∉ S, ε v = 1 ∧ TotallyRealModularity.nP v = 0 := by
    have fin := (eventually_cofinite.1 ae).union (TotallyRealModularity.ConductorDiscriminantProduct.finite_nP_ne_zero k)
    exact ⟨fin.toFinset, fun v no => ⟨by_contra fun j => no (fin.mem_toFinset.2 (.inl j)), by_contra fun j => no (fin.mem_toFinset.2 (.inr j))⟩⟩
  have zero (v) (no : v ∉ S) : a v = 0 := by
    have := (ha v).unique (n := 0) (lt v) (by rw [(hS v no).1]; exact ⟨one_ne_zero, by simp⟩)
    rw [(hS v no).2] at this
    omega
  refine ⟨a, S.finite_toSet.subset fun v j => by_contra fun no => j (zero v no), fun v => Factor.isArtinExponent _ art (by rw [hε]; exact ha v), ?_⟩
  have C0 : (C : ℂ) ≠ 0 := ofReal_ne_zero.2 pos.ne'
  have e (s) : ∏ᶠ v, ε v s = ∏ v ∈ S, ε v s :=
    finprod_eq_prod_of_mulSupport_subset _ fun v j => by_contra fun no => j (congrFun (hS v no).1 s)
  have e0 := root 0
  have e1 := root (-1)
  rw [e, sub_zero] at e0
  rw [e, Finset.prod_congr rfl fun v _ => (ha v).2, Finset.prod_mul_distrib, ← mul_assoc, ← e0, sub_neg_eq_add, cpow_add _ _ C0, cpow_one,
    ← mul_assoc] at e1
  have key := mul_left_cancel₀ (mul_ne_zero (norm_ne_zero_iff.1 (unit.trans_ne one_ne_zero)) fun j => C0 (cpow_eq_zero_iff _ _ |>.1 j).1) e1
  have real : C = ∏ v ∈ S, ((ptV k v).q : ℝ) ^ (a v + n * TotallyRealModularity.nP v : ℤ) := ofReal_injective (by
    rw [ofReal_prod]
    simp only [ofReal_zpow, ofReal_natCast]
    exact key)
  have disc := TotallyRealModularity.ConductorDiscriminantProduct.disc_psi k
  rw [finprod_eq_prod_of_mulSupport_subset (s := S) _ fun v j => by_contra fun no => j (by simp [(hS v no).2])] at disc
  rw [finprod_eq_prod_of_mulSupport_subset (s := S) _ fun v j => by_contra fun no => j (by simp [zero v no]), real, Nat.cast_mul, Nat.cast_pow,
    Nat.cast_natAbs, Int.cast_abs, ← disc, Nat.cast_prod, ← Finset.prod_pow, ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun v _ => ?_
  have q0 : ((ptV k v).q : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (by have := lt v; omega)
  rw [Real.rpow_intCast, zpow_add₀ q0, zpow_natCast, mul_comm (n : ℤ), _root_.zpow_mul, zpow_natCast, ← norm, Nat.cast_pow, mul_comm]

variable {n' : ℕ} {r' : Gal k →* LocalLanglandsTheory.Mat n'} {A' : Isob k}

variable (D r A) in
def Param : Prop := ∃ ρ, Tr.Over D r ρ ∧ IsAttachedParameter A D ρ

variable (R : St_roots) (S : St_sums) (B : Base D) (cA : Compatibility D)
include B

theorem exists_over (hr : IsArtin r) : ∃ ρ, Tr.Over D r ρ ∧ D.IsRep (inc k) ρ := by
  obtain ⟨hu, N, fd, hN⟩ := hr
  have bk := ((B.bridge k).2 D).1
  obtain ⟨ρ, h⟩ : ∃ ρ : D.Z → LocalLanglandsTheory.Mat n, Tr.Over D r ρ :=
    ⟨fun z => if hz : D.gal z ∈ Gal k then r ⟨_, hz⟩ else 1, fun z g e => (dif_pos (by rw [e]; exact g.2)).trans (congrArg r (Subtype.ext e))⟩
  refine ⟨ρ, h, (h 1 1 (map_one _)).trans (map_one r), fun a b ha hb => ?_, fun a ha => ?_, fun a ha => ?_⟩
  · rw [h a ⟨_, (bk a).1 ha⟩ rfl, h b ⟨_, (bk b).1 hb⟩ rfl, h (a * b) (⟨_, (bk a).1 ha⟩ * ⟨_, (bk b).1 hb⟩) (map_mul _ _ _), map_mul]
  · rw [h a ⟨_, (bk a).1 ha⟩ rfl]
    exact hu _
  · have ho : IsOpen {z | D.gal (a⁻¹ * z) ∈ Gal N} := (CharactersWithLocalConditions.isOpen_Gal N).preimage (B.weil.galCont.comp (continuous_const.mul continuous_id))
    have h1 : ∀ᶠ z in nhds a, D.gal (a⁻¹ * z) ∈ Gal N := ho.mem_nhds (by simp)
    refine (continuousWithinAt_const (b := ρ a)).congr_of_eventuallyEq ?_ rfl
    filter_upwards [h1.filter_mono nhdsWithin_le_nhds, self_mem_nhdsWithin] with z hz hz'
    have h2 := hN ((⟨_, (bk a).1 ha⟩ : Gal k)⁻¹ * ⟨_, (bk z).1 hz'⟩) (by rw [map_mul, map_inv] at hz; exact hz)
    rw [h a ⟨_, (bk a).1 ha⟩ rfl, h z ⟨_, (bk z).1 hz'⟩ rfl, ← mul_one (r ⟨_, (bk a).1 ha⟩), ← h2, ← map_mul, mul_inv_cancel_left]

theorem exists_param (h : IsArtin r) : ∃ A, Param r A D :=
  let ⟨ρ, o, i⟩ := exists_over B h; ((B.lawsA k).aut n ρ i).imp fun _ a => ⟨ρ, o, a⟩

theorem eq_iff (p : Param r A D) (p' : Param r' A' D) : A = A' ↔ ∀ g, (r g).trace = (r' g).trace := by
  obtain ⟨ρ, o, a⟩ := p
  obtain ⟨ρ', o', a'⟩ := p'
  have bk := ((B.bridge k).2 D).1
  refine ((B.lawsA k).inj _ _ ρ ρ' A A' a a').trans ⟨fun e g => ?_, fun e z hz => ?_⟩
  · obtain ⟨z, hz⟩ := D.onto (g : GQ)
    rw [← o z g hz, ← o' z g hz]
    exact e z ((bk z).2 (by rw [hz]; exact g.2))
  · rw [o z ⟨_, (bk z).1 hz⟩ rfl, o' z ⟨_, (bk z).1 hz⟩ rfl, e]

theorem param_one : Param (1 : Gal k →* LocalLanglandsTheory.Mat 1) {normPower k 0} D := by
  have e : ({normPower k 0} : Isob k) = isobaricOfHecke (Hecke.one k) := congrArg _ (LFunctionPoles.twist_zero _)
  rw [e]
  refine ⟨fun _ => 1, fun _ _ _ => rfl, Chars.unit_isobaricOfHecke fun _ => norm_one, ⟨rfl, by simp, by simp, continuousOn_const⟩, .of_forall fun v p x σ m c _ => ?_⟩
  have l : BaseChangeAndInduction.lch (Hecke.one k) v = 1 := MonoidHom.ext fun y => (Hecke.loc_apply (Hecke.one k) v y).trans rfl
  rw [(Chars.satake_isobaricOfHecke B.prerequisites₃.inn.glob _ v (z := 0) (l.trans (by ext u; simp [E.coe_normQuasicharacter]))).2]
  simp

omit B [NumberField k] in
theorem conj_of_eq {r' : Gal k →* LocalLanglandsTheory.Mat n} (h : IsArtin r) (h' : IsArtin r') (e : ∀ g, (r g).trace = (r' g).trace) :
    ∃ a : LocalLanglandsTheory.Mat n, a * aᴴ = 1 ∧ ∀ g, r g * a = a * r' g := by
  have u : ∀ r : Gal k →* LocalLanglandsTheory.Mat n, IsArtin r → Lift.UnitaryBrauerNesbitt.IsUnitaryMatrixRep r := fun r h g => by
    rw [← mul_one (r g)ᴴ, ← map_one r, ← mul_inv_cancel g, map_mul, ← mul_assoc, h.1, one_mul]
  exact Lift.UnitaryBrauerNesbitt.main n r r' (u r h) (u r' h') (funext e)

include R cA

theorem iff_param (h : IsArtin r) : Corresponds h A ↔ Param r A D := by
  have a : ∀ A, Param r A D → Corresponds h A := fun A ⟨ρ, o, a⟩ => corresponds R B cA h a.1 (Tr.matches_of B o (cA k A n ρ a))
  refine ⟨fun c => ?_, a A⟩
  obtain ⟨Y, p⟩ := exists_param B h
  rwa [Lift.strong_multiplicity_one_unitary B cA (a Y p).unitary c.unitary (.of_forall fun v => (c.finite v).trans ((a Y p).finite v).symm)]

include S

theorem exists_artin (T : ArtinType) (A : Isob k) (u : AutomorphicTensorProduct.Unit A) (t : IsArtinType A) :
    ∃ (n : ℕ) (r : Gal k →* LocalLanglandsTheory.Mat n), IsArtin r ∧ Param r A D ∧ Module.finrank ℂ (invariants r) = A.count (normPower k 0) := by
  induction A using Multiset.induction_on with
  | empty =>
    have h : IsArtin (1 : Gal k →* LocalLanglandsTheory.Mat 0) := ⟨fun _ => Subsingleton.elim _ _, ⊥, inferInstance, fun _ _ => rfl⟩
    obtain ⟨Y, ρ, o, a⟩ := exists_param B h
    obtain rfl : Y = 0 := by_contra fun c => (GlobalCorrespondence₂.rank_pos.2 c).ne ((B.lawsA k).dim _ ρ Y a)
    exact ⟨0, 1, h, ⟨ρ, o, a⟩, Module.finrank_zero_of_subsingleton⟩
  | cons π A ih =>
    obtain ⟨n, r, h, p, d⟩ := ih (fun a m => u a (Multiset.mem_cons_of_mem m)) fun a m => t a (Multiset.mem_cons_of_mem m)
    have uπ := u π (Multiset.mem_cons_self _ _)
    obtain ⟨τ, h', i, m⟩ := T k π uπ (t π (Multiset.mem_cons_self _ _))
    have p' := (iff_param R B cA h').1 (corresponds R B cA h' (fun a m => Multiset.mem_singleton.1 m ▸ uπ) m)
    obtain ⟨s, hs, tr, dim⟩ := (S k _ τ).1 n r h' h
    refine ⟨_, s, hs, ?_, ?_⟩
    · obtain ⟨ρ, o, a⟩ := p
      obtain ⟨ρ', o', a'⟩ := p'
      obtain ⟨σ, os, rs⟩ := exists_over B hs
      refine ⟨σ, os, (B.lawsA k).add _ _ _ ρ' ρ σ {π} A a' a rs fun z hz => ?_⟩
      have hz := (((B.bridge k).2 D).1 z).1 hz
      rw [o z ⟨_, hz⟩ rfl, o' z ⟨_, hz⟩ rfl, os z ⟨_, hz⟩ rfl, tr]
    · have := eq_iff B p' (param_one B)
      rw [dim, d, (S k _ τ).2.2 i, Multiset.count_cons, add_comm]
      simp only [Multiset.singleton_inj, MonoidHom.one_apply, Matrix.trace_one, Fintype.card_fin, Nat.cast_one] at this
      exact congrArg _ (if_congr (this.symm.trans eq_comm) rfl rfl)

theorem bijection (T : ArtinType) : Bijection := fun k _ => by
  refine ⟨fun A u t => ?_, fun n r h => ⟨?_, fun A c => ?_⟩⟩
  · obtain ⟨n, r, h, p, -⟩ := exists_artin R S B cA T A u t
    obtain rfl : n = AutomorphicTensorProduct.rank A := p.elim fun ρ a => (B.lawsA k).dim _ ρ A a.2
    exact ⟨r, h, (iff_param R B cA h).2 p⟩
  · obtain ⟨A, p⟩ := exists_param B h
    exact ⟨A, (iff_param R B cA h).2 p, fun Y y => (eq_iff B ((iff_param R B cA h).1 y) p).2 fun _ => rfl⟩
  have p := (iff_param R B cA h).1 c
  obtain ⟨ρ, o, a⟩ := id p
  have m := Tr.matches_of B o (cA k A n ρ a)
  refine ⟨isArtinType B m, ((B.lawsA k).dim _ ρ A a).symm, (GlobalCorrespondence₂.irr B a).trans (Tr.irred B o).symm, fun r' h' => ⟨fun c' => ?_, fun ⟨x, e⟩ => ?_⟩,
    fun A' u e => Lift.strong_multiplicity_one_unitary B cA c.unitary u (e.mono fun v e => e.trans (c.finite v).symm), fun v => ⟨funext fun s => ?_, funext fun s => ?_, fun sp => ?_⟩⟩
  · obtain ⟨x, x1, e⟩ := conj_of_eq h h' ((eq_iff B p ((iff_param R B cA h').1 c')).1 rfl)
    exact ⟨⟨x, xᴴ, x1, mul_eq_one_comm.1 x1⟩, e⟩
  · obtain ⟨Y, y⟩ := exists_param B h'
    obtain rfl : A = Y := (eq_iff B p y).2 fun g => by
      rw [← mul_one (r g), ← x.mul_inv, ← mul_assoc, e, Matrix.trace_mul_cycle, x.inv_mul, one_mul]
    exact (iff_param R B cA h').2 y
  · rw [localLFactorInv, c.finite]
    exact monodromy_and_kummer_and_steinberg.2.2.2.2.1.L (ptV k v) n _ s
  · rw [localEpsilonFactor, c.finite]
    exact (localFacts_localShape_weilDeligne _root_.ClassFieldsTheory.reciprocity_main_statements).2.2.2.2.2.2.2.2.2.1 (ptV k v) n _ _ s (monodromy_and_kummer_and_steinberg.2.2.2.2.2.2.2.2.1.std _).2
  · refine (R.1 n _).1 _ fun j => ?_
    have ph := (weil.phi (ptV k v)).1
    have hv : v = (PolarisedDeformation.pt k (ptV k v).P (ptV k v).max).v := IsDedekindDomain.HeightOneSpectrum.ext (ptV k v).ov.symm
    rw [← Lift.power_sums B cA a ((B.lawsA k).good _ ρ A a v sp) _ _ hv, show (atPlace h v).Fr = (atPlace h v).ρ ⟨_, ph⟩ from subgroupExtendByZero_of_mem₂ _ ph, ← map_pow, zpow_natCast]
    exact (res_character h m (ptV k v).max ((⟨_, ph⟩ : (ptV k v).W) ^ j) 1).symm

theorem lFunction (T : ArtinType) (rn : RootNumber) (po : GrandRiemannWithPoles) (art : TotallyRealModularity.EllipticConductor.EpsilonExponentArtinConductor) : ArtinConjectureAndRiemannHypothesis := fun k _ n r h => by
  obtain ⟨⟨A, c, -⟩, H⟩ := (bijection R S B cA T k).2 n r h
  obtain ⟨t, rk, -, -, -, loc⟩ := H A c
  obtain ⟨n', r', h', p', d⟩ := exists_artin R S B cA T A c.unitary t
  obtain rfl : n' = n := (p'.elim fun ρ a => (B.lawsA k).dim _ ρ A a.2).trans rk
  obtain ⟨x, x1, e⟩ := conj_of_eq h h' ((eq_iff B ((iff_param R B cA h).1 c) p').1 rfl)
  have pl : poles A = Multiset.replicate (Module.finrank ℂ (invariants r)) 0 := by
    have := (LFunctionPoles.poles_twist (A := A) (fun π m τ z hz => ⟨0, by rw [t π m τ] at hz; simpa using Multiset.eq_of_mem_replicate hz⟩) 0).1
    rw [(S k _ r).2.1 r' x x1 e, d]
    simpa [LFunctionPoles.twist_zero] using this
  obtain ⟨⟨C, η, Λ, hc, hz⟩, -, f, f1, f2, f3, f4⟩ := po k A c.unitary
  obtain ⟨r1, -, r3⟩ := rn k A c.unitary
  have r4 := (r3 _ _ _ _ _ hc).2
  obtain ⟨p, m, sg, re⟩ := c.real
  have eL : localLFactorInv A = fun v => (atPlace h v).InverseLFactor₂ := funext fun v => (loc v).1
  have sh : shifts A = ∑ w, (Multiset.replicate (p w) 0 + Multiset.replicate (m w) 1) + ∑ _w : CP k, n' • {0, 1} := by
    have b {α : Type} (j : ℕ) (a : α) (g : α → Multiset ℂ) : (Multiset.replicate j a).bind g = j • g a := by
      rw [Multiset.bind, Multiset.map_replicate, Multiset.join, Multiset.sum_replicate]
    simp [shifts, re, c.complex, Multiset.add_bind, b, realSignCharacter, Multiset.nsmul_singleton]
    rw [← nsmul_add, ← Multiset.singleton_add, nsmul_add _ _ n', Multiset.nsmul_singleton, Multiset.nsmul_singleton]
  have ei : epsInf A = ∏ w, I ^ m w := by simp [epsInf, re, c.complex, realSignCharacter, realEpsilon]
  simp only [(loc _).2.1, ei] at r1 r4
  rw [pl, eL, sh] at hc
  rw [pl, eL] at f4
  obtain ⟨a, a1, a2, a3⟩ := conductor art (atPlace h) hc.2.1 hc.2.2.1 r1 r4
  refine ⟨⟨p, m, a, η, Λ, sg, a1, a2, fun C' e => ?_⟩, f, f1, f2, f3, fun s hs => by simpa using f4 s hs⟩
  obtain rfl : C' = C := e.trans a3.symm
  exact ⟨hc, hz, r1, r4⟩

omit B cA S in
theorem rootsOfUnity (H : Bijection) : RootsOfUnity := fun k _ A u t => by
  obtain ⟨r, h, c⟩ := (H k).1 A u t
  obtain ⟨M, pos, hM⟩ := R.2.2 k _ r h
  refine ⟨M, pos, fun v => ?_⟩
  obtain ⟨l, -, s⟩ := (((H k).2 _ r h).2 A c).2.2.2.2.2 v
  have ph := weil.phi (ptV k v)
  have fr : (atPlace h v).Fr = (atPlace h v).ρ ⟨_, ph.1⟩ := subgroupExtendByZero_of_mem₂ _ ph.1
  obtain ⟨a, b⟩ := (R.1 _ (atPlace h v).Fr).2 M pos (by
    obtain ⟨g, -, e⟩ := res_apply h (ptV k v).P ⟨_, ph.1⟩
    exact (congrArg (· ^ M) (fr.trans e)).trans (hM g))
  refine ⟨fun sp => s sp ▸ a, ?_⟩
  obtain ⟨b, -, b1, b2⟩ := b (atPlace h v).invN fun y hy => ⟨fr ▸ P.st_inv' (atPlace h v) ⟨_, ph.1⟩ y hy.1,
    show (0 : LocalLanglandsTheory.Mat (AutomorphicTensorProduct.rank A)) *ᵥ ((atPlace h v).Fr.mulVecLin y) = 0 from zero_mulVec _⟩
  refine ⟨b, b1, fun z => ?_⟩
  rw [l, WeilDeligneRep₂.InverseLFactor₂, b2, show GaloisComparison.qq (ptV k v).k (ptV k v).P = Ideal.absNorm v.asIdeal from ph.2.2.2]

omit S in
theorem rankTwo (T : ArtinType) : RankTwo := fun k _ π u t => by
  obtain ⟨r, h, i, m⟩ := T k (AutomorphicTensorProduct.cf π two_pos) u t
  have c := corresponds R B cA h (fun a m => Multiset.mem_singleton.1 m ▸ u) m
  refine ⟨r, h, i, c, fun w g hg => ?_⟩
  obtain ⟨p, q, sg, re⟩ := c.real
  obtain ⟨a1, -, a3⟩ := R.2.1 2 _ (sq (r := r) hg)
  obtain ⟨s1, s2⟩ := (sg w).2 g hg
  have e : π.parR w = _ := (Multiset.singleton_bind (AutomorphicTensorProduct.cf π two_pos) fun π => π.f.parR w).symm.trans (re w)
  have b1 : p w + q w = 2 := by rw [← s1, ← s2]; exact a1
  have b3 : (r g).det = (-1) ^ q w := by rw [← s2]; exact a3
  rw [e]
  obtain ⟨x, y⟩ | ⟨x, y⟩ | ⟨x, y⟩ : p w = 2 ∧ q w = 0 ∨ p w = 1 ∧ q w = 1 ∨ p w = 0 ∧ q w = 2 := by omega
  · exact .inl ⟨b3.trans (by simp [y]), false, by rw [x, y]; rfl⟩
  · exact .inr ⟨b3.trans (by simp [y]), by rw [x, y]; rfl⟩
  · exact .inl ⟨b3.trans (by simp [y]), true, by rw [x, y]; rfl⟩

end MainClauses.ArithmeticGeometry.Artin
