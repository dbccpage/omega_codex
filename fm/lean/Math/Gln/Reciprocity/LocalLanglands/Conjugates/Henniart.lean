import Gln.Reciprocity.LocalLanglands.Conjugates.Propositions
import Gln.Functoriality.SmallRank.PadicGroups.LocalLanglands.MainTheorems
import Gln.Functoriality.SmallRank.GaloisRepresentations.RankOne.ParameterOperations

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open Matrix

noncomputable section
namespace LocalLanglandsTheory.ConjugatesUnderAutComplex
open WeilDeligneTheory AutomorphicRepresentationsGL SymmetricPowerDeduction.Loc
open AutomorphicComparison (Rp GLv)
namespace HenniartUniqueness
variable {x : Pt} {n m : ℕ} {ρ ρ' : Rp (GLv (Fin n) x.v)} {τ : Rp (GLv (Fin m) x.v)}

theorem facts : DefiniteUnitaryGroup.LF := ⟨LocalCoefficients.Det.locP LocalLanglandsCorrespondence.Top.localLanglands_supercuspidal, recX LocalCoefficients.wlf (LocalCoefficients.Det.locP LocalLanglandsCorrespondence.Top.localLanglands_supercuspidal), weil⟩

theorem character (g : ρ.Good) {a t} (e : rec' x _ ρ = {((a, 0), t)}) :
    chP x (recTateNormalised x ρ) = a.1 * nrm x.k x.P (t + (1 - n) / 2) := funext fun w => by
  rw [recTateNormalised, facts.parameterCharacter_rec_twist g, parameterCharacter_eq_invariant weil, DefiniteUnitaryGroup.Z1 e, nrm_add weil]; simp [mul_assoc]

theorem single (h : SC ρ) : ∃ a t, rec' x _ ρ = {((a, 0), t)} := ((facts.isRec x).sc _ ρ ⟨⟨0, h.1⟩⟩ h.2.1).1 h.2.2

theorem epsilon (h : SC ρ) (h' : SC τ) {ψ P Pd ε} (g : GoodPsi x ψ) (l : AutomorphicRepresentationsGL.HasPairLAndEpsilonFactors ρ τ ψ P Pd ε) (s : ℂ) :
    E.Ch x (chP x (recTateNormalised x ρ) * chP x (recTateNormalised x τ)) ∧
    ε s = deligneEpsilon x ψ (sd x ψ) (chP x (recTateNormalised x ρ) * chP x (recTateNormalised x τ) * nrm x.k x.P (s - (n - m) / 2 + (n - 1 : ℤ))) := by
  obtain ⟨a, t, e⟩ := single h
  obtain ⟨b, u, e'⟩ := single h'
  rw [character h.2.1 e, character h'.2.1 e']
  refine ⟨((E.ch_of_irreducible a).tw _).mul ((E.ch_of_irreducible b).tw _), ?_⟩
  have k := (E.eps0_multiset_sum ClassFieldsTheory.deligne41 g (psi'.sd x ψ g).1 (boundedConstituents x.k x.P (a.1 * b.1))
    (θ := fun c => c.1 * nrm x.k x.P (s + (t + u))) fun c => (E.ch_of_irreducible c).tw _).2
  rw [Multiset.sum_map_mul_right, (isSmoothCharacterBounded_mul x a b).choose_spec.sum_boundedConstituents] at k
  rw [((facts.isRec x).pair _ _ ρ τ ψ P Pd ε h.1 h'.1 h.2.1 h'.2.1 g (LocalHarmonicAnalysis.Ja.sc_gen g.1 g.2 h) (LocalHarmonicAnalysis.Ja.sc_gen g.1 g.2 h') l s).2.2,
    e, e', mul_mul_mul_comm, mul_assoc, ← nrm_add weil, ← nrm_add weil]
  refine Eq.trans ?_ (k.symm.trans (by congr 3; push_cast; ring))
  simp [epsPsi, tenP, locOf, indecomposableEpsilon, seg]

theorem irred_map {H : Type} [Group H] (γ : ℂ ≃+* ℂ) {σ : H →* Mat n ℂ} (i : Irred σ) :
    Irred (γ.toRingHom.mapMatrix.toMonoidHom.comp σ) := ⟨i.1, fun V hV => by
  let F : (Fin n → ℂ) →ₛₗ[γ.toRingHom] Fin n → ℂ :=
    ⟨⟨fun v j => γ (v j), fun _ _ => funext fun _ => map_add ..⟩, fun _ _ => funext fun _ => map_mul ..⟩
  have s : Function.Surjective F := fun v => ⟨fun j => γ.symm (v j), funext fun _ => γ.apply_symm_apply _⟩
  refine (i.2 (V.comap F) fun g v hv => ?_).imp (fun e => eq_bot_iff.2 (s.forall.2 fun v hv => ?_))
    fun e => eq_top_iff.2 (s.forall.2 fun v _ => e.ge trivial)
  · exact (congrArg (· ∈ V) (funext (γ.toRingHom.map_mulVec (σ g) v))).mpr (hV g _ hv)
  · rw [show v = 0 from e.le hv, map_zero]; exact zero_mem _⟩

theorem exists_conjugate (γ : ℂ ≃+* ℂ) (h : SC ρ) :
    ∃ π : Rp (GLv (Fin n) x.v), SC π ∧ chP x (recTateNormalised x π) = γ ∘ chP x (recTateNormalised x ρ) := by
  obtain ⟨a, t, e⟩ := single h
  obtain ⟨d, σ, s, i, -, k⟩ := a.2
  rw [character h.2.1 e, k, ← character_twist_weilNormHom weil]
  have d1 := (facts.isRec x).dim _ ρ h.2.1
  have s1 := s.tw weil (t + (1 - n) / 2)
  have k1 : ch (γ.toRingHom.mapMatrix.toMonoidHom.comp (twR (weilNormHom weil x (t + (1 - n) / 2)) σ)) =
      γ ∘ ch (twR (weilNormHom weil x (t + (1 - n) / 2)) σ) := funext fun w => by
    by_cases hw : w ∈ x.W
    · simp [ch, subgroupExtendByZero_of_mem₂ _ hw, Matrix.trace]
    · simp [ch, subgroupExtendByZero_of_not_mem _ hw]
  obtain ⟨c, hc⟩ := irr_form' weil (Smooth.tw weil (s1.imp fun _ s => ⟨s.1, fun g p q => by simp [s.2 g p q]⟩) (-((1 - n) / 2)))
    ((irred_map γ (i.tw (weilNormHom weil x (t + (1 - n) / 2)))).tw _)
  rw [character_twist_weilNormHom, k1] at hc
  obtain ⟨π, g, e'⟩ := (facts.isRec x).surj (Fin n) {((c.1, 0), c.2)} (by
    have p := congrFun hc 1
    have q := dim_val x (a, 0)
    have r := dim_val x (c.1, 0)
    rw [character_twist_weilNormHom, ← k] at p
    rw [← d1, e]
    simp [nrm, deg_one weil] at p q r
    rw [← q, ← r, map_natCast] at p
    simpa [parameterDim] using p.symm)
  refine ⟨π, ⟨h.1, g, ((facts.isRec x).sc _ π ⟨⟨0, h.1⟩⟩ g).2 ⟨_, _, e'⟩⟩, ?_⟩
  rw [character g e', nrm_add weil, ← mul_assoc, ← hc, mul_assoc, ← nrm_add weil]; simp

theorem rank_one {ρ : Rp (GLv (Fin 1) x.v)} (g : ρ.Good) : ∃ χ : x.Kˣ →* ℂˣ, chP x (recTateNormalised x ρ) = chQ x χ ∧
    ∀ a y, ρ.π (GeneralLinearGroup.scalar _ a) y = (χ a : ℂ) • y := by
  obtain ⟨χ, c, e⟩ := Ld.exists_iso_character_twist_of_gl_one g
  refine ⟨χ, funext fun w => ?_, fun a y => ?_⟩
  · rw [recTateNormalised, facts.parameterCharacter_rec_twist g, facts.iso g (Lc.RIso.symm e), (facts.isRec x).gl1 χ c, parameterCharacter_eq_invariant weil, parameterOfQuasicharacter,
      invariant_parameterOfCharacter weil x (isWeilCharacter_iff.1 ((LocalCoefficients.wlf.rc.ch1 x _).2 ⟨χ, c, rfl⟩))]
    simp
  · obtain ⟨e, he⟩ := e
    obtain ⟨y, rfl⟩ := e.surjective y
    rw [← he, ← map_smul]
    exact congrArg (fun u => e ((χ u : ℂ) • y)) (Units.ext (by simp [GeneralLinearGroup.scalar]))

theorem sc_conjugate {γ} (h : SC ρ) (c : IsAutC γ ρ ρ') : SC ρ' := ⟨h.1, DefiniteUnitaryGroup.good_aut c h.2.1, DefiniteUnitaryGroup.supercuspidal_of_isConjugateRep c h.2.2⟩

theorem supercuspidal (h1 : St_psi) (h2 : St_epsilon) (h3 : St_pairs) (γ : ℂ ≃+* ℂ) (n : ℕ) :
    ∀ ρ ρ' : Rp (GLv (Fin n) x.v), SC ρ → IsAutC γ ρ ρ' → chP x (recTateNormalised x ρ') = γ ∘ chP x (recTateNormalised x ρ) := by
  induction n using Nat.strong_induction_on with | h n ih =>
  intro ρ ρ' h c
  have h' := sc_conjugate h c
  rcases (Nat.succ_le_of_lt h.1).eq_or_lt with rfl | hn
  · obtain ⟨χ, e, a⟩ := rank_one h.2.1
    obtain ⟨χ', e', a'⟩ := rank_one h'.2.1
    obtain ⟨f, f1, f2⟩ := c
    obtain ⟨y, y0⟩ := @exists_ne _ h.2.1.2.1 0
    have k u : (χ' u : ℂ) = γ (χ u) := smul_left_injective ℂ (f.map_ne_zero_iff.2 y0) (by
      simp only [← a', ← f2, a, f1])
    rw [e, e']
    funext w
    by_cases hw : w ∈ x.W
    · simp [chQ, subgroupExtendByZero_of_mem₂ _ hw, k]
    · simp [chQ, subgroupExtendByZero_of_not_mem _ hw]
  obtain ⟨π, p, e⟩ := exists_conjugate γ h
  obtain ⟨ψ, ψ', g, g', j, v, m1, m2, m3⟩ := h1 x γ
  rw [← e, recTateNormalised, recTateNormalised, facts.iso (facts.good h'.2.1 _) (DefiniteUnitaryGroup.tw_iso (LocalHarmonicAnalysis.henniartLocalConverseTheorem_of_gamma_multiplicativity LocalHarmonicAnalysis.j31 x n ρ' π ψ' hn h' p g'
    fun m τ' l t' P Pd ε P' Pd' ε' a b => funext fun s' => ?_) _)]
  have t := sc_conjugate t' (DefiniteUnitaryGroup.isConjugateRep_conjugate γ.symm τ')
  have c' : IsAutC γ (DefiniteUnitaryGroup.cjR γ.symm τ') τ' := ⟨.refl _, fun _ _ => rfl, fun _ _ => rfl⟩
  obtain ⟨Q, Qd, η, d⟩ := LocalHarmonicAnalysis.rankinSelbergLocalFactors_holds x n m ρ _ ψ h.1 t.1 h.2.1 t.2.1 g (LocalHarmonicAnalysis.Ja.sc_gen g.1 g.2 h) (LocalHarmonicAnalysis.Ja.sc_gen g.1 g.2 t)
  have q := q_ne weil x
  obtain ⟨z, hz, -⟩ := Lc.ex_cpow x (c := γ.symm ((x.q : ℂ) ^ (s' - ((n : ℂ) - m) / 2))) (by simp [q])
  obtain ⟨k1, k2⟩ := epsilon h t g d (z + ((n : ℂ) - m) / 2)
  obtain ⟨_, k1⟩ := k1.tw (z + (n - 1 : ℤ))
  rw [h3 x γ ψ ψ' n m ρ ρ' _ τ' _ _ _ _ _ _ (z + ((n : ℂ) - m) / 2) s' g g' j v l h t c c' d a (by simp [hz]), k2, add_sub_cancel_right,
    ← h2 x γ ψ ψ' _ _ _ g j m1 m2 k1, (epsilon p t' g' b s').2, e, ih m l _ τ' t c', m3]
  congr 1
  funext w
  simp only [Function.comp, Pi.mul_apply, map_mul, nrm, Complex.cpow_int_mul, Complex.cpow_add _ _ q, Complex.cpow_intCast, hz,
    map_zpow₀, map_natCast, γ.apply_symm_apply]
end HenniartUniqueness

theorem henniart : St_psi → St_epsilon → St_pairs → DefiniteUnitaryGroup.HenniartGaloisEquivariance := by
  rintro h1 h2 h3 x n γ π _ _ π' hn g s c rfl rfl
  exact congrFun (HenniartUniqueness.supercuspidal h1 h2 h3 γ n π π' ⟨hn, g, s⟩ c)

end LocalLanglandsTheory.ConjugatesUnderAutComplex
