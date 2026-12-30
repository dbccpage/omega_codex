import Gln.Results.Clauses.AutomorphicForms.MaassForms.Statement
import Gln.Results.Clauses.AutomorphicForms.Newforms.DeligneSerreComparison
import Gln.Results.Clauses.AutomorphicForms.CuspFormCorrespondence.FiniteVectors
import Gln.Results.Clauses.AutomorphicForms.CuspFormCorrespondence.BoundedVectors
import Gln.Functoriality.SmallRank.AutomorphicForms.FieldTransport.Completions

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open NumberField Filter Matrix Topology

namespace MainClauses.ArithmeticGeometry.MaassFormsAdelic
open GeneralLinearForms.MainStatements₂ GeneralLinearForms.MainStatements₂.Classical2 MainClauses.ArithmeticGeometry.Dict

variable {K : Type} [Field K] [NumberField K] {n : ℕ}

theorem exists_cusp (O : Foundations K) (pos : 0 < n) {φ : RamanujanSelberg.G K n → ℂ} (c : RamanujanSelberg.IsCuspForm φ) (l : FiniteLevel φ) {β} (s : ∀ᶠ v in cofinite, RamanujanSelberg.Sat v φ (β v)) :
    ∃ a b, φ ∈ CuspidalRep.forms ⟨n, pos, generated φ, a, b⟩ ∧ ∀ ρ : CuspidalRep K, ρ.roots =ᶠ[cofinite] β ↔ ρ = ⟨n, pos, generated φ, a, b⟩ := by
  obtain ⟨self, -, gen⟩ := O.eigenforms ⟨n, pos, _, c⟩
  have eig : IsEigen φ := s.mono fun _ h => ⟨_, h⟩
  have r : CuspidalRep.roots ⟨n, pos, _, ⟨_, self⟩, gen eig⟩ =ᶠ[cofinite] β :=
    s.mono fun v h => (((O.invariants ⟨n, pos, _, ⟨_, self⟩, gen eig⟩).satake v _).1 ⟨_, ⟨self, eig, l⟩, h⟩).2
  refine ⟨⟨_, self⟩, gen eig, ⟨self, eig, l⟩, fun ρ => ⟨fun h => Multiset.singleton_inj.1 (O.unique _ _ ?_), fun h => h ▸ r⟩⟩
  filter_upwards [h, r] with v a b
  rw [Isobaric.roots, Isobaric.roots, Multiset.singleton_bind, Multiset.singleton_bind, a, b]

theorem finite_vector {σ : AutomorphicRepresentationsGL.Cusp K (Fin n)} {e : RamanujanSelberg.G K n ≃ₜ* RamanujanSelberg.GK K n} (he : RamanujanSelberg.IsAdelicModelComparison e) {ψ} (m : ψ ∈ σ.fin) :
    FiniteLevel (fun g => ψ (e g)) ∧ ∀ᶠ v in cofinite, RamanujanSelberg.Sat v (fun g => ψ (e g)) (RamanujanSelberg.satR σ v) := by
  have hF := (RamanujanSelberg.isoB K n e he).2.1
  refine ⟨?_, ?_⟩
  · obtain ⟨D⟩ := LocalHarmonicAnalysis.NumberFieldFlath.dat σ
    obtain ⟨U, op, fix⟩ := GT.Bd.lev D LocalHarmonicAnalysis.NumberFieldFlath.tp (φ := ⟨ψ, m.1⟩) m
    have c : Continuous fun y => (e y).2 := continuous_snd.comp e.continuous_toFun
    have nb : ∀ᶠ y in 𝓝 1, (e y).2 ∈ U := (op.preimage c).mem_nhds (by
      show (e 1).2 ∈ U
      rw [map_one]
      exact U.one_mem)
    refine nb.mono fun y hy h g => ?_
    have z (w) (a b) : RamanujanSelberg.evI w ((y.val - 1) a b) = 0 := congrFun (h a b) w
    have one : e y = (1, (e y).2) := Prod.ext (Prod.ext
      (funext fun w => ((he y).1 w).trans (map_eq_one _ fun a b => by rw [RingHom.comp_apply, z, map_zero]))
      (funext fun w => ((he y).2.1 w).trans (map_eq_one _ fun a b => by rw [RingHom.comp_apply, z, map_zero]))) rfl
    show ψ (e (g * y)) = ψ (e g)
    rw [map_mul, one]
    exact fix _ hy _
  · filter_upwards [RamanujanSelberg.FiniteVectorLocalAveraging.ev_fix σ m, (LocalHarmonicAnalysis.flathAll K n σ).unr] with v fix sph
    obtain ⟨-, loc, iff, sat⟩ := RamanujanSelberg.satakeLocalComponentProperties_holds K n σ v
    obtain ⟨α, hα⟩ := iff.1 (sph _ loc)
    rw [sat α hα]
    refine ⟨by simp, fun x hx g => ?_, fun ϖ hϖ i hi g => ?_⟩
    · show ψ (e (g * _)) = ψ (e g)
      rw [map_mul, hF]
      exact congrFun (fix x ((RamanujanSelberg.hkL K n v).1 ▸ hx)) (e g)
    · refine Eq.trans ?_ (RamanujanSelberg.upH RamanujanSelberg.hkL RamanujanSelberg.satakeLocalComponentProperties_holds K n σ v α hα ψ m fix ϖ hϖ i hi (e g))
      simp only [RamanujanSelberg.hecke, map_mul, hF]

open RamanujanSelberg.CompletionIsometryTransport in
theorem exists_vector (O : Foundations ℚ) {N : ℕ} {χ : DirichletCharacter ℂ N} {a : ℕ → ℂ} {φ₀ : RamanujanSelberg.G ℚ 2 → ℂ} (c₀ : RamanujanSelberg.IsCuspForm φ₀)
    (s₀ : ∀ᶠ v in cofinite, RamanujanSelberg.Sat v φ₀ (two (a (nm v)) (χ (nm v)))) (k : CharactersWithLocalConditions.Fld) [NumberField k] (σ : k ≃+* ℚ) :
    ∃ (P : AutomorphicRepresentationsGL.Cusp k (Fin 2)) (i : RamanujanSelberg.G ℚ 2 ≃ₜ* RamanujanSelberg.GK ℚ 2) (c : RamanujanSelberg.GK k 2 ≃ₜ* RamanujanSelberg.GK ℚ 2), RamanujanSelberg.IsAdelicModelComparison i ∧ AutomorphicRepresentationsGL.Along σ c ∧ Newform.HasEigenvalues χ a {AutomorphicTensorProduct.cf P two_pos} ∧
      ∀ φ, RamanujanSelberg.IsCuspForm φ → FiniteLevel φ → (∀ᶠ v in cofinite, RamanujanSelberg.Sat v φ (two (a (nm v)) (χ (nm v)))) → (fun x => φ (i.symm (c x))) ∈ P.1 := by
  obtain ⟨Q, u, link⟩ := RamanujanSelberg.down ℚ ⟨2, two_pos, φ₀, c₀⟩
  obtain ⟨i, hi⟩ := RamanujanSelberg.exists_adelicModelComparison ℚ 2
  obtain ⟨ψ, mem, ne, -⟩ := RamanujanSelberg.upV ℚ 2 Q
  have good := s₀.mono fun v h => (RamanujanSelberg.linkedFormLocalComparison_holds RamanujanSelberg.hkL RamanujanSelberg.satakeLocalComponentProperties_holds ℚ 2 φ₀ Q v link).1 _ h
  let P : AutomorphicRepresentationsGL.Cusp k (Fin 2) := ⟨_, AutomorphicRepresentationsGL.isCusp_map_adelicTransport σ Q.2⟩
  refine ⟨P, i, AutomorphicRepresentationsGL.cjE σ, hi, AutomorphicRepresentationsGL.along_adelicTransportEquiv σ, ⟨fun _ m => Multiset.mem_singleton.1 m ▸ unit_tr σ u rfl, ?_⟩, fun φ c l s => ?_⟩
  · filter_upwards [(AutomorphicRepresentationsGL.plE σ).symm.injective.tendsto_cofinite.eventually good] with w h
    obtain ⟨v, rfl⟩ := (AutomorphicRepresentationsGL.plE σ).surjective w
    rw [Equiv.symm_apply_apply] at h
    have e : nm (AutomorphicRepresentationsGL.plE σ v) = nm v := (Newform.span_eq_and_nm_eq σ (Newform.nm_prime_and_mem_asIdeal (.refl ℚ) v).1
      ((AutomorphicRepresentationsGL.over_placeTransport σ v _).2 (by rw [map_natCast]; exact (Newform.nm_prime_and_mem_asIdeal (.refl ℚ) v).2))).2
    obtain ⟨c, c1, -, c3⟩ := LocalHarmonicAnalysis.locAll.2.2.2 k ℚ σ 2 P Q (AutomorphicRepresentationsGL.plE σ v) v ((AutomorphicRepresentationsGL.isConj_iff σ).2 rfl) (AutomorphicRepresentationsGL.over_placeTransport σ v)
    have tp : AutomorphicRepresentationsGL.Ld.IsNormPreservingLocalIso c := ⟨c1.norm_map_of_map_zero (map_zero _), (AutomorphicRepresentationsGL.Over.residue_card_eq_of_over (AutomorphicRepresentationsGL.over_placeTransport σ v)).symm⟩
    have iso := (LocalHarmonicAnalysis.locAll.1 k 2 P (AutomorphicRepresentationsGL.plE σ v)).2.2.1 _ c3
    obtain ⟨-, -, iff, sat⟩ := RamanujanSelberg.satakeLocalComponentProperties_holds ℚ 2 Q v
    obtain ⟨α, hα⟩ := iff.1 h.1
    refine ⟨fun _ m => Multiset.mem_singleton.1 m ▸ sph_iso iso (sph_pull tp h.1), (Multiset.singleton_bind _ _).trans ?_⟩
    rw [e]
    exact ((RamanujanSelberg.satakeLocalComponentProperties_holds k 2 P _).2.2.2 α (heckeEigenvalues_of_iso iso (heckeEigenvalues_pullback tp hα))).trans ((sat α hα).symm.trans h.2)
  · have cb := RamanujanSelberg.bdd ℚ 2 Q two_pos u ψ mem ne
    obtain ⟨fl, st⟩ := finite_vector hi mem
    obtain ⟨_, _, m, one⟩ := exists_cusp O two_pos c l s
    obtain ⟨_, _, -, other⟩ := exists_cusp O two_pos (RamanujanSelberg.isoD RamanujanSelberg.isoB RamanujanSelberg.sanDom ℚ 2 i ψ hi cb) fl ((st.and good).mono fun v h => h.2.2 ▸ h.1)
    have eq := eq_of_heq (CuspidalRep.mk.inj ((other _).1 ((one _).2 rfl))).2
    refine ⟨fun x => φ (i.symm x), ((mem_generated two_pos hi (O.measure 2 two_pos) u mem.1 cb).1 ?_).1, rfl⟩
    simp only [ContinuousMulEquiv.symm_apply_apply]
    exact eq ▸ m.1

end MainClauses.ArithmeticGeometry.MaassFormsAdelic
