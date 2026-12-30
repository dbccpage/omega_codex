import Gln.Results.Clauses.GaloisRepresentations.PureRepresentations.Steps
import Gln.Reciprocity.AllWeights.PadicHodgeTheory.LocalGlobalCompatibility.FormParameters
import Gln.Reciprocity.AllWeights.PadicHodgeTheory.LocalGlobalCompatibility.UnramifiedAwayFromEll

set_option autoImplicit false

set_option backward.isDefEq.respectTransparency false

open NumberField IsDedekindDomain Matrix Filter FontaineMazurTheory.Automorphy.CMFields SymmetricPowerDeduction.Loc

namespace MainClauses.ArithmeticGeometry.PureGeometricRepresentations

variable {F : CharactersWithLocalConditions.Fld} [NumberField F] {ℓ r : ℕ} [Fact ℓ.Prime] {σ : PadicAlgCl ℓ ≃+* ℂ} {R : Rep F ℓ r} {A : AutomorphicTensorProduct.Isob F} {wt : AutomorphicTensorProduct.CF F → ℤ}
  {π : AutomorphicTensorProduct.CF F} {v : HeightOneSpectrum (𝓞 F)}

theorem exponent_eq (S : AutomorphicRepresentationsGL.SupercuspidalCorrespondenceExists) (h : IsExact σ R A wt) (mem : π ∈ A) (v : HeightOneSpectrum (𝓞 F)) :
    ∀ a ∈ AutomorphicRepresentationsGL.Cusp.par (WeilDeligneTheory.ptV F v) π.f, a.2 = -(wt π : ℝ) / 2 := fun a ha => by
  obtain ⟨π₀, u, eq, tempered⟩ := h.tempered π mem
  obtain rfl : π₀ = π.f.twAbs (((wt π : ℝ) / 2 : ℝ) : ℂ) := Subtype.ext (by rw [AutomorphicRepresentationsGL.Cusp.twAbs_val, eq]; push_cast; rfl)
  have zero : a.2 + (wt π : ℝ) / 2 = 0 := tempered.1 v (a.1, a.2 + (wt π : ℝ) / 2)
    (Multiset.mem_of_le (ReciprocityAllWeights.LocalGlobalCompatibility.par_twAbs S u.1 _ v).ge (Multiset.mem_map_of_mem _ ha))
  linarith

theorem hecke_of_unr (S : AutomorphicRepresentationsGL.SupercuspidalCorrespondenceExists) (u : Unr (AutomorphicRepresentationsGL.Cusp.par (WeilDeligneTheory.ptV F v) π.f)) :
    ∃ α, AutomorphicRepresentationsGL.HeckeM (π.f.loc v) α ∧ AutomorphicTensorProduct.sat (π.f.loc v) = AutomorphicRepresentationsGL.ms α ∧ sat (AutomorphicRepresentationsGL.Cusp.par (WeilDeligneTheory.ptV F v) π.f) = AutomorphicRepresentationsGL.ms α := by
  obtain ⟨β, hβ⟩ := ReciprocityAllWeights.LocalGlobalCompatibility.exists_heckeM ((LocalCoefficients.Det.parOps S π.rk (WeilDeligneTheory.ptV F v) π.f).2.2.2.2.2.1.2 u)
  obtain ⟨α, hα, e⟩ := Classical.epsilon_spec (p := fun t => ∃ α, AutomorphicRepresentationsGL.HeckeM (π.f.loc v) α ∧ t = AutomorphicRepresentationsGL.ms α) ⟨_, β, hβ, rfl⟩
  exact ⟨α, hα, e, (AutomorphicRepresentationsGL.Lt.hecke_sat LocalCoefficients.wlf (LocalCoefficients.Det.locP S) (x := WeilDeligneTheory.ptV F v) (LocalCoefficients.locF_holds _ _ π.f v).1.1 hα).2⟩

theorem norm_of_mem_sat {x : WeilDeligneTheory.Pt} {φ : WeilDeligneTheory.Par x} (h : Unr φ) {s : ℝ} (exponent : ∀ a ∈ φ, a.2 = s) : ∀ z ∈ sat φ, ‖z‖ = (x.q : ℝ) ^ (-s) := by
  refine Multiset.forall_mem_map_iff.2 fun a ha => ?_
  have one : ‖a.1.1.1 (WeilDeligneTheory.Phi x.k x.P)‖ = 1 := ((LocalCoefficients.wlf.laws x).unr_dim a.1 (h a ha)).2
  change ‖a.1.1.1 (WeilDeligneTheory.Phi x.k x.P) * (((x.q : ℕ) : ℝ) : ℂ) ^ (-((a.2 : ℝ) : ℂ))‖ = _
  rw [norm_mul, one, one_mul, Complex.norm_cpow_eq_rpow_re_of_pos (AutomorphicRepresentationsGL.GaloisRepresentationBasics.q_pos x), exponent a ha, Complex.neg_re, Complex.ofReal_re]

theorem at_unramified (S : AutomorphicRepresentationsGL.SupercuspidalCorrespondenceExists) (h : IsExact σ R A wt) (away : (ℓ : 𝓞 F) ∉ v.asIdeal)
    (unr : ∀ g ∈ (WeilDeligneTheory.ptV F v).P.inertia Gal(CharactersWithLocalConditions.Qb/F), R g = 1) : (∀ π ∈ A, Unr (AutomorphicRepresentationsGL.Cusp.par (WeilDeligneTheory.ptV F v) π.f)) ∧
    ∀ 𝔓 : Ideal (𝓞 CharactersWithLocalConditions.Qb), 𝔓.IsMaximal → 𝔓.LiesOver v.asIdeal → ∀ g : Gal(CharactersWithLocalConditions.Qb/F),
      (∀ x : 𝓞 CharactersWithLocalConditions.Qb, g • x - x ^ Ideal.absNorm v.asIdeal ∈ 𝔓) → ((R g⁻¹).val.charpoly.map σ.toRingHom).roots = AutomorphicTensorProduct.satI A v := by
  obtain ⟨⟨V, hV⟩, par⟩ := h.finite v
  replace par := par V hV
  obtain ⟨-, hV⟩ | ⟨k, -⟩ := hV
  swap
  · exact absurd k away
  have u₀ := (ReciprocityAllWeights.LocalGlobalCompatibility.isUnramifiedWeilDeligne_iff away hV (WeilDeligneTheory.ptV F v).max ⟨(WeilDeligneTheory.ptV F v).ov.symm⟩).2 unr
  have u := (ReciprocityAllWeights.LocalGlobalCompatibility.isUnramifiedWeilDeligne_map (σ := σ)).2 u₀
  obtain ⟨all, poly⟩ := AutomorphicRepresentationsGL.GaloisRepresentationBasics.unr_of _ u.1 u.2
  rw [par] at all poly
  have each (π) (mem : π ∈ A) : Unr (AutomorphicRepresentationsGL.Cusp.par (WeilDeligneTheory.ptV F v) π.f) := fun a ha => all a (Multiset.mem_bind.2 ⟨π, mem, ha⟩)
  refine ⟨each, fun 𝔓 max lies g frob => ?_⟩
  obtain ⟨Φ, deg, eq⟩ := ReciprocityAllWeights.LocalGlobalCompatibility.exists_charpoly_eq hV u₀ max lies frob
  have same := AutomorphicRepresentationsGL.GaloisRepresentationBasics.rho_eq (x := WeilDeligneTheory.ptV F v) (V.map σ.toRingHom).ρ u.2 Φ
  rw [show WeilDeligneTheory.deg (WeilDeligneTheory.ptV F v).k (WeilDeligneTheory.ptV F v).P Φ = -1 from deg, neg_neg, zpow_one] at same
  have sum : sat (l := WeilDeligneTheory.locOf (WeilDeligneTheory.ptV F v)) (LocalLanglandsTheory.finiteParameter (WeilDeligneTheory.ptV F v) A) = AutomorphicTensorProduct.satI A v :=
    (Multiset.map_bind ..).trans (Multiset.bind_congr fun π mem => by
      obtain ⟨α, -, a, b⟩ := hecke_of_unr S (each π mem)
      exact b.trans a.symm)
  have key : ((V.ρ Φ).map σ.toRingHom).charpoly = AutomorphicRepresentationsGL.GaloisRepresentationBasics.pol (AutomorphicTensorProduct.satI A v) :=
    (congrArg Matrix.charpoly same).trans (poly.trans (congrArg AutomorphicRepresentationsGL.GaloisRepresentationBasics.pol sum))
  rw [eq, ← Matrix.charpoly_map, key]
  exact Polynomial.roots_multiset_prod_X_sub_C _

theorem st_members : St_members := fun geo S F _ i ℓ _ σ r R A wt g h => by
  have away : ∀ᶠ v : HeightOneSpectrum (𝓞 F) in cofinite, (ℓ : 𝓞 F) ∉ v.asIdeal := by
    have ne : Ideal.span {(ℓ : 𝓞 F)} ≠ 0 := mt Ideal.span_singleton_eq_bot.1 (Nat.cast_ne_zero.2 (Fact.out : ℓ.Prime).ne_zero)
    exact (Ideal.finite_factors ne).subset fun v hv => Ideal.dvd_span_singleton.2 (not_not.1 hv)
  have unr : ∀ᶠ v : HeightOneSpectrum (𝓞 F) in cofinite, ∀ g ∈ (WeilDeligneTheory.ptV F v).P.inertia Gal(CharactersWithLocalConditions.Qb/F), R g = 1 := by
    refine (((geo F i ℓ r R).1.1 g).2.1.preimage (f := HeightOneSpectrum.asIdeal) fun _ _ _ _ => HeightOneSpectrum.ext).subset fun v hv => ?_
    refine ⟨_, (WeilDeligneTheory.ptV F v).max, ⟨(WeilDeligneTheory.ptV F v).ov.symm⟩, ?_⟩
    by_contra k
    exact hv fun g hg => not_not.1 fun ne => k ⟨g, hg, ne⟩
  have good := (away.and unr).mono fun v k => at_unramified S h k.1 k.2
  refine ⟨good.mono fun v k => ⟨fun π mem => (hecke_of_unr S (k.1 π mem)).imp fun _ a => a.1, fun 𝔓 max lies s frob => ?_⟩,
    fun w pure π mem => ?_, fun w all v a ha => ?_⟩
  · let f : 𝓞 CharactersWithLocalConditions.Qb ≃ₐ[𝓞 F] 𝓞 (AlgebraicClosure F) := RingOfIntegers.mapAlgEquiv i
    have smul (x : 𝓞 CharactersWithLocalConditions.Qb) : f (i.autCongr.symm s • x) = s • f x := RingOfIntegers.ext (i.apply_symm_apply (s (i x)))
    have := k.2 (𝔓.comap f) inferInstance inferInstance (i.autCongr.symm s) fun x =>
      Ideal.mem_comap.2 (by rw [map_sub, map_pow, smul]; exact frob (f x))
    rw [← map_inv] at this
    exact this
  · obtain ⟨v, pure, each, roots⟩ := (pure.and_eventually good).exists
    have max := (WeilDeligneTheory.ptV F v).max
    have lies : (WeilDeligneTheory.ptV F v).P.LiesOver v.asIdeal := ⟨(WeilDeligneTheory.ptV F v).ov.symm⟩
    have q : (WeilDeligneTheory.ptV F v).q = Ideal.absNorm v.asIdeal := (WeilDeligneTheory.weil.phi (WeilDeligneTheory.ptV F v)).2.2.2
    have one : (1 : ℝ) < Ideal.absNorm v.asIdeal := Nat.one_lt_cast.2 ((WeilDeligneTheory.one_lt_residueCard₁₃ F (WeilDeligneTheory.ptV F v).P).trans_eq q)
    obtain ⟨φ, fix, frob⟩ := WeilDeligneTheory.ex_frob F (WeilDeligneTheory.ptV F v).P
    obtain ⟨s, rfl⟩ := ReciprocityAllWeights.LocalGlobalCompatibility.exists_restrict fix
    replace frob (x : 𝓞 CharactersWithLocalConditions.Qb) : s • x - x ^ Ideal.absNorm v.asIdeal ∈ (WeilDeligneTheory.ptV F v).P := q ▸ frob x
    obtain ⟨α, -, a, b⟩ := hecke_of_unr S (each π mem)
    have z : α ⟨0, π.2⟩ ∈ AutomorphicRepresentationsGL.ms α := Multiset.mem_map_of_mem α (Finset.mem_univ_val _)
    have norm := norm_of_mem_sat (each π mem) (exponent_eq S h mem v) _ (Multiset.mem_of_le b.ge z)
    have root := Polynomial.isRoot_of_mem_roots
      (Multiset.mem_of_le (roots _ max lies s frob).ge (Multiset.mem_bind.2 ⟨π, mem, Multiset.mem_of_le a.ge z⟩))
    rw [← σ.apply_symm_apply (α _)] at root norm
    have := pure _ max lies s frob _ (root.of_map (f := σ.toRingHom) σ.injective)
    rw [norm, q, ← Real.rpow_natCast, ← Real.rpow_mul (by positivity), show -(-(wt π : ℝ) / 2) * (2 : ℕ) = wt π by push_cast; ring,
      Real.rpow_intCast] at this
    exact zpow_right_injective₀ (by positivity) one.ne' this
  · obtain ⟨π, mem, ha⟩ := Multiset.mem_bind.1 ha
    rw [← all π mem]
    exact exponent_eq S h mem v a ha

end MainClauses.ArithmeticGeometry.PureGeometricRepresentations
