import Gln.Reciprocity.FontaineMazur.Automorphy.CMFields.FinitePlaces.Separation
import Gln.Reciprocity.FontaineMazur.Automorphy.CMFields.FinitePlaces.Pure
import Gln.Reciprocity.FontaineMazur.WeightMonodromy

open NumberField Filter Topology
open scoped Pointwise

namespace FontaineMazurTheory.Automorphy.CMFields

open Character Character.Euler Traces.Galois Completion Parameters Local.Parameters

variable {F : CharactersWithLocalConditions.Fld} [NumberField F] {ℓ w : ℕ} [Fact ℓ.Prime] {σ : PadicAlgCl ℓ ≃+* ℂ} {τ : CharactersWithLocalConditions.G → PadicAlgCl ℓ} {π : AutomorphicRepresentationsGL.UC F} {r : ℕ}

theorem eventually_traceOn_eq (P : Parameter chosen) (p : Nat.Primes) : ∀ᶠ k in atTop, P.traceOn p k = P.trace p := by
  filter_upwards [(P.finite p).finite_toSet.eventually_all.2 fun a _ => eventually_ge_atTop (a.power + 1)] with k le
  exact funext₂ fun j φ => congrArg Multiset.sum (Multiset.map_congr rfl fun a mem => by simp only [Block.traceOn, min_self, min_eq_right (le a mem)])

theorem trace_eq_of_belongs [Inputs.EllipticCurves] {σ : PadicAlgCl ℓ →+* ℂ} {𝒮 : Set (Parameter chosen)} (h : IsComplete σ 𝒮) {bad P j} {p : Nat.Primes}
    (ar : IsArithmetic bad ⊤ w τ) (belongs : Belongs σ 𝒮 w τ P) (ne : (p : ℕ) ≠ ℓ) (pos : 0 < j) {φ} (deg : HasDegree j φ) :
    P.trace p j φ = σ (τ φ.val) / (√(p : ℕ) : ℝ) ^ (j * w) := by
  let A (τ : CharactersWithLocalConditions.G → PadicAlgCl ℓ) := ∃ Q, Belongs σ 𝒮 w τ Q ∧ Q.trace p j φ = σ (τ φ.val) / (√(p : ℕ) : ℝ) ^ (j * w)
  suffices A τ from this.elim fun Q k => (h.trace_eq belongs k.1 deg).trans k.2
  obtain ⟨m, χ, parts, sum⟩ := ar.isTrace.exists_eq_sum
  rw [sum]
  refine Finset.sum_induction _ A (fun _ _ ⟨_, a, e⟩ ⟨_, b, e'⟩ => ⟨_, WeilDeligne.belongs_add a b, by simp [e, e', add_div]⟩)
    ⟨0, ⟨zero_mem _, .of_forall fun _ _ _ _ => by simp⟩, by simp⟩ fun i _ => ?_
  have ar := ar.of_isSummand (parts i).2
  obtain ⟨r, ρ, irr, eq⟩ := exists_isIrreducibleArithmetic ar (parts i).1
  rw [← eq] at ar ⊢
  obtain ⟨Q, b⟩ := h.exists_belongs ar
  obtain ⟨W, -, monodromy, kernel⟩ := WeilDeligne.exists_of_continuous (chosen p) ne ((Units.coeHom _).comp ρ) (Units.continuous_val.comp irr.continuous)
  obtain ⟨n, zero⟩ := (monodromy j φ pos deg).isNilpotent
  obtain ⟨k, whole, le⟩ := ((eventually_traceOn_eq Q p).and (eventually_ge_atTop n)).exists
  obtain ⟨keeps, e⟩ := (h.matchesAt irr.continuous ar b ne).trace_eq k j φ pos deg
  refine ⟨Q, b, ?_⟩
  have all (y) : y ∈ monodromyKernel ρ (chosen p) k := Submodule.subset_span ((kernel k y).2 (by simp [pow_eq_zero_of_le le zero]))
  rw [← whole, e, LinearMap.trace_restrict_eq_of_forall_mem _ _ fun _ => all _, WeilDeligneTheory.P.L_trace]

section

variable (ρ : Gal(CharactersWithLocalConditions.Qb/F) →* GL (Fin r) (PadicAlgCl ℓ))

private theorem matrixOf_apply (g : Gal(CharactersWithLocalConditions.Qb/F)) : matrixOf ρ (inclusion CharactersWithLocalConditions.Qb F g) = (ρ g).val :=
  (AlgEquiv.restrictScalars_injective ℚ).extend_apply _ _ g

variable {ρ} {v : Place F}

private theorem natCast_mem (v : Place F) (n : ℕ) : (n : CharactersWithLocalConditions.Zb) ∈ (WeilDeligneTheory.ptV F v).P ↔ v.residueChar ∣ n := by
  rw [← Completion.natCast_mem_iff, ← map_natCast (algebraMap (𝓞 F) CharactersWithLocalConditions.Zb)]
  exact SetLike.ext_iff.1 (WeilDeligneTheory.ptV F v).ov (n : 𝓞 F)

theorem exists_isWeilDeligne_of_ne_residueChar (cont : Continuous ρ) (ne : v.residueChar ≠ ℓ) : ∃ V, WeilDeligneTheory.IsAttachedWeilDeligne F (WeilDeligneTheory.ptV F v).P (matrixOf ρ) V := by
  have := (WeilDeligneTheory.ptV F v).max
  refine WeilDeligneTheory.exists_isAttachedWeilDeligne (by rwa [natCast_mem, Nat.prime_dvd_prime_iff_eq v.residueChar_prime Fact.out]) (fun a ha b hb => ?_)
    ((matrixOf_apply ρ 1).trans (by simp)) fun a ha => ?_
  all_goals obtain ⟨a, rfl⟩ := (galois_eq F).ge ha.2
  · obtain ⟨b, rfl⟩ := (galois_eq F).ge hb.2
    rw [← map_mul, matrixOf_apply, matrixOf_apply, matrixOf_apply, map_mul, Units.val_mul]
  · exact ((isOpenEmbedding_inclusion CharactersWithLocalConditions.Qb F).continuousAt_iff.1
      ((Units.continuous_val.comp cont).congr fun g => (matrixOf_apply ρ g).symm).continuousAt).continuousWithinAt

open Local.Monodromy Matrix in
private theorem exists_weight_le {bad V} (ar : IsArithmetic bad (galois F) w (extendedTrace ρ)) (ne : v.residueChar ≠ ℓ)
    (h : WeilDeligneTheory.IsAttachedWeilDeligne F (WeilDeligneTheory.ptV F v).P (matrixOf ρ) V) : ∃ g : WeilDeligneTheory.WW F (WeilDeligneTheory.ptV F v).P, WeilDeligneTheory.deg F (WeilDeligneTheory.ptV F v).P g < 0 ∧
      ∀ (k : ℕ) (α : PadicAlgCl ℓ) y, y ≠ 0 → V.ρ g *ᵥ y = α • y → V.N ^ (k + 1) *ᵥ y = 0 →
        ‖σ α‖ ^ 2 ≤ ((GaloisComparison.qq F (WeilDeligneTheory.ptV F v).P : ℝ) ^ (-WeilDeligneTheory.deg F (WeilDeligneTheory.ptV F v).P g)) ^ (w + k) := by
  obtain ⟨t, N, finite, near, -⟩ := (WeilDeligneTheory.IsAttachedWeilDeligne.awd (x := WeilDeligneTheory.ptV F v) h).t
  obtain ⟨Φ, t, frob, ⟨add, -⟩, eq⟩ := h
  obtain ⟨a, ha⟩ := (galois_eq F).ge frob.1
  let g : WeilDeligneTheory.WW F (WeilDeligneTheory.ptV F v).P := ⟨Φ⁻¹, Subgroup.subset_closure frob⟩
  have one : WeilDeligneTheory.deg F (WeilDeligneTheory.ptV F v).P g = 1 := (WeilDeligneTheory.weil.ker (WeilDeligneTheory.ptV F v) _ g.2).2.2 frob
  have neg : WeilDeligneTheory.deg F (WeilDeligneTheory.ptV F v).P (g⁻¹ : WeilDeligneTheory.WW ..) = -1 := WeilDeligneTheory.P.deg_F (x := WeilDeligneTheory.ptV F v) (F := g⁻¹) frob
  have size : GaloisComparison.qq F (WeilDeligneTheory.ptV F v).P = v.residueChar ^ residueDegree v := (WeilDeligneTheory.weil.phi (WeilDeligneTheory.ptV F v)).2.2.2.trans (pow_residueDegree v).symm
  have zero : t 1 = 0 := by simpa using add 1 (one_mem _) 1 (one_mem _)
  have same (m : ℤ) : (ρ (a ^ m)).val = V.ρ (g ^ m) := by
    rw [← matrixOf_apply, map_zpow, ha]
    exact (eq (-m) 1 (one_mem _) (g ^ m) (by simp [g])).trans (by simp [zero])
  have same₁ := same 1; have same₂ := same (-1)
  simp only [_root_.zpow_neg, zpow_one] at same₁ same₂
  have embedding := isOpenEmbedding_inclusion CharactersWithLocalConditions.Qb F
  have setting : Setting ℓ v.residueChar (WeilDeligneTheory.ptV F v).P := ⟨Local.eigenvalueBound _ ℓ, v.residueChar_prime, ne, (WeilDeligneTheory.ptV F v).max, (natCast_mem v _).2 dvd_rfl⟩
  refine ⟨g⁻¹, by omega, fun k α y ne eigen zero => (setting.upper (σ := a) (ρ := (Units.coeHom _).comp ρ) embedding (residueDegree_pos v).ne'
    (by rw [ha, ← size]; exact frob.2) ⟨_, _, ar, extendedTrace_inclusion ρ⟩ ⟨V.nil, ?_, ?_⟩ ne (by rwa [← same₂] at eigen) zero σ.toRingHom).trans_eq ?_⟩
  · filter_upwards [(N.fixingSubgroup_isOpen.preimage embedding.continuous).mem_nhds (x := 1) N.fixingSubgroup.one_mem] with ι small inertia
    exact ⟨_, (matrixOf_apply ρ ι).symm.trans (near _ ⟨inertia, (galois_eq F).le ⟨ι, rfl⟩⟩ small)⟩
  · change (ρ a).val * _ * (ρ a⁻¹).val = _
    rw [same₁, same₂, V.rel, one, size, zpow_one, smul_mul_assoc, mul_assoc, ← map_mul, mul_inv_cancel, map_one, mul_one]
  · rw [neg, size, neg_neg, zpow_one, ← zpow_natCast _ (w + k)]
    congr 1; omega

end

variable [Borrowed] [Inputs.EllipticCurves] [Correspondence] [Modularity] {v : Place F}

theorem IsAttached.parameterTrace_eq_away_from_ell_of_cm (h : IsAttached σ.toRingHom w τ π) (hF : IsTotallyReal F ∨ IsCMField F) (ne : v.residueChar ≠ ℓ) {g : CharactersWithLocalConditions.G}
    (mem : g ∈ (WeilDeligneTheory.ptV F v).W) (neg : WeilDeligneTheory.deg F (WeilDeligneTheory.ptV F v).P g < 0) :
    WeilDeligneTheory.chP _ ((TotallyRealAndCMFunctoriality.cuspidalLocalParameters π).fin v) g = σ (τ g) * WeilDeligneTheory.nrm F (WeilDeligneTheory.ptV F v).P (w / 2) g := by
  obtain ⟨bad, ar⟩ := h.choose_spec.1.1
  obtain ⟨x, carries⟩ := exists_carries_place v
  obtain ⟨j, φ, pos, deg, rfl, -, norm⟩ := carries.exists_degree mem neg
  obtain ⟨k, out⟩ := QuotientGroup.mk_out_eq_mul (galois F) x
  rw [norm, h.parameterTrace_eq_of_twists_cm hF (t := fun y φ => τ (y.out⁻¹ * φ.val * y.out)) (fun y => (ar.continuous.comp (by fun_prop)).continuousOn)
    (fun χ _ ⟨_, ar⟩ P belongs φ deg => trace_eq_of_belongs (isComplete _) ar.induce belongs ne pos deg) carries deg
    ((galois_eq F).ge ((WeilDeligneTheory.weil.le _).2 mem).2), out, ← ar.isTrace.conj _ k.2 (x⁻¹ * φ * x)]
  simp only [mul_inv_rev, mul_assoc, div_eq_mul_inv]

theorem IsAttached.matchesAway [Transfers] {ρ : Gal(CharactersWithLocalConditions.Qb/F) →* GL (Fin r) (PadicAlgCl ℓ)} (h : IsAttached σ.toRingHom w (extendedTrace ρ) π)
    (hF : IsTotallyReal F ∨ IsCMField F) (cont : Continuous ρ) (ne : v.residueChar ≠ ℓ) : MatchesAway σ.toRingHom ρ w ((TotallyRealAndCMFunctoriality.cuspidalLocalParameters π).fin v) := by
  obtain ⟨bad, ar⟩ := h.choose_spec.1.1
  refine ⟨exists_isWeilDeligne_of_ne_residueChar cont ne, fun V hV => isParameterOf_of_bound σ V ((h.tempered hF).1 v) w (fun g neg => ?_) (exists_weight_le ar ne hV)⟩
  obtain ⟨c, eq⟩ := hV.awd.w g
  obtain ⟨a, ha⟩ := (galois_eq F).ge ((WeilDeligneTheory.weil.le _).2 g.2).2
  have trace : extendedTrace ρ g.val = (matrixOf ρ g.val).trace := by rw [← ha, matrixOf_apply, extendedTrace_inclusion]
  rw [h.parameterTrace_eq_away_from_ell_of_cm hF ne g.2 neg, trace, eq, WeilDeligneTheory.trace_exp (V.rel g) (fun e => ?_) V.nil]
  · rfl
  exact (zpow_lt_one_of_neg₀ (a := ((WeilDeligneTheory.ptV F v).q : ℚ)) (mod_cast (WeilDeligneTheory.weil.phi _).2.2.1) neg).ne
    (Rat.cast_injective (α := PadicAlgCl ℓ) (by simpa using e))

end FontaineMazurTheory.Automorphy.CMFields
