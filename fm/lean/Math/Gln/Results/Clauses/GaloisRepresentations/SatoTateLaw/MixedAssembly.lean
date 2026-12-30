import Gln.Results.Clauses.GaloisRepresentations.SatoTateLaw.ArithmeticSteps

set_option autoImplicit false

noncomputable section

open Matrix Filter NumberField IsDedekindDomain FontaineMazurTheory.SatoTate
open FontaineMazurTheory.Character (IsSummand IsTrace IsIrreducibleTrace)

namespace MainClauses.ArithmeticGeometry.SatoTateMaximalCompact

theorem MixedSatoTate.one_lt {F : Type} [Field F] [NumberField F] (𝔭 : HeightOneSpectrum (𝓞 F)) : (1 : ℝ) < Ideal.absNorm 𝔭.asIdeal := by
  have h0 : Ideal.absNorm 𝔭.asIdeal ≠ 0 := mt Ideal.absNorm_eq_zero_iff.1 𝔭.ne_bot
  have h1 : Ideal.absNorm 𝔭.asIdeal ≠ 1 := mt Ideal.absNorm_eq_one_iff.1 𝔭.isPrime.ne_top
  exact_mod_cast (by omega : 1 < Ideal.absNorm 𝔭.asIdeal)

theorem st_law (Z : St_Zar) (Pt : St_Part) (Gd : St_Good) (Co : St_Core) (Pa : St_Pairs) (Ar : St_Arith) : St_Law := by
  intro F Ω _ _ _ _ _ _ _ ℓ r _ ι ρ mixed
  let P : Gal(Ω/F) →* GL (Fin r) ℂ := (Matrix.GeneralLinearGroup.map ι).comp ρ
  have hP (σ) : (P σ).val = (ρ σ).val.map ι := rfl
  let c : Gal(Ω/F) →* ℂ :=
    { toFun σ := ι (cyclotomic ℓ σ)
      map_one' := by rw [cyclotomic_eq, map_one, inv_one, map_one]
      map_mul' a b := by rw [cyclotomic_eq, cyclotomic_eq, cyclotomic_eq, map_mul, mul_inv, map_mul] }
  have hc (σ) : c σ = ι (cyclotomic ℓ σ) := rfl
  have cφ {𝔭 : HeightOneSpectrum (𝓞 F)} {φ : Gal(Ω/F)} (h : IsFrobenius 𝔭 φ) (a : (ℓ : 𝓞 F) ∉ 𝔭.asIdeal) :
      c φ = (((Ideal.absNorm 𝔭.asIdeal : ℝ)⁻¹ : ℝ) : ℂ) := by
    rw [hc, cyclotomic_eq, h.tate_eq a, map_inv₀, map_natCast]
    simp
  obtain ⟨H, G, e, R, ν, hH, aH, aG, dense, ce, ie, rν, ν1, νm, νR, trR, Rc, eG, mx, up⟩ := Pa _ _ P c
  have hset : algebraicGroup ι ρ = H := Set.ext fun g => (hH g).symm
  obtain ⟨ex, iff, cj⟩ := Gd _ H aH
  refine ⟨?_, ?_, ?_⟩
  · obtain ⟨K, -, g⟩ := ex ⊥ bot_le (by simp)
    exact ⟨K, hset ▸ (iff K).2 g⟩
  · rw [hset]
    exact fun K K' h h' => cj K K' ((iff K).1 h) ((iff K').1 h')
  intro K hK
  rw [hset] at hK
  have good := (iff K).1 hK
  have : CompactSpace K := isCompact_iff_compactSpace.1 good.compact
  let j : K →* GL (Fin r ⊕ Unit) ℂ := e.comp K.subtype
  have hj (k : K) : j k = e k := rfl
  have closed : IsClosed (H : Set (GL (Fin r) ℂ)) := (Set.Subset.antisymm aH (subset_zariskiClosureGL _)) ▸ Z.isClosed _
  have rep (𝔭 : HeightOneSpectrum (𝓞 F)) (φ : Gal(Ω/F)) : ∃ k : K, (ℓ : 𝓞 F) ∉ 𝔭.asIdeal → IsFrobenius 𝔭 φ → ∃ h ∈ H,
      IsUnitaryPart (P φ).val (h * k * h⁻¹).val ∧ IsUnitaryPart (R φ).val.val (e h * j k * (e h)⁻¹).val := by
    by_cases a : (ℓ : 𝓞 F) ∉ 𝔭.asIdeal ∧ IsFrobenius 𝔭 φ
    · obtain ⟨s, hs, u, u'⟩ := up φ _ (inv_pos.2 (zero_lt_one.trans (MixedSatoTate.one_lt 𝔭))) (cφ a.2 a.1)
      obtain ⟨h, hh, mem⟩ := good.into _ (Subgroup.topologicalClosure_minimal _ ((Subgroup.zpowers_le).2 hs) closed)
        (Pt.compact (ψ := fun α => α / ‖α‖) (P φ) s (fun α ne => by simp [ne]) u)
      refine ⟨⟨_, mem s (Subgroup.le_topologicalClosure _ (Subgroup.mem_zpowers s))⟩, fun _ _ => ⟨h⁻¹, inv_mem hh, ?_, ?_⟩⟩
      · have : h⁻¹ * (h * s * h⁻¹) * h⁻¹⁻¹ = s := by group
        exact this.symm ▸ u
      · have : e h⁻¹ * e (h * s * h⁻¹) * (e h⁻¹)⁻¹ = e s := by rw [map_mul, map_mul, map_inv]; group
        rw [hj]
        exact this.symm ▸ u'
    · exact ⟨1, fun h h' => (a ⟨h, h'⟩).elim⟩
  choose y hy using rep
  obtain ⟨fus, equi⟩ := Co F K _ G ν j (fun 𝔭 => R (frob Ω 𝔭)) aG rν ν1 νm (ce.comp continuous_subtype_val) (ie.comp Subtype.val_injective)
    (by rw [MonoidHom.range_comp, Subgroup.range_subtype]; exact mx K hK)
    ((eventually_natCast_notMem F ℓ).mono fun 𝔭 a => by
      rw [νR, cφ (isFrobenius_frob Ω 𝔭) a, Complex.norm_real, norm_inv, Real.norm_natCast]
      exact (inv_lt_one_of_one_lt₀ (MixedSatoTate.one_lt 𝔭)).ne)
    (fun a b d T reg top sum => by
      choose f mem eq using reg
      have top' : Submodule.span ℂ (Set.range (T.comp R)) = ⊤ := by
        rw [eq_top_iff, ← top, Submodule.span_le]
        rintro _ ⟨g, rfl⟩
        have := Z.span _ (fun g => Matrix.of fun i j => f i j g) mem g (dense g.2)
        have e1 (g : G) : (Matrix.of fun i j => f i j g) = T g := Matrix.ext fun i j => (eq i j g).symm
        rw [← Set.range_comp, e1] at this
        exact (funext fun σ => e1 (R σ) : ((fun g => Matrix.of fun i j => f i j g) ∘ fun σ => (R σ).val) = T.comp R) ▸ this
      have comp {τ : G → ℂ} (h : IsTrace ⊤ τ) : IsTrace ⊤ (τ ∘ R) := by
        obtain ⟨n, S, hS⟩ := h.exists_rep
        exact ⟨fun g hg => (hg trivial).elim, n, S.comp ((R.comp (Subgroup.subtype ⊤)).codRestrict ⊤ fun _ => trivial), fun g => hS ⟨R g, trivial⟩⟩
      have tr (σ) : (R σ).val.val.trace = ι ((ρ σ).val.trace + cyclotomic ℓ σ) := by
        rw [trR, hP, hc, map_add, AddMonoidHom.map_trace ι]
      obtain ⟨m, pure, alt⟩ := Ar F Ω ℓ ι _ mixed a b d (T.comp R) top' ⟨comp sum.left, by
        convert comp sum.right using 1
        funext σ
        simp only [Pi.sub_apply, Function.comp_apply, ← map_inv R, tr]
        rfl⟩
      refine ⟨m, pure, alt.imp_left ?_⟩
      rintro ⟨k, l, hk⟩ g one
      have t (g : G) : (T g).trace = ∑ i, f i i g := Finset.sum_congr rfl fun i _ => eq i i g
      have := Z.vanish _ ((∑ i, f i i) * ν ^ k - ν ^ l)
        (sub_mem (mul_mem (sum_mem fun i _ => mem i i) (pow_mem rν k)) (pow_mem rν l)) (by
          rintro _ ⟨σ, rfl⟩
          simp only [Pi.sub_apply, Pi.mul_apply, Pi.pow_apply, Finset.sum_apply, νR, ← t]
          exact sub_eq_zero.2 (hk σ)) g (dense g.2)
      simpa only [Pi.sub_apply, Pi.mul_apply, Pi.pow_apply, Finset.sum_apply, one, ← t, one_pow, mul_one, sub_eq_zero] using this)
  refine ⟨fun 𝔭 => y 𝔭 (frob Ω 𝔭), fun 𝔭 a unr φ hφ k => ?_, equi _ ((eventually_natCast_notMem F ℓ).mono fun 𝔭 a => ?_)⟩
  swap
  · obtain ⟨h, hh, -, u⟩ := hy 𝔭 _ a (isFrobenius_frob Ω 𝔭)
    exact ⟨e h, eG h hh, u⟩
  obtain ⟨h, hh, -, u⟩ := hy 𝔭 _ a (isFrobenius_frob Ω 𝔭)
  obtain ⟨h', hh', v, u'⟩ := hy 𝔭 φ a hφ
  have same : IsConj (y 𝔭 (frob Ω 𝔭)) (y 𝔭 φ) := by
    obtain ⟨γ, hγ⟩ := (isFrobenius_frob Ω 𝔭).exists_conj hφ unr
    have eR : R φ = R γ * R (frob Ω 𝔭) * (R γ)⁻¹ := by
      rw [← map_inv, ← map_mul, ← map_mul]
      refine Rc _ _ (congrArg (Matrix.GeneralLinearGroup.map ι) hγ) ?_
      rw [map_mul, map_mul, mul_right_comm, ← map_mul, mul_inv_cancel, map_one, one_mul, cφ hφ a, cφ (isFrobenius_frob Ω 𝔭) a]
    rw [eR] at u'
    have := (Pt.existsUnique _ _).unique (Pt.conj (R γ).val u) u'
    have e2 : (R γ).val * (e h * j (y 𝔭 (frob Ω 𝔭)) * (e h)⁻¹) * (R γ).val⁻¹ = e h' * j (y 𝔭 φ) * (e h')⁻¹ := Units.ext this
    refine fus _ _ ⟨(e h')⁻¹ * (R γ).val * e h, mul_mem (mul_mem (inv_mem (eG _ hh')) (R γ).2) (eG _ hh), ?_⟩
    calc _ = (e h')⁻¹ * ((R γ).val * (e h * j (y 𝔭 (frob Ω 𝔭)) * (e h)⁻¹) * (R γ).val⁻¹) * e h' := by group
      _ = _ := by rw [e2]; group
  refine ⟨?_, fun conj => ?_⟩
  · rintro ⟨g, hg, w⟩
    rw [hset] at hg
    have e3 : h' * y 𝔭 φ * h'⁻¹ = g * k * g⁻¹ := Units.ext ((Pt.existsUnique _ _).unique v w)
    refine same.trans (fus _ _ ⟨e (g⁻¹ * h'), eG _ (mul_mem (inv_mem hg) hh'), ?_⟩)
    rw [hj, hj, ← map_inv, ← map_mul, ← map_mul]
    refine congrArg e ?_
    calc _ = g⁻¹ * (h' * y 𝔭 φ * h'⁻¹) * g := by group
      _ = _ := by rw [e3]; group
  · obtain ⟨t, ht⟩ := isConj_iff.1 (same.symm.trans conj)
    refine ⟨h' * t.val⁻¹, hset ▸ mul_mem hh' (inv_mem (good.le t.2)), ?_⟩
    have : h' * t.val⁻¹ * k * (h' * t.val⁻¹)⁻¹ = h' * y 𝔭 φ * h'⁻¹ := by
      rw [← ht]
      push_cast
      group
    rw [this]
    exact v

end MainClauses.ArithmeticGeometry.SatoTateMaximalCompact
