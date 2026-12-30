import Gln.Results.Clauses.GaloisRepresentations.SatoTateLaw.Steps
import Gln.Results.Clauses.GaloisRepresentations.SatoTateLaw.CentralProduct

set_option autoImplicit false

noncomputable section

open Matrix Filter Topology NumberField IsDedekindDomain FontaineMazurTheory.SatoTate

namespace MainClauses.ArithmeticGeometry.SatoTateMaximalCompact

theorem st_core : St_Zar → St_Tens → St_Part → St_Jordan → St_Good → St_Extend → St_Weyl → St_Core := by
  intro Z Te P Jo Go Ex We F K n _ _ _ _ _ _ _ _ G ν j fr hG hν h1 hmul hj hinj hmax hfr harith
  let N : G →* ℂ := { toFun := fun g => ν g, map_one' := h1, map_mul' := fun g g' => hmul _ g.2 _ g'.2 }
  have hN : ∀ g : G, N g = ν g := fun _ => rfl
  have hjG : ∀ k, j k ∈ G ∧ ν (j k) = 1 := fun k => hmax.1.1 (show j k ∈ (j.range : Set (GL n ℂ)) from ⟨k, rfl⟩)
  obtain ⟨L, hjL, good⟩ := (Go n G hG).1 j.range (by rintro _ ⟨k, rfl⟩; exact (hjG k).1) hmax.1.2
  have hjL' : ∀ k, j k ∈ L := fun k => hjL ⟨k, rfl⟩
  have hker : ∀ l : G, l.val ∈ L → N l = 1 → ∃ k, j k = l.val := by
    let C : Subgroup (GL n ℂ) := L ⊓ N.ker.map G.subtype
    have hC : ∀ g, g ∈ C ↔ g ∈ L ∧ ν g = 1 := fun g => by
      constructor
      · rintro ⟨hl, g', hg', rfl⟩
        exact ⟨hl, hg'⟩
      · rintro ⟨hl, hg⟩
        exact ⟨hl, ⟨g, good.le hl⟩, hg, rfl⟩
    have hC' : (C : Set (GL n ℂ)) = (L : Set (GL n ℂ)) ∩ ν ⁻¹' {1} := Set.ext hC
    have hle : C ≤ j.range := hmax.2
      ⟨fun g hg => ⟨good.le ((hC g).1 hg).1, ((hC g).1 hg).2⟩,
        hC' ▸ good.compact.inter_right (isClosed_singleton.preimage (Z.continuous ν hν))⟩
      (by rintro _ ⟨k, rfl⟩; exact (hC _).2 ⟨hjL' k, (hjG k).2⟩)
    exact fun l hl h => hle ((hC _).2 ⟨hl, h⟩)
  have hd : ∀ l ∈ L, ∃ k, ∃ c ∈ L, l = j k * c ∧ ∀ u ∈ L, c * u = u * c := by
    obtain ⟨ι, _, d, Q, J, T, B, hT⟩ := Ex n G L good 1 0
    have hp : ∀ᶠ 𝔭 in cofinite, ∀ i, ∃ c : ℝ, ∀ α ∈ (T i (fr 𝔭)).charpoly.roots, ‖α‖ = c := by
      refine Filter.eventually_all.2 fun i => ?_
      obtain ⟨c, hc, -⟩ := harith 1 0 (d i) (T i) (hT i).1 (CentralProduct.span_range good.le B i (hT i).2.1) (hT i).2.2
      exact hc.mono fun 𝔭 h => ⟨c 𝔭, h⟩
    have := infinite_primes F
    obtain ⟨𝔭, hf, pure⟩ := (hfr.and hp).exists
    intro l hl
    obtain ⟨c, hc, e, hz⟩ := CentralProduct.central Z P Jo hG good N hN hν (Te.mul 1 0) Te.faithful B (fun i => (hT i).1)
      (fun i => (hT i).2.1) (fr 𝔭) hf pure ⟨l, good.le hl⟩ hl
    obtain ⟨k, hk⟩ := hker (⟨l, good.le hl⟩ * c⁻¹) (L.mul_mem hl (L.inv_mem hc))
      (by rw [map_mul, ← e, ← map_mul, mul_inv_cancel, map_one])
    refine ⟨k, c.val, hc, ?_, hz⟩
    rw [hk]
    exact (inv_mul_cancel_right l c.val).symm
  refine ⟨?_, fun x hx => We F K n j x hj hinj fun a b => ?_⟩
  · rintro k k' ⟨g, hg, e⟩
    obtain ⟨u, hu, e'⟩ := good.fusion (j k) (hjL' k) g hg (e ▸ hjL' k')
    obtain ⟨v, c, -, rfl, hz⟩ := hd u hu
    refine isConj_iff.2 ⟨v, hinj ?_⟩
    rw [← e, e', map_mul, map_mul, map_inv, mul_assoc (j v) c, hz _ (hjL' k)]
    group
  · obtain ⟨ι, _, d, Q, J, T, B, hT⟩ := Ex n G L good a b
    refine ⟨ι, inferInstance, d, Q, J, CentralProduct.blocks_sub (R := tens a b) j good.le B (fun i => (hT i).2.1) hjL' hd, ?_⟩
    rintro i ⟨k, hk⟩
    have hTj : ∀ k, T i ⟨j k, (hjG k).1⟩ = Q i * tens a b (j k) * J i := fun k => (hT i).2.1 _ (hjL' k)
    obtain ⟨c, hc, h | h⟩ := harith a b (d i) (T i) (hT i).1 (CentralProduct.span_range good.le B i (hT i).2.1) (hT i).2.2
    · exact absurd (hTj k ▸ h ⟨j k, (hjG k).1⟩ (hjG k).2) hk
    · refine h.congr ((hc.and hx).mono ?_)
      rintro 𝔭 ⟨pure, g, hg, hu⟩
      rw [← hTj]
      exact CentralProduct.char_unitary P Jo (T i) (hT i).1 (fr 𝔭) ⟨g, hg⟩ _ (c 𝔭) hu pure

end MainClauses.ArithmeticGeometry.SatoTateMaximalCompact
