import Gln.Functoriality.SmallRank.LFunctions.UnitaryConverse.IrreducibleWhittakerModels

open scoped NumberField TensorProduct Matrix Topology Classical
open NumberField Filter
open AdelicSymplecticBasics (Pl Fv)
open UnitaryLift (V Ov cP Split LocalOddUnitary chosenPlaceAbove₂ uEig ixE)
open AutomorphicComparison (Rp GLv invariantSubrepresentation)

structure FontaineMazurTheory.Automorphy.Twists.Lift.IsExactLift {E : Type} [Field E] [NumberField E] [IsCMField E] {n : ℕ}
    (𝒲 : UnitaryLift.WMs E n) (a : AutomorphicRepresentationsGL.CP E → ℤ) (k : AutomorphicRepresentationsGL.CP E → ℕ) (τ : AutomorphicRepresentationsGL.Cusp E (Fin (2 * n + 1))) : Prop where
  unitary : τ.Unitary
  selfDual : τ.cj (IsCMField.complexConj E).toRingEquiv = τ.dual
  infinite : ∀ w : AutomorphicRepresentationsGL.CP E, τ.inf w.1.embedding = AutomorphicRepresentationsGL.ms (UnitaryLift.apL n (a w) (k w)) ∧
    τ.inf (ComplexEmbedding.conjugate w.1.embedding) = AutomorphicRepresentationsGL.ms (-UnitaryLift.apL n (a w) (k w))
  split : ∀ v, Split v → ∀ w : Ov v, UnitaryLift.IsIsomorphicViaPlace w (𝒲 v) (τ.loc w.1)
  inert : ∀ v, (∃ W ∈ 𝒲 v, UnitaryLift.IsNormalizedSphericalOddUnitary W) → ¬Split v → ∀ z, AutomorphicRepresentationsGL.Sp.SubFn (UnitaryLift.unramifiedPrincipalSeriesInert v z) (𝒲 v) →
    AutomorphicRepresentationsGL.HeckeM (τ.loc (chosenPlaceAbove₂ v).1) (uEig z)

namespace UnitaryBaseChange

open UnitaryLiftFromAscent

theorem _root_.FontaineMazurTheory.Automorphy.Twists.Lift.exists_exactLift : ∀ n : ℕ, 1 ≤ n → ∃ k0 : ℕ,
    ∀ (E : CharactersWithLocalConditions.Fld) [NumberField E] [IsCMField E], UnitaryLift.Unr E →
    ∀ (κ : ℝ) (ψ : UnitaryLift.UnramifiedTraceCharacter E) (m : UnitaryLift.BorelRadicalQuotientMeasure E n) (σ0 : UnitaryLift.Sigma0 ψ n κ) (a : AutomorphicRepresentationsGL.CP E → ℤ) (k : AutomorphicRepresentationsGL.CP E → ℕ),
    (∀ w, k0 ≤ k w) → (∀ w, UnitaryWhittaker.InfChar (σ0.re w) fun i => UnitaryLift.apL n (a w) (k w) (UnitaryLift.ixE n i)) →
    ∀ σ 𝒲 z, UnitaryLift.InT m σ0 σ 𝒲 z → ∃ τ, FontaineMazurTheory.Automorphy.Twists.Lift.IsExactLift 𝒲 a k τ := by
  have hU : AbstractAscent := abstract_ascent
  have inp : LocalGlobalInputs₂ := inp BaseChangeAndInduction.Main.isobaricStrongMultiplicityOne_holds₂ BaseChangeAndInduction.Main.glob
  have hp : UnitsCuspidalMultiplicityBound := hp' BaseChangeAndInduction.Main.isobaricStrongMultiplicityOne_holds₂ BaseChangeAndInduction.Main.glob RankinSelbergTheory.Main.ms RankinSelbergTheory.Main.h2 (SimpleTraceFormula.globalJacquetLanglandsTransfer_of BaseChangeAndInduction.Main.isobaricStrongMultiplicityOne_holds₂ BaseChangeAndInduction.Main.glob)
  have gu : UnitaryGroupSideStatement := gu' globalUnitary_holds
  have cnt : Count := count soft
  have lm : LandherrMatrixAlgebra := landM
  intro n hn
  obtain ⟨k0, g⟩ := gu n hn
  refine ⟨k0, fun E _ _ hE κ ψ m σ0 a k hk hinf σ 𝒲 z hT => ?_⟩
  obtain ⟨𝔅, _, _, _, _, _, A, Z, q, l, M, ε, hε, hl, hG, hN⟩ := g E hE m a k hk
  obtain ⟨N, iN, sN, nN⟩ := hN κ ψ σ0 hinf σ 𝒲 z hT
  obtain ⟨MH, I, r, s, pk, -, tH⟩ := hp E n 𝔅 A Z l hE hn
  obtain ⟨w₁, h₁⟩ := σ0.ne
  have nS : ∀ w, w ∉ Z.SB := fun w => by simp [q.SB]
  have ne₁ : cP w₁ ≠ w₁ := fun e => σ0.sp w₁ h₁ (e.symm ▸ h₁)
  have spl : ∀ w : Pl E, cP w ≠ w → Split (UnitaryLift.orb w) := fun w h u e => h (by
    have := eq_chosenPlaceAbove_of_not_split (v := UnitaryLift.orb w) (fun f => f u e)
    have e2 : UnitaryLift.atO w = u := (this _).trans (this u).symm
    exact e2 ▸ e : cP (UnitaryLift.atO w).1 = (UnitaryLift.atO w).1)
  have id := ida cnt inp.2.1 inp.2.2.1 inp.1 E n 𝔅 A Z l hE hn (lm E 𝔅 _ A (Nat.succ_pos _) hE ⟨q.α⟩) {w₁} M MH I ε hε
    (fun w hw => by obtain rfl := Finset.mem_singleton.1 hw; exact ⟨ne₁, by simpa using ne₁, nS _⟩) (hG _ (by simp)) (tH _ (.inl ⟨⟨q⟩, by simp⟩))
  have hM := (hG {w₁} (by simp)).1
  have L := (loc inp.1 E n 𝔅 A Z hE hn).1 M N hM iN
  obtain ⟨τ, R⟩ := hU inp E n 𝔅 A Z {w₁} l.a M MH I _ r s hE hn id pk N iN (fun w hw => by
    obtain rfl := Finset.mem_singleton.1 hw
    obtain ⟨ρ, a, b⟩ := sN _ (spl w ne₁) (UnitaryLift.atO w) (nS _)
    exact ⟨nS _, ρ, AutomorphicRepresentationsGL.ZelevinskyClassification.Supercuspidal₂.iso (x := WeilDeligneTheory.ptV E w) (AutomorphicRepresentationsGL.ZelevinskyClassification.sc_tw (x := WeilDeligneTheory.ptV E w) (σ0.sc w h₁) (z w))
      (isoW_iso (UnitaryLift.toGL_surj (spl w ne₁) _) (hT.2.2.2.2 w h₁) a), b⟩) (.inl q.SB)
  have wm := hT.2.2.1.1
  refine ⟨τ, R.coh.1, R.coh.2.1, fun w => ⟨(R.coh.2.2 _).2.trans (hl w), ?_⟩, fun v hv w => ?_, ?_⟩
  · rw [(R.coh.2.2 _).2]
    have := congrArg (Multiset.map Neg.neg) (hl w)
    simp only [AutomorphicRepresentationsGL.ms, Multiset.map_map] at this ⊢
    refine Eq.trans ?_ this
    conv_lhs => rw [← Finset.map_univ_equiv Fin.revPerm, Finset.map_val, Multiset.map_map]
    refine Multiset.map_congr rfl fun i _ => ?_
    simp only [Function.comp, Equiv.coe_toEmbedding, Fin.revPerm_apply, l.cj, Fin.rev_rev, AutomorphicRepresentationsGL.rhoB, Fin.val_rev]
    have := i.2
    push_cast [show 2 * n + 1 - (i + 1) = 2 * n - i by omega, Nat.cast_sub (show (i : ℕ) ≤ 2 * n by omega)]
    ring
  · obtain ⟨ρ, a, b⟩ := sN v hv w (nS _)
    exact isoW_congr a (pull_iso Z _ ((L.1 _ (hv w)).2 _ _ b (R.split _ (nS _) (hv w))))
  · rintro v ⟨W, hW, sW⟩ hv z' hz
    have li := nN v hv (wm v).1.1
    have fx : AutomorphicRepresentationsGL.Fixes (invariantSubrepresentation (𝒲 v) (wm v).1.1) (UnitaryLift.OddUnitaryIntegralPoints n v) :=
      ⟨⟨W, hW⟩, fun e => one_ne_zero (sW.1.symm.trans (congrFun (congrArg Subtype.val e) 1)),
        fun k hk => Subtype.ext (sW.2 k hk)⟩
    obtain ⟨z₀, q₀, hz₀⟩ := R.unr v hv _ li fx
    obtain ⟨-, z₁, -, -, -, u⟩ := (inp.2.2.2.2.1 E n v hE hv hn _ li.1 li.2.1 (sub_adm (wm v).1 li.1)).1 fx
    exact hz₀ _ ((u _ (subquotient_span_invariantSubrepresentation _ hz)).trans (u _ q₀).symm)

end UnitaryBaseChange
