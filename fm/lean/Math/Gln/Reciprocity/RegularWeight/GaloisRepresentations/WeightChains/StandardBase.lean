import Gln.Reciprocity.RegularWeight.NumberFields.CMFields.DegreeOneFrobenius
import Gln.Reciprocity.RegularWeight.Algebra.CompleteLocalRings.DepthAssociatedPrimes
import Gln.Reciprocity.RegularWeight.Families.WeightChange.StepData
import Gln.Functoriality.SmallRank.NumberFields.CharactersWithLocalConditions.InertiaLifting
import Gln.Reciprocity.RegularWeight.Statements.ChangeOfWeight.StandardBaseChoices
import Gln.Reciprocity.RegularWeight.GaloisRepresentations.WeightChains.DoubleCosetFields
section

open scoped Classical Pointwise
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing PolarisedDeformation Classicality NormFunctor NumberField
open IwahoriModel (Rank)
open FramedDeformation (GlobalLiftingData OPt BlockMatrix₃)
open ChangeOfWeight ChangeOfWeight.PatchingLocalRings ChangeOfWeight.WeightChangeSteps

set_option linter.unusedVariables false
noncomputable section
namespace FramedDeformation.StandardBaseSteps

def StDExC : Prop := ∀ (L : Fld) [NumberField L] [IsCMField L] (n₀ mC l : ℕ) [Fact l.Prime] (ι : Ql l ≃+* ℂ) (E : Cf l)
  (I : PatchingInputRecord L n₀ mC l ι E), ∃ (e : ℕ) (j₀ : I.D.T → Bool → Qb →+* Ql l), (∃ w : (OE E)ˣ, (l : OE E) = I.ϖ ^ e * w) ∧
    (∀ (P : I.D.T) s, (l : Zb) ∈ P.1 → PadicHodge.Ind (j₀ P s) P.1) ∧ ∀ (r : ℕ) (b : I.Base r), I.Std b e → letI := I.rk
      (∀ v, b.Pd.j v = j₀ (b.eV v).1.1 (b.eV v).2) → ∃ T, WeightChangeCompatibility I b T e

theorem conj_mem_gal_of_cm₂ {F K : Fld} (h : PolarisedDeformation.CM F K) {g x : G} (hg : g ∈ Gal F) (hx : x ∈ Gal K) :
    g * x * g⁻¹ ∈ Gal K := by
  by_cases a : g ∈ Gal K
  · exact mul_mem (mul_mem a hx) (inv_mem a)
  · have l := Gal_anti h.le
    refine h.two _ (mul_mem hg (l hx)) _ (inv_mem hg) (fun z => a ?_) (fun z => a (by simpa using inv_mem z))
    simpa using mul_mem z (inv_mem hx)

theorem over_T {l : ℕ} [Fact l.Prime] {E : Cf l} {m : ℕ} (D : GlobalLiftingData l E m) (h : D.Ok) :
    ∃ P : D.T, (l : Zb) ∈ P.1 := by
  obtain ⟨P, hP, hl⟩ := FramedDeformation.DecompositionGroupConjugation.max_over (l := l)
  by_contra hn
  push Not at hn
  refine h.ell P hP ?_ hl
  rintro P' hP' ⟨g, hg, e⟩
  apply hn ⟨P', hP'⟩
  rw [e, Ideal.mem_pointwise_smul_iff_inv_smul_mem] at hl
  rwa [show g⁻¹ • (l : Zb) = (l : Zb) from map_natCast (MulSemiringAction.toRingHom G Zb g⁻¹) l] at hl

theorem dep_le {l : ℕ} [Fact l.Prime] {d a : ℕ} (h : ‖(l : Ql l)‖ ^ d ≤ ‖(l : Ql l)‖ ^ 2 * ‖(l : Ql l)‖ ^ a) :
    a + 2 ≤ d := by
  rw [← pow_add] at h
  have h0 : 0 < ‖(l : Ql l)‖ := norm_pos_iff.2 LocalLiftingRing.l_ne
  have := (pow_le_pow_iff_right_of_lt_one₀ h0 LocalLiftingRing.norm_l).1 h
  omega

theorem stDExC : StDExC := by
  intro L _ _ n₀ mC l _ ι E I
  obtain ⟨e, w, hew⟩ := FramedDeformation.DecompositionGroupConjugation.ram_ex I.top.unif
  obtain ⟨P₀, hP₀⟩ := over_T I.D I.top.ok
  obtain ⟨c', W, _, Pw, jw, H, C, S, cw, hcF, hcL, hw, hu, hreal, norms_le_uniformBound, ⟨d, a, hda, hdvd, hrdy⟩, hwts, -⟩ :=
    I.top.steps
  obtain ⟨w₀, -, -⟩ := hu P₀ true hP₀
  let wc : I.D.T → Bool → W := fun P s => if h : ∃ w, Pw w = (P, s) then h.choose else w₀
  have hwc : ∀ P s, (l : Zb) ∈ P.1 → Pw (wc P s) = (P, s) := by
    intro P s hl
    have h : ∃ w, Pw w = (P, s) := (hu P s hl).exists
    simp only [wc, dif_pos h]; exact h.choose_spec
  let j₀ : I.D.T → Bool → Qb →+* Ql l := fun P s =>
    if s then jw (wc P s) else (jw (wc P s)).comp (cw : Qb →+* Qb)
  refine ⟨e, j₀, ⟨w, hew⟩, ?_, ?_⟩
  · intro P s hl
    have h1 := (hw (wc P s)).2.1
    rw [hwc P s hl] at h1
    cases s
    · simp only [Bool.false_eq_true, if_false] at h1
      exact PadicHodge.Ind.smul h1
    · exact h1
  · intro r b hstd hj
    let _ := I.rk
    have hok := hstd.ok
    have hLL : I.D.L = L := I.top.hL
    let wv : b.Pd.V → W := fun v => wc (b.eV v).1.1 (b.eV v).2
    have hPw : ∀ v, Pw (wv v) = ((b.eV v).1.1, (b.eV v).2) := fun v => hwc _ _ (b.eV v).1.2
    have hcw1 : ∀ g ∈ Gal L, cw * g * cw⁻¹ ∈ Gal L := fun g hg => by
      rw [← hLL] at hg ⊢; exact conj_mem_gal_of_cm₂ I.top.ok.cm hcF hg
    have hcw2 : ∀ g ∈ Gal L, cw⁻¹ * g * cw ∈ Gal L := fun g hg => by
      rw [← hLL] at hg ⊢; simpa using conj_mem_gal_of_cm₂ I.top.ok.cm (inv_mem hcF) hg
    have hjv : ∀ v, b.Pd.j v = if (b.eV v).2 then jw (wv v) else (jw (wv v)).comp (cw : Qb →+* Qb) :=
      fun v => hj v
    have hPP : ∀ v, b.Pd.P v = ((b.eV v).1.1 : Ideal Zb) := fun v => by rw [b.Gl.hP v, (hok.pl.eV v).1]
    have hH : ∀ v, b.Pd.H v = PadicHodge.localGaloisComap (jw (wv v)) I.D.L
        (if (Pw (wv v)).2 then (Pw (wv v)).1.1 else cw • (Pw (wv v)).1.1) := by
      intro v
      rw [hPw v]
      show PadicHodge.localGaloisComap (b.Pd.j v) b.Pd.k (b.Pd.P v) = _
      rw [hjv v, b.Gl.hk, hPP v, hLL]
      cases (b.eV v).2
      · simp only [Bool.false_eq_true, ↓reduceIte]; exact FramedDeformation.DecompositionGroupConjugation.localSubgroup_comp _ _ _ _ hcw1 hcw2
      · simp only [↓reduceIte]
    have hcx : cw * b.cx ∈ Gal L := by
      have h := I.top.ok.cm.two cw hcF b.cx hok.pl.cx.2.1 hcL hok.pl.cx.2.2.1
      rwa [hLL] at h
    have hjj : ∀ v (νx : LocalLiftingRing.HodgeTateWeightFamily l), (∀ (j : Qb →+* Ql l) (g : G), g ∈ Gal L → νx (j.comp (g : Qb →+* Qb)) = νx j) →
        ∀ δ : PadicHodge.Γ l, νx ((δ : Ql l →+* Ql l).comp (b.Gl.jj v)) = νx ((δ : Ql l →+* Ql l).comp (jw (wv v))) := by
      intro v νx hν δ
      have e1 : ∀ x, b.Gl.jj v x = if (b.eV v).2 then jw (wv v) x else jw (wv v) (cw (b.cx x)) := by
        intro x; rw [b.Gl.hj v x, (hok.pl.eV v).2, hjv v]; cases (b.eV v).2 <;> rfl
      cases hs : (b.eV v).2
      · have : (δ : Ql l →+* Ql l).comp (b.Gl.jj v) =
            ((δ : Ql l →+* Ql l).comp (jw (wv v))).comp ((cw * b.cx : G) : Qb →+* Qb) := by
          ext x; simp [e1, hs, AlgEquiv.mul_apply]
        rw [this, hν _ _ hcx]
      · congr 1; ext x; simp [e1, hs]
    have hmem : ∀ v, ∀ γ ∈ b.Pd.H v, γ ∈ H (wv v) ⊓ PadicHodge.localGaloisComap (jw (wv v)) I.D.L
        (if (Pw (wv v)).2 then (Pw (wv v)).1.1 else cw • (Pw (wv v)).1.1) := fun v γ hγ => by
      rw [hH v] at hγ; exact ⟨(hw (wv v)).2.2.1 hγ, hγ⟩
    refine ⟨{ c' := c'
              d := d
              a := a
              Hv := fun v => H (wv v)
              C := fun v => C (wv v)
              S := fun v => S (wv v)
              β := fun v => (hreal (wv v)).choose },
      { two := hstd.two
        pos := (hw w₀).2.2.2.pos
        iw := ?_
        ram := hstd.ram
        x₀ := hok.ga.xα.2.2
        plc := fun v => ⟨(hw (wv v)).2.2.2, by rw [hH v]; exact (hw (wv v)).2.2.1⟩
        rdy := fun k v => ⟨⟨H (wv v), c', by rw [hH v]; exact (hw (wv v)).2.2.1, (hw (wv v)).2.2.2.ok k⟩,
          by rw [hH v]; exact hrdy (wv v) k, hok.pl.unif v⟩
        dep := ⟨dep_le hda, hdvd⟩
        real := ?_
        wts := ?_
        eV := hok.pl.eV }⟩
    · by_cases h : I.iw
      · exact Or.inl h
      · exact Or.inr (I.crys h).2
    · intro v k ε γ hγ
      have h := (hreal (wv v)).choose_spec k ε γ (hmem v γ hγ)
      have hε : (if ε = 0 then (0 : ℕ) else 1) = ε.val := by fin_cases ε <;> rfl
      rw [hε] at h
      have key : (b.Pd.ρ v (PadicHodge.res (b.Pd.j v) γ)).map (if ε = 0 then I.yk k.castSucc else I.yk k.succ) =
          (if (Pw (wv v)).2 then
            ((I.D.ρ (Sum.inl (Pw (wv v)).1) (PadicHodge.res (jw (wv v)) γ)).map (if ε = 0 then I.yk k.castSucc else I.yk k.succ)).toBlocks₁₁
          else ((I.D.ρ (Sum.inl (Pw (wv v)).1) (cw⁻¹ * PadicHodge.res (jw (wv v)) γ * cw)).map
            (if ε = 0 then I.yk k.castSucc else I.yk k.succ)).toBlocks₂₂) := by
        rw [b.Gl.hρ v, (hok.pl.eV v).1, (hok.pl.eV v).2, hjv v, hPw v]
        cases (b.eV v).2
        · simp only [Bool.false_eq_true, ↓reduceIte, PadicHodge.res_comp]; rfl
        · simp only [↓reduceIte]; rfl
      rw [key]
      exact h
    · intro v δ
      rw [hjj v _ I.inv.2 δ, hjj v _ I.inv.1 δ]
      exact hwts (wv v) δ

end FramedDeformation.StandardBaseSteps
end
end
section

theorem ChangeOfWeight.standardBase_steps_exist : ChangeOfWeight.T.WeightStepsThroughBasePlaces := FramedDeformation.StandardBaseSteps.stDExC

end
section

theorem ChangeOfWeight.weight_chain_input_holds : ChangeOfWeight.T.NeedAOf := by
  intro n₀ mC l _ δ₁ δ₀ _ _
  refine ⟨1, one_pos, fun L _ _ ι E I _ _ _ => ⟨fun _ => 0, fun r b e hc hS _ => ?_⟩⟩
  exact FramedDeformation.ExponentNormBound.core I b e hc hS

end
