import Gln.Reciprocity.LocalLanglands.Consequences.ShapiroParameter

open NumberField Matrix
open scoped Classical ComplexConjugate Pointwise

set_option backward.isDefEq.respectTransparency false

noncomputable section
namespace LocalLanglandsTheory
open LocalLanglandsTheory.FunctorialityConsequences
open WeilDeligneTheory (WW)
open CharactersWithLocalConditions (Fld Gal)

theorem s_functoriality : St_functoriality := by
  intro _ D B cA k _ s E _ f hf m r hr
  have H : ∀ (K : Fld) [NumberField K] g, D.H (inc K) g ↔ D.gal g ∈ Gal K := fun K _ => ((B.bridge K).2 D).1
  choose ρ hρ using fun i => (B.lawsA (E i)).par (f i) (hf i).2
  have cρ := fun i => cA (E i) (f i) _ (ρ i) (hρ i)
  obtain ⟨Φ, hR, hC, hT⟩ := shapiro B k E (fun i => AutomorphicTensorProduct.rank (f i)) ρ fun i => (hρ i).2.1
  obtain ⟨R, hRep, eR⟩ := isRep B k (r.comp Φ) (hr.comp hC)
  obtain ⟨Y, hY⟩ := (B.lawsA k).aut m R hRep
  have cY := cA k Y m R hY
  refine ⟨Y, hY.1, ((B.lawsA k).dim m R Y hY).symm, fun P hP => ?_, fun e => ?_⟩
  · obtain ⟨p, x, rfl⟩ := B.weil.onto P hP
    have W := fun σ : WW k (D.prime p x) => B.weil.inW k (inc k) _ p x σ _ ((((B.bridge k).2 D).2 p x hP _ σ _).2 ⟨rfl, σ.2, rfl⟩)
    let w : WW k (D.prime p x) × SU2 →* (Gal k).comap D.gal := MonoidHom.mk' (fun g => ⟨D.loc p x g.1 g.2, (H k _).1 ((W g.1).2 g.2)⟩)
      fun g g' => Subtype.ext (B.weil.mul p x g.1 g'.1 g.2 g'.2 (W g.1).1 (W g'.1).1)
    refine ⟨Φ.comp w, fun g => ?_⟩
    have eg : D.gal (w g) = g.1 := B.weil.gal p x g.1 g.2 (W g.1).1
    refine ⟨(hR _).trans eg, fun i t ht => ?_, (congrArg Matrix.trace (eR (w g))).symm.trans (cY.fin p x g.2 g.1 g.1.2)⟩
    obtain ⟨z, hz⟩ := D.onto t
    refine (hT (w g) i t z hz (by rw [eg]; exact ht)).trans ?_
    have e1 := B.weil.move p x z
    have e2 := B.weil.conjugation₂ p x z g.1 g.2
    have e3 := (cρ i).fin p (x * z) g.2 ((t : GQ)⁻¹ * g.1 * t)
    have e4 := (B.weil.max p (x * z)).1
    rw [hz] at e1 e2
    rw [e1] at e3 e4
    rw [e2] at e3
    exact e3 (conj_mem_weilGroup (hf i).1 hP e4 t.2 g.1.2 ht)
  · obtain ⟨x, rfl⟩ := B.weil.embOnto e
    have g1 : ∀ u, D.gal (x⁻¹ * D.ι u * x) = 1 := fun u => by rw [map_mul, map_mul, D.ι_gal, mul_one, ← map_mul, inv_mul_cancel, map_one]
    let w : ℂˣ →* (Gal k).comap D.gal := MonoidHom.mk' (fun u => ⟨x⁻¹ * D.ι u * x, by rw [Subgroup.mem_comap, g1]; exact one_mem _⟩)
      fun u u' => Subtype.ext (by
        change x⁻¹ * D.ι (u * u') * x = x⁻¹ * D.ι u * x * (x⁻¹ * D.ι u' * x)
        rw [map_mul]; group)
    have ew : ∀ u, (w u : D.Z) = x⁻¹ * D.ι u * x := fun _ => rfl
    rw [along_one]
    refine ⟨Φ.comp w, fun u => ⟨Subtype.ext ((hR _).trans (g1 u)), fun i t => ?_, (congrArg Matrix.trace (eR (w u))).symm.trans (cY.complex x u)⟩, fun c hc => ?_⟩
    · obtain ⟨z, hz⟩ := D.onto t
      refine (hT (w u) i t z hz (by rw [ew, g1, mul_one, inv_mul_cancel]; exact one_mem _)).trans ?_
      rw [← hz, along_eq, ← (cρ i).complex, ew]
      congr 2
      group
    · have gj := conj_eq D x c hc
      let J : (Gal k).comap D.gal := ⟨x⁻¹ * D.j * x, by rw [Subgroup.mem_comap, gj]; exact c.2⟩
      have eJ : ∀ u, ((J * w u : (Gal k).comap D.gal) : D.Z) = x⁻¹ * (D.j * D.ι u) * x := fun u => by
        change x⁻¹ * D.j * x * (x⁻¹ * D.ι u * x) = _
        group
      have eΦ : ∀ u, Φ J * (Φ.comp w) u = Φ (J * w u) := fun u => (map_mul Φ _ _).symm
      refine ⟨Φ J, Subtype.ext ((hR _).trans gj), (map_mul Φ _ _).symm.trans (congrArg Φ (Subtype.ext ?_)), fun u u' hu => ?_, fun u => ⟨fun i t ht => ?_, ?_⟩⟩
      · change x⁻¹ * D.j * x * (x⁻¹ * D.j * x) = x⁻¹ * D.ι (-1) * x
        rw [← D.j_sq]
        simp only [mul_assoc, mul_inv_cancel_left]
      · refine (eΦ u).trans ((congrArg Φ (Subtype.ext ?_)).trans (map_mul Φ (w u') J))
        rw [eJ, D.j_conj u u' hu]
        change _ = x⁻¹ * D.ι u' * x * (x⁻¹ * D.j * x)
        group
      · obtain ⟨z, hz⟩ := D.onto t
        have gu : D.gal (J * w u : (Gal k).comap D.gal) = c := by
          rw [Subgroup.coe_mul, map_mul, ew, g1, mul_one]
          exact gj
        have hz' : D.H (inc (E i)) ((x * z)⁻¹ * D.j * (x * z)) := by
          have : (x * z)⁻¹ * D.j * (x * z) = z⁻¹ * (x⁻¹ * D.j * x) * z := by group
          rw [H, this, map_mul, map_mul, gj, map_inv, hz]
          exact ht
        rw [eΦ]
        refine (hT _ i t z hz (by rw [gu]; exact ht)).trans ?_
        rw [← hz, along_eq, ← (cρ i).real _ u hz', eJ]
        congr 2
        group
      · rw [eΦ, ← cY.real x u ((H k _).2 J.2), ← eJ]
        exact (congrArg Matrix.trace (eR _)).symm

end LocalLanglandsTheory
