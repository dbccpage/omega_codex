import Gln.Results.AllFields.LawsOfLifts.SumsAndTwists

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open NumberField Matrix
open scoped Classical

noncomputable section
namespace SectionsAndComplements.Close.Gq
open MainClauses.ArithmeticGeometry MainClauses.ArithmeticGeometry.Model FunctorialLifts LiftsAlongModels
open CharactersWithLocalConditions (Fld Qb Gal)
open AutomorphicRepresentation (Fam Rep)
open AutomorphicTensorProduct (Isob cf)
namespace Sign

variable {F : Type} [Field F] {k : Fld} {σ : k ≃+* F} {n : ℕ}

theorem matrixAt_eq {J : Qb ≃+* AlgebraicClosure F} (lies : ∀ a : k, J a = algebraMap F _ (σ a)) (c) {ℓ : ℕ} [Fact ℓ.Prime] (ρ : AdicRepresentation F ℓ n) {g} (m : g ∈ Gal k) :
    LGroupGaloisRepresentations.matrixAt c (ρ.comp ((LGroupGaloisRepresentations.gal c).trans (galOf lies)).toMonoidHom) g = (ρ (galOf lies ⟨g, m⟩)).val :=
  (dite_eq_left m).trans (congrArg (fun y => (ρ (galOf lies y)).val) ((LGroupGaloisRepresentations.gal c).apply_symm_apply _))

theorem forms_iff [NumberField k] {K : Type} [Field K] {k' : Fld} {σ' : k' ≃+* K} {J : Qb ≃+* AlgebraicClosure F} {J' : Qb ≃+* AlgebraicClosure K}
    (lies : ∀ a : k, J a = algebraMap F _ (σ a)) (lies' : ∀ a : k', J' a = algebraMap K _ (σ' a))
    (le : k ≤ k') (d : k.relfinrank k' = 2) {res : Γ K →* Γ F} (key : ∀ g, res (galOf lies' g) = galOf lies ⟨g, CharactersWithLocalConditions.Gal_anti le g.2⟩) {s : Gal k} (ns : s.1 ∉ Gal k')
    {ℓ : ℕ} [Fact ℓ.Prime] {ρ : AdicRepresentation K ℓ n} {μ : AdicRepresentation F ℓ 1} {P : CharactersWithLocalConditions.G → Matrix ..} {Q : CharactersWithLocalConditions.G → Matrix ..} (p : ∀ {g} m, P g = (ρ (galOf lies' ⟨g, m⟩)).val) (q : ∀ {g} m, Q g = (μ (galOf lies ⟨g, m⟩)).val) (e : ℤ) (X : Matrix (Fin n) (Fin n) (PadicAlgCl ℓ)) :
    (∀ g ∈ Gal k', (P g)ᵀ * X * P (s.1 * g * s.1⁻¹) = (Q g).det • X) ∧ (Q s).det • Xᵀ = e • (X * P (s.1 * s.1)) ↔
    (∀ g g', res g' = galOf lies s * res g * (galOf lies s)⁻¹ → (ρ g).valᵀ * X * (ρ g').val = (μ (res g)).val.det • X) ∧
      ∀ g, res g = galOf lies s * galOf lies s → (μ (galOf lies s)).val.det • Xᵀ = e • (X * (ρ g).val) := by
  have ix (a b : Gal k) : a.1 * b.1 ∈ Gal k' ↔ (a.1 ∈ Gal k' ↔ b.1 ∈ Gal k') := Subgroup.mul_mem_iff_of_index_two ((LGroupGaloisRepresentations.LGroupRepresentations.index_eq le).trans d) (a := a) (b := b)
  have cj (g : Gal k') : s.1 * g * s.1⁻¹ ∈ Gal k' :=
    (ix ⟨_, mul_mem s.2 (CharactersWithLocalConditions.Gal_anti le g.2)⟩ ⟨_, inv_mem s.2⟩).2 (iff_of_false (mt (mul_mem_cancel_right g.2).1 ns) (mt inv_mem_iff.1 ns))
  have sq := (ix s s).2 .rfl
  simp only [(galOf lies').surjective.forall, key, ← map_inv, ← map_mul, EmbeddingLike.apply_eq_iff_eq, Subtype.ext_iff]
  refine and_congr (Subtype.forall'.trans (forall_congr' fun g => ?_)) ?_
  · rw [p g.2, p (cj g), q (CharactersWithLocalConditions.Gal_anti le g.2)]
    exact ⟨fun w g' v => (Subtype.ext v : g' = ⟨_, cj g⟩) ▸ w, fun w => w _ rfl⟩
  · rw [p sq, q s.2]
    exact ⟨fun w g v => (Subtype.ext v : g = ⟨_, sq⟩) ▸ w, fun w => w _ rfl⟩

variable [NumberField F] [NumberField k] {ψ : Fam F n} {A : Isob k}

theorem finrank_wt (h : Has σ ψ A) (τ l u) : Module.finrank ℂ (CompletedLFunctionResults.wt (ψ.inf τ) l u) = (BaseChangeAndInduction.pE A (τ.comp σ.toRingHom)).count (l, u) := by
  have W := ArchimedeanWeilGroup.wAll
  have i : ComplexEmbedding.IsReal τ ↔ (InfinitePlace.mk (τ.comp σ.toRingHom)).IsReal :=
    (ComplexEmbedding.isReal_comp_iff (f := σ)).symm.trans InfinitePlace.isReal_mk_iff.symm
  obtain ⟨b, x, y, w, e⟩ : ∃ b x y, ArchimedeanLanglandsParameter.IsOrderedWeightBasis (n := n) (ψ.inf τ) b x y ∧ BaseChangeAndInduction.pE A (τ.comp σ.toRingHom) = Finset.univ.val.map fun a => (x a, y a) := by
    rw [← Model.atEm_family transfers_holds.2.1]
    by_cases c : (InfinitePlace.mk (τ.comp σ.toRingHom)).IsReal
    · obtain ⟨b, x, y, _, _, _, _, _, w, _⟩ := CompletedLFunctionTheory.RealBlockParameter.par_of W (i.2 c) _ _ ((h.2 τ).1 c)
      rw [AdmissibleField.In.atEm, dite_eq_left c]
      exact ⟨b, x, y, w, (W.w3e.2.2.2 F τ _ _ n b x y w).1 _ ((h.2 τ).1 c)⟩
    · have hc := (h.2 τ).2 c
      generalize AdmissibleField.In.atEm (Model.family A) (τ.comp σ.toRingHom) = φ at hc
      have hd : φ.card = n := by
        have h1 := (W.w4a F τ _ _ _ hc).2.1
        rw [W.w5.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 φ] at h1
        simpa using h1
      have hs : ArchimedeanWeilGroup.IsStandardComplexParameter (n := n) (fun _ => True) φ := hd ▸ W.w3e.2.1 φ
      obtain ⟨b, x, y, w, -⟩ := ((W.w3 F τ _ _ n).2 (mt i.1 c) _).2 ⟨φ, hs, hc⟩
      exact ⟨b, x, y, w, (W.w3e.2.2.2 F τ _ _ n b x y w).2 φ hc⟩
  rw [CompletedLFunctionTheory.ContragredientOnModels.fr_wt w Finset.univ l u fun _ _ => Finset.mem_univ _, e, Multiset.count_map, Finset.card_def, Finset.filter_val]
  refine congrArg Multiset.card (Multiset.filter_congr fun _ _ => ?_)
  exact eq_comm

variable {x ε rec} (L : LocalCorrespondence.IsLocalLanglandsData x ε rec)
include L

theorem cusp (σ : k ≃+* F) {π : Rep F n} (c : π.Cuspidal) (r : π.Rec rec ψ) : ∃ π₀, Has σ ψ {cf π₀ c.1} ∧ (π.Unitary → π₀.Unitary) :=
  (((forms L σ).bijection n).2 π c).exists.imp fun π₀ a => have o := (forms L σ).cuspidal n c.1 π₀ π a; ⟨(o.parameters ψ).1 r, o.unitary.1⟩

theorem part_mem {η : Fam F 1} {ξ} (e : Has σ η (LocalLanglandsTheory.isobaricOfHecke ξ)) (h : Has σ ψ A) : IsPart rec η ψ ↔ cf ξ.cusp one_pos ∈ A := (part_iff L e h).trans Multiset.singleton_le

end Sign
end SectionsAndComplements.Close.Gq
