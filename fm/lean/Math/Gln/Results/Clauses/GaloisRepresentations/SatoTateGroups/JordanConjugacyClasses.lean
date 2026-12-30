import Gln.Results.Clauses.GaloisRepresentations.SatoTateLaw.MixedRepresentations

set_option autoImplicit false

open Topology MulAction Matrix

namespace MainClauses.ArithmeticGeometry.Name
namespace Big
open MainClauses.ArithmeticGeometry.SatoTateMaximalCompact

theorem jordan {Q : Type} [Group Q] [Finite Q] (A : Subgroup Q) (h : ∀ g, ∃ c, c * g * c⁻¹ ∈ A) (t : Q) : t ∈ A := by
  classical
  by_contra ht
  have := Fintype.ofFinite Q
  have : ∀ g : Q, Fintype (fixedBy (Q ⧸ A) g) := fun _ => Fintype.ofFinite _
  have : Fintype (Quotient (orbitRel Q (Q ⧸ A))) := Fintype.ofFinite _
  have le : Fintype.card (Quotient (orbitRel Q (Q ⧸ A))) ≤ 1 :=
    Fintype.card_le_one_iff_subsingleton.2 ((pretransitive_iff_subsingleton_quotient Q (Q ⧸ A)).1 inferInstance)
  have pos (g : Q) : 1 ≤ Fintype.card (fixedBy (Q ⧸ A) g) := by
    obtain ⟨c, hc⟩ := h g
    have e : ((c⁻¹ : Q) : Q ⧸ A) = ((g * c⁻¹ : Q) : Q ⧸ A) := QuotientGroup.eq.2 (by rwa [inv_inv, ← mul_assoc])
    exact Fintype.card_pos_iff.2 ⟨⟨((c⁻¹ : Q) : Q ⧸ A), e.symm⟩⟩
  have lt : 1 < Fintype.card (fixedBy (Q ⧸ A) (1 : Q)) :=
    Fintype.one_lt_card_iff.2 ⟨⟨((1 : Q) : Q ⧸ A), one_smul Q _⟩, ⟨(t : Q ⧸ A), one_smul Q _⟩, fun e =>
      ht (by simpa only [inv_one, one_mul] using QuotientGroup.eq.1 (congrArg Subtype.val e))⟩
  have s := Finset.sum_lt_sum (s := Finset.univ) (fun g _ => pos g) ⟨1, Finset.mem_univ _, lt⟩
  rw [sum_card_fixedBy_eq_card_orbits_mul_card_group, Finset.sum_const, Finset.card_univ, smul_eq_mul, mul_comm] at s
  exact absurd (Nat.mul_le_mul_right _ le) (not_le.2 s)

theorem mem_of_dense {Γ : Type} [Group Γ] [TopologicalSpace Γ] [IsTopologicalGroup Γ] [CompactSpace Γ]
    (basis : ∀ O ∈ 𝓝 (1 : Γ), ∃ V : Subgroup Γ, V.Normal ∧ IsOpen (V : Set Γ) ∧ (V : Set Γ) ⊆ O) (A : Subgroup Γ) (cl : IsClosed (A : Set Γ))
    {F : Set Γ} (d : Dense F) (h : ∀ φ ∈ F, ∃ c, c * φ * c⁻¹ ∈ A) (g : Γ) : g ∈ A := by
  by_contra ne
  have left (x : Γ) : Continuous fun v => x * v := continuous_const.mul continuous_id
  obtain ⟨V, nV, oV, sub⟩ := basis _ ((cl.isOpen_compl.preimage (left g)).mem_nhds (show g * 1 ∉ A by rwa [mul_one]))
  have := V.quotient_finite_of_isOpen oV
  obtain ⟨a, ha, e⟩ := jordan (A.map (QuotientGroup.mk' V)) (fun q => by
    obtain ⟨x, rfl⟩ := QuotientGroup.mk_surjective q
    obtain ⟨φ, hφ, m⟩ := d.exists_mem_open (oV.preimage (left x⁻¹)) ⟨x, show x⁻¹ * x ∈ V by rw [inv_mul_cancel]; exact one_mem V⟩
    obtain ⟨c, hc⟩ := h φ hφ
    have e : (x : Γ ⧸ V) = φ := QuotientGroup.eq.2 m
    exact ⟨c, _, hc, by rw [e]; rfl⟩) g
  have m : g⁻¹ * a ∈ V := QuotientGroup.eq.1 e.symm
  exact sub m (show g * (g⁻¹ * a) ∈ A by rwa [mul_inv_cancel_left])

theorem into {n : ℕ} {H K : Subgroup (GL (Fin n) ℂ)} (aH : IsAlg H) (gd : IsGood H K) (g : GL (Fin n) ℂ) :
    ∃ s : GL (Fin n) ℂ, FontaineMazurTheory.SatoTate.IsUnitaryPart g.val s.val ∧ (s ∈ H → ∃ h ∈ H, h * s * h⁻¹ ∈ K) := by
  have cH : IsClosed (H : Set (GL (Fin n) ℂ)) := (Set.Subset.antisymm aH (subset_zariskiClosureGL _)) ▸ zariskiClosureProperties_holds.isClosed _
  obtain ⟨s, u⟩ := st_part.unit (ψ := fun α => α / ‖α‖) g fun α ne => by simp [ne]
  refine ⟨s, u, fun hs => ?_⟩
  obtain ⟨h, hh, mem⟩ := gd.into _ (Subgroup.topologicalClosure_minimal _ ((Subgroup.zpowers_le).2 hs) cH)
    (st_part.compact (ψ := fun α => α / ‖α‖) g s (fun α ne => by simp [ne]) u)
  exact ⟨h, hh, mem s (Subgroup.le_topologicalClosure _ (Subgroup.mem_zpowers s))⟩

theorem fibre {X Γ : Type} [Group X] [TopologicalSpace X] [Group Γ] [TopologicalSpace Γ] [IsTopologicalGroup Γ] (cpt : CompactSpace Γ)
    (basis : ∀ O ∈ 𝓝 (1 : Γ), ∃ V : Subgroup Γ, V.Normal ∧ IsOpen (V : Set Γ) ∧ (V : Set Γ) ⊆ O) {N : Subgroup (X × Γ)} (cN : IsClosed (N : Set (X × Γ)))
    {K : Subgroup X} (cK : IsCompact (K : Set X)) {F : Set Γ} (d : Dense F) (W : Γ → X → Prop)
    (key : ∀ φ ∈ F, ∃ s h η, W φ s ∧ (s, φ) ∈ N ∧ (h, η) ∈ N ∧ h * s * h⁻¹ ∈ K) :
    ∃ G : Subgroup (K × Γ), (∀ x g, (x, g) ∈ G ↔ (x.val, g) ∈ N) ∧ IsClosed (G : Set (K × Γ)) ∧ (∀ g, ∃ x, (x, g) ∈ G) ∧
      ∀ φ ∈ F, ∃ x, (x, φ) ∈ G ∧ ∃ y, (y, 1) ∈ N ∧ W φ (y * x * y⁻¹) := by
  have : CompactSpace K := isCompact_iff_compactSpace.1 cK
  let G : Subgroup (K × Γ) := N.comap (K.subtype.prodMap (MonoidHom.id _))
  have cG : IsClosed (G : Set (K × Γ)) := cN.preimage (continuous_subtype_val.prodMap continuous_id)
  have cA : IsClosed ((G.map (MonoidHom.snd K Γ) : Subgroup Γ) : Set Γ) := isClosedMap_snd_of_compactSpace (G : Set (K × Γ)) cG
  have right (g : Γ) : ∃ x, (x, g) ∈ G := by
    obtain ⟨u, hu, e⟩ := mem_of_dense basis _ cA d (fun φ f => by
      obtain ⟨s, h, η, -, hs, hη, mK⟩ := key φ f
      have m : (h * s * h⁻¹, η * φ * η⁻¹) ∈ N := mul_mem (mul_mem hη hs) (inv_mem hη)
      exact ⟨η, (⟨_, mK⟩, η * φ * η⁻¹), m, rfl⟩) g
    exact ⟨u.1, e ▸ hu⟩
  refine ⟨G, fun _ _ => Iff.rfl, cG, right, fun φ f => ?_⟩
  obtain ⟨s, h, η, u, hs, hη, mK⟩ := key φ f
  obtain ⟨κ, hκ⟩ := right η
  have hκ' : (κ.val, η) ∈ N := hκ
  have m1 : (κ.val⁻¹ * (h * s * h⁻¹) * κ.val, η⁻¹ * (η * φ * η⁻¹) * η) ∈ N :=
    mul_mem (mul_mem (inv_mem hκ') (mul_mem (mul_mem hη hs) (inv_mem hη))) hκ'
  have m2 : (h⁻¹ * κ.val, η⁻¹ * η) ∈ N := mul_mem (inv_mem hη) hκ'
  rw [show η⁻¹ * (η * φ * η⁻¹) * η = φ by group] at m1
  rw [inv_mul_cancel] at m2
  refine ⟨⟨κ.val⁻¹ * (h * s * h⁻¹) * κ.val, mul_mem (mul_mem (inv_mem κ.2) mK) κ.2⟩, m1, h⁻¹ * κ.val, m2, ?_⟩
  have e : h⁻¹ * κ.val * (κ.val⁻¹ * (h * s * h⁻¹) * κ.val) * (h⁻¹ * κ.val)⁻¹ = s := by group
  exact e.symm ▸ u

end Big
end MainClauses.ArithmeticGeometry.Name
