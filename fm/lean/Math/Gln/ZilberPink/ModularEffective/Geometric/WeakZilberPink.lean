import Mathlib
import Gln.ZilberPink.ModularEffective.Defs
import Gln.ZilberPink.Modular.MainTheorems.AxSchanuel
import Gln.ZilberPink.Modular.AxSchanuel.Rank
import Gln.ZilberPink.Modular.Reduction.Main
import Gln.ZilberPink.ModularCurves.JInvariant.Lemmas
import Gln.ZilberPink.Tori.Lemmas
import Gln.ZilberPink.EllipticPowers.TranscendenceDegreeRank
import Gln.ZilberPink.ModularEffective.Geometric.GenericPoint
import Gln.ZilberPink.ModularEffective.Relations.LevelBound

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace ModularEffective.C

open ZilberPinkModularCurves ZilberPinkModular ModularCurvesEffective MvPolynomial
open ZilberPinkTori (td)

noncomputable section

def ModularLevelBound : Prop :=
  ∀ (K : IntermediateField ℚ ℂ), Countable K → ∀ (ι : Type) (δ : ℕ) (ξ : ι → ℂ), 1 ≤ δ →
    (∀ S : Finset ι, AlgebraicIndependent K (fun i : S => ξ i) ∨ HasRelationOfDegreeLe₂ K δ ξ S) → ∀ i a : ι,
      Transcendental K (ξ i) → ∀ N : ℕ, ModRel N (ξ i) (ξ a) → N ≤ δ

def WeakZilberPinkData : Prop :=
  ∀ (n δ : ℕ) (K k : IntermediateField ℚ ℂ) (x : Fin n → ℂ)
    (J T1 I : Finset (Fin n)), K ≤ k → Pos k x J T1 I → 2 ≤ δ →
    ∃ (δ1 : ℕ) (C : IntermediateField ℚ ℂ) (D : Derivation C ℂ ℂ) (t P Q R : Fin n → ℂ)
      (w : Option (Fin n) → ℂ) (a : Fin n → Option (Fin n)) (ξ : Fin n → ℂ),
      δ1 ≤ δ ^ ex n ∧ (∀ z, z ∈ C ↔ D z = 0) ∧ IsAlgClosed C ∧ (∀ c : K, (c : ℂ) ∈ C) ∧
      IsBoundedDeformation K δ1 δ ξ x ∧ ξ = jInvariantOfEisenstein Q R ∧ (∀ i, i ∉ J → D (t i) ≠ 0) ∧ (∀ i, Q i ^ 3 ≠ R i ^ 2) ∧
      (∀ i, D (P i) = D (t i) * (P i ^ 2 - Q i) ∧ D (Q i) = D (t i) * (4 * (P i * Q i - R i)) ∧
        D (R i) = D (t i) * (6 * (P i * R i - Q i ^ 2))) ∧
      (∀ i, i ∈ J → ξ i ∈ C) ∧
      ∀ i, i ∉ J → (∀ b, a i = some b → b ∈ T1 \ I) ∧ t i ∈ IntermediateField.adjoin C {w (a i)}

theorem lev_of (rat : RationalStatement) (log : ModularLogarithms) (phi : EffectiveModularPolynomials) : ModularLevelBound :=
  fun K hK _ _ _ h1 c i a tr N h => @ModularEffective.R.lev' rat log phi K hK _ _ _ h1 c i a tr N h

theorem isBoundedDeformation_mono {K : IntermediateField ℚ ℂ} {n : ℕ} {d d' e : ℕ} {ξ x : Fin n → ℂ} (h : IsBoundedDeformation K d e ξ x)
    (hd : d ≤ d') : IsBoundedDeformation K d' e ξ x := by
  refine ⟨h.1, h.2.1, fun S => (h.2.2 S).imp id fun ⟨G, h1, h2, h3, h4⟩ => ⟨G, h1, h2.trans hd, h3, h4⟩⟩

theorem transc_of {n : ℕ} {K k : IntermediateField ℚ ℂ} (hKk : K ≤ k) {x ξ : Fin n → ℂ} {d e : ℕ}
    (h : IsBoundedDeformation K d e ξ x) {i : Fin n} (hi : ¬ IsAlgebraic k (x i)) : Transcendental K (ξ i) := by
  rintro ⟨p, hp0, hp⟩
  apply hi
  have h1 : aeval ξ (Polynomial.aeval (X i : MvPolynomial (Fin n) K) p) = 0 := by
    rw [← Polynomial.aeval_algHom_apply, aeval_X]
    exact hp
  have h2 := h.1 _ h1
  rw [← Polynomial.aeval_algHom_apply, aeval_X] at h2
  let φ : K →+* k := IntermediateField.inclusion hKk
  exact alg_mono φ (fun _ => rfl) ⟨p, hp0, h2⟩

theorem rel_of_rk {C : IntermediateField ℚ ℂ} {u v : ℂ} (h : rk C {u, v} ≤ 1) :
    ∃ H : MvPolynomial (Fin 2) C, H ≠ 0 ∧ aeval ![u, v] H = 0 := by
  by_cases huv : u = v
  · refine ⟨X 0 - X 1, ?_, by simp [huv]⟩
    intro h0
    have h2 := congrArg (MvPolynomial.eval (fun j : Fin 2 => if j = 0 then (1 : C) else 0)) h0
    simp at h2
  · by_contra hno
    push Not at hno
    have hind : AlgebraicIndependent C ![u, v] := by
      rw [algebraicIndependent_iff]
      intro H hH
      by_contra h0
      exact hno H h0 hH
    have h1 : (AlgebraicIndependent.matroid C ℂ).Indep {u, v} := by
      rw [AlgebraicIndependent.matroid_indep_iff]
      have := hind.to_subtype_range
      have e : Set.range ![u, v] = {u, v} := by
        ext z
        simp [Matrix.range_cons, Set.mem_insert_iff, eq_comm]
        exact or_comm
      rw [e] at this
      exact this
    have h2 := h1.eRk_eq_encard
    rw [Set.encard_pair huv] at h2
    have h3 : rk C {u, v} = 2 := h2
    rw [h3] at h
    exact absurd h (by decide)

theorem rk_mono_hom {L1 L2 : Type} [Field L1] [Field L2] [Algebra L1 ℂ] [Algebra L2 ℂ] (φ : L1 →+* L2)
    (hφ : ∀ c, algebraMap L2 ℂ (φ c) = algebraMap L1 ℂ c) (A : Set ℂ) : rk L2 A ≤ rk L1 A := by
  obtain ⟨B, hB⟩ := (AlgebraicIndependent.matroid L2 ℂ).exists_isBasis' A
  show (AlgebraicIndependent.matroid L2 ℂ).eRk A ≤ (AlgebraicIndependent.matroid L1 ℂ).eRk A
  rw [← hB.encard_eq_eRk]
  have h1 := hB.indep
  rw [AlgebraicIndependent.matroid_indep_iff] at h1
  have hind : (AlgebraicIndependent.matroid L1 ℂ).Indep B := by
    rw [AlgebraicIndependent.matroid_indep_iff]
    unfold AlgebraicIndepOn at h1 ⊢
    rw [algebraicIndependent_iff] at h1 ⊢
    intro p hp
    have e : (algebraMap L2 ℂ).comp φ = algebraMap L1 ℂ := RingHom.ext hφ
    have h2 := h1 (MvPolynomial.map φ p) (by
      rw [MvPolynomial.aeval_def, MvPolynomial.eval₂_map, e, ← MvPolynomial.aeval_def]
      exact hp)
    exact MvPolynomial.map_injective φ φ.injective (by rw [h2, map_zero])
  exact hind.encard_le_eRk_of_subset hB.subset

theorem rank_bound {n : ℕ} {K C : IntermediateField ℚ ℂ} (hKC : ∀ c : K, (c : ℂ) ∈ C) {J T1 I S : Finset (Fin n)}
    (hIT : I ⊆ T1) (hSJ : Disjoint S J) {t ξ : Fin n → ℂ} {w : Option (Fin n) → ℂ} {a : Fin n → Option (Fin n)}
    (hJC : ∀ i, i ∈ J → ξ i ∈ C)
    (hta : ∀ i, i ∉ J → (∀ b, a i = some b → b ∈ T1 \ I) ∧ t i ∈ IntermediateField.adjoin C {w (a i)})
    (h : (S.card : ℕ∞) + 1 ≤ rk C (Set.range fun i : S => t i) + rk C (Set.range fun i : S => ξ i)) :
    S.card + td K (fun i : J => ξ i) + I.card ≤ T1.card + td K ξ := by
  classical
  let Wf : Finset (Option (Fin n)) := insert none ((T1 \ I).image some)
  have ht1 : rk C (Set.range fun i : S => t i) ≤ (((T1 \ I).card + 1 : ℕ) : ℕ∞) := by
    have hsub : ∀ z ∈ Set.range (fun i : S => t i),
        IsAlgebraic (IntermediateField.adjoin C (w '' (Wf : Set (Option (Fin n))))) z := by
      rintro _ ⟨i, rfl⟩
      have hi : (i : Fin n) ∉ J := fun h => Finset.disjoint_left.mp hSJ i.2 h
      obtain ⟨ha, hti⟩ := hta i hi
      have hw : w (a i) ∈ w '' (Wf : Set (Option (Fin n))) := by
        refine ⟨a i, ?_, rfl⟩
        cases hai : a i with
        | none => simp [Wf]
        | some b => simpa [Wf] using ha b hai
      have hmem : t i ∈ IntermediateField.adjoin C (w '' (Wf : Set (Option (Fin n)))) :=
        IntermediateField.adjoin.mono C _ _ (Set.singleton_subset_iff.mpr hw) hti
      exact isAlgebraic_algebraMap (R := IntermediateField.adjoin C (w '' (Wf : Set (Option (Fin n)))))
        (A := ℂ) ⟨t i, hmem⟩
    have h1 := ZilberPinkModular.S.R1Rank.R1b_holds C ℂ _ _ hsub
    calc rk C (Set.range fun i : S => t i)
        ≤ rk C ((Set.range fun i : S => t i) ∪ w '' (Wf : Set (Option (Fin n)))) :=
          (AlgebraicIndependent.matroid C ℂ).eRk_mono Set.subset_union_left
      _ = rk C (w '' (Wf : Set (Option (Fin n)))) := h1
      _ ≤ (w '' (Wf : Set (Option (Fin n)))).encard := (AlgebraicIndependent.matroid C ℂ).eRk_le_encard _
      _ ≤ (Wf : Set (Option (Fin n))).encard := Set.encard_image_le _ _
      _ = (Wf.card : ℕ∞) := Set.encard_coe_eq_coe_finsetCard _
      _ ≤ (((T1 \ I).card + 1 : ℕ) : ℕ∞) := by
        have h2 : Wf.card ≤ (T1 \ I).card + 1 := by
          refine (Finset.card_insert_le _ _).trans ?_
          rw [Finset.card_image_of_injective _ (Option.some_injective _)]
        exact_mod_cast h2
  set A : Set ℂ := Set.range ξ with hAdef
  set B : Set ℂ := Set.range fun i : J => ξ i with hBdef
  have hBA : A ∪ B = A := Set.union_eq_left.mpr (by rintro _ ⟨j, rfl⟩; exact ⟨j, rfl⟩)
  have hc := ZilberPinkModular.S.R1Rank.R1c_holds K ℂ A B
  rw [hBA] at hc
  have hsub : ∀ z ∈ IntermediateField.adjoin K B, z ∈ C := by
    intro z hz
    have h1 : (IntermediateField.adjoin K B).toSubfield ≤ C.toSubfield := by
      rw [IntermediateField.adjoin_toSubfield]
      apply Subfield.closure_le.mpr
      rintro _ (⟨c, rfl⟩ | ⟨j, rfl⟩)
      · exact hKC c
      · exact hJC j j.2
    exact h1 hz
  let φ : IntermediateField.adjoin K B →+* C :=
    { toFun := fun c => ⟨c, hsub c c.2⟩
      map_one' := rfl
      map_mul' := fun _ _ => rfl
      map_zero' := rfl
      map_add' := fun _ _ => rfl }
  have h2 : rk C A ≤ rk (IntermediateField.adjoin K B) A := rk_mono_hom φ (fun _ => rfl) A
  have h3 : rk C (Set.range fun i : S => ξ i) ≤ rk C A :=
    (AlgebraicIndependent.matroid C ℂ).eRk_mono (by rintro _ ⟨i, rfl⟩; exact ⟨i, rfl⟩)
  have hξ : ((td K ξ : ℕ) : ℕ∞) = rk K A := ZilberPinkTori.P3.coe_trdeg_eq_rank_range ξ
  have hξJ : ((td K (fun i : J => ξ i) : ℕ) : ℕ∞) = rk K B := ZilberPinkTori.P3.coe_trdeg_eq_rank_range _
  have key : ((S.card + 1 + td K (fun i : J => ξ i) : ℕ) : ℕ∞) ≤
      (((T1 \ I).card + 1 + td K ξ : ℕ) : ℕ∞) := by
    have e1 : ((S.card + 1 + td K (fun i : J => ξ i) : ℕ) : ℕ∞) = (S.card : ℕ∞) + 1 + rk K B := by
      push_cast
      rw [hξJ]
    have e2 : (((T1 \ I).card + 1 + td K ξ : ℕ) : ℕ∞) = (((T1 \ I).card + 1 : ℕ) : ℕ∞) + rk K A := by
      push_cast
      rw [hξ]
    rw [e1, e2]
    calc (S.card : ℕ∞) + 1 + rk K B
        ≤ rk C (Set.range fun i : S => t i) + rk C (Set.range fun i : S => ξ i) + rk K B := add_le_add h le_rfl
      _ ≤ (((T1 \ I).card + 1 : ℕ) : ℕ∞) + rk (IntermediateField.adjoin K B) A + rk K B :=
          add_le_add (add_le_add ht1 (h3.trans h2)) le_rfl
      _ = (((T1 \ I).card + 1 : ℕ) : ℕ∞) + rk K A := by
          rw [hc]
          ring
  have key' : S.card + 1 + td K (fun i : J => ξ i) ≤ (T1 \ I).card + 1 + td K ξ := by exact_mod_cast key
  have hsd : (T1 \ I).card = T1.card - I.card := Finset.card_sdiff_of_subset hIT
  have hle : I.card ≤ T1.card := Finset.card_le_card hIT
  omega

theorem weakZilberPink_of_modularLevelBound (hL : ModularLevelBound) (hW : WeakZilberPinkData) (hrat : RationalStatement) : ZilberPinkAuxStatement := by
  intro n δ K k x J T1 I hKk pos hδ
  classical
  have hKc : Countable K := by
    have := pos.cnt
    exact Function.Injective.countable (f := fun c : K => (⟨c, hKk c.2⟩ : k))
      (fun a b h => Subtype.ext (congrArg (fun z : k => (z : ℂ)) h))
  obtain ⟨δ1, C, D, t, P, Q, R, w, a, ξ, hδ1e, hCD, hCac, hKC, hDfm, hξ, hDt, hQR, hRam, hJC, hta⟩ :=
    hW n δ K k x J T1 I hKk pos hδ
  have hDfm' : IsBoundedDeformation K (δ ^ ex n) δ ξ x := isBoundedDeformation_mono hDfm hδ1e
  refine ⟨ξ, hDfm', ?_, ?_⟩
  · intro i a' N hi h
    have hi' : ¬ IsAlgebraic k (x i) := fun h' => hi ((pos.mem i).mpr h')
    exact hL K hKc (Fin n) (δ ^ ex n) ξ (Nat.one_le_pow _ _ (by omega)) hDfm'.2.2 i a'
      (transc_of hKk hDfm' hi') N h
  · intro S hSJ hun
    by_cases hS : S = ∅
    · subst hS
      have h1 : td K (fun i : J => ξ i) ≤ td K ξ :=
        EllipticPowers.TranscendenceDegreeRank.trdeg_le_of_isAlgebraic _ _ fun j => isAlgebraic_algebraMap (R := IntermediateField.adjoin K (Set.range ξ))
          (A := ℂ) ⟨ξ j, IntermediateField.subset_adjoin _ _ ⟨j, rfl⟩⟩
      have h2 : I.card ≤ T1.card := Finset.card_le_card pos.sub
      simp only [Finset.card_empty]
      omega
    · have hne : Nonempty S := by
        obtain ⟨i, hi⟩ := Finset.nonempty_iff_ne_empty.mpr hS
        exact ⟨⟨i, hi⟩⟩
      have hnJ : ∀ i ∈ S, i ∉ J := fun i hi hiJ => Finset.disjoint_left.mp hSJ hi hiJ
      have hconst : ∀ f : ℂ, D f = 0 → ∃ c : C, algebraMap C ℂ c = f := fun f hf =>
        ⟨⟨f, (hCD f).mpr hf⟩, rfl⟩
      have hA := ZilberPinkModular.Final.axSchanuelModularJ_holds C ℂ D hconst S (fun i : S => t i) (fun i => P i) (fun i => Q i) (fun i => R i)
        (fun i => hDt i (hnJ i i.2)) (fun i => hQR i) (fun i => hRam i)
      rcases hA with hrk | ⟨i, k', hik, ht2, hx2⟩
      · apply rank_bound hKC pos.sub hSJ hJC hta
        have e : (jInvariantOfEisenstein (fun i : S => Q i) (fun i : S => R i)) = fun i : S => ξ i := by
          funext i
          rw [hξ]
          rfl
        rw [e] at hrk
        simpa using hrk
      · exfalso
        obtain ⟨H, hH0, hH⟩ := rel_of_rk ht2
        obtain ⟨G, hG0, hG⟩ := rel_of_rk hx2
        have hR := hrat C D ![t i, t k'] ![P i, P k'] ![Q i, Q k'] ![R i, R k'] H G
          (fun j => by
            fin_cases j
            · exact ⟨hDt i (hnJ i i.2), hQR i, (hRam i).1, (hRam i).2.1, (hRam i).2.2⟩
            · exact ⟨hDt k' (hnJ k' k'.2), hQR k', (hRam k').1, (hRam k').2.1, (hRam k').2.2⟩)
          hH0 hG0 (by simpa using hH) (by
            have e : jInvariantOfEisenstein ![Q i, Q k'] ![R i, R k'] = ![jInvariantOfEisenstein Q R i, jInvariantOfEisenstein Q R k'] := by
              funext j
              fin_cases j <;> rfl
            rw [e]
            exact hG)
        obtain ⟨N, -, hN⟩ := hR
        have e0 : jInvariantOfEisenstein ![Q i, Q k'] ![R i, R k'] 0 = ξ i := by rw [hξ]; rfl
        have e1 : jInvariantOfEisenstein ![Q i, Q k'] ![R i, R k'] 1 = ξ k' := by rw [hξ]; rfl
        rw [e0, e1] at hN
        exact hun i i.2 k' k'.2 (fun h => hik (Subtype.ext h)) N hN

theorem weakZilberPink_of_weakZilberPinkData (hW : DifferentialDeformationProperty → ModularLogarithms → WeakZilberPinkData) : DifferentialDeformationProperty → RationalStatement → ModularLogarithms → EffectiveModularPolynomials → ZilberPinkAuxStatement :=
  fun d r l p => weakZilberPink_of_modularLevelBound (lev_of r l p) (hW d l) r

end

end ModularEffective.C
