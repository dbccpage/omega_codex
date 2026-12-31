import Gln.ZilberPink.SiegelEffective.AtypicalForm.Statement
set_option autoImplicit false

namespace SiegelEffective.X
open SiegelZilberPink
variable {g : ℕ} {𝓕 : Set (Pt g → ℂ)} {Γ : Subgroup (Sp g)}

theorem chains_bdd (h : Sound 𝓕 Γ) (W : Set (Pt g)) : BddAbove (chains 𝓕 W) :=
  h.2.2.1.bddAbove.mono (by
    rintro _ ⟨c, c1, c2⟩
    refine ⟨c, c1, fun i => ⟨(c2 i).1, ?_⟩⟩
    obtain ⟨T, -, e⟩ := (c2 i).1.1
    rw [e]; exact Set.sep_subset _ _)

theorem dim_mono (h : Sound 𝓕 Γ) (W W' : Set (Pt g)) (s : W ⊆ W') : dim 𝓕 W ≤ dim 𝓕 W' :=
  csSup_le_csSup' (chains_bdd h W') fun _ ⟨c, c1, c2⟩ => ⟨c, c1, fun i => ⟨(c2 i).1, (c2 i).2.trans s⟩⟩

theorem dim_lt (h : Sound 𝓕 Γ) (W W' : Set (Pt g)) (hW : Subvariety 𝓕 W) (hW' : Subvariety 𝓕 W') (s : W ⊂ W') :
    dim 𝓕 W < dim 𝓕 W' := by
  obtain ⟨c, c1, c2⟩ : dim 𝓕 W ∈ chains 𝓕 W := Nat.sSup_mem
    ⟨0, fun _ => W, Subsingleton.strictMono (α := Fin 1) _, fun _ => ⟨hW, subset_rfl⟩⟩ (chains_bdd h W)
  refine le_csSup (chains_bdd h W') ⟨Fin.snoc c W', Fin.strictMono_iff_lt_succ.2 fun i => ?_, fun i => ?_⟩
  · induction i using Fin.lastCases with
    | last => rw [Fin.succ_last, Fin.snoc_castSucc, Fin.snoc_last]; exact (c2 _).2.trans_ssubset s
    | cast i => rw [Fin.succ_castSucc, Fin.snoc_castSucc, Fin.snoc_castSucc]; exact c1 Fin.castSucc_lt_succ
  · induction i using Fin.lastCases with
    | last => rw [Fin.snoc_last]; exact ⟨hW', subset_rfl⟩
    | cast i => rw [Fin.snoc_castSucc]; exact ⟨(c2 i).1, (c2 i).2.trans s.subset⟩

theorem defect_le_of_subset_special {W T : Set (Pt g)} (hT : Special Γ T) (hWT : W ⊆ T) :
    defect 𝓕 Γ W ≤ (dim 𝓕 T : ℤ) - dim 𝓕 W := by
  unfold defect
  have h : sInf {n | ∃ S, Special Γ S ∧ W ⊆ S ∧ dim 𝓕 S = n} ≤ dim 𝓕 T :=
    Nat.sInf_le ⟨T, hT, hWT, rfl⟩
  omega

theorem exists_least_special_defect_eq
    (hmono : ∀ W W', W ⊆ W' → dim 𝓕 W ≤ dim 𝓕 W')
    (hleast : ∀ W, Subvariety 𝓕 W → ∃ S, IsLeast {S | Special Γ S ∧ W ⊆ S} S) {W : Set (Pt g)}
    (hW : Subvariety 𝓕 W) :
    ∃ T, Special Γ T ∧ W ⊆ T ∧ (∀ T', Special Γ T' → W ⊆ T' → T ⊆ T') ∧
      defect 𝓕 Γ W = (dim 𝓕 T : ℤ) - dim 𝓕 W := by
  obtain ⟨T, ⟨hT, hWT⟩, hlow⟩ := hleast W hW
  refine ⟨T, hT, hWT, fun T' h₁ h₂ => hlow ⟨h₁, h₂⟩, ?_⟩
  unfold defect
  have hne : ({n | ∃ S, Special Γ S ∧ W ⊆ S ∧ dim 𝓕 S = n} : Set ℕ).Nonempty :=
    ⟨_, T, hT, hWT, rfl⟩
  obtain ⟨S, hS, hWS, hSn⟩ := Nat.sInf_mem hne
  have h₁ : sInf {n | ∃ S, Special Γ S ∧ W ⊆ S ∧ dim 𝓕 S = n} ≤ dim 𝓕 T :=
    Nat.sInf_le ⟨T, hT, hWT, rfl⟩
  have h₂ : dim 𝓕 T ≤ dim 𝓕 S := hmono _ _ (hlow ⟨hS, hWS⟩)
  have h₃ : sInf {n | ∃ S, Special Γ S ∧ W ⊆ S ∧ dim 𝓕 S = n} = dim 𝓕 T := by omega
  rw [h₃]

theorem cover (h : Sound 𝓕 Γ) {S V : Set (Pt g)} (hS : Special Γ S) (hVS : V ⊆ S) :
    ∀ W, Atypical 𝓕 Γ S V W → ∃ Q, (Optimal 𝓕 Γ V Q ∧ Atypical 𝓕 Γ S V Q) ∧ W ⊆ Q := by
  have hmono := dim_mono h
  have hlt := dim_lt h
  rintro W ⟨T, hT, -, hWmax, hdim⟩
  have hW : Subvariety 𝓕 W := hWmax.prop.1
  have hWV : W ⊆ V := fun x hx => (hWmax.prop.2 hx).1
  have hWT : W ⊆ T := fun x hx => (hWmax.prop.2 hx).2
  have hδW : defect 𝓕 Γ W < (dim 𝓕 S : ℤ) - dim 𝓕 V := by
    have := defect_le_of_subset_special (𝓕 := 𝓕) hT hWT
    omega
  set D : Set ℕ := {d | ∃ W', Subvariety 𝓕 W' ∧ W ⊆ W' ∧ W' ⊆ V ∧
    defect 𝓕 Γ W' ≤ defect 𝓕 Γ W ∧ dim 𝓕 W' = d}
  have hDne : D.Nonempty := ⟨_, W, hW, subset_rfl, hWV, le_rfl, rfl⟩
  have hDbdd : BddAbove D := ⟨dim 𝓕 V, by
    rintro _ ⟨W', -, -, hW'V, -, rfl⟩
    exact hmono _ _ hW'V⟩
  obtain ⟨U, hU, hWU, hUV, hδU, hdU⟩ := Nat.sSup_mem hDne hDbdd
  have hopt : Optimal 𝓕 Γ V U := by
    refine ⟨hU, hUV, fun U' hU' hUU' hU'V => ?_⟩
    by_contra hcon
    rw [not_lt] at hcon
    have hmem : dim 𝓕 U' ∈ D := ⟨U', hU', hWU.trans hUU'.subset, hU'V, hcon.trans hδU, rfl⟩
    have h₁ := le_csSup hDbdd hmem
    have h₂ := hlt _ _ hU hU' hUU'
    omega
  obtain ⟨T', hT', hUT', hleast, hδT'⟩ := exists_least_special_defect_eq hmono h.2.2.2 hU
  refine ⟨U, ⟨hopt, T', hT', hleast S hS (hUV.trans hVS),
    ⟨⟨hU, Set.subset_inter hUV hUT'⟩, ?_⟩, ?_⟩, hWU⟩
  · rintro Y ⟨hY, hYVT⟩ hUY
    by_contra hYU
    have hss : U ⊂ Y := ⟨hUY, hYU⟩
    have h₁ := hopt.2.2 Y hY hss (hYVT.trans Set.inter_subset_left)
    have h₂ := defect_le_of_subset_special (𝓕 := 𝓕) hT'
      (hYVT.trans Set.inter_subset_right)
    have h₃ := hlt _ _ hU hY hss
    omega
  · omega

theorem boundAt_of {M κ : ℕ} {C : ℕ → ℕ → ℕ}
    (hs : ∀ Γ : Subgroup (Sp g), (∀ γ : Sp g, Cong M γ.1 1 → γ ∈ Γ) → Sound (forms Γ) Γ) (h : Bound g M C κ) :
    BoundAt g M C κ := fun Γ hΓ S V hS hV hVS δ D e K he hK hc => by
  obtain ⟨f1, f2, f3⟩ := (h Γ hΓ V hV).2 δ D e K he hK hc
  exact ⟨{Q | Optimal (forms Γ) Γ V Q ∧ Atypical (forms Γ) Γ S V Q}, f1.subset fun _ a => a.1,
    le_trans (Nat.cast_le.2 (Set.ncard_le_ncard (fun _ a => a.1) f1)) f2, fun Q a => ⟨a.2, f3 Q a.1⟩,
    cover (hs Γ hΓ) hS hVS⟩

theorem effectiveAt_of (hZ : ZilberPink) (h : Effective) : EffectiveAt := fun g M h0 h1 =>
  boundAt_of (fun Γ hΓ => (hZ g Γ ⟨M, h0, hΓ⟩).1) (h g M h0 h1)

end SiegelEffective.X
