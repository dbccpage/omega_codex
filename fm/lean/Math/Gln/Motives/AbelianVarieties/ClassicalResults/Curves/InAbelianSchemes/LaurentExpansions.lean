import Gln.Motives.AbelianVarieties.ClassicalResults.Curves.InAbelianSchemes.ChartChange

noncomputable section
namespace AbelianMotives.ClassicalResults₂.Cv
open MvPolynomial ShtukaTheory.Abelian

variable {R : Type} [CommRing R] {g n : ℕ} {M : Pre R n}

theorem hasExpansions_of (hM : M.IsModel g) (hN : LNakayama) (hB : RepBasic M) (hF : PencilFinite M g) (hE : PencilEtale M g)
    (hX : PencilExpand M g) : HasExpansions M g := by
  intro s K _ _ φ N hu A
  obtain ⟨A'⟩ := hB.nonempty φ s.τ (Empty.elim : Empty → V n R) N hu
  obtain ⟨h, hh, he⟩ := (hE _ _ _ s.pencil.symm K φ N hu).1 A'
  obtain ⟨hfin, H⟩ := hN K A'.B _ (A'.tu s.σ s.υ) h ((hF _ _ _ s.pencil.symm K φ N hu).1 A') hh he
  obtain ⟨e, -, -, -, -, hov⟩ := hB.overlap A A'
  let q := (Finite.equivFin {χ : A'.B →ₐ[K] K // ∀ k, χ (A'.tu s.σ s.υ k) = 0}).symm
  choose b hb1 hb2 hb3 using fun i => (hX _ _ _ s.pencil.symm K φ N hu K).1 A' (q i).1.toRingHom (q i).2
  obtain ⟨b', hb'⟩ := expansions_chart_change (A.tu s.τ s.υ) (A'.tu s.σ s.υ) e
    ((hov s.τ).trans (by rw [A'.fn_self]; exact map_one _))
    (fun k hk => by
      obtain ⟨l, rfl⟩ := Option.ne_none_iff_exists'.1 hk
      exact hov (s.υ l)) H b
    (fun i j hij => q.injective (Subtype.ext (AlgHom.ext fun a =>
      RingHom.congr_fun ((hb1 i).symm.trans (hij.trans (hb1 j))) a)))
    hb2 (fun i c => (hb3 i c).trans (congrArg _ ((q i).1.commutes c)))
  refine ⟨_, b', Nat.pos_of_ne_zero fun h0 => ?_, hb'⟩
  obtain ⟨P, hP, hs⟩ := hb'.rank fun _ => 1
  obtain ⟨i, hi⟩ := Function.ne_iff.1 hP
  rw [Finset.sum_eq_single i (fun j _ hj => (hj (Fin.ext (by omega))).elim) (fun h => (h (Finset.mem_univ _)).elim),
    mul_one] at hs
  obtain ⟨χ, h1, h2, h3⟩ := hM.exists_origin s (Empty.elim : Empty → _) (fun k => k.elim) A
  obtain ⟨β, -, h5, h6⟩ := (hX _ _ _ s.pencil K φ N hu K).1 A χ fun k => by
    cases k with
    | none => exact h2
    | some k => exact h3 k
  have h7 : β.comp (aeval (R := K) (A.tu s.τ s.υ)).toRingHom = coeToMvPowerSeries.ringHom := by
    refine ringHom_ext (fun c => ?_) fun k => ?_
    · have : χ (algebraMap K _ c) = c := RingHom.congr_fun h1 c
      simp [h6, this]
    · simp [h5]
  have h8 : β (aeval (A.tu s.τ s.υ) (P i)) = (P i : MvPowerSeries _ K) := RingHom.congr_fun h7 (P i)
  rw [hs, map_zero] at h8
  exact hi (coe_eq_zero_iff.1 h8.symm)

end AbelianMotives.ClassicalResults₂.Cv
