import Gln.GaussianModel.FormsAsCovers.ShtukaSquare.Skoda.Square.Defs
import Gln.GaussianModel.FormsAsCovers.ShtukaSquare.Flatness.Modules

noncomputable section
namespace FormsAsCovers.Blur.Skoda
open GaussianFoundations.Laurent QuaternionForms Grand Grand.Place Filter
open Grand.Variety hiding Ambient
open scoped ENNReal

theorem len_map {K Λ V : Type} [OpField K] [Ring Λ] [AddCommGroup V] [Module Λ V] (G : Gauge Λ) (ρ : K →+* Module.End Λ V) {X : Submodule Λ V}
    (stable : ∀ c, ∀ ξ ∈ X, ρ c ξ ∈ X) (fin : G X ⊥ ≠ ∞) (c : K) : G (X.map (ρ c)) ⊥ = .ofReal ‖c‖ * G X ⊥ := by
  have k := len_range (V := X) G (by simpa) ⟨⟨⟨fun c => (ρ c).restrict (stable c), by ext; simp⟩, fun _ _ => by ext; simp⟩, by ext; simp, fun _ _ => by ext; simp⟩ c
  have e : ((ρ c).restrict (stable c)).range.map X.subtype = X.map (ρ c) := by ext; simpa using fun x m e => e ▸ stable c x m
  rw [G.top_bot_subtype, ← G.map_eq X.injective_subtype, Submodule.map_bot] at k
  rw [← ENNReal.toReal_eq_toReal_iff' (ne_top_of_le_ne_top fin (G.mono_left (Submodule.map_le_iff_le_comap.2 (stable c)))) (by finiteness), ← e]
  simpa using k

theorem hasStages {K F : Type} [OpField K] [OpField F] [Consts K F] [Serves K F] {κ} {Z : Submodule (Values K)ᵐᵒᵖ (Variety.Ambient K F iteratedPairUltrafilter κ)} (fg : Z.FG)
    (stable : ∀ c : ℕ → K, ∀ ξ ∈ Z, UltraPower.mk late (coeff F c) • ξ ∈ Z) (large : 1 ≤ Rk Z ⊥) : HasStages K F Rk Z := by
  intro L _ j α _ X le const
  have fin : Rk Z ⊥ ≠ ∞ := Rk_ne_top fg _
  let A := Module.toModuleEnd (Values K)ᵐᵒᵖ (Variety.Ambient K F iteratedPairUltrafilter κ) (S := UltraPower F late)
  have comp (a b) (Y : Submodule _ _) : (Y.map (A b)).map (A a) = Y.map (A (a * b)) := by rw [map_mul, Module.End.mul_eq_comp, Submodule.map_comp]
  let ι := emb (UltraPower K late) (UltraPower F late)
  obtain ⟨M, M₀, M₁⟩ : ∃ M : Option α → _, M none = Z ∧ ∀ P, M (some P) = X P := ⟨(·.elim Z X), rfl, fun _ => rfl⟩
  replace le : ∀ P, M P ≤ Z := Option.forall.2 ⟨M₀.le, fun P => M₁ P ▸ le P⟩
  replace const (P c) : (M P).map (A (ι c)) ≤ M P := by
    obtain ⟨c, rfl⟩ := UltraPower.mk_surjective late c
    rw [emb_mk, Submodule.map_le_iff_le_comap]
    cases P; exacts [M₀ ▸ stable c, M₁ _ ▸ const _ c]
  have V : 1 ≤ (Rk Z ⊥).toReal := ENNReal.toReal_mono fin large
  obtain ⟨e, -, rank⟩ := exists_idempotent (R := UltraPower K late) (by positivity) (inv_le_one_of_one_le₀ V)
  have odd (c) : ι (od c) = od (ι c) := map_move _ ι (map_smul ι) c
  let Good (Y : Submodule _ _) := Y ≤ Z ∧ ∀ c, Y.map (A (ι (od c))) ≤ Y
  have len {Y} (h : Good Y) : Rk (Y.map (A (ι (od e)))) ⊥ = Rk Y ⊥ / Rk Z ⊥ :=
    (len_map Rk (A.comp (ι.toRingHom.comp od)) (fun c => Submodule.map_le_iff_le_comap.1 (h.2 c)) (ne_top_of_le_ne_top fin (Rk.mono_left h.1)) e).trans (by
      rw [rank, ENNReal.ofReal_inv_of_pos (by positivity), ENNReal.ofReal_toReal fin, ENNReal.div_eq_inv_mul])
  have good (P) : Good (M P) := ⟨le P, fun _ => const P _⟩
  have mod {Y} (h : Good Y) (P) : Rk (Y.map (A (ι (od e)))) ((M P).map (A (ι (od e)))) = Rk Y (M P) / Rk Z ⊥ := by
    have k := len (Y := M P ⊔ Y) ⟨sup_le (le P) h.1, fun c => (Submodule.map_sup ..).trans_le (sup_le_sup (const P _) (h.2 c))⟩
    rw [Submodule.map_sup, Rk.sup_left, Rk.sup_left, len (good P), ENNReal.add_div, sup_bot_eq, sup_bot_eq] at k
    exact (ENNReal.add_right_inj (ENNReal.div_ne_top (ne_top_of_le_ne_top fin (Rk.mono_left (le P))) (one_pos.trans_le large).ne')).1 k
  let r := UltraPower.reindex (F := F) _ tendsto_fst_pairFilter
  have closed : Saturated (Z.map (A (ι (od e)))) := by simpa only [sup_bot_eq] using Saturated.sup_of_field Variety.Ambient.saturated_bot (fg.map _)
  obtain ⟨W, dim, T, count, maps⟩ := exists_stage (K := K) (L := L) (X := fun P => Rk.closure ((M P).map (A (ι (od e))))) (H := none)
    ⟨r.comp j.hom, fun m => let ⟨x, e⟩ := j.const m; ⟨x ∘ Prod.fst, (UltraPower.reindex_mk (h := tendsto_fst_pairFilter) (coeff F x)).symm.trans (congrArg r e)⟩⟩
    (fun P => inf_eq_right.2 ((Rk.closure_mono (Submodule.map_mono (le P))).trans (Gauge.Closed.closure_eq closed).le) ▸ Saturated.fg_inf (Rk.closed_closure _) (fg.map _))
    (fun P => Rk.closure_mono (Submodule.map_mono (M₀ ▸ le P))) (by rw [Rk.closure_left, len (good _), M₀, ENNReal.div_self (one_pos.trans_le large).ne' fin])
  refine ⟨⟨W.toStage, W.Γ ∘ some, fun _ => W.idem _, fun f _ => W.fixed f _⟩, fun P => ?_, fun b P R inside => ?_⟩
  · rw [← M₁, ← len (good _), ← Rk.closure_left, ← dim, ENNReal.toReal_ofReal (norm_nonneg _)]; rfl
  obtain ⟨w, rep⟩ := UltraPower.mk_surjective late (j.hom b)
  obtain ⟨U, cU, lies⟩ := exists_lies w
  let J := GaussianFoundations.TestsBoundedBy.even
  obtain ⟨g, d⟩ := GaussianFoundations.Site.exists_disjoint cU ((count.preimage J.injective).preimage J.injective)
  obtain ⟨g₁, e₁⟩ := exists_move_eq J (g • w)
  obtain ⟨g₂, e₂⟩ := exists_move_eq J (move J (g • w))
  have even (w : ℕ → F) : UltraPower.mk late (move J w) = ev (UltraPower.mk late w) := map_move J _ mk_copy w
  obtain ⟨θ, ⟨u, rfl⟩, -, conj⟩ := Serves.out (K := UltraPower K late) (g₁ * g) ∅ (fun _ => j.hom b) Set.countable_empty (by simp)
  have fixed (u : (UltraPower K late)ˣ) (P) : (M P).map (A (ι u)) = M P := (const P _).antisymm (by
    simpa only [comp, ← map_mul, u.mul_inv, map_one, Module.End.one_eq_id, Submodule.map_id] using Submodule.map_mono (f := A (ι u)) (const P ↑u⁻¹))
  have image : (M (some P)).map (A (ev (.mk late (g • w)))) = ((M (some P)).map (A (j.hom b))).map (A (ι u)) := by
    rw [comp, show ι u * j.hom b = (g₁ * g) • j.hom b * ι u from conj 0, ← comp, fixed, ← even, e₁, mk_copy, mk_copy, rep, mul_smul]
  have k : Good ((M (some P)).map (A (ev (.mk late (g • w))))) := ⟨by rw [image, M₁]; exact (Submodule.map_mono inside).trans (M₀ ▸ const none _), fun c => by
    rw [comp, odd, ← (commute_evenEmbedding_oddEmbedding _ _).eq, ← odd, ← comp]; exact Submodule.map_mono (const _ _)⟩
  have := maps ((g₂ * g₁ * g) • b) (move J (move J (g • w)) ∘ Prod.fst)
    ((UltraPower.reindex_mk (h := tendsto_fst_pairFilter) _).symm.trans (congrArg r (by rw [e₂, e₁]; simp only [mk_copy, rep, ← map_smul, mul_smul]; rfl)))
    (((lies_move J (lies_move J (lies.image g))).mono (by rw [Set.image_subset_iff, Set.image_subset_iff]; exact d.subset_compl_left)).of
      fun _ e => funext fun q => congrFun e q.1) (some P) (Rk.closure (((M (some P)).map (A (ι (od e))))) |>.map (A (ev (.mk late (g • w)))))
    (fun _ => by rw [Function.comp_def, ← UltraPower.reindex_mk (h := tendsto_fst_pairFilter), even, even]; rfl)
  have same (Y) : Rk (Rk.closure (((M (some P)).map (A (ι (od e))))) |>.map (A (ev (.mk late (g • w))))) Y =
      Rk (((M (some P)).map (A (ev (.mk late (g • w))))).map (A (ι (od e)))) Y := by
    rw [Rk.map_left, Rk.closure_left, ← Rk.map_left, comp, comp, odd, (commute_evenEmbedding_oddEmbedding _ _).eq]
  replace this := (this (Rk.le_closure_iff.2 ((same _).trans (Rk.eq_zero (Submodule.map_mono (M₀ ▸ k.1))))) (some R)).of_smul
  rw [Rk.closure_right, same, mod k, image, ← fixed u (some R), Rk.map_eq ((Module.End.isUnit_iff _).1 ((u.isUnit.map ι).map A)).1, M₁, M₁] at this
  exact this

end FormsAsCovers.Blur.Skoda
