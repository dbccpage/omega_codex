import Gln.Reciprocity.FontaineMazur.JetTransfer.Defs
import Gln.Reciprocity.FontaineMazur.GrowingRank.PolynomialLine.Defs

open Finset Filter Topology MetricLattice CompleteMetricLattice NumberField IsDedekindDomain
open Real (exp log)
open scoped NNReal RealInnerProductSpace
noncomputable section
namespace FontaineMazurTheory.Transfer

variable {F T : Type} [Field F] [NumberField F] {Λ : DepthSpace} {G : Ground Λ}
  {P : PrimeDepths Λ} {V : FieldDepths P F}

namespace Plane

open Bundle

variable [Fintype T] {n a b d σ C : ℝ} (L : Line G.toBundle V n) {𝔩 : HeightOneSpectrum (𝓞 F)} {c : T → OnePoint (𝓞 F)}

variable (V 𝔩) in
theorem size_place_pos : 0 < size (V 𝔩) := V.size_eq 𝔩 ▸ 𝔩.normalizedLogNorm_pos

variable (V 𝔩) in
theorem depth_pos (pos : 0 < d) : 0 < d • V 𝔩 := (smul_nonneg pos.le (V.nonneg 𝔩)).lt_of_ne fun h =>
  (mul_pos pos (size_place_pos V 𝔩)).ne (by simpa using congrArg size h)

theorem closeness_nonneg (𝔩 : HeightOneSpectrum (𝓞 F)) : ∀ c c', 0 ≤ Line.closeness 𝔩 c c'
  | .some c, .some c' => Int.cast_nonneg (𝔩.ord_algebraMap_nonneg (K := F) (c - c'))
  | .some _, .infty | .infty, _ => le_rfl

theorem sum_le_of_le {s : T → ℝ} (le : ∀ γ, s γ ≤ a) : ∑ γ, s γ ≤ Fintype.card T * a := by
  simpa using sum_le_sum (s := univ) fun γ _ => le γ

theorem isJets_line (inj : c.Injective) (room : Fintype.card T * a ≤ n) : IsJets a n⁻¹ fun γ => L.sub (c γ) :=
  ⟨inv_pos.2 L.pos, fun _ => L.antitone _, fun t h => by
    rw [L.val_inf inj (fun γ => (h γ).1) ((sum_le_of_le fun γ => (h γ).2).trans room), inv_mul_eq_div]⟩

theorem val_sub (c) (nonneg : 0 ≤ a) (room : a ≤ n) : val (L.sub c a) = 1 - a / n := by
  simpa using L.val_inf (T := Unit) (c := fun _ => c) (s := fun _ => a) (Function.injective_of_subsingleton _)
    (fun _ => nonneg) (by simpa)

theorem inf_eq_univ [DecidableEq T] (s : Finset T) (t : T → ℝ) :
    (s.inf fun γ => L.sub (c γ) (t γ)) = univ.inf fun γ => L.sub (c γ) (if γ ∈ s then t γ else 0) := by
  simp [apply_ite, L.sub_zero, Finset.inf_ite]

theorem contact_line_le (inj : c.Injective) (room : Fintype.card T * a ≤ n) (hd : 0 ≤ d) (hσ : 0 ≤ σ) (hC : 0 ≤ C)
    {s s' : T → ℝ} (mem : ∀ γ, (0 ≤ s γ ∧ s γ ≤ a ∧ s γ ≤ s' γ + σ) ∧ 0 ≤ s' γ ∧ s' γ ≤ a ∧ s' γ ≤ s γ + σ)
    (close : ∀ γ γ', s' γ < s γ → s γ' < s' γ' → Line.closeness 𝔩 (c γ) (c γ') ≤ C) :
    contact (d • V 𝔩) (univ.inf fun γ => L.sub (c γ) (s γ)) (univ.inf fun γ => L.sub (c γ) (s' γ)) ≤
      size (V 𝔩) * n⁻¹ * σ ^ 2 * (2 * C * Fintype.card T ^ 3) := by
  have hδ := smul_nonneg hd (V.nonneg 𝔩)
  have hn := L.pos
  have hV := size_place_pos V 𝔩
  have bez := L.cut_le 𝔩 (s := s) (s' := s') (b := Fintype.card T * (Fintype.card T * (2 * σ * C))) inj (fun γ => (mem γ).1.1)
    (fun γ => (mem γ).2.1) ((sum_le_of_le fun γ => max_le (mem γ).1.2.1 (mem γ).2.2.1).trans room) hd (by
      simp only [sum_filter]
      refine sum_le_of_le fun γ => ?_
      split_ifs with h <;> [refine sum_le_of_le fun γ' => ?_; positivity]
      split_ifs with h' <;> [skip; positivity]
      exact mul_le_mul (by linarith [(mem γ).1.2.2, (mem γ').2.2.2]) (close γ γ' h h') (closeness_nonneg ..) (by positivity))
  have gap : val (univ.inf fun γ => L.sub (c γ) (min (s γ) (s' γ))) - val (univ.inf fun γ => L.sub (c γ) (s γ)) ≤
      n⁻¹ * (Fintype.card T * σ) := by
    have jets := (isJets_line L inj room).val_inf
    rw [jets _ fun γ => ⟨le_min (mem γ).1.1 (mem γ).2.1, min_le_of_left_le (mem γ).1.2.1⟩,
      jets _ fun γ => ⟨(mem γ).1.1, (mem γ).1.2.1⟩, sub_sub_sub_cancel_left, ← mul_sub, ← sum_sub_distrib]
    exact mul_le_mul_of_nonneg_left (sum_le_of_le fun γ => by grind) (by positivity)
  have le := inf_mono_fun (s := univ) fun γ _ => L.antitone (c γ) (min_le_left (s γ) (s' γ))
  have le' := inf_mono_fun (s := univ) fun γ _ => L.antitone (c γ) (min_le_right (s γ) (s' γ))
  generalize (univ.inf fun γ => L.sub (c γ) (min (s γ) (s' γ))) = M at *
  generalize (univ.inf fun γ => L.sub (c γ) (s γ)) = S at *
  generalize (univ.inf fun γ => L.sub (c γ) (s' γ)) = S' at *
  set b := Fintype.card T * (Fintype.card T * (2 * σ * C))
  have hb : 0 ≤ b := by positivity
  set Y := S.red (d • V 𝔩) ⊔ S'.red (d • V 𝔩)
  have below : Y ≤ G.o := sup_le (S.red_le_o hδ) (S'.red_le_o hδ)
  have above : -(d • V 𝔩) +ᵥ G.o ≤ Y := le_sup_of_le_left (S.le_red _)
  have h1 := (relVal_mono (Sub.red_mono (sup_le le le') _) le_rfl).trans (M.relVal_red_lat above below).le
  have h2 := S.relVal_red_lat above below
  rw [relVal_red_sup hδ] at h1
  rw [relVal_eq_zero_iff.2 le_sup_left] at h2
  have h3 := val_mono (Sub.cut_le_iff.1 bez).2
  have h4 := Lat.vol_sub_vol_mono (inf_le_right : (-(b • V 𝔩) +ᵥ G.o) ⊓ Y ≤ Y) le
  have h5 := Lat.vol_mono (inf_le_left : (-(b • V 𝔩) +ᵥ G.o) ⊓ Y ≤ _) S
  simp only [Sub.val_cut, Lat.vadd_vol, Lat.o_vol, size_neg, size_smul] at h3 h5
  calc _ ≤ b * size (V 𝔩) * (val M - val S) := by linarith
    _ ≤ _ := by grw [gap]; exact le_of_eq (by ring)

theorem twist_le (inj : c.Injective) {c' : OnePoint (𝓞 F)} (ne : ∀ γ, c γ ≠ c') {s : T → ℝ} {t : ℝ} (hs : ∀ γ, 0 ≤ s γ)
    (ht : 0 < t) (room : t + ∑ γ, s γ ≤ n) (hd : 0 ≤ d) (le : ∑ γ, (s γ + t) * Line.closeness 𝔩 (c γ) c' ≤ b) :
    -(b • V 𝔩) +ᵥ G.o ≤ (G.tensor.left (univ.inf fun γ => L.sub (c γ) (s γ))).red (d • V 𝔩) ⊔
      (G.tensor.left (L.sub c' t)).red (d • V 𝔩) := by
  have bez := L.cut_le 𝔩 (T := Option T) (c := (·.elim c' c)) (s := (·.elim 0 s)) (s' := (·.elim t 0)) (b := b)
    (Option.injective_iff.2 ⟨inj, by simpa using ne⟩) (by rintro (_ | γ) <;> simp [hs])
    (by rintro (_ | γ) <;> simp [ht.le]) (by simpa [hs, ht.le] using room) hd (by
      simp only [sum_filter, Fintype.sum_option, Option.elim_none, Option.elim_some, Pi.zero_apply, ht, ht.not_gt,
        (hs _).not_gt, ite_true, ite_false, sum_const_zero, add_zero, zero_add, sub_zero]
      exact le.trans' (sum_le_sum fun γ _ => by
        split_ifs
        exacts [le_rfl, mul_nonneg (add_nonneg (hs γ) ht.le) (closeness_nonneg ..)]))
  simp only [inf_univ_eq_iInf, iInf_option, Option.elim_none, Option.elim_some, Pi.zero_apply, min_eq_left ht.le,
    min_eq_right (hs _), L.sub_zero, iInf_top, top_inf_eq, inf_top_eq, Sub.top_cut, sup_le_iff] at bez
  simpa only [G.left_eq, Embedding.red_sub, inf_univ_eq_iInf, SupHomClass.map_sup, Embedding.lat_vadd, Embedding.lat_o] using
    (G.rename IndexRelabelling.even).lat_le_lat.2 bez.1

end Plane

end FontaineMazurTheory.Transfer
