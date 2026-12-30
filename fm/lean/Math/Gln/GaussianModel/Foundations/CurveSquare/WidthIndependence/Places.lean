import Gln.GaussianModel.Foundations.CurveSquare.WidthIndependence.Ideal
import Gln.GaussianModel.Foundations.Places.Values

noncomputable section
namespace GaussianFoundations.Rules.Flatness
open Sheaf Places Filter Topology MeasureTheory
variable {L : Lin} [World L] [Sheaves L] [Places L] {A N : L.Sub Unit} {I R : L.Sheaf Unit} {g : Equiv.Perm Site} {t : ℝ}

theorem locLen_anti {ι : Type} [Finite ι] {F G : L.Sheaf ι} (l : F ≤ G) (s : sat F = sat G) : ∀ᵐ v : L.Place, locLen G v ≤ locLen F v := by
  filter_upwards [ae_integrableOn_tail F, ae_integrableOn_tail G] with v f g
  exact integral_mono g f fun a => by simpa [sheafCorank, s] using tail_anti l v a

theorem locLen_quot (R : L.Sheaf Unit) (N : L.Sub Unit) : ∀ᵐ v : L.Place, locLen (R ⊔ sheaf N) v - locLen (lat N (sat R)) v ≤ locLen R v := by
  have l : R.prod (sheaf N) ≤ (sheaf (sat R)).prod (sheaf N) := inf_le_inf_right _ (Lin.Sub.comap_mono _ (le_sheaf_sat R))
  have s : sat (R.prod (sheaf N)) = sat ((sheaf (sat R)).prod (sheaf N)) := by simp [sat_sheaf (isBundle_sat R)]
  filter_upwards [locLen_exact (.fst + .snd) l s.ge, locLen_anti (inf_le_inf_right (.ker (.fst + .snd)) l) (by simp only [Hom.map_inf, s])] with v e h
  have p : locLen (R.prod (sheaf N)) v = locLen R v := by simp [locLen, tail_prod, tail_sheaf]
  rw [← Lin.Sub.sup_eq_map, ← Lin.Sub.sup_eq_map] at e
  unfold lat; linarith [locLen_nonneg ((sheaf (sat R)).prod (sheaf N)) v]

theorem locLen_square (s : sat I = ⊤) (a : Sheaf.Apart I (move g I)) : ∀ᵐ v : L.Place, locLen (I ⊔ move g I) v ≤ share I v * locLen I v := by
  filter_upwards [ae_integrableOn_tail I, ae_integrableOn_tail (I ⊔ move g I)] with v i j
  rw [locLen, locLen, ← integral_const_mul]
  exact integral_mono j (i.const_mul _) fun x => by
    simpa [sheafCorank, s, tail_sup a] using mul_le_mul_of_nonneg_right (tail_le_share I v x) (tail_nonneg I v x)

def zeros (A N : L.Sub Unit) (t : ℝ) : Set L.Place := {v | exc (val v A) (val v N) < t}

theorem integrable_zeros (A N : L.Sub Unit) (t : ℝ) (R : L.Sheaf Unit) : Integrable ((zeros A N t).indicator (locLen R)) :=
  (integrable_locLen R).indicator (isOpen_lt (continuous_exc_val_val A N) continuous_const).measurableSet

theorem len_le_zeros (n : Neutral N) (b : Bdl A) (s : A ⊔ N = ⊤) (l : sheaf A ≤ R) (a : Sheaf.Apart (lat N A) (move g (lat N A))) (p : 0 ≤ t)
    (q : t ≤ 1 - rk N) : t * (height (R ⊔ sheaf N) - height (lat N (sat R)) - ∫ v, (zeros A N t).indicator (locLen R) v) ≤
      (1 - rk N) * height (lat N A) - height (lat N A ⊔ move g (lat N A)) := by
  replace s := (sat_lat n b).trans s
  have m : lat N A ≤ R ⊔ sheaf N := sup_le_sup_right l _
  have s' : sat (lat N A) = sat (R ⊔ sheaf N) := (sat.mono m).antisymm (s ▸ le_top)
  have i (c : ℝ) (I : L.Sheaf Unit) := (integrable_locLen I).const_mul c
  have j := (integrable_zeros A N t R).const_mul t
  have h := integral_mono_ae ((i t (R ⊔ sheaf N)).add (i 1 (lat N A ⊔ move g (lat N A)))) (((i t (lat N (sat R))).add j).add (i (1 - rk N) (lat N A))) <| by
    filter_upwards [locLen_quot R N, locLen_square s a, locLen_anti m s'] with v h₁ h₂ h₃
    have e : share (lat N A) v = 1 - rk N - exc (val v A) (val v N) := by simp [share, lat, image_sheaf v b, image_sheaf v n.1, exc, Spec.rk_eq]
    rw [e] at h₂
    simp only [Pi.add_apply]
    by_cases z : v ∈ zeros A N t
    · rw [Set.indicator_of_mem z]
      linear_combination t * h₁ + h₂ + mul_nonneg (exc_nonneg (val v A) (val v N)) (locLen_nonneg (lat N A) v)
    · rw [Set.indicator_of_notMem z]
      linear_combination t * (h₃ + locLen_nonneg (lat N (sat R)) v) + h₂ + mul_le_mul_of_nonneg_right (not_lt.1 z) (locLen_nonneg (lat N A) v)
  rw [integral_add' (i ..) (i ..), integral_add' ((i ..).add j) (i ..), integral_add' (i ..) j] at h
  simp only [integral_const_mul, integral_locLen, hiddenPart_sup a, sheafCorank_move, show sheafCorank (lat N A) = 0 by simp [sheafCorank, s]] at h
  linear_combination h + t * (hiddenLength_anti m s'.ge + hiddenDegree_nonneg (lat N (sat R))) + mul_le_mul_of_nonneg_right q (hiddenDegree_nonneg (lat N A))

theorem tendsto_zeros {N : ℕ → L.Sub Unit} {n : ℕ} (c : ∀ k, Neutral (N k)) (z : ∀ s : Finset ℕ, s.card = n → s.inf N = ⊥) (l : n * t < rk A)
    (R : L.Sheaf Unit) : Tendsto (fun k => ∫ v, (zeros A (N k) t).indicator (locLen R) v) atTop (𝓝 0) := by
  classical
  refine (summable_of_sum_le (c := ∫ v, n * locLen R v) (fun k => integral_nonneg (Set.indicator_nonneg (by simp))) fun s => ?_).tendsto_atTop_zero
  rw [← integral_finsetSum _ fun k _ => integrable_zeros ..]
  refine integral_mono (integrable_finsetSum _ fun k _ => integrable_zeros ..) ((integrable_locLen R).const_mul _) fun v => ?_
  simp only [Set.indicator_apply, ← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
  refine mul_le_mul_of_nonneg_right (Nat.cast_le.2 (le_of_not_ge fun h => ?_)) (locLen_nonneg ..)
  obtain ⟨u, m, e⟩ := Finset.exists_subset_card_eq h
  have h (u : Finset ℕ) : exc (val v A) (val v (u.inf N)) ≤ ∑ k ∈ u, exc (val v A) (val v (N k)) := by
    induction u using Finset.cons_induction with
    | empty => simp [exc]
    | cons k u _ ih =>
      rw [Finset.inf_cons, Finset.sum_cons, val_inf v (c k) (Class.finsetInf _ fun k _ => c k)]
      exact (excess_inf_le₂ ..).trans (by linarith)
  have := (h u).trans (Finset.sum_le_card_nsmul _ _ t fun k hk => le_of_lt (Finset.mem_filter.1 (m hk)).2)
  exact l.not_ge (by simpa [z u e, e, Spec.rk_eq] using this)

end GaussianFoundations.Rules.Flatness
