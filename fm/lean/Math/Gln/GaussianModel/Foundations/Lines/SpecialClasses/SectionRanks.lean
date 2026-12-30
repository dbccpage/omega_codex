import Gln.GaussianModel.Foundations.Lines.Points.Main
import Gln.GaussianModel.Foundations.Lines.SpecialClasses.Defs
import Gln.GaussianModel.Foundations.Lines.SpecialClasses.Layers

namespace GaussianFoundations.Lines.Special
variable {N L F : Type} [CompleteLattice L] [Legs (N × Fin 8) L] {r r' : N} {A : Line L r} {A' : Line L r'}
  {k l : Fin 8} {a : F → A.Point} {b : F → A'.Point} {d w τ : ℝ} {c : F → ℝ} {X K : L}

theorem lies_sections : Lies {(r, k), (r', l)} (sections k l a b d w τ c) := by unfold sections; legs

macro_rules | `(tactic| lies_atom) => `(tactic| apply lies_sections)

theorem finRank_sections (h : (r, k) ≠ (r', l)) : FinRank {(r, k), (r', l)} (sections k l a b d w τ c) := by unfold sections; legs

theorem sections_eq (h : (r, k) ≠ (r', l)) (hτ : 0 < τ) : sections k l a b d w τ c =
    (A.tripod k).deg d ⊓ (A'.tripod l).deg w ⊓ ⨅ α, weighted ((a α).step k) ((b α).step l) τ (c α) := by
  refine congrArg _ (iInf_congr fun α => ?_)
  obtain ⟨z, n⟩ := exists_ne (b α)
  refine (((a α).graded k).total_x_eq_iInf (((A'.about _ z n.symm).tripod l).rescale τ hτ).1 h (c α)).trans ?_
  refine Function.Surjective.iInf_congr (fun s => (c α - s) / τ) (fun v => ⟨c α - τ * v, by field_simp; ring⟩) fun s => ?_
  rw [mul_div_cancel₀ _ hτ.ne', sub_sub_cancel]; rfl

theorem le_sections_sup (h : (r, k) ≠ (r', l)) (hτ : 0 < τ) (hd : X ≤ (A.tripod k).deg d) (hw : X ≤ (A'.tripod l).deg w)
    (hc : ∀ α v, X ≤ (a α).step k (c α - τ * v) ⊔ (b α).step l v ⊔ K) (hK : Lies {(r, k), (r', l)}ᶜ K := by legs) :
    X ≤ sections k l a b d w τ c ⊔ K := by
  rw [sections_eq h hτ, Exact.inf_sup {(r, k), (r', l)}, Exact.iInf_sup {(r, k), (r', l)}]
  refine le_inf (le_sup_of_le_left (le_inf hd hw)) (le_iInf fun α => ?_)
  rw [weighted, Exact.iInf_sup {(r, k), (r', l)}]
  exact le_iInf (hc α)

variable [Fintype F]

theorem rk_sections_le (h : (r, k) ≠ (r', l)) (ha : a.Injective) (hw : 0 ≤ w) (hτ : 0 < τ) (hc : ∀ α, 0 ≤ c α) (hd : ∑ α, c α ≤ d) :
    rk {(r, k), (r', l)} (sections k l a b d w τ c) ≤ A.unit * A'.unit * (w * -defect d w τ c) := by
  classical
  have le (s : Finset F) : ∑ α ∈ s, c α ≤ d := (Finset.sum_le_univ_sum_of_nonneg hc).trans hd
  suffices ∀ s : Finset F, rk {(r, k), (r', l)} ((A.tripod k).deg d ⊓ (A'.tripod l).deg w ⊓
      ⨅ α ∈ s, weighted ((a α).step k) ((b α).step l) τ (c α)) ≤ A.unit * A'.unit * (w * (d - ∑ α ∈ s, (c α - τ * w / 2))) by
    simpa [sections_eq h hτ, defect] using this .univ
  intro s
  induction s using Finset.induction with
  | empty =>
    simp only [Finset.notMem_empty, iInf_false, iInf_top, inf_top_eq, Finset.sum_empty]
    rw [rk_mul {(r, k)} {(r', l)}, rk_of_rank (Graded.rank_deg ..), rk_of_rank (Graded.rank_deg ..), A.unit_eq, A'.unit_eq,
      max_eq_left (mul_nonneg A.unit_pos.le (le ∅)), max_eq_left (mul_nonneg A'.unit_pos.le hw)]
    linarith
  | insert β s n ih =>
    have p α := step_le_weighted (c := c α) ((a α).flag k) ((b α).flag l) hτ
    have top : (A.tripod k).deg d ⊓ (⨅ α ∈ s, (a α).step k (c α)) ⊔ (a β).step k (c β) = ⊤ := by
      have e := ((Line.isCompl_steps k (insert β s) a c ha.injOn fun α _ => hc α).codisjoint.mono_left ((A.tripod k).mono (le _))).eq_top
      rw [Finset.iInf_insert] at e
      rw [eq_top_iff, ← Line.step_sup_steps k s a c ha.injOn (b := a β) (fun α m e => n (ha e ▸ m)) (c β)]
      refine sup_le le_sup_right (le_trans ?_ (sup_le_sup_left (inf_le_left (b := ⨅ α ∈ s, (a α).step k (c α))) _))
      rw [inf_comm, inf_sup_assoc_of_le _ inf_le_right, e, inf_top_eq]
    have cover : (A'.tripod l).deg w ≤ (A.tripod k).deg d ⊓ (A'.tripod l).deg w ⊓
        (⨅ α ∈ s, weighted ((a α).step k) ((b α).step l) τ (c α)) ⊔ weighted ((a β).step k) ((b β).step l) τ (c β) := by
      refine (le_inf (le_top.trans top.ge) le_rfl).trans ?_
      rw [Exact.sup_inf {(r, k)}, inf_right_comm]
      exact sup_le_sup (inf_le_inf_left _ (iInf₂_mono fun α _ => p α)) (inf_le_of_left_le (p β))
    have low := le_excess_weighted (c := c β) (d := d) ((a β).graded k) ((b β).graded l) h hw hτ (by simpa using le {β})
    simp only [Line.Point.graded_unit, Line.Point.graded_deg, Line.Point.graded_x] at low
    rw [Finset.iInf_insert, inf_comm (weighted ..), ← inf_assoc, Finset.sum_insert n]
    have hC : Lies {(r, k), (r', l)} (weighted ((a β).step k) ((b β).step l) τ (c β)) := by legs
    generalize e : (A.tripod k).deg d ⊓ (A'.tripod l).deg w ⊓ ⨅ α ∈ s, weighted ((a α).step k) ((b α).step l) τ (c α) = G at *
    have hG : FinRank {(r, k), (r', l)} G := by rw [← e]; legs
    have m := excess_mono {(r, k), (r', l)} (inf_le_of_right_le (a := (A.tripod k).deg d) cover) le_rfl (hY := hC)
    rw [excess_sup_self _] at m
    have m := low.trans ((ENNReal.toReal_mono (excess_ne_top _ _ _) m).trans (realExcess_eq _ G _ hG hC).le)
    linarith

theorem rank_sections_le (h : (r, k) ≠ (r', l)) (ha : a.Injective) (hw : 0 ≤ w) (hτ : 0 < τ) (hc : ∀ α, 0 ≤ c α) (hd : ∑ α, c α ≤ d) :
    rank {(r, k), (r', l)} (sections k l a b d w τ c) ≤ .ofReal (A.unit * A'.unit * (w * -defect d w τ c)) :=
  (ofReal_rk _ _ (finRank_sections h)).ge.trans (ENNReal.ofReal_le_ofReal (rk_sections_le h ha hw hτ hc hd))

theorem sections_eq_bot (ns : ∀ d w τ c, ¬IsSpecial k l a b d w τ c) (hτ : 0 < τ) (p : 0 < defect d w τ c) :
    sections k l a b d w τ c = ⊥ := by
  by_contra n
  refine ns d w τ (fun α => max (c α) 0) ⟨hτ, by simp, p.trans_le (by unfold defect; gcongr; simp),
    ne_bot_of_le_ne_bot n (inf_le_inf_left _ (iInf_mono fun α => ?_))⟩
  rcases le_total (c α) 0 with e | e
  · simp [e, (((a α).flag k).total (((b α).flag l).div hτ)).top]
  · simp [e]

theorem rk_sections_le_max (h : (r, k) ≠ (r', l)) (ns : ∀ d w τ c, ¬IsSpecial k l a b d w τ c) (hw : 0 ≤ w) (hτ : 0 < τ) :
    rk {(r, k), (r', l)} (sections k l a b d w τ c) ≤ A.unit * A'.unit * (w * max (-defect d w τ c) 0) := by
  refine ge_of_tendsto (x := nhdsWithin (max (-defect d w τ c) 0) (.Ioi (max (-defect d w τ c) 0)))
    (f := fun t => A.unit * A'.unit * (w * t)) (Continuous.continuousWithinAt (by fun_prop)) (eventually_mem_nhdsWithin.mono fun t m => ?_)
  obtain ⟨m, p⟩ := max_lt_iff.1 (Set.mem_Ioi.1 m)
  have z : sections k l a b (d - t) w τ c = ⊥ := sections_eq_bot ns hτ (by unfold defect at *; linarith)
  obtain ⟨s₁, s₂, s₃⟩ := le_sections.1 (le_refl (sections k l a b d w τ c))
  have e : Disjoint (sections k l a b d w τ c) ((A.tripod k).deg (d - t)) := disjoint_iff_inf_le.2 <|
    (le_sections.2 ⟨inf_le_right, inf_le_of_left_le s₂, fun α => inf_le_of_left_le (s₃ α)⟩).trans z.le
  have := A.unit_pos; have := A'.unit_pos
  refine ENNReal.toReal_le_of_le_ofReal (by positivity) ?_
  rw [← excess_of_disjoint _ e]
  refine (excess_mono _ (le_inf s₁ s₂) le_rfl).trans ?_
  rw [excess_mul_rank {(r, k)} {(r', l)}, ← (A.tripod k).deg_sup_piece (sub_le_self d p.le), sup_comm, excess_sup_self _, Graded.rank_deg]
  refine (mul_le_mul_left ((excess_le_rank _ _ _).trans (Graded.rank_piece_le ..)) _).trans ?_
  rw [A.unit_eq, A'.unit_eq, ← ENNReal.ofReal_mul' (by positivity)]
  exact ENNReal.ofReal_le_ofReal (by linarith)

end GaussianFoundations.Lines.Special
