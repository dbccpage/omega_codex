import Gln.GaussianModel.Foundations.Motives.Readings.Splitting.Reconstruction

noncomputable section
namespace GaussianFoundations.Motives.Split
open MeasureTheory ProbabilityTheory Equiv TestsBoundedBy
variable {L : Lin} [World L]

theorem hasKurtosisBound_of_law {y : L.SubspaceFlag} {v} (h : y.law = gaussianReal 0 v) : HasKurtosisBound (∫ x, x ^ 4 ∂gaussianReal 0 1) y := by
  have e : y.law = (gaussianReal 0 1).map (‖y‖ * ·) := by
    rw [h, gaussianReal_map_const_mul, mul_zero, mul_one]; exact congrArg _ (NNReal.eq (moments_of_law h).2.symm)
  rw [HasKurtosisBound, e, integrable_map_measure (by fun_prop) (by fun_prop), integral_map (by fun_prop) (by fun_prop)]
  simp only [Function.comp_def, mul_pow, integral_const_mul]
  exact ⟨integrable_fourth.const_mul _, le_of_eq (by ring)⟩

theorem Even.exists_bits (R : Even L 2) : ∃ B : Statement.BitPermutationGraphs L, B.q = R.q := by
  let b := finTwoEquiv
  let c : Perm (Site → Bool) ≃* Perm (Site → Fin 2) := (Equiv.piCongrRight fun _ => b.symm).permCongrHom
  have ap γ x s : c γ x s = b.symm (γ (b ∘ x) s) := rfl
  have lies {I γ} (h : IsGate I γ) : GateOn I (c γ) :=
    ⟨fun x s m => by simp [ap, h.writes _ s m], fun e s m => congrArg b.symm (h.reads _ _ (fun _ m => congrArg b (e m)) s m)⟩
  obtain ⟨w, e⟩ : ∃ w : _ → Gate Site (Fin 2), ∀ {I : Finset Site} {γ}, IsGate I γ → (w γ).1 = c γ := by
    classical
    exact ⟨fun γ => if h : c γ ∈ Gate _ _ then ⟨_, h⟩ else 1, fun h => by simp [show c _ ∈ Gate _ _ from ⟨_, Finset.finite_toSet _, lies h⟩]⟩
  have o {I : Finset Site} {γ} (h : IsGate I γ) : On I (Aut.graph (R.gate (w γ))) := by simpa [R.site_eq] using R.on_gate (e h ▸ lies h)
  have sends {γ ξ η} (r : Relates γ ξ η) t := smul_le.1 (show R.gate γ • R.q ξ t ≤ R.q η t from congr($(R.gate_q r) t).le)
  exact ⟨{
    gate γ := toEnd (R.gate (w γ)).1.1
    gate_one := by simp [show w 1 = 1 from Subtype.ext ((e (I := ∅) ⟨by simp, by simp⟩).trans c.map_one)]
    gate_mul {_ γ δ} h k := by simp [show w (γ * δ) = w γ * w δ from Subtype.ext (by simp [e h, e k, e (isGate_mul h k)])]
    graph γ := Aut.graph (R.gate (w γ))
    mem_graph _ := isGraph_toEnd _
    const_graph h := ⟨o h, (R.gate _).2.1⟩
    gatePreservesOfSupportedCompl {_ _ _ γ X} h k x m := by
      rw [← Aut.emb_eq_self (X := X) ⟨_, o h, k⟩, Aut.emb_eq]; exact Lin.Map.mem_image.2 ⟨x, m, Local.diagMap_apply ..⟩
    perm_graph {I γ δ} g h k := R.perm_graph_gate g fun x => by
      have d : IsGate ↑(I.image g) δ := by
        convert isGate_conj_bits h g; simp; exact Equiv.ext fun x => (g.eq_comp_symm _ _).2 (k x)
      rw [e h, e d]; exact congrArg (b.symm ∘ ·) (k (b ∘ x))
    q := R.q
    const_q ξ t := ⟨by simpa [R.site_eq] using R.on_q ξ t, R.neutral_q ξ t⟩
    perm_q := R.perm_q
    q_add := R.q_add
    mean_q := R.mean_q
    pair_q := R.pair_q
    gate_q t h k := sends (relates_self (e h ▸ lies h) k) t
    move_q {I g γ} ξ t h k := by
      obtain rfl : bits g = γ := Equiv.ext fun x => (g.comp_symm_eq _ _).2 (k x).symm
      exact sends (relates_perm g fun x => funext fun s => by simp [e (isGate_bits (I := (I : Set Site)) h), ap]) t }, rfl⟩

end GaussianFoundations.Motives.Split
