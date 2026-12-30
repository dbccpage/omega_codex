import Gln.Reciprocity.FontaineMazur.JetTransfer.CokernelOfFamilies

open Finset Filter Topology MetricLattice CompleteMetricLattice
open scoped NNReal RealInnerProductSpace
noncomputable section
namespace FontaineMazurTheory.Transfer

variable {Λ : DepthSpace} {G : Ground Λ} {T : Type}

open MeasureTheory

variable [Fintype T] (δ : Λ) (a Δ η : ℝ) (u : Bool → ℝ) (J : Bool → T → ℝ → G.Sub) (Γ : Bool → G.Sub) (A : Bool → T → G.Sub)

structure Meet : Prop where
  order_pos : 0 < a
  pos : 0 < Δ
  nonneg : 0 ≤ η
  jets : ∀ b, IsJets a (u b) (J b)
  lower : ∀ b γ, u (!b) * (Δ - η) ≤ 1 - val (Γ (!b) ⊔ (G.tensor.left (J (!b) γ a) ⊔ G.tensor.right (A b γ)))
  chain : ∀ γ, ∃ K : ℝ → G.Sub, Antitone K ∧ ∀ s, G.IsSupportedOnFactors {Factor.mark}ᶜ (K s) ∧
    (∀ b, (withCoeff G b).sub (Γ b) ≤ K s ∧ (onJets G b).sub (J b γ s) ≤ K s) ∧
    (s ≤ a → u false * u true * (Δ * max s 0 - η) ≤ 1 - val (K s))

structure FreeOver (b : Bool) (s : Finset T) : Prop where
  generates : Generates δ a (u b) η s (J b) (Γ b) (A b)
  upper : ∀ γ ∈ s, cod δ (Γ !b) (G.tensor.left (s.inf (J (!b) · a)) ⊔ G.tensor.right (A b γ)) ≤ u (!b) * (Δ + η)

variable {δ a Δ η u J Γ A}

variable (T) in
theorem Pencil.exists_meet {C : Type} (p : Pencil G C) (ha : 0 < a) {θ : ℝ} (hθ : 0 < θ) :
    ∃ κ > 0, ∃ ε > 0, ε ≤ θ * (κ * p.degree) ∧ ∀ {u u' R P Γ H} {z : T → C}, IsJets a u R → IsJets a u' P →
      (∀ γ, Follows a u ε (R γ) Γ (p.A κ (z γ)) (p.m κ (z γ))) → (∀ γ, Follows a u' ε (P γ) H (p.B κ (z γ)) (p.m κ (z γ))) →
      ∀ η ≥ θ * (κ * p.degree), Meet a (κ * p.degree) η (cond · u' u) (cond · P R) (cond · H Γ) fun b γ => cond b p.B p.A κ (z γ) := by
  obtain ⟨M, hM⟩ := p.norm_le
  have hp := p.degree_pos
  have small (f : ℝ → ℝ) {c : ℝ} (pos : 0 < c) (hf : Continuous f := by fun_prop) (zero : f 0 = 0 := by simp) :
      ∀ᶠ t in 𝓝[>] 0, f t ≤ c := nhdsWithin_le_nhds ((hf.tendsto' 0 0 zero).eventually_le_const pos)
  obtain ⟨t, t0 : 0 < t, h1, h2, h3⟩ := (eventually_mem_nhdsWithin.and <| (small (fun t => 2 * t ^ 3) ha).and <|
    (small (fun t => 6 * M ^ 2 * t ^ 4 / a + t) (mul_pos hθ hp)).and
    (small (fun t => a * (3 / 2 * M ^ 2 + 2) * t + 4 * t ^ 2) (mul_pos hθ hp))).exists
  have κ0 : 0 < t ^ 4 := by positivity
  refine ⟨_, κ0, t ^ 5, by positivity, ?_, fun {u u' R P Γ H z} hR hP fR fP η hη => ?_⟩
  · have : 0 ≤ 6 * M ^ 2 * t ^ 4 / a := by positivity
    linear_combination t ^ 4 * (h2 + this)
  have norm (c) := pow_le_pow_left₀ (EuclideanCone.norm_nonneg _) (hM _ κ0 c) 2
  have η0 : 0 ≤ η := hη.le.trans' (by positivity)
  have jets : ∀ b, IsJets a (cond b u' u) (cond b P R) := Bool.forall_bool.2 ⟨hR, hP⟩
  refine ⟨ha, by positivity, η0, jets, fun b γ => ?_, fun γ => ?_⟩
  · have : 6 * ‖p.m (t ^ 4) (z γ)‖ ^ 2 / a + t ^ 5 ≤ η := by linear_combination 6 / a * norm (z γ) + t ^ 4 * h2 + hη.le
    have := p.weight_eq _ κ0 (z γ)
    cases b
    · exact (mul_le_mul_of_nonneg_left (by linarith) hP.pos.le).trans ((fP γ).le_codim hP (p.val_A _ κ0 (z γ)) ha le_rfl)
    · exact (mul_le_mul_of_nonneg_left (by linarith) hR.pos.le).trans ((fR γ).le_codim hR (p.val_B _ κ0 (z γ)) ha le_rfl)
  lift t to ℝ≥0 using t0.le
  obtain ⟨K, anti, h⟩ := exists_chain (Γ := (cond · H Γ)) (A := fun b => cond b p.B p.A (t ^ 4) (z γ)) (γ := γ) jets
    (Bool.forall_bool.2 ⟨fR γ, fP γ⟩) (pow_pos (show 0 < t from t0) 3) h1
  refine ⟨K, anti, fun s => ⟨(h s).1, (h s).2.1, fun sa => ?_⟩⟩
  have uu := (mul_pos hR.pos hP.pos).le
  obtain s0 | s0 := le_total s 0
  · exact (mul_nonpos_of_nonneg_of_nonpos uu (by simpa [s0])).trans (sub_nonneg.2 ((val_mono le_top).trans_eq val_sub_top))
  refine (mul_le_mul_of_nonneg_left ?_ uu).trans ((h s).2.2 s0 sa)
  have : ‖p.m (t ^ 4) (z γ)‖ ^ 2 / (2 * t ^ 3) ≤ M ^ 2 * t ^ 5 / 2 := by grw [norm]; exact le_of_eq (by field_simp)
  simp only [cond_true, cond_false, p.weight_eq _ κ0, max_eq_left s0, NNReal.coe_pow]
  linear_combination 3 * s * this + (3 / 2 * M ^ 2 + 2) * (t : ℝ) ^ 5 * sa + (t : ℝ) ^ 4 * h3 + hη.le

omit [Fintype T] in
theorem le_sections {y : RealFiltration G.Sub} (hy : y.step (-a) = ⊤) (J : ℝ → G.Sub) : G.tensor.left (J a) ≤ sections J y := by
  simpa [hy, sections] using G.tensor.le_along y (fun b => J (-b)) (-a)

namespace Meet
variable (M : Meet a Δ η u J Γ A) (h : 0 < δ) {b : Bool} {s : Finset T} {n : ℝ} (hn : Fintype.card T + 1 ≤ n)
include M

theorem lower_inf (b) {γ} (mem : γ ∈ s) :
    u (!b) * (Δ - η) ≤ 1 - val (Γ (!b) ⊔ (G.tensor.left (s.inf (J (!b) · a)) ⊔ G.tensor.right (A b γ))) :=
  (M.lower b γ).trans (sub_le_sub_left (val_mono (sup_le_sup_left 
    (sup_le_sup_right (G.tensor.left_mono (inf_le (f := (J (!b) · a)) mem)) _) _)) _)

theorem exists_condition (γ : T) {y : RealFiltration G.Sub} (hy : y.step (-a) = ⊤) : ∃ (K : G.Sub) (c : ℝ), ∀ b,
    (withCoeff G b).sub (Γ b) ≤ K ∧ (withMark G b).sub (sections (J b γ) y) ≤ K ∧ val (sections (J b γ) y) = 1 - u b * c ∧
      u b * u (!b) * (Δ * c - η) ≤ 1 - val K := by
  obtain ⟨K, anti, h⟩ := M.chain γ
  have mono : Monotone fun c => K (-c) := fun _ _ le => anti (neg_le_neg le)
  let τ := G.split {Factor.mark}ᶜ
  refine ⟨τ.along ((G.copy Factor.mark).filt y) fun c => K (-c), ∫ c, max (-c) 0 ∂y.law, fun b => ⟨?_, ?_, ?_, ?_⟩⟩
  · refine le_trans ?_ (τ.le_along _ _ (-a))
    simpa [τ, hy, (h a).1.left] using ((h a).2.1 b).1
  · refine (Embedding.sub_iSup ..).trans_le (iSup_mono fun c => ?_)
    rw [InfHomClass.map_inf, withMark_left, withMark_right, (h _).1.left, Embedding.step_filt, (G.on_copy (by simp) _).right]
    exact inf_le_inf_right _ ((h _).2.1 b).2
  · simpa [sections] using (M.jets b).val_along (γ := γ) (t := 0) (x := y) M.order_pos.le (by simpa)
  have int : Integrable (fun c => max (-c) 0) y.law := (y.memLp_law.integrable one_le_two).neg_part
  have int' := ((int.const_mul Δ).sub' (integrable_const η)).const_mul (u false * u true)
  have := integral_mono_of_nonneg (f := fun c => val (K (-c))) (.of_forall fun _ => (Bundle.val_bot _).ge.trans (val_mono bot_le))
    ((integrable_const 1).sub' int') ((ae_le_of_step hy).mono fun c hc => le_sub_comm.1 ((h (-c)).2.2 (neg_le.1 hc)))
  rw [integral_sub (integrable_const _) int', integral_const_mul, integral_sub (int.const_mul Δ) (integrable_const _),
    integral_const_mul] at this
  rw [τ.val_along _ mono, Embedding.law_filt, le_sub_comm]
  cases b <;> simpa [mul_comm (u true)] using this

include hn

theorem codim_le (free : FreeOver δ a Δ η u J Γ A b s) {Z K : G.Red h} (hZ : G.reduce h (G.tensor.left (s.inf (J b · a))) ≤ Z)
    (hΓ : ∀ b, G.reduce h ((withCoeff G b).sub (Γ b)) ≤ K) (hP : G.reduce h ((onJets G !b).sub (s.inf (J (!b) · a))) ≤ K)
    (hK : (withMark G b).red h Z ≤ K) : 1 - val K ≤ u (!b) * Δ * (1 - val Z) + u b * u (!b) * (4 * a * n * η) := by
  have ⟨ha, _, _, jets, _, _⟩ := M
  have := (jets b).pos
  have := (jets !b).pos
  have n0 : 0 < n := hn.trans_lt' (by positivity)
  have card : #s ≤ n := by linarith [(Nat.cast_le (α := ℝ)).2 s.card_le_univ]
  have key := free.generates.codim_le h (q := u (!b) * (n * a)) (by positivity)
    (by grw [(jets _).val_full ha.le, sub_sub_cancel, card]) free.upper (fun _ => M.lower_inf b) b hZ (hΓ _) (hΓ _) hP hK
  have big := val_mono hZ
  rw [Bundle.val_reduce, Tensor.val_left, G.dim_eq, (jets _).val_full ha.le] at big
  linear_combination key + u (!b) * η * big + 3 * u b * u (!b) * a * η * card

theorem dependence_le (free : ∀ b, ∃ t ⊇ s, FreeOver δ a Δ η u J Γ A b t) {y : T → RealFiltration G.Sub}
    (hy : ∀ γ, (y γ).step (-a) = ⊤) (b : Bool) :
    dependence s (fun γ => G.reduce h (sections (J (!b) γ) (y γ))) / u (!b) -
      dependence s (fun γ => G.reduce h (sections (J b γ) (y γ))) / u b ≤ n * (1 + 4 * a * n) * η / Δ := by
  choose K c hΓ hU valU valK using fun γ => M.exists_condition γ (hy γ)
  have ⟨ha, _, η0, jets, _, _⟩ := M
  have := (jets b).pos
  have := (jets !b).pos
  have n0 : 0 < n := hn.trans_lt' (by positivity)
  have card : #s + 1 ≤ n := by linarith [(Nat.cast_le (α := ℝ)).2 s.card_le_univ]
  let U (b γ) := G.reduce h (sections (J b γ) (y γ))
  have maps (b γ) : (withMark G b).red h (U b γ) ≤ G.reduce h (K γ) := (Embedding.reduce_sub ..).ge.trans (Bundle.reduce_mono h (hU γ b))
  have mapsInf (b) (t : Finset T) : (withMark G b).red h (t.inf (U b)) ≤ t.inf fun γ => G.reduce h (K γ) :=
    (map_finset_inf ..).trans_le (inf_mono_fun fun γ _ => maps b γ)
  have bound (b) {Z N : G.Red h} (hZ : s.inf (U b) ≤ Z) (hN : (s.inf fun γ => G.reduce h (K γ)) ≤ N) (le : (withMark G b).red h Z ≤ N) :
      1 - val N ≤ u (!b) * Δ * (1 - val Z) + u b * u (!b) * (4 * a * n * η) := by
    obtain ⟨t, sub, free⟩ := free b
    have low (b γ) (mem : γ ∈ s) : G.tensor.left (t.inf (J b · a)) ≤ sections (J b γ) (y γ) :=
      (G.tensor.left_mono (inf_le (sub mem))).trans (le_sections (hy γ) _)
    exact M.codim_le h hn free (hZ.trans' (Finset.le_inf fun γ mem => Bundle.reduce_mono h (low b γ mem)))
      (fun b => hN.trans' (Finset.le_inf fun γ _ => Bundle.reduce_mono h (hΓ γ b)))
      (hN.trans' (Finset.le_inf fun γ mem => Bundle.reduce_mono h
        ((withMark_left ..).ge.trans (((Embedding.sub_le_sub _).2 (low _ γ mem)).trans (hU γ _))))) le
  have h1 (t) (sub : t ⊆ s) : (dependence t fun γ => G.reduce h (K γ)) ≤
      u (!b) * Δ * dependence t (U b) + #t * (u b * u (!b) * (4 * a * n * η)) := by
    induction t using cons_induction with
    | empty => simp
    | cons γ t out ih =>
      rw [cons_subset] at sub
      simp only [dependence_cons, val_red_top, card_cons, Nat.cast_succ]
      linarith [ih sub.2, bound b (le_sup_of_le_left (inf_le sub.1)) (le_sup_of_le_left (inf_le sub.1))
        ((SupHomClass.map_sup ..).trans_le (sup_le_sup (maps b γ) (mapsInf b t)))]
  specialize h1 s subset_rfl
  have h2 := bound (!b) le_rfl le_rfl (mapsInf ..)
  have h3 := sum_le_sum (s := s) fun γ _ => valK γ b
  rw [div_sub_div _ _ (by positivity) (by positivity), div_le_div_iff₀ (by positivity) (by positivity)]
  simp only [dependence, U, val_red_top, Bundle.val_reduce, valU, sub_sub_cancel, Bool.not_not, ← mul_sum, sum_sub_distrib,
    sum_const, nsmul_eq_mul] at h1 h2 h3 ⊢
  linear_combination h1 + h2 + h3 + u b * u (!b) * ((1 + 4 * a * n) * η * card + η0)

include h in
theorem contact_le [DecidableEq T] (free : FreeOver δ a Δ η u J Γ A false univ)
    (apart : contact δ (s.inf (J true · a)) (sᶜ.inf (J true · a)) / size δ ≤ u false * u true * η) :
    contact δ (s.inf (J false · a)) (sᶜ.inf (J false · a)) / size δ ≤ u false * (n * (1 + 4 * a) * η / Δ) := by
  choose K _ hK using M.chain
  have ⟨ha, _, η0, jets, _, _⟩ := M
  have := (jets false).pos
  have := (jets true).pos
  let U (b) (t : Finset T) := G.reduce h (G.tensor.left (t.inf (J b · a)))
  let N (t : Finset T) := G.reduce h (t.inf (K · a))
  have maps (b t) : (withMark G b).red h (U b t) ≤ N t := (Embedding.reduce_sub ..).ge.trans <| Bundle.reduce_mono h <| by
    rw [withMark_left, map_finset_inf]
    exact inf_mono_fun fun γ _ => ((hK γ a).2.1 b).2
  have low (b t) : U b univ ≤ U b t := Bundle.reduce_mono h (G.tensor.left_mono (inf_mono t.subset_univ))
  have hΓ (b t) : G.reduce h ((withCoeff G b).sub (Γ b)) ≤ N t := Bundle.reduce_mono h (Finset.le_inf fun γ _ => ((hK γ a).2.1 b).1)
  have hP (t) : G.reduce h ((onJets G true).sub (univ.inf (J true · a))) ≤ N t := by
    rw [← withMark_left, Embedding.reduce_sub]
    exact (OrderHomClass.mono _ (low true t)).trans (maps ..)
  have valN (t : Finset T) : #t * (u false * u true * (Δ * a - η)) ≤ 1 - val (N t) := by
    have h1 := (jets false).dependence_eq ha.le t (onJets G false).sub (by simp) fun γ => ((hK γ a).2.1 _).2
    have h2 := sum_le_sum (s := t) fun γ _ => (hK γ a).2.2 le_rfl
    simp only [dependence, val_sub_top, sum_const, nsmul_eq_mul, max_eq_left ha.le, N, Bundle.val_reduce] at h1 h2 ⊢
    linarith
  have valU (b t) : val (U b t) = 1 - u b * (#t * a) := by simp [U, (jets b).val_full ha.le, -map_finset_inf]
  have both (b) : val (U b s ⊓ U b sᶜ) =
      1 - u b * ((#s + #sᶜ) * a) + contact δ (s.inf (J b · a)) (sᶜ.inf (J b · a)) / size δ := by
    simp only [U, Tensor.reduce_left, ← InfHomClass.map_inf (G.tensor.redLeft h), Tensor.val_redLeft, G.dim_eq, one_mul,
      Bundle.val_reduce_inf_reduce, ← inf_union, (jets b).val_full ha.le, card_union_of_disjoint (disjoint_compl_right (a := s)), Nat.cast_add]
  have h1 := M.codim_le h hn free (le_inf (low _ s) (low _ sᶜ)) (fun b => le_inf (hΓ b s) (hΓ b sᶜ)) (le_inf (hP _) (hP _))
    ((InfHomClass.map_inf ..).trans_le (inf_le_inf (maps ..) (maps ..)))
  have h2 := val_mono (sup_le_sup (maps true s) (maps true sᶜ))
  have h3 := val_sup_add_val_inf (U true s) (U true sᶜ)
  rw [← SupHomClass.map_sup, Embedding.val_red] at h2
  simp only [both, valU, Bool.not_false] at h1 h3
  rw [← card_add_card_compl s, Nat.cast_add] at hn
  rw [← mul_div_assoc, le_div_iff₀ M.pos, ← mul_le_mul_iff_right₀ this]
  linear_combination h1 + h2 - h3 + apart + valN s + valN sᶜ + val_sup_add_val_inf (N s) (N sᶜ) + u false * u true * η * hn

end Meet

end FontaineMazurTheory.Transfer
