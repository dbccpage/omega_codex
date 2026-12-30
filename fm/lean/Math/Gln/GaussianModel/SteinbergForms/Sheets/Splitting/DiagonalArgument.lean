import Gln.GaussianModel.SteinbergForms.Sheets.Splitting.Hensel
import Gln.GaussianModel.RankTwo.Foundations.LatticeBases.Reduction

noncomputable section

namespace SteinbergForms.Sheets.Split
open GaussianFoundations GaussianFoundations.Galois Maass RankTwoForms ValuedField Filter Topology SteinbergRankThree SteinbergRankThree.Bop Lin.Sub

variable {𝒦 : Ultrafilter ℕ}

variable (𝒦) in
def slowly : Filter (ℕ → ℕ) := .ofCountableInter
  {s | ∃ p : ℕ → ℕ → Prop, (∀ j, ∀ᶠ k in 𝒦, p j k) ∧ ∀ N : ℕ → ℕ, Tendsto N 𝒦 atTop → (∀ᶠ k in 𝒦, p (N k) k) → N ∈ s}
  (fun S c h => by
    have := c.toEncodable
    choose p a b using fun s : S => h s.2
    have fin (j : ℕ) : {s : S | Encodable.encode s ≤ j}.Finite := (Set.finite_Iic j).preimage Encodable.encode_injective.injOn
    exact ⟨_, fun j => (fin j).eventually_all.2 fun s _ => a s j, fun N t e s m =>
      b ⟨s, m⟩ N t (by filter_upwards [e, t.eventually_ge_atTop (Encodable.encode (⟨s, m⟩ : S))] with k e l using e _ l)⟩)
  fun _ _ h l => h.imp fun _ k => ⟨k.1, fun N t e => l (k.2 N t e)⟩

instance : CountableInterFilter (slowly 𝒦) := countableInter_ofCountableInter ..

theorem slowly_neBot (free : (𝒦 : Filter ℕ) ≤ atTop) : (slowly 𝒦).NeBot := forall_mem_nonempty_iff_neBot.1 fun _ ⟨_, a, b⟩ =>
  have : Unbounded (𝒦 : Filter ℕ) := .of_le_atTop free
  (exists_slow (l := (𝒦 : Filter ℕ)) a).imp fun N h => b N h.1 (h.2.mono fun _ h => h _ le_rfl)

def Termwise (𝒦 : Ultrafilter ℕ) (T : (ℕ → ℕ) → ℝ) : Prop := ∃ t : ℕ → ℕ → ℝ, ∀ N, Tendsto (fun k => t k (N k)) 𝒦 (𝓝 (T N))

theorem Termwise.eventually {T} (h : Termwise 𝒦 T) {s : Set ℝ} (c : IsClosed s) (m : ∀ᶠ j in atTop, T (fun _ => j) ∈ s) : ∀ᶠ N in slowly 𝒦, T N ∈ s := by
  obtain ⟨t, h⟩ := h
  refine ⟨fun j k => dist (t k j) (T fun _ => j) < 1 / (j + 1), fun j => Metric.tendsto_nhds.1 (h fun _ => j) _ (by positivity), fun N l e => ?_⟩
  exact c.mem_of_tendsto ((h N).congr_dist (squeeze_zero' (.of_forall fun _ => dist_nonneg) (e.mono fun _ => le_of_lt)
    (tendsto_one_div_add_atTop_nhds_zero_nat.comp l))) (l.eventually m)

theorem Termwise.of_uiter {J : Type} {𝒰 : ℕ → Ultrafilter J} {T} {t : ℕ × J → ℕ → ℝ} (h : ∀ N : ℕ → ℕ, Tendsto (fun i => t i (N i.1)) (uiter 𝒦 𝒰) (𝓝 (T N))) :
    Termwise 𝒦 T := by
  have (k j : ℕ) : ∃ x : EReal, Tendsto (fun i => (t (k, i) j : EReal)) (𝒰 k) (𝓝 x) := ⟨_, ((𝒰 k).map _).le_nhds_lim⟩
  choose x lim using this
  refine ⟨fun k j => (x k j).toReal, fun N => (EReal.tendsto_toReal (a := T N) (by simp) (by simp)).comp ((closed_nhds_basis _).tendsto_right_iff.2 fun s m => ?_)⟩
  exact (eventually_uiter.1 ((EReal.tendsto_coe.2 (h N)).eventually m.1)).mono fun k => m.2.mem_of_tendsto (lim k _)

variable [SteinbergRankThree.Datum] {σ : Scale} {K Ω : Lin} [Tensor K] [ValuedField K] [AdicField σ K] [Tensor Ω] [ValuedField Ω] {α : Type} [Fintype α]
  {P : Power K 𝒦} (F : Fibre P) (A : ℕ → Matrix α α (Form K)) {θ η : ℝ}

def diagonal (N : ℕ → ℕ) : Matrix α α (Form K) := .of fun u v k => A (N k) u v k

theorem termwise_excess_diagonal (M : P.V.K.Mod α) (p : 0 < θ) : Termwise 𝒦 fun N => exc (fibMod θ ((eval F (diagonal A N)).act (ball 0))) (fibMod θ M) := by
  obtain ⟨R, rfl⟩ := ValuedField.exists_image M
  obtain ⟨Z, _, rfl⟩ := P.V.exists_lim R
  refine .of_uiter (𝒰 := P.inner) (t := fun i j =>
    len ((lat (toMap ((A j).map fun a => (F.sample a).1 i)).graph).map .snd) ((lat (Z i)).map .snd ⊔ ball (θ * 1)) / 1 / θ) fun N => ?_
  obtain ⟨_, e⟩ := exists_terms F (diagonal A N)
  have := (ValuedProd.tendsto_len P.V (.of_forall fun _ => one_pos) (fun i => (toMap ((diagonal A N).map fun a => (F.sample a).1 i)).graph) Z .snd .snd p).div_const θ
  rw [e, lat_graph (eval_le ..)] at this
  rwa [← fibMod_inf_ball (relImage ..), ← IsScalingEmbedding.lat_map_snd, excess_fibMod _ _, inf_eq_left.2 (eval_le ..)]

omit [SteinbergRankThree.Datum] in
theorem excess_fibre_reduction_le {M : Ω.Mod α} (l : M ≤ ball 0) (Q : Ω.Sub α) (p : 0 < θ) : exc (fib M) (red Q) ≤ exc (fibMod θ M) (redMod θ Q) := by
  have := rk_fib_le_rkMod (M ⊔ sub Q) p
  rw [← rk_fibMod _, fibMod_sup l, fib_sup l] at this
  simpa [exc] using this

omit [SteinbergRankThree.Datum] in
theorem tendsto_excess_fibMod {M : Ω.Mod α} (l : M ≤ ball 0) (Q : Ω.Sub α) : Tendsto (fun θ => exc (fibMod θ M) (redMod θ Q)) atTop (𝓝 (exc (span M) Q)) := by
  have := (tendsto_rkMod_atTop (M ⊔ sub Q)).sub_const (rk Q)
  rw [Hom.map_sup, span_sub] at this
  exact this.congr' ((eventually_gt_atTop 0).mono fun θ p => by simp [← rk_fibMod _ p, fibMod_sup l, exc])

theorem eventually_near {j : SitedFieldEmbedding P.V.K Ω} (h : IsScalingEmbedding j 1) {Q : P.V.K.Sub α} {Y : Ω.Sub α} (l : j Q ≤ Y)
    (lie : ∀ θ > 0, ∀ᶠ n in atTop, excMod θ (j (eval F (A n)).range) Y ≤ η) (fill : ∀ n, rk Y - rk Q - η ≤ exc (fib ((eval F (A n)).act (ball 0))) (red Q)) :
    ∀ᶠ N in slowly 𝒦, dist (j ((eval F (diagonal A N)).range ⊔ Q)) Y ≤ 9 * η := by
  have key (θ : ℝ) (p : 0 < θ) : ∀ᶠ N in slowly 𝒦, exc (fibMod θ (h.mod ((eval F (diagonal A N)).act (ball 0)))) (redMod θ Y) ≤ 4 * η := by
    have up (M M' : P.V.K.Mod α) : exc (fibMod θ M) (fibMod θ M') = exc (fibMod θ (h.mod M)) (fibMod θ (h.mod M')) := by
      have := h.len_mod (Y := M ⊓ ball 0) (Z := M' ⊔ ball θ)
      simp only [Hom.map_inf, Hom.map_sup, h.mod_ball, div_one] at this
      rw [excess_fibMod _ _, excess_fibMod _ _, this]
    replace lie : ∀ᶠ n in atTop, exc (fibMod θ (h.mod ((eval F (A n)).act (ball 0)))) (redMod θ Y) ≤ η := (lie θ p).mono fun n k => by
      rw [excMod_eq_excess _ _, ← fibMod_sub, ← h.mod_sub] at k
      exact (excess_mono₃ ((fibMod θ).mono (h.mod_le_iff.2 (span_le_iff.1 (by simp)))) le_rfl).trans k
    obtain ⟨n, one⟩ := lie.exists
    have two := (fill n).trans (excess_fibre_reduction_le (eval_le ..) Q p)
    refine ((termwise_excess_diagonal F A ((eval F (A n)).act (ball 0) ⊔ sub Q) p).eventually (isClosed_Iic (a := 3 * η)) (lie.mono fun m three => ?_)).mono fun N k => ?_
    swap
    · rw [Set.mem_Iic, up, Hom.map_sup, fibMod_sup ((h.mod_le_iff.2 (eval_le ..)).trans (by simp)), h.mod_sub, fibMod_sub] at k
      grw [excess_triangle₄, k, excess_sup_le₂, one, excess_eq_zero₂.2 ((redMod θ).mono l)]; linarith
    rw [Set.mem_Iic, up, Hom.map_sup, fibMod_sup ((h.mod_le_iff.2 (eval_le ..)).trans (by simp)), h.mod_sub, fibMod_sub]
    rw [← fibMod_sub, up, h.mod_sub, fibMod_sub, exc, (redMod θ).rk_eq, j.rk_eq] at two
    refine (excess_triangle₄ _ (redMod θ Y) _).trans ((add_le_add_left three _).trans ?_)
    grw [excess_swap₂, excess_sup_le₂, one, excess_eq_zero₂.2 ((redMod θ).mono l), (redMod θ).rk_eq]; linarith
  filter_upwards [eventually_countable_forall.2 fun n : ℕ => key (n + 1) (by positivity), (termwise_excess_diagonal F A (sub Q) one_pos).eventually isClosed_Ici
    (.of_forall fun n => (fill n).trans (excess_fibre_reduction_le (eval_le ..) Q one_pos))] with N a b
  replace a := le_of_tendsto' ((tendsto_excess_fibMod ((h.mod_le_iff.2 (eval_le ..)).trans (by simp)) Y).comp
    (tendsto_atTop_add_const_right _ 1 tendsto_natCast_atTop_atTop)) a
  have e : span ((eval F (diagonal A N)).act (ball 0)) = (eval F (diagonal A N)).range := by simp
  rw [h.span_mod, e] at a
  replace b := (Set.mem_Ici.1 b).trans ((excess_mono₃ ((fibMod 1).mono (span_le_iff.1 e.le)) le_rfl).trans ((redMod 1).toSpec.excess_spec_le _ _))
  have c := excess_sup_le₂ (j (eval F (diagonal A N)).range) (j Q) Y
  rw [excess_eq_zero₂.2 l, ← Hom.map_sup] at c
  rw [exc] at b
  rw [dist_eq_excess_add_excess, excess_swap₂ _ Y, j.rk_eq]; linarith

end SteinbergForms.Sheets.Split
