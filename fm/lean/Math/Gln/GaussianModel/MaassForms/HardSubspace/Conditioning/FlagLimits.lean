import Gln.GaussianModel.MaassForms.HardSubspace.Conditioning.BiasFlagCovariance
import Gln.GaussianModel.Foundations.ChargedBits.Conditioning
import Gln.GaussianModel.Foundations.Nullstellensatz.Spins.Limit

noncomputable section
namespace Maass.HardSubspace₂.Condition
open GaussianFoundations GaussianFoundations.TestsBoundedBy Lin.Sub Filter Topology Equiv
open GaussianFoundations.Flag (Integrates)

structure Task extends Rules where
  weight_eq : weight = 0
  ι : Type
  [fintype : Fintype ι]
  T : Letters ι
  B : ℝ

attribute [instance] Task.fintype

structure Flags (Γ : Task) (L : Lin) [Sited L] where
  y : Site → GaussianFoundations.Flag (L.Sub Γ.ι)
  perm_y (g s u) : perm g (y s u) = y (g s) u
  scores (s) : (y s).LawSupportedIn (.Icc (-Γ.B) Γ.B)
  obeys (s) : Obeys Γ.T (y s)
  semistable (s) : Semistable (y s)
  unbiased {κ : Type} [Finite κ] (Z : L.Sub κ) : ∃ S : Set Site, S.Countable ∧ ∀ s ∉ S, bias (y s) Z = 0

def letter {ι : Type} [Fintype ι] (g : Matrix ι ι ℤ) : Mat ι ι := .of fun x i => ∑ j, g i j • x j

theorem obeys_iff {L : Lin} [Ranked L] {ι : Type} [Fintype ι] {T : Letters ι} {y : GaussianFoundations.Flag (L.Sub ι)} :
    Obeys T y ↔ ∀ p ∈ T, ∀ u, y u ≤ (y (u - p.2)).comap (letter p.1) := by simp [Obeys, SetLike.le_def, letter]

theorem exists_site {S : Set Site} (c : S.Countable) : ∃ s, s ∉ S := let ⟨_, _, h⟩ := Site.exists_new Unit c; ⟨_, h ()⟩

theorem nonneg_of_mean_zero_of_le {g : ℝ → ℝ} (i : Integrates g 0) {a b c d ε m : ℝ} (l : c ≤ d) (p : 0 ≤ ε) (le : ∀ u, g u ≤ ε) (z : ∀ u ∉ Set.Icc a b, g u = 0)
    (h : ∀ u ∈ Set.Icc c d, g u ≤ m) : 0 ≤ max (b - a) 0 * ε + (d - c) * m := by
  have k (a b m : ℝ) : Integrates ((Set.Icc a b).indicator fun _ => m) (max (b - a) 0 * m) :=
    ⟨(MeasureTheory.integrable_indicator_iff measurableSet_Icc).2 continuous_const.integrableOn_Icc, by simp⟩
  rw [← max_eq_left (sub_nonneg.2 l)]
  refine i.le ((k ..).add (k ..)) fun u => ?_
  simp only [Set.indicator_apply]; grind

section
variable {𝒟 : Divisors} {L : Lin} [Ranked L] [Deg 𝒟 L] {α : Type} [Finite α] (t : Tilt 𝒟 L α)

def mesh : Filter (Cut t) := .comap Cut.ε (𝓝 0)

theorem eventually_mesh {γ : ℝ} (p : 0 < γ) : ∀ᶠ c in mesh t, c.ε ≤ γ := tendsto_comap.eventually_le_const p

variable {t} in
theorem frequently_max [Exact L] {s X} (h : t.Max s X) : ∃ᶠ c in mesh t, ∃ k, c.P k = X :=
  frequently_comap.2 ((frequently_gt_nhds 0).mono fun _ => h.exists_cut)

instance [Exact L] : (mesh t).NeBot := frequently_true_iff_neBot _ |>.1 ((frequently_max (t.exists_max 0).choose_spec).mono (by simp))

end

namespace Flags
variable {Γ : Task} {κ α : Type} [Finite κ] [Finite α]

section
variable {L : Lin} [Sited L] (F : Flags Γ L) {Z : L.Sub κ}

theorem on_y (s u) : On {s} (F.y s u) := ⟨_, le_rfl, Set.countable_singleton s, fun g f => by rw [F.perm_y, f s rfl]⟩

theorem move_y (e : Site ↪ Site) (s u) : move e (F.y s u) = F.y (e s) u := by
  rw [move_eq (F.on_y s u) (g := swap s (e s)) (by simp), F.perm_y, swap_apply_left]

theorem bias_eq {S s} (o : On S Z) (m : s ∉ S) : bias (F.y s) Z = 0 := by
  obtain ⟨T, l, c, o⟩ := On.exists_countable o
  obtain ⟨A, c', h⟩ := F.unbiased Z
  obtain ⟨r, n⟩ := exists_site (c.union c')
  rw [← bias_emb Z (perm (swap s r)) (F.perm_y _ s), On.fixed o (by grind), swap_apply_left]; exact h r (mt .inr n)

theorem bias_odd (s) : bias (F.y (even s)) (move odd Z) = 0 := by
  obtain ⟨S, c, o⟩ := exists_on Z
  obtain ⟨k, e⟩ := Site.exists_extend c odd.injective.injOn
  rw [move_eq o e]; exact F.bias_eq (On.image o k) fun ⟨r, m, x⟩ => odd_ne_even r s (e r m ▸ x)

theorem integrates_cov (s) (Z : L.Sub κ) : Integrates (fun u => cov (F.y s u) Z) 0 :=
  ((integrates_bias (F.y (even s)) (move odd Z)).sub ((F.y s).integrates_mean.mul (rk Z))).congr
    (fun u => by rw [cov, F.move_y, Emb.rk_eq, rk_top]; ring) (by simp [F.bias_odd, (F.semistable s).mean])

theorem cov_eq_zero {s} (h : ∀ u, cov Z (F.y s u) ≤ 0) : ∀ u, cov Z (F.y s u) = 0 :=
  (F.y s).in_of_ae (isClosed_eq (continuous_cov Z) continuous_const) (((F.integrates_cov s Z).congr (fun _ => cov_comm ..) rfl).ae_eq .zero h le_rfl)

theorem norm_le (s) : ‖F.y s‖ ^ 2 ≤ Nat.card Γ.ι * Γ.B ^ 2 := by
  rw [Flag.norm_sq]
  exact (MeasureTheory.integral_mono_ae (F.y s).integrable_sq (MeasureTheory.integrable_const _)
    (Eventually.mono (F.scores s) fun _ m => sq_le_sq' m.1 m.2)).trans (by simp)

end

theorem exists_limit {I : Type} {𝒰 : Ultrafilter I} {L : I → Lin} [∀ i, Sited (L i)] {K : Lin} [Sited K] [Complete K] (Λ : Nullstellensatz.SitedUltraproduct 𝒰 L K) [Λ.Termwise]
    (F : ∀ i, Flags Γ (L i)) : ∃ G : Flags Γ K, ∀ s, Λ.FlagLim (fun i => (F i).y s) (G.y s) := by
  choose y h using fun s => Λ.exists_flagLim (Set.countable_singleton s) (fun i => (F i).on_y s) fun i => (F i).scores s
  have b s {κ : Type} [Finite κ] {Z : ∀ i, (L i).Sub κ} (m : Families.supported L Z) : Tendsto (fun i => bias ((F i).y s) (Z i)) 𝒰 (𝓝 (bias (y s) (Λ.lim Z))) := by
    have : Λ.FlagLim (fun i => ((F i).y s).map (repeats κ)) ((y s).map (repeats κ)) :=
      ⟨⟨_, Set.countable_singleton s, fun i u => (On _).right ((F i).on_y s u)⟩, ⟨_, _, fun i => ((F i).scores s).map _⟩, fun u v l => by
        have e u : (Λ.lim fun i => repeats κ ((F i).y s u)) = repeats κ _ := Λ.lim_right ((h s).mem u)
        simpa only [Flag.map_apply, e] using ((h s).near l).imp (repeats κ).mono (repeats κ).mono⟩
    rw [bias, ← Λ.lim_left m]; exact this.meanOn (Families.left _ m)
  refine ⟨⟨y, fun g s u => ?_, fun s => (h s).lawSupportedIn_limit (.of_forall fun i => (F i).scores s), fun s => obeys_iff.2 fun p m u => ?_,
    fun s => ⟨tendsto_nhds_unique (h s).mean (by simp [((F _).semistable s).mean]), fun Z => ?_⟩, fun Z => ?_⟩, h⟩
  · exact congr($(((h s).perm g).unique (h (g s)) (.of_forall fun i => GaussianFoundations.Flag.ext ((F i).perm_y g s))) u)
  · refine ge_of_tendsto (((continuous_comap (letter p.1)).tendsto _).comp ((y s).tendsto_lt _)) (eventually_nhdsWithin_of_forall fun v (l : v < _) => ?_)
    refine ((h s).near (lt_sub_iff_add_lt.1 l)).1.trans (le_trans ?_ (Lin.Sub.comap_mono _ ((h s).near.le v)))
    rw [← Λ.lim_comap _ ((h s).mem v)]
    exact Λ.lim_mono ((h s).mem _) (Families.comap _ ((h s).mem v)) (.of_forall fun i => by simpa using obeys_iff.1 ((F i).obeys s) p m (v + p.2))
  · obtain ⟨Z, m, rfl⟩ := Λ.surjective Z
    exact le_of_tendsto' (b s m) fun i => ((F i).semistable s).le _
  · obtain ⟨Z, m, rfl⟩ := Λ.surjective Z
    exact m.imp fun S o => ⟨o.1, fun s n => tendsto_nhds_unique (b s m) (by simp [(F _).bias_eq (o.2 _) n])⟩

variable {ω : Approx Γ.toRules} (F : Flags Γ ω.L) {t : Tilt Γ.𝒟 ω.L α} {c : Cut t}

theorem bias_piece (j : c.J) (s) (Z : j.sub.lin.Sub κ) : bias ((F.y (even s)).map (induced j.sub)) Z = bias (F.y (even s)) (j.sub.lift Z) / j.wt := by
  have : bias _ (move odd (j.bot.right κ)) = 0 := F.bias_odd s
  rw [eq_div_iff j.wt_pos.ne', mul_comm, ← j.size_sub, bias_induced (y := F.y (even s)) j.sub fun _ => rfl, sub_eq_self]
  rwa [Lax.map_right] at this

theorem map_induced (j : c.J) (s u) : (F.y (even s)).map (induced j.sub) u = j.down (F.y s u) := congrArg (fun X => j.sub.lax X) (F.move_y even s u).symm

def piece (j : c.J) : Flags Γ j.sub.lin where
  y s := (F.y (even s)).map (induced j.sub)
  perm_y g s u := by rw [map_induced, map_induced, ← j.down_perm, F.perm_y]
  scores s := (F.scores _).map _
  obeys s := obeys_iff.2 fun p m u => j.sub.lax.le_comap (obeys_iff.1 (F.obeys _) p m u)
  semistable s := ⟨by
    have : bias _ (move odd (j.top.right Unit)) = 0 := F.bias_odd s
    rw [Lax.map_right] at this
    simpa [show bias _ (j.sub.top.right Unit) = 0 from this] using F.bias_piece j s (⊤ : j.sub.lin.Sub Unit),
    fun Z => (F.bias_piece j s Z).trans_le (div_nonpos_of_nonpos_of_nonneg ((F.semistable _).le _) j.wt_pos.le)⟩
  unbiased Z := let ⟨_, c, h⟩ := F.unbiased (j.sub.lift Z); ⟨_, c.preimage even.injective, fun s m => by rw [bias_piece, h _ m, zero_div]⟩

theorem piece_y (j : c.J) (s u) : (F.piece j).y s u = j.down (F.y s u) := F.map_induced ..

theorem sum_norm (c : Cut t) (s) : ∑ j : c.J, j.wt * ‖(F.piece j).y s‖ ^ 2 = Nat.card α * ‖F.y s‖ ^ 2 := by
  cases isEmpty_or_nonempty c.J; simp [← c.sum_wt]
  have p : (0 : ℝ) < Nat.card α := c.sum_wt ▸ Finset.sum_pos (fun j _ => j.wt_pos) Finset.univ_nonempty
  have g : Flag.Grades .univ (fun j : c.J => j.wt / Nat.card α) fun j => (induced (ι := Γ.ι) j.sub).comp (.ofEmb (move even)) :=
    ⟨fun j => (div_pos j.wt_pos p).le, fun X => by simp only [div_mul_eq_mul_div, ← Finset.sum_div]; exact (div_eq_iff p.ne').2 ((c.sum_rk_down X).trans (mul_comm ..))⟩
  rw [← g.norm_sq, Finset.mul_sum]; congr! 1 with j
  rw [← mul_assoc, mul_div_cancel₀ _ p.ne']; congr 3; exact GaussianFoundations.Flag.ext (F.piece_y j s)

theorem nearly_neutral [Exact ω.L] (t : Tilt Γ.𝒟 ω.L α) {s} (b : ∀ u, Bd (F.y s u)) (n : ∀ u, 0 ≤ dg (fun _ => 0) (F.y s u)) (u) {γ : ℝ} (p : 0 < γ) :
    ∀ᶠ c : Cut t in mesh t, -γ ≤ ∑ j : c.J, j.wt * dg (fun _ => 0) (j.down (F.y s u)) := by
  let e (X : ω.L.Sub Γ.ι) := t.a * ∑ b, cov X (t.Z b) + 2 * (t.bound + 1) * Nat.card α * rk X
  have : Continuous e := by unfold e cov; fun_prop
  obtain ⟨v, l, near⟩ := mem_nhdsLE_iff_exists_Icc_subset.1
    (((this.tendsto _).comp ((F.y s).tendsto_left u)).eventually_le_const (lt_add_of_pos_right _ (half_pos p)))
  obtain ⟨ε, q, small⟩ := exists_pos_mul_lt (mul_pos (sub_pos.2 l) (half_pos p)) (max (Γ.B - -Γ.B) 0 * (Nat.card α * Nat.card Γ.ι))
  filter_upwards [eventually_mesh t q, eventually_mesh t one_pos] with c l₁ l₂
  let gain (X : ω.L.Sub Γ.ι) := t.a * ∑ b, cov X (t.Z b) - ∑ j : c.J, j.μ * (cov X j.top - cov X j.bot)
  have le w : gain (F.y s w) ≤ ∑ j : c.J, j.wt * dg (fun _ => 0) (j.down (F.y s w)) := by
    have := c.le_sum_down (fun _ => 0) (b w)
    simp only [mul_add, Finset.sum_add_distrib, mul_left_comm (Cut.J.wt _) (Cut.J.μ _), Cut.J.rk_down] at this
    linarith [mul_nonneg (Nat.card α).cast_nonneg (n w)]
  have i : Integrates (fun w => gain (F.y s w)) 0 :=
    (((Integrates.sum .univ fun b => F.integrates_cov s (t.Z b)).mul t.a).sub
      (.sum .univ fun j : c.J => ((F.integrates_cov s j.top).sub (F.integrates_cov s j.bot)).mul j.μ)).congr (fun _ => rfl) (by simp)
  have := nonneg_of_mean_zero_of_le i (a := -Γ.B) (b := Γ.B) (ε := Nat.card α * (ε * Nat.card Γ.ι)) (m := gain (F.y s u) + γ / 2) l.le (by positivity) (fun w => ?_) (fun w m => ?_) fun w m => ?_
  · exact le_trans (le_of_mul_le_mul_left (by linarith) (sub_pos.2 l)) (le u)
  · rw [← c.sum_wt, Finset.sum_mul]
    exact (le w).trans (Finset.sum_le_sum fun j _ => mul_le_mul_of_nonneg_left ((Err.mono j.err l₁ (j.bd_down (b w))).trans (by grw [rk_le_card])) j.wt_pos.le)
  · obtain ⟨top, bot⟩ := Flag.lawSupportedIn_Icc_iff.1 (F.scores s)
    obtain h | h : F.y s w = ⊤ ∨ F.y s w = ⊥ := (not_and_or.1 m).imp (fun l => top_unique (top ▸ (F.y s).antitone (le_of_not_ge l))) fun l => bot w (not_le.1 l)
    all_goals rw [h]; simp [gain, cov_comm (⊤ : ω.L.Sub Γ.ι), cov_comm (⊥ : ω.L.Sub Γ.ι)]
  have k (j : c.J) (_ : j ∈ Finset.univ) : j.μ * (cov (F.y s u) j.top - cov (F.y s u) j.bot) - j.μ * (cov (F.y s w) j.top - cov (F.y s w) j.bot) ≤
      (t.bound + 1) * (j.wt * rk (j.down (F.y s w)) - j.wt * rk (j.down (F.y s u)) + (rk (F.y s w) - rk (F.y s u)) * j.wt) := by
    obtain ⟨a, b⟩ := abs_le.1 ((j.abs_μ t.bounded).trans (add_le_add le_rfl l₂))
    have x := mul_nonneg j.wt_pos.le (sub_nonneg.2 (rk_mono ((F.y s).antitone m.2)))
    have y := mul_nonneg j.wt_pos.le (sub_nonneg.2 (rk_mono (j.down.mono ((F.y s).antitone m.2))))
    rw [← j.rk_down, ← j.rk_down]; linarith [mul_le_mul_of_nonneg_right a y, mul_le_mul_of_nonneg_right b x]
  have k := Finset.sum_le_sum k
  have h : e (F.y s w) ≤ e (F.y s u) + γ / 2 := near m
  simp only [Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum, c.sum_rk_down, c.sum_wt] at k
  simp only [gain, e] at h ⊢; linarith

end Flags
end Maass.HardSubspace₂.Condition
