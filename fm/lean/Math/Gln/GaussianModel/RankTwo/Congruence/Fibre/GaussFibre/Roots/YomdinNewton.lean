import Gln.GaussianModel.RankTwo.Points.Cuts.Yomdin
import Gln.GaussianModel.RankTwo.Foundations.Cuts.Basic
import Gln.GaussianModel.RankTwo.Congruence.Counting.Sums

noncomputable section
namespace RankTwoForms.Congruence.Fibre
open GaussianFoundations GaussianFoundations.Galois Maass Samp Finset RankTwoForms.Congruence.Count
variable {K : Lin} [Tensor K] {P : Type} {w : Weight P} {E J R : K.Sub Unit} {A B : P → K.Sub Unit} {X V N : Samp K P} {c d η x v n κ α θ Λ L : ℝ}

def Spends (w : Weight P) (X V : Samp K P) (d η : ℝ) : Prop := w.CutSharesBoundedOffCountable X.source X.kernel V.kernel d η

theorem wears_congr {A' : P → K.Sub Unit} [HasLim A] [HasLim A'] [HasLim B] (e : ∀ z, E ⊓ A z = E ⊓ A' z) (h : w.CutSharesBoundedOffCountable E A B d η) :
    w.CutSharesBoundedOffCountable E A' B d η := by
  obtain ⟨S, T, s, t, oE, a, b, h⟩ := h.exists_on E
  obtain ⟨S', s', -, a'⟩ := exists_common_sites E A'
  refine ⟨_, T, s.union s', t, fun n Y g c => le_of_eq_of_le (sum_congr rfl fun l m => congr_arg w <| funext fun z => ?_) <|
    h.enlarge Set.subset_union_left subset_rfl c⟩
  have := (c.sites l (mem_range.1 m)).1; have := On.image (b z) (g l)
  generalize perm (g l) (B z) = V at *
  have y (l) : Y l ≤ E := (c.anti l.zero_le).trans c.le
  have key (C) (o : On (S ∪ S') C) : Y l ⊓ (Y (l + 1) ⊔ (C ⊔ V)) = Y l ⊓ (Y (l + 1) ⊔ E ⊓ (E ⊓ C ⊔ V)) := by
    have := inf_inf_sup (N := E) (N' := ⊤) (A' := V) (by sites) o (by sites) (by sites)
    rw [inf_top_eq, top_inf_eq] at this
    rw [this, inf_comm E, ← sup_inf_assoc_of_le _ (y _), ← inf_assoc, inf_eq_left.2 (inf_le_of_left_le (y l))]
  rw [excess_eq_rank_sub_rank_inf₂, excess_eq_rank_sub_rank_inf₂, key _ (On.inl (a z)), key _ (On.inr (a' z)), e]

theorem spends_samp_iff_wears [HasLim A] : Spends w (sampledSystem₂ E A) V d η ↔ w.CutSharesBoundedOffCountable E A V.kernel d η := by
  obtain ⟨u, n, a⟩ := exists_perm E A
  rw [Spends, n, a]
  exact ⟨fun h => wears_congr (A := fun z => E ⊓ A z) (by simp) (by simpa using h.perm u⁻¹ 1),
    fun h => by simpa using (wears_congr (A' := fun z => E ⊓ A z) (by simp) h).perm u 1⟩

theorem Spends.add_le [HasLim A] {c' : ℝ} (h : Spends w (sampledSystem₂ E A) V d η) (j : J ≤ E) (r : R ≤ E) (first : ∀ d, Spends w (sampledSystem₂ J A) V d η → c ≤ d)
    (second : ∀ d, Spends w (sampledSystem₂ R fun z => A z ⊔ J) V d η → c' ≤ d) : c + c' ≤ d := by
  simp only [spends_samp_iff_wears] at *
  obtain ⟨S, T, s, t, o, -, -, h⟩ := h.exists_on J
  refine le_sub_iff_add_le'.1 (second _ ⟨S, T, s, t, fun n Y g k => ?_⟩)
  have sub {Z Z' d} (h : w.CutSharesBoundedOff Z A V.kernel S T d η) (l : Z' ≤ Z) : w.CutSharesBoundedOff Z' A V.kernel S T d η :=
    fun _ _ _ k => h ⟨k.le.trans l, k.anti, k.sites⟩
  have left (i) (le : i ≤ n) : w.CutSharesBoundedOff (Y i ⊔ J) A V.kernel S T
      (d + i * η - ∑ l ∈ range i, w fun z => exc (Y l) (Y (l + 1) ⊔ (A z ⊔ J ⊔ perm (g l) (V.kernel z)))) η := by
    induction i with
    | zero => simpa using sub h (sup_le (k.le.trans r) j)
    | succ i ih =>
      obtain ⟨a, b⟩ := k.sites i le
      refine ((ih (by omega)).step (sup_le_sup_right (k.anti i.le_succ) J) a (by sites)).mono ?_
      have := w.share_mono (J := Y i) (J' := Y i ⊔ J) (A := fun z => Y (i + 1) ⊔ (A z ⊔ J ⊔ perm (g i) (V.kernel z)))
        (A' := fun z => Y (i + 1) ⊔ J ⊔ (A z ⊔ perm (g i) (V.kernel z))) (fun z => by order) le_sup_left
      rw [sum_range_succ]; push_cast; unfold Weight.share at this; linarith
  linarith [first _ ⟨S, T, s, t, sub (left n le_rfl) le_sup_right⟩]

def scaled (w : Weight P) (X : Samp K P) (κ x t : ℝ) : ℝ := X.hull w (t * κ) / (κ * x)

variable [Complete K]

theorem Spends.yield_le (h : Spends w X V d (θ ^ 2 * (x * v))) (size : V.size = 1) (rank : ∀ z, V.rank z = v) {k : ℕ} {p t : ℕ → ℝ}
    (mono : StrictMono p) (p0 : 0 ≤ p 0) (t0 : ∀ j < k, 0 ≤ t j) (θ1 : θ < 1) (θ0 : 0 < θ) (x0 : 0 < x) (v0 : 0 < v) (κ0 : 0 < κ) (α0 : 0 < α) :
    (1 - θ) * (x / α) * (yield k p t (scaled w X κ x) (scaled w (X * V) (κ * α) (x * v)) - θ * yield k p t id 0) ≤ d := by
  obtain ⟨S, T, cS, cT, n, a, b, h⟩ := Weight.CutSharesBoundedOffCountable.exists_on h X.source
  rw [sq, mul_assoc] at h
  have := sub_pos.2 θ1
  have pos (i) : 0 < p (i + 1) := p0.trans_lt (mono i.succ_pos)
  have claim (i) (le : i ≤ k) : ∃ Y ≤ X.source, w.CutSharesBoundedOff Y X.kernel V.kernel S T (d - (1 - θ) * (x / α) *
      (yield i p t (scaled w X κ x) (scaled w (X * V) (κ * α) (x * v)) - θ * yield i p t id 0 + exc X.source Y / (κ * x) / p (i + 1)))
      (θ * (θ * (x * v))) := by
    induction i with
    | zero => exact ⟨_, le_rfl, by simpa [yield] using h⟩
    | succ i ih =>
      obtain ⟨Y, y, h⟩ := ih (by omega)
      have := pos i; have := p0.trans (mono.monotone i.zero_le); have := t0 i le
      have gap := sub_pos.2 (mono i.lt_add_one)
      obtain ⟨Z, z, s, h⟩ := SampledCutSharesBounded.exists_le rank size cS cT n a b θ0.le θ1 (by positivity) h y (u := p (i + 1) * (κ * α)) (by positivity)
      refine ⟨Z, z.trans y, h.mono ?_⟩
      specialize s (p i * (κ * α)) _ (by positivity) (by gcongr; linarith) le_rfl
      have slope : w.share X.kernel Z / x - θ ≤
          (scaled w (X * V) (κ * α) (x * v) (p (i + 1)) - scaled w (X * V) (κ * α) (x * v) (p i)) / (p (i + 1) - p i) := by
        unfold scaled; grw [← s]; apply le_of_eq; field_simp; ring
      have hull : scaled w X κ x (t i) ≤ exc X.source Z / (κ * x) + t i * (w.share X.kernel Z / x) := by
        unfold scaled Samp.hull; grw [w.hull_le _ _ _ Z]; apply le_of_eq; field_simp
      have e : (rk Y - rk Z) / (p (i + 1) * (κ * α)) = x / α * ((exc X.source Z - exc X.source Y) / (κ * x) / p (i + 1)) := by
        rw [excess_of_ge₂ y, excess_of_ge₂ (z.trans y)]; field_simp; ring
      have := sub_nonneg.2 (inv_anti₀ (pos i) (mono (i + 1).lt_add_one).le)
      simp only [yield, sum_range_succ, e, id, Pi.zero_apply]
      linear_combination (1 - θ) * (x / α) * ((p (i + 1))⁻¹ - (p (i + 1 + 1))⁻¹) * (hull + t i * slope)
  obtain ⟨Y, -, h⟩ := claim k le_rfl
  have := pos k; have := exc_nonneg X.source Y
  exact le_trans (by gcongr _ * ?_; exact le_add_of_nonneg_right (by positivity)) (sub_nonneg.1 h.nonneg)

variable [IsRich K] [w.IsMean]

theorem spends_of_flat (t : X.RankLE w x) (x0 : 0 ≤ x) (s : ∀ z, N.rank z = n) (k : ∀ z, V.rank z = v) (size : V.size = 1)
    (lo : (1 - η) * Λ * (n * v) ≤ (N * V).hull w Λ) (hi : (X * N).hull w L ≤ L * (c * (x * n))) (n0 : 0 < n) (v0 : 0 < v) (l : 0 < Λ) (L0 : 0 < L) :
    Spends w X V ((X * N).hull w L / (Λ * n)) ((η + c) * (x * v)) := by
  obtain ⟨⟨U, cU, oX, a⟩, R, cR, -, b⟩ := And.intro (exists_common_sites X.source X.kernel) (exists_common_sites ⊤ V.kernel)
  refine ⟨U, R, cU, cR, fun m Y g chain => ?_⟩
  choose W cW oY using fun i => GaussianFoundations.exists_on (Y i)
  obtain ⟨M, C, Z, cZ, d', oM, oC, -, rfl⟩ := N.exists_off (cU.union (Set.countable_iUnion fun i => (cW i).union (cR.image (g i))))
  simp only [Set.disjoint_union_left, Set.disjoint_iUnion_left] at d'
  obtain ⟨dU, d'⟩ := d'
  have := HasLim.of_on cZ oC
  have eq : (X * sampledSystem₂ M C).hull w L = w.hull L (X.source ⊓ M) fun z => X.kernel z ⊔ C z := by
    rw [← hull_sampled _ _ _ L0.le, ← sampled_mul_of_disjoint dU oX a oM oC, sampled_source_kernel]
  obtain ⟨Q, q, oQ⟩ : ∃ Q, w.IsMinimiser L (X.source ⊓ M) (fun z => X.kernel z ⊔ C z) Q ∧ On (U ∪ Z) Q :=
    ⟨_, w.isMinimiser L _ _, w.on_minimiser L (by sites) (by sites)⟩
  rw [eq, ← q.eq] at hi ⊢
  have small : w.share (fun z => X.kernel z ⊔ C z) Q ≤ c * (x * n) := le_of_mul_le_mul_left (by linarith [exc_nonneg (X.source ⊓ M) Q]) L0
  have y (i : ℕ) := (chain.anti i.zero_le).trans chain.le
  have step (i) (lt : i ∈ range m) : Λ * n * (w fun z => exc (Y i) (Y (i + 1) ⊔ (X.kernel z ⊔ perm (g i) (V.kernel z)))) ≤
      exc (Y i ⊓ M) Q - exc (Y (i + 1) ⊓ M) Q + Λ * n * ((η + c) * (x * v)) := by
    obtain ⟨d, o⟩ := chain.sites i (mem_range.1 lt)
    have e : sampledSystem₂ ⊤ (fun z => perm (g i) (V.kernel z)) = V := by simpa [samp_top_kernel size] using sampled_perm (g i) ⊤ V.kernel
    replace b (z) := On.image (b z) (g i)
    have o₁ := On.compl (oY i) (d' i).1.symm; have o₂ := On.compl (oY (i + 1)) (d' _).1.symm
    replace d' := (d' i).2; clear oY
    have flat := (t.sub (Y := sampledSystem₂ (Y i) X.kernel) (by simpa using isSub_sampled_of_le (A := X.kernel) (y i))).deficit_mul_le (sampledSystem₂ M C * V) l.le
    grw [show (sampledSystem₂ M C * V).deficit w Λ = _ from congrArg (Λ * · - _) ((HasRank.of_forall s).mul (.of_forall k)).mean_eq, ← lo] at flat
    rw [← e, sampledSystem_mul oM oC (by simp) (by sites), inf_top_eq, sampledSystem_mul (S := (Z ∪ g i '' R)ᶜ) (by sites) (by sites) (by sites) (by sites),
      deficit_sampled _ _ _ l.le, Weight.IsMean.mass_eq] at flat
    let D z := X.kernel z ⊔ (C z ⊔ perm (g i) (V.kernel z))
    have gain : (w fun z => exc (Y i) (Y (i + 1) ⊔ (X.kernel z ⊔ perm (g i) (V.kernel z))) * n) ≤
        w fun z => exc (Y i ⊓ M) (D z ⊔ (Y (i + 1) ⊓ M ⊔ Q)) + exc Q (X.kernel z ⊔ C z) * v := w.mono fun z => by
      rw [← s z, ← k z]; conv_rhs => rhs; rw [← e]
      rw [rank_sampledSystem, rank_sampledSystem, ← excess_inf_sup_of_on_compl₂ (S := Zᶜ) (by sites) (by sites) (by sites) (by sites),
        ← excess_inf_sup_of_on_compl₂ oQ (by sites) (by sites) (by sites), inf_top_eq]
      refine (excess_triangle₄ _ (D z ⊔ (Y (i + 1) ⊓ M ⊔ Q)) _).trans (add_le_add le_rfl ((excess_mono₃ ?_ ?_).trans (excess_sup_right_le _ _ (D z ⊔ Y (i + 1))))) <;>
        unfold D <;> order
    have tele : exc (Y i ⊓ M) (Y (i + 1) ⊓ M ⊔ Q) = exc (Y i ⊓ M) Q - exc (Y (i + 1) ⊓ M) Q := by
      simp only [exc, ← sup_assoc, sup_of_le_left (inf_le_inf_right M (chain.anti i.le_succ))]; ring
    have quot := w.mul_share_quot_le (Y i ⊓ M) (Y (i + 1) ⊓ M ⊔ Q) D l.le
    simp only [Weight.map_add, Weight.mul_const] at gain
    unfold Weight.share at quot small
    linear_combination Λ * gain + quot + flat + tele + Λ * v * small
  replace step := sum_le_sum step
  rw [← mul_sum, sum_add_distrib, sum_range_sub' fun i => exc (Y i ⊓ M) Q, sum_const, card_range, nsmul_eq_mul] at step
  rw [← sub_le_iff_le_add, le_div_iff₀ (by positivity)]
  linear_combination step + excess_mono₃ (inf_le_inf_right M (y 0)) (le_refl Q) + exc_nonneg (Y m ⊓ M) Q + L * w.share_nonneg (fun z => X.kernel z ⊔ C z) Q

omit [Complete K] [IsRich K] [w.IsMean] in
theorem hull_pieces_mul [HasLim A] (j : J ≤ E) (r : R ≤ E) (N : Samp K P) (l : 0 ≤ Λ) :
    (sampledSystem₂ J A * N).hull w Λ + (sampledSystem₂ R (fun z => A z ⊔ J) * N).hull w Λ ≤ (sampledSystem₂ E A * N).hull w Λ := by
  obtain ⟨⟨U, cU, e, a⟩, W, cW, o₁, o₂⟩ := And.intro (exists_common_sites E A) (Sys.exists_sites J R)
  obtain ⟨M, C, Z, cZ, d, m, c, -, rfl⟩ := N.exists_off (cU.union cW)
  have := HasLim.of_on cZ c
  iterate 3 rw [sampledSystem_mul (S := Zᶜ) (by sites) (by sites) (by sites) (by sites), hull_sampled _ _ _ l]
  exact le_trans (add_le_add le_rfl (w.hull_mono le_rfl (inf_le_inf_right M r) (fun z => by order) l)) (w.hull_add_quot (inf_le_inf_right M j) _ l)

end RankTwoForms.Congruence.Fibre
