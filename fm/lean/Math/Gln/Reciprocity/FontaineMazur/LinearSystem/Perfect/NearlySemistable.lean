import Gln.Reciprocity.FontaineMazur.LinearSystem.Basic
import Gln.Reciprocity.FontaineMazur.LinearSystem.Perfect.HarderNarasimhanSlabs

noncomputable section

open Filter Topology MetricLattice ValuedModule

namespace FontaineMazurTheory.System

variable {Λ : DepthSpace} {ι κ : Type} [Fintype ι] [Fintype κ] {M : System Λ} {δ : ι → Λ} {γ : κ → Λ}
  {A' A : M.Sub ι} {S' S : M.Sub κ} {t c : ℝ}

variable (M) in
structure Thin (δ : ι → Λ) (T' T : M.Sub ι) (s ε : ℝ) : Prop where
  finDeg_left : M.FinDeg T'
  finDeg_right : M.FinDeg T
  lt : T' < T
  excess : M.ExcessLE δ (M.even T') (M.even T) s 0
  mean : (s - ε) * (val T - val T') ≤ M.deg δ T - M.deg δ T'

theorem Thin.pos {s ε} (h : M.Thin δ A' A s ε) : 0 < val A - val A' := sub_pos.2 (val_strictMono h.lt)

theorem Thin.mono {s ε ε'} (h : M.Thin δ A' A s ε) (le : ε ≤ ε') : M.Thin δ A' A s ε' :=
  ⟨h.1, h.2, h.3, h.4, le_trans (mul_le_mul_of_nonneg_right (by linarith) h.pos.le) h.5⟩

variable (M) in
def PieceBound (γ : κ → Λ) (S' S : M.Sub κ) (t c : ℝ) : Prop :=
  ∀ η > 0, ∃ ε > 0, ∀ {ι : Type} [Fintype ι] {δ : ι → Λ} {T' T s}, M.Thin δ T' T s ε → ∀ {V}, M.FinDeg V →
    M.between T' T S' ≤ V → V ≤ M.between T' T S →
    M.deg (prodTwist δ γ) V - M.deg (prodTwist δ γ) (M.left κ T') - (s + t) * (val V - val (M.left κ T')) ≤
      (c + η) * (val T - val T')

theorem PieceBound.mono {c'} (h : M.PieceBound γ S' S t c) (le : c ≤ c') : M.PieceBound γ S' S t c' := fun η hη => by
  obtain ⟨ε, hε, h⟩ := h η hη
  exact ⟨ε, hε, fun thin _ hV h₁ h₂ => (h thin hV h₁ h₂).trans (mul_le_mul_of_nonneg_right (by linarith) thin.pos.le)⟩

theorem act_mono (m) (h : A' ≤ A) : (M.act m).app A' ≤ (M.act m).app A := (Hom.app_le_app_iff _).2 h

theorem PieceBound.le (h : M.PieceBound γ S' S t c) (neutral : M.IsNeutral) {U} (hU : M.FinDeg U)
    (h₁ : M.even S' ≤ U) (h₂ : U ≤ M.even S) : M.deg γ U - t * val U ≤ c := by
  refine le_of_forall_pos_le_add fun η hη => ?_
  obtain ⟨ε, hε, h⟩ := h η hη
  have thin : M.Thin (0 : Unit → Λ) ⊥ ⊤ 0 ε :=
    ⟨.bot, .top, bot_lt_iff_ne_bot.2 fun e => by simpa using congr(val $e),
      ⟨by simp, by simp, by simp, fun U hU _ _ => by simpa using deg_nonpos hU⟩, by simp [neutral.deg_top, hε.le]⟩
  have eq (S : M.Sub κ) : M.between ⊥ ⊤ S = onSnd Unit ((M.act (.rename Move.exchange)).app (M.even S)) := by
    simp [between, right, (M.laws κ).rename_rename]
  have := h thin (hU.act (.rename Move.exchange)).onSnd (eq S' ▸ Sub.pi_mono fun _ => act_mono _ h₁)
    (eq S ▸ Sub.pi_mono fun _ => act_mono _ h₂)
  simpa [deg_onSnd _ _ (hU.act _), M.deg_act _ _ hU] using this

theorem IsComplete.closedDegree (h : M.IsComplete) (δ : ι → Λ) : ClosedDegree (L := M.Sub ι) M.FinDeg (M.deg δ) := by
  obtain ⟨K, pos, le⟩ := exists_deg_le δ
  exact ⟨.sup, .inf, deg_supermodular δ, h.isClosed δ, K * Fintype.card ι,
    fun A hA => (le hA).trans (mul_le_mul_of_nonneg_left (val_le_card A) pos.le)⟩

theorem exists_unfold : ∃ m, ∀ A : M.Sub ι, (M.act m).app (M.even (M.even A)) = M.even A := by
  refine ⟨.rename ⟨fun n => if n % 4 = 0 then n / 2 else 2 * n + 1, fun m n h => ?_⟩, fun A => ?_⟩
  · dsimp only at h; split_ifs at h <;> omega
  · simp only [even, (M.laws ι).rename_rename]
    congr 4
    ext n
    change (if 2 * (2 * n) % 4 = 0 then 2 * (2 * n) / 2 else _) = 2 * n
    split_ifs <;> omega

theorem IsComplete.le_of_thin (h : M.IsComplete) (δ : ι → Λ) (hA' : M.FinDeg A') (hA : M.FinDeg A) (le : A' ≤ A)
    (a : ℝ) {F e : M.Sub ι → ℝ} {K : ℝ} (lip : ∀ U V, e V - e U ≤ K * dist U V)
    (slab : ∀ η > 0, ∃ ε > 0, ∀ s U' U, M.even A' ≤ U' → U ≤ M.even A → M.Thin δ U' U s ε →
      F U - F U' ≤ (s - a) * (e U - e U') + η * (val U - val U'))
    (sign : ∀ U, M.FinDeg U → M.even A' ≤ U → U ≤ M.even A → ∀ B, B = A' ∨ B = A →
      M.deg δ B - a * val B < M.deg δ U - a * val U → e U ≤ e (M.even B))
    (tails : ∀ (u : ℕ → M.Sub ι) (B), (∀ n, M.FinDeg (u n)) → M.FinDeg B → Tendsto u atTop (𝓝 B) →
      Tendsto (fun n => M.deg δ (u n)) atTop (𝓝 (M.deg δ B)) →
      ∀ η > 0, ∀ᶠ n in atTop, F (u n) ≤ F B + η ∧ (u n ≤ B → F B ≤ F (u n) + η)) :
    F (M.even A) ≤ F (M.even A') := by
  have limit {u : ℕ → M.Sub ι} {B} (l : Tendsto u atTop (𝓝 B))
      (l' : Tendsto (fun n => M.deg δ (u n) - a * val (u n)) atTop (𝓝 (M.deg δ B - a * val B))) :
      Tendsto (fun n => M.deg δ (u n)) atTop (𝓝 (M.deg δ B)) := by
    simpa using l'.add (((continuous_val.tendsto B).comp l).const_mul a)
  refine (((h.closedDegree δ).sub_val a).interval (M.even A') (M.even A)).le_of_slabs
    ⟨hA'.act _, le_rfl, act_mono _ le⟩ ⟨hA.act _, act_mono _ le, le_rfl⟩ (·.2) lip (fun η hη => ?_)
    (fun U hU lt => sign U hU.1 hU.2.1 hU.2.2 _ (.inl rfl) (by simpa [M.deg_act _ _ hA'] using lt))
    (fun U hU lt => sign U hU.1 hU.2.1 hU.2.2 _ (.inr rfl) (by simpa [M.deg_act _ _ hA] using lt))
    (fun u hu l l' η hη => (tails u _ (fun n => (hu n).1) (hA'.act _) l (limit l l') η hη).mono fun _ H => H.1)
    (fun u hu l l' η hη => (tails u _ (fun n => (hu n).1) (hA.act _) l (limit l l') η hη).mono fun n H => H.2 (hu n).2.2)
  obtain ⟨ε₀, pos, slab⟩ := slab η hη
  filter_upwards [Ioc_mem_nhdsGT pos] with ε hε s U' U hU' hU lt
  obtain ⟨m, hm⟩ := exists_unfold (M := M) (ι := ι)
  suffices M.Thin δ U' U (s + a) ε by simpa using slab _ U' U hU'.1.2.1 hU.1.2.2 (this.mono hε.2)
  refine ⟨hU'.1.1, hU.1.1, lt, ⟨hU'.1.1.act _, hU.1.1.act _, act_mono _ lt.le, fun X hX h₁ h₂ => ?_⟩, ?_⟩
  · have := hU'.2 _ ⟨hX.act m, (hm A').ge.trans (act_mono _ ((act_mono _ hU'.1.2.1).trans h₁)),
      (act_mono _ (h₂.trans (act_mono _ hU.1.2.2))).trans (hm A).le⟩
    simp only [M.deg_act _ _ hX, M.deg_act _ _ hU'.1.1, val_hom_app] at this ⊢
    linarith
  · have := hU.2 _ hU'.1
    dsimp only at this
    linarith

theorem IsComplete.antitone_of_thin (h : M.IsComplete) {F : M.Sub ι → ℝ} (cont : Continuous F)
    (slab : ∀ η > 0, ∃ ε > 0, ∀ s U' U, M.Thin 0 U' U s ε → F U - F U' ≤ η * (val U - val U'))
    (hA' : M.FinDeg A') (hA : M.FinDeg A) (le : A' ≤ A) : F (M.even A) ≤ F (M.even A') := by
  refine h.le_of_thin 0 hA' hA le 0 (e := 0) (K := 0) (by simp) (fun η hη => ?_) (by simp) fun u B _ _ l _ η hη => ?_
  · obtain ⟨ε, hε, H⟩ := slab η hη
    exact ⟨ε, hε, fun s U' U _ _ thin => by simpa using H s U' U thin⟩
  · filter_upwards [Metric.tendsto_nhds.1 ((cont.tendsto B).comp l) η hη] with n (hn : |F (u n) - F B| < η)
    rw [abs_lt] at hn
    exact ⟨by linarith, fun _ => by linarith⟩

theorem left_inf_inf (le : A' ≤ A) (V) : M.left κ A' ⊓ (M.left κ A ⊓ V) = M.left κ A' ⊓ V := by
  rw [← inf_assoc, inf_eq_left.2 (left_mono le)]

theorem val_left_inf_sub (le : A' ≤ A) (V) : val (M.left κ A' ⊔ M.left κ A ⊓ V) - val (M.left κ A') =
    val (M.left κ A ⊓ V) - val (M.left κ A' ⊓ V) := by
  linarith [left_inf_inf le V ▸ val_sup_add_val_inf (M.left κ A') (M.left κ A ⊓ V)]

theorem deg_left_inf_sub_le (τ) (hA' : M.FinDeg A') (hA : M.FinDeg A) (le : A' ≤ A) {V} (hV : M.FinDeg V) :
    M.deg τ (M.left κ A ⊓ V) - M.deg τ (M.left κ A' ⊓ V) ≤
      M.deg τ (M.left κ A' ⊔ M.left κ A ⊓ V) - M.deg τ (M.left κ A') := by
  linarith [left_inf_inf le V ▸ deg_supermodular τ hA'.left (hA.left.inf hV)]

theorem PieceBound.deg_le (bound : M.PieceBound γ S' S t c) (h : M.IsComplete) (δ : ι → Λ) (hA' : M.FinDeg A')
    (hA : M.FinDeg A) (le : A' ≤ A) {V} (hV : M.FinDeg V) (lower : M.left κ A ⊓ M.right ι S' ≤ V)
    (upper : V ≤ M.left κ A' ⊔ M.right ι S) (a : ℝ) {r : ℝ} (hr : 0 ≤ r)
    (sign : ∀ U, M.FinDeg U → M.even A' ≤ U → U ≤ M.even A → ∀ B, B = A' ∨ B = A →
      M.deg δ B - a * val B < M.deg δ U - a * val U →
      val (M.left κ U ⊓ (M.act (Move.rename IndexRelabelling.even).first).app V) - r * val U ≤ val (M.left κ B ⊓ V) - r * val B) :
    M.deg (prodTwist δ γ) (M.left κ A ⊓ V) - M.deg (prodTwist δ γ) (M.left κ A' ⊓ V) ≤
      r * (M.deg δ A - M.deg δ A') + (c - a * r) * (val A - val A') +
        (t + a) * (val (M.left κ A ⊓ V) - val (M.left κ A' ⊓ V)) := by
  replace lower := act_mono (Move.rename IndexRelabelling.even).first lower
  replace upper := act_mono (Move.rename IndexRelabelling.even).first upper
  simp only [Hom.app_inf, Hom.app_sup, first_left, first_right] at lower upper
  have hW := hV.act (Move.rename IndexRelabelling.even).first
  have move (B) : M.left κ (M.even B) ⊓ (M.act (Move.rename IndexRelabelling.even).first).app V =
      (M.act (Move.rename IndexRelabelling.even).first).app (M.left κ B ⊓ V) := by rw [Hom.app_inf, first_left]
  generalize (M.act (Move.rename IndexRelabelling.even).first).app V = W at *
  have := h.le_of_thin δ hA' hA le a (e := fun U => val (M.left κ U ⊓ W) - r * val U) (K := Fintype.card κ + r)
    (F := fun U => M.deg (prodTwist δ γ) (M.left κ U ⊓ W) -
      (r * M.deg δ U + ((c - a * r) * val U + (t + a) * val (M.left κ U ⊓ W)))) ?_ ?_
    (by simpa only [move, val_hom_app] using sign) ?_
  · simp only [move, val_hom_app, M.deg_act, hA, hA', hA.left.inf hV, hA'.left.inf hV] at this
    linarith
  · intro U U'
    have h₁ := neg_le_of_abs_le ((abs_val_sub_val_le _ _).trans (dist_inf_inf_le_add (M.left κ U) (M.left κ U') W W))
    rw [dist_left, dist_self] at h₁
    linear_combination h₁ + r * le_of_abs_le (abs_val_sub_val_le U U')
  · intro η hη
    obtain ⟨ε, hε, bound⟩ := bound (η / 2) (half_pos hη)
    obtain ⟨ε', hε', small⟩ := exists_pos_mul_lt (half_pos hη) r
    refine ⟨min ε ε', lt_min hε hε', fun s U' U h₁ h₂ thin => ?_⟩
    have := bound (thin.mono (min_le_left ..)) (thin.1.left.sup (thin.2.left.inf hW))
      (sup_le_sup_left (le_inf inf_le_left (le_trans (by gcongr) lower)) _)
      (sup_le le_sup_left (by
        rw [between, inf_comm _ (M.right ι S), ← sup_inf_assoc_of_le _ (left_mono thin.lt.le), inf_comm]
        exact inf_le_inf_right _ (upper.trans (by gcongr))))
    rw [val_left_inf_sub thin.lt.le] at this
    linear_combination this + deg_left_inf_sub_le (prodTwist δ γ) thin.1 thin.2 thin.lt.le hW +
      r * (thin.mono (min_le_right ..)).mean + mul_le_mul_of_nonneg_right small.le thin.pos.le
  · intro u B hu hB l l' η hη
    have third : 0 < η / 3 := by positivity
    have lL := (continuous_left (κ := κ).tendsto B).comp l
    have rest := (l'.const_mul r).add ((Continuous.tendsto
      (f := fun U : M.Sub ι => (c - a * r) * val U + (t + a) * val (M.left κ U ⊓ W)) (by fun_prop) B).comp l)
    have full : Tendsto (fun n => M.deg (prodTwist δ γ) (M.left κ (u n))) atTop (𝓝 (M.deg (prodTwist δ γ) (M.left κ B))) := by
      simp only [deg_left, hu, hB]
      exact (l'.const_mul _).add (((continuous_val.tendsto B).comp l).const_mul _)
    have closed := h.closedDegree (prodTwist δ γ)
    filter_upwards [Metric.tendsto_nhds.1 rest _ third, Metric.tendsto_nhds.1 full _ third,
      closed.eventually_lt (fun n => (hu n).left.inf hW) (lL.inf_nhds tendsto_const_nhds) (lt_add_of_pos_right _ third),
      closed.eventually_lt (fun n => (hu n).left.sup (hB.left.inf hW)) (lL.sup_nhds tendsto_const_nhds)
        (lt_add_of_pos_right _ third)] with n h₁ h₂ h₃ h₄
    simp only [Real.dist_eq, abs_lt, Function.comp, sup_inf_self] at h₁ h₂ h₄
    exact ⟨by linarith, fun le => by linarith [deg_left_inf_sub_le (prodTwist δ γ) (hu n) hB le hW]⟩

end FontaineMazurTheory.System
