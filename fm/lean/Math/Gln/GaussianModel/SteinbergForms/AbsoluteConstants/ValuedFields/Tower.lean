import Gln.GaussianModel.SteinbergForms.AbsoluteConstants.ValuedFields.Formulas
import Gln.GaussianModel.Foundations.Galois.Roots.MostDegenerateFamily

noncomputable section
namespace SteinbergForms.Absolute.Valued
open GaussianFoundations Lin.Sub Filter Topology
open GaussianFoundations.Laurent (Op)
open SteinbergRankThree.Bundles.DeFinettiTheory (stable mem_graph)
variable {R : Type} [Ring R] {N : Lin} {ι κ α : Type} [Finite ι] [Finite κ] [Finite α] {r : Op N} {X : N.Sub ι} {m n : ℕ}

def tors (r : Op N) (n : ℕ) : N.Sub ι := (each (r ^ n)).ker

def down (r : Op N) (n : ℕ) (X : N.Sub ι) : N.Sub ι := (each (r ^ n)).image X

theorem mem_tors {v : ι → N.M} : v ∈ (tors r n : N.Sub ι) ↔ ∀ i, (r ^ n) (v i) = 0 := by simp [tors, funext_iff]

theorem mem_down {v} : v ∈ down r n X ↔ ∃ u ∈ X, (fun i => (r ^ n) (u i)) = v := Lin.Map.mem_image

@[simp] theorem tors_zero : (tors r 0 : N.Sub ι) = ⊥ := by ext; simp [mem_tors, funext_iff]

@[gcongr] theorem tors_mono (l : m ≤ n) : (tors r m : N.Sub ι) ≤ tors r n := fun _ => by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le' l
  simp +contextual [mem_tors, pow_add]

theorem tors_inf (l : m ≤ n) : X ⊓ tors r n ⊓ tors r m = X ⊓ tors r m := by rw [inf_assoc, inf_eq_right.2 (tors_mono (ι := ι) (r := r) l)]

@[gcongr] theorem down_mono {Y} (l : X ≤ Y) : down r n X ≤ down r n Y := Lin.Map.image_mono _ l

theorem down_inf_tors (r : Op N) (i j) (X : N.Sub ι) : down r i (X ⊓ tors r (i + j)) = down r i X ⊓ tors r j := by
  rw [down, down, ← Lin.Map.image_inf_preimage]; congr 2; ext; simp [mem_tors, add_comm i, pow_add]

theorem down_down (i j) : down r j (down r i X) = down r (j + i) X := by ext; simp [mem_down, pow_add]

theorem down_map (p : Mat ι κ) : down r n (X.map p) = (down r n X).map p := by ext; simp [mem_down]

theorem map_le_tors (p : Mat ι κ) (l : X ≤ tors r n) : X.map p ≤ tors r n :=
  Lin.Map.image_le_iff.1 ((down_map p).le.trans ((map_mono p (Lin.Map.image_le_iff.2 l)).trans (Lin.Sub.map_bot p).le))

theorem down_le (h : stable r X) (n) : down r n X ≤ X := Lin.Map.image_le_iff.2 fun v m => by
  induction n with
  | zero => simpa
  | succ n k => simpa [pow_succ'] using h _ (Lin.Map.mem_preimage.1 k)

theorem down_anti (h : stable r X) (l : m ≤ n) : down r n X ≤ down r m X := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le l
  grw [← down_down, down_le h]

theorem stable_tors {a : Op N} (c : Commute r a) : stable a (tors r n : N.Sub ι) := fun v m => mem_tors.2 fun i => by
  rw [← Op.mul_apply, c.pow_left n, Op.mul_apply, mem_tors.1 m, map_zero]

theorem stable_down {a : Op N} (c : Commute r a) (h : stable a X) : stable a (down r n X) := fun v m => by
  obtain ⟨u, k, rfl⟩ := mem_down.1 m
  exact mem_down.2 ⟨_, h u k, funext fun i => DFunLike.congr_fun (c.pow_left n) _⟩

theorem IsFormula.stable {s : Set R} {Y : Subs R ι} (h : IsFormula s Y) {a} (c : ∀ b ∈ s, Commute a b) (T : Mod R) : stable (T.act a) (Y T) :=
  h.mem fun b m _ v => mem_graph.2 ((DFunLike.congr_fun ((c b m).map T.act) _).symm.trans (congrArg _ (mem_graph.1 v)))

variable [Ranked N]

theorem rk_down (r : Op N) (n) (X : N.Sub ι) : rk (X ⊓ tors r n) + rk (down r n X) = rk X := Lin.Map.rk_exact ..

theorem rk_layer (r : Op N) (i j) (X : N.Sub ι) : rk (X ⊓ tors r (i + j)) = rk (X ⊓ tors r i) + rk (down r i X ⊓ tors r j) := by
  rw [← rk_down r i, down_inf_tors, tors_inf (Nat.le_add_right ..)]

theorem rk_tors_le (h : stable r X) (n : ℕ) : rk (X ⊓ tors r n) ≤ n * rk (X ⊓ tors r 1) := by
  induction n with
  | zero => simp
  | succ n k => rw [rk_layer]; push_cast; linarith [rk_mono (inf_le_inf_right (tors r 1) (down_le h n))]

theorem le_rk_tors (h : stable r X) (l : n ≤ m) : n * rk (down r m X ⊓ tors r 1) ≤ rk (X ⊓ tors r n) := by
  induction n with
  | zero => simp
  | succ n k => rw [rk_layer r n]; push_cast; linarith [k (by omega), rk_mono (inf_le_inf_right (tors r 1) (down_anti h (show n ≤ m by omega)))]

theorem rk_tors_one (r : Op N) : rk (tors r 1 : N.Sub Unit) = 1 - ‖r‖ := by rw [← Op.rk_ker]; congr 1; ext; simp [mem_tors, Unique.forall_iff]

theorem rk_tens_tors (X : N.Sub ι) : rk (X.tens (tors r n : N.Sub α)) = Nat.card α * rk (X ⊓ tors r n) := by
  rw [← rk_left]; congr 1; ext; simp [mem_tors]; grind

variable {ϖ : R} {K : Subs R ι} {w : ℝ} {𝒰 : Ultrafilter ℕ}

variable (ϖ) in
structure Tower where
  T : ℕ → Mod R
  central (a) : Commute ϖ a
  trunc ⦃ι : Type⦄ [Finite ι] ⦃K : Subs R ι⦄ ⦃m n : ℕ⦄ : IsKernel .univ K → n ≤ m → m * rk (K (T m) ⊓ tors ((T m).act ϖ) n) = n * rk (K (T n))

protected theorem IsKernel.tors {s : Set R} (m : ϖ ^ n ∈ s := by trivial) : IsKernel s (ι := ι) fun T => tors (T.act ϖ) n := by
  simpa [tors] using IsKernel.ker (ι := ι) m

namespace Tower

theorem exists_tendsto (central : ∀ a, Commute ϖ a) (T : ℕ → Mod R) {c : ℕ → ℝ} (z : w = 0 → Nonempty (Tower ϖ))
    (h : ∀ n : ℕ, Tendsto (fun i => c i * rk (tors ((T i).act ϖ) n : Lin.Sub _ Unit)) 𝒰 (𝓝 (w * n))) :
    ∃ H : Tower ϖ, ∀ ⦃ι : Type⦄ [Finite ι] ⦃K : Subs R ι⦄ (n : ℕ), IsKernel .univ K →
      Tendsto (fun i => c i * rk (K (T i) ⊓ tors ((T i).act ϖ) n)) 𝒰 (𝓝 (w * (n * rk (K (H.T n))))) := by
  choose P _ p using fun n i => (T i).exists_piece (C := (tors ((T i).act ϖ) n : Lin.Sub _ Unit)) bot_le (by simp) fun a => stable_tors ((central a).map _)
  choose H l using fun n => Mod.exists_limit 𝒰 (P n)
  have t ⦃ι : Type⦄ [Finite ι] ⦃K : Subs R ι⦄ (n : ℕ) (k : IsKernel .univ K) :
      Tendsto (fun i => c i * rk (K (T i) ⊓ tors ((T i).act ϖ) n)) 𝒰 (𝓝 (w * (n * rk (K (H n))))) := by
    simpa [mul_assoc, (p n _ k).2 rfl, rk_tens_tors] using (h n).mul ((k.continuous.tendsto _).comp (l n))
  obtain rfl | e := eq_or_ne w 0
  · exact ⟨(z rfl).some, by simpa only [zero_mul] using t⟩
  refine ⟨⟨H, central, fun ι _ K m n k l => mul_left_cancel₀ e (tendsto_nhds_unique (t m (k.inf .tors)) ?_)⟩, t⟩
  exact (t n k).congr fun i => by rw [inf_right_comm, tors_inf l]

theorem nonempty (central : ∀ a, Commute ϖ a) (h : ∀ m : ℕ, 0 < m → ∃ T : Mod R, T.act ϖ ^ m = 0 ∧ m * (1 - ‖T.act ϖ‖) ≤ 1) : Nonempty (Tower ϖ) := by
  choose T z l using fun m : ℕ => h _ m.succ_pos
  refine (exists_tendsto (𝒰 := hyperfilter ℕ) (w := 1) (c := fun m => m.succ) central T (by simp) fun n => ?_).nonempty
  refine (tendsto_const_nhds.congr' ((eventually_ge_atTop n).mono fun m o => ?_)).mono_left Nat.hyperfilter_le_atTop
  have b (n : ℕ) : m.succ * rk (tors ((T m).act ϖ) n : Lin.Sub _ Unit) ≤ n := by
    have := rk_tors_le (r := (T m).act ϖ) (X := (⊤ : Lin.Sub _ Unit)) (by simp) n
    simp only [top_inf_eq, rk_tors_one] at this
    grw [this, mul_left_comm, l, mul_one]
  obtain ⟨d, e⟩ := Nat.exists_eq_add_of_le (Nat.le_succ_of_le o)
  have := rk_layer ((T m).act ϖ) n d (⊤ : Lin.Sub _ Unit)
  rw [← e, show (tors ((T m).act ϖ) m.succ : Lin.Sub _ Unit) = ⊤ by ext; simp only [mem_tors, z]; simp] at this
  simp only [top_inf_eq, rk_top, Nat.card_unique, Nat.cast_one] at this
  have e : (m.succ : ℝ) = n + d := mod_cast e
  have c := rk_mono (inf_le_right (a := down ((T m).act ϖ) n (⊤ : Lin.Sub _ Unit)) (b := tors ((T m).act ϖ) d))
  rw [one_mul]
  exact (b n).antisymm' (by nlinarith [b d, (m.succ.cast_nonneg : (0 : ℝ) ≤ _)])

variable (H : Tower ϖ)

abbrev len (K : Subs R ι) (n : ℕ) : ℝ := n * rk (K (H.T n))

theorem rk_tors (l : n ≤ m) : m * rk (tors ((H.T m).act ϖ) n : Lin.Sub _ ι) = n * Nat.card ι := by simpa using H.trunc (IsKernel.top (ι := ι)) l

theorem tors_self (p : 0 < m) : (tors ((H.T m).act ϖ) m : Lin.Sub _ ι) = ⊤ := rk_eq_card.1 (mul_left_cancel₀ (by positivity) (H.rk_tors le_rfl))

def Last : Prop := ∀ (P Q : Tower ϖ) ⦃s t : ℝ⦄, 0 < s → 0 ≤ t →
  (∀ ⦃ι : Type⦄ [Finite ι] ⦃K : Subs R ι⦄ (n), IsKernel .univ K → (s + t) * H.len K n ≤ s * P.len K n + t * Q.len K n) →
    ∀ ⦃ι : Type⦄ [Finite ι] ⦃K : Subs R ι⦄ (n), IsKernel .univ K → P.len K n = H.len K n

include H in
theorem exists_last : ∃ H : Tower ϖ, H.Last := by
  let J := Σ' (ι : Type) (_ : Finite ι), {K : Subs R ι // IsKernel .univ K} × ℕ
  let f (T : ℕ → Mod R) (j : J) : ℝ := have := j.2.1; j.2.2.2 * rk (j.2.2.1.1 (T j.2.2.2))
  have c : Continuous f := continuous_pi fun ⟨_, _, k, n⟩ => continuous_const.mul (k.2.continuous.comp (continuous_apply n))
  have : IsClosed {T : ℕ → Mod R | ∀ (ι : Type) (_ : Finite ι) (K : Subs R ι) (m n : ℕ), IsKernel .univ K → n ≤ m →
      m * rk (K (T m) ⊓ tors ((T m).act ϖ) n) = n * rk (K (T n))} := by
    simp only [Set.ofPred_forall]
    iterate 7 refine isClosed_iInter fun _ => ?_
    rename_i ι _ K m n k _
    exact isClosed_eq (continuous_const.mul ((k.inf .tors).continuous.comp (continuous_apply m))) (continuous_const.mul (k.continuous.comp (continuous_apply n)))
  obtain ⟨_, ⟨T, t, rfl⟩, h⟩ := Galois.exists_last (this.isCompact.image c) ⟨_, H.T, @H.trunc, rfl⟩
  refine ⟨⟨T, H.central, @t⟩, fun P Q s t a b l ι i K n k => ?_⟩
  refine congrFun (?_ : f P.T = f T) ⟨ι, i, ⟨K, k⟩, n⟩
  obtain rfl | b := b.eq_or_lt
  · exact h _ ⟨P.T, @P.trunc, rfl⟩ _ ⟨P.T, @P.trunc, rfl⟩ s a s a fun ⟨_, _, k, n⟩ => by have := l n k.2; dsimp [f, len] at this ⊢; linarith
  · exact h _ ⟨P.T, @P.trunc, rfl⟩ _ ⟨Q.T, @Q.trunc, rfl⟩ s a t b fun ⟨_, _, k, n⟩ => l n k.2

variable {H}

theorem Last.cut (last : H.Last) (u : (𝒰 : Filter ℕ) ≤ atTop) {m : ℕ → ℕ} (deep : ∀ᶠ i in 𝒰, i < m i) {C : ∀ i, (H.T (m i)).N.Sub α}
    (st : ∀ i a, stable ((H.T (m i)).act a) (C i)) (le : ∀ i, C i ≤ tors ((H.T (m i)).act ϖ) (i + 1))
    (low : Tendsto (fun i => m i * rk (C i ⊓ tors ((H.T (m i)).act ϖ) 1)) 𝒰 (𝓝 w))
    (high : Tendsto (fun i => m i * rk (down ((H.T (m i)).act ϖ) i (C i))) 𝒰 (𝓝 w))
    (k : IsKernel .univ K) {d} (b : ∀ T, K T ≤ tors (T.act ϖ) d) (p : Mat ι κ) {ε : ℝ} (pos : 0 < ε) :
    ∀ᶠ i in 𝒰, m i * rk (((K (H.T (m i))).map p).tens (C i)) < w * (m i * rk ((K (H.T (m i))).map p)) + ε := by
  let r i := (H.T (m i)).act ϖ
  have m0 i : (0 : ℝ) ≤ m i := Nat.cast_nonneg _
  have late (n : ℕ) : ∀ᶠ i in 𝒰, n ≤ i + 1 ∧ n ≤ m i := by filter_upwards [deep, u (eventually_ge_atTop n)] with i _ (_ : n ≤ i); omega
  choose P p₁ p₂ using fun i => (H.T (m i)).exists_piece bot_le (by simp) (st i)
  choose Q q₁ q₂ using fun i => (H.T (m i)).exists_piece (le i) (st i) fun a => stable_tors ((H.central a).map _)
  let c i := m i * rk (C i)
  let e i := m i * (rk (tors (r i) (i + 1) : Lin.Sub _ α) - rk (C i))
  have sub {ι : Type} [Finite ι] {K : Subs R ι} (k : IsKernel .univ K) (i) : c i * rk (K (P i)) = m i * rk ((K _).tens (C i)) := by
    rw [mul_assoc, (p₂ i k).2 rfl]
  have quot {ι κ : Type} [Finite ι] [Finite κ] {K : Subs R ι} (k : IsKernel .univ K) (p : Mat ι κ) {i} (l : K _ ≤ tors (r i) (i + 1)) :
      Nat.card α * (m i * rk (K (H.T (m i)) ⊓ ker p)) + m i * rk (((K _).map p).tens (C i)) ≤ c i * rk (K (P i)) + e i * rk (K (Q i) ⊓ ker p) := by
    have := (q₂ i k).1 p
    rw [rk_tens_tors, rk_tens_tors, inf_eq_left.2 l, inf_eq_left.2 (map_le_tors p l), ← rk_exact p (K _)] at this
    rw [sub k]; linear_combination (m i : ℝ) * this
  have sum {ι : Type} [Finite ι] {K : Subs R ι} (k : IsKernel .univ K) (n) :
      ∀ᶠ i in 𝒰, Nat.card α * H.len K n ≤ c i * rk (K (P i) ⊓ tors ((P i).act ϖ) n) + e i * rk (K (Q i) ⊓ tors ((Q i).act ϖ) n) :=
    (late n).mono fun i l => by
      have := quot (k.inf (.tors (ϖ := ϖ) (n := n))) (0 : Mat ι ι) (inf_le_right.trans (tors_mono l.1))
      simp only [show ∀ N : Lin, (ker (0 : Mat ι ι) : N.Sub ι) = ⊤ by intro; ext; simp, inf_top_eq, H.trunc k l.2] at this
      exact (le_add_of_nonneg_right (mul_nonneg (m0 i) (rk_nonneg _))).trans this
  have free (T : Mod R) (n : ℕ) {c x : ℝ} (p : 0 ≤ c) (l : c * (1 - ‖T.act ϖ‖) ≤ x) : c * rk (tors (T.act ϖ) n : Lin.Sub _ Unit) ≤ x * n := by
    have := rk_tors_le (r := T.act ϖ) (X := (⊤ : Lin.Sub _ Unit)) (by simp) n
    simp only [top_inf_eq, rk_tors_one] at this
    grw [this, ← l]; apply le_of_eq; ring
  have e0 i : 0 ≤ e i := mul_nonneg (m0 i) (sub_nonneg.2 (rk_mono (le i)))
  have x₁ n i := free (P i) n (c := c i) (x := m i * rk (C i ⊓ tors (r i) 1)) (mul_nonneg (m0 i) (rk_nonneg _)) <| by
    have : rk (down (r i) 1 (C i)) ≤ rk (C i) * ‖(P i).act ϖ‖ := by simpa [down] using p₁ i ϖ
    linear_combination (m i : ℝ) * this - m i * rk_down (r i) 1 (C i)
  have x₂ n := (late 1).mono fun i l => free (Q i) n (x := Nat.card α - m i * rk (down (r i) i (C i))) (e0 i) <| by
    let D : Lin.Sub _ α := tors (r i) (i + 1)
    have a : rk (down (r i) 1 D ⊔ C i) - rk (C i) ≤ (rk D - rk (C i)) * ‖(Q i).act ϖ‖ := by simpa only [down, pow_one] using! q₁ i ϖ
    have b : down (r i) 1 D ≤ tors (r i) i := by simpa [D, add_comm 1 i] using (down_inf_tors (r i) 1 i (⊤ : Lin.Sub _ α)).le.trans inf_le_right
    have : (rk D - rk (C i)) * (1 - ‖(Q i).act ϖ‖) ≤ rk (tors (r i) 1 : Lin.Sub _ α) - rk (down (r i) i (C i)) := by
      linarith [rk_sup_add_inf (down (r i) 1 D) (C i), rk_down (r i) 1 D, rk_down (r i) i (C i), rk_mono (inf_le_right (a := D) (b := tors (r i) 1)),
        rk_mono ((inf_comm ..).le.trans (inf_le_inf_left (C i) b))]
    have t := H.rk_tors (ι := α) l.2
    push_cast at t; linear_combination (m i : ℝ) * this + t
  have rest := high.const_sub (Nat.card α : ℝ)
  have unit n := sum (IsKernel.top (ι := Unit)) n
  simp only [len, top_inf_eq, rk_top, Nat.card_unique, Nat.cast_one, mul_one] at unit
  obtain ⟨H₁, t₁⟩ := exists_tendsto (𝒰 := 𝒰) (w := w) (c := c) H.central P (fun _ => ⟨H⟩) fun n => by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' (((rest.mul_const (n : ℝ)).const_sub (Nat.card α * n : ℝ)).trans_eq (by ring_nf)) (low.mul_const _) ?_ (.of_forall (x₁ n))
    filter_upwards [unit n, x₂ n] with i _ _; linarith
  obtain ⟨H₂, t₂⟩ := exists_tendsto (𝒰 := 𝒰) (w := Nat.card α - w) (c := e) H.central Q (fun _ => ⟨H⟩) fun n => by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' (((low.mul_const (n : ℝ)).const_sub (Nat.card α * n : ℝ)).trans_eq (by ring_nf)) (rest.mul_const _) ?_ (x₂ n)
    filter_upwards [unit n] with i _; linarith [x₁ n i]
  have w₁ : 0 ≤ w := ge_of_tendsto' low fun i => mul_nonneg (m0 i) (rk_nonneg _)
  have w₂ : 0 ≤ Nat.card α - w := ge_of_tendsto rest ((x₂ 1).mono fun i l => by simpa using (mul_nonneg (e0 i) (rk_nonneg _)).trans l)
  have mean ⦃ι : Type⦄ [Finite ι] ⦃K : Subs R ι⦄ (n) (k : IsKernel .univ K) := ge_of_tendsto ((t₁ n k).add (t₂ n k)) (sum k n)
  have k' := k.inf (.comap p .bot)
  have e₁ : w * H₁.len K d = w * H.len K d := w₁.eq_or_lt.elim (by simp +contextual [eq_comm]) fun l => by
    rw [last H₁ H₂ l w₂ (fun _ _ _ n k => by simpa using mean n k) d k]
  have e₂ : (Nat.card α - w) * H₂.len (fun T => K T ⊓ ker p) d = (Nat.card α - w) * H.len (fun T => K T ⊓ ker p) d :=
    w₂.eq_or_lt.elim (fun e => by simp [← e]) fun l => by rw [last H₂ H₁ l w₁ (fun _ _ _ n k => by simpa [add_comm] using mean n k) d k']
  filter_upwards [late d, ((t₁ d k).add (t₂ d k')).eventually (gt_mem_nhds (lt_add_of_pos_right _ pos))] with i l h
  have a := H.trunc k l.2
  have a' := H.trunc k' l.2
  simp only [inf_eq_left.2 (b _), inf_eq_left.2 (inf_le_left.trans (b _))] at h a a'
  linear_combination quot k p ((b _).trans (tors_mono l.1)) + h + e₁ + e₂ - w * a - (Nat.card α - w) * a' - w * m i * rk_exact p (K (H.T (m i)))

end Tower
end SteinbergForms.Absolute.Valued
