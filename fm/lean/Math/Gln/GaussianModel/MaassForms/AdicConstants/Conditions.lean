import Gln.GaussianModel.MaassForms.AdicConstants.SmithNormalForm

noncomputable section
namespace Maass.Adic
open Filter Topology Matrix Set Module Real
open Fintype (card)

variable {σ : Scale} {E : Type} [NontriviallyNormedField E] {ι κ : σ → Type} [∀ i, Fintype (ι i)] [∀ i, Fintype (κ i)]
  {α : σ → Type*} {P Q : Cond E ι} {Y Z : ∀ i, Submodule E (ι i → E)} {c : ℝ} {W : Type*} [SeminormedAddCommGroup W] [NormedSpace E W]

theorem uniformly {X : σ → Type*} [∀ i, Zero (X i)] {S p : ∀ i, X i → Prop} (z : ∀ i, S i 0)
    (h : ∀ x : ∀ i, X i, (∀ i, S i (x i)) → ∀ᶠ i in σ.𝒰, p i (x i)) : ∀ᶠ i in σ.𝒰, ∀ x, S i x → p i x := by
  have (i : σ) : ∃ x, S i x ∧ (p i x → ∀ y, S i y → p i y) := by have := z i; grind
  choose x s k using this
  exact (h x s).mono k

variable (σ E) in
theorem exists_scalar (C : ℝ) : ∃ D ≥ C, ∃ t : σ → E, ∀ i, ‖t i‖ = exp (D * σ.N i) := by
  obtain ⟨t, h⟩ := NormedField.exists_lt_norm E (exp C)
  have p := (exp_pos C).trans h
  exact ⟨log ‖t‖, (le_log_iff_exp_le p).2 h.le, (t ^ σ.N ·), fun i => by rw [mul_comm, exp_nat_mul, exp_log p, norm_pow]⟩

theorem Moderate.smul {x : ∀ i, α i → W} (h : Moderate x) {t : σ → E} {C} (l : ∀ᶠ i in σ.𝒰, ‖t i‖ ≤ exp (C * σ.N i)) : Moderate fun i => t i • x i :=
  h.mono C (l.mono fun i l r _ k u => by grw [Pi.smul_apply, norm_smul, l, k])

theorem Null.smul {x : ∀ i, α i → W} (h : Null x) {t : σ → E} {C} (l : ∀ᶠ i in σ.𝒰, ‖t i‖ ≤ exp (C * σ.N i)) : Null fun i => t i • x i :=
  h.mono C (l.mono fun i l r _ k u => by grw [Pi.smul_apply, norm_smul, l, k])

theorem moderate_iff {x : ∀ i, ι i → W} : Moderate x ↔ ∃ C, ∀ᶠ i in σ.𝒰, ‖x i‖ ≤ exp (C * σ.N i) := by
  simp only [Moderate, pi_norm_le_iff_of_nonneg (exp_nonneg _)]

theorem null_iff {x : ∀ i, ι i → W} : Null x ↔ ∀ C, ∀ᶠ i in σ.𝒰, ‖x i‖ ≤ exp (C * σ.N i) := by
  simp only [Null, pi_norm_le_iff_of_nonneg (exp_nonneg _)]

theorem bounded_of_forall {a : ∀ i, Matrix (κ i) (ι i) E} (h : ∀ x, Moderate x → Moderate fun i => a i *ᵥ x i) : Bounded a := by
  choose x l k using fun i => exists_column (a i)
  exact (moderate_iff.1 (h x (.of_le_one l))).imp fun _ h => h.mono fun i h u v => (k i u v).trans h

theorem null_of_forall {a : ∀ i, Matrix (κ i) (ι i) E} (h : ∀ x, Moderate x → Kills a x) : Null fun i (p : κ i × ι i) => a i p.1 p.2 := by
  choose x l k using fun i => exists_column (a i)
  exact fun C => (null_iff.1 (h x (.of_le_one l)) C).mono fun i h _ => (k i _ _).trans h

def dim (Y : ∀ i, Submodule E (ι i → E)) : ℝ := limUnder (σ.𝒰 : Filter σ) fun i => (finrank E (Y i) / card (ι i) : ℝ)

theorem finrank_le_card {n : Type} [Fintype n] (Y : Submodule E (n → E)) : finrank E Y ≤ card n := by simpa using Y.finrank_le

theorem tendsto_ratio {d e : σ → ℕ} (l : d ≤ e) : Tendsto (fun i => (d i / e i : ℝ)) σ.𝒰 (𝓝 (limUnder (σ.𝒰 : Filter σ) fun i => (d i / e i : ℝ))) :=
  tendsto_nhds_limUnder <| ((isCompact_Icc (a := (0 : ℝ)) (b := 1)).ultrafilter_le_nhds' (σ.𝒰.map _)
    (Eventually.of_forall (f := (σ.𝒰 : Filter σ)) fun i => ⟨by positivity, div_le_one_of_le₀ (Nat.cast_le.2 (l i)) (by simp)⟩)).imp fun _ h => h.2

theorem tendsto_dim (Y : ∀ i, Submodule E (ι i → E)) : Tendsto (fun i => (finrank E (Y i) / card (ι i) : ℝ)) σ.𝒰 (𝓝 (dim Y)) :=
  tendsto_ratio fun _ => finrank_le_card _

theorem dim_nonneg (Y : ∀ i, Submodule E (ι i → E)) : 0 ≤ dim Y := ge_of_tendsto' (tendsto_dim Y) fun _ => by positivity

theorem dim_le_one (Y : ∀ i, Submodule E (ι i → E)) : dim Y ≤ 1 :=
  le_of_tendsto' (tendsto_dim Y) fun _ => div_le_one_of_le₀ (Nat.cast_le.2 (finrank_le_card _)) (by simp)

theorem Within.mono (h : Within Y P) (l : ∀ x, Moderate x → P x → Q x) : Within Y Q := fun x m k => l x m (h x m k)

theorem Within.anti (h : Within Y P) (l : Z ≤ Y) : Within Z P := fun x m k => h x m fun i => l i (k i)

theorem Within.dim_le (h : Within Y P) : dim Y ≤ share P :=
  le_ciSup (f := fun Y : {Y // Within Y P} => dim Y.1) ⟨1, forall_mem_range.2 fun _ => dim_le_one _⟩ ⟨Y, h⟩

theorem share_le (p : 0 ≤ c) (h : ∀ Y, Within Y P → dim Y ≤ c) : share P ≤ c := Real.iSup_le (fun Y => h _ Y.2) p

theorem share_nonneg (P : Cond E ι) : 0 ≤ share P := Real.iSup_nonneg fun _ => dim_nonneg _

theorem share_le_one (P : Cond E ι) : share P ≤ 1 := share_le zero_le_one fun _ _ => dim_le_one _

theorem share_mono (h : ∀ x, Moderate x → P x → Q x) : share P ≤ share Q := share_le (share_nonneg Q) fun _ w => (w.mono h).dim_le

theorem Within.le_share (h : Within Y P) (l : ∀ c' < c, ∀ᶠ i in σ.𝒰, c' ≤ finrank E (Y i) / card (ι i)) : c ≤ share P :=
  le_of_forall_lt_imp_le_of_dense fun _ k => (ge_of_tendsto (tendsto_dim Y) (l _ k)).trans h.dim_le

variable {a : ∀ i, Matrix (α i) (ι i) E}

theorem within_kills : Within Y (Kills a) ↔ ∀ C : ℝ, ∀ᶠ i in σ.𝒰, ∀ x ∈ Y i, ∀ u, ‖(a i *ᵥ x) u‖ ≤ Real.exp (C * σ.N i) * ‖x‖ := by
  refine ⟨fun h C => ?_, fun h x m k C => ?_⟩
  · filter_upwards [uniformly (S := fun i x => x ∈ Y i ∧ ∀ u, ‖x u‖ ≤ 1) (p := fun i x => ∀ u, ‖(a i *ᵥ x) u‖ ≤ exp (C * σ.N i)) (by simp)
      fun x s => h x (.of_le_one (s · |>.2)) (s · |>.1) C] with i h x m u
    obtain rfl | n := eq_or_ne x 0; simp
    have : Nonempty (ι i) := (Function.ne_iff.1 n).nonempty
    obtain ⟨v, e : ‖x v‖ = ‖x‖⟩ := (IsGreatest.pi_norm x).1
    have p := norm_pos_iff.2 n
    simpa [mulVec_smul, e, inv_mul_le_iff₀' p] using h ((x v)⁻¹ • x) ⟨(Y i).smul_mem _ m, by simp [e, inv_mul_le_iff₀ p, norm_le_pi_norm]⟩ u
  obtain ⟨D, l⟩ := moderate_iff.1 m
  filter_upwards [h (C - D), l] with i h l u
  grw [h _ (k i), l, ← exp_add, ← add_mul, sub_add_cancel]

theorem exists_within_kills (h : ∀ c' < c, ∀ C : ℝ, ∀ᶠ i in σ.𝒰, ∃ Y : Submodule E (ι i → E),
    c' ≤ finrank E Y / card (ι i) ∧ ∀ x ∈ Y, ∀ u, ‖(a i *ᵥ x) u‖ ≤ Real.exp (C * σ.N i) * ‖x‖) : ∃ Y, Within Y (Kills a) ∧ c ≤ dim Y := by
  obtain ⟨s, -, l, t⟩ := exists_seq_strictMono_tendsto c
  obtain ⟨m, slow, h⟩ := σ.exists_slow fun m => h _ (l m) (-m)
  obtain ⟨Y, h⟩ := skolem.1 h
  refine ⟨Y, within_kills.2 fun C => ?_, le_of_tendsto_of_tendsto (t.comp slow) (tendsto_dim Y) (h.mono fun _ h => h.1)⟩
  filter_upwards [h, (tendsto_natCast_atTop_atTop.comp slow).eventually_ge_atTop (-C)] with i h l x k u
  exact (h.2 x k u).trans (by gcongr; exact neg_le.1 l)

theorem le_share_kills (h : ∀ c' < c, ∀ C : ℝ, ∀ᶠ i in σ.𝒰, ∃ Y : Submodule E (ι i → E),
    c' ≤ finrank E Y / card (ι i) ∧ ∀ x ∈ Y, ∀ u, ‖(a i *ᵥ x) u‖ ≤ Real.exp (C * σ.N i) * ‖x‖) : c ≤ share (Kills a) :=
  let ⟨_, w, l⟩ := exists_within_kills h; l.trans w.dim_le

theorem IsCond.exists_dim_eq (h : IsCond P) : ∃ Y, Within Y P ∧ dim Y = share P := by
  obtain ⟨a, -, e⟩ := h
  obtain ⟨Y, w, l⟩ := exists_within_kills (a := a) (c := share P) fun c l C => by
    obtain n | p := le_total c 0
    · exact .of_forall fun _ => ⟨⊥, by simpa⟩
    obtain ⟨Y, w, l⟩ : ∃ Y, Within Y P ∧ c < dim Y := by contrapose! l; exact share_le p l
    filter_upwards [(tendsto_dim Y).eventually_const_le l, within_kills.1 (w.mono fun x m => (e x m).1) C] with i a b using ⟨_, a, b⟩
  have w := w.mono fun x m => (e x m).2
  exact ⟨Y, w, w.dim_le.antisymm l⟩

theorem IsCond.exists_within (h : IsCond P) : ∃ Y, Within Y P ∧ Tendsto (fun i => (finrank E (Y i) / card (ι i) : ℝ)) σ.𝒰 (𝓝 (share P)) :=
  let ⟨Y, w, e⟩ := h.exists_dim_eq; ⟨Y, w, e ▸ tendsto_dim Y⟩

theorem le_share_of_card (a : ∀ i, Matrix (κ i) (ι i) E) (h : Tendsto (fun i => ((card (ι i) - card (κ i)) / card (ι i) : ℝ)) σ.𝒰 (𝓝 c)) :
    c ≤ share (Kills a) := by
  refine (le_of_tendsto_of_tendsto' h (tendsto_dim fun i => LinearMap.ker (a i).mulVecLin) fun i => ?_).trans
    (Within.dim_le fun x _ m => Null.zero.congr (.of_forall fun i => (m i).symm))
  have e := (a i).mulVecLin.finrank_range_add_finrank_ker
  have l := finrank_le_card (LinearMap.range (a i).mulVecLin)
  rw [finrank_fintype_fun_eq_card] at e
  gcongr; rw [sub_le_iff_le_add]; norm_cast; omega

theorem IsCond.congr (h : IsCond P) (e : ∀ x, Moderate x → (P x ↔ Q x)) : IsCond Q := h.imp fun _ h => ⟨h.1, fun x m => (e x m).symm.trans (h.2 x m)⟩

variable [IsUltrametricDist E]

theorem isCond_null_family [IsUltrametricDist W] (f : ∀ i, α i → (ι i → E) →ₗ[E] W)
    (h : ∀ x, Moderate x → Moderate fun i a => f i a (x i)) : IsCond fun x => Null fun i a => f i a (x i) := by
  classical
  let Λ i := {x : ι i → E | ‖x‖ ≤ exp (σ.N i * σ.N i) ∧ ∀ a, ‖f i a x‖ ≤ 1}
  have mem {x} (m : Moderate x) (l : ∀ᶠ i in σ.𝒰, ∀ a, ‖f i a (x i)‖ ≤ 1) : ∀ᶠ i in σ.𝒰, x i ∈ Λ i := by
    obtain ⟨C, m⟩ := moderate_iff.1 m
    filter_upwards [m, l, σ.tendsto_cast.eventually_ge_atTop C] with i m l k using ⟨by grw [m, k], l⟩
  have shrink {x} (m : Moderate x) : ∃ (D : ℝ) (t : σ → E), (∀ i, ‖t i‖ = exp (D * σ.N i)) ∧ ∀ᶠ i in σ.𝒰, (t i)⁻¹ • x i ∈ Λ i := by
    obtain ⟨C, k⟩ := h x m
    obtain ⟨D, l, t, e⟩ := exists_scalar σ E C
    refine ⟨D, t, e, mem (m.smul (C := -D) (by simp [e, exp_neg])) (k.mono fun i k a => ?_)⟩
    grw [map_smul, norm_smul, norm_inv, e, inv_mul_le_one₀ (exp_pos _), k, l]
  have span := uniformly (S := fun i (x : ι i → E) => ∀ u, ‖x u‖ ≤ 1) (p := fun i x => ∃ c ≠ (0 : E), c • x ∈ Λ i) (by simp) fun x l =>
    let ⟨_, t, e, m⟩ := shrink (.of_le_one l)
    m.mono fun i m => ⟨_, inv_ne_zero (norm_pos_iff.1 (e i ▸ exp_pos _)), m⟩
  obtain ⟨a, k⟩ := skolem.1 (span.mono fun i s => exists_basis (Λ := Λ i) (isBounded_iff_forall_norm_le.2 ⟨_, fun _ m => m.1⟩) fun u => by
    simpa [← Pi.single_smul] using s (Pi.single u 1) fun v => by rw [Pi.single_apply]; split <;> simp)
  have small {x : ∀ i, ι i → E} (m : ∀ᶠ i in σ.𝒰, x i ∈ Λ i) : ∀ᶠ i in σ.𝒰, ∀ u, ‖(a i *ᵥ x i) u‖ ≤ exp (1 * σ.N i) := by
    filter_upwards [m, k, (Scale.Poly.const (σ := σ) 2).le_exp one_pos] with i m ⟨_, _, _, k⟩ l u using (k _ m u).trans l
  refine ⟨a, bounded_of_forall fun x m => ?_, fun x m => ⟨fun n C => ?_, fun n => Null.mono n 0 (k.mono fun i ⟨e, m, s, _⟩ r p l b => ?_)⟩⟩
  · obtain ⟨D, t, e, m⟩ := shrink m
    exact ⟨D + 1, by simpa [mulVec_smul, e, inv_mul_le_iff₀, exp_pos, add_mul, exp_add] using small m⟩
  · obtain ⟨D, l, t, e⟩ := exists_scalar σ E (1 - C)
    have b : ∀ᶠ i in σ.𝒰, _ := .of_forall fun i => (e i).le
    filter_upwards [small (mem (m.smul b) (by simpa using n.smul b 0))] with i k u
    specialize k u; rw [mulVec_smul, Pi.smul_apply, norm_smul, e, ← le_div_iff₀' (exp_pos _), ← exp_sub, ← sub_mul] at k
    exact k.trans (by gcongr; linarith)
  rw [← s (x i), map_sum]
  exact IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg (by positivity) fun u _ => by grw [map_smul, norm_smul, (m u).2, l]; simp

theorem isCond_kills (h : Bounded a) : IsCond (Kills a) :=
  isCond_null_family (W := E) (fun i (u : α i) => dotProductBilin E E (a i u)) fun _ => h.moderate

theorem isCond_null : IsCond (Null : Cond E ι) := by classical exact ⟨fun _ => 1, .one, by simp [Kills]⟩

theorem isCond_true : IsCond (fun _ => True : Cond E ι) := ⟨fun _ => 0, .zero, by simp [Kills]⟩

theorem IsCond.and : IsCond P → IsCond Q → IsCond fun x => P x ∧ Q x
  | ⟨_, a, e⟩, ⟨_, b, e'⟩ => (isCond_kills (a.fromRows b)).congr fun x m => by rw [e x m, e' x m]; exact null_sum

theorem IsCond.all {γ : Type*} {s : Finset γ} {P : γ → Cond E ι} (h : ∀ j ∈ s, IsCond (P j)) : IsCond fun x => ∀ j ∈ s, P j x := by
  induction s using Finset.cons_induction with
  | empty => simpa using isCond_true
  | cons j s _ k => simp only [Finset.forall_mem_cons] at h ⊢; exact h.1.and (k h.2)

theorem IsCond.comp (h : IsCond P) {a : ∀ i, Matrix (ι i) (κ i) E} (b : Bounded a) : IsCond fun x => P fun i => a i *ᵥ x i :=
  let ⟨_, c, e⟩ := h
  (isCond_kills (c.mul b)).congr fun x m => by simp [e _ (b.moderate m), Kills]

theorem IsCond.of_null (h : IsCond P) {x} (n : Null x) : P x := let ⟨_, b, e⟩ := h; (e x n.moderate).2 (b.null n)

theorem IsCond.add (h : IsCond P) {x y} (m : Moderate x) (m' : Moderate y) (p : P x) (p' : P y) : P fun i => x i + y i :=
  let ⟨_, _, e⟩ := h
  (e _ (m.add m')).2 (by simpa only [Kills, mulVec_add] using Null.add ((e x m).1 p) ((e y m').1 p'))

theorem IsCond.sub (h : IsCond P) {x y} (m : Moderate x) (m' : Moderate y) (p : P x) (p' : P y) : P fun i => x i - y i :=
  let ⟨_, _, e⟩ := h
  (e _ (m.sub m')).2 (by simpa only [Kills, mulVec_sub] using Null.sub ((e x m).1 p) ((e y m').1 p'))

theorem exists_outer [∀ i, DecidableEq (ι i)] {a : ∀ i, Matrix (κ i) (ι i) E} (l : share (Kills a) < c) :
    ∃ (Y : _) (p : ∀ i, Matrix (ι i) (ι i) E) (b : ∀ i, Matrix (ι i) (κ i) E),
      (∀ i, IsProj (Y i) (p i)) ∧ Bounded b ∧ (∀ i, p i + b i * a i = 1) ∧ dim Y < c := by
  contrapose! l
  refine le_share_kills fun c' k C => ?_
  obtain ⟨D, d, t, e⟩ := exists_scalar σ E (-C)
  choose Y p b h small int one using fun i => exists_threshold (t i • a i)
  have := l Y p (fun i => t i • b i) h ⟨D, by simp [e, exp_pos, int]⟩ (by simpa using one)
  filter_upwards [(tendsto_dim Y).eventually_const_le (k.trans_le this)] with i k
  refine ⟨_, k, fun x m u => (norm_le_pi_norm _ u).trans ?_⟩
  conv_lhs => rw [← (h i).fix x m, mulVec_mulVec]
  refine norm_mulVec_le (exp_nonneg _) (fun u v => ?_) x
  have := small i u v
  rw [Matrix.smul_mul, Matrix.smul_apply, norm_smul, e, ← le_div_iff₀' (exp_pos _), one_div, ← exp_neg, ← neg_mul] at this
  exact this.trans (by gcongr; linarith)

end Maass.Adic
