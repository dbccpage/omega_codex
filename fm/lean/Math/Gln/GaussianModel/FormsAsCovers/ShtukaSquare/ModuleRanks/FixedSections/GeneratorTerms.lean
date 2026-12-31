import Gln.GaussianModel.FormsAsCovers.ShtukaSquare.ModuleRanks.FixedSections.ExactRows
import Gln.GaussianModel.FormsAsCovers.ShtukaSquare.StableIdeals.SubsequenceDiagonals
import Gln.GaussianModel.FormsAsCovers.ShtukaSquare.Different.Kernels

set_option maxHeartbeats 400000
noncomputable section
namespace FormsAsCovers.Blur.ModuleRanks.Fixed
open GaussianFoundations.Laurent QuaternionForms Set Function Filter Topology Grand Grand.Variety FormsAsCovers.Blur.True Steady
open Submodule (span subset_span span_le)
open scoped ENNReal
variable {K F ι ι' σ : Type} [OpField K] [OpField F] [Consts K F] [Fintype σ] [Fintype ι] {d : ℕ} {ε : ℝ}

local notation "R" => UltraPower F late

theorem jump_congr {x x' : ℕ → R} (h : ∀ ε > 0, ∀ᶠ m in late, ‖x m - x' m‖ ≤ ε) : ∀ᶠ j in fast, jump j x = jump j x' := by
  obtain ⟨z, rfl⟩ := Model.exists_terms x
  obtain ⟨z', rfl⟩ := Model.exists_terms x'
  have : ∀ᶠ j in fast, ∀ ε > 0, ∀ᶠ m in late, ‖z m (j m) - z' m (j m)‖ ≤ ε := Model.eventually_pos (fun ε p => eventually_fast (p := fun m n => ‖z m n - z' m n‖ ≤ ε) <|
    (h _ (half_pos p)).mono fun m l => (UltraPower.tendsto_rank late (z m - z' m)).eventually_le_const (by rw [map_sub]; exact l.trans_lt (half_lt_self p)))
    fun _ _ _ l h => h.mono fun _ h => h.trans l
  filter_upwards [this, jump_mk z, jump_mk z'] with j h a b
  rw [a, b, ← sub_eq_zero, ← map_sub, ← norm_le_zero_iff]
  exact le_of_forall_gt_imp_ge_of_dense fun ε p => le_of_tendsto (UltraPower.tendsto_rank late _) (h ε p)

theorem jump_unit {x : ℕ → R} (h : ∀ᶠ m in late, IsUnit (x m)) : ∀ᶠ j in fast, IsUnit (jump j x) := by
  obtain ⟨y, h⟩ := (h.mono fun _ => isUnit_iff_exists.1).choice
  have this {x y : ℕ → R} (h : ∀ᶠ m in late, x m * y m = 1) : ∀ᶠ j in fast, jump j x * jump j y = 1 := by
    filter_upwards [jump_mul x y, fastSubsequence_diag (1 : F), jump_congr (x := fun m => x m * y m) (x' := fun _ => 1) fun ε p => h.mono fun _ e => by simpa [e] using p.le] with j a b c
    rw [← a, c]; simpa using b
  exact ((this (h.mono fun _ => And.left)).and (this (h.mono fun _ => And.right))).mono fun _ h => isUnit_iff_exists.2 ⟨_, h⟩

theorem eventually_dist {Λ V : Type} [Ring Λ] [AddCommGroup V] [Module Λ V] (G : Gauge Λ) {Γ I A : Submodule Λ V} {S S' B : ℕ → Submodule Λ V} {l : Filter ℕ} {r}
    (fin : G Γ ⊥ ≠ ∞) (top : I ≤ Γ) (a : A ≤ Γ) (b : ∀ m, B m ≤ Γ) (s : ∀ n, S n ≤ I) (s' : ∀ n, S' n ≤ I) (near : ∀ n : ℕ, G I (S n) ≤ .ofReal (1 / (n + 1)))
    (t₁ : Tendsto (fun m => (G (B m) ⊥).toReal) l (𝓝 (G A ⊥).toReal)) (t₂ : ∀ n, Tendsto (fun m => (G (B m ⊔ S n) ⊥).toReal) l (𝓝 (G (A ⊔ S' n) ⊥).toReal))
    (lt : G I A + G A I < r) : ∀ᶠ m in l, G I (B m) + G (B m) I < r := by
  have ne {A} (a : A ≤ Γ) (B) : G A B ≠ ∞ := ne_top_of_le_ne_top fin (G.mono a bot_le)
  have sup {A B} (a : A ≤ Γ) (b : B ≤ Γ) : (G (A ⊔ B) ⊥).toReal = (G A ⊥).toReal + (G B A).toReal := by rw [G.sup_left, sup_bot_eq, ENNReal.toReal_add (ne a _) (ne b _)]
  have val {A} (a : A ≤ Γ) : G I A + G A I = .ofReal (2 * (G (A ⊔ I) ⊥).toReal - (G A ⊥).toReal - (G I ⊥).toReal) := by
    rw [← ENNReal.ofReal_toReal (ENNReal.add_ne_top.2 ⟨ne top A, ne a I⟩), ENNReal.toReal_add (ne top _) (ne a _)]
    congr 1; linarith [sup a top, sup_comm I A ▸ sup top a]
  rw [val a] at lt
  obtain ⟨n, lt⟩ := ((ENNReal.tendsto_ofReal (((tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).const_mul 2).const_add
    (2 * (G (A ⊔ I) ⊥).toReal - (G A ⊥).toReal - (G I ⊥).toReal))).eventually_lt_const (u := r) (by rwa [mul_zero, add_zero])).exists
  have le := ENNReal.toReal_mono (ne (sup_le a top) ⊥) (G.mono_left (sup_le_sup_left (s' n) A))
  refine ((ENNReal.tendsto_ofReal (((((t₂ n).const_mul 2).sub t₁).sub_const (G I ⊥).toReal).add_const (2 * (1 / (n + 1) : ℝ)))).eventually_lt_const
    (lt_of_le_of_lt (ENNReal.ofReal_le_ofReal ?_) lt)).mono fun k lt => lt_of_le_of_lt ?_ lt
  · linarith
  have e := sup (sup_le (b k) ((s n).trans top)) top
  rw [sup_assoc, sup_eq_right.2 (s n)] at e
  have := ENNReal.toReal_le_of_le_ofReal (by positivity) ((G.anti_right (le_sup_right (a := B k))).trans (near n))
  rw [val (b k)]; exact ENNReal.ofReal_le_ofReal (by linarith)

variable (X : Tower K F late σ d) (𝔞 : Set ((σ → ℚ) × UltraPower F late))

def multiples {ι : Type} (f : ι → (σ → ℚ) × R) (E : σ → ℚ) : Submodule (Values K)ᵐᵒᵖ X.AmbientFunctions := X.image (f · |>.2) fun r => real (E - (f r).1)

def gap {ι : Type} (f : ι → (σ → ℚ) × R) (E : σ → ℚ) : ℝ≥0∞ := Rk (multiples X (Subtype.val : 𝔞 → _) E) (multiples X f E) + Rk (multiples X f E) (multiples X (Subtype.val : 𝔞 → _) E)

structure IsTight : Prop where
  mem {p} : p ∈ 𝔞 → p.2 ∈ X.𝒜 (real p.1)
  const {p} (c : UltraPower K late) : p ∈ 𝔞 → (p.1, emb _ R c * p.2) ∈ 𝔞
  fastSubsequence {p} : p ∈ 𝔞 → ∀ᶠ j in fast, (p.1, fastSubsequence j p.2) ∈ 𝔞

variable {X 𝔞} {f : ι → (σ → ℚ) × UltraPower F late} {E : σ → ℚ} {r : ℝ≥0∞}

theorem multiples_le {f : ι' → (σ → ℚ) × R} (m : ∀ r, (f r).2 ∈ X.𝒜 (real (f r).1)) (E) : multiples X f E ≤ X.Γ (real E) :=
  iSup_le fun r => (X.mem_𝒜.1 (m r) _).trans_eq (by rw [Tower.real_add_real, add_sub_cancel])

theorem multiples_mono {f : ι' → (σ → ℚ) × R} (m : ∀ r, f r ∈ 𝔞) (E) : multiples X f E ≤ multiples X (Subtype.val : 𝔞 → _) E :=
  iSup_le fun r => le_iSup_of_le ⟨_, m r⟩ le_rfl

variable [NeZero d]

theorem ne_top {A t} (h : A ≤ X.Γ t) (B) : Rk A B ≠ ∞ := ne_top_of_le_ne_top (Rk_ne_top (X.fg_Γ t) B) (Rk.mono_left h)

theorem eventually_narrow (lt : gap X 𝔞 f E < r) : ∀ᶠ w : ℚ in 𝓝 0, ∀ τ : ι → R, (∀ i, τ i ∈ X.𝒜 (real fun _ => w) ∧ IsUnit (τ i)) →
    gap X 𝔞 (fun i => ((f i).1 + fun _ => w, (f i).2 * τ i)) E < r := by
  have : Continuous fun w : ℚ => gap X 𝔞 f E + ∑ i, .ofReal (X.len (real (E - (f i).1)) - X.len (real (E - (f i).1) - fun _ => (w : ℝ))) := by
    have := Rat.continuous_coe_real; have := ENNReal.continuous_ofReal; fun_prop
  refine ((this.tendsto 0).eventually_lt_const (u := r) (by simpa [← Pi.zero_def])).mono fun w lt τ h => lt_of_le_of_lt ?_ lt
  have e (i) : real (E - ((f i).1 + fun _ => w)) = real (E - (f i).1) - fun _ => (w : ℝ) := funext fun _ => by simp [real, sub_sub]
  have le (i) : X.im (τ i) (real (E - (f i).1) - fun _ => (w : ℝ)) ≤ X.Γ (real (E - (f i).1)) := (X.mem_𝒜.1 (h i).1 _).trans_eq (congrArg _ (add_sub_cancel ..))
  rw [gap, gap, add_right_comm]
  refine add_le_add ((Rk.triangle _ (multiples X f E) _).trans (add_le_add le_rfl ((Rk.iSup_le_sum ..).trans (Finset.sum_le_sum fun i _ =>
    (Rk.anti_right (le_iSup _ i)).trans ?_)))) (Rk.mono_left (iSup_mono fun i => ?_)) <;> simp only [e, X.im_mul]
  swap; exact Submodule.map_mono (le i)
  refine (Rk.map_le ..).trans ?_
  rw [ENNReal.ofReal_sub _ (X.len_nonneg _), ← X.Rk_Γ, ← X.Rk_Γ (_ - _), ← X.Rk_map (h i).2 (X.Γ (_ - _))]
  exact ENNReal.le_sub_of_add_le_right (ne_top (le i) _) (Rk.add_of_le (le i) bot_le).le

namespace IsTight
variable (h : IsTight X 𝔞)
include h

theorem eventually_finset (E) (pos : 0 < r) : ∀ᶠ S : Finset 𝔞 in atTop, gap X 𝔞 (fun p : S => p.1.1) E < r := by
  have mono : Monotone fun S : Finset 𝔞 => multiples X (fun p : S => p.1.1) E := fun _ _ l => iSup_le fun p => le_iSup_of_le ⟨_, l p.2⟩ le_rfl
  have := Rk.iSup_right (X := multiples X (Subtype.val : 𝔞 → _) E) mono.directed_le (i := ∅) (ne_top (multiples_le (fun p => h.mem p.2) E) _)
  have le : multiples X (Subtype.val : 𝔞 → _) E ≤ ⨆ S : Finset 𝔞, multiples X (fun p : S => p.1.1) E :=
    iSup_le fun p => le_iSup_of_le {p} (le_iSup_of_le ⟨p, Finset.mem_singleton_self p⟩ le_rfl)
  rw [Rk.eq_zero le] at this
  obtain ⟨S, lt⟩ := iInf_lt_iff.1 (this ▸ pos)
  exact (eventually_ge_atTop S).mono fun S' l => by
    rw [gap, Rk.eq_zero (multiples_mono (fun p : S' => p.1.2) E), add_zero]; exact (Rk.anti_right (mono l)).trans_lt lt

theorem gap_move [Serves K F] (J) : gap X 𝔞 (fun i => ((f i).1, move J (f i).2)) E ≤ gap X 𝔞 f E := by
  obtain ⟨g, e⟩ := exists_move_on J (countable_range fun i => (f i).2)
  obtain ⟨x, sub⟩ := countable_iff_exists_subset_range.1 (countable_range fun i => (f i).2)
  obtain ⟨_, ⟨θ, rfl⟩, -, swap⟩ := Serves.out (K := UltraPower K late) g ∅ x countable_empty (by simp)
  have unit {A : Submodule (Values K)ᵐᵒᵖ X.AmbientFunctions} (k : ∀ c : UltraPower K late, A.map (X.act (emb _ R c)) ≤ A) : A.map (X.act (emb _ R θ.1)) = A :=
    (k _).antisymm fun ξ m => ⟨_, k θ⁻¹.1 ⟨ξ, m, rfl⟩, (mul_smul ..).symm.trans (by rw [map_mul_eq_one _ θ.mul_inv, one_smul])⟩
  have a : multiples X (fun i => ((f i).1, move J (f i).2)) E = (multiples X f E).map (X.act (emb _ R θ.1)) := by
    simp only [multiples, Tower.image, Submodule.map_iSup, ← X.im_mul]
    refine iSup_congr fun i => ?_
    obtain ⟨n, eq⟩ := sub ⟨i, rfl⟩
    replace swap : emb _ R θ.1 * x n = g • x n * emb _ R θ.1 := swap n
    rw [eq] at swap
    rw [swap, X.im_mul, e _ ⟨i, rfl⟩]
    exact congrArg _ (unit fun c => (X.mem_𝒜.1 (X.const_mem c) _).trans_eq (by rw [zero_add])).symm
  have b := unit (A := multiples X (Subtype.val : 𝔞 → _) E) fun c => (Submodule.map_iSup ..).trans_le (iSup_le fun p => le_iSup_of_le ⟨_, h.const c p.2⟩ (X.im_mul ..).ge)
  rw [gap, a, ← b]; exact add_le_add (Rk.map_le ..) (Rk.map_le ..)

variable [Nonempty σ]

omit h in
theorem tendsto_multiples {D : ι → σ → ℚ} {g : ι → ℕ → R} (mem : ∀ i m, g i m ∈ X.𝒜 (real (D i))) (E) : ∀ᶠ j in fast,
    Tendsto (fun m => (Rk (multiples X (fun i => (D i, g i m)) E) ⊥).toReal) late (𝓝 (Rk (multiples X (fun i => (D i, jump j (g i))) E) ⊥).toReal) := by
  simp only [multiples]; exact tendsto_jump X (a := E) (x := g) (t := fun i => E - D i) (by simpa only [sub_sub_cancel])

omit h in
theorem multiples_sum (f : ι ⊕ ι' → (σ → ℚ) × R) : multiples X f E = multiples X (fun i => f (.inl i)) E ⊔ multiples X (fun i => f (.inr i)) E := iSup_sum

theorem eventually_gap {D : ι → σ → ℚ} {g : ι → ℕ → R} (mem : ∀ i m, g i m ∈ X.𝒜 (real (D i))) (lt : ∀ᶠ j in fast, gap X 𝔞 (fun i => (D i, jump j (g i))) E < r) :
    ∀ᶠ m in late, gap X 𝔞 (fun i => (D i, g i m)) E < r := by
  choose S near using fun n : ℕ => (h.eventually_finset E (ENNReal.ofReal_pos.2 (Nat.one_div_pos_of_nat (n := n)))).exists
  have t₂ (n) := tendsto_multiples (X := X) (D := Sum.elim D fun p : S n => p.1.1.1) (g := Sum.elim g fun p _ => p.1.1.2)
    (Sum.forall.2 ⟨by simpa only [Sum.elim_inl], fun p _ => by simpa only [Sum.elim_inr] using h.mem p.1.2⟩) E
  simp only [multiples_sum, Sum.elim_inl, Sum.elim_inr] at t₂
  obtain ⟨j, lt, t₁, m, all⟩ := (lt.and <| (tendsto_multiples mem E).and <| (eventually_all.2 fun i => jump_mem X (mem i)).and <|
    eventually_countable_forall.2 fun n => (t₂ n).and (eventually_all.2 fun p : S n => h.fastSubsequence p.1.2)).exists
  unfold gap at lt near ⊢
  exact eventually_dist Rk (Rk_ne_top (X.fg_Γ (real E)) _) (multiples_le (fun p => h.mem p.2) E) (multiples_le (f := fun i => (D i, jump j (g i))) m E)
    (fun k => multiples_le (f := fun i => (D i, g i k)) (mem · k) E) (fun n => multiples_mono (fun p : S n => p.1.2) E) (fun n => multiples_mono (all n).2 E)
    (fun n => le_self_add.trans (near n).le) t₁ (fun n => (all n).1) lt

theorem step [Serves K F] (J) {𝓔 : Finset (σ → ℚ)} (lt : ∀ E ∈ 𝓔, gap X 𝔞 f E < r) : ∀ᶠ w : ℚ in 𝓝 0, ∀ (P : ι → R → Prop) (z : ι → ℕ → F), (∀ i, .mk late (z i) = (f i).2) →
    (∀ i, ∀ η > 0, ∀ᶠ m in late, ∃ τ ∈ X.𝒜 (real fun _ => w), IsUnit τ ∧ ∃ g ∈ X.𝒜 (real ((f i).1 + fun _ => w)), P i g ∧ ‖move J (UltraPower.diag late (z i m)) * τ - g‖ ≤ η) →
      ∃ g : ι → R, (∀ i, P i (g i)) ∧ ∀ E ∈ 𝓔, gap X 𝔞 (fun i => ((f i).1 + fun _ => w, g i)) E < r := by
  refine (𝓔.eventually_all.2 fun E m => eventually_narrow ((h.gap_move J).trans_lt (lt E m))).mono fun w narrow P z terms near => ?_
  choose x hx using fun i => exists_choices (α := Unit) (β := ↥(X.𝒜 (real fun _ : σ => w)) × ↥(X.𝒜 (real ((f i).1 + fun _ : σ => w))))
    (P := fun η _ m x => IsUnit x.1.1 ∧ P i x.2 ∧ ‖move J (UltraPower.diag late (z i m)) * x.1 - x.2‖ ≤ η) (fun _ _ _ _ _ l h => ⟨h.1, h.2.1, h.2.2.trans l⟩)
    fun η p _ _ => (near i η p).mono fun _ ⟨τ, a, u, g, b, k⟩ => ⟨(⟨τ, a⟩, ⟨g, b⟩), fun _ _ => ⟨u, k⟩⟩
  have this (i) : ∀ᶠ j in fast, ∃ τ, (τ ∈ X.𝒜 (real fun _ => w) ∧ IsUnit τ) ∧ jump j (fun m => (x i m).2.1) = move J (f i).2 * τ := by
    filter_upwards [jump_mem X (x i · |>.1.2), jump_unit ((hx i 1 one_pos ()).mono fun _ => And.left), jump_congr fun η p => (hx i η p ()).mono fun _ h => h.2.2,
      jump_mul (fun m => move J (UltraPower.diag late (z i m))) (x i · |>.1), jump_move J fun m => UltraPower.diag late (z i m), jump_mk fun m _ => z i m] with j m u a b c e
    exact ⟨_, ⟨m, u⟩, by rw [← a, b, c, ← terms, ← e]; rfl⟩
  obtain ⟨m, a, b⟩ := ((eventually_all.2 (hx · 1 one_pos ())).and <| 𝓔.eventually_all.2 fun E m => h.eventually_gap (E := E) (r := r) (fun i m => (x i m).2.2) <|
    (eventually_all.2 this).mono fun j k => by choose τ u e using k; simpa only [e] using narrow E m τ u).exists
  exact ⟨_, (a · |>.2.1), b⟩

end IsTight

end FormsAsCovers.Blur.ModuleRanks.Fixed
