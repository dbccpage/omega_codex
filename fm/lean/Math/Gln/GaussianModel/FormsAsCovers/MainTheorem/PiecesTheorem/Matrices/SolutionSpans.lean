import Gln.GaussianModel.FormsAsCovers.MainTheorem.PiecesTheorem.Matrices.Presentation

noncomputable section
namespace FormsAsCovers.Summit.Prime.Yoneda
open GaussianFoundations GaussianFoundations.Laurent QuaternionForms Filter Topology Matrix

variable {K Ω E α γ M N : Type} [OpField K] [OpField Ω] [Fintype α] [Fintype γ] [AddCommGroup M] [Module Kᵐᵒᵖ M] [AddCommGroup N] [Module Kᵐᵒᵖ N]

def solve (f : α → α → M →ₗ[Kᵐᵒᵖ] N) (o : α) : Submodule Kᵐᵒᵖ M := (blocks f).ker.map (.proj o)

theorem mem_solve {f : α → α → M →ₗ[Kᵐᵒᵖ] N} {o x} : x ∈ solve f o ↔ ∃ v : α → M, (∀ a, ∑ b, f a b (v b) = 0) ∧ v o = x := by simp [solve, funext_iff, blocks_apply]

def mass (X : Submodule Kᵐᵒᵖ M) : ℝ := (Rk X ⊥).toReal

section
variable [Module.Finite Kᵐᵒᵖ M] {X Y : Submodule Kᵐᵒᵖ M}

theorem Rk_finite (X Y : Submodule Kᵐᵒᵖ M) : Rk X Y ≠ ⊤ := ne_top_of_le_ne_top (Rk_ne_top Module.Finite.fg_top Y) (Rk.mono_left le_top)

theorem mass_mono (l : X ≤ Y) : mass X ≤ mass Y := ENNReal.toReal_mono (Rk_finite _ _) (Rk.mono_left l)

theorem mass_sub (l : X ≤ Y) : mass Y - mass X = (Rk Y X).toReal := by rw [mass, ← Rk.add_of_le l bot_le, ENNReal.toReal_add (Rk_finite _ _) (Rk_finite _ _), mass, add_sub_cancel_right]

theorem mass_map (f : M →ₗ[Kᵐᵒᵖ] N) (X : Submodule Kᵐᵒᵖ M) : mass (X.map f) + mass (X ⊓ f.ker) = mass X :=
  (ENNReal.toReal_add (Rk.map_bot f X ▸ Rk_finite _ _) (Rk_finite _ _)).symm.trans (congrArg _ (Rk.map_add_ker f X))

theorem exists_finite {ι : Type} (X : ι → Submodule Kᵐᵒᵖ M) {r} (l : r < mass (⨆ i, X i)) : ∃ s : Finset ι, r < mass (⨆ i : s, X i) := by
  have m : Monotone fun s : Finset ι => ⨆ i ∈ s, X i := fun _ _ l => biSup_mono l
  have k := (Rk.self (⨆ i, X i)).trans_lt (ENNReal.ofReal_pos.2 (sub_pos.2 l))
  nth_rw 2 [iSup_eq_iSup_finset] at k
  rw [Rk.iSup_right (i := ∅) m.directed_le (Rk_finite _ _), iInf_lt_iff] at k
  exact k.imp fun s k => by rw [iSup_subtype]; linarith [ENNReal.toReal_lt_of_lt_ofReal k, mass_sub (iSup₂_le_iSup (· ∈ s) X)]

open scoped Classical in
def stack [Zero E] (Z : α → α → E) (o : α) (t : γ → E) : Option (γ × α) → γ × α → E
  | none, (g, b) => if b = o then t g else 0
  | some (h, a), (g, b) => if g = h then Z a b else 0

theorem len_stack [Zero E] (f : E → M →ₗ[Kᵐᵒᵖ] N) (z : f 0 = 0) (Z : α → α → E) (o : α) (t : γ → E) :
    len (blocks (f <| stack Z o t · ·)) - len (blocks (f <| stack Z o (0 : γ → E) · ·)) = mass (⨆ g, (solve (f <| Z · ·) o).map (f (t g))) := by
  classical
  let Φ : (γ × α → M) →ₗ[Kᵐᵒᵖ] N := ∑ g, f (t g) ∘ₗ .proj (g, o)
  have mem (t : γ → E) (v) : v ∈ (blocks (f <| stack Z o t · ·)).ker ↔ ∑ g, f (t g) (v (g, o)) = 0 ∧ ∀ g a, ∑ b, f (Z a b) (v (g, b)) = 0 := by
    have e (p : Prop) [Decidable p] (a x) : f (if p then a else 0) x = if p then f a x else 0 := by split <;> simp [z]
    simp [funext_iff, blocks_apply, Option.forall, Fintype.sum_prod_type, stack, e]
  have e (t : γ → E) := mass_map (blocks (f <| stack Z o t · ·)) ⊤
  have k := mass_map Φ (blocks (f <| stack Z o (0 : γ → E) · ·)).ker
  simp only [Submodule.map_top, top_inf_eq] at e
  rw [show _ ⊓ Φ.ker = (blocks (f <| stack Z o t · ·)).ker from SetLike.ext fun v => by rw [Submodule.mem_inf, mem, mem]; simp [Φ, z, and_comm],
    show Submodule.map Φ _ = ⨆ g, (solve (f <| Z · ·) o).map (f (t g)) from le_antisymm ?_ (iSup_le fun g => ?_)] at k
  · change mass _ - mass _ = _; linarith [e t, e 0]
  · rintro _ ⟨v, m, rfl⟩
    rw [LinearMap.sum_apply]; exact Submodule.sum_mem_iSup fun g => ⟨_, mem_solve.2 ⟨_, ((mem ..).1 m).2 g, rfl⟩, rfl⟩
  rintro _ ⟨_, m, rfl⟩
  obtain ⟨v, h, rfl⟩ := mem_solve.1 m
  exact ⟨fun p => if p.1 = g then v p.2 else 0, (mem ..).2 (by simp [z, apply_ite, h]), by simp [Φ, apply_ite]⟩

end

variable (K) in
structure Mirror [Zero E] (val : E → Ω) where
  (V W : ℕ → Type)
  [group : ∀ n, AddCommGroup (V n)]
  [module : ∀ n, Module Kᵐᵒᵖ (V n)]
  [finite : ∀ n, Module.Finite Kᵐᵒᵖ (V n)]
  [group' : ∀ n, AddCommGroup (W n)]
  [module' : ∀ n, Module Kᵐᵒᵖ (W n)]
  act (n : ℕ) : E → V n →ₗ[Kᵐᵒᵖ] W n
  zero : val 0 = 0 ∧ ∀ n, act n 0 = 0
  size : Tendsto (fun n : ℕ => mass (⊤ : Submodule Kᵐᵒᵖ (V n)) / n ^ 2) atTop (𝓝 1)
  ranks {α β : Type} [Fintype α] [Fintype β] (Z : α → β → E) : Tendsto (fun n : ℕ => len (blocks (act n <| Z · ·)) / n ^ 2) atTop (𝓝 (Mx.rk (.of (val <| Z · ·))))

attribute [instance] Mirror.group Mirror.module Mirror.finite Mirror.group' Mirror.module'

abbrev left (a : Ω) : Ω →ₗ[Ωᵐᵒᵖ] Ω := DistribSMul.toLinearMap _ _ a

namespace Mirror
variable [Zero E] {val : E → Ω} (A : Mirror K val) (Z : α → α → E) (o : α) {ι : Type} {u : E} (one : val u = 1)

theorem tendsto_finite (t : γ → E) : Tendsto (fun n : ℕ => mass (⨆ g, (solve (A.act n <| Z · ·) o).map (A.act n (t g))) / n ^ 2) atTop
    (𝓝 (mass (⨆ g, (solve (left <| val <| Z · ·) o).map (left (val (t g)))))) := by
  have e {α β : Type} [Fintype α] [Fintype β] (x : α → β → Ω) : len (blocks (left <| x · ·)) = Mx.rk (.of x) :=
    congrArg len (LinearMap.ext fun _ => funext fun _ => blocks_apply ..)
  simp only [← len_stack (A.act _) (A.zero.2 _), sub_div]
  rw [← len_stack (left <| val ·) (LinearMap.ext (by simp [A.zero.1])), e, e]; exact (A.ranks _).sub (A.ranks _)

include one

theorem tendsto_map (t : γ → E) (s : ∀ n, γ → A.V n →ₗ[Kᵐᵒᵖ] A.V n) (h : ∀ n g, A.act n u ∘ₗ s n g = A.act n (t g)) :
    Tendsto (fun n : ℕ => mass (⨆ g, (solve (A.act n <| Z · ·) o).map (s n g)) / n ^ 2) atTop (𝓝 (mass (⨆ g, (solve (left <| val <| Z · ·) o).map (left (val (t g)))))) := by
  have a := A.tendsto_finite Z o t
  simp only [← h, Submodule.map_comp, ← Submodule.map_iSup] at a
  have b := a.add (A.size.sub (A.ranks fun _ _ : Unit => u))
  rw [Mx.rk_unit, of_apply, one, rkOf_field, norm_one, sub_self, add_zero] at b
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le a b (fun n => ?_) fun n => ?_ <;> simp only [← sub_div, ← add_div] <;> gcongr
  · exact (le_add_of_nonneg_right ENNReal.toReal_nonneg).trans (mass_map ..).le
  have k : len (blocks fun _ _ : Unit => A.act n u) ≤ len (A.act n u) := ENNReal.toReal_mono (Rk_ne_top (Submodule.fg_range _) _) <|
    le_trans (Rk.mono (by rintro _ ⟨x, rfl⟩; exact ⟨_, ⟨x (), rfl⟩, funext (by simp [blocks_apply])⟩) (Submodule.map_bot _).le) (Rk.map_le (LinearMap.pi fun _ : Unit => .id) ..)
  unfold mass; linarith [(len_map (A.act n u) (X := ⨆ g, (solve (A.act n <| Z · ·) o).map (s n g)) bot_le bot_le).2]

theorem tendsto_span (t : ι → E) (s : ∀ n, ι → A.V n →ₗ[Kᵐᵒᵖ] A.V n) (h : ∀ n g, A.act n u ∘ₗ s n g = A.act n (t g))
    (double : ∀ n > 0, ∃ (x : Fin 2 × Fin 2 → A.V n →ₗ[Kᵐᵒᵖ] A.V (2 * n)) (y : _ → A.W n →ₗ[Kᵐᵒᵖ] A.W (2 * n)), ⨆ j, (x j).range = ⊤ ∧
      ∀ j v, (∀ e, A.act _ e (x j v) = y j (A.act n e v)) ∧ ∀ g, s _ g (x j v) = x j (s n g v)) :
    Tendsto (fun n : ℕ => mass (⨆ g, (solve (A.act n <| Z · ·) o).map (s n g)) / n ^ 2) atTop (𝓝 (mass (⨆ g, (solve (left <| val <| Z · ·) o).map (left (val (t g)))))) := by
  have lim (F : Finset ι) := A.tendsto_map Z o one (fun g : F => t g) (s · ·) (h · ·)
  refine tendsto_order.2 ⟨fun r l => ?_, fun r l => ?_⟩
  · obtain ⟨F, l⟩ := exists_finite _ l
    exact ((lim F).eventually_const_lt l).mono fun n k => k.trans_le (div_le_div_of_nonneg_right (mass_mono (iSup_le fun g => le_iSup_of_le g.1 le_rfl)) (sq_nonneg _))
  filter_upwards [eventually_gt_atTop 0, A.size.eventually_lt_const (lt_add_of_pos_right _ (sub_pos.2 l))] with n pos small
  refine lt_of_le_of_lt (b := mass (⊤ : Submodule Kᵐᵒᵖ (A.V n)) / n ^ 2 - 1 + mass (⨆ g, (solve (left <| val <| Z · ·) o).map (left (val (t g))))) (not_lt.1 fun l => ?_) (by linarith)
  obtain ⟨F, l⟩ := exists_finite _ ((lt_div_iff₀ (by positivity)).1 l)
  let X (n) := ⨆ g : F, (solve (A.act n <| Z · ·) o).map (s n g)
  let c (n) := mass (⊤ : Submodule Kᵐᵒᵖ (A.V n)) / n ^ 2 - mass (X n) / n ^ 2
  have step {n} (p : 0 < n) : c (2 * n) ≤ c n := by
    obtain ⟨x, y, e, comm⟩ := double n p
    have k : Rk ⊤ (X (2 * n)) ≤ 4 * Rk ⊤ (X n) := by
      rw [← e]
      refine (Rk.iSup_le_sum _ _).trans ((Finset.sum_le_sum fun j _ => le_trans (Rk.mono (Submodule.map_top _).ge ?_) (Rk.map_le _ _ (X n))).trans (by simp))
      refine (Submodule.map_iSup ..).trans_le (iSup_mono fun g => ?_)
      rintro _ ⟨_, ⟨_, m, rfl⟩, rfl⟩
      obtain ⟨v, z, rfl⟩ := mem_solve.1 m
      exact ⟨_, mem_solve.2 ⟨(x j <| v ·), fun a => by simp only [(comm ..).1, ← map_sum, z, map_zero], rfl⟩, (comm ..).2 _⟩
    replace k := ENNReal.toReal_mono (ENNReal.mul_ne_top (by simp) (Rk_finite _ _)) k
    simp only [c, ← sub_div, mass_sub le_top]; grw [k]; exact le_of_eq (by simp; ring)
  have k := le_of_tendsto' (b := c n) ((A.size.sub (lim F)).comp ((tendsto_pow_atTop_atTop_of_one_lt one_lt_two).atTop_mul_const' pos)) fun k => show c (2 ^ k * n) ≤ _ by
    induction k with
    | zero => rw [pow_zero, one_mul]
    | succ k ih => rw [pow_succ', mul_assoc]; exact (step (by positivity)).trans ih
  rw [← lt_div_iff₀ (by positivity)] at l
  linarith [mass_mono (iSup_le fun g : F => le_iSup (fun g => (solve (left <| val <| Z · ·) o).map (left (val (t g)))) g.1)]

end FormsAsCovers.Summit.Prime.Yoneda.Mirror
