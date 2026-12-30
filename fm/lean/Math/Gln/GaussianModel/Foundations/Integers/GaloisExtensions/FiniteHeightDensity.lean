import Gln.GaussianModel.Foundations.Integers.GaloisExtensions.Ultrapower

noncomputable section
namespace GaussianFoundations.Integers.Twist.Setting
open Lin.Sub Filter Topology Galois Criterion
variable {L M M' : Lin} [World L] [Tensor M] [Complete M] [Tensor M'] {ι : Type} [Finite ι] {a C C' ε η : ℝ}
  {G : Type} [Group G] [TopologicalSpace G] (D : Setting L M G) (t : ℕ → ℝ)

inductive Built : ∀ {ι : Type} [Finite ι], (ℕ → M.Sub ι) → ℝ → Prop
  | base {ι : Type} [Finite ι] {X : ℕ → M.Sub ι} {C} : (∀ n, D.HasExponentialHeightBound (X n) C) → Built X C
  | low {ι : Type} [Finite ι] (B : M.Sub ι) {C} : 0 < C → Built (fun n => D.β (t n) B) C
  | inf {ι : Type} [Finite ι] {X Y : ℕ → M.Sub ι} {C C'} : Built X C → Built Y C' → Built (fun n => X n ⊓ Y n) (C + C')
  | map {ι κ : Type} [Finite ι] [Finite κ] (f : Mat ι κ) {X C} : Built X C → Built (fun n => (X n).map f) C
  | comap {ι κ : Type} [Finite ι] [Finite κ] (f : Mat ι κ) {X C} : Built X C → Built (fun n => (X n).comap f) C
  | mono {ι : Type} [Finite ι] {X : ℕ → M.Sub ι} {C C'} : C ≤ C' → Built X C → Built X C'

def Near (B : M.Sub ι) (ε C : ℝ) : Prop := ∃ X, D.Built t X C ∧ ∀ᶠ n in hyperfilter ℕ, dist B (X n) < ε

def Small (B : M.Sub ι) (C : ℝ) : Prop := ∀ ε > 0, D.Near t B ε C

structure Low : Prop where
  tendsto : Tendsto t atTop atBot
  near {ι : Type} [Finite ι] (B : M.Sub ι) {ε} : 0 < ε → ∃ C, D.Near t B ε C

variable {D t} {X : ℕ → M.Sub ι} {A B : M.Sub ι}

theorem low_of_le {Λ : Power M M'} [Λ.Termwise] (l : Tendsto t atTop atBot) (h : (diag Λ).range ≤ D.Kb Λ ⊔ (D.twist Λ t).range) : D.Low t := by
  let P : Families fun _ : ℕ => M := ⟨fun X => ∃ C, D.Built t X C, ⟨_, .base fun _ => .top⟩, fun ⟨_, h⟩ ⟨_, k⟩ => ⟨_, h.inf k⟩,
    fun ⟨_, h⟩ => ⟨_, h.map _⟩, fun ⟨_, h⟩ => ⟨_, h.comap _⟩⟩
  have p {ι : Type} [Finite ι] (g) {X : ℕ → M.Sub ι} {C} (h : D.Built t X C) : D.Built t (fun n => perm g (X n)) C := by
    induction h with
    | base h => exact .base fun n => (h n).perm g
    | low B h => simpa using Built.low (D := D) (t := t) (perm g B) h
    | inf _ _ h k => simpa using h.inf k
    | map f _ h => simpa using h.map f
    | comap f _ h => simpa using h.comap f
    | mono l _ h => exact h.mono l
  have : (diag Λ).range ≤ seqField Λ P := h.trans <| sup_le
    (seqField_le fun _ _ _ ⟨_, h⟩ => seqField_lim ⟨_, .base h⟩) ((SitedFieldEmbedding.range_le _).2 fun _ _ B => seqField_lim ⟨_, .low B one_pos⟩)
  refine ⟨l, fun B _ hε => ?_⟩
  obtain ⟨Y, ⟨C, y⟩, d⟩ := seqField_near (P := P) (fun g _ ⟨_, h⟩ => ⟨_, p g h⟩) (this (SitedFieldEmbedding.range_self _ B)) hε
  exact ⟨C, Y, y, d⟩

theorem Built.translate (h : D.Built t X C) (s g) : D.Built t (fun n => D.β s (D.ρ g (X n))) (C * Real.exp s) := by
  induction h with
  | base h => exact .base fun n => by rw [D.ρ.fixed_apply.1 (h n).1]; exact (h n).flow s
  | low B h => simpa [add_comm] using Built.low (D := D) (t := t) (D.β s (D.ρ g B)) (mul_pos h s.exp_pos)
  | inf _ _ h k => simpa [add_mul] using h.inf k
  | map f _ h => simpa using h.map f
  | comap f _ h => simpa using h.comap f
  | mono l _ h => exact h.mono (by gcongr)

theorem Near.translate (s g) : D.Near t B ε C → D.Near t (D.β s (D.ρ g B)) ε (C * Real.exp s) :=
  fun ⟨_, x, d⟩ => ⟨_, x.translate s g, by simpa using d⟩

theorem Small.translate (h : D.Small t B C) (s g) : D.Small t (D.β s (D.ρ g B)) (C * Real.exp s) := fun ε hε => (h ε hε).translate s g

theorem Near.mono (l : C ≤ C') : D.Near t B ε C → D.Near t B ε C' := fun ⟨_, x, d⟩ => ⟨_, x.mono l, d⟩

theorem Low.improve (l : D.Low t) (h : D.Built t X C) (hε : 0 < ε) : ∀ᶠ n in atTop, D.Near t (X n) ε C := by
  induction h generalizing ε with
  | base h => exact .of_forall fun n => ⟨_, .base fun _ => h n, by simpa⟩
  | low B h =>
    obtain ⟨C, c⟩ := l.near B hε
    filter_upwards [((Real.tendsto_exp_atBot.comp l.tendsto).const_mul C).eventually_le_const ((mul_zero C).trans_lt h)] with n le
    simpa only [D.ρ.one_apply] using (c.translate (t n) 1).mono le
  | inf _ _ h k =>
    filter_upwards [h (half_pos hε), k (half_pos hε)] with n ⟨X, x, d⟩ ⟨Y, y, e⟩
    exact ⟨_, x.inf y, by filter_upwards [d, e] with m d e using (dist_inf_inf ..).trans_lt (by linarith)⟩
  | map f _ h => exact (h hε).mono fun n ⟨X, x, d⟩ => ⟨_, x.map f, d.mono fun _ => (dist_map_le ..).trans_lt⟩
  | comap f _ h => exact (h hε).mono fun n ⟨X, x, d⟩ => ⟨_, x.comap f, d.mono fun _ => (dist_comap_le ..).trans_lt⟩
  | mono l _ h => exact (h hε).mono fun _ => .mono l

theorem Low.exists_small (l : D.Low t) (B : M.Sub ι) (hε : 0 < ε) : ∃ A C, dist B A ≤ ε ∧ D.Small t A C := by
  obtain ⟨C, c⟩ := l.near B (ε := ε / 2 / 2 ^ 0) (by positivity)
  have (k : ℕ) (B : M.Sub ι) : D.Near t B (ε / 2 / 2 ^ k) C → ∃ A, dist B A ≤ ε / 2 / 2 ^ k ∧ D.Near t A (ε / 2 / 2 ^ (k + 1)) C := by
    rintro ⟨X, x, d⟩
    obtain ⟨n, d, h⟩ := (d.and (Nat.hyperfilter_le_atTop (l.improve x (ε := ε / 2 / 2 ^ (k + 1)) (by positivity)))).exists
    exact ⟨_, d.le, h⟩
  choose! f d h using this
  let X (k : ℕ) : M.Sub ι := k.rec B f
  have x (k : ℕ) : D.Near t (X k) (ε / 2 / 2 ^ k) C := k.rec c fun k => h k _
  have step k : dist (X k) (X (k + 1)) ≤ ε / 2 / 2 ^ k := d k _ (x k)
  obtain ⟨A, lim⟩ := cauchySeq_tendsto_of_complete (cauchySeq_of_le_geometric_two step)
  refine ⟨A, C, dist_le_of_le_geometric_two_of_tendsto₀ step lim, fun η hη => ?_⟩
  obtain ⟨k, lt⟩ := ((((tendsto_const_nhds (x := A)).dist lim).add
    ((tendsto_pow_atTop_atTop_of_one_lt one_lt_two).const_div_atTop (ε / 2))).eventually_lt_const (u := η) (by simpa)).exists
  obtain ⟨Y, y, e⟩ := x k
  exact ⟨Y, y, e.mono fun n e => by linarith [dist_triangle A (X k) (Y n)]⟩

end GaussianFoundations.Integers.Twist.Setting
