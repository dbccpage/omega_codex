import Gln.GaussianModel.FormsAsCovers.MainTheorem.PiecesTheorem.Lift.Interior.SectionAvoidsLines
import Gln.GaussianModel.FormsAsCovers.MainTheorem.PiecesTheorem.Lift.Interior.InnerMatrices

noncomputable section

set_option backward.isDefEq.respectTransparency false

namespace FormsAsCovers.Summit.Prime.Interior
open CategoryTheory GaussianFoundations.Laurent QuaternionForms Filter Finset Model Model.Over
open Grand.Limit (Divisors)
open Products (GradedSubmodules Shifted)
open Products.Rough (ex dm HasLengths ex_eq dim_map_eq_sub_dim_inf_ker dim_submodule_mono convex_of convex_add convex_smul convex_nsmul)
open Transport (IsAmple)

variable {P ι : Type} [Divisors P] {d : ℕ} {X : Summit.Model P d} {Y : X.Over} {H : (convex P).Convex} {M : Y.Mod H} {a b c e o : Deg H} {s t : Y.Ring}

local notation "𝐡" => Tests.Space.polar H
local notation "Cvx" => Grand.Limit.IsConvex

open Grand Grand.Variety Topology
open FormsAsCovers.Summit.Products.Lat (Stage)
open FormsAsCovers.Summit.Products.Generic (Site)

def Spans (T L t l : ℕ) : Prop := T ≤ t ∧ t + l ≤ T + 6 * L ∧ ∃ i < 6, t ≤ T + i * L ∧ T + i * L + L ≤ t + l

theorem exists_blocks (N : ℕ) {μ : ℝ} (pos : 0 < μ) : ∃ K : ℕ, ∀ {J : Type} (Γ : Finset J) (f : J → ℕ → ℕ → ℝ) {m}, #Γ ≤ N → 0 ≤ m →
    (∀ a ∈ Γ, ∀ t l, t + l ≤ K → f a t l ∈ Set.Icc 0 m ∧ ∀ t' l', t ≤ t' → t' + l' ≤ t + l → f a t l ≤ f a t' l') →
    ∃ T L, 0 < L ∧ T + 6 * L ≤ K ∧ ∀ a ∈ Γ, ∀ {t l}, Spans T L t l → f a t l ≤ f a T (6 * L) + μ * m := by
  obtain ⟨ε, p, small⟩ := exists_pos_mul_lt pos N
  refine (Split.eventually_flat 6 (by simp) p).exists.imp fun K flat J Γ f m few m0 h => ?_
  obtain ⟨T, L, l0, le, near⟩ := flat (∑ a ∈ Γ, f a · ·) (N * m) fun t l le => ⟨sum_nonneg (h · · t l le |>.1.1),
    (sum_le_card_nsmul _ _ m (h · · t l le |>.1.2)).trans (by grw [nsmul_eq_mul, few])⟩
  refine ⟨T, L, l0, le, fun a mem t l ⟨_, _, i, k, x, y⟩ => ?_⟩
  have z i (k : i ∈ range 6) a m := sub_nonneg.2 ((h a m T _ le).2 (T + i * L) L (by omega) (by nlinarith [mem_range.1 k]))
  simp only [← sum_sub_distrib] at near
  linear_combination (single_le_sum (z i (mem_range.2 k)) mem).trans ((single_le_sum (fun i k => sum_nonneg (z i k)) (mem_range.2 k)).trans near) + m * small.le +
    (h a mem t l (by omega)).2 _ _ x y

theorem Sees.tendsto_rank {B : Ground} {A : B.Tame tripleUltrafilter} {R : Inner Y H A} {g u} (h : Sees M R g u) (σ : Sect Y H) (p : Cvx a.1) (c : Cvx σ.e.1) :
    Tendsto (fun i => σ.rank M (a + g i) / u i) atTop (𝓝 (Mx.rk (R.act a (a + σ.e) fun _ => σ.s))) := by
  convert h (α := Unit) (β := Unit) (b := fun _ => a + σ.e) (s := fun _ _ => σ.s) (fun _ => p) (fun _ => p.add c) fun _ _ => σ.mem_of le_rfl using 2
  · rw [blockRank_unit, Sect.rank, add_right_comm, Model.reach, add_sub_add_right_eq_sub]
  exact (Mx.rk_submatrix (R.act a (a + σ.e) fun _ => σ.s) (Equiv.uniqueSigma fun _ : Unit => _) (Equiv.uniqueSigma fun _ : Unit => _)).symm

variable {F : Products.Lat.Frame ι X H} {W : Stage F} {S : Site W} {σ ρ τ : ∀ n, Sect (W.Y n) H} {g p q r : Products.Lat.Point} {δ m : ℝ}

variable (F) in
def pairs : Ultrafilter (ι × ℕ) := F.𝒰.bind fun n => (hyperfilter ℕ).map (n, ·)

theorem eventually_pairs_of_eventually_atTop {p : ι × ℕ → Prop} (h : ∀ᶠ n in F.𝒰, ∀ᶠ i in atTop, p (n, i)) : ∀ᶠ x in pairs F, p x := h.mono fun _ h => Nat.hyperfilter_le_atTop h

variable (S σ) in
def ratio (a : ι → Deg H) (x : ι × ℕ) : ℝ := (σ x.1).rank (GradedSubmodules.quot (S.N x.1)) (a x.1 + F.deg (S.far x.2) x.1) / S.unit x.1 x.2

variable (S σ g) in
def gen : ℝ := limUnder (pairs F) (ratio S σ (F.deg g))

variable (S g m) in
def Short : Prop := S.GenericLengthLe (fun n i => Split.row (S.N n) (F.deg g n + F.deg (S.far i) n)) m

theorem unit_pos (n i) : 0 < S.unit n i := mul_pos (by positivity) (W.pos n)

theorem Short.tendsto (h : Short S g m) (σ) : gen S σ g ∈ Set.Icc 0 m ∧ Tendsto (ratio S σ (F.deg g)) (pairs F) (𝓝 (gen S σ g)) := by
  obtain ⟨x, mem, (t : Tendsto ..)⟩ := (isCompact_Icc (a := 0) (b := m)).ultrafilter_le_nhds' ((pairs F).map (ratio S σ (F.deg g))) <| eventually_pairs_of_eventually_atTop <|
    Eventually.mono h fun n h => h.mono fun i h => ⟨div_nonneg ENNReal.toReal_nonneg (unit_pos n i).le, (div_le_iff₀ (unit_pos n i)).2 <|
      (reach_le_left ((show HasLengths (GradedSubmodules.quot (S.N n)) from inferInstance) _).1).trans ((Split.dim_top_quot_eq_row ..).trans_le h)⟩
  rw [gen, t.limUnder_eq]; exact ⟨mem, t⟩

theorem near_pow (h : F.Near p (τ · |>.e)) (l : ℕ) : F.Near (l • p) ((τ ^ l) · |>.e) :=
  (Products.Lat.Frame.Tiny.nsmul h l).congr fun n => by simp only [Pi.sub_apply, Pi.smul_apply, Pi.pow_apply, Sect.e_pow, smul_sub]; simp [Products.Lat.Frame.deg, smul_sum, mul_smul, Nat.cast_smul_eq_nsmul]

variable (soft : IsSoft S)
include soft

theorem Short.near (h : Short S g m) (deg : F.Near p (σ · |>.e)) {a} (near : F.Near g a) : Tendsto (ratio S σ a) (pairs F) (𝓝 (gen S σ g)) := by
  have key {a b} (x : F.Near g a) (y : F.Near g b) (cv : ∀ n, Cvx (b n - a n).1) : Tendsto (ratio S σ a - ratio S σ b) (pairs F) (𝓝 0) := by
    have tiny : F.Tiny (b - a) := (Products.Lat.Frame.Tiny.add y (Products.Lat.Frame.Tiny.neg x)).congr (by simp)
    refine Metric.nhds_basis_closedBall.tendsto_right_iff.2 fun δ pos => eventually_pairs_of_eventually_atTop ?_
    filter_upwards [soft x tiny δ pos, soft (Products.Lat.Frame.Tiny.near_add x deg) tiny δ pos] with n u v
    obtain ⟨s, mem, unit⟩ := (W.Y n).exists_central (cv n)
    let z : Sect (W.Y n) H := ⟨_, s, mem⟩
    refine .of_forall fun i => ?_
    have fin a := ((show HasLengths (GradedSubmodules.quot (S.N n)) from inferInstance) a).1
    specialize u (cv n) s mem unit i; specialize v (cv n) s mem unit i
    rw [add_right_comm _ ((b - a) n), loss_eq (fin _) (fin _)] at u v; rw [Pi.add_apply, add_right_comm (a n) (σ n).e] at v
    rw [mem_closedBall_zero_iff, Pi.sub_apply, ratio, ratio, ← sub_div, Real.norm_eq_abs, abs_div, abs_of_pos (unit_pos ..), div_le_iff₀ (unit_pos ..),
      show b n + F.deg (S.far i) n = a n + F.deg (S.far i) n + z.e by simp only [z]; abel]
    dsimp only; generalize a n + F.deg (S.far i) n = c at u v
    have f₁ := Sect.frobenius (M := GradedSubmodules.quot (S.N n)) (σ n) 1 z c; have f₂ := Sect.frobenius (M := GradedSubmodules.quot (S.N n)) z 1 (σ n) c
    have l₁ := Sect.rank_le (M := GradedSubmodules.quot (S.N n)) 1 (σ n) z c; have l₂ := (Sect.rank_le (M := GradedSubmodules.quot (S.N n)) z (σ n) 1 c).trans_eq (congrArg _ (add_zero c))
    have one c : (1 : Sect (W.Y n) H).rank (GradedSubmodules.quot (S.N n)) c = dim (GradedSubmodules.quot (S.N n)) c := (congrArg (reach _ c · 1) (add_zero c)).trans (reach_one ..)
    simp only [one_mul, _root_.mul_one, one, show z * σ n = σ n * z from Sect.ext (add_comm ..) (Subring.mem_center_iff.1 s.2 _).symm] at f₁ f₂ l₁ l₂
    change _ + dim _ (c + z.e) - 2 * z.rank (GradedSubmodules.quot (S.N n)) c ≤ _ at u; change _ + dim _ (_ + z.e) - 2 * z.rank (GradedSubmodules.quot (S.N n)) _ ≤ _ at v
    exact abs_le.2 ⟨by linarith [show z.rank _ c ≤ _ from reach_le_left (fin c)], by linarith [show z.rank _ (c + (σ n).e) ≤ _ from reach_le_right (fin _)]⟩
  obtain ⟨ν, tiny, cv⟩ := Products.Lat.Frame.Tiny.exists_convex near
  have up : F.Near g (a + ν) := (Products.Lat.Frame.Tiny.add near tiny).congr fun _ => add_sub_right_comm ..
  simpa using ((key near up (fun n => by simpa using (cv n).1)).sub (key (F.near_deg g) up fun n => convex_of (cv n).2 (by simp; abel))).add (h.tendsto σ).2

theorem gen_le (a : Short S g m) (b : Short S (g + r) m) (x : F.Near p (ρ · |>.e)) (y : F.Near q (σ · |>.e)) (z : F.Near r (τ · |>.e)) :
    gen S (ρ * σ * τ) g ≤ gen S σ (g + r) ∧ gen S (ρ * σ) (g + r) + gen S (σ * τ) g ≤ gen S σ (g + r) + gen S (ρ * σ * τ) g := by
  have add {g e a b} : F.Near g a → F.Near e b → _ := Products.Lat.Frame.Tiny.near_add
  have u {p} σ (h : F.Near p _) := a.near (σ := σ) soft h (F.near_deg g); have v {p} σ (h : F.Near p _) := b.near (σ := σ) soft h (add (F.near_deg g) z)
  exact ⟨le_of_tendsto_of_tendsto' (u (ρ * σ * τ) (add (add x y) z)) (v σ y) fun _ => div_le_div_of_nonneg_right
    ((Sect.rank_le ..).trans_eq (congrArg _ (add_right_comm ..))) (unit_pos ..).le,
    le_of_tendsto_of_tendsto' ((v (ρ * σ) (add x y)).add (u (σ * τ) (add y z))) ((v σ y).add (u (ρ * σ * τ) (add (add x y) z))) fun n => by
      simp only [ratio, ← add_div, Pi.add_apply, add_right_comm _ (τ n.1).e]; exact div_le_div_of_nonneg_right (Sect.frobenius ..) (unit_pos ..).le⟩

theorem gen_interval {t l t' l' : ℕ} (comm : Commute σ τ) (x : F.Near q (σ · |>.e)) (y : F.Near p (τ · |>.e)) (lo : t ≤ t') (hi : t' + l' ≤ t + l)
    (short : ∀ i ≤ t', Short S (g + i • p) m ∧ Short S (g + q + i • p) m) : letI f σ g := gen S (σ * τ ^ l') (g + t' • p) - gen S (σ * τ ^ l) (g + t • p)
    f σ g ∈ Set.Icc 0 (f 1 g + f 1 (g + q)) := by
  obtain ⟨i, j, rfl, rfl⟩ : ∃ i j, t' = t + i ∧ l = j + l' + i := ⟨t' - t, t + l - t' - l', by omega⟩
  obtain ⟨⟨a, b⟩, c, e⟩ := And.intro (short t lo) (short _ le_rfl)
  simp only [add_nsmul, ← add_assoc, one_mul] at c e ⊢
  have h₁ := (gen_le (σ := σ * τ ^ l') soft a c (near_pow y j) (Products.Lat.Frame.Tiny.near_add x (near_pow y l')) (near_pow y i)).1
  have h₂ := (gen_le soft a c x (near_pow y l') (near_pow y i)).2
  have h₃ := (gen_le soft a (add_right_comm g q _ ▸ b) (near_pow y j) (near_pow y (l' + i)) x).2
  have h₄ := (gen_le soft b e (near_pow y 0) (near_pow y l') (near_pow y i)).1
  have h₅ := (gen_le soft a (by simpa) (near_pow y j) (near_pow y (l' + i)) (near_pow y 0)).1
  have pass (k : ℕ) z : τ ^ k * (σ * z) = σ * (τ ^ k * z) := (comm.pow_right k).symm.left_comm z
  have swap (k : ℕ) : τ ^ k * σ = σ * τ ^ k := (comm.pow_right k).symm
  simp only [mul_assoc, pass, swap] at h₁ h₂ h₃
  simp only [← pow_add, zero_add, zero_nsmul, add_zero, ← add_assoc] at h₁ h₂ h₃ h₄ h₅; rw [add_right_comm g] at h₃
  constructor <;> linarith

omit soft in
theorem exists_shifts (N₁ : ℕ) {μ₁ : ℝ} (pos : 0 < μ₁) : ∃ K₁ : ℕ, ∀ N₂, ∀ μ₂ > (0 : ℝ), ∃ K₂ : ℕ, ∀ {P ι : Type} [Divisors P] {d} {X : Summit.Model P d} {H}
    {F : Products.Lat.Frame ι X H} {W : Stage F} {S : Site W} {ρ τ : ∀ n, Sect (W.Y n) H} {Γ₁ Γ₂ : Finset Products.Lat.Point} {p q m}, IsSoft S → Commute ρ τ → F.Near p (ρ · |>.e) →
    F.Near q (τ · |>.e) → Γ₁ ⊆ Γ₂ → #Γ₁ ≤ N₁ → #Γ₂ ≤ N₂ → 0 ≤ m → (∀ g ∈ Γ₂, ∀ s ≤ K₁, ∀ t ≤ K₂, s = 0 ∨ g ∈ Γ₁ → Short S (g + s • p + t • q) m) →
    ∃ T₁ L₁ T₂ L₂, (0 < L₁ ∧ T₁ + 6 * L₁ ≤ K₁) ∧ (0 < L₂ ∧ T₂ + 6 * L₂ ≤ K₂) ∧
      (∀ g ∈ Γ₂, ∀ s ≤ K₁, s = 0 ∨ g ∈ Γ₁ → ∃ x, ∀ {t l}, Spans T₂ L₂ t l → gen S (τ ^ l) (g + s • p + t • q) - x ∈ Set.Icc 0 (μ₂ * m)) ∧
      ∀ g ∈ Γ₁, ∃ x, ∀ {s k t l}, Spans T₁ L₁ s k → Spans T₂ L₂ t l → gen S (ρ ^ k * τ ^ l) (g + s • p + t • q) - x ∈ Set.Icc 0 (2 * (μ₁ + μ₂) * m) := by
  refine (exists_blocks (N₁ * 2) pos).imp fun K₁ first N₂ μ₂ pos => (exists_blocks (N₂ * (K₁ + 1)) pos).imp ?_
  intro K₂ second P ι _ d X H F W S ρ τ Γ₁ Γ₂ p q m soft comm x y sub few₁ few₂ m0 short
  classical
  have alone {τ : ∀ n, Sect (W.Y n) H} {q g K} (y : F.Near q (τ · |>.e)) (h : ∀ i ≤ K, Short S (g + i • q) m) t l (le : t + l ≤ K) :=
    And.intro ((h t (by omega)).tendsto (τ ^ l)).1 fun t' l' (lo : t ≤ t') (hi : t' + l' ≤ t + l) => show gen S (τ ^ l) (g + t • q) ≤ gen S (τ ^ l') (g + t' • q) by
      simpa only [pow_zero, one_mul, sub_nonneg] using (gen_interval (g := g) soft (.pow_self τ 0) (near_pow y 0) y lo hi fun i _ => by simpa using h i (by omega)).1
  obtain ⟨T₂, L₂, z₂, le₂, two⟩ := second {a ∈ Γ₂ ×ˢ Iic K₁ | a.2 = 0 ∨ a.1 ∈ Γ₁} (fun a t l => gen S (τ ^ l) (a.1 + a.2 • p + t • q))
    ((card_filter_le ..).trans (by simpa)) m0 fun a k => by simp at k; exact alone y (short _ k.1.1 _ k.1.2 · · k.2)
  have swap {g} (k : g ∈ Γ₁) {t} (l : t ≤ K₂) s (o : s ≤ K₁) : Short S (g + t • q + s • p) m := add_right_comm g .. ▸ short g (sub k) s o t l (.inr k)
  obtain ⟨T₁, L₁, z₁, le₁, one⟩ := first (Γ₁ ×ˢ {T₂, T₂ + 6 * L₂}) (fun a s k => gen S (ρ ^ k) (a.1 + a.2 • q + s • p))
    (by grw [card_product, card_le_two, few₁]) m0 fun a k => by simp at k; exact alone x (swap k.1 (by omega))
  refine ⟨T₁, L₁, T₂, L₂, ⟨z₁, le₁⟩, ⟨z₂, le₂⟩, fun g k s o c => ⟨_, fun h => ⟨sub_nonneg.2 ((alone y (short g k s o · · c) _ _ le₂).2 _ _ h.1 h.2.1),
    sub_le_iff_le_add'.2 (two (g, s) (by simp [k, o, c]) h)⟩⟩, fun g mem => ⟨gen S (ρ ^ (6 * L₁) * τ ^ (6 * L₂)) (g + T₁ • p + T₂ • q), fun {s k t l} u v => ?_⟩⟩
  have := u.2.1; have := v.2.1
  obtain ⟨a₁, a₂⟩ := gen_interval (g := g + s • p) soft (comm.pow_left k) (near_pow x k) y v.1 v.2.1 fun i _ =>
    ⟨short g (sub mem) s (by omega) i (by omega) (.inr mem), by rw [add_assoc g, ← add_nsmul]; exact short g (sub mem) _ (by omega) i (by omega) (.inr mem)⟩
  obtain ⟨b₁, b₂⟩ := gen_interval (g := g + T₂ • q) soft (comm.symm.pow_left (6 * L₂)) (near_pow y _) x u.1 u.2.1 fun i _ =>
    ⟨swap mem (by omega) i (by omega), by rw [add_assoc g, ← add_nsmul]; exact swap mem le₂ i (by omega)⟩
  have c₁ := two (g, s) (by simp [mem, sub mem]; omega) v; have c₂ := two (g, s + k) (by simp [mem, sub mem]; omega) v
  have e₁ := one (g, T₂) (by simpa) u; have e₂ := one (g, T₂ + 6 * L₂) (by simpa) u
  simp only [one_mul, add_nsmul, ← (comm.pow_pow ..).eq] at a₁ a₂ b₁ b₂ c₁ c₂ e₁ e₂
  simp only [← add_assoc, add_right_comm _ (T₂ • q) (_ • p)] at b₁ b₂ c₂ e₁ e₂
  constructor <;> linarith

theorem Short.eventually (h : Short S g m) (deg : F.Near p (σ · |>.e)) {a} (near : F.Near g a) (pos : 0 < δ) :
    ∀ᶠ n in F.𝒰, ∀ {B} {A : Ground.Tame B tripleUltrafilter} {R : Inner (W.Y n) H A} {w}, 0 < w → Sees (GradedSubmodules.quot (S.N n)) R (fun i => F.deg (S.far i) n) (S.unit n · / w) → Cvx (a n).1 →
      Cvx (σ n).e.1 → |Mx.rk (R.act (a n) (a n + (σ n).e) fun _ => (σ n).s) - gen S σ g * w| ≤ δ * w := by
  have : ∀ᶠ n in F.𝒰, ∀ᶠ i in hyperfilter ℕ, |ratio S σ a (n, i) - gen S σ g| < δ := (h.near soft deg near).eventually (eventually_abs_sub_lt _ pos)
  refine this.mono fun n h B A R w w0 sees x y => le_of_tendsto (((sees.tendsto_rank (σ n) x y).sub_const _).abs.mono_left Nat.hyperfilter_le_atTop) (h.mono fun i h => ?_)
  grw [div_div_eq_mul_div, mul_div_right_comm, ← sub_mul, abs_mul, abs_of_pos w0, ← h]; rfl

end FormsAsCovers.Summit.Prime.Interior
