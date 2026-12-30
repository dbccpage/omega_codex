import Gln.GaussianModel.SteinbergForms.Deformation.Tubes.DegreeBound

noncomputable section

namespace SteinbergForms.Deform.Tube

open SteinbergRankThree.Half SteinbergRankThree.Half.Coef Filter Topology Abelian Pair Setting
open GaussianFoundations (Lin Tensor)
open RankTwoForms (ValuedField)
open Maass (Scale)
open SteinbergRankThree (AdicField)
open Fintype (card)

variable [Datum] {ι α : Type} [Fintype ι] [DecidableEq ι] [Fintype α] {σ : Scale} {K : Lin} [Tensor K] [ValuedField K] [AdicField σ K] {S : Setting ι}
  {k k' j : ℕ} {g : G} {h h' : LocalGL₂} {z z' : Hs₂} {𝕜 𝕜₀ 𝕜₁ : Coef} {κ θ ε δ : ℝ} {x x' : Series ι α} {p p' : Fibre σ (Option α)}

theorem Pair.lift_lift (l : 𝕜₁ ≤ 𝕜) (τ : Tub 𝕜₀ ι) : (τ.lift 𝕜₁).lift 𝕜 = τ.lift 𝕜 := by simp [ring_ring l]

theorem _root_.SteinbergForms.Deform.Fibre.IsFree.mono {u} (f : p.IsFree 𝕜₀ u j) (l : 𝕜₀ ≤ 𝕜) : p.IsFree 𝕜 u j :=
  { f with int := f.int.mono fun _ h a _ _ => int_mono l (h a _ _) }

variable (σ α) in
def blank : Fibre σ α := ⟨⟨fun _ => Unit, ⟨0, by simp⟩, .of_forall fun _ => ⟨()⟩, 1, one_pos⟩, 0, Empty, nofun, fun _ => .zero, nofun⟩

instance : Nonempty (Fibre σ α) := ⟨blank α σ⟩

def toward (g : G) : Filter Γ := comap (Γ.toG · * g) (𝓝 1)

instance : (toward g).NeBot := comap_neBot fun _ v => ((mul_right_surjective g).denseRange.comp Γ.denseRange_toG (continuous_mul_const g)).mem_nhds v

variable (S α) in
structure Scene extends Orders ι α where
  (t u Λ : ℝ)
  t_pos : 0 < t
  u_pos : 0 < u
  Λ_pos : 0 < Λ
  q_pos : 0 < S.q
  fits : S.Fits w
  deg_le : ∀ h, IsFrame S.R h → ∀ z ∈ region Hs₂ S.R, S.limDeg h z / u * toOrders.C ≤ Λ
  t_le : 2 * (card α + 1) * (t ^ card ι / u) ≤ Λ

namespace Scene

variable (Z : Scene α S)

def unit (k : ℕ) : ℝ := (S.q ^ k) ^ card ι * Z.u

theorem unit_pos (k) : 0 < Z.unit k := by have := Z.q_pos; have := Z.u_pos; rw [unit]; positivity

variable (σ) in
abbrev sys (x : Series ι α) (τ : Tub 𝕜 ι) (k : ℕ) := Tube.sys Z.w Z.ν (fun _ => τ) (fun i : σ => x.set k (Z.t * σ.N i)) (Z.unit k)

theorem inInts (l : x.field ≤ 𝕜) (k) : HasIntegralCoeffs 𝕜 fun i : σ => x.set k (Z.t * σ.N i) := HasIntegralCoeffs.mono (fun _ => x.mem _ _) l

structure IsStage (x : Series ι α) (k : ℕ) (h : LocalGL₂) (z : Hs₂) (p : Fibre σ (Option α)) : Prop where
  size : p.size = S.deg k h z / Z.u * Z.mass
  free : p.IsFree (S.base z ⊔ x.field) (fun i => Z.unit k * σ.N i ^ card ι) (card ι + 1)
  close {𝕜 : Coef} {θ : ℝ} : S.base z ≤ 𝕜 → x.field ≤ 𝕜 → 0 ≤ θ → Close (p.conf 𝕜 fun i => Z.unit k * σ.N i ^ card ι) (Z.sys σ x (S.levelTube 𝕜 k h z) k) θ 0

variable (σ) in
@[irreducible] def stage (x : Series ι α) (k : ℕ) (h : LocalGL₂) (z : Hs₂) : Fibre σ (Option α) := Classical.epsilon (Z.IsStage x k h z)

variable (σ) in
structure Settled (x : Series ι α) (𝕜₀ : Coef) (θ ε : ℝ) (h : LocalGL₂) (k : ℕ) : Prop where
  ready : S.Ready k h
  deg : ∀ z ∈ region Hs₂ S.R, S.deg k h z = S.limDeg h z
  close : ∀ k' ≥ k, ∀ z ∈ region Hs₂ S.R, ∀ 𝕜, S.base z ≤ 𝕜 → 𝕜₀ ≤ 𝕜 → Close (Z.sys σ x (S.levelTube 𝕜 k h z) k) (Z.sys σ x (S.levelTube 𝕜 k' h z) k') θ ε

variable (K) in
structure IsLimit (x : Series ι α) (g : G) (h : LocalGL₂) (z : Hs₂) (p : Fibre σ (Option α)) : Prop where
  frame : IsFrame S.R h
  mem : z ∈ region Hs₂ S.R
  free : IsEmpty p.Rel
  size : p.size ≤ Z.Λ
  near (θ : ℝ) : ∀ ε > 0, ∀ᶠ γ in toward g, ∀ᶠ k in atTop, p.Near K (Z.stage σ x k (unitMat γ.1 * h) z) θ ε

theorem degree_le (r : S.Ready k h) (f : IsFrame S.R h) (m : z ∈ region Hs₂ S.R) (l : S.base z ≤ 𝕜) (d : S.deg k h z = S.limDeg h z) :
    (S.levelTube 𝕜 k h z).degree / Z.unit k * Z.C ≤ Z.Λ := by rw [r.degree m l, unit, ← div_div, ← deg, d]; exact Z.deg_le h f z m

theorem exists_small (θ : ℝ) (p : 0 < ε) : ∃ κ > 0, κ * θ * Z.Λ + 2 * (κ * θ ^ 2) * Z.Λ ≤ ε ∧ 2 * (κ * θ ^ 2) * Z.Λ ≤ ε :=
  (((Continuous.tendsto' (f := fun κ => κ * θ * Z.Λ + 2 * (κ * θ ^ 2) * Z.Λ) (by fun_prop) 0 0 (by simp)).eventually_le_const p).and
    ((Continuous.tendsto' (f := fun κ => 2 * (κ * θ ^ 2) * Z.Λ) (by fun_prop) 0 0 (by simp)).eventually_le_const p)).exists_gt

variable [Nonempty α] [Nonempty ι]

theorem isStage (x) (r : S.Ready k h) (m : z ∈ region Hs₂ S.R) : Z.IsStage x k h z (Z.stage σ x k h z) := by
  have d := r.degree m (le_sup_left (b := x.field))
  obtain ⟨p, s, f, c⟩ := Z.exists_free (σ := σ) (r.describes m le_sup_left).tube (d.symm ▸ (r z m).2) (Z.inInts le_sup_right k) (Z.unit_pos k)
  rw [stage]
  exact Classical.epsilon_spec ⟨p, by rw [s, d, deg, div_div, unit], f, fun a b t => by simpa only [levelTube, lift_lift (sup_le a b)] using c _ (sup_le a b) _ t⟩

theorem near_stage (r : S.Ready k h) (r' : S.Ready k' h') (m : z ∈ region Hs₂ S.R) (m' : z' ∈ region Hs₂ S.R) (t : 0 ≤ θ)
    (c : ∀ᶠ 𝕜 in atTop, S.base z ≤ 𝕜 → S.base z' ≤ 𝕜 → x.field ≤ 𝕜 → Close (Z.sys σ x (S.levelTube 𝕜 k h z) k) (Z.sys σ x' (S.levelTube 𝕜 k' h' z') k') θ ε) :
    (Z.stage σ x k h z).Near K (Z.stage σ x' k' h' z') θ (4 * ε) := by
  obtain ⟨𝕜, c, l⟩ := (c.and (eventually_ge_atTop (S.base z ⊔ S.base z' ⊔ (x.field ⊔ x'.field)))).exists
  simp only [sup_le_iff] at l
  have a := Z.isStage (σ := σ) x r m
  have b := Z.isStage (σ := σ) x' r' m'
  exact Fibre.near_of_close a.free.unit b.free.unit t ((((a.close l.1.1 l.2.1 t).trans (c l.1.1 l.1.2 l.2.1)).trans (b.close l.1.2 l.2.2 t).symm).mono (by simp))

theorem close_of_carried {ψ : α → Germ ι ι Cl} (c : ∀ a, S.Carried Z.w κ (ψ a) h' h j k) (f : IsFrame S.R h) (m : z ∈ region Hs₂ S.R) (l : S.base z ≤ 𝕜)
    (d : S.deg k h z = S.limDeg h z) (a : x.field ≤ 𝕜) (b : x'.field ≤ 𝕜) (t : 0 ≤ θ) (p : 0 ≤ ε) (q : 0 ≤ κ)
    (C : ∀ᶠ t : ℝ in atTop, Copies 𝕜 ψ ((S.q ^ j) ^ card ι) ⌊θ / Z.t * t⌋₊ (ε * (S.q ^ (k + j) * t) ^ card ι) (x.set k t) (x'.set (k + j) t)) :
    Close (Z.sys σ x (S.levelTube 𝕜 k h z) k) (Z.sys σ x' (S.levelTube 𝕜 (k + j) h' z) (k + j)) θ (ε * θ * Z.Λ + 2 * (κ * θ ^ 2) * Z.Λ) := by
  have := Z.q_pos; have := Z.u_pos
  obtain ⟨_, e, -, B, -⟩ := C.exists
  have r := c (Classical.arbitrary α)
  have s (a) := (c a).2.2 z m 𝕜 l (B a)
  have X := Z.close_of_copies (σ := σ) (ψ := ψ) (r := (S.q ^ j) ^ card ι) (m := ε * (S.q ^ (k + j) * Z.t) ^ card ι) (r.1.describes m l).tube (Z.inInts a k) (Z.inInts b (k + j))
    (Z.unit_pos k) (by positivity) t (by simpa only [← mul_assoc, div_mul_cancel₀ _ Z.t_pos.ne', mul_pow, depth] using ((tendsto_N σ).const_mul_atTop Z.t_pos).eventually C)
  rw [show ((S.q ^ j) ^ card ι : ℕ) * Z.unit k = Z.unit (k + j) by simp [unit]; ring] at X
  refine (X.trans (Z.close_of_same s (fun a => (s a).degree Z.w_pos) (Z.inInts b _) (Z.unit_pos _) t)).mono (add_le_add ?_ ?_)
  · grw [← Z.t_le, unit, mul_pow]; exact le_of_eq (by field_simp)
  · grw [r.2.1.degree m l, unit, ← div_div, ← deg, r.deg Z.w_pos Z.q_pos m l (B _), d, Z.deg_le h f z m]

theorem eventually_settled (A : S.Above x 𝕜₀) (f : IsFrame S.R h) (t : 0 ≤ θ) (p : 0 < ε) : ∀ᶠ k in atTop, Z.Settled σ x 𝕜₀ θ ε h k := by
  obtain ⟨κ, q, le, -⟩ := Z.exists_small θ p
  filter_upwards [S.eventually_iterate Z.w f q, A.eventually_deg f] with k c d
  refine ⟨(c 0).1, d, fun _ n z m 𝕜 l l' => ?_⟩
  obtain ⟨j, rfl⟩ := exists_add_of_le n
  exact (Z.close_of_carried (fun _ => c j) f m l (d z m) (A.field.trans l') (A.field.trans l') t q.le q.le (A.level 𝕜 l' k j _ κ q)).mono le

variable {Z} in
theorem Settled.moves {γ : Γ} (s : Z.Settled σ x 𝕜₀ θ δ h k) (s' : Z.Settled σ x' 𝕜₁ θ δ (unitMat γ.1 * h) k') (A : S.Above x 𝕜₀) (A' : S.Above x' 𝕜₁)
    (M : S.Moves x x' 𝕜 γ ε) (f : IsFrame S.R h) (m : z ∈ region Hs₂ S.R) (l : S.base z ≤ 𝕜) (a : 𝕜₀ ≤ 𝕜) (b : 𝕜₁ ≤ 𝕜) (t : 0 ≤ θ) (p : 0 ≤ ε) (q : 0 < δ) :
    Close (Z.sys σ x (S.levelTube 𝕜 k h z) k) (Z.sys σ x' (S.levelTube 𝕜 k' (unitMat γ.1 * h) z) k') θ (ε * θ * Z.Λ + 3 * δ) := by
  obtain ⟨κ, q, -, le⟩ := Z.exists_small θ q
  obtain ⟨j, M⟩ := M
  obtain ⟨n, ⟨ψ, L, M⟩, c, d, big⟩ := ((M (θ / Z.t)).and ((S.eventually_lifts Z.fits f q γ j).and ((A.eventually_deg f).and (eventually_ge_atTop (k + k'))))).exists
  exact (((s.close n (by omega) z m 𝕜 l a).trans (Z.close_of_carried (fun a => c _ (L a)) f m l (d z m) (A.field.trans a) (A'.field.trans b) t p q.le M)).trans
    (s'.close (n + j) (by omega) z m 𝕜 l b).symm).mono (by linarith)

theorem cauchy (A : S.Above x 𝕜₀) (g) (f : IsFrame S.R h) (t : 0 ≤ θ) (p : 0 < ε) : ∃ U ∈ toward g, ∀ γ ∈ U, ∀ γ' ∈ U, ∀ z ∈ region Hs₂ S.R,
    S.limDeg (unitMat γ'.1 * h) z = S.limDeg (unitMat γ.1 * h) z ∧ ∀ {k k' 𝕜}, Z.Settled σ x 𝕜₀ θ ε (unitMat γ.1 * h) k → Z.Settled σ x 𝕜₀ θ ε (unitMat γ'.1 * h) k' →
      S.base z ≤ 𝕜 → 𝕜₀ ≤ 𝕜 → Close (Z.sys σ x (S.levelTube 𝕜 k (unitMat γ.1 * h) z) k) (Z.sys σ x (S.levelTube 𝕜 k' (unitMat γ'.1 * h) z) k') θ (4 * ε) := by
  obtain ⟨δ, q, le⟩ := exists_pos_mul_lt p (θ * Z.Λ)
  obtain ⟨V, v, M⟩ := A.small δ q
  obtain ⟨U, u, H⟩ := exists_nhds_split_inv v
  refine ⟨_, preimage_mem_comap u, fun γ a γ' b z m => ?_⟩
  obtain ⟨γ', rfl⟩ := mul_right_surjective γ γ'
  replace M := M γ' (by simpa [mul_assoc] using H _ b _ a)
  rw [Subgroup.coe_mul, map_mul, mul_assoc]
  exact ⟨A.limDeg_move (f.move γ) (M (S.base z ⊔ _) le_sup_right) m le_sup_left, fun s s' l a => (s.moves s' A A (M _ a) (f.move γ) m l a a t q.le p).mono (by linarith)⟩

variable (K) in
theorem exists_isLimit (A : S.Above x 𝕜₀) (g) (f : IsFrame S.R h) (m : z ∈ region Hs₂ S.R) : ∃ p, Z.IsLimit K x g h z p := by
  obtain ⟨U, u, H⟩ := Z.cauchy (σ := σ) A g f le_rfl one_pos
  obtain ⟨γ, mem⟩ := nonempty_of_mem u
  have : ((toward g).curry (atTop (α := ℕ))).NeBot := frequently_true_iff_neBot _ |>.1 ((frequently_curry_iff _).2 (.of_forall fun _ => .of_forall fun _ => trivial))
  obtain ⟨p, a, b, c⟩ := Fibre.exists_limit K (𝓕 := (toward g).curry atTop) (𝕜 := S.base z ⊔ 𝕜₀) (p := fun y => Z.stage σ x y.2 (unitMat y.1.1 * h) z)
    (u := fun y i => Z.unit y.2 * σ.N i ^ card ι) (j := card ι + 1) (S := S.limDeg (unitMat γ.1 * h) z / Z.u * Z.mass)
    (eventually_curry_iff.2 (eventually_of_mem u fun δ n => by
      filter_upwards [S.eventually_ready (f.move δ), A.eventually_deg (f.move δ)] with k r d
      exact ⟨(Z.isStage x r m).free.mono (sup_le_sup_left A.field _), by rw [(Z.isStage x r m).size, d z m, (H γ mem δ n z m).1]⟩))
    fun θ t ε p => by
      obtain ⟨U, u, H⟩ := Z.cauchy (σ := σ) A g f t (div_pos p four_pos)
      refine ⟨{y | y.1 ∈ U ∧ Z.Settled σ x 𝕜₀ θ (ε / 4) (unitMat y.1.1 * h) y.2}, eventually_curry_iff.2 (eventually_of_mem u fun δ n =>
        (Z.eventually_settled A (f.move δ) t (div_pos p four_pos)).mono fun _ s => ⟨n, s⟩), fun y a y' b => ?_⟩
      exact ((((Z.isStage x a.2.ready m).close le_sup_left (le_sup_of_le_right A.field) t).trans ((H _ a.1 _ b.1 z m).2 a.2 b.2 le_sup_left le_sup_right)).trans
        ((Z.isStage x b.2.ready m).close le_sup_left (le_sup_of_le_right A.field) t).symm).mono (by linarith)
  have := pos_of_mul_pos_left (b ▸ p.size_pos) Z.mass_pos.le
  exact ⟨p, f, m, a, by grw [b, Z.mass_le, Z.deg_le _ (f.move γ) z m], c⟩

variable (K) in
theorem uniform (A : S.Above x 𝕜₀) (g) (f : IsFrame S.R h) (t : 0 ≤ θ) (q : 0 < ε) :
    ∀ᶠ γ in toward g, ∀ᶠ k in atTop, ∀ z p, Z.IsLimit K x g h z p → p.Near K (Z.stage σ x k (unitMat γ.1 * h) z) θ ε := by
  replace q : 0 < ε / 17 := by positivity
  obtain ⟨U, u, H⟩ := Z.cauchy (σ := σ) A g f t q
  filter_upwards [u] with γ a
  filter_upwards [Z.eventually_settled (σ := σ) A (f.move γ) t q] with k s z p L
  obtain ⟨γ', N, b⟩ := ((L.near θ _ q).and u).exists
  obtain ⟨k', N, s'⟩ := (N.and (Z.eventually_settled (σ := σ) A (f.move γ') t q)).exists
  exact (N.trans (Z.near_stage s'.ready s.ready L.mem L.mem t ((eventually_ge_atTop 𝕜₀).mono fun _ l' l _ _ => (H _ b _ a z L.mem).2 s' s l l'))).mono (by linarith)

namespace IsLimit

variable {Z}

theorem move {γ : Γ} (L : Z.IsLimit K x g h z p) : Z.IsLimit K x (Γ.toG γ * g) (unitMat γ.1 * h) z p :=
  have : Tendsto (· * γ) (toward (Γ.toG γ * g)) (toward g) := tendsto_comap_iff.2 (tendsto_comap.congr fun _ => by simp [mul_assoc])
  { L with frame := L.frame.move γ, near θ ε q := by simpa only [Subgroup.coe_mul, map_mul, mul_assoc] using this.eventually (L.near θ ε q) }

theorem near_of_close (L : Z.IsLimit K x g h z p) (L' : Z.IsLimit K x g h' z' p') (A : S.Above x 𝕜₀) (t : 0 ≤ θ)
    (H : ∀ γ : Γ, ∀ δ > 0, ∀ᶠ k in atTop, ∀ 𝕜, S.base z ≤ 𝕜 → S.base z' ≤ 𝕜 → x.field ≤ 𝕜 → (S.levelTube 𝕜 k (unitMat γ.1 * h) z).degree / Z.unit k * Z.C ≤ Z.Λ →
      Close (Z.sys σ x (S.levelTube 𝕜 k (unitMat γ.1 * h) z) k) (Z.sys σ x (S.levelTube 𝕜 k (unitMat γ.1 * h') z') k) θ (ε + δ)) : p.Near K p' θ (4 * ε) := .of_forall fun e l => by
  have q : 0 < (e - 4 * ε) / 6 := by linarith
  obtain ⟨γ, a, b⟩ := ((L.near θ _ q).and (L'.near θ _ q)).exists
  obtain ⟨k, ⟨a, b⟩, H, r, r', d⟩ := ((a.and b).and ((H γ _ q).and ((S.eventually_ready (L.frame.move γ)).and
    ((S.eventually_ready (L'.frame.move γ)).and (A.eventually_deg (L.frame.move γ)))))).exists
  exact ((a.trans (Z.near_stage r r' L.mem L'.mem t (.of_forall fun 𝕜 l l' n => H 𝕜 l l' n (Z.degree_le r (L.frame.move γ) L.mem l (d z L.mem))))).trans b.symm).mono (by linarith)

theorem unique (L : Z.IsLimit K x g h z p) (L' : Z.IsLimit K x g h z p') (θ) : p.Near K p' θ 0 := .of_forall fun e q => by
  obtain ⟨γ, a, b⟩ := ((L.near θ _ (half_pos q)).and (L'.near θ _ (half_pos q))).exists
  obtain ⟨k, a, b⟩ := (a.and b).exists
  exact (a.trans b.symm).mono (by simp)

theorem near_of_moves {u : G} (L : Z.IsLimit K x (g * u) h z p) (L' : Z.IsLimit K x' g h z p') (A : S.Above x 𝕜₀) (A' : S.Above x' 𝕜₁) (t : 0 ≤ θ) (n : 0 ≤ ε)
    (M : ∃ᶠ γ in comap Γ.toG (𝓝 u), ∀ᶠ 𝕜 in atTop, S.Moves x x' 𝕜 γ ε) : p.Near K p' θ (4 * (ε * θ * Z.Λ)) := .of_forall fun e l => by
  have q : 0 < (e - 4 * (ε * θ * Z.Λ)) / 14 := by linarith
  obtain ⟨V, v, H⟩ := L'.near θ _ q
  obtain ⟨γ, a, w⟩ := ((L.near θ _ q).and (((Continuous.tendsto' (f := fun y : G => u * y * u⁻¹) (by fun_prop) 1 1 (by simp)).eventually (eventually_mem_nhds_iff.2 v)).comap _)).exists
  obtain ⟨δ, M, b⟩ := (M.and_eventually (preimage_mem_comap ((continuous_mul_const (Γ.toG γ * g)).tendsto' u _ (by group) w))).exists
  have b : ∀ᶠ k in atTop, _ := @H (δ * γ) (by simpa [mul_assoc] using! b)
  rw [Subgroup.coe_mul, map_mul, mul_assoc (unitMat _)] at b
  obtain ⟨k, ⟨a, b⟩, s, s'⟩ := ((a.and b).and ((Z.eventually_settled (σ := σ) A (L.frame.move γ) t q).and (Z.eventually_settled (σ := σ) A' ((L.frame.move γ).move δ) t q))).exists
  refine ((a.trans (Z.near_stage s.ready s'.ready L.mem L.mem t ((M.and (eventually_ge_atTop (𝕜₀ ⊔ 𝕜₁))).mono fun 𝕜 M l _ _ =>
    s.moves s' A A' M.1 (L.frame.move γ) L.mem l (le_sup_left.trans M.2) (le_sup_right.trans M.2) t n q))).trans b.symm).mono (by linarith)

end IsLimit

end Scene

end SteinbergForms.Deform.Tube
