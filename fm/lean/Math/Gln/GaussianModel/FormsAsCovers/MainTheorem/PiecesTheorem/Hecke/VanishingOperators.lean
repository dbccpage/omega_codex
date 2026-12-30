import Gln.GaussianModel.FormsAsCovers.MainTheorem.PiecesTheorem.Hecke.ClassesOnModel

set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace FormsAsCovers.Summit.Hecke
open CategoryTheory RamanujanBound Filter Topology Transport Fibres FormsAsCovers.Tests FormsAsCovers.Tests.Sheaves
open Grand.Limit (Divisors)
open FormsAsCovers.Tests.Space (polar)
open FormsAsCovers.Tests.Cox (ob)
open Period.Local (euler)
variable {P : Type} [Divisors P] {d : ℕ} [NeZero d] (X : Summit.Model P d) (B : (convex P).Convex) (Z : P → ℝ) (L : List (P → ℝ)) {H : (convex P).Convex}

def VanishesOnThickSheavesAt (Φ : Operator P) (b : Deg H) (r : ℝ) : Prop := ∀ c > 0, ∀ k : ℕ, Always X b r fun N h Y σ E ε => ∀ ⦃I⦄, IsShare σ E I h (supportFrameCostConst d) c (Y.all.rich H) →
  σ.Between (-(Real.pi / 4)) (1 / 4) I → (theory H Y).Kills (k • N • Z) (ob I) → |(theory H Y).op (points N L) (Φ _ euler) (ob I)| ≤ ε

def dead : Submodule ℝ (Operator P) where
  carrier := {Φ | ∀ᶠ H in polars P, X.IsBig H.1 → ∀ ⦃b : Deg H⦄, b.1 = B → ∀ r > 0, VanishesOnThickSheavesAt X Z L Φ b r}
  zero_mem' := Eventually.of_forall (f := polars P) fun _ _ _ _ _ _ _ _ _ _ _ _ p => .of_forall fun _ _ _ _ _ _ _ _ _ k _ _ _ _ => by
    simpa using mul_nonneg p.le ((size_nonneg ..).trans k.1)
  add_mem' x y := by
    rw [Set.mem_ofPred] at *
    filter_upwards [x, y] with H x y big b e r r0 c p k ω lim ε q
    filter_upwards [x big e r r0 c p k lim _ (half_pos q), y big e r r0 c p k lim _ (half_pos q)] with N x y h a Y σ E m F f k I s n z
    grw [Pi.add_apply, Pi.add_apply, map_add, Pi.add_apply, abs_add_le, x a F f k s n z, y a F f k s n z, ← add_mul, add_halves]
  smul_mem' t _ x := by
    rw [Set.mem_ofPred] at *
    filter_upwards [x] with H x big b e r r0 c p k ω lim ε q
    obtain ⟨η, pos, le⟩ := exists_pos_mul_lt q |t|
    filter_upwards [x big e r r0 c p k lim _ pos] with N x h a Y σ E m F f k I s n z
    have := (size_nonneg ..).trans k.1
    grw [Pi.smul_apply, Pi.smul_apply, map_smul, Pi.smul_apply, smul_eq_mul, abs_mul, x a F f k s n z, ← mul_assoc, le]

variable {X B Z L} {Φ : Operator P} {Y : X.Over} {N : ℕ} {a r : ℝ} {b h : Deg H}

omit [Divisors P] in
theorem points_mul {T : Sheaves P} {t M} (k : T.IsTest (T.LiesOn Z) a t) (div : ∀ υ ∈ L, υ ⊔ 0 ∈ T.Div) (on : T.LiesOn Z M) :
    T.op (points N L) t M = N ^ L.length * T.op (points 1 L) t M := by
  induction L generalizing M with
  | nil => simp [points]
  | cons υ L i =>
    rw [List.forall_mem_cons] at div
    have e (N) : points N (υ :: L) = .X ((N : ℝ) • (υ ⊔ 0)) * points N L := rfl
    rw [e, e, op_mul, op_mul, (thick_liesOn Z).op_X_smul ((thick_liesOn Z).exists_op k _).choose_spec on div.1,
      (thick_liesOn Z).op_congr (χ' := (N ^ L.length : ℝ) • T.op (points 1 L) t) (fun _ => i div.2) _ on]
    simp [pow_succ', mul_assoc]

theorem exists_points (lines : ∀ υ ∈ L, υ ⊔ 0 ∈ Deg B) (eb : b.1 = B) (r0 : 0 < r) : ∃ K ≥ 0, ∀ ⦃N h⦄, Above b r N h → ∀ ⦃Y : X.Over⦄ (am : IsAmple (Y.all.rich H) h) ⦃a t⦄,
    (theory H Y).IsTest ((theory H Y).LiesOn Z) a t → (sized am).IsTest ((sized am).LiesOn Z) (K * a) ((theory H Y).op (points N L) t) := by
  have nef : b ∈ nefs H := show b.1 ∈ (convex P).Convex by rw [eb]; exact B.2
  induction L with
  | nil =>
    refine ⟨cost d r⁻¹, (Transport.cost_twist_constant_pos ..).le, fun N h ab Y am a t k => ?_⟩
    rw [points, List.map_nil, List.prod_nil, map_one]
    refine ⟨k.1, mul_nonneg (Transport.cost_twist_constant_pos ..).le k.2, fun m => (k.le m).trans ?_⟩
    rw [mul_comm _ a, mul_assoc]
    exact mul_le_mul_of_nonneg_left ((size_polar _).ge.trans (size_le am.nef (.of_nef (g := polar H) H.2 (Set.mem_of_eq_of_mem
      (by rw [smul_sub r⁻¹ h, inv_smul_smul₀ r0.ne']) ((nefs H).smul_mem (inv_pos.2 r0).le (ab.polar nef r0)))) _)) k.2
  | cons υ L i =>
    obtain ⟨m, rest⟩ := List.forall_mem_cons.1 lines
    obtain ⟨⟨K, K0, k⟩, ⟨x, dom⟩, n, price⟩ := And.intro (i rest) (And.intro m (price_exists_degreeNormBound_eq_pow (Cox.const d 0)))
    let g : Deg H := ⟨_, deg_le (by rw [← eb]; exact b.2) m⟩
    refine ⟨(2 * max (max x 0 / r) 1) ^ n * K, by positivity, fun N h ab Y am a t l => ?_⟩
    rw [points, List.map_cons, List.prod_cons, op_mul, mul_assoc, ← price (sized am) rfl]
    exact (thick_liesOn Z).isTest_X (k ab am l) (le_max_right ..) ((sized_dom (g := (N : ℝ) • g) am ((ab.dom (G := g) r0 (le_max_right x 0)
      (.of_le nef (show (convex P).Dominates (x • b.1) g by rw [eb]; exact dom) (le_max_left ..))).congr rfl)).mono (le_max_left ..))

theorem mem_vanishing_of_multiple (lines : ∀ υ ∈ L, υ ⊔ 0 ∈ Deg B) (test : ∀ᶠ H in polars P, ∀ Y : X.Over, ∃ a, (theory H Y).IsTest ((theory H Y).LiesOn Z) a (Φ _ euler))
    (k : ∀ᶠ H in polars P, X.IsBig H.1 → ∀ ⦃b : Deg H⦄, b.1 = B → ∀ r > 0, ∀ᶠ j : ℕ in atTop, ∀ c > 0, ∀ k : ℕ, Always X b r fun N h Y σ E ε => Above b r (j * N) h →
      ∀ ⦃I⦄, IsShare σ E I h (supportFrameCostConst d) c (Y.all.rich H) → σ.Between (-(Real.pi / 4)) (1 / 4) I → (theory H Y).Kills (k • N • Z) (ob I) →
        |(theory H Y).op (points N L) (Φ _ euler) (ob I)| ≤ ε) : Φ ∈ dead X B Z L := Set.mem_ofPred.2 <| by
  filter_upwards [test, k] with H test k big b eb r r0 c c0 n ω lim ε e
  have nef : b ∈ nefs H := show b.1 ∈ (convex P).Convex by rw [eb]; exact B.2
  obtain ⟨j, k, j0⟩ := ((k big eb r r0).and (eventually_gt_atTop 0)).exists
  filter_upwards [(Nat.tendsto_div_const_atTop j0.ne').eventually ((k c c0 (n * (2 * j)) lim (ε / (2 * j) ^ L.length) (by positivity)).and (eventually_gt_atTop 0))]
    with N ⟨k, N0⟩ h a Y σ E m F f mod I s narrow z
  have le : N ≤ 2 * j * (N / j) := by nlinarith [Nat.lt_mul_div_succ N j0]
  have eq (N') := points_mul (N := N') (test Y).choose_spec (fun υ m => (div_theory H Y).ge (deg_le (by rw [← eb]; exact b.2) (lines υ m)))
    (z.liesOn.of_le (n * N) (by simp [mul_assoc]))
  have := k (a.of_le nef r0 (N.div_le_self j)) F f mod (a.of_le nef r0 (N.mul_div_le j)) s narrow <| (theory H Y).kills_mono z fun p q => by
    simp only [← mul_smul, Pi.smul_apply, mul_assoc n] at q ⊢
    exact nsmul_le_nsmul_left (not_lt.1 fun l => q.not_ge (nsmul_nonpos l.le _)) (Nat.mul_le_mul_left n le)
  rw [eq, abs_mul, abs_pow, Nat.abs_cast] at this ⊢
  grw [Nat.cast_le.2 le, Nat.cast_mul, mul_pow, mul_assoc, this]
  exact le_of_eq (by push_cast; field)

theorem mem_vanishing_of_approx {ι : Type} [Countable ι] {Ψ : ι → Operator P} (lines : ∀ υ ∈ L, υ ⊔ 0 ∈ Deg B) (mem : ∀ i, Ψ i ∈ dead X B Z L)
    (near : ∀ᶠ H in polars P, ∀ ε > 0, ∃ i, ∀ Y : X.Over, (theory H Y).IsTest ((theory H Y).LiesOn Z) ε (Φ _ euler - Ψ i _ euler)) : Φ ∈ dead X B Z L :=
  Set.mem_ofPred.2 <| by
  filter_upwards [near, eventually_countable_forall.2 fun i => Set.mem_ofPred.1 (mem i)] with H near mem big b eb r r0 c c0 k ω lim ε e
  obtain ⟨K, K0, norm⟩ := exists_points (X := X) (Z := Z) lines eb r0
  obtain ⟨η, pos, le⟩ := exists_pos_mul_lt (half_pos e) (K * c)
  obtain ⟨i, near⟩ := near η pos
  filter_upwards [mem i big eb r r0 c c0 k lim _ (half_pos e)] with N mem h a Y σ E m F f mod I s n z
  have m0 := (size_nonneg ..).trans mod.1
  have : |(theory H Y).op (points N L) (Φ _ euler - Ψ i _ euler) (ob I)| ≤ K * η * size h (ob I).out :=
    (norm a (a.ample (show b.1 ∈ (convex P).Convex from eb ▸ B.2) r0) (near Y)).le (z.liesOn.of_le (D' := Z) (k * N) (by simp [mul_assoc]))
  grw [size_out, s.size_le, mod.1, map_sub, Pi.sub_apply, ← abs_sub_abs_le_abs_sub] at this
  linarith [mem a F f mod s n z, mul_le_mul_of_nonneg_right le.le m0]

end FormsAsCovers.Summit.Hecke
