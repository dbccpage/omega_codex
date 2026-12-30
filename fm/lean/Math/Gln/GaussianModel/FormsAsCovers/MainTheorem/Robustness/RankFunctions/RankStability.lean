import Gln.GaussianModel.FormsAsCovers.MainTheorem.Robustness.RankFunctions.LineRules

noncomputable section

set_option backward.isDefEq.respectTransparency false

namespace FormsAsCovers.Summit.Robustness.Values

open CategoryTheory RamanujanBound RamanujanBound.Axes Filter Topology Transport Set
open Transport.Frame (rowModuleFunctor)
open Grand.Limit (Divisors IsConvex)
open FormsAsCovers.Shear (tw)
open Summit.Near (EvenSiteBaseChange)
open Products.Rough (HasLengths ex dm ex_mono constants sharp isSharp_sharp submoduleKoszulLength hilbert shift IsSlim convex_of convex_add convex_smul)

variable {P : Type} [Divisors P] {d : ℕ} {X : Summit.Model P d} {Y : X.Over} {N K : ℕ} {η : ℝ}

variable {ι : Type} {𝒰 : Ultrafilter ι} {H : ι → (convex P).Convex} {𝕋 : ι → EvenSiteBaseChange Y} {v W g γ h h' α : ∀ i, Deg (H i)}

theorem Under.add : Under 𝒰 v g → Under 𝒰 v γ → Under 𝒰 v (g + γ)
  | ⟨a, x⟩, ⟨b, y⟩ => ⟨a + b, (x.and y).mono fun i k => convex_add k.1 k.2 (by simp only [Pi.add_apply]; module)⟩

theorem Under.smul {x : ℝ} (c : ∀ᶠ i in 𝒰, IsConvex (v i).1) (p : 0 ≤ x) : Under 𝒰 v g → Under 𝒰 v (x • g)
  | ⟨a, k⟩ => ⟨⌈x * a⌉₊, (k.and c).mono fun i k => convex_add (convex_smul k.1 p) (convex_smul k.2 (sub_nonneg.2 (Nat.le_ceil (x * a)))) (by simp only [Pi.smul_apply]; module)⟩

variable (𝒰) in
structure IsEven (v W : ∀ i, Deg (H i)) (N : ℕ) (h h' α : ∀ i, Deg (H i)) (η m : ℝ) (M : Ground H 𝕋) : Prop where
  root : IsRooted 𝒰 v W M
  pos : 0 < η
  ample (i : ι) : IsAmple (Y.all.rich (H i)) (h i)
  le (i : ι) : IsConvex (h' i - h i).1
  under : Under 𝒰 v h'
  dom : ∀ᶠ i in 𝒰, Dom (Y.all.rich (H i)) (h i) (α i)
  rows : ∀ᶠ i in 𝒰, ∀ y ∈ Icc (0 : ℝ) N, ∀ z ∈ Icc (0 : ℝ) N, 1 ≤ y + z → ∀ w ∈ Icc (0 : ℝ) 1, ∀ y' ∈ Icc (0 : ℝ) 1, ∀ z' ∈ Icc (0 : ℝ) 1, ∀ am : IsAmple (Y.all.rich (H i)) (y' • h i + z' • h' i),
    Ranks.koszulHomologyLength₃ am.axes (M i) (y • h i + z • h' i + w • α i) ≤ η ∧ len ((M i).obj (y • h i + z • h' i + w • α i)) ≤ m

variable {M : Ground H 𝕋} {m : ℝ}

theorem IsEven.cone (e : IsEven 𝒰 v W N h h' α η m M) : ∀ᶠ i in 𝒰, ∀ (y z w : ℝ) {a : Deg (H i)}, y • h i + z • h' i + w • α i = a → 0 ≤ z → w ≤ y + z → -w ≤ y + z → IsConvex a.1 :=
  e.dom.mono fun i ⟨(u : IsConvex (h i + α i).1), (v : IsConvex (h i - α i).1)⟩ y z w _ eq p l r => convex_add (convex_smul (e.le i) p)
    (convex_add (convex_smul u (show 0 ≤ (y + z + w) / 2 by linarith)) (convex_smul v (show 0 ≤ (y + z - w) / 2 by linarith)) rfl) (by rw [← eq]; module)

theorem IsEven.doms (e : IsEven 𝒰 v W N h h' α η m M) : ∀ᶠ i in 𝒰, ∀ (y' z' y z w : ℝ) {a b : Deg (H i)}, y' • h i + z' • h' i = b → y • h i + z • h' i + w • α i = a →
    |z| ≤ z' → |y + z| + |w| ≤ y' + z' → Dom (X.self.all.rich (H i)) b a := e.cone.mono fun i c y' z' y z w a b p q l r => by
  have := le_abs_self z; have := neg_le_abs z; have := le_abs_self w; have := neg_le_abs w; have := le_abs_self (y + z); have := neg_le_abs (y + z)
  exact ⟨c (y' + y) (z' + z) w (a := b + a) (by rw [← p, ← q]; module) (by linarith) (by linarith) (by linarith), c (y' - y) (z' - z) (-w) (a := b - a) (by rw [← p, ← q]; module) (by linarith) (by linarith) (by linarith)⟩

variable [∀ i, Fact (X.IsBig (H i))] [NeZero d]

theorem IsEven.exists_scene (e : IsEven 𝒰 v W N h h' α η m M) (k L : ℕ) {R : ℝ} (long : R + (k + (d + 2) + L + margin d : ℕ) ≤ N) (T : Finset ℝ) : ∃ S : Scene 𝒰 H 𝕋 k L W M (2 * η) m,
    ∀ x ∈ T, ∀ y ∈ T, ∀ z ∈ T, ∀ w ∈ T, x ∈ Icc 0 1 ∧ y ∈ Icc 0 R ∧ z ∈ Icc 0 R ∧ w ∈ Icc 0 1 → ∀ {g γ}, (1 - x) • h + x • h' = g → y • h + z • h' + w • α = γ → S.Has g γ := by
  classical
  let J := {j : T × T × T × T // j.1.1 ∈ Icc 0 1 ∧ j.2.1.1 ∈ Icc 0 R ∧ j.2.2.1.1 ∈ Icc 0 R ∧ j.2.2.2.1 ∈ Icc 0 1}
  have cv : ∀ᶠ i in 𝒰, IsConvex (v i).1 := e.root.choose_spec.mono fun _ k => k.1.nef
  have u : Under 𝒰 v h := e.under.imp fun _ k => k.mono fun i k => convex_add k (e.le i) (by module)
  have a : Under 𝒰 v α := u.imp fun _ k => (k.and e.dom).mono fun i k => convex_add k.1 (show IsConvex (h i - α i).1 from k.2.2) (by module)
  obtain ⟨ω, E, Z, all⟩ := e.root.exists_lined (J := J) (γ := fun j => j.1.2.1.1 • h + j.1.2.2.1.1 • h' + j.1.2.2.2.1 • α) (g := fun j => (1 - j.1.1.1) • h + j.1.1.1 • h') (m := m) k L le_rfl e.pos
    (fun ⟨_, x, y, z, w⟩ => ⟨((u.smul cv y.1).add (e.under.smul cv z.1)).add (a.smul cv w.1), (u.smul cv (sub_nonneg.2 x.2)).add (e.under.smul cv x.1)⟩) <| by
      filter_upwards [e.rows, e.cone] with i rows c
      rintro ⟨⟨⟨x, _⟩, ⟨y, _⟩, ⟨z, _⟩, w, _⟩, ⟨x0 : 0 ≤ x, x1 : x ≤ 1⟩, ⟨y0 : 0 ≤ y, y1 : y ≤ R⟩, ⟨z0 : 0 ≤ z, z1 : z ≤ R⟩, w0 : 0 ≤ w, w1 : w ≤ 1⟩
      change IsLine _ η ((1 - x) • h i + x • h' i) (y • h i + z • h' i + w • α i) m (M i)
      have am : IsAmple (Y.all.rich (H i)) ((1 - x) • h i + x • h' i) := by convert (e.ample i).add (show x • (h' i - h i) ∈ _ from convex_smul (e.le i) x0) using 1; module
      refine ⟨am, c (y + 1 - x) (z + x) w (by module) (by positivity) (by linarith only [y0, z0, w1]) (by linarith only [y0, z0, w0]), fun n mem => ?_⟩
      have n1 : (1 : ℝ) ≤ n := Nat.one_le_cast.2 mem.1
      have n2 : (n : ℝ) ≤ _ := Nat.cast_le.2 mem.2
      have p := mul_nonneg n.cast_nonneg x0; have q := mul_le_of_le_one_right n.cast_nonneg x1
      rw [show n • ((1 - x) • h i + x • h' i) + (y • h i + z • h' i + w • α i) = (y + n - n * x) • h i + (z + n * x) • h' i + w • α i by module]
      exact rows _ ⟨by linarith only [y0, q], by linarith only [y1, p, n2, long]⟩ _ ⟨by positivity, by linarith only [z1, q, n2, long]⟩ (by linarith only [y0, z0, n1]) w ⟨w0, w1⟩
        _ ⟨sub_nonneg.2 x1, sub_le_self _ x0⟩ _ ⟨x0, x1⟩ am
  exact ⟨⟨ω, E, Z, all.mono fun _ => And.left, mul_pos two_pos e.pos⟩, by
    rintro x a y b z c w d mem _ _ rfl rfl; exact all.mono fun _ k => k.2 ⟨(⟨x, a⟩, ⟨y, b⟩, ⟨z, c⟩, ⟨w, d⟩), mem⟩⟩

theorem twist_zero {G B S : Type} [AddCommGroup G] [DecidableEq G] [Ring B] [SetLike S B] [AddSubgroupClass S B] {𝒜 : G → S} [GradedRing 𝒜] {C : Type*} [Category C] [Preadditive C]
    (M : GrMod 𝒜 C) : M.twist 0 = M := by
  have key (ψ : G → G) (e : ψ = id) p q r : (⟨(M.obj <| ψ ·), fun x y => M.act (ψ x) (ψ y), p, q, r⟩ : GrMod 𝒜 C) = M := by subst e; rfl
  exact key (· + 0) (funext add_zero) ..

variable (𝒰) in
def AreFinal (N : ℕ) (W : ∀ i, Deg (H i)) (σ : (∀ i, Deg (H i)) → (∀ i, Test (H i)) → Ground H 𝕋 → ℝ) : Prop :=
  ∃ n ≤ N, ∃ k ≤ N, ∀ g t (norm : Normed X 𝒰 N W t g 1), IsFinal (𝕋 := 𝕋) (g := g) 𝒰 n k norm.ample (fun i => {(W i).1}) t (σ g t)

variable (𝒰) in
structure Agree (N : ℕ) (W : ∀ i, Deg (H i)) (σ : (∀ i, Deg (H i)) → (∀ i, Test (H i)) → Ground H 𝕋 → ℝ) : Prop where
  rank ⦃h t⦄ (am : ∀ i, IsAmple (Y.all.rich (H i)) (h i)) (κ : ∀ i, Ranks.Kind (Y.all.deg (H i))) : Normed X 𝒰 N W t h 1 → Ranks.IsRank 𝒰 (L := fun i => stage (𝕋 i) (am i) (κ i)) N (σ h t)
  rays ⦃v h h' α t η m M⦄ : IsEven 𝒰 v W N h h' α η m M → (∀ g, (∀ i, IsConvex (g i - h i).1) → Normed X 𝒰 N W t g 1) → letI M' i := (M i).twist ((8⁻¹ : ℝ) • h' i + α i)
    |σ h t M' - σ h' t M'| ≤ N * η
  twist ⦃v h α t η m M⦄ ⦃ξ : ℝ⦄ : IsEven 𝒰 v W N h h α η m M → Normed X 𝒰 N W t h 1 → ξ ∈ Icc 0 1 → (∀ᶠ i in 𝒰, Dom (Y.all.rich (H i)) (ξ • h i) (α i)) →
    |σ h t (fun i => (M i).twist (α i)) - σ h t M| ≤ N * (η + ξ * m)
  rankAgreementCondition ⦃v h t t' η m M ε⦄ : IsEven 𝒰 v W N h h 0 η m M → Normed X 𝒰 N W t h 1 → Normed X 𝒰 N W t' h 1 → Deep X 𝒰 (t - t') (fun i => {(W i).1}) h ε → ε ∈ Icc 0 1 →
    |σ h t M - σ h t' M| ≤ N * (η + ε * m)
  edge ⦃v h t η m M D Δ⦄ : IsRooted 𝒰 v W M → Under 𝒰 v h → Normed X 𝒰 N W t h 1 → Deep X 𝒰 t D h Δ → Δ ∈ Icc 0 1 → 0 < η → (∀ᶠ i in 𝒰, (W i).1 ∈ D i ∧ AreSmall Y (D i) ((N : ℝ)⁻¹ • h i) ∧
    (∀ W : Deg (H i), W.1 ∈ D i → ∀ a b, (M i).act a b (Y.all.of W 1) = 0) ∧ IsLine N η (h i) 0 m (M i)) → |σ h t M| ≤ N * (η + Δ * m)
  final : AreFinal 𝒰 N W σ

set_option maxHeartbeats 1600000 in
theorem eventually_agree (d : ℕ) [NeZero d] : ∀ᶠ N : ℕ in atTop, ∀ {P ι : Type} [Divisors P] {X : Summit.Model P d} {Y : X.Over} (𝒰 : Ultrafilter ι) {H : ι → (convex P).Convex} (𝕋 : ι → EvenSiteBaseChange Y)
    [∀ i, Fact (X.IsBig (H i))] (W : ∀ i, Deg (H i)), ∃ σ, Agree 𝒰 (𝕋 := 𝕋) N W σ := by
  classical
  obtain ⟨k, rules⟩ := exists_rules d
  obtain ⟨R, hR⟩ : ∃ R : ℝ, R = (k + (2 * d + 4) : ℕ) := ⟨_, rfl⟩
  have R1 : 1 ≤ R := hR ▸ Nat.one_le_cast.2 (by omega)
  obtain ⟨x, inv⟩ : ∃ x, R * x = 8⁻¹ := ⟨_, mul_div_cancel₀ _ (by positivity)⟩
  have x01 : x ∈ Icc 0 1 := ⟨by nlinarith, by nlinarith⟩
  obtain ⟨C, C0, rules⟩ := rules (32 * R * R) (by positivity)
  obtain ⟨n, final, n0⟩ := ((exists_final d k).and (eventually_gt_atTop 0)).exists
  obtain ⟨L, rules, formula, edge, L0⟩ := (rules.and ((eventually_formula d n k).and ((eventually_edge d n k).and (eventually_gt_atTop 0)))).exists
  have large (x : ℝ) := tendsto_natCast_atTop_atTop.eventually_ge_atTop x
  obtain ⟨T, t0, t1, t8, tx, tj⟩ : ∃ T : Finset ℝ, 0 ∈ T ∧ 1 ∈ T ∧ 8⁻¹ ∈ T ∧ x ∈ T ∧ ∀ j ≤ C, (j / C : ℝ) ∈ T ∧ (j / C : ℝ) * R ∈ T :=
    ⟨{0, 1, 8⁻¹, x} ∪ (Finset.Iic C).biUnion fun j => {(j / C : ℝ), j / C * R}, by simp, by simp, by simp, by simp, fun j l =>
      ⟨Finset.mem_union_right _ (Finset.mem_biUnion.2 ⟨j, by simpa⟩), Finset.mem_union_right _ (Finset.mem_biUnion.2 ⟨j, by simpa⟩)⟩⟩
  have unit {j} (l : j ≤ C) : (j / C : ℝ) ∈ Icc 0 1 := ⟨by positivity, div_le_one_of_le₀ (Nat.cast_le.2 l) C.cast_nonneg⟩
  have part {j} (l : j ≤ C) : (j / C : ℝ) * R ∈ Icc 0 R := ⟨by positivity, mul_le_of_le_one_left (by positivity) (unit l).2⟩
  have r0 : 0 ∈ Icc 0 R := ⟨le_rfl, by positivity⟩; have r8 : 8⁻¹ ∈ Icc 0 R := ⟨by simp, by linarith⟩
  filter_upwards [eventually_ge_atTop (last d n + (3 * n ^ 2 + 4 * reward d n) + 1 + (d + 1) + k), large (R + (k + (d + 2) + L + margin d : ℕ)), large n, large (12 * L), large L,
    eventually_ge_atTop (k + (d + 2) + L + margin d)] with N l₀ l₁ l₂ l₃ l₄ l₅ P ι _ X Y 𝒰 H 𝕋 big W
  choose! σ spec using fun g t (norm : Normed X 𝒰 N W t g 1) => final (𝕋 := 𝕋) norm.ample (norm.le (inv_pos.2 (Nat.cast_pos.2 n0)) (by rwa [inv_inv])) norm.deep
  have weak {t g a} (norm : Normed X 𝒰 N W t g a) : Normed X 𝒰 L W t g a := ⟨norm.1, norm.le (inv_pos.2 (Nat.cast_pos.2 L0)) (by rwa [inv_inv]), norm.3⟩
  have read {M η m t g γ} {S : Scene 𝒰 H 𝕋 k L W M η m} (norm : Normed X 𝒰 N W t g 1) (has : S.Has g γ) : ∀ᶠ i in 𝒰, |σ g t (fun i => (M i).twist (γ i)) - S.test t γ g γ i| ≤ L * η :=
    formula (spec g t norm) S.pos (weak norm).small (S.kills.and has)
  have zero (M : Ground H 𝕋) : (fun i => (M i).twist ((0 : ∀ i, Deg (H i)) i)) = M := funext fun _ => twist_zero _
  have nonneg {M η m g γ} {S : Scene 𝒰 H 𝕋 k L W M η m} (has : S.Has g γ) : 0 ≤ m := (len_nonneg _).trans ((Eventually.exists has).choose_spec.len 1 ⟨le_rfl, by omega⟩ _ rfl)
  refine ⟨σ, fun h t am κ norm => (spec h t norm).isRank am κ l₀, fun v h h' α t η m M e norm => ?_, fun v h α t η m M ξ e norm mem dom => ?_, fun v h t t' η m M ε e norm norm' diff mem => ?_,
    fun v h t η m M D Δ root under norm deep mem pos all => ?_, n, Nat.cast_le.1 l₂, k, le_of_add_le_right l₀, spec⟩
  · obtain ⟨S, has⟩ := e.exists_scene k L l₁ T
    have n₁ := norm h fun i => by simpa using convex_nsmul (e.le i) 0
    have n₂ := norm ((1 - x) • h + x • h') fun i => convex_of (convex_smul (e.le i) x01.1) (by simp only [Pi.add_apply, Pi.smul_apply]; module)
    have n₃ := norm h' e.le
    have tR : R ∈ T := by simpa [C0.ne'] using (tj C le_rfl).2
    have ab : |(8⁻¹ : ℝ)| = 8⁻¹ ∧ |R| = R ∧ |8⁻¹ + R| = 8⁻¹ + R ∧ |R + 8⁻¹| = R + 8⁻¹ ∧ |8⁻¹ - R| = R - 8⁻¹ :=
      ⟨by simp, abs_of_pos (by positivity), abs_of_pos (by positivity), abs_of_pos (by positivity), (abs_of_nonpos (by linarith only [R1])).trans (neg_sub ..)⟩
    have sq : R ≤ R * R := le_mul_of_one_le_left r0.2 R1
    have step i : (32 * R * R - 4 * R) • h i + (4 * R) • h' i = (32 * R * R) • ((1 - x) • h i + x • h' i) := by match_scalars <;> grind only
    have centre i : (8⁻¹ : ℝ) • h' i + (k + (2 * d + 4)) • h i = (8⁻¹ : ℝ) • h i + (k + (2 * d + 4)) • ((1 - x) • h i + x • h' i) := by
      simp only [← Nat.cast_smul_eq_nsmul ℝ, ← hR, ← inv]; module
    have a := (rules S).narrow (u := (8⁻¹ : ℝ) • h' + α) (γ' := (8⁻¹ : ℝ) • h' + α) (γ := (8⁻¹ : ℝ) • h + α) (weak n₁) (has x tx _ t8 0 t0 1 t1 ⟨x01, r8, r0, by simp⟩ rfl (by module)) <|
      e.doms.mono fun i dom => by
        simp only [Pi.add_apply, Pi.smul_apply, sub_self]
        exact ⟨convex_of (convex_smul (e.le i) x01.1) (by module), by rw [add_right_comm, centre, add_right_comm],
          dom _ _ 8⁻¹ 0 1 (step i) (by module) (by simp; positivity) (by simp; linarith only [sq, R1]), .zero (convex_smul (e.ample i).nef (by positivity))⟩
    have b := (rules S).move (u := (8⁻¹ : ℝ) • h' + α) (γ := (8⁻¹ : ℝ) • h + α) (x := R • h') (weak n₂) (fun j l => has x tx _ t8 _ (tj j l).2 1 t1 ⟨x01, r8, part l, by simp⟩ rfl (by module)) <|
      e.doms.mono fun i dom => by
        simp only [Pi.add_apply, Pi.smul_apply, List.forall_mem_cons]
        refine ⟨dom _ _ 0 8⁻¹ 1 (step i) (by module) ?_ ?_, dom _ _ 8⁻¹ 0 1 (step i) (by module) ?_ ?_, dom _ _ 8⁻¹ R 1 (step i) (by module) ?_ ?_, nofun⟩ <;>
          simp only [ab, zero_add, add_zero, abs_one, abs_zero] <;> linarith only [sq, R1]
    have c := (rules S).narrow (u := (8⁻¹ : ℝ) • h' + α) (g := h') (γ' := (8⁻¹ : ℝ) • h + α + R • h') (γ := (8⁻¹ : ℝ) • h' + α + R • h) (weak n₂)
      (has 1 t1 R tR _ t8 1 t1 ⟨by simp, ⟨r0.2, le_rfl⟩, r8, by simp⟩ (by module) (by module)) <| e.doms.mono fun i dom => by
        simp only [Pi.add_apply, Pi.smul_apply]
        refine ⟨convex_of (convex_smul (e.le i) (sub_nonneg.2 x01.2)) (by module), by simp only [← Nat.cast_smul_eq_nsmul ℝ, ← hR, ← inv]; module,
          dom 0 (32 * R * R) R 8⁻¹ 1 (by module) (by module) ?_ ?_, dom _ _ (-8⁻¹) (8⁻¹ - R) 0 (step i) (by module) ?_ ?_⟩ <;>
          simp only [ab, abs_one, abs_zero, show -8⁻¹ + (8⁻¹ - R) = -R by ring, abs_neg] <;> linarith only [sq, R1]
    have f := (rules S).move (u := (8⁻¹ : ℝ) • h' + α) (γ := (8⁻¹ : ℝ) • h' + α) (x := R • h) (weak n₃)
      (fun j l => has 1 t1 _ (tj j l).2 _ t8 1 t1 ⟨by simp, part l, r8, by simp⟩ (by module) (by module)) <| e.doms.mono fun i dom => by
        simp only [Pi.add_apply, Pi.smul_apply, List.forall_mem_cons]
        refine ⟨dom 0 (32 * R * R) 0 8⁻¹ 1 (by module) (by module) ?_ ?_, dom 0 (32 * R * R) 0 8⁻¹ 1 (by module) (by module) ?_ ?_, dom 0 (32 * R * R) R 8⁻¹ 1 (by module) (by module) ?_ ?_, nofun⟩ <;>
          simp only [ab, zero_add, abs_one] <;> linarith only [sq, R1]
    obtain ⟨i, a, b, c, f, p, q⟩ := (a.and (b.and (c.and (f.and ((read (γ := (8⁻¹ : ℝ) • h' + α) n₁ (has 0 t0 0 t0 _ t8 1 t1 ⟨by simp, r0, r8, by simp⟩ (by module) (by module))).and
      (read (γ := (8⁻¹ : ℝ) • h' + α) n₃ (has 1 t1 0 t0 _ t8 1 t1 ⟨by simp, r0, r8, by simp⟩ (by module) (by module)))))))).exists
    simp only [Pi.add_apply, Pi.smul_apply] at p q
    rw [abs_le] at a b c f p q ⊢
    constructor <;> linarith only [a, b, c, f, p, q, mul_le_mul_of_nonneg_right l₃ e.pos.le]
  · obtain ⟨S, has⟩ := e.exists_scene k L l₁ T
    have first : S.Has h 0 := has 0 t0 0 t0 0 t0 0 t0 ⟨by simp, r0, r0, by simp⟩ (by module) (by module)
    have a := (rules S).move (u := α) (γ := 0) (x := α) (weak norm) (fun j l => has 0 t0 0 t0 0 t0 _ (tj j l).1 ⟨by simp, r0, r0, unit l⟩ (by module) (by module)) <| dom.mono fun i dom => by
      replace dom : Dom (X.self.all.rich (H i)) ((32 * R * R) • h i) (α i) := dom.of_le (e.ample i).nef (by nlinarith only [mem.2, R1])
      simpa [dom] using Dom.zero ((norm.ample i).smul (show 0 < 32 * R * R by positivity)).nef
    obtain ⟨i, a, ⟨-, b⟩, p, q⟩ := (a.and (((rules S).size (weak norm) (by simp) first).and ((read norm first).and
      (read (γ := α) norm (has 0 t0 0 t0 0 t0 1 t1 ⟨by simp, r0, r0, by simp⟩ (by module) (by module))))) |>.and dom |>.mono fun _ k => And.intro k.1.1 (And.intro (And.intro trivial (k.1.2.1.2 ξ mem k.2)) k.1.2.2)).exists
    rw [zero] at p; rw [zero_add] at a
    have := e.pos; have := nonneg first; have := mem.1
    grw [← l₃]
    rw [abs_le] at a b p q ⊢
    constructor <;> linarith only [a, b, p, q, mul_le_of_le_one_left (show 0 ≤ L * η by positivity) mem.2, show 0 ≤ L * η by positivity, show 0 ≤ L * (ξ * m) by positivity]
  · obtain ⟨S, has⟩ := e.exists_scene k L l₁ T
    have first : S.Has h 0 := has 0 t0 0 t0 0 t0 0 t0 ⟨by simp, r0, r0, by simp⟩ (by module) (by module)
    obtain ⟨i, ⟨a, -⟩, p, q⟩ := (((rules S).size (weak ⟨norm.1, norm.2, diff⟩) mem first).and ((read norm first).and (read norm' first))).exists
    change |S.test t 0 h 0 i - S.test t' 0 h 0 i| ≤ _ at a
    rw [zero] at p q
    have := e.pos; have := nonneg first; have := mem.1
    grw [← l₃]
    rw [abs_le] at a p q ⊢
    constructor <;> linarith only [a, p, q, show 0 ≤ L * η by positivity, show 0 ≤ L * (ε * m) by positivity]
  obtain ⟨ω, E, Z, line⟩ := root.exists_lined (J := Unit) (γ := fun _ => 0) (g := fun _ => h) (m := m) k L l₅ pos
    (fun _ => ⟨⟨0, .of_forall fun i => by simpa using convex_nsmul (norm.ample i).nef 0⟩, under⟩) (all.mono fun _ k _ => k.2.2.2)
  have le := edge (γ := 0) (M := M) (spec h t norm) deep mem (mul_pos two_pos pos) ((all.and line).mono fun i ⟨⟨x, y, z, _⟩, l⟩ =>
    ⟨singleton_subset_iff.2 x, small_of_le y (norm.ample i).nef (inv_anti₀ (Nat.cast_pos.2 L0) l₄), z, l.2 ()⟩)
  have : 0 ≤ m := (len_nonneg _).trans ((line.exists.choose_spec.2 ()).len 1 ⟨le_rfl, by omega⟩ _ rfl); have := mem.1
  rw [zero] at le
  grw [le, ← l₃]; linarith only [show 0 ≤ L * η by positivity, show 0 ≤ L * (Δ * m) by positivity]

end FormsAsCovers.Summit.Robustness.Values
