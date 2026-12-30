import Gln.GaussianModel.SteinbergRankThree.Descent.Walls.LoweringClasses.SmallHeightSubsystems
import Gln.GaussianModel.RankTwo.TameSystems.Limit.UniformlyTameTerms

noncomputable section
namespace SteinbergRankThree.Descent.Truth
open GaussianFoundations GaussianFoundations.Galois Maass Maass.Varieties Maass.Varieties.Stable RankTwoForms RankTwoForms.Surf Filter Topology

variable {k : Lin} [Tensor k] [Complete k] {S : Surf k} {u : ℕ → ℕ} {X T B : ℕ → Sys (Fun k)} {w κ : ℕ → ℝ} {σ c η h M : ℝ}

theorem mul_hull_le_height (t : Tendsto w (hyperfilter ℕ) (𝓝 σ)) (s : 0 < σ) (m : 0 ≤ M) (x : ∀ᶠ n in hyperfilter ℕ, S.Fixed (X n) ∧
    w n * Surf.dot (1, 0) (S.cls (X n)) ≤ h * (S.V.family.scale u).unit n) : σ * (S.V.family.scale u).hull X (M ^ 2) ≤ M * h / 2 := by
  set 𝓕 := S.V.family.scale u
  have pos := t.eventually_const_lt s
  let p i n := w n * (S.cls (X n)).1 i / 𝓕.unit n
  have mem : ∀ᶠ n in hyperfilter ℕ, (∀ i, 0 ≤ p i n) ∧ p 0 n + p 1 n ≤ h := by
    filter_upwards [x, pos] with n x z
    refine ⟨fun i => div_nonneg (mul_nonneg z.le ((nef_cls _).fst_nonneg i)) (𝓕.unit_pos n).le, ?_⟩
    rw [← add_div, div_le_iff₀ (𝓕.unit_pos n)]
    simpa [mul_add, add_comm] using x.2
  have l i := 𝓕.tendsto_lim (f := p i) (a := 0) (b := h) (mem.mono fun n m => ⟨m.1 i, by fin_cases i <;> dsimp <;> linarith [m.1 0, m.1 1, m.2]⟩)
  obtain ⟨r, d, -⟩ := Over.rational_of_terms (𝓕 := 𝓕) (X := X) (a := fun i => 𝓕.lim (p i) / σ) (x.mono fun _ x => x.1.isOver) (x.mono fun _ x => x.1) fun i c lt => by
    filter_upwards [((l i).div t s.ne').eventually_le_const lt, x, pos] with n le x z
    rw [← div_le_iff₀ (𝓕.unit_pos n)]
    refine le_trans (le_of_eq ?_) le
    rw [show (𝓕.term n).family.deg (fun _ => X n) i = _ from (x.1.cls_fst i).symm]
    simp only [Pi.div_apply, p]; field_simp
  have sum := le_of_tendsto ((l 0).add (l 1)) (mem.mono fun _ m => m.2)
  have b := hull_pow_le r (sq_nonneg M)
  grw [volume_eq_vol (.cls X), (Nef.cls X).vol_le] at b
  simp only [Fintype.card_fin, Fin.prod_univ_two, degree_cls r, Nat.add_one_sub_one, pow_one] at b
  have : 𝓕.hull X (M ^ 2) ≤ M * (𝓕.deg X 0 + 𝓕.deg X 1) / 2 := le_of_sq_le_sq (by linarith [sq_nonneg (M * (𝓕.deg X 0 - 𝓕.deg X 1))])
    (by have := 𝓕.deg_nonneg X 0; have := 𝓕.deg_nonneg X 1; positivity)
  grw [this, d, d, ← sum]
  field_simp; rfl

theorem hull_le_of_small_height {a} (t : (S.V.family.scale u).IsPad T κ a) (b : (S.V.family.scale u).Over B) (m0 : 0 ≤ M) (h0 : 0 ≤ h)
    (x : ∀ᶠ n in hyperfilter ℕ, HasSmallHeightSubsystem (T n * B n) ((1, 0) : S.SystemClass₂) (c * κ n) η (h * (S.V.family.scale u).unit n)) :
    (S.V.family.scale u).hull B (M ^ 2) ≤ c + M ^ 2 * η + M * h / 2 := by
  obtain ⟨Q, x⟩ := x.choice; obtain ⟨N, x⟩ := x.choice; obtain ⟨A, x⟩ := x.choice; obtain ⟨C, x⟩ := x.choice; obtain ⟨Y, x⟩ := x.choice
  simp only [eventually_and] at x
  obtain ⟨q, z, eq, const, l, y, l', corank, move, size, height⟩ := x
  set 𝓕 := S.V.family.scale u
  have q : 𝓕.Over fun n => sys (Q n) ⊥ := (q.and z).mono fun _ h => Sys.over_const h.1 h.2
  have o : ∀ᶠ n in hyperfilter ℕ, (sys (N n) (A n)).Over S.V.const S.V.field := by
    filter_upwards [eq, (t.box.even.over.mul b).mul q] with n e o using e ▸ o
  have pos := o.mono fun _ o => (Sys.over_sys.1 o).2.2
  have sub := (const.and l).mono fun n h => Sys.isSub_sys h.1 h.2 (A n)
  have lim {Z : ℕ → (Fun k).Sub Unit} {m} (h : ∀ᶠ n in hyperfilter ℕ, exc (C n) (Z n) ≤ m * exc (N n) (A n)) :
      ∃ σ ≥ 0, Tendsto (fun n => exc (C n) (Z n) / exc (N n) (A n)) (hyperfilter ℕ) (𝓝 σ) :=
    have m : ∀ᶠ n in 𝓕.𝒰, exc (C n) (Z n) / exc (N n) (A n) ∈ Set.Icc 0 m := (h.and pos).mono fun n h => ⟨div_nonneg (exc_nonneg ..) h.2.le, (div_le_iff₀ h.2).2 h.1⟩
    ⟨_, (𝓕.lim_mem m).1, 𝓕.tendsto_lim m⟩
  obtain ⟨σ, -, s⟩ := lim (Z := A) (m := 1) (l.mono fun n l => by grw [l, one_mul])
  obtain ⟨τ, t0, s'⟩ := lim size
  have first : 𝓕.hull B (M ^ 2) ≤ σ * 𝓕.hull (fun n => sys (C n) (A n)) (M ^ 2) + c := by
    refine ((covers_mul b q).hull_le (b.mul q) b (sq_nonneg M)).trans (t.hull_le_sub (b.mul q) (sq_nonneg M) ?_ (s.congr' ?_))
    · filter_upwards [eq, sub, l, corank] with n eq sub l corank
      rw [Pi.mul_apply, ← mul_assoc, ← eq]
      exact ⟨sub, by simpa [excess_of_ge₂ l] using corank⟩
    · filter_upwards [eq] with n eq
      rw [Pi.mul_apply, ← mul_assoc, ← eq]; simp
  have fixed : ∀ᶠ n in hyperfilter ℕ, exc (C n) (Y n) / exc (N n) (A n) = 0 ∨ S.Fixed (sys (C n) (Y n)) := by
    filter_upwards [const, y] with n c y
    exact (exc_nonneg (C n) (Y n)).eq_or_lt.imp (fun e => by rw [← e, zero_div]) fun p => fixed_sys.2 ⟨c, y.1, p, Class.inf _ (subsheaf_const c) y⟩
  have second : σ * 𝓕.hull (fun n => sys (C n) (A n)) (M ^ 2) ≤ τ * 𝓕.hull (fun n => sys (C n) (Y n)) (M ^ 2) + M ^ 2 * η := by
    have key {X w σ} (p : Piece 𝓕 X w σ) := (show σ * 𝓕.hullOver .univ X (M ^ 2) = σ * 𝓕.hull X (M ^ 2) by
      obtain rfl | ne := eq_or_ne σ 0
      · simp
      rw [hullOver_univ ((p.alt.and (p.share.eventually_ne ne)).mono fun _ h => h.1.resolve_left h.2) (sq_nonneg M)]) ▸ p.tendsto_curry .univ (sq_nonneg M)
    have p := piece_of_sub (𝓕 := 𝓕) (σ := σ) o sub (by simpa using! s)
    refine le_of_tendsto_of_tendsto (key p) ((key ⟨s', fixed.mono fun _ => .imp_right Fixed.isOver⟩).add_const _) (eventually_curry_iff.2 (.of_forall fun P => ?_))
    filter_upwards [const, pos, move, P.over] with n c pos move (o : (P.sys n).Over S.V.const S.V.field)
    have z := P.unit_pos .univ n
    have r := o.pos
    have l := mul_nonneg (sq_nonneg M) z.le
    have := Sys.mul_le_add_inf c o.source l (A n) (Y n)
    grw [inf_le_right, move, ← Sys.rank_mul_hull (Sys.source_mem_mul (by simpa) o.source) l, ← Sys.rank_mul_hull (Sys.source_mem_mul (by simpa) o.source) l] at this
    simp only [Sys.rank_mul, Sys.rank_sys, mul_comm (P.sys n)] at this ⊢
    field_simp
    exact le_of_mul_le_mul_right (by linarith!) r
  have third : τ * 𝓕.hull (fun n => sys (C n) (Y n)) (M ^ 2) ≤ M * h / 2 := by
    obtain rfl | t0 := t0.eq_or_lt
    · linarith [mul_nonneg m0 h0]
    refine mul_hull_le_height s' t0 m0 ?_
    filter_upwards [fixed, s'.eventually_ne t0.ne', const, y, l', height, pos] with n x ne c y l height pos
    rw [← inf_eq_right.2 l, Chern.kernel c y.1, dot_smul_right] at height
    exact ⟨x.resolve_left ne, by rwa [div_mul_eq_mul_div, div_le_iff₀ pos]⟩
  linarith

end SteinbergRankThree.Descent.Truth
