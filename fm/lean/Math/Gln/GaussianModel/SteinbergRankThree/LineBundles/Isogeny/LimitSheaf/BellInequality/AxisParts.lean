import Gln.GaussianModel.SteinbergRankThree.LineBundles.Isogeny.LimitSheaf.BellInequality.LineSections
noncomputable section
namespace SteinbergRankThree.Isogeny.Limit.Bell
open Function Finset Matrix
open LinearMap (ker funLeft piMap)
open scoped UpperHalfPlane BigOperators
variable {R H V : Type} [Ring R] [HasDim R] [AddCommGroup V] [Module R V] {τ : Bool → ℍ}
  {ι Pt : Type} [Fintype ι] [DecidableEq ι] [Fintype Pt] {P Q : Submodule ℚ ℂ} {x : Bool → ι → ℂ} (e : Bool ↪ ι) (T : Probe)

theorem realDim_onLines_eq_expect [Nonempty Pt] [FinMod R V] {q} {E : (Bool × Bool → Pt) → Submodule R (Pt → V)} (h : ∀ p j, E (update p q j) = E p) :
    realDim (onLines q E) = Fintype.card Pt ^ 3 * 𝔼 p, realDim (E p) := by
  rw [Fintype.expect_eq_sum_div_card, ← card_mul_realDim_onLines h]
  simp
  field_simp

theorem realDim_axis_eq [Module ℂ V] [Nonempty T.Pt] [FinMod R V] (W : Presheaf R V τ ι) (f k) : realDim (W.axis e T x f k) = Fintype.card T.Pt ^ 3 *
    𝔼 p, realDim ((W.Γ f (point e T.grid x {(f, k)}ᶜ p) (Pi.single (e k) 1) (if k = f then T.a f else T.c f)
      (2 * T.b f * T.grid f (p (f, !k)))).map (funLeft R V (T.grid f))) :=
  realDim_onLines_eq_expect (E := fun p => (W.Γ f (point e T.grid x {(f, k)}ᶜ p) _ _ _).map _) (by simp)

variable [Algebra ℂ R] [AddCommGroup H] [Module R H] [Module ℂ H] [IsScalarTower ℂ R H] {N : Numbers ι} {S : Stage R H τ N Q} {i : Fin N.n}

def part (W : S.Piece P i) (x : Bool → ι → ℂ) (f k : Bool) : Submodule R ((Bool × Bool → T.Pt) → N.Idx → H) :=
  onLines (f, k) fun p => seen W f (point e T.grid x {(f, k)}ᶜ p) (Pi.single (e k) 1) (if k = f then T.a f else T.c f)
    (2 * T.b f * T.grid f (p (f, !k))) (T.grid f)

theorem sum_score_part_le [Nonempty T.Pt] [FinMod R H] (W : ∀ i, S.Piece P i) (le : P ≤ Q) (hx : Over P x) (hy : ∀ f j, T.grid f j ∈ P) :
    ∑ i, score (part e T (W i) x) ≤ (S.U (.last _)).value e T x + ∑ f, (realDim ((S.U (.last _)).axis e T x f f) - ∑ i, realDim (part e T (W i) x f f)) := by
  let F (i) := Submodule.pi .univ fun p => (S.U i).fibre (point e T.grid x univ p)
  have hq (s p) : Over Q (point e T.grid x s p) := fun _ _ => le (over_point e hx hy s p _ _)
  have l (i f k) : (S.U i).axis e T x f k ≤ F i := fun w m p _ => by
    obtain ⟨φ, m, h⟩ := mem_onLines.1 m p
    have := Presheaf.mem_fibre _ (T.grid f (p (f, k))) m
    rwa [← point, point_add, show φ _ = _ from congrFun h _, update_eq_self] at this
  refine sum_score_le_add_realDim_sub (F := F) (π := fun i => piMap fun p => (W i).π (point e T.grid x univ p))
    (fun _ _ h => Submodule.pi_mono fun p _ => S.mono_fibre (hq _ p) h) (by simp [F, S.fibre_zero (hq _ _)]) (fun i => ?_) (l _) fun i f k => ?_
  · ext w
    simp only [F, Submodule.mem_pi, ← (W i).ker_π (over_point e hx hy _ _), Set.mem_univ, true_imp_iff]
    exact funext_iff
  refine le_trans ?_ (Submodule.map_mono (le_inf (iInf_mono fun p => Submodule.comap_mono (Submodule.map_mono
    (S.mono _ _ _ _ (hq _ p) i.succ.le_last))) (l i.succ f k)))
  refine le_of_eq_of_le ?_ (map_onLines (E := fun p => ((S.U _).Γ f (point e T.grid x {(f, k)}ᶜ p) _ _ _).map _) (by simp) _).ge
  simp only [part, seen, point_add]

variable {T : ℕ} {y : Bool → Pt → ℂ} {a b c : Bool → ℤ} {u : ℝ}

theorem exists_embed (W : S.Piece P i) (hx : Over P x) (hy : ∀ f j, y f j ∈ P) (h : Exceeds e T u W.slope.M a b c) :
    ∃ μ : Module.End R _, Injective μ ∧ ∀ f k, (part e (base T y) W x f k).map μ ≤ W.axis e ⟨a, b, c, Pt, y⟩ x f k := by
  obtain ⟨m, n, hm⟩ := exists_factor y τ (d := fun f k => (if k = f then a f else c f) - (if k = f then T else 5 * T : ℤ) - W.slope.M f (e k) (e k))
    (fun f k => -lineTwist (W.slope.M f) (W.slope.c f) (x f) (Pi.single (e k) 1)) (fun f => (h f).1) fun f k => by
      obtain rfl | rfl := Bool.eq_or_eq_not k f
      · simpa using (h k).2.1
      · simpa using (h f).2.2.1
  refine ⟨piMap fun p => (m p * W.slope.θ (point e y x univ p)) • (1 : Module.End R (N.Idx → H)), fun v w k => funext fun p =>
    smul_right_injective _ (mul_ne_zero (n p) (W.slope.ne_zero (point e y x univ p))) (congrFun k p), ?_⟩
  rintro f k _ ⟨w, mw, rfl⟩
  refine mem_onLines.2 fun p => ?_
  obtain ⟨_, ⟨σ, mσ, rfl⟩, hσ⟩ := mem_onLines.1 mw p
  obtain ⟨g, mg, hg⟩ := hm f k p
  have := W.mul mg (W.mem (σ := σ) (f := f) (s := Pi.single (e k) 1) (y := Empty.elim) (d := (if k = f then T else 5 * T : ℤ) + W.slope.M f (e k) (e k))
    (c := 2 * T * y f (p (f, !k)) + lineTwist (W.slope.M f) (W.slope.c f) (point e y x {(f, k)}ᶜ p f) (Pi.single (e k) 1))
    (over_point e hx hy {(f, k)}ᶜ p) nofun nofun (by simp) (Sec.const 1) one_ne_zero nofun (by simpa using mσ) nofun)
  refine ⟨_, (congrArg₂ (_ ∈ W.Γ _ _ _ · ·) ?_ ?_).mp this, funext fun j => ?_⟩
  · ring
  · rw [lineTwist_point _ _ _ (W.slope.symm f)]
    push_cast
    ring
  · simp [← congrFun hσ j, hg, point_add, mul_smul]

theorem value_le_score_part_add [FinMod R H] (W : S.Piece P i) (hx : Over P x) (hy : ∀ f j, y f j ∈ P) (h : Exceeds e T u W.slope.M a b c) :
    W.value e ⟨a, b, c, Pt, y⟩ x ≤ score (part e (base T y) W x) +
      ∑ f, (realDim (W.axis e ⟨a, b, c, Pt, y⟩ x f !f) - realDim (part e (base T y) W x f !f)) := by
  obtain ⟨μ, inj, l⟩ := exists_embed e W hx hy h
  refine (bellFunctional_le_add_sum_excess (W.axis e ⟨a, b, c, Pt, y⟩ x) fun f k => (part e (base T y) W x f k).map μ).trans ?_
  simp only [score_map_of_injective inj, excess_of_le (l _ _), excess_of_ge (l _ _), realDim_map_of_injective inj, add_zero, le_rfl]

theorem realDim_axis_le_card_pow_mul [FinMod R H] [Nonempty Pt] (W : S.Piece P i) (hx : Over P x) (hy : ∀ f j, y f j ∈ P) (hu : 0 ≤ u) (h : Exceeds e T u W.slope.M a b c) (f) :
    realDim (W.axis e ⟨a, b, c, Pt, y⟩ x f !f) ≤ Fintype.card Pt ^ 3 * (cap N i f (Pi.single (e !f) 1) (5 * T) + 2 * N.r i + u * N.r i) := by
  rw [realDim_axis_eq]
  refine mul_le_mul_of_nonneg_left (expect_le univ_nonempty fun p _ => ?_) (by positivity)
  have l := (W.flat f (s := Pi.single (e !f) 1) (by simp) (c f) (2 * b f * y f (p (f, f))) (y := Empty.elim) (over_point e hx hy {(f, !f)}ᶜ p) nofun nofun).1
  rw [inf_of_le_left fun _ _ => Subsingleton.elim _ _] at l
  have := FinDim.of_dim_le l
  have r := N.r_nonneg i
  have := N.e_nonneg i f (Pi.single (e !f) 1)
  simp only [Bool.not_ne_self, ite_false, Bool.not_not]
  refine (realDim_map_le _ _).trans (((realDim_le_iff (by positivity)).2 l).trans ?_)
  have k : max (c f : ℝ) 0 ≤ max (5 * T + N.g i f (e !f) (e !f)) 0 + (u + 1) := by
    have := (h f).2.2.2
    push_cast at this
    exact max_le (by linarith [le_max_left (5 * T + N.g i f (e !f) (e !f)) 0, le_of_abs_le (W.near f (e !f) (e !f))]) (by positivity)
  have s : ∑ j, |((Pi.single (e !f) 1 : ι → ℤ) j : ℝ)| = 1 := by simp [Pi.single_apply, apply_ite]
  simp only [s, cap, entry_axis, Fintype.card_eq_zero, Nat.cast_zero, sub_zero]
  push_cast
  linarith [mul_le_mul_of_nonneg_left k r]
