import Gln.GaussianModel.FormsAsCovers.MainTheorem.PiecesTheorem.TestFunctionals.CommonLimit

set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSectionVars false
noncomputable section
namespace FormsAsCovers.Summit.Generic
open CategoryTheory Limits RamanujanBound RamanujanBound.Axes FormsAsCovers.Language Transport Filter Topology Finset GenericFibreTheory.Rational Robustness.Ranks
open Language.Thick (coh)
open scoped NNReal
variable {ι : Type} {r N : ℕ} [NeZero r] {η ε : ℝ}

theorem exists_retract {𝒰 : Ultrafilter ι} {p : ι → Prop} (h : ∀ᶠ i in 𝒰, p i) : ∃ j : ι → ι, (∀ i, p (j i)) ∧ ∀ᶠ i in 𝒰, j i = i := by
  obtain ⟨o, k⟩ := h.exists
  classical exact ⟨fun i => if p i then i else o, by grind, h.mono (by grind)⟩

theorem abs_rank_sub {𝒰 : Ultrafilter ι} {L : ι → Stage r} {t σ} {M : ∀ i, (L i).Mod} {Q : ∀ i, (L i).Cx} (e : Extends 𝒰 N t σ) (deep : IsDeep 𝒰 Q)
    (near : ∀ᶠ i in 𝒰, IsNear (L i).κ (L i).h N (M i) (Q i) η) (pos : 0 < ε) : ∀ᶠ i in 𝒰, |σ M - t i (Q i)| ≤ 3 * N ^ 2 * η + ε := by
  choose Z u v k using fun i => show ∃ (Z : (L i).Mod) (u : Z ⟶ M i) (v : Z ⟶ coh 0 (Q i)), IsNear (L i).κ (L i).h N (M i) (Q i) η → ∀ n ∈ Icc 1 N,
      letI a := n • (L i).h; ((L i).κ.Inverts Z a ∧ (L i).κ.Inverts (M i) a ∧ (L i).κ.Inverts (coh 0 (Q i)) a) ∧ isoError (u.app a) ≤ η ∧ isoError (v.app a) ≤ η from
    (em (IsNear (L i).κ (L i).h N (M i) (Q i) η)).elim (fun ⟨_, ⟨Z, u, v, k⟩, _⟩ => ⟨Z, u, v, fun _ => k⟩) fun no => ⟨M i, 0, 0, (no ·|>.elim)⟩
  have fit := (deep.isFit N).1
  obtain ⟨m, bound⟩ := id fit
  have both : ∀ᶠ i in 𝒰, ∀ n ∈ Icc 1 N, ∀ V ∈ [Z i, M i], len (V.obj (n • (L i).h)) ≤ m + 2 * η ∧ (L i).κ.Inverts V (n • (L i).h) := (near.and bound).mono fun i h n o => by
    obtain ⟨inv, x, y⟩ := k i h.1 n o
    have := (isoError_nonneg _).trans x; have := (h.2 n o).1; have := rank_le_src ((u i).app (n • (L i).h)); have := rank_le_tgt ((v i).app (n • (L i).h))
    rw [isoError_eq] at x y
    exact List.forall_mem_cons.2 ⟨⟨by linarith, inv.1⟩, List.forall_mem_singleton.2 ⟨by linarith, inv.2.1⟩⟩
  have fZ : IsFit 𝒰 N Z := ⟨_, both.mono fun _ h n o => h n o _ (.head _)⟩
  have sum {f : ℕ → ℝ} (l : ∀ n ∈ Icc 1 N, f n ≤ η) : ∑ n ∈ Icc 1 N, f n ≤ N * η := by simpa using sum_le_sum l
  have x := e.near u fZ ⟨_, both.mono fun _ h n o => h n o _ (.tail _ (.head _))⟩ (near.mono fun i h => sum (k i h · · |>.2.1))
  have y := e.near v fZ fit (near.mono fun i h => sum (k i h · · |>.2.2))
  filter_upwards [e.rows deep pos, near] with i z h
  grw [sum h.irreg] at z
  rw [abs_le] at x y z ⊢; constructor <;> linarith [x.1, x.2, y.1, y.2, z.1, z.2]

variable (r) in
theorem exists_reach : ∃ N : ℕ, (∃ (a b K : ℕ) (C : ℝ), 1 ≤ C ∧ K ≤ N ∧ 80 * C ≤ N ∧ ∀ l : Stage r, ∃ σ : Stability l.Cx, IsWindow l.A l.h a b K C σ) ∧ ∀ {ι : Type} (𝒰 : Ultrafilter ι)
    {L : ι → Stage r} {t : ∀ i, (L i).Cx → ℝ}, (∀ᶠ i in 𝒰, (L i).κ.Small (L i).A ((N : ℝ)⁻¹ • (L i).h)) → IsDeepTest 𝒰 t → ∃ σ, Extends 𝒰 N t σ :=
  let ⟨b, K, C, one, w⟩ := exists_windows r r.lt_succ_self
  ((exists_rank r).and ((eventually_ge_atTop K).and (tendsto_natCast_atTop_atTop.eventually_ge_atTop (80 * C)))).exists.imp fun _ h => ⟨⟨_, b, K, C, one, h.2.1, h.2.2, w⟩, h.1⟩

irreducible_def reach (r : ℕ) [NeZero r] : ℕ := (exists_reach r).choose

variable {G B S : Type} [AddCommGroup G] [DecidableEq G] [Module ℝ G] [Ring B] [SetLike S B] [AddSubgroupClass S B] {𝒜 : G → S} [GradedRing 𝒜] {𝔸 : Axes 𝒜 r} {A : Rich 𝔸}

variable (ι A) in
structure Scale where
  𝒰 : Ultrafilter ι
  h : ι → G
  κ : ι → Kind 𝒜
  t : Test 𝔸
  moves : Rate.Moves 𝒜 .univ
  ample (i : ι) : IsAmple A (h i)
  small (i : ι) : (κ i).Small A ((reach r : ℝ)⁻¹ • h i)
  natural (i : ι) : IsNatural A (κ i) (h i) t
  norm {ω : ι → ℝ → ℝ} {ε : ℝ} : IsModulus 𝒰 ω → 0 < ε → ∀ᶠ i in 𝒰, ∀ {R : Type} [Ring R] [Algebra ℚ R] [BigLength R] {E : 𝔸.Mod R} {c : ℝ≥0}, (κ i).Has (h i) E →
    (∀ θ ∈ Set.Icc 0 1, c * (κ i).gauge (h i) θ E ≤ ω i θ) → c * |t E| ≤ c * size (h i) E + ε

namespace Scale
variable (D : Scale ι A) {ω : ι → ℝ → ℝ}

abbrev stage (R : Type) [Ring R] [Algebra ℚ R] [BigLength R] (i : ι) : Stage r := ⟨⟨A, ⟨R⟩⟩, D.moves, D.h i, D.ample i, D.κ i⟩

section
variable (R : ι → Type) [∀ i, Ring (R i)] [∀ i, Algebra ℚ (R i)] [∀ i, BigLength (R i)] (s : ℤˣ)

theorem exists_bracket : ∃ σ, Extends (L := fun i => D.stage (R i) i) D.𝒰 (reach r) (fun _ E => (s : ℤ) * D.t E) σ := by
  have k := @(exists_reach r).choose_spec.2
  rw [← reach_def] at k
  refine k _ (.of_forall D.small) ⟨.of_forall fun i _ _ _ e x y z => by simp only [(D.natural i).add e x y z, mul_add], fun Q q ε p => ?_⟩
  filter_upwards [D.norm q.modulus p, q.has] with i l has
  obtain rfl | rfl := Int.units_eq_one_or s <;> simpa using l (c := 1) has fun _ _ => (one_mul _).le

variable {R} in
def bracket : (∀ i, GrMod 𝒜 (Spaces (R i))) → ℝ := (D.exists_bracket R s).choose

theorem extends_bracket : Extends (L := fun i => D.stage (R i) i) D.𝒰 (reach r) (fun _ E => (s : ℤ) * D.t E) (D.bracket s) := (D.exists_bracket R s).choose_spec

end

set_option maxHeartbeats 800000 in
theorem unique (m : IsModulus D.𝒰 ω) (pos : 0 < ε) : ∀ᶠ i in D.𝒰, ∀ (R : Type) [Ring R] [Algebra ℚ R] [BigLength R] (V) (E : Bool → 𝔸.Mod R),
    (∀ k, IsNear (D.κ i) (D.h i) (reach r) V (E k) η ∧ (D.κ i).Under (D.h i) (ω i) (E k)) → |D.t (E true) - D.t (E false)| ≤ 6 * reach r ^ 2 * η + ε := by
  by_contra bad
  rw [← Ultrafilter.eventually_not] at bad
  simp only [not_forall, exists_prop] at bad
  obtain ⟨j, spec, same⟩ := exists_retract bad
  choose R _ _ _ V E k no using spec
  replace k := same.mono fun i e => Eq.subst (motive := fun j => ∀ k, IsNear (D.κ j) (D.h j) (reach r) (V i) (E i k) η ∧ (D.κ j).Under (D.h j) (ω j) (E i k)) e (k i)
  obtain ⟨i, l⟩ := (eventually_all.2 fun x => abs_rank_sub (L := fun i => D.stage (R i) i) (M := V) (Q := (E · x)) (η := η) (D.extends_bracket R 1)
    (m.deep (L := fun i => D.stage (R i) i) (k.mono fun _ k => ⟨(k x).1.has, (k x).2⟩))
    (k.mono fun _ k => (k x).1) (half_pos pos)).exists
  simp only [Units.val_one, Int.cast_one, one_mul, abs_le] at l
  exact no i (abs_le.2 ⟨by linarith [(l true).2, (l false).1], by linarith [(l true).1, (l false).2]⟩)

variable (r) in
irreducible_def slack : ℝ := 18 * reach r ^ 2 * (1 + 4 * cost r (reach r) * reach r ^ 2) + 4 * reach r ^ 2

set_option maxHeartbeats 800000 in
theorem agree [HasStandard 𝔸] (m : IsModulus D.𝒰 ω) (pos : 0 < ε) (η0 : 0 ≤ η) : ∀ᶠ i in D.𝒰, ∀ {I : Type} {U : Ultrafilter I} {R : Bool → I → Type} [∀ k q, Ring (R k q)]
    [∀ k q, Algebra ℚ (R k q)] [∀ k q, BigLength (R k q)] {c} {M : ∀ k q, GrMod 𝒜 (Spaces (R k q))} {Q : ∀ k q, 𝔸.Mod (R k q)} {e : Bool → I → ℝ} {V},
    Alike (window (D.κ i) (D.h i) (reach r)) U c V → (∀ k, AreBounded U (c k) (M k)) → (∀ q, IsOnto (V false q) (D.κ i) (D.h i) (reach r)) →
    (∀ k q, Casts (V k q) ((Frame.rowModuleFunctor _ 𝒜).obj (M k q)) (D.κ i) (D.h i) (reach r) (e k q)) →
    (∀ k q, IsNear (D.κ i) (D.h i) (reach r) (M k q) (Q k q) (e k q) ∧ c k q * e k q ≤ η) → (∀ k, AreUnder (D.κ i) (D.h i) (c k) (Q k) (ω i)) →
    Tendsto (ω i) (𝓝[>] 0) (𝓝 0) → ∀ᶠ q in U, |c true q * D.t (Q true q) - c false q * D.t (Q false q)| ≤ slack r * η + ε := by
  obtain ⟨a, b, K, C, one, le, big, win⟩ := (exists_reach r).choose_spec.1
  rw [← reach_def] at le big
  have := cost_twist_constant_pos r (reach r)
  replace m := m.smul (x := (4 * C) ^ 2) (by positivity)
  have p : 0 < ε / 7 := by positivity
  filter_upwards [D.unique (η := 3 * ((1 + 4 * cost r (reach r) * C ^ 2) * η)) m p, D.norm m p] with i unique norm I U R _ _ _ c M Q e V alike bounded onto cast near u lim
  choose σ w using fun k q => win (D.stage (R k q) i)
  have small {x : ℝ} (p : 0 < x) (l : x ≤ 80 * C) := (D.small i).mono (D.ample i).nef (inv_anti₀ p (l.trans big))
  choose E X Y n narrow add light all using fun k q => (near k q).1.narrow (w k q) (small (by positivity) (by linarith)) le
  have under {k q F} (o : F ∈ [E k q, X k q, Y k q]) (θ) (m : θ ∈ Set.Icc 0 1) : c k q * (D.κ i).gauge (D.h i) θ F ≤ ((4 * C) ^ 2 • ω i) θ := by
    grw [(all k q F o).2 θ m, mul_left_comm, u k θ m q]; rfl
  obtain ⟨T, _, _, _, V, k⟩ := alike.exists_common (η := (1 + 4 * cost r (reach r) * C ^ 2) * η) (D.natural i) w (D.ample i) one (small (by positivity) le_rfl)
    (by positivity) bounded onto cast (fun k q => (near k q).2.trans (le_mul_of_one_le_left η0 (le_add_of_nonneg_right (by positivity)))) n
    (fun k q => by grw [mul_left_comm, (near k q).2]) narrow (fun k θ m q => under (.head _) θ m) (by simpa using! lim.const_mul ((4 * C) ^ 2))
  choose F x y t using k
  have l := abs_le.1 (unique T V F fun k => ⟨x k, y k⟩)
  filter_upwards [eventually_all.2 fun k => Metric.tendsto_nhds.1 (t k) _ p] with q close
  have key (k) : |c k q * D.t (Q k q) - D.t (F k)| ≤ 2 * C ^ 2 * η + 3 * (ε / 7) := by
    have x := norm (all k q (X k q) (by simp)).1 (under (.tail _ (.head _))); have y := norm (all k q (Y k q) (by simp)).1 (under (.tail _ (.tail _ (.head _))))
    have z : c k q * (size (D.h i) (X k q) + size (D.h i) (Y k q)) ≤ 2 * C ^ 2 * η := by grw [light, mul_left_comm, (near k q).2]
    have v := abs_lt.1 (close k)
    nth_rw 1 [← NNReal.abs_eq] at x y
    rw [← abs_mul, abs_le] at x y
    rw [add k q (t := (D.t ·)) fun _ _ _ => (D.natural i).add, abs_le]; constructor <;> linarith [x.1, x.2, y.1, y.2, v.1, v.2]
  have : 18 * reach r ^ 2 * (1 + 4 * cost r (reach r) * C ^ 2) + 4 * C ^ 2 ≤ slack r := by rw [slack]; gcongr <;> linarith
  have x := abs_le.1 (key true); have y := abs_le.1 (key false)
  grw [← this, abs_le]; constructor <;> linarith [x.1, x.2, y.1, y.2, l.1, l.2]

end Scale
end FormsAsCovers.Summit.Generic
