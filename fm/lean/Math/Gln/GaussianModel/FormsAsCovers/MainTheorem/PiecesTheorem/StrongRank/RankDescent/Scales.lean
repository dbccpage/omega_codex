import Gln.GaussianModel.FormsAsCovers.MainTheorem.Robustness.QuotientComparison.TestFunctional.DirectSum

set_option backward.isDefEq.respectTransparency false

namespace FormsAsCovers.Summit.Prime.StrongRankDescent

open CategoryTheory Limits RamanujanBound.Axes FormsAsCovers.Language Transport Filter Topology Finset GenericFibreTheory.Rational Robustness.Ranks Generic
open RamanujanBound hiding Scale
open Language.Thick (coh)
open Transport.Frame (rowModuleFunctor irreg)
open scoped NNReal ENNReal

local notation "𝔤" => Grand.ParametrisedFamilies.gauge _

noncomputable section

variable {ι G B S : Type} {r : ℕ} [NeZero r] {η ε : ℝ} [AddCommGroup G] [DecidableEq G] [Module ℝ G] [Ring B] [SetLike S B] [AddSubgroupClass S B] {𝒜 : G → S} [GradedRing 𝒜] {𝔸 : RamanujanBound.Axes 𝒜 r}
  {A : Rich 𝔸}

variable (ι A) in
structure Scales where
  𝒰 : Ultrafilter ι
  h : ι → G
  κ : ι → Kind 𝒜
  t : ι → Generic.Test 𝔸
  moves : Rate.Moves 𝒜 .univ
  ample (i : ι) : IsAmple A (h i)
  small (i : ι) : (κ i).Small A ((reach r : ℝ)⁻¹ • h i)
  natural (i : ι) : IsNatural A (κ i) (h i) (t i)
  norm {ω : ι → ℝ → ℝ} {ε : ℝ} : IsModulus 𝒰 ω → 0 < ε → ∀ᶠ i in 𝒰, ∀ {R : Type} [Ring R] [Algebra ℚ R] [BigLength R] {E : 𝔸.Mod R} {c : ℝ≥0}, (κ i).Has (h i) E →
    (∀ θ ∈ Set.Icc 0 1, c * (κ i).gauge (h i) θ E ≤ ω i θ) → c * |t i E| ≤ c * size (h i) E + ε

namespace Scales
variable (D : Scales ι A) {ω : ι → ℝ → ℝ}

abbrev stage (R : Type) [Ring R] [Algebra ℚ R] [BigLength R] (i : ι) : Stage r := ⟨⟨A, ⟨R⟩⟩, D.moves, D.h i, D.ample i, D.κ i⟩

section
variable (R : ι → Type) [∀ i, Ring (R i)] [∀ i, Algebra ℚ (R i)] [∀ i, BigLength (R i)] (s : ℤˣ)

theorem exists_bracket : ∃ σ, Extends (L := fun i => D.stage (R i) i) D.𝒰 (reach r) (fun i E => (s : ℤ) * D.t i E) σ := by
  have k := @(exists_reach r).choose_spec.2
  rw [← reach_def] at k
  refine k _ (.of_forall D.small) ⟨.of_forall fun i _ _ _ e x y z => by simp only [(D.natural i).add e x y z, mul_add], fun Q q ε p => ?_⟩
  filter_upwards [D.norm q.modulus p, q.has] with i l has
  obtain rfl | rfl := Int.units_eq_one_or s <;> simpa using l (c := 1) has fun _ _ => (one_mul _).le

variable {R} in
def bracket : (∀ i, GrMod 𝒜 (Spaces (R i))) → ℝ := (D.exists_bracket R s).choose

theorem extends_bracket : Extends (L := fun i => D.stage (R i) i) D.𝒰 (reach r) (fun i E => (s : ℤ) * D.t i E) (D.bracket s) := (D.exists_bracket R s).choose_spec

end

set_option maxHeartbeats 800000 in
theorem unique (m : IsModulus D.𝒰 ω) (pos : 0 < ε) : ∀ᶠ i in D.𝒰, ∀ (R : Type) [Ring R] [Algebra ℚ R] [BigLength R] (V) (E : Bool → 𝔸.Mod R),
    (∀ k, IsNear (D.κ i) (D.h i) (reach r) V (E k) η ∧ (D.κ i).Under (D.h i) (ω i) (E k)) → |D.t i (E true) - D.t i (E false)| ≤ 6 * reach r ^ 2 * η + ε := by
  by_contra bad
  rw [← Ultrafilter.eventually_not] at bad
  simp only [not_forall, exists_prop] at bad
  obtain ⟨j, spec, same⟩ := exists_retract bad
  choose R _ _ _ V E k no using spec
  replace k := same.mono fun i e => Eq.subst (motive := fun j => ∀ k, IsNear (D.κ j) (D.h j) (reach r) (V i) (E i k) η ∧ (D.κ j).Under (D.h j) (ω j) (E i k)) e (k i)
  obtain ⟨i, e, l⟩ := (same.and <| eventually_all.2 fun x => abs_rank_sub (L := fun i => D.stage (R i) i) (M := V) (Q := (E · x)) (η := η) (D.extends_bracket R 1)
    (m.deep (L := fun i => D.stage (R i) i) (k.mono fun _ k => ⟨(k x).1.has, (k x).2⟩))
    (k.mono fun _ k => (k x).1) (half_pos pos)).exists
  simp only [Units.val_one, Int.cast_one, one_mul, abs_le] at l
  exact no i (e.symm ▸ abs_le.2 ⟨by linarith [(l true).2, (l false).1], by linarith [(l true).1, (l false).2]⟩)

set_option maxHeartbeats 800000 in
theorem agree [HasStandard 𝔸] (m : IsModulus D.𝒰 ω) (pos : 0 < ε) (η0 : 0 ≤ η) : ∀ᶠ i in D.𝒰, ∀ {I : Type} {U : Ultrafilter I} {R : Bool → I → Type} [∀ k q, Ring (R k q)]
    [∀ k q, Algebra ℚ (R k q)] [∀ k q, BigLength (R k q)] {c} {M : ∀ k q, GrMod 𝒜 (Spaces (R k q))} {Q : ∀ k q, 𝔸.Mod (R k q)} {e : Bool → I → ℝ} {V},
    Alike (window (D.κ i) (D.h i) (reach r)) U c V → (∀ k, AreBounded U (c k) (M k)) → (∀ q, IsOnto (V false q) (D.κ i) (D.h i) (reach r)) →
    (∀ k q, Casts (V k q) ((Frame.rowModuleFunctor _ 𝒜).obj (M k q)) (D.κ i) (D.h i) (reach r) (e k q)) →
    (∀ k q, IsNear (D.κ i) (D.h i) (reach r) (M k q) (Q k q) (e k q) ∧ c k q * e k q ≤ η) → (∀ k, AreUnder (D.κ i) (D.h i) (c k) (Q k) (ω i)) →
    Tendsto (ω i) (𝓝[>] 0) (𝓝 0) → ∀ᶠ q in U, |c true q * D.t i (Q true q) - c false q * D.t i (Q false q)| ≤ Scale.slack r * η + ε := by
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
  have key (k) : |c k q * D.t i (Q k q) - D.t i (F k)| ≤ 2 * C ^ 2 * η + 3 * (ε / 7) := by
    have x := norm (all k q (X k q) (by simp)).1 (under (.tail _ (.head _))); have y := norm (all k q (Y k q) (by simp)).1 (under (.tail _ (.tail _ (.head _))))
    have z : c k q * (size (D.h i) (X k q) + size (D.h i) (Y k q)) ≤ 2 * C ^ 2 * η := by grw [light, mul_left_comm, (near k q).2]
    have v := abs_lt.1 (close k)
    nth_rw 1 [← NNReal.abs_eq] at x y
    rw [← abs_mul, abs_le] at x y
    rw [add k q (t := (D.t i ·)) fun _ _ _ => (D.natural i).add, abs_le]; constructor <;> linarith [x.1, x.2, y.1, y.2, v.1, v.2]
  have : 18 * reach r ^ 2 * (1 + 4 * cost r (reach r) * C ^ 2) + 4 * C ^ 2 ≤ Scale.slack r := by rw [Scale.slack]; gcongr <;> linarith
  have x := abs_le.1 (key true); have y := abs_le.1 (key false)
  grw [← this, abs_le]; constructor <;> linarith [x.1, x.2, y.1, y.2, l.1, l.2]

variable {R R' : ι → Type} [∀ i, Ring (R i)] [∀ i, Algebra ℚ (R i)] [∀ i, BigLength (R i)] [∀ i, Ring (R' i)] [∀ i, Algebra ℚ (R' i)] [∀ i, BigLength (R' i)]
  {V : ∀ i, GrMod 𝒜 (ModuleCat.{0} (R i))} {V' : ∀ i, GrMod 𝒜 (ModuleCat.{0} (R' i))} {x x' : ι → ℝ}

abbrev rows (i : ι) : Set G := window (D.κ i) (D.h i) (reach r)

variable (V x η) in
def Reads : Prop := ∃ (M : ∀ i, GrMod 𝒜 (Spaces (R i))) (Q : ∀ i, 𝔸.Mod (R i)), IsDeep (L := fun i => D.stage (R i) i) D.𝒰 Q ∧
  ∀ᶠ i in D.𝒰, Casts (V i) ((rowModuleFunctor _ 𝒜).obj (M i)) (D.κ i) (D.h i) (reach r) η ∧ IsNear (D.κ i) (D.h i) (reach r) (M i) (Q i) η ∧ D.t i (Q i) = x i

theorem reads {Q : ∀ i, 𝔸.Mod (R i)} (deep : IsDeep (L := fun i => D.stage (R i) i) D.𝒰 Q) (pos : 0 ≤ η)
    (k : ∀ᶠ i in D.𝒰, (∀ a ∈ D.rows i, elen ((V i).obj a) ≠ ∞) ∧ IsNearIsoOnRows η (V i) (Q i) (D.rows i) ((fun n : ℕ => n • D.h i) '' Icc 1 (reach r))) : D.Reads η V fun i => D.t i (Q i) := by
  refine ⟨fun i => coh 0 (Q i), Q, deep, ?_⟩
  filter_upwards [k, deep.has] with i ⟨fin, g, k⟩ has
  have zero (a) : isoError ((𝟙 (coh 0 (Q i)) :).app a) ≤ η := (isoError_eq_zero_iff.2 (IsIso.id _)).trans_le pos
  exact ⟨⟨fin _, g, fun n m => (k _ ⟨n, m, rfl⟩).1⟩, ⟨has, ⟨_, 𝟙 _, 𝟙 _, fun _ _ => ⟨⟨has.inverts _, has.inverts _, has.inverts _⟩, zero _, zero _⟩⟩,
    fun n m => (k (rung m) ⟨n, m, rfl⟩).2⟩, rfl⟩

variable {D}

attribute [local instance] Scale.Sample.ring Scale.Sample.algebra

set_option maxHeartbeats 800000 in
theorem Reads.same [HasStandard 𝔸] {e e' : ℝ} {c c' : ι → ℝ≥0} (h : D.Reads e V x) (k : D.Reads e' V' x') (η0 : 0 ≤ η) (pos : 0 < ε)
    (le : ∀ᶠ i in D.𝒰, (c i ≤ 1 ∧ c' i ≤ 1) ∧ (c i * e ≤ η ∧ c' i * e' ≤ η) ∧ IsOnto (V' i) (D.κ i) (D.h i) (reach r))
    (same : ∀ᶠ i in D.𝒰, ∀ {α β : Type} [Fintype α] [Fintype β] (a : α → D.rows i) (b : β → D.rows i) (s : α → β → B), (∀ i j, s i j ∈ 𝒜 (b j - a i)) →
      ∃ y ≠ ∞, c i * 𝔤 (matrix (V i) (a · |>.1) (b · |>.1) s).range ⊥ = y ∧ c' i * 𝔤 (matrix (V' i) (a · |>.1) (b · |>.1) s).range ⊥ = y) :
    ∀ᶠ i in D.𝒰, |c i * x i - c' i * x' i| ≤ Scale.slack r * η + ε := by
  obtain ⟨⟨M, Q, deep, near⟩, M', Q', deep', near'⟩ := And.intro h k
  filter_upwards [le, same, near, near', D.agree (deep.modulus.add deep'.modulus) pos η0] with i ⟨one, le, onto⟩ same near near' agree
  have t {R : Type} [Ring R] [BigLength R] {Q : 𝔸.Mod R} (has : (D.κ i).Has (D.h i) Q) : Tendsto (fun θ => (D.κ i).gauge (D.h i) θ Q) (𝓝[>] 0) (𝓝 0) := by
    simpa using! has.thick.add ((tendsto_id.mono_left nhdsWithin_le_nhds).mul_const (size (D.h i) Q))
  let p (k : Bool) : Scale.Sample 𝔸 := cond k ⟨V i, M i, Q i⟩ ⟨V' i, M' i, Q' i⟩
  let _ (k : Bool) : BigLength (p k).R := (p k).length
  let w (k : Bool) : ℝ≥0 := cond k (c i) (c' i)
  have casts (k : Bool) : Casts (p k).V ((rowModuleFunctor _ 𝒜).obj (p k).M) (D.κ i) (D.h i) (reach r) (cond k e e') := by cases k; exacts [near'.1, near.1]
  rw [← near.2.2, ← near'.2.2]
  refine eventually_pure.1 (agree (U := pure ()) (R := fun k _ => (p k).R) (c := fun k _ => w k) (M := fun k _ => (p k).M) (Q := fun k _ => (p k).Q) (e := fun k _ => cond k e e')
    (V := fun k _ => (p k).V) ⟨fun k a m => ⟨_, .of_forall fun _ => (ENNReal.coe_toNNReal (ENNReal.mul_ne_top ENNReal.coe_ne_top ((casts k).finite m))).ge⟩,
      fun a b s m => (same a b s m).imp fun _ h => ⟨h.1, fun k => tendsto_const_nhds.congr fun _ => by cases k; exacts [h.2.2.symm, h.2.1.symm]⟩⟩
    (fun k a => ⟨w k * len ((p k).M.obj a), .of_forall fun _ => le_rfl⟩) (fun _ => onto) (fun k _ => casts k) (fun k _ => by cases k; exacts [⟨near'.2.1, le.2⟩, ⟨near.2.1, le.1⟩])
    (fun k θ m _ => ?_) (by simpa using! (t near.2.1.has).add (t near'.2.1.has)))
  cases k
  exacts [(mul_le_of_le_one_left (Kind.gauge_nonneg m.1) one.2).trans (le_add_of_nonneg_left (Kind.gauge_nonneg m.1)),
    (mul_le_of_le_one_left (Kind.gauge_nonneg m.1) one.1).trans (le_add_of_nonneg_right (Kind.gauge_nonneg m.1))]

theorem Reads.pull {δ} {W : ∀ i, GrMod 𝒜 (ModuleCat.{0} (R i))} (h : D.Reads η V x) (pos : 0 ≤ δ) (k : ∀ᶠ i in D.𝒰, Casts (W i) (V i) (D.κ i) (D.h i) (reach r) δ) : D.Reads (δ + η) W x := by
  obtain ⟨M, Q, deep, near⟩ := h
  have le := le_add_of_nonneg_left (a := η) pos
  refine ⟨M, Q, deep, ?_⟩
  filter_upwards [near, k] with i ⟨⟨c, g, y⟩, n, e⟩ ⟨a, f, z⟩
  exact ⟨⟨a, f.comp g, fun n m => (error_comp_le (f.app (rung m)) (g.app (rung m)) (a (rung m).2) (c (rung m).2)).trans (add_le_add (z n m) (y n m))⟩,
    ⟨n.has, n.roof.mono le, fun j m => (n.irreg j m).trans le⟩, e⟩

end Scales

end

end FormsAsCovers.Summit.Prime.StrongRankDescent
