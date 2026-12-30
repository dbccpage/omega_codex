import Gln.GaussianModel.RankTwo.Foundations.Weights.RieszExtension

namespace RankTwoForms.Weight
open GaussianFoundations Filter Topology

structure IsSigma {P : Type*} (w : Weight P) (𝓢 : (P → ℝ) → Prop) : Prop where
  const (c : ℝ) : 𝓢 fun _ => c
  add {f g} : 𝓢 f → 𝓢 g → 𝓢 fun z => f z + g z
  const_mul {f} (c : ℝ) : 𝓢 f → 𝓢 fun z => c * f z
  lim {f : ℕ → P → ℝ} {g : P → ℝ} {C : ℝ} : (∀ n, 𝓢 (f n)) → (∀ n z, |f n z| ≤ C) → (∀ z, Tendsto (f · z) atTop (𝓝 (g z))) →
    𝓢 g ∧ Tendsto (fun n => w (f n)) atTop (𝓝 (w g))

variable {I : Type*} {P : I → Type*} (𝒰 : Ultrafilter I) (w : ∀ i, Weight (P i)) [∀ i, (w i).IsMean] {F G : (∀ i, P i) → ℝ} {C : ℝ}

def Internal (F : (∀ i, P i) → ℝ) : Prop := Bdd F ∧ ∃ f : ∀ i, P i → ℝ, ∀ x, Tendsto (fun i => f i (x i)) 𝒰 (𝓝 (F x))

def Outer (F : (∀ i, P i) → ℝ) : Prop := ∀ ε > 0, ∃ U, Internal 𝒰 U ∧ (∀ x, F x ≤ U x) ∧ Weight.ulim 𝒰 w U ≤ Weight.ulim 𝒰 w F + ε

structure IsLoeb (F : (∀ i, P i) → ℝ) : Prop where
  bdd : Bdd F
  up : Outer 𝒰 w F
  down : Outer 𝒰 w fun x => -F x

variable {𝒰 w}

theorem Internal.map₂ {φ : ℝ × ℝ → ℝ} (c : Continuous φ) : Internal 𝒰 F → Internal 𝒰 G → Internal 𝒰 fun x => φ (F x, G x) :=
  fun ⟨a, f, s⟩ ⟨b, g, t⟩ => ⟨a.map₂ c b, fun i z => φ (f i z, g i z), fun x => (c.tendsto _).comp ((s x).prodMk_nhds (t x))⟩

theorem Internal.outer (h : Internal 𝒰 F) : Outer 𝒰 w F := fun _ e => ⟨F, h, by simp [e.le]⟩

theorem IsLoeb.of_tendsto {f : ∀ i, P i → ℝ} (t : ∀ x, Tendsto (fun i => f i (x i)) 𝒰 (𝓝 (F x))) (b : Bdd F := by fun_prop) : IsLoeb 𝒰 w F :=
  ⟨b, Internal.outer ⟨b, f, t⟩, Internal.outer ⟨b.neg, fun i z => -f i z, fun x => (t x).neg⟩⟩

theorem Outer.map₂ {φ : ℝ × ℝ → ℝ} (c : Continuous φ) (p : 0 ≤ C)
    (l : ∀ a b u v, a ≤ u → b ≤ v → φ (a, b) ≤ φ (u, v) ∧ φ (u, v) ≤ φ (a, b) + C * (u - a + (v - b)))
    (a : Bdd F) (b : Bdd G) (h : Outer 𝒰 w F) (k : Outer 𝒰 w G) : Outer 𝒰 w fun x => φ (F x, G x) := fun ε e => by
  obtain ⟨δ, d, lt⟩ := exists_pos_mul_lt (half_pos e) C
  obtain ⟨⟨U, i, u, h⟩, V, j, v, k⟩ := And.intro (h δ d) (k δ d)
  have l x := l _ _ _ _ (u x) (v x)
  refine ⟨_, i.map₂ c j, (l · |>.1), (mono _ (l · |>.2) (i.map₂ c j).1 ((a.map₂ c b).add ((Bdd.const C).mul ((i.1.sub a).add (j.1.sub b))))).trans ?_⟩
  simp only [map_add, const_mul, map_sub]; nlinarith

namespace IsLoeb

theorem const (c : ℝ) : IsLoeb 𝒰 w fun _ => c := of_tendsto (f := fun _ _ => c) fun _ => tendsto_const_nhds
theorem neg (h : IsLoeb 𝒰 w F) : IsLoeb 𝒰 w fun x => -F x := ⟨h.1.neg, h.3, by simpa using h.2⟩

theorem map₂ {φ : ℝ × ℝ → ℝ} (c : Continuous φ) (p : 0 ≤ C) (h : IsLoeb 𝒰 w F) (k : IsLoeb 𝒰 w G)
    (l : ∀ a b u v, a ≤ u → b ≤ v → φ (a, b) ≤ φ (u, v) ∧ φ (u, v) ≤ φ (a, b) + C * (u - a + (v - b))) : IsLoeb 𝒰 w fun x => φ (F x, G x) := by
  refine ⟨h.1.map₂ c k.1, h.2.map₂ c p l h.1 k.1 k.2, ?_⟩
  simpa using h.3.map₂ (φ := fun y => -φ (-y.1, -y.2)) (by fun_prop) p (fun a b u v s t => by
    obtain ⟨_, _⟩ := l _ _ _ _ (neg_le_neg s) (neg_le_neg t)
    constructor <;> dsimp <;> linarith) h.1.neg k.1.neg k.3

theorem add (h : IsLoeb 𝒰 w F) (k : IsLoeb 𝒰 w G) : IsLoeb 𝒰 w fun x => F x + G x := h.map₂ continuous_add zero_le_one k (by grind)
theorem max (h : IsLoeb 𝒰 w F) (k : IsLoeb 𝒰 w G) : IsLoeb 𝒰 w fun x => max (F x) (G x) := h.map₂ continuous_max zero_le_one k (by grind)
theorem min (h : IsLoeb 𝒰 w F) (k : IsLoeb 𝒰 w G) : IsLoeb 𝒰 w fun x => min (F x) (G x) := h.map₂ continuous_min zero_le_one k (by grind)
theorem sub (h : IsLoeb 𝒰 w F) (k : IsLoeb 𝒰 w G) : IsLoeb 𝒰 w fun x => F x - G x := h.add k.neg
theorem abs (h : IsLoeb 𝒰 w F) : IsLoeb 𝒰 w fun x => |F x| := h.max h.neg

theorem const_mul (c : ℝ) (h : IsLoeb 𝒰 w F) : IsLoeb 𝒰 w fun x => c * F x := by
  wlog p : 0 ≤ c generalizing c
  · simpa using (this (-c) (by linarith)).neg
  exact h.map₂ (φ := fun y => c * y.1) (by fun_prop) p h fun _ _ _ _ _ _ => by constructor <;> dsimp <;> nlinarith

end IsLoeb

variable [Unbounded (𝒰 : Filter I)] {f : ℕ → (∀ i, P i) → ℝ}

theorem Outer.exists_over (h : ∀ n, Outer 𝒰 w (f n)) (b : ∀ n x, |f n x| ≤ C) (m : Monotone f) {c ε : ℝ} (le : ∀ n, Weight.ulim 𝒰 w (f n) ≤ c) (e : 0 < ε) :
    ∃ U, Internal 𝒰 U ∧ (∀ n x, f n x ≤ U x) ∧ Weight.ulim 𝒰 w U ≤ c + ε := by
  obtain ⟨δ, d, sum⟩ := (Set.countable_univ (α := ℕ)).exists_pos_forall_sum_le (half_pos e)
  choose U int ge near using fun n => h n _ (d n)
  choose bU u t using int
  have bf n : Bdd (f n) := ⟨C, b n⟩
  have _ i := (w i).nonempty
  have bV n : Bdd fun x => partialSups (U · x) n := by
    induction n with
    | zero => simpa using bU 0
    | succ n h => simpa using h.max (bU (n + 1))
  let v n i z := max (-|C|) (min |C| (partialSups (u · i z) n))
  have bv n i z : |v n i z| ≤ |C| := _root_.abs_le.2 ⟨le_max_left .., max_le (by simp) (min_le_left ..)⟩
  have tv n (x : ∀ i, P i) : Tendsto (fun i => v n i (x i)) 𝒰 _ := tendsto_const_nhds.max (tendsto_const_nhds.min (.partialSups_apply fun k _ => t k x))
  have gV n x : f n x ≤ partialSups (U · x) n := (ge n x).trans (le_partialSups (U · x) n)
  have b n x := _root_.abs_le.1 ((b n x).trans (le_abs_self C))
  obtain ⟨k, far, slow⟩ := exists_slow fun n => (tendsto_ultralimit₃ w (tv n) ((Bdd.const _).max ((Bdd.const _).min (bV n)))).eventually_le_const (u := c + ε) <| by
    refine (mono _ (g := fun x => f n x + ∑ j ∈ .Iic n, (U j x - f j x)) (fun x => ?_) ((Bdd.const _).max ((Bdd.const _).min (bV n)))
      ((bf n).add (.sum _ fun j => (bU j).sub (bf j)))).trans_lt ?_
    · refine (max_le ((b n x).1.trans (gV n x)) (min_le_right ..)).trans (partialSups_le _ _ _ fun j l => ?_)
      linarith [m l x, Finset.single_le_sum (fun j _ => sub_nonneg.2 (ge j x)) (Finset.mem_Iic.2 l)]
    · simp only [map_add, map_sum, map_sub]
      linarith [le n, sum (.Iic n) (by simp), (Finset.Iic n).sum_le_sum fun j _ => sub_le_iff_le_add'.2 (near j)]
  have T (x : ∀ i, P i) := tendsto_ultrafilterLimitMean 𝒰 (fun i => v (k i) i (x i)) ⟨_, fun _ => bv ..⟩
  have B : Bdd fun x : ∀ i, P i => ultrafilterLimitMean 𝒰 fun i => v (k i) i (x i) := ⟨_, fun _ => abs_le_const _ fun _ => bv ..⟩
  refine ⟨_, ⟨B, fun i => v (k i) i, T⟩, fun n x => ?_, le_of_tendsto (tendsto_ultralimit₃ w (f := fun i => v (k i) i) T B) (slow.mono fun _ h => h _ le_rfl)⟩
  exact (le_max_of_le_right (le_min (b n x).2 (gV n x))).trans (le_of_tendsto_of_tendsto (tv n x) (T x)
    ((far.eventually_ge_atTop n).mono fun i l => max_le_max_left _ (min_le_min_left _ ((partialSups _).monotone l))))

namespace IsLoeb

theorem of_monotone (h : ∀ n, IsLoeb 𝒰 w (f n)) (b : ∀ n x, |f n x| ≤ C) (m : Monotone f) (t : ∀ x, Tendsto (f · x) atTop (𝓝 (G x))) :
    IsLoeb 𝒰 w G ∧ Tendsto (fun n => Weight.ulim 𝒰 w (f n)) atTop (𝓝 (Weight.ulim 𝒰 w G)) := by
  have B : Bdd G := ⟨C, fun x => le_of_tendsto' (t x).abs (b · x)⟩
  have le n x : f n x ≤ G x := Monotone.ge_of_tendsto (fun _ _ l => m l x) (t x) n
  have le' n := (Weight.ulim 𝒰 w).mono (le n) (h n).1 B
  have k {c ε} (l : ∀ n, Weight.ulim 𝒰 w (f n) ≤ c) (e : 0 < ε) : ∃ U, Internal 𝒰 U ∧ (∀ x, G x ≤ U x) ∧ Weight.ulim 𝒰 w U ≤ c + ε :=
    (Outer.exists_over (h · |>.2) b m l e).imp fun _ h => ⟨h.1, fun x => le_of_tendsto' (t x) (h.2.1 · x), h.2.2⟩
  have T := tendsto_atTop_isLUB (fun i j l => (Weight.ulim 𝒰 w).mono (m l) (h i).1 (h j).1) ⟨Set.forall_mem_range.2 le', fun c l =>
    le_of_forall_pos_le_add fun ε e => let ⟨U, i, a, b⟩ := k (fun n => l ⟨n, rfl⟩) e; (mono _ a B i.1).trans b⟩
  refine ⟨⟨B, fun _ => k le', fun ε e => ?_⟩, T⟩
  obtain ⟨n, l⟩ := (T.eventually_const_le (sub_lt_self _ (half_pos e))).exists
  exact ((h n).3 _ (half_pos e)).imp fun U ⟨i, a, b⟩ => ⟨i, fun x => (neg_le_neg (le n x)).trans (a x), by rw [map_neg] at b ⊢; linarith⟩

theorem iSup (h : ∀ n, IsLoeb 𝒰 w (f n)) (b : ∀ n x, |f n x| ≤ C) : IsLoeb 𝒰 w fun x => ⨆ n, f n x := by
  have b n x := _root_.abs_le.1 (b n x)
  have le n x := partialSups_le (f · x) n C fun k _ => (b k x).2
  refine (of_monotone (f := fun n x => partialSups (f · x) n) (fun n => ?_) (fun n x => _root_.abs_le.2 ⟨(b n x).1.trans (le_partialSups (f · x) n), le n x⟩)
    (fun _ _ l _ => (partialSups _).monotone l) fun x => ?_).1
  · induction n with
    | zero => simpa using h 0
    | succ n k => simpa using k.max (h (n + 1))
  · rw [← ciSup_partialSups_eq']; exact tendsto_atTop_ciSup (partialSups _).monotone ⟨C, Set.forall_mem_range.2 (le · x)⟩

theorem lim_aux (h : ∀ n, IsLoeb 𝒰 w (f n)) (b : ∀ n x, |f n x| ≤ C) (t : ∀ x, Tendsto (f · x) atTop (𝓝 (G x))) :
    IsLoeb 𝒰 w G ∧ ∀ c > Weight.ulim 𝒰 w G, ∀ᶠ n in atTop, Weight.ulim 𝒰 w (f n) < c := by
  have s n := iSup (fun k => h (n + k)) fun _ => b _
  have le n k x (l : n ≤ k) : f k x ≤ ⨆ j, f (n + j) x :=
    le_ciSup_of_le ⟨C, Set.forall_mem_range.2 fun _ => le_of_abs_le (b ..)⟩ (k - n) (by rw [Nat.add_sub_cancel' l])
  obtain ⟨g, T⟩ := of_monotone (G := fun x => -G x) (C := C) (s · |>.neg)
    (fun n x => (abs_neg _).trans_le (_root_.abs_le.2 ⟨(neg_le_of_abs_le (b n x)).trans (le n n x le_rfl), ciSup_le fun _ => le_of_abs_le (b ..)⟩))
    (fun n k l x => neg_le_neg (ciSup_le fun j => le _ _ _ (by omega))) fun x => Tendsto.neg <| tendsto_order.2
      ⟨fun a l => ((t x).eventually_const_lt l).mono fun n l => l.trans_le (le n n x le_rfl), fun a l => by
        obtain ⟨c, l, r⟩ := exists_between l
        exact (eventually_forall_ge_atTop.2 ((t x).eventually_le_const l)).mono fun n h => (ciSup_le fun k => h _ (n.le_add_right k)).trans_lt r⟩
  simp only [map_neg, tendsto_neg_iff] at T
  exact ⟨by simpa using g.neg, fun c l => (T.eventually_lt_const l).mono fun n => (mono _ (le n n · le_rfl) (h n).1 (s n).1).trans_lt⟩

end IsLoeb

variable (𝒰 w) in
theorem isSigma_ulim_isLoeb : (Weight.ulim 𝒰 w).IsSigma (IsLoeb 𝒰 w) := by
  refine ⟨.const, .add, .const_mul, fun {f g C} h b t => (IsLoeb.lim_aux h b t).imp_right fun k => tendsto_order.2 ⟨fun c l => ?_, k⟩⟩
  simpa using (IsLoeb.lim_aux (C := C) (h · |>.neg) (by simpa) (t · |>.neg)).2 (-c) (by simpa)

end RankTwoForms.Weight
