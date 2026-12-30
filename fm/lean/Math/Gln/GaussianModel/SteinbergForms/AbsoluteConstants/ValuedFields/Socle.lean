import Gln.GaussianModel.SteinbergForms.AbsoluteConstants.ValuedFields.Tower

noncomputable section
namespace SteinbergForms.Absolute.Valued
open GaussianFoundations Lin.Sub Filter Topology
open SteinbergRankThree.Bundles.DeFinettiTheory (stable)
variable {R : Type} [Ring R] {ι κ α : Type} [Finite ι] [Finite κ] [Finite α] {ϖ : R} {K Y : Subs R ι} {𝒰 : Ultrafilter ℕ} {x w t : ℝ}

def layer (ϖ : R) (i : ℕ) (T : Mod R) (X : T.N.Sub ι) : T.N.Sub ι := down (T.act ϖ) i X ⊓ tors (T.act ϖ) 1

protected theorem IsFormula.layer (h : IsFormula .univ Y) (ϖ : R) (i) : IsFormula .univ fun T => layer ϖ i T (Y T) := by
  simpa [layer, down] using (h.image (a := ϖ ^ i) trivial).inf (IsKernel.tors (ϖ := ϖ) (n := 1)).formula

namespace Tower
variable (H : Tower ϖ)

theorem stable (h : IsFormula .univ Y) (T : Mod R) (H : Tower ϖ) : stable (T.act ϖ) (Y T) := h.stable (fun a _ => H.central a) T

theorem exists_rate (k : IsKernel .univ K) :
    ∃ c, Tendsto (fun n => rk (K (H.T n))) atTop (𝓝 c) ∧ ∀ i j : ℕ, j * c ≤ H.len K (i + j) - H.len K i := by
  let d i := H.len K (i + 1) - H.len K i
  have e {i m} (l : i < m) : d i = m * rk (layer ϖ i _ (K (H.T m))) := by
    simp only [d, len, ← H.trunc k l.le, ← H.trunc k (n := i + 1) l, rk_layer _ i, layer]; ring
  have a : Antitone d := fun i j l => by
    rw [e j.lt_succ_self, e (Nat.lt_succ_of_le l), layer, layer]; gcongr; exact down_anti (H.stable k.formula _) l
  have t := tendsto_atTop_ciInf a ⟨0, Set.forall_mem_range.2 fun i => e i.lt_succ_self ▸ mul_nonneg (Nat.cast_nonneg _) (rk_nonneg _)⟩
  refine ⟨_, t.cesaro.congr' ((eventually_gt_atTop 0).mono fun n p => ?_), fun i j => ?_⟩
  · simp only [d, Finset.sum_range_sub (H.len K)]; simp [len, p.ne']
  induction j with
  | zero => simp
  | succ j h => have := a.le_of_tendsto t (i + j); rw [Nat.cast_succ, ← add_assoc]; linear_combination h + this

theorem exists_layers (y : IsFormula .univ Y) : ∃ x, Tendsto (fun i => rk (Y (H.T (3 * i)))) atTop (𝓝 x) ∧
    Tendsto (fun i => (3 * i : ℕ) * rk (layer ϖ i _ (Y (H.T (3 * i))))) atTop (𝓝 x) ∧
    Tendsto (fun i => (3 * i : ℕ) * rk (layer ϖ (i + i) _ (Y (H.T (3 * i))))) atTop (𝓝 x) ∧
    ∀ ε > 0, ∃ (μ : Type) (_ : Finite μ) (L : Subs R μ) (q : Mat μ ι) (d : _), IsKernel .univ L ∧ (∀ T, L T ≤ tors (T.act ϖ) d) ∧ ∀ᶠ i in atTop,
      (3 * i : ℕ) * rk ((L (H.T (3 * i))).map q) ≤ x + ε ∧ (3 * i : ℕ) * exc (layer ϖ i _ (Y (H.T (3 * i)))) ((L _).map q) ≤ 2 * ε := by
  obtain ⟨μ, _, K, p, k, rfl⟩ := id y
  have k' := k.inf (.comap p .bot)
  obtain ⟨c, t, rate⟩ := H.exists_rate k
  obtain ⟨c', t', -⟩ := H.exists_rate k'
  let S i j (T : Mod R) := (down (T.act ϖ) i (K T) ⊓ tors (T.act ϖ) j).map p
  let A i j (T : Mod R) := S i j T ⊓ tors (T.act ϖ) 1
  let lo j := c - rk (K (H.T j) ⊓ ker p)
  let hi i := 3 * rk ((K (H.T (3 * i))).map p) - 2 * lo (2 * i)
  have st n (T : Mod R) := H.stable ((k.inf (.tors (ϖ := ϖ) (n := n))).formula.map p) T
  have eq i j (T : Mod R) : down (T.act ϖ) i ((K T ⊓ tors (T.act ϖ) (i + j)).map p) = S i j T := by rw [down_map, down_inf_tors]
  have size {i j m} (l : i + j ≤ m) : j * lo j ≤ m * rk (S i j (H.T m)) := by
    let r := (H.T m).act ϖ
    have := rk_mono (show down r i (K _) ⊓ tors r j ⊓ ker p ≤ K _ ⊓ ker p ⊓ tors r j by grw [down_le (H.stable k.formula _), inf_right_comm])
    linear_combination rate i j + (m : ℝ) * this - m * rk_exact p (down r i (K _) ⊓ tors r j) + m * rk_layer r i j (K _) - H.trunc k l +
      H.trunc k (show i ≤ m by omega) + H.trunc k' (show j ≤ m by omega)
  have lower {i j m} (pos : 0 < j) (l : i + j ≤ m) : lo j ≤ m * rk (A i j (H.T m)) := by
    have := rk_tors_le (stable_down (n := i) (.refl _) (st (i + j) (H.T m))) j
    rw [eq, inf_eq_left.2 (map_le_tors p inf_le_right)] at this
    exact le_of_mul_le_mul_left (by linear_combination size l + (m : ℝ) * this) (Nat.cast_pos.2 pos)
  have upper {i m} (pos : 0 < i) (l : 3 * i ≤ m) : m * rk (A i (2 * i) (H.T m)) ≤ hi i := by
    let r := (H.T m).act ϖ
    have e : i + 2 * i = 3 * i := by omega
    have a := le_rk_tors (st (i + 2 * i) (H.T m)) (le_refl i)
    have b := rk_down r i ((K _ ⊓ tors r (i + 2 * i)).map p)
    have d := rk_exact p (K _ ⊓ tors r (3 * i))
    have s := size (e.trans_le l)
    have u := H.trunc k l
    have v := H.trunc k' l
    rw [eq, e] at a b; rw [inf_right_comm] at d; push_cast at s u v
    exact le_of_mul_le_mul_left (by linear_combination (m : ℝ) * a + m * b + m * d + s + u - v - 3 * i * rk_exact p (K (H.T (3 * i)))) (Nat.cast_pos.2 pos)
  have self {i j m} (pos : 0 < m) (e : i + j = m) : layer ϖ i _ ((K (H.T m)).map p) = A i j (H.T m) := by
    simp only [A, ← eq, e, H.tors_self pos, inf_top_eq, layer]
  have mul n (p : 0 < n) : Tendsto (fun i : ℕ => n * i) atTop atTop := tendsto_id.const_mul_atTop' p
  have t₀ : Tendsto (fun i => rk ((K (H.T (3 * i))).map p)) atTop (𝓝 (c - c')) :=
    ((t.sub t').comp (mul 3 three_pos)).congr fun _ => sub_eq_of_eq_add' (rk_exact ..).symm
  have t₁ : Tendsto lo atTop (𝓝 (c - c')) := t'.const_sub c
  have t₂ := t₁.comp (mul 2 two_pos)
  have t₃ : Tendsto hi atTop (𝓝 (c - c')) := ((t₀.const_mul 3).sub (t₂.const_mul 2)).trans_eq (by ring_nf)
  have mono {i i' j j'} (a : i' ≤ i) (b : j ≤ j') (T) : A i j T ≤ A i' j' T := by dsimp [A, S]; gcongr; exact down_anti (H.stable k.formula _) a
  have mid : ∀ᶠ i in atTop, (3 * i : ℕ) * rk (layer ϖ i _ ((K (H.T (3 * i))).map p)) ≤ hi i :=
    (eventually_gt_atTop 0).mono fun i p => by rw [self (j := 2 * i) (by omega) (by omega)]; exact upper p le_rfl
  refine ⟨_, t₀, tendsto_of_tendsto_of_tendsto_of_le_of_le' t₂ t₃ ((eventually_gt_atTop 0).mono fun i _ => ?_) mid,
    tendsto_of_tendsto_of_tendsto_of_le_of_le' t₁ t₃ ((eventually_gt_atTop 0).mono fun i _ => ?_) (mid.mono fun i => le_trans ?_), fun ε pos => ?_⟩
  · rw [self (j := 2 * i)]; apply lower (j := 2 * i); all_goals omega
  · rw [self (j := i)]; apply lower; all_goals omega
  · unfold layer; gcongr; exact down_anti (H.stable y _) (by omega)
  have small := t₃.eventually (gt_mem_nhds (lt_add_of_pos_right _ pos))
  obtain ⟨n, n0, a, b⟩ := ((eventually_gt_atTop 0).and (small.and (t₂.eventually (lt_mem_nhds (sub_lt_self _ pos))))).exists
  refine ⟨μ ⊕ μ, inferInstance, _, p.comp .snd, _, (((k.comap .fst).inf (.each (a := ϖ ^ n) trivial)).inf (.comap (p.comp .snd) (.tors (ϖ := ϖ) (n := 1)))).inf
    (.tors (ϖ := ϖ) (n := n + 2 * n)), fun _ => inf_le_right, ?_⟩
  filter_upwards [small, eventually_ge_atTop n] with i s l
  generalize e : Lin.Sub.map (L := (H.T (3 * i)).N) (p.comp (Mat.snd : Mat (μ ⊕ μ) μ)) _ = B
  obtain rfl : B = A n (2 * n) (H.T (3 * i)) := by
    simp only [← e, A, ← eq]; ext v
    simp only [Lin.Sub.mem_map, (Equiv.sumArrowEquivProdArrow μ μ _).symm.surjective.exists]
    simp [Equiv.sumArrowEquivProdArrow, mem_down, Lin.Map.mem_graph, mem_tors (n := n + 2 * n), -Lin.Sub.mem_map]
    constructor
    · rintro ⟨u, w, ⟨⟨⟨m, (rfl : _ = w)⟩, o⟩, z, -⟩, rfl⟩; exact ⟨⟨_, ⟨u, ⟨m, mem_tors.2 z⟩, rfl⟩, by simp⟩, o⟩
    · rintro ⟨⟨_, ⟨u, ⟨m, z⟩, rfl⟩, rfl⟩, o⟩
      exact ⟨u, _, ⟨⟨⟨m, rfl⟩, by simpa using o⟩, mem_tors.1 z, mem_tors.1 (stable_tors (.self_pow _ n) _ z)⟩, by simp⟩
  refine ⟨(upper n0 (by omega)).trans a.le, ?_⟩
  rw [self (j := 2 * i) (by omega) (by omega), exc]
  have := rk_mono (le_inf (mono (le_refl i) (show 2 * n ≤ 2 * i by omega) (H.T (3 * i))) (mono l (le_refl (2 * n)) _))
  have b : c - c' - ε ≤ lo (2 * n) := b.le
  linear_combination ((3 * i : ℕ) : ℝ) * (this + rk_sup_add_inf (A i (2 * i) (H.T (3 * i))) (A n (2 * n) _)) + upper (i := i) (by omega) le_rfl + s.le + b +
    lower (i := i) (j := 2 * n) (m := 3 * i) (by omega) (by omega)

variable {H}

theorem Last.tens_le (last : H.Last) (u : (𝒰 : Filter ℕ) ≤ atTop) (y : IsFormula .univ Y) {Z : ∀ i, (H.T (3 * i)).N.Sub α}
    (st : ∀ i a, SteinbergRankThree.Bundles.DeFinettiTheory.stable ((H.T (3 * i)).act a) (Z i)) (a : Tendsto (fun i => rk (Y (H.T (3 * i)))) 𝒰 (𝓝 x))
    (low : Tendsto (fun i => (3 * i : ℕ) * rk (layer ϖ i _ (Z i))) atTop (𝓝 w))
    (high : Tendsto (fun i => (3 * i : ℕ) * rk (layer ϖ (i + i) _ (Z i))) atTop (𝓝 w))
    (h : Tendsto (fun i => (3 * i : ℕ) * rk ((layer ϖ i _ (Y _)).tens (layer ϖ i _ (Z i)))) 𝒰 (𝓝 t)) : t ≤ x * w := by
  obtain ⟨_, b, -, -, near⟩ := H.exists_layers y
  obtain rfl := tendsto_nhds_unique a (b.mono_left u)
  have w0 : 0 ≤ w := ge_of_tendsto' low fun i => mul_nonneg (Nat.cast_nonneg _) (rk_nonneg _)
  refine ge_of_tendsto (x := 𝓝[>] 0) (f := fun ε : ℝ => x * w + (w + 1 + 2 * Nat.card α) * ε)
    (tendsto_nhdsWithin_of_tendsto_nhds (Continuous.tendsto' (by fun_prop) _ _ (by simp))) (eventually_nhdsWithin_of_forall fun ε pos => ?_)
  obtain ⟨μ, _, L, q, d, k, b, near⟩ := near ε pos
  let C i := down ((H.T (3 * i)).act ϖ) i (Z i) ⊓ tors ((H.T (3 * i)).act ϖ) (i + 1)
  refine le_of_tendsto h ?_
  filter_upwards [u near, last.cut u (m := (3 * ·)) (C := C) (w := w) (u ((eventually_gt_atTop 0).mono (by omega)))
    (fun i a => Class.inf _ (stable_down ((H.central a).map _) (st i a)) (stable_tors ((H.central a).map _))) (fun _ => inf_le_right)
    (by simpa only [C, tors_inf (Nat.le_add_left 1 _)] using! low.mono_left u)
    (by simpa only [C, down_inf_tors, down_down] using! high.mono_left u) k b q pos] with i ⟨r, e⟩ c
  have : rk ((layer ϖ i _ (Y _)).tens (layer ϖ i _ (Z i))) ≤ rk (((L _).map q).tens (C i)) + Nat.card α * exc (layer ϖ i _ (Y (H.T (3 * i)))) ((L _).map q) := by
    have l : layer ϖ i _ (Z i) ≤ C i := inf_le_inf_left _ (tors_mono (by omega))
    refine (rk_le_rk_add_excess _ (((L _).map q).tens (C i))).trans (add_le_add le_rfl ((excess_inf_inf ..).trans ?_))
    simp [excess_eq_zero₂.2 l]
  linear_combination ((3 * i : ℕ) : ℝ) * this + c.le + w * r + (Nat.card α : ℝ) * e

end Tower
end SteinbergForms.Absolute.Valued
