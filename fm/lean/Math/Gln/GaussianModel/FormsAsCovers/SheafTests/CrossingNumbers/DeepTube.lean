import Gln.GaussianModel.FormsAsCovers.SheafTests.CrossingNumbers.SignedRestrictions
import Gln.GaussianModel.FormsAsCovers.SheafTests.Main

noncomputable section
namespace FormsAsCovers.Tests.Patch
open Filter Space Sheaves Finset
open MvPolynomial (X C)
variable {P Λ Λ₀ : Type} [PseudoMetricSpace Λ] [PseudoMetricSpace Λ₀] {k : ℕ} {Y : Space P} (π : Patch Y k Λ) (π₀ : Patch Y k Λ₀)
  {w v ψ : Weight Λ} {w₀ : Weight Λ₀} {B D S Z u z α β : P → ℝ} {i j : Fin k} (far : ∀ T : Sheaves P, (T.Ob → ℝ) → T.Ob → ℝ)

theorem exists_weight_le (w : Weight Λ) : ∃ c, 0 ≤ c ∧ ∀ p, 0 < π.e p → |w (π.label p)| ≤ c :=
  let ⟨_, h, m⟩ := π.isLabel.compact
  let ⟨c, l⟩ := h.exists_bound_of_continuousOn w.continuous.continuousOn
  ⟨|c|, abs_nonneg c, fun p e => (l _ (m p e)).trans (le_abs_self c)⟩

theorem weigh_below (w : Weight Λ) (b : Below u π.e) (h : Below u z) : Below (weigh π.label w u) z := by
  obtain ⟨c, hc, l⟩ := π.exists_weight_le w
  obtain ⟨_, -, b⟩ := b
  refine .trans (v := |u|) ⟨c, hc, fun p => ?_⟩ (h.mono (by simp))
  obtain e | e := (π.isLabel.nonneg p).eq_or_lt
  · simp [weigh, show u p = 0 by simpa [← e] using b p]
  · simpa [weigh] using mul_le_mul_of_nonneg_right (l p e) (abs_nonneg (u p))

theorem move_form (d : u ∈ Y.Div) (b : Below u π.e) (l : ∀ p, 0 < D p → D p ≤ π.e p) :
    Y.cls D (weigh π.label ψ u) * Y.toChow _ (π.form w i j) = Y.cls D u * Y.toChow _ (π.form (ψ * w) i j) := by
  have e (u) : weigh π.label (ψ * w) u = weigh π.label ψ (weigh π.label w u) := by ext; simp [weigh, mul_assoc]
  rw [← mk_X, ← mk_X, ← map_mul, ← map_mul, toChow_eq, form.eq_1 π (ψ * w), e, e]
  rw [mul_comm (X u)]
  have a := (π.isLabel.label_constant_weigh ψ (π.weigh_a w i) (π.weigh_below w (π.below_a i) (π.below_a i))).mul (geom (k - 1) (X (π.a i)) (-X (π.b j)))
  have a' := (π.isLabel.label_constant_weigh ψ (π.weigh_b w j) (π.weigh_below w (π.below_b j) (π.below_b j))).mul ((-X (π.b j)) ^ (k - 2))
  refine π.isLabel.null (((π.isLabel.label_constant_weigh ψ d b).mul (π.form w i j)).sub ((a.sub a').mul (X u))) l fun x => ⟨_, univ_mem, ?_⟩
  convert Ideal.zero_mem _
  rw [form]; ring

structure Meets (w₀ : Weight Λ₀) (v : Weight Λ) (Z D α β : P → ℝ) : Prop where
  cycle : ∀ᶠ T in Y.rich, ∀ i j a χ, T.IsTest (T.LiesOn Z) a χ → ∀ M, T.LiesOn D M → T.LiesOn (π₀.piece i j) M → far T χ M = T.op (π₀.form w₀ i j) χ M
  weight (p) : 0 < D p → w₀ (π₀.label p) = v (π.label p)
  full (p) : 0 < D p → D p ≤ π₀.e p
  le : ∃ c, 0 ≤ c ∧ ∀ p, 0 < D p → π₀.e p ≤ c * π.e p
  left (i : Fin k) : X (π₀.a i) + X α ∈ Y.null (D ⊓ (π₀.e - π₀.a i))
  right (i j : Fin k) : X (π₀.b j) - X β ∈ Y.null (D ⊓ π₀.piece i j)

variable {π π₀ far} in
theorem Meets.eventually (h : π.Meets π₀ far w₀ v Z D α β) (d : D ∈ Y.Div) (l : D ≤ Z ⊓ π.e) (w i j) :
    ∀ᶠ T in Y.rich, ∀ a χ, T.IsTest (T.LiesOn Z) a χ → T.Additive (T.LiesOn Z) (far T χ) → ∀ N, T.LiesOn D N →
      T.op (π.form w i j) (far T χ) N = T.op (geom k (-X α) (-X β) * π.form (v * w) i j) χ N := by
  have n₂ (i' j') : π.form w i j * π₀.form w₀ i' j' - geom k (-X α) (-X β) * π.form (v * w) i j ∈ Y.null (D ⊓ π₀.piece i' j') := by
    obtain ⟨c, hc, le⟩ := h.le
    have {u} (du : u ∈ Y.Div) (n : ∀ p, 0 ≤ u p) (b : ∀ p, u p ≤ π₀.e p) : Y.cls (D ⊓ π₀.piece i' j') (weigh π₀.label w₀ u) *
        Y.toChow _ (π.form w i j) = Y.cls _ u * Y.toChow _ (π.form (v * w) i j) := by
      have d' := inf_div du (Y.Div.smul_mem c π.isLabel.div)
      have b' : Below (u ⊓ c • π.e) π.e := ⟨c, hc, fun p => (abs_of_nonneg (le_min (n p) (mul_nonneg hc (π.isLabel.nonneg p)))).trans_le inf_le_right⟩
      have e (p) (s : 0 < (D ⊓ π₀.piece i' j') p) : (u ⊓ c • π.e) p = u p := min_eq_left ((b p).trans (le p (lt_min_iff.1 s).1))
      rw [← cls_congr e d' du, ← π.move_form (D := D ⊓ π₀.piece i' j') d' b' fun p _ => inf_le_left.trans ((l p).trans inf_le_right)]
      refine congrArg (· * _) (cls_congr (fun p s => ?_) (π₀.isLabel.weigh_div _ du (.of_le n b)) (π.isLabel.weigh_div _ d' b'))
      rw [weigh, weigh, e p s, h.weight p (lt_min_iff.1 s).1]
    have a := mem_null.1 (null_mono (D' := D ⊓ π₀.piece i' j') (h.left i') fun p _ => min_le_min le_rfl (sub_le_sub_left le_sup_left _))
    have b := mem_null.1 (h.right i' j')
    have g {R} [CommRing R] (x y : R) : geom k x y = y * y ^ (k - 2) + x * geom (k - 1) x y := by
      obtain ⟨m, e⟩ := Nat.exists_eq_add_of_le' π.two_le
      rw [e, geom_succ, pow_succ']; rfl
    simp only [map_add, map_sub, mk_X, sub_eq_zero, add_eq_zero_iff_eq_neg] at a b
    simp only [mem_null, form.eq_1 π₀, map_sub, map_mul, map_geom, map_neg, map_pow, mk_X, ← a, ← b]
    rw [g (R := Y.Chow _)]
    linear_combination geom (k - 1) (Y.cls _ (π₀.a i')) (-Y.cls (D ⊓ π₀.piece i' j') (π₀.b j')) * this (π₀.left.div i') (π₀.left.nonneg i') (π₀.left.le i') -
      (-Y.cls (D ⊓ π₀.piece i' j') (π₀.b j')) ^ (k - 2) * this (π₀.right.div j') (π₀.right.nonneg j') (π₀.right.le j')
  filter_upwards [eventually_cover (fun x : Fin k × Fin k => π₀.piece x.1 x.2) d (fun _ => π₀.piece_div _ _) 1
      fun p s => let ⟨i, j, e⟩ := π₀.exists_piece p; ⟨(i, j), by simpa [e] using h.full p s⟩, h.cycle,
    Filter.eventually_all.2 fun x : Fin k × Fin k => eventually_null (n₂ x.1 x.2) (inf_div d (π₀.piece_div _ _))] with T cover cycle n₂ a χ test add N n
  have on {N} (n : T.LiesOn D N) : T.LiesOn Z N := n.mono fun p _ => (l p).trans inf_le_left
  have on' {F} (N) (n : T.LiesOn (D ⊓ F) N) := on (n.mono fun _ _ => inf_le_left)
  refine sub_eq_zero.1 (cover _ ((((thick_liesOn Z).additive_op add _).sub ((thick_liesOn Z).additive_op test.additive _)).mono fun _ => on) ?_ N n)
  intro x N n
  rw [Pi.sub_apply, (thick_liesOn _).op_congr (fun N (n : T.LiesOn (D ⊓ π₀.piece x.1 x.2) N) =>
    cycle _ _ a χ test N (n.mono fun _ _ => inf_le_left) (n.mono fun _ _ => inf_le_right)) _ n, ← op_mul]
  simpa only [map_sub, LinearMap.sub_apply, Pi.sub_apply] using n₂ x (test.mono on') n

def Crosses (v w : Weight Λ) (Z z B S : P → ℝ) (i j : Fin k) : Prop :=
  ∀ᶠ T in Y.rich, ∀ a χ, T.IsTest (T.LiesOn Z) a χ → (∃ a, T.IsTest (T.LiesOn Z) a (far T χ)) → ∀ F : T.Formal z, F.In (T.LiesOn S) →
    F.signed B (T.op (π.form w i j) (far T χ)) = F.signed B (T.op (X (π.a i) ^ (k - 1) * π.form (v * w) i j) χ)

theorem crosses_of_sublattices {ι : Type} [SemilatticeSup ι] [OrderTop ι] [Fintype ι] [LocallyFiniteOrderTop ι] {r β : ι → P → ℝ} {ν : ι → ℤ}
    {J : Finset ι} {v : ι → Weight Λ} {Ω : P → ℝ} (big : Below z Ω) (d : S ∈ Y.Div) (l : S ≤ Z ⊓ π.piece i j) (dz : z ∈ Y.Div) (nz : 0 ≤ z)
    (flat : X z ∈ Y.null S) (b : B ∈ Y.small .univ Ω) (deep : ∀ p, 0 < S p → z p ≤ π.e p ∧ B p = ψ (π.label p) * z p)
    (sup : ∀ p, 0 < S p → ∀ x y, r (x ⊔ y) p = min (r x p) (r y p))
    (smith : ∀ x, ∃ (a : Fin k → P → ℝ) (c : Fin k → ℕ), ∑ y ∈ Ici x, ν y = ∑ i, c i ∧
      Y.IsMin S univ a (r ⊤) ∧ Y.IsMin S univ (fun i => a i + (c i : ℝ) • z) (r x))
    (dβ : ∀ x, β x ∈ Y.Div) (next : ∀ x ∈ J, ∀ p, 0 < S p → IsGreatest ((r · p) '' .Ioi x) (β x p))
    (top : X (π.a i) + X (r ⊤) ∈ Y.null S) (meets : ∀ x ∈ J, ∃ (π₀ : Patch Y k Λ) (w₀ : _), π.Meets π₀ far w₀ (v x) Z (S ⊓ (r x - β x)) (r x) (β x))
    (main : ∀ D ∈ Y.Div, ∀ c, 0 ≤ c → (∀ p, 0 < D p → 0 < S p ∧ D p ≤ c * |z p - ∑ x ∈ J, (r x p - β x p)|) →
      ∀ᶠ T in Y.rich, ∀ a χ, T.IsTest (T.LiesOn Z) a χ → ∀ M, T.LiesOn Z M → T.LiesOn D M → far T χ M = 0) :
    π.Crosses far (∑ x ∈ J, (ν x : ℝ) • v x) w Z Ω B S i j := by
  have le : S ≤ Z ⊓ π.e := l.trans (inf_le_inf_left _ (π.piece_le i j))
  have nz' := le_inf nz π.isLabel.nonneg
  have dz' := inf_div dz π.isLabel.div
  have be {u} (m : u ∈ Y.small .univ (z ⊓ π.e)) : Below u π.e := (mem_small.1 m).2.trans (.of_le nz' inf_le_right)
  have sm {u} (m : u ∈ Y.small .univ (z ⊓ π.e)) : weigh π.label ψ u ∈ Y.small .univ Ω :=
    mem_small.2 ⟨π.isLabel.weigh_div _ m.1 (be m), π.weigh_below _ (be m) ((mem_small.1 m).2.trans (.trans (.of_le nz' inf_le_left) big))⟩
  have R := isRel (z := Ω) d
  have one (x) (m : x ∈ J) : ∃ E ∈ Y.small .univ Ω, (∀ p, 0 < S p → E p = ψ (π.label p) * (r x p - β x p)) ∧
      (geom k (-X (r x)) (-X (β x)) * π.form (v x * w) i j) • Y.rel Ω S E = ((ν x : Poly P) * X (π.a i) ^ (k - 1) * π.form (v x * w) i j) • Y.rel Ω S B := by
    have swap {u u'} (a : u ∈ Y.small .univ (z ⊓ π.e)) (a' : u' ∈ Y.small .univ (z ⊓ π.e)) :
        (X u : Poly P) • π.form (v x * w) i j • Y.rel Ω S (weigh π.label ψ u') = π.form (ψ * (v x * w)) i j • (X u' : Poly P) • Y.rel Ω S u ∧ u ∈ Y.small .univ Ω := by
      have s := mem_small.2 ⟨a.1, (mem_small.1 a).2.trans (.trans (.of_le nz' inf_le_left) big)⟩
      rw [smul_comm, R.swap s (sm a'), ← mul_smul, ← mul_smul, mul_comm, mul_comm _ (X u')]
      exact ⟨R.smul_congr s (π.move_form a'.1 (be a') fun p _ => inf_le_left.trans ((le p).trans inf_le_right)), s⟩
    have : Y.IsRel S (Y.small .univ (z ⊓ π.e)) fun u => π.form (v x * w) i j • Y.rel Ω S (weigh π.label ψ u) := by
      refine ⟨fun a a' => ?_, fun a a' => ?_, fun {u ζ} a n => ?_⟩
      · rw [← smul_add, ← R.add (sm a) (sm a')]; congr; ext; simp [weigh, mul_add]
      · rw [(swap a a').1, (swap a' a).1, R.swap (swap a a').2 (swap a' a).2]
      · obtain ⟨c, hc, l⟩ := π.weigh_below (z := |u|) ψ (be a) ⟨1, zero_le_one, by simp⟩
        rw [smul_comm, R.null (sm a) (null_of_le n (c + 1) fun p s => ?_), smul_zero]
        simp only [Pi.inf_apply, Pi.abs_apply, lt_min_iff] at s l ⊢
        rw [mul_min_of_nonneg _ _ (by positivity)]
        exact min_le_min (by nlinarith) (by linarith [l p, abs_nonneg (u p)])
    obtain ⟨rel, h, e⟩ := this.extend dz' nz'
    have ez (p) (s : 0 < S p) : (z ⊓ π.e) p = z p := min_eq_left (deep p s).1
    have es : Y.small {p | 0 < S p} (z ⊓ π.e) = Y.small {p | 0 < S p} z := by ext; simp +contextual only [small, Set.mem_ofPred_eq, ez]
    have h' : Y.IsRel S (Y.small {p | 0 < S p} z) rel := es ▸ h
    obtain ⟨s, g⟩ := h'.mangoldt dz nz flat π.two_le sup smith (dβ x) (next x m)
    obtain ⟨E, a, eE⟩ := exists_mem_small_univ_eqOn (es ▸ s) dz' nz'
    have a' : E ∈ Y.small {p | 0 < S p} z := small_of_le s (zero_mem _) a.1 fun p s => by simp [eE p s]
    rw [gap, ← h'.congr a' s eE, ← h.congr (small_self dz' nz') (es ▸ small_self dz nz) ez, e _ a, e _ (small_self dz' nz'),
      R.congr (sm (small_self dz' nz')) b fun p s => by rw [weigh, ez p s, (deep p s).2]] at g
    refine ⟨_, sm a, fun p s => congrArg _ (eE p s), ?_⟩
    rw [mul_smul, g, ← Int.cast_smul_eq_zsmul (Poly P), ← mul_smul, ← mul_smul]
    have t := mem_null.1 (null_inf (F := |B|) top)
    exact R.smul_congr b (by simp only [map_add, mk_X, add_eq_zero_iff_eq_neg] at t; simp [t])
  choose! E sE eE gE using one
  have total : (∑ x ∈ J, (ν x : Poly P) * X (π.a i) ^ (k - 1) * π.form (v x * w) i j) • Y.rel Ω S B =
      (X (π.a i) ^ (k - 1) * π.form ((∑ x ∈ J, (ν x : ℝ) • v x) * w) i j) • Y.rel Ω S B := R.smul_congr b <| by
    let f : Weight Λ →+ Y.Chow (S ⊓ |B|) := .mk' (fun v => Y.toChow _ (π.form (v * w) i j)) fun a b => by
      simpa [add_mul] using toChow_eq.2 (π.form_linear (D := S ⊓ |B|) (i := i) (j := j) (w := a * w) (w' := b * w) 1 1)
    rw [map_mul]; change _ = _ * f _
    simp only [map_sum, Int.cast_smul_eq_zsmul, map_zsmul, mul_sum]
    exact sum_congr rfl fun x _ => by simp [f]; ring
  obtain ⟨c, hc, hψ⟩ := π.exists_weight_le ψ
  replace hψ (p) (s : 0 < S p) := hψ p (s.trans_le ((le p).trans inf_le_right))
  have rest := sub_mem b (sum_mem sE)
  have van := main (S ⊓ |B - ∑ x ∈ J, E x|) (inf_div d (sup_div rest.1 (neg_mem rest.1))) c hc fun p s => by
    replace s := (lt_min_iff.1 s).1
    refine ⟨s, inf_le_right.trans ?_⟩
    rw [Pi.abs_apply, Pi.sub_apply, Finset.sum_apply, sum_congr rfl fun x m => eE x m p s, (deep p s).2, ← mul_sum, ← mul_sub, abs_mul]
    exact mul_le_mul_of_nonneg_right (hψ p s) (abs_nonneg _)
  have dr (x) : r x ∈ Y.Div := let ⟨_, _, _, _, m⟩ := smith x; m.div
  filter_upwards [van, eventually_signed_congr d rest, eventually_signed_sum (S := S) J sE rest, smul_rel_eq.1 total,
    J.eventually_all.2 fun x m => (smul_rel_eq.1 (gE x m)).and <| (eventually_signed_congr d (sE x m)).and <|
      (meets x m).choose_spec.choose_spec.eventually (inf_div d (sub_mem (dr x) (dβ x))) (inf_le_left.trans le) w i j]
    with T van con sum total each a χ test ⟨_, add, _, _⟩ F f
  have on (N) (n : T.LiesOn S N) : T.LiesOn Z N := n.mono fun p _ => (l p).trans inf_le_left
  replace sum := sum F f _ ((thick_liesOn S).additive_op (add.mono on) (π.form w i j))
  rw [add_sub_cancel, con F f _ (T.op (π.form w i j) 0) fun N => (thick_liesOn _).op_congr (fun N n =>
    van a χ test N (on N (n.mono fun _ _ => inf_le_left)) n) _] at sum
  simp only [sum, ← total F f a χ (test.mono on), map_zero, add_zero, map_sum, LinearMap.sum_apply]
  refine sum_congr rfl fun x m => ((each x m).2.1 F f _ _ fun N n => (each x m).2.2 a χ test add N ?_).trans ((each x m).1 F f a χ (test.mono on))
  refine n.of_le (c + 1) fun p s => ?_
  replace s := (lt_min_iff.1 s).1
  obtain ⟨y, lt, e⟩ := (next x m p s).1
  have : 0 ≤ r x p - β x p := by simpa [← e, le_of_lt lt] using sup p s x y
  simp only [Pi.inf_apply, Pi.abs_apply, Pi.sub_apply, eE x m p s, abs_mul, abs_of_nonneg this]
  rw [mul_min_of_nonneg _ _ (by positivity)]
  exact min_le_min (by nlinarith) (by nlinarith [hψ p s])

end FormsAsCovers.Tests.Patch
