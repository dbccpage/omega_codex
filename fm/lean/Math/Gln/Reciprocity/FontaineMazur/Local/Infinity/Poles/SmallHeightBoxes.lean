import Gln.Reciprocity.FontaineMazur.Local.Infinity.Poles.Ideals
import Gln.Reciprocity.FontaineMazur.Local.Infinity.SharpBoxes
import Gln.Reciprocity.FontaineMazur.Local.Lattice.Generation
import Gln.Reciprocity.FontaineMazur.Local.Lattice.RealDigitAction

noncomputable section

open Real Filter CatZeroCone EuclideanCone FontaineMazurTheory.Fine FontaineMazurTheory.Fine.Scale FontaineMazurTheory.Traces FontaineMazurTheory.Local.Lattice
open FontaineMazurTheory.Local.Lattice.Generation (meanScale)
open scoped NNReal RealInnerProductSpace

namespace FontaineMazurTheory.Local.Infinity.Poles

variable {Λ : DepthSpace} {G : Ground Λ} [Registers G] {I J : Type} {S : Scale I}

section Numbers

variable {n : I → ℕ}

variable (S n) in
class IsLength : Prop where
  bounded : S.Bounded fun i => n i

theorem IsLength.of_le (h : IsLength S n) (c : ℕ) {m : I → ℕ} (le : ∀ i, m i ≤ c * (n i + 1)) : IsLength S m :=
  ⟨((h.1.add (S.small_const 1).bounded).const_mul c).mono fun i => mod_cast le i⟩

instance [h : IsLength S n] (c : ℕ) : IsLength S fun i => c * n i := ⟨by simpa using h.1.const_mul c⟩

instance [h : IsLength S n] : IsLength S fun i => n i + 1 := h.of_le 1 (by simp)

theorem log_card_ball (n : ℕ) : log (Nat.card (Ball n)) = n * log 2 := by simp

instance [h : IsLength S n] : S.Moderate fun i => Ball (n i) :=
  ⟨inferInstance, (h.1.const_mul (log 2)).mono fun i => by rw [log_card_ball, mul_comm]⟩

instance [h : IsLength S n] {B : Boxes.Base} : S.Moderate fun i => Res B (n i) :=
  ⟨inferInstance, (h.1.const_mul B.unit B.unit_pos.le).mono fun i => by rw [log_card_res, mul_comm]⟩

instance : S.Moderate fun _ => ZMod 1 := moderate_const

instance : BoundedPrimes fun i => Ball (n i) :=
  BoundedPrimes.of_dvd (A := fun _ : I => ZMod 2) inferInstance fun i => ⟨n i, by simp⟩

instance {B : Boxes.Base} : BoundedPrimes fun i => Res B (n i) :=
  BoundedPrimes.of_dvd (A := fun _ : I => Res B 1) inferInstance fun i => ⟨n i, dvd_of_eq <| Nat.cast_injective (R := ℝ) <|
    log_injOn_pos (Set.mem_Ioi.2 (Nat.cast_pos.2 Nat.card_pos)) (Set.mem_Ioi.2 (Nat.cast_pos.2 (pow_pos Nat.card_pos _))) <| by
      rw [Nat.cast_pow, log_pow, log_card_res, log_card_res]; simp⟩

instance {ι : Type} [Finite ι] {A : I → Type} [BoundedPrimes A] : BoundedPrimes fun i => Matrix ι ι (A i) :=
  inferInstanceAs (BoundedPrimes fun i => ι → ι → A i)

theorem isAlmostHom_val (n : I → ℕ) [∀ i, NeZero (n i)] : S.IsAlmostHom fun i (k : ZMod (n i)) => (k.val : ℤ) :=
  ⟨⟨((hasSmallRange_of_finite fun i (x : ZMod (n i) × ZMod (n i)) => decide (x.1.val + x.2.val < n i)).map
    fun i b => if b then 0 else -(n i : ℤ)).of_eq fun i x => by
      have := @ZMod.val_add_of_lt _ x.1 x.2
      have := @ZMod.val_add_val_of_le _ _ x.1 x.2
      simp only [decide_eq_true_eq]; split_ifs <;> omega⟩⟩

theorem small_of_cases {f : I → ℝ} (p : I → Prop) (h : (S.comap Subtype.val).Small fun i : {i // p i} => f i)
    (k : (S.comap Subtype.val).Small fun i : {i // ¬p i} => f i) : S.Small f :=
  have ⟨_, a, la⟩ := h
  have ⟨_, b, lb⟩ := k
  (a.max b).mono fun i => (em (p i)).elim (fun e => le_max_of_le_left (la ⟨i, e⟩)) fun e => le_max_of_le_right (lb ⟨i, e⟩)

end Numbers

section Low

variable {A B C : I → Type} [∀ i, Finite (A i)] [∀ i, Nonempty (A i)] [∀ i, Finite (B i)] [∀ i, Nonempty (B i)]
  [∀ i, Finite (C i)] [∀ i, Nonempty (C i)] {a b : ∀ i, G.points.Point (A i)} {c : ∀ i, G.points.Point (B i)} {u u' : I → ℝ}

theorem htLE_sum {A B : Type} [Finite A] [Nonempty A] [Finite B] [Nonempty B] {x : G.points.Point A} {y : G.points.Point B} {h k : ℝ}
    (hx : HtLE x.filt h) (hy : HtLE y.filt k) : HtLE (G.points.sum x y).filt (h + k) := by
  rw [← Registers.Point.read_std, Registers.Point.sum_read]
  exact (hx.filt (G.perm _)).coneAdd (hy.filt (G.perm _))

theorem isLow_of_zero (h : ∀ i, HtLE (a i).filt 0) : IsLow S a u := fun _ => ⟨a, short_of_eq fun _ => rfl, fun i => (h i).mono (exp_pos _).le⟩

theorem IsLow.exists_le (h : IsLow S a u) {t : I → ℝ} (pos : ∀ i, 0 < t i) (deep : S.Small fun i => u i - log (t i)) :
    ∃ a' : ∀ i, G.points.Point (A i), (S.Short fun i => dist (a i) (a' i)) ∧ ∀ i, HtLE (a' i).filt (t i) := by
  simpa only [sub_sub_cancel, exp_log (pos _)] using h deep

theorem IsLow.mono (h : IsLow S a u) (le : S.Small fun i => u i - u' i) : IsLow S a u' := fun hc =>
  h.exists_le (fun _ => exp_pos _) ((le.add hc).mono fun i => by rw [log_exp]; linarith)

theorem IsLow.neg_sum (h : IsLow S c u) : IsLow S (fun i => G.points.sum (G.points.neg (A i)) (c i)) u := fun hc =>
  have ⟨c', near, ht⟩ := h hc
  ⟨fun i => G.points.sum (G.points.neg (A i)) (c' i), near.of_dist_le fun _ => (G.points.dist_sum_right ..).le,
    fun i => (htLE_sum htLE_neg (ht i)).mono (zero_add _).le⟩

theorem IsLow.sum_pair (ha : IsLow S a u) (hb : IsLow S b u) (ba : S.Bounded fun i => ‖a i‖ ^ 2) (bb : S.Bounded fun i => ‖b i‖ ^ 2)
    {V : I → Type} [∀ i, Fintype (V i)] {d : ∀ i, V i → Λ} (h : ∀ i, Depth.Apart Finset.univ (d i)) (each : ∀ i k, 0 < d i k)
    (pos : ∀ i, 0 < totalSize (d i)) (deep : S.Small fun i => u i - log (totalSize (d i))) :
    S.Small fun i => ∑ k, share (d i) k * ((G.pairingAt (d i k)).pair (a i) (b i) - ⟪a i, b i⟫) := by
  obtain ⟨a', na, ta⟩ := ha.exists_le pos deep
  obtain ⟨b', nb, tb⟩ := hb.exists_le pos deep
  have ba' := na.dist_symm.bounded_norm_sq ba
  refine (((S.small_const 1).add ((S.short_const 2).mul ba')).add (((na.mul bb).add (nb.mul ba')).const_mul 2)).mono fun i => ?_
  have close (β : G.points.Pairing) : |β.pair (a i) (b i) - β.pair (a' i) (b' i)| ≤ dist (a i) (a' i) * ‖b i‖ + dist (b i) (b' i) * ‖a' i‖ := by
    grw [abs_sub_le _ (β.pair (a' i) (b i)), β.abs_pair_sub_le_left, β.abs_pair_sub_le_right]; linarith
  have main : ∑ k, share (d i) k * ((G.pairingAt (d i k)).pair (a' i) (b' i) - ⟪a' i, b' i⟫) ≤ 1 + 2 * ‖a' i‖ := by
    have root : √(totalSize (d i) * (2 * totalSize (d i))) ≤ 2 * totalSize (d i) := (sqrt_le_left (by linarith [pos i])).2 (by nlinarith [pos i])
    simp only [share, div_mul_eq_mul_div, ← Finset.sum_div]
    rw [div_le_iff₀ (pos i)]
    refine le_trans (le_of_eq (Finset.sum_congr rfl fun k _ => ?_)) ((sum_pairing_sub_le_of_htLE (h i) (ta i) (tb i)).trans ?_)
    · rw [Ground.pairingAt_pair (each i k), mul_sub, mul_div_cancel₀ _ (size_pos (each i k)).ne']; rfl
    · change _ + ‖a' i‖ * √(totalSize (d i) * _) ≤ _
      linarith [mul_le_mul_of_nonneg_left root (EuclideanCone.norm_nonneg (a' i))]
  grw [← main, ← sub_le_iff_le_add', ← Finset.sum_sub_distrib]
  simp only [← mul_sub]
  have inner := close G.points.innerPairing
  simp only [Points.innerPairing_pair] at inner
  exact sum_share_mul_le (h i) (by linarith [(abs_nonneg _).trans inner]) fun k => by
    linarith [(abs_le.1 inner).1, (abs_le.1 (close (G.pairingAt (d i k)))).2]

theorem IsLow.pair (ha : IsLow S a u) (hb : IsLow S b u) (ba : S.Bounded fun i => ‖a i‖ ^ 2) (bb : S.Bounded fun i => ‖b i‖ ^ 2)
    {δ : I → Λ} (pos : ∀ i, 0 < δ i) (deep : S.Small fun i => u i - log (size (δ i))) :
    S.Small fun i => (G.pairingAt (δ i)).pair (a i) (b i) - ⟪a i, b i⟫ := by
  simpa [share, totalSize, (size_pos (pos _)).ne'] using ha.sum_pair hb ba bb (d := fun i (_ : Unit) => δ i)
    (fun i => ⟨fun _ _ => (pos i).le, by simp⟩) (fun i _ => pos i) (fun i => by simpa [totalSize] using size_pos (pos i))
    (by simpa [totalSize] using deep)

end Low

theorem bary_const {V A : Type} [Fintype V] [Finite A] [Nonempty A] {d : V → Λ} (h : Depth.Apart Finset.univ d) (pos : 0 < totalSize d)
    {x : G.points.Point A} (ht : HtLE x.filt 0) : bary h (fun _ => x) = x := by
  have norm := dist_bary_le h (z := fun _ => x) (z' := fun _ => 0) dist_nonneg fun _ => le_rfl
  rw [bary_zero, ← EuclideanCone.norm_def, ← EuclideanCone.norm_def] at norm
  have inner := le_inner_bary h (z := fun _ => x) pos ht fun _ _ => (EuclideanCone.inner_self x).ge
  refine (dist_eq_zero.1 (sq_nonpos_iff _ |>.1 ?_)).symm
  rw [EuclideanCone.dist_sq_eq]
  linarith [pow_le_pow_left₀ (EuclideanCone.norm_nonneg _) norm 2]

def graphOn (P : Points) {A B : Type} [Finite A] [Nonempty A] [AddCommGroup B] [Finite B] (θ : A → B) (c : P.Point A) : P.Point (A × B) :=
  P.sum c (P.neg B) ∔ P.graphOf θ ∔ P.whole _

variable {A B : I → Type} [∀ i, AddCommGroup (A i)] [∀ i, Finite (A i)] [∀ i, AddCommGroup (B i)] [∀ i, Finite (B i)]
  [mA : S.Moderate A] [mB : S.Moderate B] {θ : ∀ i, A i → B i}

section Graph

variable {P : I → Points} {β : ∀ i, (P i).Pairing} [∀ i, (β i).IsLocal] {c : ∀ i, (P i).Point (A i)} {z : ∀ i, (P i).Point (B i)}
  (hθ : S.IsAlmostHom θ)
include hθ

theorem span_graph [S.IsCrudeSubgroup₂ c] (E : Elements S β) :
    (E.group fun i => (P i).sum (c i) ((P i).neg (B i))) ⊔ (E.group fun i => (P i).graphOf (θ i)) = ⊤ :=
  eq_top_iff.2 <| E.forall_pair.2 fun x y _ => AddSubgroup.mem_sup.2
    ⟨E.pair 0 (y - E.inducedElementHom θ x), by simp, E.pair x (E.inducedElementHom θ x), by simp [E.group_graphOf hθ], by simp⟩

theorem isMeet_graphOn (h : S.IsSharp c) : IsMeet S (fun i => (P i).sum (c i) ((P i).neg (B i))) (fun i => (P i).graphOf (θ i))
    fun i => graphOn (P i) (θ i) (c i) :=
  have := h.1
  isMeet (sharp_sum h sharp_neg) hθ.represents_graph.isSharp (span_graph hθ)

theorem mem_graphOn (h : S.IsSharp c) (E : Elements S β) {x y} :
    (E.pair x y ∈ E.group fun i => graphOn (P i) (θ i) (c i)) ↔ x ∈ E.group c ∧ E.inducedElementHom θ x = y := by
  have := h.1; have := (hθ.represents_graph (P := P)).isCrudeSubgroup
  simp [(isMeet_graphOn hθ h).group_eq E (span_graph hθ E), E.group_graphOf hθ]

theorem graphOn_le_iff (h : S.IsSharp c) (k : S.IsCrudeSubgroup₂ z) (E : Elements S β) :
    ((E.group fun i => graphOn (P i) (θ i) (c i)) ≤ E.group fun i => (P i).sum ((P i).neg _) (z i)) ↔ ∀ x ∈ E.group c, E.inducedElementHom θ x ∈ E.group z := by
  simp [SetLike.le_def, E.forall_pair, mem_graphOn hθ h]

theorem dim_comap_almostHomMap (k : S.IsCrudeSubgroup₂ z) (E : Elements S β) :
    E.dim ((E.group z).comap (E.inducedElementHom θ)) = E.value fun i => (β i).pair ((P i).graphOf (θ i)) ((P i).sum ((P i).neg _) (z i)) := by
  rw [← hθ.represents_graph.isSharp.dim_inf, E.group_graphOf hθ, ← E.dim_graph_inf _ (E.inducedElementHom θ)]
  congr 1; ext x; simp +contextual

theorem almostHomMap_mem_of_within {L} (r : S.Represents z L) (w : S.Within θ L) (E : Elements S β) (x) : E.inducedElementHom θ x ∈ E.group z :=
  represents_neg.inducedElementHom_mem_of_represents r hθ (w.comp fun _ => Subtype.val) (by simp)

theorem almostHomMap_mem_of_dvd {L} (r : S.Represents z L) {p : I → ℕ} [∀ i, NeZero (p i)] (hp : S.Bounded fun i => log (p i))
    {f : ∀ i, A i → ℕ} (hf : S.IsAlmostHom fun i x => (f i x : ℤ)) (b : ∀ i, B i)
    (w : S.Within (fun i x => θ i x - (f i x % p i) • b i) L) (E : Elements S β) {x}
    (zero : E.inducedElementHom (fun i x => (f i x : ZMod (p i))) x = 0) : E.inducedElementHom θ x ∈ E.group z := by
  have : S.Moderate fun i => ZMod (p i) := ⟨inferInstance, by simpa using hp⟩
  have f' : S.IsAlmostHom fun i x => (f i x : ZMod (p i)) := by simpa using (isAlmostHom fun i => Int.castAddHom (ZMod (p i))).comp hf
  have g : S.IsAlmostHom fun i (k : ZMod (p i)) => k.val • b i := by
    simpa only [zmultiplesHom_apply, natCast_zsmul] using (isAlmostHom fun i => zmultiplesHom _ (b i)).comp (isAlmostHom_val p)
  have := almostHomMap_mem_of_within (hθ.sub (g.comp f')) r (by simpa only [ZMod.val_natCast] using w) E x
  rwa [E.almostHomMap_sub hθ (g.comp f'), ← E.inducedElementHom_comp g f', zero, map_zero, sub_zero] at this

end Graph

theorem generate {V : I → Type} [∀ i, Fintype (V i)] {d : ∀ i, V i → Λ} (h : ∀ i, Depth.Apart Finset.univ (d i)) (pos : ∀ i, 0 < totalSize (d i))
    {s : ℕ} (hs : 0 < s) {z : ∀ i, V i → G.points.Point (B i)} (crude : (meanScale S h pos).IsCrudeSubgroup₂ (P := fun _ => G.points) fun j => z j.1 j.2)
    (whole : S.IsCrudeSubgroup₂ (P := fun _ => G.points) fun i => bary (h i) fun k => datum G.points s false (z i k))
    {c : ∀ i, G.points.Point (A i)} (box : S.IsSharp (P := fun _ => G.points) c) {u} (low : IsLow S c u)
    (deep : S.Small fun i => u i - log (totalSize (d i))) (hθ : S.IsAlmostHom θ)
    (each : ∀ E : Elements (meanScale S h pos) fun j => G.pairingAt ((s : ℝ) • d j.1 j.2),
      ∀ x ∈ E.group fun j => c j.1, E.inducedElementHom (fun j => θ j.1) x ∈ E.group fun j => z j.1 j.2)
    {β : I → G.points.Pairing} [∀ i, (β i).IsLocal] (E : Elements S (P := fun _ => G.points) β) :
    ∀ x ∈ E.group c, E.inducedElementHom θ x ∈ E.group fun i => bary (h i) fun k => datum G.points s false (z i k) := by
  obtain ⟨c', near, ht⟩ := low.exists_le pos deep
  have box' := Sharp.near box near
  have graph := (isMeet_graphOn hθ box').sharp
  have : (meanScale S h pos).Moderate fun j => A j.1 := mA.mean
  have : (meanScale S h pos).Moderate fun j => B j.1 := mB.mean
  have eq (P : Points) i (x : P.Point (B i)) : datum P s false (P.sum (P.neg (A i)) x) = P.sum (P.neg (A i)) (datum P s false x) := by
    simp [datum, ← Points.sum_whole, ← Points.sum_neg, Points.sum_coneAdd_sum, Points.smul_sum]
  rw [E.group_eq_of_dist box.1.self near, ← graphOn_le_iff hθ box' whole]
  refine Sharp.group_le graph inferInstance ?_ E
  simpa only [eq G.points, ← sum_bary, bary_const (h _) (pos _) htLE_neg] using
    Generation.upper h pos (z := fun i k => G.points.sum (G.points.neg (A i)) (z i k)) hs graph
      (fun i => ((htLE_sum (ht i) htLE_neg).coneAdd (noise_htLE_infoSubWhole _)).coneAdd htLE_whole)
      ((S.small_const 1).mono fun i => by simp [(pos i).ne']) (isCrudeSubgroup_neg.sum crude) fun E =>
      (graphOn_le_iff (hθ.pull Small.mean) (Sharp.pull box' _ Small.mean) crude E).2 <| by
        rw [← E.group_eq_of_dist (box.1.self.pull _ Small.mean) (Small.mean near)]; exact each E

end FontaineMazurTheory.Local.Infinity.Poles
