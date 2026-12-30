import Gln.GaussianModel.SteinbergForms.FilledFibre.Stokes.DivisorWeights
import Gln.GaussianModel.SteinbergForms.Leaf.Montel.Main
import Gln.GaussianModel.SteinbergForms.FilledFibre.Stokes.CousinProblem
import Gln.GaussianModel.SteinbergForms.FilledFibre.FractionOperators.Trivialisation
import Gln.GaussianModel.SteinbergForms.Leaf.PotentialTheory.Main

noncomputable section
namespace SteinbergForms.Filling.Stokes
open GaussianFoundations Maass RankTwoForms MeasureTheory MulOpposite Filter Topology Set SteinbergForms.Leaf SteinbergForms.Leaf.Setting
open SteinbergRankThree (Bop AdicField)
open SteinbergRankThree.Bop (Deep Small deep_zero_iff)
open SteinbergRankThree.Datum (ℓ)
open scoped NNReal Pointwise MatrixGroups
variable [SteinbergRankThree.Datum] {σ : Scale} {K : Lin} [Tensor K] [ValuedField K] [AdicField σ K] {m : ℕ} {Γ G : Type} [Group Γ] [Group G]
  [TopologicalSpace G] [MeasureSpace G] {L : Setting K (m + 1) Γ G} {A : Leaf.Annulus} {W : Walls m} {D E : Divisor (m + 1)} {Y U V : Set (Pt (m + 1))}
  {φ : Pt (m + 1) → ℝ} {S S' : L.Fun} {η r B C t θ μ : ℝ} {Z Z' O : Set G} {v w : Pt (m + 1) → ℝ≥0} {x c : Bop K} {q q' : Request A W}
open Potential (Slow around close exists_cover)

theorem commute_power (t) (x : Bop K) : Commute (Bop.power K t).1 x :=
  let ⟨_, _, o⟩ := x.exists_on; (Bop.on_power (K := K) ∅ t).commute o (empty_disjoint _)

theorem deep_iff_nnnorm_le_power : Deep t x ↔ ‖x‖₊ ≤ pw t := by rw [Deep, ← Potential.coe_power₂]; rfl

theorem _root_.SteinbergForms.Leaf.Setting.Fun.IsBoundedByPow.weaken (h : S.IsBoundedByPow Z Y v) (l : ∀ z ∈ Y, v z ≤ w z) : S.IsBoundedByPow Z Y w := h.mono inter_subset_left le_rfl l

theorem _root_.SteinbergForms.Leaf.Setting.Fun.IsBoundedByPow.onto (h : S.IsBoundedByPow Z Y w) (l : V ⊆ Y) (k : Z' ⊆ Z := by first | exact subset_rfl | exact subset_univ _) : S.IsBoundedByPow Z' V w :=
  h.mono (inter_subset_left.trans k) l fun _ _ => le_rfl

theorem le_sUnion {s : Set (Set (Pt (m + 1)))} (f : s.Finite) (c : ⋃₀ s ∈ around Y) (h : ∀ V ∈ s, S.IsBoundedByPow Z V w) : S.IsBoundedByPow Z Y w :=
  le_of_cover (t := f.toFinset) (by simpa using Potential.subset_of_around c) fun V i => (h V (by simpa using i)).onto inter_subset_right

theorem eventually_blob {N} (h : N ∈ close Y) : ∀ᶠ r in 𝓝 0, ∀ z ∈ Y, ∀ y ∈ blob z r, (z, y) ∈ N := by
  have := Potential.le_close (l := Potential.tight (m + 1) ⊓ 𝓟 {p | p.1 ∈ Y}) (mem_inf_of_right (mem_principal_self _)) (fun s g i a b l =>
    mem_inf_of_left ((Potential.tight_near i (zero_le.trans_lt l)).mono fun _ h =>
      ⟨fun k => (Rigid.lt_iff h).1 (k.trans_lt l), fun k => (Rigid.lt_iff h).2 (k.trans_lt l)⟩)) h
  obtain ⟨r, p, k⟩ := (Metric.nhds_basis_closedBall.comap _).mem_iff.1 (mem_inf_principal.1 this)
  exact (eventually_le_nhds p).mono fun _ l z i y j => k (a := (z, y)) (mem_closedBall_zero_iff.2 ((norm_sub_rev ..).trans_le (j.trans l))) i

theorem fine_around {P : Set (Pt (m + 1)) → Prop} (h : ∀ᶠ V in Potential.fine Y, P V) : ∀ᶠ U in Potential.fine Y, ∃ V ∈ around U, P V := by
  obtain ⟨N, n, h⟩ := Potential.fine_iff.1 h
  obtain ⟨M, i, M', j, k⟩ : ∃ M ∈ close Y, ∃ M' ∈ close univ, ∀ x y z, (x, y) ∈ M → (y, z) ∈ M' → (x, z) ∈ N := by
    refine Potential.close_induction (P := fun N => ∃ M ∈ close Y, ∃ M' ∈ close univ, ∀ x y z, (x, y) ∈ M → (y, z) ∈ M' → (x, z) ∈ N) n
      ⟨_, univ_mem, _, univ_mem, by simp⟩ ?_ ?_ fun s g i a b l => ?_
    · exact fun _ _ ⟨_, a, _, b, h⟩ ⟨_, c, _, d, k⟩ => ⟨_, inter_mem a c, _, inter_mem b d, fun _ _ _ x y => ⟨h _ _ _ x.1 y.1, k _ _ _ x.2 y.2⟩⟩
    · exact fun _ _ ⟨_, a, _, b, h⟩ l => ⟨_, inter_mem a Potential.close_mem, _, b, fun _ _ _ x y => l _ (h _ _ _ x.1 y) x.2⟩
    obtain ⟨c, u, v⟩ := exists_between l
    exact ⟨_, (Potential.close_poly i u).and (Potential.close_poly i v), _, (Potential.close_poly i u).and (Potential.close_poly i v),
      fun _ _ _ x y => ⟨fun h => y.2.1 (x.1.1 h).le, fun h => x.2.2 (y.1.2 h).le⟩⟩
  exact (Potential.fine_of i).mono fun U ⟨x, y, u⟩ => ⟨{z | (x, z) ∈ N}, mem_map.2 (mem_of_superset
    (inter_mem Potential.close_mem (Potential.close_mono (subset_univ U) j)) fun p a => k _ _ _ (u _ a.1) a.2), h x y _ fun _ => id⟩

theorem fine_near (h : Slow Y φ) (p : 0 < η) : ∀ᶠ V in Potential.fine Y, ∃ c, ∀ z ∈ V, φ z ∈ Icc (c - η) (c + η) := by
  have : Tendsto (fun p => φ p.2 - φ p.1) (close Y) (𝓝 0) := (tendsto_iff_ultrafilter ..).2 fun 𝒲 l => let ⟨_, a, b⟩ := h 𝒲 l; by simpa using b.sub a
  exact (Potential.fine_of (this (Icc_mem_nhds (neg_lt_zero.2 p) p))).mono fun _ ⟨x, _, k⟩ => ⟨φ x, fun z i =>
    ⟨by linarith [(k z i).1], by linarith [(k z i).2]⟩⟩

theorem exists_abs_le (b : Leaf.Bounded Y) (h : Slow Y φ) : ∃ C, ∀ z ∈ Y, |φ z| ≤ C := by
  obtain ⟨s, f, k, c, -⟩ := exists_cover b (fine_near h one_pos)
  obtain ⟨C, l⟩ := (f.eventually_all.2 fun V i => let ⟨c, k⟩ := (k V i).2; show ∀ᶠ C in atTop, ∀ z ∈ V, |φ z| ≤ C from
    (eventually_ge_atTop (|c| + 1)).mono (by grind)).exists
  exact ⟨C, fun z i => let ⟨V, i, j⟩ := Potential.subset_of_around c i; l V i z j⟩

theorem Interior.around (h : Interior A W Y) : ∃ V ∈ around Y, Interior A W V := by
  obtain ⟨μ, p, b, c, q, i⟩ := h
  obtain ⟨V, v, a⟩ := Potential.around_bounded b
  exact ⟨V ∩ A.zone (μ / 2) W (c / 2), inter_mem v ((Potential.around_base b (fun _ k => (i k).1) (half_lt_self p)).and (W.eventually_all.2 fun l j =>
    ((Potential.slow_wall b _ _).gt (fun _ k => (i k).2 l j) (half_lt_self q)).mono fun _ => le_of_lt)), _, half_pos p, a.bounded.subset inter_subset_left,
    _, half_pos q, inter_subset_right⟩

theorem slow_log (h : Slow Y w) (a : Above Y w) : Slow Y fun z => Potential.lg (w z) := by
  obtain ⟨c, p, l⟩ := a
  refine (h.map (Φ := fun x => Potential.lg (max (c / 2) x)) (.div_const (.log (by fun_prop) fun _ => by positivity) _)).congr ?_
  exact (h.gt l (half_lt_self p)).mono fun _ l => by rw [max_eq_right l.le]

theorem Interior.slow_low (h : Interior A W Y) (d : D ∈ poles W) : Slow Y (low · D) := by
  convert Finset.sum_induction (s := D.support) (fun l (z : Pt (m + 1)) => D l * Potential.lg (z.wall l.side l.form)) (Slow Y) (fun _ _ a b => a.map₂ b continuous_add)
    (.const 0) fun l i => (slow_log (Potential.slow_wall h.bounded _ _) (h.above (d i))).map (continuous_const_mul _)
  simp [low, Finsupp.linearCombination_apply, Finsupp.sum]

variable (L) in
theorem exists_blobs (h : Affinoid U) (k : V ∈ around U) (p : 0 < r) (e : 0 < η) (a b : ℝ) : ∃ s : Finset (Pt (m + 1)), ↑s ⊆ U ∧ ∀ (S : L.Fun) Z,
    S.Near V (fun _ => pw a) → S.IsBoundedByPow Z V (fun _ => pw b) → (∀ o ∈ s, S.IsBoundedByPow Z (blob o r) fun _ => pw a) → S.IsBoundedByPow Z U fun _ => pw (a - 2 * η) := by
  classical
  wlog l : b < a generalizing b
  · exact (this (a - 1) (by simp)).imp fun _ => .imp_right fun h S Z x y => h S Z x (y.weaken fun _ _ => negPower_anti (by linarith))
  obtain ⟨s, i, d⟩ := Potential.exists_balls h k p (div_pos e (sub_pos.2 l))
  have sub := Potential.subset_of_around k
  refine ⟨s, i, fun S Z ⟨χ, an, near⟩ big small => ?_⟩
  replace near : (S - χ).IsBoundedByPow Z V _ := near.onto le_rfl
  let T := V ∩ ⋃ o ∈ s, blob o r
  have x : χ.IsBoundedByPow Z T fun _ => pw a := by
    simpa using (le_of_cover (Ω := T) (t := s.image (blob · r)) (by simp [T]) (Finset.forall_mem_image.2 fun o i => (small o i).onto inter_subset_right)).sub
      (near.onto inter_subset_left)
  have y : χ.IsBoundedByPow Z V fun _ => pw b := by simpa using big.sub (near.weaken fun _ _ => negPower_anti l.le)
  have z : χ.IsBoundedByPow Z V fun z => pw (if z ∈ T then a else b) := ((x.weaken (by simp +contextual)).union
    ((y.onto (sdiff_subset (t := T))).weaken (by simp +contextual))).onto (by simp)
  suffices χ.IsBoundedByPow Z U fun _ => pw (a - 2 * η) by simpa using this.add ((near.onto sub).weaken fun _ _ => negPower_anti (by linarith))
  refine z.transfer an fun _ _ => ?_
  have t (a) := (continuous_const_add (pw a)).continuousWithinAt (s := Ioi 0) (x := 0) |>.eventually_le_const (u := pw (a - η)) (by simpa)
  obtain ⟨δ, o, u, v⟩ := (eventually_mem_nhdsWithin.and ((t a).and (t b))).exists
  refine ⟨δ, o, fun _ => .of_forall fun N f g w z j => le_trans ?_ (pow_le_pow_left₀ zero_le le_self_add N)⟩
  rw [negPower_pow]
  refine (Potential.le_rpow_iff.1 (d f ⟨_, g⟩ (-((a - η) * N)) (-((b - η) * N)) (by gcongr) (fun o i z j c => ?_) (fun z j => ?_) z j)).trans
    (negPower_anti (le_of_eq (by have := (sub_pos.2 l).ne'; field_simp; ring)))
  · grw [Potential.le_rpow_iff, neg_neg, ← negPower_pow, w z (sub j), ite_eq_left (show z ∈ T from ⟨sub j, mem_biUnion i c⟩), u]
  · grw [Potential.le_rpow_iff, neg_neg, ← negPower_pow, w z j]; gcongr; split; exacts [u.trans (negPower_anti (by linarith)), v]

variable (L) in
theorem Interior.spread (h : Interior A W Y) (o : IsOpen Z) (n : Z.Nonempty) (l : Z ⊆ L.window) : ∃ V, Interior A W V ∧ Y ⊆ V ∧ ∀ (S : L.Fun) w,
    (∀ γ : SL(m + 1, ℚ_[ℓ]), ∀ z ∈ Y, w (γ • z) = w z) → S.Invariant V w → S.IsBoundedByPow Z V w → S.IsBoundedByPow univ Y w := by
  have := L.topGroup
  obtain ⟨s, c⟩ := L.isCompact_window.elim_finite_subcover (L.toG · • Z) (fun _ => o.smul _) fun g _ =>
    let ⟨γ, i, _⟩ := (L.cocompact o n).choose_spec.2 g 1; mem_iUnion.2 ⟨γ⁻¹, by simpa [mem_inv_smul_set_iff]⟩
  obtain ⟨k, y, i⟩ := (h.eventually.and (s.eventually_all.2 fun γ _ => (h.smul (L.toSL γ)⁻¹).eventually)).exists
  refine ⟨_, interior_region k, y, fun S w inv a b => ?_⟩
  refine (s.sup_induction (p := (S.IsBoundedByPow · Y w)) (f := (L.toG · • Z)) (b.onto y bot_le) (fun _ a _ => a.union_left) fun γ j => ?_).mono
    (by simpa using subset_closure.trans c) le_rfl fun _ _ => le_rfl
  have u := subset_smul_set_iff.2 (i γ j)
  simpa using (((b.act γ).onto u).weaken fun z i => (inv _ z i).le).sub ((a γ).onto (subset_inter y u) (smul_set_mono l))

structure Good (q : Request A W) (D : Divisor (m + 1)) (B : ℝ) (S : L.Fun) : Prop where
  isSection : S.IsSection q.set q.depth
  le : S.IsBoundedByPow univ q.set (denominatorBound D B)

@[simps] def Request.add (q : Request A W) (t : ℝ) : Request A W := { q with depth := q.depth + t }

theorem Good.mono (h : Good q' D B S) (l : q ≤ q') : Good q D B S := ⟨h.1.mono l.1 l.2.1, h.2.onto l.1⟩

theorem Good.scale (h : Good (q.add (-t)) D B S) (d : Deep t x) : Good q D (B - t) (op x • S) :=
  ⟨h.1.smul (by simpa using deep_iff_nnnorm_le_power.1 d), (h.2.smul x).weaken fun _ _ => by grw [deep_iff_nnnorm_le_power.1 d]; simp [denominatorBound, sub_eq_add_neg, pw_add, mul_assoc]⟩

theorem Good.stable : Stable (Good (L := L) q D B) := by
  convert (Stable.isSection (L := L) q.set q.depth).and (.le univ q.set (denominatorBound D B)); exact ⟨fun h => ⟨h.1, h.2⟩, fun h => ⟨h.1, h.2⟩⟩

theorem Good.widen [Fence W] {q : Request A W} {S : L.Fun} (h : Good q D B S) (d : D ∈ poles W) (e : E ∈ poles W) (l : D ≤ E) (k : B ≤ C) : Good q E C S :=
  ⟨h.1, h.2.weaken fun _ i => by
    rw [q.interior.divisorWeight_eq_powNeg_of_interior d i, q.interior.divisorWeight_eq_powNeg_of_interior e i]; exact negPower_anti (sub_le_sub (low_anti (q.interior.log_ne i) d e l) k)⟩

theorem coarseBound_zero_eq_gauss_bound : denominatorBound D 0 = (gauss m).bound D 0 := by ext1; simp [denominatorBound]

theorem le_of_power_smul_le (h : (op (Bop.power K t).1 • S).IsBoundedByPow Z Y fun _ => pw (θ + t)) : S.IsBoundedByPow Z Y fun _ => pw θ := by
  simpa [smul_smul, ← op_mul] using (h.smul (Bop.power K t)⁻¹.1).weaken (w := fun _ => pw θ) fun _ _ => by grw [deep_iff_nnnorm_le_power.1 (.power_inv t)]; simp [← pw_add]

variable [m.AtLeastTwo] [Fence W] (L)

theorem extend (d : D ∈ poles W) (n : 0 ≤ D.deg) (B) (q : Request A W) (p : 0 < μ) (e : 0 < η) : ∃ r : Request A W, ∀ S : L.Fun, Good r D B S →
    ∀ r : Request A W, A.Inner μ W r.set → ∃ (x : Bop K) (S' : L.Fun), Shrinks x q.err ∧ Good r (D + η • border m) B S' ∧
      (S' - op x • S).IsBoundedByPow univ q.set fun _ => pw q.depth := by
  obtain ⟨μ', p', i⟩ := q.inner
  obtain ⟨ν, o, l⟩ := exists_margin (lt_min p p')
  rw [le_min_iff] at l
  obtain ⟨Y, θ, y, h⟩ := L.exists_extension (gauss m) Nat.AtLeastTwo.prop o (hasPoles d) n
    ((inner_shrink ν ν).2 (inner_mono i l.2)) (q.depth + B) q.pos
  refine ⟨Request.add ⟨Y, ⟨ν, o, by simpa using y⟩, θ, 1, one_pos⟩ (-B), fun S g r j => ?_⟩
  replace g := g.scale (.power B)
  obtain ⟨x, S', a, b, c, k⟩ := h _ g.1 (by simpa [coarseBound_zero_eq_gauss_bound] using g.2) _ ((inner_shrink ν 0).2 (inner_mono j (by linarith))) (r.depth + - -B)
  refine ⟨x, _, a, (Good.scale (q := r) (B := 0) ⟨b, coarseBound_zero_eq_gauss_bound ▸ c⟩ (.power_inv B)).widen d (widen_mem d η)
    (le_add_of_nonneg_right (smul_nonneg e.le border_nonneg)) (by simp), le_of_power_smul_le (t := B) ?_⟩
  simpa [smul_sub, smul_smul, ← op_mul, (commute_power B x).eq] using k

theorem exists_rankBoundsLengthCost (d : D ∈ poles W) (n : 0 ≤ D.deg) (B) (q : Request A W) : ∃ r : Request A W, ∀ {J : Type} [Fintype J] (N : J → L.Fun → Prop),
    (∀ j, Stable (N j)) → (∀ j (S : L.Fun), S.IsBoundedByPow univ q.set (fun _ => pw q.depth) → N j S) → RankBoundsLengthCost (Good r D B) N L.sites r.err q.err := by
  obtain ⟨μ, p, i⟩ := q.inner
  obtain ⟨ν, o, l⟩ := exists_margin p
  obtain ⟨k, Y, θ, y, t, h⟩ := L.montel (gauss m) Nat.AtLeastTwo.prop o (hasPoles d) n ((inner_shrink ν ν).2 (inner_mono i l)) (q.depth + B)
  obtain ⟨M, M0, big⟩ := ((eventually_gt_atTop 0).and ((tendsto_const_div_atTop_nhds_zero_nat (2 * (θ * k + 1))).eventually_le_const q.pos)).exists
  let r : Request A W := .add ⟨Y, ⟨ν, o, by simpa using y⟩, θ, 1 / (8 * M ^ 3), by positivity⟩ (-B)
  refine ⟨r, fun N s c S g v => ?_⟩
  choose e a b using v
  choose R cR oR using fun j => (e j).exists_on
  obtain ⟨T, cT, iT, sub⟩ := Stage.exists_room (L.countable.union (countable_iUnion cR))
  obtain ⟨f, left, h⟩ := h (L.sites ∪ T) (L.countable.union cT) subset_union_left (iT.mono (by grind))
  replace h S (g : Good r D B S) := h _ (g.scale (.power B)).1 (by simpa [coarseBound_zero_eq_gauss_bound] using (g.scale (.power B)).2)
  have : Controls (Good r D B) N (L.sites ∪ T) θ fun i => (Bop.power K B).1 • f i := by
    refine ⟨Good.stable, s, L.countable.union cT, subset_union_left, t, fun i g => ?_, fun i S o => ?_, fun j g k => c j _ (le_of_power_smul_le ((h _ g).2 ?_))⟩
    · simpa [(commute_power B _).eq] using (h _ g).1 i
    · simp [left i _ S o, (commute_power B _).eq, mul_assoc]
    · simpa [(commute_power B _).eq] using k
  exact (this.rankBoundsLengthCost_inv_cube M0 (by simp)).mono le_rfl big S g fun j => ⟨e j, ⟨((a j).off.inter (oR j)).mono fun x u v =>
    v.elim u.1 fun v => sub.subset_compl_left v (.inr (mem_iUnion.2 ⟨j, u.2⟩)), (a j).deep, (a j).rank⟩, b j⟩

variable (A W) in
structure Mild (φ : Pt (m + 1) → ℝ) : Prop where
  slow {Y : Set _} : Interior A W Y → Slow Y φ
  inv (γ : SL(m + 1, ℚ_[ℓ])) {z : Pt (m + 1)} : Roots.log z.base ≠ 0 → φ (γ • z) = φ z

omit [m.AtLeastTwo] [Fence W] in
theorem exists_centres (y : Leaf.Bounded Y) (near : V ∈ around Y) (h : Slow Y φ) (top : ∀ z ∈ V, φ z ≤ θ) (pos : 0 < r) (e : 0 < η) (C) :
    ∃ s ⊆ V, s.Finite ∧ ∀ (S : L.Fun) Z, S.IsSection V θ → S.IsBoundedByPow Z V (fun _ => pw C) → (∀ o ∈ s, S.IsBoundedByPow Z (blob o r) fun _ => pw (φ o)) →
      S.IsBoundedByPow Z Y fun z => pw (φ z - 4 * η) := by
  obtain ⟨s, -, aff, -, c⟩ := exists_cover y (Potential.fine_subset near)
  obtain ⟨t, f, patch, c, -⟩ := exists_cover y ((fine_around c).and (fine_near h e))
  have this (U) (i : U ∈ t) : ∃ s ⊆ V, s.Finite ∧ ∀ (S : L.Fun) Z, S.IsSection V θ → S.IsBoundedByPow Z V (fun _ => pw C) →
      (∀ o ∈ s, S.IsBoundedByPow Z (blob o r) fun _ => pw (φ o)) → S.IsBoundedByPow Z U fun z => pw (φ z - 4 * η) := by
    obtain ⟨a, ⟨_, v, V, i, j⟩, c, near⟩ := patch U i
    obtain rfl | ⟨z, w⟩ := U.eq_empty_or_nonempty
    · exact ⟨∅, by simp, by simp, fun _ _ _ _ _ => .empty⟩
    obtain ⟨s, l, b⟩ := exists_blobs L a (mem_of_superset v j) pos e (c - η) C
    have sub := (Potential.subset_of_around v).trans (j.trans (aff V i).2)
    exact ⟨s, l.trans sub, by simp, fun S Z g le k => (b S Z ((g.near V (aff V i).2 (aff V i).1).mono le_rfl fun _ _ => negPower_anti ((near z w).1.trans (top _ (sub w))))
      (le.onto (aff V i).2) fun o i => (k o i).weaken fun _ _ => negPower_anti (near o (l i)).1).weaken fun z i => negPower_anti (by linarith [(near z i).2])⟩
  choose! s a b dom using this
  exact ⟨_, iUnion₂_subset a, f.biUnion b, fun S Z g l k => le_sUnion f c fun U i => dom U i S Z g l fun o j => k o (mem_biUnion i j)⟩

theorem exists_bound (o : IsOpen O) (ne : O.Nonempty) (sub : O ⊆ L.window) (d : D ∈ poles W) (n : 0 ≤ D.deg) (B) (h : Mild A W φ) (q : Request A W) :
    ∃ r : Request A W, ∀ S : L.Fun, Good r D B S → ∀ p : Set G × ℝ, p.1 ∈ 𝓝 1 → 0 < p.2 → r.Low L O p (fun _ => S) (pw <| φ ·.2) →
      ∃ x : Bop K, Shrinks x q.err ∧ (op x • S).IsBoundedByPow univ q.set (pw <| φ ·) := by
  have := L.topGroup; have := L.locallyCompact
  obtain ⟨g₀, ne⟩ := ne
  obtain ⟨Z, cZ, iZ, sZ⟩ := exists_compact_subset o ne
  obtain ⟨Y, y, -, spread⟩ := q.interior.spread L isOpen_interior ⟨_, iZ⟩ (interior_subset.trans (sZ.trans sub))
  obtain ⟨Y₁, a₁, y₁⟩ := y.around
  obtain ⟨Y₂, a₂, y₂⟩ := y₁.around
  obtain ⟨θ, top⟩ := exists_abs_le y₁.bounded (h.slow y₁)
  obtain ⟨C, big⟩ := exists_abs_le y₁.bounded (y₁.slow_low d)
  replace top (z) (i : z ∈ Y₁) := (abs_le.1 (top _ i)).2
  obtain ⟨η, e, five⟩ := exists_pos_mul_lt q.pos 5
  obtain ⟨r, costs⟩ := exists_rankBoundsLengthCost L d n B (y₂.ask θ η)
  obtain ⟨k, l, l'⟩ := (r.le_nth.and (y₁.ask θ).le_nth).exists
  generalize Request.nth k = r' at l l'
  refine ⟨r', fun S g p u pos low => ?_⟩
  obtain ⟨ρ, ρ0, tight, thin⟩ := ((eventually_blob a₂).and (eventually_le_nhds pos)).exists_gt
  obtain ⟨s, inside, f, dom⟩ := exists_centres L y.bounded a₁ (h.slow y) top ρ0 e (-C - B)
  obtain ⟨F, iF, cF⟩ := cZ.elim_nhds_subcover (· • p.1) fun g _ => by simpa using smul_mem_nhds_smul g u
  have := f.fintype
  obtain ⟨x, sx, small⟩ := costs (J := F × s) (fun j S => S.IsBoundedByPow (j.1.1 • p.1) (blob j.2 ρ) fun _ => pw (φ j.2)) (fun _ => .le _ _ _)
    (fun j S h => (h.onto (tight _ (inside j.2.2))).weaken fun _ _ => negPower_anti (top _ (inside j.2.2))) S (g.mono l) fun j => by
      obtain ⟨e, a, b⟩ := low (j.1, j.2) ⟨sZ (iF _ j.1.2), l'.1 (inside j.2.2)⟩
      exact ⟨e, a.mono l.2.2, (b.onto fun _ i => i.trans thin).weaken fun _ _ => max_le (negPower_anti ((top _ (inside j.2.2)).trans l'.2.1)) le_rfl⟩
  have g' := Good.stable.smul (g.mono l') sx.norm_le
  have sη := Shrinks.power (K := K) (t := 4 * η) (by positivity)
  have le := dom _ Z g'.1 ((g'.2.weaken fun z i => (y₁.divisorWeight_eq_powNeg_of_interior d i B).trans_le (by simpa using (abs_le.1 (big _ i)).1)).onto le_rfl) fun o j =>
    let ⟨g, i, _⟩ := mem_iUnion₂.1 (cF (interior_subset iZ))
    (F.sup'_induction ⟨g, i⟩ (p := ((op x • S).IsBoundedByPow · (blob o ρ) fun _ => pw (φ o))) (· • p.1) (fun _ a _ => a.union_left) fun g i => small (⟨g, i⟩, ⟨o, j⟩)).onto le_rfl
      (cF.trans (iUnion₂_subset fun _ => Finset.le_sup' (· • p.1)))
  refine ⟨_, (sx.mul sη).mono (by simp; linarith), ?_⟩
  rw [op_mul, mul_smul]
  exact spread _ _ (fun γ z i => by rw [h.inv γ (q.interior.log_ne i)]) ((Good.stable.smul g' sη.norm_le).1.invariant.mono (Potential.subset_of_around a₁)
    fun _ i => negPower_anti (top _ (Potential.subset_of_around a₁ i))) (((le.smul _).weaken fun _ _ => by grw [deep_iff_nnnorm_le_power.1 (.power _)]; simp [← pw_add]).onto le_rfl interior_subset)

end SteinbergForms.Filling.Stokes
