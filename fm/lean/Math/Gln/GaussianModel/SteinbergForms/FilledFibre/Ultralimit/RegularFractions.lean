import Gln.GaussianModel.SteinbergForms.FilledFibre.Ultralimit.FractionSequence

noncomputable section
namespace SteinbergForms.Filling.Limit
open GaussianFoundations hiding deg
open Maass RankTwoForms ValuedField Filter Topology MeasureTheory MulOpposite Set Stage
open SteinbergRankThree (Bop AdicField)
open SteinbergRankThree.Bop (Deep power)
open SteinbergRankThree.Datum (ℓ)
open SteinbergForms.Leaf (Setting Pt)
open Divisor (deg Ample)
open scoped MatrixGroups
variable [SteinbergRankThree.Datum] {σ : Scale} {K : Lin} [Tensor K] [ValuedField K] [AdicField σ K] {m : ℕ} {Γ G I O : Type} [Group Γ] [Group G]
  [TopologicalSpace G] [MeasureSpace G] [IsTopologicalGroup G] {L : Setting K (m + 1) Γ G} {C : Common L} {𝒰 : Ultrafilter I} {out : I → O}
  {D E : Divisor (m + 1)} {W W' : Finset (Wall (m + 1))} {a : I → G × Pt (m + 1) → Bop K}

theorem exists_perms {S : Set Site} (c : S.Countable) (a : I → Bop K) :
    ∃ g : I → Equiv.Perm Site, (∀ i, ∀ s ∈ S, g i s = s) ∧ ∃ R : Set Site, R.Countable ∧ ∀ i, (g i • a i).On R := by
  obtain ⟨u, inj, new⟩ := Site.exists_new ℕ c
  choose R r o using fun i => (a i).exists_on
  choose g f s using fun i => exists_perm_into (T := range u) c (r i) (infinite_of_injective_forall_mem inj fun j => ⟨by simp, new j⟩)
  exact ⟨g, f, _, c.union (countable_range u), fun i => ((o i).perm _).mono ((s i).trans (union_subset_union_left _ inter_subset_right))⟩

variable (𝒰 out) in
def slow : Filter (I → ℕ) := .ofCountableInter {s | ∃ p : ℕ → I → Prop, (∀ k, ∀ᶠ i in 𝒰, p k i) ∧
    ∀ f : O → ℕ, Tendsto (f ∘ out) 𝒰 atTop → (∀ᶠ i in 𝒰, ∀ k ≤ f (out i), p k i) → f ∘ out ∈ s} (fun S c h => by
  obtain rfl | n := S.eq_empty_or_nonempty; · exact ⟨⊤, by simp⟩
  obtain ⟨s, rfl⟩ := c.exists_eq_range n
  choose p a b using range_subset_iff.1 h
  exact ⟨fun k i => ∀ j ≤ (k, k), p j.1 j.2 i, fun k => (finite_Iic _).eventually_all.2 fun _ _ => a .., fun f t h => forall_mem_range.2 fun j =>
    b j f t (by filter_upwards [h, t.eventually_ge_atTop j] with i h t k l using h _ le_rfl (j, k) ⟨t, l⟩)⟩)
  fun _ _ ⟨p, a, b⟩ l => ⟨p, a, fun f t h => l (b f t h)⟩

namespace Levels.Orders
variable {Z : Levels C 𝒰 out} (R : Z.Orders) {v : Norm m}

include R in
theorem isSlow : IsSlow 𝒰 (slow 𝒰 out) :=
  ⟨forall_mem_nonempty_iff_neBot.1 fun _ ⟨_, a, b⟩ => let ⟨f, t, h⟩ := R.diag a; ⟨_, b f t h⟩, countableInter_ofCountableInter .., ⟨⊤, by simp, fun _ t _ => t⟩,
    fun a => ⟨_, a, fun _ _ h => h.mono fun _ h => h _ le_rfl⟩⟩

namespace Frac
variable {R} (h : R.Frac v W D a)
include h

protected theorem perm {g : Equiv.Perm Site} (f : ∀ s ∈ C.room 4, g s = s) : R.Frac v W D (g • a) :=
  let ⟨⟨_, l, c, o⟩, E, p, n, q, w⟩ := h
  ⟨⟨_, (image_mono l).trans (by rw [image_compl_eq g.bijective, Site.image_of_fix f]), c.image g, fun i x => (o i x).perm g⟩, E, p, n, q, w.mono fun _ h => h.perm f⟩

theorem mono (l : W ⊆ W') : R.Frac v W' D a :=
  let ⟨s, E, p, n, q, w⟩ := h; ⟨s, E, p, ⟨fun o => (n.1 o).trans l, n.2.trans l, n.3⟩, q, w.mono fun _ h => h.mono l⟩

theorem deep : ∃ W, ∀ x ∈ points 𝒰 Z.disc W, ∀ t < -(Finsupp.linearCombination ℝ (limOrd 𝒰 x) D + ∑ k, deg D k * limMetric 𝒰 v k x),
    ∀ᶠ i in 𝒰, Deep t (a i (x i)) := by
  obtain ⟨⟨E, p, n, -, h⟩, W', w, _, -, c, -⟩ := And.intro h.works ((eventually_ge_atTop W).and (eventually_covers v.1 ∅)).exists
  refine ⟨W', fun x k t l => ?_⟩
  filter_upwards [h, Z.mem_set (points_anti w k), ((Z.slack_arbitrarily_small.const_mul 5).neg.sub (Z.weight_outer v n k w c)).eventually_const_le (u := t) (by linarith)]
    with i h k l using (h.deep _ k).mono l

theorem bounded (g : G × SL(m + 1, ℚ_[ℓ])) : ∃ C, ∀ᶠ W in atTop, ∀ x ∈ points 𝒰 Z.disc W,
    ∀ᶠ i in 𝒰, Deep (C - Finsupp.linearCombination ℝ (limOrd 𝒰 x) (D.mapDomain (g.2 • ·))) (a i (shift g (x i))) := by
  choose A x using exists_limMetric (G := G) Z.based v
  choose B y using exists_limMetric (G := G) Z.based (g.2, 0)
  obtain ⟨W₀, h⟩ := h.deep
  obtain ⟨W₁, l, s, x⟩ := ((eventually_ge_atTop W₀).and ((eventually_ge_atTop D.support).and (eventually_all.2 x))).exists
  refine ⟨-∑ k, |deg D k| * (A k + B k) - 1, ?_⟩
  filter_upwards [eventually_covers g.2 W₁, eventually_all.2 y] with W ⟨_, w, c, _⟩ y z i
  have j := points_anti w (shift_mem_points Z.based c i)
  refine h _ (points_anti l j) _ ?_
  have e : Finsupp.linearCombination ℝ (limOrd 𝒰 fun i => shift g (z i)) D =
      Finsupp.linearCombination ℝ (limOrd 𝒰 z) (D.mapDomain (g.2 • ·)) + ∑ k, deg D k * limMetric 𝒰 (g.2, 0) k z := by
    rw [Finsupp.linearCombination_mapDomain]
    simp only [deg, Finsupp.linearCombination_apply, Finsupp.sum, Finset.sum_apply, Finset.sum_mul]
    rw [Finset.sum_comm, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun l k => by
      simp [Z.based.ord_shift i.1 i.2 (c (.inl (w (s k)))) fun j => c (.inr ⟨(_, j), rfl⟩), -Fin.sum_univ_two, Pi.single_apply, mul_add]
  have b (k) : deg D k * (_ + _) ≤ |deg D k| * (A k + B k) :=
    (le_abs_self _).trans ((abs_mul ..).trans_le (mul_le_mul_of_nonneg_left ((abs_add_le ..).trans (add_le_add (x k _ j) (y k z i))) (abs_nonneg _)))
  simp only [e, Fin.sum_univ_two]; linarith [b 0, b 1]

theorem acts (g : G × SL(m + 1, ℚ_[ℓ])) : ∀ᶠ W in atTop, ∀ E F : Divisor (m + 1), E.support ⊆ W → F - E = D.mapDomain (g.2 • ·) →
    ∃ A, Limited 𝒰 A ∧ Z.scene.Acts (points 𝒰 Z.disc W) (fun i => a i ∘ shift g) (fun _ => E) (fun _ => F) 1 A := by
  obtain ⟨⟨S, off, cS, o⟩, _, b⟩ := And.intro h.sites (h.bounded g)
  filter_upwards [eventually_covers g.2 W, W.eventually_all.2 fun l _ => eventually_ge_atTop ({g.2 • l} : Finset _), b] with W' ⟨W₁, l, c, c', k⟩ w b E F s e
  obtain ⟨E, rfl⟩ := Finsupp.mapDomain_surjective (MulAction.surjective g.2) E
  obtain rfl := (eq_add_of_sub_eq' e).trans Finsupp.mapDomain_add.symm
  by_cases p : Ample E
  swap
  · refine ⟨0, .const 0, _, univ_mem, 1, .one, fun _ _ t _ q => .of_forall fun i => .of_rel (fun _ _ _ => ?_) q.le⟩
    have : (Z.level i).frame (E.mapDomain (g.2 • ·)) = 0 := (Z.level i).sec_zero _ fun h => p (by simpa [Ample] using h.1)
    simpa [Level.frameAt, this] using .zero
  obtain ⟨A, t, d, H⟩ := h.product ⟨W₁, W', E, g, p, c, c', fun l i => by
    simpa using k (g.2 • l) (s (by simpa [Finsupp.mapDomain_apply_of_injective (MulAction.injective g.2)] using i)), s⟩ l (by simpa using w)
  obtain ⟨τ, f, r⟩ := exists_perms ((C.countable 4).union cS) A
  replace H := H.perms fun i s k => f i s (.inl k)
  rw [show (τ • fun i => a i ∘ shift g) = fun i => a i ∘ shift g from funext₂ fun i x => (o i _).fixed fun s k => f i s (.inr k)] at H
  have B := Limited.mul (a := fun i => (power K (Z.plan i).slack)⁻¹.1) ⟨⟨∅, by simp, fun _ => (Bop.on_power ..).of_mul_eq_one (Units.mul_inv _)⟩, _,
    .of_forall fun i => (Deep.power_inv _).mono (neg_le_neg (Z.plan i).margin_lt_one.le)⟩ (Z.limited_vertex (g.2 * v.1, v.2) (E.mapDomain (g.2 • ·)))
  replace H := H.right B
  simp only [Pi.mul_def, Pi.smul_apply', perm_power, Units.mul_inv_cancel_left] at H
  exact ⟨_, Limited.mul ⟨r, _, d.mono fun i d => d.perm (τ i)⟩ B,
    mul_one (fun i => a i ∘ shift g) ▸ H.mul (acts_vertex _ s) (fun x k => ⟨⟨S, cS, fun _ => o ..⟩, _, b x k⟩) fun _ _ => (o ..).mono off⟩

theorem mem : a ∈ Z.scene.regular D := fun g => by
  obtain ⟨⟨S, l, c, o⟩, E, p, -, q, w⟩ := id h
  refine ⟨⟨S, l, c, fun _ _ => o ..⟩, h.bounded g, h.acts g, _, near_shift (g := fun _ => {g.1}) g.2 q, (eventually_covers g.2 W).mono ?_⟩
  rintro _ ⟨_, l, c, -⟩ x i y j _ ⟨γ, rfl⟩ e t δ d
  filter_upwards [w, e, Z.mem_set (points_anti l (shift_mem_points Z.based c i)), Z.mem_set (points_anti l (shift_mem_points Z.based c j)),
    (Z.tendsto_err 4).eventually_le_const d, Z.tendsto_inv.eventually_ge_atTop t] with _ w e i j d t
  exact (w.near _ _ γ i j (by simpa [shift, mul_assoc] using e.1) (by simpa [shift, Cells.apart_comm, Leaf.Shtuka.sl_smul, Leaf.Shtuka.translate_smul] using e.2)).mono t d

end Frac

theorem frac_diag {ε : ℕ → ℝ} {a : ℕ → I → _} (t : Tendsto ε atTop (𝓝 0)) (w : D.support ⊆ W) (h : ∀ k, R.Frac v W (D + ε k • E) (a k)) :
    ∀ᶠ f in slow 𝒰 out, R.Frac v W D fun i => a (f i) i := by
  choose S l c o using fun k => (h k).sites
  choose F p n q H using fun k => (h k).works
  refine ⟨_, fun k => (H k).and (W.eventually_all.2 fun l _ => Metric.tendsto_nhds.1 ((n k).3 l) _ (Nat.one_div_pos_of_nat (n := k))), fun f T h =>
    ⟨⟨_, iUnion_subset l, countable_iUnion c, fun _ _ => (o ..).mono (subset_iUnion S _)⟩, fun o => F (f o) o, fun o => p (f o) o,
      ⟨fun _ => (n _).1 _, w, fun l => ?_⟩, fun _ => q .., h.mono fun _ h => (h _ le_rfl).1⟩⟩
  by_cases k : l ∈ W
  · refine Tendsto.congr_dist (by simpa using ((t.comp T).mul_const (E l)).const_add (D l)) (squeeze_zero' (.of_forall fun _ => dist_nonneg)
      (h.mono fun _ h => (dist_comm ..).trans_le ((h _ le_rfl).2 l k).le) (tendsto_one_div_add_atTop_nhds_zero_nat.comp T))
  · simp [Finsupp.support_subset_iff.1 ((n _).1 _) l k, Finsupp.support_subset_iff.1 w l k]

theorem exists_designs (v) (w : D.support ⊆ W) : have := R.slight
    ∃ s : O → Set (Design G), (∀ o, s o ∈ ((Z.outline o).spec (m := m) ∅).designs G) ∧ ∀ d : O → _, (∀ o, d o ∈ s o) → ∀ a : I → _ → Bop K,
      (∃ S ⊆ (C.room 4)ᶜ, S.Countable ∧ ∀ i x, (a i x).On S) → (∀ᶠ i in 𝒰, a i = 0 ∨ Ample D ∧ (Z.level i).IsFrac R.back v (d (out i)) W D (a i)) →
        R.Frac v W D a := by
  intro _
  refine ⟨_, fun o => (Level.eventually_works C (Z.outline o) R.back v (R.asks o) w).and (Spec.eventually_small _ univ_mem one_pos), fun d h a s k =>
    ⟨s, fun _ => D, fun o => ((d o).leaves, (d o).modulus), ⟨fun _ => w, w, fun _ => tendsto_const_nhds⟩, fun o => ⟨(h o).2.2.2.1, (h o).2.2.2.2.2.1⟩, ?_⟩⟩
  filter_upwards [k, Z.fine (p := fun o N => ∀ a, N.IsFrac R.back v (d o) W D a → Ample D → N.Works R.back v (R.asks o) ((d o).leaves, (d o).modulus) W D a)
    fun o => (h o).1] with i k h
  exact k.elim (· ▸ .zero) fun k => h _ k.2 k.1

end Levels.Orders
end SteinbergForms.Filling.Limit
