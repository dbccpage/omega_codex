import Gln.GaussianModel.SteinbergForms.FilledFibre.Restriction.ActionLimit
import Gln.GaussianModel.SteinbergForms.FilledFibre.Restriction.CountableWallFamily
import Gln.GaussianModel.SteinbergForms.FilledFibre.Stokes.OperatorLimits
import Gln.GaussianModel.SteinbergForms.FilledFibre.Stokes.AnnulusCuts

noncomputable section
namespace SteinbergForms.Filling.Stokes
open GaussianFoundations hiding deg
open Maass RankTwoForms ValuedField Filter Topology MeasureTheory MulOpposite Set
open SteinbergRankThree (Bop AdicField)
open SteinbergRankThree.Bop (Deep IsProj power)
open SteinbergRankThree.Datum (ℓ)
open SteinbergForms.Leaf (Setting Pt)
open Limit (Common Level Levels Outline)
open scoped Pointwise NNReal MatrixGroups
variable [SteinbergRankThree.Datum] {σ : Scale} {K : Lin} [Tensor K] [ValuedField K] [AdicField σ K] {m : ℕ} {Γ G I O : Type} [Group Γ] [Group G]
  [TopologicalSpace G] [MeasureSpace G] {L : Setting K (m + 1) Γ G} [IsTopologicalGroup G] [WeaklyLocallyCompactSpace G] [SigmaCompactSpace G] {C : Common L} {𝒰 : Ultrafilter I} {out : I → O}
  {A : Leaf.Annulus} {ι : Type} {Z : Levels C 𝒰 out} {W : Walls m} {D E F : Divisor (m + 1)} {u v : I → Bop K} {a c : I → G × Pt (m + 1) → Bop K}
open Limit (Null Trim)

variable (R : Z.Orders) {y : O → Leaf.Roots SteinbergRankThree.Half.Cl} (e : ∀ o, (Z.outline o).area.centre = Leaf.Roots.up (y o)) (V : ValuedPow 𝒰 1 K) [IsScaled V] [m.AtLeastTwo]

namespace Under
variable (H : Under A ι Z)

theorem sends_const (h : Limited 𝒰 u) : H.Sends W D D fun i _ => u i := ⟨_, h.mul (.const 1), .const u 1⟩

theorem mem_forms (kept : Kept C 𝒰 A a) (pf : F ∈ poles (coords m)) (h : ∀ D ∈ poles (coords m), H.Sends (coords m) D (D + F) a)
    (near : ∃ N ∈ Z.scene.near, ∀ x ∈ pts G 𝒰 A (coords m), ∀ y ∈ pts G 𝒰 A (coords m), ∀ γ,
      (∀ᶠ i in 𝒰, (i, (L.toG γ * (x i).1, L.toSL γ • (x i).2), y i) ∈ N) → (fun i => a i (y i) - a i (x i)) ∈ Limit.null K 𝒰) :
    limFun V a ∈ ((R.twigs e).fibre V).forms F := by
  obtain ⟨t, d⟩ := (Z.stages.value V (1, 0) a).exists_deep
  obtain ⟨c, rfl⟩ : ∃ c, -Z.stages.height (1, 0) F - c = t := ⟨_, sub_sub_cancel _ t⟩
  have k : Kept C 𝒰 A fun _ _ => (power K c).1 := .const (.const _) fun _ => Bop.on_power ..
  have clear := H.clear (k.mul kept) (fun D d => (H.sends_const (.const _)).mul k (h D d)) <| near.imp fun _ h => ⟨h.1, fun x i y j γ n t δ p =>
    (h.2 x i y j γ n (t - c) δ p).mono fun _ s => (s.mul_left (.power c)).of_eq (by simp [mul_sub])⟩
  obtain ⟨p, U, s⟩ := (R.twigs e).exists_quotient V (A := Unit) (v := (1, 0)) (D := fun _ => F)
    ⟨_, support_wallsOf.2 (std_mem 1), support_wallsOf.2 (std_mem 1), fun _ => ⟨clear, support_wallsOf.2 pf⟩⟩ fun _ => by
      rw [Z.stages.value_mul V _ (H.fine k) (H.fine kept), Stages.value_const, lim_power]; exact (Deep.power c).mul d (by simp)
  obtain ⟨s, f, eq⟩ := s ()
  refine ⟨kept.sites.imp fun _ h => ⟨h.1, fun _ => on_limitBoundedOperator V (.of_forall fun _ => h.2 ..)⟩, _, (R.twigs e).unital V U, _,
    zero_add F ▸ (Z.stages.isForm_const V (power V.K c)⁻¹.1).mul (Z.stages.isForm V ((R.twigs e).mem f)), ?_⟩
  filter_upwards [Z.stages.limFun_mul V (H.fine k) (H.fine kept), mem_inf_of_left eq] with x l eq
  rw [Pi.mul_apply, Pi.mul_apply, ← eq, Pi.mul_apply, ← l, Pi.mul_apply, show limFun V (fun _ _ => (power K c).1) x = _ from lim_power V c, mul_assoc, Units.inv_mul_cancel_left]

structure Held (a : I → G × Pt (m + 1) → Bop K) : Prop extends Kept C 𝒰 A a where
  sends (W : Walls m) [Fence W] : ∀ D ∈ poles W, ∃ E ∈ poles W, H.Sends W D E a
  mem : limFun V a ∈ ((R.twigs e).fibre V).ring
  inv : ∀ x ∈ pts G 𝒰 A (coords m), limFun V a (R.back.rep <| x ·) = limFun V a x

variable {R e V H}

theorem _root_.SteinbergForms.Filling.Stokes.sup_mem_poles (d : D ∈ poles W) (e : E ∈ poles W) : D ⊔ E ∈ poles W :=
  (Finsupp.mem_supported' ..).2 fun l n => by simp [(Finsupp.mem_supported' ..).1 d l n, (Finsupp.mem_supported' ..).1 e l n]

theorem _root_.SteinbergForms.Filling.Stokes.Kept.mem_ring {f} (k : Kept C 𝒰 A a) (eq : f =ᶠ[Z.stages.large V] limFun V a) : f ∈ ((R.twigs e).fibre V).ring →
    limFun V a ∈ ((R.twigs e).fibre V).ring
  | ⟨D, _, p, u, q, i, h⟩ => ⟨D, k.sites.imp fun _ h => ⟨h.1, fun _ => on_limitBoundedOperator V (.of_forall fun _ => h.2 ..)⟩, p, u, q, i, (eq.symm.mul .rfl).trans h⟩

namespace Held

theorem const (h : Limited 𝒰 u) (o : ∀ i, (u i).On (C.room 4)ᶜ) : H.Held R e V fun i _ => u i :=
  ⟨.const h o, fun _ _ D d => ⟨D, d, H.sends_const h⟩, ⟨0, Forms.const_mem _ _⟩, fun _ _ => rfl⟩

theorem mul (h : H.Held R e V a) (k : H.Held R e V c) : H.Held R e V (a * c) :=
  ⟨h.1.mul k.1, fun W _ D d => let ⟨E, e, s⟩ := k.sends W D d; (h.sends W E e).imp fun _ => .imp_right (·.mul h.1 s),
    (h.1.mul k.1).mem_ring (Z.stages.limFun_mul V (H.fine h.1) (H.fine k.1)) (mul_mem h.mem k.mem), fun x i => have j := rep_pts R.back i
      (limitBoundedOperator_mul V (h.limited _ j) (k.limited _ j)).trans (congr($(h.inv x i) * $(k.inv x i)).trans (limitBoundedOperator_mul V (h.limited _ i) (k.limited _ i)).symm)⟩

theorem add (h : H.Held R e V a) (k : H.Held R e V c) : H.Held R e V (a + c) :=
  ⟨h.1.add k.1, fun W _ D d => let ⟨_, e, s⟩ := h.sends W D d; let ⟨_, f, t⟩ := k.sends W D d
    let ⟨_, x, s⟩ := s.mono le_sup_left e (sup_mem_poles e f); let ⟨_, y, t⟩ := t.mono le_sup_right f (sup_mem_poles e f); ⟨_, sup_mem_poles e f, _, x.add y, s.add t⟩,
    (h.1.add k.1).mem_ring (Z.stages.limFun_add V (H.fine h.1) (H.fine k.1)) (add_mem h.mem k.mem), fun x i => have j := rep_pts R.back i
      (limitBoundedOperator_add V (h.limited _ j) (k.limited _ j)).trans (congr($(h.inv x i) + $(k.inv x i)).trans (limitBoundedOperator_add V (h.limited _ i) (k.limited _ i)).symm)⟩

end Held
end Under

private theorem eventually_imp {P} {q : Prop} {p : Level C P → Prop} (h : q → Level.Eventually C P p) : Level.Eventually C P fun N => q → p N := by
  by_cases k : q; · simpa [k] using h k
  simp [k, Level.Eventually]

theorem OnDiscs.eventually [Fence W] {n Y B f} {g : Equiv.Perm Site} (h : OnDiscs L A W D E n Y B f) (d : D ∈ poles W) (fix : ∀ s ∈ L.sites, g s = s)
    (o : ∀ x, (g • f.1 x).On (C.room 4)ᶜ) {P : Outline} (c : P.area.centre ∈ A.set (1 / (n + 1))) :
    Level.Eventually C P fun N => Product W E P N.depth n (C.room 4) N.cut (N.integral (1, 0) D) Y B (g • f.1, f.2) := (h P c).mono fun q ⟨V, θ, δ, p, i, h⟩ => .of_forall fun X => by
  have t := tendsto_natCast_atTop_atTop (R := ℝ)
  filter_upwards [P.eventually_zone ((fence_wallsOf W).symm ▸ i), t.eventually_ge_atTop θ,
    ((tendsto_const_nhds (x := C.unit⁻¹)).div_atTop (t.comp (tendsto_add_atTop_nat ⌈C.unit⁻¹⌉₊))).eventually_le_const p] with Q sub big small a b
  let N : Level C P := ⟨q, X, Q, a, b⟩
  obtain ⟨⟨pe, oe, re⟩, s⟩ := And.intro N.exists_cut.choose_spec (N.sharp (1, 0) (support_wallsOf.2 d))
  exact h (T₀ := C.room 3) fix o (C.sites_subset 3) (C.room.mono (by simp)) (C.countable 4) (C.infinite 3) pe (oe.mono (sdiff_subset_sdiff_left (C.room.mono (by simp))))
    ⟨(div_pos (inv_pos.2 C.unit_pos) N.copies_pos).trans_eq re.symm, re.trans_le small⟩ ⟨N.on_integral _, s.cut, s.isSection.mono sub (by simpa using big),
      (s.le.onto sub).weaken fun z j => Leaf.negPower_anti (by simp [P.weight_gauss (i.1.log_ne j), ordAt_eq_low, N])⟩

namespace Region.Holds
variable {X : Region L} (H : X.Holds Z) (ruled : X.Z.Ruled R.back) {a : ℕ → G × Pt (m + 1) → Bop K}

abbrev seq (a : ℕ → G × Pt (m + 1) → Bop K) (i : I) := a (H.index (out i))

include ruled

theorem held_seq_of_isFrac (s : ∀ k, a k ∈ sited L _) (o : ∀ k x, (a k x).On (C.room 4)ᶜ) : X.Z.IsFrac X.𝒦 a → H.under.Held R e V (H.seq a) := by
  rintro ⟨B, n, top, h⟩
  let p (k) := X.Z.modulus (a k) B (n k)
  have pos (k) := X.Z.modulus_pos (a k) B (n k)
  have rule {r} (k : X.Z.Rule B r) : ∀ᶠ i in 𝒰, ∃ f, r f ∧ ∃ g : Equiv.Perm Site, (∀ s ∈ L.sites, g s = s) ∧ g • f.1 = H.seq a i ∧ p (H.index (out i)) ≤ f.2 :=
    H.tendsto.eventually (p := fun k => ∃ f, r f ∧ ∃ g : Equiv.Perm Site, _ ∧ g • f.1 = a k ∧ p k ≤ f.2) (h.mp ((top.eventually k).mono fun _ k => k _))
  have zero := tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)
  choose S _ cS oS using s
  have kept : Kept C 𝒰 X.A (H.seq a) := have on (k x) := (oS k x).mono (subset_iUnion S k)
    ⟨⟨_, countable_iUnion cS, fun _ => on _⟩, fun _ => o _, fun x ⟨_, y, k⟩ => ⟨⟨_, countable_iUnion cS, fun _ => on ..⟩, by
      obtain ⟨c, l⟩ := (Outline.eventually_le ((mild_low (border_smul_mem |B|) |B|).slow y)).exists
      refine ⟨_, show ∀ᶠ i in 𝒰, Deep (-c - 1) (H.seq a i (x i)) from ?_⟩
      filter_upwards [k, rule (ruled.deep B)] with i k ⟨f, d, g, _, e, _⟩ using e ▸ ((d (x i)).perm g).mono (by linarith [neg_le_of_abs_le (l _ k)])⟩⟩
  have near {x y} (γ : I → Γ) : x ∈ pts G 𝒰 X.A (coords m) → y ∈ pts G 𝒰 X.A (coords m) → (∀ᶠ i in 𝒰, (L.toG (γ i) * (x i).1)⁻¹ * (y i).1 ∈ (p (H.index (out i))).1 ∧
      dist (L.toSL (γ i) • (x i).2).entry (y i).2.entry < (p (H.index (out i))).2) → (fun i => H.seq a i (y i) - H.seq a i (x i)) ∈ Limit.null K 𝒰 := by
    rintro ⟨_, u, j⟩ ⟨_, v, k⟩ h t δ q
    obtain ⟨n, u, v, l, r⟩ := (u.eventually.and (v.eventually.and ((tendsto_natCast_atTop_atTop.eventually_ge_atTop t).and (zero.eventually_le_const q)))).exists
    filter_upwards [j, k, h, rule (ruled.near B n)] with i j k h ⟨f, d, g, _, e, _, _⟩
    rw [← e]; exact (((d (x i) (y i) (γ i) (u j) (v k) (‹_ ⊆ f.2.1› h.1) ((dist_eq_norm ..).symm.trans_le (h.2.le.trans ‹_›))).perm g).mono l r).of_eq (smul_sub ..)
  have inv (x) (i : x ∈ pts G 𝒰 X.A (coords m)) := near (fun i => R.back.elem (x i).1) i (rep_pts R.back i) (.of_forall fun _ => by
    simp only [Stage.Back.rep, inv_mul_cancel, dist_self]; exact (pos _).imp_left mem_of_mem_nhds)
  have sends (W) [Fence W] (D) (d : D ∈ poles W) : ∃ E ∈ poles W, (∀ w, E w ≤ D w + 1) ∧ H.under.Sends W D (E + |B| • border m) (H.seq a) := by
    by_cases ample : D.Ample; swap; · exact ⟨D, d, by simp, H.under.sends_zero ample⟩
    obtain ⟨E, pe, le, l, h⟩ := ruled.discs B W D d ample
    obtain ⟨v, lv, s⟩ := H.under.sends_of_product R.back kept (B := |B| + 4) pos pe (widen_mem pe |B|) (fun k => by
        have : 0 < E.deg k := (ample k).trans_le (by simpa using deg_nonneg (sub_nonneg.2 le) k)
        simp; positivity) <| by
      obtain ⟨μ, q, c⟩ := H.inside
      refine (zero.eventually_le_const q).mono fun n l => c.mp <| (rule (h n)).mp <| Z.fine (p := fun o N =>
        (∃ f, OnDiscs L X.A W E (E + |B| • border m) n (R.back.home ×ˢ region X.A W n) (|B| + 4) f ∧
          ∃ g : Equiv.Perm Site, (∀ s ∈ L.sites, g s = s) ∧ g • f.1 = a (H.index o) ∧ p (H.index o) ≤ f.2) →
        (Z.outline o).area.centre ∈ X.A.set μ → ∃ r ≥ p (H.index o), Product W _ (Z.outline o) N.depth n _ N.cut (N.integral (1, 0) E) _ _ (a (H.index o), r)) fun j => ?_
      refine eventually_imp fun ⟨f, h, g, fix, e, le⟩ => eventually_imp fun c => ?_
      exact (h.eventually pe fix (e ▸ o _ :  ∀ x, ((g • f.1) x).On _) (set_anti _ l c)).mono fun _ h => h.mono fun _ h => h.mono fun _ h u v => ⟨_, le, e ▸ h u v⟩
    replace s := s.add (H.under.acts_null (a := fun i x => H.seq a i x - H.seq a i (R.back.rep x)) pe (fun _ _ => (o ..).sub (o ..))
      fun x i => by simpa [Pi.neg_def] using neg_mem (inv x (pts_coords i)))
    exact ⟨E, pe, l, mul_one (H.seq a) ▸ Under.Sends.mul kept ⟨v, lv, by simpa [Pi.add_def] using s⟩ (H.under.incl le d pe)⟩
  refine ⟨kept, fun W _ D d => let ⟨_, e, _, s⟩ := sends W D d; ⟨_, widen_mem e _, s⟩, ⟨_, H.under.mem_forms R e V kept (widen_mem border_mem |B|) (fun D d => ?_)
    ⟨{z | z.2.1.1⁻¹ * z.2.2.1 ∈ (p (H.index (out z.1))).1 ∧ dist z.2.1.2.entry z.2.2.2.entry < (p (H.index (out z.1))).2},
      ⟨_, _, fun o => pos (H.index o), .of_forall fun _ _ _ => id⟩, fun x i y j γ => near (fun _ => γ) i j⟩⟩,
    fun x i => sub_eq_zero.1 ((limitBoundedOperator_sub V (kept.limited _ (rep_pts R.back i)) (kept.limited x i)).symm.trans (Limit.limitBoundedOperator_of_null V (inv x i)))⟩
  obtain ⟨E, e, l, s⟩ := sends _ D d
  refine s.mono (add_assoc D _ _ ▸ add_le_add_left (fun w => ?_) _) (widen_mem e _) (add_mem d (widen_mem border_mem _))
  by_cases i : (w.side, w.form) ∈ coords m; · exact (l w).trans (add_le_add_right (border_apply i) _)
  exact (((Finsupp.mem_supported' ..).1 e w i).trans ((Finsupp.mem_supported' ..).1 (add_mem d border_mem) w i).symm).le

theorem isInvariantFormSequence_seq (a : X.forms) : H.under.Held R e V (H.seq a.1) := by
  have key {a} (h : a ∈ X.Z.regular X.𝒦) : ∃ S : Set Site, S.Countable ∧ ∀ g : Equiv.Perm Site, (∀ s ∈ L.sites, g s = s) → g '' (S \ L.sites) ⊆ (C.room 4)ᶜ →
      H.under.Held R e V (H.seq (g • a)) := by
    induction h using Subring.closure_induction with
    | mem a h =>
      choose S l cS oS using h.1
      refine ⟨_, countable_iUnion cS, fun g f k => ?_⟩
      have o (j x) := ((oS j x).perm g).mono ((image_mono (subset_inter (subset_iUnion S j) (l j))).trans k)
      obtain ⟨B, n, t, h⟩ | ⟨c, t, d, rfl⟩ := h.2
      · exact H.held_seq_of_isFrac R e V ruled (fun j => ⟨_, (image_mono (l j)).trans (by rw [image_compl_eq g.bijective, Site.image_of_fix f]), (cS j).image g, (oS j · |>.perm g)⟩) o
          ⟨B, n, t, h.mono fun _ h => X.Z.perm h f⟩
      have x : G × Pt (m + 1) := (1, .torsion _ 0)
      exact .const ⟨⟨_, (countable_iUnion cS).image g, fun _ => ((oS _ x).mono (subset_iUnion S _)).perm g⟩, _, (H.tendsto.eventually d).mono fun _ d => d.perm g⟩ fun _ => o _ x
    | zero => exact ⟨∅, by simp, fun g _ _ => by rw [smul_zero]; exact .const (.const 0) fun _ => .zero⟩
    | one => exact ⟨∅, by simp, fun g _ _ => by rw [smul_one]; exact .const (.const 1) fun _ => .one⟩
    | neg a _ h => exact h.imp fun _ h => ⟨h.1, fun g f k => by rw [smul_neg, ← neg_one_mul]; exact .mul (.const (.const (-1)) fun _ => .neg .one) (h.2 g f k)⟩
    | add a b _ _ h k | mul a b _ _ h k =>
      obtain ⟨⟨_, s, h⟩, _, t, k⟩ := And.intro h k
      refine ⟨_, s.union t, fun g f l => ?_⟩
      rw [union_sdiff_distrib, image_union, union_subset_iff] at l
      first | rw [smul_add]; exact (h g f l.1).add (k g f l.2) | rw [smul_mul']; exact (h g f l.1).mul (k g f l.2)
  obtain ⟨S, c, h⟩ := key a.2.1.1
  choose T _ cT oT using AnnulusStageData.mem_sited a.2.1.1
  obtain ⟨Q, -, iQ, dQ⟩ := Stage.exists_room ((C.countable 4).union (countable_iUnion cT))
  obtain ⟨g, f, l⟩ := Limit.exists_perm_into (T := (C.room 4)ᶜ) (L.countable.union ((countable_iUnion cT).mono (sdiff_subset (t := C.room 4)))) (c.mono (sdiff_subset (t := L.sites)))
    (iQ.mono (by have := C.sites_subset 4; clear * - this dQ; grind))
  rw [← show g • a.1 = a.1 from funext₂ fun k x => (((oT k x).mono (subset_iUnion T k)).inter ((a.2.1.2 k x).mono (compl_subset_compl.2 H.sites))).fixed (f · <| .inr ·)]
  exact h g (f · <| .inl ·) (l.trans (union_subset (fun _ i => (i.2.resolve_left i.1.2).2) .rfl))

end Region.Holds
end SteinbergForms.Filling.Stokes
