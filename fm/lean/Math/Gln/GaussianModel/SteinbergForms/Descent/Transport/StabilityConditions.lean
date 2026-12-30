import Gln.GaussianModel.SteinbergForms.Descent.Transport.ExactFunctors.Defs
import Gln.GaussianModel.SteinbergForms.Descent.Transport.CoinTameConstants
import Gln.GaussianModel.SteinbergForms.Descent.Shadows.Defs
import Gln.GaussianModel.SteinbergForms.Descent.Angles.ConservativeWeights

noncomputable section

namespace SteinbergForms.Descent.Transport
open GaussianFoundations GaussianFoundations.Galois Lin.Sub Maass Cx Filter Topology Finset SteinbergRankThree.Picard.Slices Triangles Real

variable {k K F : Lin} [Tensor k] [Complete k] [IsRich k] [Tensor K] [Complete K] [IsRich K] [Tensor F] [Complete F] [IsRich F] {I : Type} [DecidableEq I]
  [Fintype I] {w : Weight I} {P R S : Set Site}

def _root_.SteinbergForms.Descent.Weight.HasCuts (w : Weight I) : Prop := ∀ (C : Type 1) [Triangles C] (K : Conditions I C), (K.σ w).HasCuts

section
variable (C : CoinSiteAssignment K I) (s : w.IsStable) (r : R.Countable) {E : Cx K (Finset I)}

def avoiding (w : Weight I) (r : R.Countable) : Angles (QuasiIsoClass (C.within (On Rᶜ))) := (C.conditions fun _ => .off r).σ w

include s

theorem scaled_conditions {Q Q' : Class K} (p : ∀ j, Movable (C.sites j) Q) (p' : ∀ j, Movable (C.sites j) Q') {E' c} (e : E.In (C.within Q))
    (e' : Cx.In E' (C.within Q')) (h : ∀ θ, C.rank w θ E' = C.rank w θ E * c) :
    Scaled ((C.conditions p').σ w) (cl _ E') c ((C.conditions p).σ w) (cl _ E) := fun θ => by
  simp only [C.conditions_χ p s e, C.conditions_χ p' s e', CoinSiteAssignment.χ, h, mul_finsum]; congr! 2; ring

theorem apt (cuts : w.HasCuts) : StabilityHypotheses (avoiding C w r) (C.all ∪ R) (∑ S, (w S).1 / C.unit S) where
  pos := sum_nonneg fun S _ => div_nonneg (Angle.stable_nonneg s S) (C.unit_pos S).le
  mem _ _ _ _ o := ⟨C.cls_of_off (On.mono o (by simp)), On.mono o (by simp)⟩
  cuts {Y} y E e θ ε pos := by
    have p (j) : Movable (C.sites j) (On (R ∪ Y)ᶜ : Class K) := .off (r.union y)
    replace e : E.In (C.within (On (R ∪ Y)ᶜ)) := fun n j => ⟨(e n j).1.1, Set.compl_union .. ▸ On.inter (e n j).1.2 (e n j).2⟩
    obtain ⟨_, _, cut⟩ := (cuts _ (C.conditions p)).exists_isCut (cl _ E) θ pos
    obtain ⟨A, f, a, rfl, rfl⟩ := (tri_iff e).1 cut.tri
    have up {E : Cx K _} (e : E.In (C.within (On (R ∪ Y)ᶜ))) : E.In (C.within (On Rᶜ)) := fun n j => (e n j).imp_right (On.mono · (by simp))
    have k {E : Cx K _} (e) := scaled_conditions (E := E) (c := 1) C s p (fun _ => .off r) e (up e) (by simp)
    exact ⟨A, f, fun n j => ⟨up a n j, On.mono (a n j).2 (by simp)⟩, ((k a).above θ).trans_le (by simpa using cut.above_le),
      ((k (a.cone e f)).below θ).trans_le (by simpa using cut.below_le)⟩
  cut e o i := scaled_conditions C s _ _ e (isIn_cut e fun _ => ⟨C.cls_of_off (On.mono o (by simp)), On.mono o (by simp)⟩)
    (CoinSiteAssignment.rank_cut s (e.mono fun _ => inf_le_left) (On.mono o (by simp)) i)
  mass_le e h := by
    grw [avoiding, C.conditions_mass _ s e, CoinSiteAssignment.mass_le s (e.mono fun _ => inf_le_left), sum_mul]; refine sum_le_sum fun S _ => ?_
    have := Angle.stable_nonneg s S; have := C.unit_pos S
    grw [h]; exact le_of_eq (by ring)

theorem wide_conditions {Q : Class K} (p : ∀ j, Movable (C.sites j) Q) (e : E.In (C.within Q)) : wide ((C.conditions p).σ w) 0 (cl _ E) = C.tails w 0 E := by
  simp only [wide, Angles.above, Angles.below, C.conditions_h p s e, CoinSiteAssignment.tails]

theorem sum_test_le {T : Test K I} {Z ε t} (c : T.Correct C (w.turn 1 (-(π / 2) - t)) Z ε) (all : T.coins = univ) (sub : Z ⊆ R) (e : E.In (C.within (On Rᶜ)))
    (D : Finset ℤ) : ∑ n ∈ D, |(T.act E).h n ∅ - (avoiding C w r).h (t + n * π) (cl _ E)| ≤ ε * C.size E := by
  have h := c.h_act (S₀ := ∅) (fun n j => (e n j).imp_right (On.mono · (Set.compl_subset_compl.2 sub))) (by simp)
  have k (u : Weight I) : u.mul (.single ∅) univ = u := by ext <;> simp [Weight.mul, Weight.single]
  simp only [all, k, Shadow.Nice.rank_turn s (e.mono fun _ => inf_le_left) zero_le_one, CoinSiteAssignment.unit, prod_empty, div_one, one_mul,
    show ∀ x, x - π / 2 - (-(π / 2) - t) = t + x from fun _ => by ring, ← C.conditions_h (fun _ => .off r) s e] at h
  have z : ∀ᶠ n : ℤ in cofinite, (avoiding C w r).h (t + n * π) (cl _ E) = 0 := Int.cofinite_eq ▸
    ⟨(tendsto_atBot_add_const_left _ t ((tendsto_intCast_atBot_iff.2 tendsto_id).atBot_mul_const pi_pos)).eventually (Angles.h_atBot ..),
      (tendsto_atTop_add_const_left _ t (tendsto_intCast_atTop_atTop.atTop_mul_const pi_pos)).eventually (Angles.h_atTop ..)⟩
  have f := eventually_cofinite.1 (z.and (T.act E).eventually_h)
  refine le_trans ?_ h
  change _ ≤ ∑ᶠ n : ℤ, |(T.act E).h n ∅ - (avoiding C w r).h (t + n * π) (cl _ E)|
  rw [finsum_eq_sum_of_support_subset (s := D ∪ f.toFinset) _ fun n h => mem_union_right _ (f.mem_toFinset.2 fun z => h (by simp [z]))]
  exact sum_le_sum_of_subset_of_nonneg subset_union_left fun _ _ _ => abs_nonneg _

end

theorem exists_correct_on (C : CoinSiteAssignment k I) (s : w.IsStable) (room : R.Infinite) (dR : Disjoint R C.all) {δ} (pos : 0 < δ) :
    ∃ (T : Test k I) (Z : _), T.coins = univ ∧ Z ⊆ R ∧ T.Correct C w Z δ := by
  obtain ⟨T, Z, all, -, c⟩ := Test.exists_correct C s univ Set.countable_empty pos
  obtain ⟨g, fix, into⟩ := exists_perm_into C.countable_all c.countable room c.disjoint.symm dR.symm
  refine ⟨_, _, by exact all, into, (c.copy g).congr ⟨rfl, fun j _ => ?_⟩ (dR.mono_left into)⟩
  have f (s m) := fix s (C.subset_all j m)
  exact ⟨Set.EqOn.image_eq_self fun s m => f s (.inl m), Set.EqOn.image_eq_self fun s m => f s (.inr m), On.fixed (C.on_swap j) f⟩

theorem sum_abs_le {s : Finset ℤ} {a b c d : ℤ → ℝ} {x y z} (p : ∑ n ∈ s, |b n - a n| ≤ x) (q : ∑ n ∈ s, |b n - c n| ≤ y) (r : ∑ n ∈ s, |c n - d n| ≤ z) :
    ∑ n ∈ s, |a n - d n| ≤ x + y + z := by
  grw [← p, ← q, ← r, ← sum_add_distrib, ← sum_add_distrib]; exact sum_le_sum fun n _ => abs_sub_comm (a n) (b n) ▸ dist_triangle4 (a n) (b n) (c n) (d n)

variable {i : SitedFieldEmbedding k K} {e : SitedFieldEmbedding K F} {B : K.Sub Unit} (m : Mixing i e B S P) (C : CoinSiteAssignment k I) (s : w.IsStable) (r : R.Countable) (room : R.Infinite)
  (dR : Disjoint R C.all) (dP : Disjoint P (C.all ∪ R))
include s room dR dP

theorem approaches {G : Cx F (Finset I)} {M : m.W → Like K G} (f : m.track.Follows M) (g : G.In ((C.map (e.comp i)).within (On Rᶜ)))
    (h : ∀ᶠ v in m.l, (M v).cx.In ((C.map i).within (On Rᶜ))) :
    Approaches (avoiding (C.map (e.comp i)) w r) (avoiding (C.map i) w r) m.l (fun v => cl _ (M v).cx) (cl _ G) := fun t ε pos => by
  obtain ⟨δ, δ0, small⟩ := exists_pos_mul_lt (half_pos pos) (∑ S, (G.size S + 1) / C.unit S + (C.map (e.comp i)).size G)
  obtain ⟨T, Z, all, sub, c⟩ := exists_correct_on C (s.turn (-(π / 2) - t) zero_le_one) room dR δ0
  have o : On Pᶜ T.sub := On.mono c.on_sub (Set.union_subset (sub.trans Set.subset_union_right)
    (Set.iUnion₂_subset fun j _ _ h => .inl (C.subset_all j (.inl h))) |>.trans dP.subset_compl_left)
  have f' := f.act (T.map i.toHom).oper e fun _ => m.const o
  filter_upwards [h, eventually_all.2 fun j => f.confined.eventually_sum (m.track.h (f.rel · j)) one_pos,
    f'.confined.eventually_sum (m.track.h (f'.rel · ∅)) (half_pos pos)]
    with v h size near D
  have l : (C.map i).size (M v).cx ≤ ∑ S, (G.size S + 1) / C.unit S := sum_le_sum fun S _ => div_le_div_of_nonneg_right (size_le fun D => by
    grw [← sum_h_le D, ← size S D, ← sum_add_distrib]; exact sum_le_sum fun _ _ => sub_le_iff_le_add'.1 (le_abs_self _)) (C.unit_pos S).le
  exact (sum_abs_le (sum_test_le (C.map i) s r (c.map i) all sub h D) (near D) (sum_test_le (C.map (e.comp i)) s r (c.map (e.comp i)) all sub g D)).trans
    (by linear_combination δ * l + small.le)

theorem suits (cuts : w.HasCuts) (cP : P.Countable) (cS : S.Countable) (o : On S B) (dS : Disjoint S (C.all ∪ R)) (d : Disjoint P S) {B'}
    (sp : Splitter (fun j => (C.map i).within (On Rᶜ) j ⊓ On Sᶜ) B B' (avoiding (C.map i) w r))
    (p : ∀ j, Movable ((C.map (e.comp i)).sites j) (C.tame (e.comp i) P ⊓ On (R ∪ S)ᶜ)) : ∃ M,
    m.Suits (avoiding (C.map i) w r) (avoiding (C.map (e.comp i)) w r) (((C.map (e.comp i)).conditions p).σ w) (C.all ∪ R) M B' := by
  have le (j) : (C.map (e.comp i)).within (C.tame (e.comp i) P ⊓ On (R ∪ S)ᶜ) j ≤ (C.map (e.comp i)).within (On Rᶜ) j := fun _ _ _ h => ⟨h.1, On.mono h.2.2 (by simp)⟩
  have off := e.on (On.mono o dS.subset_compl_right)
  have mem (j) := (apt (C.map (e.comp i)) s r cuts).mem j off
  refine ⟨_, apt _ s r cuts, sp, (CoinSiteAssignment.cls_mono _).inf monotone_const, o, (C.countable_all.union r).union cS, dS, (dP.union_right d).symm, cuts _ _,
    fun j _ _ X x => ?_, le, mem, fun g => scaled_conditions _ s _ _ g (g.mono le) (by simp), fun g => scaled_conditions _ s _ _ g (isIn_cut (g.mono le) mem) ?_,
    approaches m C s r room dR dP⟩
  · have dP' := dP.mono_right Set.subset_union_left
    refine plain_mono (fun _ _ Y y => ?_) le_rfl (C.tame_off cP dP' (C.plain_of_tame cP dP' x.2.1 fun l => ((CoinSiteAssignment.cls_iff _).1 x.1 l).2) x.2.2 (r.union cS)
      (by clear * - dR dP dS d; sites))
    exact ⟨⟨⟨CoinSiteAssignment.cls_map y.1.1 i, i.on (On.mono y.2 (by simp))⟩, i.on (On.mono y.2 (by simp))⟩, y.1.2⟩
  · exact e.rk_eq B ▸ CoinSiteAssignment.rank_cut s (g.mono fun _ => inf_le_left) (On.mono off (by simp)) fun n j => (On.indep_compl (On.inr (e.on o)) (g n j).2.2).symm

end SteinbergForms.Descent.Transport
