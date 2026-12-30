import Gln.GaussianModel.Varieties.Contraction.SpecialCycles
import Gln.GaussianModel.Varieties.Contraction.Span
import Gln.GaussianModel.Varieties.Contraction.IntersectionNumbers.ThickDiagonal

set_option linter.unusedSectionVars false
set_option maxSynthPendingDepth 5
noncomputable section
namespace GaussianVarieties.Contract
open Filter Topology Module RamanujanBound Function Finset Local.Value GaussianCohomology GaussianFoundations.Laurent
open Jets (rlen)

attribute [local irreducible] Local.Value.eval Local.Value.map Local.Mod.tensAct Local.Value.sub Local.Value.part Local.Value.mark Germs.dim Germs.defect
  Layout.Kernel.value Layout.Kernel.part Layout.Kernel.δ

variable {A F R α J : Type} [CommRing A] [IsDomain A] [IsPrincipalIdealRing A] [Algebra A Qbar] [Flat A Qbar] [Transfer.Rational A] [Fintype α] [Fintype J] {S T : Blocks} [Nonempty S.ι]
  {X : Variety A} [e : Embedded X S] [Jets.Base X] [OpField F] [Algebra Qbar F] [OpField R] [Algebra Qbar R] {γ : Germs F R} {side : S.ι → Bool} (g : Good X γ side Weil.curve)

theorem exists_small (K : ℝ) {ε : ℝ} (p : 0 < ε) : ∃ δ > 0, δ ≤ 1 ∧ K * δ < ε := ((eventually_mem_nhdsWithin (s := .Ioi 0)).and
  (((eventually_le_nhds one_pos).and (((continuous_const_mul K).tendsto' 0 0 (mul_zero K)).eventually_lt_const p)).filter_mono nhdsWithin_le_nhds)).exists

theorem abs_div_sub_le {a b r ε : ℝ} (p : 0 < r) : |a / r - b| ≤ ε ↔ |a - b * r| ≤ ε * r := by rw [div_sub' p.ne', abs_div, abs_of_pos p, div_le_iff₀ p, mul_comm r]

theorem far_inf {Λ M : Type} [Ring Λ] [BigLength Λ] [AddCommGroup M] [Module Λ M] {P P' N : Submodule Λ M} [FinLen Λ P] [FinLen Λ P'] {δ} (l : P ≤ P') (h : rlen Λ P' - rlen Λ P ≤ δ) :
    far (P ⊓ N) .id (P' ⊓ N) ≤ δ ∧ rlen Λ ↥(P ⊓ N ⊓ LinearMap.id.ker) ≤ δ := by
  rw [far_eq, Fibre.realLength_bot (inf_le_right.trans LinearMap.ker_id.le), Submodule.comap_id, inf_eq_left.2 (inf_le_inf_right N l)]
  constructor <;> linarith [abs_le.1 (abs_rlen_inf_sub_le N l)]

namespace Layout.Kernel
variable {G : Local A} {L : Layout S G} {tw c C} (K : L.Kernel X tw c C) (z : G.O) [Central z] {Λ : Type} [Ring Λ] [BigLength Λ] (M : G.Mod Λ (L.integral X)) (N : ℤ → Submodule Λ M)

def omega (a : ℤ) (c : ℚ) : Submodule Λ (K.out Unit L X M) := (L.thickened Λ X z).terms K M N 1 a a c ⊓ (K.d Unit L X M 0).ker

variable {z M N}

theorem graded_omega (h : L.Sheaf X z M N) (a) : L.Graded X z _ (K.omega z M N a) := ((L.thickened Λ X z).graded (K.fine_part (h.fine _) 1) _).ker (L.hom_lift X (K.linear_δ M 0).hom)

theorem omega_eq (a c) : K.omega z M N a c = .pi .univ fun _ => L.top X (L.sec X (K.value M)).toValue (K.smooth M N a a) c ⊓ L.ideal X _ (a + tw 1 : ℤ) c := by
  have ev l (s : K.out Unit L X M) : (L.sec X _).eval l (K.d Unit L X M 0 s ()) = K.δ M 0 ((L.sec X _).eval l (s ())) := (K.linear_δ M 0).hom.eval ..
  exact le_antisymm (fun s ⟨m, z⟩ a u => have m := m a u; ⟨⟨Local.Value.mem_sub.2 fun l =>
    ⟨Local.Value.mem_sub.1 m.1.1 l, (ev l s).symm.trans ((congrArg _ (congrFun z ())).trans (map_zero _))⟩, m.1.2⟩, m.2⟩) fun s m => have m := m () trivial
      ⟨fun _ _ => ⟨⟨Local.Value.mem_sub.2 fun l => (Local.Value.mem_sub.1 m.1.1 l).1, m.1.2⟩, m.2⟩,
        funext fun _ => Tens.ext fun l => (ev l s).trans ((Local.Value.mem_sub.1 m.1.1 l).2.trans (map_zero _).symm)⟩

variable (X tw c C) in
theorem eventually_omega : ∀ᶠ n : ℕ in atTop, ∀ a ≥ n, ∀ b ≥ n, ∀ᶠ B : ℝ in atTop, ∀ {G : Local A} {L : Layout S G} (K : L.Kernel X tw c C) {z} [Central z] {Λ : Type} [Ring Λ] [BigLength Λ]
    {M : G.Mod Λ _} {N σ}, L.Within X z a n σ 0 M N → rlen Λ (K.omega z M N a b) ≤ B * σ ∧ L.degreeDefect X (K.out Unit L X M) (K.omega z M N a ·) b ≤ 0 := by
  obtain ⟨r, B, B0, conv⟩ := exists_double X X tw c C
  obtain ⟨m, st⟩ := (eventually_steady X).exists
  filter_upwards [eventually_ge_atTop (r + m)] with n hn a ha b hb
  obtain ⟨D, le⟩ := (eventually_near (a := a) (n := r) fun i _ => eventually_near (a := b) (n := r) fun j _ => have ⟨D, h⟩ := (Ord.ofWord X [j.toNat]).exists_finrank i.toNat
    (eventually_ge_atTop D).mono fun _ l u p => (h u p).trans l).exists
  filter_upwards [eventually_ge_atTop (B * D)] with H big G L K z _ Λ _ _ M N σ h
  refine (conv K (L.thickened Λ X z) (a := a) (b := b) (D := D) h.1 le_rfl (fun i j x y => ?_) fun i l => h.2 i (by omega)).imp
    (·.trans (by rw [add_zero, ← mul_assoc]; exact mul_le_mul_of_nonneg_right big (realLength_nonneg.trans (h.2 a (by simp)).1))) (·.1.trans_eq (by simp))
  replace le t := le i x j y _ (L.pos t)
  rw [abs_le] at x y
  lift i to ℕ using by omega
  lift j to ℕ using by omega
  have pos t : 0 ≤ finrank Qbar ((Ord.ofWord X [j]).baseChangeToQbar (L.u t) i) / S.vol (L.u t ·) ^ 2 := by positivity
  have t := tendsto_ultra G.filter fun t => (abs_of_nonneg (pos t)).trans_le (le t)
  refine ⟨_, ⟨ge_of_tendsto' t pos, le_of_tendsto' t le⟩, fun Q N f => ?_⟩
  have k := st i (by omega) j (by omega) L z f
  rw [zero_mul]; exact ⟨abs_nonpos_iff.2 (sub_eq_zero.2 (k.2 t)), k.1⟩

end Layout.Kernel

variable (X γ) in
theorem eventually_dim_spots (mov : ∀ k, S.moving k) : ∀ᶠ a : ℕ in atTop, ∀ d ≥ a, ∀ n ≥ a,
    γ.dim (ofMarks F (.range (spot (S := S)))) (Sum.elim d n) ≤ (Ord.ofWord X [n]).number d 1 γ (∅ : Problem S F Unit) := by
  filter_upwards [eventually_formsIn (S.var Qbar), eventually_link X] with a near link d hd n hn
  refine le_of_forall_pos_le_add fun ε p => ?_
  obtain ⟨s, h⟩ := near (d + n) ε p
  refine (γ.dim_anti (Set.image_mono (Set.image_subset_range spot s))).trans (le_of_tendsto_of_tendsto' (Class.tendsto_share ((S.var Qbar).prod (S.var Qbar)) γ (Set.toFinite _) _)
    (((Ord.ofWord X [n]).tendsto_number γ (fun _ => one_pos) _).add_const ε) fun i => ?_)
  have pos (_ : S.ι) := γ.pos i
  have v := pow_pos (Fibre.vol_pos pos) 2
  have un : (S.prod S).units (γ.n i) = Sum.elim (fun _ => γ.n i) fun _ => γ.n i := by ext (k | k) <;> exact if_pos (mov k)
  have := (h _ pos (d • _) ⟨by gcongr, by gcongr <;> simp⟩ (n • _) ⟨by gcongr, by gcongr <;> simp⟩).trans
    (add_le_add (Nat.cast_le.2 ((finrank_thickDiagonalForms X (fun _ => γ.n i) d n).trans_eq (link d hd n hn _ pos).2)) le_rfl)
  rw [show (fun _ => 1) * S.units (γ.n i) = fun _ => γ.n i by ext; simp [Blocks.units, mov], Problem.map, Set.image_empty, rdim_inside_empty_eq_finrank (Ord.baseChangeToQbar_le _ _)]
  refine .trans (Eq.le ?_) ((div_le_div_of_nonneg_right this v.le).trans_eq (div_add' _ _ _ v.ne').symm)
  rw [Class.share, un]
  rw [show (S.prod S).volAt (γ.n i) = (S.vol fun _ => γ.n i) ^ 2 from (Fintype.prod_sum_type _).trans (by simp [Blocks.units, mov, sq, Blocks.vol])]
  refine congrArg (fun g => (finrank Qbar (Class.formsIn _ g) / _ : ℝ)) (funext ?_)
  rintro (k | k) <;> exact (congrArg _ (Nat.cast_mul ..).symm).trans (Int.ceil_natCast _)

namespace Good

theorem exists_shallow (t) : ∃ (Λ : Type) (_ : Ring Λ) (_ : BigLength Λ) (Q : (g.v t).Value Λ) (N : _), Q.Fine (g.v t).π N ∧ 0 < rlen Λ N := by
  obtain ⟨k, f⟩ := (g.eventually_fine t 0).exists
  refine ⟨_, _, inferInstance, g.deep t 0, ?_⟩
  have p := one_pos.trans_eq (g.rlen_top_deep_eq_one t 0).symm
  generalize (⊤ : Submodule (g.Λ t 0) (g.deep t 0)) = N at f p
  induction k generalizing N with
  | zero => exact ⟨N, pow_one (g.v t).π ▸ f, p⟩
  | succ k ih =>
    have := f.fin
    have c o q := op_comm (Q := g.deep t 0) ((g.v t).π_comm o) q
    obtain p | p := lt_or_lt_of_add_lt_add ((add_zero 0).trans_lt (p.trans_eq (rlen_eq_rlen_inf_ker_add_rlen_map N ((g.deep t 0).op (g.v t).π))))
    exacts [⟨N ⊓ ((g.deep t 0).op (g.v t).π).ker, ⟨f.whole.inf fun o q (m : _ = _) => (c o q).trans (by rw [m, map_zero]), fun _ => And.right, inferInstance⟩, p⟩,
      ih _ ⟨fun o => Set.forall_mem_image.2 fun q m => ⟨_, f.whole o q m, c o q⟩, Set.forall_mem_image.2 fun q m => by rw [← End.mul_apply, ← map_mul, ← pow_succ, f.kill q m], inferInstance⟩ p]

theorem eventually_thick (mov : ∀ k, S.moving k) (even : g.Even) : ∀ᶠ a : ℕ in atTop, ∀ d ≥ a, ∀ n ≥ a, ∀ δ > 0, ∀ᶠ U in parts (.range spot), ∀ᶠ t in g.filter,
    ∀ {Λ : Type} [Ring Λ] [BigLength Λ] {Q : (g.v t).Value Λ} {N}, Q.Fine (g.v t).π N →
    letI P := ((g.L t).thickened Λ X (g.v t).π).sub Q N d n; letI P' := (g.L t).sol₂ X Q N (g.L t) X (ofMarks _ U) d n; P ≤ P' ∧ rlen Λ P' - rlen Λ P ≤ δ * rlen Λ N := by
  filter_upwards [even, eventually_dim_spots X γ mov, Layout.eventually_steady X, Layout.eventually_le X, eventually_fits_word X, eventually_gt_atTop 0,
    eventually_forall_ge_atTop.2 (S.prod S).eventually_divides] with a even dim st le fits a0 dvd d hd n hn δ p
  have high : ∀ k ∈ [d, n], a ≤ k := by simp [hd, hn]
  filter_upwards [eventually_parts _, ((tendsto_map'_iff (f := (γ.dim (S := S.prod S) · (Sum.elim d n))) |>.2 (γ.tendsto_dim_part (ofMarks F (.range (spot (S := S)))) _)).comp
    (tendsto_image_parts _ _)).eventually_le_const ((dim d hd n hn).trans_lt (lt_add_of_pos_right _ (half_pos p)))] with U sub near
  filter_upwards [g.generic₂ X X (by simp) g.isUnitLayout_at_each_place g.isUnitLayout_at_each_place (W := ofMarks _ U) (sub.1.image _) (a0.trans_le hd) (a0.trans_le hn) (dvd _ (le_min hd hn)) _ (half_pos p)] with t h Λ _ _ Q N f
  replace h := le_of_abs_le (h.1 Q N f.kill f.whole f.fin.1)
  beta_reduce at h; rw [map_ofMarks rfl, map_ofMarks rfl] at h
  rw [(st d hd n hn _ _ f).2 (g.tendsto_rank (E := .ofWord X [n]) mov t (a0.trans_le <| high · ·) fun ε p =>
    (fits _ d high ε p).imp fun _ h => ⟨h.1, (tendsto_smul (g.scale_pos t)).eventually h.2.1⟩), Ord.number_empty _ _ (g.scale_pos t), even _ d t high, ← Ord.number_empty (s := 1) _ _ fun _ => one_pos]
  exact ⟨le d hd n hn _ _ Q N U sub.2, by linear_combination h + mul_le_mul_of_nonneg_right (show γ.dim (ofMarks F U) _ ≤ _ from near) (realLength_nonneg : 0 ≤ rlen Λ N)⟩

variable [IsHard (lin R)] [AlgClosed R] [IsHard (lin F)] [AlgClosed F] [γ.HasModels] {β : J → Type} [∀ j, Fintype (β j)] {x : J → ℝ}

theorem eventually_relation (Y : Variety Qbar) [Embedded Y T] {V : Problem T F α} {W : ∀ j, Problem T F (β j)} (c : γ.IsCycle V) (d : ∀ j, γ.IsCycle (W j))
    (eq : ∑ j, x j • γ.cl Y (W j) = γ.cl Y V) : ∀ᶠ m : ℕ in atTop, ∀ {f grid}, (∀ b ∈ grid, ∀ k, (m : ℝ) ≤ b k) → g.Tests (T := T) f grid → ∃ y : J → ℝ,
    letI P {α : Type} [Fintype α] (W : Problem T F α) (y : ℝ) := ∀ V : Problem T g.lifts α, V.map g.germ = W →
      Tendsto (fun p : Problem .. × ℕ => f p.2 (p.1.map (g.term p.2))) ((parts V).curry g.filter) (𝓝 y)
    (∀ j, P (W j) (y j)) ∧ P V (∑ j, x j * y j) := by
  let _ : ∀ j : Option J, Fintype (j.elim α β) := Option.rec ‹_› ‹_›
  obtain ⟨a, h⟩ := (Germs.tests_sum_eq_zero_iff_sum_cl_eq_zero (X := Y) (γ := γ) (α := (Option.elim · α β)) univ (Option.elim · (-1) x) (W := Option.rec V W) (Option.rec c d)).2 <| by
    rw [Fintype.sum_option]; exact (congrArg₂ _ (neg_one_smul ℝ _) eq).trans (neg_add_cancel _)
  have up {P : _ → Prop} (h : ∀ᶠ b : T.ι → ℝ in atTop, P b) : ∀ᶠ m : ℕ in atTop, ∀ b : T.ι → ℝ, (∀ k, m ≤ b k) → P b :=
    have ⟨a, h⟩ := eventually_atTop.1 h; (eventually_all.2 (tendsto_natCast_atTop_atTop.eventually_ge_atTop <| a ·)).mono fun _ l b k => h b fun i => (l i).trans (k i)
  filter_upwards [up (eventually_ge_atTop a), up c, up (eventually_all.2 d)] with m a c d f grid high ⟨μ, C, test, lim⟩
  refine ⟨_, fun j V q => q ▸ lim V fun b m => q ▸ d b (high b m) j, fun U q => ?_⟩
  have := h μ grid C (fun b m => a b (high b m)) test
  rw [Fintype.sum_option, Option.elim_none (-1), neg_one_mul, neg_add_eq_zero] at this
  subst q; exact (lim U fun b m => c b (high b m)).trans_eq (congrArg _ this)

variable (Y : Variety Qbar) [Embedded Y S] (W : J → g.Special)

structure Family (μ : ∀ t, (g.L t).Func X) (w b : ℕ) (B : ℝ) (c : J → ℕ → ℝ) : Prop where
  pos : 0 < B
  adds (t : ℕ) : ∀ ε ≥ (1 / (t + 1) : ℝ), (g.L t).Adds X (μ t) (g.v t).π ((range (w + S.width + 2)).map (addRightEmbedding b)) B ε
  counts (j) : ∃ V : Problem S g.lifts _, V.map g.germ = (W j).moved ∪ (W j).fixed ∧ g.CountsOn μ V (c j)

variable (top : ↑g.filter ≤ (atTop : Filter ℕ))
include top

variable {g W} in
theorem Family.toAdds {μ w b B c} (h : g.Family W μ w b B c) : g.Adds μ ((range (w + S.width + 2)).map (addRightEmbedding b)) :=
  ⟨B, h.pos, _, tendsto_one_div_add_atTop_nhds_zero_nat.mono_left top, fun t => ⟨by positivity, h.adds t _ le_rfl⟩⟩

set_option maxHeartbeats 400000 in
theorem eventually_counts {V : Problem S F α} (cyc : γ.IsCycle V) (eq : ∑ j, x j • γ.cl Y ((W j).moved ∪ (W j).fixed) = γ.cl Y V) : ∀ᶠ b in atTop, ∀ w, ∀ B > 0,
    ∀ U : Problem S g.lifts α, U.map g.germ = V → ∀ ε > 0, ∀ᶠ U : Problem .. in parts U, ∀ μ c, g.Family W μ w b B c → ∀ᶠ t in g.filter,
      (g.v t).Near ε (∑ j, x j * c j t) fun Q N => μ t (((g.L t).sec X Q).pi α) ((g.L t).sol X Q N (U.map (g.term t))) := by
  filter_upwards [g.eventually_relation Y cyc (W · |>.isCycle) eq, g.eventually_tight cyc, eventually_forall_ge_atTop.2 ((eventually_gt_atTop 0).and S.eventually_divides)]
    with b rel tight dvd w B B0 U₀ germ ε ε0
  obtain ⟨D, dims⟩ := ((Set.finite_lt_nat (w + 2 * S.width + 3)).eventually_all.2 fun a _ => eventually_ge_atTop (γ.dim V (a + b : ℕ))).exists
  obtain ⟨K, fills⟩ := exists_fills X w B0.le D
  obtain ⟨δ, δ0, δ1, lt⟩ := exists_small K ε0
  replace tight := tight U₀ germ (w + 2 * S.width + 3) δ δ0
  filter_upwards [tight, eventually_parts _] with U tU sub μ c h
  let bad t {Λ : Type} [Ring Λ] [BigLength Λ] (Q : (g.v t).Value Λ) (N : Submodule Λ Q) :=
    ε * rlen Λ N < |μ t (((g.L t).sec X Q).pi α) ((g.L t).sol X Q N (Problem.map (g.term t) U)) - (∑ j, x j * c j t) * rlen Λ N|
  by_contra n
  choose Λ _ _ Q N fine pos wit using fun t => show ∃ (Λ : Type) (_ : Ring Λ) (_ : BigLength Λ) (Q : (g.v t).Value Λ) (N : _), Q.Fine (g.v t).π N ∧ 0 < rlen Λ N ∧
      (holds (tU.and (Ultrafilter.eventually_not.2 n)) t → bad t Q N) by
    by_cases k : holds (tU.and (Ultrafilter.eventually_not.2 n)) t; swap
    · obtain ⟨Λ, _, _, Q, N, a, b⟩ := g.exists_shallow t; exact ⟨Λ, _, _, Q, N, a, b, k.elim⟩
    refine by_contra fun n => k.2 @fun Λ _ _ Q N a b c => not_lt.1 fun l => n ⟨Λ, _, _, Q, N, ⟨b, a, ⟨c⟩⟩, realLength_nonneg.lt_of_ne' fun z => l.not_ge ?_, fun _ => l⟩
    rw [z, mul_zero, mul_zero, sub_zero]
    refine ((h.adds t _ le_rfl).bounded (Place.graded_sol ⟨b, a, ⟨c⟩⟩ _)).trans (mul_nonpos_of_nonneg_of_nonpos B0.le (sum_nonpos (forall_mem_map.2 fun i l => ?_)))
    simpa only [z, mul_zero, sub_zero] using! le_of_abs_le (k.1 i (by rw [mem_range] at l; omega) ⟨b, a, ⟨c⟩⟩).1
  obtain ⟨grid, high, tests⟩ := (h.toAdds top).exists_tests_sol_div pos (forall_mem_map.2 fun _ _ => dvd _ le_add_self) fine fun _ => rfl
  obtain ⟨y, lim, main⟩ := rel (fun a m k => by obtain ⟨_, n, rfl⟩ := high a m; obtain ⟨i, -, rfl⟩ := Finset.mem_map.1 n; simp) tests
  have conv j : Tendsto (c j) g.filter (𝓝 (y j)) := Metric.tendsto_nhds.2 fun η p => by
    obtain ⟨V, q, counts⟩ := h.counts j
    obtain ⟨_, a, b⟩ := ((counts _ (half_pos p)).and (Metric.tendsto_nhds.1 (lim j V q) _ (half_pos p))).exists
    filter_upwards [a, b] with t a b
    refine (dist_triangle_left ..).trans_lt ((add_lt_add_of_le_of_lt ?_ b).trans_eq (add_halves η))
    exact (abs_div_sub_le (pos t)).2 (a _ _ (fine t).kill (fine t).whole (fine t).fin.1)
  have near := (main U₀ germ).dist (tendsto_iterate (f := fun p => ∑ j, x j * c j p.2) tendsto_const_nhds (.of_forall fun _ => tendsto_finsetSum univ fun j _ => (conv j).const_mul (x j)))
  obtain ⟨V, near, tV, le⟩ := ((eventually_curry_iff.1 (near.eventually_le_const ((dist_self _).trans_lt (sub_pos.2 lt)))).and
    (tight.and (sub.1.eventually_all.2 fun _ n => eventually_mem_parts (sub.2 n)))).exists
  obtain ⟨t, near, tV, k, l⟩ := (near.and (tV.and ((tU.and (Ultrafilter.eventually_not.2 n)).and (top (tendsto_one_div_add_atTop_nhds_zero_nat.eventually_le_const δ0))))).exists
  refine (wit t k).not_ge ((dist_triangle_left (α := ℝ) ..).trans ((add_le_add (fills ⟨δ0.le, δ1⟩ (h.adds t δ l) k.1 (fine t) (Place.graded_sol (fine t) (Problem.map (g.term t) V)) fun i l =>
    ⟨dims i l, inf_le_inf_left _ (biInf_mono (Set.image_mono le)), by linear_combination (abs_le.1 (tV i l (fine t)).1).1, (tV i l (fine t)).2⟩)
      ((abs_div_sub_le (pos t)).1 near)).trans_eq (by ring)))

set_option maxHeartbeats 1000000 in
theorem eventually_vanish (mov : ∀ k, S.moving k) (even : g.Even) (Z : Variety A) [Embedded Z (Weil.curve.blocks false)] [Jets.Base Z]
    (span : Submodule.span ℝ (.range fun j => γ.cl Y ((W j).moved ∪ (W j).fixed)) = ⊤) (tw c C) : ∀ᶠ n : ℕ in atTop, ∀ a ≥ n, ∀ b ≥ n, ∀ {μ w B} {r : ℕ → ℝ}
    (K : ∀ t, (g.L t).Kernel X tw c C) {Λ : ℕ → Type} [∀ t, Ring (Λ t)] [∀ t, BigLength (Λ t)] {M : ∀ t, (g.v t).Mod (Λ t) _} {N : ∀ t, _}, g.Family W μ w b B 0 → (∀ t, 0 < r t) →
    (∀ t, (g.L t).Within X (g.v t).π a n (r t) 0 (M t) (N t)) → Tendsto (fun t => μ t _ ((K t).omega (g.v t).π (M t) (N t) a) / r t) g.filter (𝓝 0) := by
  obtain ⟨I, _, tw', c', B, α, β, _, _, ψ, φ, cyc, spans⟩ := exists_chain_span Z γ mov mov Y Y
  choose n₁ odd using fun i => g.exists_odd Z (tw := tw' i) (c := c' i) tw c C
  have diag (j : ℕ) : Tendsto (fun d : ℕ => (d + j, d)) atTop atTop := ((tendsto_add_atTop_nat j).prod_atTop tendsto_id).comp tendsto_atTop_diagonal
  obtain ⟨d, spans, h⟩ := (spans.and (eventually_all.2 fun i => ((diag 0).eventually ((B i).isCycle_comp (cyc i).1 (cyc i).2)).and
    ((eventually_all.2 fun j : Fin 2 => (diag j).eventually ((B i).isCycle_free S (cyc i).2)).and
      (odd i (B i) ((cyc i).1.mono fun a => (γ.defect_along Fibre.Generic.evenSites a).trans) (cyc i).2)))).exists
  clear odd; choose comp free V germ odd using h
  obtain ⟨x, eq⟩ := (Submodule.mem_span_range_iff_exists_fun ℝ).1 (spans.ge (Submodule.mem_top (x := γ.cl (Y.prod Y) (ofMarks F (.range spot)))))
  obtain ⟨m, rel⟩ := (g.eventually_relation (Y.prod Y) (isCycle_spots γ mov) comp eq).exists
  obtain ⟨n₂, tests⟩ := g.exists_grid_tests_conv tw c C
  obtain ⟨u, E, E0, room⟩ := Layout.Kernel.exists_room tw C
  obtain ⟨n₃, thick⟩ := (g.eventually_thick mov even).exists
  replace room := room 1 (by simp)
  filter_upwards [eventually_all.2 odd, eventually_all.2 (eventually_ge_atTop <| n₁ ·), eventually_ge_atTop (m + n₂ + n₃ + u), Layout.Kernel.eventually_omega X tw c C,
    eventually_all.2 fun i => eventually_all.2 fun j => eventually_forall_ge_atTop.2 <|
      g.eventually_counts Y W top (free i j) ((Submodule.mem_span_range_iff_exists_fun ℝ).1 (span.ge Submodule.mem_top)).choose_spec]
    with n odd l₁ l₂ om counts a ha b hb μ w H r K Λ _ _ M N h p reg
  have high : ∀ k ∈ insert a ((range (w + S.width + 2)).map (addRightEmbedding b)), n ≤ k := (forall_mem_insert ..).2 ⟨ha, forall_mem_map.2 fun _ _ => le_add_left hb⟩
  obtain ⟨grid, big, tests⟩ := tests (m := m) K (h.toAdds top) (fun k m => .trans (by omega) (high k m)) p fun t => ⟨(reg t).1, fun k l => (reg t).2 k (by omega)⟩
  obtain ⟨y, lim, main⟩ := rel big tests
  have zero i : y i = 0 := odd i K (h.toAdds top) high p (fun t => ⟨(reg t).1, fun k l => (reg t).2 k (l.trans (Nat.cast_le.2 (l₁ i)))⟩)
    (fun j U q ε p => (counts i j b hb w H h.pos U q ε p).mono fun _ k => by simpa only [Pi.zero_apply, mul_zero, sum_const_zero] using k μ 0 h) (lim i _ (germ i))
  replace main := (main (ofMarks _ _) (map_ofMarks rfl _)).comp (tendsto_curry (tendsto_image_parts _ _))
  simp only [zero, mul_zero, sum_const_zero, comp_def, map_ofMarks (f := g.term _) rfl] at main
  clear counts odd zero lim rel tests
  obtain ⟨D, D0, om⟩ := ((eventually_ge_atTop 0).and ((Finset.eventually_all _).2 fun k m => om a ha k (high k m))).exists
  obtain ⟨d, hd⟩ := Int.eq_ofNat_of_zero_le (a := a + tw 1) (by have := abs_le.1 room.1; omega)
  refine Metric.tendsto_nhds.2 fun ε ε0 => ?_
  obtain ⟨δ, δ0, δ1, lt⟩ := exists_small ((w + S.width + 2 : ℕ) * (H * (4 + 3 * 2 ^ (S.width + 1)) + (3 * D + 1))) (half_pos ε0)
  obtain ⟨U, main, thick⟩ := ((eventually_curry_iff.1 (Metric.tendsto_nhds.1 main _ (half_pos ε0))).and ((Set.finite_lt_nat (w + 2 * S.width + 3)).eventually_all.2 fun i _ =>
    thick d (by have := abs_le.1 room.1; omega) (i + b) (by omega) _ (div_pos δ0 E0))).exists
  filter_upwards [main, (Set.finite_lt_nat _).eventually_all.2 thick, top (tendsto_one_div_add_atTop_nhds_zero_nat.eventually_le_const δ0)] with t main thick l
  refine (dist_triangle ..).trans_lt ((add_lt_add (lt.trans_le' ?_) main).trans_eq (add_halves ε))
  have q := (mul_pos δ0 (p t)).le
  have g₁ := (K t).graded_omega (reg t).1 a; have g₂ := (K t).graded_conv (g.L t) X (ofMarks _ U) (reg t).1 a
  rw [Real.dist_eq, ← sub_div, abs_div, abs_of_pos (p t), div_le_iff₀ (p t)]
  refine ((h.adds t δ l).near (f := .id) (δ := δ * r t) h.pos.le δ0.le g₁ g₂ ⟨fun _ _ => rfl, fun _ _ _ => rfl⟩ fun k m =>
    have o := om k (mem_insert_of_mem m) (K t) (reg t); ⟨o.2.trans q, o.1, fun i l => ?_⟩).trans ?_; swap
  · rw [card_map, card_range]; linear_combination ((w + S.width + 2 : ℕ) : ℝ) * mul_le_of_le_one_right q δ1
  obtain ⟨k, mem, rfl⟩ := Finset.mem_map.1 m
  have f := (K t).fine_part ((reg t).1.fine (a + tw 1)) 1
  obtain ⟨sub, gap⟩ := thick (k + i) (by rw [mem_range] at mem; exact show _ < _ by omega) f
  obtain ⟨ρ, ρ0, len⟩ := (K t).exists_ratio (Λ := Λ t) (z := (g.v t).π) 1
  rw [addRightEmbedding_apply, add_right_comm]
  have := (((g.L t).thickened (Λ t) X (g.v t).π).graded f (a + tw 1)).fin; have := ((g.L t).graded_sol₂ X (g.L t) X (ofMarks _ U) f (a + tw 1 : ℤ)).fin
  rw [← Int.cast_natCast (R := ℚ) d, ← hd] at sub gap
  refine far_inf sub (gap.trans ?_)
  grw [len ((reg t).1.fine _), mul_le_mul (ρ0.2.trans room.2) ((reg t).2 (a + tw 1) (by rw [add_sub_cancel_left]; omega)).1 realLength_nonneg E0.le, ← mul_assoc, div_mul_cancel₀ _ E0.ne']

end Good
end GaussianVarieties.Contract
