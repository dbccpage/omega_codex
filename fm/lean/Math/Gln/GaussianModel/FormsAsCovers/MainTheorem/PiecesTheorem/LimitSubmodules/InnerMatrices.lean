import Gln.GaussianModel.FormsAsCovers.MainTheorem.PiecesTheorem.LimitSubmodules.TautQuotient
import Gln.GaussianModel.FormsAsCovers.MainTheorem.PiecesTheorem.Matrices.Heights

noncomputable section
namespace FormsAsCovers.Summit.Prime.Yoneda
open GaussianFoundations GaussianFoundations.Laurent QuaternionForms Grand Grand.Variety Grand.Limit Filter Topology Model Model.Over RamanujanBound CategoryTheory
open Free (act act_act act_lim)

local notation "I" => ℕ × ℕ × ℕ

variable {F P ρ α : Type} [OpField F] [Divisors P] {d : ℕ} {X : Model P d} {Y : X.Over} {H : (convex P).Convex} {a b e : Deg H} {M Q : Y.Mod H} {v : ℝ × ℝ} {w ε : ℝ}

def IsFed (M : Y.Mod H) : Prop := ∀ ⦃z : Fin 2 → _⦄ ⦃f δ a b : Deg H⦄, Products.Lat.Divides Y z f δ → Limit.IsConvex (a - f).1 → Limit.IsConvex f.1 → a + f = b →
  ⨆ j, (M.act a b (Y.all.of f (z j))).hom.range = ⊤

theorem isFed (reg : IsRegular M) : IsFed M := fun _ _ _ _ _ h c => h.spans reg (by rwa [one_smul])

theorem IsFed.quot (h : IsFed M) (N : Products.GradedSubmodules M) : IsFed (Y := Y) (Products.GradedSubmodules.quot N) := fun _ _ _ a b div c k e => by
  refine top_unique ((N.1 b).range_mkQ.ge.trans ?_)
  rw [← Submodule.map_top, ← h div c k e, Submodule.map_iSup]
  exact iSup_mono (by rintro j _ ⟨_, ⟨v, rfl⟩, rfl⟩; exact ⟨Submodule.Quotient.mk v, rfl⟩)

theorem IsFed.multiple (h : IsFed M) (m : IsMultiple w M Q) (p : IsPlain Q) : IsFed Q := fun z f _ a b div c k e => by
  classical
  have rank (M : Y.Mod H) : blockRank M (fun _ => a) (fun _ : Unit => b) (fun _ j => Y.all.of f (z j)) = mass (⨆ j, (M.act a b (Y.all.of f (z j))).hom.range) := by
    rw [blockRank, ← Rk.map_eq (f := .proj (φ := fun _ : Unit => M.obj b) ()) fun _ _ e => funext fun _ => e, Submodule.map_bot]
    refine congrArg mass (le_antisymm ?_ (iSup_le fun j => ?_))
    · rintro _ ⟨_, ⟨v, rfl⟩, rfl⟩; exact Set.mem_of_eq_of_mem (by simp [Model.block]) (Submodule.sum_mem_iSup fun j => ⟨v j, rfl⟩)
    · rintro _ ⟨v, rfl⟩; exact ⟨_, ⟨Pi.single j v, rfl⟩, by fin_cases j <;> simp [Model.block]⟩
  have := p.space b
  have eq := m (fun _ => a) (fun _ : Unit => b) fun _ j => Y.all.of f (z j)
  rw [rank, rank, h div c k e] at eq
  exact top_unique <| saturated_iff_fg.2 (Submodule.fg_iSup _ fun _ => have := p.space a; Submodule.fg_range _) <|
    ((ENNReal.toReal_eq_zero_iff _).1 ((mass_sub le_top).symm.trans (sub_eq_zero.2 ((m.dim b).trans eq.symm)))).resolve_right (Rk_finite _ _)

variable [Consts Y.C F] {S : Exchange Y.C F} {T : NearSectionPair H S}

namespace NearSectionPair

theorem HasPencil.exists_poly_pair_iSup_range_eq_top (h : T.HasPencil v) (p : 0 ≤ v) (L : Flat fun _ => M) (liftingCondition : IsFed M) (c : Limit.IsConvex (a - T.deg v).1) (e : a + T.deg v = b) :
    ∃ z : Fin 2 → Up F, (∀ j, S.IsPoly v (z j) ∧ up T.ι (z j) ∈ Y.wideSec (T.deg v)) ∧ ⨆ j, (act L a b (up T.ι (z j))).range = ⊤ := by
  obtain ⟨x, δ, z, div, poly, σ, narrow, eq⟩ := h
  have k := eq_sub_of_add_eq' e
  have wide (j) := steady_mem (div.mem j)
  obtain ⟨_, same, small, -⟩ := narrow.exists a
  rw [← same] at small
  refine ⟨![1, z], Fin.forall_fin_two.2 ⟨⟨Pads.IsPoly.one.mono p, by simpa using wide 0⟩, poly, eq ▸ k ▸ Y.wide.mul_mem_sub small (k ▸ wide 1)⟩, top_unique fun y _ => ?_⟩
  obtain ⟨y, rfl⟩ := L.lim_surjective y
  have : ∀ q, ∃ u w, mul M a b 1 u + mul M a b x w = y q := fun q => by
    obtain ⟨_, ⟨u, rfl⟩, _, ⟨w, rfl⟩, e⟩ := Submodule.mem_sup.1 (((liftingCondition div c (T.isConvex p) e).ge.trans
      (iSup_le (Fin.forall_fin_two.2 ⟨le_sup_left, le_sup_right⟩))) (Submodule.mem_top (x := y q)))
    exact ⟨u, w, by rw [k] at e; exact e⟩
  choose u w sum using this
  have val (j) := act_lim L (a := a) (b := b) (fun _ => k ▸ div.mem j) (k ▸ wide j)
  refine Set.mem_of_eq_of_mem ((congrArg _ (funext sum).symm).trans ((L.lim b).map_add ..)) (Submodule.add_mem _ (Submodule.mem_iSup_of_mem 0 ⟨_, .trans (congrArg (act L a b · _) ((map_one (up T.ι)).trans Y.seq.map_one.symm)) (val 0 u)⟩) ?_)
  obtain ⟨t, ht⟩ := (narrow.bijective L a).2 (L.lim a w)
  exact Submodule.mem_iSup_of_mem 1 ⟨t, .trans (by rw [← ht]; exact (congrArg (act L a b · t) eq).trans (act_act L small (k ▸ wide 1) t).symm) (val 1 w)⟩

theorem HasPencils.of_taut (h : T.HasPencils) (big : X.IsBig H) (taut : IsTaut M) (liftingCondition : IsFed M) (L : Flat fun _ => M)
    (p : 0 < v.1) (q : 0 < v.2) (k : Limit.IsConvex (a - T.deg v).1) : T.Generates L a := by
  have conv {w} (l : 0 ≤ v + w) : Limit.IsConvex (a + T.deg w).1 := by rw [← sub_add_add_cancel a _ (T.deg v), ← map_add, add_comm w]; exact k.add (T.isConvex l)
  have c : Limit.IsConvex a.1 := by simpa using conv (w := 0) (by rw [add_zero]; exact ⟨p.le, q.le⟩)
  obtain ⟨δ, z, l⟩ := exists_pos_rat_lt (lt_min p q)
  rw [lt_min_iff] at l
  refine ⟨big, taut.steady a, fun ε p => ?_, δ, z, fun s t pos lt le => ?_⟩
  · filter_upwards [taut.eventually a (T.isConvex zero_le_one) p] with t l
    rw [← map_smul, show t • (1 : ℝ × ℝ) = (t, t) by ext <;> simp] at l
    exact l.imp_right fun k => by linarith [(abs_le.1 k).2]
  obtain ⟨x, y⟩ := h (sub_pos.2 lt)
  rify at pos lt le; rw [Rat.cast_sub] at x y
  obtain ⟨x, px, ex⟩ := x.exists_poly_pair_iSup_range_eq_top (a := a + T.deg (s, s)) (b := a + T.deg (t, s)) ⟨sub_nonneg.2 lt.le, le_rfl⟩ L liftingCondition
    (by rw [add_sub_assoc, ← map_sub]; exact conv (by constructor <;> dsimp <;> linarith)) (by rw [add_assoc, ← map_add]; simp)
  obtain ⟨y, py, ey⟩ := y.exists_poly_pair_iSup_range_eq_top (a := a + T.deg (t, s)) (b := a + T.deg (t, t)) ⟨le_rfl, sub_nonneg.2 lt.le⟩ L liftingCondition
    (by rw [add_sub_assoc, ← map_sub]; exact conv (by constructor <;> dsimp <;> linarith)) (by rw [add_assoc, ← map_add]; simp)
  have sum : (((0 : ℝ), (t - s : ℝ)) + ((t - s : ℝ), (0 : ℝ))) = ((t - s : ℝ), (t - s : ℝ)) := by simp
  refine ⟨fun j => y j.1 * x j.2, fun j => sum ▸ ⟨(py _).1.mul (px _).1, by rw [map_mul, map_add]; exact Y.wide.mul (py _).2 (px _).2⟩, ?_⟩
  rw [← ey, iSup_prod]
  refine iSup_congr fun i => ?_
  rw [← Submodule.map_top, ← ex, Submodule.map_iSup]
  refine iSup_congr fun j => ?_
  rw [← LinearMap.range_comp, map_mul]
  exact congrArg _ (LinearMap.ext fun _ => (act_act L (wideSec_mono (T.step (by simp)) (px j).2) (wideSec_mono (T.step (by simp)) (py i).2) _).symm)

theorem HasPencils.spans (h : T.HasPencils) (liftingCondition : IsFed M) (L : Flat fun _ => M) {a : ρ → Deg H} (c : ∀ i, Limit.IsConvex (a i).1) : T.Spans L a := by
  have k {u} (p : 0 ≤ u) (l : u ≤ 1) : T.HasPencil u → T.Steps L a u := fun ⟨z, _, _, div, _⟩ => ⟨z, div.mem 1, fun v one i m => by
    have k : T.deg u = a i + T.deg (v + u) - (a i + T.deg v) := by simp
    rw [k] at div
    have e := onto_lim (L := L) div.mem <| liftingCondition div (by rw [← k, add_sub_assoc, ← map_sub]; exact (c i).add (T.isConvex (sub_nonneg.2 (l.trans one)))) (k ▸ T.isConvex p) (add_sub_cancel ..)
    obtain ⟨_, ⟨x, rfl⟩, _, ⟨y, rfl⟩, e⟩ := Submodule.mem_sup.1 (e.ge.trans (iSup_le (Fin.forall_fin_two.2 ⟨le_sup_left, le_sup_right⟩)) (Submodule.mem_top (x := m)))
    exact ⟨x, y, e⟩⟩
  specialize h one_pos
  rw [Rat.cast_one] at h
  exact h.imp (k ⟨zero_le_one, le_rfl⟩ ⟨le_rfl, zero_le_one⟩) (k ⟨le_rfl, zero_le_one⟩ ⟨zero_le_one, le_rfl⟩)

variable (T M) in
def limit (a : Deg H) : ℝ := limUnder atTop fun n : ℕ => dim M (a + T.deg (n, n)) / n ^ 2

variable [Serves Y.C F] {L : Flat fun _ => M}

theorem Generates.limit_eq (g : T.Generates L a) {𝒪 k} (A : T.Frame L 𝒪 a k) : T.limit M a = Mx.rk A.P := (g.tendsto_dim A).limUnder_eq

theorem Generates.nonempty_limit (g : T.Generates L a) (𝒪) : Nonempty (T.Frame L 𝒪 a ⌈T.limit M a⌉₊) := by
  obtain ⟨k, l⟩ := exists_nat_ge (dim M (a + T.deg 1))
  obtain ⟨A⟩ := g.nonempty_frame (k := k) 𝒪 fun r lt => ⟨1, by simpa [area] using l.trans lt.le⟩
  refine g.nonempty_frame 𝒪 fun r lt => ?_
  obtain ⟨n, l, p⟩ := (((g.tendsto_dim A).eventually_le_const (((g.limit_eq A).ge.trans (Nat.le_ceil _)).trans_lt lt)).and (eventually_gt_atTop 0)).exists
  exact ⟨(n, n), by rw [area_diag n.cast_nonneg]; exact ⟨by positivity, (div_le_iff₀ (by positivity)).1 l⟩⟩

end NearSectionPair

def _root_.FormsAsCovers.Summit.Model.Over.IsTaut.flat (h : IsTaut M) (big : X.IsBig H) : Flat fun _ => M :=
  (nonempty_flat big (fun a => (ENNReal.exists_nat_gt (h.isOver a).finite).imp fun _ l _ => l.le) h.thick).some

variable [Serves Y.C F] {B : Ground} {A : B.Tame tripleUltrafilter} (N : Sites T A) [Fintype ρ] [DecidableEq ρ]

variable (M) in
structure Scaled (o : Deg H) (deg : ρ → Deg H) where
  w : ℝ
  pos : 0 < w
  Q : Y.Mod H
  multiple : IsMultiple w M Q
  taut : IsTaut Q
  L : Flat fun _ => Q
  R (a : Deg H) : Limit.IsConvex a.1 → N.Row L (a + o) ⌈T.limit Q (a + o)⌉₊
  G : (Sites.inner R).Folding deg
  spans : T.Spans L (deg · + o)
  one (i) : ⌈T.limit Q (deg i + o)⌉₊ ≤ 1

theorem exists_scaled (h : T.HasPencils) (big : X.IsBig H) (taut : IsTaut M) (liftingCondition : IsFed M) {o : Deg H} (c : Limit.IsConvex (o - T.deg 1).1) {deg : ρ → Deg H} (cv : ∀ i, Limit.IsConvex (deg i).1)
    (pos : 0 < ∑ i, T.limit M (deg i + o)) (m : IsMultiple (∑ i, T.limit M (deg i + o))⁻¹ M Q) (t : IsTaut Q) :
    ∃ σ : Scaled M N o deg, σ.Q = Q ∧ σ.w = (∑ i, T.limit M (deg i + o))⁻¹ := by
  have gen {M : Y.Mod H} (t : IsTaut M) (f : IsFed M) {a : Deg H} (k : Limit.IsConvex a.1) : T.Generates (t.flat big) (a + o) :=
    h.of_taut (v := 1) big t f _ one_pos one_pos (by rw [add_sub_assoc]; exact k.add c)
  have f := liftingCondition.multiple m t.1
  have R (a : Deg H) (k : Limit.IsConvex a.1) := (N.nonempty_row (gen t f k) ((gen t f k).nonempty_limit _).some).some
  have rank (i) := (gen t f (cv i)).limit_eq (R _ (cv i)).1.1
  have sum : ∑ i, T.limit Q (deg i + o) = 1 := by
    rw [← inv_mul_cancel₀ pos.ne', Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => Tendsto.limUnder_eq ?_
    obtain ⟨A⟩ := (gen taut liftingCondition (cv i)).nonempty_limit N.order
    simp only [m.dim, mul_div_assoc]; rw [(gen taut liftingCondition (cv i)).limit_eq A]; exact ((gen taut liftingCondition (cv i)).tendsto_dim A).const_mul _
  obtain ⟨G⟩ := (Sites.inner R).nonempty_folding cv (by simpa only [Sites.rk_one R (cv _), rank] using sum)
  exact ⟨⟨_, inv_pos.2 pos, Q, m, t, _, R, G, h.spans f _ fun i => (cv i).add (sub_add_cancel o _ ▸ c.add (T.isConvex zero_le_one)),
    fun i => Nat.ceil_le.2 (by rw [Nat.cast_one, ← sum]; exact Finset.single_le_sum (f := fun i => T.limit Q (deg i + o)) (fun i _ => (rank i).ge.trans' (Mx.rk_nonneg _)) (Finset.mem_univ i))⟩, rfl, rfl⟩

end FormsAsCovers.Summit.Prime.Yoneda
