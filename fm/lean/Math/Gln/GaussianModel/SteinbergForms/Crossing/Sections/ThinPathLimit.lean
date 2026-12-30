import Gln.GaussianModel.SteinbergForms.Crossing.Sections.ThinEdges
noncomputable section
namespace SteinbergForms.Sections
open GaussianFoundations GaussianFoundations.Galois Maass RankTwoForms Filter Topology Asymptotics Filling Cover Lifting Piece
open Cover.Lengths (Reads value Index probe)
open Filling.Divisor (hodge poles std)
variable [SteinbergRankThree.Datum] {G : DimGroup} {K : Lin} [Tensor K] [ValuedField K] {n q : ℕ} [n.AtLeastTwo] [NeZero q] {Y : Fibre n K} {Z : Y.Pt → Bool} {S : Set Site}
  (𝒢 : Gauge Y Z S) {F : Far 𝒢.parts q} {𝒰 : Ultrafilter ℕ} {x : ℝ} {D : Filling.Divisor n}
set_option linter.unusedSectionVars false

theorem tendsto_curry {α β : Type} {l : Filter α} {l' : Filter β} {f : α × β → ℝ} (h : ∀ᶠ a in l, Tendsto (fun b => f (a, b)) l' (𝓝 x)) : Tendsto f (l.curry l') (𝓝 x) :=
  Tendsto.curry (f := fun a b => f (a, b)) h

variable (F 𝒰 D) in
def Loses (V : ∀ a, K.Sub (Fin (Y.dim (D + hodge n a)))) (E : ℕ → ∀ a, K.Sub (Fin (Y.dim (D + hodge n a)))) (x : ℝ) : Prop :=
  ∃ (s : (𝒢.rep D).Stable V) (t : ∀ i, (𝒢.rep D).Stable (E i)), (∀ W, Piece.defect ⟨𝒢.adic D, s⟩ W = 0 ∧ Tendsto (fun i => Piece.defect ⟨𝒢.adic D, t i⟩ W) 𝒰 (𝓝 0)) ∧
    Tendsto (fun i => Piece.number ⟨𝒢.adic D, s⟩ F - Piece.number ⟨𝒢.adic D, t i⟩ F) 𝒰 (𝓝 x)

variable {𝒢}

theorem IsQuot.rk_eq {V T Q} (h : IsQuot 𝒢 D V T Q) (a) : rk (Q.V a) = exc (V a) (T a) := by
  obtain ⟨_, _, φ, rfl, e⟩ := h
  exact (Lin.Map.rk_image ..).trans ((excess_eq_rank_sub_rank_inf₂ ..).trans (congr(_ - rk ($e a)).trans (excess_eq_rank_sub_rank_inf₂ ..).symm))

theorem Loses.exists_quot {V E} (h : Loses 𝒢 F 𝒰 D V E x) (long : F.IsLong) (le : ∀ i, E i ≤ V) :
    ∃ Q : ℕ → _, (∀ i, IsQuot 𝒢 D V (E i) (Q i)) ∧ (∀ W, Tendsto (Q · |>.defect W) 𝒰 (𝓝 0)) ∧ Tendsto (Q · |>.number F) 𝒰 (𝓝 x) := by
  obtain ⟨s, t, reg, lim⟩ := h
  choose Q h using fun i => exists_isQuot 𝒢 s (s.inf (t i))
  refine ⟨Q, h, ?_⟩
  choose _ _ φ e k using h
  obtain rfl := funext e
  replace k (i) : (φ i).kernel = _ := piece_congr 𝒢 _ (t i) (congrFun ((k i).trans (inf_eq_right.2 (le i))))
  have a : Regular (S := fun _ => 𝒢.sides) 𝒰 (fun _ => 1) (φ · |>.kernel) := fun W => by simpa only [k, isLittleO_one_iff] using (reg W).2
  have b : Regular (S := fun _ => 𝒢.sides) 𝒰 (fun _ => 1) (φ · |>.image) := fun W => (a W).of_abs_le fun i =>
    (abs_of_nonneg (defect_nonneg ..)).trans_le (((φ i).defect_le W).2.2.trans (add_le_of_nonpos_right (reg W).1.le))
  refine ⟨fun W => (isLittleO_one_iff ℝ).1 (b W), ?_⟩
  simpa only [k, sub_sub_cancel, sub_zero] using lim.sub ((isLittleO_one_iff ℝ).1 (number_add (F := fun _ => F) φ (fun _ => long) a b))

theorem Loses.abs_le {V E} (h : Loses 𝒢 F 𝒰 D V E x) (long : F.IsLong) (le : ∀ i, E i ≤ V) {b : _ → ℝ}
    (k : ∀ i, ∀ a ∈ Nets.window (Fin 2) (Scheme.Cut.bound n q), exc (V a) (E i a) ≤ b a) : |x| ≤ Scheme.Cut.bound n q * ∑ a ∈ Nets.window (Fin 2) (Scheme.Cut.bound n q), b a := by
  obtain ⟨Q, h, reg, lim⟩ := h.exists_quot long le
  refine le_of_le_of_eq (le_of_tendsto_of_tendsto' lim.abs (((reg _).const_mul _).add_const _) fun i => ((Q i).abs_number_le long).trans (add_le_add le_rfl
    (mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun a m => ((h i).rk_eq a).trans_le (k i a m)) (Nat.cast_nonneg _)))) (by simp)

def cells (ψ : Cell G) (β : ℕ → Cell G) : ℕ → Cell G | 0 => ψ | r + 1 => β r

namespace Mapping
variable (μ : Mapping G Y)

def orders (w : ℝ) : Width := (n + 1) • (w + 4) • μ.Φ 1

namespace Row
variable {μ} (ρ : μ.Row S) {X : K.Sub Unit} {ψ : Cell G} {β : ℕ → Cell G}

def area (β : ℕ → Cell G) : ℕ → ℝ | 0 => 1 | r + 1 => area β r * ((ρ.T (r + 1)).unit * (β r).area)

theorem area_pos (h : ∀ r, β r ≠ 0) : ∀ r, 0 < ρ.area β r
  | 0 => one_pos
  | r + 1 => mul_pos (area_pos h r) (mul_pos (Frame.unit_pos _) (Cell.area_pos.2 (h r)))

abbrev links (α : ℕ → Cell G) (o : On (ρ.U 0) X) : ρ.chain.Links where
  A r := ρ.kernel r (α r)
  Δ r := (ρ.T (r + 1)).D (ρ.T r) (α r)
  first := (ρ.T 0).space ⊓ X
  reads r := (ρ.reads r _).1
  kernel _ _ := ⟨Frame.K_le .., Frame.on_K ..⟩
  diagonal _ := ⟨le_inf (Frame.D_le_left ..) (Frame.D_le_right ..), Frame.on_D ..⟩
  valid := ⟨inf_le_left, Class.inf _ (On.mono (Frame.on_space _) (ρ.sub 0).1) o⟩

abbrev pathRelations (α : ℕ → Cell G) (o : On (ρ.U 0) X) (D r a) := ends Y (D + hodge n a) (ρ.kernel r (α r)) ((ρ.links α o).rel r) (ρ.space r)

theorem pathRelations_le (α) (o : On (ρ.U 0) X) (D r) : ρ.pathRelations α o D r ≤ top Y D (ρ.space r) := fun _ =>
  sup_le (inf_le_inf_left _ (Lin.Sub.pow_mono ((ρ.links α o).rel_valid r).1)) (inf_le_inf_right _ inf_le_left)

theorem dist_pathRelations (α) (o : On (ρ.U 0) X) (D r s a) : letI T := within Y D s (value Y (ρ.kernel r (α r)) ⊔ (ρ.links α o).rel r) a
    letI V := top Y D (ρ.space r) a
    dist (V ⊓ T) (V ⊓ ρ.pathRelations α o D r a) = exc (V ⊓ T) (ρ.pathRelations α o D r a) ∧ exc (V ⊓ T) (ρ.pathRelations α o D r a) = exc V (ρ.pathRelations α o D r a) - exc V T := by
  have le : ρ.pathRelations α o D r a ≤ _ ⊓ within Y D s (value Y (ρ.kernel r (α r)) ⊔ (ρ.links α o).rel r) a := le_inf (ρ.pathRelations_le α o D r a) <| Lin.Map.image_le_iff.1 <| by
    rw [Lin.Map.image_sup, Lin.Sub.pow_sup, sup_comm]
    exact sup_le_sup ((Lin.Map.image_mono _ inf_le_left).trans ((ρ.reads r _).1.image_sections s)) ((Lin.Map.image_mono _ inf_le_right).trans
      (Twigs.image_pow_le (On.indep_compl (Lengths.on_sites_testObject ..) (On.compl ((ρ.links α o).rel_valid r).2 (ρ.apart r)))))
  rw [inf_eq_right.2 (ρ.pathRelations_le α o D r a), dist_eq_excess_add_excess, excess_eq_zero₂.2 le, excess_of_ge₂ le, excess_of_ge₂ (ρ.pathRelations_le α o D r a), excess_eq_rank_sub_rank_inf₂]
  constructor <;> ring

theorem mixed_inf (α r) : mixed Y μ.φ.pt D (ρ.T r) α ⊓ (ρ.space r).pow _ = mixed Y μ.φ.pt D (ρ.T r) α ⊓ (ρ.chain.source r).pow _ := by
  rw [space, Chain.source, Lin.Sub.pow_inf, inf_comm (Lin.Sub.pow ..), ← inf_assoc,
    inf_eq_left.2 (((μ.framed.algebraic (μ.var.subset (ρ.mem r))).mixed_le ((ρ.apart r).mono_right (ρ.sub r).1) D α).trans inf_le_right)]

theorem corank_le {D : ℕ → _} {L : ℕ} {ε b : ℝ} {a} (o : On (ρ.U 0) X) (h : ∀ r < L, ρ.Shrinks (D (r + 2) + hodge n a) (D (r + 1) + hodge n a) (r + 1) (β r) (β (r + 1)) (ε * ρ.area β (r + 1)))
    (k : exc (top Y (D 1) (ρ.space 1) a) (ρ.pathRelations (cells ψ β) o (D 1) 1 a) ≤ b * ρ.area β 1) :
    exc (top Y (D (L + 1)) (ρ.space (L + 1)) a) (ρ.pathRelations (cells ψ β) o _ (L + 1) a) ≤ (b + L * ε) * ρ.area β (L + 1) := by
  induction L with
  | zero => simpa using k
  | succ r ih =>
    have v := (ρ.links (cells ψ β) o).rel_valid (r + 1)
    refine (h r r.lt_succ_self _ v.1 v.2).trans ((mul_le_mul_of_nonneg_right (add_le_add (ih fun r l => h r (by omega)) le_rfl)
      (mul_nonneg (Frame.unit_pos _).le (Cell.area_nonneg _))).trans_eq ?_)
    rw [area.eq_2 _ _ (r + 1)]; push_cast; ring

variable [HasRationals K] [Unbounded (𝒰 : Filter ℕ)] {rel : ℕ → K.Sub Unit} {w : ℝ} (late : Late μ.var.toGround w 𝒰 (ρ.T 0) ψ rel) (on : ∀ i, On (ρ.U 0) (rel i))
  (three : 2 < n) (count : Sᶜ.Countable) (long : F.IsLong) (cut : Y.HasCut Z q)

include late on three in
theorem split (g) : Split 𝒰 (fun _ => Y) (fun i => two (ρ.kernel 0 (ψ.about g)) ((ρ.T 0).space ⊓ rel i)) (μ.orders w) :=
  late.split_about (fun _ => μ.covering) three μ.pos (fun _ => μ.stretch) tendsto_id (fun i => ⟨((ρ.apart 0).mono_right (ρ.sub 0).1).symm, On.compl (on i) (ρ.apart 0)⟩) fun _ => g

theorem sup_sections_eq_pathRelations_zero (α) (o : On (ρ.U 0) X) (a) : (Finset.univ.sup fun k => Lengths.sections Y _ (two (ρ.kernel 0 (α 0)) ((ρ.T 0).space ⊓ X) k)) = ρ.pathRelations α o D 0 a :=
  (sup_two _).trans (congrArg₂ _ (sections_eq (On.compl (ρ.links α o).valid.2 (ρ.apart 0))) ((ρ.mixed_inf ..).trans (by simp [Chain.source]; rfl)).symm)

include late three count long cut

theorem loses_zero {g} (big : n ^ 3 • μ.orders w ≤ Divisor.deg D)
    (has : HasNumber 𝒰 (fun _ => Y) (fun _ => Z) q (total fun i => μ.covering.parts (ρ.T 0) (ψ.about g) (rel i)) D x) :
    Loses 𝒢 F 𝒰 D (top Y D (ρ.space 0)) (fun i => ρ.pathRelations (fun _ => ψ.about g) (on i) D 0) (Y.unit * x - (1 - rk (ρ.T 0).space) * (𝒢.frames D).number F) := by
  have h := ρ.split late on three g
  have v (i) := (ρ.links 0 (on i)).valid.2
  have o := On.mono (ρ.chain.on_top 0) (ρ.sub 0).2.2
  obtain ⟨a, b⟩ := number_top 𝒢 count long ((nsmul_nonneg h.nonneg _).trans big) o
  obtain ⟨c, d⟩ := tendsto_relations' 𝒢 count long h big (fun i => reads_two (ρ.reads ..).1 (On.compl (v i) (ρ.apart 0))) (bounded_two fun i => On.compl (v i) (ρ.apart 0)) cut
    (ρ.countable 0) ((ρ.sub 0).2.2.trans Set.sdiff_subset) (fun i => Option.rec (fun _ => v i) fun _ _ => On.mono (Frame.on_K ..) (ρ.sub 0).1) has
  have st (i) : (𝒢.rep D).Stable (ρ.pathRelations (fun _ => ψ.about g) (on i) D 0) :=
    stable_ends 𝒢 (ρ.reads ..).1 (fun _ => On.mono (Frame.on_K ..) ((ρ.sub 0).1.trans ((ρ.sub 0).2.2.trans Set.sdiff_subset))) (On.mono (v i) (ρ.sub 0).2.2) o
  simp only [relations, fun i s => piece_congr 𝒢 s (st i) (ρ.sup_sections_eq_pathRelations_zero (fun _ => ψ.about g) (on i))] at c d
  refine ⟨stable_top 𝒢 D o, st, fun W => ⟨a W, (isLittleO_const_iff Y.unit_pos.ne').1 (c W)⟩, ?_⟩
  convert d.const_sub _ using 2
  rw [b]; simp [Chain.source]; ring

omit count cut in
theorem tendsto_thin {D : ℕ → _} {L : ℕ} {β : ℕ → ℕ → Cell G} {s : ℕ → _} {C : ℕ → _} {g} {y : ℕ → ℝ} (big : n ^ 3 • μ.orders w ≤ Divisor.deg (D 0))
    (wide : ∀ r ≤ L, ∀ k, n ≤ Divisor.deg (D r) k) (zero : ∀ m r, β m r ≠ 0) (all : ∀ g, ∀ᶠ m in atTop, g ∈ C m)
    (mem : ∀ a, ∀ᶠ m in atTop, D 0 + hodge n a + std n (μ.orders w + 1) ∈ s m)
    (edge : ∀ m, ∀ r ≤ L, ρ.Edge (D (r + 1)) (D r) (s m) m (C m) (1 / (m + 1)) (ρ.area (β m) r) r (cells ψ (β m) r) (β m r))
    (first : ∀ a, ∀ e > 0, ∀ᶠ m in atTop, ρ.Shrinks (D 1 + hodge n a) (D 0 + hodge n a) 0 (ψ.about g) (β m 0) e)
    (has : Loses 𝒢 F 𝒰 (D 0) (top Y _ (ρ.space 0)) (fun i => ρ.pathRelations (fun _ => ψ.about g) (on i) _ 0) x)
    (h : ∀ m, Loses 𝒢 F 𝒰 (D (L + 1)) (top Y _ (ρ.space (L + 1))) (fun i => ρ.pathRelations (cells (ψ.about g) (β m)) (on i) _ (L + 1)) (y m)) :
    Tendsto (fun m => y m / ρ.area (β m) (L + 1)) atTop (𝓝 x) := by
  let l : Filter (ℕ × ℕ) := atTop.curry 𝒰
  let X (j : ℕ × ℕ) := ρ.links (cells (ψ.about g) (β j.1)) (on j.2)
  have fst : Tendsto Prod.fst l atTop := tendsto_fst.mono_left curry_le_prod
  have snd : Tendsto Prod.snd l 𝒰 := tendsto_snd.mono_left curry_le_prod
  have pos (r m) := ρ.area_pos (zero m) r
  have window (a : Fin 2 → ℕ) : ∀ᶠ m in atTop, a ∈ Nets.window (Fin 2) m := (eventually_all.2 fun k => eventually_ge_atTop (a k)).mono fun _ h => Finset.mem_Iic.2 h
  choose M hM using fun j => (X j).exists_isQuot 𝒢 (D (L + 1)) (s j.1) (L + 1)
  choose N hN using fun j => (X j).exists_isQuot 𝒢 (D 0) (s j.1) 0
  obtain ⟨P, hP, regP, limP⟩ := has.exists_quot long fun i => ρ.pathRelations_le _ (on i) _ _
  choose Q hQ regQ limQ using fun m => (h m).exists_quot long fun i => ρ.pathRelations_le _ (on i) _ _
  have red := ρ.chain.reduces X (u := fun r j => ρ.area (β j.1) r) fst (tendsto_one_div_add_atTop_nhds_zero_nat.comp fst) (fun r j => pos r j.1) (L + 1) (fun r h => wide r (by omega))
    (fun r h => (fst.eventually ((all g).and (all 1))).mono fun j m => (edge j.1 r (by omega)).close.imp fun δ k => ⟨fun y => by
      cases r; exacts [k.2 g m.1 _, by simpa using! k.2 1 m.2 (μ.φ.pt y)], k.1.trans (mul_assoc ..).le⟩)
    (fun r h j => (edge j.1 r (by omega)).merge.imp fun m k => by rwa [area, mul_div_assoc, mul_div_cancel_left₀ _ (pos ..).ne']) hM hN
  have base : Like (S := fun _ => 𝒢.sides) l (fun _ => 1) N (P ·.2) := IsQuot.like hN (hP ·.2) fun a => (isLittleO_one_iff ℝ).2 <| tendsto_curry <| (mem a).mono fun m mem => by
    have v (i) := On.compl (ρ.links 0 (on i)).valid.2 (ρ.apart 0)
    refine ((isLittleO_const_iff Y.unit_pos.ne').1 ((below_relations (D := D 0 + hodge n a) (ρ.split late on three g) (big.trans fun _ => by simp [hodge])
      (fun i => reads_two (ρ.reads ..).1 (v i)) (bounded_two v) fun i => by unfold total; simp only [sup_two]; exact (Reads.const (v i)).sup (ρ.reads ..).1).mono
      (fun i => inf_le_inf inf_le_left ?_) fun i => (ρ.sup_sections_eq_pathRelations_zero (cells (ψ.about g) (β m)) (on i) a).le)).congr fun i => (ρ.dist_pathRelations (cells (ψ.about g) (β m)) (on i) _ 0 (s m) a).1.symm
    rw [within, Lengths.preimage_probe_eq_inf_preimage_jet, sup_comm]; exact Finset.inf_le mem
  have last : Like (S := fun _ => 𝒢.sides) l (fun j => ρ.area (β j.1) (L + 1)) M fun j => Q j.1 j.2 := IsQuot.like hM (fun j => hQ j.1 j.2) fun a => isLittleO_iff.2 fun c p => by
    obtain ⟨z, -, t⟩ := isCompact_Icc.ultrafilter_le_nhds' (𝒰.map fun i => rk ((P i).V a))
      (Ultrafilter.mem_map.2 (univ_mem' fun i => ⟨rk_nonneg _, ((hP i).rk_eq a).trans_le (excess_le_rk₂ ..)⟩))
    replace t : Tendsto (fun j : ℕ × ℕ => rk ((P j.2).V a)) l (𝓝 z) := Tendsto.comp (g := fun i => rk ((P i).V a)) t snd
    have quarter : 0 < c / 4 := by positivity
    filter_upwards [(red.rank (a := a) (x := z) (by simpa [area] using ((isLittleO_one_iff ℝ).1 (base.rank a)).add t)).eventually_const_le (sub_lt_self _ quarter),
      t.eventually_le_const (lt_add_of_pos_right _ quarter), fst.eventually ((first a _ quarter).and ((window a).and
        ((tendsto_one_div_add_atTop_nhds_zero_nat.const_mul (L : ℝ)).eventually_le_const (by rwa [mul_zero]))))] with j lo hi ⟨one, m, small⟩
    have := ρ.corank_le (D := D) (L := L) (β := β j.1) (ψ := ψ.about g) (b := rk ((P j.2).V a) + c / 4) (on j.2) (fun r h => (edge j.1 (r + 1) h).shrinks a m)
      ((one _ ((X j).rel_valid 0).1 ((X j).rel_valid 0).2).trans (by rw [(hP _).rk_eq, area, area, one_mul]; rfl))
    have e := ρ.dist_pathRelations (cells (ψ.about g) (β j.1)) (on j.2) (D (L + 1)) (L + 1) (s j.1) a
    rw [le_div_iff₀ (pos ..), (hM j).rk_eq] at lo
    rw [Real.norm_of_nonneg dist_nonneg, Real.norm_of_nonneg (pos ..).le]
    exact (e.1.trans e.2).trans_le ((sub_le_sub this lo).trans (by rw [← sub_mul]; exact mul_le_mul_of_nonneg_right (by linarith) (pos ..).le))
  have rQ : Regular (S := fun _ => 𝒢.sides) l (fun j => ρ.area (β j.1) (L + 1)) fun j => Q j.1 j.2 := fun W =>
    (isLittleO_iff_tendsto fun j e => ((pos ..).ne' e).elim).2 (tendsto_curry (.of_forall fun m => by simpa using (regQ m W).div_const (ρ.area (β m) (L + 1))))
  obtain ⟨rN, lim⟩ := red.number (last.regular rQ) long
  have := ((reduces_of_like last.symm fun j => pos ..).number rQ long).2 (lim (((reduces_of_like base fun _ => one_pos).number rN long).2 (by simpa using! limP.comp snd)))
  exact Metric.nhds_basis_closedBall.tendsto_right_iff.2 fun ε p => (eventually_curry_iff.1 (this (Metric.closedBall_mem_nhds _ p))).mono fun m h =>
    Metric.isClosed_closedBall.mem_of_tendsto ((limQ m).div_const _) h

omit late three count cut in
theorem exists_bound (D : ℕ → _) (L : ℕ) : ∃ b, ∀ {β s C ψ χ y}, ∀ m ≥ Scheme.Cut.bound n q, (∀ r, β r ≠ 0) →
    (∀ r ≤ L, ρ.Edge (D (r + 1)) (D r) s m C (1 / (m + 1)) (ρ.area β r) r (cells ψ β r) (β r)) →
    Loses 𝒢 F 𝒰 (D (L + 1)) (top Y _ (ρ.space (L + 1))) (fun i => ρ.pathRelations (cells χ β) (on i) _ (L + 1)) y → |y / ρ.area β (L + 1)| ≤ b := by
  refine ⟨Scheme.Cut.bound n q * ∑ a ∈ Nets.window (Fin 2) (Scheme.Cut.bound n q), (rk (Y.frame (D 0 + hodge n a)) + 1 + L * 1), fun {β s C ψ χ y} m big zero edge h => ?_⟩
  have pos := ρ.area_pos zero (L + 1)
  rw [abs_div, abs_of_pos pos, div_le_iff₀ pos, mul_assoc, Finset.sum_mul]
  refine h.abs_le long (fun i => ρ.pathRelations_le _ (on i) _ _) fun i a k => ?_
  replace k : a ∈ Nets.window (Fin 2) m := Finset.Iic_subset_Iic.2 (fun _ => big) k
  refine (ρ.corank_le (β := β) (ε := 1 / (m + 1)) (on i) (fun r h => (edge (r + 1) h).shrinks a k) (b := rk (Y.frame (D 0 + hodge n a)) + 1) ?_).trans 
    (by have : 1 / (m + 1 : ℝ) ≤ 1 := div_le_one_of_le₀ (by simp) m.cast_add_one_pos.le; grw [this])
  rw [area, area, one_mul]
  refine (excess_mono₃ ?_ le_sup_right).trans ((excess_inf_right_le ..).trans ((edge 0 L.zero_le).small a k))
  exact le_inf (inf_le_inf_left _ (Lin.Sub.pow_mono inf_le_right)) inf_le_right

end Row
end Mapping
end SteinbergForms.Sections
