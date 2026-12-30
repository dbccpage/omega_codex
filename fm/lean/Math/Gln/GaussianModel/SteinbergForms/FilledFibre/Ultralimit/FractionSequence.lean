import Gln.GaussianModel.SteinbergForms.FilledFibre.Ultralimit.FractionAction
import Gln.GaussianModel.SteinbergForms.FilledFibre.Ultralimit.StageLaws

noncomputable section
namespace SteinbergForms.Filling.Limit
open GaussianFoundations hiding deg
open Maass RankTwoForms ValuedField Filter Topology MeasureTheory MulOpposite Set Stage
open SteinbergRankThree (Bop AdicField)
open SteinbergRankThree.Bop (Deep power)
open SteinbergRankThree.Datum (ℓ)
open SteinbergForms.Leaf (Setting Pt)
open Divisor (deg Ample)
open scoped MatrixGroups Pointwise
variable [SteinbergRankThree.Datum] {σ : Scale} {K : Lin} [Tensor K] [ValuedField K] [AdicField σ K] {m : ℕ} {Γ G I O : Type} [Group Γ] [Group G]
  [TopologicalSpace G] [MeasureSpace G] [IsTopologicalGroup G] {L : Setting K (m + 1) Γ G} {C : Common L} {𝒰 : Ultrafilter I} {out : I → O}
  {D : Divisor (m + 1)} {E : O → Divisor (m + 1)} {W W' : Finset (Wall (m + 1))} {x : I → G × Pt (m + 1)} {φ ψ : I → L.Fun} {a : I → G × Pt (m + 1) → Bop K}

variable (𝒰 out E D W) in
structure Nears : Prop where
  subset (o) : (E o).support ⊆ W
  subset_lim : D.support ⊆ W
  tendsto (l) : Tendsto (fun i => E (out i) l) 𝒰 (𝓝 (D l))

namespace Nears
variable (h : Nears 𝒰 out D E W)
include h

theorem comb {f : I → Wall (m + 1) → ℝ} {g} (t : ∀ l ∈ W, Tendsto (f · l) 𝒰 (𝓝 (g l))) :
    Tendsto (fun i => Finsupp.linearCombination ℝ (f i) (E (out i))) 𝒰 (𝓝 (Finsupp.linearCombination ℝ g D)) := by
  simp only [Finsupp.linearCombination_apply_of_mem_supported ℝ (h.1 _), Finsupp.linearCombination_apply_of_mem_supported ℝ h.2]
  exact tendsto_finsetSum _ fun l k => (h.3 l).mul (t l k)

theorem tendsto_deg (k) : Tendsto (fun i => deg (E (out i)) k) 𝒰 (𝓝 (deg D k)) := by
  simpa [deg, Finsupp.linearCombination_apply, Finsupp.sum] using h.comb (g := fun l => (Pi.single l.side 1 : Fin 2 → ℝ) k) fun _ _ => tendsto_const_nhds

theorem tendsto_volume : Tendsto (fun i => (E (out i)).volume) 𝒰 (𝓝 D.volume) := (tendsto_finsetProd _ fun k _ => (h.tendsto_deg k).max tendsto_const_nhds).pow _

theorem add {F : Divisor (m + 1)} (w : W ⊆ W') (l : F.support ⊆ W') : Nears 𝒰 out (F + D) (F + E ·) W' := by
  classical exact ⟨fun o => Finsupp.support_add.trans (Finset.union_subset l ((h.1 o).trans w)),
    Finsupp.support_add.trans (Finset.union_subset l (h.2.trans w)), fun l => (h.3 l).const_add _⟩

theorem sup : Nears 𝒰 out D (D ⊔ E ·) W := ⟨fun o => Finsupp.support_subset_iff.2 fun l n => by
  simp [Finsupp.support_subset_iff.1 (h.1 o) l n, Finsupp.support_subset_iff.1 h.2 l n], h.2, fun l => by simpa using (tendsto_const_nhds (x := D l)).max (h.3 l)⟩

theorem map {β : SL(m + 1, ℚ_[ℓ])} (w : ∀ l ∈ W, β • l ∈ W') : Nears 𝒰 out (D.mapDomain (β • ·)) (fun o => (E o).mapDomain (β • ·)) W' := by
  classical
  have s {D : Divisor (m + 1)} (l : D.support ⊆ W) := Finsupp.mapDomain_support.trans (Finset.image_subset_iff.2 fun _ k => w _ (l k))
  refine ⟨fun o => s (h.1 o), s h.2, fun l => ?_⟩
  rw [← smul_inv_smul β l]; simpa only [Finsupp.mapDomain_apply_of_injective (MulAction.injective β)] using h.3 _

end Nears

theorem exists_limMetric {𝔸 t} (B : Based 𝒰 𝔸 t) (v : Norm m) (k) : ∃ C, ∀ᶠ W in atTop, ∀ x ∈ points (G := G) 𝒰 𝔸 W, |limMetric 𝒰 v k x| ≤ C := by
  let c (l : Wall (m + 1)) := sideSize t l.side * Real.logb ℓ ‖l.form‖ + 1
  obtain ⟨C, b⟩ := Finite.exists_le fun j : Fin (m + 1) => max (c (v.1 • Wall.coord k j)) (c (v.1⁻¹ • Wall.coord k j))
  have r (j) := abs_le.1 ((norm_le_pi_norm _ j).trans (norm_le_pi_norm v.2 k))
  have e {x : I → G × _} {W l} (p : Proper 𝒰 𝔸 x) (a : Avoids 𝒰 W x) (i : l ∈ W) : -c l ≤ limOrd 𝒰 x l := ge_of_tendsto (B.tendsto_ord p a i) (B.le_ord p a i)
  refine ⟨C + ‖v.2‖, (eventually_covers v.1 ∅).mono fun W ⟨_, _, w, _⟩ x h => ?_⟩
  replace w (j) := w (.inr ⟨(k, j), rfl⟩)
  refine abs_le.2 ⟨?_, ciSup_le fun j => by linarith [show -c (v.1 • Wall.coord k j) ≤ limOrd 𝒰 x (v.1 • Wall.coord k j) from e h.1 h.2 (w j), (r j).2, le_of_max_le_left (b j)]⟩
  obtain ⟨j, z⟩ := (limOrd_coord (𝒰 := 𝒰) x k).1
  have i : v.1 • v.1⁻¹ • Wall.coord k j ∈ (W ∪ range (Function.uncurry Wall.coord) : Set _) := .inr ⟨(k, j), by simp⟩
  have s := (e (h.1.shift (1, v.1)) (B.avoids_shift h.1 h.2 _) i).trans_eq (B.ord_shift h.1 h.2 i w)
  have u : limMetric 𝒰 (v.1, 0) k x ≤ limMetric 𝒰 v k x + ‖v.2‖ := ciSup_le fun j => sub_le_iff_le_add.1 <|
    le_ciSup_of_le (Finite.bddAbove_range _) j (by dsimp; linarith [(r j).1])
  simp only [smul_inv_smul, z] at s
  linarith [show _ ≤ 0 + limMetric 𝒰 (v.1, 0) k x from s, le_of_max_le_right (b j)]

namespace Levels
variable (Z : Levels C 𝒰 out) (v : Norm m)

theorem tendsto_inv : Tendsto (fun i => (Z.plan i).slack⁻¹) 𝒰 atTop :=
  tendsto_inv_nhdsGT_zero.comp (tendsto_nhdsWithin_iff.2 ⟨Z.slack_arbitrarily_small, .of_forall fun i => (Z.plan i).slack_pos⟩)

theorem tendsto_err (c : ℝ) : Tendsto (fun i => c * (4 * (m + 1) * (Z.plan i).slack)) 𝒰 (𝓝 0) := by simpa using (Z.slack_arbitrarily_small.const_mul _).const_mul c

theorem mem_set (h : x ∈ points 𝒰 Z.disc W) : ∀ᶠ i in 𝒰, (x i).2 ∈ (Z.level i).set W := Z.mem_zone (tendsto_nat_ceil_atTop.comp Z.tendsto_inv) h

theorem inside (b : Back L) (W) : ∀ᶠ i in 𝒰, (Z.level i).Inside b v W := by
  refine Tight.subset (Y := fun i => b.moves • Z.pieces v i) (fun z k => ?_) (tendsto_nat_ceil_atTop.comp Z.tendsto_inv)
  obtain ⟨γ, k⟩ := (k.mono fun i ⟨γ, a, y, b, e⟩ => (⟨γ, a, by simpa [← e]⟩ : ∃ γ ∈ _, γ⁻¹ • z i ∈ Z.pieces v i)).choice
  simpa using smul_mem_points Z.based (g := 1) (γ := γ) (Z.tight_pieces v W _ (k.mono fun _ => And.right)) b.isCompact (isCompact_singleton (x := 1))
    (k.mono fun _ k => ⟨k.1, rfl⟩)

theorem weight_outer (n : Nears 𝒰 out D E W) (h : x ∈ points 𝒰 Z.disc W') (w : W ⊆ W') {A} (c : Covers v.1 A W') :
    Tendsto (fun i => (Z.plan i).weight v (x i).2 (E (out i))) 𝒰 (𝓝 (Finsupp.linearCombination ℝ (limOrd 𝒰 x) D + ∑ k, deg D k * limMetric 𝒰 v k x)) :=
  (n.comb fun _ k => Z.based.tendsto_ord h.1 h.2 (.inl (w k))).add <| tendsto_finsetSum _ fun k _ =>
    (n.tendsto_deg k).mul (Z.tendsto_metric v h k fun j => c (.inr ⟨(k, j), rfl⟩))

theorem exists_deep (n : Nears 𝒰 out D E W) {t} (h : ∀ᶠ i in 𝒰, (Z.plan i).Sharp v (Z.level i).depth (Z.level i).quality W (E (out i)) t (Z.level i).cut (φ i)) :
    ∃ s, ∀ᶠ i in 𝒰, ∀ F, Deep s ((Z.level i).coIn (1, 0) D F (φ i)) := by
  obtain ⟨W', w, _, -, c, -⟩ := ((eventually_ge_atTop W).and (eventually_covers v.1 ∅)).exists
  refine ⟨Z.cross (1, 0) (1, 0) D - 1 + (t - (Z.cross v (1, 0) D + 1)), ?_⟩
  filter_upwards [h, (Z.tight_pieces (1, 0) W).subset Z.tendsto_quality, Z.deep_scale (1, 0) (sub_one_lt (Z.cross _ _ D)),
    uniform (p := fun i z => (Z.plan i).weight v z (E (out i)) ≤ Z.cross v (1, 0) D + 1) fun z k =>
      (Z.weight_outer v n (Z.tight_pieces (1, 0) W' z k) w c).eventually_le_const ((Z.cross_eq v _ (x := fun i => (1, z i)) k D).trans_lt (lt_add_one _))] with i h a d b F
  rw [Level.coIn, Level.read, LinearMap.sum_apply]
  exact d.mul (.sum fun j _ => Level.Jets.deep _ j (h.le.mono (by simp) (fun z k => (a z (mem_iUnion.2 ⟨j, k⟩)).1) fun z k => Leaf.negPower_le_negPower.2 <| by
    linarith [(Z.plan i).rise_eq (a z (mem_iUnion.2 ⟨j, k⟩)).2, b z (mem_iUnion.2 ⟨j, k⟩)])) le_rfl

variable {Z} in
theorem Vanish.add_smul {A : I → Bop K} {s} (d : ∀ᶠ i in 𝒰, Deep s (A i)) : Z.Vanish W φ → Z.Vanish W ψ → Z.Vanish W fun i => φ i + op (A i) • ψ i
  | ⟨σ, S, h⟩, ⟨τ, T, k⟩ => by
    obtain ⟨w, U, e⟩ := T.exists_absorb (A * σ)
    refine ⟨_, S.mul U, fun Y y t => ?_⟩
    filter_upwards [h Y y t, k Y y (t - s), d] with i h k d
    have := (le_smul h (U.deep i) fun _ _ => (zero_add t).ge).add (le_smul k ((d.mul (S.deep i) le_rfl).mul (U.deep i) le_rfl) (by simp))
    rw [smul_smul _ (op (τ i)), ← op_mul, show τ i * (A i * σ i * w i) = _ from congrFun e i] at this
    simpa [mul_smul] using this

theorem exists_near (n : Nears 𝒰 out D E W) (a : Ample D) {t}
    (h : ∀ᶠ i in 𝒰, (Z.plan i).Sharp v (Z.level i).depth (Z.level i).quality W (E (out i)) t (Z.level i).cut (φ i)) :
    ∃ (A : I → Bop K) (s : ℝ), (∀ᶠ i in 𝒰, Deep s (A i)) ∧ Z.Vanish W fun i => φ i - op (A i) • (Z.level i).frame D := by
  obtain ⟨s, d⟩ := Z.exists_deep v n h
  choose A x using fun o => (Z.outline o).exists_weight v (E o)
  choose B y using fun o => (Z.outline o).exists_ordAt (le_sup_right (a := D) (b := E o))
  have V := Z.vanish_outer (1, 0) n.2 a (fun _ => le_sup_left) n.sup.1 n.sup.tendsto_volume (B := fun o => |A o + B o| - t) (h.mono fun i h =>
    ⟨h.1, h.2.mono le_rfl (by linarith [abs_nonneg (A (out i) + B (out i))]), h.3.mono (by simp) le_rfl fun z k => Leaf.negPower_le_negPower.2 <| by
      linarith [le_of_abs_le (x _ z (Outline.base_mem k)), y _ z (Outline.base_mem k), le_abs_self (A (out i) + B (out i))]⟩) (d.mono fun _ d => d _)
  obtain ⟨r, e⟩ := Z.exists_deep (1, 0) (E := fun _ => D) (t := -1) (φ := fun i => ((Z.level i).sec (1, 0) D (D ⊔ E (out i))).fn)
    ⟨fun _ => le_rfl, le_rfl, fun _ => tendsto_const_nhds⟩ (.of_forall fun i => ⟨Level.Sec.cut _, (Level.Sec.isSection _).mono le_rfl (by simp),
      (Level.Sec.le _).mono (by simp) le_rfl fun _ _ => Leaf.negPower_le_negPower.2 (by linarith [(Z.plan i).margin_lt_one])⟩)
  choose B k using fun o => (Level.eventually_nice C (Z.outline o) (1, 0) le_rfl n.2).exists
  refine ⟨_, _, e.mp (d.mono fun i d e => (e D).mul (d (D ⊔ E (out i))) le_rfl), ?_⟩
  simpa only [smul_sub, smul_smul, sub_add_sub_cancel, ← op_mul, Level.co] using
    V.add_smul (d.mono fun i d => d (D ⊔ E (out i))) (Z.vanish (1, 0) n.2 a (.of_forall fun _ => k ..) (e.mono fun _ e => e D))

theorem near_shift {g : O → Finset G} (β : SL(m + 1, ℚ_[ℓ])) {p : O → Set G × ℝ} (h : ∀ o, (p o).1 ∈ 𝓝 1 ∧ 0 < (p o).2) :
    {x | (∀ c ∈ g (out x.1), (x.2.1.1 * c)⁻¹ * (x.2.2.1 * c) ∈ (p (out x.1)).1) ∧
      Cells.apart (x.2.1.2.translate β.1) (x.2.2.2.translate β.1) ≤ (p (out x.1)).2} ∈ near m G 𝒰 out := by
  choose r q k using fun o => exists_apart_le β.1 (h o).2
  exact ⟨fun o => {u | ∀ c ∈ g o, c⁻¹ * u * c ∈ (p o).1}, r, fun o => ⟨(g o).eventually_all.2 fun c _ =>
    Continuous.tendsto' (f := (c⁻¹ * · * c)) (by fun_prop) 1 1 (by simp) (h o).1, q o⟩,
    .of_forall fun i x z l => ⟨by simpa [mul_assoc] using l.1, k _ _ _ ((dist_eq_norm' ..).ge.trans l.2.le)⟩⟩

structure Orders where
  back : Back L
  asks : O → Finset (SourceTranslation m G)
  mem_asks (r) : ∀ᶠ i in 𝒰, r ∈ asks (out i)
  slight (o) : (Z.outline o).Slight m
  diag {p : ℕ → I → Prop} : (∀ k, ∀ᶠ i in 𝒰, p k i) → ∃ f : O → ℕ, Tendsto (f ∘ out) 𝒰 atTop ∧ ∀ᶠ i in 𝒰, ∀ k ≤ f (out i), p k i

variable {Z} (R : Z.Orders)

structure Orders.Frac (W : Finset (Wall (m + 1))) (D : Divisor (m + 1)) (a : I → G × Pt (m + 1) → Bop K) : Prop where
  sites : ∃ S ⊆ (C.room 4)ᶜ, S.Countable ∧ ∀ i x, (a i x).On S
  works : ∃ (E : O → _) (p : O → Set G × ℝ), Nears 𝒰 out D E W ∧ (∀ o, (p o).1 ∈ 𝓝 1 ∧ 0 < (p o).2) ∧
    ∀ᶠ i in 𝒰, (Z.level i).Works R.back v (R.asks (out i)) (p (out i)) W (E (out i)) (a i)

theorem acts_vertex (w : D.support ⊆ W) : (Z.germs id).Acts (points 𝒰 Z.disc W) 1 (fun _ => ((1, 0), D)) (fun _ => (v, D)) 1
    fun i => (Z.level i).co v D ((Z.level i).frame D) := Vanish.acts (by simpa using Z.vanish_sec (1, 0) v le_rfl w w D)

variable (Z) in
theorem limited_vertex (D) : Limited 𝒰 fun i => (Z.level i).co v D ((Z.level i).frame D) :=
  Z.limited_co v (fun _ => Level.Sec.on_fn _) (Z.deep_read _ _ D D D (sub_one_lt _))

namespace Orders.Frac
variable {R v} (h : R.Frac v W D a)
include h

theorem product (r : SourceTranslation m G) (l : W ⊆ r.inner) (w : ∀ l ∈ W, r.elem.2 • l ∈ r.outer) : ∃ (A : I → Bop K) (s : ℝ), (∀ᶠ i in 𝒰, Deep s (A i)) ∧
    (Z.germs id).Acts (points 𝒰 Z.disc r.outer) (fun i => a i ∘ shift r.elem) (fun _ => ((r.elem.2 * v.1, v.2), r.source.mapDomain (r.elem.2 • ·)))
      (fun _ => ((1, 0), (r.source + D).mapDomain (r.elem.2 • ·))) (fun i => (power K (Z.plan i).slack).1) A := by
  obtain ⟨E, p, n, pos, h⟩ := h.works
  obtain z | e := Ultrafilter.eventually_or.1 (h.mono fun _ h => h.ample)
  · exact ⟨0, 0, .of_forall fun _ => .zero, _, univ_mem, 1, .one, fun _ _ t _ p => z.mono fun _ z => .of_rel (fun _ _ _ => by simpa [z] using .zero) p.le⟩
  have ready := e.mp <| Z.fine (p := fun o N => Ample (E o) → N.Ready v (r.source + E o)) fun o => by
    simpa only [Level.Eventually, forall_comm (β := Ample _), eventually_imp_distrib_left] using fun e => Level.eventually_ready (C := C) v (ample_add r.ample e)
  obtain ⟨S, H⟩ : ∃ S : I → L.Fun × {y : Bop K // Deep 0 y}, ∀ᶠ i in 𝒰, (Z.level i).Product v r (p (out i)) (E (out i)) (a i) (S i).1 (S i).2 := by
    refine Eventually.choice (r := fun i (S : L.Fun × {y : Bop K // Deep 0 y}) => (Z.level i).Product v r _ _ (a i) S.1 S.2) ?_
    filter_upwards [h, R.mem_asks r, e, ready, Z.inside v R.back r.inner] with i h x y z k
    exact let ⟨S, y, h⟩ := h.acts r x y l z k; ⟨⟨S, y, h.deep⟩, h⟩
  obtain ⟨A, s, d, τ, T, V⟩ := Z.exists_near _ (E := fun o => (r.source + E o).mapDomain (r.elem.2 • ·)) (D := (r.source + D).mapDomain (r.elem.2 • ·))
    (by simpa only [Finsupp.mapDomain_add] using (n.map w).add le_rfl r.subset_map)
    (fun k => by simpa using add_pos_of_pos_of_nonneg (r.ample k) (ge_of_tendsto (n.tendsto_deg k) (e.mono fun _ e => (e k).le))) (H.mono fun _ h => h.sharp)
  have lim := (Z.tendsto_err 2).mul (((Z.slack_arbitrarily_small.const_add 1).pow (2 * m + 1)).mul (n.add l r.subset).tendsto_volume)
  rw [zero_mul] at lim
  have Y : Trim 𝒰 Z.copies fun i => (S i).2.1 := .of_le (fun i => (S i).2.2) lim <| by
    filter_upwards [H, ready] with i h k; grw [h.rank, mul_left_comm, Level.rank_all _ v k]
  obtain ⟨u, U, e⟩ := Y.exists_absorb τ
  refine ⟨A, s, d, _, inter_mem (near_shift (g := fun _ => {r.elem.1}) r.elem.2 pos) Z.ball_mem, _, T.mul U, fun x k t ε q => ?_⟩
  filter_upwards [H, Z.mem_set (shift_mem_points Z.based r.covers k), V _ (Z.tight_ball k) t, (Z.tendsto_err 3).eventually_le_const q,
    Z.tendsto_inv.eventually_ge_atTop t] with i H k V q big
  obtain ⟨c, o, d, small, H⟩ := H.low _ k
  refine ⟨c, o, d, small.trans q, fun B Y l => ?_⟩
  obtain rfl | ⟨g, b⟩ := B.eq_empty_or_nonempty; · exact .empty_left
  obtain rfl | ⟨z, y⟩ := Y.eq_empty_or_nonempty; · simpa using .empty
  simp only [prod_subset_iff, mem_ofPred, mem_inter_iff, Finset.mem_singleton, forall_eq] at l
  replace H := (le_smul H ((T.mul U).deep i) fun _ _ => big.trans (zero_add _).ge).mono (Z' := B) (V := {z ∈ Y | z.base ∈ Z.disc i})
    (fun g k => mem_smul_set_iff_inv_smul_mem.2 (l g k.1 z y).1.1) (fun z k => ⟨(l g b z k.1).1.2, by simpa using! k.2⟩) fun _ _ => le_rfl
  replace V := ((le_smul V (U.deep i) fun _ _ => (zero_add t).ge).left (o.mono (compl_subset_compl.2 (C.sites_subset 4)))).mono (Z' := B) (w := fun _ => Leaf.pw t)
    (V := {z ∈ Y | z.base ∈ Z.disc i}) (by simp) (fun z k => ⟨(l g b z k.1).2, k.2⟩) fun _ _ => mul_le_of_le_one_left' (Bop.deep_zero_iff.1 d)
  have F (D) := ((Z.level i).sec (1, 0) D D).on_fn.left_eq (o.mono (compl_subset_compl.2 (union_subset (C.room.mono (by simp)) (C.sites_subset 4))))
  replace e : (S i).2.1 * (τ i * u i) = τ i * u i := congrFun e i
  have P (x y : Bop K) := Commute.left_comm (power_comm (Z.plan i).slack x) y
  simpa only [map_smul, map_sub, smul_sub, sub_add_sub_cancel, F, Level.integral, smul_smul, ← op_mul, mul_assoc, Pi.mul_apply, e, P c, P (a _ _)] using! H.add V

end Orders.Frac
end Levels
end SteinbergForms.Filling.Limit
