import Gln.GaussianModel.SteinbergForms.FilledFibre.Ultralimit.RegularFractions

noncomputable section
namespace SteinbergForms.Filling.Limit
open GaussianFoundations hiding deg
open Maass RankTwoForms ValuedField Filter Topology MeasureTheory MulOpposite Set Stage
open SteinbergRankThree (Bop AdicField)
open SteinbergRankThree.Bop (Deep power)
open SteinbergRankThree.Datum (ℓ)
open SteinbergForms.Leaf (Setting Pt)
open Divisor (deg Ample)
variable [SteinbergRankThree.Datum] {σ : Scale} {K : Lin} [Tensor K] [ValuedField K] {I : Type} {𝒰 : Ultrafilter I} {k : I → ℕ} {a b τ : I → Bop K}

variable (K 𝒰 k) in
def trims : Filter (I → Bop K) where
  sets := {s | ∃ τ, Trim 𝒰 k τ ∧ ∀ w, Trim 𝒰 k w → τ * w ∈ s}
  univ_sets := ⟨1, .one, by simp⟩
  sets_of_superset := fun ⟨τ, t, h⟩ l => ⟨τ, t, fun w k => l (h w k)⟩
  inter_sets := fun ⟨_, s, h⟩ ⟨_, t, k⟩ => let ⟨_, _, x, y, e⟩ := s.exists_common t
    ⟨_, s.mul x, fun _ w => ⟨by rw [mul_assoc]; exact h _ (x.mul w), by rw [e, mul_assoc]; exact k _ (y.mul w)⟩⟩

instance : (trims K 𝒰 k).NeBot := forall_mem_nonempty_iff_neBot.1 fun _ ⟨_, _, h⟩ => ⟨_, h 1 .one⟩

theorem eventually_trim : ∀ᶠ τ in trims K 𝒰 k, Trim 𝒰 k τ := ⟨1, .one, by simp⟩

variable (𝒰 k) in
def Null (t : ℝ) (a : I → Bop K) : Prop := Tendsto (fun i => k i * (a i).len t) 𝒰 (𝓝 0)

theorem Null.of_le {s t} (h : Null 𝒰 k s a) (l : ∀ᶠ i in 𝒰, (b i).len t ≤ (a i).len s) : Null 𝒰 k t b :=
  squeeze_zero' (.of_forall fun _ => mul_nonneg (by simp) (Bop.len_nonneg ..)) (l.mono fun _ l => by grw [l]) h

theorem Null.add {t} (h : Null 𝒰 k t a) (j : Null 𝒰 k t b) : Null 𝒰 k t (a + b) :=
  squeeze_zero (fun _ => mul_nonneg (by simp) (Bop.len_nonneg ..)) (fun i => by grw [Pi.add_apply, Bop.len_add_le, mul_add]) (add_zero (0 : ℝ) ▸ Tendsto.add h j)

theorem eventually_deep [Unbounded (𝒰 : Filter I)] (h : ∀ t, Null 𝒰 k t a) : ∀ᶠ τ in trims K 𝒰 k, ∀ t, ∀ᶠ i in 𝒰, Deep t (a i * τ i) :=
  let ⟨τ, T, h⟩ := exists_trim h; ⟨τ, T, fun _ w t => (h t).mono fun i h => by simpa [mul_assoc] using h.mul (w.deep i) (add_zero t).ge⟩

theorem eventually_integral [Unbounded (𝒰 : Filter I)] (h : ∀ t < 0, Null 𝒰 k t a) : ∀ᶠ τ in trims K 𝒰 k, ∀ t < 0, ∀ᶠ i in 𝒰, Deep t (a i * τ i) := by
  have P (m : ℕ) := Nat.one_div_pos_of_nat (α := ℝ) (n := m)
  obtain ⟨m, t, l⟩ := GaussianFoundations.exists_slow fun m : ℕ => Tendsto.eventually_le_const (mul_pos (P m) (P m)) (h _ (neg_neg_of_pos (P m)))
  choose e p r d using fun i => (Bop.small_count (-(2 * (1 / (m i + 1)))) (a i)).exists_right
  replace t := (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).comp t
  refine ⟨1 - e, .of_le (fun i => (p i).compl.deep) t (l.mono fun i l => le_of_mul_le_mul_left (le_trans ?_ (l _ le_rfl)) (P _)), fun _ w s l =>
    ((t.const_mul 2).neg.eventually_const_le (u := s) (by simpa)).mono fun i l => by simpa [mul_assoc] using (d i).mul (w.deep i) (l.trans (add_zero _).ge)⟩
  grw [Pi.sub_apply, Pi.one_apply, sub_sub_cancel, r, ← (a i).mul_count_le (s := -(2 * (1 / (m i + 1)))) (by linarith [P (m i)])]; linarith

theorem exists_bound [Unbounded (𝒰 : Filter I)] {X : Type} [Nonempty X] {Y : I → Set X} {f : I → X → ℝ}
    (h : ∀ z : I → X, (∀ᶠ i in 𝒰, z i ∈ Y i) → ∃ c, ∀ᶠ i in 𝒰, f i (z i) ≤ c) : ∃ c, ∀ᶠ i in 𝒰, ∀ z ∈ Y i, f i z ≤ c := by
  by_contra n
  obtain ⟨N, t, n⟩ := GaussianFoundations.exists_slow fun t : ℕ => Ultrafilter.eventually_not.2 (not_exists.1 n t)
  exact Ultrafilter.eventually_not.1 (n.mono fun _ n => n _ le_rfl) (uniform fun z k =>
    let ⟨c, h⟩ := h z k; h.mp (((tendsto_natCast_atTop_atTop.comp t).eventually_ge_atTop c).mono fun _ => ge_trans))

variable [AdicField σ K] {m : ℕ} {Γ G O : Type} [Group Γ] [Group G] [TopologicalSpace G] [MeasureSpace G] [IsTopologicalGroup G]
  {L : Setting K (m + 1) Γ G} {C : Common L} {out : I → O} {D E : Divisor (m + 1)} {W : Finset (Wall (m + 1))} {y z u w : I → Bop K}

namespace Levels
variable (Z : Levels C 𝒰 out) (v : Norm m)

abbrev coef (D : Divisor (m + 1)) (i : I) : Bop K := (Z.level i).co v D ((Z.level i).frame D)

def sect (z : I → Bop K) (D : Divisor (m + 1)) (u : I → Bop K) (i : I) : L.Fun := op (Z.coef v D i * u i * z i) • (Z.level i).integral v D

theorem on_sect {R i} (l : C.room 4 ⊆ R) (o : (Z.coef v D i * u i * z i).On R) : (Z.sect v z D u i).On R :=
  (((Z.level i).on_integral v).mono (l.trans subset_union_left)).smul (o.mono subset_union_left)

theorem sect_zero (a : ¬Ample D) (i) : Z.sect v z D u i = 0 := by simp [sect, Level.integral, Level.sec_zero _ v (a ·.1)]

theorem null_coef (l : Limited 𝒰 y) (h : Null 𝒰 Z.copies (-Z.cross v v D) y) (t) (p : t < 0) : Null 𝒰 Z.copies t (Z.coef v D * (Z.lift v D * y)) := by
  obtain ⟨s, l⟩ := l.exists_le
  have d := Z.deep_scale v (add_lt_of_neg_left (Z.cross v v D) p)
  convert Null.add (t := t) (a := fun i => Z.scale v D i * ((Z.level i).all v D * y i))
    (b := fun i => -(Z.scale v D i * (((Z.level i).all v D - Z.read v D D i * Z.lift v D i) * y i)))
    (h.of_le (d.mono fun i d => (d.len_mul_left (t := -Z.cross v v D) _).trans (((Z.level i).jets v D).blocks.proj_sum.deep.len_mul_left (θ := -Z.cross v v D) _)))
    (Null.of_le (Z.read_lift v D (-Z.cross v v D - s)) (by
      filter_upwards [d, l] with i d l using (Bop.len_neg ..).trans_le ((d.len_mul_left (θ := t) (t := -Z.cross v v D) _).trans (l.len_mul_right (θ := -Z.cross v v D) _)))) using 1
  ext1; simp [coef, Level.co, read, sub_mul, mul_sub, mul_assoc]

theorem null_sect (l : Limited 𝒰 u) (D F t) :
    Null 𝒰 Z.copies t fun i => (Z.read v D F i - (Z.level i).read v F ((Z.level i).sec v D D).fn * Z.coef v D i) * u i := by
  obtain ⟨s, l⟩ := l.exists_le
  refine Null.of_le (Z.null_sec (1, 0) v v D D F (t + (Z.cross (1, 0) (1, 0) D + 1) - s)) ?_
  filter_upwards [l, (Z.tendsto_height (1, 0) D).eventually_le_const (lt_add_one _)] with i l h
  exact le_of_eq_of_le (by simp [mul_assoc, read]) (((Deep.power (-(Z.level i).height (1, 0) D)).mul l le_rfl).len_mul_right (θ := t) _)

structure Keeps (z : I → Bop K) (D F : Divisor (m + 1)) (u : I → Bop K) : Prop where
  deep : ∀ᶠ i in 𝒰, Deep 0 (Z.coef v D i * u i * z i)
  lower (t) : ∀ δ > 0, ∀ᶠ i in 𝒰, Z.copies i * (Z.read v D D i * u i).len t ≤ Z.copies i * ((Z.level i).read v D (Z.sect v z D u i)).len (t + δ) + δ
  upper (t) : ∀ᶠ i in 𝒰, ∃ x, Deep 0 x ∧ Deep t (Z.read v D F i * u i * x - (Z.level i).read v F (Z.sect v z D u i))

def Relates (z : I → Bop K) (N : Set (I × (G × Pt (m + 1)) × G × Pt (m + 1))) (W : Finset (Wall (m + 1))) (c : I → G × Pt (m + 1) → Bop K) (D E : Divisor (m + 1)) (u w : I → Bop K) : Prop :=
  ∀ x ∈ points 𝒰 Z.disc W, (Z.germs id).Like N x (fun _ => (v, D)) (fun _ => (v, E)) ((fun i => c i (x i)) * (Z.coef v D * u * z)) (Z.coef v E * w * z)

theorem eventually_relates {c} (a : D.support ⊆ W) (b : E.support ⊆ W) (p : Limited 𝒰 u) (q : Limited 𝒰 w)
    (h : Z.scene.Acts (points 𝒰 Z.disc W) c (fun _ => D) (fun _ => E) u w) (l : ∀ x ∈ points 𝒰 Z.disc W, Limited 𝒰 fun i => c i (x i))
    (o : ∀ i x, (c i x).On (C.room 4)ᶜ) : ∃ N ∈ near m G 𝒰 out, ∀ᶠ τ in trims K 𝒰 Z.copies, Z.Relates v τ N W c D E u w := by
  have x := ((acts_vertex (Z := Z) v a).right p).symm
  have y := (acts_vertex (Z := Z) v b).right q
  rw [one_mul] at x y
  obtain ⟨N, n, τ, T, h⟩ := (Germs.Acts.trans (Z := Z.germs id) (D := fun _ => ((1, 0), D)) h y).mul x l o
  exact ⟨N, n, τ, T, fun _ t x k => by simpa only [mul_one, mul_assoc] using (h x k).trim t⟩

theorem prepare {α ρ : Type} [Finite α] [Finite ρ] (D F : α → Divisor (m + 1)) {y : α → I → Bop K} {P Q : ρ → Divisor (m + 1)} {p q : ρ → I → Bop K}
    {c : ρ → _} {N : ρ → _} (hy : ∀ j, Limited 𝒰 (y j) ∧ Null 𝒰 Z.copies (-Z.cross v v (D j)) (y j)) (hp : ∀ r, Limited 𝒰 (p r)) (hq : ∀ r, Limited 𝒰 (q r))
    (h : ∀ r, ∀ᶠ τ in trims K 𝒰 Z.copies, Z.Relates v τ (N r) W (c r) (P r) (Q r) (p r) (q r)) (hc : ∀ᶠ S in Site.large, ∀ r i x, (c r i x).On S) :
    ∃ z, Limited 𝒰 z ∧ (∀ j, Z.Keeps v z (D j) (F j) (Z.lift v (D j) * y j)) ∧ ∀ r, Z.Relates v z (N r) W (c r) (P r) (Q r) (p r) (q r) := by
  have : Unbounded (𝒰 : Filter I) := ⟨_, Z.tendsto_quality⟩
  have := L.locallyCompact; have := L.second
  have U (j) : Limited 𝒰 (Z.lift v (D j) * y j) := (Z.stages.limited_lift v _).mul (hy j).1
  obtain ⟨τ, T, A, B, h⟩ := (eventually_trim.and ((eventually_all.2 fun j => eventually_integral (Z.null_coef v (hy j).1 (hy j).2)).and
    ((eventually_all.2 fun j => eventually_all.2 fun b => eventually_deep (Z.null_sect v (U j) (D j) (cond b (D j) (F j)))).and (eventually_all.2 h)))).exists
  obtain ⟨S, cS, s, oc, ou, op', oq⟩ := Site.exists_large ((Site.eventually_subset (C.countable 4)).and (hc.and ((exists_sites U).and
    ((exists_sites hp).and (exists_sites hq)))))
  obtain ⟨g, f, sites⟩ := exists_perms cS τ
  have fr (u D E i) := (((Z.level i).on_read (E := E) v ((Z.level i).sec u D D).on_fn).mono ((C.room.mono (by simp)).trans s)).fixed (f i)
  have fc (D i) : g i • Z.coef v D i = Z.coef v D i := by
    rw [coef, Level.co, smul_mul', fr, ((Bop.on_power S _).of_mul_eq_one (Units.mul_inv _)).fixed (f i)]
  obtain ⟨n, t, A⟩ := GaussianFoundations.exists_slow fun n : ℕ => eventually_all.2 fun j => A j _ (neg_neg_of_pos (Nat.one_div_pos_of_nat (n := n)))
  replace t := (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).comp t
  have pw (i) : Deep 0 (power K (1 / (n i + 1))).1 := (Deep.power _).mono (by positivity)
  have ps (i) := (Deep.power (K := K) _).mono (Z.plan i).slack_pos.le
  let z (i) := g i • τ i * (power K (1 / (n i + 1))).1
  replace B (j b t) : ∀ᶠ i in 𝒰, Deep t (Z.read v (D j) (cond b (D j) (F j)) i * (Z.lift v (D j) * y j) i * (z i * (power K (Z.plan i).slack).1) -
      (Z.level i).read v (cond b (D j) (F j)) (Z.sect v z (D j) (Z.lift v (D j) * y j) i)) := (B j b t).mono fun i d => by
    have := ((d.perm (g i)).mul (pw i) (add_zero t).ge).mul (ps i) (add_zero t).ge
    simp only [smul_mul', smul_sub, read, fr, fc, (ou j i).fixed (f i)] at this
    simpa only [sect, Level.integral, smul_smul, ← op_mul, map_smul, op_smul_eq_mul, power_comm (Z.plan i).slack, sub_mul, mul_assoc, z, read] using this
  refine ⟨z, Limited.mul ⟨sites, _, .of_forall (T.perm g).deep⟩ ⟨⟨∅, by simp⟩, _, .of_forall pw⟩, fun j => ⟨A.mono fun i A => ?_, fun θ δ d => ?_,
    fun t => (B j false t).mono fun i d => ⟨_, (((T.perm g).deep i).mul (pw i) le_rfl).mul (ps i), d⟩⟩, fun r x k t ε e => (h r x k t ε e).mono fun i h => ?_⟩
  · have := ((A _ le_rfl j).perm (g i)).mul (.power (1 / (n i + 1))) (θ := 0)
    rwa [Pi.mul_apply, smul_mul', smul_mul', fc, (ou j i).fixed (f i)] at this
  · obtain ⟨s, b⟩ := ((Z.stages.limited_read v (D j) (D j)).mul (U j)).exists_le
    filter_upwards [B j true (θ + δ), (t.add Z.slack_arbitrarily_small).eventually_le_const (u := δ) (by simpa), (Z.null_of_rank (t := θ)
      (b.mono fun i b => b.mul (Deep.one.sub ((T.perm g).deep i)) le_rfl) (T.perm g).null
      (.of_forall fun _ => Bop.small_of_rank (Bop.rank_mul_le_right ..))).eventually_le_const d] with i B l e
    set x := Z.read v (D j) (D j) i * (Z.lift v (D j) * y j) i
    have := (((Deep.power_inv (K := K) (Z.plan i).slack).mul (.power_inv (1 / (n i + 1))) le_rfl).len_mul_right (θ := θ) (t := θ + δ)
      (x * (z i * (power K (Z.plan i).slack).1)) (by dsimp at l; linarith)).trans
      ((Bop.len_le_add _ _ _).trans_eq (add_eq_left.2 B.len))
    conv_lhs at this => simp only [z, mul_assoc, Units.mul_inv_cancel_left, Units.mul_inv, mul_one]
    grw [Bop.len_le_add θ x (x * g i • τ i), this, mul_add, ← mul_one_sub]; exact add_le_add_right e _
  · have := (h.perm fun x k => f i x (s k)).right (pw i) (add_zero t).ge
    simpa only [Pi.mul_apply, smul_mul', fc, (oc ..).fixed (f i), (op' ..).fixed (f i), (oq ..).fixed (f i), mul_assoc, z] using this

theorem exists_low {x} (w : D.support ⊆ W) (h : x ∈ points 𝒰 Z.disc W) :
    ∃ t, ∀ᶠ i in 𝒰, (Z.level i).Low {y : G × _ | dist (x i : G × _).2.entry y.2.entry < (Z.plan i).slack} t ((Z.level i).integral v D) := by
  have : Unbounded (𝒰 : Filter I) := ⟨_, Z.tendsto_quality⟩
  by_cases a : Ample D
  swap; · exact ⟨0, .of_forall fun i _ _ _ => by simpa [Level.integral, Level.sec_zero _ v (a ·.1)] using .zero⟩
  refine (exists_bound (f := fun i z => (Z.plan i).weight v z D) fun z k => ?_).elim fun c b => ⟨-c, ((Z.tight_ball h).subset Z.tendsto_quality).mp <|
    b.mono fun i b s => Z.low_ball (((Z.level i).sharp v w).le.mono (by simp) (s · · |>.1) fun z k => Leaf.negPower_le_negPower.2 <|
      (neg_le_neg (b z k)).trans (by simp [(Z.plan i).rise_eq k.2]))⟩
  replace k := Z.tight_ball h z k
  have M (s) : ∃ c, ∀ᶠ i in 𝒰, Real.logb ℓ (((Z.plan i).vertex v).metric s (z i)) ≤ c := by
    have T (j : Fin (m + 1)) := ((tendsto_const_nhds (x := ‖(v.1 • Wall.coord s j).form‖₊)).nnrpow (Z.based.tendsto_size k.1 s) (.inr (Z.side_pos _))).div
      ((continuous_power₂.tendsto _).comp (Z.tendsto_round (v.2 s j))) (by simp)
    exact ⟨_, (Z.based.off k.1).mp (((Tendsto.finset_sup_nhds_apply (s := .univ) fun j _ => T j).eventually_le_const (lt_add_one _)).mono fun i l o =>
      Real.logb_le_logb_of_le one_lt (Leaf.Grids.metric_pos _ o s) (NNReal.coe_le_coe.2 (le_trans (Finset.sup_mono_fun fun j _ => by
        rw [Outline.wall_basis]; exact div_le_div_of_nonneg_right (Wall.abs_le o _) zero_le) l)))⟩
  choose c M using M
  exact ⟨_, (eventually_all.2 M).mp (((Z.tendsto_ordAt k w).eventually_le_const (lt_add_one _)).mono fun _ l M =>
    add_le_add l (Finset.sum_le_sum fun s _ => mul_le_mul_of_nonneg_left (M s) (a s).le))⟩

theorem null_of_relates {N c x} {R S : Set Site} {F : I → L.Fun →+ Bop K} (h : Z.Relates v z N W c D E u w) (k : x ∈ points 𝒰 Z.disc W) (r : R.Countable)
    (s : S.Countable) (l : C.room 4 ⊆ R) (d : R ⊆ Sᶜ) (o : ∀ i, (c i (x i)).On (R \ C.room 4) ∧ (Z.coef v D i * u i * z i).On R ∧ (Z.coef v E i * w i * z i).On R)
    (f : ∀ᶠ i in 𝒰, (∀ (c : Bop K) φ, c.On (C.room 4 ∪ S)ᶜ → c * F i φ = F i (L.left c φ)) ∧ ∀ φ t, (Z.level i).Low {y | (i, x i, y) ∈ N} t φ → Deep (t - 1) (F i φ)) :
    (fun i => c i (x i) * F i (Z.sect v z D u i) - F i (Z.sect v z E w i)) ∈ null K 𝒰 := by
  intro t δ p
  filter_upwards [h x k (t + 1) δ p, f] with i ⟨e, a, _, q, h⟩ f
  obtain ⟨A, n, b⟩ := e.exists_on
  obtain ⟨g, fix, away⟩ := exists_perm_away r n s d
  have φ (s) (k : s ∈ C.room 4) := fix s (l k)
  replace a : (g • e).On (C.room 4)ᶜ := by simpa [image_compl_eq g.bijective, Site.image_of_fix φ] using a.perm g
  replace h := f.2 _ _ (((Z.germs id).isRel ..).right ((Z.germs id).rel_perm h φ) ((Deep.power _).mono (Z.plan i).slack_pos.le) (add_zero _).ge)
  have left {c : Bop K} (o : c.On (C.room 4)ᶜ) (D) :=
    ((Z.level i).sec v D D).on_fn.left_eq (o.mono (compl_subset_compl.2 (union_subset (C.room.mono (by simp)) (C.sites_subset 4))))
  refine ⟨(1 - g • e) * (c i (x i) * F i (Z.sect v z D u i) - F i (Z.sect v z E w i)), ?_,
    (Bop.rank_mul_le_left ..).trans (by rwa [← Bop.rank_perm g, smul_sub, smul_one] at q)⟩
  rw [one_sub_mul, sub_sub_cancel, f.1 _ _ ((o i).1.mono fun _ k => not_or_intro k.2 (d k.1)), ← map_sub,
    f.1 _ _ (by rw [compl_union]; exact On.inter a ((b.perm g).mono away))]
  simp only [Pi.mul_apply, smul_mul' g e, smul_mul' g (c i (x i)), (o i).1.fixed fun s k => fix s k.1, (o i).2.1.fixed fix, (o i).2.2.fixed fix, add_sub_cancel_right] at h
  simp only [sect, Level.integral, (L.left _).map_sub, map_smul, left a, left ((o i).1.mono (sdiff_subset_compl ..))]
  simpa only [smul_smul, ← op_mul, mul_assoc, power_comm (Z.plan i).slack] using! h

end Levels
end SteinbergForms.Filling.Limit
