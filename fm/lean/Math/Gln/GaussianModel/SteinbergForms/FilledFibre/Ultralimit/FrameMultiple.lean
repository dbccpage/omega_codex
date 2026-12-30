import Gln.GaussianModel.SteinbergForms.FilledFibre.Ultralimit.WeightLimits

noncomputable section
namespace SteinbergForms.Filling.Limit
open GaussianFoundations hiding deg
open Maass RankTwoForms ValuedField Filter Topology MeasureTheory MulOpposite Set
open SteinbergRankThree (Bop AdicField)
open SteinbergRankThree.Bop (Deep power)
open SteinbergForms.Leaf (Setting Pt)
open Divisor (deg Ample)
variable [SteinbergRankThree.Datum] {σ : Scale} {K : Lin} [Tensor K] [ValuedField K] [AdicField σ K] {m : ℕ} {Γ G I O : Type} [Group Γ] [Group G]
  [TopologicalSpace G] [MeasureSpace G] {L : Setting K (m + 1) Γ G} {C : Common L} {𝒰 : Ultrafilter I} {out : I → O} {D E : Divisor (m + 1)}
  {W : Finset (Wall (m + 1))} {Y : I → Set (Pt (m + 1))} {φ : I → L.Fun}

namespace Level
variable {P : Outline} (N : Level C P)

abbrev frameAt (p : Norm m × Divisor (m + 1)) : L.Fun := (N.sec p.1 p.2 p.2).fn
abbrev frame (D : Divisor (m + 1)) : L.Fun := (N.sec (1, 0) D D).fn

theorem sec_zero (v) (h : ¬(Ample D ∧ Ample E)) : (N.sec v D E).fn = 0 := by rw [← Sec.fn_top, Sec.zero _ h]; simp

variable (C P) in
theorem eventually_nice (v) (l : D ≤ E) (w : D.support ⊆ W) : ∀ᶠ B in atTop, ∀ (N : Level C P) F, P.Nice N.depth N.quality W E B N.cut (N.sec v D F).fn := by
  obtain ⟨⟨A, a⟩, B, b⟩ := And.intro (P.exists_weight v D) (P.exists_ordAt l)
  filter_upwards [eventually_ge_atTop 0, eventually_ge_atTop (P.slack + A + B)] with B p q N F
  exact ⟨Sec.cut _, (Sec.isSection _).mono (P.zone_anti w) (by simpa), (Sec.le _).mono (by simp) (P.zone_anti w) fun z k =>
    Leaf.negPower_le_negPower.2 (by linarith [le_of_abs_le (a z (P.base_mem k)), b z (P.base_mem k)])⟩

def Low (O : Set (G × Pt (m + 1))) (t : ℝ) (φ : L.Fun) : Prop := ∀ Z Y, Z ×ˢ Y ⊆ O → φ.IsBoundedByPow Z {z ∈ Y | z.base ∈ P.disc N.depth} fun _ => Leaf.pw t

end Level

namespace Levels
variable (Z : Levels C 𝒰 out) (v w : Norm m)

abbrev copies (i : I) : ℕ := (Z.level i).copies

variable (G m 𝒰 out) in
def near : Filter (I × (G × Pt (m + 1)) × G × Pt (m + 1)) where
  sets := {N | ∃ (U : O → Set G) (r : O → ℝ), (∀ o, U o ∈ 𝓝 1 ∧ 0 < r o) ∧
    ∀ᶠ i in 𝒰, ∀ x z : G × Pt (m + 1), x.1⁻¹ * z.1 ∈ U (out i) ∧ dist x.2.entry z.2.entry < r (out i) → (i, x, z) ∈ N}
  univ_sets := ⟨fun _ => univ, 1, by simp⟩
  sets_of_superset := fun ⟨U, r, p, h⟩ l => ⟨U, r, p, h.mono fun _ h x z k => l (h x z k)⟩
  inter_sets := fun ⟨U, r, p, h⟩ ⟨V, s, q, k⟩ => ⟨U ⊓ V, r ⊓ s, fun o => ⟨inter_mem (p o).1 (q o).1, lt_min (p o).2 (q o).2⟩, by
    filter_upwards [h, k] with i h k x z e using ⟨h x z ⟨e.1.1, (lt_min_iff.1 e.2).1⟩, k x z ⟨e.1.2, (lt_min_iff.1 e.2).2⟩⟩⟩

abbrev germs {Δ : Type} (f : Δ → Norm m × Divisor (m + 1)) : Germs K 𝒰 (G × Pt (m + 1)) Δ where
  sites := C.room 4
  countable := C.countable 4
  copies := Z.copies
  tendsto_copies := tendsto_atTop_mono (fun _ => le_self_add) Z.tendsto_quality
  near := near m G 𝒰 out
  Rel i O D E t u v := (Z.level i).Low O t (op u • (Z.level i).frameAt (f D) - op v • (Z.level i).frameAt (f E))
  isRel i O D E := by
    refine ⟨fun _ _ _ _ => by simpa using .zero, fun h k Z Y l => by simpa [add_smul, add_sub_add_comm] using (h Z Y l).add (k Z Y l),
      fun h d e Z Y l => by simpa [mul_smul, smul_sub] using le_smul (h Z Y l) d fun _ _ => e.trans_eq (add_comm ..),
      fun {_ _ _ _ _ c} h d o e A Y l => ?_⟩
    have k (v D) := ((Z.level i).sec v D D).on_fn.left_eq (o.mono (compl_subset_compl.2 (union_subset (C.room.mono (by simp)) (C.sites_subset 4))))
    have := (h A Y l).left (o.mono (compl_subset_compl.2 (C.sites_subset 4)))
    simp only [map_sub, map_smul, k, smul_smul] at this
    exact this.mono inter_subset_left le_rfl fun _ _ => by grw [deep_iff_nnnorm_le_power.1 d, mul_comm, ← Leaf.pw_add, ← e]
  rel_subset h s Z Y l := h Z Y (l.trans s)
  rel_refl _ _ _ _ _ _ _ _ := by simpa using .zero
  rel_symm h Z Y l := by simpa using (h Z Y l).neg
  rel_trans h k Z Y l := by simpa using (h Z Y l).add (k Z Y l)
  rel_perm {i _ _ _ _ _ _ g} h f A Y l := by
    have F (s) (m : s ∈ L.sites) := f s (C.sites_subset 4 m)
    have k (v D) := ((Z.level i).sec v D D).on_fn.copy_eq F fun s m => f s (C.room.mono (by simp) m)
    simpa only [map_sub, (L.copy g F).smul, k] using (Setting.le_copy F).2 (h A Y l)

theorem ball_mem : {p | dist p.2.1.2.entry p.2.2.2.entry < (Z.plan p.1).slack} ∈ near m G 𝒰 out :=
  ⟨fun _ => univ, fun o => (Z.outline o).slack, fun o => ⟨univ_mem, (Z.outline o).slack_pos⟩, by simp⟩

theorem low_ball {i t r} {φ : L.Fun} {x : G × Pt (m + 1)} (h : φ.IsBoundedByPow univ {z | dist x.2.entry z.entry < r ∧ z.base ∈ Z.disc i} fun _ => Leaf.pw t) :
    (Z.level i).Low {y | dist x.2.entry y.2.entry < r} t φ := fun A Y l => by
  obtain rfl | ⟨g, k⟩ := A.eq_empty_or_nonempty
  · exact .empty_left
  simp only [prod_subset_iff, mem_ofPred] at l
  exact h.mono (by simp) (fun z m => ⟨l g k z m.1, m.2⟩) fun _ _ => le_rfl

theorem ready (a : Ample E) : ∀ᶠ i in 𝒰, (Z.level i).Ready v E := Z.fine fun _ => Level.eventually_ready v a

theorem tendsto_top (a : Ample D) (b : Ample E) :
    Tendsto (fun i => Z.copies i * ((Z.level i).sec v D E).top.rank) 𝒰 (𝓝 ((min (deg D 0) (deg E 0) * min (deg D 1) (deg E 1)) ^ m)) := by
  refine Tendsto.congr' ((Z.ready v b).mp ((Z.fine fun _ => Level.eventually_full v a b).mono fun _ h r => (h r).symm)) ?_
  simpa using ((Z.slack_arbitrarily_small.const_sub 1).pow (2 * m + 1)).mul_const _

theorem volume_eq (a : Ample D) : D.volume = (deg D 0 * deg D 1) ^ m := by simp [Divisor.volume, (a _).le]

include C in
theorem volume_zero (a : ¬Ample D) : D.volume = 0 := have : (m + 1).AtLeastTwo := ⟨C.two.step⟩; Divisor.volume_eq_zero a

theorem rank_top (D) : Tendsto (fun i => Z.copies i * ((Z.level i).sec v D D).top.rank) 𝒰 (𝓝 D.volume) := by
  by_cases a : Ample D
  exacts [by simpa [volume_eq a] using Z.tendsto_top v a a, by simp [Level.Sec.zero _ (a ·.1), volume_zero (C := C) a]]

theorem rank_all (D) : Tendsto (fun i => Z.copies i * ((Z.level i).all v D).rank) 𝒰 (𝓝 D.volume) := by
  by_cases a : Ample D
  · exact Tendsto.congr' ((Z.ready v a).mono fun _ r => (Level.rank_all _ v r).symm) (by simpa using ((Z.slack_arbitrarily_small.const_add 1).pow (2 * m + 1)).mul_const _)
  · simp [Level.all, Level.Jets.zero _ (a ·.1), volume_zero (C := C) a]

theorem rank_gap' {F : O → Divisor (m + 1)} {c : ℝ} (h : Tendsto (fun i => Z.copies i * ((Z.level i).all v (F (out i))).rank) 𝒰 (𝓝 c))
    (k : Tendsto (fun i => Z.copies i * ((Z.level i).sec v E (F (out i))).top.rank) 𝒰 (𝓝 c)) :
    Tendsto (fun i => Z.copies i * ((Z.level i).all v (F (out i)) - ((Z.level i).sec v E (F (out i))).top).rank + (Z.plan i).slack) 𝒰 (𝓝 0) := by
  refine Tendsto.congr (fun i => ?_) (by simpa using (h.sub k).add Z.slack_arbitrarily_small)
  generalize F (out i) = D
  have p := ((Z.level i).jets v D).blocks.proj_sum
  set S := (Z.level i).sec v E D
  have q : Bop.IsProj ((Z.level i).all v D - S.top) := ⟨p.deep.sub S.proj.deep, by simp [sub_mul, mul_sub, p.idem, S.all_top, S.top_all, S.proj.idem]⟩
  have o : Bop.Orth fun j => cond j S.top ((Z.level i).all v D - S.top) :=
    ⟨Bool.rec q S.proj, by simp [Pairwise, sub_mul, mul_sub, S.all_top, S.top_all, S.proj.idem]⟩
  have := o.len_sum (fun j => (o.proj j).idem) (fun j => (o.proj j).idem) 1
  simp [p.len, q.len, S.proj.len] at this
  rw [this]; ring

theorem rank_gap (D) : Tendsto (fun i => Z.copies i * ((Z.level i).all v D - ((Z.level i).sec v D D).top).rank + (Z.plan i).slack) 𝒰 (𝓝 0) :=
  Z.rank_gap' v (F := fun _ => D) (Z.rank_all v D) (Z.rank_top v D)

def Vanish (W : Finset (Wall (m + 1))) (φ : I → L.Fun) : Prop :=
  ∃ τ : I → Bop K, Trim 𝒰 Z.copies τ ∧ ∀ Y, Z.Tight W Y → ∀ t, ∀ᶠ i in 𝒰, (op (τ i) • φ i).IsBoundedByPow univ (Y i) fun _ => Leaf.pw t

theorem exists_ordAt (h : Z.Tight W Y) (l : D.support ⊆ W) {f : I → ℝ} (t : Tendsto f 𝒰 atTop) : ∀ᶠ i in 𝒰, ∀ z ∈ Y i, ordAt z D ≤ f i :=
  uniform fun z k => ((Z.tendsto_ordAt (h z k) l).eventually_le_const (lt_add_one _)).mp ((t.eventually_ge_atTop _).mono fun _ => ge_trans)

theorem vanish_outer {F : O → Divisor (m + 1)} (w : D.support ⊆ W) (a : Ample D) (l : ∀ o, D ≤ F o) (w' : ∀ o, (F o).support ⊆ W)
    (vol : Tendsto (fun i => (F (out i)).volume) 𝒰 (𝓝 D.volume)) {B : O → ℝ}
    (h : ∀ᶠ i in 𝒰, (Z.plan i).Nice (Z.level i).depth (Z.level i).quality W (F (out i)) (B (out i)) (Z.level i).cut (φ i))
    {s} (d : ∀ᶠ i in 𝒰, Deep s ((Z.level i).coIn v D (F (out i)) (φ i))) :
    Z.Vanish W fun i => φ i - op ((Z.level i).coIn v D (F (out i)) (φ i)) • ((Z.level i).sec v D (F (out i))).fn := by
  have a' (o) : Ample (F o) := fun k => (a k).trans_le (Divisor.deg_le (l o) k)
  have ready := Z.fine fun o => Level.eventually_ready v (a' o)
  have gap := Z.rank_gap' v (c := D.volume) (Tendsto.congr' (ready.mono fun _ r => (Level.rank_all _ v r).symm)
    (by simpa using ((Z.slack_arbitrarily_small.const_add 1).pow (2 * m + 1)).mul vol))
    (Tendsto.congr' (ready.mp ((Z.fine fun o => Level.eventually_full v a (a' o)).mono fun _ h r => (h r).symm))
      (by simpa [Divisor.deg_le (l _) _, volume_eq a] using ((Z.slack_arbitrarily_small.const_sub 1).pow (2 * m + 1)).mul_const D.volume))
  choose e p r k using fun i => Bop.exists_right_proj
    ((Z.level i).read v (F (out i)) (φ i - op ((Z.level i).coIn v D (F (out i)) (φ i)) • ((Z.level i).sec v D (F (out i))).fn))
  refine ⟨1 - e, .of_le (fun i => (p i).compl.deep) gap (.of_forall fun i => by
    simpa only [Pi.sub_apply, Pi.one_apply, sub_sub_cancel, r] using (Z.level i).rank_co v D _ (φ i)), fun Y y t => ?_⟩
  choose A n big using fun o => ((Level.eventually_nice C (Z.outline o) v (l o) w).and (eventually_ge_atTop (B o + s))).exists
  choose c b using fun o => (Z.outline o).exists_weight_le v (w' o) ⌈(Z.outline o).slack⁻¹⌉₊
  have T := tendsto_inv_nhdsGT_zero.comp (tendsto_nhdsWithin_iff.2 ⟨Z.slack_arbitrarily_small, .of_forall fun i => (Z.plan i).slack_pos⟩)
  have H := Z.fine (p := fun o N => let P := Z.outline o; let D := F o
    ∀ {T e π} (R : (N.list v).Jets (P.thick D) T e π) (φ), P.Nice N.depth N.quality W D (A o - s) e φ →
      (∀ j, Deep (t + 1 + c o - P.weight v ((N.list v).point j).2 D) ((R j).read φ)) →
        φ.IsBoundedByPow univ {z ∈ P.zone W ⌈P.slack⁻¹⌉₊ | z.base ∈ P.disc N.depth} fun z => Leaf.pw (t + 1 + c o - 1 - P.weight v z D))
    fun o => ((Z.outline o).schwarz v C.two (a' o) (w' o) _ _ one_pos).mono fun _ h => (eventually_long h).mono fun _ h => (h _).mono fun _ h _ _ => h
  filter_upwards [h, d, H, ready, y.subset (tendsto_nat_ceil_atTop.comp T)] with i h d H r z
  obtain ⟨R, r⟩ := ((Z.level i).jets v _).out r
  have := ((h.mono (E := F (out i)) le_rfl (le_sub_iff_add_le.2 (big _)) fun _ _ => by linarith [big (out i)]).sub ((n _ _ (F (out i))).smul d)).smul (p i).compl.deep
  refine (H R _ (sub_zero (A _ - s) ▸ this) fun j => ?_).mono (by simp) z fun x m => Leaf.negPower_le_negPower.2 ?_
  · rw [r, ← Level.block_read, map_smul, op_smul_eq_mul, Pi.sub_apply, Pi.one_apply, mul_one_sub, k]; simpa using .zero
  · linarith [b _ x (z x m).1]

theorem vanish (w : D.support ⊆ W) (a : Ample D) {B : O → ℝ} (h : ∀ᶠ i in 𝒰, (Z.plan i).Nice (Z.level i).depth (Z.level i).quality W D (B (out i)) (Z.level i).cut (φ i))
    {s} (d : ∀ᶠ i in 𝒰, Deep s ((Z.level i).co v D (φ i))) :
    Z.Vanish W fun i => φ i - op ((Z.level i).co v D (φ i)) • ((Z.level i).sec v D D).fn :=
  by simpa only [Level.co, Level.coIn] using Z.vanish_outer v (F := fun _ => D) (φ := φ) (s := s) w a (fun _ => le_rfl) (fun _ => w) tendsto_const_nhds h d

theorem deep_co {s t} (l : s < t + Z.cross v v D) (h : ∀ᶠ i in 𝒰, Deep t ((Z.level i).read v D (φ i))) : ∀ᶠ i in 𝒰, Deep s ((Z.level i).co v D (φ i)) := by
  filter_upwards [h, ((Z.tendsto_height v D).const_add t).eventually_const_le l] with i h l using (Deep.power_inv _).mul h

theorem vanish_sec (l : D ≤ E) (a : D.support ⊆ W) (b : E.support ⊆ W) (F) :
    Z.Vanish W fun i => ((Z.level i).sec v D F).fn - op ((Z.level i).co w E ((Z.level i).sec v D F).fn) • ((Z.level i).sec w E E).fn := by
  by_cases p : Ample D
  · choose B h using fun o => (Level.eventually_nice C (Z.outline o) v l a).exists
    exact Z.vanish w b (fun k => (p k).trans_le (Divisor.deg_le l k)) (.of_forall fun i => h _ _ F) (Z.deep_co w (sub_one_lt _) (Z.deep_read v w D F E (sub_one_lt _)))
  · exact ⟨1, .one, fun _ _ _ => .of_forall fun i => by simpa [Level.sec_zero _ v (p ·.1), Level.co] using .zero⟩

theorem null_of_rank {a : I → Bop K} {f : I → ℝ} {s} (d : ∀ᶠ i in 𝒰, Deep s (a i)) (z : Tendsto (fun i => Z.copies i * f i) 𝒰 (𝓝 0)) {t}
    (h : ∀ᶠ i in 𝒰, Bop.Small t (f i) (a i)) : Tendsto (fun i => Z.copies i * (a i).len t) 𝒰 (𝓝 0) :=
  squeeze_zero' (.of_forall fun _ => mul_nonneg (by simp) (Bop.len_nonneg ..)) (by filter_upwards [d, h] with i d h; grw [len_le_abs h d, mul_left_comm])
    (mul_zero |t - s| ▸ z.const_mul |t - s|)

namespace Vanish
variable {Z}

theorem acts {Δ : Type} {f : Δ → _} {D E} {u v : I → Bop K}
    (h : Z.Vanish W fun i => op (u i) • (Z.level i).frameAt (f D) - op (v i) • (Z.level i).frameAt (f E)) :
    (Z.germs f).Acts (points 𝒰 Z.disc W) 1 (fun _ => D) (fun _ => E) u v :=
  let ⟨τ, T, h⟩ := h
  ⟨_, Z.ball_mem, τ, T, fun x k t _ p => (h _ (Z.tight_ball k) t).mono fun i h => .of_rel (by simpa [smul_sub, mul_smul] using Z.low_ball h) p.le⟩

theorem null (h : Z.Vanish W φ) {s} (d : ∀ᶠ i in 𝒰, Deep s ((Z.level i).read w E (φ i))) (t) :
    Tendsto (fun i => Z.copies i * ((Z.level i).read w E (φ i)).len t) 𝒰 (𝓝 0) := by
  obtain ⟨τ, T, h⟩ := h
  refine Z.null_of_rank d T.null ((h _ (Z.tight_pieces w W) t).mono fun i h => ⟨(Z.level i).read w E (φ i) * (1 - τ i), ?_, Bop.rank_mul_le_right ..⟩)
  rw [mul_one_sub, sub_sub_cancel, ← op_smul_eq_mul, ← map_smul, Level.read, LinearMap.sum_apply]
  exact .sum fun j _ => Level.Jets.deep _ j (h.mono (by simp) (subset_iUnion _ j) fun _ _ => le_rfl)

end Vanish

theorem limited_co (o : ∀ i, (φ i).On (C.room 3)) {t} (h : ∀ᶠ i in 𝒰, Deep t ((Z.level i).read v D (φ i))) : Limited 𝒰 fun i => (Z.level i).co v D (φ i) :=
  ⟨⟨_, C.countable 3, fun i => ((Bop.on_power ..).of_mul_eq_one (Units.mul_inv _)).mul (Level.on_read _ v (o i))⟩, _, Z.deep_co v (sub_one_lt _) h⟩

theorem exists_multiple (w : D.support ⊆ W) (a : Ample D) {B : ℝ} {S : Set Site} (c : S.Countable) (o : ∀ i, (φ i).On S)
    (h : ∀ᶠ i in 𝒰, (Z.plan i).Nice (Z.level i).depth (Z.level i).quality W D B (Z.level i).cut (φ i)) :
    ∃ A : I → Bop K, Limited 𝒰 A ∧ Z.Vanish W fun i => φ i - op (A i) • (Z.level i).frame D := by
  classical
  have d : ∀ᶠ i in 𝒰, Deep (-B - (Z.cross (1, 0) (1, 0) D + 1)) ((Z.level i).read (1, 0) D (φ i)) := by
    filter_upwards [h, (Z.tight_pieces (1, 0) W).subset Z.tendsto_quality,
      uniform (p := fun _ z => ordAt z D ≤ Z.cross (1, 0) (1, 0) D + 1) fun z k => (Z.tendsto_ordAt (Z.tight_pieces (1, 0) W z k) w).eventually_le_const
        (by simp [← Z.cross_eq (1, 0) (1, 0) (x := fun i => (1, z i)) k, limMetric_gauss])] with i h a b
    rw [Level.read, LinearMap.sum_apply]
    exact .sum fun j _ => Level.Jets.deep _ j (h.le.mono (by simp) (fun z k => (a z (mem_iUnion.2 ⟨j, k⟩)).1) fun z k => Leaf.negPower_le_negPower.2 <| by
      linarith [(Z.plan i).rise_eq (a z (mem_iUnion.2 ⟨j, k⟩)).2, b z (mem_iUnion.2 ⟨j, k⟩)])
  replace d := Z.deep_co _ (sub_one_lt _) d
  obtain ⟨τ, T, k⟩ := Z.vanish _ w a (B := fun _ => B) h d
  refine ⟨fun i => if (Z.level i).Ready (1, 0) D then (Z.level i).co (1, 0) D (φ i) else 0, ⟨⟨_, c.union (C.countable 2), fun i => ?_⟩, _,
    (Z.ready (1, 0) a).mp (d.mono fun _ d r => by rw [ite_eq_left r]; exact d)⟩, τ, T, fun Y y t =>
      (Z.ready (1, 0) a).mp ((k Y y t).mono fun _ k r => by simpa only [ite_eq_left r] using k)⟩
  split_ifs with r
  swap; · exact .zero
  obtain ⟨R, r⟩ := ((Z.level i).jets _ D).out r
  rw [Level.co, Level.read, LinearMap.sum_apply]
  exact ((Bop.on_power ..).of_mul_eq_one (Units.mul_inv _)).mul (.sum fun j _ => r j ▸ (R j).on_read subset_union_right ((o i).mono (by simp [union_assoc])))

end Levels
end SteinbergForms.Filling.Limit
