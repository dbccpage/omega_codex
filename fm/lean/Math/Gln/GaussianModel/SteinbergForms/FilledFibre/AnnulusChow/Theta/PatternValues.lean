import Gln.GaussianModel.SteinbergForms.FilledFibre.AnnulusChow.Theta.AnnulusData
import Gln.GaussianModel.SteinbergForms.FilledFibre.AnnulusChow.Main
import Gln.GaussianModel.SteinbergForms.Crossing.Gauge.MeanOfNumbers
import Gln.GaussianModel.SteinbergForms.FilledFibre.FibreMap.StackedForms
import Gln.GaussianModel.SteinbergForms.Crossing.Fibres.PackedFamilies

noncomputable section
namespace SteinbergForms.Filling.Chow
open GaussianFoundations GaussianFoundations.Galois Maass RankTwoForms ValuedField Filter Topology Set
open SteinbergRankThree (Bop AdicField)
open SteinbergRankThree.Bop (IsProj Deep)
open SteinbergRankThree.Datum (ℓ)
open SteinbergForms.Leaf (Setting Pt Rim)
open SteinbergForms.Filling.Stokes
open SteinbergForms.Crossing.Fibres (cols valueAt Shares)
open SteinbergRankThree.Bop (toMap)
variable [SteinbergRankThree.Datum] {σ : Scale} {K : Lin} [Tensor K] [ValuedField K] {θ ε t : ℝ}

theorem dist_stack {α J : Type} [Fintype α] [Fintype J] [DecidableEq J] {S : Set Site} (cS : S.Countable) {c : Bop K} (dc : Deep 0 c) {e : α → Bop K} (o : Bop.Orth e)
    (oc : c.On S) (oe : ∀ i, (e i).On S) {b : α → J → Bop K} (hb : ∀ i u, Deep 0 (b i u) ∧ (b i u).On Sᶜ) {X : α → K.Sub Unit} (oX : ∀ i, On Sᶜ (X i)) (p : 0 < θ) :
    dist (cols θ (toMap (.of fun (_ : Unit) u => ∑ i, c * e i * b i u))) (redMod θ (Finset.univ.sup fun i => X i ⊓ (c * e i).val.range)) ≤
      ∑ i, dist (cols θ (toMap (.of fun _ : Unit => b i))) (redMod θ (X i)) + (1 - c.len θ / θ) := by
  classical
  choose π oπ n idem ran using fun i => Bop.exists_proj_off cS (oX i)
  have pπ (i) : IsProj (π i) := ⟨by simpa using n i, idem i⟩
  have de (i) := dc.mul (θ := 0) (o.proj i).deep
  have sum {b : α → Bop K} (h : ∀ i, (b i).On Sᶜ) : (∑ i, c * e i * b i).lattice = Finset.univ.sup fun i => (c * e i * b i).lattice := by
    refine le_antisymm (Finset.sum_induction _ (Bop.lattice · ≤ _) (fun _ _ x y => (Bop.lattice_add_le ..).trans (sup_le x y)) (by simp)
      fun i k => Finset.le_sup (f := fun i => (c * e i * b i).lattice) k) (Finset.sup_le fun i _ => ?_)
    simp only [fun i => ((oe i).commute (h i) disjoint_compl_right).right_comm]
    rw [← o.sum_mul i (c * b ·)]; exact Bop.lattice_mul_le _ (Bop.deep_zero_iff.1 (o.proj i).deep)
  have split {J : Type} [Fintype J] {b : α → J → Bop K} (h : ∀ i u, Deep 0 (b i u) ∧ (b i u).On Sᶜ) : cols θ (toMap (.of fun (_ : Unit) u => ∑ i, c * e i * b i u)) =
      Finset.univ.sup fun i => cols θ ((c * e i).val.comp (toMap (.of fun _ : Unit => b i))) := by
    have k (i) : (c * e i).val.comp (toMap (.of fun _ : Unit => b i)) = toMap (.of fun (_ : Unit) u => c * e i * b i u) := by
      rw [← Bop.toMap_unit (.of fun _ _ => c * e i) |>.trans (show _ = (c * e i).val from rfl), ← Bop.toMap_mul]; congr 1; ext1; simp [Matrix.mul_apply]
    simp only [k, cols, act_row, fun u => sum (h · u |>.2)]; rw [Finset.sup_comm]
    induction (.univ : Finset α) using Finset.cons_induction with
    | empty => simp
    | cons i s _ k => rw [Finset.sup_cons, Finset.sup_cons, fibMod_sup (Finset.sup_le fun u _ => Bop.deep_iff.1 ((de i).mul (h i u).1)), k]
  refine (dist_triangle _ (cols θ (toMap (.of fun _ _ : Unit => ∑ i, c * e i * π i))) _).trans (add_le_add ?_ ?_)
  · rw [split hb, split (J := Unit) (b := fun i _ => π i) fun i _ => ⟨(pπ i).deep, oπ i⟩]
    refine (dist_finsetSup ..).trans (Finset.sum_le_sum fun i _ => (Crossing.Fibres.dist_cols_comp p (Bop.act_toMap_le (a := .of fun _ : Unit => b i) fun _ u => (hb i u).1)
      (Bop.act_toMap_le (a := .of fun _ _ : Unit => π i) fun _ _ => (pπ i).deep) (Bop.deep_iff.1 (de i))).trans_eq (congrArg _ ?_))
    rw [cols, Bop.toMap_unit, ← ran]; exact (congrArg _ (pπ i).lattice).trans (by simp)
  have range : (Finset.univ.sup fun i => X i ⊓ (c * e i).val.range) = (∑ i, c * e i * π i).val.range := by
    rw [← Bop.span_lattice, sum oπ, Finset.apply_sup_eq_sup_comp (fun M : K.Mod Unit => span M) (by simp) (by simp)]
    exact Finset.sup_congr rfl fun i _ => by rw [Function.comp, Bop.span_lattice, Bop.On.range_mul (oc.mul (oe i)) (oπ i) disjoint_compl_right, ran, inf_comm]
  have bl : Stage.Blocks S e := ⟨o, oe⟩
  have P : IsProj (Stage.mix e π) := ⟨bl.deep (pπ · |>.deep), by rw [bl.mix_mul_mix oπ]; simp only [idem]⟩
  rw [range, show ∑ i, c * e i * π i = c * Stage.mix e π by simp only [Stage.mix, Finset.mul_sum, mul_assoc]]
  generalize Stage.mix e π = z at P
  have x := dist_cols_le (a := fun _ : Unit => c * z) (fun _ => dc.mul P.deep) (c * z).val.range p
  have y := len_add_len_le dc P.deep 1 θ; have w := len_out_le (y := c * z) (dc.mul P.deep) le_rfl θ
  simp only [Fintype.sum_unique, Finset.sup_const Finset.univ_nonempty, mul_one, one_mul, P.len p.le, IsProj.one.len p.le, Bop.rank_one, sub_self, Deep.zero.len] at x y w
  refine le_of_mul_le_mul_left ?_ p
  rw [mul_sub, mul_div_cancel₀ _ p.ne']; rw [← Bop.rank, ← Bop.len] at x; linarith [mul_le_mul_of_nonneg_left (Bop.rank_mul_le_right c z) p.le]

theorem range_lim_const {I : Type} {𝒰 : Ultrafilter I} (V : ValuedPow 𝒰 1 K) [IsScaled V] (c : Bop K) : (limitBoundedOperator V fun _ => c).val.range = V.diag one_pos c.val.range := by
  have h {K : Lin} (f : K.Map Unit Unit) : f.range = f.graph.map .snd := by simp [Lin.Map.range, Lin.Map.image, Lin.Sub.relImage]
  rw [h, h, ← ((Limited.const c).tends V).lim, ← V.diag_apply one_pos]; simp

variable [AdicField σ K] {m : ℕ} {Γ G H Δ A : Type} [Group Γ] [Group G] [TopologicalSpace G] [MeasureTheory.MeasureSpace G] {L : Setting K (m + 1) Γ G} [m.AtLeastTwo]
  {X : Region L} [IsTopologicalGroup G] [WeaklyLocallyCompactSpace G] [SigmaCompactSpace G] {S : Shared L} {B : Fin 2 → Built X.𝒦 S} (P : Passage B X) {r : Fin 2 → Rim}
  {k K₀ : Lin} [Tensor k] [Tensor K₀] [Group H] [TopologicalSpace H] [IsTopologicalGroup H] [Group Δ] {toH : Δ →* H} {mat : Δ →* GL (Fin (m + 1)) ℚ_[ℓ]}
  {𝒮 : Local.Sections σ A toH mat} {ι : G →* H} {c : Generic (m := m) (H := H) (A := A) k K₀ K} [Complete k] [IsRich k] [Complete K₀] {p : Theta.Pattern k A} {d : ℕ} {b : ℝ}

theorem dist_value {I J : Type} [Fintype J] [DecidableEq J] {𝒰 : Ultrafilter I} (V : ValuedPow 𝒰 1 K) [IsScaled V] {c : SitedFieldEmbedding k K} (x) {E : Set Site} (cE : E.Countable)
    {u : Bop K} (du : Deep 0 u) {N} [NeZero N] {π : Fin N → Bop K} (o : Bop.Orth π) (ou : u.On E) (oπ : ∀ n, (π n).On E) (ran : ∀ n, (u * π n).val.range = c (p.slots N n))
    (mark : ∀ a, On Eᶜ (p.mark a)) {t : Fin N → ℝ} (mem : ∀ n : Fin N, t n ∈ Icc (p.slack * (n / N)) (p.slack * ((n + 2) / N))) {b : Fin N → J → Bop V.K}
    (hb : ∀ n j, Deep 0 (b n j) ∧ (b n j).On Eᶜ) (pθ : 0 < θ) :
    dist (cols θ (toMap (.of fun (_ : Unit) j => ∑ n, limitBoundedOperator V (fun _ => u * π n) * b n j))) (redMod θ ((p.map ((V.diag one_pos).comp c)).value x)) ≤
      ∑ n, dist (cols θ (toMap (.of fun _ : Unit => b n))) (redMod θ ((p.map ((V.diag one_pos).comp c)).step x (t n))) + (1 - u.len θ / θ + 4 / N) := by
  have mul (x y : Bop K) := limitBoundedOperator_mul V (.const x) (.const y)
  have on {x : Bop K} (o : x.On E) := on_limitBoundedOperator V (.of_forall fun _ => o)
  have y := dist_stack cE (c := limitBoundedOperator V fun _ => u) (norm_limitBoundedOperator_le V (.of_forall fun _ => du)) (e := fun n => limitBoundedOperator V fun _ => π n)
    ⟨fun n => isProj_lim _ (.const _) fun _ => o.proj n, fun _ _ n => by simp only [← mul, o.mul n, limitBoundedOperator_zero]⟩ (on ou) (on <| oπ ·) hb
    (fun n => (p.map ((V.diag one_pos).comp c)).on_step x (fun a => ((V.diag one_pos).comp c).on (mark a)) (t n)) pθ
  have z := (Crossing.Fibres.dist_redMod_le pθ _ _).trans <| (p.map ((V.diag one_pos).comp c)).dist_mix_of_le (x := x)
    (I := fun n => (p.map ((V.diag one_pos).comp c)).step x (t n)) (fun _ => Theta.Pattern.off_step _ _ _) (fun n => Theta.Pattern.step_mono _ _ (mem n).2)
    fun n => Theta.Pattern.step_mono _ _ (mem n).1
  simp only [← mul, range_lim_const, ran] at y
  rw [Bop.len, tendsto_nhds_unique (tendsto_len_limitBoundedOperator V θ (.const u)) tendsto_const_nhds, ← Bop.len] at y
  simp only [Partition.mix, Lin.Sub.pow_unit, Theta.Pattern.slots_map, SitedFieldEmbedding.comp_apply] at z
  exact ((dist_triangle ..).trans (add_le_add y z)).trans_eq (add_assoc ..)

theorem valueAt_row {J : Type} [Fintype J] (a : Matrix Unit J X.B) (i y) : valueAt P.annulus a i y = toMap (.of fun (_ : Unit) j => (P.res i).res (a () j) y) := rfl

theorem res_sum {α : Type} {K' : Lin} [Tensor K'] [ValuedField K'] {Y : Fibre (m + 1) K'} (ρ : X.Restriction Y) (a : α → X.B) (s : Finset α) :
    ∀ᶠ y in Y.large, ρ.res (∑ n ∈ s, a n) y = ∑ n ∈ s, ρ.res (a n) y := by
  induction s using Finset.cons_induction with
  | empty => exact (ρ.res_add 0 0).mono (by simp)
  | cons n s _ k => filter_upwards [k, ρ.res_add (a n) (∑ n ∈ s, a n)] with y k e; simp only [Finset.sum_cons, e, Pi.add_apply, k]

variable (B r 𝒮 ι c) in
structure Generic.Around : Prop where
  dense : c.IsDense 𝒮 ι
  continuous : Continuous ι
  rational (γ) : ∃ δ, toH δ = ι (L.toG γ) ∧ (mat δ).1 = L.toSL γ
  generic (i) : (B i).IsGeneric (r i)
  stocks : Stocks S.back X
  surrounds (i) : Surrounds X.A (r i) (univ : Set (Pt (m + 1)))
  good (i) : ∀ᶠ x in (B i).fibre.gauss.mean.ae, c.Good 𝒮 ι (B i).V x
  tiny (i) (s : Rim) (A : Leaf.Annulus) : s.centre = (r i).centre → (r i).depth < s.depth → Typical.closedDisc s ⊆ A.set 0 → c.GoodOver L 𝒮 ι s

namespace Generic.Around
variable (h : c.Around B r 𝒮 ι) (reg : (p.map c.far).Regular c.family d b)
include h reg

theorem exists_step (t0 : 0 < t) (cts : ContinuousAt (fun t => rk ((p.map c.far).step c.family t)) t) {E : Set Site} (cE : E.Countable)
    (off : ∀ a, On (X.sites ∪ E)ᶜ (p.mark a)) (e : 0 < ε) : ∀ᶠ w in atTop, ∀ᶠ θ : ℕ in atTop, ∃ a : Matrix Unit (Fin 2 × Fin 2) X.B,
      (∀ u v, a u v ∈ P.annulus.sec (.std _ fun _ => w) ∧ ∀ i, ∀ᶠ y in (B i).fibre.large, ((P.res i).res (a u v) y).On Eᶜ) ∧
        ∀ i, ((B i).fibre.gauss.mean fun y => dist (cols θ (valueAt P.annulus a i y)) (redMod θ (c.step 𝒮 ι (B i).V t p y))) ≤ ε := by
  have e' : 0 < ε / 18 := by positivity
  obtain ⟨tiny, ρ, hρ, H⟩ := (Marked.uniform K 𝒮 ι c.adele c.matrix h.rational c.ratio.exp_pos).exists_deep (J := Fin 2) P h.generic h.stocks h.surrounds e'
  choose β pβ step using fun n => h.dense.exists_step L h.continuous reg reg.pos t0 cts (hρ n).2.2.1.1
  obtain ⟨β₀, pos, le⟩ := (eventually_all.2 (ge_mem_nhds <| pβ ·)).exists_gt
  obtain ⟨N, pN, H⟩ := H β₀ pos
  choose Q mem κ pκ v α dj sp fills rank shuts pins using fun n => step n β₀ ⟨pos, le n⟩ _ (X.countable.union cE) off _ (pN n)
  have _ (i) : Unbounded ((B i).𝒰 : Filter (B i).I) := ⟨_, (B i).levels.tendsto_quality⟩
  obtain ⟨w, -, H⟩ := H cE (V := fun i => c.step 𝒮 ι (B i).V t p) fun n => ⟨mem n, fills n, pκ n, dj n,
    shuts n _ (h.tiny n _ _ (hρ n).1 (hρ n).2.1 fun y i => (hρ n).2.2.2.choose_spec y ((hρ n).1 ▸ i)), sp n,
    (Weight.mono_ae _ ((h.good n).mono fun _ g => g.rk_step_le reg reg.pos t0 cts) (.of_mem fun _ => ⟨rk_nonneg _, rk_le_one _⟩)).trans
      (by simp; linarith [rank n, (hρ n).2.2.1.2]), fun i j => pins n (B i).levels (B i).V (h.good i) j _ (hρ n).2.2.1.2⟩
  refine (eventually_ge_atTop w).mono fun _ l => H.mono fun θ ⟨a, x, y⟩ => ⟨a, fun u v => ⟨X.ring.sec_mono (Crossing.Fibres.std_le_std l)
    (Region.mem_sec (std_mem _) (x u v)), fun i => ?_⟩, fun i => (y i).trans (by simp; linarith)⟩
  obtain ⟨f, o, e⟩ := (P.bounds i).germs (x u v)
  exact (Germ.coe_eq.1 e).mono fun y e => e ▸ (o.2 y).mono (by simp)

theorem exists_deep (off : p.In (On (L.sites ∪ X.sites)ᶜ)) {V : ∀ i, (B i).fibre.Pt → (B i).V.K.Sub Unit} (e : 0 < ε)
    (eq : ∀ i, ∀ᶠ y in (B i).fibre.gauss.mean.ae, V i y = (p.map (((B i).V.diag one_pos).comp c.const)).value (c.value 𝒮 ι (B i).V y)) :
    ∃ (w : _) (a : ℕ → Matrix Unit (Fin 2 × Fin 2) X.B), Crossing.Fibres.Deep P.annulus V w ε a := by
  obtain ⟨N, N0, small⟩ := ((eventually_gt_atTop 0).and ((tendsto_const_div_atTop_nhds_zero_nat (4 : ℝ)).eventually_le_const (show 0 < ε / 3 by positivity))).exists
  have := NeZero.of_pos N0; have s0 := p.slack_pos
  choose t cts lo hi using fun n : Fin N => ((Monotone.countable_not_continuousAt (f := fun t => rk ((p.map c.far).step c.family t))
    fun _ _ l => rk_mono (Theta.Pattern.step_mono _ _ l)).dense_compl ℝ).exists_between
    (show p.slack * (n / N) < p.slack * ((n + 2) / N) by gcongr; simp)
  obtain ⟨R, T, cR, -, dj, mark, label⟩ := p.apart
  have cF := (L.countable.union X.countable).union cR
  obtain ⟨u, π, ou, bij, orth, hπ⟩ := exists_integral_partition ((p.map c.const).slots N) cF fun n => by
    rw [compl_union]; exact c.const.on (On.inter (off.label _) (On.mono (label _) dj.subset_compl_left))
  obtain ⟨u, ou, du, rank, ran⟩ : ∃ u : Bop K, u.On (L.sites ∪ X.sites ∪ R)ᶜ ∧ Deep 0 u ∧ u.rank = 1 ∧ ∀ n, (u * π n).val.range = c.const (p.slots N n) := by
    obtain ⟨s, d⟩ := u.exists_deep
    have k (a : Bop K) : (a * (Bop.power K (-s)).1).val.range = a.val.range := by rw [← Bop.span_lattice, Limit.lattice_mul_power, span_twist, Bop.span_lattice]
    have top : u.val.range = ⊤ := top_unique fun x _ => Lin.Map.mem_image.2 ((bij.2 x).imp (by simp))
    refine ⟨u * (Bop.power K (-s)).1, ou.mul (Bop.on_power ..), d.mul (.power _), by rw [Bop.rank, k, top]; simp, fun n => ?_⟩
    rw [((Bop.on_power ∅ _).central _).right_comm, k, Bop.range_mul]; exact (hπ n).2.2
  have orth : Bop.Orth π := ⟨fun n => ⟨by simpa using (hπ n).2.1, orth.idem n⟩, orth.ortho⟩
  obtain ⟨E, cE, sE, ou', oπ⟩ : ∃ E : Set Site, E.Countable ∧ Disjoint R E ∧ u.On E ∧ ∀ n, (π n).On E :=
    let ⟨E, c, x, y⟩ := Discs.exists_many ((Discs.many_on u).and (eventually_all.2 (Discs.many_on <| π ·)))
    ⟨_, c.mono inter_subset_left, disjoint_left.2 fun _ i (k : _ ∈ E ∩ (L.sites ∪ X.sites ∪ R)ᶜ) => k.2 (.inr i), x.inter ou, fun n => (y n).inter (hπ n).1⟩
  obtain ⟨w, H⟩ := (eventually_all.2 fun n => h.exists_step P reg ((lo n).trans_le' (by positivity)) (not_not.1 (cts n)) cE
    (fun a => On.mono (On.inter (off.mark a) (mark a)) fun _ i => not_or_intro (i.1 <| .inr ·) (disjoint_left.1 sE i.2)) (show 0 < ε / 3 / N by positivity)).exists
  obtain ⟨a, H⟩ := ((eventually_all.2 H).mono fun _ => Classical.skolem.1).choice
  have of (n) : (u * π n).On (L.sites ∪ X.sites)ᶜ := (ou.mul (hπ n).1).mono (compl_subset_compl.2 subset_union_left)
  let f (n) := X.incl (X.const (u * π n) (of n))
  refine ⟨w, fun θ => .of fun i j => ∑ n, f n * a θ n i j, ?_⟩
  filter_upwards [H, tendsto_natCast_atTop_atTop.eventually ((eventually_gt_atTop 0).and ((Bop.tendsto_len u).eventually_const_le (u := 1 - ε / 3) (by linarith)))]
    with θ H ⟨pθ, long⟩
  have sec (n) : f n ∈ X.ring.sec 0 := Region.mem_sec (c := countable_empty) (zero_mem _) <| Region.ge_point (fun _ => by simp) <|
    Region.const_mem (c := countable_empty) (of n) ((of n).mono (by simp)) (du.mul (θ := 0) (orth.proj n).deep)
  refine ⟨fun i j => sum_mem (t := .univ) (f := fun n => f n * a θ n i j) fun n _ => X.ring.sec_mono (zero_add _).le (X.ring.mul_mem (sec n) ((H n).1 i j).1), fun i => ?_⟩
  have := Fact.mk pθ
  refine (Weight.mono_ae _ (g := fun y => ∑ n, dist (cols θ (valueAt P.annulus (a θ n) i y)) (redMod θ (c.step 𝒮 ι (B i).V (t n) p y)) + 2 * (ε / 3)) ?_).trans ?_
  · filter_upwards [eq i, eventually_all.2 fun n => Crossing.Fibres.ae_valueAt (𝒜 := P.annulus) ((H n).1 · · |>.1) i, (B i).fibre.gauss.ae_le <| eventually_all.2 fun j =>
      (res_sum (P.res i) (fun n => f n * a θ n () j) .univ).and <| eventually_all.2 fun n => (((H n).1 () j).2 i).and <|
        ((P.res i).res_mul (f n) (a θ n () j)).and (P.res_const (u * π n) (of n) i)] with y eq int res
    have x := dist_value (B i).V (c := c.const) (p := p) (c.value 𝒮 ι (B i).V y) cE du orth ou' oπ ran (fun a => On.mono (mark a) sE.subset_compl_right)
      (fun n => ⟨(lo n).le, (hi n).le⟩) (b := fun n j => (P.res i).res (a θ n () j) y) (fun n j => ⟨Bop.deep_iff.2 (Finset.sup_le_iff.1
        ((act_row fun j => (P.res i).res (a θ n () j) y).ge.trans (int n)) j (Finset.mem_univ j)), ((res j).2 n).1⟩) pθ
    have row (j) : (P.res i).res (∑ n, f n * a θ n () j) y = ∑ n, limitBoundedOperator (B i).V (fun _ => u * π n) * (P.res i).res (a θ n () j) y := by
      rw [(res j).1]; refine Finset.sum_congr rfl fun n _ => ?_; rw [((res j).2 n).2.1, Pi.mul_apply, ((res j).2 n).2.2]
    simp only [valueAt_row, Matrix.of_apply, row, eq]; exact x.trans (add_le_add le_rfl (by linarith))
  rw [Weight.map_add, Weight.map_sum]; grw [Finset.sum_le_sum fun n _ => (H n).2 i]
  simp [mul_div_cancel₀, N0.ne']; linarith

end Generic.Around
end SteinbergForms.Filling.Chow
