import Gln.GaussianModel.SteinbergForms.FilledFibre.Stokes.Defs
import Gln.GaussianModel.SteinbergForms.FilledFibre.FibreMap.GeneratorWeights
import Gln.GaussianModel.SteinbergForms.Crossing.Stokes.GridMonomials
import Gln.GaussianModel.SteinbergForms.HodgeMetric.FiniteDegreeVote.GenericPointFamily
import Gln.GaussianModel.SteinbergForms.FilledFibre.Ultralimit.Values
import Gln.GaussianModel.RankTwo.Foundations.LatticeBases.Reduction
import Gln.GaussianModel.RankTwo.Points.RandomPoints.Means

noncomputable section
namespace SteinbergForms.Crossing.Fibres
open GaussianFoundations Maass RankTwoForms ValuedField Filter Topology Lin.Sub SteinbergRankThree SteinbergRankThree.Bop SteinbergForms.Filling Divisor
variable [SteinbergRankThree.Datum] {n : ℕ} [n.AtLeastTwo] {ι κ μ : Type} [Fintype ι] [Fintype κ] [Fintype μ] {θ η w w' : ℝ}

section
variable {K : Lin} [Tensor K] [ValuedField K] {Y : Fibre n K} {f : K.Map κ ι} {g : K.Map μ ι}

def cols (θ : ℝ) (f : K.Map κ ι) : (K.Red θ).Sub ι := fibMod θ (f.act (ball 0))

theorem cols_copair (h : f.act (ball 0) ≤ ball 0) : cols θ (f.copair g) = cols θ f ⊔ cols θ g := by
  rw [cols, cols, cols, ← fibMod_sup h]; congr 1; ext x
  rw [← ball_prod, mem_act, (Equiv.sumArrowEquivProdArrow ..).exists_congr_left]
  simp [-ball_prod, Lin.Sub.mem_sup, mem_act, Equiv.sumArrowEquivProdArrow, and_assoc, Lin.Map.copair]

theorem dist_cols_comp {ν : Type} [Fintype ν] {m : K.Map ι ν} (p : 0 < θ) (a : f.act (ball 0) ≤ ball 0) (b : g.act (ball 0) ≤ ball 0) (c : m.act (ball 0) ≤ ball 0) :
    dist (cols θ (m.comp f)) (cols θ (m.comp g)) ≤ dist (cols θ f) (cols θ g) := by
  have k {M N : K.Mod ι} (a : M ≤ ball 0) : exc (fibMod θ (m.act M)) (fibMod θ (m.act N)) ≤ exc (fibMod θ M) (fibMod θ N) := by
    have l := (act_mono m a).trans c
    rw [excess_fibMod _ _ p, excess_fibMod _ _ p, inf_eq_left.2 a, inf_eq_left.2 l, len_act_eq _ _ _ (by within)]
    gcongr ?_ / _
    refine len_mono_right _ (Lin.Map.image_le_iff.1 ((Lin.Map.image_sup ..).trans_le (sup_le_sup_left ?_ _)))
    change m.act _ ≤ _
    simpa [← act_twist] using show twist θ (m.act (ball 0)) ≤ twist θ (ball 0) by gcongr
  simp only [dist_eq_excess_add_excess, cols, act_comp]; exact add_le_add (k a) (k b)

theorem dist_redMod_le (p : 0 < θ) (A B : K.Sub ι) : dist (redMod θ A) (redMod θ B) ≤ dist A B := by
  simp only [dist_eq_excess_add_excess, ← excMod_eq_excess _ _ p]; exact add_le_add (reducedExcess_le_excess _ _ p) (reducedExcess_le_excess _ _ p)

theorem eventually_cols {f : Y.Pt → K.Map κ ι} {D} {V : Y.Pt → K.Sub ι} (h : Y.IsMatrix D f) (int : ∀ᶠ y in Y.gauss.mean.ae, (f y).act (ball 0) ≤ ball 0)
    (near : (Y.gauss.mean fun y => dist (f y).range (V y)) < η) : ∀ᶠ θ in atTop, (Y.gauss.mean fun y => dist (cols θ (f y)) (redMod θ (V y))) ≤ η := by
  obtain ⟨r, b, ⟨_, m⟩, e⟩ := Map.exists_packed h
  filter_upwards [eventually_gt_atTop 0, ((((Y.gauss.tendsto_length m 0).const_sub (Y.gauss.rank b)).const_mul r).add_const _).eventually_le_const
    (lt_of_eq_of_lt (by rw [sub_self, mul_zero, zero_add]) near)] with θ p l
  refine le_trans ?_ l
  rw [Frames.List.length, Frames.List.rank, ← Weight.div_const, ← Weight.map_sub, ← Weight.const_mul, ← Weight.map_add]
  refine Weight.mono_ae _ (int.mono fun y i => (dist_triangle _ (redMod θ (f y).range) _).trans (add_le_add ?_ (dist_redMod_le p ..)))
  have z := ((e y).2 0).symm.trans (len_of_le i)
  rw [dist_of_le (by rw [← fibMod_sub]; exact (fibMod θ).mono (by simpa using le_sub_span ((f y).act (ball 0)))), Spec.rk_eq, cols, rk_fibMod _ p, rkMod_of_le i,
    (e y).1, (e y).2, Limit.lenIn_of_le p.le]
  linear_combination (-1 / θ) * z

theorem pi_eq_sup (X : κ → K.Sub Unit) : .pi X = Finset.univ.sup fun j => (X j).map (.extend (j, ·)) := by
  classical
  have e (j : κ) (x : Unit → K.M) (p) : Function.extend (j, ·) x 0 p = if j = p.1 then x () else 0 := by simp [Function.extend, Prod.ext_iff]; rfl
  refine le_antisymm (fun x m => ?_) (Finset.sup_le fun j _ => Lin.Sub.map_le_iff.2 fun x m => ?_)
  · rw [show x = ∑ j, (Mat.extend (j, ·)).app fun u => x (j, u) by ext; simp [e]]
    exact sum_mem fun j k => Finset.le_sup (f := fun j => (X j).map (.extend (j, ·))) k (Lin.Sub.mem_map.2 ⟨_, Lin.Sub.mem_pi.1 m j, rfl⟩)
  refine Lin.Sub.mem_comap.2 (Lin.Sub.mem_pi.2 fun k => ?_)
  obtain rfl | n := eq_or_ne j k
  exacts [by simpa [e], by simpa [e, n, Pi.zero_def] using zero_mem (X k)]

theorem toMap_fromCols (a : Matrix ι κ (Bop K)) (b : Matrix ι μ (Bop K)) : toMap (a.fromCols b) = (toMap a).copair (toMap b) := by
  ext; simp [toMap_apply, Lin.Map.copair]

def Spans (V : Y.Pt → K.Sub ι) (w η : ℝ) : Prop := ∃ (κ : Type) (_ : Fintype κ) (c : Matrix ι κ (Y.Pt → Bop K)),
  (∀ u v, Y.Integral (std n fun _ => w) (c u v) ∧ Off Y.sites (c u v)) ∧ (Y.gauss.mean fun y => dist (toMap (c.map (· y))).range (V y)) < η

theorem ae_integral {a : Matrix ι κ (Y.Pt → Bop K)} (h : ∀ u v, Y.Integral (std n fun _ => w) (a u v)) :
    ∀ᶠ y in Y.gauss.mean.ae, (toMap (a.map (· y))).act (ball 0) ≤ ball 0 := by
  filter_upwards [Y.gauss.full_le (eventually_all.2 fun u => eventually_all.2 fun v => (h u v).le), Y.gauss.height_eq (std n fun _ => w)] with y l e
  simp [Y.gauss_metric] at e
  exact act_toMap_le fun u v => by
    rw [e] at l; simpa [std_apply, ← Finsupp.smul_single_one _ w, -Finsupp.smul_single, Y.gauss_height] using l u v

end

variable {K : Fin 2 → Lin} [∀ i, Tensor (K i)] [∀ i, ValuedField (K i)] {Y : ∀ i, Fibre n (K i)} (𝒜 : Annulus Y) {V V' : ∀ i, (Y i).Pt → (K i).Sub ι}

def valueAt (a : Matrix ι κ 𝒜.B) (i) (y : (Y i).Pt) : (K i).Map κ ι := toMap (a.map (𝒜.res i · y))

def Deep (V : ∀ i, (Y i).Pt → (K i).Sub ι) (w η : ℝ) (a : ℕ → Matrix ι κ 𝒜.B) : Prop := ∀ᶠ θ : ℕ in atTop, (∀ u v, a θ u v ∈ 𝒜.sec (std n fun _ => w)) ∧
  ∀ i, ((Y i).gauss.mean fun y => dist (cols θ (valueAt 𝒜 (a θ) i y)) (redMod θ (V i y))) ≤ η

variable (V) in
def Shares : Prop := ∃ (κ : Type) (_ : Fintype κ), ∀ η > 0, ∃ w, (∀ i, Spans (V i) w η) ∧ ∃ a : ℕ → Matrix ι κ 𝒜.B, Deep 𝒜 V w η a

variable {𝒜}

theorem std_le_std (l : w ≤ w') : std n (fun _ => w) ≤ std n fun _ => w' := sub_nonneg.1 (map_sub (std n) .. ▸ std_nonneg fun _ => sub_nonneg.2 l)

theorem integral_mono {K : Lin} [Tensor K] [ValuedField K] {Y : Fibre n K} {a} (h : Y.Integral (std n fun _ => w) a) (l : w ≤ w') : Y.Integral (std n fun _ => w') a := by
  refine ⟨Y.forms_mono (std_le_std l) h.mem, (h.le.and Y.ord_coord).mono fun y ⟨a, b⟩ => a.trans (Real.rpow_le_rpow_of_exponent_le one_lt.le ?_)⟩
  simp [std_apply, Forms.weight]
  gcongr <;> exact (b _).2 ⟨_, rfl⟩

theorem Spans.mono {K : Lin} [Tensor K] [ValuedField K] {Y : Fibre n K} {V : Y.Pt → K.Sub ι} {ε} (h : Spans V w η) (l : w ≤ w') (k : η ≤ ε) : Spans V w' ε :=
  let ⟨_, _, c, m, d⟩ := h; ⟨_, _, c, fun u v => ⟨integral_mono (m u v).1 l, (m u v).2⟩, d.trans_le k⟩

theorem Deep.mono {a : ℕ → Matrix ι κ 𝒜.B} {ε} (h : Deep 𝒜 V w η a) (l : w ≤ w') (k : η ≤ ε) : Deep 𝒜 V w' ε a :=
  Eventually.mono h fun _ => .imp (fun m u v => 𝒜.sec_mono (std_le_std l) (m u v)) (· · |>.trans k)

theorem tight {K : Lin} [Tensor K] [ValuedField K] {Y : Fibre n K} {V : Y.Pt → K.Sub ι} {c : Matrix ι κ _}
    (m : ∀ u v, Y.Integral (std n fun _ => w) (c u v) ∧ Off Y.sites (c u v)) (near : (Y.gauss.mean fun y => dist (toMap (c.map (· y))).range (V y)) < η) :
    ∀ᶠ θ : ℕ in atTop, (Y.gauss.mean fun y => dist (cols θ (toMap (c.map (· y)))) (redMod θ (V y))) ≤ η :=
  tendsto_natCast_atTop_atTop.eventually (eventually_cols ⟨c, (m · · |>.1.mem), fun _ => rfl⟩ (ae_integral (m · · |>.1)) near)

theorem ae_valueAt {a : Matrix ι κ 𝒜.B} (h : ∀ u v, a u v ∈ 𝒜.sec (std n fun _ => w)) (i) : ∀ᶠ y in (Y i).gauss.mean.ae, (valueAt 𝒜 a i y).act (ball 0) ≤ ball 0 :=
  ae_integral (a := a.map (𝒜.res i)) fun u v => 𝒜.res_mem i (primitive_standard _) (h u v)

theorem valueAt_mul (a : Matrix μ ι 𝒜.B) (b : Matrix ι κ 𝒜.B) (i) : ∀ᶠ y in (Y i).large, valueAt 𝒜 (a * b) i y = (valueAt 𝒜 a i y).comp (valueAt 𝒜 b i y) := by
  let ρ : 𝒜.B →+ Germ (Y i).large (Bop (K i)) := .mk' (𝒜.res i ·) fun a b => Germ.coe_eq.2 (𝒜.res_add i a b)
  have k (u v) : 𝒜.res i ((a * b) u v) =ᶠ[(Y i).large] ∑ j, 𝒜.res i (a u j) * 𝒜.res i (b j v) := Germ.coe_eq.1
    ((map_sum ρ ..).trans ((Finset.sum_congr rfl fun _ _ => Germ.coe_eq.2 (𝒜.res_mul ..)).trans (map_sum (Germ.coeAddHom (M := Bop (K i)) (Y i).large) _ _).symm))
  filter_upwards [eventually_all.2 fun u => eventually_all.2 (k u)] with y e
  rw [valueAt, valueAt, valueAt, ← toMap_mul]; congr 1; ext1 u v
  exact (e u v).trans (Finset.sum_apply ..)

namespace Shares

theorem of_spans (s : ∀ i, ∀ η > 0, ∃ w, Spans (V i) w η) (d : ∀ η > 0, ∃ (w : _) (a : ℕ → Matrix ι κ 𝒜.B), Deep 𝒜 V w η a) : Shares 𝒜 V := ⟨κ, ‹_›, fun η p => by
  obtain ⟨w, a, d⟩ := d η p
  exact ((eventually_all.2 fun i => (s i η p).elim fun w h => (eventually_ge_atTop w).mono fun _ l => h.mono l le_rfl).and
    ((eventually_ge_atTop w).mono fun _ l => ⟨a, d.mono l le_rfl⟩)).exists⟩

theorem bot : Shares 𝒜 fun _ _ => (⊥ : Lin.Sub _ ι) := ⟨Empty, inferInstance, fun η p => by
  have z {K : Lin} [Tensor K] [ValuedField K] (a : Matrix ι Empty (Bop K)) : toMap a = 0 := by ext; simp [toMap_apply]
  exact ⟨0, fun i => ⟨Empty, inferInstance, 0, by simp, by simpa [z]⟩, 0, .of_forall fun θ => ⟨by simp, by simp [valueAt, z, cols, Lin.Map.act, p.le]⟩⟩⟩

theorem sup (h : Shares 𝒜 V) (h' : Shares 𝒜 V') : Shares 𝒜 fun i y => V i y ⊔ V' i y := by
  obtain ⟨⟨κ, _, h⟩, κ', _, h'⟩ := And.intro h h'
  refine ⟨κ ⊕ κ', inferInstance, fun η p => ?_⟩
  obtain ⟨ε, p, lt⟩ := exists_pos_mul_lt p 6
  obtain ⟨⟨w, s, a, d⟩, w', s', a', d'⟩ := And.intro (h ε p) (h' ε p)
  choose _ _ c m near using fun i => (s i).mono (le_max_left w w') le_rfl
  choose _ _ c' m' near' using fun i => (s' i).mono (le_max_right w w') le_rfl
  have mem (i u) : ∀ v, (Y i).Integral (std n fun _ => max w w') ((c i).fromCols (c' i) u v) ∧ Off (Y i).sites ((c i).fromCols (c' i) u v) := Sum.rec (m i u) (m' i u)
  have close (i) : ((Y i).gauss.mean fun y => dist (toMap (((c i).fromCols (c' i)).map (· y))).range (V i y ⊔ V' i y)) < ε + ε := by
    refine lt_of_le_of_lt ?_ (add_lt_add (near i) (near' i))
    rw [← Weight.map_add]; exact Weight.mono _ fun y => by rw [Matrix.fromCols_map, toMap_fromCols, HodgeMetricFramesVote.range_copair]; exact dist_sup_sup ..
  refine ⟨_, fun i => ⟨_, _, _, mem i, (close i).trans (by linarith)⟩, fun θ => (a θ).fromCols (a' θ), ?_⟩
  filter_upwards [d.mono (le_max_left w w') le_rfl, d'.mono (le_max_right w w') le_rfl,
    eventually_all.2 fun i => (tight (m i) (near i)).and ((tight (m' i) (near' i)).and (tight (mem i) (close i)))] with θ ⟨x, l⟩ ⟨x', l'⟩ t
  refine ⟨fun u => Sum.rec (x u) (x' u), fun i => le_trans ?_
    ((add_le_add (add_le_add (add_le_add (l i) (t i).1) (add_le_add (l' i) (t i).2.1)) (t i).2.2).trans (by linarith))⟩
  simp only [← Weight.map_add]
  refine Weight.mono_ae _ (((ae_valueAt x i).and (ae_integral (m i · · |>.1))).mono fun y ⟨u, v⟩ => (dist_triangle ..).trans (add_le_add ?_ le_rfl))
  unfold valueAt at u ⊢
  simp only [Matrix.fromCols_map, toMap_fromCols, cols_copair u, cols_copair v]
  exact (dist_sup_sup ..).trans (add_le_add (dist_triangle_right ..) (dist_triangle_right ..))

theorem finsetSup {J : Type} (s : Finset J) {V : J → ∀ i, (Y i).Pt → (K i).Sub ι} (h : ∀ j, Shares 𝒜 (V j)) : Shares 𝒜 fun i y => s.sup (V · i y) := by
  induction s using Finset.cons_induction with
  | empty => exact bot
  | cons j s _ ih => simpa only [Finset.sup_cons] using (h j).sup ih

theorem _root_.SteinbergForms.Crossing.Fibres.Deep.image {a : ℕ → Matrix ι κ 𝒜.B} {ε} (d : Deep 𝒜 V w ε a) (s : ∀ i, Spans (V i) w ε) {b : Matrix μ ι 𝒜.B} (int : ∀ u v, b u v ∈ 𝒜.sec 0) :
    (∀ i, Spans (fun y => (valueAt 𝒜 b i y).image (V i y)) w ε) ∧ Deep 𝒜 (fun i y => (valueAt 𝒜 b i y).image (V i y)) w (3 * ε) (b * a ·) := by
  choose _ _ c m near using s
  have mem (i u v) : (Y i).Integral (std n fun _ => w) ((b.map (𝒜.res i) * c i) u v) ∧ Off (Y i).sites ((b.map (𝒜.res i) * c i) u v) :=
    Finset.sum_induction _ (fun a => (Y i).Integral _ a ∧ Off _ a) (fun _ _ a b => ⟨a.1.add b.1, a.2.add b.2⟩) ⟨.zero, fun _ => by simp⟩ fun j _ =>
      ⟨(𝒜.res_mem i (by simp [Divisor.Primitive]) (int u j)).mul (m i j v).1 (zero_add _), Off.mul (𝒜.off_res i _) (m i j v).2⟩
  have e (i y) : toMap ((b.map (𝒜.res i) * c i).map (· y)) = (valueAt 𝒜 b i y).comp (toMap ((c i).map (· y))) :=
    (congrArg toMap (Matrix.map_mul (f := Pi.evalRingHom _ y))).trans (toMap_mul ..)
  have close (i) : ((Y i).gauss.mean fun y => dist (toMap ((b.map (𝒜.res i) * c i).map (· y))).range ((valueAt 𝒜 b i y).image (V i y))) < ε :=
    (Weight.mono _ fun y => by rw [e, Lin.Map.range, Lin.Map.image_comp]; exact Lin.Map.dist_image_le ..).trans_lt (near i)
  refine ⟨fun i => ⟨_, _, _, mem i, close i⟩, ?_⟩
  filter_upwards [d, eventually_gt_atTop 0, eventually_all.2 fun i => (tight (m i) (near i)).and (tight (mem i) (close i))] with θ ⟨x, l⟩ q t
  refine ⟨fun u v => sum_mem fun j _ => by simpa using 𝒜.mul_mem (int u j) (x j v),
    fun i => le_trans ?_ ((add_le_add (add_le_add (l i) (t i).1) (t i).2).trans (by linarith))⟩
  simp only [← Weight.map_add]
  refine Weight.mono_ae _ ?_
  filter_upwards [ae_valueAt x i, ae_integral (m i · · |>.1), ae_valueAt (w := 0) (a := b) (by simpa [← Pi.zero_def]) i, (Y i).gauss.full_le (valueAt_mul b (a θ) i)] with y u v k eq
  refine (dist_triangle ..).trans (add_le_add ?_ le_rfl)
  rw [eq, e]; exact (dist_cols_comp (Nat.cast_pos.2 q) u v k).trans (dist_triangle_right ..)

theorem image (h : Shares 𝒜 V) {b : Matrix μ ι 𝒜.B} (int : ∀ u v, b u v ∈ 𝒜.sec 0) : Shares 𝒜 fun i y => (valueAt 𝒜 b i y).image (V i y) :=
  h.imp fun _ => .imp fun _ h η p => let ⟨w, s, _, d⟩ := h (η / 3) (by positivity)
    ⟨w, fun i => ((d.image s int).1 i).mono le_rfl (by linarith), _, (d.image s int).2.mono le_rfl (by linarith)⟩

theorem congr (h : Shares 𝒜 V) (e : ∀ i, V i =ᶠ[(Y i).gauss.mean.ae] V' i) : Shares 𝒜 V' := by
  have k (i) {L : Lin} [Ranked L] (B : _ → L.Sub ι) (f : _ → L.Sub ι) :
      ((Y i).gauss.mean fun y => dist (B y) (f (V' i y))) = (Y i).gauss.mean fun y => dist (B y) (f (V i y)) := Weight.congr_ae _ ((e i).mono fun _ e => by rw [e])
  exact h.imp fun _ => .imp fun _ h η p => let ⟨w, s, a, d⟩ := h η p
    ⟨w, fun i => let ⟨_, _, c, m, l⟩ := s i; ⟨_, _, c, m, (k i _ id).trans_lt l⟩, a,
      Eventually.mono d fun θ => .imp_right fun l i => (k i _ (redMod θ ·)).trans_le (l i)⟩

theorem map (h : Shares 𝒜 V) (e : ι → μ) (inj : e.Injective) : Shares 𝒜 fun i y => (V i y).map (.extend e) := by
  classical
  refine (h.image (b := .of fun u v => if e v = u then 1 else 0) fun u v => ite_mem.2 ⟨fun _ => 𝒜.one_mem, fun _ => zero_mem _⟩).congr fun i => (Y i).gauss.full_le ?_
  filter_upwards [𝒜.res_one i, 𝒜.res_add i 0 0] with y a b
  simp at b
  rw [← Lin.Map.image_ofMat]; congr 1; ext x u
  simp [valueAt, toMap_apply, apply_ite (𝒜.res i · y), a, b, apply_ite Bop.val, DFunLike.ite_apply, ite_apply]
  by_cases k : ∃ v, e v = u
  · obtain ⟨v, rfl⟩ := k; simp [inj.eq_iff, inj.extend_apply]
  · simp [Function.extend_apply' _ _ _ k, not_exists.1 k]

protected theorem pi {X : κ → ∀ i, (Y i).Pt → (K i).Sub Unit} (h : ∀ j, Shares 𝒜 (X j)) : Shares 𝒜 fun i y => .pi (X · i y) := by
  simpa only [← pi_eq_sup] using finsetSup .univ fun j => (h j).map (j, ·) (Prod.mk_right_injective j)

theorem top : Shares 𝒜 fun _ _ => (⊤ : Lin.Sub _ Unit) := ⟨Unit, inferInstance, fun η p => by
  have m (i) (_ _ : Unit) : (Y i).Integral (std n fun _ => 0) (𝒜.res i 1) ∧ Off (Y i).sites (𝒜.res i 1) :=
    ⟨𝒜.res_mem i (primitive_standard _) (by simpa [← Pi.zero_def] using 𝒜.one_mem), 𝒜.off_res i 1⟩
  have near (i) : ((Y i).gauss.mean fun y => dist (valueAt 𝒜 (.of fun _ _ : Unit => 1) i y).range ⊤) < η :=
    (Weight.congr_ae _ (g := fun _ => 0) (((𝒜.res_one i).filter_mono (Y i).gauss.full_le).mono fun y e => dist_eq_zero.2
      (top_unique fun x _ => Lin.Map.mem_image.2 ⟨x, Lin.Sub.mem_top, by ext; simp [valueAt, toMap_apply, e]⟩))).trans_lt (by simpa)
  exact ⟨0, fun i => ⟨Unit, _, _, m i, near i⟩, fun _ => .of fun _ _ => 1,
    (eventually_all.2 fun i => tight (m i) (near i)).mono fun _ => .intro fun _ _ => by simpa [← Pi.zero_def] using 𝒜.one_mem⟩⟩

end Shares
end SteinbergForms.Crossing.Fibres
