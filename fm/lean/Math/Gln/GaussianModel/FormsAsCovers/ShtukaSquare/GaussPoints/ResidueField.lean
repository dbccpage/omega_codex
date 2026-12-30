import Gln.GaussianModel.FormsAsCovers.ShtukaSquare.GaussPoints.Schwarz
import Gln.GaussianModel.AllRanks.MirrorAutomorphism.CountPreservation

noncomputable section
namespace FormsAsCovers.Blur.Gauss
open Grand GaussianFoundations.Galois Maass Filter Topology
open GaussianFoundations hiding Spot
open GaussianFoundations.Motives (Qbar)
open Maass.Reduction.ValuationRanks.Valuations (ord)

variable {τ : Scale} {L : Lin} [World L] {W : AllFields τ L} {p : Nat.Primes} {θ : ℝ}

variable (W p) in
structure Spot where
  level : ℕ
  ε : Root p
  v : L.Place
  lies : 0 < ord (W.splitting.div p) v

namespace Spot
variable (s : Spot W p) {ι : Type} [Finite ι]

def unit : ℝ := (p : ℕ) ^ s.level * s.ε.depth
theorem unit_pos : 0 < s.unit := mul_pos (pow_pos (mod_cast p.2.pos) _) s.ε.depth_pos

def depth (θ : Far.Pos) : Depth W p := ⟨s.v, θ * s.unit, s.lies, mul_pos θ.2 s.unit_pos⟩

def count (θ : Far.Pos) (X Y : L.Sub ι) : ℝ := rk ((s.depth θ).red X ⊓ (s.depth θ).red Y)

theorem excess_eq_excess_reduction (θ : Far.Pos) (X Y : L.Sub ι) : (RankTwoForms.testAt (W.splitting.div p) s.v).exc (θ * s.unit) X Y = exc ((s.depth θ).red X) ((s.depth θ).red Y) :=
  RankTwoForms.testAt_excess_eq_excess_redAt (W.splitting.div_nonneg p) s.lies (s.depth θ).pos X Y

theorem count_eq (θ : Far.Pos) (X Y : L.Sub ι) : s.count θ X Y = Residue.countAt (W.splitting.div p) (θ * s.unit) X Y s.v := by
  have := s.excess_eq_excess_reduction θ X Y
  rw [GaussianFoundations.excess_eq_rank_sub_rank_inf₂, Spec.rk_eq, RankTwoForms.Tests.exc] at this
  rw [count, Residue.countAt]; linarith

end Spot

def Computes {k : Lin} [Tensor k] (l : Filter (Spot W p)) (x : Point (FieldUltrapower (hyperfilter ℕ) L) k) : Prop :=
  ∀ {ι : Type} [Finite ι] (X Y : ℕ → L.Sub ι) (θ), Tendsto (fun s => s.count θ (X s.level) (Y s.level)) l (𝓝 (rk (x (ulim _ X) ⊓ x (ulim _ Y))))

def IsValued (𝕜 : Residue W p) : Prop := ∃ l : Filter (Spot W p), l.NeBot ∧ Computes l 𝕜.point

section
open Grand.Residue Maass.Adic Lin.Sub MeasureTheory
open RankTwoForms (testAt ValuedLimit PlaceLaw placesOf lossAt)

set_option maxHeartbeats 400000 in
theorem exists_point_near [HasCopies L] (W : AllFields τ L) (p : Nat.Primes) {J : Type} [Fintype J] {ι : J → Type} [∀ j, Finite (ι j)] {a : J → ℝ}
    {X Y : ∀ j, ℕ → L.Sub (ι j)} {b b' : ℝ} (z : ∀ j, 0 ≤ a j) (pos : 0 < θ) (l : b < b')
    (h : ∀ᶠ m in atTop, ∑ j, a j * rk (red (θ • W.splitting.div p) (X j m) ⊓ red _ (Y j m)) ≤ b) :
    ∃ (k : Lin) (_ : Tensor k) (_ : Complete k) (_ : IsRich k) (x : Point (FieldUltrapower (hyperfilter ℕ) L) k), IsDeep W.rat (some (Theta.ratPrimes p).1) x ∧
      (∀ {ι : Type} [Finite ι] {X Y : ℕ → L.Sub ι}, (∀ θ > (0 : ℝ), Tendsto (fun m => exc (red (θ • W.splitting.div p) (X m)) (red _ (Y m))) atTop (𝓝 0)) →
        x (ulim _ X) ≤ x (ulim _ Y)) ∧ ∑ j, a j * rk (x (ulim _ (X j)) ⊓ x (ulim _ (Y j))) ≤ b' ∧ ∃ l : Filter (Spot W p), l.NeBot ∧ Computes l x := by
  set V := W.splitting.div p
  have o : PosDiv V := ⟨W.splitting.div_nonneg p, (W.splitting.divisorDegree_div p).symm ▸ one_pos⟩
  have law := PlaceLaw.of o
  have := law.isProbability
  have int (m j) := (integrable_countAt V θ (X j m) (Y j m) (placesOf V)).const_mul (a j)
  obtain ⟨I, 𝒰, v, reg, good, typ⟩ := exists_typical (l := hyperfilter ℕ) (g := fun m v => ∑ j, a j * countAt V θ (X j m) (Y j m) v) law.ae_ord_pos
    (fun _ _ => Finset.sum_nonneg fun j _ => mul_nonneg (z j) (countAt_nonneg ..)) (fun m => integrable_finsetSum _ fun j _ => int m j)
    ((h.filter_mono Nat.hyperfilter_le_atTop).mono fun m h => by simpa only [integral_finsetSum _ fun j _ => int m j, integral_const_mul, integral_countAt o pos]) l
  have A (j) : ValuedLimit (hyperfilter ℕ) (fun _ => L) fun m => testAt V (v j m) := Nonempty.some <| by
    simpa only [mul_one] using (RankTwoForms.ValuedLimits.of_places (hyperfilter ℕ) (fun _ => L) (V := fun _ => V)
      (fun _ => Reduction.ValuationRanks.Valuations.numbers p W.rat) (v j) (θ := fun _ => 1) (.of_forall fun m => ⟨reg j m, one_pos⟩)).nonempty
  let _ (j) := (A j).tensor
  let _ (j) := (A j).valued
  have lim {ι : Type} [Finite ι] (X : ℕ → L.Sub ι) : HasLim fun j => (A j).lim X := HasLim.point (X := fun _ => ulim _ X) fun j => (A j).point
  obtain ⟨x, q⟩ : ∃ x : Point (FieldUltrapower (hyperfilter ℕ) L) (FieldUltraproduct 𝒰 fun j => (A j).K), ∀ {ι : Type} [Finite ι] (X : ℕ → L.Sub ι),
    x (ulim _ X) = ulim 𝒰 fun j => (A j).lim X := ⟨.ulim 𝒰 fun j => (A j).point, fun _ => rfl⟩
  refine ⟨_, inferInstance, inferInstance, inferInstance, x, ⟨fun f X => ?_, fun {f C} h => ?_, fun {f} h => ?_⟩, fun {_ _ X Y} h => ?_, ?_, ?_⟩
  · refine Degrees.dense.induction (P := fun X : L.Sub _ => rk (X.map f) ≤ rk ((x (udiag _ L X)).map f))
      (fun X (b : Bdl X) => ?_) (isClosed_le (by fun_prop) (continuous_rk.comp ((continuous_map f).comp (x.continuous.comp (udiag _ L).continuous)))) X
    rw [← ulim_const_eq_ultrapowerDiagonal, q, ← ultralimit_map₂]
    refine le_rk_ultralimit ((typ (h := fun _ v => lossAt V v f X) (by simp) (fun _ => law.integrable_lossAt f X) (.of_forall fun _ => law.integral_lossAt_le f b)
      (law.ae_mul_loss_le f b)).mono fun j ⟨C, h⟩ => (A j).le_rk_map_iff.2 fun ε e => ?_)
    obtain ⟨t, p, l⟩ := ((eventually_gt_atTop 0).and ((tendsto_id.atTop_mul_const e).eventually_ge_atTop C)).exists
    exact ⟨t, p, h.mono fun m h => sub_le_iff_le_add'.1 (le_of_mul_le_mul_left (((h.2 t).trans h.1).trans l) p)⟩
  · have : 1 ≤ rk ((x (ultralimitMap _ f).graph).map .fst) := by
      rw [← ultralimit_graph, q, ← ultralimit_map₂]; exact le_rk_ultralimit (.of_forall fun j => rk_domain (A j) (reg j) h)
    have e := rk_map_fst_add (x (ultralimitMap _ f).graph)
    rw [Spec.rk_eq, Lin.Map.rk_graph, Nat.card_unique, Nat.cast_one] at e
    exact x.exists_map (rk_eq_zero.1 (le_antisymm (by linarith) (rk_nonneg _)))
  · have : rk ((x (ultralimitMap _ f).graph).map .snd) ≤ 0 := by
      rw [← ultralimit_graph, q, ← ultralimit_map₂]; exact rk_ultralimit_le (.of_forall fun j => rk_range (A j) (reg j) h)
    have z := map_le_iff.1 (rk_eq_zero.1 (this.antisymm (rk_nonneg _))).le
    exact x.eq_of_le (fun x m => Lin.Map.mem_graph.2 (.symm (by simpa using z m))) (by simp)
  · obtain ⟨n, far, small⟩ := Scale.factorial.exists_slow fun n =>
      ((h (n + 1) (by positivity)).mono_left Nat.hyperfilter_le_atTop).eventually_le_const (u := 1 / (n + 1 : ℝ)) (by positivity)
    have e (t m w) : (testAt V w).exc t (X m) (Y m) = rk (X m) - countAt V t (X m) (Y m) w := by simp only [countAt, RankTwoForms.Tests.exc]; ring
    rw [q, q]
    refine ultralimit_mono₄ ((typ (h := fun m w => (testAt V w).exc (n m + 1) (X m) (Y m) * (n m + 1)) (c := 1) (fun _ _ => mul_nonneg (by simp) (by positivity))
      (fun m => ?_) (small.mono fun m h => ?_) law.ae_ord_pos).mono fun j ⟨C, h⟩ => (A j).lim_le_iff.2 fun t _ => ?_)
    · simp only [e]; exact ((integrable_const _).sub (integrable_countAt ..)).mul_const _
    · simp only [e]
      rw [integral_mul_const, integral_sub (integrable_const _) (integrable_countAt ..), integral_countAt o (by positivity), ← le_div_iff₀ (by positivity)]
      simpa [excess_eq_rank_sub_rank_inf₂] using h
    replace far := (tendsto_natCast_atTop_atTop (R := ℝ) |>.comp far).atTop_add (tendsto_const_nhds (x := 1))
    refine squeeze_zero' (by simp) ?_ ((tendsto_const_nhds (x := C)).div_atTop far)
    filter_upwards [h, far.eventually_ge_atTop t] with m h l
    exact le_trans (sub_le_sub_right (RankTwoForms.monotone_testAt _ _ _ _ l) _) ((le_div_iff₀ (n m).cast_add_one_pos).2 h.1)
  · simp only [q, ← ultralimit_inf]
    refine le_of_tendsto' (tendsto_finsetSum _ fun j _ => (tendsto_rk_ultralimit ..).const_mul (a j)) fun i => ?_
    choose c le t using fun j => exists_tendsto_count (A i) pos (X j) (Y j)
    exact (Finset.sum_le_sum fun j _ => mul_le_mul_of_nonneg_left (le j) (z j)).trans (le_of_tendsto (tendsto_finsetSum _ fun j _ => (t j).const_mul _) (good i))
  choose ε root using fun k : ℕ => IsAlgClosed.exists_pow_nat_eq ((p : ℕ) : Qbar) (pow_pos p.2.pos k)
  let F : Filter (Spot W p) := ((𝒰 : Filter I).curry (atTop.curry (hyperfilter ℕ))).map
    fun i : I × ℕ × ℕ => ⟨i.2.2, ⟨_, _, (pow_pos p.2.pos _).ne', root (i.2.2 - i.2.1)⟩, v i.1 i.2.2, reg ..⟩
  refine ⟨F, forall_mem_nonempty_iff_neBot.1 fun _ h => ?_, fun {_ _} X Y t => Metric.tendsto_nhds.2 fun η pos => ?_⟩
  · obtain ⟨_, h⟩ := (eventually_curry_iff.1 h).exists
    obtain ⟨_, h⟩ := (eventually_curry_iff.1 h).exists
    exact h.exists.elim fun _ h => ⟨_, h⟩
  rw [q, q, ← ultralimit_inf]
  refine eventually_map.2 (eventually_curry_iff.2 ((Metric.tendsto_nhds.1 (tendsto_rk_ultralimit 𝒰 fun j => (A j).lim X ⊓ (A j).lim Y) _ (half_pos pos)).mono fun j close =>
    eventually_curry_iff.2 ?_))
  obtain ⟨s, s0, upper⟩ := ((A j).le_rk_map_iff (f := .fst + .snd) (X := fun m => (X m).prod (Y m))).1 le_rfl _ (half_pos (half_pos pos))
  filter_upwards [(((tendsto_pow_atTop_atTop_of_one_lt (Nat.one_lt_cast.2 p.2.one_lt)).atTop_mul_const (Real.log_pos (Nat.one_lt_cast.2 p.2.one_lt))).const_mul_atTop
    t.2).eventually_ge_atTop s] with k big
  obtain ⟨c, le, lower⟩ := exists_tendsto_count (A j) (s0.trans_le big) X Y
  filter_upwards [upper, lower.eventually_const_lt (sub_lt_self c (half_pos pos)), Nat.hyperfilter_le_atTop (eventually_ge_atTop k),
    (((A j).tendsto_rk X).add ((A j).tendsto_rk Y)).eventually_lt_const (lt_add_of_pos_right _ (half_pos (half_pos pos)))] with m upper lower (km : k ≤ m) ranks
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le km
  have : ((p : ℕ) : ℝ) ^ (k + m) * (Real.log p / ((p : ℕ) ^ (k + m - k) : ℕ)) = (p : ℕ) ^ k * Real.log p := by have := p.2.pos; simp [pow_add]; field_simp
  simp only [Spot.count_eq, Spot.unit, Root.depth, this]
  have mono := RankTwoForms.monotone_testAt V (v j (k + m)) (.fst + .snd) ((X (k + m)).prod (Y (k + m))) big
  rw [(A j).lim_prod, ← Lin.Sub.sup_eq_map, rk_sup_eq] at upper
  simp only [Real.dist_eq, abs_lt, countAt, V] at close lower mono upper ⊢
  constructor <;> linarith

end

section
open Grand.Residue RankTwoForms.Planes

theorem exists_valued_lt [HasCopies L] {J : Type} [Fintype J] {ι : J → Type} [∀ j, Finite (ι j)] {a : J → ℝ} {X Y : ∀ j, ℕ → L.Sub (ι j)} {b b' : ℝ}
    (z : ∀ j, 0 ≤ a j) (pos : 0 < θ) (l : b < b')
    (h : ∀ᶠ m in atTop, ∑ j, a j * rk (red (θ • W.splitting.div p) (X j m) ⊓ red _ (Y j m)) ≤ b) :
    ∃ 𝕜 : Residue W p, IsValued 𝕜 ∧ ∑ j, a j * rk (𝕜.lim (X j) ⊓ 𝕜.lim (Y j)) < b' := by
  obtain ⟨c, l, l'⟩ := exists_between l
  obtain ⟨k, _, _, _, x, deep, le, good, near⟩ := exists_point_near W p z pos l h
  rw [← spot_eq] at deep
  let _ : Port.OnePrime := ⟨p⟩
  obtain ⟨A, num, hat⟩ := Port.exists_deep deep Nat.hyperfilter_le_atTop
  obtain ⟨emb, const⟩ : ∃ emb : SitedFieldEmbedding L k, ∀ {ι : Type} [Finite ι] (X : L.Sub ι), x (udiag _ L X) = emb X :=
    ⟨(x.comp (udiag _ L).toPoint).toSitedFieldEmbedding fun _ _ X Y => by simpa [Lin.Sub.sup_eq_map] using deep.rk_map (.fst + .snd) (X.prod Y), by simp⟩
  let out {ι : deepScale τ p → Type} (C : Chart ι) : Chart (σ := τ.outer (hyperfilter ℕ)) ι := ⟨C.sites, C.Copy, C.emb, C.inj⟩
  let 𝓜 := A.matrices
  obtain ⟨act, e⟩ : ∃ act : _ → k.Map Unit Unit, ∀ {ι : deepScale τ p → Type} (C : Chart ι) a, act (C.kernel a) = 𝓜.act ((out C).kernel fun i => (a i).map num) :=
    ⟨fun a => 𝓜.act fun i x y => num (a i x y), fun C a => congrArg _ ((out C).kernel_map a (fun _ => num) fun _ => map_zero _).symm⟩
  refine ⟨⟨k, x, le, emb, const, num, ⟨act, ?_, fun C a b h h' c => ?_, fun C a b h h' => ?_, fun C a b h h' => ?_, fun C C' d a b h h' => ?_, fun C g a h => ?_⟩,
    fun C a h => ?_, fun C a h adm => ?_⟩, near, good.trans_lt l'⟩
  · rw [e, ← 𝓜.act_unit]; simp only [Matrix.map_one _ (map_zero num) (map_one _)]; rfl
  · rw [e, e]; exact 𝓜.act_congr _ (finitary h) (finitary h') (c.mono fun _ h => by rw [h])
  · simp only [e, Matrix.map_add _ (map_add num)]; exact 𝓜.act_add _ (finitary h) (finitary h')
  · simp only [e, Matrix.map_mul]; exact 𝓜.act_mul _ (finitary h) (finitary h')
  · rw [e, e, e, ← 𝓜.act_tens (out C) (out C') d (finitary h) (finitary h')]; congr 2; ext; simp
  · rw [e, e]; exact 𝓜.perm_act _ g (finitary h)
  · exact (e C a).trans (A.act_null _ (finitary (h.mono fun _ h => h.1)) fun B =>
      (null_uniform (s := fun i => {c | ∃ u v, a i u v = c}) h B).mono fun _ h u => h _ ⟨_, _, rfl⟩)
  classical
  obtain ⟨K, _, _, j, b, m, eq⟩ : ∃ (K : Type) (_ : Field K) (_ : NumberField K) (j : K →+* Qbar) (b : ∀ i, Matrix _ _ K),
      (∀ m, Adic.Admissible fun i => b (m, i)) ∧ ∀ᶠ i in (deepScale τ p).𝒰, a i = (b i).map j := by
    obtain ⟨K, _, _, j, b, m, eq⟩ := adm.exists_admissible
    refine ⟨K, _, inferInstance, j, fun i => if Adic.Admissible fun n => b (i.1, n) then b i else 0, fun m => ?_, Scale.eventually_stretch.2 ?_⟩
    · dsimp only; split_ifs with h; exacts [h, .zero]
    · filter_upwards [admissible_level m, Scale.eventually_stretch.1 eq] with m h eq; simpa only [h, ite_true]
  have eq' : ∀ᶠ i in (deepScale τ p).𝒰, (a i).map num = (b i).map (num.comp j) := eq.mono fun _ h => by rw [h]; rfl
  have o := (finitary h).congr eq'
  have := hat j (out C) b m o.1
  rw [Port.ordMap, ite_eq_left o, ← 𝓜.act_congr _ (finitary h) o eq', ← e] at this
  refine this.symm.trans (congrArg _ (ultralimit_congr₄ ((Scale.eventually_stretch.1 eq).mono fun n eq => ?_)))
  have k := Entries.of_admissible j (m n)
  rw [W.ordinary.act_congr _ (k.congr (eq.mono fun _ => .symm)) k eq, W.ordinary_act j _ (m n)]; rfl

end

open Grand.Mirror RankTwoForms.Planes Finset Function Far 𝔸 Matrix NumberField Lifting
open GaussianFoundations.Integers (constants)

variable {n : ℕ} [HasField n] {η : ℝ}

theorem exists_valued [HasCopies L] {J : Type} [Fintype J] {t : J → FarTest L n} {g : J → GL (Fin n) 𝔸} {α : J → Fin n → 𝓞 (Fld n)} {s ε : J → ℝ} (split : SplitsIn (Fld n) p)
    (k : ∀ j, Keeps W (t j) (g j) (intDir (α j)) p (s j) (ε j)) (l : ∑ j, ε j < η) :
    ∃ 𝕜 : Residue W p, IsValued 𝕜 ∧ ∀ j, (t j).value 𝕜.neutral (𝕜.farModel (g j) (resDir 𝕜 (intDir (α j))) (s j)) ≤ FarPoint.count W ⟨g j, intDir (α j)⟩ (t j) + η := by
  choose u b h using fun j => (k j).loss
  obtain ⟨θ, z, h⟩ := ((eventually_gt_atTop 0).and (eventually_all.2 h)).exists
  let T j (m : ℕ) := turned W (g j) (intDir (α j)) (u j) ((p : ℕ) ^ m * s j)
  have (j : J) : ∃ f, (∀ m, rk (red (θ • W.splitting.div p) ((t j).input (T j m) f) ⊓ red _ ((constants L).incl (t j).coeff)) ≤ FarPoint.count W ⟨g j, intDir (α j)⟩ (t j) + ε j) ∧
      ∀ 𝕜 : Residue W p, rk (𝕜.lim (fun m => (t j).input (T j m) f) ⊓ 𝕜.lim fun _ => (constants L).incl (t j).coeff) =
        (t j).value 𝕜.neutral (𝕜.farModel (g j) (resDir 𝕜 (intDir (α j))) (s j)) := by
    obtain ⟨S, c, o, on'⟩ := Site.exists_large ((eventually_on ((constants L).incl (t j).coeff)).and
      (eventually_countable_forall.2 fun x : ℕ × (t j).Slots => eventually_on ((t j).kernels (T j x.1) x.2)))
    obtain ⟨f, new, e⟩ := ((eventually_isFresh (c.union c)).and (eventually_countable_forall.2 fun m => ((t j).eventually_value (constants L).incl (T j m)).and
      ((t j).eventually_redLoss (constants L).incl (T j m) (Reduction.posDiv_prime (primeDivisorsOfAllFields W) p z)))).exists
    refine ⟨f, fun m => ?_, fun 𝕜 => ?_⟩
    · rw [← sub_le_iff_le_add', ← (e m).1.trans (value_turned W (t j) _ _ (b j) _)]; exact (e m).2.trans_le (h j m)
    rw [← (k j).low.value_lim 𝕜 (k j).pos (b j) (has_resDir 𝕜 split _), RankTest.value, ← solCount_perm _ _ _ f]
    refine .trans ?_ ((new.placed _ fun s => 𝕜.point.on (on_ultralimit (.of_forall fun m => on' (m, s)))).solCount_eq (𝕜.emb.on o)).symm
    simp [Residue.lim, Layout.input, spread, directSumSub₂, 𝕜.point_udiag]
  choose f old new using this
  obtain ⟨𝕜, near, lt⟩ := exists_valued_lt (W := W) (p := p) (a := fun _ => 1) (X := fun j m => (t j).input (T j m) (f j))
    (Y := fun j _ => (constants L).incl (t j).coeff) (fun _ => zero_le_one) z (sum_add_distrib.trans_lt ((add_lt_add_iff_left _).2 l))
    (.of_forall fun m => sum_le_sum fun j _ => (one_mul _).trans_le (old j m))
  simp only [one_mul, new] at lt
  rw [← sub_lt_iff_lt_add', ← sum_sub_distrib] at lt
  exact ⟨𝕜, near, fun j => sub_le_iff_le_add'.1 ((single_le_sum (fun j _ => sub_nonneg.2 ((k j).low.count_le 𝕜 (k j).pos (has_resDir 𝕜 split _))) (mem_univ j)).trans lt.le)⟩

end FormsAsCovers.Blur.Gauss
