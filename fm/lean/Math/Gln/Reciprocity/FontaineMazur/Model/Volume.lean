import Gln.Reciprocity.FontaineMazur.Model.Defs

open ValuedModule RankModule PlaceModule MetricLattice Filter Topology RealFiltration CatZeroCone
  MeasureTheory
open Fintype (card)
open scoped RealInnerProductSpace NNReal

noncomputable section
namespace FontaineMazurTheory.Model

variable {O K R ι κ : Type} [CommRing O] [Field K] [Algebra O K] [CommRing R] [Algebra O R]
  [Fintype ι] [Fintype κ] {P : PlaceModule R} {M : RankModule K} (L : P.IntegralStructure O M)
  {k k' : ι → ℝ}

namespace Volume

variable {N : RankModule R}

variable (N k) in
def weights : RealFiltration (N.Sub ι) := RankModule.Filtration.box fun i => .const (k i)

theorem step_weights (a : ℝ) :
    (weights k N).step a = Sub.box fun i => if a ≤ k i then ⊤ else ⊥ :=
  congrArg Sub.box (funext fun _ => step_const ..)

theorem weights_mono (le : k ≤ k') : weights k N ≤ weights k' N := fun a =>
  Sub.box_mono fun i => translate_le_translate le_rfl (le i) a

theorem weights_add_const (c : ℝ) : weights (k · + c) N = (weights k N).translate c :=
  RealFiltration.ext fun a => by simp only [step_translate, step_weights, sub_le_iff_le_add]

theorem weights_zero : weights (0 : ι → ℝ) N = 0 := RealFiltration.ext fun a => by
  by_cases h : a ≤ 0 <;> simp [step_weights, step_zero, h, Sub.box]

theorem volume_def (S) : volume L k S = L.pairing.degreeChange (weights k M) S := rfl

end Volume

open Volume

@[simp] theorem volume_bot (k : ι → ℝ) : volume L k ⊥ = 0 := L.pairing.degreeChange_bot _

@[simp] theorem volume_top (k : ι → ℝ) : volume L k ⊤ = ∑ i, k i := by
  simp [volume, RankModule.Filtration.mean_pi, const, mean_translate]

@[simp] theorem volume_zero (S : M.Sub ι) : volume L 0 S = 0 := by
  rw [volume_def, weights_zero]
  exact L.pairing.zero_right _

theorem volume_add_const (k : ι → ℝ) (c : ℝ) (S : M.Sub ι) :
    volume L (k · + c) S = volume L k S + c * dim S := by
  simp only [volume_def, weights_add_const, FiltrationPairing.degreeChange,
    FiltrationPairing.translate_right, mean_indicator, one_mul, val_eq_dim]

@[simp] theorem volume_const (c : ℝ) (S : M.Sub ι) : volume L (fun _ => c) S = c * dim S := by
  simpa only [volume_zero, zero_add, Pi.zero_apply] using volume_add_const L 0 c S

theorem volume_sub_mono (le : k ≤ k') : Monotone fun S => volume L k' S - volume L k S :=
  (L.pairing.monotone_sub (weights_mono le)).comp indicator_mono

@[gcongr] theorem volume_mono (le : k ≤ k') (S : M.Sub ι) : volume L k S ≤ volume L k' S := by
  simpa using volume_sub_mono L le (bot_le (a := S))

theorem abs_volume_sub_le (k k' : ι → ℝ) (S : M.Sub ι) :
    |volume L k S - volume L k' S| ≤ ∑ i, |k i - k' i| := by
  have key (k k' : ι → ℝ) : volume L k S - volume L k' S ≤ ∑ i, |k i - k' i| := by
    have h := volume_sub_mono L (k := k') (k' := fun i => k' i + |k i - k' i|)
      (fun i => by simp) (le_top (a := S))
    have h' := volume_mono L (k := k) (k' := fun i => k' i + |k i - k' i|)
      (fun i => by linarith [le_abs_self (k i - k' i)]) S
    simp only [volume_top, Finset.sum_add_distrib] at h
    linarith
  exact abs_sub_le_iff.2 ⟨key k k', by simpa only [abs_sub_comm] using key k' k⟩

theorem abs_volume_le (k : ι → ℝ) (S : M.Sub ι) : |volume L k S| ≤ ∑ i, |k i| := by
  simpa using abs_volume_sub_le L k 0 S

theorem abs_volume_sub_le_dist {C : ℝ} (le : ∀ i, |k i| ≤ C) (S T : M.Sub ι) :
    |volume L k S - volume L k T| ≤ C * dist S T := by
  have upper := volume_sub_mono L (k := k) (k' := fun _ => C) fun i => (abs_le.1 (le i)).2
  have lower := volume_sub_mono L (k := fun _ => -C) (k' := k) fun i => (abs_le.1 (le i)).1
  simp only [Monotone, volume_const] at upper lower
  simp only [dist_eq_val_add_sub, val_eq_dim, abs_le]
  constructor <;> linarith [upper (inf_le_left : S ⊓ T ≤ _), upper (inf_le_right : S ⊓ T ≤ _),
    lower (inf_le_left : S ⊓ T ≤ _), lower (inf_le_right : S ⊓ T ≤ _)]

theorem abs_volume_sub_le_sum_mul_dist (k : ι → ℝ) (S T : M.Sub ι) :
    |volume L k S - volume L k T| ≤ (∑ i, |k i|) * dist S T :=
  abs_volume_sub_le_dist L
    (fun i => Finset.single_le_sum (f := (|k ·|)) (by simp) (Finset.mem_univ i)) S T

@[fun_prop] theorem continuous_volume (k : ι → ℝ) : Continuous (volume L k) :=
  (L.pairing.continuous_pair _).comp continuous_indicator

namespace Volume

def gain (n : ℕ) [NeZero n] (x : RealFiltration (M.Sub ι)) (S : M.Sub ι) (c : ℝ) : ℝ :=
  dim ((L.reduction n).app S ⊓ (L.truncatedReesLattice x n).step c) -
    dim ((L.reduction n).app S ⊓ (P.adicFiltration O ι n).step c)

variable (n : ℕ) [NeZero n] (x : RealFiltration (M.Sub ι)) (S : M.Sub ι)

theorem gain_eq : gain L n x S = fun c =>
    layerCakeIntegrand (fun U => val ((L.reduction n).app S ⊓ U)) (L.truncatedReesLattice x n).step c -
    layerCakeIntegrand (fun U => val ((L.reduction n).app S ⊓ U)) (P.adicFiltration O ι n).step c :=
  funext fun _ => (sub_sub_sub_cancel_right ..).symm

theorem integrable_gain : Integrable (gain L n x S) := gain_eq L n x S ▸
  (integrable_layerCakeIntegrand_val_inf ..).sub (integrable_layerCakeIntegrand_val_inf ..)

theorem tendsto_gain : Tendsto (fun n : ℕ+ => ∫ c, gain L n x S c) (hyperfilter ℕ+)
    (𝓝 (L.pairing.degreeChange x S)) := by
  refine (FiltrationPairing.tendsto_ofTower ..).congr fun n => ?_
  rw [RealFiltration.map_indicator, inner_indicator_eq_lovasz_val_inf,
    inner_indicator_eq_lovasz_val_inf, gain_eq]
  exact (integral_sub (integrable_layerCakeIntegrand_val_inf ..)
    (integrable_layerCakeIntegrand_val_inf ..)).symm

theorem step_rees_weights (c : ℝ) : (L.truncatedReesLattice (weights k M) n).step c =
    Sub.box fun i => (P.adicFiltration O Unit n).step (c - k i) := by
  have reduced : (weights k M).map (L.reductionValuationHom n) = weights k (P.adicQuotient O n) := by
    refine RealFiltration.ext fun a => ?_
    rw [step_map, step_weights, step_weights]
    refine ((L.reduction n).app_box _).trans ?_
    simp only [apply_ite (L.reduction n).app, Reduction.app_top, Reduction.app_bot]
  rw [IntegralStructure.truncatedReesLattice, reduced, adicFiltration_eq_pow,
    RankModule.Filtration.pow_eq_box, weights, ← RankModule.Filtration.pi_coneAdd]
  simp only [coneAdd_const]
  rfl

theorem gain_weights (c : ℝ) : gain L n (weights k M) S c =
    dim ((L.reduction n).app S ⊓ Sub.box fun i => (P.adicFiltration O Unit n).step (c - k i)) -
    dim ((L.reduction n).app S ⊓ Sub.box fun _ => (P.adicFiltration O Unit n).step c) := by
  rw [gain, step_rees_weights, adicFiltration_eq_pow (ι := ι)]
  rfl

theorem mapsReesLattice_weights {l : κ → ℝ} {t : Matrix κ ι O} (le : ∀ j i, t j i ≠ 0 → k i ≤ l j) :
    L.MapsReesLattice t S (weights k M) (weights l M) := fun n _ c => by
  rw [step_rees_weights, step_rees_weights, Sub.map_le_iff_forall_onTuples_mem]
  refine fun v mem => Sub.mem_box.2 fun j => Matrix.onTuples_apply_mem fun i ne => ?_
  exact Sub.toSubmodule_le_toSubmodule.2 (antitone_step _ (sub_le_sub_left (le j i ne) c))
    (Sub.mem_box.1 (Sub.mem_inf.1 mem).2 i)

end Volume

theorem volume_app {G : Type} [Monoid G] {a : M.Action G} {b : P.Action G}
    (equivariant : L.IsEquivariant a b.genericFibre) (g : G) (k : ι → ℝ) (S : M.Sub ι) :
    volume L k ((a g).app S) = volume L k S := by
  refine tendsto_nhds_unique ((tendsto_gain L (weights k M) _).congr fun n => ?_)
    (tendsto_gain L (weights k M) S)
  let f : (P.adicQuotient O n).Action G := b.onAdicQuotientOver _
  have fixed (c) : (f g).app ((P.adicFiltration O Unit n).step c) =
    (P.adicFiltration O Unit n).step c := Subtype.ext (b.app_ball ..)
  have reduced : (L.reduction n).app ((a g).app S) = (f g).app ((L.reduction n).app S) :=
    IntegralStructure.isEquivariant_reductionAlong n rfl equivariant g _
  simp only [gain_weights, reduced, ← (f g).dim_app ((L.reduction n).app S ⊓ _), (f g).app_inf,
    (f g).app_box, fixed]

theorem volume_pi {μ : κ → Type} [∀ j, Fintype (μ j)] (e : (Σ j, μ j) ≃ ι) (k : ι → ℝ)
    (S : ∀ j, M.Sub (μ j)) : volume L k (Sub.pi e S) = ∑ j, volume L (fun i => k (e ⟨j, i⟩)) (S j) := by
  refine tendsto_nhds_unique ((tendsto_gain L (weights k M) _).congr fun n => ?_)
    (tendsto_finsetSum _ fun j _ => tendsto_gain L (weights (fun i => k (e ⟨j, i⟩)) M) (S j))
  have box (U : ι → (P.adicQuotient O n).Sub Unit) :
      Sub.box U = Sub.pi e fun j => Sub.box fun i => U (e ⟨j, i⟩) := Sub.ext fun v => by
    simp only [Sub.mem_box, Sub.mem_pi, Function.comp_apply, ← e.forall_congr_right, Sigma.forall]
  rw [← integral_finsetSum _ fun _ _ => integrable_gain ..]
  simp only [gain_weights, box, (L.reduction n).isLax.map_pi, Sub.pi_inf_pi, dim_pi,
    Finset.sum_sub_distrib]

theorem volume_box (k : ι → ℝ) (T : ι → M.Sub Unit) :
    volume L k (Sub.box T) = ∑ i, k i * dim (T i) :=
  (volume_pi ..).trans (Finset.sum_congr rfl fun i _ => volume_const L (k i) (T i))

namespace Volume

variable {N : RankModule R} (T B : ι → N.Sub Unit) (S : N.Sub Unit)

theorem shifted_bot : shifted T ⊥ = Sub.box T := by simp [shifted, Sub.mapSup_eq]

theorem dim_shifted : dim (shifted T S) = dim S + dim (Sub.box T) - dim (S ⊓ ⨅ j, T j) := by
  have eq : S.infComap (.of fun _ _ => 1) (Sub.box T) = S ⊓ ⨅ j, T j := Sub.ext fun v => by
    simp [RankModule.mem_iInf, Matrix.onTuples_apply]
  exact eq ▸ eq_sub_of_add_eq (val_mapSup_add_val_infComap ..)

variable {T}

theorem dim_shifted_of_bot (bot : ∃ j, T j = ⊥) : dim (shifted T S) = dim S + dim (Sub.box T) := by
  obtain ⟨j, bot⟩ := bot
  rw [dim_shifted, eq_bot_mono (iInf_le T j) bot, inf_bot_eq, dim_bot, sub_zero]

theorem dim_shifted_inf (bot : ∃ j, T j = ⊥) :
    dim (shifted T S ⊓ Sub.box B) = dim (Sub.box T ⊓ Sub.box B) + dim (S ⊓ ⨅ j, T j ⊔ B j) := by
  have sum : shifted T S ⊔ Sub.box B = shifted (fun j => T j ⊔ B j) S := by
    rw [shifted, Sub.mapSup_sup, Sub.box_sup_box, shifted]
  have modular := dim_sup_add_dim_inf (shifted T S) (Sub.box B)
  rw [sum, dim_shifted, dim_shifted_of_bot S bot, ← Sub.box_sup_box] at modular
  linarith [dim_sup_add_dim_inf (Sub.box T) (Sub.box B)]

theorem app_shifted {A : Type} [CommRing A] {N' : RankModule A} {σ : O →+* A} (r : N.Reduction σ N')
    (bot : ∃ j, T j = ⊥) : r.app (shifted T S) = shifted (fun j => r.app (T j)) (r.app S) := by
  refine (eq_of_le_of_dim_le ?_ ?_).symm
  · simpa [shifted, Matrix.map, r.app_box] using r.isLax.mapSup_le S (.of fun _ _ => 1) (Sub.box T)
  · rw [r.dim_app, dim_shifted_of_bot _ bot, dim_shifted_of_bot _ (bot.imp fun j h => by simp [h]),
      ← r.app_box, r.dim_app, r.dim_app]

unseal RealFiltration.instConeAdd in
theorem step_coneAdd {X : Type*} [CompleteMetricLattice X] {a : ι → ℝ} {T : ι → X}
    {x : RealFiltration X} (upper : ∀ j, ∀ t > a j, x.step t ≤ T j)
    (lower : ∀ t, x.step t = ⊤ ∨ ∃ j, a j < t ∧ T j ≤ x.step t) (y : RealFiltration X) (c : ℝ) :
    (y ∔ x).step c = ⨅ j, T j ⊔ y.step (c - a j) := by
  change ⨅ b, y.step b ⊔ x.step (c - b) = _
  refine le_antisymm (le_iInf fun j => ?_) (le_iInf fun b => ?_)
  · refine ge_of_tendsto (tendsto_const_nhds.sup_nhds (y.tendsto_step_nhdsLT _))
      (eventually_nhdsWithin_of_forall fun b (lt : b < _) => iInf_le_of_le b ?_)
    exact sup_le le_sup_right (le_sup_of_le_left (upper j _ (by linarith)))
  · obtain top | ⟨j, lt, le⟩ := lower (c - b)
    · simp [top]
    · exact iInf_le_of_le j
        (sup_le (le_sup_of_le_right le) (le_sup_of_le_left (y.antitone_step (by linarith))))

end Volume

theorem volume_shifted {a : ι → ℝ} {T : ι → M.Sub Unit} {x : M.Filtration} (bot : ∃ j, T j = ⊥)
    (upper : ∀ j, ∀ t > a j, x.step t ≤ T j)
    (lower : ∀ t, x.step t = ⊤ ∨ ∃ j, a j < t ∧ T j ≤ x.step t) (S : M.Sub Unit) :
    volume L a (shifted T S) - volume L a (shifted T ⊥) = L.pairing.degreeChange x S := by
  refine tendsto_nhds_unique (((tendsto_gain L (weights a M) _).sub
    (tendsto_gain L (weights a M) _)).congr fun n => ?_) (tendsto_gain L x S)
  rw [← integral_sub (integrable_gain ..) (integrable_gain ..)]
  refine congrArg _ (funext fun c => ?_)
  have bot' : ∃ j, (L.reduction n).app (T j) = ⊥ := bot.imp fun j h => by simp [h]
  have rees : (L.truncatedReesLattice x n).step c =
      ⨅ j, (L.reduction n).app (T j) ⊔ (P.adicFiltration O Unit n).step (c - a j) :=
    step_coneAdd (x := x.map (L.reductionValuationHom n)) (a := a) (T := fun j => (L.reduction n).app (T j))
      (fun j t lt => (L.reduction n).isLax.monotone (upper j t lt))
      (fun t => (lower t).imp (fun h => (congrArg (L.reduction n).app h).trans (L.reduction n).app_top)
        (.imp fun j h => ⟨h.1, (L.reduction n).isLax.monotone h.2⟩)) _ c
  have base (B) : ⨅ j, (L.reduction n).app (T j) ⊔ B = B := bot'.elim fun j h =>
    le_antisymm (iInf_le_of_le j (by simp [h])) (le_iInf fun _ => le_sup_right)
  rw [gain_weights, gain_weights, gain, rees, shifted_bot, app_shifted _ _ bot, Reduction.app_box,
    dim_shifted_inf _ _ bot', dim_shifted_inf _ _ bot', base]
  ring

theorem degreeChange_smul_eq_volume {x : M.Filtration} {n : ℕ} (hx : x.HasIntegerJumps n) (c : ℝ≥0)
    (S : M.Sub Unit) : L.pairing.degreeChange (c • x) S =
      volume L (fun j : Fin (2 * n + 1) => c * (n - j)) (shifted (fun j => x.step (n - j + 1)) S) -
      volume L (fun j : Fin (2 * n + 1) => c * (n - j)) (shifted (fun j => x.step (n - j + 1)) ⊥) := by
  obtain rfl | ne := eq_or_ne c 0
  · simp [RealFiltration.zero_smul, FiltrationPairing.degreeChange, L.pairing.zero_right]
  have pos : (0 : ℝ) < c := by positivity
  have bot : x.step (n + 1) = ⊥ := hx.isBounded.bot _ (by simp)
  refine (volume_shifted L ⟨0, by simpa using bot⟩ (fun j t lt => ?_) (fun t => ?_) S).symm
  · rw [step_smul ne, ← hx.step_ceil]
    have : (n - j : ℤ) < ⌈t / c⌉ := Int.lt_ceil.2 (by simpa [lt_div_iff₀' pos] using lt)
    exact x.antitone_step (by simpa using (Int.cast_le (R := ℝ)).2 (Int.add_one_le_of_lt this))
  · simp only [step_smul ne, ← lt_div_iff₀' pos]
    generalize t / c = t
    obtain low | low := le_or_gt t (-n)
    · exact .inl (hx.isBounded.top _ low)
    obtain high | high := lt_or_ge (n : ℝ) t
    · exact .inr ⟨0, by simpa [bot] using high⟩
    have h₁ : -(n : ℤ) < ⌈t⌉ := Int.lt_ceil.2 (mod_cast low)
    have h₂ : ⌈t⌉ ≤ n := Int.ceil_le.2 (mod_cast high)
    obtain ⟨j, eq⟩ : ∃ j : Fin (2 * n + 1), (n - j + 1 : ℤ) = ⌈t⌉ :=
      ⟨⟨(n + 1 - ⌈t⌉).toNat, by omega⟩, by dsimp only; omega⟩
    replace eq : (n - j + 1 : ℝ) = ⌈t⌉ := mod_cast eq
    exact .inr ⟨j, by linarith [Int.ceil_lt_add_one t], by rw [eq, hx.step_ceil]⟩

theorem volume_diagonal {m : ℝ} (least : IsLeast (Set.range k) m) (S : M.Sub Unit) :
    volume L k (S.map (.of fun _ _ => 1)) = m * dim S := by
  obtain ⟨⟨j, rfl⟩, le⟩ := least
  have h := volume_shifted L (a := k) (T := fun _ => ⊥) (x := const (k j)) ⟨j, rfl⟩
    (fun i t lt => by simp [step_const, ((le ⟨i, rfl⟩).trans_lt lt).not_ge])
    (fun t => (le_or_gt t (k j)).imp (fun h => by simp [step_const, h]) fun h => ⟨j, h, bot_le⟩) S
  simpa [shifted, Sub.box, Sub.mapSup_bot, FiltrationPairing.degreeChange, const,
    FiltrationPairing.translate_right, L.pairing.zero_right, mean_indicator, val_eq_dim] using h

namespace Volume

variable {d d' : ι → ℕ} {n : ℕ} (S : M.Sub ι)

theorem length_eq_relVal (le : ∀ i, d i ≤ n) :
    length L d S = relVal (L.lattice S n) (Sub.box fun i => P.ball (d i) Unit) := by
  rw [length, ← L.lattice_sup_ball S (Finset.sup_le fun i _ => le i), relVal_sup_eq_of_le]
  rw [ball_eq_box]
  exact Sub.box_mono fun i => ball_antitone (mod_cast Finset.le_sup (Finset.mem_univ i))

theorem length_mono (le : d ≤ d') : length L d S ≤ length L d' S := by
  rw [length_eq_relVal L S fun i => (le i).trans (Finset.le_sup (Finset.mem_univ i))]
  exact relVal_mono le_rfl (Sub.box_mono fun i => ball_antitone (mod_cast le i))

theorem length_zero : length L 0 S = 0 := by
  rw [length_eq_relVal L S (n := 0) (by simp), relVal_eq_zero_iff]
  simpa [← ball_eq_box] using ((L.isRay S).mem_Icc 0).2

theorem length_sub {m : ℕ} (hm : m ≤ n) (lower : ∀ i, m ≤ d i) (upper : ∀ i, d i ≤ n) :
    length L (d · - m) S = val (L.lattice S n ⊓ Sub.box fun _ => P.ball m Unit) -
      val (L.lattice S n ⊓ Sub.box fun i => P.ball (d i) Unit) := by
  obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le hm
  have ray : twist m (L.lattice S n) = L.lattice S (m + n) ⊓ Sub.box fun _ => P.ball m Unit := by
    rw [← (L.isRay S).ball_inf_twist m n, twist_inf, twist_ball, ← twist_add, ← ball_eq_box]
    simp [inf_comm]
  have box : twist m (Sub.box fun i => P.ball (d i - m : ℕ) Unit) =
      Sub.box fun i => P.ball (d i) Unit :=
    ((P.twistHom m).app_box _).trans (congrArg _ (funext fun i =>
      (twist_ball ..).trans (by simp [Nat.cast_sub (lower i)])))
  have le : (Sub.box fun i => P.ball (d i) Unit) ≤ Sub.box fun _ => P.ball m Unit :=
    Sub.box_mono fun i => ball_antitone (mod_cast lower i)
  rw [← inf_of_le_right le, ← inf_assoc, ← ray, ← box, ← twist_inf, val_twist, val_twist,
    sub_sub_sub_cancel_right]
  exact length_eq_relVal L S fun i => by have := upper i; omega

theorem val_inf_box [NeZero n] (c : ι → ℝ) :
    val (L.lattice S n ⊓ Sub.box fun i => P.ball (min ⌈c i⌉.toNat n : ℕ) Unit) = n *
      (dim ((L.reduction n).app S ⊓ Sub.box fun i => (P.adicFiltration O Unit n).step (c i)) -
        card ι) := by
  classical
  have lax : IsLax (M := (P.adicQuotient O n).toValuedModule) (N := P.toValuedModule) (.id O)
      (algebraMap O R) fun X => X.1 := ⟨fun t A B h =>
    (Subquotient.mem_hom_iff (𝒲 := P.ballInterval n) (ℓ := algebraMap O _) (A := A) (B := B) (t := t) rfl).1 h⟩
  have inf (X Y : (P.adicQuotient O n).Sub ι) : (X ⊓ Y).1 = X.1 ⊓ Y.1 := by
    rw [← Sub.infComap_one X Y, ← Sub.infComap_one X.1 Y.1]
    exact Subquotient.coe_infComap (by simp)
  refine .trans (congrArg val (.symm ?_)) (val_coe _)
  exact (inf _ _).trans (congrArg _ (lax.map_box _))

theorem mul_gain [NeZero n] (c : ℝ) : -(n * gain L n (weights (fun i => -(d i : ℝ)) M) S c) =
    length L (fun i => min (⌈c⌉ + d i).toNat n - min ⌈c⌉.toNat n) S := by
  have h := val_inf_box L S (n := n) fun i => c + d i
  simp only [Int.ceil_add_natCast] at h
  rw [length_sub L S (n := n) (by omega) (by omega) (by omega), h, val_inf_box L S fun _ => c,
    gain_weights]
  simp only [sub_neg_eq_add]
  ring

end Volume

theorem volume_neg_natCast (d : ι → ℕ) (S : M.Sub ι) :
    volume L (fun i => -(d i : ℝ)) S = -length L d S := by
  obtain ⟨m, le⟩ := Finite.exists_le d
  have nonneg (d) : 0 ≤ length L d S := relVal_nonneg ..
  refine tendsto_nhds_unique (tendsto_gain L (weights (fun i => -(d i : ℝ)) M) S) ?_
  refine tendsto_iff_dist_tendsto_zero.2 (squeeze_zero (fun _ => dist_nonneg) (fun n => ?_)
    ((tendsto_const_div_atTop_nhds_zero_nat (m * length L d S)).comp PNat.tendsto_hyperfilter_atTop))
  have pos : (0 : ℝ) < (n : ℕ) := by simp
  have integrable := ((integrable_gain L n (weights (fun i => -(d i : ℝ)) M) S).const_mul (n : ℕ)).neg
  have lower := integral_mono (Real.integrable_indicator_Ioc_const 0 ((n : ℕ) - m) (length L d S))
    integrable fun c => by
      rw [Pi.neg_apply, mul_gain]
      refine Set.indicator_apply_le' (fun ⟨h₁, h₂⟩ => length_mono L S fun i => ?_) fun _ => nonneg _
      have : 0 < ⌈c⌉ := Int.ceil_pos.2 h₁
      have : ⌈c⌉ ≤ (n : ℕ) - m := Int.ceil_le.2 (by push_cast; exact h₂)
      have := le i
      dsimp only
      omega
  have upper := integral_mono integrable
    (Real.integrable_indicator_Ioc_const (-m) (n : ℕ) (length L d S)) fun c => by
      rw [Pi.neg_apply, mul_gain]
      refine Set.le_indicator_apply (fun _ => length_mono L S fun i => by dsimp only; omega)
        fun out => (length_mono L S fun i => ?_).trans (length_zero L S).le
      have : ¬(-(m : ℤ) < ⌈c⌉ ∧ ⌈c⌉ ≤ (n : ℕ)) := by simpa [Int.lt_ceil, Int.ceil_le] using out
      have := le i
      dsimp only [Pi.zero_apply]
      omega
  simp only [Pi.neg_apply, integral_neg, integral_const_mul, Real.volume_real_Ioc, smul_eq_mul,
    integral_indicator_const _ measurableSet_Ioc, sub_zero, sub_neg_eq_add] at lower upper
  rw [max_eq_left (by positivity)] at upper
  have := mul_le_mul_of_nonneg_right (le_max_left (((n : ℕ) : ℝ) - m) 0) (nonneg d)
  rw [Function.comp_apply, Real.dist_eq, abs_le', le_div_iff₀ pos, le_div_iff₀ pos]
  constructor <;> linarith

end FontaineMazurTheory.Model
