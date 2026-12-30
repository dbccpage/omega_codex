import Gln.GaussianModel.FormsAsCovers.Period.Shtukas
import Gln.GaussianModel.FormsAsCovers.ShtukaGraph.Main
import Gln.GaussianModel.FormsAsCovers.SheafTests.HeckeRecurrence.ShtukaSatakeRecurrence

namespace FormsAsCovers.Period.Plain

open Grand Grand.Limit FormsAsCovers.Graph FormsAsCovers.Tests NumberField Real Space Filter
open GaussianFoundations.Ideles (Place)
open scoped ContDiff

variable {P ι : Type} [Divisors P] {Z : GaussianFoundations.Flow} {𝒯 : AddSubmonoid (Z → ℝ)}

def trace (θ : Z → ℝ) (σ : ℝ) : ℝ := θ (Z.real (-σ))

variable (Z) in
def smooth : Submodule ℝ (Z → ℝ) where
  carrier := {θ | ContDiff ℝ ∞ (trace θ) ∧ HasCompactSupport (trace θ)}
  zero_mem' := ⟨contDiff_const, .zero⟩
  add_mem' a b := ⟨a.1.add b.1, a.2.add b.2⟩
  smul_mem' c _ a := ⟨a.1.const_smul c, a.2.mul_left (f := fun _ => c)⟩

section

variable {m : ℕ} [HasField m] [IsPrincipalIdealRing (𝓞 (Fld m))] [IsGauss (Fld m)] {ψ : ℝ → ℝ} {c : P → Chain m}

theorem exists_fieldAnomaly (𝔭 : Place (Fld m)) : ∃ b, ∀ c : Chain m, c.IsFixed → c.fieldAnomaly b = (c.zFin 𝔭 - c.z / Module.finrank ℚ (Fld m)) * step 𝔭 := by
  obtain ⟨a, b, eq, -, gen, sharp⟩ := GraphBandOrders.exists_generator 𝔭
  refine ⟨b, fun c f => ?_⟩
  obtain z | z := c.z_nonneg.eq_or_lt
  · simp [sharp f z.symm, ← z]
  have : step 𝔭 = Module.finrank ℚ (Fld m) * log (c.place b.1) := by
    rw [← InfinitePlace.sum_mult_eq, Fintype.sum_subsingleton _ c.place, ← log_pow, ← Fintype.prod_subsingleton (fun w : InfinitePlace (Fld m) => w b.1 ^ w.mult),
      InfinitePlace.prod_eq_abs_norm, eq, ← Algebra.coe_norm_int, Graph.step, gen, Ideal.absNorm_span_singleton]
    simp
  have ne : (Module.finrank ℚ (Fld m) : ℝ) ≠ 0 := mod_cast Module.finrank_pos.ne'
  rw [f.fieldAnomaly_eq, c.zFin_of_z_pos z, c.zFin_of_z_pos z, this]; field_simp; ring

theorem leg_convex (f : ∀ p, (c p).IsFixed) (u : ∀ b, (fun p => (c p).fieldAnomaly b) ∈ units P) (𝔭 : Place (Fld m)) :
    (fun p => (c p).zFin 𝔭 - (c p).z / Module.finrank ℚ (Fld m)) ∈ units P ∧ (fun p => (c p).zFin 𝔭 * step 𝔭) ∈ (total P).Convex ∧
      (fun p => (c p).z / Module.finrank ℚ (Fld m)) ∈ (total P).Convex := by
  obtain ⟨b, e⟩ := exists_fieldAnomaly 𝔭
  have s : 0 < step 𝔭 := GraphBandOrders.step_pos
  have unit : (fun p => (c p).zFin 𝔭 - (c p).z / Module.finrank ℚ (Fld m)) ∈ units P := by
    convert Submodule.smul_mem _ (step 𝔭)⁻¹ (u b) using 2 with p; rw [Pi.smul_apply, e _ (f p), smul_eq_mul]; field_simp
  have pos {u} (h : u ∈ units P) : u ⊔ 0 ∈ (total P).Convex := (total P).sup_mem (Divisors.unit_mem h) (zero_mem _)
  have key (c : Chain m) : max (c.zFin 𝔭 - c.z / Module.finrank ℚ (Fld m)) 0 = c.zFin 𝔭 :=
    c.z_nonneg.eq_or_lt.elim (fun z => by simp [← z, c.zFin_nonneg]) fun z => by rw [c.zFin_of_z_pos z]; exact max_eq_right (sub_nonpos.2 (by positivity))
  refine ⟨unit, Set.mem_of_eq_of_mem (funext fun p => ?_) (pos (u b)), Set.mem_of_eq_of_mem (funext fun p => ?_) (pos (neg_mem unit))⟩
  · rw [← key, max_mul_of_nonneg _ _ s.le, ← e _ (f p), zero_mul]; rfl
  · have := key (c p); simp only [Pi.sup_apply, Pi.neg_apply, Pi.zero_apply]; grind

variable [RankOne m]

theorem exists_bandOrder_le (d : Continuous ψ) (s : HasCompactSupport ψ) :
    ∃ C > 0, ∀ c : Chain m, c.IsFixed → ∀ a ≥ 0, (∀ σ, ψ σ ≠ 0 → graph c σ ≤ a) → band c ψ ≤ C * a := by
  obtain ⟨K, k⟩ := (s.mul_right (f' := fun σ => (rexp (-|σ|))⁻¹)).exists_bound_of_continuous (d.mul (.inv₀ (by fun_prop) (by simp)))
  obtain ⟨C, _, sum⟩ := GraphBandOrders.exists_sum_le m
  have := (norm_nonneg _).trans (k 0)
  refine ⟨K * C + 1, by positivity, fun c f a p l => ?_⟩
  rw [band, ← tsum_subtype_eq_of_support_subset (f := fun σ => graph c σ * ψ σ) (s := {σ | graph c σ ≠ 0}) fun _ => left_ne_zero_of_mul]
  refine tsum_le_of_sum_le' (by positivity) fun s => (Finset.sum_le_sum (g := fun σ => K * a * rexp (-|σ.1|)) fun σ _ => ?_).trans ?_
  · by_cases z : ψ σ = 0
    · rw [z, mul_zero]; positivity
    have := graph_nonneg c σ
    grw [(mul_inv_le_iff₀ (exp_pos _)).1 (le_of_abs_le (k σ)), l σ z]; linarith
  rw [← Finset.mul_sum]
  exact (mul_le_mul_of_nonneg_left (sum c f s) (by positivity)).trans (by linarith)

theorem exists_meet (d : Continuous ψ) (s : HasCompactSupport ψ) (𝔭 : Place (Fld m)) :
    ∃ C ≥ 1, ∀ c : Chain m, c.IsFixed → min (c.zFin 𝔭 * step 𝔭) (band c ψ) ≤ C * (c.fieldMirror.zFin 𝔭 * step 𝔭) := by
  obtain ⟨C, _, le⟩ := exists_bandOrder_le (m := m) d s
  obtain ⟨r, low⟩ := s.isCompact.bddBelow
  have st : 0 < step 𝔭 := GraphBandOrders.step_pos
  refine ⟨max 1 (max (rexp (-r)) (C * rexp (-r))), le_sup_left, fun c f => ?_⟩
  have := c.fieldMirror.zFin_nonneg 𝔭
  obtain z | z := (c.zFin_nonneg 𝔭).eq_or_lt
  · exact min_le_of_left_le (by rw [← z, zero_mul]; positivity)
  obtain l | l := le_or_gt (c.zFin 𝔭 * step 𝔭) (rexp (-r) * (c.fieldMirror.zFin 𝔭 * step 𝔭))
  · exact min_le_of_left_le (l.trans (by gcongr; simp))
  refine min_le_of_right_le ((le c f (rexp (-r) * (c.fieldMirror.zFin 𝔭 * step 𝔭)) (by positivity) fun σ ne => ?_).trans (by rw [← mul_assoc]; gcongr; simp))
  have near : rexp (-σ) * (c.fieldMirror.zFin 𝔭 * step 𝔭) ≤ rexp (-r) * (c.fieldMirror.zFin 𝔭 * step 𝔭) := by gcongr; exact low (subset_closure ne)
  by_contra! lt
  linarith [(GraphBandOrders.graph_mass f (lt.trans_le' (by positivity)).ne' 𝔭).2 (min_lt_of_right_lt (near.trans_lt lt))]

theorem exists_order {c : Chain m} (f : c.IsFixed) : ∃ o : (Z → ℝ) →ₗ[ℝ] ℝ, ∀ θ ∈ smooth Z, o θ = band c (trace θ) := by
  have sum (θ : smooth Z) : Summable fun σ => graph c σ * trace θ.1 σ :=
    let ⟨K, k⟩ := (θ.2.2.mul_right (f' := fun σ => (rexp (σ / 2))⁻¹)).exists_bound_of_continuous (θ.2.1.continuous.mul (.inv₀ (by fun_prop) (by simp)))
    summable_graph f (C := K) fun σ => (mul_inv_le_iff₀ (exp_pos _)).1 (by simpa using k σ)
  exact (LinearMap.exists_extend (⟨⟨fun θ => band c (trace θ.1), fun a b => (tsum_congr fun _ => mul_add ..).trans ((sum a).tsum_add (sum b))⟩,
    fun _ _ => (tsum_congr fun _ => mul_left_comm ..).trans tsum_mul_left⟩ : smooth Z →ₗ[ℝ] ℝ)).imp fun _ e θ h => DFunLike.congr_fun e ⟨θ, h⟩

theorem exists_divisor (k : IsChains c) (d : ContDiff ℝ ∞ ψ) (s : HasCompactSupport ψ) (pos : ∀ σ, 0 ≤ ψ σ) :
    ∃ V ∈ (total P).Div, 0 ≤ V ∧ ∀ p, (c p).z = 0 → V p = band (c p) ψ := by
  obtain ⟨⟨H, _, h, -, e⟩, N, u, le, fin⟩ := And.intro (k.flatOn_finite_band d s) (k.exists_cover d.continuous s)
  refine ⟨H ⊓ N ⊔ 0, sup_div (inf_div (mem_div h) (mem_div (Divisors.unit_mem u))) (zero_mem _), le_sup_right, fun p z => ?_⟩
  by_cases f : Graph.IsFinite (c p)
  · simp [← (e p f).1, le p f, band_nonneg _ pos]
  simp [band, fun σ => of_not_not (mt (isFinite_of_graph (σ := σ) (k.fixed p)) f), not_lt.1 (mt (fin p (.inl z)) f)]

theorem exists_base (k : IsChains c) (B : Boxes (Fld m) Z ι) (plain : ∀ {J φ ψ}, B.Divides J φ ψ → φ ≤ ψ) (supply : ∀ {ψ}, ψ ∈ 𝒯 → ψ ∈ smooth Z ∧ 0 ≤ ψ) :
    ∃ D : Base B (total P) 𝒯, (∀ T M J, D.IsThick T M J) ∧ (∀ J p, D.fibre J p = (c p).zFin (B.prime J)) ∧
      (∀ 𝔭 p, D.z 𝔭 p = (c p).zFin 𝔭 * step 𝔭 ∧ D.z' 𝔭 p = (c p).fieldMirror.zFin 𝔭 * step 𝔭) ∧ ∀ ψ ∈ 𝒯, ∀ p, (c p).z = 0 → D.band ψ p = band (c p) (trace ψ) := by
  have := HasField.neZero m
  choose order eq using fun p => exists_order (Z := Z) (k.fixed p)
  have ex (θ : Z → ℝ) (h : θ ∈ smooth Z ∧ 0 ≤ θ) : ∃ V ∈ (total P).Div, 0 ≤ V ∧ (θ = 0 → V = 0) ∧ ∀ p, (c p).z = 0 → V p = order p θ := by
    obtain rfl | ne := eq_or_ne θ 0
    · exact ⟨0, by simp⟩
    simpa [ne, eq _ θ h.1] using exists_divisor k h.1.1 h.1.2 fun _ => h.2 _
  choose! V div pos zero val using ex
  have fast := leg_convex k.fixed fun b => Set.mem_of_eq_of_mem (funext fun p => (val_anomalyExponent (c p) b).symm) (k.unit (anomalyExponent b).val)
  have slow := leg_convex (k.fixed · |>.isFixed_fieldMirror) fun b =>
    Set.mem_of_eq_of_mem (funext fun p => (val_fmirror_anomalyExponent (c p) b).symm) (k.unit (anomalyExponent b).exponentFieldMirror.val)
  have leg (c : Chain m) (𝔭 : Place (Fld m)) : 0 ≤ c.zFin 𝔭 * step 𝔭 := mul_nonneg (c.zFin_nonneg 𝔭) GraphBandOrders.step_pos.le
  have sharp {c : Chain m} {𝔭 : Place (Fld m)} (l : 0 < c.zFin 𝔭 * step 𝔭) : c.z = 0 := GraphBandOrders.sharp_of_pos (pos_of_mul_pos_left l GraphBandOrders.step_pos.le)
  have nonneg {θ} (h : θ ∈ smooth Z) (l : 0 ≤ θ) (p) : 0 ≤ order p θ := eq p θ h ▸ band_nonneg _ fun _ => l _
  have mono {θ θ'} (a : θ ∈ smooth Z) (b : θ' ∈ smooth Z) (l : θ ≤ θ') (p) : order p θ ≤ order p θ' := by simpa using nonneg (sub_mem b a) (sub_nonneg.2 l) p
  refine ⟨{
    fast p := (c p).z / Module.finrank ℚ (Fld m)
    fibre J p := (c p).zFin (B.prime J)
    fibre_nonneg _ p := (c p).zFin_nonneg _
    fibre_class J j := have u := nsmul_mem (fast (B.prime J)).1 j
      ⟨add_mem (fast (B.prime J)).2.2 (Divisors.unit_mem u), by rw [sub_eq_add_neg]; exact add_mem (fast (B.prime J)).2.2 (Divisors.unit_mem (neg_mem u))⟩
    z 𝔭 p := (c p).zFin 𝔭 * step 𝔭
    z' 𝔭 p := (c p).fieldMirror.zFin 𝔭 * step 𝔭
    legs_div 𝔭 := ⟨mem_div (fast 𝔭).2.1, mem_div (slow 𝔭).2.1⟩
    legs_nonneg _ := ⟨fun _ => leg .., fun _ => leg ..⟩
    fibre_le J := ⟨(step (B.prime J))⁻¹, inv_nonneg.2 GraphBandOrders.step_pos.le, fun p => by
      rw [abs_of_nonneg ((c p).zFin_nonneg _), le_inv_mul_iff₀' GraphBandOrders.step_pos]⟩
    flat_fibre _ J := ⟨⟨_, Divisors.unit_mem (fast (B.prime J)).1, fun p q => by simp [sharp (lt_min_iff.1 q).1]⟩,
      _, Divisors.unit_mem (neg_mem (fast (B.prime J)).1), fun p q => by simp [sharp (lt_min_iff.1 q).1]⟩
    thetas := smooth Z
    order
    order_nonneg := nonneg
    theta := V
    theta_div a b := ⟨div _ ⟨a, b⟩, pos _ ⟨a, b⟩, fun _ p q => val _ ⟨a, b⟩ p (sharp q)⟩
    order_meet 𝔭 θ a b := (exists_meet a.1.continuous a.2 𝔭).imp fun C ⟨one, l⟩ => ⟨by positivity, fun p => by
      simp only [Pi.inf_apply]
      rw [abs_of_nonneg (le_min (leg ..) (nonneg a b p)), mul_min_of_nonneg _ _ (by positivity), eq p θ a]
      exact le_min (min_le_of_left_le (le_mul_of_one_le_left (leg ..) one)) (l _ (k.fixed p))⟩
    flat 𝔭 θ a := by
      obtain ⟨H, K, x, y, e⟩ := k.flatOn_finite_band a.1 a.2
      replace e (p) (q : 0 < min ((c p).zFin 𝔭 * step 𝔭) ((c p).fieldMirror.zFin 𝔭 * step 𝔭)) := e p <| isFinite_of_graph (k.fixed p) (GraphBandOrders.exists_graph (k.fixed p)
        (pos_of_mul_pos_left (lt_min_iff.1 q).1 GraphBandOrders.step_pos.le) (pos_of_mul_pos_left (lt_min_iff.1 q).2 GraphBandOrders.step_pos.le)).choose_spec
      exact ⟨⟨H, x, fun p q => (eq p θ a).trans (e p q).1⟩, K, y, fun p q => neg_eq_iff_eq_neg.2 ((eq p θ a).trans (e p q).2)⟩
    slack _ := 0
    slack_mem _ := ⟨zero_mem _, le_rfl⟩
    near h := .of_forall fun _ => ⟨_, (supply h).1, le_rfl, (add_zero _).ge⟩
    band := V
    band_mem_div h := div _ (supply h)
    bandFunctionNonneg h := pos _ (supply h)
    band_le h a l _ p q := (val _ (supply h) p (sharp q)).trans_le (mono (supply h).1 a l p)
    leBandFunction _ _ h := .of_forall fun _ _ a l => ⟨0, le_rfl, fun p q => by simpa [val _ (supply h) p (GraphBandOrders.sharp_of_pos q)] using mono a (supply h).1 (by simpa using l) p⟩
    divides _ _ d a b l l' := ⟨1, one_pos, fun p => min_le_of_right_le (mono a b (l.trans ((plain d).trans l')) p)⟩ },
    Base.isThick_of_zero _ fun _ => zero 0 ⟨zero_mem _, le_rfl⟩ rfl, fun _ _ => rfl, fun _ _ => ⟨rfl, rfl⟩, fun ψ h p z => (val _ (supply h) p z).trans (eq p ψ (supply h).1)⟩

end

variable {n N : ℕ} [HasField n] [IsPrincipalIdealRing (𝓞 (Fld n))] [NeZero n] [IsGauss (Fld n)] {Ω : Set P} {x : P → Pair n} {S : Finset (Place (Fld n))}

theorem main (places : Hecke.Places Ω (fun p => (x p).chain) fun p => graph (x p).det) (k : IsChains fun p => (x p).det) (good : ∀ 𝔭 ∉ S, ∃ G : Hecke.Good n N, G.v = 𝔭)
    (B : Boxes (Fld n) Z ι) (plain : ∀ {J φ ψ}, B.Divides J φ ψ → φ ≤ ψ) (supply : ∀ {ψ}, ψ ∈ 𝒯 → ψ ∈ smooth Z ∧ 0 ≤ ψ) :
    ∃ D : Base B (total P) 𝒯, D.LiesOver N Ω S x ∧ (∀ T M J, D.IsThick T M J) ∧ (∀ J p, D.fibre J p = (x p).det.zFin (B.prime J)) ∧
      ∀ ψ ∈ 𝒯, ∀ p : Ω, D.band ψ p = band (x p).det (trace ψ) := by
  obtain ⟨D, thick, fibre, legs, eq⟩ := exists_base (m := base n) k B plain supply
  replace eq (ψ h) (p : Ω) := eq ψ h p ((z_eq_of_fieldAnomaly (x p).first).trans (places.sharp p))
  refine ⟨D, ⟨places, good, fun G => ⟨funext fun p => (legs _ _).1.trans (G.orders places p).1, funext fun p => (legs _ _).2.trans (G.orders places p).2⟩,
    fun {ψ} h => ?_⟩, thick, fibre, eq⟩
  obtain ⟨C, pos, le⟩ := exists_bandOrder_le (m := base n) (supply h).1.1.continuous (supply h).1.2
  refine ⟨2 * C, by positivity, fun p (q : 0 < D.band ψ p) => by_contra fun no => ?_⟩
  have := (eq ψ h p).trans_le <| le _ (k.fixed p) (D.band ψ p / (2 * C)) (by positivity) fun σ ne => (le_div_iff₀' (by positivity)).2 <|
    le_of_not_ge fun l => no ⟨_, subset_closure ne, by rwa [Z.pos_real, neg_neg]⟩
  rw [mul_div_assoc', le_div_iff₀ (by positivity)] at this
  linarith [mul_pos pos q]

end FormsAsCovers.Period.Plain
