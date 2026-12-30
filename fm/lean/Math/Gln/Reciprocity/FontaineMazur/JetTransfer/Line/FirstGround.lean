import Gln.Reciprocity.FontaineMazur.JetTransfer.Line.LimitsOfFamilies
import Gln.Reciprocity.FontaineMazur.JetTransfer.Line.FiltrationStep
import Gln.Reciprocity.FontaineMazur.JetTransfer.Line.Bounds
import Gln.Reciprocity.FontaineMazur.GrowingRank.PolynomialLine.VanishingOrder

open Finset Filter Topology MetricLattice CompleteMetricLattice ValuedModule RankModule ParabolicBundle
open RealFiltration (indicator lovasz)
open scoped NNReal RealInnerProductSpace
noncomputable section
namespace FontaineMazurTheory.Transfer

namespace LineFamily
open NumberField IsDedekindDomain Discrete CatZeroCone EuclideanCone ModP FiltrationCone FontaineMazurTheory.Window Plane
open Real (exp log)

variable {F : Type} [Field F] [NumberField F] {X : FiltrationCone F}

open EuclideanCone.Ultralimit FastGrowingBounds

local notation "𝒰" => (hyperfilter ℕ : Filter ℕ)

variable {Λ : DepthSpace} {G : Ground Λ} {P : PrimeDepths Λ} {V : FieldDepths P F} {n : ℝ}
  {π : Model.ReceivesFamilies G.toBundle V X.toAdelicModel} {Φ : Formats G V}
  (β : Φ.Beside π (α := fun h => Fin (⌊n * h⌋₊ + 1)) fun _ => default)

theorem jetsIn_eq_sup (c : OnePoint (𝓞 F)) (N m : ℕ) (Y : X.M.Sub Unit) :
    jetsIn (pt c) (N + 1) m Y = Format.ordinary X.M (Format.vanishing N c m) ⊔ Y.pow _ := by
  have zero : Format.ordinary X.M (Format.vanishing N c m) = jetsIn (pt c) (N + 1) m ⊥ := by
    ext x
    simp only [Format.mem_ordinary, Format.mem_vanishing, ← Format.dual_comp_onTuples, jetsIn, Sub.mem_comap, Sub.mem_box]
    refine forall_comm.trans (forall_congr' fun j => ?_)
    split_ifs with h <;> simp [h, Module.forall_dual_apply_eq_zero_iff, funext_iff]
  have const : Y.pow (Fin (N + 1)) = (Sub.box fun _ => Y).comap (jetMatrix (pt c) (N + 1) (N + 1)) := by
    have := congrArg (·.step 1) (map_expansionHom_pow (pt c) (N + 1) (indicator Y))
    rw [← show (indicator Y).step 1 = Y by simp [RealFiltration.step_indicator]]
    exact this.symm
  rw [zero, const]
  refine (eq_of_le_of_val_le (sup_le (Sub.comap_mono _ (Sub.box_mono fun j => by split_ifs <;> simp))
    (Sub.comap_mono _ (Sub.box_mono fun j => by split_ifs <;> simp))) ?_).symm
  have meet : jetsIn (pt c) (N + 1) m ⊥ ⊓ (Sub.box fun _ => Y).comap (jetMatrix (pt c) (N + 1) (N + 1)) =
      (Sub.box fun j : Fin (N + 1) => (if j < m then ⊥ else ⊤) ⊓ Y).comap (jetMatrix (pt c) (N + 1) (N + 1)) := by
    ext x
    simp [jetsIn, Sub.mem_comap, Sub.mem_box, forall_and]
  rw [jetsIn] at meet
  rw [eq_sub_of_add_eq (ValuedLattice.val_sup_add_val_inf ..), meet]
  simp only [val_eq_dim, dim_comap_of_isUnit (isUnit_jetMatrix ..), dim_box, ← sum_add_distrib, ← sum_sub_distrib]
  exact sum_le_sum fun j _ => by split_ifs <;> simp

theorem Near.jetsIn {S S'} (h : Near 1 π.Lim S S') (c : OnePoint (𝓞 F)) (τ : ℝ) :
    Tends β (fun k => jetsIn (pt c) _ ⌊τ * 2 ^ k⌋₊ (S k)) (jetsOn (Φ.lineSub n c) τ S') := by
  simp only [jetsIn_eq_sup]
  exact (isLimit_tends β).sup (.of (β.left (Format.moderate_lineFamily n c τ))) (h.right β)

theorem coe_scale (k : ℕ) : (dyadicScale k : ℝ) = 2 ^ k := by simp [dyadicScale]

theorem exists_stair_bound {x : ℕ → Subbundle X.M} (fin : ∀ k, x k ∈ Subbundle.finiteDegree X.M) {c} {z : X} {Z B}
    (fibre : Near 1 π.Lim (fun k => Subbundle.fibre c (x k)) B) (conv : π.Converges z Z) (cont : Continuous Z.step)
    (small : Tendsto (fun k => lag c (dyadicScale k • rep z k) (x k) / dyadicScale k) 𝒰 (𝓝 0)) {u : ℕ → ℝ} {v t σ : ℝ}
    (lim : Tendsto u 𝒰 (𝓝 v)) (ht : 0 ≤ t) (hσ : 0 ≤ σ) (b : ℝ) (N : ℕ) :
    ∃ f : ℕ → ℝ, Tendsto f 𝒰 (𝓝 (t * v + σ * ∑ i ∈ range N, (v - val (B ⊓ Z.step (b - i * σ))))) ∧
      ∀ k e y, x k ≤ y → val y ≤ u k →
        relVal (y.sections e) (stair (fun τ => jetsIn c e ⌊τ * 2 ^ k⌋₊) (rep z k).step t σ b N) ≤ f k * 2 ^ k := by
  have unit := tendsto_two_pow.const_div_atTop 1
  have total := (((unit.const_add t).mul lim).add ((unit.const_add σ).mul (tendsto_finsetSum (range N) fun i _ => lim.sub
    ((isLimit_families π).near.inf fibre
      (near_step conv cont (represents_rep z) (tendsto_const_nhds (x := b - i * σ)))).tendsto_val))).add small
  simp only [add_zero] at total
  refine ⟨_, total, fun k e y le hy => ?_⟩
  have := relVal_stair_le (s := c) (e := e) (jumps_rep z k).choose_spec (fin k) le (mul_nonneg ht (dyadicScale k).coe_nonneg)
    (mul_nonneg hσ (dyadicScale k).coe_nonneg) hy (b * dyadicScale k) N
  simp only [stair_mul, ← mul_assoc, ← sub_mul, step_smul_mul _ (dyadicScale_pos k)] at this
  rw [coe_scale] at this ⊢
  refine this.trans_eq ?_
  generalize ∑ i ∈ range N, (_ : ℝ) = s
  field_simp

theorem exists_lower_bound {x : ℕ → Subbundle X.M} (fin : ∀ k, x k ∈ Subbundle.finiteDegree X.M) {ι : Type} [Fintype ι]
    {c : ι → OnePoint F} {z : ι → X} {Z : ι → RealFiltration G.Sub} (conv : ∀ i, π.Converges (z i) (Z i))
    (cont : ∀ i, Continuous (Z i).step) (fibre : ∀ i, Near 1 π.Lim (fun k => Subbundle.fibre (c i) (x k)) ((Z i).step 0))
    (small : ∀ i, Tendsto (fun k => lag (c i) (dyadicScale k • rep (z i) k) (x k) / dyadicScale k) 𝒰 (𝓝 0)) {Δ σ : ℝ}
    (deg : Tendsto (fun k => (x k).quotientDegree / 2 ^ k) 𝒰 (𝓝 Δ)) (hσ : 0 ≤ σ) :
    ∃ d : ℕ → ℝ, Tendsto d 𝒰 (𝓝 Δ) ∧ ∀ k e : ℕ, e * val (x k) - d k * 2 ^ k ≤
      val ((x k).sections e ⊓ univ.inf fun i => jetsIn (c i) e ⌊σ * 2 ^ k⌋₊ ((rep (z i) k).step (-σ))) := by
  have each (i) : ∃ f : ℕ → ℝ, Tendsto f 𝒰 (𝓝 0) ∧ ∀ k e : ℕ,
      relVal ((x k).sections e) (jetsIn (c i) e ⌊σ * 2 ^ k⌋₊ ((rep (z i) k).step (-σ))) ≤ f k * 2 ^ k := by
    obtain ⟨f, lim, le⟩ := exists_stair_bound fin (fibre i) (conv i) (cont i) (small i) (fibre i).tendsto_val (le_refl 0) hσ 0 1
    refine ⟨f, by simpa using lim, fun k e => ?_⟩
    replace le := le k e (x k) le_rfl (MetricLatticeHom.val_map ..).ge
    simp only [stair, range_one, inf_singleton, Nat.cast_zero, zero_add, one_mul, zero_sub] at le
    exact (relVal_mono le_rfl inf_le_right).trans le
  choose f lim le using each
  refine ⟨fun k => (x k).quotientDegree / 2 ^ k + ∑ i, f i k,
    by simpa using deg.add (tendsto_finsetSum univ fun i _ => lim i), fun k e => le_trans ?_ (le_val_inf (fin k) _)⟩
  rw [add_mul, div_mul_cancel₀ _ (by positivity), sum_mul]
  linarith [sum_le_sum (s := univ) fun i _ => le i k e]

theorem tendsto_length {a : ℝ} (h : 0 < a) : Tendsto (fun k : ℕ => ((⌊a * 2 ^ k⌋₊ + 1 : ℕ) / 2 ^ k : ℝ)) 𝒰 (𝓝 a) := by
  simpa [add_div] using (tendsto_floor h.le).add (tendsto_two_pow.const_div_atTop 1)

theorem eventually_exists_hull {x : ℕ → Subbundle X.M} {K : ℕ} (hK : 0 < K) {c : Fin K → OnePoint F} (inj : c.Injective)
    {Y : Fin K → ℕ → X.M.Sub Unit} {Y' : Fin K → G.Sub} (hY : ∀ i, Near 1 π.Lim (Y i) (Y' i)) {d : ℕ → ℝ} {Δ σ n' u v : ℝ}
    (hσ : 0 < σ) (pos : 0 < n') (hn : n ≤ n') (hu : ∀ i, val (Y' i) ≤ u) (hv : u + n' / (K * σ) + Δ / n' < v)
    (hd : Tendsto d 𝒰 (𝓝 Δ)) (lower : ∀ k e : ℕ, e * val (x k) - d k * 2 ^ k ≤
      val ((x k).sections e ⊓ univ.inf fun i => jetsIn (c i) e ⌊σ * 2 ^ k⌋₊ (Y i k))) :
    ∀ᶠ k in 𝒰, ∃ y, x k ≤ y ∧
      (univ.inf fun i => jetsIn (c i) _ ⌊σ * 2 ^ k⌋₊ (Y i k)) ≤ y.sections (⌊n * 2 ^ k⌋₊ + 1) ∧ val y ≤ v := by
  obtain ⟨u', lt, lt'⟩ := exists_between (lt_sub_iff_add_lt.2 (lt_sub_iff_add_lt.2 hv))
  filter_upwards [eventually_all.2 fun i => (hY i).tendsto_val.eventually_le_const ((hu i).trans_lt lt),
    ((((tendsto_length pos).div ((tendsto_floor hσ.le).const_mul (K : ℝ)) (by positivity)).const_add u').add
      (hd.div (tendsto_length pos) pos.ne')).eventually_le_const (u := v) (by linarith),
    (tendsto_two_pow.const_mul_atTop hσ).eventually_ge_atTop 1] with k le le' one
  obtain ⟨y, h1, h2, h3⟩ := exists_hull (e := ⌊n * 2 ^ k⌋₊ + 1) (e' := ⌊n' * 2 ^ k⌋₊ + 1) (m := ⌊σ * 2 ^ k⌋₊) ⟨c, inj⟩ (Y · k) (x k)
    (by gcongr) (by omega) (mul_pos (by simpa) (Nat.floor_pos.2 one)) ((val_nonneg _).trans (le ⟨0, hK⟩)) le (lower k _)
  refine ⟨y, h1, h2, h3.trans (le_of_eq_of_le ?_ le')⟩
  simp only [Pi.div_apply, Fintype.card_fin]
  field_simp

section Hull

variable {β} {x : ℕ → Subbundle X.M} {H : ∀ k : ℕ, X.M.Sub (Fin (⌊n * 2 ^ k⌋₊ + 1))} {H' : G.Sub} {v : ℝ} (hH : Tends β H H')
  (pos : 0 < n) (hull : ∀ᶠ k in 𝒰, ∃ y, x k ≤ y ∧ H k ≤ y.sections _ ∧ val y ≤ v) {z : X} {Z : RealFiltration G.Sub}
  (conv : π.Converges z Z) (cont : Continuous Z.step)
include hH pos hull conv cont

theorem descends_of_hull (fin : ∀ k, x k ∈ Subbundle.finiteDegree X.M) {c B}
    (fibre : Near 1 π.Lim (fun k => Subbundle.fibre (pt c) (x k)) B)
    (small : Tendsto (fun k => lag (pt c) (dyadicScale k • rep z k) (x k) / dyadicScale k) 𝒰 (𝓝 0)) :
    Descends n v (Φ.lineSub n c) H' B Z := fun t τ ht hτ b N => by
  obtain ⟨f, lim, le⟩ := exists_stair_bound fin fibre conv cont small (tendsto_const_nhds (x := v)) ht hτ b N
  have stairs : Tends β (fun k => stair (fun τ => jetsIn (pt c) _ ⌊τ * 2 ^ k⌋₊) (rep z k).step t τ b N)
      (stair (jetsOn (Φ.lineSub n c)) Z.step t τ b N) :=
    (isLimit_tends β).inf ((Near.of π.bot).jetsIn β c t) ((isLimit_tends β).finset_inf (range N) fun i : ℕ =>
      (near_step conv cont (represents_rep z) (tendsto_const_nhds (x := b - (i + 1) * τ))).jetsIn β c (t + (i + 1) * τ))
  refine le_of_tendsto_of_tendsto ((tendsto_length pos).mul ((isLimit_tends β).tendsto_relVal hH stairs)) lim ?_
  filter_upwards [hull] with k ⟨y, h1, h2, h3⟩
  rw [div_mul_div_cancel₀' (by positivity), div_le_iff₀ (by positivity)]
  exact (relVal_mono h2 le_rfl).trans (le k _ y h1 h3)

theorem le_lengthMod_of_hull (Q : ResiduePoint (𝓞 F)) (rank : Tendsto (fun k => val (x k)) 𝒰 (𝓝 (1 / 2))) {d : ℕ → ℝ} {Δ δ : ℝ}
    (hδ : 0 ≤ δ) (hd : Tendsto d 𝒰 (𝓝 Δ)) (lower : ∀ k : ℕ, (⌊n * 2 ^ k⌋₊ + 1 : ℕ) * val (x k) - d k * 2 ^ k ≤ val (H k))
    (apart : ∀ a > 0, Tendsto (fun k => val ((X.reductionAt Q).subbundleHom (x k) ⊓
      (X.reductionAt Q).subbundleHom (Subbundle.const _ ((rep z k).step a)))) 𝒰 (𝓝 0)) :
    size (δ • V Q.ideal) * (1 - v - Δ / n) ≤ lengthMod (δ • V Q.ideal) H' (G.tensor.right (Z.step 0)) := by
  refine ge_of_tendsto (x := 𝓝[>] 0) (tendsto_nhdsWithin_of_tendsto_nhds (tendsto_const_nhds.lengthMod tendsto_const_nhds
    ((G.tensor.continuous_right.comp cont).tendsto 0))) (eventually_nhdsWithin_of_forall fun a ha => ?_)
  have lim := (((rank.add rank).sub_const v).sub (hd.div (tendsto_length pos) pos.ne')).sub (apart a ha)
  rw [add_halves, sub_zero] at lim
  refine hH.le_lengthMod β Q ((near_step conv cont (represents_rep z) (tendsto_const_nhds (x := a))).right β) hδ lim ?_
  filter_upwards [hull] with k ⟨y, h1, h2, h3⟩
  have same : val ((X.reductionAt Q).app (H k)) = val (H k) := ((X.reductionAt Q).toMetricLatticeHom _).val_map _
  have pos : (0 : ℝ) < (⌊n * 2 ^ k⌋₊ + 1 : ℕ) := by positivity
  have eq : d k / ((⌊n * 2 ^ k⌋₊ + 1 : ℕ) / 2 ^ k) * (⌊n * 2 ^ k⌋₊ + 1 : ℕ) = d k * 2 ^ k := by field_simp
  rw [relVal, same, le_div_iff₀ pos, Pi.div_apply]
  linarith [lower k, val_app_inf_le (X.reductionAt Q) h1 h2 ((rep z k).step a), mul_le_mul_of_nonneg_left h3 pos.le]

end Hull

theorem exists_isCurve_converges [Registers G] {W : ReceivesPaths X G V} (hW : ∀ x, W.point x = π.point (x 0))
    (Q : ResiduePoint (𝓞 F)) {ℓ : ℕ} [Fact ℓ.Prime] (eq : Q.p = ℓ) {κ : ℝ} (hκ : 0 < κ) :
    ∃ (Ω : LimitBundleFiltration X) (w₀ w₀' m₀ : _), IsCurve Q Ω w₀ w₀' m₀ ∧ (∀ c, π.Converges (w₀ c) (w W ℓ κ c)) ∧
      (∀ c, π.Converges (w₀' c) (w' W ℓ κ c)) ∧ ∀ c, π.Converges (m₀ c) (m W ℓ κ c) := by
  lift κ to ℝ≥0 using hκ.le
  obtain ⟨Ω, curve⟩ := exists_isCurve X Q eq (ν := κ) hκ
  have conv (z : X) [IsCentered z] : π.Converges (κ • z) (κ • π.point z) :=
    (show π.point _ = κ • π.point z from π.toReceives.map_smul z κ) ▸ π.converges _
  have : IsCentered (opposite X ℓ) := by obtain ⟨g, I, -, eq⟩ := isOppositeInfo_opposite X ℓ; rw [eq]; infer_instance
  refine ⟨Ω, _, _, _, curve, fun c => ?_, fun c => ?_, fun c => ?_⟩
  · simpa [w, ReceivesPaths.window, hW, path_dilate] using conv (win X ℓ (flat ℓ) κ c)
  · have := π.toReceives.map_coneAdd (win X ℓ (flat ℓ) κ c) (opposite X ℓ)
    simp only [Model.ReceivesFamilies.toReceives_point] at this
    simpa [w', w, ReceivesPaths.window, hW, path_dilate, this, smul_coneAdd] using conv (win X ℓ (flat ℓ) κ c ∔ opposite X ℓ)
  · simpa [m, ReceivesPaths.window, hW, path_dilate] using conv (win X ℓ (steep ℓ) κ c)

include β in
theorem hasBounds_first [Registers G] {W : ReceivesPaths X G V} (hW : ∀ x, W.point x = π.point (x 0))
    {L : Line G.toBundle V n} (hL : L.sub = Φ.lineSub n) (Q : ResiduePoint (𝓞 F)) {ℓ : ℕ} [Fact ℓ.Prime] (eq : Q.p = ℓ) :
    HasBounds W ℓ Q.ideal L := by
  classical
  intro κ σ n' v K hκ hσ hK hn hv c
  obtain ⟨Ω, w₀, w₀', m₀, curve, hw, hw', hm⟩ := exists_isCurve_converges hW Q eq hκ
  have cont := continuous_steps W ℓ hκ
  obtain ⟨ζ, s, hζ, s0, small, fin, lags, deg⟩ := curve.exists_steps (insert c (univ.image fun i : Fin K => .some i.1))
  have apart (a) := curve.tendsto_val_inf (a := a) hζ s0 c
  have fibre (c) : Near 1 π.Lim (fun k => Subbundle.fibre (pt c) ((ζ k).step (s k))) ((w W ℓ κ c).step 0) :=
    near_step (hw c) (cont c).1 (curve.represents hζ c) small
  obtain ⟨x, hx⟩ : ∃ x : ℕ → _, ∀ k, (ζ k).step (s k) = x k := ⟨_, fun _ => rfl⟩
  simp only [hx] at fin lags deg apart fibre
  have rank : Tendsto (fun k => val (x k)) 𝒰 (𝓝 (1 / 2)) := by
    rw [← val_B W (ℓ := ℓ) hκ c, B]
    simpa only [MetricLatticeHom.val_map] using (fibre c).tendsto_val
  have on (c) := (fibre c).tendsto_inner (hm (.some 0)) (represents_rep _)
  replace deg := deg.add ((on (.some 0)).sub (on .infty))
  simp only [sub_add_cancel, coe_scale] at deg
  rw [← weight, ← B, weight_m_B W hκ, ← weight, weight_m_step_of_ne W _ (by simp), sub_zero, zero_add] at deg
  have hY (i : Fin K) := near_step (hw (.some i.1)) (cont _).1 (represents_rep _) (tendsto_const_nhds (x := -σ))
  have hH := (isLimit_tends β).finset_inf univ fun i => (hY i).jetsIn β (.some i.1) σ
  obtain ⟨d, hd, lower⟩ := exists_lower_bound fin (c := fun i : Fin K => pt (.some i.1)) (fun i => hw (.some i.1))
    (fun i => (cont _).1) (fun i => fibre _)
    (fun i => lags (.some i.1) (mem_insert_of_mem (mem_image_of_mem _ (mem_univ i))) w₀ (.inl rfl)) deg hσ.le
  have hull := eventually_exists_hull (n := n) hK (c := fun i : Fin K => pt (F := F) (.some i.1))
    (fun i j h => by simpa [Fin.ext_iff] using h) hY hσ (L.pos.trans hn) hn.le (u := 1 / 2 + σ / κ)
    (fun i => sub_le_iff_le_add'.1 ((le_of_abs_le (abs_val_step_w_le W hκ _ _)).trans (by rw [abs_neg, abs_of_pos hσ]))) hv hd lower
  simp only [family, hL]
  exact ⟨descends_of_hull hH L.pos hull (hw c) (cont c).1 fin (fibre c) (lags c (mem_insert_self ..) w₀ (.inl rfl)),
    descends_of_hull hH L.pos hull (hm c) (cont c).2.2 fin (fibre c) (lags c (mem_insert_self ..) m₀ (.inr rfl)),
    fun δ hδ => le_lengthMod_of_hull hH L.pos hull (hw' c) (cont c).2.1 Q rank hδ hd
      (fun k => (lower k _).trans (val_mono inf_le_right)) apart⟩

end LineFamily

end FontaineMazurTheory.Transfer
