import Gln.GaussianModel.RankTwo.Leaf.Jensen.CoarseLattice
import Gln.GaussianModel.RankTwo.Leaf.Jensen.SectionVolume

noncomputable section
namespace RankTwoForms.Leaf.Jensen
open GaussianFoundations GaussianFoundations.Galois Maass Planes Lin.Sub Filter Topology ValuedField Finset
open GaussianFoundations.Motives (Qbar)

variable {τ : Scale} {F K : Lin} [Tensor F] [Tensor K] [ValuedField K] {𝒜 : Line τ F} {𝓕 : Functions 𝒜} {U : Set Site} {d : ℕ} {δ η : ℝ}

def sample (d : ℕ) : Weight Angle where
  toLinearMap := (d : ℝ)⁻¹ • ∑ i ∈ range d, .proj (arc d i).1
  nonneg' _ _ h := by simpa using mul_nonneg (by simp) (sum_nonneg fun _ _ => h _)

theorem sample_apply (f) : sample d f = (d : ℝ)⁻¹ * ∑ i ∈ range d, f (arc d i).1 := show (sample d).toLinearMap f = _ by simp [sample]

instance [NeZero d] : (sample d).IsMean := ⟨by simp [Weight.mass, sample_apply, -Weight.const]⟩

theorem eventually_sample {f : Angle → ℝ} (c : Continuous f) (p : 0 < η) : ∀ᶠ d in atTop, ∀ φ, (sample d fun θ => f (θ + φ)) ≤ (∫ θ, f θ) + η := by
  filter_upwards [Angle.eventually_riemann c p] with d h φ
  exact sub_le_iff_le_add'.1 (le_of_abs_le (by simpa [sample_apply, arc, abs_sub_comm] using h φ))

theorem _root_.RankTwoForms.Leaf.Regular.eventually_sample {f} {P : Ultrafilter Pt} (r : Regular f) (g : (P : Filter Pt) ≤ generic) (p : 0 < η) :
    ∀ᶠ d in atTop, ∀ᶠ z : Pt in P, (sample d fun θ => f (θ, z.2)) ≤ (∫ θ, value P f θ) + η := by
  filter_upwards [eventually_gt_atTop 0, Jensen.eventually_sample (r.continuous_value g) (half_pos p)] with d d0 h
  filter_upwards [r.eventually_near g (half_pos p)] with ⟨φ, x⟩ near
  have := NeZero.of_pos d0
  linarith [h (-φ), le_of_abs_le ((sample d).abs_sub_le_const (f := fun θ => f (θ, x)) (g := fun θ => value P f (θ + -φ)) (c := η / 2) fun θ => by
    simpa using near (θ + -φ))]

theorem excess_directImage_le_sample (e : SitedFieldEmbedding F K) {T B : Pt → F.Sub Unit} {x} (t : ∀ z, On U (T z)) (b : ∀ z, On Uᶜ (B z)) (d0 : 0 < d)
    (r : ∀ θ, |1 - rk (T (θ, x)) - 1 / d| ≤ δ) (Y) (o : On Uᶜ Y) : exc Y (e (direct d T B (0, x))) ≤ (1 + d * δ) * sample d fun θ => exc Y (e (B (θ, x))) := by
  grw [direct, Hom.map_finsetInf, excess_finsetInf_le_sum₅, sample_apply, ← mul_assoc, mul_sum]
  gcongr with i
  nth_rw 1 [← top_inf_eq Y]
  rw [Hom.map_sup, pow_unit, sup_comm, Maass.excess_inf_sup_of_on_compl₂ (by sites) (e.on (t _)) o (e.on (b _))]
  refine mul_le_mul_of_nonneg ?_ (by simp [arc]) (by simp) (by simp)
  have := le_of_abs_le (r (arc d i).1); simp [exc, arc] at this ⊢; field_simp at this ⊢; linarith

theorem len_direct_le {T B W : Set Site} {g k H D ρ c s Z R} {S A : Angle → K.Sub Unit} {M M' : K.Mod Unit} (μ : Weight Angle) [μ.IsMean]
    (cp : Copies ∅ T g) (t : T.Countable) (u : U.Countable) (w : W.Countable) (b : ∀ i, g i '' T ⊆ B) (d : Disjoint (U ∪ W) B) (l : Lies T (M.prod M'))
    (a : ∀ θ, On T (A θ)) (on : ∀ θ, On (W \ U) (S θ)) (o : core M = ⊥) (top : span M = ⊤) (deep : twist H M ≤ M') (r : ∀ θ, exc ⊤ (A θ) ≤ ρ)
    (H0 : 0 ≤ H) (D0 : 0 ≤ D) (ρ0 : 0 < ρ) (c0 : 0 < c) (k0 : 0 < k) (m : R ∈ Set.Icc (ball D) (ball 0)) (lies : Lies (U ∪ B)ᶜ R) (splits : Splits (U ∪ B) S A s η R)
    (h : ∀ Y, On Uᶜ Y → exc Y Z ≤ c * μ fun θ => exc Y (S θ ⊔ power g k (A θ))) :
    len (powerMod g k M) (powerMod g k M' ⊔ sub Z) ≤ D * exc ⊤ Z + c * k * ρ ^ k / ρ * (s * ((μ fun θ => len M (M' ⊔ sub (A θ))) + η * H)) := by
  have ⟨l₁, l₂⟩ := Lies.summands l
  have pow {M : K.Mod Unit} (l : Lies T M) : Lies B (powerMod g k M) := Lies.finsetProd fun i _ => Lies.mono (Lies.image l _) (b i)
  replace l₁ := pow l₁; replace l₂ := pow l₂
  have within : powerMod g k M ≲ powerMod g k M' := within_powerMod k cp (Lies.summands l).1 (Lies.summands l).2 ⟨H, deep⟩
  have mul (Q) (_ : Lies (U ∪ B)ᶜ Q) : Q * powerMod g k M ≲ Q * powerMod g k M' := Within.rfl.mul within
  have main := splits (fun Q => len (Q * powerMod g k M) (Q * powerMod g k M' ⊔ sub Z) / (c * k * ρ ^ k / ρ)) μ (fun θ => len M (M' ⊔ sub (A θ))) H
    (fun θ => ⟨len_nonneg .., by simpa using len_le_mul_card H0 (le_sup_of_le_left deep)⟩) (fun Q Q' q q' => by
      have := mul Q q; have := mul Q' q'
      rw [← add_div, sup_mul_eq, sup_mul_eq, sup_sup_distrib_right]
      exact div_le_div_of_nonneg_right (len_sup_sup _ _ _ _ (by within) (by within)) (by positivity)) fun Q φ q => by
      obtain ⟨X, x, c', q⟩ := Lies.exists_countable q
      rw [div_le_iff₀' (by positivity), div_mul_eq_mul_div, le_div_iff₀' ρ0]
      refine (len_power_le o H0 deep cp t (μ.times (fun θ => exc (span Q) (S θ)) (by simp)) φ top (top_unique (top ▸ Within.span_le ⟨H, deep⟩)) l a r c0.le k
        ((u.union w).union c') (Lies.inr q) (fun i _ => by sites [b i]) fun Y y => (h _ (by sites)).trans_eq (congrArg _ (μ.congr fun θ => ?_))).trans ?_
      · have : On B (power g k (A θ)) := Class.finsetSup _ fun i _ => On.mono (On.image (a θ) _) (b i)
        exact Maass.excess_inf_sup_of_on_compl₂ (by sites) (by sites [on θ]) y (by sites)
      refine mul_le_mul_of_nonneg_left (Weight.mono (μ.times (fun θ => exc (span Q) (S θ)) (by simp)) (fun θ => ?_) (by fun_prop)
        (.add (.of_mem fun _ => ⟨len_nonneg .., len_mono_right _ le_sup_left ⟨H, deep⟩⟩) (by fun_prop))) (by positivity)
      rw [dist_eq_excess_add_excess]; linarith [len_sup_sub_le H0 deep (A θ) (A φ)]
  have lo : twist D (powerMod g k M) ≤ R * powerMod g k M := by rw [← ball_mul_eq]; exact mul_le_mul_of_apart m.1 le_rfl
  have hi : R * powerMod g k M' ≤ powerMod g k M' := smul_le_self m.2
  have := mul R lies
  grw [len_triangle (powerMod g k M) (R * powerMod g k M ⊔ sub Z) (powerMod g k M' ⊔ sub Z), len_sup_of_le le_sup_right, len_sup_sub_le D0 lo ⊤,
    ← (div_le_iff₀' (by positivity)).1 main]
  simp; gcongr

theorem exists_images [LabelClaim] [Complete F] [IsRich F] {α γ : Type} [Finite α] [Finite γ] (V : Place 𝓕 K) {H : Heights 𝓕} (counts : H.Counts)
    {A : Pt → F.Sub Unit} {M : γ → K.Mod Unit} {P : α → Ultrafilter Pt} {w : α → Qbar} {t : α → ℚ} (f : 𝓕.Fn A) (r0 : 0 < corank A) (m : Full M) (l₀ : γ)
    (o : ∀ i, V.Over (P i) (w i) (t i)) (p : 0 < η) : ∃ L : γ → K.Mod Unit, Full L ∧ (∀ l, Lies 𝒜.sitesᶜ (L l)) ∧
      Images V w t L (fun l i => ∫ θ, V.exponent A (P i) (M l) (M l₀) θ) (H.ht A + η) η := by
  obtain ⟨h, h0, deep⟩ := ((eventually_ge_atTop 0).and (eventually_all.2 fun l => eventually_all.2 fun l' => (m.comm l l').eventually)).exists
  obtain ⟨T, ct, onA, onM⟩ : ∃ T : Set Site, T.Countable ∧ (∀ z, On T (A z)) ∧ ∀ l, Lies T (M l) :=
    have ⟨_, s, o⟩ := f.exists_on; have ⟨_, s', o'⟩ := exists_lies_family M; ⟨_, s.union s', fun z => On.inl (o z), fun l => Lies.inr (o' l)⟩
  obtain ⟨g, cp, off⟩ := exists_copies ℕ Set.countable_empty ct 𝒜.countable (by simp)
  obtain ⟨B, cb, b, off⟩ : ∃ B : Set Site, B.Countable ∧ (∀ i, g i '' T ⊆ B) ∧ Disjoint 𝒜.sites B :=
    ⟨_, Set.countable_iUnion fun _ => ct.image _, Set.subset_iUnion _, Set.disjoint_iUnion_right.2 off⟩
  obtain ⟨ζ, ζ0, small⟩ := exists_pos_mul_lt (half_pos p) (1 + 2 * h)
  obtain ⟨S, W, fS, s0, cw, dW, onS, coarse⟩ := exists_coarse V f ζ0 (𝒜.countable.union cb)
  obtain ⟨D, D0, coarse⟩ := ((eventually_ge_atTop 0).and (eventually_all.2 fun i => coarse (w i) (t i))).exists
  obtain ⟨k, k1, kD, kS⟩ := ((eventually_gt_atTop 1).and (((tendsto_const_div_atTop_nhds_zero_nat (D * corank A)).eventually_lt_const (half_pos p)).and
    ((tendsto_const_div_atTop_nhds_zero_nat (corank A * H.ht S / corank S)).eventually_lt_const (half_pos p)))).exists
  refine ⟨_, m.power k cp onM, fun l => Lies.finsetProd fun i _ => by sites [b i, onM l], fun v mass => ?_⟩
  have onP (z) : On B (power g k (A z)) := Class.finsetSup _ fun i _ => On.mono (On.image (onA z) _) (b i)
  have fP := fn_power (g := g) k f
  have rank := (fS.corank_sup fP fun z => by sites [onS z, onP z]).trans (congrArg _ (corank_power k cp f onA))
  let e := corank S * corank A ^ k
  let c := k * e / corank A
  have e0 : 0 < e := by positivity
  have c0 : 0 < c := by positivity
  have ht : H.ht (fun z => S z ⊔ power g k (A z)) < c * (H.ht A + η / 2) := by
    have := ht_sup_pow H fS fP onS fun z => by sites [onP z]
    simp only [pow_unit, corank_power k cp f onA, show target S = corank S by simp [target, corank]] at this
    grw [this, (le_div_iff₀' r0).2 (ht_power k cp H f onA)]
    exact (mul_lt_mul_of_pos_left (add_lt_add_right kS _) c0).trans_eq' (by simp only [c, e]; field_simp; ring)
  obtain ⟨d, d0, ⟨δ₀, δ₀0, bez⟩, mean⟩ := ((eventually_gt_atTop 0).and ((counts (fS.sup fP) v mass (c * (η / 2)) (by positivity)).and
    (eventually_all.2 fun i => eventually_all.2 fun l => eventually_all.2 fun l' =>
      (V.regular_lenAt f (M l') (twist h (M l)) (by simpa using m.comm ..)).eventually_sample (o i).generic ζ0))).exists
  let Φ (l i) := ∫ θ, V.exponent A (P i) (M l) (M l₀) θ
  obtain ⟨δ, δ0, le, pos, ht, final⟩ : ∃ δ > 0, δ ≤ δ₀ ∧ (3 * d + 1) * δ < e ∧ H.ht (fun z => S z ⊔ power g k (A z)) + v * ((3 * d + 1) * δ) < c * (H.ht A + η / 2) ∧
      ∀ i l l', (1 + d * δ) * k * (corank A + δ) ^ k / (corank A + δ) * (corank S * (Φ l i - Φ l' i + h * corank A + ζ + ζ * (h + h))) + D * (e + (3 * d + 1) * δ) <
        k * h * (e - (3 * d + 1) * δ) + c * (Φ l i - Φ l' i + η) :=
    ((eventually_le_nhds δ₀0).and <| (ContinuousAt.eventually_lt (by fun_prop) (by fun_prop) (by simpa)).and <|
      (ContinuousAt.eventually_lt (by fun_prop) (by fun_prop) (by simpa)).and <| eventually_all.2 fun i => eventually_all.2 fun l => eventually_all.2 fun l' =>
        ContinuousAt.eventually_lt (by fun_prop (disch := positivity)) (by fun_prop) (by
          have : c * (D * corank A / k) = D * e := by simp only [c]; field_simp
          have : k * e = c * corank A := by simp only [c]; field_simp
          simp only [mul_zero, add_zero, one_mul, sub_zero]
          rw [← mul_assoc, show k * corank A ^ k / corank A * corank S = c by simp only [c, e]; ring]
          nlinarith [mul_lt_mul_of_pos_left small c0, mul_lt_mul_of_pos_left kD c0])).exists_gt
  obtain ⟨L, label, U, cu, dU, onL⟩ := exists_label 𝓕 d0 δ0 ((𝒜.countable.union cb).union cw)
  have on (z) : On (W ∪ B) (S z ⊔ power g k (A z)) := by sites [onS z, onP z]
  have on' (z) : On Uᶜ (S z ⊔ power g k (A z)) := by sites [on z]
  have := NeZero.of_pos d0
  refine ⟨c, c0, (e - (3 * d + 1) * δ) / c, ⟨div_nonneg (by linarith) c0.le, (div_le_one c0).2 ((sub_le_self _ (by positivity)).trans ?_)⟩,
    fun x => V.emb (direct d L (fun z => S z ⊔ power g k (A z)) (0, x)), fun x => V.emb.on (on_direct (fun z => by sites [on z]) (fun z => by sites [onL z]) _),
    fun i => Tendsto.frequently (o i) (Eventually.frequently ?_), ((bez L (label.mono le) ⟨_, _, by sites, by sites, on, onL⟩).mono fun ε => ?_).frequently⟩
  · exact (le_mul_of_one_le_left e0.le (mod_cast k1.le)).trans (le_div_self (by positivity) r0 f.corank_le_one)
  swap
  · refine Exists.imp fun E h s d l => ?_
    have := h s d.symm l
    simp only [← V.emb.excess_hom_eq, Line.relations, Hom.map_finsetInf, Hom.map_sup, Lax.map_pow, Lax.map_top, rank] at this
    rw [mul_add, mul_left_comm, mul_div_cancel₀ _ c0.ne']; linarith
  filter_upwards [Tendsto.eventually (o i) (coarse i), eventually_all.2 fun l => eventually_all.2 (mean i l), Tendsto.eventually (o i) ((eventually_generic.1
    (label.rk_near.and ((label.abs_excess_directImage_sub_mean_le onL on').and (((fS.sup fP).near δ0).and ((tendsto_corank f).eventually_le_const (lt_add_of_pos_right _ δ0)))))).filter_mono
      (V.gauss_le_cofinite _ _))] with z coarse mean gen
  obtain ⟨R, mem, lies, splits⟩ := coarse (U ∪ B) (cu.union cb) (by sites)
  have main (l l') := len_direct_le (M := M l') (M' := twist h (M l)) (H := h + h) (k := k) (ρ := corank A + δ) (c := 1 + d * δ) (sample d) cp ct cu cw b (by sites)
    (by sites [onM l, onM l']) (fun _ => V.emb.on (onA _)) (fun θ => V.emb.on (by sites [onS (θ, z.2)])) (m.core _) (m.span _) (by grw [← twist_twist, deep l' l])
    (fun θ => by simpa [exc] using (gen θ).2.2.2) (by positivity) D0 (by positivity) (by positivity) (by positivity) mem lies splits fun Y y =>
      (excess_directImage_le_sample V.emb onL on' d0 (fun θ => (gen θ).1) Y y).trans (by simp)
  have near : |exc ⊤ (V.emb (direct d L (fun z => S z ⊔ power g k (A z)) (0, z.2))) - e| ≤ (3 * d + 1) * δ := by
    have a := (gen 0).2.1 ⊤ (by sites)
    have b := (sample d).abs_sub_le_const (f := fun θ => exc ⊤ (S (θ, z.2) ⊔ power g k (A (θ, z.2)))) (g := fun _ => e) (c := δ) fun θ => by
      simpa [e, ← rank, corank.eq_1 fun _ => _ ⊔ _, exc, abs_sub_comm] using (gen θ).2.2.1
    rw [Weight.const, sample_apply] at b
    simp [arc, exc, div_eq_inv_mul] at a b ⊢; exact (abs_sub_le _ _ _).trans ((add_le_add a b).trans (by linarith))
  generalize V.emb (direct d L (fun z => S z ⊔ power g k (A z)) (0, z.2)) = Z at main near ⊢
  obtain ⟨lo, hi⟩ := abs_le.1 near
  refine ⟨by rw [mul_div_cancel₀ _ c0.ne']; linarith, fun l l' => ?_⟩
  have := m.comm l l'; have := m.comm l' l; have := m.comm l' l₀; have := m.comm l₀ l'
  have int (l l') := (V.regular_expAt f _ _ ⟨m.comm l l', m.comm l' l⟩).integrable_value (o i).generic
  replace mean : (sample d fun θ => len (M l') (twist h (M l) ⊔ sub (V.emb (A (θ, z.2))))) ≤ Φ l i - Φ l' i + h * corank A + ζ := (mean l l').trans_eq <| by
    have (θ : Angle) : value (P i) (V.lenAt A (M l') (twist h (M l))) θ = V.exponent A (P i) (M l) (M l₀) θ - V.exponent A (P i) (M l') (M l₀) θ + h * corank A := by
      rw [← V.exponent_add A (P i) (M l) (M l') (M l₀) θ, add_sub_cancel_right]
      exact ultrafilterLimitMean_eq (((V.tendsto_exponent A (P i) (M l) (M l') θ).add ((((tendsto_corank f).comp (tendsto_add (θ, 0))).mono_left (o i).generic).const_mul h)).congr
        fun z => by simp [Place.lenAt, Place.expAt, m.len_eq (deep l l'), exc])
    simp only [this, Φ, Place.exponent_eq_value]
    rw [MeasureTheory.integral_add (by exact (int ..).sub (int ..)) (MeasureTheory.integrable_const _),
      MeasureTheory.integral_sub (int ..) (int ..)]; simp [MeasureTheory.Measure.real]
  specialize main l l'
  have tw : powerMod g k (twist h (M l)) = twist (k * h) (powerMod g k (M l)) := by simp [powerMod]
  grw [mean, tw, (m.power k cp onM).len_eq (i := l') (j := l) (tw ▸ finsetProd_mono (fun _ _ => (move _).mono (deep l l')) (by have := onM l; have := onM l'; spaced)),
    vol_swap] at main
  linarith only [main, final i l l', mul_le_mul_of_nonneg_left hi D0, mul_le_mul_of_nonneg_left lo (by positivity : 0 ≤ k * h)]

end RankTwoForms.Leaf.Jensen
