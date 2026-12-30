import Gln.GaussianModel.RankTwo.Congruence.Rows.LeastMeanExponent.PointError
import Gln.GaussianModel.RankTwo.Congruence.Rows.MarkedPoints.LineIntegrals
import Gln.GaussianModel.RankTwo.Congruence.Rows.MarkedPoints.LengthContinuity

noncomputable section
namespace RankTwoForms.Congruence.Rows
open GaussianFoundations GaussianFoundations.Galois Maass Lin.Sub ValuedField Lattices Filter Topology MeasureTheory Finset

variable {K : Lin} [Tensor K] [ValuedField K] {Q : Type} {p : RayPrime} {𝒰 : Ultrafilter ℝ} {𝒱 : Ultrafilter Q} {𝓕 : ℝ → (Fld → K.Sub Unit) → Prop}
  {N : K.Sub Unit} {A : G × Q → K.Sub Unit} {R : Fld → K.Sub Unit} {S : Set Site} {M : Bool → K.Mod Unit} {r d h η η' ϱ θ v : ℝ}

def Varying.ord (L : Varying K p θ v) (b : Bool) (g : G) : ℝ := ∑ c ∈ L.roots, L.mass b c * close p (slope g) c

namespace Power

theorem regular_of_near {T : Finset G} {k D D' : ℝ} {β β' W W' : G → ℝ} (reg : Regular p T D' β' W') (z : 0 < k) (l : D' ≤ k * D)
    (near : ∀ g, |W' g / k - W g| + β' g / k ≤ β g) : Regular p T D β W := by
  obtain ⟨u, a, b⟩ := reg
  have key {f f' : G → ℝ} (a : ∑ g ∈ T, max 0 (f' g) ≤ D' * #T / p ^ 2) (h : ∀ g, f g ≤ f' g / k) : ∑ g ∈ T, max 0 (f g) ≤ D * #T / p ^ 2 := by
    refine le_of_mul_le_mul_left (le_trans ?_ (a.trans (by grw [l]; ring_nf; rfl))) z
    rw [mul_sum]; gcongr ∑ g ∈ T, ?_ with g
    rw [mul_max_of_nonneg _ _ z.le, mul_zero]; exact max_le_max le_rfl ((le_div_iff₀' z).1 (h g))
  refine ⟨(u · / k), key a fun g => ?_, key b fun g => ?_⟩ <;> simp only [sub_div] <;>
    linarith [near g, le_abs_self (W' g / k - W g), neg_abs_le (W' g / k - W g)]

theorem small_of_rank (top : (𝒰 : Filter ℝ) ≤ atTop) (sys : IsSystem 𝒰 𝒱 N A r) {ψ : ℝ → ℝ} (c : Continuous ψ) (z : ∀ x, 0 ≤ ψ x) (l : ψ r < η) :
    ∀ᶠ ρ in 𝒰, Small ρ η fun g => ψ (ultrafilterLimitMean 𝒱 fun q => exc N (A (g, q))) := by
  obtain ⟨e, l, u⟩ := exists_between l
  obtain ⟨δ, δ0, near⟩ := Metric.eventually_nhds_iff.1 (c.continuousAt.eventually_lt_const l)
  obtain ⟨C, hC⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := 1)).exists_bound_of_continuousOn c.continuousOn
  have C0 : 0 ≤ C := (norm_nonneg _).trans (hC 0 (by simp))
  have e0 := (z r).trans l.le
  have cx := continuous_limitMean_rankModulo 𝒱 sys.continuous N
  have zero := sys.rank
  obtain ⟨x, hx⟩ : ∃ x : G → ℝ, ∀ g, (ultrafilterLimitMean 𝒱 fun q => exc N (A (g, q))) = x g := ⟨_, fun _ => rfl⟩
  have mem g : x g ∈ Set.Icc 0 1 := hx g ▸ Weight.mem_Icc _ fun _ => ⟨exc_nonneg .., (excess_le_rk₂ ..).trans (by simpa using rk_le_card N)⟩
  simp only [hx] at cx zero ⊢
  have bd : Bdd fun g => |x g - r| := by have := Bdd.of_mem mem; fun_prop
  have t := zero ▸ tendsto_mean top fun g => |x g - r|
  filter_upwards [((t.const_mul (C / δ)).const_add e).eventually_le_const (u := η) (by simpa)] with ρ k
  refine (((Small.const ρ e0).add (.const_mul ⟨by fun_prop, bd, by simp, le_rfl⟩ (by positivity))).mono k).of_le (fun _ => z _) fun g => ?_
  obtain k | k := lt_or_ge |x g - r| δ
  · exact le_add_of_le_of_nonneg (near k).le (by positivity)
  · grw [← k, div_mul_cancel₀ _ δ0.ne', ← e0, zero_add]; exact le_of_abs_le (hC _ (mem g))

variable {T : Set Site} {g : ℕ → Equiv.Perm Site} (cp : Copies ∅ T g) (k : ℕ)

theorem on_kernel {c : K.Sub Unit} (o : On T c) : On (⋃ i, g i '' T) (kernel g k c) :=
  Class.finsetSup _ fun i _ => On.mono (On.image o _) (Set.subset_iUnion (g · '' T) i)

include cp

theorem kernel_off {c : K.Sub Unit} (o : On T c) : On (g k '' T)ᶜ (kernel g k c) :=
  Class.finsetSup _ fun _ h => On.compl (On.image o _) (cp.pairwise (mem_range.1 h).ne')

theorem samp_kernel_eq_pow (t : T.Countable) (n : On T N) (a : ∀ z, On T (A z)) :
    sampledSystem₂ ((range k).inf fun i => perm (g i) N) (fun z => kernel g k (A z)) = sampledSystem₂ N A ^ k := by
  induction k with
  | zero => rfl
  | succ k ih =>
    have := HasLim.of_on t a
    have := HasLim.of_on (t.image (g k)) fun z => On.image (a z) (g k)
    have := HasLim.of_on (Set.countable_iUnion fun i => t.image (g i)) fun z => on_kernel k (a z)
    rw [pow_succ', ← ih, (sample_eq_iff (N := N) (A := A) (A' := fun z => perm (g k) (A z))).2 ⟨g k, rfl, by simp⟩,
      sampledSystem_mul (On.image n _) (fun z => On.image (a z) _) (Class.finsetInf _ fun _ h => On.compl (On.image n _) (cp.pairwise (mem_range.1 h).ne'))
        fun z => kernel_off cp k (a z)]
    simp [kernel, range_add_one]

theorem factors_kernel {l : ℝ} (f : 𝓕 l R) (σ) (o : ∀ a, On T (perm σ (R a))) : Factors 𝓕 (k * l) fun a => kernel g k (perm σ (R a)) := by
  induction k with
  | zero => rw [Nat.cast_zero, zero_mul]; exact .one
  | succ k ih =>
    simpa [kernel, range_add_one, add_mul, perm_mul, sup_comm] using
      ih.mul (g k * σ) f (fun a => kernel_off cp k (o a)) fun a => by simpa [perm_mul] using o a

end Power

open Power in
theorem PowerRule.regular (rule : PowerRule p 𝒰 𝒱 𝓕 N A r d h η) (sys : IsSystem 𝒰 𝒱 N A r) (lt : η < η') (f : IsFactor 𝓕 ϱ S R)
    (σ : Equiv.Perm Site) (w : ∀ b, M b ≲ lat N ∧ lat N ≲ M b) (m : ∀ b, Lies (σ '' S)ᶜ (M b)) (o : ∀ z, On (σ '' S)ᶜ (A z))
    (top : (𝒰 : Filter ℝ) ≤ atTop := by assumption) :
    ∀ᶠ ρ in 𝒰, ∃ β, Small ρ η' β ∧ ∃ δ : Lattices.Lat → ℝ, Measurable δ ∧ (∀ Λ, δ Λ ∈ Set.Icc 0 (100 * d / η)) ∧ ∫ g, δ g ∂marked ρ ≤ d ∧
      ∀ Λ θ v H (L : Varying K p θ v) (s : Bool → ℝ), 0 ≤ θ → v ≤ p * h → 1 ≤ H →
        (∀ b, L.bound b = twist (s b) (M b) ∧ |s b| + H ≤ h ∧ ∀ g, θ + L.ord b g ≤ H) →
        Regular p (line ρ Λ) (δ Λ + η * p + (1 + η) * v + 4 * p * θ) (H * β ·) fun g =>
          let x := tubeExp 𝒱 A (M true) (M false) g / r + s true - s false
          let u b := L.ord b g + tubeLen 𝒱 (A · ⊔ perm σ (R (slope g))) (L.bound b) (L.term b (neighbour p g)) g / (r * ϱ)
          min (x + u true) (u false) - min x 0 := by
  have := sys.hasLim
  obtain ⟨l, ⟨-, l1⟩, fl⟩ := f.mem
  obtain ⟨T, t, dj, lies, ha⟩ : ∃ T : Set Site, T.Countable ∧ Disjoint T (σ '' S) ∧ (∀ b, Lies T (M b)) ∧ ∀ z, On T (A z) := by
    obtain ⟨U, u, -, a⟩ := exists_common_sites N A
    obtain ⟨V, v, b⟩ := exists_lies_family M
    exact ⟨(U ∪ V) \ σ '' S, (u.union v).mono Set.sdiff_subset, by sites, by sites, by sites⟩
  have hκ a := On.image (f.on a) σ
  have t' := t.union (f.countable.image σ)
  obtain ⟨g, cp, -⟩ := exists_copies ℕ Set.countable_empty t' Set.countable_empty (by simp)
  obtain ⟨C, hC, near⟩ := ((eventually_ge_atTop h).and
    (eventually_all.2 fun b => eventually_all.2 fun b' => ((w b).1.trans (w b').2).eventually)).exists
  obtain ⟨n, small⟩ := exists_error_lt C h (sub_pos.2 lt)
  have sp b : span (M b) = N := by simpa using (w b).1.span_le.antisymm (w b).2.span_le
  have hN : On (T ∪ σ '' S) N := sp true ▸ On.inl (Lies.span (lies true))
  set k := n + 1
  have k0 : (0 : ℝ) < k := by positivity
  have eN : lat ((range k).inf fun i => perm (g i) N) = power g k (lat N) := by simp only [Power.power, move_lat]; rw [finsetProd_lat]
  have wN b := power_within k cp (Lies.inl (lies b)) (lies_lat.2 hN) (w b).1
  have off a : On (⋃ i, g i '' T)ᶜ (kernel g k (perm σ (R a))) := On.compl (on_kernel k (hκ a)) <|
    Set.disjoint_iUnion_left.2 fun i => Set.disjoint_iUnion_right.2 fun j => by
      obtain rfl | e := eq_or_ne i j
      exacts [Set.disjoint_image_of_injective (g i).injective dj, (cp.pairwise e).mono (Set.image_mono le_sup_left) (Set.image_mono le_sup_right)]
  filter_upwards [rule k _ _ n.succ_pos (.of_on (Set.countable_iUnion fun i => t.image (g i)) fun z => on_kernel k (ha z))
    (samp_kernel_eq_pow cp k t' hN fun z => On.inl (ha z)) (univ.sup fun b => power g k (M b)) _ _ (⋃ i, g i '' T)
    (eN ▸ finsetSup_within_iff.2 fun b _ => wN b)
    (eN ▸ (power_within k cp (lies_lat.2 hN) (Lies.inl (lies true)) (w true).2).trans_le (by simp))
    (factors_kernel cp k fl σ fun a => On.inr (hκ a))
    (Class.finsetSup _ fun b _ => Lies.finsetProd fun i _ => Lies.mono (Lies.image (lies b) _) (Set.subset_iUnion (g · '' T) i))
    (fun z => on_kernel k (ha z)) off,
    small_of_rank top sys (η := η' - η) (ψ := fun x => error n C h (x / r)) (by unfold error; fun_prop) (fun _ => abs_nonneg _)
      (by rwa [div_self sys.pos.ne'])] with ρ ⟨β, sβ, δ, mδ, bδ, iδ, reg⟩ sψ
  have η0 : 0 ≤ η := (integral_nonneg sβ.nonneg).trans sβ.le
  refine ⟨_, (sβ.add sψ).mono (by simp), (δ · / k), mδ.div_const _,
    fun Λ => ⟨div_nonneg (bδ Λ).1 k0.le, (div_le_iff₀ k0).2 ((bδ Λ).2.trans_eq (by ring))⟩, by rwa [integral_div, div_le_iff₀' k0],
    fun Λ θ v H L s θ0 hv H1 hb => ?_⟩
  choose eb hs ho using hb
  have o0 b x : 0 ≤ L.ord b x := sum_nonneg fun c _ => mul_nonneg (L.nonneg b c) (by simp)
  have θh : θ ≤ h := by linarith [hs true, ho true 1, o0 true 1, abs_nonneg (s true)]
  choose Y pw using fun b Λ => exists_isPower k cp t' (L.term b Λ)
  have le b Λ := (L.le b Λ).trans_eq (eb b)
  have ge b Λ := eb b ▸ L.ge b Λ
  let L' : Varying K p (k * θ) (k * v) := { L with
    bound b := twist (k * s b) (power g k (M b))
    term := Y
    le b Λ := by simpa only [power_twist] using (pw b Λ).le (by simpa using Lies.inl (lies b)) (le b Λ)
    ge b Λ := by simpa only [power_twist] using (pw b Λ).ge (by simpa using Lies.inl (lies b)) (ge b Λ)
    mass b c := k * L.mass b c
    nonneg b c := mul_nonneg k0.le (L.nonneg b c)
    sum_le b := by grw [← mul_sum, L.sum_le] }
  have ev x : L'.value x = univ.sup fun b => twist (k * L.ord b x) (Y b (neighbour p x)) := by
    simp only [Varying.value, L', Varying.ord, mul_sum, mul_assoc]
  have low x : twist (k * H) (univ.sup L'.bound) ≤ L'.value x := by
    rw [ev, Hom.map_finsetSup]
    refine sup_mono_fun fun b _ => le_trans ?_ ((twist _).mono (L'.ge b _))
    rw [twist_twist _ (k * θ), ← mul_add]
    exact twist_le_twist (by gcongr; linarith [ho b x]) le_rfl
  refine regular_of_near (reg Λ _ _ (k * H) L' (univ.sup L'.bound) ⟨by positivity, by gcongr⟩ (by grw [hv]; linarith)
    (one_le_mul_of_one_le_of_one_le (by simp [k]) H1) ?_ ?_ (fun b => le_sup (mem_univ b)) low) k0
    (by grw [l1]; apply le_of_eq; field_simp) fun x => ?_
  · rw [Hom.map_finsetSup]
    exact sup_mono_fun fun b _ => twist_le_twist (by rw [← mul_neg]; gcongr; linarith [hs b, neg_abs_le (s b)]) le_rfl
  · rw [Hom.map_finsetSup, Hom.map_finsetSup]
    exact sup_mono_fun fun b _ => (twist_le_twist (by rw [← mul_add]; gcongr; linarith [hs b, le_abs_self (s b)]) le_rfl).trans (twist_twist ..).ge
  have rank : 1 - rk (kernel g k (perm σ (R (slope x)))) = ϱ ^ k := by
    have := frk_power_sup_kernel_eq_pow k cp (lies_ball _ 0) (On.inr (hκ (slope x)))
    simpa [Power.power, fibreRank_sup_sub, excess_of_ge₂ le_top, f.rk_eq] using this
  rw [rank, mul_assoc, mul_div_cancel_left₀ _ k0.ne', mul_add H, add_comm _ (H * β x), add_le_add_iff_left]
  refine le_trans ?_ (le_mul_of_one_le_left (abs_nonneg _) H1)
  have lim (B : G × Q → K.Sub Unit) {X Y : K.Mod Unit} (w : X ≲ Y) :
    Tendsto (fun q => len X (Y ⊔ sub (B (x, q)))) 𝒱 (𝓝 (tubeLen 𝒱 B X Y x)) := tendsto_ultrafilterLimitMean 𝒱 _ (.of_mem fun _ => len_sup_sub_mem w _)
  have tx := ((((lim A ⟨C, near false true⟩).sub (lim A ⟨C, near true false⟩)).div_const r).add_const (s true)).sub_const (s false)
  have tu b := ((lim (A · ⊔ perm σ (R (slope x))) ⟨θ, L.ge b (neighbour p x)⟩).div_const (r * ϱ)).const_add (L.ord b x)
  refine le_of_tendsto_of_tendsto' ((((lim _ ⟨_, low x⟩).div_const _).div_const _).sub (((tx.add (tu true)).min (tu false)).sub
    (tx.min tendsto_const_nhds))).abs (((show Continuous (error n C h) by unfold error; fun_prop).tendsto _).comp
    ((tendsto_ultrafilterLimitMean 𝒱 fun q => exc N (A (x, q))).div_const r)) fun q => ?_
  have key := abs_sub_le_error (h := h) n cp dj s (L.ord · x) lies (ha (x, q)) (hκ (slope x)) (((perm σ).rk_eq _).trans (f.rk_eq _)) sys.pos f.pos
    (fun b => (w b).1.trans (by simp)) sp near (le · (neighbour p x)) (ge · _) (pw · (neighbour p x)) θ0 (θh.trans hC)
    fun b => ⟨o0 b x, by linarith [hs b, ho b x]⟩
  simp only [ev, ← kernel_sup, eb, Function.comp_apply]
  dsimp only [L', k] at key ⊢
  with_reducible exact key

end RankTwoForms.Congruence.Rows
