import Gln.GaussianModel.RankTwo.Leaf.GreenFunction.ExponentConvexSet

noncomputable section
namespace RankTwoForms.Leaf.Green
open GaussianFoundations Filter Topology Finset MeasureTheory
open GaussianFoundations.Motives (Qbar)
open scoped ComplexConjugate

variable {τ : Maass.Scale} {F K : Lin} [Tensor F] [Tensor K] [ValuedField K] {𝒜 : Line τ F} {𝓕 : Functions 𝒜} {V : Place 𝓕 K} {D : Degrees V}
  {k : FldInt} {I : Ideal FldInt} {m v : ℕ} {n ε : ℝ} {f g : Fun} {x y : Orbit} {w : Qbar} {s t : ℚ} {c : Orbit → ℂ}

theorem eventually_gauss_lt_of_sum_le {φ : Qbar → ℝ} (N : ℝ)
    (h : ∀ (d) (w : Fin d → Qbar), (Pairwise fun j l => V.radius s ≤ V.abs (w j - w l)) → ∑ j, φ (w j) ≤ N + d * n) (l : n < ε) : ∀ᶠ w in V.gauss 0 s, φ w < ε := by
  by_contra! c
  have : Std.Symm fun x y => V.radius s ≤ V.abs (x - y) := ⟨fun x y h => V.abs.map_sub x y ▸ h⟩
  obtain ⟨w, p, q⟩ := exists_seq_of_forall_finset_exists' (ε ≤ φ ·) (fun x y => V.radius s ≤ V.abs (x - y)) fun S _ =>
    (c.and_eventually (S.eventually_all.2 fun x _ => (V.eventually_abs 0 s x).mono fun y e => by simp [V.abs.map_sub x, e])).exists
  obtain ⟨d, b⟩ := exists_lt_nsmul (sub_pos.2 l) N
  have := (sum_le_sum fun (j : Fin d) _ => p j).trans (h d (w ·) (q.comp_of_injective Fin.val_injective))
  simp at this b; linarith

namespace System
variable {M : System D n} (z : 0 ∈ M) (h : f ∈ M)
include z h

theorem exists_neg : ∃ N : System D n, 0 ∈ N ∧ -f ∈ N := (M.exists_sub h).imp fun _ m => by simpa using And.intro (m f h) (m 0 z)

theorem sum_fall_le {d} {w : Fin d → Qbar} {x y : Fin d → Orbit} (l : s < t) (o : ∀ j, (x j).Over V (w j) s) (o' : ∀ j, (y j).Over V (w j) t)
    (p : Pairwise fun j l => V.radius s ≤ V.abs (w j - w l)) : ∑ j, (avg (f (x j)) - avg (f (y j))) ≤ n * (t - s) := by
  choose Q q using Orbit.exists_over V
  have := M.jensen (m := 1) ⟨fun _ => s, fun _ => t, fun _ => l, monotone_const, monotone_const⟩ z (fun _ _ => h)
    (Q := fun j r => if r = s then x j else if r = t then y j else Q (w j) r) (by grind) fun _ _ n _ => p n
  rw [← div_le_iff₀ (by simpa), sum_div]
  simpa [Chain.zeros, l.ne', neg_add_eq_sub] using this

theorem lipschitz (o : x.Over V w s) (o' : y.Over V w t) : |avg (f x) - avg (f y)| ≤ n * |(t - s : ℝ)| := by
  have key {x y : Orbit} {s t : ℚ} (l : s < t) (o : x.Over V w s) (o' : y.Over V w t) : |avg (f x) - avg (f y)| ≤ n * |(t - s : ℝ)| := by
    obtain ⟨N, z', h'⟩ := exists_neg z h
    have a := sum_fall_le (d := 1) z h l (fun _ => o) (fun _ => o') Subsingleton.pairwise
    have b := sum_fall_le (d := 1) z' h' l (fun _ => o) (fun _ => o') Subsingleton.pairwise
    rw [abs_of_pos (a := (t - s : ℝ)) (by simpa)]; simp at a b; grind
  obtain l | rfl | l := lt_trichotomy s t
  · exact key l o o'
  · refine ge_of_tendsto (x := 𝓝[>] s) (f := fun t : ℚ => 2 * (n * |(t - s : ℝ)|)) ((Continuous.tendsto' (by fun_prop) _ _ (by simp)).mono_left nhdsWithin_le_nhds)
      (eventually_nhdsWithin_of_forall fun t l => ?_)
    obtain ⟨u, p⟩ := Orbit.exists_over V w t
    have := key l o p; have := key l o' p; linarith [abs_sub_le (avg (f x)) (avg (f u)) (avg (f y)), abs_sub_comm (avg (f u)) (avg (f y))]
  · rw [abs_sub_comm, abs_sub_comm (t : ℝ)]; exact key l o' o

theorem tendsto_avg (l : s < t) (o : x.Over V 0 s) (o' : y.Over V 0 t) : Tendsto (fun w => avg (f (y.add w))) (V.gauss 0 s) (𝓝 (avg (f x))) := by
  have key {M : System D n} {f} (z : 0 ∈ M) (h : f ∈ M) (a) (p : a < avg (f x)) : ∀ᶠ w in V.gauss 0 s, a < avg (f (y.add w)) := by
    filter_upwards [V.eventually_abs_eq 0 s, eventually_gauss_lt_of_sum_le (φ := fun w => avg (f (x.add w)) - avg (f (y.add w))) (n * (t - s))
      (fun d w p => by simpa using sum_fall_le z h l (fun _ => o.add _) (fun _ => o'.add _) p) (sub_pos.2 p)] with w e b
    have := lipschitz z h (o.add w) (le_trans o (V.gauss_congr e.le).ge)
    simp at this; linarith
  obtain ⟨N, z', h'⟩ := exists_neg z h
  exact tendsto_order.2 ⟨key z h, fun a p => by simpa using key z' h' (-a) (by simpa)⟩

end System

def scaledMode (k : FldInt) (c : Orbit → ℂ) (a : ℂ) : Fun := fun x => mode k (a * c x)

@[simp] theorem scaledMode_zero : scaledMode k c 0 = 0 := by ext; simp [scaledMode]
@[fun_prop] theorem continuous_scaledMode : Continuous (scaledMode k c) := by unfold scaledMode; fun_prop

def IsSingleModeAmplitude (D : Degrees V) (n : ℝ) (k : FldInt) (c : Orbit → ℂ) : Prop := ∃ M : System D n, ∀ a, ‖a‖ ≤ 1 → scaledMode k c a ∈ M

theorem System.isSingleModeAmplitude_coef {M : System D n} (z : 0 ∈ M) (h : f ∈ M) (k) : IsSingleModeAmplitude D (n + n) k fun x => coef k (f x) := by
  obtain ⟨N, m⟩ := M.exists_multiples h z
  refine N.exists_integral.imp fun P p a l => p (fun φ => mode k (conj a) φ • (f - 0)) (fun φ => m _ ((abs_mode_le ..).trans (by simpa))) (by fun_prop) _ ?_
  simp [integral_mode_mul, Green.scaledMode]

theorem IsSingleModeAmplitude.dilate (h : IsSingleModeAmplitude D n k c) {b} (z : b ≠ 0) : IsSingleModeAmplitude D n (b * k) fun x => c (x.mul z) := have ⟨M, m⟩ := h
  (M.exists_affine z 0 0).imp fun N h a l => by convert h _ (m a l) using 1; ext; simp [scaledMode, mode_apply, mul_comm b, mul_smul]

namespace IsSingleModeAmplitude
variable (h : IsSingleModeAmplitude D n k c) (z : k ≠ 0)
include h z

theorem exists_norm : ∃ (M : System D n) (f : _), 0 ∈ M ∧ f ∈ M ∧ ∀ x, avg (f x) = -‖c x‖ := by
  obtain ⟨M, m⟩ := h
  obtain ⟨f, i, e⟩ := M.exists_inf (fun φ : 𝕋 => m (ex φ) (by simp)) (by fun_prop)
  refine ⟨M, f, by simpa using m 0, i, fun x => ?_⟩
  suffices ∀ θ, f x θ = -‖c x‖ by simp [avg_apply, this]
  refine fun θ => (e x θ).trans (IsLeast.csInf_eq ⟨?_, Set.forall_mem_range.2 fun φ => ?_⟩)
  · refine (exists_ex one_ne_zero (-(c x * ex (k • θ)))).imp fun φ e => ?_
    rw [one_smul, neg_mul, neg_eq_iff_eq_neg, ← mul_rotate] at e; simp [scaledMode, mode_apply, e]
  · simpa using! neg_le_of_abs_le (abs_mode_le k (ex φ * c x) θ)

theorem lipschitz (o : x.Over V w s) (o' : y.Over V w t) : ‖c y‖ ≤ ‖c x‖ + n * |(t - s : ℝ)| := by
  obtain ⟨M, f, z, m, e⟩ := h.exists_norm z
  have := le_of_abs_le (M.lipschitz z m o o'); rw [e, e] at this; linarith

theorem tendsto (l : s < t) (o : x.Over V 0 s) (o' : y.Over V 0 t) : Tendsto (fun w => ‖c (y.add w)‖) (V.gauss 0 s) (𝓝 ‖c x‖) := by
  obtain ⟨M, f, z, m, e⟩ := h.exists_norm z
  simpa [e] using (M.tendsto_avg z m l o o').neg

end IsSingleModeAmplitude

def Carries (D : Degrees V) (k : FldInt) (s : ℚ) : Prop := ∃ n c x, IsSingleModeAmplitude D n k c ∧ x.Over V 0 s ∧ c x ≠ 0

def Split (D : Degrees V) (Q : ℚ → Orbit) (I : Ideal FldInt) (ρ : ℝ) (φ : ℚ → 𝕋) : Prop := ∀ {n m} (M : System D n) (C : Chain m) (u : Fin m → 𝕋 → Fun),
  0 ∈ M → (∀ i, ρ < C.a i) → (∀ i, Continuous (u i) ∧ Per I (u i) ∧ ∀ θ, u i θ ∈ M) → C.zeros (fun i t => ∫ θ, u i θ (Q t) (θ + φ t)) ≤ n

theorem tendsto_glue {u : 𝕋 → C(𝕋, ℝ)} (c : Continuous u) (per : Per I u) {S : C(𝕋, ℝ)} {φ} (p : ∀ θ, 0 ≤ S θ) (e : ∀ θ, S θ = 0 ↔ ∀ k ∈ I, k • θ = k • φ) :
    Tendsto (fun L : ℕ => ∫ θ, ⨅ ψ, (u ψ θ + L * S (θ - ψ))) atTop (𝓝 (∫ θ, u θ (θ + φ))) := by
  refine Metric.nhds_basis_closedBall.tendsto_right_iff.2 fun ε q => ?_
  obtain ⟨L, h⟩ := isCompact_univ.elim_directed_cover (fun L : ℕ => {x : 𝕋 × 𝕋 | u (x.1 - φ) x.1 - ε < u x.2 x.1 + L * S (x.1 - x.2)})
    (fun _ => isOpen_lt (by fun_prop) (by fun_prop)) (fun ⟨θ, ψ⟩ _ => Set.mem_iUnion.2 <| by
      obtain l | l := (p (θ - ψ)).lt_or_eq
      · exact (exists_lt_nsmul l (u (θ - φ) θ - u ψ θ)).imp fun L h => by simp at h ⊢; linarith
      · exact ⟨0, by simpa [per.eq (θ := θ - φ) (φ := ψ) (fun k m => by simp [smul_sub, ← (e _).1 l.symm k m])]⟩)
    (Monotone.directed_le fun L L' l x h => by have := p (x.1 - x.2); dsimp at h ⊢; grw [← l]; exact h)
  filter_upwards [eventually_ge_atTop L] with L' l
  rw [← integral_sub_right_eq_self (fun θ => u θ (θ + φ)) φ, mem_closedBall_iff_norm, ← integral_sub integrable integrable]
  refine (norm_integral_le_of_norm_le_const (C := ε) (.of_forall fun θ => ?_)).trans (by simp)
  obtain ⟨ψ, i, b⟩ := exists_least fun ψ => u ψ θ + L' * S (θ - ψ)
  have a := @h (θ, ψ) trivial
  have := mul_le_mul_of_nonneg_right (Nat.cast_le.2 l) (p (θ - ψ))
  specialize b (θ - φ)
  simp [(e φ).2] at a b; rw [i, sub_add_cancel, Real.norm_eq_abs, abs_le]; constructor <;> linarith

theorem _root_.RankTwoForms.Leaf.Place.HasOrd.names (h : V.HasOrd I v) : ∃ (d : ℕ) (β : Fin d → FldInt), (∀ i, β i ∈ I ∧ β i ≠ 0 ∧ V.ord (β i) = v) ∧
    (∀ θ φ, (∀ i, ex (β i • θ) = ex (β i • φ)) → ∀ k ∈ I, k • θ = k • φ) ∧ ∀ a : _ → ℂ, ∃ θ, ∀ i, a i * ex (β i • θ) = ‖a i‖ := by
  obtain ⟨d, β, m, r⟩ := exists_basis_free_phases h.2
  refine ⟨d, β, fun i => ?_, r⟩
  have z : β i ≠ 0 := fun e => (m i).2 (e ▸ zero_mem _)
  exact ⟨(m i).1, z, le_antisymm (not_lt.1 (mt (V.mem_pow_iff z).2 (m i).2)) ((V.mem_pow_iff z).1 (h.1 (m i).1))⟩

variable {Q : ℚ → Orbit} (o : ∀ t, (Q t).Over V 0 t)
include o

theorem eventually_glue {N} {X : System D N} (z' : 0 ∈ X) (h : ∀ ψ, (fun x => rot ψ (g x)) ∈ X) (M : System D n) (C : Chain m) (u : Fin m → 𝕋 → Fun)
    (z : 0 ∈ M) (l : ∀ i, s ≤ C.a i) (cont : ∀ i, Continuous (u i)) (mem : ∀ i θ, u i θ ∈ M) (L : ℕ) (p : n < ε) : ∀ᶠ w in V.gauss 0 s,
    C.zeros (fun i t => ∫ θ, ⨅ ψ, (u i ψ (Q t) θ + L * g ((Q t).add w) (θ - ψ))) < ε := by
  refine eventually_gauss_lt_of_sum_le (L * N) (fun d w p => ?_) p
  obtain ⟨Y, y⟩ := X.exists_smul L.cast_nonneg
  choose A a using fun j => M.exists_translate (-w j) 0
  obtain ⟨B, b⟩ := System.exists_sum (n' := d * n) A univ (by simp)
  obtain ⟨P, q⟩ := Y.exists_add B
  have one (j i ψ) : (fun x => u i ψ (x.add (-w j))) ∈ B := by
    simpa using b (Pi.single j fun x => u i ψ (x.add (-w j))) fun l => by
      obtain rfl | n := eq_or_ne l j
      · convert a l _ (mem i ψ) using 1; ext; simp
      · rw [Pi.single_eq_of_ne n]; exact a l 0 z
  choose f mf e using fun j i => P.exists_inf (fun ψ => q _ (y _ (h (-ψ))) _ (one j i ψ)) (by specialize cont i; fun_prop)
  convert P.jensen C (by simpa using q _ (y _ z') _ (b 0 fun j => a j 0 z)) mf (fun j t => (o t).add (w j))
    (fun _ _ n i => le_trans (by simp [l]) (p n)) using 5 with j _ i t
  simp [avg_apply, e, sub_eq_add_neg, add_comm]

theorem Carries.dilate (h : Carries D k s) (z : k ≠ 0) {b} (n : b ≠ 0) : Carries D (b * k) (s - V.ord b) := have ⟨_, _, _, h, p, ne⟩ := h
  ⟨_, _, _, h.dilate n, o _, fun e => ne (by simpa [e] using h.lipschitz z ((o (s - V.ord b)).mul n) p)⟩

theorem exists_separator (ord : V.HasOrd I v) (h : ∀ k ∈ I, k ≠ 0 → V.ord k = v → Carries D k s) {𝒲 : Ultrafilter Qbar} (le : 𝒲 ≤ V.gauss 0 s) :
    ∃ (N : ℝ) (X : System D N) (g : Fun), 0 ∈ X ∧ (∀ ψ, (fun x => rot ψ (g x)) ∈ X) ∧
      ∀ t > s, ∃ S φ, Tendsto (fun w => g ((Q t).add w)) 𝒲 (𝓝 S) ∧ (∀ θ, 0 ≤ S θ) ∧ ∀ θ, S θ = 0 ↔ ∀ k ∈ I, k • θ = k • φ := by
  obtain ⟨d, β, unit, inj, free⟩ := ord.names
  choose N c x H ox ne using fun j => h _ (unit j).1 (unit j).2.1 (unit j).2.2
  choose M mem using id H
  obtain ⟨X, sum⟩ := System.exists_sum M univ rfl
  refine ⟨_, X, fun y => ∑ j, (.const _ ‖c j (x j)‖ - mode (β j) (c j y)), by simpa using sum 0 fun j => by simpa using mem j 0, fun ψ => ?_, fun t l => ?_⟩
  · convert sum _ fun j => (M j).add_const_mem (mem j (-ex (β j • ψ)) (by simp)) ‖c j (x j)‖ using 1
    ext; simp [scaledMode, mode_add, mul_comm (ex _), neg_add_eq_sub]
  have limit j : ∃ ν, Tendsto (fun w => c j ((Q t).add w)) 𝒲 (𝓝 ν) ∧ ‖ν‖ = ‖c j (x j)‖ := by
    have := ((H j).tendsto (unit j).2.1 l (ox j) (o t)).mono_left le
    obtain ⟨ν, -, b⟩ := (isCompact_closedBall 0 (‖c j (x j)‖ + 1)).ultrafilter_le_nhds (𝒲.map fun w => c j ((Q t).add w))
      (tendsto_principal.2 (by simpa using this.eventually_le_const (lt_add_one _)))
    exact ⟨ν, b, tendsto_nhds_unique (Tendsto.norm b) this⟩
  choose ν lim norm using limit
  obtain ⟨φ, e⟩ := free ν
  have p θ j (_ : j ∈ univ) : 0 ≤ ‖c j (x j)‖ - mode (β j) (ν j) θ := sub_nonneg.2 (norm j ▸ le_of_abs_le (abs_mode_le ..))
  refine ⟨_, φ, tendsto_finsetSum _ fun j _ => (((mode _).continuous.tendsto _).comp (lim j)).const_sub _, ?_⟩
  simp only [ContinuousMap.sum_apply, ContinuousMap.sub_apply, ContinuousMap.const_apply, sum_eq_zero_iff_of_nonneg (p _)]
  refine ⟨fun θ => sum_nonneg (p θ), fun θ => ?_⟩
  simp only [mode_apply, sub_eq_zero]
  refine ⟨fun h => inj _ _ fun j => mul_left_cancel₀ (a := ν j) (norm_ne_zero_iff.1 (by simp [norm, ne])) (.trans ?_ (e j).symm),
    fun h j _ => by rw [h _ (unit j).1, e, norm]; rfl⟩
  simpa using Complex.eq_coe_norm_of_nonneg (Complex.re_eq_norm.1 ((h j (mem_univ _)).symm.trans (by simp [norm])))

theorem split_of_carries (ord : V.HasOrd I v) (h : ∀ k ∈ I, k ≠ 0 → V.ord k = v → Carries D k s) : ∃ φ, Split D Q I s φ := by
  obtain ⟨𝒲, le⟩ := Ultrafilter.exists_le (V.gauss 0 s)
  obtain ⟨N, X, g, z, mem, h⟩ := exists_separator o ord h le
  choose! S φ lim pos e using h
  refine ⟨φ, fun M C u zero l p => ?_⟩
  simp only [Rat.cast_lt] at l
  refine le_of_tendsto' (x := atTop) (C.tendsto_zeros (f := fun (L : ℕ) i t => ∫ θ, ⨅ ψ, (u i ψ (Q t) θ + L * S t (θ - ψ))) fun i j t b => ?_) fun L => ?_
  · have l := (l j).trans_le b
    exact tendsto_glue (u := (u i · (Q t))) ((continuous_apply _).comp (p i).1) (fun ω e θ => congr_fun ((p i).2.1 ω e θ) _) (pos t l) (e t l)
  refine le_of_forall_gt_imp_ge_of_dense fun ε b => le_of_tendsto (x := 𝒲)
    (C.tendsto_zeros (f := fun w i t => ∫ θ, ⨅ ψ, (u i ψ (Q t) θ + L * g ((Q t).add w) (θ - ψ))) fun i j t b => ?_)
    (((eventually_glue o z mem M C u zero (fun i => (l i).le) (fun i => (p i).1) (fun i => (p i).2.2) L b).mono fun _ => le_of_lt).filter_mono le)
  have := (p i).1
  exact (Continuous.tendsto (f := fun S : C(𝕋, ℝ) => ∫ θ, ⨅ ψ, (u i ψ (Q t) θ + L * S (θ - ψ))) (by fun_prop) _).comp (lim t ((l j).trans_le b))

theorem Carries.split (h : Carries D k s) (z : k ≠ 0) : ∃ φ, Split D Q (.span {k}) s φ := split_of_carries o (V.hasOrd_span z) fun _ m n e => by
  obtain ⟨b, rfl⟩ := Ideal.mem_span_singleton'.1 m
  replace n := left_ne_zero_of_mul n
  simpa [show V.ord b = 0 by simpa [V.ord_mul n z] using e] using h.dilate o z n

end RankTwoForms.Leaf.Green
