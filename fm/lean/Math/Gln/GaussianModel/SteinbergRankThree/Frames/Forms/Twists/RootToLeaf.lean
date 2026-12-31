import Gln.GaussianModel.SteinbergRankThree.Frames.Forms.Twists.Series
import Gln.GaussianModel.SteinbergRankThree.Frames.Forms.Twists.Denominator
import Gln.GaussianModel.SteinbergRankThree.Frames.Forms.Extension.ExtensionTheorem

noncomputable section

namespace SteinbergRankThree.Lam.Twists
open GaussianFoundations Maass RankTwoForms Half Filter Function Wronskian Extension
open scoped NNReal

variable [Datum] {σ : Scale} {K : Lin} [Tensor K] [ValuedField K] [AdicField σ K] {L : Label K (Two → Hs) (Two → Γ) (Two → G)} (S : Small)
  {t τ q u w : ℝ} {s F : L.Fun} {θ : σ → (Two → Hs) → Cl}

theorem height_le_pair (z : Two → Hs) (a) : height z ≤ height (z a) * spread (z none) (z leaf) :=
  height_pi_le.2 ⟨one_le_mul (one_le_height _) (one_le_spread ..), fun b => by
    grw [height_le_spread (z a) (z b), mul_comm]; gcongr
    rcases a with _ | _ <;> rcases b with _ | _ <;> simp [spread_comm (z none)]⟩

theorem box_congr (e : L.along leaf (· none) (2 * t) (F - s) = 0) {a : Two → ℝ} (i : ∀ j, a j ∈ Set.Icc 0 t) (y) :
    box L.toCuts (fun _ => y) a F = box L.toCuts (fun _ => y) a s := by
  rw [← sub_eq_zero, ← map_sub, ← box_mul_graph (a := none) (b := leaf) nofun (one_smul ..) (fun a => (i a).1) (u := 2 * t) (by linarith [(i none).2, (i leaf).2])]
  simp only [one_smul, Module.End.mul_apply, e, map_zero]

theorem Small.exists_unit (p : 0 < q) (m : s ∈ L.sections (bundle (pair u w))) (t) : ∃ θ : σ → (Two → Hs) → Cl, IsMult θ ∧ IsMult θ⁻¹ ∧ (∀ i z, θ i z ≠ 0) ∧
    ∃ c, ∀ τ ≤ t, L.Le (L.mul θ (L.along leaf (fun _ => S.y) τ s)) fun i _ z =>
      size c i * ((‖decayingWeightFunction (z leaf)‖₊ ^ 3 * canon (z leaf) ^ 12) ^ expo q i * canon (z none) ^ expo u i) := by
  obtain ⟨b, big⟩ := exists_nat_ge (t / q)
  obtain ⟨d, fn, inv, M, le⟩ := exists_denominator b
  have ne (z) : d z ≠ 0 := fun e => by simpa [e] using le z
  have N := IsMetric.pi (P := fun _ => Hs) fun a : Two => isMetric_metric (σ := σ) (pair u w a)
  obtain ⟨a, l⟩ := L.exists_le_of_mem m N (.pi fun _ => keeps_metric _)
  obtain ⟨c, k⟩ := (IsCount.expo (σ := σ) q).pow_le_size (ℓ ^ b * M)
  have A : IsMult fun (i : σ) (z : Two → Hs) => (decayingWeightFunction (z leaf) ^ 9 / d (z leaf)) ^ expo q i :=
    (((isFn_spike.pow 9).div inv).comp (isFn_apply leaf)).isMult_pow (.expo q)
  refine ⟨_, A, ?_, by simp [ne], a + c, fun τ o => ?_⟩
  · simp only [Pi.inv_def, ← inv_pow, inv_div]
    exact ((fn.div (isInv_spike.pow 9)).comp (isFn_apply leaf)).isMult_pow (.expo q)
  have O := isOper_at (σ := σ) leaf S.y τ
  have B : IsOper fun (i : σ) f => (fun z : Two → Hs => (decayingWeightFunction (z leaf) ^ 9 / d (z leaf)) ^ expo q i) * f := IsOper.id.mul_left A
  rw [← Module.End.mul_apply, Jets.mul, Cuts.along, ← L.app_comp B O]
  refine l.app ((IsMetric.size a).mul N).1 (B.comp O) (.of_forall fun 𝕜 R ε e => ⟨R, ?_⟩)
  filter_upwards [k, scaledExponent_mono (o.trans ((div_le_iff₀ p).1 big)), eventually_exponent_nat_mul b q] with i k o E g _ f h z r
  obtain ⟨_, x⟩ := (h.1.eventually_slice z leaf).exists
  have one : 1 ≤ (ℓ : ℝ≥0) * (1 ⊔ ‖coord (z leaf)‖₊) := one_le_mul one_lt_ell.le le_sup_left
  have T := taylorPoly_le_pow (z := z leaf) (B := size a i * canon (z none) ^ expo u i)
    ⟨x, fun y m => (h.2 _ (update_mem_region r (region_mono zero_le m))).trans_eq (by simp [piWeight, metric, canon_of_mem_region m])⟩ S.mem one (by
      rw [zero_add, pow_one]; gcongr
      exact pi_nnnorm_le_iff.2 fun v => nnnorm_sub_le_of_le (le_sup_of_le_right (nnnorm_le_pi_nnnorm ..)) (le_sup_of_le_left (by simpa using S.mem.1 v))) (expo τ i)
  have U : ‖decayingWeightFunction (z leaf) ^ 9 / d (z leaf)‖₊ * (ℓ * (1 ⊔ ‖coord (z leaf)‖₊)) ^ b ≤ ℓ ^ b * M * (‖decayingWeightFunction (z leaf)‖₊ ^ 3 * canon (z leaf) ^ 12) := by
    have := nnnorm_ne_zero_iff.2 (ne (z leaf))
    grw [mul_pow, le, nnnorm_div, nnnorm_pow, ← show _ ≤ canon _ ^ 12 from spike_mul_height (z leaf) (m := 6) (n := 2) le_rfl]
    exact le_of_eq (by field_simp)
  grw [Pi.mul_apply, nnnorm_mul, taylorAlong, T, pow_le_pow_right₀ one (o.trans E.le), pow_mul, nnnorm_pow, mul_left_comm, ← mul_pow, U, mul_pow (_ * M), k,
    ← one_le_size.2 e.le, size_add]
  exact le_of_eq (by ring)

theorem Small.exists_lower (p : 0 < t) (q0 : 0 < q) (hu : extensionWidthCost 1 * (2 * t) ≤ u) (hw : extensionWidthCost 1 * (2 * t) ≤ w) {c}
    (l : L.Le s fun i _ z => size c i * ((‖decayingWeightFunction (z leaf)‖₊ ^ 3 * canon (z leaf) ^ 12) ^ expo q i * canon (z none) ^ expo (u + w) i)) :
    ∃ F, S.IsTerm (bundle (pair u (w + 18 * q))) t F ∧ L.along leaf (· none) (2 * t) (F - s) = 0 := by
  have n : Nef ⊥ fun z : Two → Hs => ‖decayingWeightFunction (z leaf)‖₊ ^ 3 * canon (z leaf) ^ 12 :=
    ((isFn_spike.comp (isFn_apply leaf)).nef.pow 3).mul ((nef_eval ⊥ leaf).pow 12)
  have N : IsNef fun (i : σ) (_ : Two → G) (z : Two → Hs) => (‖decayingWeightFunction (z leaf)‖₊ ^ 3 * canon (z leaf) ^ 12) ^ expo q i :=
    ⟨n.isWeight.power (.expo q), ⊥, fun R _ => .power (n R) (.expo q)⟩
  obtain ⟨F, l, e, z⟩ := exists_extension (L := L.toCuts) (s := s) (c := c) (k := 1) (a := none) (B := {leaf}) (t := 2 * t) (u := u) (v := fun _ => w) S.distant
    (by simp) (by positivity) (by simpa) (fun _ _ => hw) N (by simpa only [Finset.sum_singleton])
  refine ⟨F, ⟨L.decays_of_le l (decays_bundle ((IsMetric.size c).1.mul (N.1.mul (isWeight_moved ..))) (lt_min q0 (mul_pos two_pos p))
    (c + extensionWidthCost 1 * (2 * t)) ?_), z _ (by simp) _⟩, by simpa only [Finset.iSup_singleton, LinearMap.mem_ker] using e⟩
  filter_upwards [scaledExponent_mono (min_le_left q (2 * t)), scaledExponent_mono (min_le_right q (2 * t)), scaledExponent_add (le_trans (by positivity) hw) (t := 18 * q) (by positivity),
    eventually_exponent_nat_mul 18 q] with i a b e₁ e₂ z
  push_cast at e₂
  have := spread_pos (z none) (z leaf)
  simp only [moved, Finset.prod_singleton, Fintype.prod_option, Fintype.prod_unique, pair, Option.elim, e₁, e₂, size_add]
  grw [height_le_pair z leaf, mul_pow (height _), pow_le_pow_right₀ (one_le_height _) a, pow_le_pow_right₀ (one_le_spread ..) b, otherGap_le_one,
    show 18 * expo q i = 12 * expo q i + 2 * (3 * expo q i) by ring, pow_add, pow_add, ← spike_mul_height (z leaf) le_rfl, div_pow, pow_one]
  exact le_of_eq (by field_simp; ring)

theorem Small.lower_mem {j} (h : S.IsTerm j t F) (o : IsMult θ) (e : L.along leaf (· none) (2 * t) (F - L.mul θ (L.along leaf (fun _ => S.y) τ s)) = 0) {x}
    {β ψ : Profile 𝔾} (k : s ∈ cells L (fun a => if a = none then x else point S.y) β ψ) (b : ∀ a u, pair β ψ a u ≤ t) (small : ∀ a, tsupport ⇑(pair β ψ a) ⊆ S.V)
    {Z : Two → Set G} (m : ∀ a, MeasurableSet (Z a)) (w : ∀ a, Z a ⊆ S.W) (p : ∀ g ∈ Z leaf, τ ≤ ψ (onLeaf 1 g)) :
    L.only (.pi .univ Z) F ∈ cells L (fun _ => x) β ψ := mem_boxKer.2 fun Y y a c => by
  rw [← only_box, L.only_only (.univ_pi fun a => (c a).1) (.univ_pi m), ← Set.pi_inter_distrib]
  obtain e | ⟨g, n⟩ := (Set.univ.pi fun a => Y a ∩ Z a).eq_empty_or_nonempty
  · rw [e, L.only_empty]; rfl
  by_cases! z : ∃ j, a j ≤ 0
  · obtain ⟨a, z⟩ := z; rw [← box_mul_at a z, L.along_of_nonpos le_rfl]; simp
  choose u v r using fun a => (c a).out
  have i (j) : a j ∈ Set.Icc 0 t := ⟨(z j).le, (r j _ (n j trivial).1).trans (b ..)⟩
  have V (j) := small j (subset_closure ((z j).trans_le (r j _ (n j trivial).1)).ne')
  obtain ⟨δ, d, E⟩ := (smul_place_eq_iff (u := onLeaf (u leaf) (g leaf) * (onLeaf (u none) (g none))⁻¹) (g := g none) (g' := g leaf) (z := y none) (z' := y leaf)).1
    (by rw [← onLeaf_smul (v none), ← onLeaf_smul (v leaf), mul_smul, inv_smul_smul])
  obtain ne | rfl := ne_or_eq δ 1
  · rw [← box_mul_graph (a := none) (b := leaf) nofun E (fun a => (i a).1) (u := 2 * t) (by linarith [(i none).2, (i leaf).2]), Module.End.mul_apply,
      h.other (S.far (w _ (n _ trivial).2) (w _ (n _ trivial).2) (V _) (V _) d ne)]; simp
  have : y = fun _ => y none := funext (Option.rec rfl fun _ => by simpa using E.symm)
  have O := isOper_at (σ := σ) leaf S.y τ
  have B := mul_box (X := Wronskian.box L.toCuts (fun _ => y none) a * L.along leaf (fun _ => S.y) τ) (y := pair (y none) S.y) (t := pair (a none) τ) <| by
    rintro (_ | _) <;> dsimp only [pair, Option.elim]
    · have R := isOper_at (σ := σ) (none : Two) (y none) (a none)
      conv_rhs => rw [← box_mul_at none le_rfl]
      simp only [mul_assoc, Cuts.along, ← L.app_comp O R, ← L.app_comp R O]
      refine congrArg _ (app_ext (O.comp R) (R.comp O) ?_)
      filter_upwards [at_outer (none : Two) (y none) (a none), at_outer leaf S.y τ] with i p q f k
      rw [p _ _ (k _), q _ _ (k _), p ⊥ _ (by simpa using k _), q ⊥ _ (by simpa using k _), update_comm (show none ≠ leaf from nofun)]; simp
    · rw [mul_assoc, Cuts.along, ← L.app_comp O O]; simp only [taylorAlong_taylorAlong (φ := fun _ : Two → Hs => S.y) fun _ _ => rfl, inf_idem]
  rw [this, box_congr e i, ← box_mul o, ← Module.End.mul_apply _ (L.along ..), ← B, Module.End.mul_apply, Module.End.mul_apply, only_box, L.only_mul _ o, only_box,
    Cuts.along, L.only_app _ O, mem_boxKer.1 k]
  · simp
  rintro (_ | _)
  exacts [⟨(c _).1.inter (m _), _, v none, fun g a => r _ g a.1⟩, ⟨(c _).1.inter (m _), 1, by simp, fun g a => p g a.2⟩]

end SteinbergRankThree.Lam.Twists
