import Gln.GaussianModel.SteinbergRankThree.Lamination.Diagonals.Frame
import Gln.GaussianModel.SteinbergRankThree.Lamination.Diagonals.BoundedCells
import Gln.GaussianModel.SteinbergRankThree.Lamination.Diagonals.InjectiveLists

noncomputable section

namespace SteinbergRankThree.Lam

open GaussianFoundations Maass RankTwoForms Half Function Filter Topology
open scoped NNReal

variable [Datum] {σ : Scale} {K : Lin} [Tensor K] [ValuedField K] [AdicField σ K] {ι : Type} [Fintype ι] [DecidableEq ι] {U : Set Gt}

theorem DisjointFramings.exists_growth (T : DisjointFramings K ι) {s} (m : s ∈ T.label.sections T.cocycle) {t : ℝ} {W : ℕ} (p : 0 < t) (l : 3 * ∑ a, (T a).w ≤ W * t) :
    ∃ (ρ : _) (c : ℕ), IsWeight ρ ∧ T.label.Le s ρ ∧ ∀ R, ∀ᶠ i in σ.𝒰, ∀ g, ∀ z ∈ region _ R, ρ i g z ≤ ((ℓ : ℝ≥0) ^ (c + W * R)) ^ expo t i := by
  have w : IsMetric T.metric := .pi fun _ => isMetric_metric _
  obtain ⟨r, h⟩ := Label.exists_le_of_mem m w (.pi fun _ => keeps_metric _)
  obtain ⟨c, k⟩ := exists_size_le_pow (σ := σ) p r
  refine ⟨_, c, ((IsMetric.size r).mul w).toIsWeight, h, fun R => ?_⟩
  filter_upwards [k, scaledExponent_mono l, eventually_exponent_nat_mul W t, eventually_exponent_nat_mul 3 (∑ a, (T a).w), scaledExponent_sum (S := .univ) fun a _ => (T a).pos.le] with i k l e₁ e₂ e₃ g z m
  rw [e₁, ← Nat.cast_ofNat, e₂, e₃] at l
  have : T.metric i g z ≤ ∏ a, (((ℓ : ℝ≥0) ^ R) ^ 3) ^ expo (T a).w i :=
    Finset.prod_le_prod fun a _ => show canon _ ^ _ ≤ _ by grw [canon_le, mem_region_iff_height.1 (mem_region_pi.1 m a)]
  grw [k, this, Finset.prod_pow_eq_pow_sum]
  simp only [← pow_mul, ← pow_add]
  exact pow_le_pow_right₀ one_lt_ell.le (by linarith [Nat.mul_le_mul_left R l])

variable (K ι) in
theorem DisjointFramings.exists_list (o : IsOpen U) (n : U.Nonempty) (k : IsCompact (closure U)) (W : ℕ) : ∃ S : Finset Hs,
    ∀ t > 0, ∀ (T : DisjointFramings K ι) a b, a ≠ b → 3 * ∑ a, (T a).w ≤ W * t → ∀ (ψ C : Profile 𝔾) (k : Gt), (∀ u, ψ u ≤ W * t) → (∀ u, k * u ∈ U → t ≤ C u) →
      ∀ X ≤ T.source.space, (∀ y ∈ S, X ≤ T.source.space ⊓ (T a).frame.D (T b).frame ψ ⊔ T.source.space ⊓ (T a).frame.K (point y) C) →
        X ≤ (T a).frame.D (T b).frame ψ := by
  obtain ⟨S, h⟩ := Cuts.exists_cells_graph K ι o n k W
  refine ⟨S, fun t p T a b n w ψ C k l c X x q => ge_of_tendsto (((T a).frame.tendsto_D_lower (T b).frame ψ).mono_left (nhdsWithin_le_nhds (s := Set.Ioi 0)))
    (eventually_nhdsWithin_of_forall fun ε e => le_trans ?_ ((T.sub_graphKer_le_D n _).trans inf_le_right))⟩
  let I := {c : Dˣ × ℝ × Set (ι → G) // MeasurableSet c.2.2 ∧ ∀ g ∈ c.2.2, c.2.1 ≤ ψ.lower ε (shift (g a) (g b) c.1)}
  have O (η) : MeasurableSet {g | k * onLeaf (toGt η) g ∈ U} := (o.preimage (f := fun g => k * onLeaf _ g) (by fun_prop)).measurableSet
  refine le_trans ?_ (T.source.sub_mono (A := T.label.sections T.cocycle ⊓ ⨅ c : I × Dˣ × S,
    LinearMap.ker (T.label.pointJets a {g | k * onLeaf (toGt c.2.1) g ∈ U} (unitMat c.2.1 • c.2.2.1) t * T.label.graphJets a b c.1.1.2.2 c.1.1.1 c.1.1.2.1))
      fun s m => Cuts.mem_graphKer.2 fun δ r Z z u => ?_)
  · rw [T.source.sub_sections_inf, T.source.sub_iInf fun _ => .ker _]
    refine le_inf x (le_iInf fun ⟨⟨⟨δ, r, Z⟩, z, u⟩, η, y, m⟩ => (q y m).trans ?_)
    grw [T.D_le_sub_graphKer n ψ e, ← T.sub_boxKer_single]
    refine sup_le (T.source.sub_mono fun s m => ?_) (T.source.sub_mono fun s m => ?_) <;> rw [LinearMap.mem_ker, Module.End.mul_apply]
    · rw [Cuts.mem_graphKer.1 m δ r Z z u, LinearMap.map_zero]
    refine Cuts.pointJets_graphJets n (O η) ?_ z δ r
    simpa using Cuts.mem_boxKer.1 m (fun _ => {g | k * onLeaf (toGt η) g ∈ U}) (fun _ => unitMat η • y) (fun _ => t)
      fun _ _ => ⟨O η, toGt η, (point_smul ..).symm, fun g => c _⟩
  obtain rfl | ⟨g, j⟩ := Z.eq_empty_or_nonempty
  · simp [Cuts.graphJets]
  obtain ⟨m, m'⟩ := Submodule.mem_inf.1 m
  obtain ⟨ρ, c, ρ₁, ρ₂, ρ₃⟩ := T.exists_growth m p w
  exact h t p _ s ρ c ρ₁ ρ₂ ρ₃ a b k Z δ r ((u g j).trans ((ψ.lower_le_self ε _).trans (l _))) z fun η y q =>
    (Submodule.mem_iInf _).1 m' (⟨(δ, r, Z), z, u⟩, η, ⟨y, q⟩)

variable (K) in
theorem listed_frames : Listed (frames K) := by
  intro w ψ C n
  obtain ⟨u, n⟩ := DFunLike.ne_iff.1 n
  obtain ⟨η, p, l⟩ := exists_between ((C.nonneg u).lt_of_ne' n)
  obtain ⟨W, k⟩ := Archimedean.arch (ψ.peak ⊔ 3 * w / rate) p
  rw [sup_le_iff, nsmul_eq_mul, div_le_iff₀ rate_pos] at k
  obtain ⟨S, h⟩ := DisjointFramings.exists_list K Bool (U := {u | η < C u}) (isOpen_lt continuous_const C.continuous) ⟨u, l⟩
    (C.hasCompactSupport.closure_of_subset fun u m => subset_closure (p.trans m).ne') W
  refine ⟨_, fun j => point (S.equivFin.symm j), ?_⟩
  rintro t q _ ⟨F, g, rfl⟩ _ ⟨F', g', rfl⟩ d (l : rate * F.w + rate * F'.w ≤ _)
  obtain ⟨T, rfl, rfl⟩ : ∃ T : DisjointFramings K Bool, T true = F ∧ T false = F' :=
    ⟨⟨(cond · F F'), by rintro (_ | _) (_ | _) n; exacts [(n rfl).elim, d.symm, d, (n rfl).elim]⟩, rfl, rfl⟩
  have e : (T true).source.space ⊓ (T false).source.space ≤ T.source.space := by rw [T.space_eq, iInf_bool_eq]
  let move (H : HaarGroup) (g : H) (C : Profile H) := g • C
  rw [Frame.D_translate]
  refine h (t * η) (mul_pos q p) T true false (by simp) ?_ _ (move 𝔾 g (t • C)) g⁻¹
    (fun u => ?_) (fun u m => ?_) _ (inf_le_left.trans e) fun y m => inf_le_right.trans (iInf_le_of_le (S.equivFin ⟨y, m⟩) ?_)
  · rw [Fintype.sum_bool]; exact le_of_mul_le_mul_left (by nlinarith [k.2]) rate_pos
  · rw [Divisor.about_group_apply]
    change max t 0 * ψ _ ≤ _
    grw [max_eq_left q.le, ψ.le_peak, k.1, mul_left_comm]
  · change _ ≤ max t 0 * C (g⁻¹ * u)
    rw [max_eq_left q.le]; exact mul_le_mul_of_nonneg_left (le_of_lt m) q.le
  simp only [Equiv.symm_apply_apply]
  exact sup_le_sup (le_inf ((Frame.D_le ..).trans e) le_rfl) (le_inf ((inf_le_inf_right _ ((T true).source.sub_le _)).trans e) inf_le_left)

theorem boxed (S : Surface K 𝔾 Point) (e : S.frames = frames K) : S.Boxed := Listed.boxed (e ▸ listed_frames K)

end SteinbergRankThree.Lam
