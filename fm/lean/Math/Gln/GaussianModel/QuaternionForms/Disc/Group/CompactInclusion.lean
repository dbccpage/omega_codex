import Gln.GaussianModel.QuaternionForms.Disc.Group.Basic

noncomputable section
namespace QuaternionForms
open Set Function Filter Topology MeasureTheory
open scoped ENNReal Pointwise
set_option linter.unusedSectionVars false

variable {D D' : Type} [Group D] [TopologicalSpace D] [MeasurableSpace D] [Scaled D]
  [Group D'] [TopologicalSpace D'] [MeasurableSpace D'] [Scaled D'] {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {σ τ : D} {a b c ℓ ε : ℝ} {K U V : Set D} {μ ν : Measure D} {A B B' C C' P P' Q Q' : Profile D}

namespace Profile

theorem exists_bump (h : IsCompact K) (o : IsOpen U) (s : K ⊆ U) : ∃ P : Profile D, (∀ σ ∈ K, P σ = 1) ∧ tsupport P ⊆ U ∧ ∀ σ, P σ ≤ 1 :=
  let ⟨f, a, b, c, d⟩ := exists_continuousMap_one_of_isCompact_subset_isOpen h o s
  ⟨⟨f, f.continuous, fun σ => (d σ).1, b⟩, a, c, fun σ => (d σ).2⟩

theorem exists_eqOn {f : D → ℝ} (h : IsCompact K) (o : IsOpen U) (s : K ⊆ U) (c : ContinuousOn f U) (n : ∀ σ ∈ U, 0 ≤ f σ) :
    ∃ P : Profile D, EqOn P f K ∧ tsupport P ⊆ U ∧ ∀ σ ∈ U, P σ ≤ f σ := by
  obtain ⟨P, e, t, l⟩ := exists_bump h o s
  have t' : tsupport (fun σ => P σ * f σ) ⊆ U := tsupport_mul_subset_left.trans t
  refine ⟨⟨fun σ => P σ * f σ, (P.continuous.continuousOn.mul c).continuous_of_tsupport_subset o t', fun σ => ?_, P.compact.mul_right⟩,
    fun σ m => by simp [e σ m], t', fun σ m => mul_le_of_le_one_left (n σ m) (l σ)⟩
  by_cases m : σ ∈ tsupport P
  exacts [mul_nonneg (by simp) (n σ (t m)), by simp [eq_zero_of_notMem m]]

theorem le_of_tsupport (h : ∀ σ ∈ tsupport P, P σ ≤ Q σ) : P ≤ Q := fun σ => (em _).elim (h σ) fun m => by simp [eq_zero_of_notMem m]
@[simp] theorem zero_inside (P : Profile D) : 0 ⋐ P := by simp [Inside]
@[simp] theorem fitsInside_zero_left (C P : Profile D) : FitsInside 0 C P := by simp [FitsInside]
@[simp] theorem fitsInside_zero_right (B P : Profile D) : FitsInside B 0 P := by simp [FitsInside]
theorem Inside.le (h : P ⋐ Q) : P ≤ Q := le_of_tsupport fun σ m => (h σ m).le
theorem Inside.pos (h : P ⋐ Q) (m : σ ∈ tsupport P) : 0 < Q σ := (P.nonneg σ).trans_lt (h σ m)
theorem Inside.mono (h : P ⋐ Q) (p : P' ≤ P) (q : Q ≤ Q') : P' ⋐ Q' := fun σ m => ((p σ).trans_lt (h σ (tsupport_mono p m))).trans_le (q σ)
theorem Inside.trans (h : A ⋐ B) (k : B ⋐ C) : A ⋐ C := h.mono le_rfl k.le

theorem Inside.add (h : P ⋐ Q) (k : P' ⋐ Q') : P + P' ⋐ Q + Q' := fun σ m =>
  (tsupport_add.le m).elim (fun m => add_lt_add_of_lt_of_le (h σ m) (k.le σ)) fun m => add_lt_add_of_le_of_lt (h.le σ) (k σ m)

theorem Inside.lt (h : P ⋐ Q) (p : 0 < Q σ) : P σ < Q σ := (em _).elim (h σ) fun m => by rwa [eq_zero_of_notMem m]

theorem Inside.sup (h : P ⋐ Q) (k : P' ⋐ Q) : P ⊔ P' ⋐ Q := fun _ m =>
  have p := (tsupport_sup.le m).elim h.pos k.pos
  max_lt (h.lt p) (k.lt p)

theorem Inside.inf (h : P ⋐ Q) (k : P ⋐ Q') : P ⋐ Q ⊓ Q' := fun σ m => lt_min (h σ m) (k σ m)

theorem Inside.smul (h : P ⋐ Q) (c : ℝ) : c • P ⋐ c • Q := by
  obtain p | p := le_or_gt c 0
  exacts [by simp [smul_of_nonpos p], fun σ m => by simpa [p, p.le] using h σ (tsupport_smul_subset m)]

theorem Inside.adj (h : P ⋐ Q) : P.adj ⋐ Q.adj := fun σ m => by simpa using h _ (tsupport_adj.le m)
theorem Inside.shift (h : P ⋐ Q) (τ : D) : P.shift τ ⋐ Q.shift τ := fun _ m => h _ (tsupport_shift.le m)
theorem Inside.sharp (h : P ⋐ Q) (τ : D) : P.sharp τ ⋐ Q.sharp τ := fun σ m => by simpa using h _ (tsupport_sharp.le m)
theorem Inside.comap (h : P ⋐ Q) (π : ScaledHom D' D) : P.comap π ⋐ Q.comap π := fun _ m => h _ (tsupport_comap π m)

theorem exists_margin {X : Type} [TopologicalSpace X] {K : Set X} {f : X → ℝ} {g : X → D} (k : IsCompact K) (c : Continuous f) (d : Continuous g)
    (h : ∀ x ∈ K, f x < Q (g x)) : ∃ δ > 0, ∃ V ∈ 𝓝 (1 : D), ∀ x ∈ K, ∀ u ∈ V, ∀ v ∈ V, f x + δ ≤ Q (u * g x * v) := by
  have e : ∀ᶠ p : ℝ × D × D in 𝓝 (0, 1, 1), ∀ x ∈ K, f x + p.1 < Q (p.2.1 * g x * p.2.2) :=
    k.eventually_forall_of_forall_eventually fun x m => ContinuousAt.eventually_lt (by fun_prop) (by fun_prop) (by simpa using h x m)
  obtain ⟨δ, p, e⟩ := e.curry_nhds.exists_gt
  obtain ⟨V, v, e⟩ := mem_prod_self_iff.1 (nhds_prod_eq.ge e)
  exact ⟨δ, p, V, v, fun x m u a v b => (@e (u, v) ⟨a, b⟩ x m).le⟩

theorem inside_iff : P ⋐ Q ↔ ∃ δ > 0, ∃ V ∈ 𝓝 (1 : D), ∀ σ, 0 < P σ → ∀ u ∈ V, ∀ v ∈ V, P σ + δ ≤ Q (u * σ * v) := by
  refine ⟨fun h => ?_, fun ⟨δ, p, V, v, h⟩ σ m => (lt_add_of_pos_right _ p).trans_le ?_⟩
  · obtain ⟨δ, p, V, v, k⟩ := exists_margin P.compact P.continuous continuous_id h
    exact ⟨δ, p, V, v, fun σ m => k σ (mem_tsupport m)⟩
  · exact le_on_closure (f := (P · + δ)) (fun σ m => by simpa using h σ (pos_iff.2 m) 1 (mem_of_mem_nhds v) 1 (mem_of_mem_nhds v))
      (by fun_prop) Q.continuous.continuousOn m

theorem le_on_tsupport {f g : D × D → ℝ} (c : Continuous f) (d : Continuous g) (h : ∀ σ τ, 0 < B σ → 0 < C τ → f (σ, τ) ≤ g (σ, τ))
    (m : σ ∈ tsupport B) (n : τ ∈ tsupport C) : f (σ, τ) ≤ g (σ, τ) :=
  le_on_closure (s := support B ×ˢ support C) (fun _ m => h _ _ (pos_iff.2 m.1) (pos_iff.2 m.2)) c.continuousOn d.continuousOn
    (closure_prod_eq.ge (mk_mem_prod m n))

theorem fitsInside_iff : FitsInside B C P ↔
    ∃ δ > 0, ∃ V ∈ 𝓝 (1 : D), ∀ σ τ, 0 < B σ → 0 < C τ → ∀ u ∈ V, ∀ v ∈ V, B σ + C τ / expo σ + δ ≤ P (u * (σ * τ) * v) := by
  refine ⟨fun h => ?_, fun ⟨δ, p, V, v, h⟩ σ m τ n => (lt_add_of_pos_right _ p).trans_le ?_⟩
  · obtain ⟨δ, p, V, v, k⟩ := exists_margin (f := fun p => B p.1 + C p.2 / expo p.1) (B.isCompact_tsupport.prod C.compact)
      (by fun_prop (disch := simp)) continuous_mul fun _ m => h _ m.1 _ m.2
    exact ⟨δ, p, V, v, fun σ τ m n => k (σ, τ) ⟨mem_tsupport m, mem_tsupport n⟩⟩
  · exact le_on_tsupport (f := fun p => B p.1 + C p.2 / expo p.1 + δ) (by fun_prop (disch := simp)) (P.continuous.comp continuous_mul)
      (fun σ τ m n => by simpa using h σ τ m n 1 (mem_of_mem_nhds v) 1 (mem_of_mem_nhds v)) m n

theorem FitsInside.fits (h : FitsInside B C P) : Fits B C P := fun σ τ m n => (h σ (mem_tsupport m) τ (mem_tsupport n)).le

theorem Fits.le (h : Fits B C P) (m : σ ∈ tsupport B) (n : τ ∈ tsupport C) : B σ + C τ / expo σ ≤ P (σ * τ) :=
  le_on_tsupport (f := fun p => B p.1 + C p.2 / expo p.1) (by fun_prop (disch := simp)) (P.continuous.comp continuous_mul) h m n

theorem Fits.mem (h : Fits B C P) (m : σ ∈ tsupport B) (n : τ ∈ tsupport C) : σ * τ ∈ tsupport P :=
  map_mem_closure₂ continuous_mul m n fun σ m τ n =>
    ((add_pos (pos_iff.2 m) (div_pos (pos_iff.2 n) (by simp))).trans_le (h σ τ (pos_iff.2 m) (pos_iff.2 n))).ne'

theorem Fits.inside (h : Fits B C P) (k : P ⋐ Q) : FitsInside B C Q := fun _ m _ n => (h.le m n).trans_lt (k _ (h.mem m n))

theorem Fits.inside_left (h : Fits B C P) (k : B' ⋐ B) : FitsInside B' C P := fun σ m _ n =>
  lt_of_lt_of_le (by simpa using k σ m) (h.le (tsupport_mono k.le m) n)

theorem Fits.inside_right (h : Fits B C P) (k : C' ⋐ C) : FitsInside B C' P := fun _ m τ n =>
  lt_of_lt_of_le (by simpa [div_lt_div_iff_of_pos_right] using k τ n) (h.le m (tsupport_mono k.le n))

theorem Fits.mono (h : Fits B C P) (b : B' ≤ B) (c : C' ≤ C) (p : P ≤ P') : Fits B' C' P' := fun σ τ m n =>
  (add_le_add (b σ) (div_le_div_of_nonneg_right (c τ) (by simp))).trans ((h σ τ (m.trans_le (b σ)) (n.trans_le (c τ))).trans (p _))

theorem FitsInside.mono (h : FitsInside B C P) (b : B' ≤ B) (c : C' ≤ C) (p : P ≤ P') : FitsInside B' C' P' := fun σ m τ n =>
  (add_le_add (b σ) (div_le_div_of_nonneg_right (c τ) (by simp))).trans_lt ((h σ (tsupport_mono b m) τ (tsupport_mono c n)).trans_le (p _))

theorem Fits.adj (h : Fits B C P) : Fits C.adj B.adj P.adj := fun σ τ m n => by
  convert mul_le_mul_of_nonneg_left (h τ⁻¹ σ⁻¹ (by simpa using n) (by simpa using m)) (expPosition_nonneg (σ * τ)⁻¹) using 1 <;> simp
  field [discExp_ne_zero τ]

theorem FitsInside.adj (h : FitsInside B C P) : FitsInside C.adj B.adj P.adj := fun σ m τ n => by
  convert mul_lt_mul_of_pos_left (h τ⁻¹ (tsupport_adj.le n) σ⁻¹ (tsupport_adj.le m)) (expPosition_pos (σ * τ)⁻¹) using 1 <;> simp
  field [discExp_ne_zero τ]

theorem Fits.smul (h : Fits B C P) (c : ℝ) : Fits (c • B) (c • C) (c • P) := fun σ τ m n => by
  simpa [mul_add, mul_div] using mul_le_mul_of_nonneg_left
    (h σ τ (pos_of_mul_pos_right m (by simp)) (pos_of_mul_pos_right n (by simp))) (le_max_right c 0)

theorem FitsInside.smul (h : FitsInside B C P) (c : ℝ) : FitsInside (c • B) (c • C) (c • P) := by
  obtain p | p := le_or_gt c 0
  · simp [smul_of_nonpos p]
  intro σ m τ n
  simpa [mul_add, mul_div, p.le] using mul_lt_mul_of_pos_left (h σ (tsupport_smul_subset m) τ (tsupport_smul_subset n)) p

theorem Fits.shift (h : Fits B C P) (τ : D) : Fits B (C.shift τ) (P.shift τ) := fun σ ρ m n => by simpa [mul_assoc] using h σ _ m n

theorem FitsInside.shift (h : FitsInside B C P) (τ : D) : FitsInside B (C.shift τ) (P.shift τ) := fun σ m ρ n => by
  simpa [mul_assoc] using h σ m _ (tsupport_shift.le n)

theorem Fits.sharp (h : Fits B C P) (τ : D) : Fits (B.sharp τ) C (P.sharp τ) := fun σ ρ m n => by
  simpa [mul_add, mul_div, mul_assoc, mul_div_mul_left] using mul_le_mul_of_nonneg_left (h (τ * σ) ρ (by simpa using m) n) (expPosition_nonneg τ)

theorem FitsInside.sharp (h : FitsInside B C P) (τ : D) : FitsInside (B.sharp τ) C (P.sharp τ) := fun σ m ρ n => by
  simpa [mul_add, mul_div, mul_assoc, mul_div_mul_left] using mul_lt_mul_of_pos_left (h (τ * σ) (tsupport_sharp.le m) ρ n) (expPosition_pos τ)

theorem Fits.middle (h : Fits B C P) (τ : D) : Fits (B.shift τ) (C.sharp τ) P := fun σ ρ m n => by
  convert h (σ * τ⁻¹) (τ * ρ) m (by simpa using n) using 1 <;> simp [mul_assoc, field]

theorem FitsInside.middle (h : FitsInside B C P) (τ : D) : FitsInside (B.shift τ) (C.sharp τ) P := fun σ m ρ n => by
  convert h (σ * τ⁻¹) (tsupport_shift.le m) (τ * ρ) (tsupport_sharp.le n) using 1 <;> simp [mul_assoc, field]

theorem Fits.comap (h : Fits B C P) (π : ScaledHom D' D) : Fits (B.comap π) (C.comap π) (P.comap π) := fun σ τ m n => by
  simpa using h _ _ m n

theorem FitsInside.comap (h : FitsInside B C P) (π : ScaledHom D' D) : FitsInside (B.comap π) (C.comap π) (P.comap π) :=
  fun σ m τ n => by simpa using h _ (tsupport_comap π m) _ (tsupport_comap π n)

theorem exists_inside_subset (o : IsOpen U) (s : tsupport P ⊆ U) : ∃ Q, P ⋐ Q ∧ tsupport Q ⊆ U :=
  let ⟨Q, e, t, _⟩ := exists_bump P.compact o s
  ⟨P + Q, fun σ m => by simp [e σ m], by simp [s, t]⟩

theorem exists_inside (P : Profile D) : ∃ Q, P ⋐ Q := (exists_inside_subset isOpen_univ (subset_univ _)).imp fun _ => And.left

theorem exists_inside_of_directed {ι : Type*} [Nonempty ι] {A : ι → Profile D} (d : Directed (· ≤ ·) A)
    (h : ∀ σ ∈ tsupport P, ∃ i, P σ < A i σ) : ∃ i, P ⋐ A i :=
  P.isCompact_tsupport.elim_directed_cover (fun i => {σ | P σ < A i σ}) (fun i => isOpen_lt P.continuous (A i).continuous)
    (fun σ m => mem_iUnion.2 (h σ m)) (d.mono_comp _ (g := fun A : Profile D => {σ | P σ < A σ}) fun _ _ l σ m => lt_of_lt_of_le m (l σ))

theorem exists_inside_smul (h : ∀ σ ∈ tsupport P, 0 < Q σ) : ∃ c > (0 : ℝ), P ⋐ c • Q := by
  obtain ⟨c, k⟩ := exists_inside_of_directed (P := P) (A := fun c : ℝ => c • Q) (Monotone.directed_le fun _ _ l => smul_mono l le_rfl) fun σ m =>
    let ⟨n, k⟩ := exists_lt_nsmul (h σ m) (P σ); ⟨n, by simpa using k⟩
  exact ⟨max c 1, by simp, k.mono le_rfl (smul_mono (by simp) le_rfl)⟩

theorem exists_fitsInside_le {f : D → ℝ} (o : IsOpen U) (c : ContinuousOn f U)
    (h : ∀ σ ∈ tsupport B, ∀ τ ∈ tsupport C, σ * τ ∈ U ∧ B σ + C τ / expo σ < f (σ * τ)) :
    ∃ P, FitsInside B C P ∧ tsupport P ⊆ U ∧ ∀ σ ∈ tsupport P, P σ ≤ f σ := by
  obtain ⟨P, e, s, l⟩ := exists_eqOn (B.isCompact_tsupport.mul C.isCompact_tsupport) (c.isOpen_inter_preimage o (isOpen_Ioi (a := 0)))
    (mul_subset_iff.2 fun σ m τ n => (h σ m τ n).imp_right (add_nonneg (by simp) (div_nonneg (by simp) (by simp))).trans_lt)
    (c.mono inter_subset_left) fun _ m => le_of_lt m.2
  exact ⟨P, fun σ m τ n => (h σ m τ n).2.trans_eq (e (mul_mem_mul m n)).symm, s.trans inter_subset_left, fun σ m => l σ (s m)⟩

theorem exists_fitsInside (B C : Profile D) : ∃ P, FitsInside B C P := by
  obtain ⟨c, h⟩ := (B.isCompact_tsupport.prod C.compact).bddAbove_image (f := fun p => B p.1 + C p.2 / expo p.1) (by fun_prop (disch := simp))
  exact (exists_fitsInside_le (f := fun _ => c + 1) isOpen_univ continuousOn_const fun σ m τ n =>
    ⟨trivial, (h ⟨(σ, τ), ⟨m, n⟩, rfl⟩).trans_lt (by simp)⟩).imp fun _ => And.left

end Profile
end QuaternionForms
