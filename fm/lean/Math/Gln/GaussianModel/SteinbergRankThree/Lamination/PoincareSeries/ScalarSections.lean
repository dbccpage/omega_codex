import Gln.GaussianModel.SteinbergRankThree.Lamination.PoincareSeries.Convergence

noncomputable section

namespace SteinbergRankThree.Lam

open GaussianFoundations Maass RankTwoForms Half Filter MeasureTheory Cuts
open scoped NNReal Pointwise

variable [Datum] {σ : Scale} {K : Lin} [Tensor K] [ValuedField K] [AdicField σ K] {P Γ H α β : Type} [Leaf P] [TopologicalSpace H]
  [MeasureSpace H] {ρ ρ' τ : σ → H → P → ℝ≥0}

theorem Jets.Bdd.mul_of_le {J : Jets K P} {s : J.Fun} {R t u f} (b : J.Bdd (R + 1) t s) (m : IsMult f)
    (l : ∀ᶠ i in σ.𝒰, ∀ z ∈ region P R, ‖f i z‖₊ ≤ size u i) : J.Bdd R (t + u) (J.mul f s) := by
  obtain ⟨𝕜, k⟩ := m.isFn
  refine In.bdd (𝕜 := 𝕜) (((b.lies_app fun _ => m.isOper).apply ()).mono ?_)
  filter_upwards [k, l] with i k l
  rintro _ ⟨_, ⟨g, h, rfl⟩, rfl⟩
  rw [add_comm, size_add]; exact mul_mem_Sec ⟨k, l⟩ ⟨h.1.mono bot_le, h.2⟩

namespace IsScalar

variable {L : Cuts K P H} {Z : α → Set H} {f : α → σ → P → Cl} {Z' : β → Set H} {f' : β → σ → P → Cl} {s : L.Fun}

theorem comp (h : IsScalar Z f) {e : β → α} (i : e.Injective) : IsScalar (fun b => Z (e b)) fun b => f (e b) :=
  ⟨fun _ => h.measurable _, fun _ => h.isMult _, h.coef.imp fun _ h _ => h _, fun R t c => i.tendsto_cofinite.eventually (h.small R t c)⟩

theorem comap {P' H' : Type} [Leaf P'] [TopologicalSpace H'] [MeasureSpace H'] (h : IsScalar Z f) {p : H' → H} (c : Continuous p)
    (m : Measurable p) {q : P' → P} (k : IsFn ⊥ q) : IsScalar (fun a => p ⁻¹' Z a) fun a i z => f a i (q z) where
  measurable a := m (h.measurable a)
  isMult a := (h.isMult a).comp k
  coef := h.coef.imp fun _ h a => (h a).mono fun _ h => h.comp (k.mono bot_le)
  small R t b :=
    let ⟨R', r⟩ := k.exists_mapsTo R
    (h.small R' t (b.image c)).mono fun _ h ⟨g, x, y⟩ => (h ⟨_, x, g, y, rfl⟩).mono fun _ h _ n => h _ (r n)

variable [OpensMeasurableSpace H]

variable (L) in
theorem eventually_bdd (h : IsScalar Z f) (R u) :
    ∀ᶠ a in cofinite, ∀ (s : L.Fun) t, L.Bdd (R + 1) t s → L.Bdd R (t + u) (L.only (Z a) (L.mul (f a) s)) := by
  filter_upwards [h.small R u L.bounded] with a k s t b
  by_cases n : (Z a ∩ closure L.window).Nonempty
  · simpa [← only_apply] using (b.mul_of_le (h.isMult a) (k n)).mul_left (u := 0) (L.off_cut (Z a)) (by simpa using L.norm_cut _)
  · rw [only_congr (h.measurable a) .empty fun g m => iff_of_false (fun x => n ⟨g, x, subset_closure m⟩) id, only_empty]; exact .zero

theorem hasSum (h : IsScalar Z f) (s : L.Fun) : HasSum (fun a => L.only (Z a) (L.mul (f a) s)) (L.scalar Z f s) := by
  have k (s : L.Fun) : Summable fun a => L.only (Z a) (L.mul (f a) s) := Jets.summable_iff.2 fun R u =>
    let ⟨t, b⟩ := s.exists_bdd (R + 1)
    (h.eventually_bdd L R (u - t)).mono fun a h => by simpa using h s t b
  exact Classical.epsilon_spec (p := fun Φ : L.End => ∀ s, HasSum (fun a => L.only (Z a) (L.mul (f a) s)) (Φ s))
    ⟨⟨⟨fun s => ∑' a, L.only (Z a) (L.mul (f a) s), fun s t => by simpa using (k s).tsum_add (k t)⟩,
      fun c s => by simpa using (k s).tsum_const_smul c⟩, fun s => (k s).hasSum⟩ s

theorem hasSum_apply (h : IsScalar Z f) (s : L.Fun) (z) : HasSum (fun a => L.only (Z a) (L.mul (f a) s) z) (L.scalar Z f s z) :=
  (h.hasSum s).map (AddMonoidHom.mk' (fun s : L.Fun => s z) fun _ _ => rfl) (Jets.continuous_eval z)

theorem continuous (h : IsScalar Z f) : Continuous (L.scalar Z f) := by
  refine continuous_of_tendsto_nhds_zero _ (Jets.tendsto_zero.2 fun R t => ?_)
  have k (a) := Jets.tendsto_zero.1 (((continuous_only (L := L) (Z a)).comp (Jets.continuous_mul (h.isMult a))).tendsto' 0 0 (by simp)) R t
  filter_upwards [L.ball_mem_nhds (R + 1) t, (eventually_cofinite.1 (h.eventually_bdd L R 0)).eventually_all.2 fun a _ => k a] with s b k
  refine (Jets.Bdd.isClosed.preimage Jets.continuous_coe).mem_of_tendsto (h.hasSum s) (.of_forall fun F => (L.ball R t).sum_mem fun a _ => ?_)
  exact by_contra fun n => n (k a fun h => n (by simpa using h s t b))

theorem commute_of (h : IsScalar Z f) {Φ : L.End} (c : Continuous Φ) (k : ∀ a, Commute (L.only (Z a) * L.mul (f a)) Φ) :
    Commute (L.scalar Z f) Φ :=
  LinearMap.ext fun s => (h.hasSum (Φ s)).unique (((h.hasSum s).map Φ c).congr_fun fun a => congr($((k a).eq) s))

theorem commute_only (h : IsScalar Z f) {Y} (m : MeasurableSet Y) : Commute (L.scalar Z f) (L.only Y) :=
  h.commute_of (continuous_only _) fun a =>
    .mul_left (by rw [commute_iff_eq, ← only_inter (h.measurable a) m, ← only_inter m (h.measurable a), Set.inter_comm])
      (commute_only_app _ (h.isMult a).isOper).symm

theorem commute_mul (h : IsScalar Z f) {θ} (m : IsMult θ) : Commute (L.scalar Z f) (L.mul θ) :=
  h.commute_of (Jets.continuous_mul m) fun a => .mul_left (commute_only_app _ m.isOper) (Jets.commute_mul (h.isMult a) m)

theorem commute (h : IsScalar Z f) (k : IsScalar Z' f') : Commute (L.scalar Z f) (L.scalar Z' f') :=
  h.commute_of k.continuous fun a => ((k.commute_only (h.measurable a)).mul_right (k.commute_mul (h.isMult a))).symm

theorem only_univ (h : IsScalar Z f) (s : L.Fun) : L.only .univ (L.scalar Z f s) = L.scalar Z f s :=
  ((h.hasSum s).map _ (continuous_only _)).unique ((h.hasSum s).congr_fun fun a => by simp [only_only .univ (h.measurable a)])

theorem le_tail (h : IsScalar Z f) (F : Finset α) (w : IsWeight ρ) (w' : IsWeight ρ')
    (l : ∀ a ∉ F, ∀ R, ∀ᶠ i in σ.𝒰, ∀ g ∈ Z a ∩ L.window, ∀ z ∈ region P R, ‖f a i z‖₊ * ρ i g z ≤ ρ' i g z) (b : L.Le s ρ) :
    L.Le (L.scalar Z f s - ∑ a ∈ F, L.only (Z a) (L.mul (f a) s)) ρ' := by
  obtain ⟨⟨𝕜, b⟩, 𝕜', k⟩ := And.intro b.out h.coef
  rw [← (h.hasSum s).tsum_eq, ← (h.hasSum s).summable.sum_add_tsum_subtype_compl F, add_sub_cancel_left]
  exact Cuts.le_tsum (𝕜 := 𝕜 ⊔ 𝕜') (fun a => by simp [only_only .univ (h.measurable a)]) fun a =>
    ((b.enlarge le_sup_left).mul w (h.isMult a) ((k a).mono fun _ k => k.mono le_sup_right)).only (h.measurable a) (l a a.2)

theorem le (h : IsScalar Z f) (w : IsWeight ρ) (w' : IsWeight ρ')
    (l : ∀ a R, ∀ᶠ i in σ.𝒰, ∀ g ∈ Z a ∩ L.window, ∀ z ∈ region P R, ‖f a i z‖₊ * ρ i g z ≤ ρ' i g z) (b : L.Le s ρ) :
    L.Le (L.scalar Z f s) ρ' := by simpa using h.le_tail ∅ w w' (fun a _ => l a) b

end IsScalar

variable [Group Γ] [MulAction Γ P] [MulAction Γ H] [IsFoliation P Γ H] {j j' j'' : Cocycle σ P Γ}

namespace Cocycle

theorem permutes_orbit (j : Cocycle σ P Γ) (Z : Set H) (θ) : j.Permutes (fun γ : Γ => γ • Z) (j.orbit θ) := fun γ =>
  ⟨.mulLeft γ, fun δ => ⟨mul_smul .., .of_forall fun i z => by simp [orbit, j.mul, mul_assoc, mul_smul]⟩⟩

theorem Decays.isScalar {θ : σ → P → Cl} (h : j.Decays fun i (_ : H) z => ‖θ i z‖₊) (k : IsMult θ) {Z : Set H} (m : MeasurableSet Z)
    (b : IsCompact (closure Z)) : IsScalar (fun γ : Γ => γ • Z) (j.orbit θ) := by
  lamination_instances P Γ H
  exact ⟨m.const_smul, k.orbit j,
    k.isFn.imp fun _ h γ => h.mono fun i h => ((j.isFn γ i).mono bot_le).mul (h.comp ((LeafAction.isFn γ⁻¹).mono bot_le)),
    fun R t c => (h.small R t (c.union b)).mono fun γ h ⟨g, x, y⟩ => h.mono fun i h =>
      by simpa [translate, orbit] using h g (.inl y) (.inr (subset_closure (Set.mem_smul_set_iff_inv_smul_mem.1 x)))⟩

end Cocycle

namespace Label

variable {L : Label K P Γ H} {s φ : L.Fun} {Z : Set H} {f : σ → P → Cl}

theorem act_scalar {Z : α → Set H} {f} (h : IsScalar Z f) (p : j'.Permutes Z f) {γ : Γ}
    (e : ∀ᶠ i in σ.𝒰, ∀ z, j'' γ i z = j' γ i z * j γ i z) (s : L.Fun) : L.act j'' γ (L.scalar Z f s) = L.scalar Z f (L.act j γ s) := by
  lamination_instances P Γ H
  obtain ⟨π, p⟩ := p γ
  refine ((h.hasSum s).map _ (continuous_act γ)).unique ((π.hasSum_iff.2 (h.hasSum _)).congr_fun fun a => ?_)
  simp only [Function.comp_apply, act_only γ (h.measurable a), act_mul e (h.isMult a), (p a).1,
    Jets.mul_congr (g := j'.orbit (f a) γ) (h.isMult (π a)) ((p a).2.mono fun _ => funext)]

theorem scalar_mem {Z : α → Set H} {f} (h : IsScalar Z f) (p : j'.Permutes Z f)
    (e : ∀ γ : Γ, ∀ᶠ i in σ.𝒰, ∀ z, j'' γ i z = j' γ i z * j γ i z) (m : s ∈ L.sections j) : L.scalar Z f s ∈ L.sections j'' := by
  lamination_instances P Γ H
  refine mem_sections.2 ⟨h.only_univ s, fun γ => ?_⟩
  rw [act_scalar h p (e γ), (mem_sections.1 m).2]
  exact congr($((h.commute_only (L.measurable_smul_window γ)).eq) s)

theorem scalar_series {Z : α → Set H} {f} (h : IsScalar Z f) (p : j'.Permutes Z f)
    (e : ∀ γ : Γ, ∀ᶠ i in σ.𝒰, ∀ z, j'' γ i z = j' γ i z * j γ i z) (d : L.Decays j φ) :
    L.scalar Z f (L.series j φ) = L.series j'' (L.scalar Z f φ) := by
  lamination_instances P Γ H
  simp only [series, Summable.map_tsum d _ h.continuous, act_scalar h p (e _)]

theorem scalar_orbit (h : IsScalar (fun γ : Γ => γ • Z) (j'.orbit f)) (l : Z ⊆ L.window)
    (e : ∀ γ : Γ, ∀ᶠ i in σ.𝒰, ∀ z, j'' γ i z = j' γ i z * j γ i z) (m : s ∈ L.sections j) :
    L.scalar (fun γ : Γ => γ • Z) (j'.orbit f) s = L.series j'' (L.only Z (L.mul f s)) := by
  lamination_instances P Γ H
  have a : MeasurableSet Z := by simpa using h.measurable 1
  have b : IsMult f := by convert h.isMult 1; ext; simp [Cocycle.orbit, j'.one]
  refine (h.hasSum s).tsum_eq.symm.trans (tsum_congr fun γ => ?_)
  rw [only_mul _ b, act_mul (e γ) b, act_only_of_mem m γ a l, only_mul _ (h.isMult γ)]

end Label

end SteinbergRankThree.Lam
