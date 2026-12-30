import Gln.GaussianModel.Foundations.Integers.Main

noncomputable section
namespace GaussianFoundations.Motives.Fields
open Filter Topology Places Integers Galois Set
variable {L : Lin} [World L] {Z Z' : Flow} {J : Type} {B : J → Z → L.Sub Unit}

theorem tendsto_one (c : ∀ j, Continuous (B j)) (sep : ∀ g, Z.pos g = 0 → (∀ j, B j g = B j 1) → g = 1) {α : Type} {l : Filter α} {g : α → Z}
    (pos : Tendsto (Z.pos <| g ·) l (𝓝 0)) (h : ∀ j, Tendsto (B j <| g ·) l (𝓝 (B j 1))) : Tendsto g l (𝓝 1) :=
  (Z.isCompact_preimage_pos (isCompact_closedBall 0 1)).tendsto_nhds_of_unique_mapClusterPt (pos (Metric.closedBall_mem_nhds _ one_pos)) fun z _ m =>
    sep z (eq_of_nhds_neBot (ClusterPt.mono (m.continuousAt_comp Z.continuous_pos.continuousAt) pos))
      fun j => eq_of_nhds_neBot (ClusterPt.mono (m.continuousAt_comp (c j).continuousAt) (h j))

variable [Sheaves L] [Places L] [HasCopies L] {Θ : Integers.Theta L} {θ : Classes Θ.primes Z} (full : θ.Full) {ι : Type} [Finite ι]

omit [Sheaves L] [Places L] [HasCopies L] in
variable (Θ) in
theorem not_neutral (A : Z → L.Sub ι) : ∃ z, ¬Neutral ((Θ.A (Z.pos z)).prod (A z)) :=
  ⟨1, fun n => (Θ.code.ht_pos (Flow.line.real (Z.pos 1))).ne' ((prod_mem_iff (F := constants L)).1 n).1.2⟩

include full

theorem exists_translate (N : Cover Θ Z') (u) {A : Z → L.Sub ι} (a : θ.IsCode A) (m : ∀ z, N.field (A z)) :
    ∃ w, Z.pos w = Z'.pos u ∧ ∀ z, N.act u (A z) = A (z * w) := by
  obtain ⟨Ω, cl⟩ := (theorem2 Θ).embeds
  obtain ⟨Y, i, M, e, -, pos, act, fixed⟩ := (θ.isCode_theta.sum a).exists_above (not_neutral Θ A) cl
  have le : M.field ≤ N.field := e ▸ fieldOf_le.2 ⟨N.act.constants_le, fun z => prod_mem_iff.2 ⟨N.le (Θ.mem _), m z⟩⟩
  have k z := prod_mem_iff.1 (e.ge (fieldOf_self _ z))
  obtain ⟨g, h⟩ := M.act.action.conjugate (M.act (Y.real (Z'.pos u))).toSitedFieldEmbedding.toPoint ((N.act u).restrict le).toSitedFieldEmbedding.toPoint fun _ _ X f =>
    N.apply_eq M (Y.pos_real _).symm ((fixed full).le (M.act.fixed_action.le f))
  refine ⟨i (g * Y.real (Z'.pos u)), by rw [pos]; simpa using Y.mem_ker.1 g.2, fun z => ?_⟩
  have := act (g * Y.real (Z'.pos u)) z
  rw [PHom.map_prod _ (k z).1 (k z).2, prod_eq_prod] at this
  rw [← this.2]
  simpa [Acts.incl_action, k] using h (M.field.toLin (A z))

theorem exists_translate_all (N : Cover Θ Z') (u) (b : ∀ j, θ.IsCode (B j)) (m : ∀ j z, N.field (B j z)) :
    ∃ w, Z.pos w = Z'.pos u ∧ ∀ j z, N.act u (B j z) = B j (z * w) := by
  classical
  have key (s : Finset J) : ∀ {ι : Type} [Finite ι] {A : Z → L.Sub ι}, θ.IsCode A → (∀ z, N.field (A z)) →
      ∃ w, Z.pos w = Z'.pos u ∧ (∀ z, N.act u (A z) = A (z * w)) ∧ ∀ j ∈ s, ∀ z, N.act u (B j z) = B j (z * w) := by
    induction s using Finset.induction with
    | empty => intro _ _ _ a k; simpa using exists_translate full N u a k
    | insert j s _ ih =>
      intro _ _ _ a k
      simpa [k, m, prod_eq_prod, forall_and, and_assoc] using ih (a.sum (b j)) fun z => prod_mem_iff.2 ⟨k z, m j z⟩
  have c j := (b j).uniformContinuous.continuous
  simpa [Set.Nonempty] using (Z.isCompact_preimage_pos (isCompact_singleton (x := Z'.pos u))).inter_iInter_nonempty
    (fun j => ⋂ z, {w | N.act u (B j z) = B j (z * w)}) (fun j => isClosed_iInter fun z => isClosed_eq continuous_const (by fun_prop))
    fun s => (key s θ.isCode_theta fun _ => N.le (Θ.mem _)).imp fun w h => ⟨h.1, by simpa using h.2.2⟩

theorem exists_hom [Countable J] (b : ∀ j, θ.IsCode (B j)) (sep : ∀ g, Z.pos g = 0 → (∀ j, B j g = B j 1) → g = 1)
    (sharp : ∀ j, Tendsto (fun x : PrimePlace L => dist (val x.2 (B j 1)) (val x.2 (B j (θ.cls x)⁻¹))) (likely Θ.primes) (𝓝 0)) :
    ∃ (Z' : Flow) (N : Cover Θ Z') (f : Z' →ₜ* Z), (∀ u, Z.pos (f u) = Z'.pos u) ∧
      ∀ V ∈ 𝓝 1, ∀ᶠ x in likely Θ.primes, ∀ u ∈ N.act.periods x.2, Z'.pos u = Real.log x.1 → (θ.cls x)⁻¹ * f u ∈ V := by
  have c j := (b j).uniformContinuous.continuous
  obtain ⟨Ω, cl⟩ := (theorem2 Θ).embeds
  obtain ⟨e, dense⟩ := TopologicalSpace.exists_dense_seq Z
  obtain ⟨G, _, _, _, _, _, ⟨E⟩⟩ := cl.1
  obtain ⟨Z', N, -, m⟩ := exists_cover_mem Θ.cover.toAbove E (X := fun a : J × ℕ => B a.1 (e a.2)) fun a => by
    obtain ⟨_, _, _, -, le, -⟩ := (θ.isCode_theta.sum (b a.1)).exists_above (not_neutral Θ _) cl
    exact (prod_mem_iff.1 (le (fieldOf_self _ _))).2
  replace m j z : N.field (B j z) := dense.induction_on (p := fun z => N.field (B j z)) z ((N.field.closed _).preimage (c j)) fun n => m (j, n)
  choose f pos act using fun u => exists_translate_all full N u b m
  let F : Z' →* Z := .mk' f fun u v => inv_mul_eq_one.1 <| sep _ (by simp [pos]) fun j => by
    rw [← mul_assoc, ← act, ← act, N.act.apply_apply _ _ (m ..), act, inv_mul_cancel]
  refine ⟨Z', N, ⟨F, continuous_of_continuousAt_one F ?_⟩, pos, fun V v => ?_⟩
  · rw [ContinuousAt, F.map_one]
    exact tendsto_one (g := f) c sep (by simpa [pos] using Z'.continuous_pos.tendsto 1) fun j => by simpa [act] using N.act.tendsto_one (m j 1)
  let P : Set (PrimePlace L × Z') := {y | y.2 ∈ N.act.periods y.1.2 ∧ Z'.pos y.2 = Real.log y.1.1}
  suffices Tendsto (fun y : P => (θ.cls y.1.1)⁻¹ * f y.1.2) (comap (·.1.1) (likely Θ.primes)) (𝓝 1) from
    (eventually_comap.1 (this.eventually_mem v)).mono fun x h u a b => h ⟨(x, u), a, b⟩ rfl
  have zero (y : P) : Z.pos ((θ.cls y.1.1)⁻¹ * f y.1.2) = 0 := by simp [pos, θ.pos_cls, y.2.2]
  refine tendsto_one c sep (by simpa only [zero] using tendsto_const_nhds) fun j => Metric.tendsto_nhds.2 fun ε p => ?_
  filter_upwards [(eventually_forall_dist Z.isCompact_ker (c j) (fun z => N.unramified (m j z) (m j 1)) (half_pos p)).comap _,
    ((sharp j).eventually_lt_const (half_pos p)).comap _] with y h k
  have := h _ (zero y)
  nth_rw 2 [← act] at this
  rw [y.2.1 _ _ (m ..)] at this; rw [dist_comm] at k; linarith

end GaussianFoundations.Motives.Fields
