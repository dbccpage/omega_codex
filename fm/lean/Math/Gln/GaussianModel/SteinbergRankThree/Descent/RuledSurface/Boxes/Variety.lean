import Gln.GaussianModel.RankTwo.BaseChange.GroundField

noncomputable section
namespace SteinbergRankThree.Descent
open GaussianFoundations GaussianFoundations.Galois Maass Filter Topology
variable {Ω Ω' : Lin} [Tensor Ω] [Tensor Ω'] {k F : SubField Ω} {k' : SubField Ω'}

structure IsBoxFamilyOfDegree (h : Fin 2 → Height k F) (a : Fin 2 → ℝ) (l : Filter ((Fin 2 → Sys Ω) × ℝ)) : Prop where
  neBot : l.NeBot
  isBox {ε} : 0 < ε → ∀ᶠ q in l, Height.IsBox h q.1 a ε ε ∧ 0 < q.2
  hull {Λ} : 0 ≤ Λ → Tendsto (fun q => (∏ i, q.1 i).hull k (Λ * q.2) / q.2) l (𝓝 (min (∏ i, a i) Λ))
  absorbs {X : Sys Ω} {Λ ε} : X.Over k F → 0 ≤ Λ → 0 < ε → ∃ V t, (∀ i, 0 < t i) ∧ Height.IsBox h V t ε ε ∧
    ∀ᶠ q in l, ((∏ i, q.1 i) * (X * ∏ i, V i)).hull k (Λ * (∏ i, t i) * q.2) / q.2 ≤ (1 + ε) * ∏ i, t i

variable [Complete Ω] (σ : PartialFieldEmb F Ω') (onto : ∀ {ι : Type} [Finite ι] (K' : Ω'.Sub ι), k' K' ↔ ∃ K, k K ∧ σ K = K')

def pushHeight (h : Height k F) : Height k' σ.range where
  L := h.L
  emb := h.emb.comp σ.symm fun _ _ _ => σ.symm_mem
  le _ _ _ c := let ⟨K, c, e⟩ := (onto _).1 c; ⟨K, h.le c, e⟩
  neutral n := by
    obtain ⟨K, c, rfl⟩ := (onto _).1 n
    exact h.neutral ((congrArg k.Mem (σ.symm_apply_apply (h.le c))).mpr c)

theorem pushHeight_emb (h : Height k F) {ι : Type} [Finite ι] {X : Ω.Sub ι} (x : F X) : (pushHeight σ onto h).emb (σ X) = h.emb X :=
  congrArg _ (σ.symm_apply_apply x)

theorem isBox_push {h : Fin 2 → Height k F} {V a t η} (b : Height.IsBox h V a t η) :
    Height.IsBox (fun i => pushHeight σ onto (h i)) (fun i => (V i).map σ.toPPoint) a t η := by
  have even {h : Height k F} {X : Sys Ω} {D} (o : X.Over k F) (e : h.Even X D t η) : (pushHeight σ onto h).Even (X.map σ.toPPoint) D t η := by
    refine ((pushHeight σ onto h).even_sys ((onto _).2 ⟨_, o.1, rfl⟩) ⟨_, o.2, rfl⟩).2 ?_
    exact (congrArg₂ (IsEven · · D t η) (pushHeight_emb σ onto h (h.le o.1)) (pushHeight_emb σ onto h o.2)).mpr e
  exact ⟨fun i => (b.over i).map σ (h 0).le (fun K c => (onto _).2 ⟨K, c, rfl⟩) fun _ => σ.range_self, fun i => even (b.over i) (b.same i),
    fun n => even (b.over _) (b.other n)⟩

include onto in
theorem exists_variety (packings : k'.HasPackings) (swaps : k'.Swaps σ.range) {h : Fin 2 → Height k F} {l : (Fin 2 → ℝ) → Filter _}
    (late : ∀ a, (∀ i, 0 < a i) → IsBoxFamilyOfDegree h a (l a)) : ∃ V : Maass.Variety Ω' (Fin 2), V.const = k' ∧ V.field = σ.range ∧
      (∀ (i) (X : Ω.Sub Unit), F X → Bdl ((h i).emb X) → Bdl ((V.height i).emb (σ X)) ∧ ht ((V.height i).emb (σ X)) = ht ((h i).emb X)) ∧
      (∀ (i u v) (X : Ω.Sub Unit), F X → skewHt u v ((V.height i).emb (σ X)) = skewHt u v ((h i).emb X)) ∧
      (∀ {W a t η}, Height.IsBox h W a t η → Height.IsBox V.height (fun i => (W i).map σ.toPPoint) a t η) ∧
        ∀ a, (∀ i, 0 < a i) → ∃ 𝒰 : Ultrafilter ((Fin 2 → Sys Ω) × ℝ), 𝒰 ≤ l a ∧ ∀ X : Sys Ω, X.Over k F → ∀ Λ ≥ 0,
          Tendsto (fun q : (Fin 2 → Sys Ω) × ℝ => ((∏ i, q.1 i) * X).hull k (Λ * q.2) / q.2) 𝒰 (𝓝 (V.hull (X.map σ.toPPoint) a Λ)) := by
  choose! 𝒰 le using fun a p => haveI := (late a p).neBot; exists_ultrafilter_le (l a)
  have kF := (h 0).le
  have up {X : Sys Ω} (x : X.Over k F) : (X.map σ.toPPoint).Over k' σ.range := x.map σ kF (fun K c => (onto _).2 ⟨K, c, rfl⟩) fun _ => σ.range_self
  have good {a} (p : ∀ i, 0 < a i) : ∀ᶠ q : (Fin 2 → Sys Ω) × ℝ in 𝒰 a, (∏ i, q.1 i).Over k F ∧ 0 < q.2 :=
    le a p (((late a p).isBox one_pos).mono fun q b => ⟨.prod fun i _ => b.1.over i, b.2⟩)
  have (X : Sys Ω') (a) (Λ : ℝ) (x : X.Over k' σ.range) (p : ∀ i, 0 < a i) (n : 0 ≤ Λ) :
      ∃ c, Tendsto (fun q : (Fin 2 → Sys Ω) × ℝ => ((∏ i, q.1 i).map σ.toPPoint * X).hull k' (Λ * q.2) / q.2) (𝒰 a) (𝓝 c) := by
    refine ((isCompact_Icc (a := 0) (b := Λ)).ultrafilter_le_nhds' ((𝒰 a).map _) ((good p).mono fun q ⟨o, z⟩ => ?_)).imp fun _ => And.right
    exact ⟨div_nonneg (Sys.hull_nonneg (by positivity)) z.le, (div_le_iff₀ z).2 (((up o).mul x).hull_le (by positivity))⟩
  choose! H lim using this
  have old {X : Sys Ω} {a Λ} (x : X.Over k F) (p : ∀ i, 0 < a i) (n : 0 ≤ Λ) :
      Tendsto (fun q : (Fin 2 → Sys Ω) × ℝ => ((∏ i, q.1 i) * X).hull k (Λ * q.2) / q.2) (𝒰 a) (𝓝 (H (X.map σ.toPPoint) a Λ)) :=
    (lim _ a Λ (up x) p n).congr' (by filter_upwards [good p] with q o; rw [← Sys.map_mul _ kF o.1 x, Sys.hull_map σ kF onto (o.1.mul x)])
  refine ⟨⟨k', σ.range, (pushHeight σ onto (h 0)).le, packings, swaps, fun i => pushHeight σ onto (h i), H, fun {a Λ} p n => ?_, fun {a ε} s p e => ?_,
    fun {X a Λ ε} x p n e => ?_⟩, rfl, rfl, fun i X x b => ?_, fun i _ _ _ x => congrArg _ (pushHeight_emb σ onto (h i) x), isBox_push σ onto,
    fun a p => ⟨_, le a p, fun _ x _ => old x p⟩⟩
  · exact tendsto_nhds_unique (by simpa only [mul_one, Sys.map_one] using old .one p n) (((late a p).hull n).mono_left (le a p))
  · obtain ⟨q, ⟨b, z⟩, c⟩ := ((((late a p).isBox e).filter_mono (le a p)).and (s.eventually_all.2 fun x _ => eventually_all.2 fun o =>
      eventually_all.2 fun n => (lim x.1 a x.2 o p n).eventually (Metric.closedBall_mem_nhds _ e))).exists
    rw [Sys.map_prod _ kF fun i _ => b.over i] at c
    exact ⟨_, _, isBox_push σ onto b, z, c⟩
  · obtain ⟨X, y, rfl⟩ : ∃ Y : Sys Ω, Y.Over k F ∧ Y.map σ.toPPoint = X := by
      obtain ⟨N, A, rfl⟩ := X.exists_rep
      obtain ⟨c', ⟨A, a, rfl⟩, z⟩ := Sys.over_sys.1 x
      obtain ⟨N, c, rfl⟩ := (onto _).1 c'
      exact ⟨sys N A, Sys.over_sys.2 ⟨c, a, σ.exc_apply_apply (kF c) a ▸ z⟩, Sys.map_sys _ (kF c) a⟩
    obtain ⟨V, t, z, b, c⟩ := (late a p).absorbs y n e
    have o : (∏ i, V i).Over k F := .prod fun i _ => b.over i
    refine ⟨_, t, z, isBox_push σ onto b, ?_⟩
    rw [← Sys.map_prod _ kF fun i _ => b.over i, ← Sys.map_mul _ kF y o]
    exact le_of_tendsto (old (y.mul o) p (mul_nonneg n (Finset.prod_nonneg fun i _ => (z i).le))) (le a p c)
  · have e := pushHeight_emb σ onto (h i) x
    exact ⟨(congrArg Bdl.Mem e).mpr b, congrArg ht e⟩

end SteinbergRankThree.Descent
