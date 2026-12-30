import Gln.GaussianModel.SteinbergRankThree.Surface.Ultraproduct
import Gln.GaussianModel.SteinbergRankThree.Generation.Defs

namespace SteinbergRankThree.Surface.Var
open GaussianFoundations GaussianFoundations.Galois Lin.Sub Maass Divisor Filter Topology SteinbergRankThree.Frame CoordinateGeneration

variable {Ω : Lin} [Tensor Ω] [Complete Ω] {G : HaarGroup} {P I ι : Type} [MulAction G P] [Finite ι] {S : Surface Ω G P}
  (v : S.Var) (𝒰 : Ultrafilter I) (t : I → ℝ)

structure Limit where
  surface : Surface (FieldUltrapower 𝒰 Ω) G (I → P)
  var : surface.Var
  pos (i) : 0 < t i
  bound : surface.bound = S.bound
  nhd : surface.nhd = S.nhd
  const : var.const = v.const.upow 𝒰
  pt : var.pt = fun _ => v.pt
  frames {U} : U ∈ var.frames ↔ ∃ T, (∀ i, T i ∈ v.frames) ∧ IsLim t T U

variable [Countable I] {t}

theorem nonempty_limit [IsRich Ω] (b : S.Boxed) (top : ∀ w > 0, ∃ T ∈ v.frames, T.width = w ∧ T.space = ⊤) (p : ∀ i, 0 < t i) :
    Nonempty (v.Limit 𝒰 t) := by
  obtain ⟨S', bound, nhd, fr⟩ := exists_limit 𝒰 b.full S.isFull_full p
  have fits {T : I → Frame Ω G P} {U ψ} (m : ∀ i, T i ∈ v.frames) (h : IsLim t T U) (f : S'.Fits U ψ) (i) : S.Fits (T i) (t i • ψ) :=
    h.fits (v.subset (m i)) (nhd ▸ f.small) (bound ▸ f.wide)
  refine ⟨S', ⟨⟨v.const.upow 𝒰, {U | ∃ T, (∀ i, T i ∈ v.frames) ∧ IsLim t T U}, v.rich.upow 𝒰,
    fun U ⟨T, m, h⟩ => fr ▸ ⟨T, fun i => S.subset_full (v.subset (m i)), h⟩, fun q => ?_,
    fun ⟨_, m, h⟩ g => ⟨_, fun i => v.translate_mem (m i) g, h.translate g⟩, fun ⟨_, m, h⟩ g => ⟨_, fun i => v.move_mem (m i) g, h.move g⟩,
    fun ⟨_, m, h⟩ => ⟨_, inferInstance, fun i => v.const_space (m i), h.space.symm⟩, fun ⟨_, m, h⟩ ⟨_, m', h'⟩ d f f' => ?_⟩,
    fun _ => v.pt, Ground.generic_iff.2 ?_⟩, p, bound, nhd, rfl, rfl, .rfl⟩
  · choose T m e s using fun i => top _ (mul_pos (p i) q)
    obtain ⟨U, h, e, -⟩ := exists_isLim 𝒰 q e (Set.countable_iUnion fun i => (T i).countable) (Set.subset_iUnion _) one_pos (by simp [s])
    exact ⟨U, ⟨T, m, h⟩, e⟩
  · exact ⟨_, inferInstance, fun i => v.const_D (m i) (m' i) (h.disjoint h' d i) (fits m h f i) (fits m' h' f' i),
      (b.D_eq h h' d (fits m h f) (fits m' h' f')).symm⟩
  · rintro n U ψ _ k ⟨X, _, c, rfl⟩ y
    choose T m h using fun a => (k a).1
    have e (y) : block U ψ y = ulim 𝒰 fun i => block (T · i) (t i • ψ ·) (y i) := by simp [block, (h _).K]
    rw [e, e]
    exact le_of_tendsto_of_tendsto' (tendsto_exc_ultralimit ..) (tendsto_exc_ultralimit ..) fun i =>
      v.generic.excess_block_le (m · i) (fun a => fits (m a) (h a) (k a).2 i) (c i) _

namespace Limit
variable {v 𝒰} (Λ : v.Limit 𝒰 t) {A : I → Ω.Sub ι}

theorem const_ulim_of_forall_const (a : ∀ i, v.const (A i)) : Λ.var.const (ulim 𝒰 A) := Λ.const ▸ ⟨A, inferInstance, a, rfl⟩

theorem act_ultralimit (a : ∀ i, v.field (A i)) (f : Λ.var.field (ulim 𝒰 A)) (g) : Λ.var.act g (ulim 𝒰 A) = ulim 𝒰 fun i => v.act g (A i) := by
  have k {ι : Type} [Finite ι] {A : I → Ω.Sub ι} (a : ∀ i, v.field (A i)) {X} (e : X = ulim 𝒰 A) :
      (Λ.var.act g).equalizer ((v.act g).upow 𝒰) X ↔ Λ.var.field X ∧ Λ.var.act g X = ulim 𝒰 fun i => v.act g (A i) := by
    simp [e, a, SubField.uprod_ultralimit (.of_forall a)]
  refine ((k a rfl).1 (Λ.var.field_le.2 ⟨fun _ _ X c => ?_, fun U u ψ => ?_⟩ f)).2
  · obtain ⟨X, _, x, rfl⟩ := Λ.const.le c
    exact (k (fun i => v.const_le (x i)) rfl).2 ⟨Λ.var.const_le c, by simp only [Λ.var.act_const g c, v.act_const g (x _)]⟩
  · obtain ⟨T, m, h⟩ := Λ.frames.1 u
    refine (k (fun i => v.field_K (m i) (t i • ψ)) (by rw [h.K, Λ.pt])).2 ⟨Λ.var.field_K u ψ, ?_⟩
    rw [Λ.var.act_K g u, h.K, Λ.pt]; simp [v.act_K g (m _)]

theorem hasTests_rescaled_limit {H : Set G} (h : HasTests v.frames H v.pt) : HasTests Λ.var.frames H Λ.var.pt := fun W => by
  obtain ⟨n, τ, E, large, e, h⟩ := h W
  refine ⟨n, τ, E, large, e, fun j => (h j).imp fun w k s p U₀ U U' c l => ?_⟩
  obtain ⟨T₀, m₀, h₀⟩ := Λ.frames.1 c.mem_root
  choose T m h using fun a => Λ.frames.1 (c.mem a).1
  choose T' m' h' using fun a => Λ.frames.1 (c.mem a).2
  have sub (i) : ∀ a, (Sum.elim (T · i) (T' · i) a).sites ⊆ (Sum.elim U U' a).sites := Sum.rec (fun a => (h a).sites i) fun a => (h' a).sites i
  have := ultralimit_mono₄ (𝒰 := 𝒰) <| .of_forall fun i => k (t i * s) (mul_pos (Λ.pos i) p) (T₀ i) (T · i) (T' · i)
    ⟨m₀ i, fun a => ⟨m a i, m' a i⟩, fun a => by simp [(h a).width, (h' a).width, c.width, mul_assoc],
      fun a => ⟨h₀.disjoint (h a) (c.root a).1 i, h₀.disjoint (h' a) (c.root a).2 i⟩, fun a b d => (c.pairwise d).mono (sub i a) (sub i b)⟩
    (by rw [h₀.width, mul_assoc]; exact mul_le_mul_of_nonneg_left l (Λ.pos i).le)
  simp only [ultralimit_pow, ultralimit_inf, ultralimit_sup, ultralimit_finsetInf, ultralimit_finsetSup, ultralimit_map₂, ultralimit_comap, ultralimit_inter] at this
  simp only [Kills, h₀.space, (h _).space, (h' _).space, h₀.K, (h _).K, Λ.pt, scale_about, scale_scale (Λ.pos _).le, mul_left_comm (t _) _ s]
  refine this.trans (sup_le_sup_left (Finset.inf_mono_fun fun u _ => ?_) _)
  gcongr with a
  simpa only [scale_about, scale_scale (Λ.pos _).le] using h₀.le_D (h' a) ((s • (τ a).profile).about ((τ a).move (u a)))

end Limit
end SteinbergRankThree.Surface.Var
