import Gln.GaussianModel.SteinbergRankThree.Picard.Nets.Limit.Basic
import Gln.GaussianModel.SteinbergRankThree.Picard.Nets.Stars.Exactness.SubspaceComplexes
import Gln.GaussianModel.SteinbergRankThree.Picard.Modules.Defs
import Gln.GaussianModel.SteinbergRankThree.Surface.Extension.GenericPoints
import Gln.GaussianModel.SteinbergRankThree.Descent.BaseChange.GroundFieldComparison

noncomputable section

namespace SteinbergRankThree

open GaussianFoundations GaussianFoundations.Galois Maass RankTwoForms Filter Topology Finset

variable {Ω Ω' : Lin} [Tensor Ω] [Complete Ω] [Tensor Ω'] [Complete Ω'] {P P' : Type}

theorem Surface.Ground.Hom.image_K_le {G : HaarGroup} [MulAction G P] [MulAction G P'] [IsRich Ω] {S : Surface Ω G P} {S' : Surface Ω' G P'} {v : S'.Var}
    (φ : S.ground.Hom v.toGround) {ξ : SitedFieldEmbedding Ω Ω'} (eq : ∀ {ι : Type} [Finite ι] (X : Ω.Sub ι), φ.emb X = ξ X) {T T'} (m : T ∈ S.frames) (m' : T' ∈ S.frames)
    {f : Ω.Map Unit Unit} {ψ} (h : ∀ x, f.image (T.K x ψ) ≤ T'.K x ψ) :
    (ξ f.graph).relImage ((φ.frame T).K v.pt ψ) ≤ (φ.frame T').K v.pt ψ := by
  obtain ⟨N, _, _, _, Q, _, S₁, e, u, c, a, b⟩ := S.exists_var
  let i := (e.toHom S.ground).codRestrict u.toGround (PartialFieldEmb.range_le _ |>.2 fun _ _ X _ => c.ge (e.emb.range_self X)) (a.trans b).ge
  obtain ⟨k, emb, frame⟩ := i.exists_between φ e.bound_eq e.nhd_eq (a.trans b) ((e.emb.transfer ξ).restrict c.le)
    (fun m => by obtain ⟨X, -, rfl⟩ := c.le m; exact ((eq X).trans (e.emb.transfer_apply ξ).symm).subst (motive := (v.const ·)) (φ.const trivial))
    fun _ => (e.emb.transfer_apply ξ).trans (eq _).symm
  obtain ⟨j, const, ker⟩ := u.exists_hom v k
  have g := c.ge (e.emb.range_self f.graph); have n := i.mem m; have n' := i.mem m'
  have l : (e.emb f.graph).relImage ((i.frame T).K u.pt ψ) ≤ (i.frame T').K u.pt ψ := excess_eq_zero₂.1 <|
    tendsto_nhds_unique ((u.tendsto_excess₂ (u.values_relImage g (u.values_K n ψ)) (u.values_K n' ψ)).comp e.tendsto_generic) <| tendsto_const_nhds.congr fun x => by
      change _ = exc ((e.emb f.graph).relImage ((e.frame T).K _ ψ)) ((e.frame T').K _ ψ)
      rw [e.K_eq m, e.K_eq m', ← excess_eq_zero₂.2 (h x), ← e.emb.excess_hom_eq, Lin.Map.image]; simp
  have := j.mono (Class.relImage _ (u.const_le g) (u.field_K n ψ)) (u.field_K n' ψ) l
  rw [j.map_relImage (u.const_le g) (u.field_K n ψ), ker _ n, ker _ n', frame _ m, frame _ m', const g, emb, Scaling.one_app] at this
  convert this; exact (e.emb.transfer_apply ξ).symm

namespace Picard.RescaledFrameLimit

variable [Datum] {σ : Scale} {K : Lin} [Tensor K] [ValuedField K] [AdicField σ K] {𝒰 : Ultrafilter ℕ} [MulAction 𝔾 P] {S : Surface Ω 𝔾 P} {v : S.Var}
  {τ : RescaledFrameLimit K 𝒰 v}

theorem Lim.isLocal {T T' U U'} (h : τ.Lim T U) (h' : τ.Lim T' U') {f : ℕ → K.Map Unit Unit} (s : ∀ n, (f n).image (T n).space ≤ (T' n).space)
    (k : ∀ n x ψ, (f n).image ((T n).K x ψ) ≤ (T' n).K x ψ) : Modules.IsLocal v (τ.map f) U U' := by
  refine ⟨τ.const_map f, by simpa only [sub_image, h.space, h'.space] using τ.sub_mono s, fun ψ => ?_⟩
  obtain ⟨m, V, h, rfl⟩ := h; obtain ⟨m', V', h', rfl⟩ := h'
  have := τ.hom.image_K_le τ.hom_emb (τ.mem_of_isLim m h) (τ.mem_of_isLim m' h') (f := ultralimitMap 𝒰 f) (ψ := ψ) fun x => by
    rw [h.K, h'.K, ← ultralimit_image]; exact ultralimit_mono₄ (.of_forall fun _ => k ..)
  rwa [← ultralimit_graph, ← sub, sub_graph] at this

omit [Datum] in
theorem _root_.SteinbergRankThree.Picard.Modules.exact_zero_iff_le {L : Lin} [Ranked L] {h} {t : ℕ → Fin h → L.Map Unit Unit} {N Z} : Modules.Exact t N Z 0 ↔
    Stars.chains h N ⊓ (Stars.diff t).preimage (Stars.chains h Z) ≤ (Stars.diff t).image (Stars.chains h N) ⊔ Stars.chains h Z := by
  have e (x I) : (fun _ => Stars.diff t x I) = Modules.koszul t (fun I _ => x I) I := by ext; simp [Stars.diff_apply, Modules.koszul]
  simp only [SetLike.le_def, Lin.Sub.mem_inf, Lin.Sub.mem_sup, Lin.Map.mem_preimage, Lin.Map.mem_image, Stars.mem_chains, e]
  refine ⟨fun ⟨R, r, k⟩ x m => ?_, fun k => ⟨⊥, by simp, fun f a b => ?_⟩⟩
  · obtain ⟨g, y, o, k⟩ := k _ m.1 m.2
    obtain rfl : y = 0 := by simpa [rk_eq_zero.1 (r.antisymm (rk_nonneg _))] using o
    exact ⟨_, ⟨(g · ()), fun I => (k I).1, rfl⟩, _, fun I => by convert (k I).2; simpa using congrFun (e (g · ()) I) (), add_sub_cancel ..⟩
  · obtain ⟨_, ⟨g, m, rfl⟩, z, n, k⟩ := @k (f · ()) ⟨a, b⟩
    exact ⟨fun I _ => g I, 0, zero_mem _, fun I => ⟨m I, by convert n I; simp [← e, ← congrFun k I]⟩⟩

variable (τ) in
theorem exact {h} {t : ℕ → ℕ → Fin h → K.Map Unit Unit} {N Z : ℕ → ℕ → K.Sub Unit} (k : ∀ n, Modules.Exact (t n) (N n) (Z n) 0) :
    Modules.Exact (fun a c => τ.map (t · a c)) (fun a => τ.sub (N · a)) (fun a => τ.sub (Z · a)) 0 := by
  simp only [Modules.exact_zero_iff_le] at k ⊢
  simpa [Stars.chains, Stars.diff] using τ.sub_mono k

end Picard.RescaledFrameLimit
end SteinbergRankThree
