import Gln.GaussianModel.MaassForms.Curve.Sections
import Gln.GaussianModel.MaassForms.RichFields.Cancellation

namespace Maass.Anchored
open GaussianFoundations GaussianFoundations.Galois Lin.Sub

variable {Ω : Lin} [Tensor Ω] [Complete Ω] {G : HaarGroup} {P : Type} [MulAction G P] [Points G P] {ι κ : Type} [Finite ι] [Finite κ]
  {C : Curve Ω G P} {v : C.Var} {T : Frame Ω G P} {f : Ω.Map ι κ} {X : Ω.Sub κ}

theorem pow_le_preimage {Q : Ω.Sub Unit} (i : Indep f.graph Q) : Q.pow ι ≤ f.preimage (Q.pow κ) := fun x m => by
  obtain ⟨y, r⟩ := mem_map_fst.1 ((map_inf_pow i .fst).ge (show x ∈ _ by simpa using m))
  rw [pow_sum, rel_inf, rel_prod, Lin.Map.rel_graph] at r
  exact Lin.Map.mem_preimage.2 (r.1 ▸ r.2.2)

theorem sections_preimage (m : T ∈ v.frames) (c : v.const f.graph) (o : On T.sitesᶜ f.graph) (x : v.dom T X) :
    v.Γ T (f.preimage X) = f.preimage (v.Γ T X) ⊓ (T.K 0).pow ι := by
  have g : v.dom T f.graph := ⟨v.const_le c, o⟩
  have keep {y} (h : y ∈ (T.K 0).pow ι) := Lin.Map.mem_preimage.1 (pow_le_preimage (On.indep_compl (T.on_K 0) o).symm h)
  refine le_antisymm (fun y h => ?_) fun y h => ?_
  · have k := v.Γ_le T _ h
    refine mem_inf.2 ⟨Lin.Map.mem_preimage.2 (v.Γ_mono T (f.gc.l_u_le X) (v.map_Γ_le T .snd _ (mem_map_snd.2 ⟨y, ?_⟩))), k⟩
    have p : v.dom T (f.preimage X) := Class.relPreimage _ g x
    rw [v.Γ_inf m (Class.comap _ p) g, v.Γ_comap m p, v.Γ_const m c o, pow_sum]
    simp only [rel_inf, rel_prod, rel_comap_fst, Lin.Map.rel_graph, h, k, keep k, and_self]
  · obtain ⟨h, k⟩ := mem_inf.1 h
    refine v.map_Γ_le T .fst _ (mem_map_fst.2 ⟨f y, ?_⟩)
    rw [v.Γ_inf m (Class.comap _ x) g, v.Γ_comap m x, v.Γ_const m c o, pow_sum]
    simp only [rel_inf, rel_prod, rel_comap_snd, Lin.Map.rel_graph, Lin.Map.mem_preimage.1 h, k, keep k, and_self]

theorem sections_down {S} {U X : Ω.Sub Unit} {c : Cancel S ⊥ U} (m : T ∈ v.frames) (k : c.In v.const.toClass) (d : Disjoint T.sites (S ∪ c.new))
    (x : v.dom T X) : v.Γ T (c.down X) = c.down (v.Γ T X) := by
  have e (X : Ω.Sub Unit) : c.down X = c.ψ.preimage (X.pow _) := by ext; simp [c.mem_down]
  have l := (c.down_mono (v.Γ_le T X)).trans_eq (c.down_off (Class.pow _ (On.compl (T.on_K 0) d.symm)))
  rw [e, sections_preimage m k.1 (On.compl c.on_ψ d) (Class.pow _ x), v.Γ_pow m x, ← e, inf_of_le_left l]

end Maass.Anchored
