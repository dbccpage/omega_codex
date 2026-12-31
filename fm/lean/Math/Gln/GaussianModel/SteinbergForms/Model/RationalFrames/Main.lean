import Gln.GaussianModel.SteinbergForms.Model.RationalFrames.NearlyConstantCoordinates
import Gln.GaussianModel.SteinbergForms.Model.RationalFrames.TowerProperties
import Gln.GaussianModel.SteinbergForms.Model.RationalStructure
import Gln.GaussianModel.SteinbergForms.Frames.Main
import Gln.GaussianModel.SteinbergForms.Variety.RationalFrames

namespace SteinbergForms.Functions
open GaussianFoundations GaussianFoundations.Galois Lin.Sub Maass Filter Topology Cell

variable {Ω : Lin} [Tensor Ω] [Complete Ω] [IsRich Ω] {G : DimGroup} {P : Type} [MulAction G P] {S : Variety Ω G P} {v : S.Var}
  {Φ I J : Type} [Group Φ] [TopologicalSpace Φ] {E Fn : Lin} [Tensor E] [Complete E] [Tensor Fn] [Complete Fn] {𝓕 : Functions G Φ E Fn}

variable (v 𝓕) in
def stillClass (j : SitedFieldEmbedding Fn Ω) (mem : ∀ {ι : Type} [Finite ι] (X : Fn.Sub ι), v.field (j X)) : Class Fn where
  Mem X := ∀ ε > 0, ∀ᶠ θ : ℝ in 𝓝[>] 0, ∀ φ, ∀ᶠ V in (𝓝 (1 : G)).smallSets, ∀ ψ, S.IsCell ψ → ψ.supp ⊆ V → ψ.peak ≤ θ • (𝓕.scaling φ).scale →
    v.acts ψ (j (𝓕.act φ X)) (j (𝓕.act φ X)) ≤ ε
  top ε e := .of_forall fun _ _ => .of_forall fun _ _ c _ _ => by simp [v.acts_const_right c, e.le]
  inf {_ _ A B} a b ε e := ((a _ (half_pos e)).and (b _ (half_pos e))).mono fun θ h φ => ((h.1 φ).and (h.2 φ)).mono fun V h ψ c s l => by
    rw [Hom.map_inf, Hom.map_inf]
    linarith [h.1 ψ c s l, h.2 ψ c s l, v.acts_sup_add_inf c (mem (𝓕.act φ A)) (mem (𝓕.act φ B)) (j (𝓕.act φ A)) (j (𝓕.act φ B)),
      v.acts_nonneg ψ (j (𝓕.act φ A) ⊔ j (𝓕.act φ B)) (j (𝓕.act φ A) ⊔ j (𝓕.act φ B))]
  map a ε e := (a ε e).mono fun θ h φ => (h φ).mono fun V h ψ c s l => by
    simp only [Hom.map_map]
    rw [← v.acts_comap c (Class.map _ (mem _))]
    exact (v.acts_mono c (Class.comap _ (Class.map _ (mem _))) (mem _) le_rfl (map_le_iff.1 le_rfl)).trans (h ψ c s l)
  comap a ε e := (a ε e).mono fun θ h φ => (h φ).mono fun V h ψ c s l => by
    simp only [Hom.map_comap]
    rw [v.acts_comap c (mem _)]
    exact (v.acts_mono c (mem _) (mem _) (map_le_iff.2 le_rfl) le_rfl).trans (h ψ c s l)

omit [Complete Fn] in
theorem closed_stillClass (j mem) : (𝓕.stillClass v j mem).Closed := fun _ _ => isClosed_of_closure_subset fun X h ε e => by
  obtain ⟨Y, y, d⟩ := Metric.mem_closure_iff.1 h _ (half_pos e)
  refine (y _ (half_pos e)).mono fun θ h φ => (h φ).mono fun V h ψ c s l => ?_
  have := v.acts_le_add c (mem (𝓕.act φ X)) (mem (𝓕.act φ Y)) (j (𝓕.act φ X)) (j (𝓕.act φ Y))
  simp only [Emb.excess_hom_eq] at this
  linarith [h ψ c s l, dist_eq_excess_add_excess X Y]

variable (v 𝓕) in
structure HasCoordinates (j : SitedFieldEmbedding Fn Ω) (X : J → I → Fn.Sub Unit) : Prop where
  chow (k) : v.AreCoordinates fun i t => j (𝓕.act (𝓕.flow t) (X k i))
  act (φ k i) : ∃ g i', 𝓕.act φ (X k i) = 𝓕.translate g (𝓕.act (𝓕.flow (𝓕.scaling φ).scale) (X k i'))
  adjoin : (𝓕.const.range.adjoin fun p : Φ × J × I => 𝓕.act p.1 (X p.2.1 p.2.2)) = ⊤
  generates {w : Width} {ψ : Cell G} : w.Pos → ψ.supp ⊆ S.nhd → S.bound • ψ.peak ≤ w → ∀ ε > 0, ∃ (ι : Type) (_ : Finite ι) (B : Fn.Sub ι),
    ∀ t : Width, t.Pos → ∃ T ∈ v.frames, T.width = t * w ∧ ∃ X : Ω.Sub (ι ⊕ Unit), v.const X ∧
      NearIso v.const ε T.space (fun _ : Unit => T.K v.pt (t • ψ)) ⊤ fun _ => X.relImage (j (𝓕.act (𝓕.flow t) B))

theorem Embedding.exists_framed [IsRich E] {α} (e : 𝓕.Embedding v α) (one : ∀ g, α g = g) {κ} (r : v.HasRules κ) {X : J → I → Fn.Sub Unit}
    (h : 𝓕.HasCoordinates v e.emb X) : ∃ 𝓜 : 𝓕.Framed, Nonempty (𝓜.ComesFrom v e.emb) := by
  have still (A : Fn.Sub Unit) : 𝓕.stillClass v e.emb e.mem A := by
    refine SubField.adjoin_le_class (closed_stillClass _ _) ?_ (fun σ ⟨χ, k, i⟩ ε p => ?_) (h.adjoin.ge (X := A) trivial)
    · rintro _ _ _ ⟨A, -, rfl⟩ ε p
      exact .of_forall fun _ _ => .of_forall fun _ _ c _ _ => by simp [v.acts_const_right c (e.const_mem _), p.le]
    obtain ⟨C, still⟩ := (h.chow k).still
    obtain ⟨δ, still, d, small⟩ := (still.and (Ioc_mem_nhdsGT p)).exists
    filter_upwards [Ioc_mem_nhdsGT (mul_pos (pow_pos d C) (𝓕.scaling χ).scale_pos.least)] with θ l φ
    obtain ⟨g, i', eq⟩ := h.act (χ * φ) k i
    obtain ⟨V, n, still⟩ := still i' (α g) _ (𝓕.scaling (χ * φ)).scale_pos
    refine eventually_smallSets.2 ⟨V, n, fun U sub ψ c s low => ?_⟩
    rw [SitedFieldEmbedding.map_perm, SitedFieldEmbedding.map_perm, v.acts_perm c (e.mem _), ← Action.mul_apply, eq, e.emb_translate]
    refine (still ψ c (s.trans sub) (low.trans fun j => ?_)).trans small
    have := (𝓕.scaling φ).scale_pos j
    dsimp; grw [𝓕.scale_mul, l.2, Width.least_le _ j, mul_assoc]; rfl
  let ρ : 𝓕.Realisation :=
    { v, emb := e.emb, aut := .refl _, preserving := .id _, const_mem := e.const_mem, mem := e.mem, values := e.values, generates := h.generates
      emb_translate g A := (e.emb_translate g A).trans (by rw [one]; rfl)
      still A ε p := by
        obtain ⟨θ, k, q⟩ := ((still A ε p).and self_mem_nhdsWithin).exists
        refine ⟨θ, q, fun φ => ?_⟩
        obtain ⟨V, n, k, small⟩ := ((k φ).and (eventually_smallSets_subset.2 S.nhd_mem)).exists_mem_of_smallSets
        refine ⟨V, n, fun ψ s l => ?_⟩
        obtain rfl | z := eq_or_ne ψ 0
        · unfold Variety.Var.acts; simp [p.le]
        · exact k ψ ⟨s.trans small, z⟩ s l }
  have rates : ρ.HasRates (.range fun p : J × I => X p.1 p.2) := by
    refine ⟨top_unique (h.adjoin.ge.trans (SubField.adjoin_le_adjoin fun p =>
      SubField.adjoin_self _ (fun p : Φ × Set.range (fun p : J × I => X p.1 p.2) => 𝓕.act p.1 p.2.1) (p.1, ⟨_, p.2, rfl⟩))), ?_⟩
    rintro _ ⟨⟨k, i⟩, rfl⟩ φ
    obtain ⟨g, i', eq⟩ := h.act φ k i
    have ⟨a, b⟩ := (h.chow k).hasRates i' (α g) (𝓕.scaling φ).scale_pos
    have same (s : ℝ) (p : 0 < s) : v.act (α g) (e.emb (𝓕.act (𝓕.flow (s • (𝓕.scaling φ).scale)) (X k i'))) =
        e.emb (𝓕.act (𝓕.flow fun _ => s) (𝓕.act φ (X k i))) := by
      rw [eq, 𝓕.act_translate, aut_flow, e.emb_translate, act_flow_flow (𝓕.scaling φ).scale_pos fun _ => p, mul_comm]; rfl
    simp +contextual only [same, one_pos] at a b
    exact ⟨a, b⟩
  obtain ⟨R, i, eq⟩ := 𝓕.exists_inside e.emb e.const_mem ρ.range_le ρ.emb_translate
  have := r.unique
  have const {ι : Type} [Finite ι] (A : E.Sub ι) : R.const (e.emb (𝓕.const A)) := by simp [i.const_eq, eq]
  refine eq ▸ i.exists_framed (fun {_ _ A Y} a values ε p => ?_) (Realisation.Obeys.nearFrames (ρ := ρ) ⟨r.balls, rates, r.corrects, r.isotropic, r.generating⟩
    r.pos r.wronskians R const (fun _ => i.field_eq.ge (eq ▸ e.emb.range_self _)) (fun φ A => by simpa only [eq] using! (i.emb_act φ A).symm)
    (by simp [i.scaling_eq]) fun _ _ => by rw [i.scaling_eq]; rfl) r.dense
  obtain ⟨A, rfl⟩ := e.emb.range_apply.1 (eq ▸ i.field_eq.le a)
  exact (e.values values ε p).mono fun _ ⟨C, d⟩ => ⟨_, const C, d⟩

end SteinbergForms.Functions
