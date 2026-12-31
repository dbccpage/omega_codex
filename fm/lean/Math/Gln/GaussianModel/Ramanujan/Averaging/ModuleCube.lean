import Gln.GaussianModel.Ramanujan.Averaging.RoofCube
import Gln.GaussianModel.Ramanujan.Averaging.CornerPoleBound

namespace RamanujanBound.Average

open CategoryTheory Limits Variety Descent GrMod Filter

noncomputable section

variable {k K : Type} [Field k] [Field K] [Algebra k K] {P : Variety k} [P.Projective] [P.Integral] {Γ Ω : Type} [Group Γ] [MeasurableSpace Ω] [MulAction Γ Ω]
  {π : P.Covering Γ} {𝒞 : Colours Ω} [𝒞.Invariant Γ] {p : ℕ} {𝔽 : Fld p}

theorem IsLocal.mono {C : LenCat K} {U V : Coloured 𝒞 C} {f} {Δ Δ' : Finset Γ} (h : IsLocal Δ U V f) (l : Δ ⊆ Δ') : IsLocal Δ' U V f := by
  obtain ⟨g, m, rfl⟩ := h
  refine ⟨Set.indicator Δ g, fun γ => ?_, (Finset.sum_indicator_subset g l).symm⟩
  by_cases h : γ ∈ Δ <;> simp [h, m γ, Coloured.IsMap.zero]

theorem exists_edges_lifted (𝔽 : Fld p) [IsHard 𝔽.L] (𝒞 : Colours Ω) [𝒞.Invariant Γ] [𝒞.FiniteEntropy Γ] {B : P.Params} [B.Good π.I] (R : Roots B) {r : ℕ}
    (G : Graph (horizontal B π.I) r) (β : B.generic.CMBound) (d : P.Point → P.Mod → ℝ) (S : Finset (R.stage r).G) (η : Fin R.s → (Fin R.s → ℕ) → ℝ)
    (pos : ∀ i ρ, 0 < η i ρ) (dep : ∀ i ρ ρ', (∀ l < i, ρ l = ρ' l) → η i ρ = η i ρ') :
    ∃ Q ρ n, ∀ {K : Type} [Field K] [Algebra k K] {C : LenCat K}, C.Over 𝔽 → ∀ (t : Fin R.s → Fin n → K) (l : (Fin R.s → Fin n) → Lifted C R π 𝒞),
      (∀ a i, (l a).a i = t i (a i)) → (∀ a, (l a).E.OnGeneric B β) → (∀ a, ∀ x ∈ π.Z, ∀ V : P.Mod, V.Over x → ∀ A, |(l a).col.cls x V A| ≤ d x V * 𝒞.mass A) →
      ∃ (D : LenCat K) (E : Edges (R.lines r) ρ t (J := fun a => (l a).chart G Q) (fun _ => rfl) D), D.Over 𝔽 ∧
        ∀ N, (E.frame fun a => (l a).jet G Q).Faces N → ∀ i u v (g : u ⟶ v), Cube.Step i u v → ∀ b ∈ S, isoError ((N.map g).app b) ≤ η i ρ := by
  classical
  obtain ⟨z, hz⟩ := B.exists_maximal π.I
  obtain ⟨m, ne, mono⟩ := ((eventually_ne_atTop 0).and (S.eventually_all.2 fun b _ => B.eventually_mono_jet β π.I (R.δ G b) hz.1)).exists
  let Q : π.Patch := ⟨π.closure z hz.1.1 1, z.ideal ^ m, (zeros_pow ne).trans_le Covering.base_closure.ge⟩
  choose Δ κ _ W defined using fun b => B.exists_defined β (R.δ G b) (onPatch Q) (P.O.toQuot Q.J) (n := m)
    ((Ideal.pow_right_mono hz.1.1 m).trans (Submodule.ker_mkQ _).ge)
  choose M dens using B.exists_density_le β (π := π) d
  obtain ⟨c, one, all⟩ := ((eventually_ge_atTop (M (onPatch Q) (R.δ G 0))).and
    (S.eventually_all.2 fun b _ => eventually_ge_atTop (∑ i, M (W b i) (R.δ G b)))).exists
  obtain ⟨ρ, n, H⟩ := exists_edges 𝔽 𝒞 (f := R.toBase r) (Q := Q) (R.finiteOver_jetIdeal (G := G) hz m) le_sup_left S (insert 1 (S.biUnion Δ)) c η pos dep
  refine ⟨Q, ρ, n, fun hC t l eq gen bound => H hC t _ _ (fun a => ((l a).onFibre_sec Q |>.lies G).isJets fun b b' x h => ?_)
    (fun i a => eq a i ▸ ((l a).onFibre_sec Q).onRoots G i) (fun a => (dens _ _ _ (gen a) (bound a)).trans one)
    (fun b hb a => mono b hb (gen a) _ (supp_quot_ring.ge.trans (onPatch Q).supp_subset) Point.le_near) fun b hb a _ g => ?_⟩
  · exact ((l a).chart G Q).kills _ _ _ (Q.homog.out _ h)
  obtain ⟨U, V, f, q, le, (loc : IsLocal ..), epi, u, e⟩ := defined b (l a).col (gen a)
  replace le := le.trans ((Finset.sum_le_sum fun i _ => dens _ _ _ (gen a) (bound a)).trans (all b hb))
  refine ⟨U, V, f, q, by linarith [V.density_nonneg], by linarith [U.density_nonneg],
    loc.mono ((S.subset_biUnion_of_mem Δ hb).trans (Finset.subset_insert ..)), epi, fun x => ⟨u.f ≫ (g x).f, ?_, (reassoc_of% e) _⟩⟩
  exact .mono (Δ := {1}) ⟨Pi.single 1 (u.f ≫ (g x).f), fun γ => by
    obtain rfl | n := eq_or_ne γ 1
    · rw [Pi.single_eq_same]; exact Coloured.Hom.isMap (u ≫ g x)
    · rw [Pi.single_eq_of_ne n]; exact .zero, by simp⟩ (by simp)

namespace Edges

variable {X : Variety k} [X.Projective] {f : Map X P} {s n : ℕ} {L : Fin s → X.System (Fin 2)} {C D : LenCat K} {ρ : Fin s → ℕ} {t : Fin s → Fin n → K}
  {Q : π.Patch} {J : (Fin s → Fin n) → π.ColChart 𝒞 f C} {h : ∀ a, (J a).P = Q} (E : Edges L ρ t h D) {M : (Fin s → Fin n) → X.Sheaf C}
  {j : ∀ a, M a ⟶ (J a).M} {N : Descent.Cube s ⥤ X.Sheaf D} (faces : (E.frame j).Faces N)
include faces

theorem saturated (sat : ∀ a, X.SaturatedOn .univ (M a).el) (v) : X.SaturatedOn .univ (N.obj v).el :=
  (faces.universal v).saturated (fun _ => Mean.saturated _ sat) (fun _ => Covering.ColChart.saturated _) fun _ => Covering.ColChart.saturated _

theorem rooted (sat : ∀ a, X.SaturatedOn .univ (M a).el) {i} (a : ∀ a, OnRoots (L i) (.X - .C (t i (a i))) (M a))
    (b : ∀ a, OnRoots (L i) (.X - .C (t i (a i))) (J a).M) {v σ} (e : v.side i = some σ) : Rooted (L i) (∏ x ∈ E.A i σ, (.X - .C (t i x))) (N.obj v) := by
  have z (c : Corners v) (a) (w : (E.mean c).w a ≠ 0) := eval_prod_eq_zero (T := E.A i σ) (t i) (c.2.eq e ▸ E.mem c a w i)
  exact (faces.universal v).rooted (fun c => (Mean.onRoots _ a (z c)).rooted (Mean.saturated _ sat))
    (fun c => (Mean.onRoots _ b (z c)).rooted (Mean.saturated _ fun a => (J a).saturated))
    fun l => l.2.1.eq e ▸ (E.onRoots l i (by grind [l.side])).rooted (E.W l).saturated

variable [PerfectField k] [Fact p.Prime] [CharP k p] (Λ : π.Lamination 𝒞 𝔽) (hD : D.Over 𝔽) (F : P.Frames p π.I)

theorem exists_action (𝔄 : ∀ c, π.Atlas 𝒞 f ((E.mean c).sheaf M)) (knows : ∀ c, (𝔄 c).Knows ((E.mean c).chart Q J h) ((E.mean c).hom j)) :
    letI Θ := F.theta f (Λ.scale hD)
    ∃ α : ∀ v, Alg.Action _ f (Θ.obj (N.obj v)), (∀ u v g, Respects (α u) (α v) (Θ.map (N.map g))) ∧ Respects (α _) (Λ.action hD (𝔄 _) F) (Θ.map faces.top) := by
  have hom {c c' : π.ColChart 𝒞 f D} {u} (m : c.IsMap c' u) : c.atlas.IsHom c'.atlas u := fun _ =>
    (congrArg _ ((Category.id_comp u).trans (Category.comp_id u).symm)).mp (.comp (.chart (𝔄 := c.atlas) ()) m)
  have nat {U V : X.Sheaf D} (𝔄 : π.Atlas 𝒞 f U) (𝔅 : π.Atlas 𝒞 f V) (u) (m : 𝔄.IsHom 𝔅 u) :
    Respects (Λ.action hD 𝔄 F) (Λ.action hD 𝔅 F) ((F.theta f (Λ.scale hD)).map u) := Λ.action_map hD F m
  exact Frame.Faces.exists_action (F := (E.frame j).map (F.theta f (Λ.scale hD))) (h := faces.map _)
    (M := fun c => Λ.action hD (𝔄 c) F) (J := fun c => Λ.action hD ((E.mean c).chart Q J h).atlas F) (W := fun e => Λ.action hD (E.W e).atlas F)
    (fun c => nat (𝔄 c) ((E.mean c).chart Q J h).atlas ((E.mean c).hom j) fun _ => (congrArg _ (Category.comp_id _)).mpr (knows c))
    (fun e => nat _ _ _ (hom (E.isMap_src e))) fun e => nat _ _ _ (hom (E.isMap_tgt e))

end Edges

end

end RamanujanBound.Average
