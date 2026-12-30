import Gln.GaussianModel.RankTwo.SecondReduction.Eigenvalues.ValuedExtensions
import Gln.GaussianModel.RankTwo.SecondReduction.Eigenvalues.CommutingOperators
import Gln.GaussianModel.RankTwo.SecondReduction.Eigenvalues.ExtremeMinimiser
import Gln.GaussianModel.MaassForms.RichFields.UltralimitMaps

noncomputable section
namespace RankTwoForms.Eigen
open GaussianFoundations GaussianFoundations.Galois Maass Lin.Sub Filter Topology ValuedField
open scoped ENNReal NNReal

variable {K : Lin} [Tensor K] [ValuedField K] {ι κ μ ν I : Type} [Finite ι] [Finite κ] [Finite μ] [Finite ν] {R S : Set Site} {c d : ℝ≥0}

theorem graph_map_snd {L : Lin} (a : L.Map ι κ) : a.graph.map .snd = a.range := by ext; rw [mem_map_snd]; simp

def size (c d : ℝ≥0) (X : K.Sub (ι ⊕ κ)) : ℝ≥0∞ := c * poleLen X + d * .ofReal (rk (X.map .snd))

theorem size_graph (a : K.Map ι κ) : size c d a.graph = c * poleLen a.graph + d * .ofReal (rk a.range) := by rw [size, graph_map_snd]

theorem size_perm (g) (X : K.Sub (ι ⊕ κ)) : size c d (perm g X) = size c d X := by rw [size, ← Hom.map_map, Emb.rk_eq, poleLen_perm, size]

theorem poleLen_ne_top {X : K.Sub (ι ⊕ κ)} (n : c ≠ 0) (h : size c d X ≠ ∞) : poleLen X ≠ ∞ := fun e => h (by simp [size, e, n])

theorem size_mat (f : Mat κ ν) (a : K.Map ι κ) (g : Mat μ ι) : size c d ((Lin.Map.ofMat f).comp (a.comp (.ofMat g))).graph ≤ size c d a.graph := by
  rw [size_graph, size_graph]; gcongr _ * ?_ + _ * ENNReal.ofReal ?_
  · exact (poleLen_comp ..).trans (by simpa using poleLen_comp a (.ofMat g))
  · simp only [Lin.Map.image_comp]; exact (Lin.Map.rk_image_le ..).trans (rk_mono (a.image_mono le_top))

theorem size_lim_le {𝒰 : Ultrafilter I} {K : I → Lin} [∀ i, Tensor (K i)] [∀ i, ValuedField (K i)] (V : ValuedLimit 𝒰 K fun i => Tests.of (K i))
    {X : ∀ i, (K i).Sub (ι ⊕ κ)} [HasLim X] {v} (h : Tendsto (fun i => size c d (X i)) 𝒰 (𝓝 v)) : size c d (V.lim X) ≤ v := by
  have mul {α : Type} {l : Filter α} {f : α → ℝ} {a} (c : ℝ≥0) (t : Tendsto f l (𝓝 a)) :=
    ENNReal.Tendsto.const_mul (ENNReal.tendsto_ofReal t) (.inr (ENNReal.coe_ne_top (r := c)))
  refine le_of_tendsto ((mul d (tendsto_test_atTop .snd (V.lim X))).const_add _) ((eventually_gt_atTop 0).mono fun s q => ?_)
  simp only [poleLen, ENNReal.mul_iSup]
  rw [ENNReal.biSup_add' ⟨1, one_pos⟩]
  refine iSup₂_le fun θ p => le_of_tendsto_of_tendsto' ((mul c (((V.tendsto_test .fst X p).const_sub _).const_mul θ)).add
    (mul d (V.tendsto_test .snd X q))) h fun i => ?_
  rw [size]; gcongr
  exacts [le_poleLen _ p, test_le_rk_map _ _ q]

variable (K R) in
structure Space extends Eigenspace K R where
  commutes : hom.domain.Commutes R

namespace Space
variable (x : Space K R) {a : K.Map ι κ}

theorem on_hom (r : R.Countable) {a'} (h : x.hom.Rel a a') (o : On (R ∪ S) a.graph) : On (R ∪ S) a'.graph := by
  obtain ⟨T, l, t, o⟩ := On.exists_countable o
  refine ⟨R ∪ T, by grind, r.union t, fun g f => ?_⟩
  have := x.map_perm (fun s m => f s (.inl m)) h
  rw [show (perm g).onMap a = a from Lin.Map.graph_injective (by rw [← Hom.map_graph]; exact On.fixed o fun s m => f s (.inr m))] at this
  rw [Hom.map_graph, x.hom.unique this h]

def cost (c d : ℝ≥0) (a : K.Map ι κ) : ℝ≥0∞ := ⨅ (a') (_ : x.hom.Rel a a'), size c d a'.graph

theorem eq_size_graph_of_rel_for_cost {a'} (h : x.hom.Rel a a') : x.cost c d a = size c d a'.graph :=
  (iInf₂_le a' h).antisymm (le_iInf₂ fun _ k => by rw [x.hom.unique h k])

theorem cost_exists_hom_rel_of_ne_top (h : x.cost c d a ≠ ∞) : ∃ a', x.hom.Rel a a' := by contrapose! h; simp [cost, h]

theorem exists_limit (r : R.Countable) (𝒰 : Ultrafilter I) [Unbounded (𝒰 : Filter I)] (x : I → Space K R) :
    ∃ y : Space K R, ∀ {ι κ : Type} [Finite ι] [Finite κ] {a : K.Map ι κ} {c d v}, c ≠ 0 → Tendsto (fun i => (x i).cost c d a) 𝒰 (𝓝 v) → y.cost c d a ≤ v := by
  obtain ⟨V, scalar⟩ := exists_valuedLimit 𝒰 fun i => (x i).Ω
  have lim {ι κ : Type} [Finite ι] [Finite κ] (a : K.Map ι κ) : HasLim fun i => ((x i).hom.val a).graph := by
    obtain ⟨S, s, o⟩ := exists_on a.graph
    refine .of_on (r.union s) fun i => ?_
    unfold OpHom.val; split
    exacts [(x i).on_hom r (Exists.choose_spec _) (On.inr o), Class.HasMap.zero]
  let φ : OpHom K (FieldUltraproduct 𝒰 fun i => (x i).Ω) :=
    { Rel a b := (∀ᶠ i in 𝒰, (x i).hom.domain.Mem a) ∧ ultralimitMap 𝒰 (fun i => (x i).hom.val a) = b
      unique h k := h.2.symm.trans k.2
      ofMat f := ⟨.of_forall fun _ => OpRing.ofMat _ f, by simp [(OpHom.ofMat _ f).val_eq]⟩
      comp h k := ⟨(h.1.and k.1).mono fun _ m => OpRing.comp _ m.1 m.2, Lin.Map.graph_injective (by
        rw [← h.2, ← k.2, ← ultralimitMap_comp, ← ultralimit_graph, ← ultralimit_graph]
        exact ultralimit_congr₄ ((h.1.and k.1).mono fun _ ⟨⟨_, p⟩, _, q⟩ => by rw [p.val_eq, q.val_eq, (OpHom.comp _ p q).val_eq]))⟩
      pair h k := ⟨(h.1.and k.1).mono fun _ m => OpRing.pair _ m.1 m.2, Lin.Map.graph_injective (by
        rw [← h.2, ← k.2, graph_pair, ← ultralimit_graph, ← ultralimit_graph, ← ultralimit_graph, ← ultralimit_comap, ← ultralimit_comap, ← ultralimit_inf]
        exact ultralimit_congr₄ ((h.1.and k.1).mono fun _ ⟨⟨_, p⟩, _, q⟩ => by rw [p.val_eq, q.val_eq, (OpHom.pair _ p q).val_eq, graph_pair]))⟩ }
  obtain ⟨ψ, rel⟩ : ∃ ψ : OpHom K V.K, ∀ {ι κ : Type} [Finite ι] [Finite κ] {a : K.Map ι κ} {b},
      ψ.Rel a b ↔ (∀ᶠ i in 𝒰, (x i).hom.domain.Mem a) ∧ (V.lim fun i => ((x i).hom.val a).graph) = b.graph :=
    ⟨φ.trans (.ofSpec V.point.toSpec), by simp [OpHom.trans, φ, ValuedLimit.lim, and_assoc]⟩
  let W : ValuedExt K := .ofPoint (V.point.comp (SitedFieldEmbedding.ulim 𝒰 fun i => (x i).emb).toPoint)
    (fun f X p => tendsto_nhds_unique (V.tendsto_test f (fun i => (x i).emb X) p) (by simp [ValuedExt.test_eq _ _ _ p]))
    fun t => show (V.lim fun i => (x i).emb _) = _ by simp only [ValuedExt.scalar, scalar]
  refine ⟨⟨⟨W, ψ, fun f h => ?_, fun {_ _ _ _ a} o p => ?_, fun {_ _ _ _ a _} h z => ?_⟩, fun h k => ?_⟩, fun {ι κ _ _ a c d v} n t => ?_⟩
  · obtain ⟨m, e⟩ := rel.1 h
    refine rel.2 ⟨m.mono fun i ⟨_, h⟩ => ⟨_, (x i).map_perm f h⟩, ?_⟩
    rw [← Hom.map_graph (perm _).toHom, ← e, ← V.lim_perm]
    exact V.lim_congr (m.mono fun i ⟨_, h⟩ => by rw [h.val_eq, ((x i).map_perm f h).val_eq, Hom.map_graph])
  · refine rel.2 ⟨.of_forall fun i => ⟨_, (x i).off o p⟩, ?_⟩
    simp only [((x _).off o p).val_eq, ← Hom.map_graph]; rfl
  · obtain ⟨m, e⟩ := rel.1 h
    simpa [size, e] using size_lim_le V (c := 1) (d := 0) (X := fun i => ((x i).hom.val a).graph) (v := 0)
      (tendsto_const_nhds.congr' (m.mono fun i ⟨_, h⟩ => by simp [size, h.val_eq, (x i).integral h z]))
  · obtain ⟨i, p, q⟩ := ((rel.1 h.choose_spec).1.and (rel.1 k.choose_spec).1).exists
    exact (x i).commutes p q
  · obtain rfl | f := eq_or_ne v ∞; · exact le_top
    have m := (t.eventually_ne f).mono fun i => (x i).cost_exists_hom_rel_of_ne_top
    have l := size_lim_le V (c := c) (d := d) (X := fun i => ((x i).hom.val a).graph) (t.congr' (m.mono fun i ⟨_, h⟩ => by simp only [h.val_eq, (x i).eq_size_graph_of_rel_for_cost h]))
    obtain ⟨b, e⟩ := exists_graph_of_poleLen (poleLen_ne_top n (ne_top_of_le_ne_top f l)) (V.rk_lim_le (by simp))
    exact (eq_size_graph_of_rel_for_cost _ (rel.2 ⟨m, e.symm⟩)).trans_le (by rwa [← e] at l)

variable (K) in
abbrev Index := Σ m n, K.Map (Fin m) (Fin n) × {c : ℝ≥0 // c ≠ 0} × ℝ≥0

def latticeTypeCost (j : Index K) : ℝ≥0∞ := x.cost j.2.2.2.1 j.2.2.2.2 j.2.2.1

theorem cost_latticeFunctional_comp_ofMat_le (f : Mat κ ν) (a : K.Map ι κ) (g : Mat μ ι) : x.cost c d ((Lin.Map.ofMat f).comp (a.comp (.ofMat g))) ≤ x.cost c d a :=
  le_iInf₂ fun _ h => (x.eq_size_graph_of_rel_for_cost (x.hom.comp (x.hom.ofMat f) (x.hom.comp h (x.hom.ofMat g)))).trans_le (size_mat ..)

variable (R) in
theorem exists_index (n : c ≠ 0) (d) (a : K.Map ι κ) : ∃ j, ∀ x : Space K R, x.latticeTypeCost j = x.cost c d a := by
  let e := Finite.equivFin ι; let k := Finite.equivFin κ
  refine ⟨⟨_, _, (Lin.Map.ofMat (.pull k.symm)).comp (a.comp (.ofMat (.pull e))), ⟨c, n⟩, d⟩, fun x => (x.cost_latticeFunctional_comp_ofMat_le ..).antisymm ?_⟩
  refine le_trans (le_of_eq ?_) (x.cost_latticeFunctional_comp_ofMat_le (.pull k) _ (.pull e.symm))
  congr 1; ext; simp

def Extreme : Prop := ∀ y z : Space K R, MeanLE y.latticeTypeCost z.latticeTypeCost x.latticeTypeCost → y.latticeTypeCost = x.latticeTypeCost

theorem exists_best (r : R.Countable) {ι κ : I → Type} [∀ i, Finite (ι i)] [∀ i, Finite (κ i)] (a : ∀ i, K.Map (ι i) (κ i)) {c : I → ℝ≥0}
    (n : ∀ i, c i ≠ 0) (d : I → ℝ≥0) : ∃ y : Space K R, y.Extreme ∧ ∑' i, y.cost (c i) (d i) (a i) ≤ ∑' i, x.cost (c i) (d i) (a i) := by
  choose j e using fun i => exists_index R (n i) (d i) (a i)
  obtain ⟨y, l, h⟩ := exists_extreme (latticeTypeCost (K := K) (R := R)) j 1 x fun 𝒰 x v t => by
    obtain ⟨𝒱, _, k⟩ := exists_unbounded 𝒰.toFilter
    exact (exists_limit r 𝒱 fun i => x i.1).imp fun y h j => h j.2.2.2.1.2 ((tendsto_pi_nhds.1 t j).comp k)
  exact ⟨y, h, by simpa [e] using l⟩

end Space
end RankTwoForms.Eigen
