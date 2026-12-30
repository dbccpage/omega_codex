import Gln.GaussianModel.SteinbergForms.AbsoluteConstants.GroundFields.Defs
import Gln.GaussianModel.SteinbergRankThree.Labels.RescaledLimit.DeepFields
import Gln.GaussianModel.RankTwo.Foundations.ValuedLimits.Constants
import Gln.GaussianModel.RankTwo.Foundations.ValuedLimits.Extension

noncomputable section
namespace SteinbergForms
open GaussianFoundations GaussianFoundations.Galois Maass RankTwoForms ValuedField SteinbergRankThree SteinbergRankThree.Half Filter Topology

theorem _root_.RankTwoForms.ValuedLimit.exists_emb_of_points {I : Type} {𝒰 : Ultrafilter I} {F F' : I → Lin} [∀ i, Tensor (F i)] [∀ i, Tensor (F' i)]
    {t : ∀ i, Tests (F i)} {t' : ∀ i, Tests (F' i)} (V : ValuedLimit 𝒰 F t) (V' : ValuedLimit 𝒰 F' t') (x : ∀ i, Point (F i) (F' i))
    (h : ∀ i, ∀ θ > 0, ∀ ⦃ι κ : Type⦄ [Finite ι] [Finite κ] (f : GaussianFoundations.Mat ι κ) (X), t' i θ f (x i X) = t i θ f X) :
    ∃ σ : SitedFieldEmbedding V.K V'.K, IsScalingEmbedding σ 1 ∧ ∀ ⦃ι : Type⦄ [Finite ι] (X : ∀ i, (F i).Sub ι) [HasLim X], σ (V.lim X) = V'.lim fun i => x i (X i) := by
  let y := V'.point.comp (Point.uprod 𝒰 x)
  have same {ι κ : Type} [Finite ι] [Finite κ] (f : GaussianFoundations.Mat ι κ) (X) {θ} (p : 0 < θ) : test θ f (y X) = test θ f (V.point X) := by
    obtain ⟨X, _, rfl⟩ := exists_ultralimit_eq X
    rw [Point.comp_apply, Point.uprod_ultralimit]
    exact tendsto_nhds_unique ((V'.tendsto_test f _ p).congr fun i => h i θ p f _) (V.tendsto_test f X p)
  have ranks ⦃ι κ : Type⦄ [Finite ι] [Finite κ] (f : GaussianFoundations.Mat ι κ) (X) : rk ((y X).map f) = rk ((V.point X).map f) :=
    tendsto_nhds_unique_of_eventuallyEq (tendsto_test_atTop ..) (tendsto_test_atTop ..) ((eventually_gt_atTop 0).mono fun _ => same f X)
  obtain ⟨z, e⟩ := exists_point_factor V.point y V.surjective fun _ _ _ _ f X => (ranks f X).le
  refine ⟨z.toSitedFieldEmbedding fun _ _ X Y => ?_, ⟨one_pos, fun f X p => ?_⟩, fun _ _ X _ => (e _).trans (congrArg (V'.point ·) (Point.uprod_ultralimit ..))⟩
  · obtain ⟨Z, k⟩ := V.surjective (X.prod Y)
    rw [Lin.Sub.sup_eq_map, Lin.Sub.sup_eq_map, ← Lax.map_prod, ← k, e, ranks]
  · obtain ⟨X, rfl⟩ := V.surjective X
    rw [Point.toFEmb_apply, e, same f X p, mul_one]

variable [SteinbergRankThree.Datum]

@[reducible] def GroundField.extend {O : Origin} {S : O.Stretch} {𝒱 : Ultrafilter ℕ} (𝔊 : GroundField S 𝒱) {K : Lin} [Tensor K] [ValuedField K] [SaturatedField K]
    {σ : SitedFieldEmbedding 𝔊.K K} (h : IsScalingEmbedding σ 1) : GroundField S 𝒱 :=
  letI : AdicField (S.τ.outer 𝒱) K :=
    { matrices := (AdicAction.matrices (K := 𝔊.K)).map σ
      act_null R _ o n := (congrArg σ.onMap (AdicAction.act_null R o n)).trans (by simp)
      dvd := AdicField.dvd 𝔊.K
      act_le R a t o l := by
        have := h.mod.mono (AdicField.act_le (K := 𝔊.K) R o l)
        simpa [Matrices.map, Lin.Map.act, Lin.Map.image, ← Hom.map_graph] using this }
  { K := K
    deep := ⟨𝔊.deep.free, σ.toPoint.comp 𝔊.deep.hat, fun x y => (congrArg (σ ·) (𝔊.deep.hat_sup x y)).trans (Hom.map_sup ..), 𝔊.deep.num,
      fun j _ R a l b => (congrArg (σ ·) (𝔊.deep.hat_act j R a l b)).trans (by unfold ordMap; split_ifs; exacts [Hom.map_graph .., by simp])⟩
    test_neutral f _ _ x p := (h.test_eq f _ p).trans (𝔊.test_neutral f x (by simpa)) }

def GroundField.toExtend {O : Origin} {S : O.Stretch} {𝒱 : Ultrafilter ℕ} (𝔊 : GroundField S 𝒱) {K : Lin} [Tensor K] [ValuedField K] [SaturatedField K]
    {σ : SitedFieldEmbedding 𝔊.K K} (h : IsScalingEmbedding σ 1) : 𝔊.Hom (𝔊.extend h) :=
  ⟨σ, h, fun _ => rfl, rfl, fun R a => by unfold ordMap; split_ifs; exacts [rfl, Hom.onMap_zero _]⟩

namespace GroundFieldExtension
open SteinbergRankThree.Limit

variable {L L' : Lin} [World L] [World L'] {π : SteinbergRankThree.Limit.IteratedLimitData} {K : π.I → Lin} [∀ i, Tensor (K i)] [∀ i, ValuedField (K i)] (V : π.Field (K ·.2))
  (Λ : ModelUltralimit π.𝒯 (fun _ => L) (fun n => π.e n) L') [∀ i, AdicField π.old (K i)] {W : AllFields π.τ L}

theorem exists_deep (D : ∀ i, Deep W π.𝒲 (K i)) (T : Tests L')
    (lim : ∀ {ι κ : Type} [Finite ι] [Finite κ] (f : Mat ι κ) {Y X θ}, Λ.To Y X → 0 < θ →
      Tendsto (fun i => test (θ * π.e (π.t i)) f ((D i).hat (udiag π.𝒲 L (Y (π.t i))))) π.𝒰 (𝓝 (T θ f X)))
    (neutral : ∀ {ι κ : Type} [Finite ι] [Finite κ] (f : Mat ι κ) {X θ}, Neutral X → 0 < θ → T θ f X = rk (X.map f)) :
    ∃ D' : Deep (.stretch Λ fun _ => W) π.𝒱 V.prod.K, (∀ x, ∀ᶠ i in π.𝒰, (D i).num x = D'.num x) ∧
      (∀ {ι : Type} [Finite ι] {Y} {X : L'.Sub ι}, Λ.To Y X → D'.hat (udiag _ _ X) = V.prod.lim fun p => (D p.2).hat (udiag _ _ (Y (π.t p.2)))) ∧
      ∀ {ι κ : Type} [Finite ι] [Finite κ] (f : Mat ι κ) (X : ℕ → L'.Sub ι) {θ}, 0 < θ →
        Tendsto (fun m => T θ f (X m)) π.𝒱 (𝓝 (test θ f (D'.hat (ulim π.𝒱 X)))) := by
  obtain ⟨x, hx⟩ : ∃ x : ∀ i, Point L (K i), ∀ i {ι : Type} [Finite ι] (X : L.Sub ι), x i X = (D i).hat (udiag π.𝒲 L X) :=
    ⟨fun i => ((D i).hat.toPPoint ⊤).after (udiag π.𝒲 L) fun _ _ _ => trivial, fun _ _ _ _ => rfl⟩
  obtain ⟨hat, h⟩ := V.exists_hat Λ x
  obtain ⟨num, n⟩ := Place.exists_num π.𝒰 fun i => (D i).num
  have l {ι : Type} [Finite ι] (Y : ℕ → ℕ → L.Sub ι) : HasLim fun p : ℕ × π.I => x p.2 (Y p.1 (π.t p.2)) := (π.hasLim Y).point fun p => x p.2
  have tests {ι κ : Type} [Finite ι] [Finite κ] (f : Mat ι κ) (X : ℕ → L'.Sub ι) {θ} (p : 0 < θ) :
      Tendsto (fun m => T θ f (X m)) π.𝒱 (𝓝 (test θ f (hat (ulim π.𝒱 X)))) := by
    choose Y y using fun m => Λ.exists_to (X m)
    have := l Y
    have t := V.prod.tendsto_test_lim f (fun p => x p.2 (Y p.1 (π.t p.2))) p
    rw [← h y] at t
    exact (closed_nhds_basis _).tendsto_right_iff.2 fun s ⟨m, c⟩ =>
      (eventually_uiter.1 (t.eventually_mem m)).mono fun m k => c.mem_of_tendsto (lim f (y m) p) (by simpa only [hx] using! k)
  refine ⟨⟨π.free, hat, fun {α _ X Y} a b => ?_, num, fun j ι R a adm b => ?_⟩, n,
    fun t => by simpa only [ulim_const_eq_ultrapowerDiagonal, hx] using h fun _ => t, tests⟩
  · refine (eq_of_le_of_rk_le (sup_le (hat.mono (by gcongr; simp)) (hat.mono (by gcongr; simp))) ?_).symm
    rw [hat.rk_eq, Emb.rk_eq, Lin.Sub.sup_eq_map, Lin.Sub.sup_eq_map, ← Lax.map_prod, ← Lax.map_prod, ← neutral _ (Class.prod _ a b) one_pos,
      tendsto_const_nhds_iff.1 (tests _ (fun _ => X.prod Y) one_pos)]
    exact test_le_rk_map ..
  obtain ⟨𝕜, m⟩ := exists_coef (num.comp j)
  have o : Ordinary fun i => (a i).map (num.comp j) := ⟨b, 𝕜, .of_forall fun _ _ _ => m _⟩
  refine (h fun m => Wide.to_stretch Λ π.e _ _ (R.slice m) (adm m)).trans ?_
  have := l fun m t => ((W.wide j).act (((R.slice m).term t).kernel fun i => a (m, t, i))).graph
  refine (V.to_ordMap R o).lim_eq ?_
  have e : ∀ᶠ p : ℕ × π.I in π.pairs, (Adic.Admissible fun i : π.τ => a (p.1, π.t p.2, i)) ∧ (D p.2).num.comp j = num.comp j :=
    eventually_uiter.2 (.of_forall fun m => (π.tendsto.eventually (adm m).term).and (Place.eventually_comp n j))
  filter_upwards [e, IteratedLimitData.ordinary o] with p ⟨adm, e⟩ o
  rw [← e] at o; rw [← e, hx]
  exact (D p.2).hat_act j (IteratedLimitData.chart R p) (fun x => a (π.index p x)) (fun _ => adm) o.bounded

end SteinbergForms.GroundFieldExtension
