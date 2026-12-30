import Gln.GaussianModel.SteinbergForms.AbsoluteConstants.GroundFields.Extensions
import Gln.GaussianModel.SteinbergForms.AbsoluteConstants.ValuedFields.Main
import Gln.GaussianModel.SteinbergRankThree.Labels.AmbientField.Places
import Gln.GaussianModel.SteinbergRankThree.Adic.Place.FieldAtPlace

noncomputable section
namespace SteinbergForms.GroundFieldExtension
open GaussianFoundations GaussianFoundations.Galois GaussianFoundations.Integers Maass RankTwoForms ValuedField SteinbergRankThree SteinbergRankThree.RankPreservingPlaces Filter Topology MeasureTheory
open Maass.Reduction.ValuationRanks.Valuations (ord)

variable [SteinbergRankThree.Datum] {O : Origin} [Sheaves O.L] [Places O.L] (S : O.Stretch) {P : Set O.L.Place} {𝒱 : Ultrafilter ℕ} {k : Lin} [Tensor k]

structure Choice (P : Set O.L.Place) where
  𝒰 : Ultrafilter (ℕ × P)
  T : Tests S.L
  tendsto : Tendsto (·.1) 𝒰.1 S.𝒯
  lim {ι κ : Type} [Finite ι] [Finite κ] (f : GaussianFoundations.Mat ι κ) {Y X} (θ) :
    S.Λ.To Y X → Tendsto (fun i => testAt (ellDiv O.W) i.2.1 (θ * S.e i.1) f (Y i.1)) 𝒰.1 (𝓝 (T θ f X))
  neutral {ι κ : Type} [Finite ι] [Finite κ] (f : GaussianFoundations.Mat ι κ) {X θ} : Neutral X → 0 < θ → T θ f X = rk (X.map f)

variable {S} in
def Choice.Keeps (C : Choice S P) (s : Set (RankTest S.L)) : Prop := ∀ t ∈ s, ∀ ε > 0, ∃ θ > 0, rk (t.2.2.2.map t.2.2.1) - C.T θ t.2.2.1 t.2.2.2 ≤ ε

theorem exists_choice {m : ENNReal} (pos : m ≠ 0) {𝓖 : Filter (ℕ × O.L.Place)} (mem : ∀ᶠ x in 𝓖, x.2 ∈ P)
    (large : ∀ G ∈ 𝓖, ∀ᶠ n in S.𝒯, m ≤ placesOf (ellDiv O.W) {v | (n, v) ∈ G}) {s : Set (RankTest S.L)} (c : s.Countable) :
    ∃ C : Choice S P, Tendsto (fun i => (i.1, i.2.1)) C.𝒰.1 𝓖 ∧ C.Keeps s := by
  classical
  have h := placeLaw_ellDiv O.W
  generalize placesOf (ellDiv O.W) = μ at h large
  have := h.isProbability
  have := c.to_subtype
  replace pos := ENNReal.toReal_pos pos ((large _ univ_mem).exists.elim fun _ => ne_top_of_le_ne_top (by finiteness))
  obtain ⟨δ, q, _, sum, half⟩ := @posSumOfEncodable _ (half_pos pos) (s × ℕ) (.ofCountable _)
  choose Y y using fun j : s => S.Λ.exists_to j.1.2.2.2
  let G (a : s × ℕ) (θ : ℝ) := {i : ℕ × O.L.Place |
    rk ((Y a.1 i.1).map a.1.1.2.2.1) - testAt (ellDiv O.W) i.2 (θ * S.e i.1) a.1.1.2.2.1 (Y a.1 i.1) < 1 / (a.2 + 1)}
  have (a : s × ℕ) : ∃ θ > 0, Likely S.𝒯 μ (δ a) (G a θ) := by
    obtain ⟨B, b : Bdl B, d⟩ := Degrees.dense.exists_dist_lt a.1.1.2.2.2 (mul_pos (Nat.one_div_pos_of_nat (n := a.2)) (q a))
    obtain ⟨θ, p, l⟩ := ((eventually_gt_atTop 0).and ((tendsto_id.const_div_atTop (ht B / ddeg (ellDiv O.W))).eventually_le_const (sub_pos.2 d))).exists
    have := likely_loss h a.1.1.2.2.1 (y a.1) b p (Nat.one_div_pos_of_nat (n := a.2)) (le_sub_iff_add_le.1 l)
    exact ⟨θ, p, this⟩
  choose θ p likely using this
  have all (t : Finset (s × ℕ)) : Likely S.𝒯 μ (∑ a ∈ t, δ a) (⋂ a ∈ t, G a (θ a)) := by
    induction t using Finset.induction with
    | empty => simpa using Likely.univ
    | insert a t n i => rw [Finset.sum_insert n, Finset.set_biInter_insert]; exact (likely a).inter i
  let 𝓕 : Filter (ℕ × O.L.Place) := ⟨{u | Likely S.𝒯 μ 0 u}, Likely.univ,
    fun h l η p => (h η p).mono fun _ => (measureReal_mono (μ := μ) (Set.preimage_mono (f := Prod.mk _) (Set.compl_subset_compl.2 l))).trans_lt, fun h k => by simpa using Likely.inter h k⟩
  have : NeBot ((𝓕 ⊓ (⨅ a, 𝓟 (G a (θ a))) ⊓ 𝓖).comap fun i : ℕ × P => (i.1, i.2.1)) := comap_neBot <| by
    rintro _ ⟨_, ⟨U, u, V, v, rfl⟩, H, g, rfl⟩
    obtain ⟨t, fin, l⟩ := (hasBasis_iInf_principal_finite _).mem_iff.1 v
    lift t to Finset (s × ℕ) using fin
    obtain ⟨n, a, b⟩ := ((Likely.inter u (all t) _ (half_pos pos)).and (large _ (inter_mem g mem))).exists
    by_contra empty
    have := (ENNReal.toReal_mono (by finiteness) b).trans (measureReal_mono (μ := μ) (s₂ := {v | (n, v) ∉ U ∩ ⋂ a ∈ t, G a (θ a)})
      fun v x y => empty ⟨(n, ⟨v, x.2⟩), ⟨y.1, l y.2⟩, x.1⟩)
    linarith [sum_le_hasSum t (fun a _ => (q a).le) sum]
  obtain ⟨𝒰, le⟩ := @Ultrafilter.exists_le _ _ this
  simp only [← tendsto_iff_comap, tendsto_inf, tendsto_iInf, tendsto_principal] at le
  obtain ⟨⟨sure, good⟩, le⟩ := le
  have first : Tendsto (·.1) 𝒰.1 S.𝒯.1 := fun _ m => sure (Likely.of_mem (μ := μ) m)
  obtain ⟨T, lim⟩ := exists_tendsto_testAt (Λ := S.Λ) (V := ellDiv O.W) first (·.2.1)
  have loss {ι κ : Type} [Finite ι] [Finite κ] (f : GaussianFoundations.Mat ι κ) {Y X} (θ) (t : S.Λ.To Y X) := ((t.map f).tendsto_rk.comp first).sub (lim f θ t)
  refine ⟨⟨𝒰, T, first, lim, fun f X θ n p => ?_⟩, le, fun a m ε q => ?_⟩
  · obtain ⟨Y, t⟩ := S.Λ.exists_to X
    refine (sub_eq_zero.1 (le_antisymm (le_of_forall_gt_imp_ge_of_dense fun ε q => ?_) (ge_of_tendsto' (loss f θ t) (by simp)))).symm
    exact le_of_tendsto (loss f θ t) ((sure.eventually_mem (likely_loss (δ := 0) h f t n.1 p q (by simp [n.2]))).mono fun _ m => le_of_lt m)
  · obtain ⟨k, l⟩ := exists_nat_one_div_lt q
    exact ⟨_, p (⟨a, m⟩, k), le_of_tendsto (loss _ _ (y ⟨a, m⟩)) ((good (⟨a, m⟩, k)).mono fun _ m => (lt_trans m l).le)⟩

variable {S} {v : O.L.Place} {e : PartialFieldEmb (constants O.L) k}

structure Joint (A : FieldAt O.W (hyperfilter ℕ) v) (e : PartialFieldEmb (constants O.L) k) where
  K : Lin
  [tensor : Tensor K]
  [valued : ValuedField K]
  emb : SitedFieldEmbedding A.K K
  isScalingEmbedding₂ : IsScalingEmbedding emb 1
  const : SitedFieldEmbedding k K
  trivialValuation : IsTrivialValuationOn const
  base {ι : Type} [Finite ι] {X : O.L.Sub ι} : Neutral X → const (e X) = emb (A.deep.hat (udiag _ _ X))

attribute [instance] Joint.tensor Joint.valued

theorem test_hat (A : FieldAt O.W 𝒱 v) {ι κ : Type} [Finite ι] [Finite κ] (f : GaussianFoundations.Mat ι κ) (X) {θ} (p : 0 < θ) :
    test θ f (A.deep.hat (udiag _ _ X)) = testAt (ellDiv O.W) v θ f X := by
  rw [A.hat_eq]; exact tendsto_nhds_unique (A.tendsto_test f (fun _ => X) p) tendsto_const_nhds

theorem nonempty_joint [Complete k] [IsRich k] (abs : AbsoluteOver e) (o : 0 < ord (ellDiv O.W) v) (A : FieldAt O.W _ v) : Nonempty (Joint A e) := by
  obtain ⟨K, _, _, x, j, u, tests, base, -⟩ := AbsoluteOver.exists_valued (.ofPlace (ellNumbers O.W) o) (e := e) abs
  obtain ⟨V, -⟩ := exists_valuedPow (hyperfilter ℕ) K one_pos
  obtain ⟨σ, s, h⟩ := A.exists_emb_of_points V (fun _ => x) fun _ θ p _ _ _ _ f X => by simp [tests p, p]
  refine ⟨V.K, σ, s, (V.diag one_pos).comp j, fun θ p _ _ _ _ f X => ((V.isScalingEmbedding₂ one_pos).test_eq f _ p).trans (u (by simpa) f X), fun n => ?_⟩
  rw [A.hat_eq, ← ulim_const_eq_ultrapowerDiagonal, A.point_ultralimit₂, h, base n]; rfl

def Joint.point {A : FieldAt O.W _ v} (J : Joint A e) : Point O.L J.K := J.emb.toPoint.comp (A.deep.hat.comp (udiag _ _).toPoint)

theorem Joint.test_point {A : FieldAt O.W _ v} (J : Joint A e) {ι κ : Type} [Finite ι] [Finite κ] (f : GaussianFoundations.Mat ι κ) (X) {θ} (p : 0 < θ) :
    test θ f (J.point X) = testAt (ellDiv O.W) v θ f X := (J.isScalingEmbedding₂.test_eq f _ p).trans (by rw [mul_one]; exact test_hat A f X p)

variable (C : Choice S P) (A : ∀ v : P, FieldAt O.W (hyperfilter ℕ) v)

variable {A} in
structure Choice.Limit (J : ∀ v, Joint (A v) e) (𝔊 : GroundField S 𝒱) extends 𝔊.Contains e where
  point : Point (FieldUltraproduct C.𝒰 fun i => (J i.2).K) 𝔊.K
  point_const {ι : Type} [Finite ι] (X : k.Sub ι) : point (ulim C.𝒰 fun i => (J i.2).const X) = emb X
  point_old {ι : Type} [Finite ι] {Y} {X : S.L.Sub ι} : S.Λ.To Y X → point (ulim C.𝒰 fun i => (J i.2).point (Y i.1)) = 𝔊.point X
  tendsto {ι : Type} [Finite ι] (X Y : ∀ i : ℕ × P, (J i.2).K.Sub ι) [HasLim X] [HasLim Y] {θ : ℝ} :
    0 < θ → Tendsto (fun i => excMod (θ * S.e i.1) (X i) (Y i)) C.𝒰.1 (𝓝 (excMod θ (point (ulim C.𝒰 X)) (point (ulim C.𝒰 Y))))

theorem Choice.exists_ground (free : (𝒱 : Filter ℕ) ≤ atTop) : ∃ 𝔊 : GroundField S 𝒱, (∀ x, ∃ v, (A v).deep.num x = 𝔊.deep.num x) ∧
    (∀ {ι κ : Type} [Finite ι] [Finite κ] (f : GaussianFoundations.Mat ι κ) (X) {θ}, 0 < θ → test θ f (𝔊.point X) = C.T θ f X) ∧
    (∀ s, C.Keeps s → KeepsRanks (fun X => 𝔊.point X) s) ∧ ∀ {k : Lin} [Tensor k] {e : PartialFieldEmb (constants O.L) k} (J : ∀ v, Joint (A v) e),
      ∃ 𝔊', Nonempty (𝔊.Hom 𝔊') ∧ Nonempty (C.Limit J 𝔊') := by
  let π : SteinbergRankThree.Limit.IteratedLimitData := ⟨O.τ, hyperfilter ℕ, S.𝒯, 𝒱, free, S.e, ℕ × P, C.𝒰, (·.1), C.tendsto⟩
  obtain ⟨V⟩ : Nonempty (π.Field fun p => (A p.2.2).K) := inferInstance
  let _ (i : π.I) : AdicField π.old (A i.2).K := (A i.2).adicField
  have deep := exists_deep (π := π) (K := fun i => (A i.2).K) (W := O.W) V S.Λ (fun i => (A i.2).deep) @C.T
    (fun f Y X θ t p => (C.lim f θ t).congr fun i => (test_hat _ _ _ (mul_pos p (S.Λ.pos _))).symm) @C.neutral
  obtain ⟨D, num, hat, tests⟩ := deep
  replace tests {ι κ : Type} [Finite ι] [Finite κ] (f : GaussianFoundations.Mat ι κ) (X) {θ} (p : 0 < θ) : test θ f (D.hat (udiag _ _ X)) = C.T θ f X :=
    tendsto_nhds_unique (tests f (fun _ => X) p) tendsto_const_nhds
  let 𝔊 : GroundField S 𝒱 := { K := V.prod.K, adicField := V.adicField, deep := D, test_neutral f _ _ x p := (tests f _ p).trans (C.neutral f x p) }
  refine ⟨𝔊, fun x => (num x).exists.elim fun i h => ⟨i.2, h⟩, tests, fun s h t m => le_of_forall_pos_le_add fun ε e => ?_, fun {k} _ e J => ?_⟩
  · obtain ⟨θ, p, l⟩ := h t m ε e
    rw [← tests _ _ p, sub_le_iff_le_add'] at l
    exact l.trans (add_le_add (test_le_rk_map _ _ p) le_rfl)
  have : Unbounded (𝒱 : Filter ℕ) := ⟨id, free⟩
  have pos := Eventually.of_forall (f := π.pairs.1) V.scaled.pos
  obtain ⟨U, -⟩ := exists_valuedProd π.pairs (fun p => (J p.2.2).K) pos
  obtain ⟨σ, s, h⟩ := V.prod.exists_emb_of_points U (fun p => (J p.2.2).emb.toPoint) fun p θ q _ _ _ _ f X =>
    ((J p.2.2).isScalingEmbedding₂.test_eq f X (mul_pos q (V.scaled.pos p))).trans (by rw [mul_one])
  have u := pos.mono fun p q => Tests.TrivialAlong.scale (t := Tests.of _) (J p.2.2).trivialValuation q
  have old {ι : Type} [Finite ι] {Y} {X : S.L.Sub ι} (t : S.Λ.To Y X) : (U.lim fun p => (J p.2.2).point (Y p.2.1)) = σ (D.hat (udiag _ _ X)) := by
    rw [hat t]
    exact (@h _ _ _ ((π.hasLim fun _ => Y).point fun p => (A p.2.2).deep.hat.comp (udiag _ _).toPoint)).symm
  obtain ⟨y, lim⟩ : ∃ y : Point (FieldUltraproduct C.𝒰 fun i => (J i.2).K) U.K, ∀ {ι : Type} [Finite ι] (X : ∀ i : ℕ × P, (J i.2).K.Sub ι), HasLim X →
      y (ulim C.𝒰 X) = U.lim fun p => X p.2 :=
    have t : Tendsto (·.2) π.pairs.1 C.𝒰.1 := fun _ m => eventually_uiter.2 (.of_forall fun _ => m)
    ⟨U.point.comp (FieldUltraproduct.reindex (fun i : ℕ × P => (J i.2).K) t).toPoint, fun X _ => congrArg (U.point ·) (FieldUltraproduct.reindex_ultralimit ..)⟩
  refine ⟨𝔊.extend s, ⟨𝔊.toExtend s⟩, ⟨⟨U.base _ u, fun θ p _ _ _ _ f X => U.test_base _ u f X p, fun n => ?_⟩, y, fun X => ?_, fun {_ _ Y X} t => ?_, fun X Y _ _ θ p => ?_⟩⟩
  · exact ((U.base_apply _ u _).trans (congrArg U.lim (funext fun p => (J p.2.2).base n))).trans (old (Line.Stretch.to_const S.Λ _))
  · exact (lim _ (.fEmb (X := fun _ => X) _)).trans (U.base_apply _ u _).symm
  · exact (lim _ ((HasLim.comp (K := fun _ => O.L) Y Prod.fst).point _)).trans (old t)
  · have := HasLim.comp X (Prod.snd (α := ℕ)); have := HasLim.comp Y (Prod.snd (α := ℕ))
    have t := ValuedProd.tendsto_excMod_lim U pos (X ·.2) (Y ·.2) p
    rw [← lim X ‹_›, ← lim Y ‹_›] at t
    exact fun _ m => (eventually_uiter.1 (t m)).exists.choose_spec

end SteinbergForms.GroundFieldExtension
