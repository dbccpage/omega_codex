import Gln.GaussianModel.QuaternionForms.Specialisation.Defs
import Gln.GaussianModel.QuaternionForms.Rings.Main
import Gln.GaussianModel.Foundations.Laurent.Series.Completion

noncomputable section
namespace QuaternionForms
open GaussianFoundations.Laurent Set Function Filter Topology

namespace Special.Ultra

variable {ι : Type} (U : Ultrafilter ι) {E : ι → Type} [∀ i, OpField (E i)] {S : Set Site}

scoped instance action : MulSemiringAction 𝔖 (∀ i, E i) where
  smul_one g := funext fun _ => smul_one g
  smul_mul g _ _ := funext fun _ => smul_mul' g _ _

variable (E) in
def families : NSubring (∀ i, E i) := ⟨onSites _ univ, fun g _ l => (Lies.image l g).mono (subset_univ _)⟩

theorem lies_family {x : ∀ i, E i} (c : S.Countable) (l : ∀ i, Lies S (x i)) : Lies S x := ⟨S, subset_rfl, c, fun _ f => funext fun i => (l i).fixed f⟩

theorem choice {P : ∀ i, E i → Prop} (c : S.Countable) (h : ∀ i, ∃ x, P i x) (k : ∀ g : 𝔖, (∀ s ∈ S, g s = s) → ∀ i x, P i x → P i (g • x)) :
    ∃ x : families E, ∀ i, P i (x.1 i) := by
  classical
  choose x h using h
  obtain ⟨u, j, n⟩ := GaussianFoundations.Site.exists_new ℕ c
  have k (i) : ∃ g : 𝔖, (∀ s ∈ S, g s = s) ∧ Lies (S ∪ range u) (g • x i) := by
    obtain ⟨B, b, l⟩ := exists_lies (x i)
    obtain ⟨e, inj⟩ := countable_iff_exists_injOn.1 b
    obtain ⟨g, f⟩ := GaussianFoundations.Site.exists_extend (c.union b) (f := fun s => if s ∈ S then s else u (e s)) fun p hp q hq => by
      have := @inj p; have := @j (e p) (e q); have := n (e p); have := n (e q); grind
    exact ⟨g, by grind, (l.image g).mono (by grind)⟩
  choose g f l using k
  exact ⟨⟨_, (lies_family (c.union (countable_range u)) l).mono (subset_univ _)⟩, fun i => k _ (f i) _ _ (h i)⟩

theorem tendsto (x : families E) : Tendsto (fun i => ‖x.1 i‖) U (𝓝 (limUnder U fun i => ‖x.1 i‖)) :=
  tendsto_nhds_limUnder <| (isCompact_Icc.ultrafilter_le_nhds' (U.map fun i => ‖x.1 i‖)
    (univ_mem' (f := U.1) fun i => ⟨norm_nonneg (x.1 i), rank_le_one _⟩)).imp fun _ => And.right

theorem apart {x y : families E} (h : x ⫫ y) (i) : x.1 i ⫫ y.1 i :=
  ((NSubring.coe_apart_iff.2 ((NSubring.coe_apart_iff.2 h).apart_apply_dependent i).symm).apart_apply_dependent i).symm

scoped instance nominal : Nominal (families E) := ⟨fun x => NSubring.lies_coe.1 x.2⟩

variable (E) in
def preField : PreField (families E) where
  rank x := limUnder U fun i => ‖x.1 i‖
  one := Tendsto.limUnder_eq (by simp)
  add_le x y := le_of_tendsto_of_tendsto' (tendsto U _) ((tendsto U x).add (tendsto U y)) fun _ => norm_add_le ..
  mul_le_left _ _ := le_of_tendsto_of_tendsto' (tendsto U _) (tendsto U _) fun _ => rank_mul_le_left ..
  mul_le_right _ _ := le_of_tendsto_of_tendsto' (tendsto U _) (tendsto U _) fun _ => rank_mul_le_right ..
  add {e f} a b c d := (((tendsto U e).add (tendsto U f)).congr fun i =>
    (rank_add (congrArg (·.1 i) a) (congrArg (·.1 i) b) (congrArg (·.1 i) c) (congrArg (·.1 i) d)).symm).limUnder_eq
  regular x ε p := by
    obtain ⟨S, -, c, l⟩ := x.2
    obtain ⟨y, e⟩ := choice c (fun i => OpField.regular (x.1 i)) fun g f i y e => by
      simpa [show g • x.1 i = x.1 i from congrFun (l g f) i] using congrArg (g • ·) e
    refine ⟨y * x * y, Subtype.ext (funext fun i => ?_), (Tendsto.limUnder_eq (by simp [← mul_assoc, e])).trans_lt p⟩
    dsimp; linear_combination (norm := noncomm_ring) y.1 i * e i * (y.1 i * x.1 i * y.1 i + y.1 i)
  lies := Nominal.lies
  commute h := Subtype.ext (funext fun i => (apart h i).commute)
  tensor {e f} _ _ h := (((tendsto U e).mul (tendsto U f)).congr fun i => (apart h i).rank_mul.symm).limUnder_eq
  exists_fraction := by
    obtain ⟨x, h⟩ := choice (P := fun i (x : E i) => ‖x‖ = 1 / 2) countable_empty
      (fun i => (exists_idempotent (E i) (by simp) (by norm_num)).imp fun _ => And.right) (by simp)
    exact ⟨x, by simp only [h, tendsto_const_nhds.limUnder_eq]; norm_num⟩
  swaps g T x c f := by
    obtain ⟨S, d, l⟩ := exists_lies (x, g • x)
    obtain ⟨θ, h⟩ := choice (d.union c) (fun i => OpField.swaps g T (fun n => (x n).1 i) c f) fun k e i θ ⟨u, o, h⟩ => by
      have p := l.fixed fun s m => e s (.inl m)
      refine ⟨by simpa, ?_, fun n => ?_⟩
      · simpa only [k.image_compl, GaussianFoundations.Site.image_of_fix fun s m => e s (.inr m)] using o.image k
      · have a : k • (x n).1 i = (x n).1 i := congrArg (fun y => (y.1 n).1 i) p
        have b : k • g • (x n).1 i = g • (x n).1 i := congrArg (fun y => (y.2 n).1 i) p
        simpa [a, b] using congrArg (k • ·) (h n)
    obtain ⟨V, -, d, q⟩ := Lies.exists_countable θ.2
    refine ⟨θ, isUnit_iff_exists.2 ⟨⟨fun i => Ring.inverse (θ.1 i), Lies.of θ.2 fun g e => funext fun i => ?_⟩, ?_, ?_⟩, NSubring.lies_coe.1 ?_,
      fun n => Subtype.ext (funext fun i => (h i).2.2 n)⟩
    · exact smul_inverse.trans (congrArg _ (congrFun e i))
    · ext i; exact Ring.mul_inverse_cancel _ (h i).1
    · ext i; exact Ring.inverse_mul_cancel _ (h i).1
    · exact (lies_family (d.mono inter_subset_left) fun i => (q.of fun _ e => congrFun e i).inter (h i).2.1).mono inter_subset_right

theorem exists_limit {A : Type} [NRing A] (x : ∀ i, A →ᵣ E i) : ∃ τ : RankType A, ∀ a, Tendsto (fun i => ‖x i a‖) U (𝓝 (τ.rank a)) := by
  let y : A →ᵣ families E := NHom.codRestrict ⟨RingHom.pi fun i => (x i).toRingHom, fun g a => funext fun i => map_smul (x i) g a⟩ _
    fun a => NHom.lies _ (Nominal.lies a)
  exact ⟨(NHom.comp ⟨_, (preField U E).of_smul⟩ y).tp, fun a => (tendsto U (y a)).trans_eq (congrArg 𝓝 ((preField U E).rank_of (y a)).symm)⟩

end Special.Ultra

instance RankType.compactSpace {A : Type} [NRing A] : CompactSpace (RankType A) := by
  choose E _ x e using RankType.out (R := A)
  refine ⟨isCompact_iff_ultrafilter_le_nhds.2 fun U _ => ?_⟩
  obtain ⟨τ, h⟩ := Special.Ultra.exists_limit U x
  exact ⟨τ, trivial, (RankType.isEmbedding_rank.tendsto_nhds_iff (f := id)).2 (tendsto_pi_nhds.2 fun a => (h a).congr fun i => (e i a).symm)⟩

end QuaternionForms
