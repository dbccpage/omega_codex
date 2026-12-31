import Gln.GaussianModel.Foundations.Cube.InfinitelyManySites.DegreeLimits
import Gln.GaussianModel.MaassForms.HardSubspace.OrthogonalCopies.Limits.Constants
import Gln.GaussianModel.MaassForms.HardSubspace.OrthogonalCopies.Limits.FlagLimits

noncomputable section
namespace Maass.HardSubspace₂.Heights
open GaussianFoundations GaussianFoundations.Cube GaussianFoundations.Cube.InfiniteSiteLimit Maass.First Lin.Sub Filter Topology
open GaussianFoundations.TestsBoundedBy (ends)
variable {K : Type} [Field K] [NumberField K]

section
variable {L : Lin} [Ranked L] [Degrees L] (H : Heights K L)

def toDiv : (finsuppDivisors K).group →ₗ[ℝ] L.Div := Finsupp.linearCombination ℝ H.div ∘ₗ (divisor (K := K)).symm.toLinearMap

theorem toDiv_divisor (D) : H.toDiv (divisor D) = Finsupp.linearCombination ℝ H.div D := by simp [toDiv]

theorem divisorDegree_toDiv (D) : ddeg (H.toDiv D) = (finsuppDivisors K).degree D := by
  obtain ⟨D, rfl⟩ := divisor.surjective D
  simp [toDiv_divisor, degree_divisor, Finsupp.linearCombination_apply, map_finsuppSum, H.divisorDegree_div]

theorem toDiv_inf (D E) : H.toDiv (D ⊓ E) = H.toDiv D ⊓ H.toDiv E := by
  ext x
  have pos p : 0 ≤ (H.div p).1 x := H.div_nonneg p x
  obtain ⟨p, z⟩ : ∃ p, ∀ q ≠ p, (H.div q).1 x = 0 := by
    by_cases! h : ∀ q, (H.div q).1 x = 0
    · exact ⟨none, fun q _ => h q⟩
    refine h.imp fun p h q n => ?_
    have : min ((H.div q).1 x) ((H.div p).1 x) = 0 := congr($(H.div_inf n).1 x)
    grind
  have e D : (H.toDiv D).1 x = D.1 p * (H.div p).1 x := by
    obtain ⟨D, rfl⟩ := divisor.surjective D
    rw [toDiv_divisor, Finsupp.linearCombination_apply, Finsupp.sum, Submodule.coe_sum, Finset.sum_apply, Finset.sum_eq_single p]
    exacts [rfl, fun q _ n => by simp [z q n], by simp +contextual]
  rw [Lin.Div.inf_apply, e, e, e]; exact min_mul_of_nonneg _ _ (pos p)

theorem toDiv_mono {D E} (l : D ≤ E) : H.toDiv D ≤ H.toDiv E := by rw [← inf_eq_left, ← toDiv_inf, inf_eq_left.2 l]

def pre : PreDegrees (finsuppDivisors K) L where
  degree := (finsuppDivisors K).degree
  Def := Bdl
  ht := ht
  vol D := vol (H.toDiv ∘ D)
  ht_nonneg := ht_nonneg
  ht_top := ht_top
  ht_prod := ht_prod
  lipschitz l _ _ _ := H.divisorDegree_toDiv _ ▸ abs_vol_sub_le (fun i => abs_le'.2 ⟨H.toDiv_mono (l i).1, by simpa using H.toDiv_mono (l i).2⟩) _ _
  vol_bot _ := vol_bot _
  vol_zero := by simp [Function.comp_def]
  vol_add D E _ _ := by simp only [Function.comp_def, map_add, vol_add_const, divisorDegree_toDiv]
  vol_prod D E _ _ _ _ := by rw [Sum.comp_elim, vol_prod]
  vol_diagonal D E := by rw [Sum.comp_elim, ← H.divisorDegree_toDiv, toDiv_inf]; exact Degrees.vol_diagonal ..
  exact i := Degrees.exact fun k x h => i k x fun j l => h j (H.toDiv_mono l)

end

variable {I : Type} (𝒰 : Ultrafilter I) {L : I → Lin} [∀ i, Ranked (L i)] [∀ i, Degrees (L i)] (H : ∀ i, Heights K (L i))

structure Limit where
  lin : Lin
  [ranked : Ranked lin]
  [complete : Complete lin]
  [degrees : Degrees lin]
  heights : Heights K lin
  Has : Families L
  ultra : UltraOn 𝒰 Has lin
  ht_le {ι : Type} [Finite ι] {X : ∀ i, (L i).Sub ι} {C : ℝ} : (∀ i, Bdl (X i)) → (∀ᶠ i in 𝒰, ht (X i) ≤ C) → Has X ∧ Bdl (ultra.lim X) ∧ ht (ultra.lim X) ≤ C
  act {J k} : Good J k → HasOperatorLimit ultra (fun i => (H i).act k) (heights.act k)

attribute [instance] Limit.ranked Limit.complete Limit.degrees

theorem nonempty_limit [Unbounded (𝒰 : Filter I)] : Nonempty (Limit 𝒰 H) := by
  obtain ⟨M, _, ⟨Λ⟩⟩ := UltraOn.exists 𝒰 (tame 𝒰 fun i => (H i).pre)
  have cpl := Λ.complete closed_tame
  have hp E : ∀ᶠ i in 𝒰, (H i).pre.degree E = (finsuppDivisors K).degree E := .of_forall fun _ => rfl
  let dg := degrees Λ hp
  have (k : Kernel K) : ∃ b, ∀ {J}, Good J k → HasOperatorLimit Λ (fun i => (H i).act k) b ∧ ∀ E, First.Small (fun n => .of (k n)) E → IsMorphism b (divisor E) := by
    by_cases! g : ∀ J, ¬Good J k
    · exact ⟨0, fun h => (g _ h).elim⟩
    obtain ⟨J, g⟩ := g
    obtain ⟨E₀, s⟩ := exists_small g.adm
    choose G gr d _ using fun i => (H i).act_morphism g s
    have le {E} (s : First.Small (fun n => .of (k n)) E) i : (H i).pre.ht (G i) ≤ (H i).pre.vol (Sum.elim (fun _ => 0) fun _ => divisor E) (G i) := by
      obtain ⟨G', e, -, h⟩ := (H i).act_morphism g s
      rw [TestsBoundedBy.IsGraph.unique e (gr i), deg, sub_nonneg] at h
      refine h.trans_eq (congrArg (vol · _) ?_); funext i; cases i <;> simp [toDiv_divisor]
    obtain ⟨B, hB⟩ := exists_lipschitz hp (Sum.elim (fun _ : Unit => 0) fun _ : Unit => divisor E₀)
    have t : tame 𝒰 (fun i => (H i).pre) G := Tame.of_le (C := |B| * 2) d <| hB.mono fun i h => by
      have := h _ ⊥ (d i) (by simp)
      rw [PreDegrees.vol_bot, dist_zero_right, dist_comm, dist_of_le bot_le, rk_bot, sub_zero] at this
      exact (le s i).trans <| (le_abs_self _).trans <| this.trans <| mul_le_mul (le_abs_self B) (by simpa using rk_le_card (G i)) (rk_nonneg _) (abs_nonneg _)
    obtain ⟨b, hb⟩ := InfiniteSiteLimit.exists_graph (Λ := Λ) t gr
    refine ⟨b, fun _ => ⟨⟨G, t, gr, hb⟩, fun E s => ?_⟩⟩
    have := HtLe.of_tendsto (Λ := Λ) t (.of_forall (le s)) (tendsto_volume Λ hp _ t)
    exact ⟨_, hb, ⟨_, this⟩, sub_nonneg.2 this.le⟩
  choose act h using this
  have t {J k} (g : Good J k) := (h k g).1
  let ρ : Kernels K (AddMonoid.End M.M) := ⟨act, (t (.index (I := ∅) (g := 1) fun _ _ => rfl)).eq_one (.of_forall fun i => (H i).act_one),
    fun g h e => (t g).mul (t h) .one (.of_forall fun i => (H i).act_congr g h e),
    fun g h => (t (g.add h)).add (t g) (t h) (.of_forall fun i => (H i).act_add g h),
    fun g h => (t (g.comp h)).mul (t g) (t h) (.of_forall fun i => (H i).act_comp g h)⟩
  have e : Finsupp.linearCombination ℝ (fun p => divisor (.single p 1)) = (divisor (K := K)).toLinearMap :=
    Finsupp.lhom_ext' fun p => LinearMap.ext_ring (by simp)
  let d : PrimeDivisors M (Spot K) := ⟨fun p => divisor (.single p 1), fun p => Finsupp.single_nonneg (i := p).2 zero_le_one,
    fun p => (degree_divisor _).trans (by simp), fun {p q} n => Subtype.ext (funext fun x : Spot K =>
      show min (Finsupp.single p (1 : ℝ) x) (Finsupp.single q (1 : ℝ) x) = 0 by classical simp only [Finsupp.single_apply]; grind)⟩
  refine ⟨⟨M, ⟨d, ρ, fun {_ k E} g s => (congrArg (IsMorphism (act k)) (DFunLike.congr_fun e E)).mpr ((h k g).2 E s)⟩, _, Λ, fun {_ _ X C} b l => ?_, t⟩⟩
  have t : tame 𝒰 (fun i => (H i).pre) X := Tame.of_le b l
  have : HtLe Λ (Λ.lim X) C := .of_tendsto t l tendsto_const_nhds
  exact ⟨t, ⟨_, this⟩, this.le⟩

namespace Limit
variable {𝒰 H} (Λ : Limit 𝒰 H) {ι : Type} [Finite ι] {X : ∀ i, (L i).Sub ι}

theorem neutral (h : ∀ i, Neutral (X i)) : Λ.Has X ∧ Neutral (Λ.ultra.lim X) :=
  (Λ.ht_le (fun i => (h i).1) (.of_forall fun i => (h i).2.le)).imp_right neutral_iff_le.2

theorem const (h : ∀ i, (H i).Const (X i)) : Λ.Has X ∧ Λ.heights.Const (Λ.ultra.lim X) :=
  have ⟨p, n⟩ := Λ.neutral fun i => (h i).neutral
  ⟨p, n.1, n.2, fun g => maps_lim (Λ.act g) p p (.of_forall fun i => (h i).keeps g)⟩

theorem exists_flag {y : ∀ i, GaussianFoundations.Flag ((L i).Sub ι)} (h : ∀ i t, (H i).Const (y i t)) (U : Flag.UnifSq 𝒰 y) :
    ∃ z, FlagTo Λ.ultra y z ∧ ∀ t, Λ.heights.Const (z t) :=
  (exists_flagTo Λ.ultra (fun t => (Λ.const (h · t)).1) U).imp fun _ f =>
    ⟨f, f.near.isIn (P := Λ.heights.Const) (Λ.heights.closed_consts ι) fun t => (Λ.const (h · t)).2⟩

theorem exists_end {a : ∀ i, AddMonoid.End (L i).M} (h : ∀ i, a i ∈ ends (H i).consts) : ∃ b, HasOperatorLimit Λ.ultra a b ∧ b ∈ ends Λ.heights.consts := by
  choose G g c using h
  have ⟨p, c⟩ := Λ.const c
  exact (InfiniteSiteLimit.exists_graph (Λ := Λ.ultra) p g).imp fun b e => ⟨⟨G, p, g, e⟩, _, e, c⟩

theorem exists_action {G : Type} [Monoid G] {a : G → ∀ i, AddMonoid.End (L i).M} (h : ∀ g i, a g i ∈ ends (H i).consts)
    (one : ∀ᶠ i in 𝒰, a 1 i = 1) (mul : ∀ g g', ∀ᶠ i in 𝒰, a (g * g') i = a g i * a g' i) :
    ∃ θ : G →* AddMonoid.End Λ.lin.M, ∀ g, HasOperatorLimit Λ.ultra (a g) (θ g) ∧ θ g ∈ ends Λ.heights.consts := by
  choose θ t using fun g => Λ.exists_end (h g)
  exact ⟨⟨⟨θ, (t 1).1.eq_one one⟩, fun g g' => (t _).1.mul (t _).1 (t _).1 (mul g g')⟩, t⟩

end Limit
end Maass.HardSubspace₂.Heights
