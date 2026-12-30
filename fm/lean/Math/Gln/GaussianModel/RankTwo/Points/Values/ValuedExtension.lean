import Gln.GaussianModel.RankTwo.Points.Defs
import Gln.GaussianModel.RankTwo.Points.Values.GenericMeanCriterion
import Gln.GaussianModel.RankTwo.Points.Values.SystemLattices
import Gln.GaussianModel.RankTwo.Foundations.Cuts.Basic

noncomputable section
namespace RankTwoForms.Points
open GaussianFoundations GaussianFoundations.Galois Maass Lin.Sub Filter Topology ValuedField

variable {Ω K K' : Lin} [Tensor Ω] [Complete Ω] [Tensor K] [Tensor K'] {S : GenericSurface Ω} {f : SitedFieldEmbedding S.const.lin K} {ι : Type} [Finite ι] {c : ℝ}

theorem map_fnOver (σ : SitedFieldEmbedding K K') (X : Ω.Sub ι) : Fun.map σ (fnOver S f X) = fnOver S (σ.comp f) X := by
  obtain ⟨A, _, e⟩ := exists_ultralimit_eq (S.toFun X); simp [fnOver, ← e]

theorem map_sysOver (σ : SitedFieldEmbedding K K') (X : Sys Ω) : (Fun.map σ).sysMap (sysOver S f X) = sysOver S (σ.comp f) X := by
  rw [sysOver, SitedFieldEmbedding.sysMap_sys, map_fnOver, map_fnOver, sysOver]

namespace Sample
variable (Q : Sample S f) (σ : SitedFieldEmbedding K K')

abbrev map : Sample S (σ.comp f) := ⟨Q.P, fun z m => σ (Q.value z m), fun _ _ => σ.on (Q.on_value ..), fun _ _ => (σ.rk_eq _).trans (Q.rk_value ..)⟩

@[simp] theorem member_map (m) : (Q.map σ).member m = (Q.member m).map σ.toPoint := by simp [member]
@[simp] theorem plain_map (s) : (Q.map σ).plain s = (Q.plain s).map σ.toPoint := by induction s using Multiset.induction <;> simp [*]

theorem block_map (t z) : (Q.map σ).block t z = σ (Q.block t z) := (t.map_block σ ..).symm

variable [ValuedField K] [ValuedField K'] {Q} {w : Weight Q.P}

theorem values_map {X : (Fun K).Sub ι} {A} (a : Q.Values w X A) : (Q.map σ).Values w (Fun.map σ X) fun z => σ (A z) :=
  Tracks.transport a (Fun.map σ) σ tendsto_id (by rintro ι _ _ ⟨C, -, rfl⟩; simpa [SitedFieldEmbedding.invOn_apply] using (Q.map σ).values_const w (σ C))
    fun m => map_fnOver σ (S.member m) ▸ (Q.map σ).values_member w m

protected theorem Evaluates.map {X Y} (e : Q.Evaluates w X Y) (σ : SitedFieldEmbedding K K') : (Q.map σ).Evaluates w ((Fun.map σ).sysMap X) (Y.map σ.toPoint) := by
  obtain ⟨N, A, B, _, a, rfl, rfl⟩ := e
  simpa using evaluates_sys (values_map σ a) (σ N)

protected theorem IsLattice.map {X M} (l : Q.IsLattice w X M) (σ : SitedFieldEmbedding K K') : (Q.map σ).IsLattice w ((Fun.map σ).sysMap X) (M.map σ.toPoint) :=
  let ⟨_, e, i⟩ := l; ⟨_, e.map σ, i.map σ⟩

theorem IsLattice.map_over {X M} (l : Q.IsLattice w (sysOver S f X) M) (σ : SitedFieldEmbedding K K') : (Q.map σ).IsLattice w (sysOver S (σ.comp f) X) (M.map σ.toPoint) :=
  map_sysOver σ X ▸ l.map σ

variable {σ}

protected theorem IsGeneric.map (h : Q.IsGeneric w) (s : IsScalingEmbedding σ c) : (Q.map σ).IsGeneric w :=
  have := h.isMean
  isGeneric_of_passes (by simpa [IsContinuous] using h.isContinuous) fun t _ =>
    { le o e := ((h.passes t).le o e).mono fun z => by rw [block_map, ← Hom.map_map, σ.rk_eq]; exact id
      ge r e := let ⟨θ, p, l⟩ := (h.passes t).ge r e
        ⟨θ / c, div_pos p s.pos, by simpa only [block_map, s.test_eq _ _ (div_pos p s.pos), div_mul_cancel₀ _ s.pos.ne']⟩ }

theorem _root_.RankTwoForms.IsScalingEmbedding.map_toPoint_map_red (s : IsScalingEmbedding σ c) {P : Type} (X : Samp K P) : (X.map σ.toPoint).map red = (X.map red).map s.res.toPoint := by
  rw [Samp.map_map, Samp.map_map]; exact congrArg₂ sampledSystem₂ (s.res_red _).symm (funext fun _ => (s.res_red _).symm)

protected theorem Separates.map {plane} (h : Q.Separates w plane) (s : IsScalingEmbedding σ c) : (Q.map σ).Separates w plane := fun _ _ u e =>
  let ⟨t, l, J, sub, h⟩ := h u e
  ⟨t, l, J.map s.res.toPoint, by rw [plain_map, s.map_toPoint_map_red]; exact sub.map _, by simpa only [Samp.rank_map]⟩

protected theorem Balanced.map (h : Q.Balanced w) (s : IsScalingEmbedding σ c) : (Q.map σ).Balanced w := fun R ε e => by
  refine (h R e).imp fun η ⟨p, h⟩ => ⟨p, fun a q => ?_⟩
  filter_upwards [h a q, self_mem_nhdsWithin] with δ h (d : 0 < δ)
  filter_upwards [h] with r ⟨n, l, h⟩
  refine ⟨n, l, fun O κ b => ?_⟩
  obtain ⟨M, m, h⟩ := h O κ b
  refine ⟨_, m.map_over σ, fun j k x y => ?_⟩
  have := b.pos
  rw [plain_map, ← Samp.map_mul, s.map_toPoint_map_red]
  dsimp only
  rw [Samp.deficit_map .., Samp.rank_map]; exact h j k x y

protected theorem Ruled.map (h : Q.Ruled w) (s : IsScalingEmbedding σ c) : (Q.map σ).Ruled w := fun i m p =>
  (h i m p).mono fun _ ⟨R, d, a, b, r, h⟩ => ⟨R, d, a, b, r, fun u x y => let ⟨_, l, h⟩ := h u x y
    ⟨_, l.map_over σ, by rw [member_map, ← Samp.map_pow, s.map_toPoint_map_red, s.map_toPoint_map_red]; exact h.map _⟩⟩

end Sample

abbrev Quadrics.map [ValuedField K] [ValuedField K'] (Q : Quadrics S f) {σ : SitedFieldEmbedding K K'} (s : IsScalingEmbedding σ c) : Quadrics S (σ.comp f) :=
  { Q with toSample := Q.toSample.map σ, generic := Q.generic.map s, separate := Q.separate.map s, balanced := Q.balanced.map s, ruled := Q.ruled.map s }

end RankTwoForms.Points
