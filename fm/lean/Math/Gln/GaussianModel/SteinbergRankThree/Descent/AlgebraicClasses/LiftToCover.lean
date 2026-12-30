import Gln.GaussianModel.SteinbergRankThree.Descent.AlgebraicClasses.Closure
import Gln.GaussianModel.SteinbergRankThree.Descent.AlgebraicClasses.Representation.Main
import Gln.GaussianModel.SteinbergRankThree.Descent.BaseChange.ModelExtension
import Gln.GaussianModel.SteinbergRankThree.Descent.RuledSurface.RealFlow
import Gln.GaussianModel.SteinbergRankThree.ConstantExtension.SmallField.Defs
import Gln.GaussianModel.SteinbergRankThree.Picard.ClassTypes

namespace SteinbergRankThree
open GaussianFoundations GaussianFoundations.Galois GaussianFoundations.Nullstellensatz GaussianFoundations.Integers Maass Descent MeasureTheory

variable [Datum] {Z : Flow} {k K : Lin} [Tensor k] [Complete k] [IsRich k] [Tensor K] [Complete K] [IsRich K] {W : Weil Z} {σ : Galois.Action Z k}

structure Model.Descended (𝓜 : Model W σ) (f : SteinbergForm) where
  (L K : Lin)
  [world : World L]
  [sheaves : Sheaves L]
  [places : Places L]
  [large : Integers.Large L]
  [tensor : Tensor K]
  [complete : Complete K]
  [rich : IsRich K]
  Θ : Integers.Theta L
  Z' : Flow
  N : Cover Θ Z'
  hom : Z' →ₜ* Z
  onto : Function.Surjective hom
  pos (z) : Z.pos (hom z) = Z'.pos z
  div : Ideles.Place E → L.Div
  arithmetic : Constants.Arithmetic N ((W.comap hom onto pos).artin embE) div
  euler : (W.comap hom onto pos).IsEuler N
  act : Galois.Action Z' K
  emb : SitedFieldEmbedding K L
  mem {ι : Type} [Finite ι] (X : K.Sub ι) : N.field (emb X)
  act_emb {ι : Type} [Finite ι] (z) (X : K.Sub ι) : N.act z (emb X) = emb (act z X)
  base : SitedFieldEmbedding k K
  act_base {ι : Type} [Finite ι] (z) (X : k.Sub ι) : act z (base X) = base (σ (hom z) X)
  model : Model (W.comap hom onto pos) act
  change : 𝓜.Extends model base hom
  algebraic : Frobenius.Algebraic model.classes f

namespace Model

attribute [instance] Descended.world Descended.sheaves Descended.places Descended.large Descended.tensor Descended.complete Descended.rich

theorem descended_of_flat (𝓜 : Model W σ) {f : SteinbergForm} {v : 𝔾 → Lp ℝ 2 Γ.prob} (o : Representation.Occurs f v) {τ : Galois.Action Z K}
    (j : SitedFieldEmbedding k K) (act : ∀ {ι : Type} [Finite ι] (z) (X : k.Sub ι), τ z (j X) = j (σ z X)) (lifts : Constants.Small.Lifts τ W (W.artin embE))
    (bounded : (𝓜.base.kind v).Bounded (𝓜.base.extend j)) {N : 𝓜.base.Over} (i : (𝓜.base.extend j).Hom N) (flat : FlatExt i.emb)
    (ne : (𝓜.base.kind v).space N ≠ ⊥) : Nonempty (𝓜.Descended f) := by
  obtain ⟨M, _, _, _, m, closure, ⟨fl, same⟩, closed⟩ := Descent.exists_closure K
  obtain ⟨Φ, pointed⟩ := 𝓜.exists_flow
  let c := (𝓜.base.extend j).toMap m
  replace bounded := bounded.flat c fl
  obtain ⟨y, t, n⟩ := (Submodule.ne_bot_iff _).1 (bounded.closed pointed closed c i flat ne)
  obtain ⟨s, count, comes⟩ := Base.Over.exists_countable y
  obtain ⟨L, _, _, _, _, Θ, Z', N', 𝓛, div, part, arithmetic, euler⟩ := lifts closure count
  have le : m.range ≤ 𝓛.part := m.range_le.2 fun _ _ X => (congrArg _ (fEmb_congr 𝓛.incl_base X)).mp (𝓛.part.range_incl.le (SitedFieldEmbedding.range_self ..))
  have := (show 𝓛.part.Rich from ⟨fun ι _ _ => (m.rich_range.packings ι).imp fun _ h => ⟨h.1, le h.2⟩,
    fun g R c r _ _ X _ ε e => (same g R c r (X := X) trivial ε e).imp fun _ h => ⟨le h.1, h.2⟩⟩).isRich_lin
  have moves {ι : Type} [Finite ι] (z) (X : k.Sub ι) := (𝓛.act_base z (j X)).trans (congrArg _ (act ..))
  obtain ⟨𝓜', e, -⟩ := 𝓜.exists_over (𝓛.base.comp j) 𝓛.hom 𝓛.onto 𝓛.pos 𝓛.act moves
  let g : e.toOver.Hom ((𝓜.base.extend j).map m) := ⟨𝓛.part.incl, congrArg (·.comp j) 𝓛.incl_base⟩
  obtain ⟨y, rfl⟩ := comes _ g fun X x => 𝓛.part.range_incl.ge (part X x)
  have := bounded.finite
  have fin : FiniteDimensional ℝ ((𝓜.base.kind v).space e.toOver) :=
    .of_injective (g.cl.toLinearMap.restrict fun _ => (𝓜.base.kind v).cl_mem g) fun _ _ h => Subtype.ext (g.injective (congrArg Subtype.val h))
  obtain ⟨a⟩ := @Model.nonempty_algebraic _ _ _ _ _ _ _ _ 𝓜' f v o ((𝓜.base.kind v).space e.toOver) fin
    ((Submodule.ne_bot_iff _).2 ⟨y, g.proj_cl y ▸ (𝓜.base.kind v).proj_mem g t, (map_ne_zero_iff _ g.injective).1 n⟩) .rfl
  exact ⟨⟨L, 𝓛.part.lin, Θ, Z', N', 𝓛.hom, 𝓛.onto, 𝓛.pos, div, arithmetic, euler, 𝓛.act, 𝓛.emb, 𝓛.mem, 𝓛.act_emb, 𝓛.base.comp j, moves, 𝓜', e, a⟩⟩

end Model
end SteinbergRankThree
