import Gln.GaussianModel.SteinbergRankThree.Line.SmallSubfields.FaithfulFields
import Gln.GaussianModel.SteinbergRankThree.Line.SmallSubfields.Existence

noncomputable section
namespace SteinbergRankThree.Line
open GaussianFoundations GaussianFoundations.Galois GaussianFoundations.Integers GaussianFoundations.Motives Maass Maass.Legs Filter Topology SteinbergRankThree.Line.Theta
open GaussianFoundations.Ideles (primeClass)

variable {F : Type} [Field F] [NumberField F] {L L' K : Lin} [World L] [World L'] [Tensor K] {Z : GaussianFoundations.Flow} {Θ : Integers.Theta L} {N : Cover Θ Z} {A : Artin Z F}

theorem exists_exact {𝔽 : SmallField N} (emb : PartialFieldEmb 𝔽.field K) {θ : Cl F → K.Sub Unit} (cont : Continuous θ) {J : Set (Cl F)} (dense : Dense J)
    {lift : Cl F → Z} (rel : ∀ c, (lift c, c) ∈ A.rel)
    (h : ∀ c ∈ J, ∀ ε > 0, ∃ X, part A.rel 𝔽 X ∧ dist (emb X) (θ 1) ≤ ε ∧ dist (emb (N.act (lift c) X)) (θ c) ≤ ε) :
    ∃ X, 𝔽.field X ∧ ∀ z c, (z, c) ∈ A.rel → emb (N.act z X) = θ c := by
  let G := (emb.restrict (show part A.rel 𝔽 ≤ _ from inf_le_left)).range
  obtain ⟨X, ⟨x, fixed⟩, (one : emb X = _)⟩ : G (θ 1) :=
    (G.closed _).closure_subset <| Metric.mem_closure_iff.2 fun ε e => dense.nonempty.elim fun c m => (h c m _ (half_pos e)).elim fun X h =>
      ⟨_, ⟨X, h.1, rfl⟩, ((dist_comm ..).trans_le h.2.1).trans_lt (half_lt_self e)⟩
  have most (c) (m : c ∈ J) : emb (N.act (lift c) X) = θ c := eq_of_forall_dist_le fun ε e => by
    obtain ⟨Y, ⟨y, -⟩, a, b⟩ := h c m _ (half_pos e)
    rw [← one, emb.dist_eq y x, ← (N.act (lift c)).dist_eq (𝔽.le y) (𝔽.le x), ← emb.dist_eq (𝔽.act_mem _ y) (𝔽.act_mem _ x)] at a
    exact (dist_triangle_left ..).trans ((add_le_add a b).trans_eq (add_halves ε))
  refine ⟨X, x, fun z c r => ?_⟩
  obtain ⟨𝒲, m, t⟩ := mem_closure_iff_ultrafilter.1 (dense c)
  rw [← tendsto_id'] at t
  obtain ⟨w, -, (l : Tendsto lift 𝒲 _)⟩ := Z.isProperMap_pos.ultrafilter_le_nhds_of_tendsto (𝒰 := 𝒲.map lift) (y := Ideles.pos c) <| tendsto_map' <|
    ((Continuous.tendsto (f := fun d : Cl F => Ideles.pos d) (by fun_prop) c).comp t).congr fun d => (A.pos_eq (rel d)).symm
  rw [act_congr fixed r (A.closed.mem_of_tendsto (l.prodMk_nhds t) (.of_forall rel))]
  exact tendsto_nhds_unique_of_eventuallyEq (((emb.continuous (𝔽.act_mem · x) (N.act.continuous (𝔽.le x))).tendsto w).comp l) ((cont.tendsto c).comp t)
    (mem_of_superset m most)

variable [Datum] [Sheaves L] [Places L] [Integers.Large L] {v : Ideles.Place F} {j : F →+* Qbar} {τ : Scale} {W : AllFields τ L} {𝒯 𝒱 : Ultrafilter ℕ}
  {e : ℕ → ℕ+} {Λ : ModelUltralimit 𝒯 (fun _ => L) (fun t => e t) L'} {S : Design v (W.wide j)} {ψ : PartialFieldEmb N.field L'}

theorem exists_small_values (st : Stretches N Λ ψ) (flows : ∀ x ∈ S.B, Flows N A.group (S.V x)) (inert : IsInert N A v)
    (legs : TwoLegs N A.rel 𝒱 (primeClass v ^ ·) fun (x : S.B) c => S.V x c 1) : ∃ s : Set (RankTest L'), s.Countable ∧ ∀ᶠ 𝔽 : SmallField N in atTop,
      ∀ (D : DeepLine v j (.stretch Λ fun _ => W) 𝒱) (emb : PartialFieldEmb 𝔽.field D.K), D.Keeps s → (∀ ⦃X : L.Sub Unit⦄, 𝔽.field X → emb X = D.point (ψ X)) →
        ∀ x ∈ S.B, ∃ X, 𝔽.field X ∧ ∀ z c, (z, c) ∈ A.rel → emb (N.act z X) = lower ψ D.deep.hat (S.seq x c) := by
  obtain ⟨I, cI, near⟩ := S.exists_dense
  obtain ⟨J, cJ, dense⟩ := TopologicalSpace.exists_countable_dense (Cl F)
  have := cI.to_subtype; have := cJ.to_subtype
  choose lift rel using A.surjective
  choose P h using fun p : I × J × ℕ => DeepLine.compact (v := v) (j := j) (W := .stretch Λ fun _ => W)
    (α := {X : L.Sub Unit // idelic N A.rel X ∧ On (S.R ∪ S.dial.sites) X}) (A := fun X => udiag 𝒱 L' (ψ X.1)) (B := fun X => udiag 𝒱 L' (ψ (N.act (lift p.2.1) X.1)))
    (X := ulim 𝒱 fun m => ψ (S.seq p.1 1 m)) (Y := ulim 𝒱 fun m => ψ (S.seq p.1 p.2.1 m))
    (fun D f => (D.rational st flows p.1.1.2 inert legs f).elim fun X ⟨m, h⟩ =>
      ⟨⟨X, m⟩, (congrArg (fun X => D.point (ψ X)) (N.act.one_apply (mem_idelic.1 m.1).1)).symm.trans (h 1 1 (one_mem _)), h _ _ (rel _)⟩)
    (Nat.one_div_pos_of_nat (n := p.2.2))
  refine ⟨⋃ p, (P p).1, Set.countable_iUnion fun _ => Finset.countable_toSet _, ?_⟩
  filter_upwards [eventually_countable_forall.2 fun p => (P p).2.eventually_all.2 fun X _ => SmallField.eventually_mem (mem_idelic.1 X.2.1).1 S.finite X.2.2]
    with 𝔽 small D emb keeps eq x b
  have lip {x y c d ε} (a : x ∈ S.B) (b : y ∈ S.B) (h : ∀ᶠ m in atTop, dist (S.seq x c m) (S.seq y d m) ≤ ε) :
      dist (lower ψ D.deep.hat (S.seq x c)) (lower ψ D.deep.hat (S.seq y d)) ≤ ε :=
    dist_lower_le (fun _ => (flows x a).mem _ _ (Real.exp_pos _)) (fun _ => (flows y b).mem _ _ (Real.exp_pos _)) (D.deep.free h)
  refine exists_exact emb (continuous_iff_continuousAt.2 fun c => Metric.nhds_basis_closedBall.tendsto_right_iff.2 fun ε e =>
    (S.eventually_dist_le b e c).mono fun _ => lip b b) dense rel fun c m ε e => ?_
  obtain ⟨y, near⟩ := near ⟨x, b⟩ _ (half_pos e)
  obtain ⟨n, lt⟩ := exists_nat_one_div_lt (half_pos e)
  obtain ⟨X, i, one, two⟩ := h (y, ⟨c, m⟩, n) D fun t i => keeps t (Set.mem_iUnion_of_mem _ i)
  have key {Y c} (h : dist Y (lower ψ D.deep.hat (S.seq y c)) ≤ 1 / (n + 1)) : dist Y (lower ψ D.deep.hat (S.seq x c)) ≤ ε :=
    (dist_triangle_right ..).trans ((add_le_add (h.trans lt.le)
      (lip b y.1.2 (((SteinbergRankThree.Line.Theta.tendsto_pow v c⁻¹).eventually near).mono fun _ h => h _ (Real.exp_pos _)))).trans_eq (add_halves ε))
  have f := small _ X i
  exact ⟨X, ⟨f, X.2.1⟩, eq f ▸ key one, eq (𝔽.act_mem _ f) ▸ key two⟩

end SteinbergRankThree.Line
