import Gln.GaussianModel.SteinbergForms.Crossing.Fibres.ConjugateCombination
import Gln.GaussianModel.SteinbergForms.Crossing.Fibres.PackedFamilies
import Gln.GaussianModel.SteinbergForms.Crossing.Fibres.Defs

noncomputable section
namespace SteinbergForms.Crossing.Fibres
open GaussianFoundations GaussianFoundations.Galois Maass RankTwoForms Filter Topology Lin.Sub SteinbergForms.Filling Set

theorem row_eq {K : Lin} {ι κ : Type} [Finite ι] [Finite κ] (V : K.Sub κ) (X : K.Sub ι) (f : GaussianFoundations.Mat (ι ⊕ Unit) κ) :
    ((V ⊔ (X.map .inl).map f).map .inl ⊔ (⊤ : K.Sub Unit).map (.pair (-f.comp .inr) 1)).comap .inr = (V.comap f).relImage X := by
  have e (u : ι → K.M) (x : Unit → K.M) : f.app (Sum.elim u x) = f.app (Sum.elim u 0) + f.app (Sum.elim 0 x) := by rw [← map_add]; congr 1; ext (_ | _) <;> simp
  ext x
  trans f.app (Sum.elim 0 x) ∈ V ⊔ (X.map .inl).map f
  · generalize V ⊔ _ = W
    simp [Lin.Sub.mem_sup, ← Sum.elim_add_add, Sum.elim_eq_iff, add_neg_eq_zero]
  simp only [Lin.Sub.mem_sup, Lin.Sub.mem_map, mem_relImage, Lin.Sub.Rel, Lin.Sub.mem_comap]
  have n (u : ι → K.M) : f.app (Sum.elim (-u) 0) = -f.app (Sum.elim u 0) := by rw [← map_neg]; congr 1; ext (_ | _) <;> simp
  refine ⟨?_, fun ⟨u, a, b⟩ => ⟨_, b, _, ⟨_, ⟨_, neg_mem a, rfl⟩, rfl⟩, by simp [e u x, n]⟩⟩
  rintro ⟨v, a, _, ⟨_, ⟨u, b, rfl⟩, rfl⟩, h⟩
  exact ⟨_, neg_mem b, by simpa [e (-u) x, n, ← h]⟩

variable [Datum] {O : SteinbergRankThree.Origin} [Sheaves O.L] [Places O.L] {C : TrueCover O} [C.Large] {T : SteinbergForms.Legs.Tower C.N} {q : Quot C} {E : Lin} [Tensor E] [Complete E] [IsRich E]
  {𝔰 : Scope C E} {ε : ℝ} {R U : Set Site}

abbrev relabel (s : 𝔰.Sym) (c : 𝔰.Coord) : 𝔰.Coord := (c.1, (⟨s.1.2, Scope.Sym.unit s⟩ : CM.units)⁻¹ * c.2.1, c.2.2 + C.Z.pos s.1.1.1)

theorem le_range_act {H : Type} [Group H] [TopologicalSpace H] {K L : Lin} [Tensor K] [Complete K] [Tensor L] (ρ : Action H K) (g) (a : SitedFieldEmbedding K L) :
    a.range ≤ (a.comp (ρ g)).range := a.range_le.2 fun _ _ X => (SitedFieldEmbedding.range_apply _).2 ⟨ρ g⁻¹ X, by simp⟩

theorem IsGeneric.twist {K : Lin} [Tensor K] {P : Type} {b : SitedFieldEmbedding T.K K} {l : Filter P} {x} (h : IsGeneric 𝔰 b l x) (s : 𝔰.Sym) (one : s.1.1.1 = 1) :
    IsGeneric 𝔰 (b.comp (T.second.act s.1.1.2)) l (x · ∘ relabel s) := fun Fn _ _ a β free gen m p c Y => by
  have k := isFree_act free s⁻¹
  have e {ι : Type} [Finite ι] (X : E.Sub ι) : T.second.act s.1.1.2⁻¹ (T.legs.emb (𝔰.incl X)) = T.legs.emb (𝔰.incl (𝔰.base s⁻¹.1.1 X)) := by
    rw [act_legs, 𝔰.incl_base]; congr; simp [one]
  have := h (a := a.comp (T.second.act s.1.1.2⁻¹)) (β := β.comp (𝔰.act s⁻¹)) ⟨fun X => (k.agree X).trans (congrArg (a ·) (e X).symm), fun A t _ p => by
    classical
    exact (k.imitate A (t.image (T.second.act s.1.1.2⁻¹ ·)) p).imp fun X h Z m => by
      simpa only [SitedFieldEmbedding.comp_apply, ← e, Emb.excess_hom_eq] using h _ (Finset.mem_image_of_mem _ m)⟩
    (top_unique (gen.ge.trans (sup_le_sup (le_range_act ..) (le_range_act ..)))) m p (relabel s ∘ c) (T.second.act s.1.1.2 Y)
  simp only [Function.comp, relabel, ← 𝔰.act_coord] at this
  simpa [-Scope.act_coord] using this

theorem low_act (z) : low T q ≤ (low T q).preimage (T.second.act z) :=
  sup_le ((SitedFieldEmbedding.range_le _).2 fun _ _ X => SubField.sup_left (by simp)) ((PartialFieldEmb.range_le _).2 fun _ _ X m => SubField.sup_right ((PartialFieldEmb.range_apply _).2
    ⟨_, q.N.act.mem (q.f.1 z) m, (congrArg (T.second.old ·) (q.restricts.act_eq z m)).trans (T.second.act_original z (q.restricts.le m)).symm⟩))

variable [SteinbergRankThree.Datum] {K : Fin 2 → Lin} [∀ i, Tensor (K i)] [∀ i, ValuedField (K i)] {Y : ∀ i, Fibre n (K i)} {𝒜 : Annulus Y} {b : ∀ i, SitedFieldEmbedding T.K (K i)}
  {x : ∀ i, (Y i).Pt → 𝔰.Coord → (K i).Sub Unit}

variable (q 𝒜 R b x) in
structure Link : Prop where
  packs : Packs 𝒜
  countable : R.Countable
  generic (i) : IsGeneric 𝔰 (b i) (Y i).gauss.mean.ae (x i)
  on {S c} : On S (𝔰.coord c) → ∀ i y, On S (x i y c)
  coord (c) : ∃ U : Set Site, U.Countable ∧ ∀ π : Equiv.Perm Site, Disjoint (π '' U) R → Shares 𝒜 fun i y => perm π (x i y c)
  low {ι : Type} [Fintype ι] {X : T.K.Sub ι} : low T q X → On Rᶜ X → ∀ ε > 0, ∃ (κ : Type) (_ : Fintype κ) (f : GaussianFoundations.Mat ι κ) (V : ∀ i, (K i).Sub κ),
    Shares 𝒜 (fun i _ => V i) ∧ ∀ i, dist ((V i).comap f) (b i X) ≤ ε

namespace Link
variable (h : Link q R 𝒜 b x)
include h

theorem mono (l : R ⊆ U) (c : U.Countable) : Link q U 𝒜 b x := ⟨h.packs, c, h.generic, h.on,
  fun c => (h.coord c).imp fun _ => .imp_right fun k π d => k π (d.mono_right l), fun m o => h.low m (On.mono o (compl_subset_compl.2 l))⟩

theorem twist (s : 𝔰.Sym) (one : s.1.1.1 = 1) : Link q R 𝒜 (b · |>.comp (T.second.act s.1.1.2)) (x · · ∘ relabel s) :=
  ⟨h.packs, h.countable, (h.generic · |>.twist s one), fun o => h.on (𝔰.act_coord s _ ▸ SitedFieldEmbedding.on _ o), fun _ => h.coord _,
    fun m o => h.low (low_act _ m) (SitedFieldEmbedding.on _ o)⟩

theorem shares {π c} (o : On U (perm π (𝔰.coord c))) (u : U.Countable) (d : Disjoint U R) : Shares 𝒜 fun i y => perm π (x i y c) := by
  obtain ⟨V, v, k⟩ := h.coord c
  obtain ⟨g, fix, off⟩ := exists_clear h.countable u (v.image π) d
  simpa only [perm_mul, fun i y => On.fixed (on_perm.2 (h.on (on_perm.1 o) i y)) fix] using k (g * π) (by rwa [Equiv.Perm.coe_mul, image_comp])

theorem meets {e : Expr T.K 𝔰.Coord} (m : Fibres.low T q e.rel) (u : U.Countable) (d : Disjoint U R) (o : e.IsExpressionOnSites 𝔰.coord U) {A : ∀ i, (Y i).Pt → (K i).Sub Unit}
    [∀ i, HasLim (A i)] (p : 0 < ε) (near : ∀ i, ∀ᶠ y in (Y i).gauss.mean.ae, dist (A i y) (e.value (b i) (x i y)) ≤ ε) : 𝒜.Meets A (ε + ε) := by
  obtain ⟨κ, _, f, V, s, k⟩ := h.low m (On.mono o.rel d.subset_compl_right) ε p
  have args (i y) : On U (e.args (x i y)) := Class.pi _ fun j => on_perm.2 (h.on (on_perm.1 (o.var j)) i y)
  have (i : Fin 2) : HasLim fun y => e.args (x i y) := .of_on u (args i)
  refine Shares.meets (V := fun i y => (V i ⊔ ((e.args (x i y)).map .inl).map f).map .inl ⊔ (⊤ : Lin.Sub _ Unit).map (.pair (-f.comp .inr) 1))
    (((s.sup (((Shares.pi fun j => h.shares (o.var j) u d).mapInt _).mapInt _)).mapInt _).sup (Shares.top.mapInt _)) h.packs
    fun i =>
      (Weight.mono_ae _ (g := fun _ => ε + ε) ((near i).mono fun y l => ?_)).trans (by simp)
  rw [row_eq, dist_comm]
  exact (dist_triangle_right ..).trans (add_le_add l ((dist_relImage ..).trans (by simpa using k i)))

end Link
end SteinbergForms.Crossing.Fibres
