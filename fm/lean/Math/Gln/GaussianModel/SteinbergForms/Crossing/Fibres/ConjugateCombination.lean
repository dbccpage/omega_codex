import Gln.GaussianModel.SteinbergForms.Crossing.Fibres.ArtinFrobeniusLifts
import Gln.GaussianModel.SteinbergForms.Sheets.GaloisClosure.ConjugationSymmetries
import Gln.GaussianModel.SteinbergForms.Descent.Classes.Defs
import Gln.GaussianModel.SteinbergForms.Model.FreeComposita
import Gln.GaussianModel.SteinbergForms.Sheets.GaloisClosure.DiagonalBranches
import Gln.GaussianModel.SteinbergForms.Crossing.Fibres.BlockPermutations

noncomputable section
namespace SteinbergForms.Crossing.Fibres
open GaussianFoundations GaussianFoundations.Galois Maass Filter Topology Lin.Sub Set
variable {k K K' : Lin} [Tensor k] [Tensor K] [Tensor K'] {Λ ι : Type} [Finite ι] {S U : Set Site} {ε : ℝ}

theorem map_sigma {J : Type} [Finite J] {κ : J → Type} [∀ j, Finite (κ j)] (X : ∀ j, K.Sub (κ j)) (j) : (sigma X).map (.pull (Sigma.mk j)) = X j := by
  classical
  ext v; simp only [Lin.Sub.mem_map, Lin.Sub.mem_sigma]
  refine ⟨fun ⟨u, m, e⟩ => by simpa [← e, Function.comp_def] using m j, fun m => ⟨fun p => Pi.single (M := fun j => κ j → K.M) j v p.1 p.2, fun i => ?_, by ext; simp⟩⟩
  obtain rfl | n := eq_or_ne i j
  exacts [by simpa, by simpa [n, Pi.zero_def] using zero_mem (X i)]

variable (k Λ) in
structure Expr where
  n : ℕ
  var : Fin n → Equiv.Perm Site × Λ
  rel : k.Sub (Fin n × Unit ⊕ Unit)

namespace Expr
variable (e e' : Expr k Λ) (b : SitedFieldEmbedding k K) (x : Λ → K.Sub Unit)

def args : K.Sub (Fin e.n × Unit) := .pi fun i => perm (e.var i).1 (x (e.var i).2)

def value : K.Sub Unit := (b e.rel).relImage (e.args x)

structure IsExpressionOnSites (S : Set Site) : Prop where
  rel : GaussianFoundations.On S e.rel
  var (i) : GaussianFoundations.On S (perm (e.var i).1 (x (e.var i).2))

theorem map_value (j : SitedFieldEmbedding K K') : j (e.value b x) = e.value (j.comp b) (j <| x ·) := by simp [value, args]

variable {e x} in
theorem IsExpressionOnSites.value (h : e.IsExpressionOnSites x S) : GaussianFoundations.On S (e.value b x) := Class.relImage _ (b.on h.rel) (Class.pi _ h.var)

theorem exists_inf : ∃ f : Expr k Λ, ∀ {K : Lin} [Tensor K] (b : SitedFieldEmbedding k K) x, f.value b x = e.value b x ⊓ e'.value b x := by
  refine ⟨⟨_, Fin.append e.var e'.var, e.rel.comap (.pull (Sum.map (Prod.map (Fin.castAdd _) id) id)) ⊓ e'.rel.comap (.pull (Sum.map (Prod.map (Fin.natAdd _) id) id))⟩, fun b x => ?_⟩
  ext v
  simp [value, args, Lin.Sub.Rel, Fin.forall_fin_add]
  refine ⟨fun ⟨u, ⟨a, b⟩, c, d⟩ => ⟨⟨u ∘ Prod.map (Fin.castAdd _) id, a, ?_⟩, u ∘ Prod.map (Fin.natAdd _) id, b, ?_⟩,
    fun ⟨⟨u, a, c⟩, w, b, d⟩ => ⟨fun p => Fin.append (fun i => u (i, p.2)) (fun i => w (i, p.2)) p.1, by simpa using ⟨a, b⟩, ?_, ?_⟩⟩
  all_goals first | (convert c using 1; ext (_ | _) <;> simp; done) | (convert d using 1; ext (_ | _) <;> simp)

variable {b x} in
theorem exists_near [Complete k] [Complete K] {X : K.Sub Unit} {c : SubField k} (h : (b.toPartialFieldEmb c).range.adjoin x X) (p : 0 < ε) : ∃ e : Expr k Λ, c e.rel ∧ dist X (e.value b x) < ε := by
  obtain ⟨Y, m, near⟩ := Metric.mem_closure_iff.1 ((SubField.adjoin_iff_span (X := X)).1 h) _ p
  obtain ⟨n, v, T, l, rfl⟩ := Class.adjoin_iff_pi.1 m
  obtain ⟨W, k, rfl⟩ := (PartialFieldEmb.range_apply _).1 l
  exact ⟨⟨n, v, W⟩, k, near⟩

theorem exists_off {X : K.Sub Unit} (s : S.Countable) (o : GaussianFoundations.On Sᶜ X) :
    ∃ (f : Expr k Λ) (R : Set Site), R.Countable ∧ Disjoint R S ∧ f.IsExpressionOnSites x R ∧ (∀ c : SubField k, c e.rel → c f.rel) ∧ dist X (f.value b x) = dist X (e.value b x) := by
  obtain ⟨R, r, a⟩ := exists_on e.rel
  choose V v c using fun i => exists_on (perm (e.var i).1 (x (e.var i).2))
  obtain ⟨U, u, o'⟩ := exists_on X
  obtain ⟨g, fix, off⟩ := exists_clear s (u.mono sdiff_subset) (r.union (countable_iUnion v)) disjoint_sdiff_left
  refine ⟨⟨e.n, fun i => (g * (e.var i).1, (e.var i).2), perm g e.rel⟩, _, (r.union (countable_iUnion v)).image g, off,
    ⟨GaussianFoundations.On.image (GaussianFoundations.On.mono a subset_union_left) g, fun i => ?_⟩, fun c => c.perm_mem g, ?_⟩
  · rw [perm_mul]; exact GaussianFoundations.On.image (GaussianFoundations.On.mono (c i) ((subset_iUnion V i).trans subset_union_right)) g
  rw [← (perm g).dist_eq X (e.value b x), GaussianFoundations.On.fixed (GaussianFoundations.On.inter o' o) fix]; simp [value, args, perm_mul]

end Expr

variable [Datum] {O : SteinbergRankThree.Origin} [Sheaves O.L] [Places O.L] {C : TrueCover O} [C.Large] (T : Legs.Tower C.N) (q : Quot C) {E : Lin} [Tensor E] [Complete E] [IsRich E]
  (𝔰 : Scope C E) {P : Type}

def low : SubField T.K := T.second.const.range ⊔ (T.second.old.restrict q.restricts.le).range

variable {T} in
def IsGeneric (b : SitedFieldEmbedding T.K K) (l : Filter P) (x : P → 𝔰.Coord → K.Sub Unit) : Prop := ∀ ⦃Fn : Lin⦄ [Tensor Fn] [Complete Fn] ⦃a : SitedFieldEmbedding T.K Fn⦄ ⦃β⦄,
  IsFree (T.legs.emb.comp 𝔰.incl) 𝔰.const a β → a.range ⊔ β.range = ⊤ → ∀ (m : ℕ) (p : Fin m → Equiv.Perm Site) (c : Fin m → 𝔰.Coord) Y,
    ∀ᶠ y in l, rk (.pi (fun i => perm (p i) (x y (c i))) ⊓ b Y) = rk (.pi (fun i => perm (p i) (β (𝔰.coord (c i)))) ⊓ a Y)

theorem exists_free [Complete k] (i : SitedFieldEmbedding E k) : ∃ (Fn : Lin) (_ : Tensor Fn) (_ : Complete Fn) (a : SitedFieldEmbedding k Fn) (β : _), IsFree i 𝔰.const a β ∧ a.range ⊔ β.range = ⊤ := by
  obtain ⟨_, 𝒰, x, e⟩ := 𝔰.functions.enough
  obtain ⟨Ω, _, _, a, β, h⟩ : ∃ (Ω : Lin) (_ : Tensor Ω) (_ : Complete Ω) (a : SitedFieldEmbedding k Ω) (β : _), IsFree i 𝔰.const a β :=
    ⟨_, _, inferInstance, _, _, (IsFree.map_iff (udiag (hyperfilter ℕ) _)).2 (IsFree.upow i (c := 𝔰.const) x fun X => congr($e X))⟩
  let R := a.range ⊔ β.range
  have f {L : Lin} [Tensor L] [Complete L] (j : SitedFieldEmbedding L Ω) (l : j.range ≤ R) : ∃ j', R.incl.comp j' = j :=
    ⟨j.codRestrict R fun _ _ X => l (j.range_self X), SitedFieldEmbedding.ext fun _ _ _ => SitedFieldEmbedding.incl_codRestrict ..⟩
  obtain ⟨a', u⟩ := f a le_sup_left
  obtain ⟨β', v⟩ := f β le_sup_right
  refine ⟨_, _, inferInstance, a', β', (IsFree.map_iff R.incl).1 (by rwa [u, v]), top_unique fun _ _ X _ => ?_⟩
  have : R ≤ (R.incl.toPartialFieldEmb (a'.range ⊔ β'.range)).range := sup_le
    (a.range_le.2 fun _ _ X => (PartialFieldEmb.range_apply _).2 ⟨_, le_sup_left (a := a'.range) (a'.range_self X), congr($u X)⟩)
    (β.range_le.2 fun _ _ X => (PartialFieldEmb.range_apply _).2 ⟨_, le_sup_right (b := β'.range) (β'.range_self X), congr($v X)⟩)
  obtain ⟨Y, m, e⟩ := (PartialFieldEmb.range_apply _).1 (this (R.incl_mem X))
  exact R.incl.eq_iff.1 e ▸ m

theorem exists_mix_const (Y : T.K.Sub ι) {R : Set Site} (r : R.Countable) (p : 0 < ε) [Complete K] {a : SitedFieldEmbedding T.K K} {β} (h : IsFree (T.legs.emb.comp 𝔰.incl) 𝔰.const a β) :
    ∃ (α : Type) (_ : Fintype α) (Q : Partition T.K α) (τ : α → C.Z) (B : _), Q.In (On Rᶜ) ∧ (∀ i, q.f (τ i) = 1 ∧ ((1, τ i), 1) ∈ 𝔰.Sym) ∧
      (a.toPartialFieldEmb (low T q)).range.adjoin (β <| 𝔰.coord ·) B ∧ dist (a (Q.mix fun i => T.second.act (τ i) Y)) B < ε := by
  set k := (a.toPartialFieldEmb (low T q)).range.adjoin (β <| 𝔰.coord ·)
  have mem {ι : Type} [Finite ι] {X : T.K.Sub ι} (m : low T q X) : k (a X) := SubField.le_adjoin _ _ ((PartialFieldEmb.range_apply _).2 ⟨X, m, rfl⟩)
  have const ⦃ι : Type⦄ [Finite ι] (X : T.K₁.Sub ι) := mem (le_sup_left (a := T.second.const.range) (T.second.const.range_self X))
  have old (ι : Type) [Finite ι] (X : O.L.Sub ι) (m : q.N.field X) : k ((T.legs.map a).snd X) :=
    mem (le_sup_right (a := T.second.const.range) ((PartialFieldEmb.range_apply _).2 ⟨X, m, rfl⟩))
  have all : ⊤ ≤ SubField.preimage a (k ⊔ (T.legs.map a).snd.range) := T.second.generate ▸ sup_le ((SitedFieldEmbedding.range_le _).2 fun _ _ X => le_sup_left (a := k) (const X))
    ((PartialFieldEmb.range_le _).2 fun _ _ X m => le_sup_right (a := k) ((PartialFieldEmb.range_apply _).2 ⟨X, m, rfl⟩))
  have rich := (a.comp T.second.const).rich_range
  have le : (a.comp T.second.const).range ≤ k := (SitedFieldEmbedding.range_le _).2 const
  have map {A B : Lin} [Tensor A] [Complete A] [IsRich A] [Tensor B] [Complete B] {c : SitedFieldEmbedding A B} (o : ⊤ ≤ Maass.old c.range) (σ : SitedFieldEmbedding B K) {ι : Type} [Finite ι]
      (X : B.Sub ι) : Maass.old (σ.comp c).range (σ X) :=
    (show (σ.comp c).range = c.range.image σ by ext; simp) ▸ (c.rich_range.exchangeable_image_iff σ).2 (o trivial)
  have first {ι : Type} [Finite ι] (X : T.K.Sub ι) := map (Sheets.Sheet.Below.top_le_from_base_const_range T.second) a X
  have small : k ≤ Maass.old (a.comp T.second.const).range := SubField.adjoin_le.2 ⟨(PartialFieldEmb.range_le _).2 fun _ _ X _ => first X, fun _ =>
    auxiliary_comparison ((SitedFieldEmbedding.range_le _).2 fun _ _ Y => by rw [SitedFieldEmbedding.comp_apply, h.agree]; exact first _) (map (𝔰.const.rich_range.swaps_iff_le_exchangeable.1 𝔰.swaps) β _)⟩
  obtain ⟨α, _, Q, τ, σ, B, H, m, d⟩ := Sheets.exists_mix (x := (T.legs.map a).snd) (fun _ _ _ m => old _ _ (q.N.le m))
    ⟨rich.packings.mono le, (rich.swaps_iff_le_exchangeable.2 small).mono le le_rfl⟩ (all (X := Y) trivial) r p
  choose X _ e using fun i => (PartialFieldEmb.range_apply _).1 (H i).1
  replace e (i) : a (T.second.old (X i)) = Q i := e i
  refine ⟨α, _, ⟨(T.second.old <| X ·), a.eq_iff.1 (by simpa [a.map_finsetSup, e] using Q.sup_eq), by simpa [← e] using Q.sum_rk⟩, τ, B,
    fun i => a.on_iff.1 (e i ▸ (H i).2.1), fun i => ⟨(H i).2.2.eq_one q.restricts old, ((H i).2.2.exists_sym (j := β) (fun X => (h.agree X).trans ?_)
      ((PartialFieldEmb.range_le _).2 fun _ _ _ _ => const _) fun _ => by simp [k]).1⟩, m, ?_⟩
  · exact (legs C.N).ext ((a.comp T.legs.emb).toPartialFieldEmb ⊤) ((T.legs.map a).emb.toPartialFieldEmb ⊤) le_top le_top (fun _ _ _ m => by simp [m]) (by simp)
  have (i : α) : a.comp (T.second.act (τ i)) = (σ i).after a fun _ _ _ => all trivial := emb_ext T.second (fun _ _ X => (congrArg (a ·) (T.second.act_const _ X)).trans ((H i).2.2.fix (const X)).symm)
    fun _ _ X m => (congrArg (a ·) (T.second.act_original _ m)).trans ((H i).2.2.act m).symm
  convert d using 2
  rw [Partition.map_mix]; simp only [Partition.mix]; congr! 3 with i
  exacts [congr($(this i) Y), congr(Lin.Sub.pow ι $(e i))]

variable {T 𝔰}

theorem IsGeneric.dist_eq {b : SitedFieldEmbedding T.K K} {l : Filter P} {x} (g : IsGeneric 𝔰 b l x) [Complete K'] {a : SitedFieldEmbedding T.K K'} {β} (h : IsFree (T.legs.emb.comp 𝔰.incl) 𝔰.const a β)
    (gen : a.range ⊔ β.range = ⊤) (e e' : Expr T.K 𝔰.Coord) :
    ∀ᶠ y in l, dist (e.value b (x y)) (e'.value b (x y)) = dist (e.value a (β <| 𝔰.coord ·)) (e'.value a (β <| 𝔰.coord ·)) := by
  have r (e : Expr T.K 𝔰.Coord) : ∀ᶠ y in l, rk (e.value b (x y)) = rk (e.value a (β <| 𝔰.coord ·)) := by
    have := g h gen _ (e.var · |>.1) (e.var · |>.2)
    filter_upwards [this (e.rel.map .fst), this (e.rel.comap .inl)] with y u v
    simp only [Expr.value, Expr.args, rk_relImage, ← Hom.map_map, ← Hom.map_comap, Emb.rk_eq, u, v]
  obtain ⟨f, k⟩ := e.exists_inf e'
  filter_upwards [r e, r e', r f] with y u v w
  simp only [k] at w
  simp only [dist_eq_two_mul_excess, excess_eq_rank_sub_rank_inf₂, u, v, w]

variable [Complete k] [Complete K'] {J : Type} [Fintype J]

theorem exists_mix {a : SitedFieldEmbedding k K'} {β : SitedFieldEmbedding 𝔰.Far K'} (gen : a.range.adjoin (β <| 𝔰.coord ·) = ⊤) (u : SitedFieldEmbedding k T.K) {A : J → K'.Sub Unit} {R : Set Site} (r : R.Countable)
    (s : S.Countable) (clear : ∀ j, On Sᶜ (A j)) (p : 0 < ε) :
    ∃ (α : Type) (_ : Fintype α) (Q : Partition T.K α) (τ : α → C.Z) (e : J → Expr T.K 𝔰.Coord), Q.In (On Rᶜ) ∧ (∀ i, q.f (τ i) = 1 ∧ ((1, τ i), 1) ∈ 𝔰.Sym) ∧
      (∀ j, low T q (e j).rel ∧ ∃ V : Set Site, V.Countable ∧ Disjoint V S ∧ (e j).IsExpressionOnSites 𝔰.coord V) ∧
        ∀ ⦃K : Lin⦄ [Tensor K] ⦃P : Type⦄ ⦃b : SitedFieldEmbedding T.K K⦄ ⦃l : Filter P⦄ ⦃x⦄, IsGeneric 𝔰 b l x → ∀ᶠ y in l, ∀ ψ : α → SitedFieldEmbedding K' K,
          (∀ i, (ψ i).comp a = b.comp (.comp (T.second.act (τ i)) u)) → (∀ i c, ψ i (β (𝔰.coord c)) = x y c) →
            ∀ j, dist ((Q.image b.toEmb).mix (ψ · (A j))) ((e j).value b (x y)) ≤ ε := by
  obtain ⟨U, c, o⟩ := HasLim.exists_on A
  have δ : 0 < ε / 3 := by positivity
  have (j : J) : ∃ (e : Expr k 𝔰.Coord) (V : Set Site), V.Countable ∧ Disjoint V S ∧ e.IsExpressionOnSites (β <| 𝔰.coord ·) V ∧ dist (A j) (e.value a (β <| 𝔰.coord ·)) < ε / 3 :=
    let ⟨e, _, lt⟩ := Expr.exists_near (b := a) (c := ⊤) (gen.ge (X := A j) trivial) δ
    let ⟨e, V, v, d, o, _, eq⟩ := e.exists_off a _ s (clear j); ⟨e, V, v, d, o, eq.trans_lt lt⟩
  choose e V v apart on near using this
  have var (j i) : On (V j) (perm ((e j).var i).1 (𝔰.coord ((e j).var i).2)) := β.on_iff.1 (by simpa using (on j).var i)
  obtain ⟨Fn, _, _, a', β', free, all⟩ := exists_free 𝔰 (T.legs.emb.comp 𝔰.incl)
  obtain ⟨α, _, Q, τ, B, off, sym, mem, lt⟩ := exists_mix_const T q 𝔰 (sigma fun j => u (e j).rel) ((r.union c).union (s.union (countable_iUnion v))) δ free
  have Off {L : Lin} [Tensor L] (b : SitedFieldEmbedding T.K L) {ι : Type} [Finite ι] {X : L.Sub ι} (o : On (⋃ j, V j) X) : (Q.image b.toEmb).Off X :=
    Partition.In.off_compl (b.on <| off ·) (On.mono o fun _ m => .inr (.inr m))
  have rel (i j) : On (⋃ j, V j) (T.second.act (τ i) (u (e j).rel)) := SitedFieldEmbedding.on _ (u.on (On.mono (on j).rel (subset_iUnion V j)))
  let f (j) : Expr T.K 𝔰.Coord := ⟨_, (e j).var, Q.mix fun i => T.second.act (τ i) (u (e j).rel)⟩
  have (j : J) : ∃ g : Expr T.K 𝔰.Coord, (low T q g.rel ∧ ∃ V : Set Site, V.Countable ∧ Disjoint V S ∧ g.IsExpressionOnSites 𝔰.coord V) ∧
      dist ((f j).value a' (β' <| 𝔰.coord ·)) (g.value a' (β' <| 𝔰.coord ·)) ≤ ε / 3 + ε / 3 := by
    obtain ⟨g, m, near⟩ := Expr.exists_near (X := (B.map (.pull (Sigma.mk j))).relImage ((f j).args (β' <| 𝔰.coord ·)))
      (Class.relImage _ (Class.map _ mem) (Class.pi _ fun _ => SubField.perm_mem _ _ (by simp))) δ
    have out := (apart j).subset_compl_right
    obtain ⟨g', V', v', d, o, low, eq⟩ := g.exists_off a' (β' <| 𝔰.coord ·) s (Expr.IsExpressionOnSites.value (e := f j) (x := (β' <| 𝔰.coord ·)) a'
      ⟨Class.finsetSup _ fun i _ => Class.inf _ (SitedFieldEmbedding.on _ (u.on (On.mono (on j).rel out))) (Class.pow _ (On.mono (off i) (compl_subset_compl.2 fun _ m => .inr (.inl m)))),
        fun i => by simpa using β'.on (On.mono (var j i) out)⟩)
    refine ⟨g', ⟨low _ m, V', v', d, o.rel, fun i => β'.on_iff.1 (by simpa using o.var i)⟩, eq.trans_le ((dist_triangle ..).trans (add_le_add ?_ near.le))⟩
    grw [Expr.value, dist_relImage, dist_self, add_zero, ← lt, ← dist_map_le (.pull (Sigma.mk j)) _ B]
    rw [← Hom.map_map, ← Q.mix_map _ fun i => Off (.id _) (by simpa using Class.sigma _ (rel i))]; simp [f, map_sigma]
  choose g good close using this
  refine ⟨α, _, Q, τ, g, fun i => On.mono (off i) (compl_subset_compl.2 fun _ m => .inl (.inl m)), sym, good, fun K _ P b l x generic => ?_⟩
  filter_upwards [eventually_all.2 fun j => generic.dist_eq free all (f j) (g j)] with y eq ψ const coord j
  suffices dist ((Q.image b.toEmb).mix (ψ · (A j))) ((f j).value b (x y)) ≤ ε / 3 by grw [dist_triangle _ ((f j).value b (x y)), eq, close, this]; linarith
  have up {X : K'.Sub Unit} (o : On (V j) X) (i) := Off b ((ψ i).on (On.mono o (subset_iUnion V j)))
  convert (Q.image b.toEmb).dist_mix_le (fun i => Partition.In.off_compl (b.on <| off ·) ((ψ i).on (On.mono (o j) fun _ m => .inl (.inr m)))) (up ((on j).value a)) fun i => ((ψ i).dist_eq ..).trans_le (near j).le using 2
  obtain ⟨i, -⟩ := Finset.nonempty_of_sum_ne_zero (Q.sum_rk.trans_ne one_ne_zero)
  have args : (Q.image b.toEmb).Off (((e j).args (x y)).comap (.fst : GaussianFoundations.Mat (_ ⊕ Unit) _)) := Class.comap _ (Class.pi _ fun n => by simpa [coord] using up ((on j).var n) i)
  simp only [Expr.map_value, const, coord]
  simp only [Expr.value, relImage, SitedFieldEmbedding.comp_apply]
  rw [Partition.mix_map _ _ fun i => Class.inf _ args (Off b (b.on (rel i j))), Partition.mix_inf, Partition.mix_const _ args, ← Partition.map_mix]; rfl

end SteinbergForms.Crossing.Fibres
