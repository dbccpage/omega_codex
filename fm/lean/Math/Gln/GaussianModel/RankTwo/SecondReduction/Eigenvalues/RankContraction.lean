import Gln.GaussianModel.RankTwo.SecondReduction.Eigenvalues.OperatorRings
import Gln.GaussianModel.RankTwo.SecondReduction.Eigenvalues.PoleLengths
import Gln.GaussianModel.MaassForms.RichFields.CauchyCriterion
import Gln.GaussianModel.MaassForms.RichFields.Specialisation

noncomputable section
namespace RankTwoForms.Eigen
open GaussianFoundations GaussianFoundations.Galois Maass Lin.Sub ValuedField Equiv Topology
open scoped ENNReal

variable {Ω K : Lin} [Tensor Ω] [Tensor K] {ι κ α : Type} [Finite ι] [Finite κ] [Finite α] {S T U : Set Site}

theorem exists_perm_into (s : S.Countable) (u : U.Countable) (t : T.Infinite) (d : Disjoint S T) : ∃ k : Perm Site, (∀ x ∈ S, k x = x) ∧ ∀ x ∈ U \ S, k x ∈ T := by
  have := (u.mono (Set.sdiff_subset (t := S))).to_subtype
  obtain ⟨f, i⟩ := Countable.exists_injective_nat ↥(U \ S)
  obtain ⟨g, e⟩ := Site.exists_perm (u := fun x : ↥(U \ S) => x.1) (v := fun x => (t.natEmbedding _ (f x)).1) (by simp only [Subtype.val_inj, EmbeddingLike.apply_eq_iff_eq, i.eq_iff, implies_true])
  have m x (h : x ∈ U \ S) : g x ∈ T := e ⟨x, h⟩ ▸ Subtype.prop _
  obtain ⟨k, p, q⟩ := Site.exists_glue₂ s (u.mono Set.sdiff_subset) 1 g Set.disjoint_sdiff_right (by simpa using d.mono_right (Set.image_subset_iff.2 m))
  exact ⟨k, p, fun x h => q x h ▸ m x h⟩

theorem exists_mapsTo (u : U.Countable) (t : T.Infinite) : ∃ k : Perm Site, Set.MapsTo k U T :=
  (exists_perm_into Set.countable_empty u t (by simp)).imp fun _ h x m => h.2 x ⟨m, id⟩

variable (Ω K) in
abbrev Pairs := ∀ (ι : Type) [Finite ι], Set (Ω.Sub ι × K.Sub ι)

structure Contracts (P : Pairs Ω K) : Prop where
  rk_eq {ι : Type} [Finite ι] {p} : p ∈ P ι → rk p.2 = rk p.1
  excessMapLe₂ {ι κ : Type} [Finite ι] [Finite κ] (f : Mat ι κ) {p q} : p ∈ P ι → q ∈ P κ → exc (p.2.map f) q.2 ≤ exc (p.1.map f) q.1

abbrev Pairs.close (P : Pairs Ω K) : Pairs Ω K := fun ι _ => closure (P ι)

def Pairs.saturate (P : Pairs Ω K) (S : Set Site) : Pairs Ω K := fun ι _ =>
  {p | ∃ U : Set Site, U.Finite ∧ On U p.1 ∧ On U p.2 ∧ ∀ k : Perm Site, Set.MapsTo k U S → (perm k p.1, perm k p.2) ∈ P ι}

variable {P : Pairs Ω K} {X Y : Ω.Sub ι} {X' Y' : K.Sub ι}

theorem saturate_perm (g) (h : (X, X') ∈ P.saturate S ι) : (perm g X, perm g X') ∈ P.saturate S ι :=
  let ⟨_, f, x, y, h⟩ := h; ⟨_, f.image g, On.image x g, On.image y g, fun k m => by simpa only [perm_mul] using h (k * g) fun t n => m ⟨t, n, rfl⟩⟩

namespace Contracts
variable (h : Contracts P)
include h

theorem excess_le_of_mem (x : (X, X') ∈ P ι) (y : (Y, Y') ∈ P ι) : exc X' Y' ≤ exc X Y := by simpa using h.excessMapLe₂ 1 x y

theorem dist_le (x : (X, X') ∈ P ι) (y : (Y, Y') ∈ P ι) : dist X' Y' ≤ dist X Y := by simpa only [dist_eq_excess_add_excess] using add_le_add (h.excess_le_of_mem x y) (h.excess_le_of_mem y x)

theorem unique (x : (X, X') ∈ P ι) (y : (X, Y') ∈ P ι) : X' = Y' := by simpa using h.dist_le x y

theorem close : Contracts P.close where
  rk_eq {ι _ _} m := closure_minimal (t := {p : Ω.Sub ι × K.Sub ι | rk p.2 = rk p.1}) (fun _ => h.rk_eq) (isClosed_eq (by fun_prop) (by fun_prop)) m
  excessMapLe₂ {ι κ _ _} f _ _ x y := sub_nonpos.1 <| isClosed_Iic.closure_subset <| map_mem_closure₂ (u := Set.Iic 0)
    (f := fun (p : Ω.Sub ι × K.Sub ι) (q : Ω.Sub κ × K.Sub κ) => exc (p.2.map f) q.2 - exc (p.1.map f) q.1) (by fun_prop) x y fun _ x _ y => sub_nonpos.2 (h.excessMapLe₂ f x y)

theorem saturate (inf : S.Infinite) : Contracts (P.saturate S) where
  rk_eq := fun ⟨_, f, _, _, m⟩ => let ⟨k, t⟩ := exists_mapsTo f.countable inf; by simpa using h.rk_eq (m k t)
  excessMapLe₂ f := fun ⟨_, u, _, _, m⟩ ⟨_, v, _, _, n⟩ => by
    obtain ⟨k, t⟩ := exists_mapsTo (u.union v).countable inf
    simpa only [← Hom.map_map, Emb.excess_hom_eq] using h.excessMapLe₂ f (m k (Set.mapsTo_union.1 t).1) (n k (Set.mapsTo_union.1 t).2)

theorem exists_tendsto [Complete K] {B : ℕ → Ω.Sub ι} {B' : ℕ → K.Sub ι} (m : ∀ n, (B n, B' n) ∈ P ι) (l : Filter.Tendsto B .atTop (𝓝 X)) :
    ∃ X', Filter.Tendsto B' .atTop (𝓝 X') :=
  (exists_tendsto_of_dist_le_add (tendsto_iff_dist_tendsto_zero.1 l) fun a b => (h.dist_le (m a) (m b)).trans (dist_triangle_right ..)).imp fun _ => And.left

theorem exists_close [Complete K] {Q : Class Ω} (m : ∀ X : Ω.Sub ι, Q X → ∃ X', (X, X') ∈ P ι) (x : Q.closure X) : ∃ X', (X, X') ∈ P.close ι := by
  obtain ⟨B, b, l⟩ := Class.closure_iff_seq.1 x
  choose B' m using fun n => m _ (b n)
  exact (h.exists_tendsto m l).imp fun _ k => mem_closure_of_tendsto (l.prodMk_nhds k) (.of_forall m)

theorem exists_point [Complete K] {F : SubField Ω} {Q : Class Ω} (inf : S.Infinite) (dense : ∀ {ι : Type} [Finite ι] {X : Ω.Sub ι}, F X → ∃ k, Q.closure (perm k X))
    (m : ∀ {ι : Type} [Finite ι] (X : Ω.Sub ι), Q X → ∃ X', (X, X') ∈ P.saturate S ι) :
    ∃ ψ : Maass.PPoint F K, ∀ {ι : Type} [Finite ι] {X : Ω.Sub ι}, F X → (X, ψ X) ∈ (P.saturate S).close ι := by
  replace h := h.saturate inf
  have copy {ι : Type} [Finite ι] (g) {X X'} (m : (X, X') ∈ (P.saturate S).close ι) : (perm g X, perm g X') ∈ (P.saturate S).close ι :=
    map_mem_closure (f := fun p : Ω.Sub ι × K.Sub ι => (perm g p.1, perm g p.2)) (by fun_prop) m fun _ => saturate_perm g
  have ex {ι : Type} [Finite ι] (X : Ω.Sub ι) : ∃ X', F X → (X, X') ∈ (P.saturate S).close ι := by
    by_cases x : F X; swap; · exact ⟨⊥, fun m => (x m).elim⟩
    obtain ⟨k, x⟩ := dense x
    obtain ⟨X', x⟩ := h.exists_close m x
    exact ⟨perm k⁻¹ X', fun _ => by simpa only [perm_inv_perm] using copy k⁻¹ x⟩
  choose ψ m using @ex
  exact ⟨⟨⟨ψ, fun x => h.close.rk_eq (m _ x), fun x y l => map_le_iff.1 (excess_eq_zero₂.1
    (((h.close.excessMapLe₂ _ (m _ x) (m _ y)).trans (excess_eq_zero₂.2 (map_le_iff.2 l)).le).antisymm (exc_nonneg ..)))⟩,
    fun g _ x => h.close.unique (m _ (F.perm_mem g x)) (copy g (m _ x))⟩, m _⟩

end Contracts

def ranges (φ : OpHom Ω K) : Pairs Ω K := fun ι _ => {p | ∃ (e : Ω.Map ι ι) (e' : _), φ.Rel e e' ∧ e.comp e = e ∧ e.range = p.1 ∧ e'.range = p.2}

variable {φ : OpHom Ω K}

omit [Tensor Ω] [Tensor K] in
theorem idempotent {e : Ω.Map ι ι} {e'} (r : φ.Rel e e') (i : e.comp e = e) : e'.comp e' = e' := φ.unique (φ.comp r r) (by rwa [i])

omit [Tensor Ω] in
theorem range_eq_ker {e : Ω.Map ι ι} (i : e.comp e = e) : e.range = (1 - e).ker := by
  ext x; simpa [sub_eq_zero] using ⟨fun ⟨y, h⟩ => h ▸ congr($i y).symm, fun h => ⟨x, h.symm⟩⟩

section
omit [Tensor Ω] [Tensor K]

theorem ranges_of {u : Ω.Map κ ι} {v : Ω.Map ι κ} {u' v'} (r : φ.Rel u u') (s : φ.Rel v v') (e : ∀ x, u (v (u x)) = u x) (x : u.range = X) (y : u'.range = X') :
    (X, X') ∈ ranges φ ι := by
  have k {L : Lin} {u : L.Map κ ι} {v : L.Map ι κ} (e : u.comp (v.comp u) = u) : (u.comp v).range = u.range := by
    ext; simpa using ⟨fun ⟨_, h⟩ => ⟨_, h⟩, fun ⟨x, h⟩ => ⟨u x, congr($e x).trans h⟩⟩
  have e' : u.comp (v.comp u) = u := Lin.Map.ext e
  exact ⟨_, _, φ.comp r s, Lin.Map.ext fun _ => e _, (k e').trans x, (k (φ.unique (φ.comp r (φ.comp s r)) (by rwa [e']))).trans y⟩

theorem ranges_graph {a : Ω.Map ι κ} {b} (r : φ.Rel a b) : (a.graph, b.graph) ∈ ranges φ _ :=
  have e {L : Lin} (b : L.Map ι κ) : (Lin.Map.pair 1 b).range = b.graph := by
    ext v; simp only [Lin.Map.mem_image, Lin.Map.mem_graph]
    exact ⟨by rintro ⟨x, -, rfl⟩; simp, fun e => ⟨fun i => v (.inl i), by simp, by ext (_ | _) <;> simp [e]⟩⟩
  ranges_of (φ.pair .one r) (φ.ofMat .fst) (by simp) (e a) (e b)

theorem ranges_reindex (k : ι ≃ κ) (h : (X, X') ∈ ranges φ ι) : (X.reindex k, X'.reindex k) ∈ ranges φ κ := by
  obtain ⟨e, e', r, i, rfl, rfl⟩ := h
  have (x : ι → Ω.M) : e (e x) = e x := congr($i x)
  exact ranges_of (φ.comp (φ.ofMat (.pull k.symm)) r) (φ.ofMat (.pull k)) (by simp [this]) (by simp [reindex_eq_map]) (by simp [reindex_eq_map])

theorem ranges_sigma {s : α → Type} [∀ a, Finite (s a)] {X : ∀ a, Ω.Sub (s a)} {X' : ∀ a, K.Sub (s a)} (h : ∀ a, (X a, X' a) ∈ ranges φ (s a)) :
    (sigma X, sigma X') ∈ ranges φ _ := by
  choose e e' r i x y using h
  have ex {L : Lin} (e : ∀ a, L.Map (s a) (s a)) : ∃ u : L.Map (Σ a, s a) (Σ a, s a), (∀ x p, u x p = e p.1 (fun i => x ⟨p.1, i⟩) p.2) ∧ u.range = sigma fun a => (e a).range := by
    let u : L.Map (Σ a, s a) (Σ a, s a) := ⟨fun x p => e p.1 (fun i => x ⟨p.1, i⟩) p.2, inter fun a => (e a).graph.comap (.pull (Sum.map (⟨a, ·⟩) (⟨a, ·⟩))),
      by simp [Lin.Sub.Rel, Lin.Map.mem_graph, funext_iff, Sigma.forall]⟩
    refine ⟨u, fun _ _ => rfl, le_antisymm (Lin.Map.image_le_iff.2 fun x _ => Lin.Map.mem_preimage.2 (mem_sigma.2 fun a => Lin.Map.mem_image.2 ⟨fun i => x ⟨a, i⟩, trivial, rfl⟩)) fun y m => ?_⟩
    choose x _ h using fun a => Lin.Map.mem_image.1 (mem_sigma.1 m a)
    exact Lin.Map.mem_image.2 ⟨fun p => x p.1 p.2, trivial, funext fun p => congrFun (h p.1) p.2⟩
  obtain ⟨u, p, q⟩ := ex e; obtain ⟨u', p', q'⟩ := ex e'
  have (a : α) (x : s a → Ω.M) : e a (e a x) = e a x := congr($(i a) x)
  exact ranges_of (u := u) (u' := u') (.of_rows fun k => ⟨_, _, φ.comp (φ.ofMat (.pull fun _ => k.2)) (φ.comp (r k.1) (φ.ofMat (.pull (⟨k.1, ·⟩)))), by simp [p], by simp [p']⟩)
    .one (by simp [funext_iff, p, this]) (by simp only [q, x]) (by simp only [q', y])

end

theorem saturate_sigma {s : α → Type} [∀ a, Finite (s a)] {X : ∀ a, Ω.Sub (s a)} {X' : ∀ a, K.Sub (s a)} (h : ∀ a, (X a, X' a) ∈ (ranges φ).saturate S (s a)) :
    (sigma X, sigma X') ∈ (ranges φ).close.saturate S _ := by
  choose U f x y m using h
  exact ⟨⋃ a, U a, Set.finite_iUnion f, Class.sigma _ fun a => On.mono (x a) (Set.subset_iUnion U a), Class.sigma _ fun a => On.mono (y a) (Set.subset_iUnion U a),
    fun k t => subset_closure (by simpa only [Lax.map_sigma] using ranges_sigma fun a => m a k (Set.mapsTo_iUnion.1 t a))⟩

theorem contracts_ranges (h : ∀ {ι κ : Type} [Finite ι] [Finite κ] {a : Ω.Map ι κ} {b}, φ.Rel a b → rk b.range ≤ rk a.range) : Contracts (ranges φ) := by
  have eq {ι : Type} [Finite ι] {p} (m : p ∈ ranges φ ι) : rk p.2 = rk p.1 := by
    obtain ⟨e, e', r, i, x, y⟩ := m
    rw [← x, ← y]; refine (h r).antisymm ?_
    rw [range_eq_ker i, range_eq_ker (idempotent r i)]; linarith [h (OpHom.Rel.one.sub r), (1 - e).rk_ker_add_range, (1 - e').rk_ker_add_range]
  refine ⟨eq, fun {ι κ _ _} f p q ⟨u, u', r, _, x, x'⟩ m => ?_⟩
  rw [exc, exc, eq m]
  obtain ⟨v, v', s, -, y, y'⟩ := m
  have e {L : Lin} (u : L.Map ι ι) (v : L.Map κ κ) : ((Lin.Map.ofMat (.fst + .snd)).comp (((Lin.Map.ofMat f).comp u).prod v)).range = u.range.map f ⊔ v.range := by
    rw [Lin.Map.range, show (⊤ : L.Sub (ι ⊕ κ)) = prod ⊤ ⊤ by ext; simp]
    simp only [Lin.Map.image_comp, Lin.Map.image_prod, Lin.Map.image_ofMat, Lin.Sub.sup_eq_map]
  have := h (φ.comp (φ.ofMat (.fst + .snd)) ((φ.comp (φ.ofMat f) r).prod s))
  rw [e, e, x, x', y, y'] at this; linarith

theorem loss_le_poleLen [ValuedField K] (h : Contracts (ranges φ)) {f : Mat ι κ} {b : Ω.Map κ ι} {b'} (m : (X, X') ∈ ranges φ ι) (r : φ.Rel b b')
    (mem : ∀ y, b y ∈ X) (inv : ∀ y ∈ X.map f, f.app (b y) = y) {θ : ℝ} (p : 0 < θ) : .ofReal (θ * (rk (X.map f) - test θ f X')) ≤ poleLen b'.graph := by
  have k := φ.comp (φ.ofMat f) r
  have i : ((Lin.Map.ofMat f).comp b).comp ((Lin.Map.ofMat f).comp b) = (Lin.Map.ofMat f).comp b := Lin.Map.ext fun y => inv _ ⟨_, mem y, rfl⟩
  have rank := h.rk_eq (p := (X.map f, _)) ⟨_, _, k, i, le_antisymm (Lin.Map.image_le_iff.2 fun y _ => Lin.Map.mem_preimage.2 ⟨_, mem y, rfl⟩)
    fun y m => Lin.Map.mem_image.2 ⟨y, trivial, inv y m⟩, range_eq_ker (idempotent k i)⟩
  obtain ⟨e, e', s, j, rfl, rfl⟩ := m
  have fix : e'.comp b' = b' := φ.unique (φ.comp s r) (r.congr fun y => by obtain ⟨x, -, h⟩ := Lin.Map.mem_image.1 (mem y); simpa [← h] using congr($j x).symm)
  change rk (1 - (Lin.Map.ofMat f).comp b').ker = rk (e.range.map f) at rank
  generalize eW : (1 - (Lin.Map.ofMat f).comp b').ker = W at rank
  have le : (lat b'.graph).map .fst ⊓ lat W ≤ (lat e'.range).map f := fun y ⟨u, v, _⟩ =>
    ⟨_, ⟨by rw [← fix]; simp, (mem_lat_graph_fst.1 u).2⟩, Eq.symm (by simpa [← eW, sub_eq_zero] using v)⟩
  rw [poleLen_eq_fullLen]
  refine le_trans (ENNReal.ofReal_le_ofReal ?_) ((le_fullLen (lat W) _ p).trans ((fullLen_anti _ le).trans ((fullLen_inf ..).le.trans (fullLen_mono _ (lat_le_ball W) le_rfl))))
  have := len_triangle (lat W) ((lat e'.range).map f ⊔ twist θ (lat W)) (ball θ)
  rw [len_sup_of_le (by rw [twist_lat]; exact inf_le_right), len_lat_ball W p.le, ← mul_test _ _ p, rank] at this
  linarith

end RankTwoForms.Eigen
