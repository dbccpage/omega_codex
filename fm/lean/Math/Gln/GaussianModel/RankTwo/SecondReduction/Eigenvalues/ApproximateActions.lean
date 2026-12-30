import Gln.GaussianModel.RankTwo.SecondReduction.Eigenvalues.EigenvalueRanks
import Gln.GaussianModel.Foundations.Classes.Countable

noncomputable section
namespace RankTwoForms.Eigen
open GaussianFoundations GaussianFoundations.Galois Maass Lin.Sub ValuedField Equiv Topology
open scoped ENNReal NNReal

variable {Ω : Lin} [Tensor Ω] {R S : Set Site}

variable (Ω R) in
structure Actions where
  W : Type 1
  l : Filter W
  [inter : CountableInterFilter l]
  K : W → Lin
  [tensor : ∀ w, Tensor (K w)]
  [valued : ∀ w, ValuedField (K w)]
  P : Class Ω
  x (w) {ι : Type} [Finite ι] : Ω.Sub ι → (K w).Sub ι
  countable : R.Countable
  infinite : R.Infinite
  off : P ≤ On Rᶜ
  perm_mem {ι : Type} [Finite ι] {Y : Ω.Sub ι} {g : Perm Site} : (∀ s ∈ R, g s = s) → P Y → P (perm g Y)
  rk_eq {ι : Type} [Finite ι] {Y : Ω.Sub ι} : P Y → ∀ᶠ w in l, rk (x w Y) = rk Y
  le_comap {ι κ : Type} [Finite ι] [Finite κ] {f : Mat ι κ} {X : Ω.Sub ι} {Y} : P X → P Y → X ≤ comap f Y → ∀ᶠ w in l, x w X ≤ (x w Y).comap f
  map_perm {ι : Type} [Finite ι] {Y : Ω.Sub ι} {g : Perm Site} : (∀ s ∈ R, g s = s) → P Y → ∀ᶠ w in l, x w (perm g Y) = perm g (x w Y)
  exists_on {ι : Type} [Finite ι] (Y : Ω.Sub ι) : ∃ U : Set Site, U.Countable ∧ ∀ w, On (R ∪ U) (x w Y)

attribute [instance] Actions.inter Actions.tensor Actions.valued

structure BundledOperator (L : Lin) where
  {ι κ : Type}
  [finite : Finite ι]
  [finite' : Finite κ]
  a : L.Map ι κ

attribute [instance] BundledOperator.finite BundledOperator.finite'

instance instCountableMatOfFinite {ι κ : Type} [Finite ι] [Finite κ] : Countable (Mat ι κ) := Function.Surjective.countable (f := Mat.mk) fun f => ⟨f.row, rfl⟩

namespace Actions
variable (A : Actions Ω R) {ι κ : Type} [Finite ι] [Finite κ]

theorem eventually_on {Y : Ω.Sub ι} (m : A.P Y) (s : S.Countable) (o : On S Y) : ∀ᶠ w in A.l, On (R ∪ S) (A.x w Y) := by
  obtain ⟨U, u, h⟩ := A.exists_on Y
  have v : (U \ (R ∪ S)).Countable := u.mono sdiff_le
  obtain ⟨g, f, d⟩ := exists_copy (A.countable.union s) v v disjoint_sdiff_self_right
  exact (A.map_perm (fun t m => f t (.inl m)) m).mono fun w e =>
    On.of_copy (On.mono (h w) (by grind)) f d (by rw [← e, On.fixed o fun t m => f t (.inr m)])

def value (w) (Y : Ω.Sub ι) : (A.K w).Sub ι := (A.x w (Y.reindex (Finite.equivFin ι))).reindex (Finite.equivFin ι).symm

theorem value_eq {Y : Ω.Sub ι} (m : A.P Y) : ∀ᶠ w in A.l, A.value w Y = A.x w Y := by
  have n := A.P.reindex (e := Finite.equivFin ι) m
  filter_upwards [A.rk_eq m, A.rk_eq n, A.le_comap (f := .pull (Finite.equivFin ι).symm) m n fun _ => by simp] with w p q l
  exact (eq_of_le_of_rk_le l ((rk_reindex ..).trans (by simp [p, q])).le).symm

theorem eventually_pSpec {C : Class Ω} (c : C.IsCountable) (l : C ≤ A.P) :
    ∀ᶠ w in A.l, ∃ y : PSpec C (A.K w), ∀ {ι : Type} [Finite ι] (X : Ω.Sub ι), y X = A.value w X := by
  have := c.members
  filter_upwards [eventually_countable_forall.2 fun X : C.Members => A.rk_eq (l X.2.2), eventually_countable_forall.2 fun X : C.Members =>
    eventually_countable_forall.2 fun Y : C.Members => eventually_countable_forall.2 fun f =>
      eventually_countable_forall.2 (A.le_comap (f := f) (l X.2.2) (l Y.2.2))] with w r le
  refine ⟨⟨A.value w, fun m => (rk_reindex ..).trans ((r ⟨_, _, C.reindex m⟩).trans (rk_reindex ..)), fun {ι κ _ _ f X Y} p q h v m => ?_⟩, fun _ => rfl⟩
  simpa [value] using le ⟨_, X.reindex (Finite.equivFin ι), C.reindex p⟩ ⟨_, Y.reindex (Finite.equivFin κ), C.reindex q⟩
    ((Mat.pull (Finite.equivFin κ).symm).comp (f.comp (.pull (Finite.equivFin ι)))) (fun v m => by simpa using h (mem_reindex.1 m)) (mem_reindex.1 m)

structure Image (w : A.W) {V : ValuedExt (A.K w)} (φ : OpHom Ω V.Ω) (G : Set (Perm Site)) (a : Ω.Map ι κ) (b : V.Ω.Map ι κ) : Prop where
  integral : poleLen (A.x w a.graph) = 0 → poleLen b.graph = 0
  «on» {S : Set Site} : On (R ∪ S) (A.x w a.graph) → On S b.graph
  copy : ∀ g ∈ G, φ.Rel ((perm g).onMap a) ((perm g).onMap b)
  old : On Rᶜ (A.x w a.ker) → rk b.ker ≤ rk a.ker → b.ker = V.emb (A.x w a.ker)

variable {J : Type} [Countable J] {G : Set (Perm Site)}

theorem eventually_hom_list (a : J → BundledOperator Ω) (m : ∀ j, A.P.HasMap (a j).a) (cG : G.Countable)
    (fix : ∀ g ∈ G, ∀ s ∈ R, g s = s) : ∀ᶠ w in A.l, ∀ (c : J → ℝ≥0) (C), C ≠ ∞ → ∑' j, c j * poleLen (A.x w (a j).a.graph) < C →
      ∃ (V : ValuedExt (A.K w)) (φ : OpHom Ω V.Ω), ∀ j, (poleLen (A.x w (a j).a.graph) ≠ ∞ → ∃ b, φ.Rel (a j).a b) ∧
        ∀ b, φ.Rel (a j).a b → rk b.range ≤ rk (a j).a.range ∧ c j * poleLen b.graph ≤ C ∧ A.Image w φ G (a j).a b := by
  obtain ⟨S, d, s, o⟩ := On.exists_countable_family fun j => A.off (m j)
  obtain ⟨g, copies, -⟩ := exists_copies ℕ A.countable s s (disjoint_compl_right.mono_right d)
  let H := insert 1 (G ∪ .range g)
  have : Countable H := ((cG.union (Set.countable_range g)).insert 1).to_subtype
  have f : ∀ k ∈ H, ∀ s ∈ R, k s = s := by rintro k (rfl | m | ⟨n, rfl⟩); exacts [fun _ _ => rfl, fix k m, copies.fix n]
  let Y (p : H × J) := perm p.1.1 (a p.2).a.graph
  have mY p : A.P (Y p) := A.perm_mem (f _ p.1.2) (m p.2)
  filter_upwards [A.eventually_pSpec (Class.isCountable_gen Y) (Class.gen_le.2 mY), eventually_countable_forall.2 fun p => A.value_eq (mY p),
    eventually_countable_forall.2 fun p : H × J => A.map_perm (f _ p.1.2) (m p.2), eventually_countable_forall.2 fun j => A.eventually_on (m j) s (o j),
    eventually_countable_forall.2 fun j => A.value_eq ((m j).preimage A.P.bot)]
  rintro w ⟨y, ey⟩ val copy lies ker c C top sum
  have eq (p : H × J) : y (Y p) = perm p.1.1 (A.x w (a p.2).a.graph) := by rw [ey, val, copy]
  have base j : (Class.gen Y).HasMap (a j).a ∧ y (a j).a.graph = A.x w (a j).a.graph := by
    simpa only [Y, perm_one, Class.HasMap] using And.intro (Class.gen_self Y (⟨1, .inl rfl⟩, j)) (eq (⟨1, .inl rfl⟩, j))
  choose z ez using fun j : {j // poleLen (A.x w (a j).a.graph) ≠ ∞} => exists_graph_of_poleLen j.2 (by rw [← (base j).2, y.rk_eq (base j).1, Lin.Map.rk_graph])
  have rel j {k} (m : k ∈ H) : (OpHom.ofPSpec y).Rel ((perm k).onMap (a (Subtype.val j)).a) ((perm k).onMap (z j)) := by
    show Class.gen Y _ ∧ y _ = _
    rw [← Hom.map_graph, ← Hom.map_graph, ez]; exact ⟨Class.gen_self Y (⟨k, m⟩, j), eq (⟨k, m⟩, j)⟩
  have rel' j n := rel j (.inr (.inr ⟨n, rfl⟩))
  have oz j : On (R ∪ S) (z j).graph := ez j ▸ lies j
  obtain ⟨x, b, h, le⟩ := exists_eigenvalue_rk A.countable A.infinite copies oz (fun j => ez j ▸ j.2) (r := fun j => rk (a j).a.range) (c := (c ·))
    (fun i j => by
      have d := copies.pairwise zero_ne_one
      have := preserves_iff_rk.1 (preserves_of_rel (rel' i 0) (rel' j 1) (preserves_of_indep (by
        simp only [← Hom.map_graph]; exact On.indep (On.image (o i) _) (On.image (o j) _) d)))
      simp only [← Hom.map_graph] at this
      exact (((Commuting.of_le A.countable (On.indepOver (On.copy (oz i) (copies.fix 0)) (On.copy (oz j) (copies.fix 1))
        (by rw [← Set.union_inter_distrib_left, d.inter_eq, Set.union_empty])) this).of_perm (copies.fix 0)).symm.of_perm (copies.fix 1)).symm)
    (fun _ => rk_nonneg _) (fun j n => by
      obtain ⟨m, e⟩ := rel_tensPow (rel' j) n
      rw [← rk_tensPow copies (o j), ← y.rk_eq (m.image (Class.top _))]
      simpa using rk_mono (y.image_le m e (Class.top _)))
    top (by simp only [ez]; exact (ENNReal.tsum_comp_le_tsum_of_injective Subtype.val_injective fun j => c j * poleLen (A.x w (a j).a.graph)).trans_lt sum)
  refine ⟨x.toValuedExt, (OpHom.ofPSpec y).trans ((tame _).id.trans x.hom), fun j =>
    ⟨fun p => ⟨_, z ⟨j, p⟩, ⟨(base j).1, (base j).2.trans (ez ⟨j, p⟩).symm⟩, _, ⟨(congrArg poleLen (ez ⟨j, p⟩)).trans_ne p, rfl⟩, (h _).1⟩, ?_⟩⟩
  rintro v ⟨u, ⟨-, e⟩, _, ⟨p, rfl⟩, r⟩
  have q : poleLen (A.x w (a j).a.graph) ≠ ∞ := by rwa [← (base j).2, e]
  obtain rfl : z ⟨j, q⟩ = u := Lin.Map.graph_injective (by rw [ez, ← e, (base j).2])
  obtain rfl := x.hom.unique (h ⟨j, q⟩).1 r
  refine ⟨(h ⟨j, q⟩).2, (ENNReal.le_tsum (f := fun j : {j // _} => c j * poleLen (b j).graph) ⟨j, q⟩).trans le, fun t => x.integral r (by rwa [ez]), fun o => x.on r (by rwa [ez]),
    fun k m => ⟨_, rel ⟨j, q⟩ (.inr (.inl m)), _, ⟨(poleLen_onMap_perm ..).trans_ne p, rfl⟩, x.map_perm (fix k m) r⟩, fun off l => ?_⟩
  rw [← ker, ← ey] at off ⊢
  obtain ⟨u, ou, int, range⟩ := exists_integral_range A.countable off
  have k := x.hom.comp r (x.off ou (by simp [int]))
  rw [show (z ⟨j, q⟩).comp u = 0 from Lin.Map.ext fun v => by
    simpa using y.preimage_le (base j).1 e (Class.bot _) (range.le (Lin.Map.mem_image.2 ⟨v, trivial, rfl⟩))] at k
  refine (eq_of_le_of_rk_le ?_ (by rwa [Emb.rk_eq, y.rk_eq ((base j).1.preimage (Class.bot _))])).symm
  rw [← range, Hom.map_image]
  exact Lin.Map.image_le_iff.2 fun v _ => by simpa using congr($(x.hom.unique k .zero) v)

theorem eventually_hom (a : J → BundledOperator Ω) (m : ∀ j, A.P.HasMap (a j).a) (cG : G.Countable) (fix : ∀ g ∈ G, ∀ s ∈ R, g s = s) :
    ∀ᶠ w in A.l, ∀ (c : J → ℝ≥0) (C), C ≠ ∞ → ∑' j, c j * poleLen (A.x w (a j).a.graph) < C →
      ∃ (V : ValuedExt (A.K w)) (φ : OpHom Ω V.Ω), (∀ {ι κ : Type} [Finite ι] [Finite κ] {a : Ω.Map ι κ} {b}, φ.Rel a b → rk b.range ≤ rk a.range) ∧
        ∀ j, poleLen (A.x w (a j).a.graph) ≠ ∞ → ∃ b, φ.Rel (a j).a b ∧ c j * poleLen b.graph ≤ C ∧ A.Image w φ G (a j).a b := by
  have := cG.to_subtype
  let Q := (Class.gen fun j => (a j).a.graph).adjoin fun p : G × J => ((perm p.1.1).onMap (a p.2).a).graph
  have le : Q ≤ A.P := Class.adjoin_le.2 ⟨Class.gen_le.2 m, fun p => by rw [← Hom.map_graph]; exact A.perm_mem (fix _ p.1.2) (m _)⟩
  have (m n : ℕ) : Countable {a : Ω.Map (Fin m) (Fin n) // Q.HasMap a} :=
    (((Class.isCountable_gen _).adjoin _ _).preimage Lin.Map.graph_injective).to_subtype
  filter_upwards [A.eventually_hom_list (Sum.elim a fun p : Σ m n, {a : Ω.Map (Fin m) (Fin n) // Q.HasMap a} => ⟨p.2.2.1⟩)
    (Sum.rec m fun p => le p.2.2.2) cG fix] with w h c C top sum
  obtain ⟨V, φ, h⟩ := h (Sum.elim c 0) C top (by rw [ENNReal.summable.tsum_sum ENNReal.summable]; simpa using! sum)
  refine ⟨V, (OpRing.ofClass Q).id.trans φ, ?_, fun j p => ?_⟩
  · rintro ι κ _ _ a b ⟨_, ⟨m, rfl⟩, r⟩
    let e := Finite.equivFin ι; let k := Finite.equivFin κ
    have eq {L : Lin} [Ranked L] (a : L.Map ι κ) : rk ((Lin.Map.ofMat (.pull k.symm)).comp (a.comp (.ofMat (.pull e.symm.symm)))).range = rk a.range := by
      simp only [Lin.Map.image_comp, Lin.Map.image_ofMat, ← reindex_eq_map, rk_reindex]; rfl
    exact (eq b).ge.trans (((h (.inr ⟨_, _, _, .comp (.ofMat _) (.comp m (.ofMat _))⟩)).2 _ (φ.comp (φ.ofMat _) (φ.comp r (φ.ofMat _)))).1.trans (eq a).le)
  · obtain ⟨b, r⟩ := (h (.inl j)).1 p
    obtain ⟨-, l, i⟩ := (h (.inl j)).2 b r
    exact ⟨b, ⟨_, ⟨Class.le_adjoin _ _ (Class.gen_self (fun j => (a j).a.graph) j), rfl⟩, r⟩, l, i.integral, i.on,
      fun g m => ⟨_, ⟨Class.adjoin_self _ (fun p : G × J => ((perm p.1.1).onMap (a p.2).a).graph) (⟨g, m⟩, j), rfl⟩, i.copy g m⟩, i.old⟩

end Actions
end RankTwoForms.Eigen
