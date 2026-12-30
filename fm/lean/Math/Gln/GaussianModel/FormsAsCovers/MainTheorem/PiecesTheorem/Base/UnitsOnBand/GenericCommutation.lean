import Gln.GaussianModel.FormsAsCovers.MainTheorem.PiecesTheorem.Base.UnitsOnBand.VanishingOrder
import Gln.GaussianModel.FormsAsCovers.FibrePowers.Bands.CurveToSquare
import Gln.GaussianModel.FormsAsCovers.MainTheorem.PiecesTheorem.AlgebraicClosure.OneLeg
noncomputable section
namespace FormsAsCovers.Summit.Prime
open GaussianFoundations GaussianFoundations.Galois GaussianFoundations.Rules GaussianFoundations.Integers Lin.Sub Filter Topology
open Grand (Arith thetaCode)
variable {L L₁ L₂ : Lin} [World L] [Arith L] [World L₁] [Sheaves L₁] [Places L₁] [World L₂] [Sheaves L₂] [Places L₂] {Y Z : GaussianFoundations.Flow} {M : Integers.Cover (thetaCode L) Y}
  {N : Integers.Cover (thetaCode L) Z} (S : Realisation M L₁) (R : Realisation N L₂)

theorem eventually_separable {T : Set (L₁.Sub Unit)} (h : TopologicalSpace.IsSeparable T) (alg : ∀ X ∈ T, S.curve.Alg X) (tr : ∀ u, ∀ X ∈ T, S.curve.tr u X ∈ T) :
    ∀ᶠ p : Copy L₁ L in S.ext.copies, ∀ X ∈ T, p.dom X ∧ M.field (p X) ∧ ∀ u, p (S.curve.tr u X) = M.act u (p X) := by
  have := h.separableSpace
  obtain ⟨⟨D, c, d⟩, U, c', d'⟩ := And.intro (TopologicalSpace.exists_countable_dense T) (TopologicalSpace.exists_countable_dense Y)
  filter_upwards [S.ext.eventually_forall_dom (T := T) continuous_subtype_val, (eventually_countable_ball c).2 fun X _ => (Powers.Bands.incl_back S (alg _ X.2)).and
    ((eventually_countable_ball c').2 fun u _ => S.eventually_tr (alg _ X.2) u)] with p dom k X m
  have co : Continuous fun X : T => p X.1 := (Isometry.of_dist_eq fun X Y : T => p.emb.dist_eq (dom X) (dom Y)).continuous
  have mem := d.induction (P := fun X => M.field (p X.1)) (fun X m => (k X m).1.2 ▸ M.field.incl_mem _) ((M.field.closed _).preimage co)
  refine ⟨dom ⟨X, m⟩, mem ⟨X, m⟩, d'.induction (fun u v => d.induction (P := fun X => p (S.curve.tr u X.1) = M.act u (p X.1)) (k · · |>.2 u v) (isClosed_eq ?_ ?_) ⟨X, m⟩)
    (isClosed_eq (co.comp ((S.curve.continuous_tr X).subtype_mk (tr · X m))) (M.act.continuous (mem ⟨X, m⟩)))⟩
  · exact co.comp (Isometry.of_dist_eq (f := fun X : T => (⟨_, tr u _ X.2⟩ : T)) fun X Y => (S.curve.tr u).dist_eq (alg _ X.2) (alg _ Y.2)).continuous
  · exact (Isometry.of_dist_eq fun X Y => ((M.act u).dist_eq (mem X) (mem Y)).trans (p.emb.dist_eq (dom X) (dom Y))).continuous

theorem eventually_graft (k : FactorDiagonalFamily S.curve) (q : Onto Z Y) (le : M.field ≤ N.field) (act : ∀ u (X : L.Sub Unit), M.field X → N.act u X = M.act (q u) X) :
    ∀ᶠ p : Copy L₁ L in S.ext.copies, ∃ g : CurveEmbeddingData k R.curve, g.q = q ∧ ∀ ⦃ι : Type⦄ [Finite ι] (X : L₁.Sub ι), (g.dom X ↔ p.dom X ∧ M.field (p X)) ∧ g.emb X = R.ext (p X) := by
  have const {X : L₁.Sub Unit} (x : S.curve.C X) : ∀ᶠ p : Copy L₁ L in S.ext.copies, (p.dom X ∧ M.field (p X)) ∧ R.curve.C (R.ext (p X)) :=
    (Powers.Bands.incl_back S (S.curve.alg_of_const x)).mono fun p h => ⟨⟨h.1, h.2 ▸ M.field.incl_mem _⟩, R.const (p.neutral h.1 (S.curve.C.neutral x))⟩
  filter_upwards [eventually_countable_forall.2 fun n => eventually_separable S (k.F n).isSeparable_K (Set.forall_mem_image.2 fun _ _ => (k.F n).alg_K _) fun u =>
      Set.forall_mem_image.2 fun φ p => ⟨_, IsProfile.shift p u, ((k.F n).tr_K p u).symm⟩,
    eventually_countable_forall.2 fun t : ℕ × ℕ × ℕ × ℚ => const ((k.F t.1).const_Γ ((k.F t.2.1).K (Y.shift (Y.real t.2.2.2) (k.γ t.2.2.1)))),
    eventually_countable_forall.2 fun n => (eventually_countable_ball ((Set.countable_range (mass ∘ Sum.elim k.α k.γ)).insert 1)).2 fun w _ => const ((k.F n).const_T w)] with p K Γ T
  let f : PartialFieldEmb ⟨p.dom, p.closed, fun g _ => p.dom_perm g⟩ L := ⟨p.emb, fun g _ => p.map_perm g⟩
  replace K (n φ) (h : IsProfile φ) := K n _ ⟨φ, h, rfl⟩
  exact ⟨⟨into f M.field, R.ext.toFieldEmbedding.compPartialFieldEmb (f.restrict fun _ _ _ h => (into_apply.1 h).1), q, fun n _ h => into_apply.2 ⟨(K n _ h).1, (K n _ h).2.1⟩,
    fun h => R.alg (le (into_apply.1 h).2), fun n u _ h => (R.tr_ext (le (K n _ h).2.1) u).trans (congrArg (R.ext ·) ((act u _ (K n _ h).2.1).trans
      (((K n _ h).2.2 _).symm.trans (congrArg (p ·) ((k.F n).tr_K h _))))),
    fun h b => have l := p.ht_le (into_apply.1 h).1 b; ⟨R.ext.bdl_iff.2 l.1, (R.ext.ht_eq l.1).trans_le l.2⟩,
    fun m n i t => (Γ (m, n, i, t)).imp_left into_apply.2, fun n w m => (T n w m).imp_left into_apply.2⟩, rfl, fun _ _ _ => ⟨into_apply, rfl⟩⟩

end FormsAsCovers.Summit.Prime
