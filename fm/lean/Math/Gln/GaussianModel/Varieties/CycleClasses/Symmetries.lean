import Gln.GaussianModel.Varieties.CycleClasses.Main
import Gln.GaussianModel.Varieties.WeilCohomology.EllipticCurve

set_option backward.isDefEq.respectTransparency false

noncomputable section

namespace GaussianVarieties
open Filter Topology GaussianCohomology GaussianFoundations.Laurent RamanujanBound RamanujanBound.Variety Function GaussianVarieties.Class TensorProduct

variable {F F' R α β : Type} [OpField F] [Algebra Qbar F] [OpField F'] [Algebra Qbar F'] [OpField R] [Algebra Qbar R] {S T : Blocks} [Fintype α] [Fintype β]
  {X Y : Variety Qbar} [e : Embedded X S] [Embedded Y T] {γ : Germs F R} {γ' : Germs F' R} {W : Problem S F α} (q : β ≃ α)

def Problem.relabel {F α β : Type} (q : β ≃ α) (W : Problem S F α) : Problem S F β := Prod.map id (· ∘ q) '' W

variable (X) in
theorem Class.realises_relabel (u) {P : Problem S R α} (h : P.Finite) : ∃ ι, Realises (rep X u P) (sols u (P.relabel q)) ι := by
  obtain ⟨ι, r⟩ := realises_rep X u h
  let i := LinearEquiv.funCongrLeft R (R ⊗[Qbar] S.Ring) q
  refine ⟨i.1 ∘ₗ ι, i.injective.comp r.inj, fun f m _ => r.smul f m _, fun g => Submodule.ext (i.surjective.forall.2 fun v => ?_)⟩
  rw [Submodule.map_comp, r.level, Submodule.mem_map_equiv, i.symm_apply_apply]
  refine and_congr q.surjective.forall ((mem_sols u).trans (Iff.trans ?_ (mem_sols u).symm))
  simp only [Problem.relabel, Set.forall_mem_image, ← q.sum_comp]; rfl

namespace Germs

theorem limit_relabel {J : Type} [Fintype J] {f g} {a b : J → S.ι → ℝ} (s : Problem.Tame f a) (t : Problem.Tame g b)
    (h : ∀ P : Problem S R α, P.Finite → ∀ u, f P u = g (P.relabel q) u) : γ.limit g (W.relabel q) = γ.limit f W := by
  refine tendsto_nhds_unique (γ.tendsto_images W t (Prod.map id (· ∘ q))) ((γ.tendsto_limit_part s W).congr fun p => ?_)
  refine tendsto_nhds_unique (γ.tendsto_lift s (W.part_finite p)) ((γ.tendsto_lift (W := (W.part p).relabel q) t ((W.part_finite p).image _)).congr fun i => ?_)
  rw [scaled, scaled, h ((W.part p).map (γ.lift · i)) ((W.part_finite p).image _),
    show ((W.part p).relabel q).map (γ.lift · i) = ((W.part p).map (γ.lift · i)).relabel q from Set.image_comm fun _ => rfl]

theorem dim_relabel (a) : γ.dim (W.relabel q) a = γ.dim W a := limit_relabel q (Problem.tame_size a) (Problem.tame_size a) fun _ h u =>
  ((realises_rep (S.var Qbar) u h).choose_spec.dim _).symm.trans ((realises_relabel (S.var Qbar) q u h).choose_spec.dim _)

variable (X) in
theorem exists_relabel (u) {P : Problem S R α} (h : P.Finite) : ∃ f : rep X u P ⟶ rep X u (P.relabel q), Bijective f.hom :=
  (realises_relabel X q u h).choose_spec.exists_bijective (realises_rep X u (h.image _)).choose_spec fun _ => rfl

theorem defect_relabel (a) : γ.defect (W.relabel q) a = γ.defect W a := limit_relabel q (Problem.tame_homology a) (Problem.tame_homology a) fun _ h u =>
  (defect_rep u h _).symm.trans ((defect_congr _ _ (exists_relabel (S.var Qbar) q u h).choose_spec _).trans (defect_rep u (h.image _) _))

theorem IsCycle.relabel (h : γ.IsCycle W) : γ.IsCycle (W.relabel q) := h.mono fun a => (defect_relabel q a).trans

omit [Algebra Qbar F] in
theorem relabel_outer (W : Problem S F Unit) (W' : Problem T F Unit) :
    (W.outer W').relabel (Equiv.punitProd Unit).symm = Prod.map (·.inl T) id '' W ∪ Prod.map (·.inr S) id '' W' := by
  simp only [Problem.relabel, Problem.outer, Set.image_union, Set.univ_unique, Set.image2_singleton_right, Set.image_image, ite_true]; rfl

variable [IsHard (lin R)] [AlgClosed R]

variable (X) in
theorem IsCycle.cl_relabel (h : γ.IsCycle W) : γ.cl X (W.relabel q) = γ.cl X W := by
  obtain ⟨V, s, c, d⟩ := γ.exists_countable W
  obtain ⟨k, eq⟩ := h.subset (X := X) s d
  rw [eq, ((h.relabel q).subset (V := V.relabel q) (Set.image_mono s) (by simpa only [dim_relabel])).2]
  obtain ⟨a, P, p⟩ := k.exists_follows X c
  choose u b using fun i => exists_relabel X q (S.units (γ.n i)) (p.finite i)
  have f : Follows (X := X) γ a (V.relabel q) fun i => (P i).relabel q :=
    ⟨fun i => (p.finite i).image _, Set.forall_mem_image.2 fun c m => have ⟨x, a, b⟩ := p.mem c m; ⟨x ∘ q, fun _ => a _, b.mono fun _ m => ⟨_, m, rfl⟩⟩,
      fun j l => dim_relabel (γ := γ) (W := V) q _ ▸ (p.tendsto j l).congr fun i => congrArg (· / _) (dim_congr (Rep.isoOfBijective _ (b i)) _),
      fun j l => (defect_relabel q _).trans (p.defect j l)⟩
  exact (f.hasClass (k.relabel q)).unique ((p.hasClass k).near (.of_bijective u b))

variable (S) in
def _root_.GaussianVarieties.Blocks.Iso.swap : (S.prod S).Iso (S.prod S) := ⟨.sumComm .., Sum.rec (fun _ => rfl) fun _ => rfl, Sum.rec (fun _ => rfl) fun _ => rfl⟩

theorem _root_.GaussianVarieties.Blocks.Iso.mark_swap : (Blocks.Iso.swap S).mark = fun m => Sum.rec (fun i => m (.inr i)) fun i => m (.inl i) :=
  funext₂ fun _ => Sum.rec (fun _ => rfl) fun _ => rfl

variable (X) in
theorem IsCycle.cl_swap {W : Problem (S.prod S) F α} (h : γ.IsCycle W) : γ.cl (X.prod X) (W.reindex (.swap S)) = Λ.transpose (γ.cl (X.prod X) W) := by
  refine (h.cl_reindex (f := Split.flip X) ⟨?_, fun _ => Prod.ext (zero_add _) (add_zero _)⟩).trans rfl
  rintro ⟨_ | _, _⟩ <;> exact (congrArg (Split.flip X).ring (MvPolynomial.aeval_X ..)).trans (Eq.trans (Split.flip_tmul ..) (by symm; exact MvPolynomial.aeval_X ..))

theorem LimCl.hom {x : ℕ → ClassSpace X R} {a} (h : γ.LimCl x a) (φ : γ.Hom γ') : γ'.LimCl (fun i => x (φ.index i)) (Λ.cast γ γ' a) :=
  (Tendsto.comp h φ.tendsto).congr fun i => by rw [φ.n_eq]; rfl

namespace Hom
variable (φ : γ.Hom γ') (x x' : Λ X γ) (y : Λ Y γ)
include φ

theorem cast_mul : Λ.cast γ γ' (x * x') = Λ.cast γ γ' x * Λ.cast γ γ' x' := ((x.lim.mul x'.lim).hom φ).unique ((x.lim.hom φ).mul (x'.lim.hom φ)) fun _ => rfl

theorem cast_box : Λ.cast γ γ' (Λ.box x y) = Λ.box (Λ.cast γ γ' x) (Λ.cast γ γ' y) := ((x.lim.box y.lim).hom φ).unique ((x.lim.hom φ).box (y.lim.hom φ)) fun _ => rfl

theorem cast_dot : Λ.dot (Λ.cast γ γ' x) (Λ.cast γ γ' x') = Λ.dot x x' :=
  tendsto_nhds_unique ((x.lim.hom φ).dot (x'.lim.hom φ)) (((x.lim.dot x'.lim).comp φ.tendsto).congr fun i => by rw [φ.n_eq]; rfl)

theorem cast_line (a) : Λ.cast γ γ' (Λ.line X γ a) = Λ.line X γ' a := by
  have k {F} [OpField F] [Algebra Qbar F] (γ : Germs F R) : γ.LimCl (X := X) _ (Λ.line X γ a) :=
    .sum _ fun k _ => ((LimCl.sum .univ fun j _ => (γ.limCl_ω (X := X) j).const_smul (a j)).pow k).const_smul _
  exact ((k γ).hom φ).unique (k γ') fun i => by rw [φ.n_eq]

end Hom

end Germs

theorem Λ.trace_eq_zero [IsHard (lin R)] [AlgClosed R] {φ : Λ (X.prod X) γ} {n : ℕ} (z : (comp φ)^[n] (Δ X γ) = 0) : trace φ = 0 :=
  trace_of_nilpotent (Cubic.isOrigin R Weil.weierstrass) (fun _ => rfl) z

end GaussianVarieties
