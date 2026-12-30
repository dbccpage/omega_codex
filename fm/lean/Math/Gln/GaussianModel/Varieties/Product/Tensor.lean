import Gln.GaussianModel.Varieties.Product.FlatCycleProduct
import Gln.GaussianModel.Varieties.PointCounts.IntegralModel
import Gln.GaussianModel.Varieties.Statement.WeilCohomology

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 512
namespace GaussianVarieties.Product
open Filter Topology GaussianCohomology GaussianFoundations.Laurent RamanujanBound GaussianVarieties.Class Function GaussianVarieties.Statement
open Marked (evens odds)

variable {F R α β ν : Type} [OpField F] [Algebra Qbar F] [OpField R] [Algebra Qbar R] [Fintype α] [Fintype β] [Fintype ν] {S T : Blocks} {γ : Germs F R} [IsHard (lin R)] [AlgClosed R]

theorem cl_marks (X) [Embedded X S] {π : S.Mark → S.Mark} (h : ∀ m, (π m).ideal = m.ideal) (W : Problem S F α) :
    (γ.IsCycle (Prod.map π id '' W) ↔ γ.IsCycle W) ∧ (γ.IsCycle W → γ.cl X (Prod.map π id '' W) = γ.cl X W) := by
  have A := (γ.approx W).image π (fun _ => id) (fun _ _ => id) fun _ _ _ => id
  have a (d) : γ.dim W d = γ.dim (W ∪ Prod.map π id '' W) d := tendsto_nhds_unique ((γ.approx W).dim d) ((((γ.approx W).union A).dim d).congr fun _ =>
    congrArg (fun A : Submodule R _ => rdim R A / _) (by simp only [Problem.sol, iInf_union, iInf_image, h, id, inf_idem]))
  have b (d) : γ.dim (Prod.map π id '' W) d = γ.dim (W ∪ Prod.map π id '' W) d := tendsto_nhds_unique (A.dim d) ((((γ.approx W).union A).dim d).congr fun _ =>
    congrArg (fun A : Submodule R _ => rdim R A / _) (by simp only [Problem.sol, iInf_union, iInf_image, h, id, inf_idem]))
  have key {V U : Problem S F α} (l : V ⊆ U) (e : ∀ d, γ.dim V d = γ.dim U d) : γ.IsCycle V ↔ γ.IsCycle U :=
    eventually_congr ((eventually_ge_atTop 1).mono fun d p => by rw [γ.defect_of_subset l (fun d _ => e d) fun k => one_pos.trans_le (p k)])
  refine ⟨(key Set.subset_union_right b).trans (key Set.subset_union_left a).symm, fun c => ?_⟩
  rw [key Set.subset_union_left a] at c
  exact (c.subset (X := X) Set.subset_union_right fun d _ => b d).2.symm.trans (c.subset (X := X) Set.subset_union_left fun d _ => a d).2

theorem cl_conjugate [IsHard (lin F)] [γ.HasSections] {J : Type} [Countable J] (X) [Embedded X S] {m : J → S.Mark} {c c' : J → α → F} {b} [NeZero b]
    (h : ∀ s : Finset J, ∃ θ : Fˣ, ∀ j ∈ s, ∀ a, θ * c j a = c' j a * θ) (r : γ.RegularFrom b (.range fun j => (m j, c' j))) :
    γ.RegularFrom b (.range fun j => (m j, c j)) ∧ γ.cl X (.range fun j => (m j, c j)) = γ.cl X (.range fun j => (m j, c' j)) := by
  classical
  choose θ h using h
  choose μ t k using exists_test γ b X
  let V (c : J → α → F) (s : Finset J) : Problem S F α := (fun j => (m j, c j)) '' s
  have lim (c) {I : Type} [Fintype I] {φ} {d : I → _} (t : Problem.Tame φ d) := γ.tendsto_limit_of_subset t (fun s => (Set.image_subset_range .. : V c s ⊆ _)) (l := atTop)
    (Set.forall_mem_range.2 fun j => (eventually_ge_atTop {j}).mono fun _ h => ⟨j, Finset.singleton_subset_iff.1 h, rfl⟩)
  have iso (s) : Omega.Iso (V c' s) (.diagonal fun _ => (θ s).1) (V c s) := fun y z => by
    have key {c c' : J → α → F} (θ : Fˣ) (h : ∀ j ∈ s, ∀ a, θ * c j a = c' j a * θ) : letI g := y.mat (α := α) (.diagonal fun _ => θ.1)
        ∀ v ∈ y.sol (V c' s).conds, g v ∈ y.sol (V c s).conds ∧ (g v = 0 → v = 0) := fun v => by
      rw [show y.mat _ v = y.act (.op θ) ∘ v by ext; simp [Matrix.diagonal_apply, apply_ite MulOpposite.op, apply_ite y.act, DFunLike.ite_apply]]
      simp only [Marked.mem_conds, V, Set.forall_mem_image]
      refine fun k => ⟨⟨(y.act_top _ <| k.1 ·), fun j l => ?_⟩, fun e => funext fun a => ?_⟩
      · simpa only [Marked.form_apply, comp_apply, map_sum, ← Module.End.mul_apply, ← map_mul, ← MulOpposite.op_mul, h j l] using y.act_mark (.op θ) (k.2 l)
      simpa [← Module.End.mul_apply, ← map_mul, ← MulOpposite.op_mul] using congr(y.act (.op θ⁻¹.1) ($e a))
    have := key (c := c') (c' := c) (θ s)⁻¹ fun j m a => SemiconjBy.units_inv_symm_left (h s j m a)
    exact ⟨key _ (h s), (Marked.realDim_map_eq₂ (this · · |>.2)).ge.trans (realModuleDim_mono (by rintro _ ⟨v, m, rfl⟩; exact (this v m).1))⟩
  have z (s) {a : S.ι → ℝ} (l : ∀ k, (b : ℝ) ≤ a k) := (iso s).gap γ (s.countable_toSet.image _) (s.countable_toSet.image _) (Germs.pos_of_high l)
  have near (ℓ) := (t ℓ).near (l := atTop) (ρ := 1) (W := V c') (W' := V c) (g := fun s => .diagonal fun _ => (θ s).1)
    (fun a l ε p => .of_forall fun s => (z s l).1.trans_le (by simp [p.le])) fun a l ε p => .of_forall fun s => (z s l).2.trans_le (by simp [p.le])
  have small : Omega.Small b atTop 1 fun s => γ.defect (V c' s) := fun a l ε p => (lim c' (Problem.tame_homology a)).eventually_le_const (u := ε * 1) ((r.2 a l).trans_lt (by simpa))
  have r' : γ.RegularFrom b (.range fun j => (m j, c j)) := ⟨Set.countable_range _, fun a l =>
    tendsto_nhds_unique (lim c (Problem.tame_homology a)) (tendsto_zero 1 (fun _ => γ.defect_nonneg) fun ε p => by simpa using! (near 0).1.1 small a l ε p)⟩
  refine ⟨r', Module.eval_apply_injective ℝ (LinearMap.ext fun ℓ => (k ℓ r').symm.trans (.trans (sub_eq_zero.1 ?_).symm (k ℓ r)))⟩
  exact tendsto_nhds_unique ((tendsto_test (t ℓ) r (fun _ => Set.image_subset_range ..) fun a => lim c' (Problem.tame_size a)).sub
    (tendsto_test (t ℓ) r' (fun _ => Set.image_subset_range ..) fun a => lim c (Problem.tame_size a))) ((Asymptotics.isLittleO_one_iff ℝ).1 ((near ℓ).2 small))

theorem exists_conj {I J : Type} {u : I → α → F} {v : J → β → F} (h : ∀ i j, u i ⫫ v j) (s : Finset I) (t : Finset J) :
    ∃ θ : Fˣ, (∀ i ∈ s, ∀ a, θ * u i a = evens (u i a) * θ) ∧ ∀ j ∈ t, ∀ a, θ * v j a = odds (v j a) * θ := by
  classical
  choose A a b using h
  have inter {I : Type} {x : F} {A : I → _} (h : ∀ i, Lies (A i) x) (s : Finset I) : Lies (⋂ i ∈ s, A i) x :=
    s.induction (by simpa using Nominal.lies x) fun i s _ k => by simpa using (h i).inter k
  obtain ⟨θ, e⟩ := Marked.exists_conj_copy (.trans ⟨fun x => if ∃ i ∈ s, ∀ j ∈ t, x ∈ A i j then .inr x else .inl x, fun _ _ h => by dsimp only at h; split_ifs at h <;> cases h <;> rfl⟩ Angles.Exact.halves.toEmbedding)
    (Sum.elim (fun k : s × α => u k.1 k.2) fun k : t × β => v k.1 k.2)
  exact ⟨θ, fun i m k => (e (.inl (⟨i, m⟩, k))).trans (congrArg (· * _) (copy_congr (inter (fun j => (a i j).apply k) t) (by simp; grind))),
    fun j m k => (e (.inr (⟨j, m⟩, k))).trans (congrArg (· * _) (copy_congr (inter (fun i => (b i j).apply k) s) (by simp; grind)))⟩

theorem eval_smul_form {σ : Type} {f : MvPolynomial σ Qbar} {n} (h : f.IsHomogeneous n) (c : Qbar) (x) : f.eval (c • x) = c ^ n * f.eval x := by
  simp only [MvPolynomial.eval_eq, Finset.mul_sum, Pi.smul_apply, smul_eq_mul, mul_pow, Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum]
  exact Finset.sum_congr rfl fun d m => by rw [← h.degree_eq_sum_deg_support m, mul_left_comm]

theorem exists_vanishing {X : Factor} (p : X.blocks.Spot) : ∃ x c, (vanishing {x} c).ideal = p.mark.ideal := by
  refine ⟨⟨.mk Qbar _ (p.1 ()).2.1, fun f m => (Count.aeval_rep (X.homogeneous m) _).2 ((p.1 ()).2.2 f m)⟩, p.2 (), funext fun u => iSup_congr fun i => ?_⟩
  simp only [Factor.Mark.ideal, Factor.Mark.product, vanishing, Blocks.Spot.mark, Blocks.pointMark, List.map_singleton]
  congr! 7
  obtain ⟨a, e⟩ := Projectivization.exists_smul_eq_mk_rep Qbar _ (p.1 ()).2.1
  refine Set.ext fun f => and_congr_left fun h => (and_iff_right h).trans ?_
  simp [← e, Units.smul_def, eval_smul_form h.choose_spec]

theorem SmoothOn.exists_bundle [IsHard (lin F)] [γ.HasSections] {X : Factor} {B : Problem X.blocks F Unit} (h : SmoothOn T γ B) (Y) [Embedded Y X.blocks] :
    ∃ C : Statement.Cycle γ X, AtPoints C.problem ∧ γ.cl Y C.problem = γ.cl Y B ∧ ∀ W : Statement.Cycle γ X, (∀ b ∈ C.problem, ∀ w ∈ W.problem, b.2 ⫫ w.2) →
      γ.IsCycle (tensor C.problem W.problem) ∧ γ.cl Y (tensor C.problem W.problem) = γ.cl Y B * γ.cl Y W.problem := by
  classical
  let P (m : X.blocks.Mark) := m = .zero ∨ ∃ x c, m = vanishing {x} c
  obtain ⟨π, same, idem, good⟩ : ∃ π : X.blocks.Mark → X.blocks.Mark, (∀ m, (π m).ideal = m.ideal) ∧ (∀ m, π (π m) = π m) ∧ ∀ m n, P n → n.ideal = m.ideal → P (π m) := by
    classical
    have : Nonempty X.blocks.Mark := ⟨.zero⟩
    choose! f a b using fun I (h : ∃ n, P n ∧ n.ideal = I) => h
    refine ⟨fun m => if ∃ n, P n ∧ n.ideal = m.ideal then f m.ideal else m, fun m => ?_, fun m => ?_, fun m n p e => (congrArg P (ite_eq_left ⟨n, p, e⟩)).mpr (a _ ⟨n, p, e⟩)⟩ <;>
      by_cases h : ∃ n, P n ∧ n.ideal = m.ideal <;> simp only [h, b, ite_true, ite_false]
  have c := isCycle h.flat.regular.choose_spec
  refine ⟨⟨Prod.map π id '' B, h.countable.image _, (cl_marks Y same B).1.2 c⟩, Set.forall_mem_image.2 fun w m => (h.spots w m).elim (fun z => good _ _ (.inl z) rfl)
    fun ⟨p, e⟩ => have ⟨x, c, k⟩ := exists_vanishing p; good _ _ (.inr ⟨x, c, rfl⟩) (e ▸ k), (cl_marks Y same B).2 c, fun W apart => ?_⟩
  have := h.countable.to_subtype
  have := W.countable.to_subtype
  obtain ⟨z, H⟩ := (h.self.choose_spec.apart h.countable).choose_spec Y
  have one := (H (.prodPUnit _) (e := (1 : Sym).toEmbedding) (A := ∅) (γ.regular_empty _) nofun (liesOn_univ _)).2
  rw [copy_refl, (γ.cl_empty Y).2, mul_one, show Projection.cross _ _ B _ = B by simp [Projection.cross, Set.univ_unique]; exact Set.image_id B] at one
  obtain ⟨b, rW⟩ := exists_regular W.isCycle W.countable
  obtain ⟨r, q⟩ : γ.RegularFrom (_ + 1) ((Projection.id _).cross (.refl _) (B.map evens) (W.problem.map odds)) ∧ _ := H (.refl _) (A := .range (Angles.Exact.halves ∘ .inl))
    ((regular_copy _ rW.1).2 rW) (liesOn_copy _ fun s => ⟨s, rfl⟩) (liesOn_copy _ (by simp))
  replace q : γ.cl Y ((Projection.id _).cross (.refl _) (B.map evens) (W.problem.map odds)) = z * γ.cl Y W.problem := q.trans (congrArg _ (W.isCycle.cl_copy Y _).2)
  have eq (φ ψ : F → F) := (congrArg₂ ((Projection.id _).cross (.refl _)) (Set.image_eq_range (Prod.map id (φ ∘ ·)) B) (Set.image_eq_range (Prod.map id (ψ ∘ ·)) W.problem)).trans
    (Projection.cross_range _ _ (fun k : B => k.1.1) (φ ∘ ·.1.2) (fun k : W.problem => k.1.1) (ψ ∘ ·.1.2))
  obtain ⟨r, q⟩ : γ.RegularFrom (b + 1 + (h.self.choose_spec.apart h.countable).choose + 1) (tensor B W.problem) ∧ γ.cl Y (tensor B W.problem) = z * γ.cl Y W.problem := by
    erw [eq] at r q
    rw [← q, show tensor B W.problem = _ from .trans (by erw [Set.image_id, Set.image_id]; unfold Projection.cross tensor; congr!) (eq id id)]
    refine cl_conjugate Y (fun s => (exists_conj (fun (b : B) (w : W.problem) => apart _ ⟨b, b.2, rfl⟩ w w.2) (s.toLeft.image (·.1)) (s.toRight.image (·.1))).imp fun θ h => ?_) r
    rintro (k | k) m a <;> dsimp only [Sum.elim_inl, Sum.elim_inr] <;> split_ifs
    exacts [h.1 _ (Finset.mem_image_of_mem _ (Finset.mem_toLeft.2 m)) _, by simp, h.2 _ (Finset.mem_image_of_mem _ (Finset.mem_toRight.2 m)) _, by simp]
  have u := cl_marks (γ := γ) Y same (tensor B W.problem)
  have v := cl_marks (γ := γ) Y same (tensor (Prod.map π id '' B) W.problem)
  rw [show Prod.map π id '' tensor _ _ = Prod.map π id '' tensor B W.problem by simp only [tensor, Set.image_union, Set.image_image2, Set.image2_image_left, Prod.map, idem, id]] at v
  have c := v.1.1 (u.1.2 (isCycle r))
  exact ⟨c, (v.2 c).symm.trans ((u.2 (isCycle r)).trans (one ▸ q))⟩

end GaussianVarieties.Product
