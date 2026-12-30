import Gln.GaussianModel.Varieties.Relation.ToricBundleProduct

noncomputable section
namespace GaussianVarieties
open GaussianCohomology Filter Topology GaussianFoundations.Laurent Marked TensorProduct MulOpposite
open GaussianFoundations (Site)
open RamanujanBound (IsHard copyAlong)
open FormsAsCovers.Hall.Angles.Values (copy_copy)
open Fintype (card)
variable {S : Blocks} {F R J α : Type} [OpField F] [OpField R] [Fintype α] [DecidableEq α]

namespace Omega

theorem exists_patch (e a b : Site ↪ Site) (h : ∀ s t, a s ≠ b t) :
    ∃ ρ : F →+* F, (∀ x, ρ (copyAlong e x) = copyAlong a x) ∧ (∀ x, Lies (Set.range e)ᶜ x → ρ x = copyAlong b x) ∧ ∃ k, ρ = copyAlong k ∧ Set.range k ⊆ .range a ∪ .range b := by
  classical
  let k : Site ↪ Site := (Equiv.sumCompl (· ∈ Set.range e)).symm.toEmbedding.trans ⟨Sum.elim (a ∘ (Equiv.ofInjective e e.2).symm) (b ∘ Subtype.val),
    (a.2.comp (Equiv.injective _)).sumElim (b.2.comp Subtype.val_injective) fun _ _ => h _ _⟩
  refine ⟨copyAlong k, fun x => ?_, fun x l => ?_, k, rfl, Set.range_subset_iff.2 fun s => ?_⟩
  · rw [copy_copy]; congr 2; ext s; simp [k, Equiv.sumCompl_symm_apply_of_pos (Set.mem_range_self (f := e) s)]
  · obtain ⟨T, sub, c, l⟩ := l.exists_countable
    obtain ⟨g, h, _⟩ := FormsAsCovers.Hall.Angles.Values.exists_copy c l b
    rw [RamanujanBound.copyAlong_eq l h, RamanujanBound.copyAlong_eq l (g := g) fun s m => (h s m).trans (by simp [k, Equiv.sumCompl_symm_apply_of_neg (p := (· ∈ Set.range e)) (sub m)])]
  · obtain ⟨s | s, rfl⟩ := (Equiv.sumCompl (· ∈ Set.range e)).surjective s <;> simp [k, -Equiv.sumCompl_apply_inl, -Equiv.sumCompl_apply_inr]

theorem exists_cut [Countable J] (K : Set (α → F)) (G : Option J → F) (sub : ∀ a, Pi.single a (G none) ∈ K) (small : card α * (1 - ‖G none‖) ≤ 1) :
    ∃ (f : Option J → F) (P : Matrix α Unit F) (Q : Matrix Unit α F), ∀ (y : Marked F F J F) s,
      letI A (r : α → F) := (∀ a, r a ∈ y.top) ∧ (∀ k ∈ K, y.form k r = 0) ∧ ∀ j ∈ s, ∀ a, y.act (op (G j)) (r a) ∈ y.mark j
      (∀ r, A r → (∀ i, y.mat P r i ∈ y.solve s f) ∧ y.mat Q (y.mat P r) = r) ∧ ∀ v, (∀ i, v i ∈ y.solve s f) → A (y.mat Q v) ∧ y.mat P (y.mat Q v) = v := by
  obtain ⟨n, M, h⟩ := exists_kernel K
  let N (j : Option J) : Matrix α (Fin n ⊕ α) F := .of fun a => j.elim (Sum.elim (M · a) 0) fun j => Sum.elim 0 (Pi.single a (G j))
  obtain ⟨f, P, Q, fold⟩ := exists_folds (ι := Unit) N <| by
    have a := realDim_ker_add_lrank (N none).vecMulLinear
    have b := realDim_ker_add_lrank (Matrix.diagonal fun _ : α => G none).vecMulLinear
    have c := realModuleDim_mono (A := (N none).vecMulLinear.ker) (B := (Matrix.diagonal fun _ : α => G none).vecMulLinear.ker) fun r z => funext fun a =>
      (Matrix.vecMul_diagonal ..).trans (by simpa [Pi.single_apply] using (h (.id F) r).2 (congrFun z <| .inl ·) _ (sub a))
    rw [← mrank] at a b; simp at a b ⊢; linarith
  refine ⟨f, P, Q, fun y s => fold.maps y fun r => and_congr_right' (.trans (and_congr ?_ (forall_congr' fun j => ?_)) Option.forall.symm)⟩
  · obtain ⟨ρ, e⟩ : ∃ ρ : F →+* F, ∀ c v, y.act (op c) v = v * ρ c := ⟨((RingEquiv.moduleEndSelf F).symm.toRingHom.comp y.act).unop, fun c v => by
      simpa using map_smul (y.act (op c)) v 1⟩
    simp [N, e, h]
  · simp [N, Pi.single_apply, apply_ite op, apply_ite y.act, DFunLike.ite_apply]

end Omega

namespace Germs
open Omega
variable [Algebra Qbar F] [Algebra Qbar R] {γ : Germs F R} {μ : ∀ ⦃α : Type⦄ [Fintype α], Problem S F α → ℝ} {W W' : Problem S F α} {N a : ℕ} {δ : ℝ}

variable (γ W) in
abbrev lifted (i : ℕ) : Problem S R α := (γ.chosenLift W i).map odds

def _root_.GaussianVarieties.Omega.unmarked (G : Option (needed W (a, δ)) → F) : Problem S F α :=
  .range fun k => (.zero, Sum.elim (Pi.single · (G none)) (fun w : W => (w.1.2 · * G (some (needed.of W _ (.inr w))))) k)

theorem exists_base {G : Option (needed W (a, δ)) → F} {e : Site ↪ Site} (model : γ.Models (·.1) (fun _ => a) N G) (apart : ∀ w ∈ W, ∀ a, Lies (Set.range e)ᶜ (w.2 a, γ.lift (w.2 a)))
    (big : ∀ i, (card α + 1) * Module.finrank Qbar (S.sections (γ.round (fun _ => a) i)) ≤ N * S.volume (γ.n i)) (count : W.Countable) :
    ∃ f P, Iso (problem (·.dual δ) W (copyAlong e <| G <| ·.map (needed.of W (a, δ)))) P (tuple (Blocks.Spot.dual δ) f) ∧
      Iso (unmarked (copyAlong e <| G ·)) P (piece (Blocks.Spot.dual δ) ∅ f) ∧ ∀ s (v : Option S.Spot → F) (l : ℕ → Option S.Spot → R), (∀ j, γ.HasGerm (l · j) (v j)) →
        Tendsto (fun i => rdim R ↥(rows S R α (S.degree (γ.n i) a) ⊓ Omega.both (γ.n i) (γ.lifted W i) s (l i)) / S.volume (γ.n i)) γ.filter (𝓝 (N * pair s v f)) := by
  let spot (p : S.Spot) : needed W (a, δ) := ⟨p.mark, .inl (.inl p), rfl⟩
  let own (w : W) := needed.of W (a, δ) (.inr w)
  let K : α ⊕ W → α → F := Sum.elim (Pi.single · (copyAlong e (G none))) fun w => (w.1.2 · * copyAlong e (G (own w)))
  obtain ⟨f, P, Q, fold⟩ := exists_cut (.range K) (copyAlong e <| G <| ·.map spot) (fun a => ⟨.inl a, rfl⟩) <| by
    have := le_of_tendsto' (b := (N : ℝ)) ((model.tendsto ∅ 0).const_mul (card α : ℝ)) fun i => by
      grw [solve, realModuleDim_mono inf_le_left]
      erw [rdim_baseChange_eq_finrank]; rw [ ← mul_div_assoc, div_le_iff₀ (γ.volume_pos S i)]
      exact_mod_cast (Nat.mul_le_mul_right _ (Nat.le_succ _)).trans (big i)
    rwa [pair_zero, mul_left_comm, mul_le_iff_le_one_right model.1, ← Neumann.norm_map (copyAlong e)] at this
  have iso (y : Marked F F S.Mark F) {A : Submodule F (α → F)} {B : Submodule F (Unit → F)}
      (p : ∀ r ∈ A, y.mat P r ∈ B ∧ y.mat Q (y.mat P r) = r) (q : ∀ r ∈ B, y.mat Q r ∈ A ∧ y.mat P (y.mat Q r) = r) :
      (∀ r ∈ A, y.mat P r ∈ B ∧ (y.mat P r = 0 → r = 0)) ∧ rdim F B ≤ rdim F A := ⟨fun r m => ⟨(p r m).1, fun z => by rw [← (p r m).2, z, map_zero]⟩,
    (realDim_map_eq₂ (g := y.mat Q) fun r m z => by rw [← (q r m).2, z, map_zero]).ge.trans (realModuleDim_mono (Submodule.map_le_iff_le_comap.2 fun r m => (q r m).1))⟩
  refine ⟨f, P, fun y z => ?_, fun y z => ?_, fun s v l is => ?_⟩
  · have (r : _) : r ∈ y.sol (problem (·.dual δ) W (copyAlong e <| G <| ·.map (needed.of W (a, δ)))).conds ↔ ∀ s : Finset S.Spot,
        (∀ a, r a ∈ y.top) ∧ (∀ k ∈ Set.range K, y.form k r = 0) ∧ ∀ j ∈ s, ∀ a, y.act (op (copyAlong e (G (spot j)))) (r a) ∈ y.mark (j.dual δ) := by
      refine .trans (b := _ ∧ _ ∧ ∀ j, _) ?_ ⟨fun h s => ⟨h.1, h.2.1, fun j _ => h.2.2 j⟩, fun h => ⟨(h ∅).1, (h ∅).2.1, fun j => (h {j}).2.2 j (by simp)⟩⟩
      simp only [mem_conds, problem, Set.forall_mem_range, Sum.forall, Sum.elim_inl, Sum.elim_inr, z, and_assoc]
      refine and_congr_right' (and_congr_right' (and_comm.trans (and_congr_right' (Prod.forall.trans (forall₂_congr fun p b => ?_)))))
      rw [form_apply, Finset.sum_eq_single b] <;> simp +contextual [needed.of, spot]
    have mem (v) : v ∈ y.sol (tuple (Blocks.Spot.dual δ) f).conds ↔ ∀ s i, v i ∈ (y.reindex (Blocks.Spot.dual δ)).solve s f := by
      simp only [tuple, sol_problem _ z, mem_sol, Set.forall_mem_range, mem_solve, form_apply, Fintype.sum_unique]
      exact ⟨fun h _ _ => ⟨h.1 _, fun j _ => h.2 j⟩, fun h => ⟨fun i => (h ∅ i).1, fun j => (h j.toFinset _).2 j (by simp)⟩⟩
    replace fold := fold (y.reindex (Blocks.Spot.dual δ))
    exact iso y (fun r m => ⟨(mem _).2 fun s => ((fold s).1 r ((this r).1 m s)).1, ((fold ∅).1 r ((this r).1 m ∅)).2⟩)
      fun v m => ⟨(this _).2 fun s => ((fold s).2 v ((mem v).1 m s)).1, ((fold ∅).2 v ((mem v).1 m ∅)).2⟩
  · obtain ⟨p, q⟩ := fold (y.reindex (Blocks.Spot.dual δ)) ∅
    have (r : _) : r ∈ y.sol (unmarked (copyAlong e <| G ·)).conds ↔ (∀ a, r a ∈ y.top) ∧ ∀ k ∈ Set.range K, y.form k r = 0 := by
      simp only [mem_conds, unmarked, Set.forall_mem_range, z]; rfl
    rw [piece, sol_problem _ z, sol_tuple]
    exact iso y (fun r m => (p r (((this r).1 m).imp_right (⟨·, by simp⟩))).imp_left Set.mem_univ_pi.2) fun v m => (q v (m · trivial)).imp_left fun h => (this _).2 ⟨h.1, h.2.1⟩
  let far := od.trans (ev.trans ev)
  let C : Conds (needed W (a, δ)) F α := (.range fun w : W => (some (own w), (copyAlong far <| w.1.2 ·))) ∪
    .range fun p : s.insertNone × α => (p.1.1.map spot, Pi.single p.2 (odds (v p.1)))
  convert (((lifts_honest_of_countable count).tight.copy far).union (fun p : s.insertNone × α => p.1.1.elim .zero (·.mark)) (x := fun i p => Pi.single p.2 (odds (l i p.1)))
    (c := fun p => Pi.single p.2 (odds (v p.1))) fun _ _ => ((is _).copy od).single ..).tendsto fun _ => a using 2 with i
  · rw [show γ.round (fun _ => a) i = _ from γ.round_int a i]
    refine congrArg (fun A : Submodule R _ => rdim R A / _) (Submodule.ext fun r => ?_)
    simp only [Omega.both, each, Submodule.mem_inf, Submodule.mem_iInf, Submodule.mem_comap, mem_solutions, Problem.mem_sol, Set.mem_union, or_imp, forall_and, Problem.map, piece,
      Conds.problem, Conds.ofTuple, Set.forall_mem_image, Set.forall_mem_range]
    refine and_congr Set.mem_univ_pi (and_congr (by simp [far, ← copy_copy, copyAlong_od, -Prod.forall]) (forall_comm.trans (.trans ?_ Prod.forall.symm)))
    simpa [Pi.single_apply, ite_tmul, -Prod.forall] using forall_congr' fun _ => forall_comm
  refine .trans (congrArg _ ?_) ((IsModel.dim_eq model C).symm.trans (congrArg (γ.dim · _) ?_))
  · obtain ⟨_, x, y, k, rfl, sub⟩ := exists_patch (F := F) e ev (far.trans od) (by simp)
    let L : α ⊕ (α ⊕ W) ⊕ s × α → α → F := Sum.elim (Pi.single · (evens (v none)))
      (Sum.elim (odds <| K · ·) fun p => Pi.single p.2 (odds (copyAlong e (G (spot p.1))) * evens (v p.1.1)))
    obtain ⟨n, M, ker⟩ := exists_kernel (.range L)
    have dim (ρ : F →+* F) {A : Submodule F (α → F)} (h : ∀ r, r ∈ A ↔ ∀ l, ∑ a, r a * ρ (L l a) = 0) : rdim F A = rdim F (α → F) - mrank (Matrix.transpose (.of M)) := by
      rw [← mrank_map _ ρ, ← realDim_ker_add_lrank ((Matrix.transpose (.of M)).map ρ).vecMulLinear, show A = ((Matrix.transpose (.of M)).map ρ).vecMulLinear.ker from
        Submodule.ext fun r => (h r).trans ((Set.forall_mem_range.symm.trans (ker ρ r)).trans funext_iff.symm)]
      exact (add_sub_cancel_right ..).symm
    obtain ⟨p, q⟩ := fold (ofTuple v) s
    refine .trans (b := rdim F ((Submodule.pi .univ fun _ : Unit => (ofTuple v).solve s f).map ((ofTuple v).mat Q))) ?_ ((dim (.id F) fun r => ?_).trans
      (dim (copyAlong (merge k (od.trans od) fun s t => by obtain ⟨_, e⟩ | ⟨_, e⟩ := sub ⟨s, rfl⟩ <;> simp [← e, far])) fun r => ?_).symm)
    · rw [realDim_map_eq₂ fun v m z => by rw [← (q v (m · trivial)).2, z, map_zero], Marked.rdim_submodule_pi_eq_sum, pair_comm]; simp [pair]
    · refine .trans ⟨by rintro ⟨v, m, rfl⟩; exact (q v (m · trivial)).1, fun h => ⟨_, fun i _ => (p r h).1 i, (p r h).2⟩⟩ ?_
      beta_reduce
      rw [Set.forall_mem_range, Sum.forall (β := _ ⊕ _), Sum.forall (α := _ ⊕ _), Prod.forall (α := s)]; simp [L, Pi.single_apply, mul_assoc, -Prod.forall, -Sum.forall]
    · simp only [mem_sol, C, Set.mem_union, or_imp, forall_and, Set.forall_mem_range, Sum.forall, Prod.forall (β := α), Subtype.forall (p := (· ∈ s.insertNone)), Option.forall]
      simp [L, K, Pi.single_apply, apply_ite (odds (R := F)), apply_ite (copyAlong (R := F) _), copyAlong_merge_odds, merge_evens, x, fun (w : W) a => y _ (lies_prod.1 (apart w w.2 a)).1,
        ← copy_copy, copyAlong_od, copy_ev, Finset.sum_mul, ← mul_assoc, (commute_halves (F := F) ..).right_comm, -Prod.forall]; tauto
  · simp only [C, Conds.problem, Set.image_union, ← Set.range_comp, Problem.map, Set.image_eq_range _ W]
    exact congrArg₂ _ rfl (congrArg Set.range (funext fun | (⟨none, _⟩, _) | (⟨some _, _⟩, _) => rfl))

theorem IsOmega.exists_val [IsHard (lin F)] [γ.HasSections] (h : γ.IsOmega W (a, δ) N W') (count : W.Countable) {b₀} [NeZero b₀] (reg : γ.RegularFrom b₀ W') (t : γ.Test b₀ μ) :
    ∃ θ, γ.Val b₀ μ (Blocks.Spot.dual δ) θ (N * μ W') ∧ ∀ s v,
      Tendsto (fun i => rdim R ↥(rows S R α (S.degree (γ.n i) a) ⊓ Omega.both (γ.n i) (γ.lifted W i) s (γ.stage v i)) / S.volume (γ.n i)) γ.filter (𝓝 (θ s v)) := by
  obtain ⟨G, e, model, apart, big, rfl⟩ := h
  obtain ⟨f, P, iso, -, lim⟩ := exists_base model apart big count
  replace iso := t.iso iso reg.1 countable_tuple
  exact ⟨_, ⟨N, by simp, f, fun _ _ => rfl, iso.1.1 reg, by rw [iso.2 reg]⟩, fun s v => lim s v _ fun _ => γ.is_lift _⟩

end Germs
end GaussianVarieties
