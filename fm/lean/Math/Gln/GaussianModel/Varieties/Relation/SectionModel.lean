import Gln.GaussianModel.Varieties.Relation.Defect

noncomputable section
namespace GaussianVarieties
open GaussianCohomology Filter Topology GaussianFoundations.Laurent Marked MulOpposite
open RamanujanBound (IsHard)
variable {S : Blocks} {F R C J α β : Type} [OpField F] [OpField R] [Fintype α] [Fintype β]

namespace Marked

theorem exists_generators (K : Set (α → F)) : ∃ (n : ℕ) (M : Fin n → α → F), (∀ f ∈ K, ∃ c : _ → F, f = fun a => ∑ k, M k a * c k) ∧
    ∀ k, ∀ ε > 0, ∃ (m : ℕ) (f : Fin m → K) (c : _ → F), ∀ a, ‖M k a - ∑ l, (f l).1 a * c l‖ ≤ ε := by
  let A := Submodule.span Fᵐᵒᵖ ((op ∘ ·) '' K)
  obtain ⟨B, le, fin, e⟩ := exists_closure A
  obtain ⟨n, M, span⟩ := Submodule.fg_iff_exists_fin_generating_family.1 (Module.Finite.iff_fg.1 fin)
  refine ⟨n, (unop <| M · ·), fun f m => ?_, fun k ε pos => ?_⟩
  · obtain ⟨c, e⟩ := (Submodule.mem_span_range_iff_exists_fun _).1 (span.ge (le (Submodule.subset_span ⟨f, m, rfl⟩)))
    exact ⟨unop ∘ c, funext fun a => by simpa using congr(unop ($e.symm a))⟩
  obtain ⟨D, l, fg, near⟩ := exists_fg_near A pos
  obtain ⟨p, mem, fix⟩ := exists_retraction_of_fg fg
  obtain ⟨m, c, f, sum⟩ := Submodule.mem_span_set'.1 (l (mem (M k)))
  choose g hg eq using fun l => (f l).2
  refine ⟨m, fun l => ⟨_, hg l⟩, unop ∘ c, fun a => le_trans (le_of_eq ?_) ((norm_le_realDim (LinearMap.proj a ∘ₗ (B.map (.id - p)).subtype)
    ⟨_, M k, span.le (Submodule.subset_span ⟨k, rfl⟩), rfl⟩).trans ?_)⟩
  · exact congrArg (fun x : F => ‖x‖) (by simp [← sum, ← eq])
  · linarith [realModuleDim_inf_ker_add_map (.id - p) B, realModuleDim_mono (le_inf (l.trans le) fun v m => by simp [fix v m] : D ≤ B ⊓ (LinearMap.id - p).ker)]

theorem sum_combination (ρ : F →+* F) (r : α → F) {m} (f : Fin m → α → F) (c : _ → F) (h : ∀ l, ∑ a, r a * ρ (f l a) = 0) : ∑ a, r a * ρ (∑ l, f l a * c l) = 0 := by
  simp only [map_sum, map_mul, Finset.mul_sum, ← mul_assoc]; rw [Finset.sum_comm]; simp [← Finset.sum_mul, h]

theorem exists_kernel (K : Set (α → F)) : ∃ (n : ℕ) (M : Fin n → α → F), (∀ (ρ : F →+* F) (r : α → F), (∀ f ∈ K, ∑ a, r a * ρ (f a) = 0) ↔ ∀ k, ∑ a, r a * ρ (M k a) = 0) := by
  obtain ⟨n, M, a, b⟩ := exists_generators K
  refine ⟨n, M, fun ρ r => ⟨fun h k => norm_le_zero_iff.1 (le_of_forall_gt fun ε pos => ?_), fun h f m => by obtain ⟨c, rfl⟩ := a f m; exact sum_combination _ _ _ _ h⟩⟩
  obtain ⟨δ, p, lt⟩ := exists_pos_mul_lt pos (Fintype.card α)
  obtain ⟨m, f, c, n⟩ := b k δ p
  rw [← sub_zero (∑ a, _), ← sum_combination ρ r _ c fun l => h _ (f l).2, ← Finset.sum_sub_distrib]
  exact (norm_sum_le_of_le (n := fun _ => δ) _ fun a _ => by grw [← mul_sub, ← map_sub, rank_mul_le_right, Neumann.norm_map, n]).trans_lt (by simpa)

theorem tendsto_dim_finite (f : Option J → F) (W : Conds J F α) : Tendsto (fun s : Finset W => (ofTuple f).dim (Subtype.val '' (s : Set W))) atTop (𝓝 ((ofTuple f).dim W)) := by
  classical
  let col (w : W) (a) := odds (w.1.2 a) * w.1.1.elim 1 (evens <| f ·)
  have mem (w : W) (r) : (ofTuple f).form w.1.2 r ∈ (ofTuple f).cond w.1.1 ↔ ∑ a, r a * col w a = 0 := by rcases w with ⟨⟨_ | _, _⟩, _⟩ <;> simp [col, Finset.sum_mul, mul_assoc]
  obtain ⟨n, M, a, b⟩ := exists_generators (.range col)
  refine tendsto_order.2 ⟨fun _ l => .of_forall fun _ => l.trans_le (realModuleDim_mono (sol_anti _ (by simp))), fun d l => ?_⟩
  obtain ⟨δ, p, lt⟩ := exists_pos_mul_lt (sub_pos.2 l) (Fintype.card α * n)
  choose m g c near using fun k => b k δ p
  choose w e using fun k l => (g k l).2
  filter_upwards [eventually_all.2 fun k => eventually_all.2 fun l => eventually_ge_atTop {w k l}] with s h
  let D : Matrix α (Fin n) F := .of fun a k => M k a - ∑ l, (g k l).1 a * c k l
  have x := realModuleDim_mono (A := (ofTuple f).sol (Subtype.val '' (s : Set W)) ⊓ D.vecMulLinear.ker) (B := (ofTuple f).sol W) fun r ⟨m, z⟩ =>
    (mem_sol _).2 ⟨((mem_sol _).1 m).1, fun v k => (mem ⟨v, k⟩ r).2 <| by
      obtain ⟨d, eq⟩ := a _ ⟨⟨v, k⟩, rfl⟩
      refine eq ▸ sum_combination (.id F) r M d fun k => ?_
      rw [← sum_combination (.id F) r (g k ·) (c k) fun l => e k l ▸ (mem _ r).1 (((mem_sol _).1 m).2 _ ⟨w k l, by simpa using h k l, rfl⟩)]
      simpa [D, Matrix.vecMul, dotProduct, mul_sub, sub_eq_zero] using congrFun z k⟩
  have y : rdim F (((ofTuple f).sol (Subtype.val '' (s : Set W))).map D.vecMulLinear) ≤ ∑ _ : α, ∑ _ : Fin n, δ :=
    (realModuleDim_mono LinearMap.map_le_range).trans ((mrank_le_sum D).trans (by gcongr; apply near))
  rw [dim, ← realModuleDim_inf_ker_add_map D.vecMulLinear]; simp at y; unfold dim at lt; linarith

variable {V : Type} [AddCommGroup V] [Module R V] (y : Marked R F S.Mark V) (W : Problem S F α) (W' : Problem S F β) (g : Matrix α β F)

theorem mem_conds {r} : r ∈ y.sol W.conds ↔ (∀ a, r a ∈ y.top) ∧ ∀ c ∈ W, y.form c.2 r ∈ y.mark c.1 := by rw [mem_sol, Problem.conds, Set.forall_mem_image]; rfl

theorem sol_ker (h : y.mark .zero = ⊥) : y.sol (Problem.conds (W ∪ .ker g)) = y.sol W.conds ⊓ (y.mat g).ker := by
  ext; simp only [Submodule.mem_inf, mem_conds, Set.mem_union, or_imp, forall_and, Problem.ker, Set.forall_mem_range, and_assoc, h, LinearMap.mem_ker, funext_iff]; rfl

theorem sol_comap : y.sol (Problem.conds (W ∪ W'.comap g)) = y.sol W.conds ⊓ (y.sol W'.conds).comap (y.mat g) := by
  ext; simp only [Submodule.mem_inf, Submodule.mem_comap, mem_conds, Set.mem_union, or_imp, forall_and, Problem.comap, Set.forall_mem_image, and_assoc, form_mat]
  exact and_congr_right fun t => and_congr_right' (and_iff_right fun _ => y.form_mem _ t).symm

def Conds.problem (m : J → S.Mark) (W : Conds J C α) : Problem S C α := Prod.map (·.elim .zero m) id '' W

theorem sol_problem (h : y.mark .zero = ⊥) (m) (W : Conds J F α) : y.sol (W.problem m).conds = (y.reindex m).sol W := by
  ext; rw [mem_conds, mem_sol, Conds.problem, Set.forall_mem_image]
  exact and_congr_right' (forall₂_congr fun | (none, _), _ => by rw [cond_none, ← h]; rfl | (some _, _), _ => .rfl)

end Marked

namespace Germs
variable [Algebra Qbar F] [Algebra Qbar R] {γ : Germs F R} {V : ℕ → Type} [∀ i, AddCommGroup (V i)] [∀ i, Module R (V i)] {w : ℕ → ℝ} {x : ∀ i, Marked R R J (V i)} {c : ℝ}
  {f : Option J → F} {a : S.ι → ℝ}

theorem IsModel.tendsto_dim (h : γ.IsModel w x c f) {W : Conds J C α} (fin : W.Finite) {l : C → ℕ → R} {b : C → F} (e : ∀ a, γ.HasGerm (l a) (b a)) :
    Tendsto (fun i => (x i).dim (W.map (l · i)) / w i) γ.filter (𝓝 (c * (ofTuple f).dim (W.map b))) := by
  obtain ⟨s, u⟩ := Conds.exists_uses fin
  have t := Marked.tendsto_dim γ.filter (u.map l).1 (γ.stage f)
  have map {D : Type} (φ : _ → D) : (W.map l).map φ = W.map (φ <| l ·) := Set.image_image ..
  simp only [map, γ.mk_lift', show ∀ a, _ = _ from e] at t
  rw [← dim_emb γ.emb.toOpHom (u.map b).1, Conds.map, Conds.map, Set.image_image]
  refine (t.const_mul c).congr_dist (Metric.tendsto_nhds.2 fun ε pos => ?_)
  obtain ⟨δ, p, lt⟩ := exists_pos_mul_lt pos (Fintype.card α)
  exact Eventually.mono (h.2 s δ p) fun i h => by simpa [Real.dist_eq, abs_sub_comm] using (h α _ (u.map _)).trans_lt (mul_comm δ _ ▸ lt)

theorem IsModel.tendsto (h : γ.IsModel w x c f) [∀ i, FinDim R (x i).top] (s v) : Tendsto (fun i => rdim R ((x i).solve s (γ.stage v i)) / w i) γ.filter (𝓝 (c * pair s v f)) :=
  ((γ.tendsto_pair_stage s v f).const_mul c).congr_dist (Metric.tendsto_nhds.2 fun _ pos =>
    (isNear_iff.1 (h.2 s _ (half_pos pos))).mono fun i h => by simpa [Real.dist_eq, abs_sub_comm] using (h (γ.stage v i)).trans_lt (half_lt_self pos))

variable (γ) in
abbrev Models (m : J → S.Mark) (a : S.ι → ℝ) := γ.IsModel (S.volume <| γ.n ·) fun i => (S.lineSpace R (γ.un S i) (γ.round a i)).reindex m

theorem IsModel.dim_eq {m : J → S.Mark} (h : γ.Models m a c f) (W : Conds J F α) : γ.dim (W.problem m) a = c * (ofTuple f).dim W := by
  refine tendsto_nhds_unique (γ.tendsto_dim_of_subset (l := atTop) (V := fun s : Finset W => Conds.problem m (Subtype.val '' (s : Set W))) (fun _ => Set.image_mono (by simp))
    (Set.forall_mem_image.2 fun v m => (eventually_ge_atTop {⟨v, m⟩}).mono fun _ l => ⟨v, ⟨⟨v, m⟩, by simpa using l, rfl⟩, rfl⟩) a) (((tendsto_dim_finite f W).const_mul c).congr fun s => ?_)
  have fin := s.finite_toSet.image Subtype.val
  refine tendsto_nhds_unique (h.tendsto_dim fin γ.is_lift) ((γ.tendsto_dim_lift (fin.image _) a).congr fun i => ?_) |> .trans (by simp [Conds.map, Function.comp_def, Prod.map])
  rw [Marked.dim, ← sol_problem (S.lineSpace R _ _) (Blocks.mark_zero (γ.un_pos_blocks S i)), ← Problem.sol_eq, S.cast_volume, Conds.problem, Conds.map, Problem.map, Set.image_image]
  exact congrArg (fun P : Problem S R α => rdim R (P.sol (γ.un S i) (γ.round a i)) / S.vol (S.units (γ.n i))) (by simp only [Set.image_image]; rfl)

variable (γ) [IsHard (lin F)] [γ.HasSections]

theorem eventually_models [Countable J] (m : J → S.Mark) (pos : ∀ k, 0 < a k) : ∀ᶠ c in atTop, ∃ f, γ.Models m a c f :=
  (isRational_of_finite (x := fun i => (S.lineSpace R (γ.un S i) (γ.round a i)).reindex m) fun s => HasSections.out (γ := γ) (fun j : s => m j) pos).eventually_isModel

theorem exists_dim_model {M : Set S.Mark} (count : M.Countable) (pos : ∀ k, 0 < a k) : ∃ c > 0, ∃ y : Marked F F S.Mark F, y.mark .zero = ⊥ ∧
    ∀ {α : Type} [Fintype α] (W : Problem S F α), (∀ w ∈ W, w.1 = .zero ∨ w.1 ∈ M) → γ.dim W a = c * rdim F (y.sol W.conds) := by
  classical
  have := count.to_subtype
  obtain ⟨c, f, h⟩ := (γ.eventually_models (Subtype.val : M → _) pos).exists
  let j (m) : Option M := if h : m ≠ .zero ∧ m ∈ M then some ⟨m, h.2⟩ else none
  refine ⟨c, h.1, ⟨(ofTuple f).act, (ofTuple f).top, fun m => (ofTuple f).cond (j m), (ofTuple f).act_top, fun c => (ofTuple f).act_cond c⟩, by simp [j], fun W sub => ?_⟩
  refine .trans (congrArg (γ.dim · a) ?_) ((h.dim_eq (Prod.map j id '' W)).trans (congrArg (fun A : Submodule F _ => c * rdim F A) ?_))
  · rw [Conds.problem, Set.image_image, Set.image_congr (g := id) fun w m => Prod.ext (by have := sub w m; simp only [Prod.map, j]; split_ifs <;> grind) (by rfl), Set.image_id]
  · ext; rw [mem_conds, mem_sol, Set.forall_mem_image]; rfl

theorem exists_gap_model {W : Problem S F α} {W' : Problem S F β} (h : W.Countable) (h' : W'.Countable) (pos : ∀ k, 0 < a k) : ∃ (c : ℝ) (y : Marked F F S.Mark F),
    y.mark .zero = ⊥ ∧ ∀ g, γ.dim (W ∪ .ker g) a = c * rdim F ↥(y.sol W.conds ⊓ (y.mat g).ker) ∧
      γ.gap W g W' a = c * (exc ((y.sol W.conds).map (y.mat g)) (y.sol W'.conds) + exc (y.sol W'.conds) ((y.sol W.conds).map (y.mat g))) := by
  obtain ⟨c, -, y, z, e⟩ := γ.exists_dim_model ((h.image Prod.fst).union (h'.image Prod.fst)) pos
  refine ⟨c, y, z, fun g => ?_⟩
  rw [gap, e (W ∪ .ker g), e W, e W', e (W ∪ _), Marked.sol_ker _ _ _ z, Marked.sol_comap, Omega.excess_add_excess]
  · exact ⟨rfl, by ring⟩
  · rintro w (m | ⟨w, m, rfl⟩); exacts [.inr (.inl ⟨w, m, rfl⟩), .inr (.inr ⟨w, m, rfl⟩)]
  · exact fun w m => .inr (.inr ⟨w, m, rfl⟩)
  · exact fun w m => .inr (.inl ⟨w, m, rfl⟩)
  · rintro w (m | ⟨_, rfl⟩); exacts [.inr (.inl ⟨w, m, rfl⟩), .inl rfl]

end Germs
end GaussianVarieties
