import Gln.GaussianModel.Varieties.Descent.Separation
import Gln.GaussianModel.Varieties.Heart.Main
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 2000
noncomputable section
namespace GaussianVarieties.Descent
open GaussianCohomology Formula GaussianFoundations.Laurent Filter
open GaussianFoundations (Site)
variable {F R : Type} [OpField F] [Algebra Qbar F] [OpField R] [Algebra Qbar R] [RamanujanBound.IsHard (lin R)] [AlgClosed R] [RamanujanBound.IsHard (lin F)] [AlgClosed F] [Saturated F]
  {S : Blocks} [Nonempty S.ι] (γ : Germs F R) [γ.HasSections] (Z : RamanujanBound.Variety Qbar) [Embedded Z S]

set_option maxHeartbeats 1600000 in
private theorem exists_classes : ∃ (n : ℕ) (x p cl : Fin n × Fin n → Λ Z γ), Submodule.span ℝ (.range fun k => cl (k, k)) = ⊤ ∧ (∀ k l, cl (k, l) = (1 / 2 : ℝ) • (cl (k, k) + cl (l, l))) ∧
    (∀ k, p k ∈ γ.rational Z ∧ (∀ y ∈ γ.rational Z, Λ.dot (x k - p k) y = 0) ∧ ((∀ x ∈ γ.rational Z, (∀ y ∈ γ.rational Z, Λ.dot x y = 0) → x = 0) → Λ.dot (x k - p k) (x k - p k) = 0)) ∧
    ∀ ξ, (∀ y ∈ γ.rational Z, Λ.dot ξ y = 0) → ξ ≠ 0 → ∃ η ≠ 0, ∀ k, Λ.dot (x k) ξ = Λ.dot η (cl k) := by
  obtain ⟨ι, _, conditions⟩ := exists_conditions γ Z
  obtain ⟨a₁, a₂, steps⟩ := exists_steps γ Z
  obtain ⟨_, ⟨K, rfl⟩, big⟩ := ((exists_smoother R S).and (eventually_gt_atTop (a₁ + a₂ + S.room))).exists
  obtain ⟨n, V, sV, span⟩ := exists_wild_basis γ Z
  choose E sE mean using fun k : Fin n × Fin n => Product.SmoothOn.exists_add (sV k.1) (sV k.2) Z
  have diag k : γ.all.cl Z (E (k, k)) = γ.all.cl Z (V k) := by rw [mean]; module
  obtain ⟨a₀, le, div, reg, meets⟩ := ((eventually_ge_atTop K.a).and <| S.eventually_divides.and <| (eventually_all.2 fun k => regular_of_flat (sE k).flat).and <|
    eventually_all.2 fun k => eventually_forall_ge_atTop.2 (Germs.Smooth.eventually_dim Z (sE k) a₁)).exists
  obtain ⟨B, C, grid, good⟩ := Heart.exists_bundleTriple_good R S a₀ K.len
  obtain ⟨P, state⟩ := exists_state ι γ good div
  have fresh {T : Set Site} (c : T.Countable) : ∃ l : Frame, Disjoint T (.range l) := let ⟨u, inj, new⟩ := Site.exists_new ℕ c; ⟨⟨u, inj⟩, Set.disjoint_right.2 (Set.forall_mem_range.2 new)⟩
  obtain ⟨l, d⟩ := fresh P.countable
  obtain ⟨frame, off⟩ := fresh (P.countable.union (Set.countable_range l))
  have count := P.countable.union ((Set.countable_range l).union (Set.countable_range frame))
  obtain ⟨h, away⟩ : ∃ h : Sym, Disjoint (P.sites ∪ (.range l ∪ .range frame)) (h '' (P.sites ∪ (.range l ∪ .range frame))) :=
    let ⟨e, r⟩ := Angles.Exact.exists_onto_compl count
    (Site.exists_extend count e.injective.injOn).imp fun h k => Set.disjoint_right.2 (Set.forall_mem_image.2 fun s m => r.subset ⟨s, (k s m).symm⟩)
  obtain ⟨A, rfl⟩ := exists_smoothedWindowData_frame_eq (γ := γ) (K := K) (v := P.mid.v) big.bot_lt (off.mono_left fun _ m => .inl (.inr (.inl (.inl m))))
    (fun _ => by have := (good.le_tw 1).2.2; simp only [P.mid.a_eq]; exact mod_cast by omega) P.mid.L_eq ((γ.regular_empty S).mono (by omega)).2
  obtain ⟨g, lE⟩ := exists_placed (sE · |>.countable) l
  have wild k : IsWild γ a₀ l ((E k).map (g • ·)) := ⟨(sE k).countable.image _, Set.forall_mem_image.2 fun c m => ((sE k).spots c m).elim (⟨none, ·.symm⟩) fun ⟨p, e⟩ => ⟨p, e.symm⟩,
    lE k, (regular_smul (X := Z) (reg k) g).1.2⟩
  have d' := d.mono_left (a := P.mid.sites) le_sup_right
  have off' := off.mono_left (Set.union_subset_union_left _ (Set.subset_union_right (t := P.mid.sites)))
  have fits k := P.mid.fits A d' off' (wild k) ((wild k).exact good P d)
  choose x cl using fun k => (fits k).exists_class Z
  have sub : P.mid.sites ∪ .range l ∪ .range A.frame ⊆ P.sites ∪ (.range l ∪ .range A.frame) := (Set.union_assoc ..).subset.trans
    (Set.union_subset_union_left _ Set.subset_union_right)
  obtain ⟨Y, Y', gY, gY', conditions⟩ := conditions A (away.mono sub (Set.image_mono sub))
  have each k : ∃ p ∈ γ.rational Z, (∀ y ∈ γ.rational Z, Λ.dot (Λ.cast γ.all γ (x k) - p) y = 0) ∧
      ((∀ x ∈ γ.rational Z, (∀ y ∈ γ.rational Z, Λ.dot x y = 0) → x = 0) → Λ.dot (Λ.cast γ.all γ (x k) - p) (Λ.cast γ.all γ (x k) - p) = 0) := by
    by_cases z : P.mid.wild ((E k).map (g • ·)) = ⊥; · exact ⟨0, zero_mem _, by simp [(fits k).class_bot (cl k) z]⟩
    obtain ⟨r, r0, M, I⟩ := state A l _ h Y Y' (wild k) z (disjoint_frames.2 (off.mono_left le_sup_right)) (d.union_right (off.mono_left le_sup_left)) away gY gY'
    obtain ⟨p, m, a, b⟩ := conditions (x := Λ.cast γ.all γ (x k)) (fits k) (cl k) I
    refine ⟨r⁻¹ • p, Submodule.smul_mem _ _ m, ?_⟩
    rw [← inv_smul_smul₀ r0.ne' (Λ.cast γ.all γ (x k)), ← smul_sub]
    exact ⟨fun y m => by rw [Λ.dot.map_smul₂, a y m, smul_zero], fun nd => by rw [Λ.dot.map_smul₂, map_smul, b nd, smul_zero, smul_zero]⟩
  choose p each using each
  refine ⟨n, _, p, fun k => Λ.cast γ.all γ (γ.all.cl Z (E k)), by simp only [diag]; exact span, fun k l => by simp only [diag]; exact mean (k, l), each, fun ξ perp ne => ?_⟩
  simpa only [(regular_smul (reg _) g).2] using exists_dot_ne P.mid A d' off' (steps · K) (by omega) le (good.le_tw · |>.2.2) good.rank_pos wild
    (fun k b l N r o => by rw [twisted, (regular_smul (reg k) g).2]; exact meets k b l g N _ r o (by rw [compl_compl]; exact lE k)) fits (x := (Λ.cast γ.all γ <| x ·)) cl perp ne

theorem rational_of_saturated : γ.rational Z = ⊤ := by
  obtain ⟨n, x, p, cl, span, mean, good, linear⟩ := exists_classes γ Z
  have perp k {ξ} (h : ∀ y ∈ γ.rational Z, Λ.dot ξ y = 0) : Λ.dot (x k - p k) ξ = Λ.dot (x k) ξ := by rw [Λ.dot.map_sub₂, Λ.dot_comm (p k), h _ (good k).1, sub_zero]
  have separate ξ (h : ∀ y ∈ γ.rational Z, Λ.dot ξ y = 0) (z : ∀ k, Λ.dot (x (k, k) - p (k, k)) ξ = 0) : ξ = 0 := by_contra fun ne => by
    obtain ⟨η, ne, e⟩ := linear ξ h ne
    exact ne (Λ.eq_zero_of_dot fun y => (Submodule.span_le (p := (Λ.dot η).toLinearMap.ker)).2 (Set.range_subset_iff.2 fun k => ((perp _ h).trans (e _)).symm.trans (z k)) (span.ge trivial))
  have half k l ξ (h : ∀ y ∈ γ.rational Z, Λ.dot ξ y = 0) : 2 * Λ.dot (x (k, l) - p (k, l)) ξ = Λ.dot (x (k, k) - p (k, k)) ξ + Λ.dot (x (l, l) - p (l, l)) ξ := by
    obtain rfl | ne := eq_or_ne ξ 0; · simp
    obtain ⟨η, -, e⟩ := linear ξ h ne
    simp only [perp _ h, e]; rw [mean k l, map_smul, map_add, smul_eq_mul]; ring
  have null k := (good k).2.2 fun ξ m h => separate ξ h fun _ => (good _).2.1 ξ m
  have zero l := separate _ (good (l, l)).2.1 fun k => by
    linarith [half k l _ (good (k, l)).2.1, half k l _ (good (k, k)).2.1, half k l _ (good (l, l)).2.1, null (k, l), null (k, k), null (l, l),
      Λ.dot_comm (x (k, l) - p (k, l)) (x (k, k) - p (k, k)), Λ.dot_comm (x (k, l) - p (k, l)) (x (l, l) - p (l, l)), Λ.dot_comm (x (k, k) - p (k, k)) (x (l, l) - p (l, l))]
  exact Submodule.eq_top_of_finrank_eq ((Submodule.finrank_le _).antisymm ((LinearMap.finrank_le_finrank_of_injective (f := (Λ.dot (X := Z) (γ := γ)).toLinearMap₁₂.compl₂ (γ.rational Z).subtype)
    ((injective_iff_map_eq_zero _).2 fun ξ z => separate ξ (fun y m => congr($z ⟨y, m⟩)) (by simp [zero]))).trans_eq Subspace.dual_finrank_eq))
end GaussianVarieties.Descent
