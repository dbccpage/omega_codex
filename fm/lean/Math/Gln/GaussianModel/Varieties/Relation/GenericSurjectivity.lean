import Gln.GaussianModel.Varieties.Relation.GenericBundleProduct

noncomputable section
namespace GaussianVarieties.Germs
open GaussianCohomology Filter Topology GaussianFoundations.Laurent Marked TensorProduct Omega
open Heart (Probes)
open RamanujanBound (IsHard)
open Fintype (card)
variable {S : Blocks} {F R K β : Type} [OpField F] [Algebra Qbar F] [OpField R] [Algebra Qbar R] [Fintype K] [Fintype β] {α : K → Type} [∀ k, Fintype (α k)]
  [∀ k, DecidableEq (α k)] (γ : Germs F R) (W : ∀ k, Problem S F (α k))

structure Setting where
  (b L : ℕ)
  B : Probes R S.width
  C : ℝ
  grid : Finset ℤ
  e : Bool → K → R
  le : b ≤ L
  good : B.Good S L C (2 * S.room) grid
  regular (k) : γ.RegularFrom S.room (W k)
  lipschitz (k) : γ.Lipschitz (W k) b L L
  isKernel (k) : γ.IsKernel (W k) L
  idem (p k) : e p k * e p k = e p k
  small (p) : ∑ k, ‖e p k‖ ≤ 1 ∧ (∑ k, ‖e p k‖) * (L * C) ≤ 1
  balanced : γ.Balanced W (fun k => ‖e true k‖ - ‖e false k‖) b L

theorem stage_vol (i) : (Omega.stage S R (γ.n i)).vol (γ.n i) = γ.scale S i := congrArg _ (S.cast_volume _).symm

theorem lifted_empty (i) : γ.lifted (∅ : Problem S F β) i = ∅ := by simp [lifted, chosenLift, Problem.map]

variable {γ W}

theorem Transverse.defects {G} (h : γ.Transverse (S := S) G) {grid : Finset ℤ} (high : ∀ a ∈ grid, 2 * S.room ≤ a) {ε : ℝ} (pos : 0 < ε) :
    ∀ᶠ s in atTop, ∀ᶠ i in γ.filter, Heart.defects (γ.n i) (.ofTuple s (γ.stage G i) fun _ : Unit => 1) grid ≤ ε * S.volume (γ.n i) := by
  filter_upwards [(tendsto_finsetSum grid fun a _ => γ.tendsto_defect_of_subset (piece_subset (m := Blocks.Spot.mark) (f := G)) eventually_piece fun _ => a).eventually_lt_const
    ((Finset.sum_eq_zero fun a m => h.1.2 _ fun _ => mod_cast by have := high a m; omega).trans_lt pos)] with s lt
  filter_upwards [(tendsto_finsetSum grid fun a _ => γ.tendsto_lift (W := piece (·.mark) s G) (Problem.tame_homology fun _ => a) ((Conds.uses_ofTuple ..).1.image _)).eventually_le_const lt]
  simp only [scaled, ← Finset.sum_div, ← S.cast_volume, div_le_iff₀ (γ.volume_pos S _)]
  refine fun i => le_of_eq_of_le (Finset.sum_congr rfl fun a _ => ?_)
  have (g : _) : ((S.lineSpace R (γ.un S i) g).reindex Blocks.Spot.mark).sol (.ofTuple s (γ.stage G i) fun _ : Unit => 1) = ((piece (·.mark) s G).map (γ.lift · i)).sol (γ.un S i) g := by
    rw [← sol_problem (S.lineSpace ..) (Blocks.mark_zero (γ.un_pos_blocks S i)), ← Problem.sol_eq]
    simp [piece, Conds.problem, Conds.ofTuple, Problem.map, Set.image_image, Function.comp_def]
  have same (P : Problem S R Unit) : P.map id = P := Set.image_id _
  rw [defect_eq (.refl ..) fun _ _ => rfl, ← same (Problem.map _ _), homology_eq, show (fun k => ⌈(a : ℝ) * _⌉) = _ from γ.round_int a i]
  exact congrArg _ (funext fun T => by simp only [this, terms, rows_inf, add_mul, same]; exact Submodule.map_id _)

namespace Setting
variable (h : γ.Setting W) {i : ℕ} {Q : Conds S.Spot R Unit} {T : Marked.Formula S.Spot R Unit} {s : Finset S.Spot} {η δ ε : ℝ}

theorem high : S.room ≤ h.B.mid.tw 1 := by have := (h.good.le_tw 1).2.2; omega

abbrev image (k : K) (i : ℕ) (T : Marked.Formula S.Spot R Unit) : ℝ :=
  γ.inside (W k) i (solved (γ.n i) h.B.mid T.conds h.b) - γ.inside (W k) i (solved (γ.n i) h.B.mid T.conds h.b ⊓ (output (γ.n i) h.B.mid T).ker)

theorem windows {A : h.B.Part (Omega.stage S R (γ.n i)) (γ.n i) Q} (p : A.Improves h.L h.C T s η (δ * γ.scale S i)) (pos : 0 ≤ δ) :
    Window (γ.n i) (h.B.mid.tw 1) h.L (δ * (card (Fin A.N × h.B.mid.cx.V 1 × (turn S.width (γ.n i)).μ) * S.volume (γ.n i))) (A.mid · |>.map flat₂.toLinearMap) ∧
      Window (γ.n i) (h.B.mid.tw 1) h.L (δ * (card (Unit × h.B.mid.cx.V 1 × (turn S.width (γ.n i)).μ) * S.volume (γ.n i))) (A.base · |>.map flat.toLinearMap) := by
  have comm (c x : R) : Commute (spare c) ((Omega.stage S R (γ.n i)).e x) := commute_spare c x
  refine ⟨window flat₂ (m := A.N * card (turn S.width (γ.n i)).μ) (fun _ _ => rfl) ⟨?_, ?_⟩ A.fg pos (fun v => ?_) fun a l => (p.regular a l).trans_eq (by ring),
    window flat (m := card (turn S.width (γ.n i)).μ) (fun _ _ => rfl) ⟨?_, ?_⟩ A.base_fg pos (fun v => ?_) fun a l => (p.base_regular a l).trans (by positivity)⟩
  · rintro a _ ⟨r, m, rfl⟩ k t; exact (((mem_sol _).1 (A.mid_le a m k.1 t)).1 ()).1 k.2 t
  · rintro a b _ _ c ⟨f, d, rfl⟩ ⟨r, m, rfl⟩; exact ⟨_, A.times_mem (comm c) d m, rfl⟩
  · have : Nonempty _ := ⟨v.2.1⟩; norm_cast; simpa [A.pos] using Nat.le_mul_of_pos_left _ Fintype.card_pos
  · rintro a _ ⟨r, m, rfl⟩ k t; exact (A.base_le a m k.1 t).1 k.2 t
  · rintro a b _ _ c ⟨f, d, rfl⟩ ⟨r, m, rfl⟩; exact ⟨_, A.times_base (comm c) d m, rfl⟩
  · have : Nonempty _ := ⟨v.2.1⟩; norm_cast; simpa using Nat.le_mul_of_pos_left _ Fintype.card_pos

theorem inside_le (k) (pos : 0 < ε) : ∃ a ≤ h.L, ∀ᶠ η in 𝓝 0, ∀ B, ∀ᶠ i in γ.filter, ∀ {A : ℤ → Submodule R (Unit → h.B.mid.Space (Omega.stage S R (γ.n i)))} T, card T.β ≤ B →
    Window (γ.n i) (h.B.mid.tw 1) h.L (η * (card (Unit × h.B.mid.cx.V 1 × (turn S.width (γ.n i)).μ) * S.volume (γ.n i))) (A · |>.map flat.toLinearMap) →
      γ.inside (W k) i ((A h.b).map flat.toLinearMap) ≤ h.image k i T + h.L * exc (A a) ((on (γ.n i) h.B.mid a).val T) + ε * γ.scale S i := by
  obtain ⟨a, l, lip⟩ := h.lipschitz k
  obtain ⟨δ, p, lt⟩ := exists_pos_mul_lt pos (card (h.B.mid.cx.V 1))
  refine ⟨a, l, (lip _ h.high δ p).mono fun η lip B => (lip B).mono fun i lip A T few w => ?_⟩
  refine (lip (output _ _ T) w (graded_solved T.conds) (by simp; gcongr) (output_mul T)).trans (add_le_add (add_le_add_right (le_of_eq (congrArg _ ?_)) _) ?_)
  · rw [map_output, exc,
      ← Submodule.map_inf _ flat.injective, rdim_map_linearEquiv, rdim_map_linearEquiv, exc]
  · grw [← lt.le]; simp; linarith

theorem mid_le (k) (pos : 0 < ε) : ∀ᶠ δ in 𝓝[>] 0, ∀ B, ∀ᶠ i in γ.filter, ∀ {Q T s η} {A : h.B.Part (Omega.stage S R (γ.n i)) (γ.n i) (α := Unit) Q}, card T.β ≤ B →
    A.Improves h.L h.C T s η (δ * γ.scale S i) →
      γ.inside (W k) i ((A.mid h.b).map flat₂.toLinearMap) ≤ A.N * (h.image k i T + h.L * h.C * (A.gain T + δ * γ.scale S i) + 4 * ε * γ.scale S i) := by
  obtain ⟨a, l, base⟩ := h.inside_le k pos
  obtain ⟨ρ, p, lt⟩ := exists_pos_mul_lt pos (card (h.B.mid.cx.V 1))
  filter_upwards [nhdsWithin_le_nhds (base.and (((continuous_const_mul (h.L : ℝ)).tendsto' 0 0 (mul_zero _)).eventually_le_const pos)), self_mem_nhdsWithin]
    with δ ⟨base, small⟩ (dp : 0 < δ) B
  filter_upwards [base B, h.isKernel k (h.B.mid.tw 1 + h.b) (by have := h.high; omega) ρ p] with i base ⟨N, np, β, ν, m, few, comm, near⟩ Q T s η A size imp
  obtain ⟨x, y⟩ := h.windows imp dp.le
  have one := (abs_le.1 (near _ (x.le h.b) (x.stable _))).2
  have two := (abs_le.1 (near _ (y.le h.b) (y.stable _))).1
  have three := imp.killed m (fun _ _ x => comm _ (commute_spare · x) ..) h.b h.le
  rw [rdim_killed_eq_rdim_cross flat₂ fun _ _ => rfl, rdim_killed_eq_rdim_cross flat (A := A.base _) fun _ _ => rfl, div_le_iff₀ (Nat.cast_pos.2 A.pos)] at three
  have pos := A.N.cast_nonneg (α := ℝ)
  simp only [Fintype.card_prod, Fintype.card_fin, Fintype.card_unit, Nat.cast_mul, Nat.cast_one] at one two
  refine le_of_mul_le_mul_left ?_ np
  linear_combination one + (A.N : ℝ) * two + three + (N * A.N : ℝ) * base T size y + (N * A.N * h.L : ℝ) * imp.excess a l +
    (A.N : ℝ) * δ * γ.scale S i * few + N * A.N * γ.scale S i * (small + 2 * lt.le)

abbrev term (j : Option K) : Jets.Idx × Heart.Bundle R S.width × ℤ := j.rec (.of Unit, h.B.tgt, 0) fun k => (.of (α k), h.B.mid, h.b)

abbrev problem (p : Bool) (i : ℕ) (j : Option K) : Problem S R (h.term j).1 := j.rec (γ.lifted (∅ : Problem S F Unit) i) fun k => share (γ.chosenLift (W k) i) (h.e p k)

abbrev source (i) := boxed (γ.n i) (γ.lifted (∅ : Problem S F (Fin 2)) i) h.B.src 0

abbrev target (p i) := Marked.sum fun j => boxed (γ.n i) (h.problem p i j) (h.term j).2.1 (h.term j).2.2

theorem dim_source (Q : Conds S.Spot R β) : (h.source i).dim Q = 2 * (on (γ.n i) h.B.src 0).dim Q := by
  rw [dim_over, rdim_cross_solutions_empty _ (γ.lifted_empty i), rdim_map_linearEquiv]; rfl

theorem dim_target (p) (Q : Conds S.Spot R β) : (h.target p i).dim Q = (on (γ.n i) h.B.tgt 0).dim Q + ∑ k, ‖h.e p k‖ * γ.inside (W k) i (solved (γ.n i) h.B.mid Q h.b) := by
  rw [dim_sum, Fintype.sum_option]
  exact congrArg₂ _ ((dim_over Q).trans ((rdim_cross_solutions_empty _ (γ.lifted_empty (β := Unit) i)).trans (by rw [rdim_map_linearEquiv]; simp [Marked.dim])))
    (Finset.sum_congr rfl fun k _ => (dim_over Q).trans (rdim_cross_solutions_share ((graded_solved Q).stable _) (h.idem p k) (γ.pos i)))

theorem gain_eq (p s v) {P : Conds S.Spot R β} (fin : P.Finite) (o) : (h.source i).sub s v P o - (h.target p i).sub s v P o =
    2 * (on (γ.n i) h.B.src 0).sub s v P o - (on (γ.n i) h.B.tgt 0).sub s v P o - ∑ k, ‖h.e p k‖ * h.image k i (formula s v fin o) := by
  simp only [sub_eq, dim_source, dim_target, solved_insert _ _ fin, image, mul_sub, Finset.sum_sub_distrib]; ring

theorem low (t) (pos : 0 < ε) : ∃ s, ∃ η > 0, ∀ (β : Type) [Fintype β] u, ∀ᶠ i in γ.filter, ∀ p G, (h.source i).Linear (h.target p i) G →
    (h.source i).loss (h.target p i) s G ≤ η * γ.scale S i → ∀ v (P : Conds S.Spot R β) o, P.Uses u →
      (h.source i).sub t v P o - (h.target (!p) i).sub t v P o ≤ rdim R ↥((h.source i).solve t v ⊓ G.ker) + ε * γ.scale S i := by
  classical
  obtain ⟨ρ, p, lt⟩ := exists_pos_mul_lt pos (8 + 2 * ∑ k, (card (α k) : ℝ) + card (h.B.mid.cx.V 1))
  obtain ⟨δ, mid, ⟨bal, small⟩, (dp : 0 < δ)⟩ := ((eventually_all.2 (h.mid_le · p)).and
    ((((h.balanced _ h.high ρ p).and (eventually_le_nhds p)).filter_mono nhdsWithin_le_nhds).and self_mem_nhdsWithin)).exists
  obtain ⟨s, η, ep, imp⟩ := h.good.improvable_bound (t.card + 1) t δ dp
  refine ⟨s, _, lt_min ep p, fun β _ u => ?_⟩
  filter_upwards [γ.tendsto.eventually (imp (u ∪ t)), eventually_all.2 (mid · (card β)), bal] with i imp mid bal q G lin loss v P o uses
  obtain ⟨A, imp⟩ := imp (Omega.stage S R (γ.n i)) Unit (.ofTuple t v fun _ => 1) (formula t v uses.1 o) (by simp) ((Set.ncard_image_le (Finset.finite_toSet _)).trans (by simp))
    (Conds.uses_ofTuple ..) ((uses.mono (by simp)).union ((Conds.uses_ofTuple ..).mono (by simp)))
    (by rintro _ ⟨_, ⟨j, m, rfl⟩, rfl⟩; exact .inr ⟨j, m, Prod.ext rfl (funext fun _ => by simp [Matrix.mulVec, dotProduct])⟩)
  rw [stage_vol] at imp
  have wp := γ.scale_pos S i
  let Y (j : Option K) : Submodule R (Fin A.N → Unit → (h.term j).2.1.Space (Omega.stage S R (γ.n i))) := j.rec A.tgt fun _ => A.mid h.b
  have one := le_rdim_kernel_add (D := fun j => (h.term j).2.1) (b := fun j => (h.term j).2.2) (P := h.problem q i)
    (ε := A.N * (δ * γ.scale S i)) (γ.lifted_empty i) lin loss A.src_le Y
    (by rintro (_ | _); exacts [finDim_of_le A.tgt_le, finDim_of_le (A.mid_le _)]) fun
    | none, g, l => imp.tgt g ⟨l.1, l.2.trans (by grw [min_le_left])⟩
    | some _, g, l => imp.mid _ g h.le ⟨l.1, l.2.trans (by grw [min_le_left])⟩
  have win := (h.windows imp dp.le).1
  have := finDim_of_le A.tgt_le
  have := finDim_of_le (win.le h.b)
  have first : rdim R (cross ((Y none).map flat₂.toLinearMap) (solutions (γ.n i) spare (h.problem q i none))) = rdim R A.tgt :=
    (rdim_cross_solutions_empty (A.tgt.map flat₂.toLinearMap) (γ.lifted_empty (β := Unit) i)).trans (by rw [rdim_map_linearEquiv]; simp)
  have rest (k) : rdim R (cross ((Y (some k)).map flat₂.toLinearMap) (solutions (γ.n i) spare (h.problem q i (some k)))) =
    ‖h.e q k‖ * γ.inside (W k) i ((A.mid h.b).map flat₂.toLinearMap) := rdim_cross_solutions_share (win.stable h.b) (h.idem q k) (γ.pos i)
  rw [Finset.sum_add_distrib, Fintype.sum_option, first, Finset.sum_congr rfl fun k _ => rest k, ← Finset.sum_mul,
    show ∑ j, (card (h.term j).1 : ℝ) = 1 + ∑ k, (card (α k) : ℝ) from (Fintype.sum_option _).trans (congrArg₂ _ Nat.cast_one rfl)] at one
  have two : ∑ k, ‖h.e q k‖ * γ.inside (W k) i ((A.mid h.b).map flat₂.toLinearMap) - ∑ k, ‖h.e (!q) k‖ * γ.inside (W k) i ((A.mid h.b).map flat₂.toLinearMap) ≤ _ :=
    (bal win).trans' (by simp only [sub_mul, Finset.sum_sub_distrib]; cases q; exacts [(le_abs_self _).trans_eq (abs_sub_comm ..), le_abs_self _])
  have three := Finset.sum_le_sum (s := .univ) fun k _ => mul_le_mul_of_nonneg_left (mid k le_rfl imp) (norm_nonneg (h.e (!q) k))
  have gain : A.gain (formula t v uses.1 o) = A.gain (formula t v uses.1 o) := rfl
  conv_rhs at gain => unfold Heart.Probes.Part.gain
  rw [(val_formula ..).1, (val_formula ..).1, eq_sub_iff_add_eq, eq_div_iff (Nat.cast_ne_zero.2 A.pos.ne')] at gain
  have nonneg := imp.gain
  generalize hg : A.gain _ + δ * γ.scale S i = g at three nonneg
  simp only [mul_left_comm _ (A.N : ℝ), ← Finset.mul_sum] at three
  simp only [mul_add, Finset.sum_add_distrib, ← Finset.sum_mul] at three one
  simp only [Fintype.card_prod, Fintype.card_fin, Fintype.card_unit, Nat.cast_mul, Nat.cast_one] at one two
  rw [gain_eq _ _ _ _ uses.1]
  refine le_of_mul_le_mul_left ?_ (Nat.cast_pos.2 A.pos)
  linear_combination one + two + three + gain - (A.N : ℝ) * hg + (A.N : ℝ) * (g * (h.small !q).2 + γ.scale S i * (4 * ρ * (h.small !q).1 + lt.le + min_le_right η ρ +
    (3 + 2 * ∑ k, (card (α k) : ℝ)) * small))

theorem onto {G} (tr : γ.Transverse G) (p) (pos : 0 < ε) : ∀ᶠ t in atTop, ∀ (β : Type) [Fintype β] u, ∀ᶠ i in γ.filter, ∀ (P : Conds S.Spot R β) o, P.Uses u → letI v := γ.stage G i
    (h.source i).sub t v P o - (h.target p i).sub t v P o ≤ rdim R ((h.source i).solve t v) - rdim R ((h.target p i).solve t v) + ε * γ.scale S i := by
  classical
  choose a l mid using (h.inside_le · (half_pos pos))
  obtain ⟨δ, ⟨mid, small⟩, (dp : 0 < δ)⟩ := ((((eventually_all.2 mid).and (eventually_le_nhds (half_pos pos))).filter_mono (nhdsWithin_le_nhds (s := .Ioi 0))).and self_mem_nhdsWithin).exists
  have cp := h.good.pos
  filter_upwards [tr.defects h.good.le_grid (div_pos dp cp)] with t reg β _ u
  filter_upwards [γ.tendsto.eventually (h.good.balances (u ∪ t)), eventually_all.2 (mid · (card β)), reg] with i bal mid reg P o uses
  replace bal := (bal (Omega.stage S R (γ.n i)) Unit (formula t (γ.stage G i) uses.1 o) ((uses.mono (by simp)).union ((Conds.uses_ofTuple ..).mono (by simp)))).2
    (.ofTuple t (γ.stage G i) fun _ => 1) ((Conds.uses_ofTuple ..).mono (by simp))
  replace reg : h.C * card (turn S.width (γ.n i)).μ * _ ≤ δ * γ.scale S i := (mul_le_mul_of_nonneg_left reg (by positivity)).trans_eq (by rw [scale]; field_simp)
  have win := window (n := γ.n i) (L := h.L) flat (A := fun a => (on (γ.n i) h.B.mid a).sol (.ofTuple t (γ.stage G i) fun _ : Unit => 1)) (m := card (turn S.width (γ.n i)).μ)
    (fun _ _ => rfl) (graded_solved _) (fun _ => fg_solved (Conds.uses_ofTuple ..).1) dp.le
    (fun v => by have : Nonempty _ := ⟨v.2.1⟩; norm_cast; simpa using Nat.le_mul_of_pos_left _ Fintype.card_pos) fun a l => (bal.2.2 a l).trans reg
  replace bal (a l) := le_sub_iff_add_le'.2 ((bal.1 a l).trans (add_le_add_right reg _))
  rw [(val_formula ..).2, (val_formula (on _ h.B.tgt 0) ..).2] at bal
  generalize hg : 2 * (_ - _) + δ * γ.scale S i - _ = g at bal
  have nonneg : 0 ≤ g := (mul_nonneg (by positivity) excess_nonneg₅).trans (bal 0 (by simp))
  have one := Finset.sum_le_sum (s := .univ) fun k _ => mul_le_mul_of_nonneg_left ((mid k (formula t (γ.stage G i) uses.1 o) le_rfl win).trans
    (add_le_add_left (add_le_add_right (mul_le_mul_of_nonneg_left ((inv_mul_le_iff₀ cp).1 (bal _ (l k))) (Nat.cast_nonneg _)) _) _)) (norm_nonneg (h.e p k))
  simp only [mul_add, Finset.sum_add_distrib, ← Finset.sum_mul] at one
  have wp := γ.scale_pos S i
  rw [gain_eq _ _ _ _ uses.1, rdim_solve_eq_dim, rdim_solve_eq_dim, dim_source, dim_target, ← rdim_solve_eq_dim, ← rdim_solve_eq_dim]
  linear_combination one - hg + g * (h.small p).2 + γ.scale S i * (ε / 2 * (h.small p).1 + small)

end Setting
end GaussianVarieties.Germs
