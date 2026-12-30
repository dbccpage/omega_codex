import Gln.GaussianModel.Varieties.Relation.Test

noncomputable section
namespace GaussianVarieties
open GaussianCohomology Filter Topology GaussianFoundations.Laurent Marked MulOpposite Asymptotics
open RamanujanBound (IsHard)
variable {S : Blocks} {F R I J V : Type} [OpField F] [OpField R] [AddCommGroup V] [Module R V] {m : J → S.Mark} {f g : Option J → F} {a : S.ι → ℝ}

namespace Omega

def tuple (m : J → S.Mark) (f : Option J → F) : Problem S F Unit := Conds.problem m (.range fun j => (j, fun _ => f j))

def piece (m : J → S.Mark) (s : Finset J) (f : Option J → F) : Problem S F Unit := Conds.problem m (.ofTuple s f fun _ => 1)

theorem piece_subset (s) : piece m s f ⊆ tuple m f := Set.image_mono (Set.image_subset_iff.2 fun j _ => ⟨j, by simp⟩)

theorem eventually_piece : ∀ w ∈ tuple m f, ∀ᶠ s in atTop, w ∈ piece m s f := Set.forall_mem_image.2 (Set.forall_mem_range.2 fun j =>
  (eventually_ge_atTop j.toFinset).mono fun _ l => ⟨_, ⟨j, Finset.mem_insertNone.2 fun a m => l (by simpa), rfl⟩, by simp⟩)

omit [OpField F] in
theorem countable_tuple [Countable J] : (tuple m f).Countable := (Set.countable_range _).image _
theorem countable_piece {s} : (piece m s f).Countable := ((Conds.uses_ofTuple ..).1.image _).countable

theorem solve_kernel (x : Marked R F J V) (s ψ) : x.solve s (kernel f ψ) = x.solve s f ⊓ (x.act (op ψ)).ker := by
  ext v; simp [mem_solve, Option.forall, kernel, sub_eq_zero, eq_comm (a := v), act_proj]; tauto

def mean (e : F) (f g : Option J → F) (j : Option J) : F := mix (evens e) (odds (f j)) (odds (g j))

theorem pair_mean [Countable J] {e : F} (i : e * e = e) (s w) : pair s w (mean e f g) = ‖e‖ * pair s w f + (1 - ‖e‖) * pair s w g := by
  simp only [pair_comm (w := w)]
  exact (solve_mix (ofTuple w) (fun e => ⟨_, lies_prod.2 ⟨lies_pi.2 fun _ => lies_oddPart _, lies_pi.2 fun _ => lies_oddPart _⟩, by rw [compl_compl]; exact RamanujanBound.lies_copyAlong _ e⟩) i).trans
    congr(_ * $(solve_copy ..) + _ * $(solve_copy ..))

theorem pair_one (s) (w : Option J → F) : pair s w 1 = 0 := by rw [pair, (Submodule.eq_bot_iff ((ofTuple 1).solve s w)).2 fun v m => by simpa using m.1]; simp

end Omega

namespace Germs
open Omega
variable [Algebra Qbar F] [Algebra Qbar R] {γ : Germs F R} {μ : ∀ ⦃α : Type⦄ [Fintype α], Problem S F α → ℝ} {b₀ : ℕ} {l : Filter I} {s : I → Finset J} {δ : I → ℝ}

theorem IsModel.dim_piece {c G} (h : γ.Models m a c G) (s) (f : Option J → F) : γ.dim (piece m s f) a = c * pair s G f := by rw [piece, h.dim_eq, ← rdim_solve_eq_dim, pair_comm, pair]

theorem IsModel.tendsto_tuple {c G} (h : γ.Models m a c G) (f : Option J → F) : Tendsto (c * pair · G f) atTop (𝓝 (γ.dim (tuple m f) a)) :=
  (γ.tendsto_dim_of_subset piece_subset eventually_piece a).congr (h.dim_piece · f)

theorem Test.tendsto_piece (t : γ.Test b₀ μ) (r : γ.RegularFrom b₀ (tuple m f)) (h : Tendsto s l atTop) :
    (Small b₀ l 1 fun i => γ.defect (piece m (s i) f)) ∧ Tendsto (fun i => μ (piece m (s i) f)) l (𝓝 (μ (tuple m f))) := by
  have z : Small b₀ l 1 fun _ => γ.defect (tuple m f) := fun a k ε p => .of_forall fun _ => by simp [r.2 a k, p.le]
  have := t.near (l := l) (ρ := 1) (W := fun _ => tuple m f) (W' := fun i => piece m (s i) f) (g := 1) (fun a _ ε p => .of_forall fun _ => by simp [p.le]) fun a _ ε p =>
    (h.eventually ((γ.tendsto_dim_of_subset (piece_subset (m := m) (f := f)) eventually_piece a).eventually_le_const (lt_add_of_pos_right _ p))).mono fun i k => by
      have (W : Problem S F Unit) : W.comap 1 = W := by rw [Problem.comap, funext Matrix.one_mulVec]; exact Set.image_id _
      simp [gap, this, Set.union_eq_left.2 (piece_subset _)]; linarith
  exact ⟨this.1.1 z, by simpa using ((isLittleO_one_iff ℝ).1 (this.2 z)).const_sub (μ (tuple m f))⟩

variable [IsHard (lin F)] [γ.HasSections] [Countable J]

variable (γ m) in
theorem exists_gap_le (pos : ∀ k, 0 < a k) : ∃ c, ∀ {s δ f g ψ}, Carries s δ f g ψ → letI D : Matrix Unit Unit F := .diagonal fun _ => ψ
    γ.gap (piece m s f) D (piece m s g) a ≤ c * ((s.card + 1) * δ) + γ.dim (piece m s g) a + γ.dim (piece m s (kernel f ψ)) a - γ.dim (piece m s f) a := by
  obtain ⟨c, p, y, z, e⟩ := γ.exists_dim_model (Set.countable_range m) pos
  have ok {s f} : ∀ w ∈ piece (F := F) m s f, w.1 = .zero ∨ w.1 ∈ Set.range m := Set.forall_mem_image.2 fun | (none, _), _ => .inl rfl | (some j, _), _ => .inr ⟨j, rfl⟩
  have sol (s f) : y.sol (piece m s f).conds = .pi .univ fun _ => (y.reindex m).solve s f := by rw [piece, sol_problem _ z, sol_tuple]
  have pre (A B : Submodule F F) (ψ) : Submodule.pi .univ (fun _ : Unit => A) ⊓ (Submodule.pi .univ fun _ : Unit => B).comap (y.mat (.diagonal fun _ => ψ)) =
      .pi .univ fun _ => A ⊓ B.comap (y.act (op ψ)) := by ext; simp [forall_and]
  refine ⟨2 * c, fun {s δ f g ψ} h => ?_⟩
  have d : 0 ≤ δ := (norm_nonneg _).trans (norm_proj_le.2 (h none (by simp)))
  have := (h.excess_solve_le_of_carries (y.reindex m)).trans (mul_le_of_le_one_right (by positivity) (rdim_leftIdeal_le_one _))
  rw [excess_map_eq_excess_comap, exc] at this
  rw [gap, e _ ok, e _ ok, e _ ok, e (_ ∪ .ker _) fun w => Or.rec (ok w) fun ⟨_, h⟩ => .inl (h ▸ rfl), e (_ ∪ .comap _ _) fun w => Or.rec (ok w) fun ⟨w, m, h⟩ => h ▸ ok w m, Marked.sol_ker _ _ _ z,
    Marked.sol_comap, sol, sol, sol, LinearMap.ker, ← Submodule.pi_univ_bot, pre, pre, Omega.solve_kernel]
  simp only [Marked.rdim_submodule_pi_eq_sum, Fintype.sum_unique]
  erw [LinearMap.ker]; linear_combination (norm := skip) 2 * c * this; unfold reindex; linarith

variable [NeZero b₀]

namespace Test
variable (t : γ.Test b₀ μ)
include t

section
variable {f g : I → Option J → F} (tiny : Tendsto (fun i => ((s i).card + 1) * δ i) l (𝓝 0))
include tiny

theorem kernels {ψ : I → F} (h : ∀ᶠ i in l, Carries (s i) (δ i) (f i) (g i) (ψ i)) (x : Small b₀ l 1 fun i => γ.defect (piece m (s i) (f i)))
    (y : Small b₀ l 1 fun i => γ.defect (piece m (s i) (g i)))
    (onto : Small b₀ l 1 fun i a => γ.dim (piece m (s i) (g i)) a + γ.dim (piece m (s i) (kernel (f i) (ψ i))) a - γ.dim (piece m (s i) (f i)) a) :
    (Small b₀ l 1 fun i => γ.defect (piece m (s i) (kernel (f i) (ψ i)))) ∧
      Tendsto (fun i => μ (piece m (s i) (f i)) - μ (piece m (s i) (kernel (f i) (ψ i))) - μ (piece m (s i) (g i))) l (𝓝 0) := by
  have e := t.exact (g := fun i => .diagonal fun _ => ψ i) x y fun a k ε p => by
    obtain ⟨c, le⟩ := γ.exists_gap_le m (pos_of_high k)
    filter_upwards [h, onto a k _ (half_pos p), (tiny.const_mul c).eventually_le_const (u := ε / 2) (by simpa)] with i h a b
    simp only [Pi.one_apply] at *; linarith [le h]
  have iso (i) {a : S.ι → ℝ} (k : ∀ k, b₀ ≤ a k) := Iso.gap γ (W := piece m (s i) (f i) ∪ .ker (.diagonal fun _ => ψ i)) (W' := piece m (s i) (kernel (f i) (ψ i)))
    (.of_eq fun y z => by ext; simp [Marked.sol_ker _ _ _ z, piece, sol_problem _ z, sol_tuple, Omega.solve_kernel, funext_iff, forall_and])
    (countable_piece.union (Set.countable_range _)) countable_piece (pos_of_high k)
  have n := t.near (l := l) (ρ := 1) (fun a k ε p => .of_forall fun i => (iso i k).1.trans_le (by simp [p.le])) fun a k ε p => .of_forall fun i => (iso i k).2.trans_le (by simp [p.le])
  exact ⟨n.1.1 e.1, ((isLittleO_one_iff ℝ).1 (e.2.add (n.2 e.1))).congr fun _ => by ring⟩

theorem conjugate (h : ∀ᶠ i in l, ∃ u v : Fˣ, Carries (s i) (δ i) (f i) (g i) u ∧ Carries (s i) (δ i) (g i) (f i) v) (x : Small b₀ l 1 fun i => γ.defect (piece m (s i) (f i))) :
    (Small b₀ l 1 fun i => γ.defect (piece m (s i) (g i))) ∧ Tendsto (fun i => μ (piece m (s i) (f i)) - μ (piece m (s i) (g i))) l (𝓝 0) := by
  choose! u v k using fun i (h : ∃ u v : Fˣ, Carries (s i) (δ i) (f i) (g i) u ∧ Carries (s i) (δ i) (g i) (f i) v) => h
  have inj (y : Marked F F S.Mark F) (u : Fˣ) {v} (z : y.act (op u) v = 0) : v = 0 := by
    have := LinearMap.congr_fun (map_mul y.act (op u⁻¹.1) (op u.1)) v
    rw [← op_mul] at this; simpa [z] using this
  have n := t.near (l := l) (ρ := 1) (W := fun i => piece m (s i) (f i)) (W' := fun i => piece m (s i) (g i)) (g := fun i => .diagonal fun _ => u i)
    (fun a k ε p => .of_forall fun i => by
      obtain ⟨c, y, z, e⟩ := γ.exists_gap_model (W := piece m (s i) (f i)) (W' := piece m (s i) (g i)) countable_piece countable_piece (pos_of_high k)
      dsimp only; rw [(e _).1, LinearMap.ker_eq_bot'.2 fun r z => funext fun j => inj y (u i) (by simpa using congrFun z j), inf_bot_eq]; simp [p.le]) fun a high ε p => by
    obtain ⟨c, le⟩ := γ.exists_gap_le m (pos_of_high high)
    obtain ⟨d, G, mod⟩ := (γ.eventually_models m (pos_of_high high)).exists
    filter_upwards [h, (tiny.const_mul (c + d)).eventually_le_const (u := ε) (by simpa)] with i h b
    have x := le (k i h).1
    simp only [mod.dim_piece] at x
    rw [pair_kernel, LinearMap.ker_eq_bot.2 ((u i).isUnit.map evens).mul_left_injective, inf_bot_eq] at x
    simp at x ⊢; nlinarith [(k i h).2.pair_le G, mod.1]
  exact ⟨n.1.1 x, (isLittleO_one_iff ℝ).1 (n.2 x)⟩

end

omit t [Countable J] in
variable (J) in
theorem _root_.GaussianVarieties.Omega.exists_fine : ∃ l : Filter (Finset J × ℝ), l.NeBot ∧ Tendsto Prod.fst l atTop ∧ (∀ᶠ i in l, 0 < i.2) ∧ Tendsto (fun i : Finset J × ℝ => (i.1.card + 1) * i.2) l (𝓝 0) := by
  classical
  exact ⟨atTop.curry (𝓝[>] 0), ⟨fun h => (Eventually.exists (f := atTop) (h.le (mem_bot (s := ∅)))).elim fun _ h => empty_notMem (𝓝[>] (0 : ℝ)) h⟩, tendsto_fst.mono_left curry_le_prod,
    eventually_curry_iff.2 (.of_forall fun _ => self_mem_nhdsWithin), fun _ m => Eventually.of_forall (f := atTop) fun s : Finset J =>
      ((continuous_const_mul (s.card + 1 : ℝ)).tendsto' 0 0 (mul_zero _)).mono_left nhdsWithin_le_nhds m⟩

theorem of_type (r : γ.RegularFrom b₀ (tuple m f)) (h : ∀ s w, pair s w f = pair s w g) : γ.RegularFrom b₀ (tuple m g) ∧ μ (tuple m f) = μ (tuple m g) := by
  obtain ⟨l, _, top, pos, tiny⟩ := exists_fine J
  have x := t.tendsto_piece r top
  have y := t.conjugate (g := fun _ => g) tiny (pos.mono fun i p => let ⟨δ, p, k⟩ := exists_modulus F i.1 p
    let ⟨u, a⟩ := k f g (by simp [h, p.le]); let ⟨v, b⟩ := k g f (by simp [h, p.le]); ⟨u, v, a, b⟩) x.1
  have r' : γ.RegularFrom b₀ (tuple m g) := ⟨countable_tuple, fun a k => γ.defect_nonneg.antisymm' (le_of_forall_gt_imp_ge_of_dense fun ε p =>
    le_of_tendsto ((γ.tendsto_defect_of_subset piece_subset eventually_piece a).comp top) (by simpa using y.1 a k ε p))⟩
  exact ⟨r', sub_eq_zero.1 (tendsto_nhds_unique (x.2.sub (t.tendsto_piece r' top).2) y.2)⟩

theorem of_exact {ψ} (h : ∀ s, Carries s 0 f g ψ) (onto : ∀ a : S.ι → ℝ, (∀ k, b₀ ≤ a k) → γ.dim (tuple m g) a + γ.dim (tuple m (kernel f ψ)) a ≤ γ.dim (tuple m f) a)
    (r : γ.RegularFrom b₀ (tuple m (kernel f ψ))) : (γ.RegularFrom b₀ (tuple m f) ↔ γ.RegularFrom b₀ (tuple m g)) ∧
      (γ.RegularFrom b₀ (tuple m g) → μ (tuple m f) = μ (tuple m (kernel f ψ)) + μ (tuple m g)) := by
  have z (a : S.ι → ℝ) (k : ∀ k, b₀ ≤ a k) : γ.gap (tuple m f) (.diagonal fun _ => ψ) (tuple m g) a = 0 := by
    obtain ⟨c, le⟩ := γ.exists_gap_le m (pos_of_high k)
    have one (f : Option J → F) := γ.tendsto_dim_of_subset (piece_subset (m := m) (f := f)) eventually_piece a
    have two {V : _ → Problem S F Unit} {W} (s : ∀ s, V s ⊆ W) (e : ∀ w ∈ W, ∀ᶠ s in atTop, w ∈ V s) := γ.tendsto_dim_of_subset
      (fun t => Set.union_subset_union (piece_subset (m := m) (f := f) t) (s t)) (fun w => Or.rec (fun m => (eventually_piece w m).mono fun _ => .inl) fun m => (e w m).mono fun _ => .inr) a
    refine (γ.gap_nonneg ..).antisymm' ((le_of_tendsto_of_tendsto' ((((one f).add (one g)).add (two (fun _ => le_rfl) fun _ m => .of_forall fun _ => m)).sub
      ((two (fun s => Set.image_mono (piece_subset s)) (Set.forall_mem_image.2 fun w m => (eventually_piece w m).mono fun _ m => ⟨w, m, rfl⟩)).const_mul 2))
      (((one g).add (one _)).sub (one f)) fun s => (le (h s)).trans (by simp)).trans (sub_nonpos.2 (onto a k)))
  have i := t.iso (W := tuple m (kernel f ψ)) (W' := tuple m f ∪ .ker (.diagonal fun _ => ψ)) (.of_eq fun y z => Submodule.ext fun r => by
    simp only [Marked.sol_ker _ _ _ z, tuple, sol_problem _ z, Submodule.mem_inf, mem_sol, Set.forall_mem_range]
    simp [Option.forall, kernel, sub_eq_zero, eq_comm (a := r _), act_proj, funext_iff, Unique.forall_iff]; tauto) countable_tuple (countable_tuple.union (Set.countable_range _))
  have mid (r' : γ.RegularFrom b₀ (tuple m g)) : γ.RegularFrom b₀ (tuple m f) := ⟨countable_tuple, fun a k => by
    have := (γ.defect_three (tuple m f) (tuple m g) (.diagonal fun _ => ψ) a).1
    rw [(i.1.1 r).2 a k, r'.2 a k, Finset.sum_eq_zero fun T _ => z _ fun j => le_add_of_le_of_nonneg (k j) (by simp)] at this; simpa using this⟩
  exact ⟨⟨fun k => (t.add_of_gap k countable_tuple z).1.1 (i.1.1 r), mid⟩, fun k => i.2 r ▸ (t.add_of_gap (mid k) countable_tuple z).2 k⟩

theorem of_mean {e : F} (i : e * e = e) (r : γ.RegularFrom b₀ (tuple m f)) (r' : γ.RegularFrom b₀ (tuple m g)) :
    γ.RegularFrom b₀ (tuple m (mean e f g)) ∧ μ (tuple m (mean e f g)) = ‖e‖ * μ (tuple m f) + (1 - ‖e‖) * μ (tuple m g) := by
  have right {e : F} (i : e * e = e) (f g : Option J → F) (j) : mean e f g j * evens e = evens e * odds (f j) := by
    simp [mean, mix, add_mul, (commute_halves (F := F) ..).right_comm, one_sub_mul _ (evens e), ← map_mul, i]
  have flip (e : F) (f g : Option J → F) : mean e f g = mean (1 - e) g f := funext fun _ => by simp [mean, mix, add_comm]
  have key {e : F} (i : e * e = e) (y : Marked F F J F) (f g : Option J → F) (v) : (y.act (op (mean e f 1 none)) v = 0 → y.act (op (evens e)) v = v) ∧
      (y.act (op (evens e)) v = v → ∀ j, y.act (op (mean e f g j)) v = y.act (op (odds (f j))) v) :=
    ⟨fun z => .symm (by simpa [← flip, z, sub_eq_zero] using congr(y.act (op $(right (IsIdempotentElem.one_sub i) 1 f none)) v).symm), fun h j => by simp [mean, mix, h]⟩
  have one {e : F} (i : e * e = e) {f} (r : γ.RegularFrom b₀ (tuple m f)) : γ.RegularFrom b₀ (tuple m (mean e f 1)) ∧ μ (tuple m (mean e f 1)) = ‖e‖ * μ (tuple m f) := by
    obtain ⟨r, same⟩ := t.of_type (g := (odds <| f ·)) r fun s w => by simp only [pair_comm (w := w)]; exact (solve_copy ..).symm
    obtain ⟨r, h⟩ := t.multiple (φ := evens) r (by rintro _ ⟨_, ⟨j, rfl⟩, rfl⟩ _ _; exact (commute_halves ..).symm) (1 - e)
    have k := t.iso (W' := tuple m (mean e f 1)) (.of_eq fun y z => Submodule.ext fun r => by
      rw [Marked.sol_ker _ _ _ z]
      simp only [tuple, sol_problem _ z, Submodule.mem_inf, mem_sol, Set.forall_mem_range, and_assoc, form_apply, Fintype.sum_unique]
      obtain ⟨a, b⟩ := key i (y.reindex m) f 1 (r default)
      rw [show r ∈ LinearMap.ker _ ↔ y.act (op (evens e)) (r default) = r default by simp [funext_iff, Unique.forall_iff, sub_eq_zero, eq_comm (a := r _)]]
      exact and_congr_right' ⟨fun h j => (b h.2 j).symm ▸ h.1 j, fun h => ⟨fun j => b (a (h none)) j ▸ h j, a (h none)⟩⟩) r.1 countable_tuple
    exact ⟨k.1.1 r, by rw [← k.2 r, h, rank_one_sub i, sub_sub_cancel, same]⟩
  have j := IsIdempotentElem.one_sub i
  have type (s w) : pair s w (mean (1 - e) g 1) = pair s w (kernel (mean e f g) (evens e)) := by
    rw [pair_comm, pair_comm (w := w), flip e, pair, pair, Omega.solve_kernel]
    refine congrArg (fun A : Submodule F F => rdim F A) (Submodule.ext fun v => ?_)
    obtain ⟨a, b⟩ := key j (ofTuple w) g 1 v
    have c := (key j (ofTuple w) g f v).2
    rw [Submodule.mem_inf, mem_solve, mem_solve, and_assoc, show v ∈ LinearMap.ker _ ↔ (ofTuple w).act (op (evens (1 - e))) v = v by simp]
    exact and_congr_right' ⟨fun h => have a := a (h none (by simp)); ⟨by simpa only [b a, c a] using h, a⟩, fun h => by simpa only [b h.2, c h.2] using h.1⟩
  obtain ⟨k, eq⟩ := t.of_type (one j r').1 type
  have := t.of_exact (g := mean e f 1) (fun s j _ => ⟨0, evens e, by rw [right i]; simp [mean, mix, mul_add, mul_sub, ← mul_assoc, ← map_mul, i]⟩) (fun a high => by
    obtain ⟨c, G, h⟩ := (γ.eventually_models m (pos_of_high high)).exists
    exact le_of_tendsto_of_tendsto' ((h.tendsto_tuple _).add (h.tendsto_tuple _)) (h.tendsto_tuple _) fun s => by
      simp only [← type, pair_mean i, pair_mean j, pair_one, rank_one_sub i]; linarith) k
  exact ⟨this.1.2 (one i r).1, by rw [this.2 (one i r).1, ← eq, (one i r).2, (one j r').2, rank_one_sub i, add_comm]⟩

theorem of_kernels {y : Bool → Option J → F} (r : γ.RegularFrom b₀ (tuple m f)) (r' : ∀ b, γ.RegularFrom b₀ (tuple m (y b)))
    (low : ∀ s, ∀ ε > 0, ∃ s', ∃ η > 0, ∀ b ψ, Carries s' η f (y b) ψ → ∀ w (α : Type) [Fintype α] (P : Conds J F α) o, P.Finite →
      gain (ofTuple f) (ofTuple (y !b)) s w P o ≤ pair s w (kernel f ψ) + ε)
    (onto : ∀ a : S.ι → ℝ, (∀ k, b₀ ≤ a k) → ∃ c G, γ.Models m a c G ∧ ∀ b, ∀ ε > 0, ∀ᶠ s in atTop, ∀ (α : Type) [Fintype α] (P : Conds J F α) o, P.Finite →
      gain (ofTuple f) (ofTuple (y b)) s G P o ≤ pair s G f - pair s G (y b) + ε) :
    μ (tuple m (y true)) = μ (tuple m (y false)) := by
  classical
  have (i : Finset J × ℝ) (p : 0 < i.2) : ∃ ψ : Bool → F, (∀ b, Carries i.1 i.2 f (y b) (ψ b)) ∧
      (∀ b w r, (∀ (α : Type) [Fintype α] (P : Conds J F α) o, P.Finite → gain (ofTuple f) (ofTuple (y b)) i.1 w P o ≤ r) → pair i.1 w (kernel f (ψ b)) ≤ r + i.2) ∧
      ∀ b, ∃ u : Fˣ, Carries i.1 i.2 (kernel f (ψ b)) (kernel f (ψ !b)) u := by
    obtain ⟨s, ε⟩ := i
    obtain ⟨δ, d, mod⟩ := exists_modulus F s p
    obtain ⟨s', η, e, low⟩ := low s _ (half_pos d)
    choose ψ c h using fun b => hall (s ∪ s') f (y b) (lt_min (lt_min p e) (half_pos d))
    replace h (b w r) (k : ∀ (α : Type) [Fintype α] (P : Conds J F α) o, P.Finite → gain (ofTuple f) (ofTuple (y b)) s w P o ≤ r) :
        pair s w (kernel f (ψ b)) ≤ r + min (min ε η) (δ / 2) := by
      rw [pair, ← solve_extend _ (Finset.subset_union_left (s₂ := s'))]
      exact h b _ r fun α _ P o u => by rw [gain, solve_extend _ Finset.subset_union_left, solve_extend _ Finset.subset_union_left]; exact k α P o u.1
    have le (b w) := h (!b) w _ (low b _ ((c b).mono (by simp) (by simp)) w)
    exact ⟨ψ, fun b => (c b).mono (by simp) (by simp), fun b w r k => (h b w r k).trans (by simp), fun b => mod _ _ fun w => by
      have := le b w; have := le (!b) w; rw [Bool.not_not] at this; grind⟩
  choose! ψ car gen conj using this
  obtain ⟨l, _, top, pos, tiny⟩ := exists_fine J
  have x := t.tendsto_piece r top
  have z (b) := t.tendsto_piece (r' b) top
  have k (b) := t.kernels tiny (pos.mono fun i p => car i p b) x.1 (z b).1 fun a high ε p => by
    obtain ⟨c, G, mod, h⟩ := onto a high
    obtain ⟨δ, d, lt⟩ := exists_pos_mul_lt (half_pos p) c
    filter_upwards [top.eventually (h b δ d), pos, tiny.eventually_le_const d] with i h p le
    have : i.2 ≤ δ := (le_mul_of_one_le_left p.le (by simp)).trans le
    simp only [mod.dim_piece, Pi.one_apply]; nlinarith [gen i p b G _ h, mod.1]
  have c := t.conjugate (g := fun i => kernel f (ψ i false)) tiny (pos.mono fun i p => ⟨_, _, (conj i p true).choose_spec, (conj i p false).choose_spec⟩) (k true).1
  simpa using tendsto_nhds_unique (((((z true).2.add (k true).2).sub (k false).2).add c.2).congr fun _ => by ring) (z false).2

end Test
end Germs
end GaussianVarieties
