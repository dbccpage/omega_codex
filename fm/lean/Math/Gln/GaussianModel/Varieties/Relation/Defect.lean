import Gln.GaussianModel.Varieties.MarkedSpace.DivisionBySection

noncomputable section
namespace GaussianVarieties
open GaussianCohomology Filter Topology GaussianFoundations.Laurent TensorProduct Marked
open RamanujanBound (copyAlong)
variable {S : Blocks} {F R α β κ I : Type} [OpField F] [Algebra Qbar F] [OpField R] [Algebra Qbar R] [Fintype α] [Fintype β]

namespace Omega
variable {M N : Type} [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N]

def homology (d : Module.End R M) (A : Submodule R M) : ℝ := rdim R A - 2 * rdim R (A.map d)

theorem homology_sub (d : Module.End R M) (A B : Submodule R M) [FinDim R A] [FinDim R B] : |homology d A - homology d B| ≤ exc A B + exc B A := by
  have a := abs_homology_sub_le (inf_le_left : A ⊓ B ≤ A) d
  have b := abs_homology_sub_le (inf_le_right : A ⊓ B ≤ B) d
  rw [exc, exc, inf_comm B, homology, homology]; grind

theorem homology_three {d : Module.End R M} {d' : Module.End R N} {g : M →ₗ[R] N} {B : Submodule R M} [FinDim R B] (c : ∀ v ∈ B, d' (g v) = g (d v)) (z : ∀ m, d (d m) = 0)
    (h : B.map d ≤ B) : |homology d B - homology d (B ⊓ g.ker)| ≤ homology d' (B.map g) ∧ homology d' (B.map g) ≤ homology d B + homology d (B ⊓ g.ker) := by
  have a := realModuleDim_mono (A := (B ⊓ g.ker).map d) (B := B.map d ⊓ g.ker) (by rintro _ ⟨v, m, rfl⟩; exact ⟨⟨v, m.1, rfl⟩, (c v m.1).symm.trans (by simp [show g v = 0 from m.2])⟩)
  have l : B.map d ≤ B ⊓ d.ker := le_inf h (Submodule.map_le_iff_le_comap.2 fun _ _ => z _)
  have b := realModuleDim_mono (inf_le_inf_right g.ker l)
  have k := realModuleDim_inf_ker_add_map d (B ⊓ g.ker)
  rw [inf_right_comm] at k
  rw [homology, homology, homology, show (B.map g).map d' = (B.map d).map g from SetLike.coe_injective (by simpa [Set.image_image] using Set.image_congr c), abs_le]
  refine ⟨⟨?_, ?_⟩, ?_⟩ <;> linarith [realModuleDim_inf_ker_add_map g B, realModuleDim_inf_ker_add_map d B, realModuleDim_inf_ker_add_map g (B.map d), realModuleDim_inf_ker_add_map g (B ⊓ d.ker),
    realModuleDim_mono (Submodule.map_mono (f := g) l)]

theorem homology_add (d : Module.End R M) {A B C : Submodule R M} [FinDim R A] [FinDim R B] [FinDim R C] (a : A ≤ C) (b : B ≤ C) :
    homology d A + homology d B ≤ homology d C + (rdim R C - rdim R A - rdim R B + 2 * rdim R ↥(A ⊓ B)) := by
  have := (abs_le.1 (abs_homology_sub_le (sup_le a b) d)).1
  rw [Submodule.map_sup] at this
  unfold homology; linarith [realModuleDim_sup_add_inf A B, realModuleDim_sup_add_inf (A.map d) (B.map d), realModuleDim_nonneg (R := R) (M := ↥(A.map d ⊓ B.map d))]

variable (S) in
abbrev times (g : Matrix α κ R) := (S.marked R 1).mat g

theorem times_apply (g : Matrix α κ R) (r b) : times S g r b = ∑ a, r a * g a b ⊗ₜ 1 := by simp

variable {u : S.ι → ℕ} {d : S.ι → ℤ} (W : Problem S R α) (W' : Problem S R β) (g : Matrix α β R)

theorem sol_ker (pos : ∀ k, 0 < u k) : Problem.sol (W ∪ .ker g) u d = W.sol u d ⊓ (times S g).ker := by
  ext; simp only [Submodule.mem_inf, Problem.mem_sol, Set.mem_union, or_imp, forall_and, Problem.ker, Set.forall_mem_range, and_assoc]
  simp [Blocks.Mark.map_zero pos, funext_iff]

theorem sol_comap : Problem.sol (W ∪ W'.comap g) u d = W.sol u d ⊓ (W'.sol u d).comap (times S g) := by
  rw [Problem.sol_union]
  refine Submodule.ext fun r => and_congr_right fun m => ?_
  have t := (Problem.mem_sol.1 m).1
  simp only [SetLike.mem_coe, Submodule.mem_comap, Problem.sol_eq, mem_sol, Problem.conds, Problem.comap, Set.forall_mem_image]
  exact and_congr (iff_of_true t fun _ => (S.lineSpace R u d).form_mem _ t) (forall₂_congr fun c _ => iff_of_eq (congrArg _ ((S.lineSpace R u d).form_mat ..).symm))

theorem koszul_times : Problem.koszul S R β u ∘ₗ (times S g).compLeft _ = (times S g).compLeft _ ∘ₗ Problem.koszul S R α u :=
  LinearMap.ext fun r => funext₂ fun T b => by simpa [Problem.koszul_apply, Finset.sum_mul, mul_assoc] using Finset.sum_comm

theorem realDim_chains (a : S.ι → ℝ) : rdim R (W.chains u fun k => ⌈a k * u k⌉) = ∑ T : Finset (Fin (S.width + 1)), W.size (a · + T.card) u :=
  Problem.realDim_chains.trans (Finset.sum_congr rfl fun T _ => congrArg (fun g => rdim R (W.sol u g)) (funext fun k => by rw [← Int.ceil_add_intCast]; simp [add_mul, -Blocks.cast_units]))

theorem excess_add_excess (g : M →ₗ[R] N) (A : Submodule R M) (B) [FinDim R A] :
    exc (A.map g) B + exc B (A.map g) = rdim R A + rdim R B + rdim R ↥(A ⊓ g.ker) - 2 * rdim R ↥(A ⊓ B.comap g) := by
  have := excess_map_eq_excess_comap (A := A) (g := g) (B := B)
  unfold exc at *; rw [inf_comm B]; linarith [realModuleDim_inf_ker_add_map g A]

def gap (a : S.ι → ℝ) (u : S.ι → ℕ) : ℝ := W.size a u + W'.size a u + Problem.size a (W ∪ .ker g) u - 2 * Problem.size a (W ∪ W'.comap g) u

theorem gap_eq (pos : ∀ k, 0 < u k) (a) : gap W W' g a u = letI d (k) := ⌈a k * u k⌉
    exc ((W.sol u d).map (times S g)) (W'.sol u d) + exc (W'.sol u d) ((W.sol u d).map (times S g)) := by
  rw [excess_add_excess, ← sol_ker _ _ pos, ← sol_comap]; rfl

theorem three (pos : ∀ k, 0 < u k) (a : S.ι → ℝ) : letI d (k) := ⌈a k * u k⌉; letI e := ∑ T : Finset (Fin (S.width + 1)), gap W W' g (a · + T.card) u
    |W.homology u d - Problem.homology (W ∪ .ker g) u d| ≤ W'.homology u d + e ∧ W'.homology u d ≤ W.homology u d + Problem.homology (W ∪ .ker g) u d + e := by
  simp only [gap, Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum, ← realDim_chains]
  generalize (fun k => ⌈a k * u k⌉) = d
  have a := homology_three (g := (times S g).compLeft _) (d' := Problem.koszul S R β u) (fun v _ => LinearMap.congr_fun (koszul_times g) v) Problem.koszul_koszul (W.map_chains_le (g := d))
  have b := homology_sub (Problem.koszul S R β u) ((W.chains u d).map ((times S g).compLeft _)) (W'.chains u d)
  have k : W.chains u d ⊓ ((times S g).compLeft _).ker = Problem.chains (W ∪ .ker g) u d := by
    ext; simp only [Problem.chains, sol_ker _ _ pos, Submodule.mem_inf, Submodule.mem_pi, LinearMap.mem_ker, forall_and, Set.mem_univ, true_imp_iff]; rw [funext_iff]; rfl
  rw [excess_add_excess, show W.chains u d ⊓ (W'.chains u d).comap _ = Problem.chains (W ∪ W'.comap g) u d by ext; simp [Problem.chains, sol_comap, forall_and]] at b
  rw [k] at a b
  simp only [Problem.homology, homology] at *; grind

instance : (atTop : Filter (Finset S.Mark × Finset F)).NeBot := by classical exact atTop_neBot_iff.2 ⟨inferInstance, SemilatticeSup.instIsDirectedOrder⟩

def trunc (t : Finset S.Mark × Finset F) (W : Problem S F α) : Problem S F α := W ∩ (t.1 : Set S.Mark) ×ˢ Set.univ.pi fun _ : α => (t.2 : Set F)

omit [OpField F] [Algebra Qbar F] in
theorem trunc_finite (t) (W : Problem S F α) : (trunc t W).Finite := (t.1.finite_toSet.prod (.pi fun _ => t.2.finite_toSet)).inter_of_right _

omit [OpField F] [Algebra Qbar F] in
theorem eventually_trunc {W : Problem S F α} (w) (m : w ∈ W) : ∀ᶠ t in atTop, w ∈ trunc t W := by
  classical exact (eventually_ge_atTop ({w.1}, Finset.univ.image w.2)).mono fun t l => ⟨m, l.1 (by simp), fun _ _ => l.2 (by simp)⟩

end Omega

namespace Germs
open Omega
variable (γ : Germs F R)

def HasGerm (x : ℕ → R) (c : F) : Prop := UltraPower.mk γ.filter x = γ.emb c

theorem is_lift (c) : γ.HasGerm (γ.lift c) c := γ.mk_lift c

variable {γ} {x y : ℕ → R} {b c : F}

theorem HasGerm.zero : γ.HasGerm (fun _ => 0) 0 := (map_zero _).trans (map_zero _).symm
theorem HasGerm.one : γ.HasGerm (fun _ => 1) 1 := (map_one _).trans (map_one _).symm
theorem HasGerm.mul (h : γ.HasGerm x b) (k : γ.HasGerm y c) : γ.HasGerm (fun i => x i * y i) (b * c) := by rw [HasGerm, map_mul, ← h, ← k]; exact map_mul _ x y
theorem HasGerm.neg (h : γ.HasGerm x b) : γ.HasGerm (fun i => -x i) (-b) := by rw [HasGerm, map_neg, ← h]; exact map_neg _ x
theorem HasGerm.copy (h : γ.HasGerm x c) (e) : γ.HasGerm (copyAlong e <| x ·) (copyAlong e c) := by rw [HasGerm, mk_copyAlong, h]; exact (map_copyAlong γ.emb.toOpHom ..).symm
theorem HasGerm.single [DecidableEq κ] (h : γ.HasGerm x c) (k l : κ) : γ.HasGerm (fun i => (Pi.single k (x i) : κ → R) l) ((Pi.single k c : κ → F) l) := by
  by_cases e : l = k <;> simp [e, h, HasGerm.zero]
theorem HasGerm.sum {x : α → ℕ → R} {c : α → F} (h : ∀ a, γ.HasGerm (x a) (c a)) : γ.HasGerm (fun i => ∑ a, x a i) (∑ a, c a) := by
  rw [HasGerm, ← Finset.sum_fn, map_sum, map_sum]; exact Finset.sum_congr rfl fun a _ => h a

variable (γ S) in
def both : Filter ((Finset S.Mark × Finset F) × ℕ) := atTop.curry γ.filter

open Classical in
instance : (γ.both S).NeBot := ⟨fun h => (Eventually.exists (f := atTop) (h.le (mem_bot (s := ∅)))).elim fun _ h => γ.filter.empty_notMem h⟩

theorem eventually_both {p : _ → Prop} : (∀ᶠ k in γ.both S, p k) ↔ ∀ᶠ t in atTop, ∀ᶠ i in γ.filter, p (t, i) := .rfl

variable (γ) in
def Approx (P : (Finset S.Mark × Finset F) × ℕ → Problem S R α) (W : Problem S F α) : Prop := ∃ V : _ → Set (S.Mark × (α → F) × (ℕ → α → R)),
  (∀ t, (V t).Finite) ∧ (∀ t, ∀ v ∈ V t, (v.1, v.2.1) ∈ W ∧ ∀ a, γ.HasGerm (v.2.2 · a) (v.2.1 a)) ∧ (∀ w ∈ W, ∀ᶠ t in atTop, ∃ x, (w.1, w.2, x) ∈ V t) ∧
    ∀ k, P k = (fun v => (v.1, v.2.2 k.2)) '' V k.1

variable (γ) in
abbrev cut (W : Problem S F α) (k : (Finset S.Mark × Finset F) × ℕ) : Problem S R α := (trunc k.1 W).map (γ.lift · k.2)

variable {W : Problem S F α} {W' : Problem S F β} {P : (Finset S.Mark × Finset F) × ℕ → Problem S R α}

variable (γ W) in
theorem approx : γ.Approx (γ.cut W) W := ⟨fun t => (fun w => (w.1, w.2, fun i a => γ.lift (w.2 a) i)) '' trunc t W, fun _ => (trunc_finite ..).image _,
  fun _ => Set.forall_mem_image.2 fun _ m => ⟨m.1, fun _ => γ.is_lift _⟩, fun w m => (eventually_trunc w m).mono fun _ m => ⟨_, w, m, rfl⟩, fun _ => by rw [Set.image_image]; rfl⟩

namespace Approx

omit [Fintype α] in
theorem range [Finite κ] (m : κ → S.Mark) {x : ℕ → κ → α → R} {c : κ → α → F} (h : ∀ k a, γ.HasGerm (x · k a) (c k a)) :
    γ.Approx (fun i => .range fun k => (m k, x i.2 k)) (.range fun k => (m k, c k)) := ⟨fun _ => .range fun k => (m k, c k, (x · k)), fun _ => Set.finite_range _,
  fun _ => Set.forall_mem_range.2 fun k => ⟨⟨k, rfl⟩, h k⟩, Set.forall_mem_range.2 fun k => .of_forall fun _ => ⟨_, k, rfl⟩, fun _ => by rw [← Set.range_comp]; rfl⟩

omit [Fintype α] in
theorem union {P' W'} : γ.Approx P W → γ.Approx P' W' → γ.Approx (fun k => P k ∪ P' k) (W ∪ W') := fun ⟨V, a, b, c, d⟩ ⟨V', a', b', c', d'⟩ =>
  ⟨fun t => V t ∪ V' t, fun t => (a t).union (a' t), fun t v => Or.rec (fun m => (b t v m).imp_left .inl) fun m => (b' t v m).imp_left .inr,
    fun w => Or.rec (fun m => (c w m).mono fun _ => .imp fun _ => .inl) fun m => (c' w m).mono fun _ => .imp fun _ => .inr, fun _ => by rw [Set.image_union, ← d, ← d']⟩

omit [Fintype α] [Fintype β] in
theorem image (h : γ.Approx P W) (m : S.Mark → S.Mark) (φ : S.Mark → (α → F) → β → F) (ψ : ℕ → S.Mark → (α → R) → β → R)
    (k : ∀ m (x : ℕ → α → R) c, (∀ a, γ.HasGerm (x · a) (c a)) → ∀ b, γ.HasGerm (fun i => ψ i m (x i) b) (φ m c b)) :
    γ.Approx (fun k => (fun w => (m w.1, ψ k.2 w.1 w.2)) '' P k) ((fun w => (m w.1, φ w.1 w.2)) '' W) :=
  let ⟨V, a, b, c, d⟩ := h
  ⟨fun t => (fun v => (m v.1, φ v.1 v.2.1, fun i => ψ i v.1 (v.2.2 i))) '' V t, fun t => (a t).image _,
    fun t => Set.forall_mem_image.2 fun v m => ⟨⟨_, (b t v m).1, rfl⟩, k _ _ _ (b t v m).2⟩, Set.forall_mem_image.2 fun w m => (c w m).mono fun _ ⟨_, m⟩ => ⟨_, _, m, rfl⟩,
    fun _ => by simp only [d, Set.image_image]⟩

omit [Fintype α] in
theorem copy (h : γ.Approx P W) (e) : γ.Approx (fun k => (P k).map (copyAlong e)) (W.map (copyAlong e)) :=
  h.image id (fun _ f => copyAlong e ∘ f) (fun _ _ f => copyAlong e ∘ f) fun _ _ _ h b => (h b).copy e

theorem comap (h : γ.Approx P W) {x : ℕ → Matrix κ α R} {g : Matrix κ α F} (k : ∀ a b, γ.HasGerm (x · a b) (g a b)) : γ.Approx (fun k => (P k).comap (x k.2)) (W.comap g) :=
  h.image id (fun _ => g.mulVec) (fun i _ => (x i).mulVec) fun _ _ _ h _ => .sum fun _ => (k ..).mul (h _)

omit [Fintype α] in
theorem ker (h : γ.Approx P W) {x : ℕ → Matrix α β R} {g : Matrix α β F} (k : ∀ a b, γ.HasGerm (x · a b) (g a b)) : γ.Approx (fun k => P k ∪ .ker (x k.2)) (W ∪ .ker g) :=
  h.union (range (x := fun i b a => x i a b) _ fun _ _ => k ..)

open Classical in
theorem shift (h : γ.Approx P W) (a) : γ.Approx (fun k => (P k).shift a) (W.shift a) :=
  (h.image _ (fun _ f => f) (fun _ _ f => f) fun _ _ _ h => h).union (range (x := fun _ (p : S.ι × α) => Pi.single p.2 1) _ fun _ _ => HasGerm.one.single ..)

theorem tendsto (h : γ.Approx P W) [Fintype κ] {f} {b : κ → S.ι → ℝ} (t : Problem.Tame f b) : Tendsto (fun k => γ.scaled f (P k) k.2) (γ.both S) (𝓝 (γ.limit f W)) := by
  obtain ⟨V, a, b, c, d⟩ := h
  refine tendsto_nhds.2 fun O o m => eventually_both.2 <| ((γ.tendsto_limit_of_subset t (V := fun t => .range fun v : V t => (v.1.1, v.1.2.1))
    (fun t => Set.range_subset_iff.2 fun v => (b t v v.2).1) fun w m => (c w m).mono fun _ ⟨_, m⟩ => ⟨⟨_, m⟩, rfl⟩).eventually (o.mem_nhds m)).mono fun s m => ?_
  have := (a s).to_subtype
  simp only [d, Set.image_eq_range]
  exact γ.tendsto_limit t _ _ (fun (v : V s) a i => v.1.2.2 i a) (fun v => (b s v v.2).2) (o.mem_nhds m)

theorem dim (h : γ.Approx P W) (a) : Tendsto (fun k => rdim R ((P k).sol (γ.un S k.2) (γ.round a k.2)) / S.volume (γ.n k.2)) (γ.both S) (𝓝 (γ.dim W a)) := by
  simp only [S.cast_volume]; exact h.tendsto (Problem.tame_size a)

theorem defect (h : γ.Approx P W) (a) : Tendsto (fun k => (P k).homology (γ.un S k.2) (γ.round a k.2) / S.volume (γ.n k.2)) (γ.both S) (𝓝 (γ.defect W a)) := by
  simp only [S.cast_volume]; exact h.tendsto (Problem.tame_homology a)

theorem gap (h : γ.Approx P W) {P'} (h' : γ.Approx P' W') {x : ℕ → Matrix α β R} {g : Matrix α β F} (k : ∀ a b, γ.HasGerm (x · a b) (g a b)) (a) :
    Tendsto (fun k => Omega.gap (P k) (P' k) (x k.2) a (γ.un S k.2) / S.volume (γ.n k.2)) (γ.both S) (𝓝 (γ.gap W g W' a)) :=
  ((((h.dim a).add (h'.dim a)).add ((h.ker k).dim a)).sub (((h.union (h'.comap k)).dim a).const_mul 2)).congr fun _ => by rw [Omega.gap, sub_div, add_div, add_div, mul_div_assoc]

end Approx

theorem le_of_both {f g : _ → ℝ} {a b} (x : Tendsto (fun k => f k / S.volume (γ.n k.2)) (γ.both S) (𝓝 a)) (y : Tendsto (fun k => g k / S.volume (γ.n k.2)) (γ.both S) (𝓝 b))
    (h : ∀ k, f k ≤ g k) : a ≤ b := le_of_tendsto_of_tendsto' x y fun k => by grw [h]

variable (γ W W') (g : Matrix α β F) (a : S.ι → ℝ)

theorem defect_three : letI e := ∑ T : Finset (Fin (S.width + 1)), γ.gap W g W' (a · + T.card)
    |γ.defect W a - γ.defect (W ∪ .ker g) a| ≤ γ.defect W' a + e ∧ γ.defect W' a ≤ γ.defect W a + γ.defect (W ∪ .ker g) a + e := by
  have l (a b) := γ.is_lift (g a b)
  have e := tendsto_finsetSum .univ fun (T : Finset (Fin (S.width + 1))) _ => (γ.approx W).gap (γ.approx W') (x := fun i => g.map (γ.lift · i)) l (a · + T.card)
  have k := ((γ.approx W).ker (x := fun i => g.map (γ.lift · i)) l).defect a
  have h (k) := three (γ.cut W k) (γ.cut W' k) (g.map (γ.lift · k.2)) (γ.un_pos_blocks S k.2) a
  refine ⟨le_of_tendsto_of_tendsto' (((γ.approx W).defect a).sub k).abs (((γ.approx W').defect a).add e) fun k => ?_,
    le_of_tendsto_of_tendsto' ((γ.approx W').defect a) ((((γ.approx W).defect a).add k).add e) fun k => ?_⟩ <;>
    simp only [← sub_div, ← add_div, ← Finset.sum_div, abs_div, Nat.abs_cast] <;> gcongr ?_ / _
  exacts [(h k).1, (h k).2]

theorem abs_dim_le_gap : |γ.dim W a - γ.dim (W ∪ .ker g) a - γ.dim W' a| ≤ γ.gap W g W' a := by
  have l (a b) := γ.is_lift (g a b)
  refine le_of_tendsto_of_tendsto' ((((γ.approx W).dim a).sub (((γ.approx W).ker (x := fun i => g.map (γ.lift · i)) l).dim a)).sub ((γ.approx W').dim a)).abs
    ((γ.approx W).gap (γ.approx W') (x := fun i => g.map (γ.lift · i)) l a) fun k => ?_
  simp only [← sub_div, abs_div, Nat.abs_cast]; gcongr
  rw [gap_eq _ _ _ (γ.un_pos_blocks S _), sol_ker _ _ (γ.un_pos_blocks S _), ← exc, exc_ker_eq_rdim_map, abs_sub_le_iff]
  exact ⟨le_add_of_le_of_nonneg (sub_le_iff_le_add'.2 (rdim_le_add_excess₂ _)) excess_nonneg₅, le_add_of_nonneg_of_le excess_nonneg₅ (sub_le_iff_le_add'.2 (rdim_le_add_excess₂ _))⟩

theorem defect_add {A B : Problem S F α} : γ.defect (W ∪ A) a + γ.defect (W ∪ B) a ≤ γ.defect W a + ∑ T : Finset (Fin (S.width + 1)),
    (γ.dim W (a · + T.card) - γ.dim (W ∪ A) (a · + T.card) - γ.dim (W ∪ B) (a · + T.card) + 2 * γ.dim (W ∪ A ∪ (W ∪ B)) (a · + T.card)) := by
  have w := γ.approx W
  have x := w.union (γ.approx A)
  have y := w.union (γ.approx B)
  refine le_of_tendsto_of_tendsto' ((x.defect a).add (y.defect a))
    ((w.defect a).add (tendsto_finsetSum _ fun T _ => (((w.dim _).sub (x.dim _)).sub (y.dim _)).add (((x.union y).dim _).const_mul 2))) fun k => ?_
  simp only [← mul_div_assoc, ← sub_div, ← add_div, ← Finset.sum_div]; gcongr ?_ / _
  have l (V) : Problem.chains (γ.cut W k ∪ V) (γ.un S k.2) (γ.round a k.2) ≤ (γ.cut W k).chains _ _ := Submodule.pi_mono fun _ _ => Problem.sol_anti Set.subset_union_left
  refine (homology_add _ (l _) (l _)).trans (add_le_add_right (le_of_eq ?_) _)
  rw [show ∀ (V V' : Problem S R α) u g, V.chains u g ⊓ V'.chains u g = Problem.chains (V ∪ V') u g by intros; ext; simp [Problem.chains, Problem.sol_union, forall_and]]
  simp only [Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum]
  exact congr($(realDim_chains ..) - $(realDim_chains ..) - $(realDim_chains ..) + 2 * $(realDim_chains ..))

theorem le_round {b : ℕ} {a : S.ι → ℝ} (l : ∀ k, b ≤ a k) (i k) : b * γ.un S i k ≤ γ.round a i k := Int.cast_le (R := ℝ).1 (.trans (by push_cast; grw [l k]) (Int.le_ceil _))

theorem round_add (b : ℕ) (i) : γ.round (a · + b) i = fun k => γ.round a i k + b * γ.un S i k := funext fun k => by rw [← Int.ceil_add_intCast]; simp [round, add_mul, -Blocks.cast_units]

theorem shift_eq {a₀ : ℕ} (d : S.Divides a₀) (l : ∀ k, a₀ ≤ a k) (b : ℕ) : γ.dim (W.shift b) (a · + b) = γ.dim W a ∧ γ.defect (W.shift b) (a · + b) = γ.defect W a ∧
    γ.gap (W.shift b) g (W'.shift b) (a · + b) = γ.gap W g W' a ∧ γ.dim (W.shift b ∪ .ker g) (a · + b) = γ.dim (W ∪ .ker g) a ∧
    γ.dim (W.shift b ∪ .ker g ∪ .shift b (W ∪ .ker g)) (a · + b) = γ.dim (W ∪ .ker g) a := by
  let y (α : Type) (i) := (LinearMap.mulRight R ((1 : R) ⊗ₜ[Qbar] S.toric (γ.un S i) (Pi.single 0 b))).compLeft α
  have inj {α i} : Function.Injective (y α i) := (injective_iff_map_eq_zero _).2 fun _ h => funext fun _ => Blocks.eq_zero_of_toric (congrFun h _)
  have dim {α i} (A) : rdim R (Submodule.map (y α i) A) = rdim R A := realDim_map_eq₂ fun _ _ => (map_eq_zero_iff _ inj).1
  have sol {α : Type} [Fintype α] (V : Problem S R α) (i) : (V.shift b).sol (γ.un S i) (γ.round (a · + b) i) = (V.sol (γ.un S i) (γ.round a i)).map (y α i) :=
    γ.round_add .. ▸ d.sol_shift V b (γ.un_pos_blocks S i) (γ.le_round l i)
  have comm (i) (g : Matrix α β R) : times S g ∘ₗ y α i = y β i ∘ₗ times S g := LinearMap.ext fun _ => funext fun _ => by simp [y, mul_assoc]
  have pre (i) (g : Matrix α β R) (A B) : Submodule.map (y α i) A ⊓ (Submodule.map (y β i) B).comap (times S g) = (A ⊓ B.comap (times S g)).map (y α i) := by
    rw [Submodule.map_inf_eq_map_inf_comap, ← Submodule.comap_comp, comm, Submodule.comap_comp, Submodule.comap_map_eq_of_injective inj]
  have ker (V : Problem S R α) (g : Matrix α β R) (i) :
      Problem.sol (V.shift b ∪ .ker g) (γ.un S i) (γ.round (a · + b) i) = (Problem.sol (V ∪ .ker g) (γ.un S i) (γ.round a i)).map (y α i) := by
    simpa [sol_ker _ _ (γ.un_pos_blocks S i), sol] using pre i g _ ⊥
  have w := γ.approx W
  have k (p q) : γ.HasGerm (fun i => g.map (γ.lift · i) p q) _ := γ.is_lift (g p q)
  refine ⟨tendsto_nhds_unique ((w.shift b).dim _) ((w.dim a).congr fun k => by rw [sol, dim]), tendsto_nhds_unique ((w.shift b).defect _) ((w.defect a).congr fun k => ?_),
    tendsto_nhds_unique ((w.shift b).gap ((γ.approx W').shift b) k _) ((w.gap (γ.approx W') k a).congr fun k => ?_),
    tendsto_nhds_unique (((w.shift b).ker k).dim _) (((w.ker k).dim a).congr fun k => by rw [ker, dim]),
    tendsto_nhds_unique ((((w.shift b).ker k).union ((w.ker k).shift b)).dim _) (((w.ker k).dim a).congr fun k => .symm (by rw [Problem.sol_union, ker, sol, inf_idem, dim]))⟩
  · have dim (A) : rdim R (Submodule.map ((y α k.2).compLeft (Finset (Fin (S.width + 1)))) A) = rdim R A := realDim_map_eq₂ fun _ _ => (map_eq_zero_iff _ inj.comp_left).1
    rw [Problem.homology, Problem.homology, show ((γ.cut W k).shift b).chains _ _ = ((γ.cut W k).chains (γ.un S k.2) (γ.round a k.2)).map ((y α k.2).compLeft _) from ?_,
      ← Submodule.map_comp, show _ ∘ₗ (y α k.2).compLeft _ = (y α k.2).compLeft _ ∘ₗ Problem.koszul S R α (γ.un S k.2) from
        LinearMap.ext fun _ => funext₂ fun _ _ => by simp [y, Problem.koszul_apply, mul_assoc, mul_comm], Submodule.map_comp, dim, dim]
    refine SetLike.coe_injective (.trans (congrArg (Set.pi _) (funext fun T => congrArg SetLike.coe (.trans (congrArg _ ?_)
      (d.sol_shift _ b (γ.un_pos_blocks S _) fun j => le_add_of_le_of_nonneg (γ.le_round l k.2 j) (show (0 : ℤ) ≤ T.card * γ.un S k.2 j by positivity))))) (Set.piMap_image_univ_pi ..).symm)
    funext j; have := congrFun (γ.round_add a b k.2) j; simp only [round] at this ⊢; omega
  · unfold round at sol ker; unfold Omega.gap Problem.size; rw [ker, sol_comap, sol_comap, sol, sol, pre, dim, dim, dim, dim]

end Germs
end GaussianVarieties
