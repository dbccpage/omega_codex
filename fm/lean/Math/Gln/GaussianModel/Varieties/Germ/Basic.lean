import Gln.GaussianModel.Varieties.Germ.Solutions

noncomputable section
namespace GaussianVarieties
open GaussianCohomology Module Filter Topology GaussianFoundations.Laurent

variable {S : Blocks} {F R α κ : Type} [OpField F] [Algebra Qbar F] [OpField R] [Algebra Qbar R] [Fintype α]

namespace Problem

abbrev part {F α : Type} (W : Problem S F α) (s : Finset W) : Problem S F α := Subtype.val '' (s : Set W)

theorem part_finite {F α : Type} (W : Problem S F α) (s) : (W.part s).Finite := s.finite_toSet.image _

theorem part_subset {F α : Type} (W : Problem S F α) (s) : W.part s ⊆ W := Subtype.coe_image_subset ..

theorem part_mono {F α : Type} (W : Problem S F α) : Monotone W.part := fun _ _ h => Set.image_mono h

theorem eventually_subset_part {F α : Type} {V W : Problem S F α} (f : V.Finite) (h : V ⊆ W) : ∀ᶠ s in atTop, V ⊆ W.part s :=
  (eventually_ge_atTop (f.preimage Subtype.val_injective.injOn).toFinset).mono fun _ l x m => ⟨⟨x, h m⟩, l (by simpa), rfl⟩

theorem map_range {F F' α : Type} (φ : F → F') (m : κ → S.Mark) (f : κ → α → F) :
    map φ (.range fun k => (m k, f k)) = .range fun k => (m k, fun a => φ (f k a)) := (Set.range_comp ..).symm

abbrev size (a : S.ι → ℝ) (W : Problem S R α) (u : S.ι → ℕ) : ℝ := rdim R (W.sol u fun i => ⌈a i * u i⌉)

structure Tame [Fintype κ] (f : Problem S R α → (S.ι → ℕ) → ℝ) (a : κ → S.ι → ℝ) : Prop where
  le (W u) : |f W u| ≤ ∑ k, size (a k) W u
  sub_le {W W'} (u) : W ⊆ W' → |f W u - f W' u| ≤ ∑ k, (size (a k) W u - size (a k) W' u)

theorem tame_size (a : S.ι → ℝ) : Tame (size (R := R) (α := α) a) fun _ : Unit => a :=
  ⟨by simp [abs_of_nonneg], fun _ h => by simp [abs_of_nonneg (sub_nonneg.2 (realModuleDim_mono (sol_anti h)))]⟩

theorem tame_homology (a : S.ι → ℝ) :
    Tame (fun (W : Problem S R α) u => W.homology u fun i => ⌈a i * u i⌉) fun (T : Finset (Fin (S.width + 1))) i => a i + T.card := by
  have (W : Problem S R α) (u : S.ι → ℕ) : rdim R (W.chains u fun i => ⌈a i * u i⌉) = ∑ T : Finset (Fin (S.width + 1)), size (a · + T.card) W u :=
    realDim_chains.trans <| Finset.sum_congr rfl fun T _ => congrArg (rdim R <| W.sol u ·) <| funext fun i => by
      rw [← Int.ceil_add_intCast, add_mul]; simp
  exact ⟨fun W u => (abs_of_nonneg homology_nonneg).trans_le (homology_le.trans (this ..).le),
    fun u h => (abs_homology_sub h).trans (by rw [this, this, Finset.sum_sub_distrib])⟩

end Problem

namespace Germs
open Problem
variable (γ : Germs F R) {W W' : Problem S F α} {a : S.ι → ℝ}

@[simp] theorem mk_lift (x : F) : ultraMk Qbar R γ.filter (γ.lift x) = γ.emb x := Function.invFun_eq (UltraPower.mk_surjective _ _)

theorem vol_pos (S : Blocks) (i) : 0 < S.vol (S.units (γ.n i)) := S.vol_pos (S.units_pos (Nat.cast_pos.2 (γ.pos i)))

theorem exists_finrank_le (a : S.ι → ℝ) :
    ∃ C > 0, ∀ i, finrank Qbar (S.sections fun b => ⌈a b * (S.units (γ.n i) b : ℕ)⌉) / S.vol (S.units (γ.n i)) ≤ C :=
  (S.exists_finrank_ceil_le a).imp fun _ h => ⟨h.1, fun i => (div_le_iff₀ (γ.vol_pos S i)).2 ((h.2 _ (S.units_pos (γ.pos i))).trans (by simp))⟩

abbrev scaled (f : Problem S R α → (S.ι → ℕ) → ℝ) (W : Problem S R α) (i : ℕ) : ℝ := f W (S.units (γ.n i)) / S.vol (S.units (γ.n i))

section
variable {J : Type} [Fintype J] {f : Problem S R α → (S.ι → ℕ) → ℝ} {b : J → S.ι → ℝ} (t : Tame f b)
include t

theorem abs_scaled_le (W i) : |γ.scaled f W i| ≤ ∑ j, γ.scaled (size (b j)) W i := by
  rw [abs_div, abs_of_pos (γ.vol_pos S i), ← Finset.sum_div]; exact div_le_div_of_nonneg_right (t.le ..) (γ.vol_pos S i).le

theorem abs_scaled_sub {W W'} (h : W ⊆ W') (i) :
    |γ.scaled f W i - γ.scaled f W' i| ≤ ∑ j, (γ.scaled (size (b j)) W i - γ.scaled (size (b j)) W' i) := by
  simp only [← sub_div, abs_div, abs_of_pos (γ.vol_pos S i), ← Finset.sum_div]; exact div_le_div_of_nonneg_right (t.sub_le _ h) (γ.vol_pos S i).le

theorem tendsto_lift (h : W.Finite) : Tendsto (fun i => γ.scaled f (W.map (γ.lift · i)) i) γ.filter (𝓝 (γ.limit f W)) := by
  choose C _ l using fun j => γ.exists_finrank_le (b j)
  obtain ⟨x, -, e⟩ := (isCompact_closedBall (0 : ℝ) (∑ j, Fintype.card α * C j)).ultrafilter_le_nhds'
    (γ.filter.map fun i => γ.scaled f (W.map (γ.lift · i)) i) <| univ_mem' (f := γ.filter.1) fun i => mem_closedBall_zero_iff.2 <|
      (γ.abs_scaled_le t ..).trans <| Finset.sum_le_sum fun j _ => (div_le_div_of_nonneg_right rdim_sol_le_card_mul (γ.vol_pos S i).le).trans
        ((mul_div_assoc ..).trans_le (mul_le_mul_of_nonneg_left (l j i) (Nat.cast_nonneg _)))
  convert! e
  refine Tendsto.limUnder_eq (tendsto_nhds_of_eventually_eq ((eventually_subset_part h subset_rfl).mono fun s m => ?_))
  rw [show Subtype.val '' (s : Set W) = W from (W.part_subset s).antisymm m]
  exact Tendsto.limUnder_eq e

theorem tendsto_limit [Finite κ] (m : κ → S.Mark) (c : κ → α → F) (x : κ → α → ℕ → R) (e : ∀ k a, ultraMk Qbar R γ.filter (x k a) = γ.emb (c k a)) :
    Tendsto (fun i => γ.scaled f (.range fun k => (m k, (x k · i))) i) γ.filter (𝓝 (γ.limit f (.range fun k => (m k, c k)))) := by
  have := Fintype.ofFinite κ
  choose C _ l using fun j => γ.exists_finrank_le (b j)
  have key (y z : κ → α → R) (i) : |γ.scaled f (.range fun k => (m k, y k)) i - γ.scaled f (.range (fun k => (m k, y k)) ∪ .range fun k => (m k, z k)) i| ≤
      ∑ j, C j * ∑ p : κ × α, ‖z p.1 p.2 - y p.1 p.2‖ := (γ.abs_scaled_sub t Set.subset_union_left i).trans <| Finset.sum_le_sum fun j _ => by
    refine le_trans ?_ (mul_le_mul_of_nonneg_right (l j i) (by positivity))
    rw [← sub_div, div_mul_eq_mul_div]
    exact div_le_div_of_nonneg_right (sub_le_iff_le_add'.2 (rdim_sol_le_union_add_norm ..)) (γ.vol_pos S i).le
  have z : Tendsto (fun i => ∑ j, C j * ∑ p : κ × α, ‖x p.1 p.2 i - γ.lift (c p.1 p.2) i‖) γ.filter (𝓝 0) := by
    simpa using tendsto_finsetSum .univ fun j _ => (tendsto_finsetSum .univ fun (p : κ × α) _ =>
      (UltraPower.mk_eq_mk γ.filter).1 ((e p.1 p.2).trans (γ.mk_lift _).symm)).const_mul (C j)
  refine (γ.tendsto_lift t (Set.finite_range _)).congr_dist (squeeze_zero (fun _ => dist_nonneg) (fun i => ?_) (by simpa using z.add z))
  rw [Problem.map_range]
  refine (dist_triangle_right _ _ _).trans (add_le_add (key _ (x · · i) i) ?_)
  rw [Set.union_comm]
  exact (key ..).trans (by simp only [norm_sub_rev, le_rfl])

theorem abs_limit_sub (fin : W'.Finite) (h : W ⊆ W') : |γ.limit f W - γ.limit f W'| ≤ ∑ j, (γ.dim W (b j) - γ.dim W' (b j)) :=
  le_of_tendsto_of_tendsto' ((γ.tendsto_lift t (fin.subset h)).sub (γ.tendsto_lift t fin)).abs
    (tendsto_finsetSum _ fun _ _ => (γ.tendsto_lift (tame_size _) (fin.subset h)).sub (γ.tendsto_lift (tame_size _) fin))
    fun _ => γ.abs_scaled_sub t (Set.image_mono h) _

theorem abs_limit_le (fin : W.Finite) : |γ.limit f W| ≤ ∑ j, γ.dim W (b j) :=
  le_of_tendsto_of_tendsto' (γ.tendsto_lift t fin).abs (tendsto_finsetSum _ fun _ _ => γ.tendsto_lift (tame_size _) fin) fun _ => γ.abs_scaled_le t ..

theorem tendsto_limit_part (W : Problem S F α) : Tendsto (fun s => γ.limit f (W.part s)) atTop (𝓝 (γ.limit f W)) := by
  have conv (c : ℝ) (o : |c| = 1) : ∃ x, Tendsto (fun s => ∑ j, γ.dim (W.part s) (b j) + c * γ.limit f (W.part s)) atTop (𝓝 x) := by
    have le (x : ℝ) : -(c * x) ≤ |x| := (neg_le_abs _).trans (by simp [o])
    refine ⟨_, tendsto_atTop_ciInf (fun s s' l => ?_) ⟨0, Set.forall_mem_range.2 fun s => ?_⟩⟩
    · have := (le _).trans (γ.abs_limit_sub t (W.part_finite s') (W.part_mono l))
      rw [Finset.sum_sub_distrib] at this; linarith
    · linarith [(le _).trans (γ.abs_limit_le t (W.part_finite s))]
  obtain ⟨⟨x, p⟩, y, q⟩ := conv 1 abs_one, conv (-1) (by simp)
  have : Tendsto (fun s => γ.limit f (W.part s)) atTop (𝓝 ((x - y) / 2)) := ((p.sub q).div_const 2).congr fun _ => by ring
  convert this
  exact (this.congr fun s => (γ.tendsto_lift t (W.part_finite s)).limUnder_eq.symm).limUnder_eq

end

section
variable [Finite κ] (m : κ → S.Mark) (c : κ → α → F) (x : κ → α → ℕ → R) (e : ∀ k a, ultraMk Qbar R γ.filter (x k a) = γ.emb (c k a))
include e

theorem tendsto_dim (a) : Tendsto (fun i => γ.scaled (size a) (.range fun k => (m k, (x k · i))) i) γ.filter (𝓝 (γ.dim (.range fun k => (m k, c k)) a)) :=
  γ.tendsto_limit (tame_size a) m c x e

theorem tendsto_defect (a : S.ι → ℝ) : Tendsto (fun i => γ.scaled (fun W u => W.homology u fun b => ⌈a b * u b⌉) (.range fun k => (m k, (x k · i))) i)
    γ.filter (𝓝 (γ.defect (.range fun k => (m k, c k)) a)) := γ.tendsto_limit (tame_homology a) m c x e

end

theorem tendsto_dim_lift (h : W.Finite) (a) : Tendsto (fun i => γ.scaled (size a) (W.map (γ.lift · i)) i) γ.filter (𝓝 (γ.dim W a)) :=
  γ.tendsto_lift (tame_size a) h

theorem tendsto_dim_part (W : Problem S F α) (a) : Tendsto (fun s => γ.dim (W.part s) a) atTop (𝓝 (γ.dim W a)) := γ.tendsto_limit_part (tame_size a) W

theorem tendsto_defect_part (W : Problem S F α) (a) : Tendsto (fun s => γ.defect (W.part s) a) atTop (𝓝 (γ.defect W a)) :=
  γ.tendsto_limit_part (tame_homology a) W

theorem dim_nonneg : 0 ≤ γ.dim W a := ge_of_tendsto' (γ.tendsto_dim_part W a) fun s =>
  ge_of_tendsto' (γ.tendsto_dim_lift (W.part_finite s) a) fun i => div_nonneg realModuleDim_nonneg (γ.vol_pos S i).le

theorem defect_nonneg : 0 ≤ γ.defect W a := ge_of_tendsto' (γ.tendsto_defect_part W a) fun s =>
  ge_of_tendsto' (γ.tendsto_lift (tame_homology a) (W.part_finite s)) fun i => div_nonneg homology_nonneg (γ.vol_pos S i).le

theorem dim_anti (h : W ⊆ W') : γ.dim W' a ≤ γ.dim W a := ge_of_tendsto' (γ.tendsto_dim_part W a) fun s =>
  le_of_tendsto (γ.tendsto_dim_part W' a) <| (eventually_subset_part (W.part_finite s) ((W.part_subset s).trans h)).mono fun s' l =>
    le_of_tendsto_of_tendsto' (γ.tendsto_dim_lift (W'.part_finite s') a) (γ.tendsto_dim_lift (W.part_finite s) a) fun i =>
      div_le_div_of_nonneg_right (realModuleDim_mono (sol_anti (Set.image_mono l))) (γ.vol_pos S i).le

section
variable {J I : Type} [Fintype J] {f : Problem S R α → (S.ι → ℕ) → ℝ} {b : J → S.ι → ℝ} {l : Filter I} {V : I → Problem S F α}

theorem abs_limit_sub' (t : Tame f b) (h : W ⊆ W') : |γ.limit f W - γ.limit f W'| ≤ ∑ j, (γ.dim W (b j) - γ.dim W' (b j)) :=
  le_of_tendsto_of_tendsto' ((γ.tendsto_limit_part t W).sub_const _).abs (tendsto_finsetSum _ fun _ _ => (γ.tendsto_dim_part W _).sub_const _) fun s =>
    le_of_tendsto_of_tendsto ((γ.tendsto_limit_part t W').const_sub _).abs (tendsto_finsetSum _ fun _ _ => (γ.tendsto_dim_part W' _).const_sub _) <|
      (eventually_subset_part (W.part_finite s) ((W.part_subset s).trans h)).mono fun s' => γ.abs_limit_sub t (W'.part_finite s')

theorem tendsto_dim_of_subset (sub : ∀ i, V i ⊆ W) (all : ∀ w ∈ W, ∀ᶠ i in l, w ∈ V i) (a) : Tendsto (fun i => γ.dim (V i) a) l (𝓝 (γ.dim W a)) :=
  tendsto_order.2 ⟨fun _ h => .of_forall fun i => h.trans_le (γ.dim_anti (sub i)), fun _ h =>
    have ⟨s, h⟩ := ((γ.tendsto_dim_part W a).eventually_lt_const h).exists
    ((W.part_finite s).eventually_all.2 fun w m => all w (W.part_subset s m)).mono fun _ m => (γ.dim_anti m).trans_lt h⟩

theorem tendsto_limit_of_subset (t : Tame f b) (sub : ∀ i, V i ⊆ W) (all : ∀ w ∈ W, ∀ᶠ i in l, w ∈ V i) :
    Tendsto (fun i => γ.limit f (V i)) l (𝓝 (γ.limit f W)) :=
  tendsto_iff_dist_tendsto_zero.2 <| squeeze_zero (fun _ => dist_nonneg) (fun i => γ.abs_limit_sub' t (sub i)) <| by
    simpa using tendsto_finsetSum .univ fun j _ => (γ.tendsto_dim_of_subset sub all (b j)).sub_const (γ.dim W (b j))

theorem tendsto_defect_of_subset (sub : ∀ i, V i ⊆ W) (all : ∀ w ∈ W, ∀ᶠ i in l, w ∈ V i) (a) :
    Tendsto (fun i => γ.defect (V i) a) l (𝓝 (γ.defect W a)) := γ.tendsto_limit_of_subset (tame_homology a) sub all

end

theorem abs_defect_sub (h : W ⊆ W') :
    |γ.defect W a - γ.defect W' a| ≤ ∑ T : Finset (Fin (S.width + 1)), (γ.dim W (a · + T.card) - γ.dim W' (a · + T.card)) :=
  γ.abs_limit_sub' (tame_homology a) h

theorem defect_le : γ.defect W a ≤ ∑ T : Finset (Fin (S.width + 1)), γ.dim W (a · + T.card) :=
  le_of_tendsto_of_tendsto' (γ.tendsto_defect_part W a) (tendsto_finsetSum _ fun _ _ => γ.tendsto_dim_part W _) fun s =>
    (le_abs_self _).trans (γ.abs_limit_le (tame_homology a) (W.part_finite s))

end Germs
end GaussianVarieties
