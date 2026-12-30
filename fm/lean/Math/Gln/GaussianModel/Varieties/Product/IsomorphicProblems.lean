import Gln.GaussianModel.Varieties.Product.ApproximatelyIsomorphicModules
import Gln.GaussianModel.Varieties.CycleClasses.Duality
import Gln.GaussianModel.Varieties.CycleClasses.Reindex
import Gln.GaussianModel.Varieties.CycleClasses.BaseChange
import Gln.GaussianModel.Varieties.CycleClasses.RiemannRoch
import Gln.GaussianModel.Varieties.Relation.Main
import Gln.GaussianModel.Varieties.Relation.ToricResolution

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 512
namespace GaussianVarieties.Product
open Filter Topology GaussianCohomology GaussianFoundations.Laurent RamanujanBound GaussianVarieties.Class Function Marked MulOpposite
open GaussianFoundations (Site)

variable {F R α β ν : Type} [OpField F] [Algebra Qbar F] [OpField R] [Algebra Qbar R] [Fintype α] [Fintype β] [Fintype ν] {S T : Blocks} {γ : Germs F R} {W : Problem S F α} {W' : Problem S F β} {b : ℕ}

theorem copy_congr {A} {e e' : Site ↪ Site} {x : F} (l : Lies A x) (h : ∀ s ∈ A, e s = e' s) : copyAlong e x = copyAlong e' x := by
  obtain ⟨B, g, k, q⟩ := ClassSpace.exists_copyAlong e x
  exact (copyAlong_eq (k.inter l) fun s m => q s m.1).trans (copyAlong_eq (k.inter l) fun s m => (q s m.1).trans (h s m.2)).symm

theorem copy_smul (g : GaussianFoundations.Laurent.Sym) : ⇑(copyAlong (R := F) g.toEmbedding) = (g • ·) := funext fun _ => copyAlong_eq (Nominal.lies _) fun _ _ => rfl

theorem copy_refl (W : Problem S F α) : W.map (copyAlong (1 : GaussianFoundations.Laurent.Sym).toEmbedding) = W := by simp [copy_smul, Problem.map, comp_def]; exact Set.image_id W

theorem map_map {F' F'' : Type} (φ : F → F') (ψ : F' → F'') : (W.map φ).map ψ = W.map fun x => ψ (φ x) := Set.image_image ..

theorem map_congr {F' : Type} {φ ψ : F → F'} {A} (l : W.LiesOn A) (h : ∀ x, Lies A x → φ x = ψ x) : W.map φ = W.map ψ :=
  Set.image_congr fun w m => Prod.ext rfl (funext fun a => h _ (l w m a))

theorem exists_apart (η : Site ⊕ Site ≃ Site) {A} {e : Site ↪ Site} {N : Problem T F β} (a : (W.map (copyAlong e)).LiesOn Aᶜ) (b : N.LiesOn A) : ∃ h k : Site ↪ Site,
    (W.map (copyAlong e)).map (copyAlong h) = (W.map (copyAlong (.trans .inl η.toEmbedding))).map (copyAlong k) ∧ N.map (copyAlong h) = (N.map (copyAlong (.trans .inr η.toEmbedding))).map (copyAlong k) := by
  classical
  refine ⟨.trans ⟨fun s => if s ∈ A then .inr s else .inl s, fun _ _ => by grind⟩ η.toEmbedding, η.symm.toEmbedding.trans ((e.sumMap (.refl _)).trans η.toEmbedding), ?_, ?_⟩
  · rw [map_congr a fun _ l => copy_congr (e' := .trans .inl η.toEmbedding) l (by simp +contextual)]
    simp only [map_map, ClassSpace.copyAlong_twice]; congr! 4; ext; simp
  · rw [map_map]; exact map_congr b fun _ l => (copy_congr l (by simp +contextual)).trans (ClassSpace.copyAlong_twice ..).symm

variable (γ W) in
theorem dim_copy (e : Site ↪ Site) (a) : γ.dim (W.map (copyAlong e)) a = γ.dim W a := tendsto_nhds_unique (((γ.approx W).copy e).dim a) <|
  ((γ.approx W).dim a).congr fun _ => congrArg (· / _) (Omega.size_map (copyAlg (k := Qbar) (R := R) e) ((Omega.trunc_finite ..).image _)).symm

theorem iso_of_inverse [DecidableEq β] {g : Matrix α β F} {h : Matrix β α F} (k : ∀ y : Marked F F S.Mark F, y.mark .zero = ⊥ → ∀ r ∈ y.sol W.conds, y.mat (g * h) r = r) :
    Omega.Iso W g (∅ ∪ W.comap h ∪ .ker (1 - h * g)) := fun y z => by
  have mul {α β ν : Type} [Fintype α] [Fintype β] [Fintype ν] (g : Matrix α β F) (h : Matrix β ν F) (r) : y.mat (g * h) r = y.mat h (y.mat g r) := funext fun _ => by
    simpa [Matrix.mul_apply] using Finset.sum_comm
  have one (r) : y.mat (1 - h * g) r = r - y.mat g (y.mat h r) := by rw [← mul]; ext; simp [Matrix.one_apply, apply_ite op, DFunLike.ite_apply]
  replace k := k y z
  simp only [mul] at k
  rw [sol_ker _ _ _ z, sol_comap]
  refine ⟨fun r m => ⟨⟨⟨(y.mem_conds _).2 ⟨fun _ => by simpa using sum_mem fun a _ => y.act_top _ (((y.mem_conds _).1 m).1 a), nofun⟩, Set.mem_of_eq_of_mem (s := y.sol W.conds) (k r m) m⟩,
    (one _).trans (by rw [k r m, sub_self])⟩, fun e => by rw [← k r m, e, map_zero]⟩, ?_⟩
  rw [← realDim_map_eq₂ (g := y.mat h) (by exact fun r m e => by simpa [e] using (one r).symm.trans m.2)]
  exact realModuleDim_mono (Submodule.map_le_iff_le_comap.2 (inf_le_left.trans inf_le_right))

variable [IsHard (lin R)] [AlgClosed R] (X : Variety Qbar) [e : Embedded X S]

theorem cl_transport (h : γ.IsCycle W) : γ.cl X W = Λ.pull ((S.embedded Qbar).transport e) (γ.cl (S.var Qbar) W) := by
  rw [← h.cl_reindex (isMap_transport X _), reindex_refl]

theorem dim_eq (h : γ.RegularFrom b W) : γ.dim W (fun _ => b) = Λ.chi (ray X γ b * γ.cl X W) := by simpa [ray] using γ.dim_eq_chi (X := X) (a := fun _ => b) h.2

variable (γ b) in
theorem exists_test (ℓ : Λ X γ →ₗ[ℝ] ℝ) : ∃ μ, γ.Test b μ ∧ ∀ {α : Type} [Fintype α] {W : Problem S F α}, γ.RegularFrom b W → μ W = ℓ (γ.cl X W) := by
  obtain ⟨μ, grid, C, t, high, h⟩ := γ.exists_test ℓ fun _ => b
  exact (t.exists_test high).imp fun ν => .imp_right fun k α _ W r => (k W fun a m => r.2 a (high a m)).symm.trans (h α W r.2).limUnder_eq

theorem regular_copy (e : Site ↪ Site) (c : W.Countable) : γ.RegularFrom b (W.map (copyAlong e)) ↔ γ.RegularFrom b W :=
  ⟨fun h => ⟨c, fun a l => (γ.defect_along ..).symm.trans (h.2 a l)⟩, fun h => ⟨c.image _, fun a l => (γ.defect_along ..).trans (h.2 a l)⟩⟩

open Classical in
theorem cl_shift (h : γ.RegularFrom b W) (l : S.room ≤ b) (a : ℕ) : γ.RegularFrom (b + a) (W.shift a) ∧ ray X γ a * γ.cl X (W.shift a) = γ.cl X W := by
  have eq {d : S.ι → ℝ} (k : ∀ k, b ≤ d k) := γ.shift_eq W W 1 d S.divides_room (fun j => (Nat.cast_le.2 l).trans (k j)) a
  have r : γ.RegularFrom (b + a) (W.shift a) := ⟨(h.1.image _).union (Set.countable_range _), fun d k => by
    replace k (j) : b ≤ d j - a := le_sub_iff_add_le.2 (mod_cast k j)
    simpa using (eq k).2.1.trans (h.2 _ k)⟩
  obtain ⟨P, f⟩ := h.exists_follows (X := X)
  have fin (i) : ((P i).shift a).Finite := ((f.finite i).image _).union (Set.finite_range _)
  have deg (i) (j : ℤ) : j • (axesAt X γ id i).deg = e.degree (S.degree (γ.n i) j) := (degree_eq ..).symm
  choose N _ u v a₁ a₂ k using fun i => (realises_rep X (γ.un S i) (f.finite i)).choose_spec.exists_sum (realises_rep X (γ.un S i) (fin i)).choose_spec
    (Omega.mul R α (S.toric (γ.un S i) (Pi.single 0 a))) (d := S.degree (γ.n i) a) (by simp [mul_assoc, mul_comm]) fun g v m k t =>
      Blocks.mul_mem_values _ (m k t) (S.toric_mem ..) (by simp [Blocks.degree])
  have dims (i) (j : ℤ) (p : b ≤ j) : letI d := j • (axesAt X γ id i).deg; linearMapRealRank ((u i).part d) = Class.dim (N i) d ∧ linearMapRealRank ((v i).part d) = Class.dim (N i) d ∧
      Class.dim (N i) d = Class.dim (reps X γ (P · |>.shift a) i) ((j + a) • (axesAt X γ id i).deg) ∧ Class.dim (N i) d = Class.dim (reps X γ P i) d := by
    have s := S.divides_room.sol_shift (P i) a (γ.un_pos_blocks S i) (g := S.degree (γ.n i) j) fun _ => mul_le_mul_of_nonneg_right (by omega) (Int.natCast_nonneg _)
    have q := (k i (S.degree (γ.n i) j)).2.trans (congrArg (fun A : Submodule R _ => rdim R A) (sup_eq_right.2 s.ge))
    rw [linearMapRealRank_of_injective (RamanujanBound.Variety.Rep.part_injective (a₂ i) _), ← Class.dim, dim_twist, add_smul, deg, deg, ← map_add, (k ..).1, q,
      (realises_rep X _ (fin i)).choose_spec.dim, (realises_rep X _ (f.finite i)).choose_spec.dim]
    exact ⟨congrArg (fun A : Submodule R _ => rdim R A) s.symm, rfl, rfl, (congrArg (fun A : Submodule R _ => rdim R A) s).trans (realDim_map_eq₂ fun _ _ z => funext fun k => S.eq_zero_of_toric (congrFun z k))⟩
  have f' : Follows (X := X) γ (b + a) (W.shift a) (P · |>.shift a) := ⟨fin, by
    rintro _ (⟨w, m, rfl⟩ | ⟨k, rfl⟩)
    exacts [(f.mem w m).imp fun _ => .imp_right (·.mono fun _ m => .inl ⟨_, m, rfl⟩), ⟨fun l _ => (Pi.single k.2 1 : α → R) l, (Germs.HasGerm.one (γ := γ)).single k.2, .of_forall fun _ => .inr ⟨k, rfl⟩⟩],
    (add_right_surjective (a : ℤ)).forall.2 fun j p => by
      rw [Int.cast_add, Int.cast_natCast, (eq fun _ => mod_cast (by omega : b ≤ j)).1]
      exact (f.tendsto j (by omega)).congr fun i => by rw [← (dims i j (by omega)).2.2.1, (dims i j (by omega)).2.2.2], fun j p => r.2 _ fun _ => mod_cast p⟩
  have near : Family.Near ((nullVolumeOrder S γ).times 1) (axesAt X γ id) (reps X γ P) ⟨fun i => (reps X γ (P · |>.shift a) i).twist (e.degree (S.degree (γ.n i) a))⟩ := by
    refine .trans (B := ⟨N⟩) (.of u ?_ ?_) (.symm (.of v ?_ ?_)) <;> refine (eventually_ge_atTop (b : ℤ)).mono fun j p => Order.le _ (Order.zero _) fun i => ?_
    · rw [dim_ker, (dims i j p).1, (dims i j p).2.2.2, sub_self]
    · rw [dim_coker, (dims i j p).1, sub_self]
    · rw [dim_ker, linearMapRealRank_of_injective (RamanujanBound.Variety.Rep.part_injective (a₂ i) _), Class.dim, sub_self]
    · rw [dim_coker, (dims i j p).2.1, sub_self]
  refine ⟨r, .symm (((f.hasClass (isCycle h)).near near).unique (((tendsto_atTop_add_const_right _ (a : ℤ) tendsto_id).eventually (f'.hasClass (isCycle r))).mono fun g h => ?_))⟩
  rw [id, ← Family.twist_twist, ← ray_ray] at h
  convert h using 2
  unfold Family.twist; congr 1; exact funext fun i => by rw [deg]

variable [IsHard (lin F)] [γ.HasSections] [NeZero b]

theorem cl_iso {g} (h : Omega.Iso W g W') (c : W'.Countable) (r : γ.RegularFrom b W) : γ.RegularFrom b W' ∧ γ.cl X W' = γ.cl X W := by
  choose μ t k using exists_test γ b X
  have r' := ((t 0).iso h r.1 c).1.1 r
  exact ⟨r', Module.eval_apply_injective ℝ (LinearMap.ext fun ℓ => (k ℓ r').symm.trans ((((t ℓ).iso h r.1 c).2 r).symm.trans (k ℓ r)))⟩

theorem exists_unit (r : γ.RegularFrom b W) : ∃ (V : Problem S F Unit) (c : ℝ), γ.RegularFrom b V ∧ γ.cl X W = c • γ.cl X V := by
  classical
  obtain ⟨p, (i : p * p = p), n⟩ := exists_idempotent F (r := (Fintype.card α + 1)⁻¹) (by positivity) (inv_le_one_of_one_le₀ (by simp))
  have : Module.Projective F (α → F ∙ p) := .of_equiv (DFinsupp.linearEquivFunOnFintype (R := F))
  obtain ⟨j, inj⟩ := exists_injective_of_realDim_le (R := F) (M := α → F ∙ p) (N := F) (by simpa [realDim_span_singleton, n] using mul_inv_le_one_of_le₀ (by simp) (by positivity))
  obtain ⟨π, q⟩ := exists_extend_of_ker j .id (by simp [LinearMap.ker_eq_bot.2 inj])
  let y (a : α) := j (Pi.single a ⟨p, Submodule.mem_span_singleton_self p⟩)
  have mul (a c) : y a * (π 1 c).1 = if a = c then p else 0 := (congr(($(π.map_smul (y a) 1) c).1).symm.trans (by
    rw [smul_eq_mul, mul_one, show π (y a) = _ from LinearMap.congr_fun q _]; simp [Pi.single_apply, apply_ite Subtype.val, eq_comm]))
  choose μ t k using exists_test γ b X
  have r' : γ.RegularFrom b (W.map odds) := (regular_copy _ r.1).2 r
  have H (ℓ) := (t ℓ).multiple r' (φ := evens) (Set.forall_mem_image.2 fun _ _ _ _ => (commute_halves ..).symm) (1 - p)
  obtain ⟨s, eq⟩ := cl_iso X (iso_of_inverse (g := .of fun a (_ : Unit) => evens (y a)) (h := .of fun _ a => evens (π 1 a).1) fun x z v m => funext fun a => by
    have := congrFun ((sol_ker _ _ _ z).le m).2 a
    simpa [Matrix.mul_apply, ← map_mul evens, mul, Matrix.diagonal_apply, apply_ite op, apply_ite x.act, apply_ite evens, DFunLike.ite_apply, sub_eq_zero, eq_comm (a := v a), -op_mul] using this)
    ((Set.countable_empty.union ((H 0).1.1.image _)).union (Set.countable_range _)) (H 0).1
  refine ⟨_, Fintype.card α + 1, s, Module.eval_apply_injective ℝ (LinearMap.ext fun ℓ => show ℓ _ = ℓ _ from ?_)⟩
  rw [map_smul, eq, ← k ℓ (H ℓ).1, (H ℓ).2, k ℓ r', rank_one_sub i, sub_sub_cancel, n, smul_eq_mul, mul_inv_cancel_left₀ (by positivity)]
  exact congrArg ℓ ((isCycle r).cl_copy X _).2.symm

end GaussianVarieties.Product
