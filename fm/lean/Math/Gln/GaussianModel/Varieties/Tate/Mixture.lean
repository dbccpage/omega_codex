import Gln.GaussianModel.Varieties.Germ.Basic
import Gln.GaussianModel.Varieties.MarkedSpace.Basic
import Gln.GaussianModel.Cohomology.Family.Smooth.CentralBundle
import Gln.GaussianModel.Foundations.Laurent.Series.Ultrapower

noncomputable section

namespace GaussianVarieties.Tate
open GaussianCohomology Filter Topology GaussianFoundations.Laurent MulOpposite Problem

variable {S : Blocks} {F R J α ι V : Type} [OpField F] [OpField R]

abbrev family (m : J → S.Mark) (x : J → α → F) : Problem S F α := .range fun j => (m j, x j)

structure Adds (f : (J → α → R) → ℝ) : Prop where
  conj {x y} {θ : R} : IsUnit θ → (∀ j a, θ * y j a = x j a * θ) → f x = f y
  piece {e : R} {x : J → α → R} (w : J → α → R) : e * e = e → (∀ j a, x j a ⫫ e) →
    f (fun j a => e * x j a + (1 - e) * w j a * (1 - e)) = f (fun j a => (1 - e) * w j a * (1 - e)) + ‖e‖ * (f x - f 0)

theorem Adds.sum {f : (J → α → R) → ℝ} (h : Adds f) [Fintype ι] {e : ι → R} (c : CompleteOrthogonalIdempotents e) {x : ι → J → α → R}
    (ap : ∀ i j a k, x i j a ⫫ e k) : f (fun j a => ∑ i, e i * x i j a) = f 0 + ∑ i, ‖e i‖ * (f (x i) - f 0) := by
  induction (Finset.univ : Finset ι) using Finset.cons_induction with
  | empty => simp; rfl
  | cons i s n ih =>
    have (j : J) (a) : (1 - e i) * (∑ k ∈ s, e k * x k j a) * (1 - e i) = ∑ k ∈ s, e k * x k j a := by
      rw [Finset.mul_sum, Finset.sum_mul]
      refine Finset.sum_congr rfl fun k m => ?_
      have n := ne_of_mem_of_not_mem m n
      simp [sub_mul, mul_sub, ← mul_assoc, c.ortho n.symm, (ap k j a i).commute.right_comm, c.ortho n]
    have p := h.piece (fun j a => ∑ k ∈ s, e k * x k j a) (c.idem i) (ap i · · i)
    simp only [this] at p
    simp only [Finset.sum_cons, p, ih]; ring

theorem sum_rank [Fintype ι] {e : ι → R} (c : CompleteOrthogonalIdempotents e) : ∑ i, ‖e i‖ = 1 := by
  rw [← norm_one (α := R), ← c.complete]
  induction (Finset.univ : Finset ι) using Finset.cons_induction with
  | empty => simp
  | cons i s n ih =>
    rw [Finset.sum_cons, Finset.sum_cons, ih, OpField.rank_add (c.idem i) c.isIdempotentElem_sum (c.mul_sum_of_notMem n)]
    exact (Finset.sum_mul ..).trans (Finset.sum_eq_zero fun k m => c.ortho (ne_of_mem_of_not_mem m n))

theorem Adds.mean {f : (J → α → R) → ℝ} (h : Adds f) [Fintype ι] {e : ι → R} (c : CompleteOrthogonalIdempotents e) {x : ι → J → α → R}
    (ap : ∀ i j a k, x i j a ⫫ e k) : f (fun j a => ∑ i, e i * x i j a) = ∑ i, ‖e i‖ * f (x i) := by
  simp [h.sum c ap, mul_sub, ← Finset.sum_mul, sum_rank c]

variable [Fintype α]

theorem adds_rdim_of_intertwiner_maps_mem [Finite J] [AddCommGroup V] [Module R V] (ρ : Rᵐᵒᵖ →+* Module.End R V) (C : (J → α → R) → Submodule R V) [∀ x, FinDim R (C x)]
    (h : ∀ {x y c}, (∀ j a, c * y j a = x j a * c) → ∀ v ∈ C x, ρ (op c) v ∈ C y) : Adds fun x => rdim R (C x) := by
  have mul (a b v) : ρ (op b) (ρ (op a) v) = ρ (op (a * b)) v := by simp
  have le {x y} (θ : Rˣ) (e : ∀ j a, SemiconjBy θ.1 (y j a) (x j a)) : rdim R (C x) ≤ rdim R (C y) :=
    (Marked.realDim_map_eq₂ (g := ρ (op θ)) fun v _ z => by simpa [z] using (mul θ ↑θ⁻¹ v).symm).ge.trans (realModuleDim_mono (Submodule.map_le_iff_le_comap.2 (h e)))
  refine ⟨fun u e => (le u.unit e).antisymm (le u.unit⁻¹ fun j a => .units_inv_symm_left (e j a)), fun {e x} w i ap => ?_⟩
  have same {e : R} (i : e * e = e) {x y : J → α → R} (k : ∀ j a, e * y j a = x j a * e ∧ e * x j a = y j a * e) : (C x).map (ρ (op e)) = (C y).map (ρ (op e)) := by
    apply le_antisymm <;> rintro _ ⟨v, m, rfl⟩
    exacts [⟨_, h (k · · |>.1) v m, by rw [mul, i]⟩, ⟨_, h (k · · |>.2) v m, by rw [mul, i]⟩]
  have split {x : J → α → R} (k : ∀ j a, e * x j a = x j a * e) : rdim R (C x) = rdim R ((C x).map (ρ (op (1 - e)))) + rdim R ((C x).map (ρ (op e))) := by
    rw [← realModuleDim_inf_ker_add_map (ρ (op e)) (C x), show C x ⊓ _ = (C x).map (ρ (op (1 - e))) from le_antisymm (fun v m => ⟨v, m.1, by simpa using m.2⟩) ?_]
    rintro _ ⟨v, m, rfl⟩
    exact ⟨by simpa using sub_mem m (h k v m), by simp [mul, i]⟩
  have frac {x : J → α → R} (k : ∀ j a, x j a ⫫ e) : rdim R ((C x).map (ρ (op e))) = rdim R (C x) * ‖e‖ := by
    obtain ⟨T, c, l, lx⟩ := (pi_apart.2 fun j => pi_apart.2 (k j)).symm.exists_countable
    obtain ⟨E, -, r⟩ := Family.Smooth.exists_further (R := R) c T.empty_subset
    obtain ⟨e, -, rfl⟩ := r.ge l
    have st (c : Rᵐᵒᵖ) := h (x := x) (y := x) fun j a => (Apart.commute ⟨T, (lx.apply j).apply a, r.le ⟨c.unop, by simpa using Nominal.lies _, rfl⟩⟩).symm
    exact (Marked.rdim_map_act_eq_mul_norm (J := Empty) (x := ⟨ρ.comp (RamanujanBound.copyAlong E).op, C x, nofun, (st · _), nofun⟩) e).trans (by simp)
  have A : e * (1 - e) = 0 := by simp [mul_sub, i]
  have B : (1 - e) * e = 0 := by simp [sub_mul, i]
  have D := IsIdempotentElem.one_sub i
  have c (j a) := (ap j a).commute.eq
  have e1 (j a) : e * ((1 - e) * w j a * (1 - e)) = 0 := by simp [← mul_assoc, A]
  have e2 (j a) : (1 - e) * w j a * (1 - e) * e = 0 := by simp [mul_assoc, B]
  have e3 (j a) : e * x j a * e = e * x j a := by rw [mul_assoc, c, ← mul_assoc, i]
  have e4 (j a) : e * (e * x j a) = e * x j a := by rw [← mul_assoc, i]
  rw [split, same i (y := x), frac ap, same D (y := fun j a => (1 - e) * w j a * (1 - e)), split (x := fun j a => (1 - e) * w j a * (1 - e)), same i (y := 0), frac (by simp)]
  · ring
  all_goals intro j a; specialize e1 j a; specialize e2 j a; generalize (1 - e) * w j a * (1 - e) = t at *; simp [mul_add, add_mul, sub_mul, mul_sub, e1, e2, e3, e4, c]

theorem adds_complex [Finite J] [AddCommGroup V] [Module R V] (ρ : Rᵐᵒᵖ →+* Module.End R V) (C : (J → α → R) → Submodule R V) [∀ x, FinDim R (C x)] (d : V →ₗ[R] V)
    (k : ∀ {x y c}, (∀ j a, c * y j a = x j a * c) → ∀ v ∈ C x, ρ (op c) v ∈ C y) (e : ∀ c v, d (ρ (op c) v) = ρ (op c) (d v)) :
    Adds fun x => rdim R (C x) - 2 * rdim R ((C x).map d) :=
  have A := adds_rdim_of_intertwiner_maps_mem ρ C k
  have B := adds_rdim_of_intertwiner_maps_mem ρ (fun x => (C x).map d) fun h => Set.forall_mem_image.2 fun v s => ⟨_, k h v s, e ..⟩
  ⟨fun u h => by linear_combination A.1 u h - 2 * B.1 u h, fun w i a => by linear_combination A.2 w i a - 2 * B.2 w i a⟩

variable [Algebra Qbar R] [Algebra Qbar F] (m : J → S.Mark)

theorem act_mem_sol {x y : J → α → R} {c} (h : ∀ j a, c * y j a = x j a * c) {u g v} (s : v ∈ (family m x).sol u g) :
    ((S.marked R u).pi α).act (op c) v ∈ (family m y).sol u g :=
  mem_sol.2 ⟨fun a => Blocks.mul_mem_baseChange c ((mem_sol.1 s).1 a), Set.forall_mem_range.2 fun j => by
    convert Blocks.mul_mem_baseChange c ((mem_sol.1 s).2 _ ⟨j, rfl⟩) using 1
    exact .trans (Finset.sum_congr rfl fun a _ => show v a * c ⊗ₜ 1 * _ = _ by simp [mul_assoc, h]) (Finset.sum_mul ..).symm⟩

theorem adds_size [Finite J] (a u) : Adds fun x : J → α → R => size a (family m x) u :=
  adds_rdim_of_intertwiner_maps_mem ((S.marked R u).pi α).act (fun x => (family m x).sol u fun i => ⌈a i * u i⌉) fun h _ => act_mem_sol m h

theorem adds_homology [Finite J] (u g) : Adds fun x : J → α → R => (family m x).homology u g := by
  let ρ := (((S.marked R u).pi α).pi (Finset (Fin (S.width + 1)))).act
  have k {x y : J → α → R} {c : R} (h : ∀ j a, c * y j a = x j a * c) (v) (s : v ∈ (family m x).chains u g) : ρ (op c) v ∈ (family m y).chains u g :=
    Submodule.mem_pi.2 fun T t => by rw [Marked.pi_act]; exact act_mem_sol m h (Submodule.mem_pi.1 s T t)
  have e (c v) : koszul S R α u (ρ (op c) v) = ρ (op c) (koszul S R α u v) := by
    ext U a; simp [show ∀ v T a, ρ (op c) v T a = v T a * c ⊗ₜ 1 from fun _ _ _ => rfl, koszul_apply, Finset.sum_mul, mul_assoc]
  exact adds_complex ρ (fun x => (family m x).chains u g) (koszul S R α u) k e

variable (γ : Germs F R)

theorem tendsto_rank {x : ℕ → R} {y : F} (h : ultraMk Qbar R γ.filter x = γ.emb y) : Tendsto (‖x ·‖) γ.filter (𝓝 ‖y‖) :=
  γ.emb.rank_map y ▸ h ▸ UltraPower.tendsto_rank ..

theorem tendsto_finite [Fintype ι] {f} {b : ι → S.ι → ℝ} (t : Tame f b) (x : J → α → F) :
    Tendsto (fun s : Finset J => γ.limit f (family (fun j : s => m j) (x ·))) atTop (𝓝 (γ.limit f (family m x))) :=
  γ.tendsto_limit_of_subset t (fun _ => Set.range_subset_iff.2 fun j => ⟨j, rfl⟩)
    (Set.forall_mem_range.2 fun j => (eventually_ge_atTop {j}).mono fun _ h => ⟨⟨j, by simpa using h⟩, rfl⟩)

theorem adds_limit [Fintype ι] {f : Problem S R α → _} {b : ι → S.ι → ℝ} (t : Tame f b) (h : ∀ (J) [Finite J] (m : J → S.Mark) u, Adds fun x => f (family m x) u) :
    Adds fun x => γ.limit f (family m x) := by
  suffices H : ∀ (J) [Finite J] (m : J → S.Mark), Adds fun x => γ.limit f (family m x) from
    have T := tendsto_finite m γ t
    ⟨fun {x y _} u e => tendsto_nhds_unique (T x) ((T y).congr fun s => ((H s _).1 u (e ·)).symm),
      fun {e x} w i a => tendsto_nhds_unique (T _) (((T fun j a => (1 - e) * w j a * (1 - e)).add (((T x).sub (T 0)).const_mul ‖e‖)).congr fun s =>
        ((H s (m ·)).2 (x := (x ·)) (w ·) i (a ·)).symm)⟩
  intro J _ m
  have T := γ.tendsto_limit t m
  refine ⟨fun {x y θ} u e => ?_, fun {e x} w i ap => ?_⟩
  · choose v hv r using fun i => exists_unit_regular (γ.lift θ i)
    have A : γ.emb θ * ultraMk Qbar R γ.filter v = 1 := (u.map γ.emb).mul_right_cancel (by rw [← γ.mk_lift, ← map_mul, ← map_mul, one_mul]; exact congrArg _ (funext r))
    obtain ⟨v, rfl⟩ := Pi.isUnit_iff.2 hv
    have B : ultraMk Qbar R γ.filter ↑v⁻¹ = γ.emb θ := by rw [← one_mul (ultraMk _ _ _ _), ← A, mul_assoc, ← map_mul]; simp
    refine tendsto_nhds_unique (T x (fun j a => ↑v⁻¹ * γ.lift (y j a) * v) fun j a => ?_) ((T y _ fun _ _ => γ.mk_lift _).congr fun i =>
      congrArg (· / _) ((h J m _).1 (hv i) fun j a => congrFun (show v.1 * (↑v⁻¹ * γ.lift (y j a) * v) = γ.lift (y j a) * v by simp [mul_assoc]) i))
    rw [map_mul, map_mul, B, γ.mk_lift, ← map_mul, e, map_mul, mul_assoc, A, mul_one]
  obtain ⟨E, hE, I⟩ : ∃ E, ultraMk Qbar R γ.filter E = γ.emb e ∧ E * E = E := by
    choose y r using fun i => OpField.regular (γ.lift e i * γ.lift e i)
    replace r : γ.lift e * γ.lift e * y * (γ.lift e * γ.lift e) = γ.lift e * γ.lift e := funext r
    have k : γ.emb e * γ.emb e = γ.emb e := by rw [← map_mul, i]
    have l : γ.emb e * ultraMk Qbar R γ.filter y * γ.emb e = γ.emb e := by simpa [k] using congr(ultraMk Qbar R γ.filter $r)
    have (z : ℕ → R) := congr($r * z)
    simp only [mul_assoc] at this
    exact ⟨γ.lift e * y * γ.lift e * (γ.lift e * y * γ.lift e), by simp [l, k], by simp only [mul_assoc, this]⟩
  obtain ⟨g, k, off⟩ := (pi_apart.2 fun j => pi_apart.2 (ap j)).symm.exists_copy E
  replace hE : ultraMk Qbar R γ.filter (g • E) = γ.emb e := by rw [← k, γ.emb.map_copy, ← hE]; simp [ultraMk_apply]; rfl
  choose X hX aX using fun j a => UltraPower.exists_mk_apart _ (γ.emb.toOpHom.apart ((off.symm.apply j).apply a))
  replace hX (j a) : ultraMk Qbar R γ.filter (X j a) = γ.emb (x j a) := hX j a
  refine tendsto_nhds_unique (T _ (fun j a => g • E * X j a + (1 - g • E) * γ.lift (w j a) * (1 - g • E)) (by simp [hE, hX]))
    (((T _ (fun j a => (1 - g • E) * γ.lift (w j a) * (1 - g • E)) (by simp [hE])).add ((tendsto_rank γ hE).mul ((T x X hX).sub (T 0 0 (by simp))))).congr fun i => ?_)
  simp only [Germs.scaled, ← sub_div, ← mul_div_assoc, ← add_div]
  exact congrArg (· / _) ((h J m _).2 (fun j a => γ.lift (w j a) i) (by simpa using congr(g • $I i)) fun j a => (((aX j a).apply i).symm.apply i).symm).symm

theorem adds_dim (a) : Adds fun x : J → α → F => γ.dim (family m x) a := adds_limit m γ (tame_size a) fun _ _ m => adds_size m a

theorem adds_defect (a) : Adds fun x : J → α → F => γ.defect (family m x) a := adds_limit m γ (tame_homology a) fun _ _ m u => adds_homology m u _

end GaussianVarieties.Tate
