import Gln.GaussianModel.FormsAsCovers.MainTheorem.Robustness.RankFunctions.Defs
import Gln.GaussianModel.FormsAsCovers.MainTheorem.Model.WeakModule.Closure
import Gln.GaussianModel.FormsAsCovers.MainTheorem.Products.NearlyRegular.HomologyLengths

noncomputable section

set_option backward.isDefEq.respectTransparency false

namespace FormsAsCovers.Summit.Robustness.Values

open GaussianFoundations GaussianFoundations.Laurent QuaternionForms Grand Grand.Variety Grand.Limit Filter Topology MulOpposite Matrix
open Summit.Near (EvenSiteBaseChange)
open Weak (Degrees Rows ample)
open Products.Rough (ex dm Finite' ex_map ex_eq ex_of_le ex_mono dim_submodule_mono dim_map_eq_sub_dim_inf_ker ex_triangle ex_nonneg ex_map_le ex_comap_le)
open GaussianFoundations.TestsBoundedBy (even odd spare halves)
open Set (range)

variable {P K L : Type} [Divisors P] [OpField K] [OpField L] {d : ℕ} {X : Summit.Model P d} {Y : X.Over} {H : (convex P).Convex} {𝕋 : EvenSiteBaseChange Y} {a b c e h : Deg H}

local notation "𝐡" => Tests.Space.polar H

def Gen {G : Degrees H} {n} (R : Rows K G n Y.all.sec) (a b : Deg H) (ω D : ℝ) : Prop := ∀ᶠ ε in 𝓝[>] 0, ∀ ⦃ι : Type⦄ [Fintype ι] ⦃s : ι → Y.Ring⦄, Weak.NearlyFixed H ε s → ∀ ⦃N : ℕ⦄ ⦃Λ ρ : ℝ⦄,
  (∀ i, s i ∈ Y.all.sec ↑(b - a)) → 0 < N → 0 < Λ → N * D < Λ * ρ → ∃ Ξ : Matrix (Fin (n a)) (Fin (n a)) K, Mx.rk Ξ ≤ (N : ℝ)⁻¹ ∧
    R.dim a * (excess Y.C Λ (range (Y.fn <| s ·)) ∅ - ρ) ≤ Mx.rk (.of fun k (p : ι × _) => (R.act a b (s p.1) * Ξ.map od) k p.2) + ω

variable (H 𝕋) in
structure Space extends Weak.Action (ample H) 𝕋.change.j where
  gen {a : Deg H} {ε : ℝ} : ample H a → 0 < ε → ∀ᶠ θ : ℝ in 𝓝[>] 0, ∃ D, Gen R (a - θ • 𝐡) a ε D

def lift : Site ↪ Site := halves.symm.toEmbedding.trans (.trans (.sumMap (.refl _) odd) halves.toEmbedding)

@[simp] theorem lift_even (t) : lift (even t) = even t := by simp [lift, even]

@[simp] theorem lift_odd (t) : lift (odd t) = odd (odd t) := by simp [lift, odd]

theorem move_smul_eq {J J' : Site ↪ Site} {g : 𝔖} {S} {x : K} (l : Lies S x) (e : ∀ s ∈ S, J (g s) = J' s) : move J (g • x) = move J' x := by
  obtain ⟨T, sub, c, l⟩ := l.exists_countable
  obtain ⟨γ, k⟩ := Site.exists_extend (c.image g) J.injective.injOn
  rw [move_eq J (l.image g) k, ← mul_smul]
  exact (move_eq J' l fun s m => (k _ ⟨s, m, rfl⟩).trans (e s (sub m))).symm

theorem lift_spare (g : 𝔖) (x : K) : move lift (spare g • x) = spare g • move lift x := by
  obtain ⟨T, -, c, l⟩ := (Nominal.lies x).exists_countable
  obtain ⟨γ, k⟩ := Site.exists_extend c lift.injective.injOn
  rw [move_eq lift l k, ← mul_smul, ← move_eq (g := spare g * γ) (lift.trans (spare g).toEmbedding) l fun s m => congrArg (spare g) (k s m)]
  exact move_smul_eq l fun s _ => by obtain ⟨t, rfl⟩ | ⟨t, rfl⟩ := TestsBoundedBy.even_or_odd s <;> simp

theorem lift_of_odd {x : K} (l : Lies (range odd) x) : move lift x = od x := by
  simpa using! move_smul_eq (J := lift) (J' := odd) (g := 1) l (by simp)

theorem lift_ev (x : K) : move lift (ev x) = ev x := (move_eq (g := 1) lift (lies_ev x) (by simp)).trans (one_smul ..)

abbrev lifted : K →+* K := moveHom lift

namespace Space
variable (A B : Space H 𝕋)

abbrev moved : Weak.Action (ample H) 𝕋.change.j where
  n := A.n
  R := A.R.map lifted
  smul g m := by rw [Rows.map_act, A.smul g m]; exact Matrix.ext fun _ _ => lift_spare ..
  const a c := by rw [Rows.map_act, A.const]; exact Matrix.ext fun _ _ => (_root_.map_mul lifted ..).trans (congrArg (· * _) (lift_ev _))
  upper g p := by simpa only [Rows.Kernels, Rows.dim, Rows.map_act, Weak.Action.rk_map] using A.upper g p
  lower g p := by simpa only [Rows.Kernels, Rows.dim, Rows.map_act, Weak.Action.rk_map] using A.lower g p

theorem spans {v ω D} (g : Gen A.R a b ω D) (e : a + v = b) : A.moved.Spans a v ω D := Eventually.mono g fun _ g ι _ s fixed N Λ ρ m pos z lt => by
  classical
  subst e
  obtain ⟨Ξ, small, large⟩ := g fixed (fun i => Summit.Model.Over.mem_step (m i) a) pos z lt
  obtain ⟨U, W, e⟩ := Weak.exists_through (A := Ξ.map od) (p := diagonal fun _ : Unit => corner 𝕋.base.C N) (by simp [corner_spec.1])
    (by rw [Weak.Action.rk_map]; simpa [corner_spec.2])
  refine ⟨fun l => od (U l () * corner _ N), fun _ => lies_range_odd_oddEmbedding _, funext fun _ => by simp only [Pi.smul_apply, op_smul_eq_mul, ← _root_.map_mul, mul_assoc, corner_spec.1], ?_⟩
  rw [← Weak.Action.rk_map lifted, Rows.dim, ← Weak.Action.rk_map lifted] at large
  refine large.trans (add_le_add_left (Rk.real_mono' (Mx.img_le.2 fun p => ?_) le_rfl) _)
  refine ⟨Pi.single p.1 (od (W () p.2)), funext fun b => ?_⟩
  have k l : od (U l () * corner _ N) * od (W () p.2) = lifted (od (Ξ l p.2)) := by
    rw [← _root_.map_mul]; exact .trans (congrArg od (by simpa [mul_apply] using congrFun₂ e l p.2)) (lift_of_odd (lies_range_odd_oddEmbedding _)).symm
  simp only [Free.comb_apply, Pi.single_apply, apply_ite op, op_zero, ite_smul, zero_smul, Finset.sum_ite_eq', Finset.mem_univ, ite_true, Pi.smul_apply, op_smul_eq_mul, mulVec,
    dotProduct, Finset.sum_mul, mul_assoc, k]
  simp only [Matrix.map_apply, of_apply, mul_apply, map_sum, _root_.map_mul]; rfl

abbrev ready : Weak.Ready (ample H) 𝕋 := ⟨A.moved, fun g p => ((A.gen g p).mono fun _ => .imp fun _ k => A.spans k (sub_add_cancel ..)).frequently⟩

theorem keeps_moved {W : ∀ a, Matrix (Fin (A.n a)) (Fin (A.n a)) 𝕋.base.C} (k : A.R.Keeps (Mx.img <| W ·)) : A.moved.R.Keeps fun a => Mx.img ((W a).map od) := by
  classical
  refine ⟨fun {a v} c ⟨u, e⟩ => ?_, fun {a b s v} p q m ⟨u, e⟩ => ?_⟩
  · have : A.R.act a a 1 * W a = W a := Summit.Model.mulVec_ext fun v => (mulVec_mulVec ..).symm.trans (k.one c ⟨v, rfl⟩)
    rw [← e, Mx.lin_apply, mulVec_mulVec, show A.moved.R.act a a 1 = (A.R.act a a 1).map od from Matrix.ext fun _ _ => lift_of_odd (A.odd_one (A.R.one a) ..), ← Matrix.map_mul, this]
  obtain ⟨S, -, cS, l⟩ := (Nominal.lies s).exists_countable
  obtain ⟨T, cT, t⟩ := exists_lies (fun i j => W a i j, fun i j => W b i j)
  rw [lies_prod] at t
  obtain ⟨g, dis⟩ := Site.exists_disjoint cS (cT.preimage even.injective)
  obtain ⟨Z, z⟩ := (Mx.img_le_img (b := A.R.act a b (g • s) * W a) (a := W b)).1 fun _ ⟨v, e⟩ => by
    rw [← e, Mx.lin_apply, ← mulVec_mulVec]; exact k.mem p q (Y.hasSwaps.copy g m) ⟨v, rfl⟩
  have key {x y} (h : odd x = lift ((spare g).symm y)) : x = y := by
    obtain ⟨y, rfl⟩ := (spare g).surjective y
    rw [Equiv.symm_apply_apply] at h
    obtain ⟨t, rfl⟩ | ⟨t, rfl⟩ := TestsBoundedBy.even_or_odd y
    exacts [(disjoint_halves.ne_of_mem ⟨t, rfl⟩ ⟨x, rfl⟩ (by simpa using h.symm)).elim, by simpa using h]
  let f : Site ↪ Site := ⟨fun x => if x ∈ T then odd x else lift ((spare g).symm x), fun x y h => by
    dsimp only at h; split_ifs at h
    exacts [odd.injective h, key h, (key h.symm).symm, (spare g).symm.injective (lift.injective h)]⟩
  have old {c} (t : Lies T fun i j => W c i j) : (W c).map (moveHom f) = (W c).map od := Matrix.ext fun i j => by
    simpa using! move_smul_eq (J := f) (J' := odd) (g := 1) ((t.apply i).apply j) fun _ m => ite_eq_left m
  have new : (A.R.act a b (g • s)).map (moveHom f) = A.moved.R.act a b s := A.smul g m ▸ Matrix.ext fun i j => move_smul_eq (A.lies m l i j) <| by
    rintro _ (⟨t, rfl⟩ | ⟨t, m, rfl⟩) <;> change ite .. = _ <;> rw [Equiv.symm_apply_apply]
    exacts [by simp, ite_eq_right fun h => Set.disjoint_right.1 dis ⟨t, m, rfl⟩ (by simpa using h)]
  replace z := congrArg (·.map (moveHom f)) z
  simp only [Matrix.map_mul, old t.1, old t.2, new] at z
  exact ⟨Z.map (moveHom f) *ᵥ u, by simp only [← e, Mx.lin_apply, mulVec_mulVec, z]⟩

end Space

section
variable {m n m' n' : ℕ}

def blk (x : Matrix (Fin m') (Fin m) K) (y : Matrix (Fin n') (Fin n) K) : Matrix (Fin (m' + n')) (Fin (m + n)) K := (fromBlocks x 0 0 y).submatrix finSumFinEquiv.symm finSumFinEquiv.symm

variable (x x' : Matrix (Fin m') (Fin m) K) (y y' : Matrix (Fin n') (Fin n) K)

theorem blk_add : blk (x + x') (y + y') = blk x y + blk x' y' := .trans (by simp [blk, fromBlocks_add]) (congrFun₂ (submatrix_add ..) ..)

theorem blk_mul {k l} (u : Matrix (Fin m) (Fin k) K) (v : Matrix (Fin n) (Fin l) K) : blk x y * blk u v = blk (x * u) (y * v) := by simp [blk, fromBlocks_multiply]

theorem blk_map {f : K → L} (z : f 0 = 0) : (blk x y).map f = blk (x.map f) (y.map f) := by simp [blk, ← submatrix_map, fromBlocks_map, z]

theorem rk_reindex {α β α' β' : Type} [Fintype α] [Fintype β] [Fintype α'] [Fintype β'] (x : Matrix α β K) (e : α' ≃ α) (f : β' ≃ β) : Mx.rk (x.submatrix e f) = Mx.rk x :=
  (Mx.rk_submatrix_le ..).antisymm (le_of_eq_of_le (by simp) (Mx.rk_submatrix_le (x.submatrix e f) e.symm f.symm))

theorem rk_blk : Mx.rk (blk x y) = Mx.rk x + Mx.rk y := by rw [blk, rk_reindex, Mx.rk_fromBlocks]

def split : (Fin (m + n) → K) ≃ₗ[Kᵐᵒᵖ] (Fin m → K) × (Fin n → K) := (LinearEquiv.funCongrLeft _ _ finSumFinEquiv).trans (.sumArrowLequivProdArrow ..)

theorem split_blk (v) : split (blk x y *ᵥ v) = (x *ᵥ (split v).1, y *ᵥ (split v).2) := by
  ext <;> simp [blk, submatrix_mulVec_equiv, fromBlocks_mulVec, split] <;> rfl

end

@[simps] def sumRows {S : Type} [Ring S] {sec : (P → ℝ) → AddSubgroup S} {G : Degrees H} {m n} (R : Rows K G m sec) (Q : Rows K G n sec) : Rows K G (fun a => m a + n a) sec :=
  ⟨fun a b s => blk (R.act a b s) (Q.act a b s), fun p q => by rw [R.add p q, Q.add p q, blk_add], fun g p q => by rw [blk_mul, R.mul g p q, Q.mul g p q],
    fun s h => by simp [R.off s h, Q.off s h, blk], R.one⟩

theorem Gen.sum {G : Degrees H} {m n ω ω' D D'} {R : Rows K G m Y.all.sec} {Q : Rows K G n Y.all.sec} (p : Gen R a b ω D) (q : Gen Q a b ω' D') :
    Gen (sumRows R Q) a b (ω + ω') (2 * max D D') := (Eventually.and p q).mono fun _ ⟨p, q⟩ ι _ s fixed N Λ ρ mem pos z lt => by
  obtain ⟨x, x₁, x₂⟩ := p fixed (N := N * 2) (ρ := ρ) mem (by positivity) z (by grw [← lt, ← le_max_left]; simp [mul_assoc])
  obtain ⟨y, y₁, y₂⟩ := q fixed (N := N * 2) (ρ := ρ) mem (by positivity) z (by grw [← lt, ← le_max_right]; simp [mul_assoc])
  refine ⟨blk x y, by grw [rk_blk, x₁, y₁]; push_cast; rw [mul_inv]; linarith only, ?_⟩
  grw [Rows.dim, sumRows_act, rk_blk, add_mul, ← Rows.dim, ← Rows.dim, x₂, y₂, add_add_add_comm, ← Mx.rk_fromBlocks,
    ← rk_reindex _ finSumFinEquiv.symm (((Equiv.refl ι).prodCongr finSumFinEquiv.symm).trans (.prodSumDistrib ..))]
  refine le_of_eq (congrArg (Mx.rk · + _) (Matrix.ext fun k ⟨i, l⟩ => ?_))
  simp only [of_apply, sumRows_act, blk_map _ _ (map_zero od), blk_mul]
  obtain ⟨k | k, rfl⟩ := finSumFinEquiv.surjective k <;> obtain ⟨l | l, rfl⟩ := finSumFinEquiv.surjective l <;> simp [blk]

theorem kernels_sum {G : Degrees H} {m n v ε} {R : Rows K G m Y.all.sec} {Q : Rows K G n Y.all.sec} (p : R.dim b ≤ R.dim a + ε / 2 ∧ R.Kernels a v (ε / 2))
    (q : Q.dim b ≤ Q.dim a + ε / 2 ∧ Q.Kernels a v (ε / 2)) : (sumRows R Q).dim b ≤ (sumRows R Q).dim a + ε ∧ (sumRows R Q).Kernels a v ε := by
  simp only [Rows.Kernels, Rows.dim, sumRows_act, rk_blk] at p q ⊢
  exact ⟨by linarith only [p.1, q.1], fun s m u => by linarith only [p.2 s m u, q.2 s m u]⟩

abbrev Space.sum (A B : Space H 𝕋) : Space H 𝕋 where
  n a := A.n a + B.n a
  R := sumRows A.R B.R
  smul g m := by rw [sumRows_act, A.smul g m, B.smul g m]; exact (blk_map _ _ (smul_zero (spare g))).symm
  const a c := by rw [sumRows_act, A.const, B.const]; exact (blk_map _ _ (mul_zero _)).symm
  upper g p := ((A.upper g (half_pos p)).and (B.upper g (half_pos p))).mono fun _ h => kernels_sum h.1 h.2
  lower g p := ((A.lower g (half_pos p)).and (B.lower g (half_pos p))).mono fun _ h => kernels_sum h.1 h.2
  gen g p := ((A.gen g (half_pos p)).and (B.gen g (half_pos p))).mono fun _ ⟨⟨_, x⟩, _, y⟩ => ⟨_, by simpa only [add_halves] using x.sum y⟩

end FormsAsCovers.Summit.Robustness.Values
