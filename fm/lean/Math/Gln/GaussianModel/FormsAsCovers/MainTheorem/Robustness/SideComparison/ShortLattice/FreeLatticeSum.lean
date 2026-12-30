import Gln.GaussianModel.FormsAsCovers.MainTheorem.Robustness.SideComparison.ShortLattice.OddVectorSpans
import Gln.GaussianModel.FormsAsCovers.MainTheorem.Robustness.RankFunctions.LinkedQuotient
import Gln.GaussianModel.FormsAsCovers.MainTheorem.Robustness.RankFunctions.SubquotientRank

set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace FormsAsCovers.Summit.Robustness.Join.Short
open GaussianFoundations GaussianFoundations.Laurent QuaternionForms Grand.Variety Filter Topology MulOpposite Robustness.Values Matrix
open Grand.Limit (Divisors IsConvex)
open Products.Rough (ex dm Finite' dim_map_eq_sub_dim_inf_ker dim_submodule_mono ex_mono ex_eq ex_of_le ex_nonneg)
open Weak (ample Rows)
variable {K V W W' : Type} [OpField K] [AddCommGroup V] [Module Kᵐᵒᵖ V] [AddCommGroup W] [Module Kᵐᵒᵖ W] [AddCommGroup W'] [Module Kᵐᵒᵖ W']

theorem eventually_pencil [Algebra ℚ K] [Finite' K V] (A B : V →ₗ[Kᵐᵒᵖ] W) (S : Submodule Kᵐᵒᵖ V) {ε : ℝ} (pos : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, dm (S.map A) ≤ dm (S.map (A + n • B)) + ε ∧ dm (S.map B) ≤ dm (S.map (A + n • B)) + ε := by
  let U (m : ℕ) := ⨆ i ∈ Set.Ioc 0 m, S ⊓ (A + i • B).ker
  have sub (m) : U m ≤ S := iSup₂_le fun _ _ => inf_le_left
  obtain ⟨m, most⟩ := exists_lt_of_lt_ciSup (sub_lt_self (⨆ m, dm (U m)) pos)
  have same {n} (out : n ∉ Set.Ioc 0 m) : dm (U m ⊓ (A + n • B).ker) = dm (U m ⊓ B.ker) := by
    suffices (U m).map (A + n • B) = (U m).map B by simpa only [dim_map_eq_sub_dim_inf_ker, sub_right_inj] using congrArg dm this
    simp only [U, Submodule.map_iSup]
    refine iSup_congr fun i => iSup_congr fun k => ?_
    obtain ⟨u, e⟩ := (IsUnit.mk0 (n - i : ℚ) (sub_ne_zero.2 (mod_cast fun e => out (e ▸ k)))).map (algebraMap ℚ Kᵐᵒᵖ)
    have eq {v} (z : v ∈ S ⊓ (A + i • B).ker) : (A + n • B) v = B (u • v) := by
      rw [Units.smul_def, B.map_smul, e, map_sub, map_natCast, map_natCast, sub_smul, Nat.cast_smul_eq_nsmul, Nat.cast_smul_eq_nsmul, sub_eq_neg_add]
      exact congrArg (· + _) (eq_neg_of_add_eq_zero_left z.2)
    exact le_antisymm (Submodule.map_le_iff_le_comap.2 fun v z => ⟨_, Submodule.smul_mem _ u.1 z, (eq z).symm⟩)
      (Submodule.map_le_iff_le_comap.2 fun v z => have k := Submodule.smul_mem _ u⁻¹.1 z; ⟨_, k, (eq k).trans (congrArg B (smul_inv_smul u v))⟩)
  filter_upwards [eventually_gt_atTop m] with n late
  have near := ex_mono (le_iSup₂_of_le n ⟨by omega, le_rfl⟩ le_rfl : S ⊓ (A + n • B).ker ≤ U n) (le_refl (U m))
  have zero := same (n := 0) (by simp)
  rw [ex_eq, ex_of_le (biSup_mono fun _ => .imp_right (·.trans late.le) : U m ≤ U n)] at near
  rw [zero_smul, add_zero] at zero
  simp only [dim_map_eq_sub_dim_inf_ker]
  constructor <;> linarith [same (n := n) (late.not_ge ·.2), le_ciSup (f := (dm <| U ·)) ⟨_, Set.forall_mem_range.2 (dim_submodule_mono <| sub ·)⟩ n, dim_submodule_mono (inf_le_inf_right A.ker (sub m)),
    dim_submodule_mono (inf_le_inf_right B.ker (sub m)), dim_submodule_mono (le_inf inf_le_right (inf_le_left.trans inf_le_right) : S ⊓ (A + n • B).ker ⊓ U m ≤ _)]

theorem dim_map_prod [Finite' K V] (f : V →ₗ[Kᵐᵒᵖ] W) (g : V →ₗ[Kᵐᵒᵖ] W') (S : Submodule Kᵐᵒᵖ V) : dm (S.map (f.prod g)) = dm ((S ⊓ g.ker).map f) + dm (S.map g) := by
  simp only [dim_map_eq_sub_dim_inf_ker, LinearMap.ker_prod, inf_comm f.ker, inf_assoc]; ring

variable {k l m n p q : ℕ}

variable (K m n) in
def cut : (Fin (m + n) → K) ≃ₗ[Kᵐᵒᵖ] (Fin m → K) × (Fin n → K) := LinearEquiv.funCongrLeft _ _ finSumFinEquiv ≪≫ₗ .sumArrowLequivProdArrow ..

def blocks (A : Matrix (Fin k) (Fin m) K) (B : Matrix (Fin l) (Fin n) K) : Matrix (Fin (k + l)) (Fin (m + n)) K :=
  (fromBlocks A 0 0 B).submatrix finSumFinEquiv.symm finSumFinEquiv.symm

section
variable (A A' : Matrix (Fin k) (Fin m) K) (B B' : Matrix (Fin l) (Fin n) K)

theorem blocks_add : blocks (A + A') (B + B') = blocks A B + blocks A' B' := by
  ext i j; cases i using Fin.addCases <;> cases j using Fin.addCases <;> simp [blocks]

theorem blocks_smul {G : Type} [SMulZeroClass G K] (g : G) : blocks (g • A) (g • B) = g • blocks A B := by
  ext i j; cases i using Fin.addCases <;> cases j using Fin.addCases <;> simp [blocks]

theorem blocks_mul (C : Matrix _ (Fin p) K) (D : Matrix _ (Fin q) K) : blocks A B * blocks C D = blocks (A * C) (B * D) := by simp [blocks, fromBlocks_multiply]

theorem rk_blocks : Mx.rk (blocks A B) = Mx.rk A + Mx.rk B := (Mx.rk_submatrix ..).trans (Mx.rk_fromBlocks ..)

theorem cut_blocks (v) : cut K k l (blocks A B *ᵥ v) = (A *ᵥ (cut K m n v).1, B *ᵥ (cut K m n v).2) := by
  ext i <;> simp [cut, blocks, mulVec, dotProduct, Fin.sum_univ_add]

theorem length_blocks₂ (S : Submodule Kᵐᵒᵖ _) : letI U := S.map (cut K m n).1
    dm (S.map (Mx.lin (blocks A B))) = dm (((U ⊓ (Mx.lin B ∘ₗ .snd ..).ker).map (.fst ..)).map (Mx.lin A)) + dm ((U.map (.snd ..)).map (Mx.lin B)) := by
  rw [← Submodule.map_comp, ← Submodule.map_comp (.snd ..), ← dim_map_prod, ← Products.Rough.length_map_of_injective (f := (cut K k l).1) (cut K k l).injective,
    ← Submodule.map_comp, ← Submodule.map_comp]
  exact congrArg (dm <| S.map ·) (LinearMap.ext (cut_blocks A B))
end

variable {P : Type} [Divisors P] {d : ℕ} {X : Summit.Model P d} {H : (convex P).Convex} {𝕋 : Summit.Near.EvenSiteBaseChange X.self} (Γ Δ : Bed H 𝕋) {a b v : Deg H} {ω : ℝ}

open Classical in
def rows : Rows 𝕋.base.C (ample H) (fun a => Γ.n a + Δ.n a) X.self.all.sec where
  act a b s := if ample H a ∧ ample H b then blocks (Γ.R.act a b s) (Δ.R.act a b s) else 0
  add x y := by split; rw [Γ.R.add x y, Δ.R.add x y, blocks_add]; simp
  mul {a b c _ _} g x y := by
    by_cases p : ample H a <;> by_cases q : ample H c <;> simp [p, q, g, blocks_mul, Γ.R.mul (Γ.good g) x y, Δ.R.mul (Δ.good g) x y]
  off _ h := by simp only [h, ↓reduceIte]
  one := Γ.R.one

variable {Γ Δ}

theorem rows_act (p : ample H a) (q : ample H b) (s) : (rows Γ Δ).act a b s = blocks (Γ.R.act a b s) (Δ.R.act a b s) := by simp [rows, p, q]

theorem mulVec_even {A : Matrix (Fin m) (Fin n) K} {c : K} (h : ∀ i j, Commute c (A i j)) (w) : A *ᵥ (c • w) = c • A *ᵥ w := by
  ext; simp [mulVec, dotProduct, Finset.mul_sum, (h _ _).left_comm]

theorem odd_one (Γ : Bed H 𝕋) (c : 𝕋.base.C) (a i j) : Commute (ev c) (Γ.R.act a a 1 i j) :=
  ((lies_ev c).apart (Compare.IsWeak.lies (S := ∅) ⟨Γ.smul, Γ.const⟩ (Γ.R.one a) (.of_fixed fun _ => smul_one _) Set.countable_empty i j) (by simpa using disjoint_halves)).commute

set_option maxHeartbeats 800000 in
theorem hall_rows (x : Hall Γ.R a v 0) (y : Hall Δ.R a v 0) (g : ample H a) (cv : IsConvex v.1) (pω : 0 ≤ ω) : Hall (rows Γ Δ) a v ω := by
  have g' := (ample H).add g cv
  refine ⟨fun s m u => ?_, (x.large.and y.large).mono fun ε ⟨x, y⟩ ι _ s fixed Ξ Z Λ ρ mem pΛ lt => ?_⟩
  · have := add_le_add (x.unit s m u) (y.unit s m u)
    simp only [Rows.dim, rows_act g g, rows_act g g', rk_blocks] at this ⊢; linarith
  obtain ⟨ρ', below, lt⟩ := (((ENNReal.continuous_ofReal.comp (continuous_const_mul Λ)).tendsto ρ).eventually_const_lt lt).exists_lt
  replace x := (x fixed · mem pΛ lt); replace y := (y fixed · mem pΛ lt)
  generalize excess X.self.C Λ (.range (X.self.fn <| s ·)) ∅ = e at x y ⊢
  obtain z | pos := (Mx.rk_nonneg ((rows Γ Δ).act a a 1 * Ξ.map od)).eq_or_lt
  · exact ⟨0, zero_mem _, by rw [← z, zero_mul]; exact add_nonneg (Mx.rk_nonneg _) pω⟩
  let T (Γ : Bed H 𝕋) (c : ι → 𝕋.base.C) := ∑ i, op (ev (c i)) • Γ.R.act a (a + v) (s i)
  have rk {k m} (A : Matrix (Fin k) (Fin m) 𝕋.base.C) (Q : Matrix _ (Fin m) _) : Mx.rk (A * Q) = dm ((Mx.img Q).map (Mx.lin A)) := congrArg dm (Mx.img_mul ..)
  have each {Γ : Bed H 𝕋} (h : ∀ Ξ : Matrix _ (Fin (Γ.n a)) _, ∃ c ∈ Z, Mx.rk (Γ.R.act a a 1 * Ξ.map od) * (e - ρ') ≤ Mx.rk (T Γ c * Ξ.map od) + 0) (S : Submodule 𝕋.base.Cᵐᵒᵖ _)
      (stable : ∀ c : 𝕋.base.C, ∀ v ∈ S, ev c • v ∈ S) : ∃ c ∈ Z, dm (S.map (Mx.lin (Γ.R.act a a 1))) * (e - ρ') ≤ dm (S.map (Mx.lin (T Γ c))) := by
    obtain ⟨Q, le, null⟩ := exists_img stable
    have eq {k} (A : Matrix (Fin k) _ _) : Mx.rk (A * Q.map od) = dm (S.map (Mx.lin A)) :=
      (rk ..).trans (congrArg ENNReal.toReal (le_antisymm ((Rk.triangle ..).trans ((add_le_add ((Rk.map_le ..).trans null.le) le_rfl).trans_eq (zero_add _)))
        (Rk.mono_left (Submodule.map_mono le))))
    simpa only [eq, add_zero] using h Q
  simp only [rows_act g g, rows_act g g', rk, length_blocks₂] at pos ⊢
  have sum (c : ι → 𝕋.base.C) : ∑ i, op (ev (c i)) • blocks (Γ.R.act a (a + v) (s i)) (Δ.R.act a (a + v) (s i)) = blocks (T Γ c) (T Δ c) := by
    ext i j; cases i using Fin.addCases <;> cases j using Fin.addCases <;> simp [blocks, T, Matrix.sum_apply]
  simp only [sum, length_blocks₂]
  have stable (c : 𝕋.base.C) : ∀ w ∈ (Mx.img (Ξ.map od)).map (cut 𝕋.base.C (Γ.n a) (Δ.n a)).1, ev c • w ∈ (Mx.img (Ξ.map od)).map (cut ..).1 := by
    rintro _ ⟨_, ⟨w, rfl⟩, rfl⟩
    exact ⟨ev c • (Ξ.map od *ᵥ w), ⟨ev c • w, mulVec_even (fun _ _ => commute_evenEmbedding_oddEmbedding ..) w⟩, rfl⟩
  generalize (Mx.img (Ξ.map od)).map (cut 𝕋.base.C (Γ.n a) (Δ.n a)).1 = U at *
  obtain ⟨c, mc, x⟩ := each x ((U ⊓ (Mx.lin (Δ.R.act a a 1) ∘ₗ .snd ..).ker).map (.fst ..)) <| by
    rintro c _ ⟨w, ⟨m, z⟩, rfl⟩
    exact ⟨_, ⟨stable c w m, (mulVec_even (odd_one Δ c a) w.2).trans ((congrArg (ev c • ·) z).trans (smul_zero _))⟩, rfl⟩
  obtain ⟨c', mc', y⟩ := each y (U.map (.snd ..)) fun c _ ⟨w, m, e⟩ => ⟨_, stable c w m, e ▸ rfl⟩
  have small := half_pos (mul_pos pos (sub_pos.2 below))
  obtain ⟨n, ⟨first, -⟩, -, second⟩ := ((eventually_pencil (Mx.lin (T Γ c)) (Mx.lin (T Γ c')) ((U ⊓ (Mx.lin (Δ.R.act a a 1) ∘ₗ .snd ..).ker).map (.fst ..)) small).and
    (eventually_pencil (Mx.lin (T Δ c)) (Mx.lin (T Δ c')) (U.map (.snd ..)) small)).exists
  have line (Γ) : Mx.lin (T Γ c) + n • Mx.lin (T Γ c') = Mx.lin (T Γ (c + n • c')) := LinearMap.ext fun w => by
    rw [show T Γ (c + n • c') = T Γ c + n • T Γ c' by simp only [T, Pi.add_apply, Pi.smul_apply, map_add, map_nsmul, op_add, op_smul, add_smul, smul_assoc, Finset.sum_add_distrib, Finset.smul_sum]]
    simp only [LinearMap.add_apply, LinearMap.smul_apply, Mx.lin_apply, add_mulVec, smul_mulVec]
  rw [line] at first second
  have fix : T Δ (c + n • c') * Δ.R.act a a 1 = T Δ (c + n • c') := by
    rw [Matrix.sum_mul]
    refine Finset.sum_congr rfl fun i _ => .trans (Matrix.ext fun k j => ?_) (congrArg _ ((Δ.R.mul (Δ.good g) (Δ.R.one a) (by simpa using mem i)).trans (congrArg _ (mul_one (s i)))))
    simp only [Matrix.smul_apply, Matrix.mul_apply, op_smul_eq_mul, Finset.sum_mul, (odd_one Δ ..).right_comm]
  have more := dim_submodule_mono (Submodule.map_mono (f := Mx.lin (T Γ (c + n • c'))) (Submodule.map_mono (f := .fst ..) (inf_le_inf_left U
    (show (Mx.lin (Δ.R.act a a 1) ∘ₗ .snd ..).ker ≤ (Mx.lin (T Δ (c + n • c')) ∘ₗ .snd ..).ker by
      rw [← fix, Mx.lin_mul, LinearMap.comp_assoc]; exact LinearMap.ker_le_ker_comp ..))))
  exact ⟨_, add_mem mc (nsmul_mem mc' n), by linarith only [x, y, first, second, more, pω]⟩

theorem exists_pair {M M' : RamanujanBound.GrMod (X.self.all.deg H) (ModuleCat.{0} 𝕋.base.Cᵐᵒᵖ)} {i j} (x : Γ.R.IsRowMatrixModel M i) (y : Δ.R.IsRowMatrixModel M' j) (p : Γ.IsFree) (q : Δ.IsFree) :
    ∃ (E : Bed H 𝕋) (k : _), E.R.IsRowMatrixModel (pair M M') k ∧ E.IsFree ∧ ∀ a, E.R.dim a ≤ Γ.R.dim a + Δ.R.dim a := by
  refine ⟨⟨rows Γ Δ, fun g m => ?_, fun a c => ?_, fun a ⟨δ, z, cv⟩ ω pω => ⟨δ / 2, half_pos z, fun t m θ l => ?_⟩, id⟩,
    fun a => (cut ..).symm.1 ∘ₗ (i a).prodMap (j a), ⟨fun {a} g => ?_, fun g g' m w => (cut ..).injective ?_⟩, fun a v g c => hall_rows (p g c) (q g c) g c le_rfl, fun a => ?_⟩
  · dsimp only [rows]; split; rw [Γ.smul g m, Δ.smul g m, blocks_smul]; simp
  · dsimp only [rows]; split; rw [Γ.const, Δ.const, blocks_smul]; simp
  · have g : ample H (a + t • (convex P).polar H) := ⟨δ + t, by linarith [m.1], Set.mem_of_eq_of_mem (congrArg Subtype.val (by unfold Summit.Model.Over.lower; module :
      Summit.Model.Over.lower (a + t • (convex P).polar H) (δ + t) = a - δ • (convex P).polar H)) cv⟩
    have c : IsConvex (θ • (convex P).polar H).1 := Divisors.smul_mem l.1.le H.2
    exact hall_rows (p g c) (q g c) g c pω.le
  · replace x := x.shows (Γ.good g); replace y := y.shows (Δ.good g)
    have fix (w) : blocks (Γ.R.act a a 1) (Δ.R.act a a 1) *ᵥ w = _ := (LinearEquiv.eq_symm_apply _).2 (cut_blocks ..)
    refine (rows_act g g 1).symm ▸ ⟨?_, fun w => (fix _).trans (congrArg _ ?_), bot_unique ?_⟩
    · rw [LinearEquiv.ker_comp, LinearMap.ker_prodMap]; exact (congrArg _ Submodule.prod_bot.symm).trans ((Rk.prod ..).trans (by rw [x.ker, y.ker, add_zero]))
    · exact (congrArg (fun z : _ × _ => (_ *ᵥ z.1, _ *ᵥ z.2)) (LinearEquiv.apply_symm_apply ..)).trans (Prod.ext (x.fix _) (y.fix _))
    rw [LinearMap.range_comp, LinearMap.range_prodMap]
    refine le_trans (Rk.mono_left ?_) ((Rk.map_le (cut ..).symm.1 ((Mx.img (Γ.R.act a a 1)).prod (Mx.img (Δ.R.act a a 1))) _).trans (by rw [Rk.prod, x.dense, y.dense, add_zero]; rfl))
    rintro _ ⟨w, rfl⟩; exact ⟨(_, _), ⟨⟨_, rfl⟩, _, rfl⟩, (fix w).symm⟩
  · simp only [rows_act g g', cut_blocks, LinearMap.comp_apply, LinearEquiv.coe_coe, LinearEquiv.apply_symm_apply]
    exact Prod.ext (x.comm (Γ.good g) (Γ.good g') m w.1) (y.comm (Δ.good g) (Δ.good g') m w.2)
  dsimp only [Rows.dim, rows]; split; exacts [(rk_blocks ..).le, by simpa using add_nonneg (Mx.rk_nonneg _) (Mx.rk_nonneg _)]

end FormsAsCovers.Summit.Robustness.Join.Short
