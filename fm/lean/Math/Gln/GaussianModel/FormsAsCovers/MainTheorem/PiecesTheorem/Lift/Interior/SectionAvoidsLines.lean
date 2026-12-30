import Gln.GaussianModel.FormsAsCovers.MainTheorem.PiecesTheorem.Lift.Interior.Main

noncomputable section

set_option backward.isDefEq.respectTransparency false

namespace FormsAsCovers.Summit.Prime.Interior
open CategoryTheory GaussianFoundations.Laurent QuaternionForms Filter Finset Model Model.Over
open Grand.Limit (Divisors)
open Products (GradedSubmodules Shifted)
open Products.Rough (ex dm HasLengths ex_eq dim_map_eq_sub_dim_inf_ker dim_submodule_mono convex_of convex_add convex_smul convex_nsmul)
open Transport (IsAmple)

variable {P ι : Type} [Divisors P] {d : ℕ} {X : Summit.Model P d} {Y : X.Over} {H : (convex P).Convex} {M : Y.Mod H} {a b c e o : Deg H} {s t : Y.Ring}

local notation "𝐡" => Tests.Space.polar H
local notation "Cvx" => Grand.Limit.IsConvex

open Grand Grand.Variety Topology Yoneda

theorem exists_members [HasLengths M] (liftingCondition : IsFed M) (h : Ends.IsPencil Y e) : ∃ x : ℕ → Subring.center Y.Ring, (∀ i, (x i).1 ∈ Y.all.sec e) ∧
    ∀ (n : ℕ) (a : Deg H), Cvx (a - n • e).1 → ∑ i ∈ range n, (dim M (a + e) - reach M a (a + e) (x i)) ≤ dim M (a + e) := by
  obtain ⟨cv, z, δ, div⟩ := h
  have mem (i : ℕ) : (z 0 + i • z 1).1 ∈ Y.all.sec e := add_mem (div.mem 0) (nsmul_mem (div.mem 1) i)
  refine ⟨_, mem, fun n a c => ?_⟩
  let u (i : ℕ) := Shifted.central M e (Y.all.cen e (z 0 + i • z 1))
  have val i a b v : (u i).app a b v = M.act a b (Y.all.of e (z 0)) v + i • M.act a b (Y.all.of e (z 1)) v := by
    induction i with
    | zero => simp [u]; rfl
    | succ i ih =>
      rw [succ_nsmul, ← add_assoc, ← ih]
      exact congr(M.act a b $((congrArg (Y.all.of e ·.1) (by rw [succ_nsmul, add_assoc] : z 0 + (i + 1) • z 1 = z 0 + i • z 1 + z 1)).trans
        (Y.all.of_add (mem i) (div.mem 1))) v).trans (by rw [map_add]; rfl)
  have span {i j : ℕ} (ne : i ≠ j) {b : Deg H} (c : Cvx (b - e - e).1) : ((u i).app (b - e) b).range ⊔ ((u j).app (b - e) b).range = ⊤ := by
    refine top_unique ((liftingCondition div c cv (sub_add_cancel b e)).ge.trans (iSup_le fun l => ?_))
    rintro _ ⟨v, rfl⟩
    have p := Submodule.mem_sup_left (T := ((u j).app (b - e) b).range) (((u i).app (b - e) b).mem_range_self v)
    have q := sub_mem p (Submodule.mem_sup_right ⟨v, rfl⟩)
    rw [val, val, add_sub_add_left_eq_sub, ← Nat.cast_smul_eq_nsmul Y.Cᵐᵒᵖ, ← Nat.cast_smul_eq_nsmul Y.Cᵐᵒᵖ j, ← sub_smul,
      Submodule.smul_mem_iff_of_isUnit _ (by simpa using (sub_ne_zero.2 (Nat.cast_injective (R := ℚ).ne ne)).isUnit.map (algebraMap ℚ Y.Cᵐᵒᵖ))] at q
    rw [val, Submodule.add_mem_iff_left _ (nsmul_mem q i)] at p
    fin_cases l; exacts [p, q]
  let N : ℕ → GradedSubmodules M := Nat.rec ⊤ (u · |>.map)
  have comm i j (U : GradedSubmodules M) b : ((u i).map ((u j).map U)).1 b ≤ ((u j).map ⊤).1 b := by
    rintro _ ⟨_, ⟨v, -, rfl⟩, rfl⟩; exact ⟨_, trivial, (u j).comm (sub_add_cancel ..) (sub_add_cancel ..) _ v⟩
  have coprime i (k : ℕ) : k ≤ i → ∀ b : Deg H, Cvx (b - e - k • e).1 → ((u i).map ⊤).1 b ⊔ (N k).1 b = ⊤ := by
    induction k with
    | zero => exact fun _ _ _ => sup_top_eq _
    | succ k ih =>
      refine fun l b c => top_unique ((span (Nat.ne_of_gt l) (convex_add c (convex_nsmul cv k))).ge.trans (sup_le (le_sup_of_le_left (Submodule.map_top _).ge) ?_))
      rw [← Submodule.map_top, ← ih (by omega) (b - e) (convex_of c), Submodule.map_sup]; exact sup_le_sup_right (comm k i ⊤ b) _
  suffices ∑ i ∈ range n, (dim M (a + e) - dm (((u i).map ⊤).1 (a + e))) + dm ((N n).1 (a + e)) ≤ dim M (a + e) by
    simp only [fun i => ((u i).map_apply (a := a) rfl ⊤).trans (Submodule.map_top _)] at this
    simpa only [Model.reach, add_sub_cancel_left] using! le_of_add_le_of_nonneg_left this ENNReal.toReal_nonneg
  induction n with
  | zero => exact (zero_add _).le
  | succ n ih =>
    replace c : Cvx (a - n • e).1 := convex_add c cv
    have le : dm ((N (n + 1)).1 (a + e)) ≤ dm (((u n).map ⊤).1 (a + e) ⊓ (N n).1 (a + e)) := dim_submodule_mono (by rintro _ ⟨v, m, rfl⟩; exact ⟨⟨v, trivial, rfl⟩, GradedSubmodules.act_mem _ m ..⟩)
    have := (ex_eq (((u n).map ⊤).1 (a + e)) ((N n).1 (a + e))).symm.trans (Products.Rough.ex_eq' ..)
    rw [coprime n n le_rfl _ (convex_of c)] at this; change _ = dim M (a + e) - _ at this
    rw [sum_range_succ]; linarith [ih c]

theorem Odd.reach_rest [HasLengths M] (S : Odd M) {ρ σ s : Sect Y H} (y : Subring.center Y.Ring) (eq : s.s = y * σ.s) (h : b + s.e = a) :
    reach (GradedSubmodules.quot (S.rest ρ σ)) a (a + σ.e) σ.s ≤ dim M a - reach M b a s.s := by
  rw [← S.rank (s.mem_of h.le), Model.reach, ← LinearMap.range_comp_of_range_eq_top _ ((S.rest ρ σ).1 a).range_mkQ]
  refine (Products.Rough.dim_range_eq_sub_dim_ker _).trans_le (sub_le_sub_left (dim_submodule_mono ?_) _)
  rintro _ ⟨v, rfl⟩
  exact (Submodule.Quotient.mk_eq_zero _).2 (Submodule.mem_sup_left (((S.shift σ).map_apply rfl ⊤).ge
    ⟨_, trivial, eq ▸ (S.cross y (eq ▸ s.mem_of h.le) (σ.mem_of le_rfl) (eq ▸ s.mem_of h.le) (σ.mem_of le_rfl) v).symm⟩))

variable {B : Ground} {A : B.Tame tripleUltrafilter} {F : Type} [OpField F] [Consts Y.C F] [Serves Y.C F] {E : Yoneda.Exchange Y.C F} {T : NearSectionPair H E} {Z : Sites T A} {U : GradedSubmodules M} (q : Face o U Z)

def miss (R : Inner Y H A) (a b : Deg H) (s : Y.Ring) : ℝ := rank R b b - Mx.rk (R.act a b fun _ => s)

theorem Face.tendsto_miss (p : Cvx a.1) (c : Cvx b.1) (m : s ∈ Y.all.sec ↑(b - a)) :
    Tendsto (fun i : ℕ => (dim q.Q (b + o + T.deg (i, i)) - reach q.Q (a + o + T.deg (i, i)) (b + o + T.deg (i, i)) s) / i ^ 2) atTop (𝓝 (miss q.inner a b s)) := by
  obtain ⟨_, _, _, ⟨W⟩⟩ := q.standard
  have key {a : Deg H} {s} (p : Cvx a.1) (m : s ∈ Y.all.sec ↑(b - a)) :
      Tendsto (fun i : ℕ => reach q.Q (a + o + T.deg (i, i)) (b + o + T.deg (i, i)) s / i ^ 2) atTop (𝓝 (Mx.rk (q.inner.act a b fun _ => s))) := by
    convert Sites.tendsto_blockRank (α := Unit) (β := Unit) W q.clears q.big q.taut q.R (s := fun _ _ => s) (fun _ => p) (fun _ => c) fun _ _ => ⟨p, c, fun _ => m⟩ using 2
    · rw [blockRank_unit, Model.reach, add_sub_add_right_eq_sub, add_sub_add_right_eq_sub]
    exact (Mx.rk_submatrix (q.inner.act a b fun _ => s) (Equiv.uniqueSigma fun _ : Unit => _) (Equiv.uniqueSigma fun _ : Unit => _)).symm
  simpa only [reach_one, sub_div] using! (key c (Y.all.one_mem_sub b)).sub (key p m)

theorem Face.miss_nonneg (p : Cvx a.1) (c : Cvx b.1) (m : s ∈ Y.all.sec ↑(b - a)) : 0 ≤ miss q.inner a b s :=
  ge_of_tendsto' (q.tendsto_miss p c m) fun _ => div_nonneg (sub_nonneg.2 (reach_le_right (q.taut.isOver _).finite)) (sq_nonneg _)

theorem Face.miss_mul (x : Cvx a.1) (y : Cvx b.1) (z : Cvx c.1) (m : s ∈ Y.all.sec ↑(b - a)) (n : t ∈ Y.all.sec ↑(c - b)) :
    miss q.inner a c (t * s) ≤ miss q.inner b c t + miss q.inner a b s :=
  le_of_tendsto_of_tendsto' (q.tendsto_miss x z (Y.all.mul_mem_sub m n)) ((q.tendsto_miss y z n).add (q.tendsto_miss x y m)) fun i => by
    have := q.taut.space
    simp only [← add_div, ← coker_eq (q.taut.isOver _).finite]; gcongr
    refine ENNReal.toReal_le_add ((Rk.triangle _ (mul q.Q (b + o + T.deg (i, i)) _ t).hom.range _).trans (add_le_add le_rfl
      (le_trans (Rk.mono (Submodule.map_top _).ge ?_) (Rk.map_le ..)))) (Rk_finite _ _) (Rk_finite _ _)
    rintro _ ⟨_, ⟨v, rfl⟩, rfl⟩; exact ⟨v, (mul_mul (by simpa using m) (by simpa using n) v).symm⟩

end FormsAsCovers.Summit.Prime.Interior
