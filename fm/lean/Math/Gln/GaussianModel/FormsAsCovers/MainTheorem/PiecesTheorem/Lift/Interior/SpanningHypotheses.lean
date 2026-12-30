import Gln.GaussianModel.FormsAsCovers.MainTheorem.PiecesTheorem.Lift.Interior.RowComparison
import Gln.GaussianModel.FormsAsCovers.MainTheorem.PiecesTheorem.Terms.Existence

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
open Split (row whole)

variable {B : Ground} {A : B.Tame tripleUltrafilter} {F : Type} [OpField F] [Consts Y.C F] [Serves Y.C F] {E : Yoneda.Exchange Y.C F} {T : NearSectionPair H E} {Z : Sites T A} {U : GradedSubmodules M} (q : Face o U Z) {δ : ℝ}

namespace Face

theorem tendsto_dim (c : Cvx a.1) : Tendsto (fun i : ℕ => dim q.Q (a + o + T.deg (i, i)) / i ^ 2) atTop (𝓝 (rank q.inner a a)) :=
  ((q.R a c).generates.tendsto_dim (q.R a c).1.1).mono_right (congrArg nhds (Sites.rk_one q.R c)).ge

theorem interiorKoszulLength_top [HasLengths M] {k} (z : Fin k → _) : Products.Rough.submoduleKoszulLength z e (⊤ : GradedSubmodules q.Q) a = Products.Rough.submoduleKoszulLength z e (whole U) a := by
  rw [q.interiorKoszulLength_eq_sum_sub_blockRank z fun _ => rfl, Products.Rough.submoduleKoszulLength, Products.Rough.homol, Split.dim_chains, Split.chains_top, Submodule.map_top]
  simp only [← bar_self, ← q.reach_eq, reach_one]; rfl

theorem stack_le [HasLengths M] [Fintype ι] (x : ι → Y.all.Alg H) : dim M a - blockRank M (fun _ : Unit => a) (fun _ => b) (fun j _ => x j) ≤ dm (⨅ j, (M.act a b (x j)).hom.ker) := by
  let f := LinearEquiv.funUnique Unit Y.Cᵐᵒᵖ (M.obj a)
  change dm ⊤ - dm (LinearMap.range _) ≤ _
  rw [Products.Rough.dim_range_eq_sub_dim_ker, ← Products.Rough.length_map_of_injective (f := f.1) f.injective ⊤, Submodule.map_top, f.range, sub_sub_cancel,
    ← Products.Rough.length_map_of_injective (f := f.1) f.injective]
  exact dim_submodule_mono (le_iInf fun j => Submodule.map_le_iff_le_comap.2 fun v m => by simpa [Model.block, f] using congrFun m j)

theorem tight [NeZero d] [HasLengths M] (am : IsAmple (Y.all.rich H) e) (cv : Cvx a.1) (pos : 0 < δ) {t : ℕ} (h : ∀ n < (d + 1) * t, IsRound q.inner e (a + n • e) δ) (eq : a + t • e = b) :
    ∃ x : Fin (d + 1) → Y.all.Alg H, (∀ j, x j ∈ Y.all.deg H (b - a)) ∧
      rank q.inner a a - Mx.rk (.of fun l : _ × _ => q.inner.act a b (fun _ => Y.all.value (x l.1)) l.2) ≤ (d + 2) ^ ((d + 1) * t) * (2 * δ) := by
  obtain ⟨⟨_, _, _, ⟨W⟩⟩, x, div⟩ := And.intro q.standard (Products.Lat.exists_divides (Y := Y) (convex_nsmul am.cv t))
  obtain ⟨𝔸⟩ := Term.nonempty_scalars (Y := Y) am
  have := 𝔸.same
  replace h n l := h n l 𝔸.𝔸 𝔸.deg; rw [𝔸.cen] at h
  have mem j : (x j).1 ∈ Y.all.sec ↑(b - a) := by simpa [← eq] using div.mem j
  have c : Cvx b.1 := eq ▸ cv.add (convex_nsmul am.cv t)
  refine ⟨fun j => Y.all.of (b - a) (x j), fun _ => FormsAsCovers.Tests.Filtration.of_mem .., ?_⟩
  simp only [Y.all.value_of (mem _)]
  rw [← Mx.rk_submatrix _ (Equiv.sigmaEquivProd ..) (Equiv.uniqueSigma fun _ : Unit => _)]
  refine le_of_tendsto ((q.tendsto_dim cv).sub (Sites.tendsto_blockRank (α := Unit) (s := fun j _ => x j) W q.clears q.big q.taut q.R (fun _ => cv) (fun _ => c) fun j _ => ⟨cv, c, fun _ => mem j⟩)) ?_
  filter_upwards [eventually_gt_atTop 0, (Set.finite_Iio _).eventually_all.2 fun n l => (q.tendsto_interiorKoszulLength_div_sq (a := a + n • e) (z := (Y.all.cen e <| 𝔸.x ·))
    (fun _ => FormsAsCovers.Tests.Filtration.of_mem ..) (cv.add (convex_nsmul am.cv n)) am.cv).eventually_le_const ((h n l).trans_lt (lt_two_mul_self pos))] with i _ small
  rw [← sub_div, div_le_iff₀ (by positivity), show b + o + T.deg (i, i) = a + o + T.deg (i, i) + t • e by rw [← eq]; abel]
  rw [show b - a = a + o + T.deg (i, i) + t • e - (a + o + T.deg (i, i)) by rw [← eq]; abel]
  refine (stack_le _).trans ((iInf_ker_mul_le_pow_mul (M := q.Q) (a := a + o + T.deg (i, i)) (δ := 2 * δ * i ^ 2) 𝔸.mem (by positivity) div fun n l => ?_).trans_eq (by push_cast; ring_nf))
  rw [q.interiorKoszulLength_top, show a + o + T.deg (i, i) + n • e = a + n • e + o + T.deg (i, i) by abel]; exact (div_le_iff₀ (by positivity)).1 (small n l)

theorem spanned [HasLengths M] {W : Y.Mod H} (reg : IsRegular W) (g : W ⟶ q.Q) (onto : ∀ a, Function.Surjective (g.app a)) {x : Fin (d + 1) → _} {v : Deg H}
    (div : Products.Lat.Divides Y x e (d • e.1)) (cv : Cvx e.1) (p : Cvx a.1) (up : 0 ≤ v ∧ Cvx (a + v).1) (far : Cvx (a + v + o - d • e).1) (eq : a + e = b)
    (small : ∀ c ∈ [a, b], rank q.inner c c + rank q.inner (c + v) (c + v) - 2 * rank q.inner c (c + v) ≤ δ) :
    rank q.inner b b - Mx.rk (.of fun r (l : _ × _) => q.inner.act a b (fun _ => x l.1) r l.2) ≤ (d + 2) * δ := by
  obtain ⟨_, _, _, ⟨S⟩⟩ := q.standard
  have c : Cvx b.1 := eq ▸ p.add cv
  have step : b - a = e := sub_eq_of_eq_add' eq.symm
  have lim {c : Deg H} (x : Cvx c.1) (y : Cvx (c + v).1) := ((q.tendsto_row x).add (q.tendsto_row y)).sub ((q.tendsto_bar x y (le_add_of_nonneg_right up.1)).const_mul 2)
  rw [← Mx.rk_submatrix _ (Equiv.uniqueSigma fun _ : Unit => _) (Equiv.sigmaEquivProd ..)]
  refine (le_of_tendsto_of_tendsto' ((q.tendsto_dim c).sub (Sites.tendsto_blockRank (β := Unit) (s := fun _ j => x j) S q.clears q.big q.taut q.R (fun _ => p) (fun _ => c)
    fun _ j => ⟨p, c, fun _ => step ▸ div.mem j⟩)) (((lim p up.2).const_mul (d + 1 : ℝ)).add (lim c (convex_add up.2 cv (by rw [← eq]; abel)))) fun i => ?_).trans
    (by linear_combination (d + 1) * small a (by simp) + small b (by simp))
  simp only [← add_div, ← sub_div, ← mul_div_assoc]; refine div_le_div_of_nonneg_right ?_ (sq_nonneg _)
  replace far : Cvx (a + o + T.deg (i, i) + v - d • e).1 := convex_add far (T.isConvex (v := (i, i)) ⟨i.cast_nonneg, i.cast_nonneg⟩)
  replace eq : a + o + T.deg (i, i) + e = b + o + T.deg (i, i) := by rw [← eq]; abel
  simp only [step, add_right_comm _ v, ← bar_self, ← q.reach_eq, reach_one]
  generalize a + o + T.deg (i, i) = a, b + o + T.deg (i, i) = b at far eq
  have fin : HasLengths q.Q := (⟨q.taut.isOver · |>.finite⟩)
  let N := ⨆ j, (q.Q.act a b (Y.all.of e (x j))).hom.range
  have one : dm N ≤ blockRank q.Q (fun _ => a) (fun _ : Unit => b) fun _ j => Y.all.of e (x j) := by
    refine le_trans (dim_submodule_mono (iSup_le fun j => ?_)) ((dim_map_eq_sub_dim_inf_ker (.proj (φ := fun _ : Unit => q.Q.obj b) ()) _).trans_le (sub_le_self _ ENNReal.toReal_nonneg))
    rintro _ ⟨w, rfl⟩; refine ⟨_, ⟨Pi.single j w, rfl⟩, ?_⟩
    rw [LinearMap.proj_apply, Model.block, LinearMap.pi_apply, LinearMap.sum_apply, Fintype.sum_eq_single j fun _ n => by simp [n], LinearMap.comp_apply, LinearMap.proj_apply, Pi.single_eq_same]
  have all : ⊤ ≤ ⨆ j, Submodule.map (q.Q.act (a + v) (b + v) (Y.all.of e (x j))).hom ⊤ := by
    refine (LinearMap.range_eq_top.2 (onto _)).ge.trans ?_
    rw [← Submodule.map_top, ← Products.Lat.Divides.spans (δ := d • e) (b := b + v) div reg far cv (by rw [← eq]; abel), Submodule.map_iSup]
    exact iSup_mono fun j => by rintro _ ⟨_, ⟨w, rfl⟩, rfl⟩; exact ⟨g.app _ w, trivial, congr($((g.comm _ _ _).symm) w)⟩
  have ne := Rk_row_ne_top (fin (a + v)).1 ⊤ (mul q.Q a (a + v) 1).hom.range
  have two : ex ⊤ (N.map (mul q.Q b (b + v) 1).hom) ≤ (d + 1) * ex ⊤ (mul q.Q a (a + v) 1).hom.range := by
    refine (ENNReal.toReal_mono (ENNReal.sum_ne_top.2 fun (_ : Fin (d + 1)) (_ : _ ∈ univ) => ne) <| (Rk.mono_left all).trans <| (Rk.iSup_le_sum ..).trans <|
      sum_le_sum fun j _ => (Rk.anti_right ?_).trans (Rk.map_le ..)).trans_eq (by rw [ENNReal.toReal_sum fun _ _ => ne, Fin.sum_const, nsmul_eq_mul, Nat.cast_succ]; rfl)
    rintro _ ⟨_, ⟨w, rfl⟩, rfl⟩; refine ⟨_, Submodule.mem_iSup_of_mem j ⟨w, rfl⟩, ?_⟩
    simpa only [mul, add_sub_cancel_left] using! ((Shifted.central q.Q e (Y.all.cen e (x j))).comm eq (show a + v + e = b + v by rw [← eq]; abel) (Y.all.of v 1) w).symm
  rw [ex_eq, ex_eq ⊤, top_inf_eq, top_inf_eq] at two; change dim q.Q _ - _ ≤ _ * (dim q.Q _ - reach q.Q a (a + v) 1) at two
  linear_combination one + two + (dim_map_eq_sub_dim_inf_ker (mul q.Q b (b + v) 1).hom N).trans_le (sub_le_self _ ENNReal.toReal_nonneg) +
    (d + 1) * reach_le_left (b := a + v) (s := 1) (fin a).1 + 2 * reach_le_right (a := b) (s := 1) (fin (b + v)).1

end Face
end FormsAsCovers.Summit.Prime.Interior
