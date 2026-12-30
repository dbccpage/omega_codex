import Gln.GaussianModel.FormsAsCovers.MainTheorem.Fibres.Refinement.Subquotient.CurveLegIntersection

set_option backward.isDefEq.respectTransparency false

noncomputable section
namespace FormsAsCovers.Summit.Fibres.Finer.FibreRefinement.Subquotient
open GaussianFoundations.Laurent QuaternionForms RamanujanBound Ram Grand.Variety Filter Topology Products Products.Rough Prime.Yoneda Finset
open Grand.Limit (Divisors IsConvex)
open Free (act)
open Model.Over (Flat)

variable {P F : Type} [OpField F] [Divisors P] {d : ℕ} {X : Summit.Model P d} {Y : X.Over} {H : (convex P).Convex} {J : Site ↪ Site} {a b g h o Φ z z' : Deg H} {e ε : ℝ}
  {E : Y.Sheaf H} {L : Flat fun _ => E.M} [Consts Y.C F] {S : Exchange Y.C F} {T : NearSectionPair H S} {y : Y.flat.Fn} {k : ℕ} {near} {Q : Subquotient L J near} {Z ρ}

local notation "𝐭" => twists Φ z z'

theorem ex_row {K ι W : Type} [OpField K] [Fintype ι] {V : ι → Type} [∀ i, AddCommGroup (V i)] [∀ i, Module Kᵐᵒᵖ (V i)] [AddCommGroup W] [Module Kᵐᵒᵖ W]
    (f : ∀ i, V i →ₗ[Kᵐᵒᵖ] W) (N B) : ex ((Submodule.pi .univ N).map (.pi fun _ : Unit => ∑ i, f i ∘ₗ .proj i)) (.pi .univ fun _ => B) = ex (⨆ i, (N i).map (f i)) B := by
  classical
  rw [show Submodule.pi .univ (fun _ : Unit => B) = B.comap (.proj ()) by ext; simp [Unique.forall_iff], ← ex_map, ← Submodule.map_comp, ← Submodule.iSup_map_single, Submodule.map_iSup]
  refine congrArg (ex · _) (iSup_congr fun i => ?_)
  rw [← Submodule.map_comp]
  exact congrArg (Submodule.map · _) (LinearMap.ext fun v => (LinearMap.sum_apply ..).trans ((Fintype.sum_eq_single i fun j n => by simp [n]).trans (by simp)))

set_option maxHeartbeats 800000 in
theorem IsModule.joint_eq {R : Type} [Ring R] [BigLength R] {O φ} {V : GrMod _ (GenericFibreTheory.Rational.Spaces R)} (mod : Q.IsModule O φ V) {x : Fin 2 → O.B'} (p : b ∈ Q.good)
    (q : ∀ i, b - ![g, h] i ∈ Q.good) (m : ∀ i, x i ∈ O.deg (![g, h] i) ∧ ![y, 1] i ∈ near (![g, h] i) ∧ φ (x i) = fun _ => ![y, 1] i) :
    RamanujanBound.len (V.obj b) - mrank (b - ![g, h] ·) (fun _ : Unit => b) (fun i _ => x i) V = Q.joint g y h b := by
  let U := ⨆ i, (Q.gen (b - ![g, h] i)).map (act L _ b (![y, 1] i))
  have le : U ≤ Q.gen b := iSup_le fun i => Submodule.map_le_iff_le_comap.2 ((Q.preserves (m i).2.1).1.2 (sub_sub_cancel ..))
  have eq : Q.rank (b - ![g, h] ·) (fun _ : Unit => b) (fun i _ => ![y, 1] i) = ex U (Q.tors b) := by
    exact (ex_row ..).trans (congrArg₂ _ (iSup_congr fun i => congrArg _ (Q.gen_eq (q i)).symm) (Q.tors_eq (Q.round p)).symm)
  rw [mod.len_eq p, mod.rank q (fun _ => p) (s := fun i _ => ![y, 1] i) fun i _ => by rw [sub_sub_cancel]; exact m i, eq, ← Q.gen_eq p, ← Q.tors_eq (Q.round p), joint,
    show modulo Q.gen (modulo Q.gen Q.tors h 1) g y b = U ⊔ Q.tors b from (sup_assoc ..).symm.trans (congrArg (· ⊔ _) (le_antisymm
      (sup_le (le_iSup_of_le 0 le_rfl) (le_iSup_of_le 1 le_rfl)) (iSup_le (Fin.forall_fin_two.2 ⟨le_sup_left, le_sup_right⟩)))),
    ex_eq', ex_eq' U, ex_eq' _ (U ⊔ _), ← sup_assoc, sup_eq_left.2 le]; ring

namespace IsTrue
variable (t : Q.IsTrue a o T Z ρ) (slant : Slant X Φ.1 z.1 z'.1 e) (legs : AreLegs z z' T)
include t slant legs

theorem exists_area (inside : IsInside (b - a)) : ∀ N ∈ [Q.tors, Q.gen], ∃ r, IsArea (colength Φ z z' N (b + o)) e r := by
  obtain ⟨tors, rank⟩ := t.base slant legs
  have c := Q.round (t.good inside)
  obtain ⟨⟨_, x⟩, _, y⟩ := And.intro (tors.full slant c) (rank inside)
  obtain ⟨x, y⟩ := tors.areas slant c x y fun u p => have up := Q.up (t.good inside) (slant.isConvex p); (Q.tors_eq (Q.round up)).trans_le ((t.le _).trans (Q.gen_eq up).ge)
  exact List.forall_mem_cons.2 ⟨⟨_, x⟩, List.forall_mem_singleton.2 ⟨_, y⟩⟩

theorem eventually_steps (inside : IsInside (b - a)) (cross : Crosses J near g y (𝐭 (0, 0, 1)) (𝐭 0) k) (R : ℕ) (pos : 0 < ε) :
    ∀ᶠ s : ℝ in atTop, ∀ w ∈ Set.Icc 0 (R * s), ∀ n : ℕ, ∀ᶠ p : ℝ in atTop, ∑ i ∈ range n, Q.joint g y (𝐭 (0, 0, 1)) (b + o + 𝐭 (w, p, s + i)) ≤ ε * p := by
  have good := t.good inside
  obtain ⟨⟨r, area⟩, η, η0, lt⟩ := And.intro (t.exists_area slant legs inside Q.gen (by simp)) (exists_pos_mul_lt pos (2 * k * k))
  nth_rw 2 [← map_add_atTop_eq (2 * k : ℝ)]
  rw [eventually_map]
  filter_upwards [eventually_forall_ge_atTop.2 ((area.hasSlope (t.bends slant legs good (by simp) (by simp))).many (2 * R) η0), eventually_ge_atTop (2 * k : ℝ)] with s slope large w m n
  replace slope (j : ℕ) := slope (s + j) (by simp) w ⟨m.1, m.2.trans (by push_cast; nlinarith [R.cast_nonneg (α := ℝ), j.cast_nonneg (α := ℝ)])⟩ k
  filter_upwards [(range k).eventually_all.2 fun j _ => (slope j).and (slope (n + j)), eventually_ge_atTop 0] with p near p0
  have sum := t.joint_sum (u := (w, p, s)) (v := (0, 0, 1)) slant legs good (by simp) le_rfl rfl cross ⟨m.1, p0, large.trans' (by positivity : (0 : ℝ) ≤ _)⟩ n
  simp only [add_zero, sub_self, sum_const_zero, Prod.smul_mk, Prod.mk_add_mk, nsmul_zero, nsmul_one] at sum
  refine le_of_eq_of_le (sum_congr rfl fun _ _ => by congr 5; ring) (sum.trans ((sum_le_card_nsmul _ _ (2 * (k * (η * p))) fun j i => ?_).trans ?_))
  · linarith [le_of_abs_le (near j i).1, neg_le_of_abs_le (near j i).2]
  grw [← lt]; exact le_of_eq (by simp; ring)

theorem eventually_fast {θ : ℝ} (θ0 : 0 < θ) (good : b ∈ Q.good) (cross : Crosses J near (𝐭 (0, θ, 0)) y (𝐭 (0, 1, 0)) (𝐭 0) k) (pos : 0 < ε) :
    ∀ᶠ m : ℕ in atTop, ∀ n : ℕ, ∀ δ ≥ 0, Q.joint (m • 𝐭 (0, θ, 0)) (y ^ m) (n • 𝐭 (0, 1, 0)) (b + 𝐭 (0, δ, 0) + n • 𝐭 (0, 1, 0) + m • 𝐭 (0, θ, 0)) ≤ ε * m := by
  let f := colength Φ z z' Q.gen b
  let step (p : ℝ) := Q.joint (𝐭 (0, θ, 0)) y (𝐭 (0, 1, 0)) (b + 𝐭 (0, p, 0))
  have one := nonneg (v := (0, 1, 0)) slant (by simp [Prod.le_def]) rfl
  obtain ⟨⟨γ, lim⟩, η, η0, lt⟩ := And.intro ((t.bends (N := Q.gen) slant legs good (by simp) (by simp)).exists_tendsto (t.rises slant legs good (by simp)))
    (exists_pos_mul_lt pos (4 * k))
  replace lim : Tendsto (fun p => f (0, p + k, 0) - f (0, p, 0)) atTop _ := (tendsto_finsetSum (range k) fun j _ => lim.comp (tendsto_atTop_add_const_right _ (j : ℝ) tendsto_id)).congr
    fun p => by simpa [add_assoc] using sum_range_sub (fun j => f (0, p + j, 0)) k
  obtain ⟨P, far⟩ : ∃ P : ℕ, ∀ p ≥ (P : ℝ), ∀ n, ∑ j ∈ range n, step (p + j + k + k) ≤ ε / 2 := by
    refine (tendsto_natCast_atTop_atTop.eventually (eventually_forall_ge_atTop.2 ?_)).exists
    filter_upwards [eventually_forall_ge_atTop.2 (lim.eventually (eventually_abs_sub_lt _ η0)), eventually_ge_atTop 0] with p near p0 n
    have sum := t.joint_sum (u := (0, p, 0)) (v := (0, 1, 0)) slant legs good (by simp) le_rfl rfl cross ⟨le_rfl, p0, le_rfl⟩ n
    simp only [Prod.smul_mk, Prod.mk_add_mk, nsmul_zero, add_zero, nsmul_one, sub_self, sum_const_zero] at sum
    refine sum.trans ((sum_le_card_nsmul _ _ (2 * η) fun j _ => ?_).trans (by simp; linarith))
    linarith [lt_of_abs_lt (near (p + j) (by simp)), neg_lt_of_abs_lt (near (p + (n + j : ℕ)) (le_add_of_nonneg_right (by positivity)))]
  have each (p : ℝ) (n : ℕ) : Q.joint (𝐭 (0, θ, 0)) y (n • 𝐭 (0, 1, 0)) (b + 𝐭 (0, p, 0) + n • 𝐭 (0, 1, 0)) ≤ ∑ j ∈ range ⌈P + 2 * k - p⌉₊, step (p + j + 1) + ε / 2 := by
    refine (Q.joint_nsmul cross.1 one _ n).trans (le_of_eq_of_le (sum_congr rfl fun _ _ => congrArg _ (by ext; simp [twists]; ring))
      ((sum_le_sum_of_subset_of_nonneg (f := fun j : ℕ => step (p + j + 1)) (range_mono (n.le_add_left ⌈P + 2 * k - p⌉₊)) fun _ _ _ => ex_nonneg ..).trans ?_))
    rw [sum_range_add]
    exact add_le_add le_rfl (le_of_eq_of_le (sum_congr rfl fun _ _ => congrArg step (by push_cast; ring))
      (far (p + ⌈P + 2 * k - p⌉₊ + 1 - 2 * k) (by linarith [Nat.le_ceil (P + 2 * k - p)]) n))
  let C := colength Φ z z' Q.tors b (0, P + 2 * k + 1, 0)
  have rest : Tendsto (fun i : ℕ => ⌈P + 2 * k - (i + 1) * θ⌉₊ • C) atTop (𝓝 0) := tendsto_const_nhds.congr' <|
    ((tendsto_natCast_atTop_atTop.atTop_mul_const θ0).eventually_ge_atTop (P + 2 * k : ℝ)).mono fun i l => by dsimp only; rw [Nat.ceil_eq_zero.2 (by linarith), zero_smul]
  filter_upwards [(rest.add_const (ε / 2)).cesaro.eventually_le_const (u := ε) (by linarith), eventually_gt_atTop 0] with m l m0 n δ δ0
  refine (Q.joint_pow cross.1 (nsmul_nonneg one n) _ m).trans ((sum_le_sum fun i _ => ?_).trans ((inv_mul_le_iff₀' (Nat.cast_pos.2 m0)).1 l))
  refine le_of_eq_of_le (congrArg _ (by ext; simp [twists]; ring)) ((each ((i + 1) * θ + δ) n).trans (add_le_add ((sum_le_card_nsmul _ _ C fun j m => ?_).trans ?_) le_rfl))
  · exact (ex_mono le_top (le_sup_right.trans le_sup_right)).trans (t.rises (N := Q.tors) slant legs good (by simp) (u := (0, _, 0)) ⟨le_rfl, by dsimp; positivity, le_rfl⟩
      ⟨le_rfl, by dsimp only; linarith [Nat.lt_ceil.1 (mem_range.1 m)], le_rfl⟩ rfl)
  exact nsmul_le_nsmul_left (ex_nonneg ..) ((card_range _).trans_le (Nat.ceil_mono (by linarith)))

end IsTrue
end FormsAsCovers.Summit.Fibres.Finer.FibreRefinement.Subquotient
