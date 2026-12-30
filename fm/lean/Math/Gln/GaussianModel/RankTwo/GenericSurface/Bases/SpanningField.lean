import Gln.GaussianModel.MaassForms.Variety.StableHull.Basic
import Gln.GaussianModel.RankTwo.GenericSurface.Bases.SubspaceCost
import Gln.GaussianModel.RankTwo.GenericSurface.Bases.WeightedSize
import Gln.GaussianModel.RankTwo.GenericSurface.Bases.YomdinInequality

noncomputable section
namespace RankTwoForms.Bases
open GaussianFoundations GaussianFoundations.Galois Lin.Sub Maass Real Filter Member

variable {Ω : Lin} [Tensor Ω] {k F : SubField Ω} {h : Fin 2 → Height k F} {C n : ℕ} {X Y : Sys Ω} {s s' : Multiset Member} {ε b ρ q t η : ℝ} {a : Fin 2 → ℝ}

def product (E : Member → Ω.Sub Unit) (s : Multiset Member) : Sys Ω := (s.map fun m => sys ⊤ (E m)).prod

structure Spanning (h : Fin 2 → Height k F) (C : ℕ) where
  rich : k.Rich
  member : Member → Ω.Sub Unit
  generate : k.adjoin member = F
  rk_member (m) : rk (member m) = 1 / 2
  exactly (i m) : (h i).Exactly (sys ⊤ (member m)) (m.scale i)
  even : ∀ ε > 0, ∀ᶠ n : ℕ in atTop, ∀ i m, (h i).Even (sys ⊤ (member m) ^ n) (n * m.scale i) (ε * (n * m.scale i)) ε
  hull_mul (s : Multiset Member) (u) : ∀ Λ ≥ 0, (product member (s.map (· * u))).hull k Λ = (product member s).hull k Λ
  entropy (s : Multiset Member) (D : Fin 2 → ℝ) (K : ℝ) : 2 ≤ K → s.card ≤ K → (∀ i, 1 ≤ D i ∧ log (D i) ≤ K) →
    (∀ m ∈ s, Lattices.size m.g ≤ K ∧ ∀ i, m.scale i ∈ Set.Icc 1 (D i)) → ∀ Λ ≥ 0, (product member s).hull k Λ ≤ Λ / K + D 0 * D 1 * K ^ C

def _root_.RankTwoForms.Presurface.spanning (S : Presurface Ω) : Spanning S.height S.entropy.choose where
  rich := S.rich
  member := S.member
  generate := S.generate
  rk_member _ := S.rk_member
  exactly i m := by simpa [Members.sys] using S.exactly_prod {m} i
  even _ := S.even_member
  hull_mul s u Λ _ := (congrArg (Sys.hull · _ Λ) S.act_prod).symm.trans S.hull_act
  entropy := S.entropy.choose_spec

namespace Spanning
variable (A : Spanning h C)

def prod : Multiset Member → Sys Ω := product A.member

structure Alg (X : Sys Ω) : Prop where
  «over» : X.Over k F
  formula : k.toClass.adjoin (allCopies A.member) X.kernel

theorem member_mem (m) : F (A.member m) := A.generate.le (k.adjoin_self _ m)

theorem formula_mem_and_bdl_emb {Y : Ω.Sub Unit} (f : k.toClass.adjoin (allCopies A.member) Y) (i) : F Y ∧ Bdl ((h i).emb Y) :=
  Class.adjoin_induction (p := fun Y => F Y ∧ Bdl ((h i).emb Y)) f (fun _ c => ⟨(h i).le c, ((h i).neutral c).1⟩)
    (fun g => by simp [A.member_mem, (h i).emb.map_perm, (Height.exactly_sys.1 (A.exactly i g.2)).2.2.1])
    (fun _ _ _ _ x y => ⟨F.inf x.1 y.1, by rw [PHom.map_inf _ x.1 y.1]; exact Class.inf _ x.2 y.2⟩)
    (fun _ _ _ x => ⟨F.map x.1, by rw [PHom.map_map _ _ x.1]; exact Class.map _ x.2⟩)
    fun _ _ _ x => ⟨F.comap x.1, by rw [PHom.map_comap _ _ x.1]; exact Class.comap _ x.2⟩

variable {A} in
theorem alg_sys {N Y : Ω.Sub Unit} : A.Alg (sys N Y) ↔ k N ∧ k.toClass.adjoin (allCopies A.member) Y ∧ 0 < exc N Y := by
  have p (g) : k.toClass.adjoin (allCopies A.member) ≤ (k.toClass.adjoin (allCopies A.member)).preimage (perm g).toHom := Class.adjoin_le.2
    ⟨fun _ _ _ c => Class.le_adjoin _ _ (k.perm_mem g c), fun a => by simpa [← perm_mul, -Class.adjoin_self] using k.toClass.adjoin_self (allCopies A.member) (g * a.1, a.2)⟩
  obtain ⟨g, -, e⟩ := Sys.exists_perm N Y
  exact ⟨fun ⟨o, f⟩ => ⟨(Sys.over_sys.1 o).1, by simpa [e] using p g⁻¹ f, (Sys.over_sys.1 o).2.2⟩,
    fun ⟨n, f, r⟩ => ⟨Sys.over_sys.2 ⟨n, (A.formula_mem_and_bdl_emb f 0).1, r⟩, e ▸ p g f⟩⟩

namespace Alg
variable {A}

@[simp] theorem one : A.Alg 1 := alg_sys.2 (by simp)

theorem mul (x : A.Alg X) (y : A.Alg Y) : A.Alg (X * Y) := by
  obtain ⟨N, B, N', B', S, -, n, a, n', a', rfl, rfl⟩ := Sys.exists_pair X Y
  rw [alg_sys] at x y
  rw [sys_mul n a n' a', alg_sys, excess_inf_sup_of_on_compl₂ n a n' a']
  exact ⟨k.inf x.1 y.1, Class.sup _ x.2.1 y.2.1, mul_pos x.2.2 y.2.2⟩

theorem prod {t : Finset (Sys Ω)} (x : ∀ X ∈ t, A.Alg X) : A.Alg (∏ X ∈ t, X) := Finset.prod_induction _ _ (fun _ _ => mul) one x

theorem rat (x : A.Alg X) : Rat h X := (rat_of_tilt x.1 fun i _ l => div_le_div_of_nonneg_right
  (tiltHt_le_ht l (A.formula_mem_and_bdl_emb (Class.inf _ (Class.le_adjoin _ _ x.1.1) x.2) i).2) X.rank_nonneg).1

theorem piece [Complete Ω] (x : A.Alg X) (L : Chain k F X q) (p : 0 < L.w n) : A.Alg (L.piece n) :=
  alg_sys.2 ⟨L.step_mem _, Class.sup _ x.2 (Class.le_adjoin _ _ (L.step_mem _)), (Sys.over_sys.1 (L.over_piece p)).2.2⟩

end Alg

@[simp] theorem prod_zero : A.prod 0 = 1 := rfl
theorem prod_cons {m} : A.prod (m ::ₘ s) = sys ⊤ (A.member m) * A.prod s := by simp [prod, product]
@[simp] theorem prod_add : A.prod (s + s') = A.prod s * A.prod s' := by simp [prod, product]
@[simp] theorem prod_nsmul : A.prod (n • s) = A.prod s ^ n := by simp [prod, product, Multiset.map_nsmul, Multiset.prod_nsmul]

@[simp] theorem alg (s) : A.Alg (A.prod s) := by
  induction s using Multiset.induction with
  | empty => simp
  | cons m s x => exact A.prod_cons ▸ .mul (alg_sys.2 ⟨k.top, by simpa [allCopies, -Class.adjoin_self] using k.toClass.adjoin_self (allCopies A.member) (1, m), by norm_num [exc, A.rk_member]⟩) x

theorem deg_prod (s) : ∀ i, deg h (A.prod s) i ≤ halfWeightedDegree s i := And.right <| rat_of_tilt (A.alg s).1 fun i _ l => by
  refine (Height.Exactly.tilt_le ?_ (A.alg s).1.pos l).trans (degree_le_weightedDegree s i)
  induction s using Multiset.induction with
  | empty => exact .one
  | cons m s x => simpa [prod_cons] using (A.exactly i m).mul x

theorem ent_mul (s : Multiset Member) (u) : ent k (A.prod (s.map (· * u))) = ent k (A.prod s) :=
  congrArg (· - 1) (Descent.Counting.area_congr (A.hull_mul s u))

theorem ent_prod {D K : ℝ} (k2 : 2 ≤ K) (c : s.card ≤ K) (d : 1 ≤ D) (l : log D ≤ K) (t : Tame K s) (m : ∀ m ∈ s, ∀ i, m.scale i ∈ Set.Icc 1 D) :
    ent k (A.prod s) ≤ 2 * log D + C * log K + 2 := by
  have k1 : 1 ≤ K := by linarith
  have e : (A.prod s).size / (A.prod s).rank = 2 ^ s.card := by
    clear c t m
    induction s using Multiset.induction with
    | empty => simp
    | cons m s e => rw [prod_cons, Sys.size_mul, Sys.rank_mul, mul_div_mul_comm, e]; norm_num [exc, A.rk_member, pow_succ']
  have := ent_le (ν := D * D * K ^ C) (τ := K * 2 ^ s.card) (c := K⁻¹) (A.alg s).1.1 (by bound) (by bound) (by positivity) (e.le.trans_eq (by field))
    fun Λ z => inv_mul_eq_div K Λ ▸ A.entropy s (fun _ => D) K k2 c (fun _ => ⟨d, l⟩) (fun u a => ⟨(t u a).1, m u a⟩) Λ z
  simp (disch := positivity) only [log_mul, log_pow] at this
  have b : K⁻¹ * (1 + (log K + s.card * log 2)) ≤ 2 := by
    rw [inv_mul_le_iff₀ (by positivity)]; linear_combination log_le_sub_one_of_pos (x := K) (by positivity) + (s.card : ℝ) * log_le_sub_one_of_pos two_pos + c
  linarith

theorem exists_box (p : ∀ i, 0 < a i) (t0 : 0 < t) (e : 0 < η) : ∃ v : Fin 2 → Multiset Member, Height.IsBox h (fun i => A.prod (v i)) a t η ∧
    (∀ i, halfWeightedDegree (v 0 + v 1) i = a i + t / 3) ∧ ∀ i, ∀ m ∈ v i, m.g = 1 ∧ m.skew = |log (a i / (t / 3))| := by
  obtain ⟨n, b, z⟩ := exists_axis (fun m => by simpa [prod, product] using (A.alg {m}).1) A.even p t0 e
  have q : 0 < t / 3 := by positivity
  have g (i) : ∀ m ∈ block i (a i) (t / 3) n, m.g = 1 ∧ m.skew = |log (a i / (t / 3))| := fun m e => by
    have := p i
    rw [Multiset.eq_of_mem_replicate e, skew_axis (by positivity) (by positivity), div_div_div_cancel_right₀ (by positivity)]; simp
  refine ⟨_, by simpa [block, prod, product], fun i => ?_, g⟩
  rw [halfWeightedDegree_add, halfWeightedDegree_eq_degree fun m e => (g 0 m e).1, halfWeightedDegree_eq_degree fun m e => (g 1 m e).1, degree_block (p 0) q z, degree_block (p 1) q z]
  fin_cases i <;> simp [add_comm]

theorem exists_pair {x D : ℝ} (x0 : 0 < x) (x1 : x ≤ 1 / 3) (p : 0 < D) :
    ∃ v, Fine h (A.prod v) (fun _ => D) (x ^ 2 * D) (x ^ 2)⁻¹ (x ^ 2) ∧ (∀ i, halfWeightedDegree v i ≤ (1 + x ^ 2 / 2) * D) ∧ Tame (36 / x) v := by
  obtain ⟨v, b, d, g⟩ := A.exists_box (a := fun _ => D) (t := (x ^ 2) ^ 3 / (9 * (x ^ 2)⁻¹) * (x ^ 2 * D)) (η := (x ^ 2) ^ 3 / (9 * (x ^ 2)⁻¹))
    (fun _ => p) (by positivity) (by positivity)
  have l : x ≤ 1 := by linarith
  have o := (one_le_inv₀ x0).2 l
  have t (i) : Tame (36 / x) (v i) := fun m e => by
    rw [(g i m e).1, (g i m e).2, show D / _ = 27 * x⁻¹ ^ 10 by field, abs_of_nonneg (log_nonneg (by bound)), log_mul (by simp) (by positivity), log_pow,
      Lattices.size_one, div_eq_mul_inv]
    constructor <;> linarith [log_le_sub_one_of_pos (inv_pos.2 x0), log_le_sub_one_of_pos (x := 27) (by simp)]
  refine ⟨v 0 + v 1, ⟨⟨_, b, by simp⟩, by positivity, by positivity, by nlinarith, fun _ => le_of_eq (by field)⟩, fun i => ?_, (t 0).add (t 1)⟩
  rw [d, show (x ^ 2) ^ 3 / (9 * (x ^ 2)⁻¹) = x ^ 8 / 9 by field]
  linear_combination x ^ 2 * D / 27 * pow_le_one₀ (n := 8) x0.le l + 25 / 54 * x ^ 2 * p.le

variable [Complete Ω]

theorem exists_alg (x : X.Over k F) (e : 0 < ε) : ∃ Y, A.Alg Y ∧ ∀ M : Sys Ω, M.Over k F → ∀ Λ ≥ 0, |(M * X).hull k Λ - (M * Y).hull k Λ| ≤ ε * Λ := by
  obtain ⟨N, B, rfl⟩ := X.exists_rep
  obtain ⟨n, b, p⟩ := Sys.over_sys.1 x
  obtain ⟨Y, f, d⟩ := Class.closure_iff.1 (SubField.adjoin_iff_span.1 (A.generate.ge b)) (min (exc N B) (ε * exc N B)) (by positivity)
  rw [lt_min_iff] at d
  refine ⟨sys N Y, alg_sys.2 ⟨n, f, by linarith [excess_triangle₄ N Y B, excess_le_dist₂ Y B, dist_comm B Y]⟩, fun M m Λ l => le_of_mul_le_mul_left ?_ p⟩
  grw [mul_comm M, mul_comm M, abs_sub_comm, Varieties.Stable.abs_hull_sub_le n m l, dist_inf_inf, dist_self, d.2]
  linarith

variable {A} in
theorem Alg.exists_prod (x : A.Alg X) : ∃ s, ∃ c ≥ 0, ∀ M : Sys Ω, M.Over k F → ent k (M * X) - ent k M ≤ c * (ent k (M * A.prod s) - ent k M) := by
  obtain ⟨s, c, z, H⟩ := exists_leaves A.rich x.1.1 x.2 x.1.pos
  refine ⟨s, c, z, fun M m => ?_⟩
  have := area_le [(c, (M * A.prod s).hull k), (1 - c, M.hull k), (-1, (M * X).hull k)] (fun u o => by
    have l := zero_le_one.trans o
    have := H M m.top u l _ (sub_nonneg.2 (Sys.hull_le_mul A.rich m.1 (A.alg s).1 l)) fun a e => by
      obtain ⟨s, rfl⟩ := Multiset.exists_cons_of_mem e
      grw [prod_cons, ← mul_assoc, ← Sys.hull_le_mul A.rich (Sys.source_mem_mul m.1 (by simp)) (A.alg s).1 l]
    simp at this ⊢; linarith) (by simp [profile m.1, profile (m.mul x.1).1, profile (m.mul (A.alg s).1).1])
  simp at this
  unfold ent mean; linarith

end Spanning
end RankTwoForms.Bases
