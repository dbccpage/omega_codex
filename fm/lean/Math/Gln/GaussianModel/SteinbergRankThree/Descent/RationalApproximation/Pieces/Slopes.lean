import Gln.GaussianModel.SteinbergRankThree.Descent.Walls.Slopes.Main
import Gln.GaussianModel.SteinbergRankThree.Descent.Walls.Product.Main
import Gln.GaussianModel.RankTwo.TameSystems.Limit.UniformlyTameTerms

noncomputable section
namespace SteinbergRankThree.Descent.Pieces
open GaussianFoundations GaussianFoundations.Galois Maass Maass.Varieties RankTwoForms Filter Topology

variable {k : Lin} [Tensor k] [Complete k] {S : Surf k} {N A B : (Fun k).Sub Unit} {X Y : Sys (Fun k)} {μ ν Λ a σ ε : ℝ}

variable (S) in
abbrev height (A : (Fun k).Sub Unit) : ℝ := Surf.dot (1, 0) (S.chern A)

variable (S) in
structure Gentle (A : (Fun k).Sub Unit) (μ : ℝ) : Prop where
  subsheaf : S.V.Subsheaf A
  bound : S.SlopeBound (1, 0) A ⊤ μ

theorem Gentle.mono (h : Gentle S A μ) (l : μ ≤ ν) : Gentle S A ν :=
  ⟨h.1, fun _ y a t => (h.2 y a t).trans (mul_le_mul_of_nonneg_right l (sub_nonneg.2 (rk_mono a)))⟩

theorem Gentle.of_perm {g} (h : Gentle S (perm g A) μ) : Gentle S A μ :=
  ⟨by simpa using h.1, fun Y y a _ => by simpa [Surf.chern, ← sys_perm g ⊤ A, ← sys_perm g ⊤ Y] using h.2 (Y := perm g Y) (by simpa) ((perm g).mono a) le_top⟩

@[simp] theorem gentle_perm (g) : Gentle S (perm g A) μ ↔ Gentle S A μ := ⟨.of_perm, fun h => .of_perm (g := g⁻¹) (by simpa)⟩

variable (S) in
def Sloped (X : Sys (Fun k)) (μ : ℝ) : Prop := S.V.const X.source ∧ Gentle S X.kernel μ

@[simp] theorem sloped_sys : Sloped S (sys N A) μ ↔ S.V.const N ∧ Gentle S A μ := by
  obtain ⟨g, n, a⟩ := Sys.exists_perm N A
  rw [Sloped, Sys.source_mem_sys, a, gentle_perm]

namespace Sloped

theorem mono (x : Sloped S X μ) (l : μ ≤ ν) : Sloped S X ν := ⟨x.1, x.2.mono l⟩
theorem isOver (x : Sloped S X μ) (p : 0 < X.rank) : X.Over S.V.const S.V.field := ⟨x.1, x.2.1.1, p⟩

theorem mul (x : Sloped S X μ) (y : Sloped S Y ν) : Sloped S (X * Y) (μ + ν) := by
  obtain ⟨N, A, N', A', R, -, n, a, n', a', rfl, rfl⟩ := Sys.exists_pair X Y
  rw [sys_mul n a n' a']
  rw [sloped_sys] at x y ⊢
  exact ⟨S.V.const.inf x.1 y.1, Class.sup _ x.2.1 y.2.1, x.2.2.sup y.2.2 x.2.1 y.2.1 a a'⟩

theorem pow (x : Sloped S X μ) {m : ℕ} (p : 0 < m) : Sloped S (X ^ m) (m * μ) := by
  induction m, p using Nat.le_induction with
  | base => simpa
  | succ m _ h => simpa [pow_succ, add_mul] using h.mul x

theorem sub (x : Sloped S X μ) (h : Y.IsSub S.V.const X) : Sloped S Y μ := by
  obtain ⟨C, N, A, c, -, rfl, rfl⟩ := h
  exact sloped_sys.2 ⟨c, (sloped_sys.1 x).2⟩

theorem fixed (x : Sloped S X μ) (p : 0 < X.rank) : S.Fixed X := by
  rw [← X.sys_source]
  exact Surf.fixed_sys.2 ⟨x.1, x.2.1.1, p, Class.inf _ (Surf.subsheaf_const x.1) x.2.1⟩

end Sloped

theorem Gentle.height_le (h : Gentle S A μ) (n : S.V.const N) : height S (N ⊓ A) ≤ μ * exc N A := by
  rw [height, Surf.Chern.kernel n h.1.1, Surf.dot_smul_right, mul_comm]
  obtain z | p := (exc_nonneg N A).eq_or_lt
  · simp [← z]
  · exact mul_le_mul_of_nonneg_right (h.2.cls_le (S.nef_rulings zero_le_one) h.1 le_top n le_top p) p.le

theorem sum_tiltHt_le (a : S.V.field A) (b : S.V.Subsheaf B) (l : 0 ≤ Λ) :
    ∑ i, tiltHt Λ ((S.V.height i).emb A) ≤ height S B + 2 * Λ * dist B A := by
  have h i := tiltHt_le l (b.2 i) ((S.V.height i).emb A)
  simp only [(S.V.height _).emb.dist_eq b.1 a] at h
  rw [height, dot_one_chern b, Fin.sum_univ_two, Fin.sum_univ_two]
  linarith [h 0, h 1]

theorem sum_tilt_sys (n : S.V.const N) (a : S.V.field A) (Λ : ℝ) :
    ∑ i, (S.V.height i).tilt (sys N A) Λ = (∑ i, tiltHt Λ ((S.V.height i).emb (N ⊓ A))) / exc N A := by
  simp only [Finset.sum_div]
  exact Finset.sum_congr rfl fun i _ => by rw [PHom.map_inf _ (S.V.le n) a, (S.V.height i).tilt_sys (S.V.le n) a]

theorem Sloped.sum_tilt_le (x : Sloped S X μ) (b : Gentle S B ν) (a : S.V.field A) (z : 0 ≤ ν + μ) (l : 0 ≤ Λ)
    (h : Y.IsSub S.V.const (sys N A * X)) (p : 0 < Y.rank) :
    ∑ i, (S.V.height i).tilt Y Λ ≤ ν + μ + (ν + μ + 2 * Λ) * (dist (N ⊓ B) (N ⊓ A) * X.rank / Y.rank) := by
  obtain ⟨P, Q, R, oN, oA, -, oB, oP, oQ, rfl⟩ := X.exists_apart₄ N A N B
  rw [sys_mul oN oA oP oQ] at h
  obtain ⟨C, c, le, rfl⟩ := Sys.isSub_sys_iff.1 h
  have q := (sloped_sys.1 x).2
  have g : Gentle S (B ⊔ Q) (ν + μ) := ⟨Class.sup _ b.1 q.1, b.2.sup q.2 b.1 q.1 oB oQ⟩
  have f := S.V.field.sup a q.1.1
  have d := dist_inf_inf C (N ⊓ P ⊓ (B ⊔ Q)) C (N ⊓ P ⊓ (A ⊔ Q))
  rw [dist_kernel_inf_sup oN oB oA oP oQ, ← inf_assoc, ← inf_assoc C (N ⊓ P), inf_of_le_left le, dist_self, zero_add] at d
  have r : exc C (B ⊔ Q) ≤ exc C (A ⊔ Q) + dist (C ⊓ (B ⊔ Q)) (C ⊓ (A ⊔ Q)) := by
    simp only [excess_eq_rank_sub_rank_inf₂]; linarith [(abs_le.1 (abs_rk_sub_le (C ⊓ (B ⊔ Q)) (C ⊓ (A ⊔ Q)))).1]
  simp only [Sys.rank_sys] at p ⊢
  rw [sum_tilt_sys c f]
  grw [sum_tiltHt_le (S.V.field.inf (S.V.le c) f) (Class.inf _ (Surf.subsheaf_const c) g.1) l, g.height_le c, r, d]
  apply le_of_eq; field_simp; ring

theorem eventually_gentle {N A : ℕ → (Fun k).Sub Unit} (t : S.V.family.Even (fun n => sys (N n) (A n)) fun _ => a) (p : 0 < a) (l : 2 * a < ν)
    (e : 0 < ε) : ∀ᶠ n in hyperfilter ℕ, ∃ B, Gentle S B ν ∧ dist (N n ⊓ B) (N n ⊓ A n) ≤ ε * exc (N n) (A n) := by
  obtain ⟨B, le, move, i₁, i₂, c, -⟩ := t.normLe.exists_tame_terms (by positivity)
  have r := t.rational
  have share := (Limit.tendsto_share t.over (.of_forall le) move).1
  have d i : S.V.family.deg (fun n => sys (N n) (B n)) i ≤ a := (i₂.deg_le c.rational.over r i).trans_eq (congrFun t.deg_eq i)
  have u i : a ≤ S.V.family.tilt (fun n => sys (N n) (A n)) i a := by
    simpa [t.deg_eq, t.upper_eq i p.le, t.lower_eq i p] using r.sub_le_upper_add_lower i p.le
  have lim := ((share.mul ((c.tendsto 0).add (c.tendsto 1))).sub ((t.over.tendsto_tilt 0 p.le).add (t.over.tendsto_tilt 1 p.le))).add (move.const_mul ν)
  filter_upwards [lim.eventually_le_const (u := (ν - 2 * a) * ε) (by linarith [d 0, d 1, u 0, u 1, mul_pos (sub_pos.2 l) e]), c.term, t.over] with n h f o
  replace f : S.Fixed _ := f
  obtain ⟨cn, fa, r0⟩ : S.V.const _ ∧ S.V.field _ ∧ _ := Sys.over_sys.1 o
  obtain ⟨-, fb, r1, b⟩ := Surf.fixed_sys.1 f
  rw [inf_of_le_right (le n)] at b
  obtain ⟨Y, y, lo, -, min⟩ := exists_raise fb (Class.top _) le_top ν
  refine ⟨Y, ⟨y, fun Z z l _ => by linarith [(min Z z (lo.trans l) le_top).1]⟩, ?_⟩
  have h₁ := (min _ b le_rfl le_top).1
  have h₂ := sum_tiltHt_le (S.V.field.inf (S.V.le cn) fa) y p.le
  have h₃ := dist_triangle_left Y (N n ⊓ A n) (B n)
  have h₄ := dist_inf_inf (N n) Y (N n) (N n ⊓ A n)
  have h₅ := sum_tilt_sys cn fa a
  rw [dist_of_le lo] at h₃
  rw [inf_left_idem, dist_self, zero_add] at h₄
  rw [dot_one_chern b] at h₁
  simp only [Fin.sum_univ_two] at h₁ h₂ h₅
  simp only [Variety.family_unit, Variety.family_term, div_one, mul_one, ← f.cls_fst, f.cls_fst_sys, inf_of_le_right (le n)] at h
  erw [h₅] at h
  field_simp at h
  refine h₄.trans (le_of_mul_le_mul_left ?_ (sub_pos.2 l))
  linarith [mul_le_mul_of_nonneg_left h₃ (show 0 ≤ ν by linarith)]

theorem _root_.Maass.Varieties.Over.sum_deg_le {I : Type} {Ω : I → Lin} [∀ n, Tensor (Ω n)] {𝓕 : Varieties Ω (Fin 2)} {X} (x : 𝓕.Over X)
    (h : ∀ Λ : ℕ, ∑ i, 𝓕.tilt X i Λ ≤ μ) : 𝓕.Rational X ∧ ∑ i, 𝓕.deg X i ≤ μ :=
  have r := (x.rational (a := fun _ => μ) fun i Λ =>
    (Finset.single_le_sum (fun i _ => x.tilt_nonneg i Λ.cast_nonneg) (Finset.mem_univ i)).trans (h Λ)).1
  ⟨r, le_of_tendsto' ((tendsto_finsetSum _ fun i _ => r.tendsto_deg i).comp tendsto_natCast_atTop_atTop) h⟩

theorem Sloped.sum_deg_le {T C : ℕ → Sys (Fun k)} (x : Sloped S X μ) (x0 : 0 < X.rank) (z : 0 ≤ μ) (t : S.V.family.Even T fun _ => a) (p : 0 < a)
    (s : 0 < σ) (c : ∀ᶠ n in hyperfilter ℕ, (C n).IsSub S.V.const (T n * X) ∧ σ * (T n * X).rank ≤ (C n).rank) :
    S.V.family.Rational C ∧ ∑ i, S.V.family.deg C i ≤ 2 * a + μ := by
  have o : S.V.family.Over C := (t.over.mul (Y := fun _ => X) (.of_forall fun _ => x.isOver x0)).of_share s c
  refine o.sum_deg_le fun Λ => Degree.le_of_small (fun ε => 2 * a + ε + μ + (2 * a + ε + μ + 2 * Λ) * ε) fun ε e => ?_
  obtain ⟨N, A, rfl⟩ : ∃ N A : ℕ → _, T = fun n => sys (N n) (A n) := ⟨_, _, funext fun n => (T n).sys_source.symm⟩
  refine le_of_tendsto (tendsto_finsetSum _ fun i _ => o.tendsto_tilt i Λ.cast_nonneg) ?_
  filter_upwards [eventually_gentle t p (lt_add_of_pos_right _ e) (mul_pos e s), c, o, t.over] with n ⟨B, b, d⟩ c o t
  simp only [Variety.family_unit, Variety.family_term, div_one, mul_one]
  refine (x.sum_tilt_le b (Sys.over_sys.1 t).2.1 (by positivity) Λ.cast_nonneg c.1 o.pos).trans ?_
  gcongr
  rw [div_le_iff₀ o.pos]
  grw [d, ← c.2]
  simp [mul_assoc]

end SteinbergRankThree.Descent.Pieces
