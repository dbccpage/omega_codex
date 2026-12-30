import Gln.GaussianModel.SteinbergRankThree.Descent.Walls.IdealCut.ExponentialMoments.Moments
import Gln.GaussianModel.SteinbergRankThree.Descent.Walls.Kernel.Main
import Gln.GaussianModel.SteinbergRankThree.Descent.Walls.LoweringClasses.SmallHeightSubsystems
import Gln.GaussianModel.SteinbergRankThree.Descent.RationalApproximation.Pieces.Slopes

noncomputable section
namespace SteinbergRankThree.Descent.Walls
open GaussianFoundations GaussianFoundations.Galois Maass Maass.Hulls RankTwoForms RankTwoForms.Surf Real Truth Pieces

section
variable {k : Lin} [Tensor k] [Complete k] {S : Surf k} {X : Sys (Fun k)} {N A B R K Q C J : (Fun k).Sub Unit} {κ μ ε : ℝ}

variable (S) in
structure IsNearlyBox (X : Sys (Fun k)) (κ μ ε : ℝ) : Prop where
  isOver : X.Over S.V.const S.V.field
  hullLt : X.hull S.V.const (κ / ε) < (1 + ε) * κ
  many : (1 - ε) * κ ≤ X.hull S.V.const κ
  gentle : ∃ N A B, sys N A = X ∧ Gentle S B μ ∧ dist (N ⊓ B) (N ⊓ A) ≤ ε * exc N A
  leAddOfSmallCodim {c h : ℝ} : 0 ≤ c → 0 ≤ h → HasSmallHeightSubsystem X ((1, 0) : S.SystemClass₂) (c * κ) (3 * ε) (h * μ) → 1 - 6 * ε ≤ c + h

theorem IsNearlyBox.mul_const (x : IsNearlyBox S X κ μ ε) (q : S.V.const Q) (z : Q ≠ ⊥) (k0 : 0 ≤ κ) (e0 : 0 ≤ ε) : IsNearlyBox S (X * sys Q ⊥) κ μ ε where
  isOver := x.isOver.mul (Sys.over_const q z)
  hullLt := (Sys.hull_mul_const S.rich x.isOver.source (Sys.over_const q z) (by positivity)).trans_lt x.hullLt
  many := x.many.trans (Sys.hull_mul_const S.rich x.isOver.source (Sys.over_const q z) k0).ge
  gentle := by
    obtain ⟨N, A, B, rfl, g, d⟩ := x.gentle
    obtain ⟨T, P, O, ⟨n, a, b⟩, q, -, same⟩ := Maass.Cut.exists_apart (sys Q ⊥) fun T => On T N ∧ On T A ∧ On T B
    obtain rfl : ⊥ = O := by obtain ⟨g, -, h⟩ := sys_eq_iff.1 same.symm; simpa using h
    have rank {N A} (n : On T N) (a : On T A) : exc (N ⊓ P) A = exc N A * rk P := by simpa using excess_inf_sup_of_on_compl₂ n a q (Class.bot _)
    refine ⟨N ⊓ P, A, B, by rw [← same, sys_mul n a q (Class.bot _), sup_bot_eq], g, ?_⟩
    simp only [dist_eq_excess_add_excess, excess_inf_right_of_le₂ inf_le_left] at d ⊢
    grw [inf_right_comm N P, inf_right_comm N P, rank (Class.inf _ n b) a, rank (Class.inf _ n a) b, rank n a, ← add_mul, d, mul_assoc]
    exact rk_nonneg _
  leAddOfSmallCodim c h := fun ⟨P, N, A, C, Y, p, p0, eq, rest⟩ => have ⟨O, o, o0, mul⟩ := Sys.exists_const_mul q z p p0
    x.leAddOfSmallCodim c h ⟨O, N, A, C, Y, o, o0, by rw [eq, mul_assoc, mul], rest⟩

theorem _root_.SteinbergRankThree.Descent.Pieces.Gentle.inf (g : Gentle S B μ) : S.SlopeBound (1, 0) (R ⊓ B) R μ := fun Y y lo hi => by
  have := (Chern.submodular y g.subsheaf).fst
  have h := g.bound (Class.sup _ y g.subsheaf) le_sup_right le_top
  have eq : Y ⊓ B = R ⊓ B := le_antisymm (by gcongr) (le_inf lo inf_le_right)
  rw [← exc, excess_eq_rank_sub_rank_inf₂] at h
  simp only [eq, dot_rulings_left, Pi.one_apply, Prod.fst_add, Pi.add_apply] at this h ⊢
  linarith [this 0, this 1]

theorem IsNearlyBox.le_height (x : IsNearlyBox S (sys N A) κ μ ε) (m0 : 0 < μ) (e0 : 0 < ε) (e1 : ε ≤ 1) (o : S.V.const K) (sum : K ⊔ R = N)
    (rel : exc K A ≤ 2 * ε * exc N A) (size : rk R ≤ (1 + ε) * κ * exc N A) (move : dist (N ⊓ B) (N ⊓ A) ≤ ε * exc N A) (pos : 0 < exc R B)
    (hi : exc R B ≤ (1 + ε) * exc N A) (c : S.V.const C) (le : C ≤ R) (j : S.V.Subsheaf J) (sub : J ≤ C ⊓ B) (small : exc C J ≤ 2 * exc R B) :
    μ * exc R B * (rk C / rk R - 8 * ε) ≤ height S J := by
  obtain ⟨-, -, r0⟩ := Sys.over_sys.1 x.isOver
  have z := pos.trans_le (excess_le_rk₂ ..)
  have s0 := div_nonneg (rk_nonneg C) z.le
  have s1 := (div_le_one z).2 (rk_mono le)
  have corank : exc R C = (1 - rk C / rk R) * rk R := by rw [excess_of_ge₂ le]; field_simp
  generalize rk C / rk R = s at *
  have h0 : 0 ≤ height S J := by have := (nef_chern (S := S) J).fst_nonneg; simpa using add_nonneg (this 1) (this 0)
  obtain ⟨lk, lr⟩ := sup_le_iff.1 sum.le
  obtain ⟨jc, jb⟩ := le_inf_iff.1 sub
  have s2 := sub_nonneg.2 s1
  have := x.leAddOfSmallCodim (c := (1 - s) * (1 + ε)) (h := height S J / (μ * exc N A)) (by positivity) (by positivity)
    ⟨⊤, N, A, C ⊔ K, J ⊔ K, Class.top _, by simp [← rk_eq_zero], (mul_one _).symm, Class.sup _ c o, sup_le (le.trans lr) lk, Class.sup _ j (subsheaf_const o),
      by gcongr, by nth_rw 1 [← sum]; grw [sup_comm K, excess_sup_right_le, corank, size]; linarith,
      by grw [excess_sup_le₂, excess_le_add_dist₃ (jc.trans (le.trans lr)) A B, excess_eq_zero₂.2 jb]; linarith,
      by grw [excess_sup_right_le, small, hi, e1]; linarith, by
        have := (poles_sup_le j (subsheaf_const o)).fst
        rw [poles_const o, add_zero, poles_eq_chern, poles_eq_chern] at this
        field_simp; simpa using add_le_add (this 1) (this 0)⟩
  obtain neg | pos := le_total (s - 8 * ε) 0
  · exact (mul_nonpos_of_nonneg_of_nonpos (by positivity) neg).trans h0
  grw [hi, ← (le_div_iff₀ (by positivity)).1 (show (1 + ε) * (s - 8 * ε) ≤ height S J / (μ * exc N A) by linarith [sq_nonneg ε])]
  linarith

end

theorem Link.inf {Ω : Lin} [Tensor Ω] {k : SubField Ω} {N A R B c δ} : Link k N A R B c δ → Link k N A R (R ⊓ B) c δ :=
  fun ⟨C, f, c, o, l, into, h⟩ => ⟨C, f, c, o, l, into, by rwa [f.preimage_inf, ← inf_assoc, inf_eq_left.2 into]⟩

def gain (c b s ε : ℝ) : ℝ := letI x := 1 - c * (1 - b + 60 * ε); (1 - s) * (x - 20 * ε * |x|) - 120 * ε

theorem exponentialMomentBound_of_roof : ∃ c : ℝ, ∀ {K F : RankTwoForms.Ground} (e : K.Hom F) {V X Z} {κ μ ε b t : ℝ}, IsNearlyBox K.S X κ μ ε → Sys.Incl F.S.V.const ε V Z →
    Sys.Incl F.S.V.const ε (e.change.toChange.sys X) Z → V.Over F.S.V.const F.S.V.field → Z.Over F.S.V.const F.S.V.field → ε ∈ Set.Ioc 0 (1 / 12) →
    0 < κ → 0 < μ → b ∈ Set.Icc 0 1 → 0 ≤ t → 2 * t * μ ≤ 1 → Z.hull F.S.V.const (κ / ε) < (1 + ε) * κ → (b - ε) * κ ≤ V.hull F.S.V.const κ →
      Blade e V t (exp (-(1 + t * μ * gain c b (t * μ) ε) * V.rank)) (exp (6 * V.rank)) := by
  obtain ⟨c, kernel⟩ := exists_kernel_filtration
  refine ⟨c, fun {K F} e V X Z κ μ ε b t x i j v z ⟨e0, e1⟩ k0 m0 ⟨b0, b1⟩ t0 t1 few many => ?_⟩
  have const {q : ℝ} (p : 0 < q) (l : q ≤ 1) : ∃ Q : (Fun K.k).Sub Unit, K.S.V.const Q ∧ Q ≠ ⊥ ∧ rk Q = q ∧ F.S.V.const (Fun.map e.emb Q) ∧ Fun.map e.emb Q ≠ ⊥ := by
    obtain ⟨Q, c, -, rfl, -⟩ := K.S.rich.exists_general (ι := Unit) (Y := Empty.elim) nofun (Class.top _) p.le (by simpa)
    exact ⟨Q, c, mt rk_eq_zero.2 p.ne', rfl, e.change.toChange_apply Q ▸ e.change.toChange.const c, mt rk_eq_zero.2 (by simpa using p.ne')⟩
  have map (N A) : e.change.toChange.sys (sys N A) = sys (Fun.map e.emb N) (Fun.map e.emb A) :=
    (e.change.toChange_sys _).trans ((Sys.map_sys _ trivial trivial).trans (by simp))
  have mul {X Q} (x : IsNearlyBox K.S X κ μ ε) (q : K.S.V.const Q) (z : Q ≠ ⊥) :
      e.change.toChange.sys (X * sys Q ⊥) = e.change.toChange.sys X * sys (Fun.map e.emb Q) ⊥ :=
    (Sys.map_mul _ K.S.V.le x.isOver (Sys.over_const q z)).trans (congrArg _ ((map ..).trans (by simp)))
  obtain ⟨H, h, h0, half, h', h0'⟩ := const one_half_pos (by norm_num)
  have y := x.mul_const h h0 k0.le e0.le
  obtain ⟨q, ⟨pos, q1⟩, link⟩ := link_of_incl F.S.rich (i.mul_right (sys (Fun.map e.emb H) ⊥)) (mul x h h0 ▸ j.mul_right _) (v.mul (Sys.over_const h' h0'))
    (e.change.toChange.over_sys y.isOver) (z.mul (Sys.over_const h' h0')) e0 (by linarith) k0 b0 b1
    (by rwa [Sys.hull_mul_const F.S.rich z.source (Sys.over_const h' h0') (by positivity)])
    (by rwa [Sys.hull_mul_const F.S.rich v.source (Sys.over_const h' h0') k0.le]) (y.many.trans (Change.hull_sys _ y.isOver k0.le).ge)
  obtain ⟨Q, q, q0, rfl, q', -⟩ := const pos q1
  have w := y.mul_const q q0 k0.le e0.le
  obtain ⟨N, A, B, eq, g, move⟩ := w.gentle
  rw [← eq] at w
  obtain ⟨n, -, r0⟩ := Sys.over_sys.1 w.isOver
  obtain ⟨L, l, le, size, rel⟩ := exists_relations w.isOver e0 (by linarith) k0 w.hullLt
  obtain ⟨R, r, le', -, sum, rank⟩ := K.S.rich.exists_compl_in (le_baseConstantPart l) n
  rw [inf_eq_left.2 le] at sum
  rw [← rank] at size
  obtain ⟨P, N₁, A₁, p, p0, eq₁, near, link⟩ := link (N := Fun.map e.emb N) (A := Fun.map e.emb A) (R := Fun.map e.emb R) (K := Fun.map e.emb L)
    (B := Fun.map e.emb B) q' (by simp) (by rw [← map, eq, mul y q q0]) (e.change.toChange_apply R ▸ e.change.toChange.const r)
    (e.change.toChange_apply L ▸ e.change.toChange.const l) (by simp [← sum]) (by simpa) (by rw [← Hom.map_inf, ← Hom.map_inf]; simpa [-Hom.map_inf])
  rw [show exc (Fun.map e.emb N) (Fun.map e.emb A) = exc N A by simp] at near link
  obtain ⟨O, o, o0, prod⟩ := Sys.exists_const_mul h' h0' p p0
  have hi : exc R B ≤ (1 + ε) * exc N A := by grw [le', excess_le_add_dist₃ (le_refl N) B A, dist_comm]; linarith
  have lo : (1 - 3 * ε) * exc N A ≤ exc R B := by linarith [sum ▸ excess_sup_le₂ L R A, excess_le_add_dist₃ le' A B]
  have small := mul_le_mul_of_nonneg_right e1 r0.le
  obtain ⟨lo₁, hi₁⟩ := abs_le.1 near
  have twice : ε * exc N A ≤ ε * (2 * exc N₁ A₁) := by gcongr; linarith
  have pos : 0 < exc R B := by linarith
  refine blade_of_link (h := exc R B * (1 - c * (1 - b + 60 * ε))) (N := N₁) (B := A₁) (A := R ⊓ B) v o o0 (by rw [eq₁, mul_assoc, prod]) ?_ (by simpa only [Hom.map_inf] using link.inf) r
    (Class.inf _ (subsheaf_const r) g.subsheaf) inf_le_left g.inf m0.le t0 t1 (fun C o sub big => ?_) ?_ (by rw [excess_self_inf₃]; linarith)
  · have a : 1 / 2 * rk P = rk O := by simpa [half] using congrArg Sys.size prod
    have b : rk N ≤ 1 / 2 := by rw [← Sys.size_sys N A, eq]; simp only [Sys.size_mul, Sys.size_sys, half]; have := rk_nonneg Q; grw [X.size_le_one, q1]; norm_num
    linarith [rk_mono le', show rk P ≤ 1 by simpa using (sys P ⊥).size_le_one]
  · have := @kernel K F e R (R ⊓ B) C μ (1 - b + 60 * ε) m0 (by linarith) r (Class.inf _ (subsheaf_const r) g.subsheaf) inf_le_left
    rw [excess_self_inf₃] at this
    rw [← mul_assoc]
    refine this pos g.inf (fun C J c le j sub small => ?_) o sub (le_trans ?_ (max_le (rk_nonneg C) big))
    · refine le_trans ?_ (w.le_height m0 e0 (by linarith) l sum rel size move pos hi c le j (sub.trans (by gcongr; exact inf_le_right)) small)
      gcongr _ * (_ - ?_); linarith
    obtain neg | pos := le_total (1 - (1 - b + 60 * ε)) 0
    · exact le_max_of_le_left (mul_nonpos_of_nonpos_of_nonneg neg (rk_nonneg R))
    grw [size, ← le_max_right, ← mul_assoc, ← mul_assoc]
    gcongr; nlinarith only [b1, e0]
  · have s1 : 0 ≤ 1 - t * μ := by linarith
    unfold gain
    generalize 1 - c * (1 - b + 60 * ε) = x
    have : (exc N₁ A₁ - exc R B) * x ≤ 20 * ε * exc N₁ A₁ * |x| := by
      refine (le_abs_self _).trans ((abs_mul ..).trans_le ?_)
      gcongr; exact abs_le.2 ⟨by linarith [mul_pos e0 r0], by linarith [mul_pos e0 r0]⟩
    linarith [mul_le_mul_of_nonneg_left this s1]

end SteinbergRankThree.Descent.Walls
