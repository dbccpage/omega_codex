import Gln.GaussianModel.SteinbergRankThree.LineBundles.Isogeny.LimitSheaf.BellInequality.GradedPieces
import Gln.GaussianModel.SteinbergRankThree.LineBundles.Isogeny.LimitSheaf.BellInequality.Grid
import Gln.GaussianModel.SteinbergRankThree.LineBundles.Isogeny.LimitSheaf.BellInequality.Mixture
noncomputable section
namespace SteinbergRankThree.Isogeny.Limit.Bell
open Function Finset Matrix
open LinearMap (ker funLeft piMap)
open scoped UpperHalfPlane
variable {R H : Type} [Ring R] [Algebra ℂ R] [HasDim R] [AddCommGroup H] [Module R H] [Module ℂ H] [IsScalarTower ℂ R H] {τ : Bool → ℍ}
  {ι Pt : Type} [Fintype ι] [Fintype Pt] {N : Numbers ι} {P Q : Submodule ℚ ℂ} {S : Stage R H τ N Q} {x : Bool → ι → ℂ} {y : Pt → ℂ} {f : Bool}

def seen {i} (W : S.Piece P i) (f : Bool) (x : Bool → ι → ℂ) (s : ι → ℤ) (d : ℤ) (c : ℂ) (y : Pt → ℂ) : Submodule R (Pt → N.Idx → H) :=
  (((S.U i.succ).Γ f x s d c).map (funLeft R _ y)).map (piMap fun j => W.π (x + along f s (y j)))

def cap (N : Numbers ι) (i : Fin N.n) (f : Bool) (s : ι → ℤ) (d : ℤ) : ℝ := N.r i * max (d + entry (N.g i f) s s) 0 + N.e i f s

theorem realDim_sub_realDim_seen_le {i s} (W : S.Piece P i) (le : P ≤ Q) (hx : Over P x) (hy : ∀ j, y j ∈ P) (ap : Apart (τ f) y) (n : s ≠ 0) (d c) :
    realDim (seen W f x s d c y) ≤ cap N i f s d ∧ realDim ((S.U i.succ).Γ f x s d c) - realDim ((S.U i.castSucc).Γ f x s d c) -
      realDim (seen W f x s d c y) ≤ N.r i * max (d + entry (N.g i f) s s - Fintype.card Pt) 0 + N.e i f s := by
  have hq : Over Q x := fun _ _ => le (hx _ _)
  have := finDim_last S hq f s d c
  have fin (i) : FinDim ((S.U i).Γ f x s d c) := .of_le (S.mono f s d c hq i.le_last)
  have l := S.mono f s d c hq i.castSucc_le_succ
  have a := realDim_map_add_realDim_inf_ker ((piMap fun j => W.π (x + along f s (y j))) ∘ₗ funLeft R _ y) ((S.U i.succ).Γ f x s d c)
  have k : ker ((piMap fun j => W.π (x + along f s (y j))) ∘ₗ funLeft R _ y) =
      ⨅ j, ((S.U i.castSucc).fibre (x + along f s (y j))).comap (LinearMap.proj (y j)) := by
    ext φ
    simp only [Submodule.mem_iInf, ← W.ker_π (over_add hx (hy _) _ _)]
    exact funext_iff
  rw [k, Submodule.map_comp, ← seen] at a
  have b := S.upper i d c hq n (fun j => le (hy j)) ap
  rw [excess_of_ge (le_inf l (le_iInf fun j _ m => Presheaf.mem_fibre _ (y j) m))] at b
  have z := S.upper i (f := f) d c (y := Empty.elim) hq n nofun nofun
  simp only [iInf_of_empty, inf_top_eq, excess_of_ge l, Fintype.card_eq_zero, Nat.cast_zero, sub_zero] at z
  refine ⟨le_trans ?_ z, by linarith⟩
  rw [← a, add_sub_assoc, le_add_iff_nonneg_right, sub_nonneg]
  exact realDim_mono (le_inf l (le_iInf fun j _ m => Presheaf.mem_fibre _ (y j) m))

variable [DecidableEq ι] (e : Bool ↪ ι)

theorem entry_axis (g : Matrix ι ι ℝ) (j) : entry g (Pi.single j 1) (Pi.single j 1) = g j j := by simp [entry, Pi.single_apply]

theorem abs_entry_axis (g : Bool → Matrix ι ι ℝ) (f j) : |entry (g f) (Pi.single j 1) (Pi.single j 1)| ≤ size g := by
  simp only [entry_axis, size, ← Fintype.sum_prod_type']
  exact single_le_sum (f := fun p : Bool × ι × ι => |g p.1 p.2.1 p.2.2|) (fun _ _ => abs_nonneg _) (mem_univ (f, j, j))

theorem loss_le {T : ℝ} (hT : 0 < T) {z : Fin N.n → ℝ} (h : ∀ i, z i ≤ size (N.g i) - T) (f k) :
    Fintype.card N.Idx + ∑ i, (N.r i * max (z i) 0 + N.e i f (Pi.single (e k) 1)) ≤ N.error (axes e) T / T := by
  have p (g : Bool → Matrix ι ι ℝ) : 0 ≤ size g := by unfold size; positivity
  have a : 0 ≤ N.before fun g => min (size g ^ 3 / T) (size g ^ 2) := sum_nonneg fun _ _ => le_min (div_nonneg (pow_nonneg (p _) _) hT.le) (sq_nonneg _)
  have b : (∑ i, N.r i * max (z i) 0) * T ≤ N.after fun g => min (size g ^ 3 / T) (size g ^ 2) := by
    simp only [sum_mul, mul_assoc]
    refine sum_le_sum fun i _ => mul_le_mul_of_nonneg_left ?_ (N.r_nonneg i)
    have := p (N.g i)
    obtain l | l := le_total (z i) 0
    · rw [max_eq_right l, zero_mul]; positivity
    have k : z i * T ≤ size (N.g i) ^ 2 := by nlinarith [h i]
    rw [max_eq_left l]
    exact le_min ((le_div_iff₀ hT).2 (mul_le_mul k (by linarith [h i]) hT.le (sq_nonneg _))) k
  have c : ∑ i, N.e i f (Pi.single (e k) 1) ≤ ∑ i, ∑ f, ∑ s ∈ axes e, N.e i f s := sum_le_sum fun i _ =>
    (single_le_sum (fun s _ => N.e_nonneg i f s) (mem_image_of_mem (fun i => Pi.single (e i) 1) (mem_univ k))).trans
      (single_le_sum (f := fun f => ∑ s ∈ axes e, N.e i f s) (fun _ _ => sum_nonneg fun _ _ => N.e_nonneg ..) (mem_univ f))
  rw [le_div_iff₀ hT, Numbers.error, sum_add_distrib]
  linarith [mul_le_mul_of_nonneg_left c hT.le]

theorem sum_seen (W : ∀ i, S.Piece P i) {T : ℕ} {d : ℤ} (le : P ≤ Q) (hT : 0 < T) (card : Fintype.card Pt = 8 * T) (hx : Over P x) (hy : ∀ j, y j ∈ P)
    (ap : Apart (τ f) y) (hd : T ≤ d ∧ d ≤ 5 * T) (k c) : let s := Pi.single (e k) 1
    realDim (((S.U (.last _)).Γ f x s d c).map (funLeft R _ y)) - ∑ i, realDim (seen (W i) f x s d c y) ≤ N.error (axes e) T / T ∧
      ∑ i, (cap N i f s d + 2 * N.r i - realDim (seen (W i) f x s d c y)) ≤ 2 * (N.error (axes e) T / T) := by
  intro s
  have hq : Over Q x := fun _ _ => le (hx _ _)
  have := finDim_last S hq f s d c
  have hd : (T : ℝ) ≤ d ∧ (d : ℝ) ≤ 5 * T := mod_cast hd
  have a := sum_le_sum fun i (_ : i ∈ univ) => (realDim_sub_realDim_seen_le (s := s) (W i) le hx hy ap (by simp [s]) d c).2
  rw [sum_sub_distrib, sum_steps fun i => realDim ((S.U i).Γ f x s d c), S.zero _ _ _ _ hq, realDim_bot] at a
  have g (i) := abs_le.1 (abs_entry_axis (N.g i) f (e k))
  have b := loss_le (z := fun i => d + entry (N.g i f) s s - Fintype.card Pt) e (Nat.cast_pos.2 hT)
    (fun i => by rw [card]; push_cast; linarith [(g i).2]) f k
  have b' := loss_le (z := fun i => -(d + entry (N.g i f) s s)) e (Nat.cast_pos.2 hT) (fun i => by linarith [(g i).1]) f k
  refine ⟨by linarith [realDim_map_le (funLeft R _ y) ((S.U (.last _)).Γ f x s d c), (Fintype.card N.Idx).cast_nonneg (α := ℝ)], ?_⟩
  have l : ∑ i, N.r i * (d + entry (N.g i f) s s) ≤ realDim ((S.U (.last _)).Γ f x s d c) := by
    convert le_realDim_sections_last S hq f s d c using 1
    simp [s, entry_axis, mul_add, sum_add_distrib, N.sum_g, ← sum_mul, N.sum_r, add_comm]
  have m (i) : cap N i f s d = N.r i * (d + entry (N.g i f) s s) + (N.r i * max (-(d + entry (N.g i f) s s)) 0 + N.e i f s) := by
    rw [cap]
    linear_combination N.r i * max_zero_sub_max_neg_zero_eq_self (d + entry (N.g i f) s s)
  simp only [m]
  rw [sum_sub_distrib, sum_add_distrib, sum_add_distrib, ← mul_sum, N.sum_r]
  linarith
