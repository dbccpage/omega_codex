import Gln.GaussianModel.FormsAsCovers.MainTheorem.Products.FirstSlices.RowEstimates
import Gln.GaussianModel.FormsAsCovers.MainTheorem.Products.SubspaceLattice.SpanLengths

noncomputable section

namespace FormsAsCovers.Summit.Products.First

open CategoryTheory GaussianFoundations.Laurent QuaternionForms Grand Grand.Limit RamanujanBound Finset Filter Topology Tests.Filtration Products.Lat Products.Lat.Stage Order.Ideal
open scoped ENNReal

variable {P ι : Type} [Divisors P] {d e m : ℕ} {X : Summit.Model P d} {H : (convex P).Convex} {F : Frame ι X H} {W : Stage F} {s t g : Point} {ε : ℝ}
  (z : Fin (e + 1) → W.Scalar s) {α : Fin (e + 1) → ℕ}

theorem deg_nsmul (m : ℕ) (s : Point) (n) : F.deg (m • s) n = m • F.deg s n := by simp [Frame.deg, smul_sum, mul_smul, Nat.cast_smul_eq_nsmul]

theorem isRay (g n) : IsRay ((W.Y n).all.deg H) (fun m => F.deg (g + m • s) n) (F.deg s n) fun i => (W.Y n).all.cen (F.deg s n) ((z i).1 n) :=
  ⟨fun _ _ => by simp only [F.deg_add, deg_nsmul]; module, fun _ => of_mem ..⟩

theorem value_monomial (α n) : (W.Y n).all.value (monomial (fun i => (W.Y n).all.cen (F.deg s n) ((z i).1 n)) α).1 = monomial (fun i => (z i).1 n) α := by
  unfold monomial
  induction (univ : Finset (Fin (e + 1))) using Finset.cons_induction with
  | empty => simp
  | cons i _ _ ih => simp only [prod_cons, Subring.coe_mul, SubmonoidClass.coe_pow, map_mul, map_pow, ih]; congr 2; exact value_of ((z i).2 n)

def product (m : ℕ) (α : mons e m) : W.Scalar (m • s) := ⟨fun n => monomial (fun i => (z i).1 n) α, fun n => by
  rw [deg_nsmul, ← value_monomial]; exact value_mem ((isRay z 0 n).monomial_mem α.2)⟩

theorem cen_product (α : mons e m) (n) : (W.Y n).all.cen (F.deg (m • s) n) ((product z m α).1 n) = monomial (fun i => (W.Y n).all.cen (F.deg s n) ((z i).1 n)) α :=
  Subtype.ext (.trans congr((W.Y n).all.of $(deg_nsmul ..) $(value_monomial z α n |>.symm)) (of_value ((isRay z 0 n).monomial_mem α.2)))

def sweep {κ : Type} [Fintype κ] (x : κ → W.Scalar t) (I : W.Part) : W.Part := univ.sup fun k => (x k).endo.map I

theorem sweep_le {κ : Type} [Fintype κ] (x : κ → W.Scalar t) (I : W.Part) : sweep x I ≤ span t I := Finset.sup_le fun k _ => le_iSup_of_le (x k) le_rfl

theorem sweep_bot {κ : Type} [Fintype κ] (x : κ → W.Scalar t) : sweep x ⊥ = ⊥ := le_bot_iff.1 ((sweep_le ..).trans (span_le ..))

theorem tendsto_sweep {κ : Type} [Fintype κ] (x : κ → W.Scalar t) (I : W.Part) :
    Tendsto (fun N => univ.sup fun k => (x k).endo.push N) (Union.large I) (Union.large (sweep x I)) := by
  unfold sweep
  induction (univ : Finset κ) using Finset.cons_induction with
  | empty => simp [← principal_bot, Union.large_principal]
  | cons i _ _ ih => simp only [sup_cons]; exact Union.tendsto_sup (Union.tendsto_image _ I) ih

theorem sweep_principal {κ : Type} [Fintype κ] (x : κ → W.Scalar t) (N : W.Sub) : sweep x (principal N) = principal (univ.sup fun k => (x k).endo.push N) := by
  rw [apply_sup_eq_sup_comp (fun N : W.Sub => (principal N : W.Part)) (principal_sup (W := W)) principal_bot]; exact sup_congr rfl fun _ _ => Endo.map_principal ..

theorem sweep_apply {k j : ℕ} (l : k ≤ j) (N : W.Sub) (g n) : ((univ.sup fun α => (product z (j - k) α).endo.push N) n).1 (F.deg (g + j • s) n) =
    ((isRay z g n).on (W.M n)).gen j (k := k) ((N n).1 _) := by
  rw [Graded.gen_eq (Nat.add_sub_cancel' l), Graded.span, ← sup_attach (mons ..),
    apply_sup_eq_sup_comp (fun N : W.Sub => (N n).1 (F.deg (g + j • s) n)) (fun _ _ => rfl) rfl]
  refine sup_congr rfl fun α _ => (Shifted.map_apply _ (a := F.deg (g + k • s) n) ?_ _).trans ?_
  · exact (F.deg_add ..).symm.trans (by rw [add_assoc, ← add_smul, Nat.add_sub_cancel' l])
  · exact congrArg (fun x : Subring.center _ => Submodule.map ((W.M n).act _ _ x.1).hom _) (cen_product z α n)

private theorem scale {u a a' b b' c p q : ℝ} (z : 0 < u) (h : a / p ≤ b / q + ε * c) (x : a' = a) (y : b' = b) : a' / u / p ≤ b' / u / q + ε * (c / u) := by
  convert div_le_div_of_nonneg_right h z.le using 1 <;> simp only [x, y] <;> ring

variable (F) in
def Grows (e k : ℕ) (ε : ℝ) (j top : ℕ) : Prop := ∀ ⦃W : Stage F⦄ ⦃s⦄ (z : Fin (e + 1) → W.Scalar s) (g) (I J A : W.Part),
  exc (g + top • s) (sweep (product z (top - k)) I) (sweep (product z (top - j)) J ⊔ A) / top ^ e ≤
    exc (g + j • s) (sweep (product z (j - k)) I) (J ⊔ A) / j ^ e + ε * exc (g + k • s) I A

theorem growth (e k : ℕ) (pos : 0 < ε) : ∀ᶠ j in atTop, ∀ᶠ top in atTop, Grows F e k ε j top := by
  filter_upwards [growth_rows e k pos, eventually_ge_atTop k] with j h b
  filter_upwards [h, eventually_ge_atTop j] with top h c W s z g I J A
  have i := tendsto_fst (f := Union.large I) (g := Union.large J ×ˢ Union.large A)
  have o := tendsto_snd (f := Union.large I) (g := Union.large J ×ˢ Union.large A)
  refine le_of_tendsto_of_tendsto' ((tendsto_excess_large ((tendsto_sweep _ I).comp i) (Union.tendsto_sup ((tendsto_sweep _ J).comp o.fst) o.snd) _).div_const _)
    (((tendsto_excess_large ((tendsto_sweep _ I).comp i) (Union.tendsto_sup o.fst o.snd) _).div_const _).add ((tendsto_excess_large i o.snd _).const_mul _)) fun ⟨I, J, A⟩ => ?_
  refine le_of_tendsto_of_tendsto' ((tendsto_excess₂ ..).div_const _) (((tendsto_excess₂ ..).div_const _).add ((tendsto_excess₂ ..).const_mul _)) fun n => ?_
  refine scale (W.pos n) (h ((isRay z g n).on (W.M n)) ((isRay z g n).keeps (A n)) ((I n).1 _) ((J n).1 _)) ?_ ?_
  exacts [congr(xs $(sweep_apply z (b.trans c) I g n) ($(sweep_apply z c J g n) ⊔ _)), congr(xs $(sweep_apply z b I g n) _)]

theorem tendsto_fault {k : ℕ} (z : Fin k → W.Scalar s) (g : Point) (A N : W.Sub) : Tendsto (fun n =>
    letI a (T : Finset (Fin k)) := F.deg (g + T.card • s) n
    (∑ T, Model.dim (GradedSubmodules.step (A n) (N n)) (a T) - 2 * Summit.Model.blockRank (GradedSubmodules.step (A n) (N n)) a a fun U T =>
      (Koszul.coef (fun j => (W.Y n).all.cen (F.deg s n) ((z j).1 n)) U T).1) / W.unit n) F.𝒰 (𝓝 (fault z g A N)) := by
  refine tendsto_nhds_limUnder ((isCompact_Icc (a := -(∑ T : Finset (Fin k), exc (g + #T • s) (principal N) (principal A) + 1))
    (b := ∑ T : Finset (Fin k), exc (g + #T • s) (principal N) (principal A) + 1)).ultrafilter_le_nhds' (F.𝒰.map _) ?_ |>.imp fun _ => And.right)
  refine Ultrafilter.mem_map.2 (Ultrafilter.mem_coe.1 ?_)
  filter_upwards [(tendsto_finsetSum univ fun (T : Finset (Fin k)) _ => tendsto_excess₂ (g + #T • s) N A).eventually_le_const (lt_add_one _)] with n l
  refine abs_le.1 (le_trans ?_ l)
  rw [abs_div, abs_of_pos (W.pos n)]
  exact (div_le_div_of_nonneg_right (abs_fault_le (A n) (N n) _ _) (W.pos n).le).trans_eq (sum_div ..)

def powers (p : ℕ) (i : Fin (e + 1)) : W.Scalar (p • s) := product z p ⟨Pi.single i p, by simp⟩

private theorem scale' {κ : Type} [Fintype κ] {u a a' b c p : ℝ} {f f' w : κ → ℝ} (z : 0 < u) (h : ∑ i, (a / p - ε * c) * w i ≤ 2 * b) (x : a' = a) (y : ∀ i, f i = f' i) :
    (∑ i, f i - 2 * b) / u ≤ ∑ i, (f' i / u - (a' / u / p - ε * (c / u)) * w i) := by
  grw [← h]; rw [← sum_sub_distrib, sum_div]; exact (sum_congr rfl fun i _ => by rw [x, y]; ring).le

variable (F) in
def Faults (e k : ℕ) (ε : ℝ) (j top : ℕ) : Prop := ∀ ⦃W : Stage F⦄ ⦃s⦄ (x : Fin (e + 1) → W.Scalar s) (g) (A Z : W.Sub) ⦃p : ℕ⦄, k + (e + 1) * p ≤ j →
  fault (powers x p) (g + j • s) A Z ≤ ∑ U : Finset (Fin (e + 1)), (exc (g + (j + #U * p) • s) (principal Z) (principal A) -
    (exc (g + top • s) (sweep (product x (top - k)) (principal Z)) (principal A) / top ^ e - ε * exc (g + k • s) (principal Z) (principal A)) * (j + #U * p : ℕ) ^ e)

theorem fault_le (e k : ℕ) (pos : 0 < ε) : ∀ᶠ j in atTop, ∀ᶠ top in atTop, Faults F e k ε j top := by
  obtain ⟨n₁, h⟩ := fault_rows e k pos
  filter_upwards [eventually_ge_atTop n₁] with j a
  filter_upwards [h (2 * j), eventually_ge_atTop k] with top h c W s x g A Z p big
  have small : j + (e + 1) * p ≤ 2 * j := by omega
  rw [sweep_principal]
  refine le_of_tendsto_of_tendsto' (tendsto_fault ..) (tendsto_finsetSum _ fun U _ => (tendsto_excess₂ ..).sub
    ((((tendsto_excess₂ ..).div_const _).sub ((tendsto_excess₂ ..).const_mul _)).mul_const _)) fun n => ?_
  have row (U : Finset (Fin (e + 1))) : F.deg (g + (j + #U * p) • s) n = F.deg (g + j • s + #U • p • s) n := congrArg (F.deg · n) (by module)
  exact scale' (W.pos n) (h (isRay x g n) (A n) (Z n) a big small (fun i => (cen_product x ⟨Pi.single i p, by simp⟩ n).trans (monomial_single ..)) row)
    congr(xs $(sweep_apply x c Z g n) _) fun U => (congrArg (Model.dim _) (row U)).symm.trans (excess_top_bot_step ..)

end FormsAsCovers.Summit.Products.First
