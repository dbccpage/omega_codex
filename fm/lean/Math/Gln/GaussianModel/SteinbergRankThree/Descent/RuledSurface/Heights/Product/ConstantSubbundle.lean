import Gln.GaussianModel.SteinbergRankThree.Descent.RuledSurface.Heights.PaddedHeight

noncomputable section
namespace SteinbergRankThree.Descent.Heights
open GaussianFoundations GaussianFoundations.Galois Maass Lin.Sub Filter Topology RankTwoForms.Slopes
variable {L : Lin} [Tensor L] [Degrees L] {ι κ : Type} [Finite ι] [Finite κ] {k : SubField L} {X Y Y' : L.Sub ι} {Z Z' S : L.Sub κ} {K : L.Sub Unit}
  {a b c d v w ε : ℝ} {R : Set Site}

theorem price_exists_ht_sub_le_add_dist (b : Bdl Y) (e : 0 < ε) : ∃ Λ > 0, ∀ X, Bdl X → ht Y - ε ≤ ht X + Λ * dist X Y := by
  obtain ⟨δ, d, h⟩ := Metric.isOpen_iff.1 (Degrees.closed (L := L) (ι := ι) (ht Y - ε)).isOpen_compl Y fun h => by linarith [h.2]
  have p : 0 < (ht Y + 1) / δ := by have := ht_nonneg b; positivity
  refine ⟨_, p, fun X x => (lt_or_ge (dist X Y) δ).elim (fun l => ?_) fun l => ?_⟩
  · exact (le_of_not_ge fun n => h l ⟨x, n⟩).trans (le_add_of_nonneg_right (mul_nonneg p.le dist_nonneg))
  linarith [mul_le_mul_of_nonneg_left l p.le, div_mul_cancel₀ (ht Y + 1) d.ne', ht_nonneg x]

variable [Complete L]

theorem sum_layers [Invariant L] (φ : L.Sub ι → ℝ) (y : Bdl Y) (o : On R Y) (g : SlopesGe 0 ⊥ Y (-v)) (v0 : 0 < v) (c0 : 0 ≤ c)
    (h : ∀ B' B t, IsSubbundlePair B' B → On R B' → On R B → B ≤ Y → SlopesGe 0 ⊥ B (-t) → 0 < t → t ≤ 2 * v → φ B - φ B' ≤ (d + c * t) * (rk B - rk B')) :
    φ Y - φ ⊥ ≤ d * rk Y + c * ht Y := le_of_forall_pos_le_add fun ε e => by
  obtain ⟨γ, γ0, γ₁, γ₂⟩ := exists_small ((small (ε := ε) (c * · * rk Y)).and (small (·) v0))
  have key (j : ℕ) (l : (j + 1) * γ ≤ 2 * v) {B} (b : Bdl B) (o : On R B) (le : B ≤ Y) (g : SlopesGe 0 ⊥ B (-((j + 1) * γ))) :
      φ B - φ ⊥ ≤ (d + c * γ) * rk B + c * ht B := by
    induction j generalizing B with
    | zero =>
      have := h _ _ _ (subquotient_bot_of_bdl b) (Class.bot _) o le g (by positivity) l
      simp only [Nat.cast_zero, rk_bot] at this
      linear_combination this + c * ht_nonneg b
    | succ j ih =>
      have s := subquotient_bot_of_bdl b
      have o' := on_step s (Class.bot _) o (-((j + 1) * γ))
      have := h _ _ _ (subquotient_step_right s _) o' o le g (by positivity) l
      push_cast at l this
      linear_combination this + ih (by linarith) (bundle_step s _) o' ((step_le s _).trans le) (slopesGe_step s _) + c * ht_step_le_right s (-((j + 1) * γ))
  linear_combination γ₁ + key ⌊v / γ⌋₊ (by linarith [(le_div_iff₀ γ0).1 (Nat.floor_le (div_pos v0 γ0).le)]) y o le_rfl
    (g.mono (neg_le_neg ((div_le_iff₀ γ0).1 (Nat.lt_floor_add_one _).le)))

namespace Padded
variable [Plenty k] (H : Padded k)
include H

theorem ge_const (h : IsSubbundlePair Y' Y) (g : SlopesGe 0 Y' Y a) (s : k S) (i' : Indep Y' S) (i : Indep Y S) : SlopesGe 0 (Y'.tens S) (Y.tens S) a := by
  have := Fintype.ofFinite κ
  have q : IsSubbundlePair (Y'.right κ) (Y.right κ) := ⟨Bdl.right h.1, Bdl.right h.2, by gcongr; exact h.le⟩
  have right : SlopesGe 0 (Y'.right κ) (Y.right κ) a := by
    have e := h0_sub_h1 (Y'.right κ) (Y.right κ) (-a)
    rw [ht_right h.1, ht_right h.2, rk_right, rk_right, show h0 (Y'.right κ) (Y.right κ) (-a) = _ from h0_pi (fun _ => h) _, g.h0_eq h (by simp)] at e
    simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, Nat.card_eq_fintype_card] at e
    exact (slopesGe_iff q).2 (by linarith)
  have eq (Y : L.Sub ι) : (Y.right κ).reindex (.prodComm κ ι) = Y.left κ := by ext; simp
  have al := alike_reindex (.prodComm κ ι) q
  rw [eq, eq] at al
  obtain ⟨E, e, j, c, -⟩ := exists_compl k (show Indep (Y'.prod Y) S by indep).symm
  have fill {Y : L.Sub ι} (i : Indep Y S) (j : Indep Y E) : Y.left κ ≤ Y.tens S ⊔ E.right ι := by
    have := tens_sup i j
    rw [c.sup_eq_top] at this
    exact (le_of_eq (by simp [tens])).trans (this.trans_le (sup_le_sup_left inf_le_right _))
  refine slopesGe_zero.2 fun X x lo hi => ?_
  have n := H.neutral (Class.right (κ := ι) _ e)
  have := ht_sup_le_of_ge al.target (al.ge right) (Bdl.sup x n.1)
    ((fill i' (by simpa using Class.map (Apart E) (f := .fst) j.symm |> Indep.of_apart)).trans (sup_le_sup_right lo _))
  rw [show X ⊔ E.right ι ⊔ Y.left κ = Y.tens S ⊔ E.right ι from (sup_le (sup_le_sup_right hi _)
    (fill i (by simpa using Class.map (Apart E) (f := .snd) j.symm |> Indep.of_apart))).antisymm
    (sup_le (le_sup_of_le_right inf_le_left) (le_sup_of_le_left le_sup_right))] at this
  have z : E.right ι ⊓ S.right ι = ⊥ := by simp [← right_inf, c.symm.inf_eq_bot]
  have r {X : L.Sub (ι × κ)} (l : X ≤ Y.tens S) : rk (X ⊔ E.right ι) = rk X + rk (E.right ι) := by
    rw [← rk_sup_add_inf, inf_comm, le_bot_iff.1 ((inf_le_inf_left _ (l.trans inf_le_right)).trans z.le), rk_bot, add_zero]
  have back := ht_inf_neutral (Bdl.sup (Bdl.tens h.2 (H.neutral s).1) n.1) (H.neutral (Class.right (κ := ι) _ s))
  rw [sup_inf_assoc_of_le (x := Y.tens S) _ inf_le_right, z, sup_bot_eq] at back
  rw [r hi, r le_rfl] at this
  linarith [ht_sup_neutral x n]

theorem ge_sub_of_bounded (h : IsSubbundlePair Y' Y) (z : Bdl Z) (o' : On R Y') (o : On R Y) (oZ : On Rᶜ Z) (g₀ : SlopesGe 0 ⊥ Y' b) (g : SlopesGe 0 Y' Y a)
    (g' : SlopesGe 0 ⊥ Z (-v)) (v0 : 0 < v) : SlopesGe 0 (Y'.tens Z) (Y.tens Z) (a - v) := slopesGe_zero.2 fun X bX lo hi => by
  refine le_of_forall_pos_le_add fun ε e => ?_
  obtain ⟨δ, d, d₁⟩ := exists_small (small (ε := ε) (· * (rk (Y.tens Z) - rk X + 2)))
  obtain ⟨Λ, l, price⟩ := price_exists_ht_sub_le_add_dist (Bdl.tens h.2 z) d
  obtain ⟨θ, θ0, θ₁⟩ := exists_small (small (ε := δ) (((|a - (v + δ)| + |a - b| + Λ) * Nat.card ι + (Nat.card (ι × κ) - rk X) + 1) * ·))
  obtain ⟨T, sub, cT, oT⟩ := On.exists_countable (Class.prod _ o' o)
  replace oZ := On.mono oZ (compl_le_compl sub)
  replace o' : On T Y' := by simpa using Class.map _ (f := .fst) oT
  replace o : On T Y := by simpa using Class.map _ (f := .snd) oT
  obtain ⟨U, cU, uX, uN⟩ := Site.exists_large ((eventually_on X).and (eventually_on (Y.tens Z)))
  obtain ⟨A, S, tw, oA, -, s, gen⟩ := H.generates (ι × κ) z g' v0 (lt_add_of_pos_right v d) l θ0 (cT.union cU)
  have iX := On.indep_compl (On.inr uX) oA; have iN := On.indep_compl (On.inr uN) oA
  replace oA : On Tᶜ A := On.mono oA (compl_le_compl Set.subset_union_left)
  obtain ⟨S, s, oS, gen⟩ : ∃ S, k S ∧ On Tᶜ S ∧ dist (S ⊔ A.pow κ) (Z ⊔ A.pow κ) ≤ θ * (1 - rk A) := by
    obtain ⟨σ, fix, off⟩ := exists_perm_off_family cT (X := ![Z, A.pow κ]) (Fin.forall_fin_two.2 ⟨oZ, Class.pow _ oA⟩) fun _ : Unit => S
    rw [← (perm σ).dist_eq, Hom.map_sup, Hom.map_sup, show perm σ Z = Z from fix 0, show perm σ (A.pow κ) = A.pow κ from fix 1] at gen
    exact ⟨_, k.perm_mem σ s, off (), gen⟩
  have r0 := sub_pos.2 tw.rk_lt
  have near {Y : L.Sub ι} (o : On T Y) : dist (X ⊔ A.pow _ ⊔ Y.tens S) (X ⊔ Y.tens Z ⊔ A.pow _) ≤ Nat.card ι * (θ * (1 - rk A)) := by
    have eq {S : L.Sub κ} (s : On Tᶜ S) : X ⊔ A.pow _ ⊔ Y.tens (S ⊔ A.pow κ) = X ⊔ A.pow _ ⊔ Y.tens S := by
      have : Y.tens (A.pow κ) ≤ A.pow _ := fun x m => by simp_all
      rw [tens_sup (On.indep_compl o s) (On.indep_compl o (Class.pow _ oA))]; order
    have := dist_sup_sup (X ⊔ A.pow _) (Y.tens (S ⊔ A.pow κ)) (X ⊔ A.pow _) (Y.tens (Z ⊔ A.pow κ))
    rw [eq oS, eq oZ, dist_self, zero_add, dist_tens_right (On.indep_compl o (by in_class)) (On.indep_compl o (by in_class))] at this
    have p := rk_nonneg Y
    grw [sup_right_comm X (Y.tens Z), this, gen, rk_le_card Y]
  have bB : Bdl (X ⊔ A.pow _) := Bdl.sup bX (Bdl.pow tw.bdl)
  have bS := (H.neutral s).1
  have q := subquotient_tensor h bS
  have p₀ := ht_sup_le_of_ge (subquotient_tensor (subquotient_bot_of_bdl h.1) bS) (H.ge_const (subquotient_bot_of_bdl h.1) g₀ s .bot_left (On.indep_compl o' oS)) bB (by simp)
  have p₁ := ht_sup_le_of_ge q (H.ge_const h g s (On.indep_compl o' oS) (On.indep_compl o oS)) (Bdl.sup bB q.1) le_sup_right
  have n₀ := near o'; have n₁ := near o
  rw [sup_assoc _ (Y'.tens S), sup_of_le_right q.le] at p₁
  rw [sup_of_le_left lo] at n₀
  rw [sup_of_le_right hi] at n₁
  have err (c : ℝ) (M N : L.Sub (ι × κ)) : |c * (rk M - rk N)| ≤ |c| * dist M N := by rw [abs_mul]; gcongr; exact abs_rk_sub_le ..
  have := sub_nonneg.2 (rk_le_card X)
  refine le_of_mul_le_mul_left ?_ r0
  linear_combination p₀ + p₁ + tw.untwist iN price (Bdl.sup bB q.2) (le_sup_of_le_left le_sup_right) + H.ht_sup_le bX tw.bdl iX +
    (Nat.card (ι × κ) - rk X) * tw.ht_le + (abs_le.1 (err (a - (v + δ)) (X ⊔ A.pow _ ⊔ Y.tens S) (Y.tens Z ⊔ A.pow _))).1 +
    (abs_le.1 (err (a - b) (X ⊔ A.pow _ ⊔ Y'.tens S) (X ⊔ A.pow _))).2 + |a - b| * n₀ + (|a - (v + δ)| + Λ) * n₁ -
    (a - (v + δ)) * rk_sup_pow iN + a * rk_sup_pow iX + (1 - rk A) * (θ₁ + d₁)

theorem ge_sub (h : IsSubbundlePair Y' Y) (z : Bdl Z) (o' : On R Y') (o : On R Y) (oZ : On Rᶜ Z) (g : SlopesGe 0 Y' Y a) (g' : SlopesGe 0 ⊥ Z (-v)) (v0 : 0 < v) :
    SlopesGe 0 (Y'.tens Z) (Y.tens Z) (a - v) := slopesGe_of_approx (c := rk Z) (Bdl.tens h.2 z) fun ε e => by
  have := H.invariant
  obtain ⟨M', M, b, s, l', l, p', p, r, g₀, g⟩ := exists_bounded h g o' o e
  refine ⟨_, _, subquotient_tensor s z, by gcongr, by gcongr, ?_, sub_right_comm a ε v ▸ H.ge_sub_of_bounded s z p' p oZ g₀ g g' v0⟩
  rw [Tensor.rk_tens o oZ, Tensor.rk_tens p oZ]
  linear_combination mul_le_mul_of_nonneg_left r (rk_nonneg Z)

theorem ge_pow (h : IsSubbundlePair Y' Y) (z : Bdl K) (o' : On R Y') (o : On R Y) (oK : On Rᶜ K) (g : SlopesGe 0 Y' Y a) (g' : SlopesGe 0 ⊥ K (-v)) (v0 : 0 < v) :
    SlopesGe 0 (Y' ⊓ K.pow ι) (Y ⊓ K.pow ι) (a - v) := by
  convert (alike_reindex (.prodPUnit ι) (subquotient_tensor h z)).ge (H.ge_sub h z o' o oK g g' v0) using 1 <;> ext <;> simp

theorem le_ht_inf (y : Bdl Y) (z : Bdl K) (i : Indep Y K) (g : SlopesGe 0 ⊥ K (-v)) (v0 : 0 < v) : rk K * ht Y + rk Y * ht K ≤ ht (Y ⊓ K.pow ι) := by
  have := H.invariant
  obtain ⟨R, o, oK⟩ := i
  have s : IsSubbundlePair Y ⊤ := ⟨y, Class.top _, le_top⟩
  have key {A B : L.Sub ι} {t} (h : IsSubbundlePair A B) (a : On R A) (b : On R B) (ge : SlopesGe 0 A B t) :
      (rk K * t + -ht K) * (rk B - rk A) ≤ -ht (B ⊓ K.pow ι) - -ht (A ⊓ K.pow ι) := by
    have := sum_layers (d := -t * (rk B - rk A)) (fun Q => ht (B ⊓ Q.pow ι) - ht (A ⊓ Q.pow ι)) z oK g v0 (sub_nonneg.2 (rk_mono h.le))
      fun Q' Q u q o' o _ g u0 _ => by
        have p := q.pow ι
        have x := Bdl.inf h.1 p.2; have x' := Bdl.inf h.2 p.1
        have e := rk_sup_add_inf (A ⊓ Q.pow ι) (B ⊓ Q'.pow ι); have f := ht_sup_add_inf x x'
        rw [inf_inf_inf_comm, inf_of_le_left h.le, inf_of_le_right p.le] at e f
        have := slopesGe_zero.1 (H.ge_pow h q.2 a b o ge g u0) _ (Bdl.sup x x') le_sup_left (sup_le (inf_le_inf_right _ h.le) (inf_le_inf_left _ p.le))
        linear_combination this + f + (t - u) * (e - rk_inf_pow (On.indep_compl b o) - rk_inf_pow (On.indep_compl a o') +
          rk_inf_pow (On.indep_compl a o) + rk_inf_pow (On.indep_compl b o'))
    rw [show (⊥ : L.Sub Unit).pow ι = ⊥ by simp, inf_bot_eq, inf_bot_eq] at this
    linarith
  have := le_of_tendsto' ((((tendsto_h0 s).comp tendsto_neg_atTop_atBot).const_sub (deg 0 ⊤ - deg 0 Y)).const_mul (rk K) |>.add_const _) fun c =>
    Maass.Slopes.sum_steps (S := hn 0) (A := fun X => Bdl X ∧ On R X) (φ := fun X => -ht (X ⊓ K.pow ι)) (K := -ht K) (s := c) s ⟨y, o⟩
      (fun t => ⟨bundle_step s t, on_step s o (Class.top _) t⟩) (rk_nonneg K) (fun A B t _ p _ => key ⟨p.1.1, p.2.1, p.le⟩ p.1.2 p.2.2)
      fun ε e => ⟨ht K, fun X x l => by linarith [key ⟨x.1, Class.top _, l⟩ x.2 (Class.top _) (slopesGe_top X)]⟩
  simp only [deg_zero, ht_top, rk_top, top_inf_eq, ht_pow z] at this
  linarith

theorem le_ht_sup (x : Bdl X) (z : Bdl K) (i : Indep X K) (g : SlopesGe 0 ⊥ K (-v)) (v0 : 0 < v) : (Nat.card ι - rk X) * ht K ≤ ht (X ⊔ K.pow ι) := by
  obtain ⟨C, c, j, e, r⟩ := exists_compl k i
  have n := H.neutral c
  refine le_trans ?_ (ht_inf_neutral (Bdl.sup x (Bdl.pow z)) n)
  rw [inf_comm, inf_sup_pow' j i, e.symm.inf_eq_bot, bot_sup_eq]
  simpa [n.2, r] using H.le_ht_inf n.1 z j g v0

theorem ht_inf_const (x : Bdl X) (c : k K) (i : Indep X K) : ht (X ⊓ K.pow ι) = rk K * ht X := by
  obtain ⟨E, e, j, compl, r⟩ := exists_compl k i.symm
  have n := H.neutral c; have m := H.neutral e
  refine le_antisymm ?_ (by simpa [n.2] using H.le_ht_inf x n.1 i ((slopesGe_neutral n _).mono (by simp)) one_pos)
  simpa [sup_pow_inf j.symm i compl.symm.inf_eq_bot, r, m.2] using
    (ht_inf_neutral (Bdl.sup x (Bdl.pow m.1)) (Class.pow _ n)).trans (H.ht_sup_le x m.1 j.symm)

theorem ge_cut (h : IsSubbundlePair Y' Y) (z : Bdl K) (o' : On R Y') (o : On R Y) (oK : On Rᶜ K) (g₀ : SlopesGe 0 ⊥ Y' b) (g : SlopesGe 0 Y' Y a)
    (g' : SlopesGe 0 ⊥ K (-v)) (v0 : 0 < v) (l : a - v ≤ b) : SlopesGe 0 ⊥ (Y' ⊔ Y ⊓ K.pow ι) (-(v - a)) := by
  have q : IsSubbundlePair (Y' ⊓ K.pow ι) (Y ⊓ K.pow ι) := ⟨Bdl.inf h.1 (Bdl.pow z), Bdl.inf h.2 (Bdl.pow z), inf_le_inf_right _ h.le⟩
  have s : IsSubbundlePair Y' (Y' ⊔ Y ⊓ K.pow ι) := ⟨h.1, Bdl.sup h.1 q.2, le_sup_left⟩
  rw [neg_sub]
  exact (g₀.mono l).trans ((slopesGe_iff s).2 ((h1_le_of_sup q s inf_le_left (sup_comm ..) _).trans
    ((slopesGe_iff q).1 (H.ge_pow h z o' o oK g g' v0)))) (subquotient_bot_of_bdl h.1) s

end Padded
end SteinbergRankThree.Descent.Heights
