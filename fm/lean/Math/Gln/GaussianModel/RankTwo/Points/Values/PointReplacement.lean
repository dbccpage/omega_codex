import Gln.GaussianModel.RankTwo.Foundations.SampledSystems.Hull
import Gln.GaussianModel.RankTwo.Foundations.Weights.RieszExtension
import Gln.GaussianModel.RankTwo.Foundations.Weights.Constructions

noncomputable section
namespace RankTwoForms.Points.Stable
open GaussianFoundations Lin.Sub Filter Topology Finset

variable {L : Lin} [Ranked L] {P P' α ι κ : Type} [Finite α] [Finite ι] [Finite κ] {w v : Weight P} {n : ℕ} {A : P → L.Sub ι} {ε : ℝ}

theorem pow_map (w : Weight P') (e : P' → P) (F : (Fin n → P) → ℝ) : (w.map e).pow n F = w.pow n fun z => F fun i => e (z i) := by
  induction n with
  | zero => exact congrArg F (Subsingleton.elim ..)
  | succ n ih => simp only [Weight.pow_succ_apply, Weight.map_apply, ih]; congr! 5; exact (Fin.comp_cons ..).symm

theorem frequently_pow {p : P → Prop} (h : ∃ᶠ x in w.ae, p x) (n) : ∃ᶠ z in (w.pow n).ae, ∀ i, p (z i) := by
  classical
  have := w.pow_prod fun _ : Fin n => {x | p x}.indicator fun _ => 1
  refine (Weight.frequently_iff _).2 (((prod_pos fun _ _ => w.frequently_iff.1 h).trans_eq this.symm).trans_eq (Weight.congr _ fun z => ?_))
  simp [Set.indicator_apply, prod_boole]

theorem tendsto_of_le_mean [w.IsMean] {F : P → ℝ} {a : ℝ} (h : ∀ ε > 0, ∀ᶠ x in w.ae, F x ≤ a + ε) (l : a ≤ w F) (b : Bdd F := by fun_prop) :
    Tendsto F w.ae (𝓝 a) := by
  have p := (w.eq_zero_iff (f := fun x => (F x - a)⁺) fun _ => posPart_nonneg _).2 fun ε e => (h ε e).mono fun x h => max_le (by linarith) e.le
  have q : (w fun x => |F x - a|) = w fun x => 2 * (F x - a)⁺ - (F x - a) :=
    w.congr fun x => by linarith [posPart_add_negPart (F x - a), posPart_sub_negPart (F x - a)]
  refine Metric.nhds_basis_closedBall.tendsto_right_iff.2 ((w.eq_zero_iff (f := fun x => |F x - a|) fun _ => abs_nonneg _).1 ?_)
  exact le_antisymm (by simpa [q, p]) (w.nonneg fun _ => abs_nonneg _)

theorem ae_of_markov {p : P → Prop} (h : ∀ δ > 0, ∃ (F : P → ℝ) (c : ℝ), 0 < c ∧ Bdd F ∧ (∀ x, 0 ≤ F x) ∧ w F ≤ δ * c ∧ ∀ x, F x < c → p x) : ∀ᶠ x in w.ae, p x :=
  w.ae_iff.2 <| le_antisymm (le_of_forall_gt_imp_ge_of_dense fun δ d =>
    let ⟨_, _, c, b, p, l, h⟩ := h δ d; le_of_mul_le_mul_right ((w.markov p (fun x m => not_lt.1 (mt (h x) m)) b).trans l) c) (by simp)

variable (A) in
def common (z : Fin n → P) : L.Sub ι := univ.inf fun i => A (z i)

omit [Ranked L] in
theorem common_cons (y) (z : Fin n → P) : common A (Fin.cons y z) = common A z ⊓ A y :=
  eq_of_forall_le_iff fun _ => by simp [common, Fin.forall_fin_succ, and_comm]

omit [Ranked L] in
theorem common_snoc (y) (z : Fin n → P) : common A (Fin.snoc z y) = common A z ⊓ A y := eq_of_forall_le_iff fun _ => by simp [common, Fin.forall_fin_succ']

section
variable (w A n) [w.IsMean]

theorem mean_share_common :
    (w.pow n fun z => w.share A (common A z)) = (w.pow n fun z => rk (common A z)) - w.pow (n + 1) fun z => rk (common A z) := by
  simp [Weight.share, excess_eq_rank_sub_rank_inf₂, Weight.pow_succ_apply', common_snoc]

theorem mean_excess_common : (w fun y => w.pow n fun z => exc (common A z) (A y)) = w.pow n fun z => w.share A (common A z) := by
  simp [mean_share_common, excess_eq_rank_sub_rank_inf₂, Weight.pow_succ_apply, common_cons]

theorem mul_share_common_le : n * (w.pow n fun z => w.share A (common A z)) ≤ w.hull n ⊤ A := by
  refine le_trans (b := Nat.card ι - w.pow n fun z => rk (common A z)) ?_ (w.le_hull fun J => ?_)
  · induction n with
    | zero => simp [common]
    | succ n ih =>
      have : (w.pow (n + 1) fun z => w.share A (common A z)) ≤ w.pow n fun z => w.share A (common A z) := by
        rw [Weight.pow_succ_apply]; exact w.le_const fun y => Weight.mono _ fun z => w.share_le_share _ (common_cons (A := A) y z ▸ inf_le_left)
      grw [this]; push_cast; linarith [mean_share_common w n A]
  · have := (w.pow n).mono (f := fun _ => Nat.card ι) (g := fun z => rk (common A z) + exc ⊤ J + ∑ i, exc J (A (z i))) fun z => by
      have : exc J (common A z) ≤ _ := (excess_mono₃ (Finset.le_inf fun _ _ => le_rfl) le_rfl).trans (exc_finsetInf_le_sum₂ _ (fun _ => J) _)
      linarith [rk_le_rk_add_excess ⊤ J, rk_le_rk_add_excess J (common A z), rk_top (L := L) (ι := ι)]
    simp [w.pow_eval fun x => exc J (A x)] at this
    rw [Weight.share]; linarith

end

def Below (l : Filter P) (v : Weight P) (A : P → L.Sub ι) : Prop := ∀ ε > 0, ∀ᶠ x in l, ∀ C, exc (A x) C ≤ (v fun y => exc (A y) C) + ε

structure IsJoint (A : P → L.Sub ι) (Φ : (Fin n → P) → ℝ) : Prop where
  bdd : Bdd Φ
  eq (z i) : ∃ C c, ∀ x, Φ (Function.update z i x) = exc (A x) C + c

variable {Φ : (Fin n → P) → ℝ} {l : Filter P}

theorem IsJoint.le [v.IsMean] (j : IsJoint A Φ) {z : Fin n → P} (h : ∀ i C, exc (A (z i)) C ≤ (v fun y => exc (A y) C) + ε) : Φ z ≤ v.pow n Φ + n * ε := by
  induction n with
  | zero => simp [Subsingleton.elim z Fin.elim0]
  | succ n ih =>
    induction z using Fin.consCases with | _ y z =>
    have b := j.bdd
    have k (x) := ih (Φ := fun z => Φ (Fin.cons x z)) (z := z) ⟨b.comp _, fun z i => by simpa only [Fin.cons_update] using j.eq _ _⟩ fun i => h i.succ
    obtain ⟨C, c, e⟩ := j.eq (Fin.cons y z) 0
    simp only [Fin.update_cons_zero] at e
    have := v.mono k (b.comp _) ((Weight.bdd_apply _ (b.comp _)).add (.const _))
    have h := h 0 C
    simp [e, Weight.pow_succ_apply] at this h ⊢; linarith

theorem Below.exists_le [v.IsMean] (h : Below l v A) (j : IsJoint A Φ) (e : 0 < ε) :
    ∀ᶠ G in l.smallSets, ∀ z : Fin n → P, (∀ i, z i ∈ G) → Φ z ≤ v.pow n Φ + ε :=
  let ⟨δ, d, lt⟩ := exists_pos_mul_lt e n
  eventually_smallSets.2 ⟨_, h δ d, fun _ s _ m => (j.le fun i => s (m i)).trans (by linarith)⟩

theorem Below.ae_le [v.IsMean] [w.IsMean] (h : Below w.ae v A) (j : IsJoint A Φ) (e : 0 < ε) : ∀ᶠ z in (w.pow n).ae, Φ z ≤ v.pow n Φ + ε :=
  let ⟨_, g, h⟩ := (h.exists_le j e).exists_mem_of_smallSets; (w.ae_pow g).mono h

theorem Below.mean_le [v.IsMean] [w.IsMean] (h : Below w.ae v A) (j : IsJoint A Φ) : w.pow n Φ ≤ v.pow n Φ := by
  simpa using (w.pow n).le_of_forall_pos (fun _ => h.ae_le j) j.bdd (.const _)

theorem Below.trans (h : Below l v A) (k : ∀ C, (v fun y => exc (A y) C) ≤ w fun y => exc (A y) C) : Below l w A :=
  fun ε e => (h ε e).mono fun _ h C => (h C).trans (by linarith [k C])

theorem Below.le [w.IsMean] (h : Below w.ae v A) (C) : (w fun y => exc (A y) C) ≤ v fun y => exc (A y) C := by
  simpa using w.le_of_forall_pos fun ε e => (h ε e).mono fun _ h => h C

theorem isJoint_common {r : ℝ} (h : ∀ x, rk (A x) = r) (n) : IsJoint A fun z : Fin n → P => -rk (common A z) where
  bdd := by fun_prop
  eq z i := ⟨(univ.erase i).inf fun j => A (z j), -r, fun x => by
    rw [common, excess_eq_rank_sub_rank_inf₂, h]
    conv_lhs => rw [← insert_erase (mem_univ i), inf_insert, inf_congr rfl fun j m => congrArg A (Function.update_of_ne (ne_of_mem_erase m) x z)]
    rw [Function.update_self]; ring⟩

theorem exists_test_of_ite (q : α → Prop) [DecidablePred q] (F : α → L.Sub Unit) (C : L.Sub (Σ _ : α, Unit)) :
    ∃ D c, ∀ B : α → L.Sub Unit, rk (Lin.Sub.sigma (fun a => if q a then B a else F a) ⊓ C) = rk (Lin.Sub.sigma B ⊓ D) + c := by
  obtain ⟨π, e⟩ : ∃ π : Mat (Σ _ : α, Unit) (Σ _ : α, Unit), ∀ x : _ → L.M, π.app x = fun a => if q a.1 then x a else 0 :=
    ⟨.of fun x a => if q a.1 then x a else 0, by simp⟩
  let Z (B : α → L.Sub Unit) := Lin.Sub.sigma (fun a => if q a then B a else F a) ⊓ C
  have k (B) : Z B = Z (fun _ => ⊤) ⊓ (Lin.Sub.sigma B).comap π := by
    rw [inf_right_comm]; refine congrArg (· ⊓ C) ?_
    ext x; simp only [Lin.Sub.mem_inf, Lin.Sub.mem_sigma, Lin.Sub.mem_comap, e, ← forall_and]
    refine forall_congr' fun a => ?_
    by_cases h : q a <;> simp [h, ← Pi.zero_def]
  refine ⟨(Z fun _ => ⊤).map π, rk (Z (fun _ => ⊤) ⊓ ker π), fun B => ?_⟩
  change rk (Z B) = _
  rw [k B, ← rk_exact π, add_comm]
  generalize Z _ = X, Lin.Sub.sigma B = Y
  clear e k
  congr 2 <;> ext <;> aesop

end RankTwoForms.Points.Stable
