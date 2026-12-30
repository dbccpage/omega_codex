import Gln.GaussianModel.Foundations.Cube.RingAction
import Gln.GaussianModel.MaassForms.HardSubspace.CompatibleFlags

noncomputable section
namespace Maass.HardSubspace₂.View
open GaussianFoundations GaussianFoundations.Cube Lin.Sub Matrix
variable {L : Lin} {A R s ι κ : Type} [Ring A] [Ring R] [Fintype s] [DecidableEq s] [Fintype ι] [Fintype κ]

section
variable [Ranked L]

variable (κ) in
def powers : GaussianFoundations.Flag.Map (L.Sub Unit) (L.Sub κ) :=
  .ofScale (pow κ) (fun _ _ h _ m => mem_pow.2 fun i => h (mem_pow.1 m i)) (by ext; simp) _ rk_pow

theorem meanOn_eq {y : GaussianFoundations.Flag (L.Sub ι)} {C : ℝ} (h : 0 ≤ C) (top : y (-C) = ⊤) (bot : y C = ⊥) (Z) :
    y.meanOn Z = (∫ a in -C..C, rk (y a ⊓ Z)) - C * rk Z := by
  rw [Flag.meanOn, ← intervalIntegral.integral_eq_integral_of_support_subset (a := -C) (b := C),
    intervalIntegral.integral_sub (Antitone.intervalIntegrable fun _ _ _ => rk_mono (by gcongr))
      (Antitone.intervalIntegrable fun _ _ _ => by have := rk_nonneg Z; grind)]
  · congr 1; exact (intervalIntegral.integral_indicator (f := fun _ => rk Z) ⟨neg_nonpos.2 h, h⟩).trans (by simp)
  refine fun t n => ⟨lt_of_not_ge fun l => n ?_, le_of_not_gt fun l => n ?_⟩
  · simp [top_unique (top ▸ y.antitone l), l.trans (neg_nonpos.2 h)]
  · simp [bot_unique (bot ▸ y.antitone l.le), (h.trans_lt l).not_ge]

theorem meanOn_powers {P : Class L} {y : GaussianFoundations.Flag (L.Sub Unit)} (h : ∀ Z, P Z → y.meanOn Z ≤ 0) {Z : L.Sub κ} (p : P Z) :
    (y.map (powers κ)).meanOn Z ≤ 0 := by
  classical
  obtain ⟨t, ht⟩ : ∃ t : Finset κ, ∀ x ∈ Z, ∀ k ∉ t, x k = 0 := ⟨.univ, by simp⟩
  induction t using Finset.induction generalizing Z with
  | empty => simp [show Z = ⊥ from bot_unique fun x m => mem_bot.2 (funext fun k => ht x m k (by simp))]
  | insert k t _ ih =>
    let f : Mat κ Unit := .pull fun _ => k
    refine ((Flag.integrates_meanOn ..).le (((y.map (powers κ)).integrates_meanOn (Z ⊓ ker f)).add (y.integrates_meanOn (Z.map f))) fun a => ?_).trans
      (add_nonpos (ih (by in_class) fun x m j n => ?_) (h _ (P.map p)))
    · have := rk_mono (show ((y a).pow κ ⊓ Z).map f ≤ y a ⊓ Z.map f from Lin.Sub.map_le_iff.2 fun x m => ⟨by simpa [f] using mem_pow.1 m.1 k, x, m.2, rfl⟩)
      have e := rk_exact f ((y a).pow κ ⊓ Z)
      rw [inf_assoc] at e
      rw [show y.map (powers κ) a = (y a).pow κ from rfl]; split <;> linarith [rk_exact f Z]
    obtain rfl | e := eq_or_ne j k
    exacts [by simpa [f, funext_iff] using (mem_inf.1 m).2, ht x m.1 j (by simp [e, n])]

theorem rk_image_eq [Module R L.M] [Acts R L] {f : Matrix ι κ R} (h : Function.Injective (act (M := L.M) f)) (X : L.Sub κ) : rk (image f X) = rk X := by
  rw [← rk_kernel_add_image f X, show kernel f = (⊥ : L.Sub κ) by ext; simp [map_eq_zero_iff _ h]]; simp

end

theorem class_image [Module R L.M] [Acts R L] (P : Class L) {f : Matrix ι κ R} {X : L.Sub κ} (p : P X)
    (h : ∀ i k, ∃ G : L.Sub (Unit ⊕ Unit), (∀ x, x ∈ G ↔ f i k • x (.inl ()) = x (.inr ())) ∧ P G) : P (image f X) := by
  choose G hG q using h
  suffices image f X = (X.comap .fst ⊓ inter fun p : ι × κ => (G p.1 p.2).comap (.pull (Sum.elim (fun _ => .inl p.2) fun _ => .inr p))).map
      (.of fun x i => ∑ k, x (.inr (i, k))) by rw [this]; in_class
  ext y; rw [mem_image, Lin.Sub.mem_map]; constructor
  · rintro ⟨x, h, rfl⟩; exact ⟨Sum.elim x fun p => f p.1 p.2 • x p.2, by simpa [hG] using h, by ext; simp [act_apply]⟩
  · rintro ⟨x, h, rfl⟩; simp [hG] at h; exact ⟨_, h.1, by ext; simp [act_apply, h.2]⟩

variable [Module (Matrix s s A) L.M]

variable (A s) in
def exchange : Matrix s s (Matrix s s A) := .of fun i k => single k i 1

theorem single_smul_exchange (i j k : s) (x : s → L.M) :
    single i j (1 : A) • act (exchange A s) x k = single i k (1 : A) • x j := by
  rw [act_apply, Finset.smul_sum, Finset.sum_eq_single j] <;> simp +contextual [exchange, smul_smul, Ne.symm]

theorem exchange_exchange : Function.Involutive (act (M := L.M) (exchange A s)) := fun x => funext fun i =>
  (Finset.sum_congr rfl fun k _ => single_smul_exchange k i k x).trans (by rw [← Finset.sum_smul, sum_single_one, one_smul])

variable [Acts (Matrix s s A) L] {X Y : L.Sub Unit}

variable (A s) in
def turn (X : L.Sub Unit) : L.Sub s := image (exchange A s) (X.pow s)

theorem mem_turn {x} : x ∈ turn A s X ↔ ∀ k, (fun _ => act (exchange A s) x k) ∈ X := by
  simp [turn, (exchange_exchange (A := A) (s := s) (L := L)).eq_iff]

theorem single_mem_turn (i j : s) {x} (h : x ∈ turn A s X) : single i j (1 : A) • x ∈ turn A s X := by
  refine mem_turn.2 fun k => ?_
  obtain rfl | n := eq_or_ne k i
  · simpa [act_apply, exchange, smul_smul] using mem_turn.1 h j
  · simp [act_apply, exchange, smul_smul, n, ← Pi.zero_def]

theorem scalar_mem_turn {a : A} (l : ∀ x ∈ X, scalar s a • x ∈ X) {x} (h : x ∈ turn A s X) : scalar s a • x ∈ turn A s X := by
  refine mem_turn.2 fun k => ?_
  convert l _ (mem_turn.1 h k) using 2
  simp only [act_apply, Pi.smul_apply, Finset.smul_sum, smul_smul]
  congr! 2; ext; simp [exchange, single_apply]

theorem letter_mem_turn {g : Matrix s s ℤ} (l : ∀ x ∈ X, g.map (Int.cast : ℤ → A) • x ∈ Y) {x} (h : x ∈ turn A s X) :
    (fun i => ∑ j, g i j • x j) ∈ turn A s Y := by
  refine mem_turn.2 fun k => ?_
  convert l _ (mem_turn.1 h k) using 2
  simp only [act_apply, Pi.smul_apply, Finset.smul_sum, smul_smul]
  rw [Finset.sum_comm]; congr! 1 with j
  simp only [smul_comm (exchange A s k _), ← smul_assoc, ← Finset.sum_smul]
  congr 1; ext; simp [exchange, single_apply, mul_apply, Matrix.sum_apply, ite_and, -zsmul_eq_mul]

variable [Ranked L]

theorem rk_turn (X : L.Sub Unit) : rk (turn A s X) = Nat.card s * rk X := (rk_image_eq exchange_exchange.injective _).trans (rk_pow _)

variable (A s) in
def turning : GaussianFoundations.Flag.Map (L.Sub Unit) (L.Sub s) :=
  .ofScale (turn A s) (fun _ _ h _ m => mem_turn.2 fun i => h (mem_turn.1 m i)) (by ext; simp [mem_turn]) _ rk_turn

theorem rk_right_inf_left : rk ((turn A s X).right s ⊓ (turn A s Y).left s) ≤ rk (X.pow (s × s) ⊓ (turn A s Y).left s) := by
  let τ : Matrix (s × s) (s × s) (Matrix s s A) := .of fun p q => if p.1 = q.1 then exchange A s p.2 q.2 else 0
  have e (x : s × s → L.M) p : act τ x p = act (exchange A s) (fun k => x (p.1, k)) p.2 := by simp [τ, act_apply, Fintype.sum_prod_type]
  have i : Function.Involutive (act (M := L.M) τ) := fun x => funext fun p => by simp only [e]; exact congrFun (exchange_exchange _) _
  rw [← rk_image_eq i.injective]; refine rk_mono ?_
  rintro _ ⟨x, h, rfl⟩
  refine mem_inf.2 ⟨mem_pow.2 fun p => e x p ▸ mem_turn.1 (mem_right.1 h.1 _) _, mem_left.2 fun k => ?_⟩
  convert sum_mem (t := .univ) fun j _ => single_mem_turn j k (mem_left.1 h.2 j)
  rw [e]; simp [act_apply, exchange]

theorem far_turning [Nonempty s] {P : Class L} {y : GaussianFoundations.Flag (L.Sub Unit)} (h : ∀ Z, P Z → y.meanOn Z ≤ 0) (p : ∀ t, P (turn A s (y t)))
    (mean : y.mean = 0) : 2 * ‖y‖ ^ 2 ≤ displacement (y.map (turning A s)) unimodular_swap ^ 2 := by
  have n : (0 : ℝ) < Nat.card (s × s) := mod_cast Nat.card_pos
  have a : ((repeats (L := L) s).comp (turning A s)).Scales (Nat.card (s × s)) := 
    ⟨n, fun X => (rk_right (turn A s X)).trans (by simp [rk_turn, mul_assoc])⟩
  have b : (Unimodular.map (L := L) (unimodular_swap (ι := s))).IsSpec := ⟨fun _ => rk_map_eq fun _ _ e => (unimodular_swap _).1 (e.trans (map_zero _).symm)⟩
  rw [displacement, div_pow, Real.sq_sqrt n.le, le_div_iff₀ n, Flag.d2_sq, b.norm, y.map_map, a.norm_sq]
  suffices (y.map ((repeats s).comp (turning A s))).pair ((y.map ((repeats s).comp (turning A s))).map unimodular_swap.map) ≤ 0 by linarith
  refine (Flag.integrates_pair ..).le .zero fun t => ?_
  have e : (y.map ((repeats s).comp (turning A s))).map unimodular_swap.map t = (turn A s (y t)).left s := Lin.Sub.ext fun x =>
    ⟨by rintro ⟨x, h, rfl⟩; simpa using (mem_right (X := turn A s (y t))).1 h, fun h => ⟨fun p => x p.swap, mem_right.2 (mem_left.1 h), by simp⟩⟩
  rw [a.mean, mean, mul_zero, ite_self, sub_zero, e]
  exact ((Flag.integrates_meanOn ..).le (Flag.integrates_meanOn ..) fun _ => sub_le_sub_right rk_right_inf_left _).trans (meanOn_powers h (P.left (p t)))

end Maass.HardSubspace₂.View
