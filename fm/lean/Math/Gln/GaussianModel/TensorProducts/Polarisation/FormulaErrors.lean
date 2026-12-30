import Gln.GaussianModel.TensorProducts.Polarisation.ProductDecomposition

noncomputable section
namespace GaussianTensorProducts.Polar
open Grand.Limit Finset MaxClosedConvexSet

variable {P A : Type} [Divisors P] {𝒦 : MaxClosedConvexSet P} {S G G' : Set P} {B B' K H ϑ U : P → ℝ} {Λ Q Q' δ δ' : ℝ} {W W' : P × ℝ → ℝ} {φ ψ : P → ℝ → ℝ → ℝ}
  {F F' : Set ((P → ℝ) × (P → ℝ))} {m : ℕ} {f g : (P → ℝ) → (P → ℝ) → Cls P} {y : Cls P}

variable (𝒦 S B Λ) in
structure AdmitsDominatedInputs (K : P → ℝ) : Prop where
  beside {u} : Dominates K u → 𝒦.Reach (2 * Λ) fun H _ => Beside H S u
  diff {u} : Dominates K u → (∀ p, |u p| ≤ B p) → 𝒦.Diff S Λ u

variable (𝒦 S B Λ) in
structure IsVar (W : P × ℝ → ℝ) : Prop extends IsHead 𝒦 S B Λ W where
  nonneg (x) : 0 ≤ W x

theorem IsVar.mono (h : IsVar 𝒦 S B Λ W) (l : Λ ≤ Q) : IsVar 𝒦 S B Q W := ⟨⟨h.diff.le l, h.le, h.zero⟩, h.2⟩

theorem IsVar.of_le (h : IsVar 𝒦 S B Λ W) (d : 𝒦.maps.Diff (Prod.fst ⁻¹' S) Q W') (z : ∀ x, 0 ≤ W' x) (l : ∀ x, W' x ≤ W x) : IsVar 𝒦 S B (Q + Λ) W' :=
  ⟨⟨d.clip h.diff z l h.zero, fun x => (abs_le_abs_of_nonneg (z x) (l x)).trans (h.le x), fun x m => ((l x).trans_eq (h.zero x m)).antisymm (z x)⟩, z⟩

theorem IsVar.null (h : IsVar 𝒦 S B Λ W) : IsVar 𝒦 S B Λ fun _ => 0 :=
  ⟨⟨.zero h.diff.1, fun x => by simpa using (abs_nonneg _).trans (h.le x), by simp⟩, by simp⟩

theorem errors_mono (b : ∀ p, B p ≤ B' p) (g : ∀ p ∈ G', p ∈ G ∨ B p ≤ δ' * majorant p) (d : δ ≤ δ') (f : F ⊆ F') : errors H B G δ F ⊆ errors H B' G' δ' F' := by
  have e (p : P) := mul_le_mul_of_nonneg_right d (majorant_pos p).le
  exact fun _ ⟨V, x, h, l, c⟩ => ⟨V, x, h, fun p => (l p).trans (b p), c.imp (.imp_left fun c p m => (g p m).elim (fun m => (c p m).trans (e p)) (l p).trans)
    fun ⟨a, m, s, c, q⟩ => ⟨a, f m, s, fun p m => (g p m).elim (fun m => by linarith [c p m, e p]) fun k => by linarith [l p, abs_nonneg (a.1 p)], q⟩⟩

theorem mul_mem_errors (u : Beside H S U) (z : ∀ p ∉ S, B p ≤ 0) : y ∈ errors H B G δ F → y * cl U ∈ errors H B G δ F
  | ⟨V, _, h, l, c⟩ => ⟨V, _, h.mul (u.shrink (T := V.support) fun p n => by_contra fun m => n (((l p).trans (z p m)).antisymm (h.1 p))).mem, l,
    c.imp (.imp_right fun e => by rw [e, mul_assoc]) fun ⟨a, m, s, c, e⟩ => ⟨a, m, s, c, by rw [e, mul_assoc]⟩⟩

variable (B K Q φ) in
structure IsFormula : Prop where
  nonneg : 0 ≤ Q
  zero (p) : φ p 0 0 = 0
  lipschitz (p s s' t t') : |φ p s s' - φ p t t'| ≤ Q * max |s - t| |s' - t'|
  diff {𝒦 : MaxClosedConvexSet P} {S : Set P} {Λ : ℝ} {W W' : P × ℝ → ℝ} : AdmitsDominatedInputs 𝒦 S B Λ K → IsVar 𝒦 S B Λ W → IsVar 𝒦 S B Λ W' →
    𝒦.maps.Diff .univ (Q * Λ) fun x => φ x.1 (W x) (W' x)

namespace IsFormula

theorem null (z : 0 ≤ Q) : IsFormula B K Q fun _ _ _ => 0 := ⟨z, by simp, fun _ _ _ _ _ => by simp; positivity, fun _ v _ => .zero (mul_nonneg z v.diff.1)⟩
theorem left : IsFormula B K 1 fun _ s _ => s := ⟨zero_le_one, by simp, by simp, fun _ v _ => by simpa using v.diff⟩

theorem swap (h : IsFormula B K Q φ) : IsFormula B K Q fun p s t => φ p t s :=
  ⟨h.1, h.2, fun _ _ _ _ _ => max_comm (α := ℝ) .. ▸ h.3 .., fun k v w => h.4 k w v⟩

theorem cut (d : Dominates K fun p => min (U p) (B p)) (z : ∀ p, 0 ≤ U p) (b : ∀ p, 0 ≤ B p) : IsFormula B K 3 fun p s _ => min s (U p) :=
  ⟨zero_le_three, by simpa, fun _ _ _ _ _ => by clear * -; grind, fun k v _ =>
    (((v.diff.on.min (k.diff d fun p => by rw [abs_of_nonneg (le_min (z p) (b p))]; simp).const).congr fun x _ => by
      rw [min_comm (U _), ← min_assoc, min_eq_left (le_of_abs_le (v.le x))]).clip v.diff (fun x => le_min (v.2 x) (z _)) (by simp) v.zero).le (by linarith)⟩

theorem add (a : IsFormula B K Q φ) (b : IsFormula B K Q' ψ) : IsFormula B K (Q + Q') fun p s t => φ p s t + ψ p s t :=
  ⟨add_nonneg a.1 b.1, by simp [a.2, b.2], fun _ _ _ _ _ => by grw [add_sub_add_comm, abs_add_le, a.3, b.3, add_mul], fun k v w => add_mul Q .. ▸ (a.4 k v w).add (b.4 k v w)⟩

theorem smul (a : IsFormula B K Q φ) (c : ℝ) : IsFormula B K (|c| * Q) fun p s t => c * φ p s t :=
  ⟨mul_nonneg (abs_nonneg c) a.1, by simp [a.2], fun _ _ _ _ _ => by grw [← mul_sub, abs_mul, a.3, mul_assoc], fun k v w => mul_assoc _ Q _ ▸ (a.4 k v w).smul c⟩

theorem le (a : IsFormula B K Q φ) (l : Q ≤ Q') : IsFormula B K Q' φ := by simpa using a.add (null (sub_nonneg.2 l))

theorem sum {s : Finset A} {φ : A → P → ℝ → ℝ → ℝ} (h : ∀ a ∈ s, IsFormula B K Q (φ a)) : IsFormula B K (#s * Q) fun p t t' => ∑ a ∈ s, φ a p t t' := by
  induction s using cons_induction with
  | empty => exact null (by simp)
  | cons a s _ ih => simp only [forall_mem_cons, card_cons, sum_cons] at h ⊢; exact (h.1.add (ih h.2)).le (by push_cast; linarith)

end IsFormula

variable (B K G ϑ δ F m Q f) in
def Certified : Prop := 0 ≤ Q ∧ ∀ {𝒦 : MaxClosedConvexSet P} [𝒦.Convex] {S Λ V V' W W' l}, AdmitsDominatedInputs 𝒦 S B Λ K →
  (∀ T ∈ [V, V', W, W'], IsVar 𝒦 S B Λ T ∧ ∀ x, x.1 ∈ G → T x ≤ ϑ x.1) → l.length = m → (∀ w ∈ l, IsFactor 𝒦 S B Λ w) →
  𝒦.Reach (Q * Λ) fun H θ => Sums (errors H (fun p => l.foldr (fun w => min |w (p, θ p)|) (max |V (p, θ p) - W (p, θ p)| |V' (p, θ p) - W' (p, θ p)|)) G δ F) Q
    ((f (fun p => V (p, θ p)) (fun p => V' (p, θ p)) - f (fun p => W (p, θ p)) fun p => W' (p, θ p)) * product θ l)

theorem le_foldr {l : List A} {f : A → ℝ} {v d : ℝ} : v ≤ l.foldr (fun w => min (f w)) d ↔ (∀ w ∈ l, v ≤ f w) ∧ v ≤ d := by
  induction l <;> simp [*, and_assoc]

namespace Certified

theorem null (z : 0 ≤ Q) : Certified G B K ϑ Q δ F m fun _ _ => 0 :=
  ⟨z, fun _ v _ _ => (Reach.convex (mul_nonneg z (v _ (.head _)).1.diff.1)).mono fun _ _ _ _ => by simpa using Sums.zero.le z⟩

theorem add (a : Certified G B K ϑ Q δ F m f) (b : Certified G B K ϑ Q' δ F m g) : Certified G B K ϑ (Q + Q') δ F m fun W W' => f W W' + g W W' :=
  ⟨add_nonneg a.1 b.1, fun k v n w => (((a.2 k v n w).and (b.2 k v n w)).le (add_mul ..).ge).mono fun _ _ _ h => (h.1.add h.2).congr (by ring)⟩

theorem le (a : Certified G B K ϑ Q δ F m f) (l : Q ≤ Q') : Certified G B K ϑ Q' δ F m f := by simpa using a.add (null (sub_nonneg.2 l))

theorem sum {s : Finset A} {f : A → _} (h : ∀ a ∈ s, Certified G B K ϑ Q δ F m (f a)) : Certified G B K ϑ (#s * Q) δ F m fun W W' => ∑ a ∈ s, f a W W' := by
  induction s using cons_induction with
  | empty => exact null (by simp)
  | cons a s _ ih => simp only [forall_mem_cons, card_cons, sum_cons] at h ⊢; exact (h.1.add (ih h.2)).le (by push_cast; linarith)

theorem smul (a : Certified G B K ϑ Q δ F m f) (c : ℂ) : Certified G B K ϑ (max 1 ‖c‖ * Q) δ F m fun W W' => c • f W W' :=
  have l := le_mul_of_one_le_left a.1 (le_max_left 1 ‖c‖)
  ⟨a.1.trans l, fun k v n w => ((a.2 k v n w).le (mul_le_mul_of_nonneg_right l (v _ (.head _)).1.diff.1)).mono fun _ _ _ h =>
    (h.smul (le_max_left ..) (le_max_right ..)).congr (by rw [← smul_sub, smul_mul_assoc])⟩

theorem congr (a : Certified G B K ϑ Q δ F m f) (e : ∀ W W', 0 ≤ W → 0 ≤ W' → f W W' = g W W') : Certified G B K ϑ Q δ F m g :=
  ⟨a.1, fun k v n w => (a.2 k v n w).mono fun _ _ _ h => by rwa [← e, ← e] <;> exact fun _ => (v _ (by simp)).1.2 _⟩

theorem mul (a : Certified G B K ϑ Q δ F m f) (d : Dominates K U) : Certified G B K ϑ (Q + 2) δ F m fun W W' => f W W' * cl U :=
  ⟨by linarith [a.1], fun k v n w => (((a.2 k v n w).and (k.beside d)).le (add_mul ..).ge).mono fun _ θ _ h =>
    ((h.1.le (l := Q + 2) (by simp)).mul_right fun _ => mul_mem_errors h.2 fun p m => (le_foldr.1 le_rfl).2.trans (by
      obtain ⟨a, b, c, d⟩ := by simpa using fun T t => (v T t).1.zero (p, θ p) m
      simp [a, b, c, d])).congr (by ring)⟩

end Certified

variable (P) in
theorem exists_term (k l m : ℕ) : ∃ C, ∀ {G : Set P} {B K ϑ δ F} {A : P → ℝ} {e : Cls P} {φ : Fin (k + 1) → _} {u : Fin l → P → ℝ}, (∀ j, IsFormula B K 1 (φ j)) →
    (∀ j, (∀ p, 0 ≤ u j p) ∧ Dominates K (u j) ∧ Dominates K fun p => min (u j p) (B p)) → ((∀ p, A p = 0) ∧ e = 1 ∨ ∃ Y, (A, Y) ∈ F ∧ Dominates K Y ∧ e = cl Y) →
    (∀ p ∈ G, ∀ s ∈ Set.Icc 0 (ϑ p), ∀ s' ∈ Set.Icc 0 (ϑ p), (∃ j, |φ j p s s'| ≤ |A p| + δ * majorant p) ∨ ∃ j, u j p ≤ |A p| + δ * majorant p) →
    Certified G B K ϑ C δ F m fun W W' => (∏ j, cl fun p => φ j p (W p) (W' p)) * (∏ j, cl (u j)) * e := by
  obtain ⟨C, one, heads⟩ := exists_reach_sums_product P (k + l + m)
  let s : Finset (Fin (k + 1) → Bool) := univ.erase fun _ => false
  have : 0 ≤ #s * C := by positivity
  refine ⟨10 * (#s * C) + 2, fun {G B K ϑ δ F A e φ u} f hu he small => ⟨by positivity, fun {𝒦} _ {S Λ V V' W W' w} host v n hw => ?_⟩⟩
  simp only [List.forall_mem_cons] at v
  have o := v.1.1.diff.1
  have b0 (p) : 0 ≤ B p := (abs_nonneg _).trans (v.1.1.le (p, 0))
  let d (x) := max |V x - W x| |V' x - W' x|
  let T (H θ : P → ℝ) : Set (Cls P) := {y | ∃ D x, IsDominatedProduct H D x ∧ (∀ p, D p ≤ w.foldr (fun w => min |w (p, θ p)|) (d (p, θ p))) ∧
    (∀ p ∈ G, D p ≤ |A p| + δ * majorant p) ∧ y = cl D * x}
  have side {U U'} {μ : _ → P × ℝ → ℝ} (a : IsVar 𝒦 S B Λ U ∧ ∀ x, x.1 ∈ G → U x ≤ ϑ x.1) (b : IsVar 𝒦 S B Λ U' ∧ ∀ x, x.1 ∈ G → U' x ≤ ϑ x.1)
      (dμ : ∀ j, 𝒦.maps.Diff .univ (4 * Λ) (μ j)) (mid : ∀ j x, letI t := φ j x.1 (U x) (U' x); |μ j x| ≤ |t| ∧ |t - μ j x| ≤ |t| ∧ |t - μ j x| ≤ d x) :
      𝒦.Reach (#s * (C * (5 * Λ))) fun H θ => Sums (T H θ) (#s * C)
        (((∏ j, cl fun p => φ j p (U (p, θ p)) (U' (p, θ p))) - ∏ j, cl fun p => μ j (p, θ p)) * ((∏ j, cl (u j)) * product θ w)) := by
    let χ (j) (t : Bool) (x : P × ℝ) := bif t then φ j x.1 (U x) (U' x) - μ j x else μ j x
    have le (j t x) : |χ j t x| ≤ |φ j x.1 (U x) (U' x)| := by cases t; exacts [(mid j x).1, (mid j x).2.1]
    have dχ (j t) : 𝒦.maps.Diff .univ (5 * Λ) (χ j t) := by
      cases t; exacts [(dμ j).le (by linarith), (((f j).diff host a.1 b.1).sub (dμ j)).le (by linarith)]
    refine (Reach.all (s := s) (C := fun g H θ => Sums (T H θ) C ((∏ j, cl fun p => χ j (g j) (p, θ p)) * ((∏ j, cl (u j)) * product θ w))) fun g mem => ?_).mono
      fun H θ _ h => (Sums.sum h).congr ?_
    rotate_left
    · rw [← sum_mul, sum_erase_eq_sub (mem_univ _), ← Fintype.prod_sum fun j t => cl fun p => χ j t (p, θ p)]
      simp [χ, cl_sub]
    obtain ⟨i, gi⟩ : ∃ i, g i = true := by simpa [s, funext_iff] using mem
    refine (heads (S := S) (B := B) (V := χ i (g i)) (l := .ofFn (fun j => χ (i.succAbove j) (g (i.succAbove j))) ++ .ofFn (fun j x => u j x.1) ++ w) (by simp [n, add_assoc])
      ⟨dχ _ _, fun x => (le ..).trans ?_, fun x m => by simpa [a.1.zero x m, b.1.zero x m, (f i).zero] using le i (g i) x⟩ ?_).mono fun H θ _ h => (h.mono ?_).congr ?_
    · exact le_trans (by simpa only [(f i).zero, sub_zero, one_mul] using (f i).3 x.1 (U x) (U' x) 0 0) (max_le (a.1.le x) (b.1.le x))
    · simp only [List.forall_mem_append, List.forall_mem_ofFn_iff]
      exact ⟨⟨fun _ => .of_diff (dχ ..), fun j => IsFactor.le ⟨host.beside (hu j).2.1, _, (host.diff (hu j).2.2 fun p => by
        rw [abs_of_nonneg (le_min ((hu j).1 p) (b0 p))]; simp).const, fun x => by unfold Grand.Limit.clip; have := b0 x.1; clear * - this; grind⟩ (by linarith)⟩,
        fun _ m => (hw _ m).le (by linarith)⟩
    · rintro _ ⟨D, x, h, l, rfl⟩
      simp only [List.forall_mem_cons, List.forall_mem_append, List.forall_mem_ofFn_iff] at l
      have all : ∀ j p, D p ≤ |χ j (g j) (p, θ p)| := (Fin.forall_iff_succAbove i).2 ⟨l.1, l.2.1.1⟩
      refine ⟨D, x, h, fun p => le_foldr.2 ⟨fun _ m => l.2.2 _ m p, (l.1 p).trans (gi ▸ (mid i _).2.2)⟩, fun p m => ?_, rfl⟩
      obtain ⟨j, q⟩ | ⟨j, q⟩ := small p m _ ⟨a.1.2 _, a.2 (p, θ p) m⟩ _ ⟨b.1.2 _, b.2 (p, θ p) m⟩
      exacts [(all j p).trans ((le ..).trans q), (l.2.1.2 j p).trans ((abs_of_nonneg ((hu j).1 p)).trans_le q)]
    · simp [Fin.prod_univ_succAbove _ i, mul_assoc]
  let a (j) (x : P × ℝ) := φ j x.1 (V x) (V' x)
  let b (j) (x : P × ℝ) := φ j x.1 (W x) (W' x)
  have dμ (j) : 𝒦.maps.Diff .univ (4 * Λ) fun x => max (min (a j x) (b j x)) 0 - max (-max (a j x) (b j x)) 0 :=
    have p := (f j).diff host v.1.1 v.2.1.1; have q := (f j).diff host v.2.2.1.1 v.2.2.2.1.1
    ((p.min q).pos.sub (p.max q).neg.pos).le (by linarith)
  have mid {a b d : ℝ} (h : |a - b| ≤ 1 * d) : letI μ := max (min a b) 0 - max (-max a b) 0
      (|μ| ≤ |a| ∧ |a - μ| ≤ |a| ∧ |a - μ| ≤ d) ∧ |μ| ≤ |b| ∧ |b - μ| ≤ |b| ∧ |b - μ| ≤ d := by clear * - h; grind (splits := 30)
  have last : 𝒦.Reach (2 * Λ) fun H _ => (∀ p, A p = 0) ∧ e = 1 ∨ ∃ Y, (A, Y) ∈ F ∧ Beside H S Y ∧ e = cl Y :=
    he.elim (fun h => (Reach.convex (by linarith)).mono fun _ _ _ _ => .inl h) fun ⟨Y, m, d, e⟩ => (host.beside d).mono fun _ _ _ b => .inr ⟨Y, m, b, e⟩
  refine (((((side v.1 v.2.1 dμ fun j x => (mid ((f j).3 ..)).1).and (side v.2.2.1 v.2.2.2.1 dμ fun j x => (mid ((f j).3 ..)).2)).and last).le
    (by linarith))).mono fun H θ _ ⟨⟨p, q⟩, r⟩ => (((p.sub q).mul_right (y := e) ?_).le (by linarith)).congr (by ring)
  rintro _ ⟨D, x, h, l, c, rfl⟩
  refine ⟨D, x, h, l, r.imp (fun ⟨z, e⟩ => ⟨by simpa [z] using c, by rw [e, mul_one]⟩) fun ⟨Y, m, b, e⟩ => ⟨_, m, b.shrink fun p n => by_contra fun m => n ?_, c, by rw [e]; ring⟩⟩
  exact le_antisymm (by simpa [d, v.1.1.zero (p, θ p) m, v.2.1.1.zero (p, θ p) m, v.2.2.1.1.zero (p, θ p) m, v.2.2.2.1.1.zero (p, θ p) m] using (le_foldr.1 (l p)).2) (h.1 p)

end GaussianTensorProducts.Polar
