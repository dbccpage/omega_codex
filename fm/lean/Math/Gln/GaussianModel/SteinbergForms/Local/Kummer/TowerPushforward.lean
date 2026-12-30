import Gln.GaussianModel.SteinbergForms.Local.Kummer.ChangeOfBasis
import Gln.GaussianModel.SteinbergForms.Local.Kummer.AnalyticTrace
import Mathlib.MeasureTheory.Group.Integral

noncomputable section

namespace SteinbergForms.Local.Kummer

open GaussianFoundations Maass RankTwoForms SteinbergRankThree SteinbergRankThree.Half Filter Matrix Topology Lengths MeasureTheory
open SteinbergRankThree.Datum (ℓ)
open SteinbergForms.Leaf (Shtuka)
open Fintype (card)
open scoped Kronecker

variable [SteinbergRankThree.Datum] {σ : Scale} {K : Lin} [Tensor K] [ValuedField K] [AdicField σ K] {n a k : ℕ} {𝕜 : Coef} {z : Shtuka Cl n} {δ ε t : ℝ}
  {w : Fin n ⊕ Fin n → Cl}

theorem mean_shift (τ : Shtuka Cl n → ℝ) (b) : mean a τ (shift a z b) = mean a τ z := by
  simpa only [mean, shift_shift] using integral_add_left_eq_self (fun b => τ (shift a z b)) b

theorem Over.mean_eq {y} (h : Over a w z) (k : Over a w y) (τ) : mean a τ y = mean a τ z := let ⟨b, e⟩ := h.eq_shift k; e ▸ mean_shift τ b

theorem continuous_of_level {f : Deck n → ℝ} (h : ∀ b c, down k c = 0 → f (b + c) = f b) : Continuous f :=
  IsLocallyConstant.continuous <| (IsLocallyConstant.iff_eventually_eq f).2 fun b => by
    have t (i j : Fin n) := (Continuous.tendsto' (f := fun c : Deck n => ‖((c - b) i j / ℓ ^ k : ℚ_[ℓ])‖)
      ((continuous_subtype_val.comp (by fun_prop)).div_const _).norm b 0 (by simp)).eventually_le_const one_pos
    exact (eventually_all.2 fun i => eventually_all.2 (t i)).mono fun c l => by simpa using h b _ (down_eq_zero.2 l)

theorem integrable_of {f : Deck n → ℝ} (h : Continuous f) : Integrable f (haar n) := h.integrable_of_hasCompactSupport (.of_compactSpace f)

theorem integral_of_level {f : Deck n → ℝ} (h : ∀ b c, down k c = 0 → f (b + c) = f b) : card (Sheet n k) * ∫ b, f b ∂haar n = ∑ q : Sheet n k, f (up q) := by
  have := integral_finsetSum .univ fun (q : Sheet n k) _ => (integrable_of (continuous_of_level h)).comp_add_right (up q)
  simp only [sum_up h, integral_add_right_eq_self] at this
  simpa using this.symm

theorem eventually_generator {f} (h : f ∈ generators n a) (b : z ∈ box n a) : ∀ᶠ 𝕜 : Coef in atTop, ∀ᶠ y in near z ⊓ 𝓟 {y | ∀ i j, y.log i j ∈ 𝕜}, f y ∈ 𝕜.int :=
  (eventually_field h.1.choose_spec z).mono fun _ k => eventually_inf_principal.2 ((k.and (box_mem_near b)).mono fun y k m => ⟨k.1 m, h.2 y k.2⟩)

theorem tendsto_sheet (b) : Tendsto (shift a · b) (near z ⊓ 𝓟 {y | ∀ i j, y.log i j ∈ 𝕜}) (near (shift a z b) ⊓ 𝓟 {y | ∀ i j, y.log i j ∈ 𝕜}) :=
  (tendsto_shift tendsto_id tendsto_const_nhds).inf (by simp)

theorem monomial_mem (c : Deck n) : monomial a k c ∈ generators n a := ⟨⟨⊥, Algebra.subset_adjoin (.inl ⟨_, rfl⟩)⟩, by simp⟩

theorem sheets_mul : (of fun q e : Sheet n k => monomial a k (up e) (shift a z (up q))) * (of fun e q : Sheet n k => monomial a k (-up e) (shift a z (up q))) =
    (card (Sheet n k) : Cl) • 1 := by
  ext q p
  have (e : Sheet n k) : monomial a k (up e) (shift a z (up q)) * monomial a k (-up e) (shift a z (up p)) = pairing k (up q - up p) (up e) := by
    rw [show shift a z (up q) = shift a (shift a z (up p)) (up q - up p) by simp, monomial_shift, mul_right_comm, ← monomial_add, pairing_comm]; simp
  simp [Matrix.mul_apply, this, sum_pairing, sub_eq_zero, Matrix.one_apply]

namespace Stage

variable (P : Stage σ K (box n a) (generators n a))

theorem exists_level : ∃ k 𝕜, ∀ j i u v, ∃ f ∈ tame n a k 𝕜, (box n a).EqOn (P.mat · j i u v) f := by
  choose s 𝕜 g h using P.poly
  obtain ⟨k, t⟩ := (eventually_all.2 fun j => (s j).eventually_all.2 fun f m => eventually_tame (a := a) (g j m).1.choose_spec).exists
  refine ⟨k, (eventually_all.2 fun j => (eventually_ge_atTop (𝕜 j)).and ((s j).eventually_all.2 (t j))).exists.imp fun _ t j i u v => ?_⟩
  exact (h j i u v).imp fun f h => ⟨ring_le.2 ⟨fun _ m => const_tame ((t j).1 m.1), (t j).2⟩ h.1, h.2⟩

theorem test_level (h : ∀ j i u v, ∃ f ∈ tame n a k 𝕜, (box n a).EqOn (P.mat · j i u v) f) (m : z ∈ box n a) (δ) (b c) (e : down k c = 0) :
    P.test δ (shift a z (b + c)) = P.test δ (shift a z b) := by
  unfold test; congr 1; ext j i u v
  obtain ⟨f, t, h⟩ := h j i u v
  exact (h (shift_mem m _)).trans (.trans (shift_shift b c ▸ t.1 _ c e) (h (shift_mem m _)).symm)

theorem continuous_test (m : z ∈ box n a) (δ) : Continuous fun b => P.test δ (shift a z b) :=
  let ⟨_, _, h⟩ := P.exists_level; continuous_of_level (P.test_level h m δ)

theorem eventually_entries (b : z ∈ box n a) : ∀ᶠ 𝕜 : Coef in atTop, ∀ᶠ y in near z ⊓ 𝓟 {y | ∀ i j, y.log i j ∈ 𝕜}, ∀ j i, Entries 𝕜.int (P.mat y j i) := by
  simp only [eventually_all (ι := P.J)]
  intro j
  obtain ⟨s, 𝕜, g, h⟩ := P.poly j
  filter_upwards [eventually_ge_atTop 𝕜, s.eventually_all.2 fun f m => eventually_generator (g m) b] with 𝕜' l e
  filter_upwards [s.eventually_all.2 e, mem_inf_of_left (box_mem_near b)] with y e b i u v
  obtain ⟨f, r, h⟩ := h i u v
  exact Set.mem_of_eq_of_mem (h b) (ring_int r l e)

def Pushes (k : ℕ) (A : ∀ j, PolyMat σ (Fin n ⊕ Fin n) (fun i => Sheet n k × P.Row j i) fun i => Sheet n k × P.Col i) : Prop :=
  ∀ j i u v (s : Pair n a), ‖∑ q : Sheet n k, monomial a k (-up u.1 + up v.1) (shift a s.z (up q)) * P.mat (shift a s.z (up q)) j i u.2 v.2 - (A j).eval s.w i u v‖ ≤ small P.depth i

variable {P}

theorem Pushes.thick {A} (p : P.Pushes k A) (m : t ∈ Set.Ioc 0 P.depth) (h) (s : ℕ → Pair n a) (x : ∀ c j i, Entries 𝕜.int ((A j).eval (s c).w i))
    (y : ∀ (q : Sheet n k) c j i, Entries 𝕜.int (P.mat (shift a (s c).z (up q)) j i))
    (z : ∀ c (q e : Sheet n k), monomial a k (up e) (shift a (s c).z (up q)) ∈ 𝕜.int ∧ monomial a k (-up e) (shift a (s c).z (up q)) ∈ 𝕜.int) :
    card (Sheet n k) * thick P.mark h (fun c j => (A j).eval (s c).w) t = ∑ q : Sheet n k, thick P.mark h (fun c => P.mat (shift a (s c).z (up q))) t := by
  have _ (i) := Classical.decEq (P.Col i)
  have key (c j i v) := approxAnnihilates_blocks_of_conj (A := (A j).eval (s c).w i) (m := fun q => P.mat (shift a (s c).z (up q)) j i) (v := v) (small_gt t i).le
    (Nat.cast_ne_zero.2 Fintype.card_ne_zero) (fun _ _ => (norm_monomial _).le) (fun _ _ => (norm_monomial _).le) (sheets_mul (a := a) (z := (s c).z)) fun u v => by
      rw [norm_sub_rev]; simpa only [monomial_add, of_apply] using (p j i u v (s c)).trans (small_le_small m.2 i)
  rw [← thick_blocks P.mark h y]; congr 1
  have y (c j i) := entries_blocks (y · c j i)
  exact (thick_le P.mark h m.1 y x (fun c i u v => mul_mem (z c u.1 v.1).1 (Entries.one u.2 v.2)) fun c j i v n d => ((key c j i v n).1 d).mono (one_mul _).ge).antisymm
    (thick_le P.mark h m.1 x y (fun c i u v => mul_mem (z c v.1 u.1).2 (Entries.one u.2 v.2)) fun c j i v n => (key c j i v n).2)

theorem Pushes.steady {A} (p : P.Pushes k A) (i : ∀ j, (A j).IsInt) (m : t ∈ Set.Ioc 0 P.depth) (l : ∀ v, ‖w v‖ < 1) (o : Over a w z) {T}
    (e : card (Sheet n k) * T = ∑ q : Sheet n k, Local.test (P.mat (shift a z (up q))) P.mark t) :
    ∀ᶠ 𝕜 : Coef in atTop, Lengths.Steady P.mark (fun w j => (A j).eval w) t (𝓝[{w | ∀ v, w v ∈ 𝕜}] w) T := by
  have b (q : Sheet n k) := shift_mem o.mem (up q)
  have g (f : Sheet n k → Deck n) := eventually_all.2 fun q => eventually_all.2 fun e => eventually_generator (monomial_mem (k := k) (f e)) (b q)
  filter_upwards [eventually_all.2 fun j => (i j).eventually, eventually_all.2 fun v => Coef.eventually_mem (w v),
    eventually_all.2 fun q => P.eventually_entries (b q), g up, g (-up ·)] with 𝕜 i kw x g g' ε ε0
  have f {w} {z : Shtuka Cl n} (o : Over a w z) (h : ∀ v, w v ∈ 𝕜) (i j) : z.log i j ∈ 𝕜 :=
    o.log i j ▸ mul_mem (div_mem (pow_mem (natCast_mem ..) _) (pow_mem (natCast_mem ..) _)) (mul_mem (h _) (h _))
  choose U u s using fun q => steady_of_slow (o := shift a z (up q)) P.mark
    (fun j => ((P.slow j _ (b q)).mono m.2).comp (f := id) (inf_le_left.trans (le_inf le_rfl (le_principal_iff.2 (box_mem_near (b q))))))
    (le_inf (pure_le_near _) (by simpa using f o kw)) (x q) m.1 ε ε0
  have u := eventually_inf_principal.1 (eventually_all.2 fun q => (tendsto_sheet (up q)).eventually
    ((x q).and ((eventually_all.2 fun e => (g q e).and (g' q e)).and (u q))))
  refine ⟨_, (eventually_int l 𝕜).and (nhdsWithin_le_nhds (o.eventually u)), fun h y r => ?_⟩
  choose r z u o using r
  have u (c) := u c (f (o c) fun v => (r c v).1)
  have := p.thick m h (fun c => ⟨y c, z c, fun v => (r c v).2, o c⟩) (fun c j _ _ _ => MvPolynomial.eval_mem (fun _ _ => i ..) (r c))
    (fun q c => (u c q).1) fun c q => (u c q).2.1
  rw [← mul_le_mul_iff_right₀ (Nat.cast_pos.2 (Fintype.card_pos (α := Sheet n k))), ← Nat.abs_cast (card _), ← abs_mul, mul_sub, this, e, ← Finset.sum_sub_distrib,
    Nat.abs_cast, ← nsmul_eq_mul]
  exact (Finset.abs_sum_le_sum_abs ..).trans (Finset.sum_le_card_nsmul _ _ _ fun q _ => s q h _ fun c => (u c q).2.2)

variable (P) in
theorem isTest {Z : (Fin n ⊕ Fin n → Cl) → Shtuka Cl n} (o : ∀ w, (∀ v, ‖w v‖ < 1) → Over a w (Z w)) :
    Lengths.IsTest K P.depth fun w t => mean a (P.test (t / P.depth)) (Z w) := by
  obtain ⟨k, 𝕜, h⟩ := P.exists_level
  obtain ⟨A, i, p⟩ : ∃ A, (∀ j, PolyMat.IsInt (A j)) ∧ P.Pushes k A := by
    choose f t e using h
    choose A x d using fun j i (u : Sheet n k × P.Row j i) (v : Sheet n k × P.Col i) => exists_trace (t j i u.2 v.2)
      (fun z b => e j i _ _ b ▸ entry_le ((P.poly j).isInt .base b) ..) (-up u.1 + up v.1) (small_gt P.depth i)
    exact ⟨A, fun j => ⟨𝕜, x j⟩, fun j i u v s => by have := d j i u v s; simp only [← e j i u.2 v.2 (shift_mem s.lies.mem _)] at this; exact this⟩
  refine ⟨P.J, inferInstance, _, _, inferInstance, inferInstance, A, P.mark, i, fun w l t m => p.steady i m l (o w l) ?_⟩
  exact (integral_of_level (P.test_level h (o w l).mem _)).trans (by simp only [test, div_mul_cancel₀ _ P.depth_pos.ne'])

end Stage

variable (K a) in
theorem hadamard_mean {x η : Fin n ⊕ Fin n → Cl} (hx : ∀ v, ‖x v‖ < 1) (hw : ∀ v, ‖w v‖ < 1) (hη : ∀ v, ‖η v‖ < 1) (z : ∀ v, η v ≠ 0) (p : 0 < ε) :
    ∃ δ ∈ Set.Ioc 0 1, ∀ (P : Stage σ K (box n a) (generators n a)) {B},
      (∀ (b : _ → ℤ_[ℓ]) z, Over a (fun v => w v + (b v : ℚ_[ℓ]) • η v) z → mean a (P.test 1) z ≤ B) → ∀ z, Over a x z → mean a (P.test δ) z ≤ B + ε := by
  have : Nonempty (Shtuka Cl n) := ⟨.torsion Cl 0⟩
  choose! Z o using fun (w : Fin n ⊕ Fin n → Cl) (l : ∀ v, ‖w v‖ < 1) => exists_over a fun v => (l v).le
  obtain ⟨δ, d, h⟩ := hadamard_steady K hx hw hη z p
  refine ⟨δ, d, fun P B l z m => ?_⟩
  simpa only [mul_div_cancel_right₀ _ P.depth_pos.ne', m.mean_eq (o x hx)] using h (B := B) P.depth_pos (P.isTest o) fun b => by
    simpa only [div_self P.depth_pos.ne'] using l b _ (o _ fun v => line_lt (hw v) (hη v) _)

end SteinbergForms.Local.Kummer
