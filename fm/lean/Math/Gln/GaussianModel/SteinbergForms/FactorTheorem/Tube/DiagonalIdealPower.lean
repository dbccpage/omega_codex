import Gln.GaussianModel.SteinbergForms.FactorTheorem.Koszul.PeakPower
import Gln.GaussianModel.SteinbergForms.FactorTheorem.Tube.CrossRatios
import Gln.GaussianModel.SteinbergForms.Lamination.LocalIdeals.PowerOfIdealSum

namespace SteinbergForms.Lam.Tube

open GaussianFoundations Maass RankTwoForms SteinbergRankThree.Half SteinbergRankThree.Lam SteinbergForms.Lam Factor Factor.Koszul Filter MeasureTheory Finset
open SteinbergRankThree (AdicField)
open scoped NNReal

noncomputable section

variable [SteinbergRankThree.Datum] {σ : Scale} {K : Lin} [Tensor K] [ValuedField K] [AdicField σ K] {m : ℕ} {P H ι : Type} [Leaf P] [TopologicalSpace H]
  [MeasureSpace H] [OpensMeasurableSpace H] {L : Cuts K P H} {𝕜 : Coef} {ρ : σ → H → P → ℝ≥0} {a b : P → ℝ≥0} {u : L.Fun} {η q : ℝ}
  {y x : P → Hs m} {c : Hs m} {n : σ → ℕ}

theorem peel (n : IsNef ρ) (ha : Nef 𝕜 a) (hb : Nef 𝕜 b) (p : 0 < η) (o : 0 ≤ q)
    (h : L.Le u fun i g z => ρ i g z * (a z ⊔ b z) ^ (2 * expo η i + expo q i)) :
    ∃ φ, (L.Le φ fun i g z => ρ i g z * (a z ⊔ b z) ^ (2 * expo η i) * b z ^ expo q i) ∧ u - φ ∈ L.vanishTo a η := by
  have N : IsNef fun (_ : σ) (_ : H) z => a z ⊔ b z := (ha.sup hb).isNef
  have e {c s : ℝ≥0} (l : c ≤ s) : s * (c / s) = c := mul_div_cancel_of_imp' fun e => by simpa [e] using l
  have C {c} (h : Nef 𝕜 c) (l : ∀ z, c z ≤ a z ⊔ b z) : IsSemiAfterTwist σ (fun z => a z ⊔ b z) fun (_ : H) z => c z / (a z ⊔ b z) :=
    have o (z) := div_le_one_of_le₀ (l z) (by simp)
    ⟨.of_bounded fun _ => ⟨1, fun z _ => o z⟩, fun _ => o, .of_nef (by simpa only [e (l _)] using h.isNef)⟩
  obtain ⟨φ, l, l'⟩ := (IsNefTimesTwistPower.of_nef n N (η + η + q)).skoda_two (t := q) (u := η) (C hb fun _ => le_sup_right) (C ha fun _ => le_sup_left)
    (by positivity) (by linarith) <| le_congr h <| ((scaledExponent_add p.le p.le).and (scaledExponent_add (add_pos p p).le o)).mono fun i ⟨s, t⟩ g z => by
      rw [mul_assoc, ← mul_pow, max_div_div_right (by simp), e (sup_comm ..).le, t, s, two_mul, sup_comm]
  refine ⟨φ, le_congr l ?_, _, n.1.mul (N.1.power (.expo (η + q))), le_congr l' ?_⟩
  · filter_upwards [scaledExponent_add p.le p.le, scaledExponent_add (add_pos p p).le o] with i s t g z
    rw [t, s, pow_add, mul_assoc, mul_assoc, ← mul_pow, e le_sup_right, two_mul, mul_assoc]
  · filter_upwards [scaledExponent_add (s := η + q) (by positivity) p.le] with i s g z
    rw [add_right_comm, s, pow_add, mul_assoc, mul_assoc, ← mul_pow, e le_sup_left, mul_assoc]

omit [OpensMeasurableSpace H] in
theorem vanishTo_le_gap (f : IsFn 𝕜 y) (n : Nef 𝕜 b) (l : ∀ z, a z ≤ ‖c.vec - (y z).vec‖₊ * b z) :
    L.vanishTo a η ≤ L.vanishTo (fun z => gap c (y z)) η :=
  Cuts.vanish_le (((((IsWeight.const (height c)).mul ((nef_height 𝕜).comp f).isWeight).pow (2 * m + 3)).mul n.isWeight).power (.expo η))
    fun _ => .of_forall fun i g _ z _ => by grw [← mul_pow, l, vec_sub_le_gap, mul_right_comm]

theorem height_eq_one {z : P} (h : z ∈ region P 0) : height z = 1 := le_antisymm (mem_region_iff_height.1 h) (by simp)

theorem vec_sub_le_height (h : c ∈ region _ 0) (y : Hs m) : ‖c.vec - y.vec‖₊ ≤ height y := pi_nnnorm_le_iff.2 fun i =>
  nnnorm_sub_le_of (by simp [Hs.nnnorm_vec_eq_one h]) (y.vec_le_height i)

theorem mem_of_vec_sub (h : c ∈ region _ 0) {y : Hs m} (l : ‖c.vec - y.vec‖₊ < 1) : y ∈ region _ 0 :=
  (mem_region_congr (spread_eq_one_of_lt (by simpa [height_eq_one h]))).1 h

theorem localise (N : IsNef ρ) (f : IsFn ⊥ y) (r : c ∈ region _ 0) (p : 0 < η) (k : IsCount n)
    (h : L.Le u fun i g z => ρ i g z * height (y z) ^ n i) :
    ∃ φ, (L.Le φ fun i g z => ρ i g z * height (y z) ^ (4 * expo η i)) ∧ u - φ ∈ L.vanishTo (fun z => gap c (y z)) η := by
  obtain ⟨𝕜, has⟩ := Coef.exists_subset (Set.finite_range c.vec)
  replace f := f.mono (bot_le (a := 𝕜))
  obtain ⟨M, k⟩ := k
  have t := (nef_height 𝕜).comp f
  obtain ⟨φ, l, v⟩ := peel (a := fun z => ‖c.vec - (y z).vec‖₊ * height (y z)) (q := M + 1) N
    ((nef_nnnorm fun i => (isFn_const (has ⟨i, rfl⟩)).sub ((Hs.isFn_vec i).comp f)).mul t) .one p (by positivity) <| le_congr h <| by
      filter_upwards [k, eventually_mul_lt_exponent (σ := σ) (lt_add_one (M : ℝ))] with i k l g z
      refine mul_le_mul_right (pow_le_pow ?_ le_sup_right (k.trans (le_add_left (mod_cast l.le)))) _
      obtain l | l := lt_or_ge ‖c.vec - (y z).vec‖₊ 1
      exacts [le_sup_of_le_right (height_eq_one (mem_of_vec_sub r l)).le, le_sup_of_le_left (by simpa)]
  refine ⟨φ, l.trans fun i g z => ?_, vanishTo_le_gap f t (fun _ => le_rfl) v⟩
  simp only [Pi.one_apply, one_pow, mul_one]
  grw [vec_sub_le_height r, sup_eq_left.2 (one_le_mul (by simp) (by simp))]; exact le_of_eq (by ring)

structure Spaced (c : ι → Hs m) : Prop where
  mem : ∀ k, c k ∈ region _ 0
  apart : Pairwise fun k l => ∀ i : Fin m, ‖(c k).vec i.castSucc - (c l).vec i.castSucc‖₊ = 1

variable [Fintype ι]

theorem separate (N : IsNef ρ) (f : IsFn ⊥ y) (f' : IsFn ⊥ x) {c : ι → Hs m} (s : Spaced c) (k) (p : 0 < η)
    (h : L.Le u fun i g z => ρ i g z * avoid 0 (y z) (x z) ^ ((Fintype.card ι - 1) * (3 * expo η i))) :
    ∃ φ, (L.Le φ fun i g z => ρ i g z * height (y z) ^ (2 * expo η i) * cross (y z) (x z) ^ ((Fintype.card ι - 1) * (3 * expo η i))) ∧
      u - φ ∈ L.vanishTo (fun z => gap (c k) (y z)) η ∧ ∀ l ≠ k, φ ∈ L.vanishTo (fun z => gap (c l) (y z)) η := by
  classical
  obtain ⟨𝕜, has⟩ := Coef.exists_subset (Set.finite_range fun p : ι × _ => (c p.1).vec p.2)
  replace f := f.mono (bot_le (a := 𝕜)); replace f' := f'.mono (bot_le (a := 𝕜))
  have e : #(univ.erase k) = Fintype.card ι - 1 := by simp
  generalize Fintype.card ι - 1 = n at *
  have A := nef_avoid (c := 0) f f' (by simp)
  have B (S : Finset ι) := Nef.prod (s := S) fun l _ => nef_avoid (c := ((c l).vec ·.castSucc)) f f' fun i => has ⟨(l, _), rfl⟩
  simp only [prod_fn] at B
  have A' : Nef 𝕜 fun z => ‖(c k).vec - (y z).vec‖₊ * avoid 0 (y z) (x z) ^ n :=
    (nef_nnnorm fun i => (isFn_const (has ⟨(k, i), rfl⟩)).sub ((Hs.isFn_vec i).comp f)).mul (A.pow n)
  obtain ⟨φ, l, v⟩ := peel N A' (B (univ.erase k)) p p.le <| h.trans fun i g z => by
    dsimp only; rw [pow_mul, ← add_one_mul]; refine mul_le_mul_right (pow_le_pow_left' ?_ _) _
    obtain l | l := le_or_gt 1 ‖(c k).vec - (y z).vec‖₊; · exact le_sup_of_le_left (le_mul_of_one_le_left' l)
    refine le_sup_of_le_right (e ▸ pow_card_le_prod _ _ _ fun j n => (avoid_le_mul _ _ fun i => ?_).trans (one_mul _).le)
    have a := s.apart (ne_of_mem_erase n).symm i
    have b := (nnnorm_neg _).trans_lt (((nnnorm_le_pi_nnnorm _ i.castSucc).trans_lt l).trans_eq a.symm)
    have := (IsUltrametricDist.nnnorm_add_eq_max_of_nnnorm_ne_nnnorm b.ne).trans ((max_eq_right b.le).trans a)
    simpa [Hs.nnnorm_vec_eq_one (mem_of_vec_sub (s.mem k) l)] using this.ge
  refine ⟨φ, l.trans fun i g z => ?_, vanishTo_le_gap f (A.pow n) (fun _ => le_rfl) v, fun j ne => ?_⟩
  · have := prod_le_pow_card (univ.erase k) _ _ fun l _ => avoid_le (c := ((c l).vec ·.castSucc)) (y z) (x z) fun i => (Hs.nnnorm_vec_eq_one (s.mem l) _).le
    dsimp only
    grw [this, e, vec_sub_le_height (s.mem k), avoid_le _ _ (by simp), sup_eq_left.2 (le_mul_of_one_le_left' (by simp))]; exact le_of_eq (by ring)
  refine vanishTo_le_gap f ((((nef_height 𝕜).comp f).mul A).mul (B ((univ.erase k).erase j))) (fun z => ?_)
    ⟨_, N.1.mul ((A'.sup (B _)).isWeight.power (by ordinary)), l⟩
  simp only [Pi.mul_apply, ← mul_assoc]
  rw [← mul_prod_erase _ _ (a := j) (by simpa)]
  refine mul_le_mul_left (avoid_le_mul _ _ fun i => ?_) _
  rw [← nnnorm_neg, neg_sub, mul_assoc]
  exact le_mul_of_le_of_one_le (nnnorm_le_pi_nnnorm ((c j).vec - (y z).vec) _) (by simpa [Pi.nnnorm_single] using (y z).le_height_mul_form (Pi.single i.castSucc 1))

variable (L) in
def box (Y : P → Fin 2 → Hs m) (c : Fin 2 → Hs m) (η : Fin 2 → ℝ) : L.Sub := L.boxIdeal (fun j z => gap (c j) (Y z j)) η

theorem step (N : IsNef ρ) {Y : P → Fin 2 → Hs m} (f : IsFn ⊥ Y) (f' : IsFn ⊥ x) {c : ι → Fin 2 → Hs m} (s : ∀ j, Spaced (c · j)) (k j)
    {η : Fin 2 → ℝ} (p : ∀ j, 0 < η j) (o : IsCount n)
    (h : L.Le u fun i g z => ρ i g z * (∏ j, height (Y z j)) ^ n i * cross (Y z j) (x z) ^ ((Fintype.card ι - 1) * (3 * expo (η j) i))) :
    ∃ φ, (L.Le φ fun i g z => ρ i g z * (∏ j, height (Y z j) ^ (6 * expo (η j) i)) * cross (Y z j) (x z) ^ ((Fintype.card ι - 1) * (3 * expo (η j) i))) ∧
      u - φ ∈ box L Y (c k) η ∧ ∀ l ≠ k, φ ∈ box L Y (c l) η := by
  have F (j) : IsFn ⊥ (Y · j) := (isFn_apply j).comp f
  have T (j) : IsNef fun (_ : σ) (_ : H) z => height (Y z j) := ((nef_height ⊥).comp (F j)).isNef
  have e (v : Fin 2 → ℝ≥0) : ∏ j, v j = v j * v (1 - j) := by fin_cases j <;> simp [mul_comm]
  have M (k j) := L.vanishTo_le_boxIdeal (fun j z => gap (c k j) (Y z j)) η j
  have C : IsCount fun i : σ => (Fintype.card ι - 1) * (3 * expo (η j) i) := by ordinary
  have A := N.mul ((nef_avoid (c := 0) (F j) f' (by simp)).isNef.power C)
  obtain ⟨u₁, l, v₁⟩ := localise (A.mul ((T j).power (o.add (C.const_mul 2)))) (F (1 - j)) ((s (1 - j)).mem k) (p (1 - j)) o <| h.trans fun i g z => by
    dsimp only; grw [e, cross_le]; exact le_of_eq (by ring)
  have A' := A.mul ((T (1 - j)).power ((IsCount.expo (η (1 - j))).const_mul 4))
  obtain ⟨u₂, l, v₂⟩ := localise A' (F j) ((s j).mem k) (p j) (o.add (C.const_mul 2)) (l.trans fun i g z => (mul_right_comm ..).le)
  obtain ⟨φ, l, v₃, v⟩ := separate ((N.mul ((T (1 - j)).power ((IsCount.expo (η (1 - j))).const_mul 4))).mul
    ((T j).power ((IsCount.expo (η j)).const_mul 4))) (F j) f' (s j) k (p j) (l.trans fun i g z => le_of_eq (by ring))
  refine ⟨φ, l.trans fun i g z => ?_, by simpa [box] using add_mem (add_mem (M k _ v₁) (M k _ v₂)) (M k _ v₃),
    fun l n => M l j (v l n)⟩
  exact (le_mul_of_one_le_right' (one_le_pow₀ (n := 2 * expo (η (1 - j)) i) (one_le_height (Y z (1 - j))))).trans_eq (by simp only [e]; ring)

end

end SteinbergForms.Lam.Tube
