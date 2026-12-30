import Gln.GaussianModel.RankTwo.HybridCorrelationCriterion.Tower.BallIntersectionNumbers
import Gln.GaussianModel.SteinbergRankThree.Descent.Tower.Construction.Existence.ProductBalls.Nagata
import Gln.GaussianModel.SteinbergRankThree.Descent.Tower.Construction.Existence.Sections.Defs

noncomputable section
namespace RankTwoForms.Hybrid
open GaussianFoundations GaussianFoundations.Galois Maass Multi Filter Finset Surf
open scoped Nat
variable {A L : Multi} {n q : ℕ} [NeZero n] {u : ℕ → ℕ} {α : Type} {f : A.Hom L} {l : α → Fin n} {m : α → ℝ} {e : α → NS (L.scaled u n)}

namespace Origins₃
variable {O : Origins₃ A} {B : Ball} (h : O.Small B) (pos : ∀ i, 0 < u i) (top : Tendsto u (hyperfilter ℕ) atTop)
include pos top

theorem degree_sum {x : ∀ j : Fin n, (A.S j).SystemClass₂} (nef : ∀ j, Nef (x j)) {s : Finset (Fin n)} {j} (k : j ∉ s) (i) :
    NS.degree (j, i) (∑ j ∈ s, A.pullback u j (x j)) = 0 :=
  (map_sum ..).trans <| sum_eq_zero fun _ _ => by rw [degree_pullback pos top _ (nef _), ite_eq_right (by grind)]

include h

theorem Small.placed {l : Fin q → Fin n} (mono : Monotone l) (g : (A.upow (nestedTupleUltrafilter n q)).Hom L) :
    Placed (g.comp (A.diag _)) l (fun b => O.mass u (Iic (l b)) B) fun b => g.ns (O.ballAt u B (fun b => Iic (l b)) b) := by
  refine ⟨pos, top, fun {j b x} k nef => ?_, ?_, fun b => ?_⟩
  · have := h.ball_mul (s := Iic (l b)) nonempty_Iic pos top (g.comp (A.centre n q b)) (steady_pullback pos top nef).nef fun i o _ => by
      rw [degree_pullback pos top _ nef, ite_eq_right (by grind)]
    rwa [Hom.neronSeveri_comp, Hom.neronSeveri_comp, ← (A.diag _).neronSeveri_comp, centre_diag, ← (A.diag _).neronSeveri_comp, Hom.numericalMap_pullback pos top _ _ nef, mul_comm] at this
  swap
  · simpa [mul_add] using h.ball_pow (s := Iic (l b)) nonempty_Iic pos top (g.comp (A.centre n q b))
  induction q with
  | zero => exact fun b => b.elim0
  | succ q ih =>
    have (b : Fin q) : (g.ns (O.ballAt u B (fun b => Iic (l b)) (.last q))).cyc * (g.ns (O.ballAt u B (fun b => Iic (l b)) b.castSucc)).cyc = 0 := by
      have o (j) (k : j ∉ Iic (l (.last q))) (i) : NS.degree (j, i) (O.whole u (Iic (l b.castSucc)) B) = 0 :=
        degree_sum pos top (fun _ => nef_cls _) (mt (Iic_subset_Iic.2 (mono (Fin.le_last _)) ·) k) i
      have z {ξ} (x : NS.Nef ξ) := (h.map (A.diag _)).ball_mul (s := Iic (l (.last q))) nonempty_Iic pos top (g.comp (A.step n q)) ((A.centre n q b).nef_neronSeveri x)
      have a := z (h.steady_rest (s := Iic (l b.castSucc)) nonempty_Iic pos top).nef fun j k i => by
        rw [Hom.degree_neronSeveri, map_sub, Hom.degree_neronSeveri, o j k, h.degree_ball nonempty_Iic pos top, sub_zero]
      have c := z (ξ := (A.diag _).ns (O.whole u (Iic (l b.castSucc)) B))
        (Hom.nef_neronSeveri _ (.sum fun _ _ => (steady_pullback pos top (nef_cls _)).nef)) fun j k i => by rw [Hom.degree_neronSeveri, Hom.degree_neronSeveri, o j k]
      simp only [map_sub, NS.coe_sub, mul_sub, c, zero_sub, neg_eq_zero] at a
      simpa only [ballAt, centre_last, centre_castSucc, Hom.neronSeveri_comp, h.neronSeveri_ball₂ nonempty_Iic pos top] using a
    intro b c k
    induction b using Fin.lastCases <;> induction c using Fin.lastCases
    · exact (k rfl).elim
    · exact this _
    · exact (mul_comm ..).trans (this _)
    simpa only [ballAt, centre_castSucc, Hom.neronSeveri_comp] using
      ih (l := fun b => l b.castSucc) (fun _ _ k => mono k) (g.comp ((A.step n q).comp (diag _ _))) (mt (congrArg Fin.castSucc) k)

theorem Small.placed_self {l : Fin q → Fin n} (mono : Monotone l) :
    Placed (A.diag (nestedTupleUltrafilter n q)) l (fun b => O.mass u (Iic (l b)) B) (O.ballAt u B fun b => Iic (l b)) := by
  simpa only [Hom.numericalMap_id] using! h.placed pos top mono (Multi.id _)

theorem Small.steady_tower {x : ∀ j : Fin n, (A.S j).SystemClass₂} {v} (s : Sized x v) {l : Fin q → Fin n} (mono : Monotone l) {t : Fin q → ℝ} (t0 : ∀ b, 0 ≤ t b)
    {j} (le : ∀ b, l b ≤ j) (thin : ∀ b, letI U := room l (fun b => O.mass u (Iic (l b)) B) t v
      t b * ∑ i ∈ Iic (l b), U i / v i * dot (x i) ((A.S i).cls ((O.of i).prod B.members)) < U (l b + 1)) :
    Steady (∑ i ∈ Iic j, (A.upow (nestedTupleUltrafilter n q)).pullback u i ((A.diag _).cl i (x i)) - ∑ b, t b • O.ballAt u B (fun b => Iic (l b)) b) := by
  have sum (q) (r : Finset (Fin n)) : Steady (∑ i ∈ r, (A.upow (nestedTupleUltrafilter n q)).pullback u i ((A.diag _).cl i (x i))) :=
    .sum pos fun i _ => steady_pullback pos top (((A.diag _).change i).nef (s.nef i))
  induction q generalizing j with
  | zero => simpa only [Fin.sum_univ_zero, sub_zero] using sum 0 _
  | succ q ih =>
    rw [← sum_sdiff (Iic_subset_Iic.2 (le (.last q))), add_sub_assoc]
    refine Steady.add pos (sum _ _) ?_
    have mono' : Monotone fun b : Fin q => l b.castSucc := fun _ _ k => mono k
    have le (b : Fin q) : l b.castSucc ≤ l (.last q) := mono (Fin.le_last _)
    have p := h.placed_self pos top mono'
    obtain ⟨U, hU⟩ : ∃ U, U = room (fun b : Fin q => l b.castSucc) (fun b => O.mass u (Iic (l b.castSucc)) B) (fun b => t b.castSucc) v := ⟨_, rfl⟩
    replace thin (b) : t b * ∑ i ∈ Iic (l b), U i / v i * dot (x i) ((A.S i).cls ((O.of i).prod B.members)) < U (l b + 1) := by
      refine lt_of_eq_of_lt (congrArg _ (sum_congr rfl fun i k => ?_)) ((thin b).trans_le ?_) <;> simp only [hU, room, sum_filter, Fin.sum_univ_castSucc]
      · rw [ite_eq_right (by have := mono b.le_last; grind), add_zero]
      have := (h.mass_mem (s := Iic (l (.last q))) nonempty_Iic pos top).1
      have := t0 (.last q)
      have := prod_pos (s := range (l (.last q) + 1)) fun i _ => s.pos i
      exact sub_le_sub_left (le_add_of_nonneg_right (by positivity)) _
    have := ((h.map (A.diag _)).steady_sub (s := Iic (l (.last q))) nonempty_Iic pos top
      (ih mono' (t := fun b => t b.castSucc) (fun _ => t0 _) le fun b => hU ▸ thin b.castSucc) (fun j k i => ?_) (t0 (.last q)) ?_).map pos (A.step n q)
    · convert this using 1
      simp only [Fin.sum_univ_castSucc, ← Hom.numericalMap_pullback pos top _ _ (s.nef _), map_add, map_sub, map_sum, map_smul, ballAt, centre_last, centre_castSucc,
        ← A.step_diag, Hom.neronSeveri_comp, h.neronSeveri_ball₂ nonempty_Iic pos top, sub_sub]
    · rw [map_sub, degree_sum pos top (fun i => ((A.diag _).change i).nef (s.nef i)) k, map_sum, sum_eq_zero fun b _ => ?_, sub_zero]
      rw [map_smul, Hom.degree_neronSeveri, h.degree_ball nonempty_Iic pos top, smul_zero]
    rw [Fin.card_Iic, show 2 * ((l (.last q)).1 + 1) - 1 = 2 * (l (.last q)).1 + 1 from rfl, mul_add_one 2, p.deg_top s _ le, p.deg_curve s _ le, ← hU, whole, map_sum,
      sum_congr rfl (g := fun i : Fin n => U i / v i * dot (x i) ((A.S i).cls ((O.of i).prod B.members))) fun i k => ?_]
    · have := mul_lt_mul_of_pos_left (thin (.last q)) (a := (2 * l (.last q) + 2)! * ∏ i ∈ range (l (.last q) + 1), v i)
        (mul_pos (by positivity) (prod_pos fun i _ => s.pos i))
      refine lt_of_eq_of_lt ?_ this
      rw [Nat.factorial_succ (_ + 1)]; push_cast; ring
    refine Eq.trans ?_ ((p.gamma_pullback s.nef (fun i => if i ∈ Iic (l (.last q)) then U i / v i else 0)
      (fun b => t b.castSucc ^ (2 * (l b.castSucc).1 + 1) / ∏ k ∈ range (l b.castSucc + 1), v k) (nef_cls ((O.of i).prod B.members))).trans (by rw [ite_eq_left k]))
    congr 2; exact (congrArg _ ((O.of i).prod_map ..)).trans (Balls.cls_map ((A.diag _).ground i) ((O.of i).fixed_prod _))

end Origins₃
end RankTwoForms.Hybrid
