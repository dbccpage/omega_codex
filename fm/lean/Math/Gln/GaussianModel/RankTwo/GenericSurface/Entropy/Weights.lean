import Gln.GaussianModel.RankTwo.GenericSurface.GenericLimit.Transfer
import Gln.GaussianModel.Foundations.Slopes.TensorSlopes02
import Gln.GaussianModel.Foundations.Sites.Words

noncomputable section
namespace RankTwoForms.Planes
open GaussianFoundations Maass Finset Lin.Sub
variable {τ : Scale} {L : Lin} [World L] {W : AllFields τ L} {α β κ : Type} [Fintype α] [Fintype β] [Finite κ] {ω ω' q q' : ℝ} {S : Set Site}

theorem distAt_sup_of_on {V : L.Div} {X X' Q : L.Sub Unit} (v : PosDiv V) (x : On S X) (x' : On S X') (o : On Sᶜ Q) :
    distAt V (X ⊔ Q) (X' ⊔ Q) = (1 - rk Q) * distAt V X X' := by
  have r {Z : (Red V).Sub Unit} (z : RedOn V S Z) : rk (Z ⊔ red V Q) = rk Q + rk Z * (1 - rk Q) := by
    linarith [(red V).rk_eq Q, rk_sup_add_inf Z (red V Q), show rk (Z ⊓ red V Q) = rk Z * rk Q by simpa using rk_inf_pow_red z o]
  have e {X} (x : On S X) : red V X ⊔ red V Q = red V (X ⊔ Q) :=
    eq_of_le_of_rk_le ((red V).sup_le ..) (by rw [r (On.redOn x), Spec.rk_eq, Spec.rk_eq, (On.indep_compl x o).rk_sup]; linarith)
  have d (A B : (Red V).Sub Unit) : dist A B = 2 * rk (A ⊔ B) - rk A - rk B := by linarith [dist_eq_rk A B, rk_sup_add_inf A B]
  simp only [distAt_eq v, ← e x, ← e x', d, ← sup_sup_distrib_right, r (On.redOn x), r (On.redOn x'), r (Class.sup _ (On.redOn x) (On.redOn x'))]
  ring

namespace Rules
variable {Y : Rules W}

variable (Y) in
theorem weighted_entry (a : α) : Y.Weighted 1 fun P => Y.val (P a) :=
  ⟨one_pos, fun _ => Y.bdl _, by simp [Y.rk_val], fun P => by simpa using single_le_sum (fun a _ => ht_nonneg (Y.bdl (P a))) (mem_univ a),
    fun P Q v => by simpa using single_le_sum (fun a _ => distAt_nonneg v (Y.val (P a)) (Y.val (Q a))) (mem_univ a)⟩

namespace Weighted

theorem copy {Φ : (α → Problem) → L.Sub κ} (w : Y.Weighted ω Φ) (g) : Y.Weighted ω fun P => perm g (Φ P) :=
  ⟨w.pos, by simpa using w.bdl, by simpa using w.rk_eq, by simpa [ht_perm, w.bdl] using w.ht_le, fun P Q v => by simpa using w.distAt_le P Q v⟩

theorem sup {Φ Ψ : (α → Problem) → L.Sub Unit} (w : Y.Weighted (q * ω) Φ) (w' : Y.Weighted (q' * ω') Ψ) (r : ∀ P, 1 - rk (Φ P) = q)
    (r' : ∀ P, 1 - rk (Ψ P) = q') (o : ∀ P, On S (Φ P)) (o' : ∀ P, On Sᶜ (Ψ P)) (p : 0 < q) (p' : 0 < q') :
    Y.Weighted (q * q' * (ω + ω')) fun P => Φ P ⊔ Ψ P where
  pos := by linarith [mul_pos p w'.pos, mul_pos p' w.pos]
  bdl P := Bdl.sup (w.bdl P) (w'.bdl P)
  rk_eq _ _ := by simp only [(On.indep_compl (o _) (o' _)).rk_sup, r, r']
  ht_le P := by rw [(On.indep_compl (o P) (o' P)).ht_sup (w.bdl P) (w'.bdl P), r, r']; linear_combination q' * w.ht_le P + q * w'.ht_le P
  distAt_le P Q v := by
    grw [distAt_triangle v _ (Φ Q ⊔ Ψ P), distAt_sup_of_on v (o P) (o Q) (o' P), sup_comm, sup_comm (Φ Q),
      distAt_sup_of_on v (o' P) (o' Q) (by simpa using o Q), r, r']
    linear_combination q' * w.distAt_le P Q v + q * w'.distAt_le P Q v

theorem finsetSup {σ : Type} {Φ : σ → (α → Problem) → L.Sub Unit} {R : σ → Set Site} (w : ∀ b, Y.Weighted (q * ω) (Φ b)) (r : ∀ b P, 1 - rk (Φ b P) = q)
    (o : ∀ b P, On (R b) (Φ b P)) (d : Pairwise fun a b => Disjoint (R a) (R b)) (p : 0 < q) (l : 0 < ω) (s : Finset σ) :
    (Y.Weighted (q ^ #s * ((#s + 1) * ω)) fun P => s.sup (Φ · P)) ∧ ∀ P, 1 - rk (s.sup (Φ · P)) = q ^ #s := by
  induction s using Finset.cons_induction with
  | empty => exact ⟨⟨by simpa, by simp, by simp, fun _ => by simpa using mul_nonneg l.le (sum_nonneg fun _ _ => ht_nonneg (Y.bdl _)),
      fun _ _ v => by simpa [distAt_self v] using mul_nonneg l.le (sum_nonneg fun _ _ => distAt_nonneg v ..)⟩, by simp⟩
  | cons b s n i =>
    have k P : On (R b)ᶜ (s.sup (Φ · P)) := Class.finsetSup _ fun a m => On.mono (o a P) (d (ne_of_mem_of_not_mem m n)).subset_compl_right
    simp only [sup_cons, card_cons]
    refine ⟨?_, fun P => by rw [(On.indep_compl (o b P) (k P)).rk_sup, r, i.2]; ring⟩
    convert (w b).sup i.1 (r b) i.2 (o b) k p (by positivity) using 1
    push_cast; ring

theorem isTest_inf [Nonempty β] {Φ : (α → Problem) → L.Sub κ} (w : Y.Weighted ω Φ) :
    Y.IsTest ω 0 fun P : β × α → Problem => rk (univ.inf fun b => Φ fun a => P (b, a)) := by
  convert (w.pi (β := β)).neutral (K := .map (.pull Prod.snd) ⊤) (Class.map _ (Class.top _)) using 2
  rw [inf_comm, ← map_inf_comap, top_inf_eq, rk_map_eq fun x _ h => by simpa [funext_iff] using h]
  congr 1; ext; simp

end Weighted
end Rules
end RankTwoForms.Planes
