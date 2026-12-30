import Gln.GaussianModel.RankTwo.SecondReduction.Orbits.Functions.OrbitConditions

noncomputable section
namespace RankTwoForms.Integers.Orbits.Galois
open GaussianFoundations GaussianFoundations.Galois Maass Lin.Sub Finset

variable {F : Lin} [Tensor F] {ι κ μ : Type} [Finite ι] [Finite κ] [Finite μ] {S : Set Site} {Y : F.Sub ι} {U V : F.Sub κ}

def times (V : F.Sub κ) (Y : F.Sub ι) : F.Sub (κ × ι) := V.left ι ⊔ Y.right κ

omit [Tensor F] in
theorem times_sup : times (U ⊔ V) Y = times U Y ⊔ times V Y := by rw [times, left_sup, sup_sup_distrib_right]; rfl

omit [Tensor F] in
theorem times_mono (l : U ≤ V) : times U Y ≤ times V Y := by rw [← sup_of_le_right l, times_sup]; exact le_sup_left

theorem rk_times (v : On S V) (y : On Sᶜ Y) : rk (times V Y) = Nat.card κ * Nat.card ι - (Nat.card κ - rk V) * (Nat.card ι - rk Y) :=
  rk_left_sup_right (On.indep_compl v y)

theorem times_inf (u : On S U) (v : On S V) (y : On Sᶜ Y) : times (U ⊓ V) Y = times U Y ⊓ times V Y := by
  refine eq_of_le_of_rk_le (le_inf (times_mono inf_le_left) (times_mono inf_le_right)) (le_of_eq ?_)
  have := rk_sup_add_inf (times U Y) (times V Y)
  rw [← times_sup, rk_times u y, rk_times v y, rk_times (Class.sup _ u v) y] at this
  rw [rk_times (Class.inf _ u v) y]; linear_combination this - (Nat.card ι - rk Y) * rk_sup_add_inf U V

theorem times_preimage {f : F.Map μ κ} (o : (On S).HasMap f) (v : On S V) (y : On Sᶜ Y) : times (f.preimage V) Y = (f.left ι).preimage (times V Y) := by
  refine eq_of_le_of_rk_le (sup_le ?_ fun x m => ?_) (le_of_eq ?_)
  · rw [← Lin.Map.preimage_left]; exact Lin.Map.preimage_mono _ le_sup_left
  · exact Lin.Map.mem_preimage.2 (SetLike.le_def.1 le_sup_right (left_mem_right (On.indep_compl o y) m))
  have e : (f.left ι).range ⊔ times V Y = times (f.range ⊔ V) Y := by
    rw [times, times, left_sup, sup_assoc, ← Lin.Map.image_left, show (⊤ : F.Sub μ).left ι = ⊤ by ext; simp]
  rw [Lin.Map.rk_preimage, exc, e, rk_times (o.preimage v) y, rk_times v y, rk_times (Class.sup _ (o.image (Class.top _)) v) y, Lin.Map.rk_preimage, exc]
  simp only [Nat.card_prod, Nat.cast_mul]; ring

theorem rk_inf_times_le {α : Type} (s : Finset α) {V : α → F.Sub κ} {X : α → F.Sub ι} (v : ∀ a, On S (V a)) (x : ∀ a, On Sᶜ (X a)) (f : Mat ι μ) :
    rk ((s.inf fun a => times (V a) (X a)) ⊓ ker (f.right κ)) ≤ Nat.card ι * rk (s.inf V) + ∑ a ∈ s, (Nat.card κ - rk (V a)) * rk (X a ⊓ ker f) := by
  rw [← rk_left, show (s.inf V).left ι = s.inf fun a => (V a).left ι by ext; simp only [mem_left, mem_finsetInf]; tauto]
  refine (rk_le_rk_add_excess ..).trans (add_le_add le_rfl ((Cover.excess_finsetInf_right_le_sum ..).trans (sum_le_sum fun a m => ?_)))
  have k : ker (f.right κ) ≤ times (V a) (ker f) := le_sup_of_le_right fun _ => by simp [funext_iff]
  have := rk_sup_add_inf (times (V a) (X a)) (times (V a) (ker f))
  have o : On Sᶜ (ker f : F.Sub ι) := Class.comap _ (Class.bot _)
  rw [show times (V a) (X a) ⊔ times (V a) (ker f) = times (V a) (X a ⊔ ker f) by simp only [times, right_sup]; exact (sup_sup_distrib_left ..).symm,
    rk_times (v a) (x a), rk_times (v a) o, rk_times (v a) (Class.sup _ (x a) o)] at this
  grw [inf_le m, k, excess_of_ge₂ (a := times _ _ ⊓ times _ _) (le_inf le_sup_left le_sup_left), rk_left]
  exact le_of_eq (by linear_combination this - (Nat.card κ - rk (V a)) * rk_sup_add_inf (X a) (ker f))

omit [Tensor F] in
theorem injective_left {D : F.Map κ μ} (h : Function.Injective D) : Function.Injective (D.left ι) := fun x y e =>
  funext fun j => congrFun (h (a₁ := fun i => x (i, j.2)) (a₂ := fun i => y (i, j.2)) (funext fun i => by simpa using congrFun e (i, j.2))) j.1

end RankTwoForms.Integers.Orbits.Galois
