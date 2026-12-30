import Gln.GaussianModel.RankTwo.Planes.BoundedLines.MatrixFamilyAction
import Gln.GaussianModel.RankTwo.Planes.BoundedLines.Solutions

noncomputable section
namespace RankTwoForms.Planes.Bounded
open GaussianFoundations Maass Lin.Sub Filter Submodule
open scoped Classical
variable {τ : Scale} {Q : Width τ} {L K : Lin} [World L] [Ranked K] {W : AllFields τ L} {F : Frame W Q} {φ : Spec L K} {ι β : τ → Type}
  {κ κ' κ'' μ T X : Type} [Finite κ] [Finite κ'] [Finite κ''] [Fintype μ] [Fintype T] [∀ i, Fintype (ι i)] [∀ i, Fintype (β i)]

structure Splits {ι β R : Type} [CommRing R] (res : FldInt →+* R) (f : X → μ → FldInt) (Θ : Finset (Finset (X × T))) (ev : X → ι → FldInt) (cell : T → Finset X)
    (pos : β → X → X) : Prop where
  restrict (b m) : ∃ c : μ → R, ∀ a, ∑ l, res (f a l) * c l = res (ev (pos b a) m)
  type (b) : ∃ θ ∈ Θ, ∀ a t, (a, t) ∈ θ ↔ pos b a ∈ cell t
  cover (z) : ∃ b a, pos b a = z

namespace Window
variable (M : Window F φ) (P : Space Q ι κ) (B : Space Q β κ') {cell : T → τ → Finset X} (C : ∀ t, Space Q (fun i => cell t i) κ'') (ev : ∀ i, X → ι i → FldInt)

def eval : K.Map κ (T × κ'') := .tuple fun t => M.op P (C t) (M.fam fun i => .of fun a => ev i a)

theorem mem_preimage_eval {Y : T → L.Sub Unit} {x} : x ∈ (M.eval P C ev).preimage (φ (.pi fun t => (Y t).pow κ'')) ↔
    ∀ t, M.op P (C t) (M.fam fun i => .of fun a => ev i a) x ∈ (φ (Y t)).pow κ'' := by simp [eval]

theorem mem_ker_eval {x} : x ∈ (M.eval P C ev).ker ↔ ∀ t, M.op P (C t) (M.fam fun i => .of fun a => ev i a) x ∈ (φ (⊥ : L.Sub Unit)).pow κ'' := by
  simp [eval, funext_iff]

theorem sum_rk_le {Θ : Type} [Fintype Θ] (e : Θ → M.Fam β β) (h : ∀ θ θ' i p, e θ i p * e θ' i p = if θ' = θ then e θ i p else 0) :
    ∑ θ, rk (M.op B B (e θ)).range ≤ rk (F.sub B) := by
  rw [← rk_pi, ← φ.rk_eq (F.sub B)]
  refine (rk_mono fun y m => ?_).trans ((Lin.Map.tuple fun θ => M.op B B (e θ)).rk_image_le _)
  choose z _ hz using fun θ => Lin.Map.mem_image.1 (Lin.Sub.mem_pi.1 m θ)
  refine Lin.Map.mem_image.2 ⟨∑ θ, M.op B B (e θ) (z θ), _root_.sum_mem fun _ _ => M.op_mem .., funext fun ⟨θ, k⟩ => ?_⟩
  simp only [Lin.Map.tuple_apply]
  rw [map_sum, Finset.sum_eq_single θ (fun θ' _ n => ?_) (by simp)]
  · simp only [op_op, h, ite_true]; exact congrFun (hz θ) k
  · simp only [op_op, h, n, ite_false]; exact congr($(map_zero (M.op B B)) _)

theorem rk_sols {f : X → μ → FldInt} {Θ : Finset (Finset (X × T))} {pos : ∀ i, RayPrime → β i → X → X}
    (H : ∀ᶠ i in τ.𝒰, ∀ p ∈ M.primes i, Splits (p.residuePow M.k) f Θ (ev i) (cell · i) (pos i p)) {Y : T → L.Sub Unit} (n : ∀ t, Neutral (Y t))
    (o : ∀ t, On F.sitesᶜ (Y t)) {c : ℝ} (c0 : 0 ≤ c) :
    ((∀ θ ∈ Θ, rk (sols F f Y θ) ≤ c) → rk ((M.eval P C ev).range ⊓ φ (.pi fun t => (Y t).pow κ'')) ≤ c * rk (F.sub B)) ∧
    ((∀ θ ∈ Θ, Fintype.card μ - rk (sols F f Y θ) ≤ c) → exc (M.eval P C ev).range (φ (.pi fun t => (Y t).pow κ'')) ≤ c * rk (F.sub B)) := by
  choose! ρ hρ using fun i p b m (h : Splits (RayPrime.residuePow p M.k) f Θ (ev i) (cell · i) (pos i p)) => h.restrict b m
  choose! ty mem hty using fun i p b (h : Splits (RayPrime.residuePow p M.k) f Θ (ev i) (cell · i) (pos i p)) => h.type b
  let e (θ : Θ) : M.Fam β β := fun i p => .diagonal fun b => if ty i p b = θ then 1 else 0
  let G (θ : Θ) (a : X) : M.Fam β ι := fun i p => .of fun b => if ty i p b = θ then fun m => p.residuePow M.k (ev i (pos i p b a) m) else 0
  let r l : M.Fam β ι := fun i p => .of fun b m => ρ i p b m l
  let er θ l : M.Fam β ι := fun i p => e θ i p * r l i p
  let g : K.Map κ (Θ × μ × κ') := .tuple fun θ => .tuple fun l => (M.op B B (e θ)).comp (M.op P B (r l))
  let R θ := (M.op B B (e θ)).range
  have value (θ : Θ) a x k : (fun _ => M.op P B (G θ a) x k) = form (M.const <| f a ·) fun l => g x (θ, l, k) := by
    rw [M.op_congr P B (b := ∑ l, fun i p => p.residuePow M.k (f a l) • er θ l i p), map_sum]
    · ext; simp [op_smul, form_apply, g, er, op_op]
    filter_upwards [H] with i H p n
    ext b m
    simp only [Finset.sum_apply, Matrix.sum_apply, Matrix.smul_apply, er, r, e, G, Matrix.diagonal_mul, Matrix.of_apply]
    split <;> simp [← hρ i p b m (H p n)]
  have range x : g x ∈ Lin.Sub.pi fun θ => (φ ⊤).tens (R θ) := by simp [g, R]
  have eq {Y : T → L.Sub Unit} (n : ∀ t, Neutral (Y t)) (o : ∀ t, On F.sitesᶜ (Y t)) :
      (M.eval P C ev).preimage (φ (.pi fun t => (Y t).pow κ'')) = g.preimage (.pi fun θ : Θ => (φ (sols F f Y θ)).tens (R θ)) := by
    ext x
    rw [mem_preimage_eval, Lin.Map.mem_preimage]
    trans ∀ (θ : Θ) a t, (a, t) ∈ θ.1 → M.op P B (G θ a) x ∈ (φ (Y t)).pow κ'
    · refine ⟨fun h θ a t m => M.mem_of_rows P B (fun _ : Unit => C t) _ (o t) (fun _ => h t) ?_, fun h t =>
        M.mem_of_rows P (C t) (J := Σ θ : Θ, {a : θ.1 // a.1.2 = t}) (fun _ => B) (fun j => G j.1 j.2.1.1.1) (o t)
          (fun ⟨θ, a, q⟩ => h θ _ t (q ▸ a.2)) ?_⟩ <;> filter_upwards [H] with i H p n u
      · change ite .. ∈ _
        split_ifs with q
        exacts [subset_span ⟨⟨(), _, (hty i p u (H p n) a t).1 (q ▸ m)⟩, rfl⟩, Submodule.zero_mem _]
      · obtain ⟨b, a, q⟩ := (H p n).cover u
        refine subset_span ⟨⟨⟨⟨_, mem i p b (H p n)⟩, ⟨(a, t), (hty i p b (H p n) a t).2 (q ▸ u.2)⟩, rfl⟩, b⟩, ?_⟩
        ext; simp [G, q]
    · have := range x
      simp only [Lin.Sub.mem_pi, mem_tens] at this ⊢
      have c a : Neutral.HasMap (lin F (f a)) := hasMap_form fun _ => neutral_const ..
      simp only [sols, M.map_finsetInf _ fun a : X × T => (c a.1).preimage (n a.2), M.map_preimage (M.reduces_form _) (c _) (n _), fun θ => (this θ).2]
      simp only [value, mem_pow, Lin.Sub.mem_finsetInf, Lin.Map.mem_preimage, implies_true, and_true]
      exact ⟨fun h θ k a m => h θ _ _ m k, fun h θ a t m k => h θ k _ m⟩
  have ker : g.ker ≤ (M.eval P C ev).ker := (g.preimage_mono bot_le).trans <|
    (eq (Y := ⊥) (fun _ => Class.bot _) fun _ => Class.bot _).ge.trans (Lin.Map.preimage_mono _ fun x => by simp [funext_iff])
  have total : ∑ θ, rk (R θ) ≤ rk (F.sub B) := M.sum_rk_le B e fun θ θ' i p => by
    ext a b; simp only [e, Matrix.diagonal_mul_diagonal]; split <;> simp [Matrix.diagonal_apply] <;> grind
  have tens (θ : Θ) : rk ((φ (sols F f Y θ)).tens (R θ)) = rk (sols F f Y θ) * rk (R θ) :=
    M.rk_tens B B _ (sols_mem F (neutral_const F) n).1 (sols_mem F (fun c => On.mono (on_const F c) (by simp)) o)
  have rank {ν : Type} [Finite ν] (g : K.Map κ ν) Z : rk (g.preimage Z) = rk g.ker + rk (g.range ⊓ Z) := by
    rw [← g.rk_exact, inf_eq_right.2 (g.preimage_mono bot_le), ← g.image_inf_preimage, top_inf_eq]
  have same := congrArg rk (eq n o)
  rw [rank g, rank (M.eval ..)] at same
  refine ⟨fun h => le_trans (b := rk (g.range ⊓ .pi fun θ : Θ => (φ (sols F f Y θ)).tens (R θ))) (by linarith [rk_mono ker]) ?_,
    fun h => le_trans (b := exc g.range (.pi fun θ : Θ => (φ (sols F f Y θ)).tens (R θ)))
      (by rw [excess_eq_rank_sub_rank_inf₂, excess_eq_rank_sub_rank_inf₂]; linarith [g.rk_ker_add_range, (M.eval P C ev).rk_ker_add_range]) ?_⟩
  · grw [inf_le_right, ← total, rk_pi, Finset.mul_sum]
    exact Finset.sum_le_sum fun θ _ => by rw [tens]; gcongr; exacts [rk_nonneg _, h θ θ.2]
  · refine (excess_mono₃ (c := .pi fun θ => (φ ⊤).tens (R θ)) (Lin.Map.image_le_iff.2 fun x _ => Lin.Map.mem_preimage.2 (range x)) le_rfl).trans ?_
    grw [excess_of_ge₂ fun x => by simp +contextual, ← total, rk_pi, rk_pi, ← Finset.sum_sub_distrib, Finset.mul_sum]
    refine Finset.sum_le_sum fun θ _ => ?_
    rw [tens, M.rk_tens B B _ (Class.top _) (Class.top _), ← sub_mul]
    exact mul_le_mul_of_nonneg_right (by simpa using h θ θ.2) (rk_nonneg _)

end Window
end RankTwoForms.Planes.Bounded
