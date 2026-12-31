import Gln.GaussianModel.RankTwo.Foundations.SampledSystems.Defs
import Gln.GaussianModel.MaassForms.Variety.Hull.SourceKernel

namespace RankTwoForms.Weight
open GaussianFoundations GaussianFoundations.Galois Maass Lin.Sub Hulls Finset

variable {K K' : Lin} [Ranked K] [Ranked K'] {P Q ι : Type} [Finite ι] (w : Weight P) {N J J' X : K.Sub ι} {A A' : P → K.Sub ι}

theorem share_def (A : P → K.Sub ι) (J) : w.share A J = w fun z => exc J (A z) := rfl

@[simp] theorem share_nonneg (A : P → K.Sub ι) (J) : 0 ≤ w.share A J := w.nonneg fun _ => exc_nonneg ..

@[gcongr] theorem share_mono (a : ∀ z, A' z ≤ A z) (l : J ≤ J') : w.share A J ≤ w.share A' J' := w.mono fun z => excess_mono₃ l (a z)

theorem share_le_share (A : P → K.Sub ι) (l : J ≤ J') : w.share A J ≤ w.share A J' := w.share_mono (fun _ => le_rfl) l

theorem share_eq_zero (h : ∀ z, J ≤ A z) : w.share A J = 0 := by simp [share, excess_eq_zero₂.2 (h _)]

@[simp] theorem share_bot (A : P → K.Sub ι) : w.share A ⊥ = 0 := w.share_eq_zero fun _ => bot_le

@[simp] theorem share_quot_self (A : P → K.Sub ι) (J) : w.share (fun z => A z ⊔ J) J = 0 := w.share_eq_zero fun _ => le_sup_right

@[simp] theorem share_const (X J : K.Sub ι) : w.share (fun _ => X) J = w.mass * exc J X := w.const _

@[simp] theorem share_map (e : P → Q) (A : Q → K.Sub ι) (J) : (w.map e).share A J = w.share (fun z => A (e z)) J := rfl

theorem share_le_rk (A : P → K.Sub ι) (J) : w.share A J ≤ w.mass * rk J := by simpa using w.share_mono (A := A) (fun _ => bot_le) (le_refl J)

theorem share_le_add_mass_mul_excess (A : P → K.Sub ι) (J J') : w.share A J ≤ w.share A J' + w.mass * exc J J' := by
  simpa [share, add_comm] using w.mono fun z => excess_triangle₄ J J' (A z)

theorem share_le_add_kernel (A A' : P → K.Sub ι) (J) : w.share A J ≤ w.share A' J + w fun z => exc (A' z) (A z) := by
  simpa [share] using w.mono fun z => excess_triangle₄ J (A' z) (A z)

theorem abs_share_sub_le (A : P → K.Sub ι) (J J') : |w.share A J - w.share A J'| ≤ w.mass * dist J J' := by
  rw [abs_sub_le_iff, dist_eq_excess_add_excess]
  constructor <;> nlinarith [w.share_le_add_mass_mul_excess A J J', w.share_le_add_mass_mul_excess A J' J, exc_nonneg J J', exc_nonneg J' J, w.mass_nonneg]

theorem abs_share_sub_le_kernel (A A' : P → K.Sub ι) (J) : |w.share A J - w.share A' J| ≤ w fun z => dist (A z) (A' z) := by
  simp only [abs_sub_le_iff, dist_eq_excess_add_excess, map_add]
  constructor <;> linarith [w.share_le_add_kernel A A' J, w.share_le_add_kernel A' A J, w.nonneg fun z => exc_nonneg (A z) (A' z),
    w.nonneg fun z => exc_nonneg (A' z) (A z)]

@[fun_prop] theorem continuous_share (A : P → K.Sub ι) : Continuous (w.share A) :=
  (LipschitzWith.of_dist_le_mul (K := ⟨_, w.mass_nonneg⟩) (w.abs_share_sub_le A)).continuous

@[fun_prop] theorem _root_.RankTwoForms.Bdd.share {T : Type*} (A : T → P → K.Sub ι) (J : T → K.Sub ι) : Bdd fun t => w.share (A t) (J t) :=
  .of_mem fun _ => ⟨w.share_nonneg .., w.share_mono (fun _ => bot_le) le_top⟩

theorem share_submodular₂ (A A' : P → K.Sub ι) (J J') :
    w.share (fun z => A z ⊔ A' z) (J ⊔ J') + w.share (fun z => A z ⊓ A' z) (J ⊓ J') ≤ w.share A J + w.share A' J' := by
  simpa [share] using w.mono fun z => excess_submodular₄ J (A z) J' (A' z)

theorem share_submodular (A : P → K.Sub ι) (J J') : w.share A (J ⊔ J') + w.share A (J ⊓ J') ≤ w.share A J + w.share A J' := by
  simpa using w.share_submodular₂ A A J J'

theorem share_sup_le (A : P → K.Sub ι) (J J') : w.share A (J ⊔ J') ≤ w.share A J + w.share A J' := by
  linarith [w.share_submodular A J J', w.share_nonneg A (J ⊓ J')]

theorem share_finsetSup_le {α : Type*} (A : P → K.Sub ι) (s : Finset α) (J : α → K.Sub ι) : w.share A (s.sup J) ≤ ∑ a ∈ s, w.share A (J a) := by
  induction s using Finset.cons_induction with
  | empty => simp
  | cons a s _ h => grw [sup_cons, sum_cons, share_sup_le, h]

theorem share_sup (A : P → K.Sub ι) (J X) : w.share A (J ⊔ X) = w.share A X + w.share (fun z => A z ⊔ X) J := by simp [share, excess_sup_eq_add₅ J]

theorem share_quot (l : X ≤ J) (A : P → K.Sub ι) : w.share (fun z => A z ⊔ X) J = w.share A J - w.share A X := by simp [share, exc_sup_eq_sub_of_le l]

theorem share_quot_le (A : P → K.Sub ι) (J X) : w.share (fun z => A z ⊔ X) J ≤ w.share A J := w.share_mono (fun _ => le_sup_left) le_rfl

theorem share_inf_kernel (l : J ≤ N) (A : P → K.Sub ι) : w.share (fun z => N ⊓ A z) J = w.share A J := by simp [share, excess_inf_right_of_le₂ l]

@[simp] theorem share_inf_self (A : P → K.Sub ι) (N) : w.share (fun z => N ⊓ A z) N = w.share A N := w.share_inf_kernel le_rfl A

@[simp] theorem share_emb (σ : Emb K K') (A : P → K.Sub ι) (J) : w.share (fun z => σ (A z)) (σ J) = w.share A J := by simp [share]

theorem share_spec_le (x : Spec K K') (A : P → K.Sub ι) (J) : w.share (fun z => x (A z)) (x J) ≤ w.share A J := w.mono fun _ => x.excess_spec_le ..

theorem sum_share_pieces {J : ℕ → K.Sub ι} {m : ℕ} (h : ∀ i < m, J (i + 1) ≤ J i) (A : P → K.Sub ι) :
    ∑ i ∈ range m, w.share (fun z => A z ⊔ J (i + 1)) (J i) = w.share A (J 0) - w.share A (J m) := by
  rw [← sum_range_sub' fun i => w.share A (J i)]
  exact sum_congr rfl fun i p => w.share_quot (h i (mem_range.1 p)) A

end RankTwoForms.Weight
