import Gln.Reciprocity.FontaineMazur.Local.ScalarPlaces.MissingLength

noncomputable section

open MetricLattice

namespace FontaineMazurTheory.Local.NewPlaces

open Bundle

syntax "finite_degree_step" : tactic

macro_rules | `(tactic| finite_degree_step) => `(tactic| with_reducible first
  | assumption | exact Sub.FinDeg.bot | exact Sub.FinDeg.top | apply Sub.FinDeg.sup | apply Sub.FinDeg.inf
  | apply Embedding.finDeg_sub | apply Tensor.finDeg_left | apply Tensor.finDeg_right)

macro "finite_degree" : tactic => `(tactic| ((repeat' finite_degree_step); done))

variable {Λ : DepthSpace} {E F P : Bundle Λ} {S S' T T' N K A X Y : E.Sub}

@[simp] theorem missing_top (S : E.Sub) : missing S ⊤ = 0 := missing_of_le le_top

@[simp] theorem top_missing (S : E.Sub) : missing ⊤ S = 0 := by rw [missing_comm, missing_top]

@[simp] theorem bot_missing (S : E.Sub) : missing ⊥ S = 0 := missing_of_le bot_le

@[simp] theorem missing_bot (S : E.Sub) : missing S ⊥ = 0 := by rw [missing_comm, bot_missing]

theorem missing_of_ge (h : T ≤ S) : missing S T = 0 := by rw [missing_comm, missing_of_le h]

theorem missing_eq_zero (h : missing S T ≤ 0) (hS : S.FinDeg := by finite_degree) (hT : T.FinDeg := by finite_degree) :
    missing S T = 0 := h.antisymm (missing_nonneg hS hT)

theorem missing_split (le : S' ≤ S) (sup : S ≤ S' ⊔ T) (hS' : S'.FinDeg := by finite_degree)
    (hS : S.FinDeg := by finite_degree) (hT : T.FinDeg := by finite_degree) :
    missing S' T = missing S T + missing S' (S ⊓ T) := by
  rw [missing_cocycle hS' hS hT le, missing_of_le sup, add_zero]

theorem missing_anti (le : S' ≤ S) (sup : S ≤ S' ⊔ T) (hS' : S'.FinDeg := by finite_degree)
    (hS : S.FinDeg := by finite_degree) (hT : T.FinDeg := by finite_degree) : missing S T ≤ missing S' T := by
  linarith [missing_split le sup, missing_nonneg hS' (hS.inf hT)]

theorem missing_anti_right (le : T' ≤ T) (sup : T ≤ S ⊔ T') (hT' : T'.FinDeg := by finite_degree)
    (hS : S.FinDeg := by finite_degree) (hT : T.FinDeg := by finite_degree) : missing S T ≤ missing S T' := by
  simpa only [missing_comm S] using missing_anti le (sup.trans (sup_comm ..).le)

theorem missing_mono (le : S' ≤ S) (inf : S ⊓ T ≤ S') (hS' : S'.FinDeg := by finite_degree)
    (hS : S.FinDeg := by finite_degree) (hT : T.FinDeg := by finite_degree) : missing S' T ≤ missing S T := by
  linarith [missing_cocycle hS' hS hT le, missing_of_ge inf, missing_nonneg hS (hS'.sup hT)]

theorem missing_of_degGE [E.IsNeutral] (hS : S.DegGE 0) (hT : T.DegGE 0) : missing S T = 0 := by
  refine missing_eq_zero ?_ hS.1 hT.1
  have := missing_add_contact_le hS.1 hT.1 (le_refl (0 : Λ))
  rw [contact_zero] at this
  linarith [hS.2, hT.2, IsNeutral.deg_nonpos (hS.1.sup hT.1), IsNeutral.deg_nonpos (hS.1.inf hT.1)]

theorem sup_inf_of_full (full : K ⊔ N = ⊤) (le : K ≤ X) : K ⊔ X ⊓ N = X := by
  rw [inf_comm, ← sup_inf_assoc_of_le _ le, full, top_inf_eq]

theorem full_mono (full : K ⊔ N = ⊤) (le : K ≤ X) : X ⊔ N = ⊤ := top_unique (full ▸ sup_le_sup_right le _)

theorem missing_le_add (full : K ⊔ N = ⊤) (le : A ≤ N) (hK : K.FinDeg := by finite_degree)
    (hA : A.FinDeg := by finite_degree) (hN : N.FinDeg := by finite_degree) :
    missing K N ≤ missing (A ⊔ K) N + missing A K := by
  rw [missing_split (le_sup_right : K ≤ A ⊔ K) (le_top.trans full.ge), missing_comm K]
  gcongr
  exact missing_anti (le_inf le_sup_left le) inf_le_left

theorem missing_liouville (full : K ⊔ N = ⊤) (le : K ≤ X) (le' : K ≤ Y) (hX : X.FinDeg := by finite_degree)
    (hY : Y.FinDeg := by finite_degree) (hN : N.FinDeg := by finite_degree) :
    missing X N + missing Y N ≤ missing (X ⊔ Y) N + missing (X ⊓ Y) N + missing X Y := by
  have span : X ⊓ N ⊔ Y = X ⊔ Y := by
    conv_rhs => rw [← sup_inf_of_full full le]
    order
  have h₁ := missing_split (inf_le_left : X ⊓ Y ≤ X) (le_top.trans (full_mono full (le_inf le le')).ge)
  have h₂ := missing_le_add (full_mono full le') (inf_le_right : X ⊓ N ≤ N)
  have h₃ := missing_split (inf_le_left : X ⊓ N ≤ X) (le_sup_left.trans span.ge)
  rw [span] at h₂
  linarith [missing_comm (X ⊓ Y) (X ⊓ N)]

structure IsLoss (f : E.Sub → ℝ) : Prop where
  bot : f ⊥ = 0
  mono' : ∀ {S T}, S.FinDeg → T.FinDeg → S ≤ T → f S ≤ f T
  liouville : ∀ {S T}, S.FinDeg → T.FinDeg → f (S ⊔ T) + f (S ⊓ T) ≤ f S + f T + missing S T

namespace IsLoss

variable {f : E.Sub → ℝ} (h : IsLoss f)
include h

theorem mono (le : S ≤ T) (hS : S.FinDeg := by finite_degree) (hT : T.FinDeg := by finite_degree) : f S ≤ f T :=
  h.mono' hS hT le

theorem nonneg (S : E.Sub) (hS : S.FinDeg := by finite_degree) : 0 ≤ f S := h.bot ▸ h.mono bot_le

theorem sup_le (S T : E.Sub) (hS : S.FinDeg := by finite_degree) (hT : T.FinDeg := by finite_degree) :
    f (S ⊔ T) ≤ f S + f T + missing S T := by linarith [h.liouville hS hT, h.nonneg (S ⊓ T)]

theorem sup_eq (zero : f T = 0) (apart : missing S T = 0) (hS : S.FinDeg := by finite_degree)
    (hT : T.FinDeg := by finite_degree) : f (S ⊔ T) = f S :=
  le_antisymm (by linarith [h.sup_le S T]) (h.mono le_sup_left)

end IsLoss

variable (t : Tensor E F P) {B C : F.Sub} {N : P.Sub}

def lossIn (B : F.Sub) (N : P.Sub) (S : E.Sub) : ℝ :=
  (missing (t.right B) N - missing (t.left S ⊔ t.right B) N) / (F.dim - val B)

theorem isLoss_lossIn (lt : val B < F.dim) (full : t.right B ⊔ N = ⊤) (hB : B.FinDeg := by finite_degree)
    (hN : N.FinDeg := by finite_degree) : IsLoss (lossIn t B N) where
  bot := by simp [lossIn]
  mono' hS hT le := div_le_div_of_nonneg_right (sub_le_sub_left
    (missing_anti (sup_le_sup_right (t.left_mono le) _) (le_top.trans (full_mono full le_sup_right).ge)) _) (sub_pos.2 lt).le
  liouville {S T} hS hT := by
    have := missing_liouville full (le_sup_right (a := t.left S)) (le_sup_right (a := t.left T))
    rw [missing_sup_right t hS hT hB, ← t.left_inf_sup_right, t.sup_sup_sup, sup_idem] at this
    have pos := sub_pos.2 lt
    unfold lossIn
    field_simp
    linarith

theorem lossIn_eq_zero (lt : val B < F.dim) (full : t.right B ⊔ N = ⊤) {A : P.Sub} (le : A ≤ N)
    (span : A ⊔ t.right B = t.left S ⊔ t.right B) (apart : missing A (t.right B) = 0) (hB : B.FinDeg := by finite_degree)
    (hN : N.FinDeg := by finite_degree) (hA : A.FinDeg := by finite_degree) (hS : S.FinDeg := by finite_degree) :
    lossIn t B N S = 0 := by
  refine le_antisymm (div_nonpos_of_nonpos_of_nonneg ?_ (sub_pos.2 lt).le) ((isLoss_lossIn t lt full).nonneg S)
  linarith [span ▸ missing_le_add full le]

theorem inf_sup_kernels (S K : E.Sub) (C B : F.Sub) :
    t.left (S ⊔ K) ⊓ t.right (C ⊔ B) ⊔ (t.left K ⊔ t.right B) = t.left S ⊓ t.right C ⊔ (t.left K ⊔ t.right B) := by
  rw [t.left_sup_inf_right, t.left_inf_right_sup S]
  order

theorem inf_sup_of_full (S : E.Sub) (h : C ⊔ B = ⊤) : t.left S ⊓ t.right C ⊔ t.right B = t.left S ⊔ t.right B := by
  simpa [h] using (inf_sup_kernels t S ⊥ C B).symm

theorem missing_inf_kernel (h : missing C B = 0) (S : E.Sub) (hS : S.FinDeg := by finite_degree)
    (hC : C.FinDeg := by finite_degree) (hB : B.FinDeg := by finite_degree) :
    missing (t.left S ⊓ t.right C) (t.right B) = 0 := by simpa [h] using missing_inf_sup t hS .bot hC hB

end FontaineMazurTheory.Local.NewPlaces
