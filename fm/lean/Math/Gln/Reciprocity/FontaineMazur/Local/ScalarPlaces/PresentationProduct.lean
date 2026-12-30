import Gln.Reciprocity.FontaineMazur.Local.ScalarPlaces.Presentation

noncomputable section

open MetricLattice

namespace FontaineMazurTheory.Local.NewPlaces

open Bundle IndexRelabelling Move

variable {Λ : DepthSpace} {G : Ground Λ} {S T : G.Sub} {e e₀ : Embedding G.toBundle G.toBundle}

structure Visible (e₀ e : Embedding G.toBundle G.toBundle) : Prop where
  left : ∀ S, e.sub (G.tensor.left S) = G.tensor.left (e₀.sub S)
  right : ∀ B, e.sub (G.tensor.right B) = G.tensor.right B
  comm : ∀ h X, e.sub ((hide G h).sub X) = (hide G h).sub (e.sub X)

theorem Visible.rename (f) : Visible (G.rename f) (G.rename (both f (.refl ℕ))) :=
  ⟨by simp, by simp, by simp [G.rename_rename_sub, both_trans]⟩

theorem rename_perm (P : G.Perms) (f g) (S : G.Sub) :
    (G.rename f).sub ((P.perm g).sub S) = (P.perm (pushPerm f g)).sub ((G.rename f).sub S) :=
  congrArg (·.sub S) (P.perm_trans_rename f g)

theorem Visible.perm (P : G.Perms) (g) : Visible (P.perm g) (P.perm (pushPerm even g)) :=
  ⟨by simp [G.left_eq, rename_perm], P.perm_right g, by simp [rename_perm, pushPerm_pushPerm]⟩

theorem both_ne_both (m n : ℕ) : both even even m ≠ both odd odd n := by
  simp only [both_apply, even_apply, odd_apply]
  split_ifs <;> omega

variable (G) in
def shuffle : Tensor G.toBundle G.toBundle G.toBundle := G.tensorOn _ _ both_ne_both

theorem right_joint (B C : G.Sub) :
    G.tensor.right (joint B C) = (shuffle G).left (G.tensor.right B) ⊔ (shuffle G).right (G.tensor.right C) := by simp [shuffle]

theorem left_left (S : G.Sub) : G.tensor.left (G.tensor.left S) = (shuffle G).left (G.tensor.left S) := by
  rw [shuffle, G.tensorOn_left, both_left, G.left_eq]

theorem left_right (S : G.Sub) : G.tensor.left (G.tensor.right S) = (shuffle G).right (G.tensor.left S) := by
  rw [shuffle, G.tensorOn_right, both_left, G.right_eq]

namespace Source

variable {P P' Q Q' : Source G}

abbrev map (e : Embedding G.toBundle G.toBundle) (P : Source G) : Source G := P.part (e.sub P.space)

theorem Full.map (v : Visible e₀ e) (h : P.Full) : (P.map e).Full := by
  rw [Full, ← v.right, ← map_sup, h, map_top]

theorem length_map (v : Visible e₀ e) (P : Source G) : (P.map e).length = P.length := by
  rw [length, ← v.right, missing_sub e (by finite_degree) P.finDeg]; rfl

theorem loss_map (v : Visible e₀ e) (P : Source G) (hS : S.FinDeg) : (P.map e).loss (e₀.sub S) = P.loss S := by
  rw [loss_eq, length_map v, ← v.right, ← v.left, ← map_sup, missing_sub e (by finite_degree) P.finDeg, loss_eq]; rfl

theorem beyond_map (v : Visible e₀ e) (P Q : Source G) : (P.map e).beyond (Q.map e) = P.beyond Q := by
  have key h k (X B : G.Sub) : widen h k (e.sub X) B = e.sub (widen h k X B) := by rw [map_sup, v.comm, v.right]
  rw [beyond_eq _ _ even_ne_odd, length_map v, key, key, missing_sub e (by finite_degree) (by finite_degree), P.beyond_eq Q even_ne_odd]
  rfl

abbrev mul (P Q : Source G) : Source G :=
  ⟨joint P.kernel Q.kernel, (shuffle G).left P.space ⊓ (shuffle G).right Q.space, P.summand.joint Q.summand, by finite_degree⟩

theorem unit_mul (P Q : Source G) : (P.mul Q).unit = P.unit * Q.unit := P.unit_meet Q

theorem Full.mul (hP : P.Full) (hQ : Q.Full) : (P.mul Q).Full := by
  rw [Full, right_joint, sup_comm, ← inf_sup_kernels, sup_comm P.space, sup_comm Q.space, hP, hQ]; simp

abbrev above (P : Source G) (S : G.Sub) : G.Sub := G.tensor.left S ⊔ G.tensor.right P.kernel

theorem missing_above (P : Source G) (S : G.Sub) : missing (P.above S) P.space = P.unit * (P.length - P.loss S) := by
  rw [loss_eq, sub_sub_cancel, mul_div_cancel₀ _ P.unit_pos.ne']

theorem Full.relVal_above (h : P.Full) (S : G.Sub) : relVal P.space (P.above S) = (1 - val S) * P.unit := by
  rw [relVal_eq_val_sup_sub, sup_comm, full_mono h le_sup_right, Bundle.val_top, G.tensor.dim_sub_val_sup, G.dim_eq]; rfl

theorem above_mul_sup (P Q : Source G) (S T : G.Sub) :
    (P.mul Q).above (G.tensor.left S ⊔ G.tensor.right T) = (shuffle G).left (P.above S) ⊔ (shuffle G).right (Q.above T) := by
  rw [above, right_joint, map_sup, left_left, left_right, Tensor.sup_sup_sup]

section

variable (hP : P.Full) (hQ : Q.Full)
include hP hQ

theorem length_sub_loss_mul (hS : S.FinDeg) (hT : T.FinDeg) :
    (P.mul Q).length - (P.mul Q).loss (G.tensor.left S ⊔ G.tensor.right T) =
      (1 - val T) * (P.length - P.loss S) + (1 - val S) * (Q.length - Q.loss T) := by
  refine mul_left_cancel₀ (P.mul Q).unit_pos.ne' ?_
  rw [← missing_above, above_mul_sup, missing_comm, missing_inf_sup _ P.finDeg (by finite_degree) Q.finDeg (by finite_degree),
    hP.relVal_above, hQ.relVal_above, missing_comm, missing_comm Q.space, missing_above, missing_above, unit_mul]
  ring

theorem length_mul : (P.mul Q).length = P.length + Q.length := by
  simpa [hP.isLoss.bot, hQ.isLoss.bot, (hP.mul hQ).isLoss.bot] using length_sub_loss_mul hP hQ .bot .bot

theorem loss_mul_left_le (hS : S.FinDeg) (hT : T.FinDeg) : (P.mul Q).loss (G.tensor.left S) ≤
    (P.mul Q).loss (G.tensor.left S ⊓ G.tensor.right T) + (1 - val T) * P.loss S + val S * (Q.length - Q.loss T) := by
  have span : P.above S ⊓ P.space ⊔ G.tensor.right P.kernel = P.above S := (sup_comm ..).trans (sup_inf_of_full hP le_sup_right)
  have eq : (P.mul Q).above (G.tensor.left S ⊓ G.tensor.right T) = (shuffle G).left (P.above S) ⊓ (shuffle G).right (Q.above T) ⊔
      ((shuffle G).left (G.tensor.right P.kernel) ⊔ (shuffle G).right (G.tensor.right Q.kernel)) := by
    rw [inf_sup_kernels, above, right_joint, map_inf, left_left, left_right]
  have h₁ := missing_le_add (K := (P.mul Q).above (G.tensor.left S ⊓ G.tensor.right T)) (N := (P.mul Q).space)
    (A := (shuffle G).left (P.above S ⊓ P.space) ⊓ (shuffle G).right Q.space) (full_mono (hP.mul hQ) le_sup_right)
    (inf_le_inf_right _ ((shuffle G).left_mono inf_le_right))
  have sum : (shuffle G).left (P.above S ⊓ P.space) ⊓ (shuffle G).right Q.space ⊔ (P.mul Q).above (G.tensor.left S ⊓ G.tensor.right T) =
      (P.mul Q).above (G.tensor.left S) := by
    rw [eq, sup_left_comm, ← inf_sup_kernels _ (_ ⊓ _), span, sup_comm Q.space, hQ, map_top, inf_top_eq, above.eq_1 (P.mul Q),
      right_joint, left_left, map_sup]
    order
  have h₂ : missing ((P.mul Q).above (G.tensor.left S ⊓ G.tensor.right T)) ((shuffle G).left (P.above S ⊓ P.space) ⊓ (shuffle G).right Q.space) ≤
      missing ((shuffle G).left (G.tensor.right P.kernel) ⊔ (shuffle G).right (Q.above T))
        ((shuffle G).left (P.above S ⊓ P.space) ⊓ (shuffle G).right Q.space) := by
    refine missing_mono ?_ ?_
    · rw [eq, map_sup (shuffle G).right]; order
    · rw [eq, inf_comm, Tensor.inf_inf_sup]; simp only [map_inf]; order
  have part : missing (P.above S ⊓ P.space) (G.tensor.right P.kernel) = P.unit * P.loss S := by
    have split := missing_split (S := P.above S) le_sup_right (le_top.trans (Eq.ge hP))
    rw [missing_above, length, mul_sub, mul_div_cancel₀ _ P.unit_pos.ne'] at split
    rw [missing_comm]; linarith
  have dim : relVal (P.above S ⊓ P.space) (G.tensor.right P.kernel) = val S * P.unit := by
    rw [relVal_eq_val_sup_sub, span, G.tensor.val_sup, G.tensor.val_right, G.dim_eq, unit]; ring
  rw [missing_comm, missing_comm (_ ⊔ _), missing_inf_sup (shuffle G) (by finite_degree) (by finite_degree) Q.finDeg (by finite_degree),
    part, dim, hQ.relVal_above, missing_comm Q.space, missing_above] at h₂
  rw [sum, missing_above, missing_above, unit_mul] at h₁
  exact le_of_mul_le_mul_left (by linarith) (mul_pos P.unit_pos Q.unit_pos)

theorem loss_mul (hS : S.FinDeg) (hT : T.FinDeg) :
    (P.mul Q).loss (G.tensor.left S ⊓ G.tensor.right T) = val T * P.loss S + val S * Q.loss T ∧
    (P.mul Q).loss (G.tensor.left S ⊔ G.tensor.right T) + (P.mul Q).loss (G.tensor.left S ⊓ G.tensor.right T) =
      (P.mul Q).loss (G.tensor.left S) + (P.mul Q).loss (G.tensor.right T) := by
  have l := length_sub_loss_mul hP hQ hS .bot
  have r := length_sub_loss_mul hP hQ .bot hT
  simp only [map_bot, sup_bot_eq, bot_sup_eq, hP.isLoss.bot, hQ.isLoss.bot, Bundle.val_bot] at l r
  constructor <;> linarith [length_sub_loss_mul hP hQ hS hT, length_mul hP hQ, loss_mul_left_le hP hQ hS hT,
    missing_left_right G.tensor hS hT, (hP.mul hQ).isLoss.liouville (G.tensor.finDeg_left hS) (G.tensor.finDeg_right hT)]

theorem mul_beyond (h : P'.beyond P = 0) (k : Q'.beyond Q = 0) : (P'.mul Q').beyond (P.mul Q) = 0 := by
  have ker b (B C : G.Sub) : G.tensor.right ((G.rename (both b b)).sub (joint B C)) =
      (shuffle G).left (G.tensor.right ((G.rename b).sub B)) ⊔ (shuffle G).right (G.tensor.right ((G.rename b).sub C)) := by
    simp [shuffle, G.rename_rename_sub]
  have wide a b (X Y B C : G.Sub) : widen (both a a) (both b b) ((shuffle G).left X ⊓ (shuffle G).right Y) (joint B C) =
      (shuffle G).left (widen a b X B) ⊓ (shuffle G).right (widen a b Y C) ⊔
      ((shuffle G).left (G.tensor.right ((G.rename b).sub B)) ⊔ (shuffle G).right (G.tensor.right ((G.rename b).sub C))) := by
    rw [inf_sup_kernels, ← ker]
    simp [widen, shuffle, G.rename_rename_sub, both_trans]
  refine mul_left_cancel₀ (mul_pos (P'.mul Q').unit_pos (P.mul Q).unit_pos).ne' ?_
  rw [← (hP.mul hQ).missing_fibre _ both_ne_both, wide, wide, ker, mul_zero]
  refine missing_eq_zero ((missing_anti (S' := (shuffle G).left (P'.fst P ⊓ P'.snd P) ⊓ (shuffle G).right (Q'.fst Q ⊓ Q'.snd Q)) ?_ ?_).trans ?_)
  · rw [← Tensor.inf_inf_inf]; exact inf_le_inf le_sup_left le_sup_left
  · rw [← inf_sup_kernels _ (_ ⊓ _), sup_comm (P'.fst P ⊓ _), sup_comm (Q'.fst Q ⊓ _), sup_inf_of_full (hP.widen ..) le_sup_right,
      sup_inf_of_full (hQ.widen ..) le_sup_right]
    exact inf_le_left
  · rw [missing_inf_sup _ (by finite_degree) (by finite_degree) (by finite_degree) (by finite_degree), hP.missing_fibre _ even_ne_odd,
      hQ.missing_fibre _ even_ne_odd, h, k]
    simp

end

end Source

end FontaineMazurTheory.Local.NewPlaces
