import Gln.Reciprocity.FontaineMazur.LinearSystem.Constants.System
import Gln.Reciprocity.FontaineMazur.LinearSystem.Constants.Rational

noncomputable section

open Discrete Filter MetricLattice ValuedModule Matrix
open Fintype (card)

namespace FontaineMazurTheory.System

variable {Λ : DepthSpace} {M N : System Λ}

namespace Constants.Amplifies

variable {α β ι κ : Type} [Fintype α] [AddCommGroup α] [Fintype β] [AddCommGroup β] [Fintype ι] [Fintype κ]
  (A : Amplifies M N)

theorem deg_up_unit (δ : ι → Λ) {S : M.Sub ι} (h : M.FinDeg S) :
    N.deg δ (A.up default (onSnd Unit S)) = M.deg δ S := by
  have : δ ∘ Prod.snd = prodTwist (0 : Unit → Λ) δ := funext fun _ => (zero_add _).symm
  simp [A.deg_up _ _ h.onSnd, this, deg_onSnd _ _ h]

def map : M.Map N where
  toHom :=
    { app S := A.up default (onSnd Unit S)
      app_infComap S t T := by rw [← A.up_infComap, blocks_eq, onSnd_infComap]
      val_sub S T := by simp [A.val_up] }
  app_act m S := by
    change A.up _ _ = (N.act m).app (A.up _ _)
    rw [A.act_up, app_onSnd, Unique.eq_default (Slot.map ..)]
  finDeg h := A.finDeg_up _ h.onSnd
  le_deg h := (A.deg_up_unit 0 h).ge
  deg_sub δ _ h := congr($(A.deg_up_unit δ h) - $(A.deg_up_unit 0 h))

def cross (s : Slot (α × β)) (V : M.Sub ((α × ι) × β × κ)) : N.Sub (ι × κ) :=
  A.up s (reindexSub (Equiv.prodProdProdComm α ι β κ) V)

variable (s : Slot (α × β)) (V V' : M.Sub ((α × ι) × β × κ))

theorem cross_inf : A.cross s V ⊓ A.cross s V' = A.cross s (V ⊓ V') := by
  simp only [cross, reindexSub_inf, A.up_inf]

theorem cross_sup : A.cross s V ⊔ A.cross s V' = A.cross s (V ⊔ V') := by
  simp only [cross, reindexSub_sup, A.up_sup]

theorem val_cross : val (A.cross s V) = val V / (card α * card β) := by simp [cross, A.val_up]

variable {s V}

theorem deg_cross (δ γ) (h : M.FinDeg V) : N.deg (prodTwist δ γ) (A.cross s V) =
    M.deg (prodTwist (δ ∘ Prod.snd) (γ ∘ Prod.snd)) V / (card α * card β) := by
  rw [cross, A.deg_up _ _ (h.reindex _), deg_reindexSub _ _ h, Fintype.card_prod, Nat.cast_mul]; rfl

theorem left_up {p : Slot α} (h : s.part .inl = p.map IndexRelabelling.even) (T : M.Sub (α × ι)) :
    N.left κ (A.up p T) = A.cross s (M.left (β × κ) T) := by
  ext y
  simp only [left, even, A.act_up, names, ← h, A.up_part, mem_onFst]
  refine (A.mem_up_iff s _ (fun k i => (i, k)) (fun x => ?_) y).symm
  simp only [mem_reindexSub, mem_onFst, Summand.mem_lift]
  constructor
  · rintro h k ⟨a, b⟩ (rfl : a = 0)
    simpa using h (b, k)
  · exact fun h q => by simpa using h q.2 (0, q.1) rfl

theorem right_up {q : Slot β} (h : s.part .inr = q.map IndexRelabelling.odd) (Z : M.Sub (β × κ)) :
    N.right ι (A.up q Z) = A.cross s (M.right (α × ι) Z) := by
  ext y
  simp only [right, odd, A.act_up, names, ← h, A.up_part, mem_onSnd]
  refine (A.mem_up_iff s _ (fun i k => (i, k)) (fun x => ?_) y).symm
  simp only [mem_reindexSub, mem_onSnd, Summand.mem_lift]
  constructor
  · rintro h i ⟨a, b⟩ (rfl : b = 0)
    simpa using h (a, i)
  · exact fun h q => by simpa using h q.2 (q.1, 0) rfl

include A

theorem dimsMultiply (dims : M.DimsMultiply) : N.DimsMultiply := by
  intro κ _ Z ι _ X hX
  obtain ⟨J, T, hT, rfl⟩ := (A.eventually_up hX).exists
  refine A.induction Z (isClosed_eq (by fun_prop) (by fun_prop)) fun K Z => ?_
  obtain ⟨s, l, r⟩ := (Slot.std J).exists_prod (.std K)
  rw [A.left_up l, A.right_up r, cross_inf, val_cross, dims Z hT, A.val_up, A.val_up, div_mul_div_comm]

theorem isMultiplicative (dims : M.DimsMultiply) (mul : M.IsMultiplicative) : N.IsMultiplicative where
  isNeutral := by
    have := A.deg_up_unit (0 : Unit → Λ) .top
    rw [onSnd_top, A.up_top] at this
    exact this.trans mul.isNeutral
  independent _ := A.dimsMultiply dims _
  degMultiplies γ Y hY ι _ δ X' X hX' hX le := by
    obtain ⟨J, ⟨T', hT', rfl⟩, T, hT, rfl⟩ := ((A.eventually_up hX').and (A.eventually_up hX)).exists
    obtain ⟨K, Z, hZ, rfl⟩ := (A.eventually_up hY).exists
    obtain ⟨s, l, r⟩ := (Slot.std J).exists_prod (.std K)
    have eq := mul.degMultiplies (γ ∘ Prod.snd) hZ (δ ∘ Prod.snd) hT' hT (A.up_le_up.1 le)
    simp only [degOn, between, A.left_up l, A.right_up r, cross_inf, cross_sup, A.val_up] at eq ⊢
    rw [A.deg_cross _ _ (hT'.left.sup (hT.left.inf hZ.right)), A.deg_cross _ _ hT'.left, A.deg_up _ _ hT,
      A.deg_up _ _ hT', A.deg_up _ _ hZ]
    linear_combination eq / (card (Pattern J) * card (Pattern K))

theorem hasConstants (neutral : M.IsNeutral) : N.HasConstants := fun n pos => by
  have : Nonempty (Fin n) := ⟨⟨0, pos⟩⟩
  obtain ⟨K, -, ⟨e⟩⟩ := exists_disjoint_pattern_equiv (Fin n) ∅
  obtain ⟨c, h⟩ := exists_rationalHom (ι := Pattern K × Unit) neutral
    (LinearEquiv.funCongrLeft ℚ ℚ ((Equiv.prodPUnit _).trans e))
  refine ⟨(A.latticeHom (.std K)).comp c, fun V => ⟨(A.val_up _ (c V)).trans ?_, A.finDeg_up _ (h V).2.1, ?_⟩⟩
  · rw [(h V).1, Fintype.card_congr e, Fintype.card_fin]
  · exact (div_nonneg (h V).2.2 (Nat.cast_nonneg _)).trans (A.deg_up 0 (.std K) (h V).2.1).ge

end Constants.Amplifies

theorem exists_hasConstants (dims : M.DimsMultiply) (mul : M.IsMultiplicative) :
    ∃ N : System Λ, N.DimsMultiply ∧ N.IsMultiplicative ∧ N.HasConstants ∧ Nonempty (M.Map N) :=
  let ⟨N, ⟨A⟩⟩ := Constants.exists_amplifies M
  ⟨N, A.dimsMultiply dims, A.isMultiplicative dims mul, A.hasConstants mul.isNeutral, ⟨A.map⟩⟩

end FontaineMazurTheory.System
