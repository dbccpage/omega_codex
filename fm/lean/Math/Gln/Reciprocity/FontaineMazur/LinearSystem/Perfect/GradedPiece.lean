import Gln.Reciprocity.FontaineMazur.LinearSystem.Basic
import Gln.Reciprocity.FontaineMazur.LinearSystem.Perfect.Defs
import Gln.Reciprocity.FontaineMazur.LinearSystem.Perfect.Subquotient
import Gln.Reciprocity.FontaineMazur.LinearSystem.MinimalHeight.SubquotientTensor

noncomputable section

open MetricLattice ValuedModule Matrix
open scoped Kronecker

namespace FontaineMazurTheory.System

variable {Λ : DepthSpace} {M N : System Λ} {ι κ μ : Type} [Fintype ι] [Fintype κ] [Fintype μ] {δ : ι → Λ}
  {T' T : M.Sub ι} {s : ℝ}

structure Inside [DecidableEq ι] (δ : ι → Λ) (T' T : M.Sub ι) (s : ℝ) (N : System Λ) extends
    Interval (M.even T') (M.even T) N.toValuedModule where
  finDeg_up : ∀ {κ : Type} [Fintype κ] {X : N.Sub κ}, M.FinDeg (up X) ↔ N.FinDeg X
  deg_up : ∀ {κ : Type} [Fintype κ] (γ : κ → Λ) (X : N.Sub κ), M.deg (prodTwist δ γ) (up X) =
    M.deg (prodTwist δ γ) (M.left κ T') + (val T - val T') * (N.deg γ X + s * val X)
  up_act : ∀ {κ : Type} [Fintype κ] (m) (X : N.Sub κ), up ((N.act m).app X) = (M.act m.second).app (up X)

namespace Inside

theorem bound_unit (hT' : M.FinDeg T') (h : M.ExcessLE δ (M.even T') (M.even T) s 0) {V} (hV : M.FinDeg V)
    (ge : M.left Unit T' ≤ V) (le : V ≤ M.left Unit T) :
    M.deg (prodTwist δ 0) V - M.deg δ T' ≤ s * (val V - val T') := by
  have mono := Monotone.of_map_inf (reindexSub_inf (M := M.toRankModule) (Equiv.prodPUnit ι))
  have eq (A : M.Sub ι) : reindexSub (Equiv.prodPUnit ι) (M.left Unit A) = M.even A := by
    ext; simp [left]
  have twist : δ ∘ Equiv.prodPUnit ι = prodTwist δ (0 : Unit → Λ) := by ext; simp [prodTwist]
  have := h.bound (hV.reindex (Equiv.prodPUnit ι)) (eq T' ▸ mono ge) (eq T ▸ mono le)
  rw [deg_reindexSub _ _ hV, twist, M.deg_act _ _ hT', val_reindexSub, val_hom_app] at this
  linarith

def names : ℕ ↪ ℕ := IndexRelabelling.join (Move.both (.refl ℕ) IndexRelabelling.even) (IndexRelabelling.odd.trans IndexRelabelling.odd) fun m n => by
  change (if m % 2 = 0 then 2 * (m / 2) else 2 * (2 * (m / 2)) + 1) ≠ 2 * (2 * n + 1) + 1
  split_ifs <;> omega

def regroup (V : M.Sub ((ι × μ) × κ)) : M.Sub (ι × μ × κ) :=
  reindexSub (Equiv.prodAssoc ι μ κ) ((M.act (.rename names)).app V)

theorem val_regroup (V : M.Sub ((ι × μ) × κ)) : val (regroup V) = val V := by simp [regroup]

theorem deg_regroup (ε : μ → Λ) (γ : κ → Λ) {V : M.Sub ((ι × μ) × κ)} (h : M.FinDeg V) :
    M.deg (prodTwist δ (prodTwist ε γ)) (regroup V) = M.deg (prodTwist (prodTwist δ ε) γ) V := by
  rw [regroup, deg_reindexSub _ _ (h.act _), M.deg_act _ _ h]
  congr 1
  exact funext fun _ => (add_assoc ..).symm

theorem second_between (m : Move) (Z : M.Sub κ) :
    (M.act m.second).app (M.between T' T Z) = M.between T' T ((M.act m).app Z) := by
  simp only [between, Hom.app_sup, Hom.app_inf, second_left, second_right]

variable [DecidableEq ι]

theorem exists_system (hT' : M.FinDeg T') (hT : M.FinDeg T) (lt : T' < T)
    (h : M.ExcessLE δ (M.even T') (M.even T) s 0) : ∃ N : System Λ, Nonempty (Inside δ T' T s N) := by
  have pos : 0 < val T - val T' := sub_pos.2 (val_strictMono lt)
  obtain ⟨N, ⟨I⟩⟩ := Interval.exists_rankModule (A' := M.even T') (A := M.even T)
    (by simpa only [lt_iff_le_not_ge, Hom.app_le_app_iff] using lt)
  choose act up_act using fun m : Move =>
    I.exists_hom (M.act m.second) ((M.laws ι).second_even m T') ((M.laws ι).second_even m T)
  have val_up {κ : Type} [Fintype κ] (X : N.Sub κ) :
      val (I.up X) = Fintype.card κ * val T' + (val T - val T') * val X := by simpa using I.val_up X
  refine ⟨{
    toRankModule := N
    FinDeg := fun X => M.FinDeg (I.up X)
    deg := fun {κ} _ γ X =>
      (M.deg (prodTwist δ γ) (I.up X) - M.deg (prodTwist δ γ) (M.left κ T')) / (val T - val T') - s * val X
    act := act
    laws := fun κ _ => (M.laws (ι × κ)).second.of_injective I.up_injective fun m X => up_act m X
    finDeg_closed := ⟨?bot, ?mapSup, ?infComap⟩
    finDeg_top := ?top
    finDeg_act := ?act
    deg_act := ?deg_act
    deg_bot := ?deg_bot
    deg_add_const := ?const
    deg_add_le := ?le
    deg_unit_nonpos := ?nonpos }, ⟨I, Iff.rfl, fun γ X => ?eq, fun m X => up_act m X⟩⟩
  case bot => intro κ _; rw [Set.mem_setOf_eq, I.up_bot]; exact hT'.left
  case mapSup => intro _ _ _ _ X hX t Y hY; rw [Set.mem_setOf_eq, I.up_mapSup]; exact FinDeg.mapSup hX _ hY
  case infComap => intro _ _ _ _ X hX t Y hY; rw [Set.mem_setOf_eq, I.up_infComap]; exact FinDeg.infComap hX _ hY
  case top => rw [I.up_top]; exact hT.left
  case act => intro _ _ m X hX; rw [up_act]; exact hX.act _
  case deg_act => intro _ _ m γ X hX; rw [up_act, M.deg_act _ _ hX, val_hom_app]
  case deg_bot => intro _ _ γ; simp [I.up_bot, left]
  case const =>
    intro κ _ γ c X hX
    have : (prodTwist δ fun k => γ k + c) = fun p => prodTwist δ γ p + c := funext fun _ => (add_assoc ..).symm
    rw [this, M.deg_add_const _ _ hX, M.deg_add_const _ _ hT'.left, val_up, val_left]
    field_simp
    ring
  case le =>
    intro κ μ _ _ t γ ε ht X Y hX hY
    have respects : RespectsTwists ((1 : Matrix ι ι ℚ) ⊗ₖ t) (prodTwist δ γ) (prodTwist δ ε) := by
      rintro ⟨i, m⟩ ⟨j, k⟩ ne
      obtain ⟨rfl, ne'⟩ : i = j ∧ t m k ≠ 0 := by simpa [one_apply] using ne
      exact add_le_add le_rfl (ht m k ne')
    rw [I.up_mapSup, I.up_infComap]
    linear_combination M.deg_add_le respects hX hY / (val T - val T') + s * val_mapSup_add_val_infComap X t Y
  case nonpos =>
    intro X hX
    have := bound_unit hT' h hX (I.le_up X) (I.up_le X)
    rw [sub_nonpos, div_le_iff₀ pos, deg_left _ _ hT']
    simp [val_up] at this ⊢
    linarith
  case eq => dsimp only; rw [sub_add_cancel, mul_div_cancel₀ _ pos.ne', add_sub_cancel]

variable (I : Inside δ T' T s N) {Z : M.Sub κ}

theorem val_up' (X : N.Sub κ) : val (I.up X) = Fintype.card κ * val T' + (val T - val T') * val X := by
  simpa using I.val_up X

include I in
theorem pos' : 0 < val T - val T' := by simpa only [val_hom_app] using I.pos

theorem up_down_between (Z : M.Sub κ) : I.up (I.down (M.between T' T Z)) = M.between T' T Z :=
  I.up_down_of_le le_sup_left (sup_le (Interval.onFst_le I.lt.le) inf_le_left)

theorem up_left (U : N.Sub μ) : I.up (N.left κ U) = regroup (M.left κ (I.up U)) := by
  rw [left, I.up_onFst, I.up_act, regroup, left, app_onFst, (M.laws _).rename_rename, names, IndexRelabelling.even_trans_join]
  rfl

theorem up_right (Z : M.Sub κ) : I.up (N.right μ (I.down (M.between T' T Z))) =
    M.left (μ × κ) T' ⊔ M.left (μ × κ) T ⊓ regroup (M.right (ι × μ) Z) := by
  have l (A : M.Sub ι) : reindexSub (Interval.leftComm ι κ μ) (onSnd μ (M.left κ A)) = M.left (μ × κ) A := by
    ext; simp only [left, mem_reindexSub, mem_onSnd, mem_onFst, Prod.forall]; rfl
  rw [right, I.up_onSnd, I.up_act, up_down_between, second_between, between, onSnd_sup, onSnd_inf, reindexSub_sup,
    reindexSub_inf, l, l]
  congr 2
  have : IndexRelabelling.odd.trans names = IndexRelabelling.odd.trans IndexRelabelling.odd := IndexRelabelling.odd_trans_join ..
  ext
  simp only [regroup, right, app_onSnd, odd, (M.laws _).rename_rename, this, mem_reindexSub, mem_onSnd, Prod.forall]
  exact forall_comm

theorem up_between (U' U : N.Sub μ) (Z : M.Sub κ) :
    I.up (N.between U' U (I.down (M.between T' T Z))) = regroup (M.between (I.up U') (I.up U) Z) := by
  have ge (U : N.Sub μ) : M.left (μ × κ) T' ≤ I.up (N.left κ U) := I.le_up _
  have le : I.up (N.left κ U) ≤ M.left (μ × κ) T := I.up_le _
  rw [between, I.up_sup, I.up_inf, up_right, inf_comm, sup_inf_assoc_of_le _ (ge U), ← sup_assoc,
    sup_of_le_left (ge U'), inf_right_comm, inf_of_le_right le, up_left, up_left]
  simp only [regroup, between, Hom.app_sup, Hom.app_inf, reindexSub_sup, reindexSub_inf]

variable (hT' : M.FinDeg T') (hT : M.FinDeg T) (hZ : M.Independent Z)
include hT' hT hZ

theorem val_down_between : val (I.down (M.between T' T Z)) = val Z := by
  have := I.val_up' (I.down (M.between T' T Z))
  rw [up_down_between, hZ.val_between hT' hT ((Hom.app_le_app_iff _).1 I.lt.le)] at this
  exact mul_left_cancel₀ I.pos'.ne' (add_left_cancel this.symm)

theorem independent : N.Independent (I.down (M.between T' T Z)) := by
  intro μ _ U hU
  have := congr(val $(I.up_between ⊥ U Z))
  rw [val_regroup, hZ.val_between (I.finDeg_up.2 .bot) (I.finDeg_up.2 hU) (I.up_le_up.2 bot_le), between,
    left_bot, bot_sup_eq] at this
  simp only [val_up', val_bot_sub, Fintype.card_prod, Nat.cast_mul] at this
  rw [I.val_down_between hT' hT hZ]
  exact mul_left_cancel₀ I.pos'.ne' (by linarith)

theorem degOn_eq (fin : M.FinDeg Z) (ε : μ → Λ) (γ : κ → Λ) {U' U : N.Sub μ} (hU' : N.FinDeg U')
    (hU : N.FinDeg U) (le : U' ≤ U) : M.degOn (prodTwist δ ε) γ (I.up U') (I.up U) Z =
      (val T - val T') * N.degOn ε γ U' U (I.down (M.between T' T Z)) := by
  have h' := I.finDeg_up.2 hU'
  rw [degOn, degOn, ← deg_regroup _ _ (h'.between (I.finDeg_up.2 hU) fin), ← deg_regroup _ _ h'.left,
    ← up_between, ← up_left]
  simp only [I.deg_up, (I.independent hT' hT hZ).val_between hU' hU le, I.val_down_between hT' hT hZ, val_left]
  ring

end Inside

theorem exists_piece (hT' : M.FinDeg T') (hT : M.FinDeg T) (lt : T' < T)
    (h : M.ExcessLE δ (M.even T') (M.even T) s 0) : ∃ N : System Λ, Nonempty (M.Piece δ T' T s N) := by
  classical
  obtain ⟨N, ⟨I⟩⟩ := Inside.exists_system hT' hT lt h
  have val_down {κ : Type} [Fintype κ] {V} (ge : M.left κ T' ≤ V) (le : V ≤ M.left κ T) :
      (val T - val T') * val (I.down V) = val V - val (M.left κ T') := by
    have := I.val_up' (I.down V)
    rw [I.up_down_of_le ge le] at this
    rw [val_left]; linarith
  have fin {κ : Type} [Fintype κ] {V : M.Sub (ι × κ)} (hV : M.FinDeg V) : N.FinDeg (I.down V) := by
    rw [← I.finDeg_up, I.up_down]; exact hT'.left.sup (hT.left.inf hV)
  refine ⟨N, ⟨I.down, fun {_} _ _ _ le => I.down_mono le, val_down, fin, ?_, ?_, ?_, ?_, I.independent hT' hT, ?_, ?_⟩⟩
  · intro κ _ γ V _ ge le
    have := I.deg_up γ (I.down V)
    rw [I.up_down_of_le ge le] at this
    rw [← val_down ge le]; linarith
  · have := I.deg_up 0 (⊤ : N.Sub Unit)
    rw [I.up_top, ← left, deg_left _ _ hT, deg_left _ _ hT'] at this
    simp at this
    linarith
  · intro κ μ _ _ A B t ht
    have keeps (A : M.Sub ι) := Sub.mem_hom.1 (one_kronecker_mem_hom (M.even A) t)
    have odd := Sub.mem_hom.1 ((M.act (.rename IndexRelabelling.odd)).isLax.mem_hom t ht)
    rw [I.mem_hom, I.up_down_between, I.up_down_between, Sub.mem_hom]
    simp only [between, Sub.mem_sup, Sub.mem_inf]
    rintro _ ⟨x, hx, y, ⟨hy, hy'⟩, rfl⟩
    refine ⟨_, keeps _ x hx, _, ⟨keeps _ y hy, mem_onSnd.2 fun i => ?_⟩, (map_add ..).symm⟩
    simp only [onTuples_one_kronecker]
    exact odd _ (mem_onSnd.1 hy' i)
  · intro κ _ m A
    apply I.up_injective
    rw [I.up_act, I.up_down_between, I.up_down_between, Inside.second_between]
  · intro κ _ γ γ' c w Z hZ
    refine ⟨fin (hT'.between hT hZ.finDeg), I.independent hT' hT hZ.independent, ?_, ?_⟩ <;>
      intro μ _ ε U' U hU' hU le
    · have := hZ.le (prodTwist δ ε) (I.finDeg_up.2 hU') (I.finDeg_up.2 hU) (I.up_le_up.2 le)
      simp only [I.degOn_eq hT' hT hZ.independent hZ.finDeg _ _ hU' hU le, I.val_up'] at this
      exact le_of_mul_le_mul_left (by linarith) I.pos'
    · have := hZ.eq (prodTwist δ ε) (I.finDeg_up.2 hU') (I.finDeg_up.2 hU) (I.up_le_up.2 le)
      simp only [I.degOn_eq hT' hT hZ.independent hZ.finDeg _ _ hU' hU le, I.val_up'] at this
      exact mul_left_cancel₀ I.pos'.ne' (by linarith)
  · intro κ μ _ _ A B t hA hB hP hQ
    simp only [← I.up_injective.eq_iff, I.up_mapSup, I.up_infComap, I.up_down_between]
    exact Minimal.between_operations hT' hT lt.le hA hB hP hQ

end FontaineMazurTheory.System
