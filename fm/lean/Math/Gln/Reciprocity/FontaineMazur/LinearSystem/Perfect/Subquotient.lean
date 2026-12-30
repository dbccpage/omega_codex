import Gln.Reciprocity.FontaineMazur.LinearSystem.Powers

noncomputable section

open MetricLattice ValuedModule Matrix
open scoped Kronecker

namespace FontaineMazurTheory.System

variable {ι κ μ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [Fintype μ] {M : RankModule ℚ} {A' A : M.Sub ι}

structure Interval (A' A : M.Sub ι) (N : ValuedModule ℚ) where
  lt : A' < A
  up : ∀ {κ : Type} [Fintype κ], N.Sub κ → M.Sub (ι × κ)
  le_up : ∀ {κ : Type} [Fintype κ] (X : N.Sub κ), onFst κ A' ≤ up X
  up_le : ∀ {κ : Type} [Fintype κ] (X : N.Sub κ), up X ≤ onFst κ A
  exists_up : ∀ {κ : Type} [Fintype κ] {V}, onFst κ A' ≤ V → V ≤ onFst κ A → ∃ X, up X = V
  mem_hom : ∀ {κ μ : Type} [Fintype κ] [Fintype μ] {X : N.Sub κ} {Y : N.Sub μ} {t : Matrix μ κ ℚ},
    t ∈ X.hom Y ↔ (1 : Matrix ι ι ℚ) ⊗ₖ t ∈ (up X).hom (up Y)
  up_mapSup : ∀ {κ μ : Type} [Fintype κ] [Fintype μ] (X : N.Sub κ) (t : Matrix μ κ ℚ) (Y : N.Sub μ),
    up (X.mapSup t Y) = (up X).mapSup ((1 : Matrix ι ι ℚ) ⊗ₖ t) (up Y)
  up_infComap : ∀ {κ μ : Type} [Fintype κ] [Fintype μ] (X : N.Sub κ) (t : Matrix μ κ ℚ) (Y : N.Sub μ),
    up (X.infComap t Y) = (up X).infComap ((1 : Matrix ι ι ℚ) ⊗ₖ t) (up Y)
  val_up : ∀ {κ : Type} [Fintype κ] (X : N.Sub κ),
    val (up X) = Fintype.card κ * val A' + (val A - val A') * val X

namespace Interval

def homs (V : M.Sub (ι × κ)) (V' : M.Sub (ι × μ)) : Submodule ℚ (Matrix μ κ ℚ) where
  carrier := {t | (1 : Matrix ι ι ℚ) ⊗ₖ t ∈ V.hom V'}
  zero_mem' := by simp
  add_mem' h h' := by simpa only [Set.mem_setOf_eq, kronecker_add] using add_mem (s := V.hom V') h h'
  smul_mem' c _ h := by simpa only [Set.mem_setOf_eq, kronecker_smul] using (V.hom V').smul_mem c h

theorem mem_homs {V : M.Sub (ι × κ)} {V' : M.Sub (ι × μ)} {t} :
    t ∈ homs V V' ↔ (1 : Matrix ι ι ℚ) ⊗ₖ t ∈ V.hom V' := Iff.rfl

theorem one_mem_homs [DecidableEq κ] {V V' : M.Sub (ι × κ)} : 1 ∈ homs V V' ↔ V ≤ V' := by
  rw [mem_homs, one_kronecker_one, Sub.one_mem_hom_iff_le]

theorem one_kronecker_mul {ν τ : Type} (s : Matrix ν μ ℚ) (t : Matrix μ τ ℚ) :
    (1 : Matrix ι ι ℚ) ⊗ₖ (s * t) = (1 : Matrix ι ι ℚ) ⊗ₖ s * (1 : Matrix ι ι ℚ) ⊗ₖ t := by
  rw [← mul_kronecker_mul, one_mul]

omit [DecidableEq ι] in
theorem onFst_le (h : A' ≤ A) : onFst κ A' ≤ onFst κ A := Sub.pi_mono fun _ => h

def valuedModule (lt : A' < A) : ValuedModule ℚ where
  Obj κ _ := {V : M.Sub (ι × κ) // onFst κ A' ≤ V ∧ V ≤ onFst κ A}
  hom X Y := homs X.1 Y.1
  mapSup X t Y := ⟨X.1.mapSup ((1 : Matrix ι ι ℚ) ⊗ₖ t) Y.1, Y.2.1.trans (Sub.right_le_mapSup _ _ _),
    Sub.mapSup_le_iff.2 ⟨Sub.hom_mono X.2.2 le_rfl (one_kronecker_mem_hom A t), Y.2.2⟩⟩
  infComap X t Y := ⟨X.1.infComap ((1 : Matrix ι ι ℚ) ⊗ₖ t) Y.1,
    Sub.le_infComap_iff.2 ⟨X.2.1, Sub.hom_mono le_rfl Y.2.1 (one_kronecker_mem_hom A' t)⟩,
    (Sub.infComap_le_left _ _ _).trans X.2.2⟩
  val {κ} _ X := (val X.1 - Fintype.card κ * val A') / (val A - val A')
  nonempty _ _ := ⟨⟨_, le_rfl, onFst_le lt.le⟩⟩
  one_mem _ := one_mem_homs.2 le_rfl
  mul_mem hs ht := by rw [mem_homs, one_kronecker_mul]; exact Sub.mul_mem_hom hs ht
  mem_mapSup := by simp only [mem_homs, one_kronecker_mul, Sub.mem_mapSup_hom, implies_true]
  mem_infComap := by simp only [mem_homs, one_kronecker_mul, Sub.mem_hom_infComap_iff, implies_true]
  val_mono le := div_le_div_of_nonneg_right (sub_le_sub_right (val_mono (one_mem_homs.1 le)) _)
    (sub_nonneg.2 (val_mono lt.le))
  modular X t Y := by
    linear_combination val_mapSup_add_val_infComap X.1 ((1 : Matrix ι ι ℚ) ⊗ₖ t) Y.1 / (val A - val A')
  eq_of_val_le le ge := Subtype.ext <| eq_of_le_of_val_le (one_mem_homs.1 le) <|
    (sub_le_sub_iff_right _).1 ((div_le_div_iff_of_pos_right (sub_pos.2 (val_strictMono lt))).1 ge)

theorem exists_valuedModule (lt : A' < A) : ∃ N, Nonempty (Interval A' A N) := by
  refine ⟨valuedModule lt, ⟨lt, fun X => X.1, fun X => X.2.1, fun X => X.2.2, fun h h' => ⟨⟨_, h, h'⟩, rfl⟩,
    ?_, fun _ _ _ => rfl, fun _ _ _ => rfl, fun {κ} _ X => ?_⟩⟩
  · intro κ μ _ _ X Y t
    have : X.hom Y = (valuedModule lt).hom X Y := Submodule.copy_eq ..
    rw [this]; rfl
  · have : (val A - val A') * val X = val X.1 - Fintype.card κ * val A' :=
      mul_div_cancel₀ _ (sub_pos.2 (val_strictMono lt)).ne'
    linarith

section

variable {N : ValuedModule ℚ} (I : Interval A' A N)

include I in
theorem pos : 0 < val A - val A' := sub_pos.2 (val_strictMono I.lt)

theorem up_le_up {X Y : N.Sub κ} : I.up X ≤ I.up Y ↔ X ≤ Y := by
  classical
  rw [← Sub.one_mem_hom_iff_le, ← Sub.one_mem_hom_iff_le, I.mem_hom, one_kronecker_one]

theorem up_injective : (I.up (κ := κ)).Injective := fun _ _ h => (I.up_le_up.1 h.le).antisymm (I.up_le_up.1 h.ge)

theorem up_sup (X Y : N.Sub κ) : I.up (X ⊔ Y) = I.up X ⊔ I.up Y := by
  classical
  rw [← Sub.mapSup_one, I.up_mapSup, one_kronecker_one, Sub.mapSup_one]

theorem up_inf (X Y : N.Sub κ) : I.up (X ⊓ Y) = I.up X ⊓ I.up Y := by
  classical
  rw [← Sub.infComap_one, I.up_infComap, one_kronecker_one, Sub.infComap_one]

theorem exists_down (V : M.Sub (ι × κ)) : ∃ X, I.up X = onFst κ A' ⊔ onFst κ A ⊓ V :=
  I.exists_up le_sup_left (sup_le (onFst_le I.lt.le) inf_le_left)

def down (V : M.Sub (ι × κ)) : N.Sub κ := (I.exists_down V).choose

theorem up_down (V : M.Sub (ι × κ)) : I.up (I.down V) = onFst κ A' ⊔ onFst κ A ⊓ V :=
  (I.exists_down V).choose_spec

theorem up_down_of_le {V} (h : onFst κ A' ≤ V) (h' : V ≤ onFst κ A) : I.up (I.down V) = V := by
  rw [up_down, inf_of_le_right h', sup_of_le_right h]

theorem down_mono : Monotone (I.down (κ := κ)) := fun _ _ h => by
  rw [← I.up_le_up, up_down, up_down]; gcongr

theorem dist_up (X Y : N.Sub κ) : dist (I.up X) (I.up Y) = (val A - val A') * dist X Y := by
  simp only [MetricLattice.dist_eq, ← I.up_sup, ← I.up_inf, I.val_up]; ring

include I in
theorem completeSpace : CompleteSpace (N.Sub κ) := by
  have range : Set.range (I.up (κ := κ)) = Set.Icc (onFst κ A') (onFst κ A) :=
    Set.ext fun V => ⟨by rintro ⟨X, rfl⟩; exact ⟨I.le_up X, I.up_le X⟩, fun h => I.exists_up h.1 h.2⟩
  have anti : AntilipschitzWith (val A - val A')⁻¹.toNNReal (I.up (κ := κ)) := .of_le_mul_dist fun X Y => by
    rw [Real.coe_toNNReal _ (inv_pos.2 I.pos).le, dist_up, inv_mul_cancel_left₀ I.pos.ne']
  exact (anti.isUniformInducing (LipschitzWith.of_dist_le' fun X Y => (I.dist_up X Y).le).uniformContinuous).completeSpace
    (range ▸ isClosed_Icc.isComplete)

theorem exists_hom (φ : M.toValuedModule.Hom M.toValuedModule) (h' : φ.app A' = A') (h : φ.app A = A) :
    ∃ ψ : N.Hom N, ∀ {κ : Type} [Fintype κ] (X : N.Sub κ), I.up (ψ.app X) = φ.app (I.up X) := by
  have key {κ : Type} [Fintype κ] (X : N.Sub κ) : I.up (I.down (φ.app (I.up X))) = φ.app (I.up X) :=
    I.up_down_of_le (by simpa only [app_onFst, h'] using φ.app_le_app_iff.2 (I.le_up X))
      (by simpa only [app_onFst, h] using φ.app_le_app_iff.2 (I.up_le X))
  have val_eq {κ : Type} [Fintype κ] (X : N.Sub κ) : val (I.down (φ.app (I.up X))) = val X := by
    have := congr(val $(key X))
    rw [val_hom_app, I.val_up, I.val_up] at this
    exact mul_left_cancel₀ I.pos.ne' (add_left_cancel this)
  exact ⟨{
    app X := I.down (φ.app (I.up X))
    app_infComap X t Y := I.up_injective (by rw [key, I.up_infComap, I.up_infComap, key, key, φ.app_infComap])
    val_sub X Y := by rw [val_eq, val_eq] }, key⟩

end

theorem exists_rankModule (lt : A' < A) : ∃ N : RankModule ℚ, Nonempty (Interval A' A N.toValuedModule) := by
  obtain ⟨N, ⟨I⟩⟩ := exists_valuedModule lt
  have bot (κ : Type) [Fintype κ] : I.up (I.down ⊥) = onFst κ A' := by simp [up_down]
  have top (κ : Type) [Fintype κ] : I.up (I.down ⊤) = onFst κ A := by simp [up_down, onFst_le lt.le]
  have val_bot (κ : Type) [Fintype κ] : val (I.down (κ := κ) ⊥) = 0 := by
    have := I.val_up (I.down (κ := κ) ⊥)
    rw [bot, val_onFst] at this
    exact mul_left_cancel₀ I.pos.ne' (by linarith)
  have val_top (κ : Type) [Fintype κ] : val (I.down (κ := κ) ⊤) = Fintype.card κ := by
    have := I.val_up (I.down (κ := κ) ⊤)
    rw [top, val_onFst] at this
    exact mul_left_cancel₀ I.pos.ne' (by linarith)
  exact ⟨{
    toValuedModule := N
    boundedOrder κ _ :=
      { bot := I.down ⊥
        top := I.down ⊤
        bot_le X := I.up_le_up.1 ((bot κ).trans_le (I.le_up X))
        le_top X := I.up_le_up.1 ((I.up_le X).trans (top κ).ge) }
    completeSpace _ _ := I.completeSpace
    valuation_bot := val_bot
    val_top := val_top }, ⟨I⟩⟩

variable {N : RankModule ℚ} (I : Interval A' A N.toValuedModule)

theorem up_bot : I.up (⊥ : N.Sub κ) = onFst κ A' :=
  (eq_of_le_of_val_le (I.le_up _) (by simp [I.val_up])).symm

theorem up_top : I.up (⊤ : N.Sub κ) = onFst κ A :=
  eq_of_le_of_val_le (I.up_le _) (by rw [I.val_up, val_onFst, val_top_sub]; linarith)

theorem mem_up_pi {τ : μ → Type} [∀ j, Fintype (τ j)] (e : (Σ j, τ j) ≃ κ) (S : ∀ j, N.Sub (τ j)) {x} :
    x ∈ I.up (Sub.pi e S) ↔ ∀ j, (fun p : ι × τ j => x (p.1, e ⟨j, p.2⟩)) ∈ I.up (S j) := by
  classical
  have eq : Sub.pi e S = Finset.univ.inf fun j => (S j).comap (selectionMatrix ℚ (e ∘ .mk j)) := by
    ext; simp [Sub.mem_finset_inf, onTuples_selectionMatrix]
  have select (j) : ((1 : Matrix ι ι ℚ) ⊗ₖ selectionMatrix ℚ (e ∘ .mk j)).onTuples M.Carrier x =
      fun p : ι × τ j => x (p.1, e ⟨j, p.2⟩) := by
    ext ⟨i, k⟩; rw [onTuples_one_kronecker, onTuples_selectionMatrix]; rfl
  have key (s : Finset μ) : x ∈ I.up (s.inf fun j => (S j).comap (selectionMatrix ℚ (e ∘ .mk j))) ↔
      x ∈ onFst κ A ∧ ∀ j ∈ s, (fun p : ι × τ j => x (p.1, e ⟨j, p.2⟩)) ∈ I.up (S j) := by
    induction s using Finset.induction with
    | empty => simp [up_top]
    | insert j s _ ih =>
      rw [Finset.inf_insert, up_inf, Sub.mem_inf, ih, Sub.comap, I.up_infComap, Sub.mem_infComap, up_top, select,
        Finset.forall_mem_insert]
      tauto
  rw [eq, key]
  refine ⟨fun h j => h.2 j (Finset.mem_univ j), fun h => ⟨mem_onFst.2 fun k => ?_, fun j _ => h j⟩⟩
  obtain ⟨⟨j, k⟩, rfl⟩ := e.surjective k
  exact mem_onFst.1 (Sub.le_def.1 (I.up_le _) _ (h j)) k

theorem up_onFst (X : N.Sub μ) : I.up (onFst κ X) = reindexSub (Equiv.prodAssoc ι μ κ) (onFst κ (I.up X)) := by
  ext x
  rw [mem_reindexSub, mem_onFst]
  exact I.mem_up_pi ..

variable (ι κ μ) in
def leftComm : μ × ι × κ ≃ ι × μ × κ :=
  ⟨fun p => (p.2.1, p.1, p.2.2), fun p => (p.2.1, p.1, p.2.2), fun _ => rfl, fun _ => rfl⟩

theorem up_onSnd (X : N.Sub κ) : I.up (onSnd μ X) = reindexSub (leftComm ι κ μ) (onSnd μ (I.up X)) := by
  ext x
  rw [mem_reindexSub, mem_onSnd]
  exact I.mem_up_pi ..

end Interval

end FontaineMazurTheory.System
