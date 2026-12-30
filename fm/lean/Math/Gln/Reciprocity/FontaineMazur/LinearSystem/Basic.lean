import Gln.Reciprocity.FontaineMazur.LinearSystem.Powers

noncomputable section

open MetricLattice ValuedModule Matrix

namespace FontaineMazurTheory.System

variable {Λ : DepthSpace} {ι κ μ : Type} [Fintype ι] [Fintype κ] [Fintype μ] {M : System Λ}
  {A B T' T : M.Sub ι} {C Z : M.Sub κ} {t : Matrix κ ι ℚ}

@[simp] theorem FinDeg.bot : M.FinDeg (⊥ : M.Sub ι) := M.finDeg_closed.bot ι
@[simp] theorem FinDeg.top : M.FinDeg (⊤ : M.Sub ι) := M.finDeg_closed.top M.finDeg_top ι
theorem FinDeg.sup (hA : M.FinDeg A) (hB : M.FinDeg B) : M.FinDeg (A ⊔ B) := M.finDeg_closed.sup hA hB
theorem FinDeg.inf (hA : M.FinDeg A) (hB : M.FinDeg B) : M.FinDeg (A ⊓ B) := M.finDeg_closed.inf hA hB
theorem FinDeg.mapSup (hA : M.FinDeg A) (t : Matrix κ ι ℚ) (hC : M.FinDeg C) : M.FinDeg (A.mapSup t C) :=
  M.finDeg_closed.mapSup hA t hC
theorem FinDeg.infComap (hA : M.FinDeg A) (t : Matrix κ ι ℚ) (hC : M.FinDeg C) : M.FinDeg (A.infComap t C) :=
  M.finDeg_closed.infComap hA t hC
theorem FinDeg.map (hA : M.FinDeg A) (t : Matrix κ ι ℚ) : M.FinDeg (A.map t) := hA.mapSup t .bot
theorem FinDeg.infKer (hA : M.FinDeg A) (t : Matrix κ ι ℚ) : M.FinDeg (A.infKer t) := hA.infComap t .bot
theorem FinDeg.comap (hC : M.FinDeg C) (t : Matrix κ ι ℚ) : M.FinDeg (C.comap t) := FinDeg.top.infComap t hC
theorem FinDeg.reindex (hA : M.FinDeg A) (e : ι ≃ κ) : M.FinDeg (reindexSub e A) := hA.comap _
theorem FinDeg.act (hA : M.FinDeg A) (m : Move) : M.FinDeg ((M.act m).app A) := M.finDeg_act m hA
theorem FinDeg.pi {τ : κ → Type} [∀ j, Fintype (τ j)] {e : (Σ j, τ j) ≃ ι} {S : ∀ j, M.Sub (τ j)}
    (h : ∀ j, M.FinDeg (S j)) : M.FinDeg (Sub.pi e S) := M.finDeg_closed.pi h
theorem FinDeg.directSum (hA : M.FinDeg A) (hC : M.FinDeg C) : M.FinDeg (A.directSum C) :=
  M.finDeg_closed.directSum hA hC
theorem FinDeg.onFst (hA : M.FinDeg A) : M.FinDeg (onFst κ A) := .pi fun _ => hA
theorem FinDeg.onSnd (hA : M.FinDeg A) : M.FinDeg (onSnd κ A) := .pi fun _ => hA
theorem FinDeg.left (hA : M.FinDeg A) : M.FinDeg (M.left κ A) := (hA.act _).onFst
theorem FinDeg.right (hA : M.FinDeg A) : M.FinDeg (M.right κ A) := (hA.act _).onSnd
theorem FinDeg.between (hT' : M.FinDeg T') (hT : M.FinDeg T) (hZ : M.FinDeg Z) : M.FinDeg (M.between T' T Z) :=
  hT'.left.sup (hT.left.inf hZ.right)

attribute [simp] deg_bot

omit [Fintype ι] in
theorem respectsTwists_one [DecidableEq ι] {δ δ' : ι → Λ} (h : δ ≤ δ') : RespectsTwists 1 δ δ' := fun k i ne => by
  obtain rfl : k = i := by_contra fun h => ne (one_apply_ne h)
  exact h k

omit [Fintype ι] [Fintype κ] in
theorem respectsTwists_selection {f : κ → ι} {δ : ι → Λ} {γ : κ → Λ} (h : ∀ k, δ (f k) ≤ γ k) :
    RespectsTwists (selectionMatrix ℚ f) δ γ := fun k i ne => by
  obtain rfl : f k = i := by_contra fun h => ne (by simp [selectionMatrix, h, Ne.symm h])
  exact h k

theorem deg_supermodular (δ) (hA : M.FinDeg A) (hB : M.FinDeg B) : M.deg δ A + M.deg δ B ≤ M.deg δ (A ⊓ B) + M.deg δ (A ⊔ B) := by
  classical simpa using M.deg_add_le (respectsTwists_one (le_refl δ)) hA hB
theorem deg_le_infKer_add_map {δ γ} (h : RespectsTwists t δ γ) (hA : M.FinDeg A) : M.deg δ A ≤ M.deg δ (A.infKer t) + M.deg γ (A.map t) := by
  have := M.deg_add_le h hA .bot
  rwa [deg_bot, add_zero] at this

theorem deg_of_split {δ γ} {s : Matrix ι κ ℚ} (ht : RespectsTwists t δ γ) (hs : RespectsTwists s γ δ) (hA : M.FinDeg A)
    (into : t ∈ A.hom C) (back : s ∈ C.hom A) (inv : ∀ y ∈ C, t.onTuples M.Carrier (s.onTuples M.Carrier y) = y) :
    M.deg δ A = M.deg δ (A.infKer t) + M.deg γ C := by
  have e₁ : A.map t = C := le_antisymm (Sub.map_le_iff_forall_onTuples_mem.2 into)
    (Sub.le_def.2 fun y hy => Sub.mem_map.2 ⟨_, back y hy, inv y hy⟩)
  have e₂ : C.infComap s (A.infKer t) = ⊥ := le_bot_iff.1 <| Sub.le_def.2 fun y hy => by
    simp only [Sub.mem_infComap, Sub.mem_infKer] at hy
    rw [Sub.mem_bot, ← inv y hy.1, hy.2.2]
  have e₃ : C.mapSup s (A.infKer t) = A := le_antisymm (Sub.mapSup_le_iff.2 ⟨back, Sub.infComap_le_left ..⟩) <|
    Sub.le_def.2 fun x hx => Sub.mem_mapSup.2 ⟨_, into x hx, _,
      Sub.mem_infKer.2 ⟨sub_mem hx (back _ (into x hx)), by rw [map_sub, inv _ (into x hx), sub_self]⟩, add_sub_cancel ..⟩
  have h₁ := deg_le_infKer_add_map ht hA
  have h₂ := M.deg_add_le hs (e₁ ▸ hA.map t) (hA.infKer t)
  rw [e₁] at h₁
  rw [e₂, e₃, deg_bot] at h₂
  linarith
theorem deg_map_of_leftInverse {δ γ} {s : Matrix ι κ ℚ} (ht : RespectsTwists t δ γ) (hs : RespectsTwists s γ δ) (hA : M.FinDeg A)
    (inv : ∀ x ∈ A, s.onTuples M.Carrier (t.onTuples M.Carrier x) = x) : M.deg γ (A.map t) = M.deg δ A := by
  have ker : A.infKer t = ⊥ := le_bot_iff.1 <| Sub.le_def.2 fun x hx => by
    rw [Sub.mem_infKer] at hx
    rw [Sub.mem_bot, ← inv x hx.1, hx.2, map_zero]
  rw [deg_of_split (C := A.map t) ht hs hA (Sub.mem_hom_mapSup _ _ _), ker, deg_bot, zero_add]
  all_goals
    intro y hy
    obtain ⟨x, hx, rfl⟩ := Sub.mem_map.1 hy
    simp only [inv x hx, hx]
theorem deg_reindexSub (e : ι ≃ κ) (γ) (hA : M.FinDeg A) : M.deg γ (reindexSub e A) = M.deg (γ ∘ e) A := by
  rw [reindexSub_eq_map]
  exact deg_map_of_leftInverse (s := selectionMatrix ℚ e) (respectsTwists_selection (by simp))
    (respectsTwists_selection (by simp)) hA (by simp [onTuples_selectionMatrix, Function.comp_assoc])
theorem deg_pi {τ : κ → Type} [∀ j, Fintype (τ j)] (e : (Σ j, τ j) ≃ ι) (δ) {S : ∀ j, M.Sub (τ j)} (h : ∀ j, M.FinDeg (S j)) :
    M.deg δ (Sub.pi e S) = ∑ j, M.deg (fun i => δ (e ⟨j, i⟩)) (S j) := by
  classical
  suffices ∀ s : Finset κ, M.deg δ (Sub.pi e fun j => if j ∈ s then S j else ⊥) =
      ∑ j ∈ s, M.deg (fun i => δ (e ⟨j, i⟩)) (S j) by simpa using this .univ
  intro s
  induction s using Finset.induction with
  | empty => simp
  | insert j s hj ih =>
    obtain ⟨back, into⟩ := (Sub.eq_pi_iff (e := e) (S := fun k => if k ∈ insert j s then S k else ⊥)).1 rfl j
    rw [deg_of_split (γ := fun i => δ (e ⟨j, i⟩)) (t := selectionMatrix ℚ (e ∘ .mk j))
      (s := (1 : Matrix ι ι ℚ).submatrix id (e ∘ .mk j)) (respectsTwists_selection fun _ => le_rfl)
      (fun k i ne => respectsTwists_one (le_refl δ) _ _ ne) (.pi fun k => by split_ifs <;> simp [h]) into back,
      Finset.sum_insert hj, ← ih, add_comm, if_pos (s.mem_insert_self j)]
    · congr 2
      ext x
      simp only [Sub.mem_infKer, Sub.mem_pi, onTuples_selectionMatrix]
      refine ⟨fun H k => ?_, fun H => ⟨fun k => ?_, by simpa [hj] using H j⟩⟩ <;> obtain rfl | ne := eq_or_ne k j
      · simp [hj, H.2]
      · simpa [ne] using H.1 k
      · have : x ∘ e ∘ .mk k = 0 := by simpa [hj] using H k
        simp [this]
      · simpa [ne] using H k
    · intro y _
      rw [← onTuples_mul, selectionMatrix_mul, submatrix_submatrix, Function.id_comp, Function.comp_id,
        submatrix_one _ (e.injective.comp sigma_mk_injective), onTuples_one]
theorem deg_directSum (δ) (hA : M.FinDeg A) (hC : M.FinDeg C) : M.deg δ (A.directSum C) = M.deg (δ ∘ .inl) A + M.deg (δ ∘ .inr) C := by
  rw [Sub.directSum, deg_pi _ _ (by rintro (_ | _); exacts [hA, hC]), Fintype.sum_bool, add_comm]
  rfl
theorem deg_top (δ : ι → Λ) : M.deg δ ⊤ = Fintype.card ι * M.deg 0 (⊤ : M.Sub Unit) + ∑ i, size (δ i) := by
  have := fun i => M.deg_add_const (0 : Unit → Λ) (δ i) .top
  simp only [Pi.zero_apply, zero_add] at this
  rw [← Sub.top_pow, Sub.pow, Sub.box, deg_pi _ _ fun _ => .top]
  simp [this, Finset.sum_add_distrib]
theorem IsNeutral.deg_top (h : M.IsNeutral) (δ : ι → Λ) : M.deg δ ⊤ = ∑ i, size (δ i) := by
  rw [System.deg_top, h]; simp
theorem deg_nonpos (hA : M.FinDeg A) : M.deg 0 A ≤ 0 := by
  classical
  suffices ∀ (s : Finset ι) {A : M.Sub ι}, M.FinDeg A → (∀ x ∈ A, ∀ i ∉ s, x i = 0) → M.deg 0 A ≤ 0 from
    this .univ hA (by simp)
  intro s
  induction s using Finset.induction with
  | empty =>
    intro A _ h
    obtain rfl : A = ⊥ := le_bot_iff.1 <| Sub.le_def.2 fun x hx => Sub.mem_bot.2 (funext fun i => h x hx i (by simp))
    simp
  | insert j s _ ih =>
    intro A hA h
    refine (deg_le_infKer_add_map (t := selectionMatrix ℚ fun _ : Unit => j) (γ := 0) (fun _ _ _ => le_rfl) hA).trans
      (add_nonpos (ih (hA.infKer _) fun x hx i hi => ?_) (M.deg_unit_nonpos (hA.map _)))
    rw [Sub.mem_infKer, onTuples_selectionMatrix] at hx
    obtain rfl | ne := eq_or_ne i j
    · exact congrFun hx.2 ()
    · exact h x hx.1 i (by simp [ne, hi])
theorem deg_onFst (δ γ) (hT : M.FinDeg T) : M.deg (prodTwist δ γ) (onFst κ T) = Fintype.card κ * M.deg δ T + (∑ k, size (γ k)) * val T := by
  rw [onFst, deg_pi _ _ fun _ => hT]
  simp [prodTwist, M.deg_add_const _ _ hT, Finset.sum_add_distrib, Finset.sum_mul]
theorem deg_onSnd (δ γ) (hZ : M.FinDeg Z) : M.deg (prodTwist δ γ) (onSnd ι Z) = Fintype.card ι * M.deg γ Z + (∑ i, size (δ i)) * val Z := by
  rw [onSnd, deg_pi _ _ fun _ => hZ]
  simp [prodTwist, add_comm (δ _), M.deg_add_const _ _ hZ, Finset.sum_add_distrib, Finset.sum_mul]
theorem deg_left (δ γ) (hT : M.FinDeg T) : M.deg (prodTwist δ γ) (M.left κ T) = Fintype.card κ * M.deg δ T + (∑ k, size (γ k)) * val T := by
  rw [left, deg_onFst _ _ (hT.act _), M.deg_act _ _ hT, val_hom_app]
theorem deg_right (δ γ) (hZ : M.FinDeg Z) : M.deg (prodTwist δ γ) (M.right ι Z) = Fintype.card ι * M.deg γ Z + (∑ i, size (δ i)) * val Z := by
  rw [right, deg_onSnd _ _ (hZ.act _), M.deg_act _ _ hZ, val_hom_app]
theorem deg_sub_mono {δ δ' : ι → Λ} (h : δ ≤ δ') (hA : M.FinDeg A) (hB : M.FinDeg B) (le : A ≤ B) : M.deg δ' A - M.deg δ A ≤ M.deg δ' B - M.deg δ B := by
  classical
  have := M.deg_add_le (respectsTwists_one h) hB hA
  simp only [Sub.infComap_one, Sub.mapSup_one, inf_eq_right.2 le, sup_eq_left.2 le] at this
  linarith
theorem abs_vol_sub_le {δ δ' : ι → Λ} {c : Λ} (h : ∀ i, |δ i - δ' i| ≤ c) (hA : M.FinDeg A) (hB : M.FinDeg B) :
    |(M.deg δ A - M.deg δ' A) - (M.deg δ B - M.deg δ' B)| ≤ size c * dist A B := by
  have h₁ : δ ≤ fun i => δ' i + c := fun i => sub_le_iff_le_add'.1 ((le_abs_self _).trans (h i))
  have h₂ : δ' ≤ fun i => δ i + c := fun i => sub_le_iff_le_add'.1 ((le_abs_self _).trans (abs_sub_comm (δ i) _ ▸ h i))
  have hI := hA.inf hB
  have a := deg_sub_mono h₁ hI hA inf_le_left
  have b := deg_sub_mono h₁ hI hB inf_le_right
  have a' := deg_sub_mono h₂ hI hA inf_le_left
  have b' := deg_sub_mono h₂ hI hB inf_le_right
  simp only [M.deg_add_const, hA, hB, hI] at a b a' b'
  rw [dist_eq_val_add_sub, abs_le]
  constructor <;> linarith
theorem exists_lipschitz_vol (δ δ' : ι → Λ) : ∃ K > 0, ∀ {M : System Λ} {A B : M.Sub ι}, M.FinDeg A → M.FinDeg B →
    |(M.deg δ A - M.deg δ' A) - (M.deg δ B - M.deg δ' B)| ≤ K * dist A B := by
  obtain ⟨c, hc⟩ := Finite.exists_le fun i => |δ i - δ' i|
  exact ⟨max (size c) 1, by positivity, fun hA hB => (abs_vol_sub_le hc hA hB).trans (by gcongr; simp)⟩
theorem exists_deg_le (δ : ι → Λ) : ∃ K > 0, ∀ {M : System Λ} {A : M.Sub ι}, M.FinDeg A → M.deg δ A ≤ K * val A := by
  obtain ⟨K, pos, h⟩ := exists_lipschitz_vol δ 0
  refine ⟨K, pos, fun hA => ?_⟩
  have := le_of_abs_le (h hA .bot)
  rw [dist_comm, dist_of_le bot_le] at this
  simp only [deg_bot, val_bot_sub] at this
  linarith [deg_nonpos hA]
theorem IsComplete.isClosed (h : M.IsComplete) (δ : ι → Λ) (c : ℝ) : IsClosed {S : M.Sub ι | M.FinDeg S ∧ c ≤ M.deg δ S} := by
  obtain ⟨K, pos, lip⟩ := exists_lipschitz_vol δ 0
  refine IsSeqClosed.isClosed fun u S hu lim => ?_
  have key {B} (hB : M.FinDeg B) {ε : ℝ} (hε : 0 < ε) :
      M.FinDeg S ∧ c - (M.deg δ B - M.deg 0 B) - (K * dist S B + ε) ≤ M.deg 0 S := by
    refine (h ι _).mem_of_tendsto lim ?_
    filter_upwards [((lim.dist (tendsto_const_nhds (x := B))).const_mul K).eventually_lt_const (lt_add_of_pos_right _ hε)] with n hn
    exact ⟨(hu n).1, by linarith [(hu n).2, le_of_abs_le (lip (hu n).1 hB)]⟩
  have hS := (key .bot one_pos).1
  refine ⟨hS, le_of_forall_pos_le_add fun ε hε => ?_⟩
  have := (key hS hε).2
  rw [dist_self] at this
  linarith

@[simp] theorem left_bot : M.left κ (⊥ : M.Sub ι) = ⊥ := by simp [left]
@[simp] theorem left_top : M.left κ (⊤ : M.Sub ι) = ⊤ := by simp [left]
@[simp] theorem right_bot : M.right κ (⊥ : M.Sub ι) = ⊥ := by simp [right]
@[simp] theorem right_top : M.right κ (⊤ : M.Sub ι) = ⊤ := by simp [right]
theorem left_inf (A B : M.Sub ι) : M.left κ (A ⊓ B) = M.left κ A ⊓ M.left κ B := by simp only [left, Hom.app_inf, onFst_inf]
theorem left_sup (A B : M.Sub ι) : M.left κ (A ⊔ B) = M.left κ A ⊔ M.left κ B := by simp only [left, Hom.app_sup, onFst_sup]
theorem right_inf (A B : M.Sub ι) : M.right κ (A ⊓ B) = M.right κ A ⊓ M.right κ B := by simp only [right, Hom.app_inf, onSnd_inf]
theorem right_sup (A B : M.Sub ι) : M.right κ (A ⊔ B) = M.right κ A ⊔ M.right κ B := by simp only [right, Hom.app_sup, onSnd_sup]
@[gcongr] theorem left_mono (h : A ≤ B) : M.left κ A ≤ M.left κ B := Monotone.of_map_inf left_inf h
@[gcongr] theorem right_mono (h : A ≤ B) : M.right κ A ≤ M.right κ B := Monotone.of_map_inf right_inf h
@[simp] theorem val_left (A : M.Sub ι) : val (M.left κ A) = Fintype.card κ * val A := by simp [left]
@[simp] theorem val_right (A : M.Sub ι) : val (M.right κ A) = Fintype.card κ * val A := by simp [right]
theorem dist_left (A B : M.Sub ι) : dist (M.left κ A) (M.left κ B) = Fintype.card κ * dist A B := by
  simp only [MetricLattice.dist_eq, ← left_sup, ← left_inf, val_left, mul_sub]
theorem dist_right (A B : M.Sub ι) : dist (M.right κ A) (M.right κ B) = Fintype.card κ * dist A B := by
  simp only [MetricLattice.dist_eq, ← right_sup, ← right_inf, val_right, mul_sub]
@[fun_prop] theorem continuous_left : Continuous (M.left κ (ι := ι)) :=
  (LipschitzWith.of_dist_le' fun A B => (dist_left A B).le).continuous
@[fun_prop] theorem continuous_right : Continuous (M.right ι (κ := κ)) :=
  (LipschitzWith.of_dist_le' fun A B => (dist_right A B).le).continuous
theorem first_left (m : Move) (A : M.Sub ι) : (M.act m.first).app (M.left κ A) = M.left κ ((M.act m).app A) := by
  rw [left, app_onFst, (M.laws ι).first_even]; rfl
theorem first_right (m : Move) (A : M.Sub ι) : (M.act m.first).app (M.right κ A) = M.right κ A := by
  rw [right, app_onSnd, (M.laws ι).first_odd]
theorem second_left (m : Move) (A : M.Sub ι) : (M.act m.second).app (M.left κ A) = M.left κ A := by
  rw [left, app_onFst, (M.laws ι).second_even]
theorem second_right (m : Move) (A : M.Sub ι) : (M.act m.second).app (M.right κ A) = M.right κ ((M.act m).app A) := by
  rw [right, app_onSnd, (M.laws ι).second_odd]; rfl
theorem degOn_act_left (m δ γ) (hT' : M.FinDeg T') (hT : M.FinDeg T) (hZ : M.FinDeg Z) :
    M.degOn δ γ ((M.act m).app T') ((M.act m).app T) Z = M.degOn δ γ T' T Z := by
  rw [degOn, degOn, ← M.deg_act m.first _ (hT'.between hT hZ), ← M.deg_act m.first _ hT'.left, M.deg_act _ _ hT, M.deg_act _ _ hT']
  simp only [between, Hom.app_sup, Hom.app_inf, first_left, first_right]
theorem Independent.val_between (h : M.Independent Z) (hT' : M.FinDeg T') (hT : M.FinDeg T) (le : T' ≤ T) :
    val (M.between T' T Z) = Fintype.card κ * val T' + (val T - val T') * val Z := by
  have := val_sup_add_val_inf (M.left κ T') (M.left κ T ⊓ M.right ι Z)
  rw [← inf_assoc, inf_eq_left.2 (left_mono le), h hT, h hT', val_left] at this
  rw [between]
  linarith

variable (M) in
def swap (V : M.Sub (ι × κ)) : M.Sub (κ × ι) := reindexSub (Equiv.prodComm ι κ) ((M.act (.rename Move.exchange)).app V)

@[simp] theorem swap_left (T : M.Sub ι) : M.swap (M.left κ T) = M.right κ T := by
  rw [swap, left, app_onFst, (M.laws ι).rename_rename, Move.even_trans_exchange]
  ext; simp [right]
@[simp] theorem swap_right (Z : M.Sub κ) : M.swap (M.right ι Z) = M.left ι Z := by
  rw [swap, right, app_onSnd, (M.laws κ).rename_rename, Move.odd_trans_exchange]
  ext; simp [left]
@[simp] theorem swap_inf (V V' : M.Sub (ι × κ)) : M.swap (V ⊓ V') = M.swap V ⊓ M.swap V' := by
  simp only [swap, Hom.app_inf, reindexSub_inf]
@[simp] theorem swap_sup (V V' : M.Sub (ι × κ)) : M.swap (V ⊔ V') = M.swap V ⊔ M.swap V' := by
  simp only [swap, Hom.app_sup, reindexSub_sup]
theorem val_swap (V : M.Sub (ι × κ)) : val (M.swap V) = val V := by simp [swap]
theorem deg_swap (δ γ) {V : M.Sub (ι × κ)} (h : M.FinDeg V) : M.deg (prodTwist γ δ) (M.swap V) = M.deg (prodTwist δ γ) V := by
  rw [swap, deg_reindexSub _ _ (h.act _), M.deg_act _ _ h]
  congr 1; ext p; exact add_comm ..

namespace IsMultiplicative

variable (h : M.IsMultiplicative) {S' S : M.Sub κ}
include h

theorem deg_inf (δ γ) (hT : M.FinDeg T) (hS : M.FinDeg S) :
    M.deg (prodTwist δ γ) (M.left κ T ⊓ M.right ι S) = val S * M.deg δ T + val T * M.deg γ S := by
  have := h.degMultiplies γ hS δ .bot hT bot_le
  simp only [degOn, between, left_bot, bot_sup_eq, deg_bot, val_bot_sub] at this
  linarith
theorem deg_sup (δ γ) (hT' : M.FinDeg T') (hT : M.FinDeg T) (hS' : M.FinDeg S') (hS : M.FinDeg S) (le : T' ≤ T) (le' : S' ≤ S) :
    M.deg (prodTwist δ γ) (M.left κ T' ⊓ M.right ι S ⊔ M.left κ T ⊓ M.right ι S') = val S * M.deg δ T + val T * M.deg γ S -
      ((val S - val S') * (M.deg δ T - M.deg δ T') + (val T - val T') * (M.deg γ S - M.deg γ S')) := by
  have l := left_mono (κ := κ) le
  have r := right_mono (κ := ι) le'
  have f₁ := hT'.left.inf hS.right
  have f₂ := hT.left.inf hS'.right
  have lower := deg_supermodular (prodTwist δ γ) f₁ f₂
  have upper := deg_supermodular (prodTwist δ γ) hT'.left (f₁.sup f₂)
  have mid := h.degMultiplies γ hS' δ hT' hT le
  rw [inf_inf_inf_comm, inf_eq_left.2 l, inf_eq_right.2 r] at lower
  rw [← sup_assoc, sup_inf_self, show M.left κ T' ⊓ (M.left κ T' ⊓ M.right ι S ⊔ M.left κ T ⊓ M.right ι S') =
    M.left κ T' ⊓ M.right ι S from le_antisymm (inf_le_inf_left _ (sup_le inf_le_right (inf_le_right.trans r)))
      (le_inf inf_le_left le_sup_left)] at upper
  simp only [h.deg_inf, hT, hT', hS, hS'] at lower upper
  rw [degOn, between] at mid
  linarith
theorem val_sup (hT' : M.FinDeg T') (hT : M.FinDeg T) (hS' : M.FinDeg S') (hS : M.FinDeg S) (le : T' ≤ T) (le' : S' ≤ S) :
    val (M.left κ T' ⊓ M.right ι S ⊔ M.left κ T ⊓ M.right ι S') = val T * val S - (val T - val T') * (val S - val S') := by
  have := val_sup_add_val_inf (M.left κ T' ⊓ M.right ι S) (M.left κ T ⊓ M.right ι S')
  rw [inf_inf_inf_comm, inf_eq_left.2 (left_mono le), inf_eq_right.2 (right_mono le'), h.independent hS hT',
    h.independent hS' hT', h.independent hS' hT] at this
  linarith

end IsMultiplicative

end FontaineMazurTheory.System
