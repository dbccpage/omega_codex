import Gln.Motives.AbelianVarieties.Shtukas.PrimesAndReadings.SpacesOfReadings
open scoped FiniteCoverTheory.Flags

set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace ShtukaTheory
open FiniteCoverTheory.Flags hiding dist_sq_eq gap_dil displ_second clip_apply₂ step_eq_top step_eq_bot inf_apply_le_add_apply gap_eq_integral d1_eq_integral len_eq_integral pair_eq_integral pair_indic Steps clamp quadrilateral d1_sq_le dist_sq_le_d1 dist_sq_eq_calls excess_add_add_le pair_supermodular dist_sq_clamp tendsto_truncation excess_map_add_independent_of_capped
open AbelianMotives.Flags MeasureTheory

section Indep
variable {L M N : Type*} [CompleteLattice L] [GaussianFoundations.RankLattice L] [CompleteSpace L] [CompleteLattice M] [GaussianFoundations.RankLattice M] [CompleteSpace M] [CompleteLattice N] [GaussianFoundations.RankLattice N] [CompleteSpace N]

theorem Chart.pair_of_layers {y : GaussianFoundations.Flag N} {g : GaussianFoundations.Flag N} {a : ℝ} (top : GaussianFoundations.Flag.pair (GaussianFoundations.Flag.ind (⊤ : N)) g = GaussianFoundations.rk (⊤ : N) * a)
    (h : ∀ t, GaussianFoundations.Flag.pair (GaussianFoundations.Flag.ind (y t)) g = GaussianFoundations.rk (y t) * a) : GaussianFoundations.Flag.pair y g = GaussianFoundations.Flag.mean y * a := by
  rw [← integral_layer_pair, len_eq_cut, ← integral_mul_const]
  congr 1; ext t
  simp only [layer, tailLen, h, top]
  split_ifs
  · exact (sub_mul _ _ _).symm
  · simp

theorem pair_of_indep (one : GaussianFoundations.rk (⊤ : N) = 1) {y z : GaussianFoundations.Flag N}
    (h : ∀ s t, GaussianFoundations.rk (y s ⊓ z t) = GaussianFoundations.rk (y s) * GaussianFoundations.rk (z t)) : GaussianFoundations.Flag.pair y z = GaussianFoundations.Flag.mean y * GaussianFoundations.Flag.mean z := by
  have key (U : N) (k : ∀ t, GaussianFoundations.rk (U ⊓ z t) = GaussianFoundations.rk U * GaussianFoundations.rk (z t)) : GaussianFoundations.Flag.pair (GaussianFoundations.Flag.ind U) z = GaussianFoundations.rk U * GaussianFoundations.Flag.mean z := by
    rw [GaussianFoundations.Flag.pair_comm, mul_comm]
    refine Chart.pair_of_layers ?_ fun t => ?_
    · rw [pair_ind, top_inf_eq, one, one_mul]
    · rw [pair_ind, inf_comm, k, mul_comm]
  have top : GaussianFoundations.rk (⊤ : N) = 1 := one
  exact Chart.pair_of_layers (key ⊤ fun t => by rw [top_inf_eq, top, one_mul]) fun s => key _ (h s)

structure Indep (f : GaussianFoundations.Flag.Map L N) (g : GaussianFoundations.Flag.Map M N) : Prop where
  total_eq : GaussianFoundations.rk (⊤ : N) = 1
  left : GaussianFoundations.Flag.Map.IsEmb f
  right : GaussianFoundations.Flag.Map.IsEmb g
  len_inf (X Y) : GaussianFoundations.rk (f X ⊓ g Y) = GaussianFoundations.rk X * GaussianFoundations.rk Y

namespace Indep
variable {f : GaussianFoundations.Flag.Map L N} {g : GaussianFoundations.Flag.Map M N} (h : Indep f g) (y z : GaussianFoundations.Flag L) (y' z' : GaussianFoundations.Flag M)
include h

theorem symm : Indep g f := ⟨h.total_eq, h.right, h.left, fun X Y => by rw [inf_comm, h.len_inf, mul_comm]⟩

theorem pair_push : GaussianFoundations.Flag.pair (GaussianFoundations.Flag.map y f) (GaussianFoundations.Flag.map y' g) = GaussianFoundations.Flag.mean y * GaussianFoundations.Flag.mean y' := by
  rw [pair_of_indep h.total_eq, h.left.mean, h.right.mean]
  intro s t
  rw [GaussianFoundations.Flag.map_apply, GaussianFoundations.Flag.map_apply]
  exact (h.len_inf _ _).trans (congrArg₂ _ (h.left.rk_eq _).symm (h.right.rk_eq _).symm)

theorem rotates : Rotates (GaussianFoundations.Flag.map y f) (GaussianFoundations.Flag.map z f) (GaussianFoundations.Flag.map y' g) := by
  rw [Rotates, ← h.left.map_add, h.pair_push, h.pair_push, h.pair_push, GaussianFoundations.Flag.mean_add, add_mul]

theorem pair_left : GaussianFoundations.Flag.pair (GaussianFoundations.Flag.map y f + GaussianFoundations.Flag.map y' g) (GaussianFoundations.Flag.map z f) = GaussianFoundations.Flag.pair y z + GaussianFoundations.Flag.mean y' * GaussianFoundations.Flag.mean z := by
  rw [(h.rotates z y y').cycle, h.symm.pair_push, h.left.pair]

theorem pair_right : GaussianFoundations.Flag.pair (GaussianFoundations.Flag.map y f + GaussianFoundations.Flag.map y' g) (GaussianFoundations.Flag.map z' g) = GaussianFoundations.Flag.pair y' z' + GaussianFoundations.Flag.mean y * GaussianFoundations.Flag.mean z' := by
  rw [FiniteCoverTheory.Flags.coneAdd_comm₂, h.symm.pair_left]

theorem pair_sum : GaussianFoundations.Flag.pair (GaussianFoundations.Flag.map y f + GaussianFoundations.Flag.map y' g) (GaussianFoundations.Flag.map z f + GaussianFoundations.Flag.map z' g) =
    GaussianFoundations.Flag.pair y z + GaussianFoundations.Flag.pair y' z' + GaussianFoundations.Flag.mean y * GaussianFoundations.Flag.mean z' + GaussianFoundations.Flag.mean y' * GaussianFoundations.Flag.mean z := by
  have : Rotates (GaussianFoundations.Flag.map y f + GaussianFoundations.Flag.map y' g) (GaussianFoundations.Flag.map z f) (GaussianFoundations.Flag.map z' g) := by
    rw [Rotates, AbelianMotives.Flags.add_right_comm_of_rotates (h.rotates y z y'), ← h.left.map_add, h.pair_right, h.pair_right,
      h.pair_push, GaussianFoundations.Flag.mean_add]
    ring
  rw [GaussianFoundations.Flag.pair_comm, this.cycle, GaussianFoundations.Flag.pair_comm, h.pair_left, GaussianFoundations.Flag.pair_comm (GaussianFoundations.Flag.map z' g), h.pair_right]
  ring

theorem map_add_map_add_comm : ((GaussianFoundations.Flag.map y f + GaussianFoundations.Flag.map y' g) + (GaussianFoundations.Flag.map z f + GaussianFoundations.Flag.map z' g)) =
    (GaussianFoundations.Flag.map (y + z) f + GaussianFoundations.Flag.map (y' + z') g) := by
  refine (eq_add_of_norm_sq_le_pair (le_of_eq ?_)).symm
  simp only [← GaussianFoundations.Flag.pair_self, h.pair_sum, GaussianFoundations.Flag.mean_add]
  rw [GaussianFoundations.Flag.pair_comm y (y + z), GaussianFoundations.Flag.pair_comm y' (y' + z'), GaussianFoundations.Flag.pair_comm z (y + z), GaussianFoundations.Flag.pair_comm z' (y' + z')]
  simp only [GaussianFoundations.Flag.pair_self, size_sq_coneAdd, GaussianFoundations.Flag.pair_add_self, pair_add_self_right]
  ring

theorem dist_sum_sq : dist (GaussianFoundations.Flag.map y f + GaussianFoundations.Flag.map y' g) (GaussianFoundations.Flag.map z f + GaussianFoundations.Flag.map z' g) ^ 2 =
    dist y z ^ 2 + dist y' z' ^ 2 + 2 * (GaussianFoundations.Flag.mean y - GaussianFoundations.Flag.mean z) * (GaussianFoundations.Flag.mean y' - GaussianFoundations.Flag.mean z') := by
  have a := h.pair_sum y z y' z'
  have b := h.pair_sum y y y' y'
  have c := h.pair_sum z z z' z'
  simp only [GaussianFoundations.Flag.pair_self] at b c
  simp only [FiniteCoverTheory.Flags.pair_eq] at a
  linarith

end Indep
end Indep

namespace System
variable (S : System) {Ω Ω' Ω'' Γ Γ' : Type}

@[simp] theorem rate_eq (Ω : Type) : GaussianFoundations.rk (⊤ : S.L Ω) = 1 := S.total_eq Ω
@[simp] theorem len_top (Ω : Type) : GaussianFoundations.rk (⊤ : S.L Ω) = 1 := S.total_eq Ω

variable [Finite Ω] [Nonempty Ω]

section Move
variable (e : Ω ≃ Ω') (y z : S.Flag Ω)

theorem cut_move (t : ℝ) : (S.move e y) t = S.map e (y t) := by
  simp only [S.move_eq]; exact GaussianFoundations.Flag.map_apply y (S.mapM e) t
@[simp] theorem move_refl : S.move (.refl Ω) y = y := GaussianFoundations.Flag.ext fun t => (S.cut_move _ y t).trans (S.map_refl _)
theorem move_move (f : Ω' ≃ Ω'') : S.move f (S.move e y) = S.move (e.trans f) y := GaussianFoundations.Flag.ext fun t => by
  have := Finite.of_equiv _ e
  have := e.symm.nonempty
  rw [cut_move, cut_move, cut_move, S.map_trans]
@[simp] theorem move_symm_move : S.move e.symm (S.move e y) = y := by rw [move_move, Equiv.self_trans_symm, move_refl]
@[simp] theorem move_zero : S.move e (0 : S.Flag Ω) = 0 := (S.move_eq e 0).trans (GaussianFoundations.Flag.map_zero (S.mapM e))
theorem move_add₃ : S.move e (y + z) = (S.move e y + S.move e z) := by
  simp only [S.move_eq]; exact (S.embed_map e).map_add y z
theorem move_dil (t : ℝ) : S.move e ((t : ℝ) • y) = ((t : ℝ) • S.move e y) := by
  simp only [S.move_eq]; exact GaussianFoundations.Flag.map_smul y (S.mapM e) t
theorem move_shift (t : ℝ) : S.move e (GaussianFoundations.Flag.shift y t) = GaussianFoundations.Flag.shift (S.move e y) t := by
  simp only [S.move_eq]; exact GaussianFoundations.Flag.map_shift y (S.mapM e) t
theorem move_truncate (a b : ℝ) : S.move e (clip y a b) = clip (S.move e y) a b := by
  simp only [S.move_eq]; exact map_clip (S.mapM e) y a b
theorem move_mono : Monotone (S.move e) := fun _ _ h => by
  simp only [S.move_eq]; exact GaussianFoundations.Flag.map_mono (S.mapM e) h
@[simp] theorem len_move : GaussianFoundations.Flag.mean (S.move e y) = GaussianFoundations.Flag.mean y := by
  simp only [S.move_eq]; exact (S.embed_map e).mean y
@[simp] theorem pair_move : GaussianFoundations.Flag.pair (S.move e y) (S.move e z) = GaussianFoundations.Flag.pair y z := by
  simp only [S.move_eq]; exact (S.embed_map e).pair y z
@[simp] theorem dist_move : dist (S.move e y) (S.move e z) = dist y z := by
  simp only [S.move_eq]; exact (S.embed_map e).dist_map y z
@[simp] theorem size_move : ‖S.move e y‖ = ‖y‖ := by rw [FiniteCoverTheory.Flags.norm_eq_dist, ← S.move_zero e, dist_move, FiniteCoverTheory.Flags.norm_eq_dist]
@[simp] theorem displ_move : differenceLaw (S.move e y) (S.move e z) = differenceLaw y z := by
  simp only [S.move_eq]; exact (S.embed_map e).differenceLaw_map y z

end Move

section Oplus
variable [Finite Γ] [Nonempty Γ]

variable (Ω Γ) in
theorem embed_inr : (S.inrFlagMap₃ (Ω := Γ) Ω).IsEmb := by
  rw [inrFlagMap_eq₂]; exact (S.embed_map (.prodComm Γ Ω)).comp (S.embed_inl Γ Ω)

theorem map_inr (e : Ω ≃ Ω') (f : Γ ≃ Γ') (X : S.L Γ) : S.map (e.prodCongr f) (S.inr Ω X) = S.inr Ω' (S.map f X) := by
  rw [Spaces.inr_apply, Spaces.inr_apply, ← S.map_inl f e, ← S.map_trans, ← S.map_trans]
  rfl

variable (y z : S.Flag Ω) (y' z' : S.Flag Γ)

theorem oplus_zero : S.oplus y (0 : S.Flag Γ) = GaussianFoundations.Flag.map y (S.inlFlagMap₃ Γ) := by
  rw [oplus_eq_map, GaussianFoundations.Flag.map_zero _, FiniteCoverTheory.Flags.coneAdd_zero₂]

theorem zero_oplus : S.oplus (0 : S.Flag Ω) y' = GaussianFoundations.Flag.map y' (S.inrFlagMap₃ Ω) := by
  rw [oplus_eq_map, GaussianFoundations.Flag.map_zero _, FiniteCoverTheory.Flags.flag_zero_add]

@[simp] theorem zero_oplus_zero : S.oplus (0 : S.Flag Ω) (0 : S.Flag Γ) = 0 :=
  (S.oplus_zero 0).trans (GaussianFoundations.Flag.map_zero _)

theorem oplus_eq_add₂ : S.oplus y y' = (S.oplus y 0 + S.oplus 0 y') := by rw [oplus_zero, zero_oplus, oplus_eq_map]

theorem cut_oplus_zero (t : ℝ) : (S.oplus y (0 : S.Flag Γ)) t = S.inl Γ (y t) := by
  rw [oplus_zero]; exact GaussianFoundations.Flag.map_apply y (S.inlFlagMap₃ Γ) t

theorem cut_zero_oplus (t : ℝ) : (S.oplus (0 : S.Flag Ω) y') t = S.inr Ω (y' t) := by
  rw [zero_oplus]; exact GaussianFoundations.Flag.map_apply y' (S.inrFlagMap₃ Ω) t

theorem dil_oplus (t : ℝ) : ((t : ℝ) • S.oplus y y') = S.oplus ((t : ℝ) • y) ((t : ℝ) • y') := by
  simp only [S.oplus_eq_map]
  exact (flag_smul_add _ _ _).trans <| congrArg₂ (@HAdd.hAdd (GaussianFoundations.Flag _) _ _ instHAdd)
    (GaussianFoundations.Flag.map_smul y (S.inlFlagMap₃ Γ) t).symm
    (GaussianFoundations.Flag.map_smul y' (S.inrFlagMap₃ Ω) t).symm

theorem oplus_shift (a b : ℝ) : S.oplus (GaussianFoundations.Flag.shift y a) (GaussianFoundations.Flag.shift y' b) = GaussianFoundations.Flag.shift (S.oplus y y') (a + b) := by
  simp only [S.oplus_eq_map]
  exact (congrArg₂ (@HAdd.hAdd (GaussianFoundations.Flag _) _ _ instHAdd) (GaussianFoundations.Flag.map_shift y (S.inlFlagMap₃ Γ) a)
    (GaussianFoundations.Flag.map_shift y' (S.inrFlagMap₃ Ω) b)).trans (shift_add_shift _ _ _ _)

variable {y z y' z'} in
theorem oplus_mono (h : y ≤ z) (h' : y' ≤ z') : S.oplus y y' ≤ S.oplus z z' := by
  simp only [S.oplus_eq_map]
  exact add_le_add (GaussianFoundations.Flag.map_mono (S.inlFlagMap₃ Γ) h)
    (GaussianFoundations.Flag.map_mono (S.inrFlagMap₃ Ω) h')

@[simp] theorem len_oplus : GaussianFoundations.Flag.mean (S.oplus y y') = GaussianFoundations.Flag.mean y + GaussianFoundations.Flag.mean y' := by
  simp only [S.oplus_eq_map]
  exact (GaussianFoundations.Flag.mean_add _ _).trans <| congrArg₂ _
    ((S.embed_inl Ω Γ).mean y)
    ((S.embed_inr Ω Γ).mean y')

theorem dist_oplus_le : dist (S.oplus y y') (S.oplus z z') ≤ dist y z + dist y' z' := by
  simp only [S.oplus_eq_map]
  exact (dist_coneAdd_le₂ _ _ _ _).trans_eq <| congrArg₂ _
    ((S.embed_inl Ω Γ).dist_map y z)
    ((S.embed_inr Ω Γ).dist_map y' z')

theorem move_oplus (e : Ω ≃ Ω') (f : Γ ≃ Γ') :
    S.move (e.prodCongr f) (S.oplus y y') = S.oplus (S.move e y) (S.move f y') := by
  have := Finite.of_equiv _ e; have := e.symm.nonempty; have := Finite.of_equiv _ f; have := f.symm.nonempty
  rw [oplus_eq_add₂, move_add₃, S.oplus_eq_add₂ (S.move e y)]
  congr 1 <;> refine GaussianFoundations.Flag.ext fun t => ?_
  · rw [cut_move, cut_oplus_zero, cut_oplus_zero, cut_move]; exact S.map_inl e f _
  · rw [cut_move, cut_zero_oplus, cut_zero_oplus, cut_move]; exact S.map_inr e f _

theorem oplus_comm : S.move (.prodComm Ω Γ) (S.oplus y y') = S.oplus y' y := by
  rw [oplus_eq_add₂, move_add₃, S.oplus_eq_add₂ y', FiniteCoverTheory.Flags.coneAdd_comm₂]
  congr 1 <;> refine GaussianFoundations.Flag.ext fun t => ?_
  · rw [cut_move, cut_oplus_zero, cut_zero_oplus, Spaces.inr_apply]; exact (S.map_trans _ _ _).symm.trans (S.map_refl _)
  · rw [cut_move, cut_oplus_zero, cut_zero_oplus]; rfl

theorem oplus_unit : S.move (.prodPUnit Ω) (S.oplus y (0 : S.Flag Unit)) = y :=
  GaussianFoundations.Flag.ext fun t => by rw [cut_move, cut_oplus_zero]; exact S.unit _

variable (h : S.Exact)
include h

variable (Ω Γ) in
theorem indep : Indep (S.inlFlagMap₃ (Ω := Ω) Γ) (S.inrFlagMap₃ (Ω := Γ) Ω) := ⟨S.total_eq _, S.embed_inl Ω Γ, S.embed_inr Ω Γ, h⟩

theorem pair_oplus : GaussianFoundations.Flag.pair (S.oplus y y') (S.oplus z z') = GaussianFoundations.Flag.pair y z + GaussianFoundations.Flag.pair y' z' + GaussianFoundations.Flag.mean y * GaussianFoundations.Flag.mean z' + GaussianFoundations.Flag.mean y' * GaussianFoundations.Flag.mean z := by
  simp only [S.oplus_eq_map]; exact (S.indep Ω Γ h).pair_sum y z y' z'

theorem oplus_add_oplus₃ : (S.oplus y y' + S.oplus z z') = S.oplus (y + z) (y' + z') := by
  simp only [S.oplus_eq_map]; exact (S.indep Ω Γ h).map_add_map_add_comm y z y' z'

theorem dist_oplus_sq : dist (S.oplus y y') (S.oplus z z') ^ 2 =
    dist y z ^ 2 + dist y' z' ^ 2 + 2 * (GaussianFoundations.Flag.mean y - GaussianFoundations.Flag.mean z) * (GaussianFoundations.Flag.mean y' - GaussianFoundations.Flag.mean z') := by
  simp only [S.oplus_eq_map]; exact (S.indep Ω Γ h).dist_sum_sq y z y' z'

theorem size_oplus_sq : ‖S.oplus y y'‖ ^ 2 = ‖y‖ ^ 2 + ‖y'‖ ^ 2 + 2 * GaussianFoundations.Flag.mean y * GaussianFoundations.Flag.mean y' := by
  rw [← GaussianFoundations.Flag.pair_self, S.pair_oplus _ _ _ _ h, GaussianFoundations.Flag.pair_self, GaussianFoundations.Flag.pair_self]; ring

theorem dist_oplus_left : dist (S.oplus y y') (S.oplus z y') = dist y z :=
  (sq_eq_sq₀ dist_nonneg dist_nonneg).1 <| by rw [S.dist_oplus_sq _ _ _ _ h]; simp

theorem dist_oplus_right : dist (S.oplus y y') (S.oplus y z') = dist y' z' :=
  (sq_eq_sq₀ dist_nonneg dist_nonneg).1 <| by rw [S.dist_oplus_sq _ _ _ _ h]; simp

theorem oplus_assoc [Finite Ω'] [Nonempty Ω'] (w : S.Flag Ω') :
    S.move (.prodAssoc Ω Γ Ω') (S.oplus (S.oplus y y') w) = S.oplus y (S.oplus y' w) := by
  have one {A B C : Type} [Finite A] [Nonempty A] [Finite B] [Nonempty B] [Finite C] [Nonempty C] (y : S.Flag A) :
      S.move (.prodAssoc A B C) (S.oplus (S.oplus y 0) 0) = S.oplus y 0 :=
    GaussianFoundations.Flag.ext fun t => by rw [cut_move, cut_oplus_zero, cut_oplus_zero, cut_oplus_zero]; exact S.assoc _
  have one' {A B C : Type} [Finite A] [Nonempty A] [Finite B] [Nonempty B] [Finite C] [Nonempty C] (y : S.Flag A) :
      S.oplus (S.oplus y 0) 0 = S.move (Equiv.prodAssoc A B C).symm (S.oplus y 0) := by rw [← one y, move_symm_move]
  have left {A B C : Type} [Finite A] [Nonempty A] [Finite C] [Nonempty C] (e : A ≃ B) (y : S.Flag A) :
      S.oplus (S.move e y) (0 : S.Flag C) = S.move (e.prodCongr (.refl C)) (S.oplus y 0) := by rw [move_oplus, move_zero]
  have two : S.move (.prodAssoc Ω Γ Ω') (S.oplus (S.oplus 0 y') 0) = S.oplus 0 (S.oplus y' 0) := by
    rw [← S.oplus_comm y' (0 : S.Flag Ω), left, ← S.oplus_comm (S.oplus y' (0 : S.Flag Ω')) (0 : S.Flag Ω), one', one']
    have := S.move_oplus y' (0 : S.Flag (Ω × Ω')) (.refl _) (.prodComm _ _)
    rw [move_refl, move_zero] at this
    rw [← this]; simp only [move_move]; rfl
  have three : S.move (.prodAssoc Ω Γ Ω') (S.oplus 0 w) = S.oplus 0 (S.oplus 0 w) := by
    rw [← S.oplus_comm w (0 : S.Flag (Ω × Γ)), ← S.oplus_comm (S.oplus (0 : S.Flag Γ) w) (0 : S.Flag Ω),
      ← S.oplus_comm w (0 : S.Flag Γ), left, one']
    have := S.move_oplus w (0 : S.Flag (Ω × Γ)) (.refl _) (.prodComm _ _)
    rw [move_refl, move_zero] at this
    rw [← this]; simp only [move_move]; rfl
  have a : S.oplus (S.oplus y y') w = ((S.oplus (S.oplus y 0) 0 + S.oplus (S.oplus 0 y') 0) + S.oplus 0 w) := by
    simp only [S.oplus_add_oplus₃ _ _ _ _ h, FiniteCoverTheory.Flags.coneAdd_zero₂, FiniteCoverTheory.Flags.flag_zero_add]
  rw [a, move_add₃, move_add₃, one, two, three]
  simp only [S.oplus_add_oplus₃ _ _ _ _ h, FiniteCoverTheory.Flags.coneAdd_zero₂, FiniteCoverTheory.Flags.flag_zero_add]

theorem oplus_assoc_symm [Finite Ω'] [Nonempty Ω'] (w : S.Flag Ω') :
    S.move (Equiv.prodAssoc Ω Γ Ω').symm (S.oplus y (S.oplus y' w)) = S.oplus (S.oplus y y') w := by
  rw [← S.oplus_assoc _ _ h, move_symm_move]

theorem oplus_oplus_comm [Finite Ω'] [Nonempty Ω'] [Finite Γ'] [Nonempty Γ'] (w : S.Flag Ω') (w' : S.Flag Γ') :
    S.move (.prodProdProdComm Ω Γ Ω' Γ') (S.oplus (S.oplus y y') (S.oplus w w')) =
      S.oplus (S.oplus y w) (S.oplus y' w') := by
  have right {A B : Type} [Finite A] [Nonempty A] (e : A ≃ B) (z : S.Flag A) :
      S.oplus y (S.move e z) = S.move ((Equiv.refl Ω).prodCongr e) (S.oplus y z) := by rw [move_oplus, move_refl]
  have mid := S.move_oplus (S.oplus y' w) w' (.prodComm _ _) (.refl _)
  rw [oplus_comm, move_refl] at mid
  rw [← S.oplus_assoc_symm y y' h, ← S.oplus_assoc_symm y w h, ← S.oplus_assoc y' w h, ← S.oplus_assoc w y' h, ← mid]
  simp only [right, move_move]
  rfl

end Oplus

namespace Hom
variable {S} {T : System} (f : S.Hom T) (y z : S.Flag Ω)

theorem cut_flag (t : ℝ) : (f.flag y) t = f.sub (y t) := by
  simp only [f.flag_eq_map]; exact GaussianFoundations.Flag.map_apply y f.subFlagMap₂ t
@[simp] theorem len_sub (X : S.L Ω) : GaussianFoundations.rk (f.sub X) = GaussianFoundations.rk X := (f.grade Ω).rk_eq X
@[simp] theorem flag_zero : f.flag (0 : S.Flag Ω) = 0 := (f.flag_eq_map 0).trans (GaussianFoundations.Flag.map_zero f.subFlagMap₂)
theorem flag_dil (t : ℝ) : f.flag ((t : ℝ) • y) = ((t : ℝ) • f.flag y) := by
  simp only [f.flag_eq_map]; exact GaussianFoundations.Flag.map_smul y f.subFlagMap₂ t
theorem flag_shift (t : ℝ) : f.flag (GaussianFoundations.Flag.shift y t) = GaussianFoundations.Flag.shift (f.flag y) t := by
  simp only [f.flag_eq_map]; exact GaussianFoundations.Flag.map_shift y f.subFlagMap₂ t
theorem flag_truncate (a b : ℝ) : f.flag (clip y a b) = clip (f.flag y) a b := by
  simp only [f.flag_eq_map]; exact map_clip f.subFlagMap₂ y a b
theorem flag_mono : Monotone (f.flag : S.Flag Ω → _) := fun _ _ h => by
  simp only [f.flag_eq_map]; exact GaussianFoundations.Flag.map_mono f.subFlagMap₂ h
@[simp] theorem len_flag : GaussianFoundations.Flag.mean (f.flag y) = GaussianFoundations.Flag.mean y := by
  simp only [f.flag_eq_map]; exact (f.grade Ω).mean y
@[simp] theorem size_flag : ‖f.flag y‖ = ‖y‖ := by
  simp only [f.flag_eq_map]; exact (f.grade Ω).norm y
@[simp] theorem displ_zero_flag : GaussianFoundations.Flag.law (f.flag y) = GaussianFoundations.Flag.law y := by
  simp only [f.flag_eq_map]; exact (f.grade Ω).law y
theorem dist_flag_le : dist (f.flag y) (f.flag z) ≤ dist y z := by
  simp only [f.flag_eq_map]; exact (f.grade Ω).dist_map_le y z
theorem le_pair_flag : GaussianFoundations.Flag.pair y z ≤ GaussianFoundations.Flag.pair (f.flag y) (f.flag z) := by
  simp only [f.flag_eq_map]; exact (f.grade Ω).pair_le y z

theorem flag_move (e : Ω ≃ Ω') : f.flag (S.move e y) = T.move e (f.flag y) := GaussianFoundations.Flag.ext fun t => by
  have := Finite.of_equiv _ e; have := e.symm.nonempty
  rw [cut_flag, cut_move, cut_move, cut_flag]; exact f.sub_map e _

theorem dist_flag_add_sq_le₂ :
    dist (f.flag (y + z)) (f.flag y + f.flag z) ^ 2 ≤ 2 * (GaussianFoundations.Flag.pair (f.flag y) (f.flag z) - GaussianFoundations.Flag.pair y z) := by
  have a := GaussianFoundations.Flag.le_pair_add_left (f.flag y) (f.flag z) (f.flag (y + z))
  have b := f.le_pair_flag y (y + z)
  have c := f.le_pair_flag z (y + z)
  rw [GaussianFoundations.Flag.pair_comm y, GaussianFoundations.Flag.pair_add_self] at b
  rw [GaussianFoundations.Flag.pair_comm z, pair_add_self_right] at c
  have d : GaussianFoundations.Flag.pair (f.flag y + f.flag z) (f.flag (y + z)) = (‖f.flag y + f.flag z‖ ^ 2 +
    ‖f.flag (y + z)‖ ^ 2 - dist (f.flag y + f.flag z) (f.flag (y + z)) ^ 2) / 2 := FiniteCoverTheory.Flags.pair_eq _ _
  simp only [size_flag, size_sq_coneAdd] at d
  rw [dist_comm]
  linarith

variable {y z} in
theorem flag_add₂ (h : GaussianFoundations.Flag.pair (f.flag y) (f.flag z) = GaussianFoundations.Flag.pair y z) : f.flag (y + z : GaussianFoundations.Flag _) = (f.flag y + f.flag z) := by
  have := f.dist_flag_add_sq_le₂ y z
  rw [h, sub_self, mul_zero] at this
  exact dist_eq_zero.1 (pow_eq_zero_iff two_ne_zero |>.1 (this.antisymm (sq_nonneg _)))

variable [Finite Γ] [Nonempty Γ] (y' : S.Flag Γ)

theorem sub_inr (X : S.L Γ) : f.sub (S.inr Ω X) = T.inr Ω (f.sub X) := by
  rw [Spaces.inr_apply, Spaces.inr_apply, f.sub_map, f.sub_inl]

theorem flag_oplus_zero : f.flag (S.oplus y (0 : S.Flag Γ)) = T.oplus (f.flag y) 0 := GaussianFoundations.Flag.ext fun t => by
  rw [cut_flag, cut_oplus_zero, cut_oplus_zero, cut_flag]; exact f.sub_inl _

theorem flag_zero_oplus : f.flag (S.oplus (0 : S.Flag Ω) y') = T.oplus 0 (f.flag y') := GaussianFoundations.Flag.ext fun t => by
  rw [cut_flag, cut_zero_oplus, cut_zero_oplus, cut_flag]; exact f.sub_inr _

theorem flag_oplus (h : S.Exact) : f.flag (S.oplus y y') = T.oplus (f.flag y) (f.flag y') := by
  rw [oplus_eq_add₂, f.flag_add₂, flag_oplus_zero, flag_zero_oplus, ← oplus_eq_add₂]
  rw [S.pair_oplus _ _ _ _ h, pair_of_indep (T.total_eq _)]
  · simp
  intro s t
  rw [flag_oplus_zero, flag_zero_oplus, cut_oplus_zero, cut_zero_oplus, cut_flag]
  exact (f.indep _ _).trans (congrArg₂ _ (((T.embed_inl Ω Γ).rk_eq (f.sub (y s))).trans (f.len_sub _)).symm
    ((T.embed_inr Ω Γ).rk_eq (f.flag y' t)).symm)

end Hom
end System
end ShtukaTheory
