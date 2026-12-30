import Gln.Motives.AbelianVarieties.Shtukas.State.Basic
import Gln.Motives.AbelianVarieties.Shtukas.State.AsymptoticMultiplicativity
open scoped FiniteCoverTheory.Flags

set_option linter.unusedSectionVars false
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace ShtukaTheory.State
open FiniteCoverTheory.Flags hiding dist_sq_eq gap_dil displ_second clip_apply₂ step_eq_top step_eq_bot inf_apply_le_add_apply gap_eq_integral d1_eq_integral len_eq_integral pair_eq_integral pair_indic Steps clamp quadrilateral d1_sq_le dist_sq_le_d1 dist_sq_eq_calls excess_add_add_le pair_supermodular dist_sq_clamp tendsto_truncation excess_map_add_independent_of_capped
open AbelianMotives.Flags Filter Topology
open AbelianMotives.Flags.U (cadd dil size pair len)

theorem slots (S : System) {Ω Γ Ω' : Type} [Finite Ω] [Nonempty Ω] [Finite Γ] [Nonempty Γ] [Finite Ω'] [Nonempty Ω']
    (y : S.Flag Ω) (y' : S.Flag Γ) (w : S.Flag Ω') :
    S.move (.prodAssoc Ω Γ Ω') (S.oplus (S.oplus y 0) 0) = S.oplus y 0 ∧
    S.move (.prodAssoc Ω Γ Ω') (S.oplus (S.oplus 0 y') 0) = S.oplus 0 (S.oplus y' 0) ∧
    S.move (.prodAssoc Ω Γ Ω') (S.oplus 0 w) = S.oplus 0 (S.oplus 0 w) := by
  have one {A B C : Type} [Finite A] [Nonempty A] [Finite B] [Nonempty B] [Finite C] [Nonempty C] (y : S.Flag A) :
      S.move (.prodAssoc A B C) (S.oplus (S.oplus y 0) 0) = S.oplus y 0 :=
    GaussianFoundations.Flag.ext fun t => by rw [System.cut_move, System.cut_oplus_zero, System.cut_oplus_zero, System.cut_oplus_zero]; exact S.assoc _
  have one' {A B C : Type} [Finite A] [Nonempty A] [Finite B] [Nonempty B] [Finite C] [Nonempty C] (y : S.Flag A) :
      S.oplus (S.oplus y 0) 0 = S.move (Equiv.prodAssoc A B C).symm (S.oplus y 0) := by rw [← one y, System.move_symm_move]
  have left {A B C : Type} [Finite A] [Nonempty A] [Finite C] [Nonempty C] (e : A ≃ B) (y : S.Flag A) :
      S.oplus (S.move e y) (0 : S.Flag C) = S.move (e.prodCongr (.refl C)) (S.oplus y 0) := by rw [System.move_oplus, System.move_zero]
  have two : S.move (.prodAssoc Ω Γ Ω') (S.oplus (S.oplus 0 y') 0) = S.oplus 0 (S.oplus y' 0) := by
    rw [← S.oplus_comm y' (0 : S.Flag Ω), left, ← S.oplus_comm (S.oplus y' (0 : S.Flag Ω')) (0 : S.Flag Ω), one', one']
    have := S.move_oplus y' (0 : S.Flag (Ω × Ω')) (.refl _) (.prodComm _ _)
    rw [System.move_refl, System.move_zero] at this
    rw [← this]; simp only [System.move_move]; rfl
  have three : S.move (.prodAssoc Ω Γ Ω') (S.oplus 0 w) = S.oplus 0 (S.oplus 0 w) := by
    rw [← S.oplus_comm w (0 : S.Flag (Ω × Γ)), ← S.oplus_comm (S.oplus (0 : S.Flag Γ) w) (0 : S.Flag Ω),
      ← S.oplus_comm w (0 : S.Flag Γ), left, one']
    have := S.move_oplus w (0 : S.Flag (Ω × Γ)) (.refl _) (.prodComm _ _)
    rw [System.move_refl, System.move_zero] at this
    rw [← this]; simp only [System.move_move]; rfl
  exact ⟨one y, two, three⟩

instance (I : Index) : ((𝓝[>] (0 : ℝ)).curry (I.𝒰 : Filter I)).NeBot :=
  frequently_true_iff_neBot _ |>.1 ((frequently_curry_iff _).2 (.of_forall fun _ => .of_forall fun _ => trivial))

def 𝒱 (I : Index) : Ultrafilter (ℝ × I) := .of ((𝓝[>] 0).curry I.𝒰)

variable {I : Index} {S : I → System} {φ : Fibre I S} {Ω Ω' Ω'' Γ Γ' : I → Type}

theorem tendsto_snd' (I : Index) : Tendsto Prod.snd (𝒱 I : Filter (ℝ × I)) I.𝒰 :=
  fun s h => Ultrafilter.of_le _ ((eventually_curry_iff (p := fun j : ℝ × I => j.2 ∈ s)).2 (.of_forall fun _ => h))

instance : MetricUltralimit₃.Free (𝒱 I) := ⟨_, tendsto_nat_floor_atTop.comp (I.tendsto.comp (tendsto_snd' I))⟩

instance {T : ℝ × I → System} {A : ℝ × I → Type} : RateBound (𝒱 I) fun j => (T j).L (A j) := ⟨1, by simp⟩

def K (φ : Fibre I S) (Ω : I → Type) := Ultra (𝒱 I) fun j => (φ.R j.1 j.2).Flag (Ω j.2)

instance : AxialCone (K φ Ω) := show AxialCone (Ultra (𝒱 I) fun j => (φ.R j.1 j.2).Flag (Ω j.2)) from inferInstance

def raw (φ : Fibre I S) (y : ∀ i, (S i).Flag (Ω i)) (j : ℝ × I) : (φ.R j.1 j.2).Flag (Ω j.2) :=
  (((√(I.U j.2))⁻¹ : ℝ) • ((φ.red j.1 j.2).flag (y j.2)))

def pt (φ : Fibre I S) (y : ∀ i, (S i).Flag (Ω i)) : K φ Ω := MetricUltralimit₃.point _ _ (raw φ y)

def mv (e : ∀ i, Ω i ≃ Ω' i) (a : K φ Ω) : K φ Ω' := up (𝒱 := 𝒱 I) (fun j => (φ.R j.1 j.2).map (e j.2)) a

def left (Γ : I → Type) (a : K φ Ω) : K φ fun i => Ω i × Γ i := up (𝒱 := 𝒱 I) (fun j => (φ.R j.1 j.2).inl (Γ j.2)) a

def right (Ω : I → Type) (a : K φ Γ) : K φ fun i => Ω i × Γ i := up (𝒱 := 𝒱 I) (fun j => (φ.R j.1 j.2).inr (Ω j.2)) a

def op (a : K φ Ω) (b : K φ Γ) : K φ fun i => Ω i × Γ i := cadd (left Γ a) (right Ω b)

def exprs (φ : Fibre I S) (Ω : I → Type) : Set (∀ j : ℝ × I, (φ.R j.1 j.2).L (Ω j.2)) :=
  .range fun (p : Formula (∀ i, (S i).L (Ω i))) j => p.eval fun X => (φ.red j.1 j.2).sub (X j.2)

def IsApproximable (a : K φ Ω) : Prop := a ∈ Made (𝒱 I) (exprs φ Ω)

theorem tendsto_of_close {u v : ∀ c i, (φ.R c i).Flag (Ω i)} (h : φ.Close u v) :
    Tendsto (fun j : ℝ × I => dist (((√(I.U j.2))⁻¹ : ℝ) • u j.1 j.2) (((√(I.U j.2))⁻¹ : ℝ) • v j.1 j.2)) (𝒱 I) (𝓝 0) :=
  tendsto_zero_of_le 1 fun ε hε => Ultrafilter.of_le _ <| (h ε hε).mono fun c h => h.mono fun i h => by
    simp only [Set.mem_ofPred_eq, abs_dist]
    rwa [dist_dil (by positivity), inv_mul_le_iff₀' (I.sqrt_pos i), mul_one]

variable [∀ i, Finite (Ω i)] [∀ i, Nonempty (Ω i)] {y z w : ∀ i, (S i).Flag (Ω i)} {a b : K φ Ω}

theorem lat_exprs : Lat (exprs φ Ω) :=
  ⟨⟨.var ⊥, funext fun j => ((φ.red j.1 j.2).subFlagMap₂ (Ω := Ω j.2)).bot⟩, ⟨.var ⊤, funext fun j => ((φ.red j.1 j.2).subFlagMap₂ (Ω := Ω j.2)).top⟩,
    by rintro _ ⟨p, rfl⟩ _ ⟨q, rfl⟩; exact ⟨p.inf q, rfl⟩, by rintro _ ⟨p, rfl⟩ _ ⟨q, rfl⟩; exact ⟨p.sup q, rfl⟩⟩

theorem lim_pt : I.Normed y → MetricUltralimit₃.Lim (raw φ y) (pt φ y)
  | ⟨C, h⟩ => MetricUltralimit₃.Near.lim_point ⟨C, ((tendsto_snd' I).eventually h).mono fun j h => by
    change dist (raw φ y j) 0 ≤ _
    rwa [← norm_eq_dist, raw, GaussianFoundations.Flag.norm_smul _ (by positivity), System.Hom.size_flag, inv_mul_le_iff₀' (I.sqrt_pos _)]⟩

theorem pair_pt (h : I.Normed y) (k : I.Normed z) : pair (pt φ y) (pt φ z) = φ.pairing y z :=
  MetricUltralimit₃.unique_real ((lim_pt h).pair (lim_pt k)) ((φ.tendsto_curry h k).mono_left (Ultrafilter.of_le _)) fun j => by
    rw [raw, raw, pair_dil (by positivity), inv_pow, I.sq_sqrt, inv_mul_eq_div]

theorem same_iff (h : I.Normed y) (k : I.Normed z) : φ.Same y z ↔ pt φ y = pt φ z := by
  rw [Fibre.same_iff_pairing h k, ← pair_pt h h, ← pair_pt k k, ← pair_pt h k, ← sub_nonpos, U.pair_self, U.pair_self,
    ← U.dist_sq_eq, sq_nonpos_iff, dist_eq_zero]

theorem _root_.ShtukaTheory.Fibre.IsSum.normed (e : φ.IsSum y z w) : I.Normed y → I.Normed z → I.Normed w
  | ⟨A, h⟩, ⟨B, k⟩ => ⟨A + B + 1, by
    obtain ⟨c, e⟩ := (e 1 one_pos).exists
    filter_upwards [h, k, e] with i h k e
    have s := GaussianFoundations.Flag.norm_add_le ((φ.red c i).flag (y i)) ((φ.red c i).flag (z i))
    have := (abs_size_sub ..).trans e
    simp only [System.Hom.size_flag, abs_le] at this s
    linarith⟩

theorem pt_sum (e : φ.IsSum y z w) (h : I.Normed y) (k : I.Normed z) : pt φ w = cadd (pt φ y) (pt φ z) :=
  Eq.symm <| (((lim_pt h).cadd (lim_pt k)).eq_iff (lim_pt (e.normed h k))).2 <| by
    simpa only [raw, flag_smul_add] using tendsto_of_close (φ := φ) e

theorem tendsto_len (h : I.Normed y) : Tendsto (fun i => GaussianFoundations.Flag.mean (y i) / √(I.U i)) I.𝒰 (𝓝 (len (pt φ y))) := by
  rw [← I.𝒰.unique (tendsto_snd' I), tendsto_map'_iff]
  refine (lim_pt h).len.congr fun j => ?_
  rw [raw, GaussianFoundations.Flag.mean_smul _ (by positivity), System.Hom.len_flag, inv_mul_eq_div]; rfl

theorem centred_iff (h : I.Normed y) : I.Centred y ↔ len (pt φ y) = 0 :=
  ⟨tendsto_nhds_unique (tendsto_len h), fun e => by have := tendsto_len (φ := φ) h; rwa [e] at this⟩

theorem approximable_pt_of_tame (h : I.Tame y) : IsApproximable (pt φ y) := by
  refine Made.of_tame lat_exprs (fun _ => System.total_eq ..) (lim_pt h.normed)
    (fun t => ⟨.var fun i => (((√(I.U i))⁻¹ : ℝ) • y i) t, funext fun j => ?_⟩) fun ε hε => ?_
  · simp only [Formula.eval, steps, raw, Cover.step, ← System.Hom.flag_dil, System.Hom.cut_flag]
  obtain ⟨b, hb, h⟩ := h ε hε
  refine ⟨b, hb, ((tendsto_snd' I).eventually h).mono fun j h => ?_⟩
  have p := I.sqrt_pos j.2
  have := ((φ.red j.1 j.2).dist_flag_le ..).trans h
  rw [← inv_mul_le_iff₀' p, ← dist_dil (by positivity), System.Hom.flag_truncate, smul_clip_of_nonneg (by positivity)] at this
  rwa [mul_neg, mul_comm b, inv_mul_cancel_left₀ p.ne'] at this

@[simp] theorem pt_zero : pt φ (Ω := Ω) (fun _ => 0) = 0 := (lim_pt .zero).eq MetricUltralimit₃.lim_zero fun j => by simp [raw]

theorem pt_dil (h : I.Normed y) {c : ℝ} (hc : 0 ≤ c) : pt φ (fun i => ((c : ℝ) • y i)) = dil c (pt φ y) :=
  (lim_pt (h.smul hc)).eq ((lim_pt h).dilConst c) fun j => by simp only [raw, System.Hom.flag_dil, dil_comm]

theorem IsApproximable.zero : IsApproximable (0 : K φ Ω) := subset_closure ⟨_, .zero lat_exprs, MetricUltralimit₃.lim_zero⟩
theorem IsApproximable.add (h : IsApproximable a) (k : IsApproximable b) : IsApproximable (cadd a b) := Made.add lat_exprs h k
theorem IsApproximable.smul (h : IsApproximable a) (c : ℝ) : IsApproximable (dil c a) := Made.smul lat_exprs h c

section Move
variable (e : ∀ i, Ω i ≃ Ω' i)

theorem lim_mv {u} (p : MetricUltralimit₃.Lim u a) : MetricUltralimit₃.Lim (fun j : ℝ × I => (φ.R j.1 j.2).move (e j.2) (u j)) (mv e a) := by
  simp only [System.move_eq]
  exact lim_up (f := fun j : ℝ × I => (φ.R j.1 j.2).mapM (e j.2)) (fun _ => System.embed_map ..) p

theorem pt_move (h : I.Normed y) : pt φ (fun i => (S i).move (e i) (y i)) = mv e (pt φ y) :=
  have := fun i => Finite.of_equiv _ (e i)
  have := fun i => (e i).symm.nonempty
  (lim_pt (h.move e)).eq (lim_mv e (lim_pt h)) fun j => by simp only [raw, System.Hom.flag_move, System.move_dil]

theorem exprs_map {f : ∀ j : ℝ × I, GaussianFoundations.Flag.Map ((φ.R j.1 j.2).L (Ω j.2)) ((φ.R j.1 j.2).L (Ω' j.2))} (e : ∀ j, GaussianFoundations.Flag.Map.IsEmb (f j))
    (g : ∀ i, (S i).L (Ω i) → (S i).L (Ω' i)) (h : ∀ j X, (φ.red j.1 j.2).sub (g j.2 X) = f j ((φ.red j.1 j.2).sub X)) :
    ∀ X ∈ exprs φ Ω, (fun j => f j (X j)) ∈ exprs φ Ω' := by
  rintro _ ⟨p, rfl⟩
  induction p with
  | var X => exact ⟨.var fun i => g i (X i), funext fun j => h j _⟩
  | inf _ _ a b =>
    obtain ⟨⟨p, a⟩, q, b⟩ := And.intro a b
    exact ⟨p.inf q, funext fun j => (congrArg₂ (· ⊓ ·) (congrFun a j) (congrFun b j)).trans ((e j).inf ..).symm⟩
  | sup _ _ a b =>
    obtain ⟨⟨p, a⟩, q, b⟩ := And.intro a b
    exact ⟨p.sup q, funext fun j => (congrArg₂ (· ⊔ ·) (congrFun a j) (congrFun b j)).trans ((e j).sup ..).symm⟩

theorem IsApproximable.move (h : IsApproximable a) : IsApproximable (mv e a) := Made.up (f := fun j : ℝ × I => (φ.R j.1 j.2).mapM (e j.2)) (fun _ => System.embed_map ..)
  (exprs_map (fun _ => System.embed_map ..) (fun i => (S i).map (e i)) fun _ _ => System.Hom.sub_map ..) h

variable (a b)

@[simp] theorem mv_refl : mv (fun _ => .refl _) a = a := (lim_mv _ a.lim_rep).eq a.lim_rep fun _ => System.move_refl ..

theorem mv_mv (f : ∀ i, Ω' i ≃ Ω'' i) : mv f (mv e a) = mv (fun i => (e i).trans (f i)) a :=
  have := fun i => Finite.of_equiv _ (e i)
  have := fun i => (e i).symm.nonempty
  (lim_mv f (lim_mv e a.lim_rep)).eq (lim_mv _ a.lim_rep) fun _ => System.move_move ..

@[simp] theorem mv_zero : mv e (0 : K φ Ω) = 0 := (lim_mv e (a := (0 : K φ Ω)) MetricUltralimit₃.lim_zero).eq MetricUltralimit₃.lim_zero fun _ => System.move_zero ..

theorem mv_cadd_distrib : mv e (cadd a b) = cadd (mv e a) (mv e b) :=
  (lim_mv e (a := cadd a b) (a.lim_rep.cadd b.lim_rep)).eq ((lim_mv e a.lim_rep).cadd (lim_mv e b.lim_rep)) fun _ => System.move_add₃ ..

theorem mv_dil (c : ℝ) : mv e (dil c a) = dil c (mv e a) :=
  (lim_mv e (a := dil c a) (a.lim_rep.dilConst c)).eq ((lim_mv e a.lim_rep).dilConst c) fun _ => System.move_dil ..

@[simp] theorem pair_mv : pair (mv e a) (mv e b) = pair a b :=
  MetricUltralimit₃.unique_real ((lim_mv e a.lim_rep).pair (lim_mv e b.lim_rep)) (a.lim_rep.pair b.lim_rep) fun _ => System.pair_move ..

@[simp] theorem size_mv : size (mv e a) = size a :=
  MetricUltralimit₃.unique_real (lim_mv e a.lim_rep).size a.lim_rep.size fun _ => System.size_move ..

@[simp] theorem len_mv : len (mv e a) = len a :=
  MetricUltralimit₃.unique_real (lim_mv e a.lim_rep).len a.lim_rep.len fun _ => System.len_move ..

end Move

variable [∀ i, Finite (Γ i)] [∀ i, Nonempty (Γ i)] {y' : ∀ i, (S i).Flag (Γ i)} {a' b' : K φ Γ}

theorem lim_left {u} (p : MetricUltralimit₃.Lim u a) : MetricUltralimit₃.Lim (fun j : ℝ × I => GaussianFoundations.Flag.map (u j) ((φ.R j.1 j.2).inlFlagMap₃ (Γ j.2))) (left Γ a) :=
  lim_up (f := fun j : ℝ × I => (φ.R j.1 j.2).inlFlagMap₃ (Ω := Ω j.2) (Γ j.2)) (fun _ => System.embed_inl ..) p

theorem lim_right {u} (p : MetricUltralimit₃.Lim u a') : MetricUltralimit₃.Lim (fun j : ℝ × I => GaussianFoundations.Flag.map (u j) ((φ.R j.1 j.2).inrFlagMap₃ (Ω j.2))) (right Ω a') :=
  lim_up (f := fun j : ℝ × I => (φ.R j.1 j.2).inrFlagMap₃ (Ω := Γ j.2) (Ω j.2)) (fun _ => System.embed_inr ..) p

theorem lim_op {u v} (p : MetricUltralimit₃.Lim u a) (q : MetricUltralimit₃.Lim v a') :
    MetricUltralimit₃.Lim (fun j : ℝ × I => (φ.R j.1 j.2).oplus (u j) (v j)) (op a a') := by
  simp only [System.oplus_eq_map]
  exact (lim_left p).cadd (lim_right q)

theorem pt_oplus (h : I.Normed y) (h' : I.Normed y') : pt φ (fun i => (S i).oplus (y i) (y' i)) = op (pt φ y) (pt φ y') :=
  (lim_pt (h.oplus h')).eq (lim_op (lim_pt h) (lim_pt h')) fun j => by
    simp only [raw, System.Hom.flag_oplus _ _ _ (φ.base _), System.dil_oplus]

theorem IsApproximable.oplus (h : IsApproximable a) (h' : IsApproximable a') : IsApproximable (op a a') :=
  IsApproximable.add (a := left Γ a) (b := right Ω a') (Made.up (f := fun j : ℝ × I => (φ.R j.1 j.2).inlFlagMap₃ (Ω := Ω j.2) (Γ j.2)) (fun _ => System.embed_inl ..)
    (exprs_map (Ω' := fun i => Ω i × Γ i) (fun _ => System.embed_inl ..) (fun i => (S i).inl (Γ i)) fun _ _ => System.Hom.sub_inl ..) h)
  (Made.up (f := fun j : ℝ × I => (φ.R j.1 j.2).inrFlagMap₃ (Ω := Γ j.2) (Ω j.2)) (fun _ => System.embed_inr ..)
    (exprs_map (Ω' := fun i => Ω i × Γ i) (fun _ => System.embed_inr ..) (fun i => (S i).inr (Ω i)) fun _ _ => System.Hom.sub_inr ..) h')

section
variable (a a')

@[simp] theorem op_zero : op (0 : K φ Ω) (0 : K φ Γ) = 0 :=
  (lim_op (a := (0 : K φ Ω)) (a' := (0 : K φ Γ)) MetricUltralimit₃.lim_zero MetricUltralimit₃.lim_zero).eq MetricUltralimit₃.lim_zero fun _ => System.zero_oplus_zero ..

theorem dil_op (c : ℝ) : dil c (op a a') = op (dil c a) (dil c a') :=
  ((lim_op a.lim_rep a'.lim_rep).dilConst c).eq (lim_op (a := dil c a) (a' := dil c a') (a.lim_rep.dilConst c) (a'.lim_rep.dilConst c))
    fun _ => System.dil_oplus ..

@[simp] theorem len_op : len (op a a') = len a + len a' :=
  MetricUltralimit₃.unique_real (lim_op a.lim_rep a'.lim_rep).len (a.lim_rep.len.add a'.lim_rep.len) fun _ => System.len_oplus ..

theorem op_mv (e : ∀ i, Ω i ≃ Ω' i) (f : ∀ i, Γ i ≃ Γ' i) :
    op (mv e a) (mv f a') = mv (fun i => (e i).prodCongr (f i)) (op a a') :=
  have := fun i => Finite.of_equiv _ (e i)
  have := fun i => (e i).symm.nonempty
  have := fun i => Finite.of_equiv _ (f i)
  have := fun i => (f i).symm.nonempty
  (lim_op (lim_mv e a.lim_rep) (lim_mv f a'.lim_rep)).eq (lim_mv (fun i => (e i).prodCongr (f i)) (lim_op a.lim_rep a'.lim_rep))
    fun _ => (System.move_oplus ..).symm

theorem op_comm : mv (fun _ => .prodComm _ _) (op a a') = op a' a :=
  (lim_mv (fun _ => .prodComm _ _) (lim_op a.lim_rep a'.lim_rep)).eq (lim_op a'.lim_rep a.lim_rep) fun _ => System.oplus_comm ..

end

variable (φ Ω Γ) in
theorem ind : Ind (𝒱 I) ((fun X (j : ℝ × I) => (φ.R j.1 j.2).inl (Γ j.2) (X j)) '' exprs φ Ω)
    ((fun X (j : ℝ × I) => (φ.R j.1 j.2).inr (Ω j.2) (X j)) '' exprs φ Γ) := by
  refine ⟨fun _ => System.total_eq ..,
    lat_exprs.image (f := fun j : ℝ × I => (φ.R j.1 j.2).inlFlagMap₃ (Ω := Ω j.2) (Γ j.2)) fun _ => System.embed_inl ..,
    lat_exprs.image (f := fun j : ℝ × I => (φ.R j.1 j.2).inrFlagMap₃ (Ω := Γ j.2) (Ω j.2)) fun _ => System.embed_inr .., ?_⟩
  rintro _ ⟨_, ⟨p, rfl⟩, rfl⟩ _ ⟨_, ⟨q, rfl⟩, rfl⟩
  have l (T : System) (i) (X : T.L (Ω i)) : GaussianFoundations.rk (T.inl (Γ i) X) = GaussianFoundations.rk X := (T.embed_inl (Ω i) (Γ i)).rk_eq X
  have r (T : System) (i) (X : T.L (Γ i)) : GaussianFoundations.rk (T.inr (Ω i) X) = GaussianFoundations.rk X := (T.embed_inr (Ω i) (Γ i)).rk_eq X
  simp only [l, r]
  exact tendsto_zero_of_le 1 fun ε hε => Ultrafilter.of_le _ (φ.exact p q (ε * 1) (by positivity))

theorem IsApproximable.left (h : IsApproximable a) : left Γ a ∈ Made (𝒱 I) ((fun X (j : ℝ × I) => (φ.R j.1 j.2).inl (Γ j.2) (X j)) '' exprs φ Ω) :=
  Made.up (f := fun j : ℝ × I => (φ.R j.1 j.2).inlFlagMap₃ (Ω := Ω j.2) (Γ j.2)) (fun _ => System.embed_inl ..) (fun X x => ⟨X, x, rfl⟩) h

theorem IsApproximable.right (h : IsApproximable a') : right Ω a' ∈ Made (𝒱 I) ((fun X (j : ℝ × I) => (φ.R j.1 j.2).inr (Ω j.2) (X j)) '' exprs φ Γ) :=
  Made.up (f := fun j : ℝ × I => (φ.R j.1 j.2).inrFlagMap₃ (Ω := Γ j.2) (Ω j.2)) (fun _ => System.embed_inr ..) (fun X x => ⟨X, x, rfl⟩) h

theorem cadd_op_op_comm (ha : IsApproximable a) (ha' : IsApproximable a') (hb : IsApproximable b) (hb' : IsApproximable b') :
    cadd (op a a') (op b b') = op (cadd a b) (cadd a' b') := by
  refine ((ind φ Ω Γ).interchange ha.left hb.left ha'.right hb'.right).symm.trans ?_
  refine (((lim_left a.lim_rep).cadd (lim_left b.lim_rep)).cadd ((lim_right a'.lim_rep).cadd (lim_right b'.lim_rep))).eq
    (lim_op (a := cadd a b) (a' := cadd a' b') (a.lim_rep.cadd b.lim_rep) (a'.lim_rep.cadd b'.lim_rep)) fun j => ?_
  exact ((System.oplus_eq_map ..).trans
    (congrArg₂ (@HAdd.hAdd (GaussianFoundations.Flag _) _ _ instHAdd) ((System.embed_inl ..).map_add ..) ((System.embed_inr ..).map_add ..))).symm

theorem size_op (ha : IsApproximable a) (ha' : IsApproximable a') : size (op a a') ^ 2 = size a ^ 2 + size a' ^ 2 + 2 * (len a * len a') := by
  have l : size (left Γ a) ^ 2 = size a ^ 2 := MetricUltralimit₃.unique_real ((lim_left a.lim_rep).size.pow 2) (a.lim_rep.size.pow 2)
    fun j => ((System.embed_inl ..).scales.norm_sq (a.rep j)).trans (one_mul _)
  have r : size (right Ω a') ^ 2 = size a' ^ 2 := MetricUltralimit₃.unique_real ((lim_right a'.lim_rep).size.pow 2) (a'.lim_rep.size.pow 2)
    fun j => ((System.embed_inr ..).scales.norm_sq (a'.rep j)).trans (one_mul _)
  have p : pair (left Γ a) (right Ω a') = len (left Γ a) * len (right Ω a') := (ind φ Ω Γ).pair_eq ha.left ha'.right
  have l' : len (left Γ a) = len a := MetricUltralimit₃.unique_real (lim_left a.lim_rep).len a.lim_rep.len
    fun j => ((System.embed_inl ..).scales.mean (a.rep j)).trans (one_mul _)
  have r' : len (right Ω a') = len a' := MetricUltralimit₃.unique_real (lim_right a'.lim_rep).len a'.lim_rep.len
    fun j => ((System.embed_inr ..).scales.mean (a'.rep j)).trans (one_mul _)
  rw [op, U.size_sq_coneAdd, l, r, p, l', r']

theorem pair_op (ha : IsApproximable a) (ha' : IsApproximable a') (hb : IsApproximable b) (hb' : IsApproximable b') :
    pair (op a a') (op b b') = pair a b + pair a' b' + len a * len b' + len a' * len b := by
  have := U.size_sq_coneAdd (op a a') (op b b')
  rw [cadd_op_op_comm ha ha' hb hb', size_op ha ha', size_op hb hb', size_op (ha.add hb) (ha'.add hb'), U.size_sq_coneAdd,
    U.size_sq_coneAdd, U.len_coneAdd, U.len_coneAdd] at this
  linarith

attribute [irreducible] pt mv op IsApproximable

set_option backward.isDefEq.respectTransparency true in
set_option maxHeartbeats 1000000 in
theorem op_assoc [∀ i, Finite (Ω' i)] [∀ i, Nonempty (Ω' i)] {c : K φ Ω'} (ha : IsApproximable a) (ha' : IsApproximable a') (hc : IsApproximable c) :
    mv (fun i => .prodAssoc (Ω i) (Γ i) (Ω' i)) (op (op a a') c) = op a (op a' c) := by
  have s (j : ℝ × I) := slots (φ.R j.1 j.2) (a.rep j) (a'.rep j) (c.rep j)
  have z (Ω : I → Type) : MetricUltralimit₃.Lim (fun j : ℝ × I => (0 : (φ.R j.1 j.2).Flag (Ω j.2))) (0 : K φ Ω) := MetricUltralimit₃.lim_zero
  let e i := Equiv.prodAssoc (Ω i) (Γ i) (Ω' i)
  have l₁ := lim_mv e (lim_op (Ω := fun i => Ω i × Γ i) (lim_op a.lim_rep (z Γ)) (z Ω'))
  have r₁ := lim_op (Γ := fun i => Γ i × Ω' i) a.lim_rep (z fun i => Γ i × Ω' i)
  have l₂ := lim_mv e (lim_op (Ω := fun i => Ω i × Γ i) (lim_op (z Ω) a'.lim_rep) (z Ω'))
  have r₂ := lim_op (Γ := fun i => Γ i × Ω' i) (z Ω) (lim_op a'.lim_rep (z Ω'))
  have l₃ := lim_mv e (lim_op (Ω := fun i => Ω i × Γ i) (z fun i => Ω i × Γ i) c.lim_rep)
  have r₃ := lim_op (Γ := fun i => Γ i × Ω' i) (z Ω) (lim_op (z Γ) c.lim_rep)
  have one : @Eq (K φ fun i => Ω i × Γ i × Ω' i) (mv e (op (op a 0) 0)) (op a 0) := l₁.eq r₁ fun j => (s j).1
  have two : @Eq (K φ fun i => Ω i × Γ i × Ω' i) (mv e (op (op 0 a') 0)) (op 0 (op a' 0)) := l₂.eq r₂ fun j => (s j).2.1
  have three : @Eq (K φ fun i => Ω i × Γ i × Ω' i) (mv e (op 0 c)) (op 0 (op 0 c)) := l₃.eq r₃ fun j => (s j).2.2
  have := congrArg₂ U.cadd (congrArg₂ U.cadd one two) three
  rw [← mv_cadd_distrib, ← mv_cadd_distrib, cadd_op_op_comm (ha.oplus .zero) .zero (IsApproximable.zero.oplus ha') .zero, cadd_op_op_comm ha .zero .zero ha',
    cadd_op_op_comm ha .zero .zero (ha'.oplus .zero)] at this
  simp only [U.coneAdd_zero₂, U.zero_coneAdd₂] at this
  rw [cadd_op_op_comm (ha.oplus ha') .zero .zero hc, cadd_op_op_comm ha (ha'.oplus .zero) .zero (IsApproximable.zero.oplus hc),
    cadd_op_op_comm ha' .zero .zero hc] at this
  simpa only [U.coneAdd_zero₂, U.zero_coneAdd₂] using this

end ShtukaTheory.State
