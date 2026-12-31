import Gln.GaussianModel.QuaternionForms.Completion.Kernels.Ideals

noncomputable section
namespace QuaternionForms.Kernels
open GaussianFoundations.Laurent Set Function Filter Topology Global
open GaussianFoundations (Flow)
open scoped ENNReal PowerSeries MvPowerSeries.WithPiTopology

variable {F L : Type} [VField F] [CField L] {γ : Type*} [MulAction 𝔖 γ] {z : γ}

variable (F) in
def args : Fin 3 → Arg 2 (𝒪.ofConst F) := ![.var 0, .var 1, .pt (.id F)]

theorem args_isSubstitutable {i : Fin 2} {k : Fin 3} (h : i.castSucc ≠ k) : (args F k).IsSubstitutable₂ i := by
  fin_cases i <;> fin_cases k <;> simp_all [args, Point.depth]

section
variable (T : SeriesSpace F)

theorem perm_apart {i : ℕ} (h : T.frames i ⫫ z) : T.perm i • T.act ⫫ z := by
  have : T.frames 0 ⫫ (T.perm i)⁻¹ • z := by simpa only [← T.perm_frames i, inv_smul_smul] using h.smul (T.perm i)⁻¹
  exact smul_inv_smul (T.perm i) z ▸ (T.act_apart (T.frames_zero_fst ▸ Frame.fst_apart this)).smul (T.perm i)

theorem arg_var (i : Fin 2) (a) : T.arg (.var i : Arg 2 (𝒪.ofConst F)) a = Series.inVar i ((𝒪.ofConst F).series ((T.perm i • T.act) a)) := by
  simp [SeriesSpace.arg, Act.smul_apply, T.actOver_apply]

theorem arg_const {y : Arg 2 (𝒪.ofConst F)} {q} (h : ∀ i, y = .var i → q ⫫ T.frames i) : T.arg y (𝒪.ofConst F q) = .C (𝒪.ofConst F q) := by
  obtain i | x := y
  · have : (T.perm i)⁻¹ • q ⫫ T.frames 0 := by simpa only [← T.perm_frames i, inv_smul_smul] using (h i rfl).smul (T.perm i)⁻¹
    rw [arg_var, Act.smul_apply, ← map_smul (𝒪.ofConst F), T.const (T.frames_zero_fst ▸ Frame.apart_fst this)]; simp
  · simp [SeriesSpace.arg]

theorem subst_act {i : Fin 2} {y : Arg 2 (𝒪.ofConst F)} (o : y.IsSubstitutable₂ i) {a} (h : T.perm i • a ⫫ T.frames) :
    T.subst i y (T.actOver (𝒪.ofConst F) a) = T.arg (.var i : Arg 2 (𝒪.ofConst F)) (T.perm i • a) := by
  have e (f) : T.subst i y f = Series.subst (T.arg y).toNonUnitalRingHom (.punit i) (T.perm i • f) := rfl
  have e' (f : (𝒪 F)⟦X⟧) : Series.inVar i f = Series.subst MvPowerSeries.C.toNonUnitalRingHom (.punit i) f := rfl
  rw [arg_var, e, e', T.actOver_apply, ← map_smul (𝒪.ofConst F).series,
    show T.perm i • T.act a = (T.perm i • T.act) (T.perm i • a) by simp [Act.smul_apply]]
  ext1 m
  simp only [Series.coeff_subst, NHom.coeff_series]
  refine Finset.sum_congr rfl fun _ _ => congrArg _ (arg_const T fun j e => ?_)
  subst e
  have := perm_apart T (T.frames_apart (Fin.val_injective.ne (Ne.symm o)))
  have := (h.symm.apply j).symm
  apart

theorem subst_C (i : Fin 2) (y : Arg 2 (𝒪.ofConst F)) (a) : T.subst i y (.C a) = T.arg y (T.perm i • a) :=
  (congrArg ((T.arg y).subst _) Series.copy_C₁).trans (Act.subst_C₁ ..)

structure Three where
  act : Act (ConfigurationRing F (Fin 3)) (MvPowerSeries (Fin 2) (𝒪 F))
  frame : Frame
  const (q) : q ⫫ frame → act (ConfigurationRing.base F _ q) = .C (𝒪.ofConst F q)
  subst {i : Fin 2} {k : Fin 3} {a} : i.castSucc ≠ k → a ⫫ frame →
    T.subst i (args F k) (T.pair a) = act ((ConfigurationRing.var F i.castSucc).pair (ConfigurationRing.var F k) (T.perm i • a))

theorem exists_three : ∃ (Ψ : Act (ConfigurationRing F (Fin 3)) (MvPowerSeries (Fin 2) (𝒪 F))) (f : Frame), ∀ k a, a ⫫ f → Ψ (ConfigurationRing.var F k a) = T.arg (args F k) a := by
  have far (k : Fin 3) {a : 𝒪 F} {δ : Type} [MulAction 𝔖 δ] {z : δ} (h : a ⫫ z) (d : T.frames k ⫫ z) : T.arg (args F k) a ⫫ z := by
    have (i : Fin 2) (d : T.frames i ⫫ z) : T.arg (.var i : Arg 2 (𝒪.ofConst F)) a ⫫ z := by
      have := perm_apart T d
      rw [arg_var]; apart
    fin_cases k
    exacts [this 0 d, this 1 d, Series.C_apart h]
  obtain ⟨Ψ, -, -, -, e⟩ := RTensor.exists_act (z := ()) (fun _ : Fin 3 => 𝒪.ofConst F) ((Series.constHom (Fin 2) _).comp (𝒪.ofConst F)).toAct
    (fun k => T.arg (args F k)) (fun k => Act.agrees_of_apart T.frames fun q h => arg_const T fun i _ => (h.symm.apply _).symm)
    (fun k l n => Act.commutes_of_apart T.frames fun a b d p q => Apart.comm <|
      far k (far l d.symm (p.symm.apply _)).symm (far l (q.symm.apply _).symm (T.frames_apart (Fin.val_injective.ne n.symm))).symm) apart_unit apart_unit
  obtain ⟨f, l⟩ := exists_frame (Ψ, fun k => T.arg (args F k))
  exact ⟨Ψ, f, fun k a h => let ⟨h, d⟩ := apart_prod.1 (l.of_frame h); (e k).apply_hom h (d.symm.apply k).symm⟩

theorem nonempty_three : Nonempty (Three T) := by
  obtain ⟨Ψ, f', e⟩ := exists_three T
  obtain ⟨f, l⟩ := exists_frame (T.frames 0, f', fun i => (T.perm i)⁻¹ • (f', T.frames))
  refine ⟨Ψ, f, fun q h => ?_, fun {i k a} n h => ?_⟩
  · rw [← (ConfigurationRing.var F (2 : Fin 3)).const]; exact e 2 _ (NHom.apart _ (apart_prod.1 (apart_prod.1 (l.of_frame h)).2).1)
  refine pair_induction (p := fun a => T.subst i (args F k) (T.pair a) = Ψ ((ConfigurationRing.var F i.castSucc).pair (ConfigurationRing.var F k) (T.perm i • a)))
    (l.of_frame h) (fun a h => ?_) (by simp +contextual) (by simp +contextual)
  simp only [apart_prod] at h
  have d := (h.2.2.symm.apply i).symm.smul (T.perm i)
  simp only [smul_inv_smul, apart_prod] at d
  simp only [← map_smul (ConfigurationRing.var F _).hom, ConfigurationRing.lift_var, Matrix.cons_val_zero, Matrix.cons_val_one, e _ _ d.1, T.pair_fst h.1, T.pair_snd h.1]
  rw [show args F i.castSucc = .var i by fin_cases i <;> rfl]
  exact ⟨subst_act T (args_isSubstitutable n) d.2, subst_C ..⟩

end

theorem subst_mem [VComplete F] {T : SeriesSpace F} {K f} (h : T.IsKernel K) (m : f ∈ K) (i : Fin 2) (y : Arg 2 (𝒪.ofConst F)) :
    T.subst i y f ∈ T.ideal K i y := by
  obtain ⟨g, _, _, _, l, rfl, -⟩ := h.exists_division
  rw [SeriesSpace.IsKernel.ideal_eq rfl (l.of (by simp +contextual))]
  exact mem_img.2 (map_dvd _ (mem_img.1 m))

variable {Z : Flow} {α : Translations L Z} {o : α.Place} {A : o.Germ} {Γ : Ideals α} {T : SeriesSpace A.F} {B C P Q : Profile Z}

theorem ker_shift (τ : o.D) : (ker Γ T P).push (A.S.int τ).series ≤ ker Γ T (P.shift τ) := by
  refine (RIdeal.gc _).l_le (ker_le (isClosed_ker.preimage (continuous_series ((A.S.int τ).continuous_depth (by simp)))) (T.frames 0) fun f m d => ?_)
  rw [RIdeal.mem_pull, pair_induction (p := fun b => (A.S.int τ).series (T.pair b) = T.pair ((ConfigurationRing.var _ 0).pair (A.S.move τ (ConfigurationRing.var _ 1)) b))
    ((two A).apart d) (fun a h => ?_) (by simp +contextual) (by simp +contextual)]
  · convert mem_ker (T := T) (Γ.shift_mem τ m) using 2
    exact (pair_two ..).trans (Var.map_pair _ _ _ _ (by simp) (by simp [int_y])).symm
  · refine ⟨PowerSeries.ext ?_, ?_⟩ <;> simp [T.pair_fst h, T.pair_snd h, T.pair_snd ((A.S.int τ).apart h), T.actOver_apply]

theorem Three.hull_le (Ψ : Three T) {N : RIdeal _} (c : LevelClosed N) : hull ((ConfigurationRing.base A.F _).comp A.const.toNHom) (N.pull Ψ.act) ≤ N.pull Ψ.act :=
  hull_pull A.base Ψ.frame (fun _ a => Ψ.const _ (A.const.toNHom.apart a)) (isClosed_of_level c)

theorem mul_subst_mem [Nominal γ] {N : RIdeal _} (c : LevelClosed N) {i : Fin 2} {k : Fin 3} {u f} (m : f ∈ ker Γ T P) (z : γ)
    (h : ∀ f ∈ Γ.I P, f ⫫ z → u * T.subst i (args _ k) (T.pair (two A f)) ∈ N) (n : i.castSucc ≠ k := by decide) : u * T.subst i (args _ k) f ∈ N :=
  ker_le (N := (N.colon u).pull (T.subst i (args _ k)))
    ((isClosed_of_level c).preimage ((continuous_const_mul u).comp (continuous_substIn T (args_isSubstitutable n)))) z h m

variable (j : A.Jets Γ T) (n : A.Normal Γ)
include j n

theorem Three.of_le (Ψ : Three T) (P) (i : Fin 2) (k : Fin 3) (h : i.castSucc ≠ k := by decide) :
    Γ.of P (pt A (ConfigurationRing.var _ i.castSucc)) (pt A (ConfigurationRing.var _ k)) ≤ (T.ideal (ker Γ T P) i (args _ k)).pull Ψ.act :=
  of_le_pull (Ψ.hull_le ((isKernel_ker j n P).levelClosed_ideal (args_isSubstitutable h))) (T.perm i • Ψ.frame) fun f m d => by
    have := subst_mem (isKernel_ker j n P) (mem_ker (Γ.smul_mem (T.perm i)⁻¹ m)) i (args _ k)
    rwa [Ψ.subst h ((two A).apart (by simpa using d.smul (T.perm i)⁻¹)), map_smul (two A), smul_inv_smul, pair_two] at this

theorem ker_adj : T.ideal (ker Γ T P) 0 (args _ 1) ≤ T.ideal (ker Γ T P.adj) 1 (args _ 0) := by
  obtain ⟨Ψ⟩ := nonempty_three T
  refine Submodule.span_le.2 (image_subset_iff.2 fun f m => ?_)
  rw [mem_preimage, ← one_mul (T.subst _ _ f)]
  refine mul_subst_mem ((isKernel_ker j n _).levelClosed_ideal (args_isSubstitutable (i := 1) (k := 0) (by decide))) m.1 Ψ.frame fun f m d => ?_
  rw [one_mul, Ψ.subst (by decide) ((two A).apart d), Fin.val_zero, T.perm_zero, one_smul, pair_two]
  exact Ψ.of_le j n P.adj 1 0 (by decide) (by rw [Γ.of_adj]; exact RIdeal.mem_push _ m)

theorem ker_binomial (h : B.FitsInside C P) : T.ideal (ker Γ T P) 0 (args _ 2) ⊓ T.ideal (ker Γ T Q) 1 (args _ 2) ≤
    T.ideal (ker Γ T B) 0 (args _ 1) ⊔ T.ideal (ker Γ T (Q + C)) 1 (args _ 2) := by
  obtain ⟨Ψ⟩ := nonempty_three T
  have K := isKernel_ker j n
  have c := (K B).levelClosed_sup (K (Q + C)) zero_ne_one (args_isSubstitutable (k := 1) (by decide)) (args_isSubstitutable (k := 2) (by decide)) nofun
  obtain ⟨f, _, _, _, l, e, -⟩ := (K P).exists_division
  obtain ⟨g, _, _, _, l', e', -⟩ := (K Q).exists_division
  replace l : Lies (range (T.frames 0)) f := l.of (by simp +contextual)
  rw [(K P).ideal_inf_ideal (K Q) e e' (lies_pair l (l'.of (by simp +contextual))) zero_ne_one (args_isSubstitutable (by decide)) (args_isSubstitutable (by decide)) (by nofun), img_le]
  refine mul_subst_mem c (e'.le (self_mem_img g)) (Ψ.frame, (T.perm 1)⁻¹ • f) fun s m d => ?_
  obtain ⟨d, d'⟩ := apart_prod.1 ((two A).apart d)
  have far : (T.perm 1)⁻¹ • f ⫫ T.pair := T.lies_pair.of_frame <| by
    simpa only [← T.perm_frames 1, inv_smul_smul] using (l.of_frame (T.frames_apart one_ne_zero)).symm.smul (T.perm 1)⁻¹
  replace far : T.perm 0 • f ⫫ T.perm 1 • T.pair (two A s) := by simpa using (by apart : (T.perm 1)⁻¹ • f ⫫ T.pair (two A s)).smul (T.perm 1)
  have comm : Commute (T.subst 0 (args _ 2) f) (T.subst 1 (args _ 2) (T.pair (two A s))) :=
    (Series.inVar_apart (i := (0 : Fin 2)) (Series.inVar_apart (i := 1) far.symm).symm).comm
  rw [comm]
  refine mul_subst_mem c (e.le (self_mem_img f)) (Ψ.frame, T.perm 1 • s) fun t k a => ?_
  obtain ⟨a, a'⟩ := apart_prod.1 a
  rw [Ψ.subst (by decide) d, Ψ.subst (by decide) ((two A).apart a), Fin.val_zero, T.perm_zero, one_smul,
    ← map_smul, pair_two, pair_two, ← map_mul, Fin.val_one, (NHom.apart (Var.pair _ _) (NHom.apart (Var.pair _ _) a').symm).comm.eq]
  refine Ψ.hull_le c (hull_mono (sup_le (fun _ m => RIdeal.mem_pull _ |>.2 ?_) fun _ m => RIdeal.mem_pull _ |>.2 ?_) (Γ.binomial h k (Γ.smul_mem _ m) a' _ _ _))
  exacts [Submodule.mem_sup_left (Ψ.of_le j n B 0 1 (by decide) m), Submodule.mem_sup_right (Ψ.of_le j n (Q + C) 1 2 (by decide) m)]

end QuaternionForms.Kernels
