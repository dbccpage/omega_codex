import Gln.GaussianModel.QuaternionForms.Disc.Kernel.JetLayerRanks

noncomputable section
namespace QuaternionForms.DiscKernel
open GaussianFoundations.Laurent Set Function Filter Topology SeriesSpace
open PowerSeries (X C coeff)
open scoped ENNReal PowerSeries Pointwise

variable {F D κ : Type} [VField F] [VComplete F] [Fintype κ] {T : SeriesSpace F} {K K' : RIdeal (𝒪 F)⟦X⟧} {f g : (𝒪 F)⟦X⟧} {p : κ → Const F}
  {b : κ → (Const F)⟦X⟧} {ε : ℝ}

local notation "ι" => NHom.series (σ := Unit) (𝒪.ofConst F)
local notation "y" => (Arg.pt (Point.id F) : Arg 2 (𝒪.ofConst F))

abbrev ConstBasis (K : RIdeal (𝒪 F)⟦X⟧) (p : κ → Const F) (b : κ → (Const F)⟦X⟧) := IsBasisMod C K (fun m => 𝒪.ofConst F (p m)) fun m => ι (b m)

theorem exists_basis (h : T.IsKernel K) : ∃ (m : ℕ) (p : Fin m → Const F) (b : _), Lies (range (T.frames 0)) (p, b) ∧ ConstBasis K p b := by
  obtain ⟨f, m, p, b, l, e, -, d⟩ := h.exists_division
  exact ⟨m, p, b, (lies_prod.1 l).2, by simpa [e] using (d F _ (.id F) (by simp [Point.depth])).1⟩

omit [VComplete F] in
theorem apart_perm {α β : Type*} [MulAction 𝔖 α] [MulAction 𝔖 β] {a : α} {b : β} (l : Lies (range (T.frames 0)) a) (k : Lies (range (T.frames 0)) b) :
    T.perm 1 • b ⫫ a := l.of_frame (T.perm_apart (T.apart_others_of_lies k) one_ne_zero)

theorem mul_mem_second (h : T.IsKernel K) (l : Lies (range (T.frames 0)) f) (m : g ∈ K) : T.subst 0 y f * T.subst 1 y g ∈ T.ideal K 1 y := by
  obtain ⟨a, e, k⟩ := h.exists_img
  have := apart_perm l k
  have c : T.subst 0 y f ⫫ T.subst 1 y a := by simpa [subst_pt] using Series.inVar_apart (Series.inVar_apart this).symm
  have m := h.subst_mem (i := 1) m y
  rw [IsKernel.ideal_eq e k] at m ⊢
  exact c.comm.mem_stab _ m

theorem tower_free (h : T.IsKernel K) (k : T.IsKernel K') (l : Lies (range (T.frames 0)) (p, b)) (B : ConstBasis K p b) {w : κ → (𝒪 F)⟦X⟧}
    (z : ∑ m, T.subst 0 y (ι (b m)) * T.subst 1 y (w m) ∈ T.ideal K 0 (.var 1 : Arg 2 (𝒪.ofConst F)) ⊔ T.ideal K' 1 y) (m) :
    C (T.perm 1 • 𝒪.ofConst F (p m)) * w m ∈ K' := by
  obtain ⟨_, p', b', l', B'⟩ := exists_basis k
  obtain ⟨lp, lb⟩ := lies_prod.1 l
  have W := h.tower k (i := 0) (j := 1) (by simp) («y» := .var 1) (x := .id F) (by simp) (by simp [Point.depth]) (lies_pair lp (lies_pair lb l')) B B'
  have z := sub_mem z (Submodule.mem_sup_right (sum_mem (t := .univ) fun m _ => mul_mem_second k (NHom.lies ι (lb.apply m)) (B'.sub_rem (w m))))
  have z (n) : T.perm 1 • 𝒪.ofConst F (p m) * B'.rem (w m) n = 0 := by
    have := W.free (fun q => T.perm 1 • B'.rem (w q.1) q.2) (by
      simpa [mul_sub, Fintype.sum_prod_type, Finset.mul_sum, subst_pt, mul_assoc, Finset.smul_sum, smul_sub] using z) (m, n)
    simpa [mul_assoc, B'.idem_rem] using congrArg (T.perm 1 • ·) this
  have c {f : (𝒪 F)⟦X⟧} (l : Lies (range (T.frames 0)) f) : Commute (C (T.perm 1 • 𝒪.ofConst F (p m))) f :=
    (Series.C_apart₁ (apart_perm l (NHom.lies _ (lp.apply m)))).comm
  obtain ⟨a, rfl, la⟩ := k.exists_img
  simpa only [mul_sub, Finset.mul_sum, (c (NHom.lies ι ((lies_prod.1 l').2.apply _))).left_comm, ← map_mul, z, map_zero, mul_zero, Finset.sum_const_zero,
    sub_zero] using (c la).mem_stab _ (B'.sub_rem (w m))

variable [Group D] [TopologicalSpace D] [MeasurableSpace D] [Scaled D] {S : Scaling F D} (Δ : PreDisc S) (σ : D) {P Q β : Profile D} {a t : 𝒪 F}

def ByValue (β : Profile D) (a t : 𝒪 F) : Prop := ∀ A, ∀ f ∈ Δ.K A, (Δ.actOver (𝒪.ofConst F) a - C (S.int σ a)) * (C t * f) ∈ Δ.K (A + β)

variable {Δ σ}

theorem ByValue.smul (h : ByValue Δ σ β a t) {g : 𝔖} (o : (a, t) ⫫ Δ.frame) (o' : g • (a, t) ⫫ Δ.frame) : ByValue Δ σ β (g • a) (g • t) := by
  obtain ⟨k, e, x⟩ := o.exists_glue (g := g) (h := 1) (by rwa [one_smul])
  simp only [Prod.smul_mk, Prod.mk.injEq, one_smul, Frame.smul_eq_iff] at e x
  have x : ∀ s ∈ range Δ.frame, k s = s := forall_mem_range.2 x
  intro A f m
  rw [← (Δ.isKernel _).lies.fixed x, RIdeal.mem_copy] at m ⊢
  simpa [← e.1, ← e.2, actOver_apply, Act.smul_eq_iff.1 (Δ.lies.fixed x), smul_sub] using h A _ m

theorem byValue_of_lies (fit : P.Fits β Q) {φ} {r : κ → 𝒪 F} (l : Lies (range (Δ.frames 0)) (p, b, φ, r, t)) (B : ConstBasis (Δ.K P) p b)
    (h : ι φ - ∑ m, ι (b m) * C (r m) ∈ Δ.K P) (k : (ι φ - ∑ m, ι (b m) * C (S.int σ (r m))) * C t ∈ Δ.K Q) {m} (e : 𝒪.ofConst F (p m) * r m = r m) :
    ByValue Δ σ β (Δ.perm 1 • r m) (Δ.perm 1 • t) := by
  intro A f n
  simp only [lies_prod] at l
  obtain ⟨lp, lb, lφ, lr, lt⟩ := l
  have c {a : 𝒪 F} (l : Lies (range (Δ.frames 0)) a) : Lies (range (Δ.frames 0)) (C a) := (Series.constHom Unit _).lies l
  have k := binomial_id Δ A fit ⟨RIdeal.mul_mem ((Δ.isKernel Q).subst_mem k y) _, mul_mem_second (Δ.isKernel A)
    (lies_mul (lies_sub (NHom.lies ι lφ) (lies_sum fun m _ => lies_mul (NHom.lies ι (lb.apply m)) (c ((S.int σ).lies (lr.apply m))))) (c lt)) n⟩
  have h := RIdeal.mul_mem ((Δ.isKernel P).subst_mem (i := 0) h (.var 1 : Arg 2 (𝒪.ofConst F))) (MvPowerSeries.C t * Δ.subst 1 y f)
  have x (a : 𝒪 F) : Δ.subst 1 y (Δ.actOver (𝒪.ofConst F) (Δ.perm 1 • a)) = Δ.arg (.var 1 : Arg 2 (𝒪.ofConst F)) a := by
    simp [subst_pt, arg_var, actOver_apply]
  have x' {φ} (l : Lies (range (Δ.frames 0)) φ) : Δ.subst 0 (.var 1 : Arg 2 (𝒪.ofConst F)) (ι φ) = Δ.subst 0 y (ι φ) := by
    rw [Δ.subst_const (by simp) (Δ.apart_others_of_lies l), Δ.subst_const (by simp) (Δ.apart_others_of_lies l)]
  have := tower_free (Δ.isKernel P) (Δ.isKernel (A + β)) (lies_pair lp lb) B
    (w := fun m => (Δ.actOver (𝒪.ofConst F) (Δ.perm 1 • r m) - C (S.int σ (Δ.perm 1 • r m))) * (C (Δ.perm 1 • t) * f)) (by
      convert sub_mem k (Submodule.mem_sup_left h) using 1; · rfl
      rw [map_mul _ _ (C t), mul_assoc]
      simp [subst_C, x, x' lφ, x' (lb.apply _), sub_mul, mul_sub, Finset.sum_mul, mul_assoc]) m
  have o : Δ.perm 1 • p m ⫫ Δ.frame := apart_perm (Δ.lies_frames_zero Δ.frame.lies) (lp.apply m)
  convert this using 1
  conv_lhs => rw [← e, smul_mul', ← map_smul]
  simp only [actOver_apply, map_mul, Δ.const o]; simp [sub_mul, mul_sub, mul_assoc]

theorem slight_rem (B : ConstBasis (Δ.K P) p b) (φ m) (g : 𝔖) (h : 0 < ε) :
    Slight Δ σ ε (atX Δ (g • B.rem (ι φ) m) - atY Δ σ (g • B.rem (ι φ) m)) := by
  have hr := B.sub_rem (ι φ)
  have er := B.idem_rem (ι φ) m
  generalize B.rem (ι φ) = r at *
  obtain ⟨Q, i, q⟩ := P.exists_mass_outside (lt_add_of_pos_right _ (half_pos h))
  obtain ⟨t, rt, ht⟩ : ∃ t : 𝒪 F, ‖((1 - t : 𝒪 F) : F)‖ ≤ ε / 2 ∧ (ι φ - ∑ m, ι (b m) * C (r m)) * C t ∈ Δ.K Q := by
    refine Lat.exists_mul_mem (Δ.isKernel Q).lattice hr (by positivity) ?_
    grw [← Δ.ker_id, ← Δ.ker_id, rk_layer Δ (by simp [Point.depth]) i.le, q]; simp
  have ht : (ι φ - ∑ m, ι (b m) * C (S.int σ (r m))) * C (S.int σ t) ∈ Δ.K (Q.shift σ) := by
    simpa [show (S.int σ).comp (𝒪.ofConst F) = 𝒪.ofConst F from NHom.ext (by simp)] using Δ.shift_le σ Q (RIdeal.mem_push _ ht)
  obtain ⟨k, x, l⟩ := Δ.exists_lies_frames_zero (p, b, φ, r, S.int σ t)
  have x (P) := (Δ.isKernel P).lies.fixed x
  refine ⟨h.le, (i.thin_shift σ).mono fun β fit A => ?_⟩
  have v := byValue_of_lies (σ := σ) (m := m) fit.fits l (by simpa [x, Pi.smul_def, ConstBasis] using B.smul (by simp) k)
    (by rw [← x, RIdeal.mem_copy]; simpa [smul_sub, Finset.smul_sum] using hr) (by rw [← x, RIdeal.mem_copy]; simpa [smul_sub, Finset.smul_sum] using ht)
    (by simpa only [smul_mul', map_smul, Pi.smul_apply] using congrArg (k • ·) er)
  obtain ⟨j, e⟩ := exists_fresh_eq (outer Δ) 0 (g • (r m, S.int σ t))
  simp only [Prod.smul_mk, lies_prod] at l
  have v := v.smul (g := j * g * k⁻¹ * Δ.perm 1) (apart_perm (Δ.lies_frames_zero Δ.frame.lies) (lies_pair (l.2.2.2.1.apply m) l.2.2.2.2))
    (by have := Δ.apart_frame (outer_apart Δ (g • (r m, S.int σ t))); rw [e] at this; simpa [mul_smul] using this)
  simp only [Prod.smul_mk, fresh_pair, Prod.mk.injEq] at e
  have s := sub_mem (atX_stab Δ (A + β) (g • r m)) (atY_stab Δ σ _ (g • r m))
  have v : ((atX Δ (g • r m) - atY Δ σ (g • r m)) * atY Δ σ (g • t)) • Δ.K A ≤ Δ.K (A + β) :=
    RIdeal.smul_le.2 (by simpa [mul_smul, atX_apply, atY_apply, e.1, e.2, mul_assoc] using v A)
  generalize atX Δ (g • r m) - atY Δ σ (g • r m) = z at *
  rw [show z = z * atY Δ σ (g • t) + z * atY Δ σ (g • (1 - t)) by simp [smul_sub, mul_sub]]
  grw [rk_add, SRk.eq_zero v, zero_add, mul_smul, rk_left s, rk_hom (atY_stab Δ σ _) (atY_stab Δ σ _), rk_K_add]
  gcongr
  rw [𝒪.coe_smul, rank_smul]; linarith

variable (Δ σ) in
theorem thin_layers : ∃ L : ConstSubfield F, (∀ P, DefinedOver L (Δ.K P)) ∧ ∀ a : 𝒪 F, (a : F) ∈ L → ∀ ε > 0, ∀ᶠ β in Profile.thin σ, ∀ B,
    SRk ((atX Δ a - atY Δ σ a) • Δ.K B) (Δ.K (B + β)) ≤ .ofReal ε * .ofReal β.mass := by
  obtain ⟨L, h⟩ := (sizes Δ σ).exists_constSubfield_mem_iff_nearly_agree fun c => by
    rw [atX_apply, atY_apply, ← map_fresh, actOver_apply, Δ.const (Δ.apart_frame (outer_apart Δ c)), S.int_const, NHom.series_C₁]
  refine ⟨L, fun P => ?_, fun a m ε p => by simpa using ((h a).1 m 1 ε p).2⟩
  obtain ⟨_, p, b, -, B⟩ := exists_basis (Δ.isKernel P)
  exact ((Δ.isKernel P).definedOver_iff_basis B).2 fun φ => ⟨_, fun m => (h _).2 fun g _ => slight_rem B φ m g, B.sub_rem _⟩

end QuaternionForms.DiscKernel
