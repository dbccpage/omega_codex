import Gln.GaussianModel.QuaternionForms.Disc.Comparison.Charts

noncomputable section
namespace QuaternionForms.DiscComparison
open GaussianFoundations.Laurent Function Filter MulOpposite
open Set hiding antidiagonal mem_antidiagonal
open PowerSeries (C coeff)
open scoped PowerSeries Pointwise

variable {F F' : Type} [VField F] [VField F'] {m : ℕ}

structure IsProductSubmodule (S S' : Split (𝒪 F) m) (X Y : Set (ℕ → ℕ → 𝒪 F)) : Prop where
  apart : S ⫫ S'
  β (i j) : ∀ Φ ∈ X, on₂ (S'.β j) (on₁ (S.β i) Φ) ∈ hull Y
  α (i j) : ∀ Φ ∈ Y, on₁ (S.α i) (on₂ (S'.α j) Φ) ∈ hull X

namespace IsProductSubmodule

variable {S S' : Split (𝒪 F) m} {X Y X' Y' : Set (ℕ → ℕ → 𝒪 F)}

theorem included (h : IsProductSubmodule S S' X Y) (k : IsProductSubmodule S S' X' Y') (l : Y ⊑ Y') : X ⊑ X' := included_iff.2 fun Φ m => by
  have e : ∑ i, ∑ j, on₁ (S.α i) (on₂ (S'.α j * S'.β j) (on₁ (S.β i) Φ)) = Φ := by
    simp only [← map_sum, ← LinearMap.sum_apply, S'.sum]; simpa using congr(on₁ $S.sum Φ)
  rw [← e]
  exact sum_mem fun i _ => sum_mem fun j _ => by simpa using ((steady_on₁ _).mul (steady_on₂ _)).mem (k.α i j) (l.mem (h.β i j Φ m))

theorem included' [NeZero m] (h : IsProductSubmodule S S' X Y) (k : IsProductSubmodule S S' X' Y') (e : S.e = 1) (e' : S'.e = 1) (l : X ⊑ X') : Y ⊑ Y' := included_iff.2 fun Φ m => by
  have : on₂ (S'.β 0) (on₁ (S.β 0 * S.α 0) (on₂ (S'.α 0) Φ)) ∈ hull Y' := by
    simpa using ((steady_on₂ _).mul (steady_on₁ _)).mem (k.β 0 0) (l.mem (h.α 0 0 Φ m))
  have : on₂ (S'.β 0 * S'.α 0) Φ ∈ hull Y' := by simpa [S.orth, e] using this
  simpa [S'.orth, e'] using this

theorem union {Y Y' : Submodule (𝒪 F)ᵐᵒᵖ (ℕ → ℕ → 𝒪 F)} (h : IsProductSubmodule S S' X Y) (k : IsProductSubmodule S S' X' Y') : IsProductSubmodule S S' (X ∪ X') ↑(Y ⊔ Y') := by
  have mono {X Y : Set (ℕ → ℕ → 𝒪 F)} (l : X ⊆ Y) : X ⊑ Y := included_iff.2 fun _ m => subset_hull (l m)
  refine ⟨h.apart, fun i j Φ m => m.elim (fun m => (mono (le_sup_left (a := Y))).mem (h.β i j Φ m))
    fun m => (mono (le_sup_right (b := Y'))).mem (k.β i j Φ m), fun i j Φ m => ?_⟩
  obtain ⟨a, p, b, q, rfl⟩ := Submodule.mem_sup.1 m
  rw [map_add, map_add]
  exact add_mem ((mono subset_union_left).mem (h.α i j a p)) ((mono subset_union_right).mem (k.α i j b q))

theorem flip (h : IsProductSubmodule S S' X Y) : IsProductSubmodule S' S (flip '' X) (flip '' Y) := by
  have e {X : Set (ℕ → ℕ → 𝒪 F)} {Φ} (m : Φ ∈ hull X) : _root_.flip Φ ∈ hull (_root_.flip '' X) :=
    steady_exchange.mem (fun _ m => subset_hull (mem_image_of_mem _ m)) m
  refine ⟨h.apart.symm, fun i j => forall_mem_image.2 fun Φ m => ?_, fun i j => forall_mem_image.2 fun Φ m => ?_⟩
  · rw [← on₁_on₂ (Split.β_apart (Split.β_apart h.apart).symm)]; exact e (h.β j i Φ m)
  · rw [on₁_on₂ (Split.α_apart (Split.α_apart h.apart).symm)]; exact e (h.α j i Φ m)

end IsProductSubmodule

theorem flip_vecs₂ (i j) (I : RIdeal (MvPowerSeries (Fin 2) (𝒪 F))) : flip '' (vecs₂ i j I : Set (ℕ → ℕ → 𝒪 F)) = vecs₂ j i I :=
  congrFun (image_eq_preimage_of_inverse (f := flip) (g := flip) (fun _ => rfl) fun _ => rfl) _

variable {T : SeriesSpace F} {U : Space F'} {c : Const F →ᵣ 𝒪 F'} {y : Point c} {K K' : RIdeal (𝒪 F)⟦X⟧} {i j : Fin 2}

theorem perm_apart {α β : Type*} [MulAction 𝔖 α] [MulAction 𝔖 β] {a : α} {b : β} (h : i ≠ j) (k : Lies (range (T.frames 0)) a)
    (l : Lies (range (T.frames 0)) b) : T.perm i • a ⫫ T.perm j • b := (k.image _).apart (l.image _) <| by
  have := Frame.apart_frame.1 (T.frames_apart (Fin.val_injective.ne h))
  rw [← T.perm_frames i, ← T.perm_frames j] at this
  rwa [← range_comp, ← range_comp, disjoint_range_iff]

theorem subst_eq (h : i ≠ j) (w : Arg 2 c) (ρ : 𝒪 F → (𝒪 F')⟦X⟧) (e : ∀ a, T.arg w a = Series.inVar j (ρ a)) (f) :
    T.subst i w f = ser₂ i j fun m => ser.symm (ρ (coeff m (T.perm i • f))) := subst_eq_ser₂ h (T.arg w).toNonUnitalRingHom ρ e (T.perm i • f)

theorem subst_pt_mul (h : i ≠ j) (f Ψ) : T.subst i (.pt y) f * ser₂ i j Ψ = ser₂ i j (on₁ (toeplitzHom (y.hom.series (T.perm i • f))) Ψ) := by
  rw [subst_eq h (.pt y) (fun a => C (y a)) (by simp [SeriesSpace.arg]), ser₂_mul h]
  congr 1; funext m n
  rw [on₁_apply, toeplitzHom_apply, PowerSeries.coeff_mul]; simp [convolve_apply, -map_smul]

theorem on₁_mul {R : Type} [Ring R] (f : Row R) (φ ψ : ℕ → R) : on₁ f (fun m n => φ m * ψ n) = fun m n => f φ m * ψ n :=
  funext₂ fun m n => congrFun (map_smul f (op (ψ n)) φ) m

namespace Chart

variable (Γ : Chart T U y)

def copy (i : Fin 2) : Split (𝒪 F') Γ.m := (T.perm i • Γ.S).map c.toRingHom

theorem copy_apart {γ : Type*} [MulAction 𝔖 γ] {z : γ} (h : T.perm i • Γ.S ⫫ z) : Γ.copy i ⫫ z := h.of fun g e => by rw [copy, Split.smul_map, e]
theorem copies_apart (h : i ≠ j) : Γ.copy i ⫫ Γ.copy j := Γ.copy_apart (Γ.copy_apart (perm_apart h.symm Γ.lies Γ.lies)).symm

theorem smul_ker (f) : T.perm i • (Γ.ker (img f) : Set (ℕ → 𝒪 F')) = (Γ.copy i).pull (img (y.hom.series (T.perm i • f))) := by
  simp [ker, Split.smul_pull, copy, Split.smul_map]

theorem α_mem {f} (k : T.IsKernel (img f)) (l φ) :
    (Γ.copy i).α l (toeplitzHom (y.hom.series (T.perm i • f)) φ) ∈ T.perm i • (Γ.ker (img f) : Set (ℕ → 𝒪 F')) := by
  rw [mem_smul_set_iff_inv_smul_mem, copy, ← Split.smul_map, Split.smul_α, Row.smul_apply, inv_smul_smul]
  exact Split.α_mem _ (by simpa using C_mem_stab_img k.lies y.hom (c.apart Γ.apart)) (by rw [← Row.smul_ser, ser_toeplitz]; simp) l

theorem on₁_subst (Γ : Chart T U y) {g : 𝔖} {M : Row (Const F)} {φ : ℕ → 𝒪 F'} (h : M ⫫ g • U.sites) (k : φ ⫫ g • U.sites) (ψ) :
    on₁ (Row.map c.toRingHom M) (fun m => U.onCopy g (φ m) ψ) = fun m => U.onCopy g (Row.map c.toRingHom M φ m) ψ := funext₂ fun m n => by
  obtain ⟨N, e⟩ := ((Row.map c.toRingHom M).eventually_sum m).exists
  simp only [on₁_apply, e, Row.entry_map, NHom.coe_toRingHom]
  rw [U.onCopy_sum _ (fun _ => c.apart (Row.entry_apart h)) k.apply, Finset.sum_apply]
  refine Finset.sum_congr rfl fun l _ => ?_
  rw [Space.onCopy.eq_1 U g (c _), ← map_smul, Pi.smul_apply, Γ.const (inv_smul_apart (Row.entry_apart h))]; simp

theorem act_copy {a : 𝒪 F} (h : a ⫫ T.perm j • T.frames 0) : Commute (C (Γ.copy j).e) ((T.perm j • T.actOver c) a) ∧
    ∀ l φ, ser ((Γ.copy j).β l (U.onCopy (T.perm j) (y a) φ)) = (T.perm j • T.actOver c) a * ser ((Γ.copy j).β l φ) := by
  have := Γ.e_apart_act (inv_smul_apart h)
  rw [copy, ← Split.smul_map, Act.smul_apply]
  refine ⟨?_, fun l φ => ?_⟩
  · rw [Split.smul_e, ← Series.copy_C₁, Split.map_e, NHom.coe_toRingHom, T.actOver_apply]; exact ((c.series.apart (Series.C_apart₁ (c.apart this)).symm).symm.smul _).comm
  · rw [Split.smul_β, Space.onCopy, Row.smul_apply_smul, Row.smul_apply, ← Row.smul_ser, ← Row.smul_ser, ← map_smul y.hom,
      Γ.act (inv_smul_apart h), smul_mul']

variable [VComplete F]

theorem corr_copy_subst_ker (h : i ≠ j) (k : T.IsKernel K) :
    IsProductSubmodule (Γ.copy i) (Γ.copy j) (U.subst (T.perm i) (T.perm j) (Γ.ker K)) (vecs₂ i j (T.ideal K i (.var j : Arg 2 c))) := by
  obtain ⟨f, l, rfl⟩ := exists_generator k
  have p := perm_apart h Γ.lies Γ.sites
  have q := y.hom.series.apart (perm_apart h l Γ.sites)
  have r := perm_apart h l (T.frames 0).lies
  rw [SeriesSpace.IsKernel.ideal_eq rfl l, subst_eq h (.var j) (T.perm j • T.actOver c : Act _ _) fun _ => rfl]
  refine ⟨Γ.copies_apart h, ?_, fun a b Φ m => ?_⟩
  · rintro a b _ ⟨φ, m, ψ, s, rfl⟩
    rw [smul_ker] at m
    obtain ⟨w, e, t⟩ := exists_cofactor (mem_img.1 ((Split.mem_pull _).1 m a)) q
      ((Row.apply_apart (Split.β_apart (i := a) (Γ.copy_apart p)) s).of (by simp +contextual))
    refine subset_hull ((mem_vecs₂_img h).2 ⟨fun m => (Γ.copy j).β b (U.onCopy (T.perm j) (coeff m w) ψ), funext fun m => ser.injective ?_⟩)
    rw [show on₁ ((Γ.copy i).β a) _ = fun m => U.onCopy _ ((Γ.copy i).β a φ m) ψ from Γ.on₁_subst (Split.β_apart p) s ψ, on₂_apply,
      ← coeff_ser (φ := (Γ.copy i).β a φ), e, PowerSeries.coeff_mul, U.onCopy_sum _ (fun _ => Series.coeff_apart₁ q) fun _ => Series.coeff_apart₁ t]
    simp only [convolve_apply, map_sum, ser_toeplitz, ser.apply_symm_apply, NHom.coeff_series₁, (Γ.act_copy (Series.coeff_apart₁ r)).2]
  · obtain ⟨Ψ, rfl⟩ := (mem_vecs₂_img h).1 m
    refine (((steady_on₁ _).mul (steady_on₂ _)).mul (steady_convolve _)).range_mem (fun m n => ?_) Ψ
    have s : toeplitzHom (y.hom.series (T.perm i • f)) (unit m) ⫫ T.perm j • U.sites :=
      q.of fun g e => by rw [← Row.smul_apply_smul, Row.smul_toeplitz, e, Row.smul_unit]
    refine ⟨_, Γ.α_mem k a (unit m), (Γ.copy j).α b (unit n), Row.apply_apart (Split.α_apart (Γ.copy_apart p)) s,
      Eq.trans (congrArg (on₁ _) (funext fun l => ?_)) (Γ.on₁_subst (Split.α_apart p) s _)⟩
    have := Γ.act_copy (j := j) (a := coeff l (T.perm i • f * .X ^ m)) (by apart)
    rw [show toeplitzHom (y.hom.series (T.perm i • f)) (unit m) l = y (coeff l (T.perm i • f * .X ^ m)) by rw [← NHom.coeff_series₁]; simp [toeplitzHom_apply],
      Split.apply_α _ this.1 this.2]
    refine congrArg ((Γ.copy j).α b) ?_
    rw [convolve_apply, PowerSeries.coeff_mul, map_sum, map_sum, Row.sum_apply]
    refine Finset.sum_congr rfl fun p _ => ?_
    by_cases e : p.2 = m <;> simp [e, PowerSeries.coeff_X_pow]

theorem β_mem (h : i ≠ j) (k : T.IsKernel K) {φ} (m : φ ∈ T.perm i • (Γ.ker K : Set (ℕ → 𝒪 F'))) (ψ : ℕ → 𝒪 F') (a b) :
    ser₂ i j (on₂ ((Γ.copy j).β b) (on₁ ((Γ.copy i).β a) fun m n => φ m * ψ n)) ∈ T.ideal K i (.pt y) := by
  obtain ⟨f, l, rfl⟩ := exists_generator k
  rw [smul_ker] at m
  obtain ⟨q, e⟩ := mem_img.1 ((Split.mem_pull _).1 m a)
  have p := y.hom.series.apart (Split.β_apart (i := b) (Γ.copy_apart (perm_apart h.symm Γ.lies l))).symm
  rw [on₁_mul, show (Γ.copy i).β a φ = toeplitzHom (y.hom.series (T.perm i • f)) (ser.symm q) from ser.injective (by simpa using e), ← on₁_mul,
    ← on₁_on₂ (p.of fun g e => by rw [Row.smul_toeplitz, e]), ← subst_pt_mul h, SeriesSpace.IsKernel.ideal_eq rfl l]
  exact mul_mem_img _ _

theorem corr_copy_tensor_ker [VComplete F'] (d : y.depth ≠ 0) (h : i ≠ j) (k : T.IsKernel K) (k' : T.IsKernel K') : IsProductSubmodule (Γ.copy i) (Γ.copy j)
    (U.tensor (T.perm i) (T.perm j) (Γ.ker K) (Γ.ker K')) (vecs₂ i j (T.ideal K i (.pt y) ⊓ T.ideal K' j (.pt y))) := by
  refine ⟨Γ.copies_apart h, ?_, fun a b Φ m => ?_⟩
  · rintro a b _ ⟨φ, m, ψ, n, p, rfl⟩
    refine subset_hull ⟨Γ.β_mem h k m ψ a b, ?_⟩
    replace p : φ ⫫ ψ := by apart!
    rw [← on₁_on₂ (Split.β_apart (Split.β_apart (Γ.copies_apart h.symm)).symm), funext₂ fun m n => ((p.symm.apply n).symm.apply m).comm.eq]
    exact Γ.β_mem h.symm k' n φ b a
  obtain ⟨f, l, rfl⟩ := exists_generator k
  obtain ⟨f', l', rfl⟩ := exists_generator k'
  rw [k.ideal_inf_ideal k' rfl rfl (lies_pair l l') h (y := .pt y) (w := .pt y) d d (by simp)] at m
  obtain ⟨Q, e⟩ := mem_img.1 (mem_vecs₂.1 m)
  obtain ⟨Ψ, rfl⟩ := (ser₂_bijective h).2 Q
  rw [mul_assoc, show T.subst j (.pt y) f' * ser₂ i j Ψ = ser₂ i j (on₂ (toeplitzHom (y.hom.series (T.perm j • f'))) Ψ) from subst_pt_mul h.symm f' (flip Ψ),
    subst_pt_mul h] at e
  rw [(ser₂_bijective h).1 e]
  have s {i f} (l : Lies (range (T.frames 0)) f) a m : ∃ x : (ℕ → 𝒪 F') × Frame, Lies (range (T.frames 0)) x ∧
      ((Γ.copy i).α a (toeplitzHom (y.hom.series (T.perm i • f)) (unit m)), T.perm i • U.sites) = T.perm i • x := by
    have (g : 𝔖) : ((g • Γ.S).map c.toRingHom).α a (toeplitzHom (y.hom.series (g • f)) (unit m)) =
        g • (Γ.S.map c.toRingHom).α a (toeplitzHom (y.hom.series f) (unit m)) := by simp [← Row.smul_apply_smul]
    exact ⟨(_, _), lies_pair ((lies_pair Γ.lies l).of fun g e => by rw [← this, show g • Γ.S = _ from congr($e.1), show g • f = _ from congr($e.2)]) Γ.sites,
      Prod.ext (this _) rfl⟩
  refine ((((steady_on₁ _).mul (steady_on₂ _)).mul (steady_on₁ _)).mul (steady_on₂ _)).range_mem (fun m n => ?_) Ψ
  obtain ⟨_, p, e⟩ := s (i := i) l a m
  obtain ⟨_, p', e'⟩ := s (i := j) l' b n
  refine ⟨_, Γ.α_mem k a (unit m), _, Γ.α_mem k' b (unit n), e ▸ e' ▸ perm_apart h p p', ?_⟩
  have p := y.hom.series.apart (Split.α_apart (i := b) (Γ.copy_apart (perm_apart h.symm Γ.lies l))).symm
  simp only [Module.End.mul_apply]
  rw [← on₁_on₂ (p.of fun g e => by rw [Row.smul_toeplitz, e]), ← on₁_mul, ← on₁_mul]
  congr 2; funext m' n'
  by_cases e : m' = m <;> simp [on₂_apply, unit_apply, e]

end Chart
end QuaternionForms.DiscComparison
