import Gln.GaussianModel.Ramanujan.GramIntersectionMatrix.SmoothComponents
import Gln.GaussianModel.Ramanujan.GramIntersectionMatrix.Hecke
import Gln.GaussianModel.Ramanujan.GramIntersectionMatrix.Cocycle.Main
import Gln.GaussianModel.Ramanujan.GramIntersectionMatrix.Excess.Main
import Gln.GaussianModel.Ramanujan.Variety.GradedModule.ClosedSubscheme

noncomputable section
namespace RamanujanBound
open Finset Sum Gram

namespace Variety
variable {k Φ : Type} [Field k] {X : Variety k} {R : Subalgebra k (Φ → k)} {J J' : Ideal X.A} [X.Homog J] {x : X.Point}

theorem Mod.exists_lift_cut {M : X.Mod} {g e} (h : e ∈ ((X.cutMap J).pull M).deg g) : ∃ m ∈ M.deg g, (X.cutMap J).toPull M m = e := by
  refine (X.cutMap J).pull_induction (C := fun e => ∃ m ∈ M.deg g, (X.cutMap J).toPull M m = e) h ?_ ?_
  · rintro _ _ _ ⟨a, ha, rfl⟩ m hm e
    exact ⟨a • m, M.smul_mem' ha hm e, LinearMap.map_smulₛₗ ..⟩
  · rintro _ _ ⟨m, hm, rfl⟩ ⟨n, hn, rfl⟩
    exact ⟨m + n, add_mem hm hn, map_add ..⟩

theorem Point.mem_locally_inf [X.Projective] [X.Homog J'] (h : Algebra.IsSmoothAt k x.ideal) (s : (X.cut (J ⊔ J')).SmoothAlong ⊥)
    (l : J ⊔ J' ≤ x.ideal) {f} (a : f ∈ x.locally (J ⊔ x.ideal ^ 2)) (b : f ∈ x.locally (J' ⊔ x.ideal ^ 2)) :
    f ∈ x.locally (J ⊓ J' ⊔ x.ideal ^ 2) := by
  simp only [mem_locally, Submodule.mem_sup] at a b ⊢
  obtain ⟨⟨a, na, i, hi, p, hp, e⟩, b, nb, j, hj, q, hq, e'⟩ := a, b
  obtain ⟨c, nc, m⟩ := mem_locally.1 <| mem_locally_mul h s l (a := b * i - a * j)
    (Submodule.sub_mem_sup (J.mul_mem_left _ hi) (J'.mul_mem_left _ hj))
    (by convert sub_mem (Ideal.mul_mem_left _ a hq) (Ideal.mul_mem_left _ b hp) using 1; linear_combination b * e - a * e')
  obtain ⟨u, hu, v, hv, d⟩ := Submodule.mem_sup.1 ((Ideal.mul_sup ..).le m)
  refine ⟨c * b * a, x.isPrime.mul_notMem (x.isPrime.mul_notMem nc nb) na, c * b * i - u,
    ⟨sub_mem (J.mul_mem_left _ hi) (Ideal.mul_le_inf hu).2, ?_⟩, u + c * b * p,
    add_mem (sq x.ideal ▸ Ideal.mul_mono_right (le_sup_left.trans l) hu) (Ideal.mul_mem_left _ _ hp), by linear_combination c * b * e⟩
  rw [show c * b * i - u = c * a * j + v by linear_combination -d]
  exact add_mem (J'.mul_mem_left _ hj) (Ideal.mul_le_inf hv).2

namespace Placing
variable (U : X.Placing R) (l : ∀ w, J ≤ (U.pt w).ideal)

include l in
theorem exists_cut : ∃ V : (X.cut J).Placing R, (∀ w a, V.val w (Ideal.Quotient.mk J a) = U.val w a) ∧
    (∀ w, (X.cutMap J).pt (V.pt w) = U.pt w) ∧ V.scale = U.scale := by
  choose y e using fun w => Map.Onto.exists_pt (X.cutMap J) (Ideal.mk_ker.trans_le (l w))
  refine ⟨⟨fun w => Ideal.Quotient.liftₐ J (U.val w) fun _ m => U.val_eq_zero (l w m), y, U.scale, Ideal.Quotient.mk_surjective.forall.2 U.regular,
    ?_, ?_⟩, fun _ _ => rfl, e, rfl⟩
  · rintro w ⟨g, _, a, m, rfl⟩
    exact (Map.Onto.mem_pt (X.cutMap J)).symm.trans (e w ▸ U.mem_pt' m)
  · rintro w w' ⟨g, _, a, m, rfl⟩ h
    exact U.val_scale ⟨g, a, m⟩ (by rw [← e, h, e])

variable {U}
theorem IsAtlas.cut (h : U.IsAtlas) {V : (X.cut J).Placing R} (e : ∀ w a, V.val w (Ideal.Quotient.mk J a) = U.val w a)
    (p : ∀ w, (X.cutMap J).pt (V.pt w) = U.pt w) : V.IsAtlas := fun w => by
  obtain ⟨s, σ, sec, ns, fix⟩ := h w
  refine ⟨(X.cutMap J).form s, σ, ⟨fun n => Map.Onto.pt_injective (X.cutMap J) (by rw [p, p, sec.pt (by simpa [e] using n)]), fun m => ?_⟩,
    by simpa [e], fix⟩
  obtain ⟨n, f, m, eq⟩ := sec.regular m
  exact ⟨n, _, (X.cutMap J).map_mem m, by simpa [e]⟩

theorem exists_coord {V : (X.cut J).Placing R} (e : ∀ w a, V.val w (Ideal.Quotient.mk J a) = U.val w a) (M : X.Mod) (w) (c : M →ₗ[k] k)
    (h : ∀ (a : X.A) m, c (a • m) = U.val w a * c m) : ∃ c' : (X.cutMap J).pull M →ₗ[k] k,
    (∀ m, c' ((X.cutMap J).toPull M m) = c m) ∧ ∀ (a : (X.cut J).A) m, c' (a • m) = V.val w a * c' m := by
  let := (V.val w).toRingHom.toAlgebra
  have : IsScalarTower k (X.cut J).A k := .of_algHom (V.val w)
  let u : M →ₛₗ[(X.cutMap J).ring] k := ⟨c.toAddHom, fun a m => (h a m).trans (congrArg (· * _) (e w a).symm)⟩
  exact ⟨((X.cutMap J).descLin u).restrictScalars k, (X.cutMap J).descLin_toPull u, ((X.cutMap J).descLin u).map_smul⟩
end Placing
end Variety

theorem Tube.Setup.Carrier.tangent_eq_zero {𝔖 : Setup} {Γ I} (C : 𝔖.Carrier Γ) (P : 𝔖.Part I) {A : Lat 𝔖.F.O 𝔖.F.K (𝔖.m + 1)}
    (h : (A.scale 1).Window A) (e : P.g • Lat.std .. = A) {f : C.X.Form} (m : f.val ∈ C.ideal A) (w : 𝔖.Frames I 𝔖.k) :
    C.val P w f.val = 0 ∧ (∀ i ∉ I, C.left P w i f.val = 0) ∧ ∀ i ∈ I, C.right P w i f.val = 0 := by
  have le := C.generic_le_pt h (e ▸ P.range_pair.1 ⟨w, rfl⟩)
  have := Variety.Placing.Spans.eq_zero (U := C.placing P) (w := w)
    (D := LinearMap.funLeft _ _ (fun j : Fin 𝔖.m => (decide (j.succ ∉ I), j.succ)) ∘ₗ C.derivs P w)
    (fun f z d => C.mem_locally P (C.mem_ideal h e) z (Fin.cases (by simp) (congrFun d))) (fun a b => by simp [C.leibniz_derivs P a b]) le
    (by have := C.dim_generic h; simp at this ⊢; omega) m
  refine ⟨(C.mem_pt_pair P f).1 (le m), ?_, ?_⟩ <;> exact Fin.cases (by simp) fun j n => by simpa [derivs, n] using congrFun this j

namespace Tube.Setup.Cross
open Variety
variable {𝔖 : Setup} {Γ : Subgroup (Matrix.SpecialLinearGroup (Fin (𝔖.m + 1)) 𝔖.F.K)} (C : 𝔖.Carrier Γ) {A B : Lat 𝔖.F.O 𝔖.F.K (𝔖.m + 1)}
  (c : 𝔖.Cross A B) (h : ((A ⊔ B).scale 1).Window (A ⊓ B)) {w w' : Frame 𝔖.k 𝔖.F.p 𝔖.r' c.I₀}

def normal (w : Frame 𝔖.k 𝔖.F.p 𝔖.r' c.I₀) (i : Fin (c.d + 1)) : C.X.A →ₗ[𝔖.k] 𝔖.k :=
  .proj (decide (i ∈ c.I₀), c.e (inl i)) ∘ₗ C.derivs c.P (c.fits.frame w)

theorem normal_mul (i a b) : c.normal C w i (a * b) = (c.placing C).val w a * c.normal C w i b + (c.placing C).val w b * c.normal C w i a :=
  congrFun (C.leibniz_derivs c.P a b) _

theorem normal_mem (i f) : (c.normal C · i f) ∈ Frame.funs 𝔖.k 𝔖.F.p 𝔖.r' c.I₀ := by
  have e w : c.fits.frame w = (c.fits.frame (universal (k := 𝔖.k))).map (value w).toRingHom := by rw [c.fits.frame_map, ← frameOf, frameOf_value]
  by_cases m : i ∈ c.I₀ <;> simp only [normal, Carrier.derivs, LinearMap.proj_pi, m, decide_true, decide_false, cond, e, C.left_map, C.right_map] <;>
    exact SetLike.coe_mem _

include h
theorem le_pt (w) : C.ideal A ⊔ C.ideal B ≤ ((c.placing C).pt w).ideal :=
  (C.mem_zeros_sup h).2 ((C.generic_le_iff h).2 ((c.range_pt C _).1 ⟨w, rfl⟩).1)

theorem normal_onto (w) (v : Fin (c.d + 1) → 𝔖.k) : ∃ f ∈ C.ideal A ⊓ C.ideal B, ∀ i ≠ 0, c.normal C w i f = v i := by
  obtain ⟨f, z, e⟩ := C.exists_derivs c.P (c.fits.frame w)
    (v := fun i => (c.e.symm i.2).elim (fun j => if j ≠ 0 ∧ i.1 = (j ∈ c.I₀) then v j else 0) 0) (by simp [← c.fits.zero])
  obtain ⟨s, ns, m⟩ := Point.exists_form_locally <| Point.mem_locally_inf (C.isCarrier.smooth _ (C.unif.pt_mem _)) (C.smooth_sup h) (c.le_pt C h w)
    (C.mem_locally c.P (C.mem_ideal h.left c.left) z (by simp [e, c.e.surjective.forall, c.fits.mem]))
    (c.mem_right C h z (by simp [e, c.e.surjective.forall, c.fits'.mem]))
  obtain ⟨g, m, q, two, sum⟩ := Submodule.mem_sup.1 m
  refine ⟨(C.val c.P (c.fits.frame w) s.val)⁻¹ • g, Submodule.smul_of_tower_mem _ _ m, fun i n => ?_⟩
  have : c.normal C w i q = 0 := by
    rw [sq] at two
    refine Submodule.mul_induction_on two (fun a ha b hb => ?_) fun a b e f => by rw [map_add, e, f, add_zero]
    rw [normal_mul, (c.placing C).val_eq_zero ha, (c.placing C).val_eq_zero hb]; simp
  rw [C.mem_pt_pair] at ns
  rw [eq_sub_of_add_eq sum, map_smul, map_sub, this, normal_mul]
  simp [normal, z, e, n, ns]

theorem normal_same (s : w.Same w') {f : C.X.Form} (m : f.val ∈ C.ideal A) (j) :
    (j ∈ c.I₀ → c.normal C w' j f.val = (c.placing C).scale w w' f.deg *
      ((∑ i ∈ c.I₀, c.normal C w i f.val * (w.A⁻¹ * w'.A).1 i j) / (w.A⁻¹ * w'.A).1 0 0)) ∧
    (j ∉ insert 0 c.I₀ → c.normal C w' j f.val = (c.placing C).scale w w' f.deg *
      ((w.B⁻¹ * w'.B).1 0 0 * ∑ i ∈ (insert 0 c.I₀)ᶜ, (w'.B⁻¹ * w.B).1 j i * c.normal C w i f.val)) := by
  obtain ⟨z, l, r⟩ := C.tangent_eq_zero c.P h.left c.left m (c.fits.frame w)
  have big := c.fits.same_frame.2 s
  have A' (u u' : Frame 𝔖.k 𝔖.F.p 𝔖.r' c.I₀) : ((c.fits.frame u).A⁻¹ * (c.fits.frame u').A).1 = pad c.e (u.A⁻¹ * u'.A).1 := c.fits.rel_frame true
  have B' (u u' : Frame 𝔖.k 𝔖.F.p 𝔖.r' c.I₀) : ((c.fits.frame u).B⁻¹ * (c.fits.frame u').B).1 = pad c.e (u.B⁻¹ * u'.B).1 := c.fits.rel_frame false
  have corner (M : Matrix _ _ 𝔖.k) : pad c.e M 0 0 = M 0 0 := by simp [← c.fits.zero]
  have eq u i : c.normal C u i f.val = if i ∈ c.I₀ then C.left c.P (c.fits.frame u) (c.e (inl i)) f.val else
      C.right c.P (c.fits.frame u) (c.e (inl i)) f.val := by split_ifs <;> simp [normal, Carrier.derivs, *]
  simp only [eq, placing_scale, C.rescale_apply c.P big, C.left_same c.P f big z l, C.right_same c.P f big z r, A', B', corner,
    ← c.e.sum_comp, Fintype.sum_sum_type, pad_apply, c.fits.mem, c.fits.mem', Matrix.fromBlocks_apply₁₁, Matrix.fromBlocks_apply₁₂,
    Matrix.fromBlocks_apply₂₁, Matrix.zero_apply, mul_zero, zero_mul, sum_const_zero, add_zero]
  constructor <;> intro hj
  · simp only [hj, ite_true]
    rw [← Fintype.sum_ite_mem c.I₀]
    congr! 3 with i
    by_cases m : i ∈ c.I₀ <;> simp [m, l, c.fits.mem]
  · simp only [hj, mt mem_insert_of_mem hj, ite_false]
    rw [← Fintype.sum_ite_mem (_ᶜ)]
    congr! 3 with i
    obtain rfl | n := eq_or_ne i 0
    · simp [c.fits.zero]
    by_cases m : i ∈ c.I₀ <;> simp [m, n, r, c.fits.mem]

include c in
theorem euler_tor : ((altSum (·.euler 0) ((C.X.cutMap (C.ideal B)).tor (C.X.O.quot (C.ideal A))) : ℤ) : ℚ) = Gram.meet 𝔖.F.p A B := by
  let V := C.X.cut (C.ideal B)
  let f := C.X.cutMap (C.ideal B)
  let J := (C.ideal A).map f.ring
  let g := V.cutMap J
  have ker : RingHom.ker (f.comp g).ring = C.ideal A ⊔ C.ideal B := (DoubleQuot.ker_quotQuotMk ..).trans (sup_comm ..)
  have below := ker.trans_le ((C.mem_zeros_sup h).2 le_rfl)
  have smooth := C.smooth_meet h (f.comp g) ker.ge below
  have above y : C.generic _ _ ≤ (f.comp g).pt y := (C.mem_zeros_sup h).1 (ker.ge.trans (Map.Onto.ker_le _ y))
  obtain ⟨η, hη⟩ := Map.Onto.exists_pt (f.comp g) below
  have bot y : η ≤ y := (Map.Onto.pt_le_pt (f.comp g)).1 (hη ▸ above y)
  have d : η.dim = c.d := by rw [← Map.Onto.dim_pt (f.comp g), hη, c.dim_eq C h]
  have : IrreducibleSpace (V.cut J).Point := (irreducibleSpace_def _).2 <| by
    convert (isIrreducible_singleton (x := η)).closure
    ext; simp [Point.closure_singleton, bot]
  have := smooth.regular.integral
  have dim {D} (w : (D.scale 1).Window D) : (C.generic (D.scale 1) D).dim = 𝔖.m := by have := C.dim_generic w; simp at this; omega
  have hX := (C.isCarrier.smooth.mono fun _ m => C.unif.image_subset ((C.generic_le_iff h.left).1 m)).isLocalCompleteIntersectionOf_codim (C.smooth_generic h.left)
  have hV := ((C.smooth_generic h.symm.left).mono (J := J) fun _ _ => by simp).isLocalCompleteIntersectionOf_of_zeros smooth (x := g.pt η) fun y =>
    ⟨fun m => by obtain ⟨y, rfl⟩ := Map.Onto.exists_pt g (Ideal.mk_ker.trans_le m); exact g.pt_mono (bot y),
      fun l => Ideal.mk_ker.ge.trans ((Map.Onto.ker_le g η).trans l)⟩
  obtain ⟨U₁, v₁, p₁, s₁⟩ := (c.placing C).exists_cut fun w => le_sup_right.trans (c.le_pt C h w)
  obtain ⟨U, v₂, p₂, s₂⟩ := U₁.exists_cut (J := J) fun w => f.le_pt.1 (p₁ w ▸ le_sup_left.trans (c.le_pt C h w))
  have pt w : (f.comp g).pt (U.pt w) = (c.placing C).pt w := by rw [Map.pt_comp, p₂, p₁]
  choose c₁ e₁ l₁ using fun w i => Placing.exists_coord v₁ (C.X.O.sub (C.ideal A)) w
    (c.normal C w i ∘ₗ (C.ideal A).subtype.restrictScalars 𝔖.k) fun a m =>
      (c.normal_mul C i a m).trans (by rw [(c.placing C).val_eq_zero (c.le_pt C h w (Ideal.mem_sup_left m.2))]; simp)
  choose c₂ e₂ l₂ using fun w i => Placing.exists_coord v₂ _ w _ (l₁ w i)
  have lift {n} {e : f.excess (C.ideal A) g} (m : e ∈ (f.excess (C.ideal A) g).deg n) :
      ∃ a ∈ C.X.deg n, a ∈ C.ideal A ∧ ∀ w i, c₂ w i e.1 = c.normal C w i a := by
    obtain ⟨b, m, eq⟩ := Mod.exists_lift_cut (e := e.1) m
    obtain ⟨a, ha, rfl⟩ := Mod.exists_lift_cut m
    exact ⟨a, ha, a.2, fun w i => eq ▸ (e₂ ..).trans (e₁ ..)⟩
  let E : Excess U (f.excess (C.ideal A) g) :=
    { coord w i := c₂ w i ∘ₗ (Submodule.subtype _).restrictScalars 𝔖.k
      bundle := by
        convert f.bundle_excess hX hV g fun a m => ker.ge (Ideal.mem_sup_left m)
        have := Fintype.card_congr c.e
        rw [Map.Onto.dim_pt, d, dim_cut_point, dim h.left, dim h.symm.left, C.dim_eq]
        simp at this; omega
      smul w i a e := l₂ w i a e.1
      regular i e := by
        obtain ⟨a, eq⟩ := ((g.toPull_surjective Ideal.Quotient.mk_surjective _).comp (f.toPull_surjective Ideal.Quotient.mk_surjective _)) e.1
        convert c.normal_mem C i a using 2
        exact (congrArg _ eq.symm).trans ((e₂ ..).trans (e₁ ..))
      onto w v := by
        obtain ⟨a, m, eq⟩ := c.normal_onto C h w v
        have : f.toIdeal (C.ideal A) (f.toPull _ ⟨a, m.1⟩) = 0 := Subtype.ext ((f.toIdeal_toPull ..).trans (Ideal.Quotient.eq_zero_iff_mem.2 m.2))
        exact ⟨⟨g.toPull _ (f.toPull _ ⟨a, m.1⟩), (g.pullLin_toPull ..).trans (by rw [this, map_zero])⟩,
          fun i n => (e₂ ..).trans ((e₁ ..).trans (eq i n))⟩
      left s m hj := by
        obtain ⟨a, ha, m, eq⟩ := lift m
        simpa only [← eq, s₂, s₁] using! (c.normal_same C h s (f := ⟨_, a, ha⟩) m _).1 hj
      right s m hj := by
        obtain ⟨a, ha, m, eq⟩ := lift m
        simpa only [← eq, s₂, s₁] using! (c.normal_same C h s (f := ⟨_, a, ha⟩) m _).2 hj }
  have low := c.low
  have high := c.high
  have := h.high
  have := Lat.level_sup_add_inf A B
  rw [f.euler_tor hX hV, E.euler_eq 𝔖.F 𝔖.p_mul_r' dvd_rfl p_dvd_r' c.zero rfl (b := c.d - #c.I₀) (by omega) smooth
    (by rw [← d, (bot _).antisymm (generic_le η), dim_generic]) ((((c.embeds C).isAtlas isPower_p isPower_r').cut v₁ p₁).cut v₂ p₂)
    (fun y top => ((c.range_pt C _).2 ⟨(C.generic_le_iff h).1 (above y), (Map.Onto.isMax_pt _).2 top⟩).imp fun w e =>
      Map.Onto.pt_injective _ ((pt w).trans e))
    fun w w' => by rw [← (Map.Onto.pt_injective (f.comp g)).eq_iff, pt, pt, (c.embeds C).pt_eq]]
  simp only [Gram.meet, show Meets A B from ⟨h.le, h.low, h.high⟩, ite_true]
  simp only [Lat.level_scale] at low ⊢
  congr 2 <;> omega
end Tube.Setup.Cross
end RamanujanBound
