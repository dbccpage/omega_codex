import Gln.GaussianModel.QuaternionForms.Disc.PowerSeries.SeveralVariables.Continuity
import Gln.GaussianModel.QuaternionForms.Disc.PowerSeries.SeveralVariables.Tower

noncomputable section
namespace QuaternionForms
open GaussianFoundations.Laurent Set Function Filter Topology Series DiscSeries MulOpposite
open PowerSeries (X C coeff)
open scoped PowerSeries ENNReal Matrix

variable {F R κ : Type} [VField F] [NRing R] [Fintype κ] {c : Const F →ᵣ R} (T : SeriesSpace F) {K J : RIdeal (𝒪 F)⟦X⟧} {n : ℕ} {i j : Fin n} {s s' : ℝ}

theorem DiscSeries.orderIn_eq {g} (h : img g = T.order s) : T.orderIn c j s = img (inVar j (c.series (T.perm j • g))) := by
  simp [SeriesSpace.orderIn, SeriesSpace.orderOver, ← h]

namespace SeriesSpace

theorem ideal_orderOver {y : Arg n c} (o : y ≠ .var i) : T.ideal (T.orderOver (𝒪.ofConst F) s) i y = T.orderIn c i s := by
  obtain ⟨g, _, l, e, -⟩ := T.exists_order_eq s
  rw [orderIn_eq T e, ← T.subst_const o (T.apart_others_of_lies l), orderOver, ← e, RIdeal.push_img, ideal_img T (NHom.lies _ l)]

theorem push_deep_le (d : i ≠ j) : RIdeal.push (T.subst i (.var j : Arg n c)) (deep s) ≤ T.orderIn c j s := (RIdeal.push_le _).2 fun f m => by
  obtain ⟨g, _, l, e, -⟩ := T.exists_order_eq s
  let _ : UniformSpace R := ⊤
  rw [orderIn_eq T e, mem_img_iff_expand (inVar_mem_without d), (isSubst_var T continuous_top d).expand_apply]
  simp only [PowerSeries.coeff_map, IsSubst.base_apply, subst_C, T.arg_var, mem_img]
  refine fun n => map_dvd _ (map_dvd _ (map_dvd (MulSemiringAction.toRingHom 𝔖 _ (T.perm j)) (mem_img.1 ?_)))
  simp only [e, order, Submodule.mem_iInf, mem_img]
  exact fun a _ w => map_dvd _ (𝒪.coe_divides.1 (w.divides (by simp only [𝒪.coe_smul, v_smul]; exact m _)))

theorem orderIn_le_push (h : s < s') : T.orderIn c j s' ≤ RIdeal.push (T.subst i (.var j : Arg n c)) (deep s) := by
  obtain ⟨g, _, -, e, -⟩ := T.exists_order_eq s'
  obtain ⟨a, l, d⟩ : ∃ a : 𝒪 F, s ≤ v (a : F) ∧ T.act a ∣ g := by
    obtain o | o := le_total s 0
    · exact ⟨1, by simpa, by simp⟩
    obtain ⟨a, w⟩ := Levels.exists_near (E := F) o h
    obtain ⟨π, k⟩ := exists_apart_copy a T.frame
    exact ⟨π • a, (w.smul π).le, img_le_img.1 (e.trans_le (T.order_le_img k ((w.smul π).mono o le_rfl)))⟩
  rw [orderIn_eq T e, img_le]
  refine RIdeal.mem_of_dvd (RIdeal.mem_push _ (a := C (T.perm i • T.perm j • a)) (C_mem_deep (by simpa))) ?_
  rw [subst_C, T.arg_var, perm_perm, perm_perm]
  exact map_dvd _ (map_dvd _ (map_dvd (MulSemiringAction.toRingHom 𝔖 _ (T.perm j)) d))

end SeriesSpace

namespace DiscSeries

theorem gauge_push {G : Gauge Rᵐᵒᵖ} {φ : 𝒪 F →+* R} (h : ∀ s (a : 𝒪 F), Within 0 s (a : F) → G ⊤ (img (φ a)) = len (a : F))
    {Y : Submodule (𝒪 F)ᵐᵒᵖ (κ → 𝒪 F)} (l : mulϖ s ⊤ ≤ Y) : G ⊤ (Mx.push φ Y) = Len ⊤ Y := by
  classical
  obtain ⟨c, w⟩ := Levels.exists_near (E := F) (le_max_right s 0) (lt_add_one _)
  obtain ⟨d, u⟩ := Levels.exists_near (E := F) (s := max s 0 + 1) (by positivity) (lt_add_one _)
  obtain ⟨V, g, p, q⟩ := Levels.exists_fg_between w (Module.Finite.fg_top (M := κ → 𝒪 F))
  have fin (Z) : Len ⊤ (Z ⊔ V) ≠ ∞ := Len_ne_top Module.Finite.fg_top (p.trans le_sup_right)
  have k {Z : Submodule _ _} (f : Z.FG) : G ⊤ (Mx.push φ (Z ⊔ V)) = Len ⊤ (Z ⊔ V) := by
    obtain ⟨S, a, i, e⟩ := Mx.exists_spread₁ (f.sup g)
    rw [e, Mx.push_spread, Mx.gauge_top_spread i, Mx.gauge_top_spread (by rw [← Matrix.map_mul, i]; simp), RIdeal.push_img]
    obtain _ | ⟨⟨m⟩⟩ := isEmpty_or_nonempty κ
    · simp
    have := (Mx.mem_spread i).1 (e.le (Submodule.mem_sup_right (p (smul_mem_mulϖ (x := S *ᵥ 1) u.le trivial)))) m
    rw [← Mx.lin_apply, map_smul] at this
    have o := (𝒪.coe_divides.2 (mem_img.1 (show d ∈ img a by simpa [i] using this))).rks_le (max s 0 + 1 + 1)
    rw [h _ a (within_iff_rks.2 ⟨a.v_nonneg, (rks_le_one ..).antisymm (u.rks_eq_one le_rfl ▸ o)⟩)]; simp
  obtain ⟨Z, m, f, e⟩ := Bezout.exists_directed Y
  have o : Monotone (Z · ⊔ V) := m.sup monotone_const
  obtain ⟨_, c⟩ := Mx.push_gc (ι := κ) φ
  rw [← sup_eq_left.2 (q.trans (Levels.mulϖ_max.trans_le l)), e, iSup_sup, c.l_iSup, Len.iSup_right o.directed_le (fin (Z ∅)),
    G.iSup_right (Y := fun t => Mx.push φ (Z t ⊔ V)) (c.monotone_l.comp o).directed_le ((k (f ∅)).trans_ne (fin _))]
  simp only [k (f _)]

theorem along_along {A B Z : Type} [Ring A] [Ring B] [Ring Z] (G : Gauge Aᵐᵒᵖ) (φ : A →+* B) (ψ : B →+* Z) (I J : RIdeal Z) :
    (G.along φ).along ψ I J = G.along (ψ.comp φ) I J := rfl

theorem along_apply {A Z : Type} [Ring A] [Ring Z] (G : Gauge Aᵐᵒᵖ) {φ : A →+* Z} {ι : Type} (f : (ι → A) →ₛₗ[φ.op] Z) {Y : Submodule Aᵐᵒᵖ (ι → A)} {I J : RIdeal Z}
    (h : ∀ x ∈ Y, f x ∈ I) (k : ∀ z ∈ I, ∃ x ∈ Y, z - f x ∈ J) : G.along φ I J = G Y (J.comap f) :=
  G.comap_apply f (fun x m => Submodule.mem_sup_left (h x m)) k

theorem rk_copy (g : 𝔖) (f : (Const F)⟦X⟧) : SRk ⊤ (img (g • f)) = SRk ⊤ (img f) := by
  obtain ⟨θ, u, -, e⟩ := OpField.swaps g ∅ (coeff · f) countable_empty (by simp)
  rw [← img_mul_unit (a := g • f) (u.map C), show g • f * C θ = C θ * f from PowerSeries.ext (by simp [e]), top_unit_mul _ (u.map C)]

variable {p : κ → 𝒪 F} {b : κ → (𝒪 F)⟦X⟧}

theorem mulϖ_le_comap (l : deep s ≤ J) : mulϖ s ⊤ ≤ J.comap (combine C b) := Submodule.span_le.2 <| by
  rintro _ ⟨c, h, x, -, rfl⟩
  rw [SetLike.mem_coe, Submodule.mem_comap, map_smulₛₗ]; exact l (mul_mem_deep_left (C_mem_deep h) _)

theorem len_deep_le (B : IsBasisMod C K p b) : SLen (deep s) (K ⊔ deep s') ≤ Fintype.card κ * .ofReal (s' - s) := by
  let P (s : ℝ) : Submodule (𝒪 F)ᵐᵒᵖ (κ → 𝒪 F) := .pi univ fun _ => mulϖ s (⊤ : RIdeal (𝒪 F))
  have m (s : ℝ) (x : κ → 𝒪 F) (h : x ∈ P s) : combine C b x ∈ (deep s : RIdeal (𝒪 F)⟦X⟧) :=
    sum_mem fun m _ => mul_mem_deep_left (C_mem_deep (by simpa using h m)) _
  have o (f : (𝒪 F)⟦X⟧) (d : f ∈ deep s) : ∃ x ∈ P s, f - combine C b x ∈ K ⊔ deep s' :=
    ⟨B.rem f, by simpa [P] using le_v_rem B d, by rw [combine_apply]; exact Submodule.mem_sup_left (B.sub_rem f)⟩
  have e := along_apply (A := 𝒪 F) (Z := (𝒪 F)⟦X⟧) (φ := C) (ι := κ) Len (combine C b) (Y := P s) (I := deep s) (J := K ⊔ deep s') (m s) o
  have l : P s' ≤ (K ⊔ deep s').comap (combine C b) := fun x h => Submodule.mem_comap.2 (Submodule.mem_sup_right (m s' x h))
  rw [SLen, show (MvPowerSeries.C : 𝒪 F →+* (𝒪 F)⟦X⟧) = C from rfl, e]
  refine (Len.anti_right l).trans ?_
  have := Levels.Len_mulϖ_span (E := F) (1 : 𝒪 F) s s'
  rw [show (𝒪 F)ᵐᵒᵖ ∙ (1 : 𝒪 F) = ⊤ from img_one] at this
  rw [Gauge.pi, Finset.sum_const, nsmul_eq_mul]; exact mul_le_mul' le_rfl this

variable [VComplete F]

theorem rk_top_subst (h : Colattice K) (k : K ≤ J) (l : deep s ≤ J) {i j : Fin 2} (d : i ≠ j) :
    SRk ⊤ (RIdeal.push (T.subst i (.var j : Arg 2 (.id _))) J) = SLen ⊤ J ∧ SLen ⊤ J ≠ ∞ := by
  obtain ⟨n, p, b, B⟩ := id h
  obtain ⟨f, rfl, -⟩ := exists_generator B
  have t := isSubst_const T d
  obtain ⟨φ, e, r⟩ : ∃ φ : 𝒪 F →+* (Const F)⟦X⟧, (∀ a, T.subst i (.var j : Arg 2 (.id _)) (C a) = inVar j (φ a)) ∧
      ∀ s (a : 𝒪 F), Within 0 s (a : F) → SRk ⊤ (img (φ a)) = len (a : F) := by
    refine ⟨((MulSemiringAction.toRingHom 𝔖 _ (T.perm j)).comp T.act.toRingHom).comp (MulSemiringAction.toRingHom 𝔖 _ (T.perm j * T.perm i)),
      fun a => by simp [T.subst_C, T.arg_var, mul_smul], fun s a w => (rk_copy ..).trans ((rk_act T (a := (T.perm j * T.perm i) • a) (w.smul _)).trans (by simp))⟩
  generalize T.subst i (.var j : Arg 2 (.id _)) = Φ at *
  have o : SLen ⊤ J = _ := along_top Len (C := C) fun z => ⟨_, k (B.sub_rem z)⟩
  refine ⟨?_, o ▸ Len_ne_top Module.Finite.fg_top (mulϖ_le_comap l)⟩
  choose ρ q using fun z m => exists_inVar₂ d (t.rem_mem B m z)
  have ext {z x} (h : ∀ m, t.rem B m z = inVar j (x m)) : ρ z = x := funext fun m => by
    rw [← slice_inVar (j := j) (ρ z m), q, h, slice_inVar]
  have := along_top SRk (C := inVar j) (b := fun m => Φ (b m)) (J := RIdeal.push Φ J) fun z =>
    ⟨ρ z, img_le.2 (RIdeal.mem_push Φ (k (self_mem_img f))) (by simpa only [q] using t.sub_rem B z)⟩
  rw [along_along, show (inVar j).comp MvPowerSeries.C = MvPowerSeries.C (R := Const F) from RingHom.ext fun _ => inVar_C j] at this
  rw [this, o, ← gauge_push r (mulϖ_le_comap l)]; congr 1
  set Y := J.comap (combine C b)
  have sum {n} {y : Fin n → _} (h : ∀ l, y l ∈ Y) (x : Fin n → _) : (fun m => ∑ l, φ (y l m) * x l) ∈ Mx.push φ Y := by
    convert sum_mem (t := .univ) fun l _ => Submodule.smul_mem _ (op (x l)) (Mx.mem_push φ (h l)); simp
  refine le_antisymm (fun x m => ?_) (Mx.push_le.2 fun x m => by simpa [e] using RIdeal.mem_push Φ (Submodule.mem_comap.1 m))
  have a {z} (m : z ∈ RIdeal.push Φ J) (w) : ρ (z * w) ∈ Mx.push φ Y := by
    induction m using Submodule.span_induction generalizing w with
    | zero => rw [ext (x := 0) (by simp)]; exact zero_mem _
    | add y z _ _ h k => rw [ext (x := ρ (y * w) + ρ (z * w)) (by simp [q, add_mul])]; exact add_mem (h w) (k w)
    | smul a z _ h => simpa [mul_assoc] using h (a.unop * w)
    | mem z m =>
      obtain ⟨g, m, rfl⟩ := m
      obtain ⟨_, _, b', D⟩ := h.colon g
      obtain ⟨g', u, D, -⟩ := exists_generator D
      choose x v using fun l => exists_inVar₂ d (t.rem_mem D l w)
      convert sum (y := fun l => B.rem (g * b' l)) (fun l => (J.sub_mem_iff_right (RIdeal.mul_mem m (b' l))).1 (k (B.sub_rem _))) x using 1
      exact ext fun m => by simp [t.rem_colon B D (mem_img.1 (u.le (self_mem_img g'))), e, v]
  convert add_mem (a m 1) (sum (y := fun l => Pi.single l (1 - p l)) (fun l => by simp [Y, Pi.single_apply, apply_ite, mul_sub, B.mul]) x) using 1
  rw [ext (x := fun m => φ (p m) * x m) fun m => by rw [mul_one, combine_apply, t.rem_sum B fun _ => inVar_mem_without d, e, map_mul]]
  funext m; simp [Pi.single_apply, apply_ite φ, sub_mul]

end DiscSeries

theorem SeriesSpace.rk_subst [VComplete F] (h : Colattice K) {J} (k : K ≤ J) {i j : Fin 2} (d : i ≠ j) (I s) :
    SRk (RIdeal.push (T.subst i (.var j : Arg 2 (.id _))) I) (RIdeal.push (T.subst i (.var j : Arg 2 (.id _))) J ⊔ T.orderIn (.id _) j s) =
      SLen I (J ⊔ deep s) := by
  set Φ := T.subst i (.var j : Arg 2 (.id _))
  have e (I) : SRk (RIdeal.push Φ I) (RIdeal.push Φ (J ⊔ deep s)) = SLen I (J ⊔ deep s) := by
    obtain ⟨a, f⟩ := rk_top_subst T h (J := I ⊔ (J ⊔ deep s)) (s := s) (by order) (by order) d
    refine (ENNReal.add_right_inj f).1 ?_
    rw [← SLen.sup_self I, SLen.add_of_le le_top le_sup_right, ← a, ← SRk.sup_self (RIdeal.push Φ I), RIdeal.push_sup, SRk.add_of_le le_top le_sup_right]
    exact (rk_top_subst T h (by order) le_sup_right d).1
  obtain ⟨n, _, _, B⟩ := h
  have z : SRk (T.orderIn (.id _) j s) (RIdeal.push Φ (J ⊔ deep s)) ≤ 0 := by
    have t : Tendsto (fun r => Fintype.card (Fin n) * ENNReal.ofReal (s - r)) (𝓝[<] s) (𝓝 0) := tendsto_nhdsWithin_of_tendsto_nhds
      (((ENNReal.continuous_const_mul (by simp)).comp (ENNReal.continuous_ofReal.comp (continuous_sub_left s))).tendsto' _ _ (by simp))
    refine ge_of_tendsto t (eventually_nhdsWithin_of_forall fun r l => (SRk.mono_left (T.orderIn_le_push (i := i) l)).trans ?_)
    grw [e, ← len_deep_le B, k]
  rw [← e]
  refine le_antisymm (SRk.anti_right (by grw [RIdeal.push_sup, ← T.push_deep_le d])) ((SRk.triangle _ (RIdeal.push Φ J ⊔ T.orderIn (.id _) j s) _).trans ?_)
  grw [SRk.sup_le_add, z, SRk.eq_zero (RIdeal.push_mono Φ (le_sup_left : J ≤ J ⊔ deep s))]; simp

end QuaternionForms
