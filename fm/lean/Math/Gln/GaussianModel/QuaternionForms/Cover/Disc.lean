import Gln.GaussianModel.QuaternionForms.Cover.Kernels
import Gln.GaussianModel.QuaternionForms.Cover.Quotient
import Gln.GaussianModel.QuaternionForms.Cover.Group
import Gln.GaussianModel.QuaternionForms.Cover.Refinement.Theorems

noncomputable section
namespace QuaternionForms.Covering
open GaussianFoundations.Laurent Set Function Filter Topology
open PowerSeries (C)
open scoped PowerSeries

variable {F L N D D' κ : Type} [VField F] [VField L] [VField N] {φ : F →ᵥ L} [Fintype κ]
  [Group D] [TopologicalSpace D] [MeasurableSpace D] [Scaled D] [Group D'] [TopologicalSpace D'] [MeasurableSpace D'] [Scaled D']
  {S : Scaling F D} {S' : Scaling L D'} {π : ScaledHom D' D}

theorem exists_closure (K : ConstSubfield F) : ∃ M : ConstSubfield F, K ≤ M ∧ (∀ (b : ℕ → F) x, (∀ n, b n ∈ M) → TendstoM b atTop x → x ∈ M) ∧
    ∀ x, x ∈ M ↔ ∀ s, ∀ ε > 0, ∃ b ∈ K, rks s (x - b) < ε := by
  let R := (K.toSubring.map (toMeas (E := F)).toRingHom).topologicalClosure
  have le {a} (h : a ∈ K) : toMeas a ∈ R := subset_closure ⟨a, h, rfl⟩
  have cl (b : ℕ → F) x (m : ∀ n, toMeas (b n) ∈ R) (t : TendstoM b atTop x) : toMeas x ∈ R := isClosed_closure.mem_of_tendsto (tendstoM_iff.1 t) (.of_forall m)
  have seq {x} (h : toMeas x ∈ R) : ∃ b : ℕ → K.Field, TendstoM (fun n => K.incl (b n)) atTop x := by
    obtain ⟨b, m, t⟩ := mem_closure_iff_seq_limit.1 h
    choose a k e using m
    choose c q using fun n => K.exists_incl (k n)
    exact ⟨c, tendstoM_iff.2 (t.congr fun n => by rw [q, ← e]; rfl)⟩
  refine ⟨⟨⟨R.comap toMeas.toRingHom, fun _ m => le (K.const_mem m), fun g _ m => let ⟨_, t⟩ := seq m; cl _ _ (fun _ => le (K.smul_mem g (K.incl_mem _))) (t.smul g)⟩,
    isClosed_closure.preimage continuous_toMeas, fun {x} m => ?_⟩, fun _ => le, cl, fun x => (mem_closure_iff_nhds_basis (Meas.nhds_basis x)).trans (by simp [rks_sub_comm _ x])⟩
  by_cases u : IsUnit x
  swap; · rw [Ring.inverse_non_unit x u]; exact zero_mem _
  obtain ⟨b, t⟩ := seq m
  have ex n : ∃ a : K.Field, IsUnit a ∧ ‖a - b n‖ ≤ 1 - ‖b n‖ := by
    obtain ⟨_, ⟨w, rfl⟩, e⟩ := exists_unit_regular (b n)
    refine ⟨_, w⁻¹.isUnit, ?_⟩
    rw [← rank_mul_unit w.isUnit, sub_mul, w.inv_mul, rank_one_sub (by rw [← mul_assoc, e]), rank_mul_unit w.isUnit]
  choose a w l using ex
  have z : Tendsto (fun n => K.incl (a n - b n)) atTop (𝓝 0) := Metric.tendsto_nhds.2 fun ε p => by
    obtain ⟨s, h⟩ := ((tendsto_rks_atTop x).eventually_const_lt (sub_lt_self _ p)).exists
    filter_upwards [(t.rks s).eventually_const_lt h] with n k
    rw [dist_zero_right, OpHom.rank_map]
    linarith [l n, isUnit_iff_rank.1 u, K.incl.rank_map _ ▸ rks_le_rank s (K.incl (b n))]
  exact cl _ _ (fun n => le (K.inverse_mem (K.incl_mem (a n)))) (.inverse (by simpa using (tendstoM_of_rank z).add t) u (.of_forall fun n => (w n).map _))

theorem rank_rem_le {I J : RIdeal (𝒪 F)⟦X⟧} {e : κ → 𝒪 F} {ι} (h : IsBasisMod C I e ι) {u} (m : u ∈ J ⊔ I) (i) : .ofReal ‖(h.rem u i : F)‖ ≤ SRk J I := by
  let f : (κ → 𝒪 F) →ₛₗ[(MvPowerSeries.C (σ := Unit) (R := 𝒪 F)).op] (𝒪 F)⟦X⟧ :=
    ⟨⟨fun r => ∑ j, ι j * C (r j), by simp [mul_add, Finset.sum_add_distrib]⟩, fun _ _ => by simp [Finset.sum_mul, mul_assoc]; rfl⟩
  let l : (κ → 𝒪 F) →ₗ[(𝒪 F)ᵐᵒᵖ] 𝒪 F := ⟨⟨fun r => e i * r i, by simp [mul_add]⟩, by simp [mul_assoc]⟩
  have k {u} (m : u ∈ J ⊔ I) : f (h.rem u) ∈ J ⊔ I := (Submodule.sub_mem_iff_right _ m).1 (Submodule.mem_sup_right (h.sub_rem u))
  rw [SRk, Gauge.along, Rk.comap_apply f (X := (J ⊔ I).comap f) (fun _ => id) fun y m => ⟨_, k (Submodule.mem_sup_left m), h.sub_rem y⟩]
  refine (Rk_img (h.rem u i)).ge.trans (le_trans (Rk.mono ?_ ?_) (Rk.map_le l ..))
  exacts [img_le.2 ⟨_, k m, h.idem_rem ..⟩, Submodule.map_le_iff_le_comap.2 fun r z => h.free r z i]

variable [VComplete F]

theorem eq_one_of_kernels (Δ : PreDisc S) {K : ConstSubfield F} (d : ∀ P, DefinedOver K (Δ.K P)) {g : D} (h : ∀ a ∈ K, Continuous (S · a) → S g a = a) : g = 1 := by
  by_contra n
  obtain ⟨P, one, sub, -⟩ := Profile.exists_bump (isCompact_singleton (x := (1 : D))) (isOpen_compl_singleton (x := g)) (by simpa using n)
  have k := Δ.isKernel P
  have shift σ : Δ.K (P.shift σ) = (Δ.K P).push (S.int σ).series := by rw [← Δ.ker_id, ← Δ.ker_move]; rfl
  obtain ⟨m, p, b, B⟩ := exists_basis k
  replace B : IsBasisMod C (Δ.K P) (fun i => 𝒪.ofConst F (p i)) fun i => (𝒪.ofConst F).series (b i) := Δ.ker_id (P := P) ▸ B (.id F)
  obtain ⟨f, e, fix⟩ := k.exists_generator (L := .equalizer (S g) (.id F) fun _ => S.const g) <| (k.definedOver_iff_basis B).2 fun y => by
    refine ⟨_, fun i => ConstSubfield.mem_equalizer.2 (h _ ?_ ?_), B.sub_rem _⟩
    · obtain ⟨r, m, z⟩ := (k.definedOver_iff_basis B).1 (d P) y
      rw [B.rem_eq z]; exact mul_mem (K.coe_const_mem _) (m i)
    set r := B.rem ((𝒪.ofConst F).series y)
    have le σ : ‖r i - S σ (r i)‖ ≤ (P - P.shift σ).mass := by
      have c (y : (Const F)⟦X⟧) : (S.int σ).series ((𝒪.ofConst F).series y) = (𝒪.ofConst F).series y := by ext; simp
      have := rank_rem_le B (Submodule.mem_sup_left (RIdeal.mem_push (S.int σ).series (B.sub_rem ((𝒪.ofConst F).series y)))) i
      have q := Δ.rk_ker (x := .id F) (P := P.shift σ) (Q := P) (by simp [Point.depth])
      rw [Δ.ker_id, Δ.ker_id, shift] at q
      simp only [map_sub, map_sum (S.int σ).series, map_mul, c, NHom.series_C₁, q, Pi.sub_apply] at this
      rwa [B.rem_eq (f := ∑ _, _) (r := fun i => S.int σ (r i)) (by simp [r]), ← S.int_const σ, ← map_mul, B.idem_rem, ENNReal.ofReal_le_ofReal_iff (by simp)] at this
    refine continuous_iff_continuousAt.2 fun τ => tendsto_iff_norm_sub_tendsto_zero.2 (squeeze_zero (fun _ => norm_nonneg _) (fun σ => le_trans ?_ (le (σ * τ⁻¹)))
      ((Profile.continuous_mass_sub.comp (f := fun σ => (P, P.shift (σ * τ⁻¹))) (by fun_prop)).tendsto' τ 0 (Profile.mass_eq_zero.2 (by ext; simp))))
    rw [norm_sub_rev, ← (S τ).rank_map (r i - _)]; simp [S.mul_apply]
  have q := Δ.rk_ker (x := .id F) (P := P) (Q := P.shift g) (by simp [Point.depth])
  rw [Δ.ker_id, Δ.ker_id, shift, ← e, RIdeal.push_img, show (S.int g).series f = f from PowerSeries.ext fun m => 𝒪.ext (ConstSubfield.mem_equalizer.1 (fix m)), Gauge.self] at q
  simpa [one, image_eq_zero_of_notMem_tsupport fun m => sub m rfl] using
    DFunLike.congr_fun (Profile.mass_eq_zero.1 ((ENNReal.ofReal_eq_zero.1 q.symm).antisymm (Profile.mass_nonneg _))) g

theorem definedOver_preimage [VComplete N] {T : SeriesSpace F} {T' : SeriesSpace N} {j I} (h : Extends T T' j) (c : ∀ a ∈ consts F, j a ∈ consts N) (k : T.IsKernel I)
    {K : ConstSubfield N} (d : DefinedOver K (I.push j.int.series)) : DefinedOver (K.preimage j.toOpHom fun a m => K.const_mem (c a m)) I := by
  obtain ⟨m, p, b, B⟩ := exists_basis k
  have A : IsBasisMod C I (fun i => 𝒪.ofConst F (p i)) fun i => (𝒪.ofConst F).series (b i) := by
    obtain ⟨f, -, -, -, -, rfl, -⟩ := k.exists_division
    have := B (.id F); rwa [RIdeal.push_img] at this
  let i (a : Const F) : Const N := .mk _ (c _ a.mem)
  refine (k.definedOver_iff_basis A).2 fun y => ⟨_, fun n => ConstSubfield.mem_preimage.2 ?_, A.sub_rem _⟩
  obtain ⟨r, m, z⟩ := ((h.isKernel k).definedOver_iff_basis (p := fun n => i (p n)) (b := fun n m => i (b n m)) (B j)).1 d fun m => i (y m)
  have := (A.rem_map (B j) j.int.toRingHom j.int.series.toRingHom (by simp) (fun _ => RIdeal.mem_push _) (fun _ => rfl) (fun _ => rfl) ((𝒪.ofConst F).series y) n).symm.trans
    ((B j).rem_eq z n)
  exact (congrArg (·.val ∈ K) this).mpr (mul_mem (K.coe_const_mem (i _)) (m n))

theorem exists_preDisc (c : S'.Covers S φ π) {Δ : PreDisc S} (g : Δ.Generated) :
    ∃ Δ' : PreDisc S'.hat, Δ'.Generated ∧ ∀ P : Profile D, Δ'.K (P.comap π) = (Δ.K P).push ((Hat.of L).comp φ).int.series := by
  obtain ⟨T, h⟩ := c.exists_space Δ.toSeriesSpace
  obtain ⟨Δ', rfl, e⟩ := (coarse c Δ h).exists_preDisc
  refine ⟨Δ', fun K d a => ?_, e⟩
  obtain ⟨M, le, cl, mem⟩ := exists_closure K
  refine (mem a).1 ((Hat.spans L).mem (.id _) (fun _ => M.const_mem) (c.of_mem
    ((Hat.spans F).mem c.hatMap (fun _ m => M.const_mem (Hat.map_mem_consts _ _ _ m)) (fun x => (mem _).2 fun s ε p => ?_) cl)
    fun σ z => Subtype.ext (eq_one_of_kernels Δ' d fun a m k => z a (le m) (k.comp continuous_subtype_val))) cl a)
  obtain ⟨b, m, l⟩ := g _ (fun P => definedOver_preimage h (hat_const c) (Δ.isKernel P) (e P ▸ d _)) x s ε p
  exact ⟨_, ConstSubfield.mem_preimage.1 m, by simpa [← map_sub] using l⟩

theorem _root_.QuaternionForms.Scaling.Covers.exists_disc [AlgClosed (Const F)] (c : S'.Covers S φ π) {Δ : Disc S} (g : Δ.Generated) : ∃ Δ' : Disc S'.hat, Δ'.Generated := by
  obtain ⟨Δ', k, -⟩ := exists_preDisc c g
  obtain ⟨Δ₀, k₀, e⟩ := exists_preDisc (.refl S) g
  refine ⟨⟨Δ', c.hat_constResidue (Δ₀.constResidue (σ := 1) k₀ (.of_forall fun P => ?_))⟩, k⟩
  obtain ⟨f, -, -, -, -, q, -⟩ := (Δ.isKernel P).exists_division
  refine ⟨(Hat.of F).int.series f, .trans (by rw [← q, RIdeal.push_img]; rfl) (e P).symm, fun n => ?_⟩
  obtain ⟨b, m, z⟩ := Δ.residue (PowerSeries.coeff n f)
  exact ⟨_, Hat.of_mem_consts.2 m, by simpa [← map_sub] using z⟩

end QuaternionForms.Covering
