import Gln.GaussianModel.QuaternionForms.Disc.Equation.Jet
import Gln.GaussianModel.QuaternionForms.Disc.Equation.ExchangeVariables

noncomputable section
namespace QuaternionForms
open GaussianFoundations.Laurent Set Function Filter Topology MeasureTheory
open PowerSeries (X C)
open Series (inVar)
open scoped ENNReal PowerSeries Pointwise

variable {F E D R κ : Type} [VField F] [VField E] [Group D] [TopologicalSpace D] [MeasurableSpace D] [Scaled D] [NRing R] [Fintype κ]
  {c : Const F →ᵣ R} {e : Const F →ᵣ 𝒪 E} {S : Scaling F D} {A B P Q : Profile D} {K : RIdeal (𝒪 F)⟦X⟧} {φ : (Const F)⟦X⟧} {u f : (𝒪 F)⟦X⟧}
  {r s s' : ℝ}

namespace Equations

theorem exists_sum_of_v_lt {a b : 𝒪 F} (h : v (a : F) < v (b : F)) : ∃ (n : ℕ) (x y : Fin n → 𝒪 F), ∑ i, x i * a * y i = b := by
  obtain ⟨t, l, k⟩ := EReal.exists_between_coe_real h
  obtain ⟨w, s⟩ := exists_splits t (a : F)
  have pos : 0 < ‖(a : F) * w‖ := s.rank_left ▸ (rks_nonneg _ _).lt_of_ne' fun z => l.not_ge (le_v_of_rks z)
  obtain ⟨u, q, -, r, e⟩ := 𝒪.exists_conj_const (e := .mk _ s.left) (𝒪.ext s.idem_left)
  obtain ⟨n, big⟩ := exists_nat_ge (1 / ‖q‖)
  obtain ⟨x, y, o⟩ := exists_compression ((div_le_iff₀ (r ▸ pos)).1 big)
  refine ⟨n, fun i => 𝒪.ofConst F (x i) * ↑u⁻¹, fun i => .mk (w * ((u * 𝒪.ofConst F (y i) : 𝒪 F) * b))
    (le_v_mul_of_le (r := 0) s.inv (k.le.trans (v_le_mul_left (𝒪.v_nonneg _) _)) (by simp)), ?_⟩
  conv_rhs => rw [← one_mul b, ← map_one (𝒪.ofConst F), ← o, map_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [map_mul, map_mul, ← u.inv_mul_eq_iff_eq_mul.2 e]
  ext; simp only [𝒪.coe_mul, 𝒪.coe_mk, mul_assoc]

variable (h : ConstResidue F)

def atOrigin {ι : Type} : MvPowerSeries ι (𝒪 F) →ᵣ MvPowerSeries ι (𝒪 F) := ((𝒪.ofConst F).comp h.red).series

theorem atOrigin_apply {ι : Type} (u : MvPowerSeries ι (𝒪 F)) : atOrigin h u = (𝒪.ofConst F).series (h.red.series u) := rfl
@[simp] theorem red_comp_const : h.red.comp (𝒪.ofConst F) = .id _ := by ext1; simp

@[simp] theorem red_comp_comp (φ : R →ᵣ Const F) : h.red.comp ((𝒪.ofConst F).comp φ) = φ := by ext1; simp

@[simp] theorem atOrigin_const {ι : Type} (φ : MvPowerSeries ι (Const F)) : atOrigin h ((𝒪.ofConst F).series φ) = (𝒪.ofConst F).series φ := by
  simp [atOrigin_apply]

theorem atOrigin_jetVector {ψ : κ → (Const F)⟦X⟧} {d : κ → 𝒪 F} (z : ∀ l, h.red (d l) = 0) : atOrigin h (jetVector φ ψ d) = (𝒪.ofConst F).series φ := by
  simp [atOrigin_apply, jetVector, z]

variable [VComplete F]

theorem division_origin {p : κ → 𝒪 F} {b} (H : IsBasisMod C (img f) p b) :
    Division (atOrigin h f) (fun m => 𝒪.ofConst F (h.red (p m))) fun m => atOrigin h (b m) :=
  H.division_at (h.origin (𝒪.ofConst F)).hom (ne_of_eq_of_ne h.depth_origin ENNReal.top_ne_zero)

theorem img_eq_of_origin (k : Colattice K) (m : u ∈ K) (d : ∀ w ∈ K, atOrigin h u ∣ atOrigin h w) : img u = K := by
  obtain ⟨f, n, p, b, rfl, -, H⟩ := k.exists_division
  obtain ⟨g, rfl⟩ := mem_img.1 m
  obtain ⟨w, e⟩ := d f (self_mem_img f)
  have e : atOrigin h g * w = 1 := (division_origin h H.1).cancel (by simpa [mul_assoc] using e.symm)
  have e : h.red (MvPowerSeries.constantCoeff g) * h.red (MvPowerSeries.constantCoeff w) = 1 := by
    simpa [atOrigin] using congrArg (h.red <| MvPowerSeries.constantCoeff ·) e
  refine img_mul_unit (Series.isUnit_of_constantCoeff (isUnit_red.1 (isUnit_iff_rank.2 ?_)))
  simpa using isUnit_iff_rank.1 (IsUnit.of_mul_eq_one _ e)

theorem exists_vector (k : Colattice K) (m : u ∈ K) :
    ∃ (n : ℕ) (ψ : Fin n → (Const F)⟦X⟧) (d : Fin n → 𝒪 F), jetVector (h.red.series u) ψ d ∈ K ∧ ∀ l, h.red (d l) = 0 := by
  obtain ⟨f, n, p, b, rfl, -, H, -⟩ := k.exists_division
  refine ⟨n, b, H.rem (atOrigin h u), H.sub_rem _, fun l => ?_⟩
  have G := (division_origin h H).1
  have o (w) (m : w ∈ img f) : atOrigin h w ∈ img (atOrigin h f) := mem_img.2 (map_dvd _ (mem_img.1 m))
  have := H.rem_map G ((𝒪.ofConst F).comp h.red).toRingHom (atOrigin h).toRingHom (by simp [atOrigin]) o (fun _ => rfl) (fun _ => rfl) (atOrigin h u) l
  rw [G.rem_eq_zero.2 (by rw [NHom.coe_toRingHom, atOrigin_apply h u, atOrigin_const, ← atOrigin_apply]; exact o u m)] at this
  simpa using congrArg h.red this.symm

omit h in
theorem exists_basis (Δ : PreDisc S) (P) : ∃ (n : ℕ) (p : Fin n → Const F) (b : Fin n → (Const F)⟦X⟧),
    IsConstBasis (Δ.K P) p b ∧ Lies (range (Δ.frames 0)) (p, b) ∧ ∑ i, ‖p i‖ = P.mass := by
  obtain ⟨f, n, p, b, l, e, r, d⟩ := (Δ.isKernel P).exists_division
  refine ⟨n, p, b, e ▸ (d F _ (.id F) (by simp [Point.depth])).1, (lies_prod.1 l).2, (ENNReal.ofReal_eq_ofReal_iff (by positivity) (by simp)).1 ?_⟩
  simpa [r] using Δ.rk_ker (P := 0) (Q := P) (x := .id F) (by simp [Point.depth])

omit h in
theorem eq_zero_of_const_mem (Δ : PreDisc S) (n : P ≠ 0) (l : Lies (range (Δ.frames 0)) φ) (m : (𝒪.ofConst F).series φ ∈ Δ.K P) : φ = 0 := by
  obtain ⟨N, p, b, H, k, r⟩ := exists_basis Δ P.adj
  obtain ⟨i, -, z⟩ := Finset.exists_ne_zero_of_sum_ne_zero (r.trans_ne (by simpa))
  have m := (Δ.isKernel P).subst_mem (i := 1) m (.var 0 : Arg 2 (𝒪.ofConst F))
  rw [subst_vec one_ne_zero l, ← PreDisc.𝒦, Δ.𝒦_adj one_ne_zero] at m
  have a := perm_apart_perm zero_ne_one ((lies_prod.1 k).2.apply i) l
  have a' := perm_apart_perm zero_ne_one ((lies_prod.1 k).1.apply i) l
  have := ((Δ.isKernel _).basis_ideal (e := 𝒪.ofConst F) zero_ne_one k H).free (Pi.single i ((𝒪.ofConst F).series (Δ.perm (1 : Fin 2) • φ))) (by
    rw [Fintype.sum_eq_single i (by simp +contextual), Pi.single_eq_same, ← NHom.series_inVar, Commute.eq (Apart.comm (by apart))]
    exact RIdeal.mul_mem m _) i
  have := mem_of_const_mul (Series.constHom Unit _) (a := 0) (by simpa using z) zero_apart.symm a' (by simpa [PowerSeries.ext_iff, 𝒪.ext_iff,
    Const.ext_iff, ← PowerSeries.C_apply] using this)
  simpa [smul_eq_zero_iff_eq] using this

end Equations

open Equations PreDisc
variable [VComplete F]

theorem Equations.vanishes_sum {Δ : PreDisc S} {a : Pair F} (h : Δ.Vanishes P a) (x y : κ → Pair F) : Δ.Vanishes P (∑ i, x i * a * y i) :=
  Finset.sum_induction _ _ (fun _ _ => Vanishes.add) .zero fun _ _ => (h.mul_left _).mul_right _

namespace Disc

variable (Δ : Disc S)

theorem exists_X_pow_mem_origin (P : Profile D) : ∃ n, X ^ n ∈ Δ.ker P (Δ.residue.origin c) := by
  obtain ⟨Q, i⟩ := P.exists_inside
  obtain ⟨β, fit, n⟩ := (i.thin_left.and (Profile.thin_ne_zero 1)).exists
  obtain ⟨f, _, _, _, l, e, -, d⟩ := (Δ.isKernel Q).exists_division
  obtain ⟨N, p, b, H, -⟩ := exists_basis Δ.1 β
  obtain ⟨i, z⟩ := Function.ne_iff.1 (mt (H.rem_eq_zero (f := (𝒪.ofConst F).series (Δ.residue.red.series f))).1 fun m =>
    one_ne_zero (α := F) ((d F _ (Δ.residue.origin (𝒪.ofConst F)) (by simp)).regular (f := 1) (by
      rw [ConstResidue.origin_hom, ← NHom.series_series, eq_zero_of_const_mem Δ.1 n (NHom.lies _ (lies_prod.1 l).1) m]; simp)
        |> fun e => by simpa using congrArg (fun u => ((PowerSeries.constantCoeff u : 𝒪 F) : F)) e))
  obtain ⟨M, ψ, d, m, o⟩ := exists_vector Δ.residue (Δ.isKernel Q).colattice (e ▸ self_mem_img f)
  obtain ⟨t, k, -⟩ := EReal.exists_between_coe_real (lt_top_iff_ne_top.2 (mt (𝒪.ext (d := 0) ∘ v_eq_top.1) z))
  obtain ⟨ξ, w⟩ := exists_within (E := F) (lt_add_one t)
  lift ξ to 𝒪 F using (𝒪.v_nonneg _).trans (k.le.trans w.le)
  obtain ⟨a, V, rfl⟩ : ∃ a, Δ.Vanishes P a ∧ (Point.id F).pair (Δ.residue.origin _) a = ξ := by
    obtain ⟨L, x, y, e⟩ := exists_sum_of_v_lt (k.trans_le w.le)
    exact ⟨_, vanishes_sum (vanishes_jetOp H fit.fits m i) (ConfigurationRing.var F 0 <| x ·) (ConfigurationRing.var F 0 <| y ·), by simp [← e, jetOp, o]⟩
  obtain ⟨g, q⟩ := exists_apart_copy a Δ.frames
  obtain ⟨M, pos, k⟩ := Δ.exists_cofinal
  obtain ⟨n, big⟩ := exists_nat_ge ((t + 2) * M)
  have := (k (g • (Point.id F).pair (Δ.residue.origin _) a) n (map_smul ((Point.id F).pair _) g a ▸ NHom.apart _ (Δ.apart_frame q))).2
    ⟨(w.smul g).unit, 𝒪.v_nonneg _, le_v_of_le (w.smul g).inv (by linarith [(le_div_iff₀ pos).2 big])⟩
  refine ⟨n, RIdeal.mem_of_dvd ((vanishes_smul.2 V).mem_ker q _) ?_⟩
  convert map_dvd c.series this using 1
  · rw [← map_smul]
    refine pair_induction (Δ.apart_frames q 0) (Fin.forall_fin_two.2 ⟨fun a h => ?_, fun a h => ?_⟩) (by simp +contextual) (by simp +contextual)
    · simp [Δ.pair_fst h, Δ.actOver_apply, NHom.comp_assoc]
    · simp [Δ.pair_snd h, Δ.const (Δ.residue.red.apart (Δ.frames_zero_fst ▸ Frame.apart_fst h))]
  · simp

theorem exists_jetVector (P : Profile D) : ∃ (φ : (Const F)⟦X⟧) (n : ℕ) (ψ : Fin n → (Const F)⟦X⟧) (d : Fin n → 𝒪 F), img (jetVector φ ψ d) = Δ.K P := by
  obtain ⟨f, e, -⟩ := (Δ.isKernel P).exists_img
  obtain ⟨n, ψ, d, m, o⟩ := exists_vector Δ.residue (Δ.isKernel P).colattice (e ▸ self_mem_img f)
  refine ⟨_, n, ψ, d, img_eq_of_origin Δ.residue (Δ.isKernel P).colattice m fun w k => ?_⟩
  rw [atOrigin_jetVector Δ.residue o, ← atOrigin_apply]
  exact map_dvd _ (mem_img.1 (e.ge k))

theorem ker_le_sup_deep_of_vanishes (f : B.Fits A P) {x y : Point e} (h : ∀ a, Δ.Vanishes A a → s ≤ v (x.pair y a : E)) :
    Δ.ker P y ≤ Δ.ker B x ⊔ deep s := by
  obtain ⟨φ, n, ψ, d, k⟩ := Δ.exists_jetVector P
  obtain ⟨N, p, b, H, -⟩ := exists_basis Δ.1 B
  rw [PreDisc.ker, ← k, RIdeal.push_img, img_le]
  refine Submodule.mem_sup.2 ⟨_, jetVector_sub_mem H x y, _, sum_mem fun i _ m => ?_, sub_add_cancel _ _⟩
  rw [PowerSeries.C_apply, MvPowerSeries.coeff_mul_C]
  exact (h _ (vanishes_jetOp H f (k ▸ self_mem_img _) i)).trans (v_le_mul_left (𝒪.v_nonneg _) _)

theorem ker_le_of_vanishes (f : B.Fits A P) {x y : Point c} (h : ∀ a, Δ.Vanishes A a → x.pair y a = 0) : Δ.ker P y ≤ Δ.ker B x := by
  obtain ⟨φ, n, ψ, d, k⟩ := Δ.exists_jetVector P
  obtain ⟨N, p, b, H, -⟩ := exists_basis Δ.1 B
  simpa [PreDisc.ker, ← k, fun i => h _ (vanishes_jetOp H f (k ▸ self_mem_img _) i)] using jetVector_sub_mem (φ := φ) (ψ := ψ) (d := d) H x y

theorem exists_vanishes_monic (h : A ⋐ P) (o : 0 ≤ r) (l : Δ.orderOver (𝒪.ofConst F) r ≤ Δ.K P ⊔ deep s) {ξ : 𝒪 F} (k : r < v (ξ : F))
    (o' : 0 ≤ s') (t : s' < s) : ∃ (w : 𝒪 F) (a : Pair F), w ⫫ ξ ∧ Within s' s (w : F) ∧ Δ.Vanishes A (ConfigurationRing.var F 0 ξ + ConfigurationRing.var F 1 w * a) := by
  obtain ⟨r₃, l₃, k⟩ := EReal.exists_between_coe_real k
  obtain ⟨r₂, l₂, l₃⟩ := exists_between (EReal.coe_lt_coe_iff.1 l₃)
  obtain ⟨r₁, l₁, l₂⟩ := exists_between l₂
  obtain ⟨η, w, q⟩ := exists_within_apart (E := F) l₁ Δ.frames
  lift η to 𝒪 F using le_v_of_le w.le o
  rw [𝒪.coe_apart_iff] at q
  obtain ⟨β, ⟨fit, n⟩, near⟩ := ((h.thin_left.and (Profile.thin_ne_zero 1)).and (Profile.thin_subset (V := {σ : D | expo σ * r₁ < r₂})
    ((isOpen_lt (by fun_prop) (by fun_prop)).mem_nhds (by simpa)))).exists
  obtain ⟨N, p, b, H, -⟩ := exists_basis Δ.1 β
  obtain ⟨M, p', ψ, G, -⟩ := exists_basis Δ.1 P
  obtain ⟨i, low⟩ := not_forall.1 (mt (H.mem_sup_deep_iff (f := Δ.actOver (𝒪.ofConst F) η) (s := r₃)).2 fun m => by
    have a := (SLen.anti_right (sup_le le_sup_left (img_le.2 m))).trans (len_act_le Δ.1 (Δ.apart_frames q 0) w fun _ m => (near m).le)
    have b := Δ.len_ker (s := r₃) (x := .id F) (by simp [Point.depth]) β.zero_le
    simp only [ker_id, K_zero, Profile.mass_zero, sub_zero] at b
    rw [b, ENNReal.mul_le_mul_iff_left (by simpa) (by simp), ENNReal.ofReal_le_ofReal_iff (by linarith)] at a
    linarith)
  obtain ⟨L, x, y, e⟩ := exists_sum_of_v_lt ((not_le.1 low).trans k)
  have deep := G.mem_sup_deep_iff.1 (l (RIdeal.mem_push _ (by
    simpa using Δ.act_mul_mem_order (Δ.apart_frame q) w.le (f := 1) (s' := 0) (by simp [Δ.order_of_nonpos]) : Δ.act η ∈ Δ.order r)))
  have V := vanishes_sum (vanishes_jetOp (φ := Δ.act η) H fit.fits (G.sub_rem _) i) (ConfigurationRing.var F 0 <| x ·) (ConfigurationRing.var F 0 <| y ·)
  obtain ⟨ϖ, w, q⟩ := exists_within_apart (E := F) t (ξ, fun j l => x j * H.rem ((𝒪.ofConst F).series (ψ l)) i)
  lift ϖ to 𝒪 F using le_v_of_le w.le o'
  rw [𝒪.coe_apart_iff, apart_prod] at q
  simp only [jetOp, mul_sub, sub_mul, Finset.sum_sub_distrib, Finset.mul_sum, ← mul_assoc, ← map_mul, ← map_sum] at V
  obtain ⟨a, m⟩ := mem_img.1 (sum_mem (t := .univ) fun j _ => RIdeal.mul_mem (sum_mem (t := .univ) fun l _ =>
    ((ConfigurationRing.var F (0 : Fin 2)).hom.apart ((ConfigurationRing.var F (1 : Fin 2)).hom.apart ((q.2.symm.apply j).apply l).symm).symm).comm.mem_stab _
      (mem_img.2 (map_dvd _ (𝒪.coe_divides.1 (w.divides (deep l)))))) (ConfigurationRing.var F 0 (y j)))
  exact ⟨ϖ, -a, q.1, w, by rwa [mul_neg, ← m, ← sub_eq_add_neg, ← e]⟩

end Disc
end QuaternionForms
