import Gln.GaussianModel.RankTwo.Points.Grid.Action.LocalRingMatrices
import Mathlib.Algebra.Polynomial.OfFn

noncomputable section
namespace RankTwoForms.Points.Grid
open GaussianFoundations Maass Planes Filter Topology Polynomial
open GaussianFoundations.Motives (Qbar)
open Module (End)
variable {τ : Scale} {L : Lin} [World L] [Sheaves L] [Places L] {W : AllFields τ L} (F : Far W) (Λ : Levels W) (l : F.I → ℝ)

namespace Action
section
open scoped Classical
variable {R : Type} [CommRing R] {Q : ℕ} {m : R[X]}

variable (Q m) in
def remAt : End R (Fin Q → R) := toFn Q ∘ₗ modByMonicHom m ∘ₗ ofFn Q

theorem remAt_single (u v) : remAt Q m (Pi.single v 1) u = (X ^ v.1 %ₘ m).coeff u := by
  simp [remAt, toFn, ofFn_eq_sum_monomial, Pi.single_apply, apply_ite, X_pow_eq_monomial]

variable [Nontrivial R] (h : m.Monic)
include h

theorem ofFn_remAt (f) : ofFn Q (remAt Q m f) = ofFn Q f %ₘ m := by
  ext k
  obtain l | l := lt_or_ge k Q
  · rw [ofFn_coeff_eq_val_of_lt _ l]; rfl
  · rw [ofFn_coeff_eq_zero_of_ge _ l, (degree_lt_iff_coeff_zero ..).1 (degree_modByMonic_le_left.trans_lt (ofFn_degree_lt f)) k l]

theorem remAt_idem : remAt Q m * remAt Q m = remAt Q m := LinearMap.ext fun f => injective_ofFn Q <| by
  simpa only [End.mul_apply, ofFn_remAt h, modByMonic_eq_self_iff h] using degree_modByMonic_lt _ h

theorem remAt_eq_zero {f} : remAt Q m f = 0 ↔ m ∣ ofFn Q f := by rw [← (injective_ofFn Q).eq_iff, ofFn_remAt h, map_zero, modByMonic_eq_zero_iff_dvd h]

omit h in
theorem remAt_X_pow (k) : remAt Q (X ^ k : R[X]) = cutAt R Q k := by
  ext v u
  simp only [LinearMap.comp_apply, LinearMap.single_apply, remAt_single, cutAt_apply, Pi.single_apply]
  obtain l | l := lt_or_ge v.1 k
  · rw [(modByMonic_eq_self_iff (monic_X_pow k)).2 (by simpa), coeff_X_pow]; grind
  · rw [(modByMonic_eq_zero_iff_dvd (monic_X_pow k)).2 (pow_dvd_pow _ l), coeff_zero]; grind

end

theorem ker_jet {p : RayPrime} (Q d) (c : LocalRingAtPrime p) : (jet Q c d).ker = (remAt Q ((X - C c) ^ d)).ker := by
  ext f
  rw [LinearMap.mem_ker, LinearMap.mem_ker, remAt_eq_zero ((monic_X_sub_C _).pow _), ← AdjoinRoot.mk_eq_zero, ← AdjoinRoot.aeval_eq]
  simp only [ofFn_eq_sum_monomial, map_sum, aeval_monomial, ← Algebra.smul_def]; rfl

theorem oper_unit {L : Lin} {Q : Width τ} (𝒜 : Acts Q Adm L) (T) : 𝒜.oper Unit Unit T = 𝒜.act (operMatrix Q Q T) := by
  ext x; simp [Acts.oper_eq_blocks, Acts.blocks, show (Finite.equivFin Unit ()).1 = 0 by simpa using (Finite.equivFin Unit ()).2]; rfl

abbrev model : Model F (fun j => Fin (Λ.width (l j.1) j.2) → LocalRingAtPrime (F.p j.1)) Λ.sites := ⟨_, (Λ.frame <| l ·), fun _ => Λ.sites_frame _, fun _ => Pi.basisFun ..⟩

theorem space_remAt (c : ∀ i, LocalRingAtPrime (F.p i)) {ε : ℝ} (z : 0 ≤ ε) :
    letI a (j : F.I × τ) := remAt (Λ.width (l j.1) j.2) ((X - C (c j.1)) ^ (Λ.width (l j.1)).len ε j.2)
    letI u i := (Λ.frame (l i)).rem Unit ((Λ.width (l i)).root (LocalRingAtPrime.toQbar _ (c i)) ε)
    (model F Λ l).rep.space (fun j => (a j).range) = F.limit.lim (fun i => (u i).range) ∧
      (model F Λ l).rep.space (fun j => (a j).ker) = F.limit.lim fun i => (u i).ker := by
  let a (j : F.I × τ) := remAt (Λ.width (l j.1) j.2) ((X - C (c j.1)) ^ (Λ.width (l j.1)).len ε j.2)
  have k : a * a = a := funext fun _ => remAt_idem ((monic_X_sub_C _).pow _)
  have m (i) : (fun n => (model F Λ l).mat i n a) = operMatrix _ _ fun n f => f %ₘ (Λ.width (l i)).root (LocalRingAtPrime.toQbar _ (c i)) ε n := by
    ext n u v; rw [Model.mat_apply]
    simp [Model.coords, a, remAt_single, operMatrix, ← coeff_map, map_modByMonic _ ((monic_X_sub_C (c i)).pow _), Width.root]
  have s : (model F Λ l).Small a := fun i => by
    rw [m]; exact entries_operMatrix fun j h => ((IsMonic.root (.adm _) z).rem.poly (.X_pow (Width.Linear.short.mono (h.mono fun _ => le_of_lt)))).coeffs
  constructor
  · refine ((model F Λ l).rep.space_range a).trans ?_
    rw [Model.rep_hom, s.gives.2.range_eq (s.idem k)]; simp only [m, Acts.rem, oper_unit]
  · have (j : _) := LinearMap.IsIdempotentElem.ker_eq_range_one_sub (congrFun k j)
    refine (congrArg _ (funext this)).trans (((model F Λ l).rep.space_range (1 - a)).trans ?_)
    rw [map_sub, map_one, Laurent.Op.range_one_sub (by rw [← map_mul, k]),
      Model.rep_hom, s.gives.2.ker_eq (s.idem k)]
    simp only [m, Acts.rem, oper_unit]

theorem zeros_model (c : ∀ i, LocalRingAtPrime (F.p i)) (n) : (model F Λ l).rep.zeros (c ·.1) n = zeros F Λ l (fun i => LocalRingAtPrime.toQbar _ (c i)) n := by
  have z : 0 ≤ (n : ℝ)⁻¹ := by positivity
  simpa [Rep.zeros, zeros, ker_jet, Width.len, inv_mul_eq_div, Nat.floor_div_eq_div, Acts.kernel_eq _ (Powers.adm _) z, Acts.multiples, Acts.polys_eq_top]
    using (space_remAt F Λ l c z).2

theorem polys_model {v} (z : 0 ≤ v) : (model F Λ l).rep.polys v = polys F Λ l v := by
  simpa [remAt_X_pow, polys, Acts.polys, Acts.cut_eq, Rep.polys, Width.root.eq_unfold, Width.len] using (space_remAt F Λ l 0 z).1

abbrev var {M : ℕ} (pos : 0 < M) (ℓ : F.I → ℕ) (h : ∀ i, ∃ k : ℕ, ℓ i = (F.p i : ℕ) ^ k) (e : ∀ i, l i = ℓ i * M) : Var (base F) M :=
  ⟨(ℓ ·.1), fun j => Λ.width (l j.1) j.2, pos, (h ·.1), tendsto_base (fun i => by
    have : 0 < ℓ i := let ⟨_, e⟩ := h i; e ▸ pow_pos (F.p i).2.pos _
    convert (Λ.width (l i)).ratio_scale.div_const (ℓ i : ℝ) using 2
    · exact div_right_comm ..
    · rw [e, Λ.scale_width (by positivity)]; field_simp) tendsto_const_nhds⟩

end Action

open Grid.Action in
theorem nonempty_frames {Λ Λ' : Levels W} {M : ℕ} (pos : 0 < M) (d : Disjoint Λ.sites Λ'.sites) : Nonempty (Frames F Λ Λ' M) :=
  let ⟨Z, h⟩ := (model F Λ fun i => F.p i * M).exists_prod (model F Λ' fun _ => M) d
  ⟨⟨var F Λ (fun i => F.p i * M) pos (F.p ·) (fun _ => ⟨1, by simp⟩) fun _ => rfl, var F Λ' (fun _ => M) pos 1 (fun _ => ⟨0, rfl⟩) (by simp), _, _, Z.rep, d, h⟩,
    fun _ => rfl, fun _ => rfl, Z.hasSquare, zeros_model F Λ _, zeros_model F Λ' _, polys_model F Λ _, polys_model F Λ' _⟩

instance (c : F.I → Qbar) (ε) : HasLim fun i => (Λ.frame (l i)).kernel Unit 1 (c i) ε := .of_on Λ.finite.countable fun _ => Λ.on_kernel

instance (v) : HasLim fun i => (Λ.frame (l i)).polys Unit v := .of_on Λ.finite.countable fun i => Λ.sites_frame (l i) ▸ Frame.on_polys _

theorem on_zeros (c n) : On Λ.sites (zeros F Λ l c n) := F.limit.on_lim (.of_forall fun _ => Λ.on_kernel)

theorem on_polys (v) : On Λ.sites (polys F Λ l v) := F.limit.on_lim (.of_forall fun i => Λ.sites_frame (l i) ▸ Frame.on_polys _)

@[simp] theorem zeros_move (g c n) : zeros F (Λ.move g) l c n = perm g (zeros F Λ l c n) := by
  rw [zeros, zeros, ← F.limit.lim_perm]; congr 1; ext1; exact Acts.map_kernel ..

@[simp] theorem polys_move (g v) : polys F (Λ.move g) l v = perm g (polys F Λ l v) := by
  rw [polys, polys, ← F.limit.lim_perm]; congr 1; ext1; exact Acts.map_polys ..

end RankTwoForms.Points.Grid
