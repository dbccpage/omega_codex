import Gln.GaussianModel.Ramanujan.Sheaf.Polynomial
import Gln.GaussianModel.Ramanujan.Sheaf.Colouring
import Gln.GaussianModel.Ramanujan.Lifting.Koszul

namespace RamanujanBound
open CategoryTheory Limits Variety Filter Finset Hilbert
noncomputable section

variable {k : Type} [CommRing k] {X : Variety k} {f f' P Q : X.G → ℝ} {g h : X.G} {n : ℕ}

namespace Variety.IsHilbert

theorem zero : X.IsHilbert 0 0 := ⟨⟨0, fun l _ => by rw [foldr_eq, map_zero]⟩, .rfl⟩
theorem congr (H : X.IsHilbert f P) (e : f =ᶠ[X.large] f') : X.IsHilbert f' P := ⟨H.1, H.2.trans e⟩

theorem add (H : X.IsHilbert f P) (H' : X.IsHilbert f' Q) : X.IsHilbert (f + f') (P + Q) :=
  let ⟨r, a⟩ := H.1; let ⟨s, b⟩ := H'.1
  ⟨⟨r + s, fun l c => by rw [foldr_eq, map_add, ← foldr_eq, ← foldr_eq, a l (by omega), b l (by omega), add_zero]⟩, H.2.add H'.2⟩

theorem smul (H : X.IsHilbert f P) (c : ℝ) : X.IsHilbert (c • f) (c • P) :=
  ⟨H.1.imp fun _ a l m => by rw [foldr_eq, map_smul, ← foldr_eq, a l m, smul_zero], H.2.const_smul c⟩

theorem sub (H : X.IsHilbert f P) (H' : X.IsHilbert f' Q) : X.IsHilbert (f - f') (P - Q) := by simpa [sub_eq_add_neg] using H.add (H'.smul (-1))

theorem sum {ι : Type*} (s : Finset ι) {f P : ι → X.G → ℝ} (H : ∀ i, X.IsHilbert (f i) (P i)) : X.IsHilbert (∑ i ∈ s, f i) (∑ i ∈ s, P i) := by
  induction s using Finset.cons_induction with
  | empty => exact zero
  | cons i s _ ih => simpa using (H i).add ih

theorem shift (H : X.IsHilbert f P) (g : X.G) : X.IsHilbert (fun a => f (a + g)) fun a => P (a + g) :=
  ⟨H.1.imp fun _ a l m => by rw [foldr_eq, ← shifts_single, shifts_comm, ← foldr_eq, a l m, map_zero], H.2.comp_tendsto (tendsto_add_large g)⟩

theorem exists_iterate (H : X.IsHilbert f P) (h : X.G) : ∃ n, (fwdDiff h)^[n] P = 0 :=
  H.1.imp fun r a => by simpa only [foldr_eq, iterate_eq, List.map_replicate, List.prod_replicate] using a (.replicate r h) (by simp)

theorem eq_of_ray (H : X.IsHilbert f P) (hh : X.Polarises h) (z : (fwdDiff h)^[n] Q = 0) (e : ∀ᶠ j : ℕ in atTop, f (g + j • h) = Q (g + j • h)) :
    P g = Q g :=
  Hilbert.eq_of_ray (H.exists_iterate h).choose_spec z ((H.2.comp_tendsto (hh.tendsto_large g)).trans e)

variable [X.Projective]

theorem unique (H : X.IsHilbert f P) (H' : X.IsHilbert f Q) : P = Q := funext fun g =>
  let ⟨h, hh⟩ := Projective.exists_polarises (X := X)
  H.eq_of_ray hh (H'.exists_iterate h).choose_spec (H'.2.symm.comp_tendsto (hh.tendsto_large g))

theorem hilbert_eq (H : X.IsHilbert f P) : X.hilbert f = P := unique (Classical.epsilon_spec ⟨P, H⟩) H

end Variety.IsHilbert

theorem Variety.hilbert_congr (e : f =ᶠ[X.large] f') : X.hilbert f = X.hilbert f' :=
  congrArg Classical.epsilon (funext fun _ => propext ⟨(·.congr e), (·.congr e.symm)⟩)

namespace GrMod
variable {C : Type} [SmallCategory C] [Abelian C] {E F : X.Sheaf C} {σ : Type} [Fintype σ] [LinearOrder σ]

theorem good_image {e : E ⟶ E} (i : e ≫ e = e) (h : E.el.Good g) : (Limits.image e).el.Good g := by
  have r : image.ι e ≫ factorThruImage e = 𝟙 _ := by simpa [← cancel_epi (factorThruImage e), ← cancel_mono (image.ι e)]
  exact h.retract (Hom.el (image.ι e)) (Hom.el (factorThruImage e)) fun m => by simpa using congr(modMap (FreydMitchellEmbedding C) $r m)

variable [SemiLength C]

theorem len_image_obj (e : E ⟶ F) (a) : len ((Limits.image e).obj a) = rank (e.app a) := (rank_map_eq_len (eval _ C a) e).symm

open Lift in
theorem iterate_len (S : X.System σ) (good : ∀ j ≤ Fintype.card σ, E.el.Good (g + j • S.deg)) :
    (fwdDiff S.deg)^[Fintype.card σ] (fun a => len (E.obj a)) g = 0 := by
  have := Abelian.hasFiniteBiproducts (C := C)
  have r := realises (FreydMitchellEmbedding C) E
  have z {p} (w) : r.cochain S.form g p w = 0 ↔ w = 0 := map_eq_zero_iff _ r.cochain_injective
  have ex p : E.el.KoszulExact S.form p (0 + g) := Mod.koszulExact_of_good (s := S.form) S.irr_le fun T _ => by simpa using good _ T.card_le_univ
  have l p : len (koszul E S.form g p) = (Fintype.card σ).choose p * len (E.obj (g + p • S.deg)) := by
    rw [len_biproduct, sum_congr rfl (g := fun _ => len (E.obj (g + p • S.deg))) fun T _ => by simp [T.2]]; simp
  have s m : ∑ p ∈ range (m + 1), (-1) ^ (m - p) * len (koszul E S.form g p) = rank (koszulD E S.form g m) := by
    induction m with
    | zero =>
      have : Mono (koszulD E S.form g 0) := (mono_iff_elements (FreydMitchellEmbedding C) _).2 <| (injective_iff_map_eq_zero _).2 fun w e => by
        obtain e | ⟨q, _, hq, _⟩ := (ex 0).cases (r.cochain_iff.2 ⟨w, rfl⟩) (by rwa [← r.cochain_d, z])
        exacts [(z w).1 e, by omega]
      simp [rank_of_mono, -len_biproduct]
    | succ m ih =>
      have e : (ShortComplex.mk _ _ (koszulD_comp E S.form g m)).Exact := (exact_iff_elements (FreydMitchellEmbedding C) _).2 fun w => by
        refine ⟨fun e => ?_, fun ⟨v, e⟩ => e ▸ r.koszulD_koszulD v⟩
        obtain e | ⟨q, b, hq, hb, e⟩ := (ex (m + 1)).cases (r.cochain_iff.2 ⟨w, rfl⟩) (by rwa [← r.cochain_d, z])
        · exact ⟨0, by rw [(z w).1 e, map_zero]⟩
        obtain rfl : q = m := by omega
        obtain ⟨v, rfl⟩ := r.cochain_iff.1 hb
        exact ⟨v, r.cochain_injective ((r.cochain_d v).trans e)⟩
      rw [sum_range_succ, show len (koszul E S.form g (m + 1)) = _ from len_of_exact e, ← ih,
        sum_congr rfl fun p h => by rw [Nat.succ_sub (mem_range_succ_iff.1 h), pow_succ]]
      simp [-len_biproduct]
  rw [← le_antisymm ((rank_le_tgt (koszulD E S.form g (Fintype.card σ))).trans (by rw [l]; simp)) (rank_nonneg _), ← s, fwdDiff_iter_eq_sum_shift]
  simp only [l]; simp [mul_assoc]

variable [X.Projective] (E) [E.IsRegular]

private theorem exists_hilbert : ∃ P, X.IsHilbert (fun a => len (E.obj a)) P ∧ (∀ g, E.el.Good g → P g = len (E.obj g)) ∧
    ∀ {σ : Type} [Fintype σ] [LinearOrder σ] (S : X.System σ), (fwdDiff S.deg)^[Fintype.card σ] P = 0 := by
  obtain ⟨h, hh, gen⟩ := X.exists_polarises_generated
  have z {σ : Type} [Fintype σ] [LinearOrder σ] (S : X.System σ) : OnRays h ((fwdDiff S.deg)^[Fintype.card σ] fun a => len (E.obj a)) 0 :=
    eventually_large.1 (((Set.finite_Iic _).eventually_all.2 fun j _ => (tendsto_add_large (j • S.deg)).eventually E.isRegular).mono
      fun _ => iterate_len S) h hh
  obtain ⟨_, S, rfl⟩ := gen.system
  obtain ⟨P, p, e⟩ := exists_onRays (z S)
  have d {σ : Type} [Fintype σ] [LinearOrder σ] (S' : X.System σ) : (fwdDiff S'.deg)^[Fintype.card σ] P = 0 := funext fun g =>
    Hilbert.eq_of_ray (n := 0) (by rw [iterate_eq, iterate_eq, shifts_comm, ← iterate_eq (P := P), p, map_zero]) rfl
      (EventuallyEq.trans (e.iterate _ _ g) (z S' g))
  have good g (c : E.el.Good g) : P g = len (E.obj g) := by
    obtain ⟨N, H⟩ := eventually_atTop.1 ((e g).and (eventually_large.1 E.isRegular _ hh g))
    obtain ⟨n, S', q⟩ := (gen.nsmul N).system
    replace H j := H ((j + 1) * N) (by nlinarith)
    simp only [mul_smul, ← q] at H
    have := iterate_len (E := E) (g := g) S' (by rintro (_ | j) _; exacts [by simpa, (H j).2])
    simpa [sub_eq_zero] using abs_le_of_iterate (P := P - fun a => len (E.obj a)) (g := g)
      (by rw [iterate_eq, map_sub, ← iterate_eq, ← iterate_eq, d S', Pi.sub_apply, this]; simp) le_rfl fun j _ => by simp [(H j).1]
  refine ⟨P, ⟨polynomial_of_directions fun g => ?_, E.isRegular.mono good⟩, good, d⟩
  obtain ⟨a, b, _, x, _, y, rfl⟩ := hh.ample.exists_sub g
  obtain ⟨_, A, rfl⟩ := x.system
  obtain ⟨_, B, rfl⟩ := y.system
  exact ⟨_, _, _, rfl, iterate_of_le (d A) (le_max_left ..), iterate_of_le (d B) (le_max_right ..)⟩

theorem isHilbert : X.IsHilbert (fun a => len (E.obj a)) E.euler := Classical.epsilon_spec ((exists_hilbert E).imp fun _ => And.left)

theorem iterate_euler (S : X.System σ) : (fwdDiff S.deg)^[Fintype.card σ] E.euler = 0 := by
  obtain ⟨P, H, _, d⟩ := exists_hilbert E
  rw [euler, H.hilbert_eq, d]

variable {E}

theorem euler_of_good (c : E.el.Good g) : E.euler g = len (E.obj g) := by
  obtain ⟨P, H, e, _⟩ := exists_hilbert E
  rw [euler, H.hilbert_eq, e g c]

theorem euler_congr [F.IsRegular] (u : E ⟶ F) (i : X.IsoOn .univ u.el.hom) : E.euler = F.euler := hilbert_congr <| by
  filter_upwards [E.isRegular, F.isRegular] with a x y
  have := isIso_app_of_good i x y
  exact len_congr (asIso (u.app a))

variable {e : E ⟶ E} (i : e ≫ e = e)
include i

omit [X.Projective] [SemiLength C] in
theorem isRegular_image : IsRegular (Limits.image e) := ⟨E.isRegular.mono fun _ => good_image i⟩

theorem isHilbert_rank : X.IsHilbert (fun a => rank (e.app a)) (X.hilbert fun a => rank (e.app a)) := by
  have := isRegular_image i; simpa only [euler, len_image_obj] using isHilbert (Limits.image e)

theorem iterate_hilbert_rank (S : X.System σ) : (fwdDiff S.deg)^[Fintype.card σ] (X.hilbert fun a => rank (e.app a)) = 0 := by
  have := isRegular_image i; simpa only [euler, len_image_obj] using iterate_euler (Limits.image e) S

theorem hilbert_rank_of_good (c : E.el.Good g) : X.hilbert (fun a => rank (e.app a)) g = rank (e.app g) := by
  have := isRegular_image i; simpa only [euler, len_image_obj] using euler_of_good (good_image i c)

end GrMod
end
end RamanujanBound
