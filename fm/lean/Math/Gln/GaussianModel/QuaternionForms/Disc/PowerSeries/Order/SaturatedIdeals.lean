import Gln.GaussianModel.QuaternionForms.Rings.Weierstrass.Main
import Gln.GaussianModel.QuaternionForms.Rings.PowerSeries.Main
import Gln.GaussianModel.QuaternionForms.Length.Theorems
import Gln.GaussianModel.QuaternionForms.ValuedField.Main

noncomputable section
namespace QuaternionForms.SeriesOrder
open GaussianFoundations.Laurent Set Function MulOpposite

section
open Gauge.Build (up Down)
variable {A Z M κ : Type} [NRing A] [Ring Z] [Fintype κ] [AddCommGroup M] [Module Aᵐᵒᵖ M] {C : A →+* Z} {I : RIdeal Z} {e : κ → A} {ι : κ → Z}

theorem basis_copy [MulSemiringAction 𝔖 Z] (h : IsBasisMod C I e ι) (g : 𝔖) (c : ∀ (g : 𝔖) a, g • C a = C (g • a)) :
    IsBasisMod C (g • I) (fun i => g • e i) fun i => g • ι i where
  idem i := by rw [← smul_mul', h.idem]
  mul i := by rw [← c, ← smul_mul', h.mul]
  span f := let ⟨r, m⟩ := h.span (g⁻¹ • f); ⟨g • r, by simpa [RIdeal.mem_copy, smul_sub, Finset.smul_sum, c] using m⟩
  free r m i := by simpa using congrArg (g • ·) (h.free (g⁻¹ • r) (by simpa [RIdeal.mem_copy, Finset.smul_sum, c] using m) i)

def remLin (h : IsBasisMod C I e ι) : Down C.op Z →ₗ[Aᵐᵒᵖ] κ → A := ⟨h.rem.toAddHom, fun a f => funext (h.rem_mul f a.unop)⟩

theorem ker_remLin (h : IsBasisMod C I e ι) : (remLin h).ker = I.comap (up C.op) := Submodule.ext fun _ => h.rem_eq_zero

variable [HasRank A]

variable (C I) in
def Sat : Prop := Saturated (I.comap (up C.op))

namespace Sat

theorem closed (s : Sat C I) : (Rk.along C).Closed I := fun _ h _ m => s h m

theorem iInf {α : Sort*} {I : α → RIdeal Z} (s : ∀ i, Sat C (I i)) : Sat C (⨅ i, I i) := by
  rw [Sat, Submodule.comap_iInf]; exact Gauge.Closed.iInf s

theorem colon (s : Sat C I) (u : Z) : Sat C (I.colon u) :=
  Gauge.Closed.comap s (⟨(AddMonoidHom.mulLeft u).toAddHom, fun _ f => (mul_assoc u f _).symm⟩ : Down C.op Z →ₗ[Aᵐᵒᵖ] Down C.op Z)

theorem pull (s : Sat C I) : Saturated (I.pull C) :=
  Gauge.Closed.comap s (⟨⟨C, map_add C⟩, fun a b => map_mul C b a.unop⟩ : A →ₗ[Aᵐᵒᵖ] Down C.op Z)

variable [Bezout A]

theorem of_basis (h : IsBasisMod C I e ι) : Sat C I := by rw [Sat, ← ker_remLin h]; exact saturated_bot_pi.comap _

theorem exists_idem (s : Sat C I) {u : Z} (o : ∀ f, ∃ a, f - u * C a ∈ I) :
    ∃ q, q * q = q ∧ Rk.along C ⊤ I = .ofReal (rkOf q) ∧ ∀ a, u * C a ∈ I ↔ q * a = 0 := by
  obtain ⟨p, i, h⟩ := saturated_iff_img.1 (s.colon u).pull
  have t : img u ⊔ I = ⊤ := RIdeal.eq_top_iff.2 (let ⟨_, m⟩ := o 1; mem_img_sup.2 ⟨_, m⟩)
  refine ⟨1 - p, IsIdempotentElem.one_sub i, ?_, fun a => ?_⟩
  · rw [← t, Gauge.sup_self, Gauge.img_left, Gauge.along_eq_pull _ le_top fun f _ => by simpa [mul_sub] using o (u * f), h, rkOf_one_sub i]
    exact Rk_top_img p
  · rw [one_sub_mul, sub_eq_zero, eq_comm, ← mem_img_idem i, ← h]; rfl

end Sat

variable [Bezout A]

theorem exists_free (h : IsBasisMod C I e ι) (r : Rk.along C ⊤ I = 1) : ∃ u, (∀ f, ∃ a, f - u * C a ∈ I) ∧ ∀ a, u * C a ∈ I → a = 0 := by
  replace r : Rk (remLin h).range ⊥ = 1 := by rw [Gauge.range_left, Submodule.comap_bot, ker_remLin]; exact r
  have g : (remLin h).range = (Mx.lin (h.matrix 1)).range := by
    have k (r) := h.rem_mul_sum 1 r
    simp only [one_mul] at k
    exact le_antisymm (fun _ ⟨f, m⟩ => ⟨_, ((h.rem_congr (h.sub_rem f)).trans (k _)).symm.trans m⟩) fun _ ⟨r, m⟩ => ⟨_, (k r).trans m⟩
  obtain ⟨x, k⟩ := exists_eq_span (X := (remLin h).range) (g ▸ Submodule.fg_range _) saturated_bot_pi r.le
  obtain ⟨u, rfl⟩ : ∃ u, h.rem u = x := k.ge (Submodule.mem_span_singleton_self x)
  have l (a) : h.rem (u * C a) = op a • h.rem u := funext (h.rem_mul u a)
  refine ⟨u, fun f => ?_, fun a m => rkOf_eq_zero.1 (le_antisymm ?_ (rkOf_nonneg a))⟩
  · obtain ⟨a, p⟩ := Submodule.mem_span_singleton.1 (k.le ⟨f, rfl⟩)
    exact ⟨a.unop, by rw [← h.rem_eq_zero, map_sub, l, sub_eq_zero]; exact p.symm⟩
  · simpa [← k, r] using Bezout.Rk_span_le (Y := ⊥) ((l a).symm.trans (h.rem_eq_zero.2 m))

theorem exists_basis [IsLat A M] (j : Z →+ M) (m : ∀ f a, j (f * C a) = op a • j f) (o : Surjective j) (k : ∀ f, f ∈ I ↔ j f = 0) :
    ∃ (n : ℕ) (e : Fin n → A) (b : Fin n → Z), IsBasisMod C I e b := by
  obtain ⟨n, p, i, ⟨φ⟩⟩ := (Bezout.eventually_equiv (saturated_bot (A := A) (M := M))).exists
  choose b h using fun l => (φ.surjective.comp o) (Pi.single l ((img p).mkQ 1))
  have q : (1 - p) * (1 - p) = 1 - p := IsIdempotentElem.one_sub i
  have w (r : Fin n → A) (l) : φ (j (∑ l, b l * C (1 - p) * C (r l))) l = (img p).mkQ (r l) := by
    simp only [comp_apply] at h
    simp only [map_sum, m, map_smul, h, Finset.sum_apply, Pi.smul_apply, Pi.single_apply, smul_ite, smul_zero, Finset.sum_ite_eq, Finset.mem_univ, ite_true]
    exact (Submodule.Quotient.eq _).2 (by simp [sub_mul])
  refine ⟨n, fun _ => 1 - p, fun l => b l * C (1 - p), fun _ => q, fun _ => by rw [mul_assoc, ← map_mul, q], fun f => ?_, fun r z l => ?_⟩
  · choose r e using fun l => (img p).mkQ_surjective (φ (j f) l)
    exact ⟨r, by rw [k, map_sub, sub_eq_zero]; exact φ.injective (funext fun l => by rw [w, e])⟩
  · have := w r l
    rw [(k _).1 z, map_zero] at this
    rw [one_sub_mul, (mem_img_idem i).1 ((Submodule.Quotient.mk_eq_zero _).1 this.symm), sub_self]

end

open PowerSeries (X C coeff)
open scoped PowerSeries unitInterval
variable {k : Type} [OpField k] {e f : k}

theorem Sat.exists_img {J : RIdeal k⟦X⟧} (s : Sat C J) {n : ℕ} (m : X ^ n ∈ J) : ∃ f, img f = J := by
  induction n generalizing J with
  | zero => exact ⟨1, by rw [img_one, eq_comm, RIdeal.eq_top_iff]; simpa using m⟩
  | succ n i => ?_
  obtain ⟨η, h⟩ := i (s.colon X) (by simpa [pow_succ'] using m)
  have c (f : k⟦X⟧) := (PowerSeries.commute_X f).eq
  have x (t) : η * (X * t) ∈ J := by rw [← mul_assoc, c]; exact RIdeal.mul_mem (RIdeal.mem_colon.1 (h.le (self_mem_img η))) t
  have t (f : k⟦X⟧) : ∃ a t, f = C a + X * t := ⟨_, _, by simpa only [Series.tail_zero] using Series.tail_eq 0 f⟩
  obtain ⟨q, i, -, z⟩ := (s.colon η).exists_idem (u := 1) fun f => (t f).imp fun a ⟨_, e⟩ => by simp [e, x]
  simp only [one_mul, RIdeal.mem_colon] at z
  have d (a) : (C (1 - q) + X * C q) * C a = C (a - q * a) + X * C (q * a) := by simp [add_mul, sub_mul, mul_assoc]
  have u (a) (o : q * a = 0) : C (1 - q) + X * C q ∣ C a := ⟨C a, by rw [d]; simp [o]⟩
  have o : q * (1 - q) = 0 := by simp [mul_sub, i]
  refine ⟨η * (C (1 - q) + X * C q), le_antisymm (by rw [img_le, mul_add]; exact add_mem ((z _).2 o) (x _)) fun f m => ?_⟩
  obtain ⟨f, rfl⟩ := mem_img.1 (h.ge (show X * f ∈ J from c f ▸ RIdeal.mul_mem m X))
  obtain ⟨a, f, rfl⟩ := t f
  refine mem_img.2 (mul_dvd_mul_left _ ((u a ((z a).1 (by simpa [mul_add] using sub_mem m (x f)))).add (Dvd.dvd.mul_right ?_ f)))
  convert ((u _ o).mul_right X).add (Dvd.intro _ (d q)) using 1
  rw [c]; simp [i, mul_sub]

theorem rank_sub_part (i : e * e = e) (j : f * f = f) (l : e * f = f) (r : f * e = f) : ‖e - f‖ = ‖e‖ - ‖f‖ := by
  rw [← rank_one_sub_mul j l, one_sub_mul, r]

theorem exists_projection {γ : k} (i : e * e = e) (j : f * f = f) (l : ‖e‖ ≤ ‖e * γ * f‖) (r : ‖f‖ ≤ ‖e * γ * f‖) :
    ∃ p, p * e = p ∧ e * p = e ∧ p * (γ * f) = γ * f ∧ γ * f ∣ p := by
  have a : e * (e * γ * f) = e * γ * f := by simp [← mul_assoc, i]
  have b : e * γ * f * f = e * γ * f := by simp [mul_assoc, j]
  generalize d : e * γ * f = x at *
  obtain ⟨y, h⟩ := OpField.regular x
  have eq {e f : k} (i j l r) (o : ‖e‖ ≤ ‖f‖) : e = f := sub_eq_zero.1 (norm_le_zero_iff.1 (by rw [rank_sub_part i j l r]; linarith))
  have p : e = x * y * e := eq i (by grind) (by grind) (by grind) (l.trans (by simpa [mul_assoc _ e, a, h] using rank_mul_le_left (x * y * e) x))
  have q : f = f * y * x := eq j (by grind) (by grind) (by grind) (r.trans (by simpa [← mul_assoc, b, h] using rank_mul_le_right x (f * y * x)))
  refine ⟨γ * f * y * e, by rw [mul_assoc, i], by simp [← mul_assoc, d, ← p], ?_, _, mul_assoc ..⟩
  conv_rhs => rw [q, ← d]
  simp [mul_assoc]

theorem exists_flag (q : I → k) (n : ∀ s t, s ≤ t → q s * q t = q s) (r : ∀ s, ‖q s‖ = s) :
    ∃ p : I → k, Continuous p ∧ (∀ s t, p s * p t = p (min s t)) ∧ ∀ s, ‖p s‖ = s ∧ p s * q s = p s ∧ q s * p s = q s := by
  obtain ⟨e, m, w⟩ : ∃ e : I → k, (∀ s t, s ≤ t → e t * e s = e s) ∧ ∀ s, ‖e s‖ = s :=
    ⟨fun s => 1 - q (σ s), fun s t l => by simp [sub_mul, mul_sub, n (σ t) (σ s) (by simpa)], fun s => by simp [rank_one_sub (n _ _ le_rfl), r]⟩
  have c : {s : I | s.1 ∈ range Rat.cast}.Countable := (countable_range _).preimage Subtype.val_injective
  obtain ⟨γ, g⟩ := NHom.Serves.exists_generic (c := .id k) OpField.swaps ((c.image q).union (c.image e))
  have big (s : I) : s ≤ ‖q s * γ * e s‖ := not_lt.1 fun l => by
    obtain ⟨t, a, b⟩ := exists_rat_btwn l
    let u : I := ⟨t, (norm_nonneg _).trans a.le, b.le.trans s.2.2⟩
    have h : ‖q u * γ * e u‖ = _ := (g.mono (pair_subset (.inl ⟨u, ⟨t, rfl⟩, rfl⟩) (.inr ⟨u, ⟨t, rfl⟩, rfl⟩))).rank_mul
    have := rank_mul_le_mid (q u) (q s * γ * e s) (e u)
    rw [← mul_assoc, ← mul_assoc, n u s b.le, mul_assoc, m u s b.le, h, r, w, min_self] at this
    exact a.not_ge this
  choose p a b c d using fun s => exists_projection (n s s le_rfl) (m s s le_rfl) ((r s).trans_le (big s)) ((w s).trans_le (big s))
  have rk (s) : ‖p s‖ = s := r s ▸ le_antisymm (by simpa [a] using rank_mul_le_right (p s) (q s)) (by simpa [b] using rank_mul_le_right (q s) (p s))
  have mul (s t) : p s * p t = p (min s t) := by
    obtain l | l := le_total s t
    · rw [min_eq_left l, ← a s, ← n s t l]; simp only [mul_assoc, b]
    · obtain ⟨y, h⟩ := d t
      rw [min_eq_right l, h, ← m t s l, ← mul_assoc γ, ← mul_assoc, ← mul_assoc, c]
  refine ⟨p, (Isometry.of_dist_eq fun s t => ?_).continuous, mul, fun s => ⟨rk s, a s, b s⟩⟩
  wlog l : t ≤ s generalizing s t
  · rw [dist_comm, this t s (le_of_not_ge l), dist_comm]
  rw [dist_eq_norm, rank_sub_part, rk, rk, Subtype.dist_eq, Real.dist_eq, abs_of_nonneg] <;> simp [mul, l]

end QuaternionForms.SeriesOrder
