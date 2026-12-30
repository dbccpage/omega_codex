import Gln.GaussianModel.Ramanujan.Laminations.Theta.Extension
import Gln.GaussianModel.Ramanujan.Sheaf.ColouringOnPieces

namespace RamanujanBound.Variety.Covering

open CategoryTheory GrMod Filter

variable {k : Type} [Field k] {X : Variety k} [X.Projective] {Γ : Type} [Group Γ] {C : X.Covering Γ} {D : Type} [SmallCategory D] [Abelian D]
  {E : X.Sheaf D} [r : E.RegularNear C.Z]

instance (Q : C.Patch) : (E.tensor (X.O.quot Q.J)).IsRegular := r.out _ (Q.T.cyclic Q.J Q.base).supp_subset

instance (n : ℕ) : (E.tensor (X.O.quot (C.I ^ n))).IsRegular := r.out _ fun x h => x.isPrime.le_of_pow_le (supp_quot_ring.le h)

theorem Patch.exists_inf (Q Q' : C.Patch) (z : X.Point) : ∃ (P : C.Patch) (γ : Γ), P.T ≤ Q.T ∧ P.T ≤ γ • Q'.T ∧ Q.J ⊔ Q'.J ≤ P.J ∧
    ∃ t : X.Form, t.val ∉ z.ideal ∧ ∀ a ∈ P.J, t.val * a ∈ Q.J ⊔ Q'.J := by
  obtain ⟨J, _, l, ass, t⟩ := z.exists_primary_part (Q.J ⊔ Q'.J)
  have sheet (Q : C.Patch) : ∃ α, ∀ x ≤ z, Q.J ≤ x.ideal → (x, α * (C.move x z)⁻¹) ∈ Q.T.pts := by
    by_cases h : Q.J ≤ z.ideal
    · refine (Q.base h).imp fun α h x l m => ?_
      obtain ⟨δ, m⟩ := Q.base m
      rwa [Q.T.unique h (Q.T.spec m l), mul_inv_cancel_right]
    · exact ⟨1, fun x l m => (h (m.trans l)).elim⟩
  obtain ⟨α, h⟩ := sheet Q
  obtain ⟨β, h'⟩ := sheet Q'
  refine ⟨⟨Q.T ⊓ (α * β⁻¹) • Q'.T, J, fun y hy => ?_⟩, _, inf_le_left, inf_le_right, l, t⟩
  obtain ⟨x, a, le⟩ := (X.O.quot J).exists_associatedPoint_le (x := y) (supp_quot_ring.ge hy)
  have := sup_le_iff.1 (l.trans (supp_quot_ring.le (associatedPoints_subset_supp a)))
  exact ⟨_, Piece.spec _ ⟨h x (ass x a) this.1, by simpa [mul_assoc] using h' x (ass x a) this.2⟩ le⟩

theorem Patch.eventually_injective (Q : C.Patch) : ∀ᶠ n in atTop, Function.Injective (E.secLin (shrink (le_sup_left : Q.J ≤ Q.J ⊔ C.I ^ n)).hom) := by
  obtain ⟨N, h⟩ := Mod.exists_pow_le_annihilator _ (IsNoetherian.noetherian C.I) (Q.T.cyclic Q.J Q.base).supp_subset
  rw [mul_pow] at h
  refine (eventually_ge_atTop N).mono fun n l a b e => (GrMod.saturated _ .univ).eq fun x _ => ?_
  obtain ⟨s, i, o⟩ := exists_form (I := X.irr ^ N) (J := x.ideal) fun l => x.relevant (Ideal.IsPrime.le_of_pow_le l)
  obtain ⟨u, hu⟩ := (cyclic_quot (Q.J ⊔ C.I ^ n)).exists_lin (s.val • Submodule.Quotient.mk 1 : X.O.quot Q.J) fun a m => by
    obtain ⟨a, ha, b, hb, rfl⟩ := Submodule.mem_sup.1 m
    rw [smul_smul, (cyclic_quot _).ker, add_mul]
    exact add_mem (Q.J.mul_mem_right _ ha) (Ideal.annihilator_quotient.le (h (Ideal.mul_mem_mul (Ideal.pow_le_pow_right l hb) i)))
  have := r.out (X.O.quot (Q.J ⊔ C.I ^ n)) fun x h => Q.T.base_subset (Q.base (le_sup_left.trans (α := Ideal X.A) (supp_quot_ring.le h)))
  have : u ∘ₗ (shrink le_sup_left).hom = s.val • (.id : X.O.quot Q.J →ₗ[X.A] _) := (cyclic_quot Q.J).ext hu
  have := congrArg (E.secLin (V := X.O.quot Q.J) (V' := X.O.quot Q.J)) this
  rw [secLin_comp, secLin_smul, secLin_id] at this
  exact ⟨s, o, congr($this a).symm.trans ((congrArg (E.secLin u) e).trans congr($this b))⟩

variable {m : ∀ Q : C.Patch, (E.sec (X.O.quot Q.J)).el}
  (h : ∀ (Q Q' : C.Patch) (γ : Γ), Q'.T ≤ γ • Q.T → ∀ l : Q.J ≤ Q'.J, E.secLin (shrink l).hom (m Q) = m Q')
include h

theorem secLin_patch {Q Q' : C.Patch} {V : X.Mod} [Module.Finite X.A V] [HasSat .univ (E.tensor V)] {u : X.O.quot Q.J →ₗ[X.A] V}
    {u' : X.O.quot Q'.J →ₗ[X.A] V} (e : u (Submodule.Quotient.mk 1) = u' (Submodule.Quotient.mk 1)) : E.secLin u (m Q) = E.secLin u' (m Q') := by
  refine (GrMod.saturated _ .univ).eq fun z _ => ?_
  obtain ⟨P, γ, a, b, l, t, o, H⟩ := Q.exists_inf Q' z
  obtain ⟨w, hw⟩ := (cyclic_quot P.J).exists_lin (t.val • u (Submodule.Quotient.mk 1)) fun a m => by
    obtain ⟨x, hx, y, hy, c⟩ := Submodule.mem_sup.1 (H a m)
    rw [smul_smul, mul_comm, ← c, add_smul, ← map_smul, (cyclic_quot _).ker.2 hx, e, ← map_smul, (cyclic_quot _).ker.2 hy, map_zero, map_zero, add_zero]
  have (Q : C.Patch) (γ : Γ) (a : P.T ≤ γ • Q.T) (l : Q.J ≤ P.J) (v : X.O.quot Q.J →ₗ[X.A] V)
      (e : w (Submodule.Quotient.mk 1) = t.val • v (Submodule.Quotient.mk 1)) : t.val • E.secLin v (m Q) = E.secLin w (m P) := by
    rw [← h Q P γ a l, ← LinearMap.comp_apply, ← secLin_comp, (cyclic_quot Q.J).ext (v := w ∘ₗ (shrink l).hom) (w := t.val • v) e, secLin_smul]; rfl
  exact ⟨t, o, (this Q 1 (by simpa) (le_sup_left.trans l) u hw).trans (this Q' γ b (le_sup_right.trans l) u' (e ▸ hw)).symm⟩

theorem exists_thickening [C.Small] {b : X.G} (d : ∀ Q, m Q ∈ (E.sec (X.O.quot Q.J)).el.deg b) (n : ℕ) :
    ∃ t ∈ (E.sec (X.O.quot (C.I ^ n))).el.deg b, ∀ (Q : C.Patch) (l : C.I ^ n ≤ Q.J), E.secLin (shrink l).hom t = m Q := by
  have (y : X.Point) : ∃ (Q : C.Patch) (t : X.Form), t.val ∉ y.ideal ∧
      ∃ u : X.O.quot Q.J →ₗ[X.A] X.O.quot (C.I ^ n), u (Submodule.Quotient.mk 1) = t.val • Submodule.Quotient.mk 1 := by
    obtain ⟨T, a⟩ := Small.out (C := C) y 1
    obtain ⟨J, _, base, -, t, o, H⟩ := a.exists_ideal n
    exact ⟨⟨T, J, base⟩, t, o, (cyclic_quot J).exists_lin _ fun a m => by rw [smul_smul, (cyclic_quot _).ker, mul_comm]; exact H a m⟩
  choose Q t o u e using this
  obtain ⟨x, hx⟩ := (GrMod.saturated (E.tensor (X.O.quot (C.I ^ n))) .univ).glue' t (fun y => E.secLin (u y) (m (Q y))) (fun y _ => ⟨y, o y⟩) fun y z => by
    have := secLin_patch h (u := (t y).val • u z) (u' := (t z).val • u y) (by simp only [LinearMap.smul_apply, e, smul_comm (t y).val])
    rwa [secLin_smul, secLin_smul] at this
  refine ⟨x, (GrMod.saturated _ .univ).mem_deg fun y _ => ⟨t y, o y, ?_⟩, fun P l => (GrMod.saturated _ .univ).eq fun y _ => ⟨t y, o y, ?_⟩⟩
  · rw [hx, add_comm]
    exact E.secLin_mem ((cyclic_quot _).mem_homDeg (e y ▸ Mod.smul_mem' _ (t y).mem (cyclic_quot _).mem)) _ _ (d _)
  · rw [← map_smul, hx, ← LinearMap.comp_apply, ← secLin_comp,
      secLin_patch h (u' := (t y).val • .id) (Q' := P) (by rw [LinearMap.comp_apply, e, map_smul]; rfl), secLin_smul, secLin_id]; rfl

end RamanujanBound.Variety.Covering
