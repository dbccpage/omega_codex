import Gln.GaussianModel.SteinbergRankThree.ArithmeticGroup.SteinbergFormLemmas
import Gln.GaussianModel.SteinbergRankThree.Statement

noncomputable section

namespace SteinbergRankThree.Forms

open NumberField IsDedekindDomain GaussianFoundations.Ideles Matrix MulAction Statement

theorem hecke_equiv {H L : Type} [Group H] [Group L] {K : Subgroup H} {I : Subgroup L} (θ : H ≃* L) (h : ∀ k, θ k ∈ I ↔ k ∈ K) {φ : L → ℂ}
    (i : ∀ s, ∀ k ∈ I, φ (s * k) = φ s) (g m) : hecke I (θ m) (fun x => φ (g * x)) = hecke K m fun x => φ (g * θ x) := by
  let q : H ⧸ K ≃ L ⧸ I := Quotient.congr θ.toEquiv fun a b => by simp [QuotientGroup.leftRel_apply, ← h]
  have e (x : H) : q x = θ x := rfl
  refine (finsum_mem_eq_of_bijOn q ⟨?_, q.injective.injOn, ?_⟩ fun c _ => ?_).symm
  · rintro _ ⟨k, rfl⟩; exact ⟨⟨θ k, (h k).2 k.2⟩, congrArg QuotientGroup.mk (map_mul θ k.1 m).symm⟩
  · rintro _ ⟨⟨k, l⟩, rfl⟩
    obtain ⟨k, rfl⟩ := θ.surjective k
    exact ⟨_, ⟨⟨k, (h k).1 l⟩, rfl⟩, congrArg QuotientGroup.mk (map_mul θ k m)⟩
  · obtain ⟨k, o⟩ := QuotientGroup.mk_out_eq_mul I (θ c.out)
    rw [← e, QuotientGroup.out_eq'] at o
    simp only [o, ← mul_assoc, i _ _ k.2]

variable {p : ℕ} [Fact p.Prime] {k : GL (Fin 3) ℚ_[p]}

variable (p) in
def flipAt : GL (Fin 3) ℚ_[p] := .mkOfDetNeZero !![0, 1, 0; 1, 0, 0; 0, 0, 1] (by simp [det_fin_three])

theorem val_flipAt : (flipAt p).1 = !![0, 1, 0; 1, 0, 0; 0, 0, 1] := rfl
theorem val_adjacentAt (a) : (adjacentAt p a).toGL.1 = !![0, 1, 0; -1, (a : ℚ_[p]), 0; 0, 0, 1] := rfl

theorem val_adjacentAt_inv (a) : (adjacentAt p a).toGL⁻¹.1 = !![(a : ℚ_[p]), -1, 0; 1, 0, 0; 0, 0, 1] :=
  Units.inv_eq_of_mul_eq_one_right (by rw [val_adjacentAt]; simp [one_fin_three])

theorem flipAt_mem : flipAt p ∈ maximalAt p := by simp [mem_maximalAt, val_flipAt, Fin.forall_fin_succ, det_fin_three]

theorem adjacentAt_mem (a) : (adjacentAt p a).toGL ∈ maximalAt p := by
  rw [mem_maximalAt, val_adjacentAt]; simp [Fin.forall_fin_succ, det_fin_three, IsUltrametricDist.norm_natCast_le_one]

theorem norm_lt_iff_toZMod (x : ℤ_[p]) : ‖x.1‖ < 1 ↔ x.toZMod = 0 := by
  rw [← RingHom.mem_ker, PadicInt.ker_toZMod]; exact PadicInt.mem_nonunits.symm

theorem exists_adjacent (h : k ∈ iwahoriAt p) : ∃ a < p, (adjacentAt p a).toGL⁻¹ * (k * flipAt p) ∈ iwahoriAt p := by
  obtain ⟨⟨m, e⟩, t⟩ := mem_iwahoriAt.1 h
  have v i j : k.1 i j = (m.1 i j).1 := by rw [← e]; rfl
  simp only [v, norm_lt_iff_toZMod] at t
  have z : (m.1 0 0).toZMod ≠ 0 := fun z => (((isUnit_iff_isUnit_det _).1 m.isUnit).map PadicInt.toZMod).ne_zero <| by
    rw [det_fin_three]; simp [z, t 0 1, t 0 2]
  obtain ⟨a, l, c⟩ : ∃ a < p, a * (m.1 0 0).toZMod = (m.1 1 0).toZMod := ⟨((m.1 1 0).toZMod / (m.1 0 0).toZMod).val, ZMod.val_lt _, by simp [z]⟩
  refine ⟨a, l, mem_iwahoriAt.2 ⟨mul_mem (inv_mem (adjacentAt_mem a)) (mul_mem (iwahoriAt_le h) flipAt_mem), ?_⟩⟩
  have x := (norm_lt_iff_toZMod (p := p) (a * m.1 0 0 + -m.1 1 0)).2 (by simp [c])
  have y := (norm_lt_iff_toZMod (p := p) (a * m.1 0 2 + -m.1 1 2)).2 (by simp [t 0 2, t 1 2])
  rw [Units.val_mul, Units.val_mul, val_adjacentAt_inv, val_flipAt]
  simp only [Matrix.mul_apply, Fin.sum_univ_three]
  simpa [Fin.forall_fin_succ, v] using And.intro (And.intro x y) ((norm_lt_iff_toZMod _).2 (t 0 2 (by decide)))

theorem bijOn_adjacentAt : Set.BijOn (fun a => ((adjacentAt p a).toGL : _ ⧸ iwahoriAt p)) (Finset.range p) (orbit (iwahoriAt p) (flipAt p : _ ⧸ iwahoriAt p)) := by
  refine bijOn_orbit (fun a _ => ⟨(adjacentAt p a).toGL * flipAt p, mem_iwahoriAt.2 ⟨mul_mem (adjacentAt_mem a) flipAt_mem, ?_⟩, ?_⟩) (fun a l b m h => ?_)
    fun k h => by simpa only [Finset.mem_range] using exists_adjacent h
  · rw [Units.val_mul, val_adjacentAt, val_flipAt]; simp [Fin.forall_fin_succ]
  · rw [mul_assoc, show flipAt p * flipAt p = 1 from Units.ext (by simp [val_flipAt, one_fin_three])]; simp
  · have := (mem_iwahoriAt.1 h).2 0 1 (by decide)
    rw [Units.val_mul, val_adjacentAt_inv, val_adjacentAt] at this
    have := (norm_lt_iff_toZMod (p := p) (a - b)).1 (by simpa [sub_eq_add_neg] using this)
    simpa [sub_eq_zero, ZMod.natCast_eq_natCast_iff', Nat.mod_eq_of_lt (Finset.mem_range.1 l), Nat.mod_eq_of_lt (Finset.mem_range.1 m)] using this

structure IsCochain (f : GL (Fin 3) ℚ_[p] → ℂ) : Prop where
  iwahori (s) : ∀ k ∈ iwahoriAt p, f (s * k) = f s
  sum (s) : ∀ n < 3, f (s * rotationAt p ^ n) + ∑ a ∈ Finset.range p, f (s * (adjacentAt p a).toGL * rotationAt p ^ n) = 0

theorem conj_pow_mem (n : ℕ) : (rotationAt p ^ n)⁻¹ * k * rotationAt p ^ n ∈ iwahoriAt p ↔ k ∈ iwahoriAt p :=
  (Subgroup.mem_normalizer_iff''.1 (pow_mem rotationAt_mem_normalizer n) k).symm

theorem IsCochain.twist {f : GL (Fin 3) ℚ_[p] → ℂ} (h : IsCochain f) (χ : ℝ → ℂ) : IsCochain fun s => χ ‖s.1.det‖ * f s where
  iwahori s k m := by rw [h.iwahori s k m]; simp [(mem_maximalAt.1 (iwahoriAt_le m)).2]
  sum s n l := by simp [← Finset.mul_sum, ← mul_add, h.sum s n l]

theorem IsCochain.average {f : GL (Fin 3) ℚ_[p] → ℂ} (h : IsCochain f) (c : ∀ s, f (s * rotationAt p ^ 3) = f s) :
    IsHarmonic fun s => f s + f (s * rotationAt p) + f (s * rotationAt p ^ 2) where
  iwahori s k m := by
    have a (n : ℕ) : f (s * k * rotationAt p ^ n) = f (s * rotationAt p ^ n) := by
      rw [← h.iwahori (s * rotationAt p ^ n) _ ((conj_pow_mem n).2 m)]; group
    rw [a 2, h.iwahori s k m, ← pow_one (rotationAt p), a 1]
  rotation s := by rw [mul_assoc, mul_assoc, ← pow_two, ← pow_succ', c]; ring
  sum s := by
    have a := h.sum s 0 (by simp)
    have b := h.sum s 1 (by simp)
    simp only [Finset.sum_add_distrib, pow_zero, pow_one, mul_one] at a b ⊢
    linear_combination a + b + h.sum s 2 (by simp)

variable (p) in
def reverseAt : GL (Fin 3) ℚ_[p] := ⟨!![0, 0, 1; 0, 1, 0; 1, 0, 0], !![0, 0, 1; 0, 1, 0; 1, 0, 0], by simp [one_fin_three], by simp [one_fin_three]⟩

theorem conj_reverseAt (i j) : (MulAut.conj (reverseAt p) k).1 i j = k.1 i.rev j.rev := by
  show (!![0, 0, 1; 0, 1, 0; 1, 0, 0] * k.1 * !![0, 0, 1; 0, 1, 0; 1, 0, 0] : M3 ℚ_[p]) i j = _
  simp only [Matrix.mul_apply, Fin.sum_univ_three]
  fin_cases i <;> fin_cases j <;> simp

theorem reverseAt_mem : reverseAt p ∈ maximalAt p := by simp [mem_maximalAt, reverseAt, Fin.forall_fin_succ, det_fin_three]

variable {E : Type} [Field E] [NumberField E] {v : Place E} {ψ : ℚ_[p] ≃+* v.adicCompletion E}

variable (ψ) in
def glEquiv : GL (Fin 3) ℚ_[p] ≃* GL (Fin 3) (v.adicCompletion E) := Units.mapEquiv ψ.mapMatrix.toMulEquiv

theorem glEquiv_apply (i j) : (glEquiv ψ k).1 i j = ψ (k.1 i j) := rfl

variable (iso : ∀ x, ‖ψ x‖ = ‖x‖)
include iso

theorem pnorm_eq : pnorm v = p := by
  have a := (norm_lt_one_iff (y := ψ p)).1 ((iso _).trans_lt Padic.norm_p_lt_one)
  have b := (norm_div_prime_le (x := ψ.symm (algebraMap E _ (uniformiser v)))).2
  rw [iso, Padic.norm_p] at a
  rw [norm_div, div_le_one (norm_pos_iff.2 (NeZero.ne _)), ← iso, ψ.apply_symm_apply, norm_lt_one_iff, norm_uniformiser, Padic.norm_p] at b
  exact Nat.cast_injective (R := ℝ) (inv_injective ((b le_rfl).antisymm a))

theorem valuation_prime : Valued.v (p : v.adicCompletion E) = WithZero.exp (-1 : ℤ) := by
  have e : ‖(p : v.adicCompletion E)‖ = ‖algebraMap E (v.adicCompletion E) (uniformiser v)‖ := by
    rw [norm_uniformiser, pnorm_eq iso, ← map_natCast ψ, iso, Padic.norm_p]
  rw [le_antisymm (Valued.toNormedField.norm_le_iff.1 e.le) (Valued.toNormedField.norm_le_iff.1 e.ge), ← intValuation_uniformiser v,
    ← HeightOneSpectrum.valuation_of_algebraMap (K := E)]
  exact HeightOneSpectrum.valuedAdicCompletion_eq_valuation' ..

theorem mem_maximal (k) : glEquiv ψ k ∈ maximal v ↔ k ∈ maximalAt p := by
  suffices maximal v = (maximalAt p).comap (glEquiv ψ).symm.toMonoidHom by simp [this]
  refine Eq.trans (congrArg Subgroup.closure (Set.ext ((glEquiv ψ).surjective.forall.2 fun k => ?_))) (Subgroup.closure_eq _)
  simp only [Set.mem_ofPred, ← map_inv, glEquiv_apply, ← Valued.toNormedField.norm_le_one_iff, iso, SetLike.mem_coe, Subgroup.mem_comap,
    MulEquiv.coe_toMonoidHom, MulEquiv.symm_apply_apply, mem_maximalAt_iff_inv, forall_and]

theorem mem_iwahori (k) : glEquiv ψ (MulAut.conj (reverseAt p) k) ∈ iwahori v ↔ k ∈ iwahoriAt p := by
  obtain ⟨θ, e⟩ : ∃ θ : _ ≃* _, ∀ k, θ k = glEquiv ψ (MulAut.conj (reverseAt p) k) := ⟨.trans (MulAut.conj (reverseAt p)) (glEquiv ψ), fun _ => rfl⟩
  suffices iwahori v = (iwahoriAt p).comap θ.symm.toMonoidHom by rw [← e]; simp [this]
  refine Eq.trans (congrArg Subgroup.closure (Set.ext (θ.surjective.forall.2 fun k => ?_))) (Subgroup.closure_eq _)
  simp only [Set.mem_ofPred, SetLike.mem_coe, Subgroup.mem_comap, MulEquiv.coe_toMonoidHom, MulEquiv.symm_apply_apply, mem_iwahoriAt]
  simp only [e, mem_maximal iso, glEquiv_apply, ← Valued.toNormedField.norm_lt_one_iff, iso, conj_reverseAt]
  rw [MulAut.conj_apply, mul_mem_cancel_right (inv_mem reverseAt_mem), mul_mem_cancel_left reverseAt_mem, Fin.rev_surjective.forall₂]
  simp

variable {φ : GL (Fin 3) (v.adicCompletion E) → ℂ}

theorem isCochain (i : ∀ s, ∀ k ∈ iwahori v, φ (s * k) = φ s) (h : ∀ s (m : GL (Fin 3) (v.adicCompletion E)),
    m.1 = !![0, 1, 0; 1, 0, 0; 0, 0, 1] ∨ m.1 = !![1, 0, 0; 0, 0, 1; 0, 1, 0] ∨ m.1 = !![0, 0, (p : v.adicCompletion E)⁻¹; 0, 1, 0; p, 0, 0] →
      hecke (iwahori v) m (fun x => φ (s * x)) = -φ s) : IsCochain fun s => φ (glEquiv ψ (MulAut.conj (reverseAt p) s)) where
  iwahori s k m := by rw [map_mul, map_mul, i _ _ ((mem_iwahori iso k).2 m)]
  sum s n l := by
    obtain ⟨θ, e⟩ : ∃ θ : _ ≃* _, ∀ k, θ k = glEquiv ψ (MulAut.conj (reverseAt p) ((rotationAt p ^ n)⁻¹ * k * rotationAt p ^ n)) :=
      ⟨.trans (MulAut.conj (rotationAt p ^ n)).symm (.trans (MulAut.conj (reverseAt p)) (glEquiv ψ)), fun _ => rfl⟩
    have m k : θ k ∈ iwahori v ↔ k ∈ iwahoriAt p := by rw [e, mem_iwahori iso, conj_pow_mem]
    have a := h (glEquiv ψ (MulAut.conj (reverseAt p) (s * rotationAt p ^ n))) (θ (flipAt p)) <| by
      simp only [← Matrix.ext_iff, e, glEquiv_apply, conj_reverseAt]
      interval_cases n
      · simp [val_flipAt, Fin.forall_fin_succ]
      · rw [pow_one, val_conj_rotationAt]; simp [val_flipAt, Fin.forall_fin_succ]
      · rw [show (rotationAt p ^ 2)⁻¹ * flipAt p * rotationAt p ^ 2 = (rotationAt p)⁻¹ * ((rotationAt p)⁻¹ * flipAt p * rotationAt p) * rotationAt p by
          simp [pow_two, mul_assoc], val_conj_rotationAt, val_conj_rotationAt]
        simp [val_flipAt, Fin.forall_fin_succ, NeZero.ne p]
    rw [hecke_equiv θ m i, hecke, finsum_out_eq_sum (f := fun x => φ (_ * θ x)) (fun x k o => by rw [map_mul θ, ← mul_assoc, i _ _ ((m k).2 o)])
      bijOn_adjacentAt, eq_neg_iff_add_eq_zero, add_comm] at a
    simpa only [e, ← map_mul, mul_assoc, mul_inv_cancel_left] using a

theorem hasSatake {α : Fin 3 → ℂ} (i : ∀ s, ∀ k ∈ maximal v, φ (s * k) = φ s) (h : ∀ s (m : GL (Fin 3) (v.adicCompletion E)),
    let T := hecke (maximal v) m fun x => φ (s * x)
    (m.1 = .diagonal ![(p : v.adicCompletion E), 1, 1] → T = pnorm v * (α 0 + α 1 + α 2) * φ s) ∧
    (m.1 = .diagonal ![(p : v.adicCompletion E), p, 1] → T = pnorm v * (α 0 * α 1 + α 0 * α 2 + α 1 * α 2) * φ s) ∧
    (m.1 = .diagonal ![(p : v.adicCompletion E), p, p] → T = α 0 * α 1 * α 2 * φ s)) : HasSatake (fun s => φ (glEquiv ψ s)) α where
  unramified s k m := by rw [map_mul, i _ _ ((mem_maximal iso k).2 m)]
  sum s n := by
    simp only [map_mul]
    refine (hecke_equiv _ (mem_maximal iso) i _ _).symm.trans ?_
    have a := h (glEquiv ψ s) (glEquiv ψ (minusculeAt p n))
    have d : (glEquiv ψ (minusculeAt p n)).1 = .diagonal fun j => ψ (if j.1 < n then p else 1) := diagonal_map (map_zero ψ)
    simp only [d, pnorm_eq iso, diagonal_eq_diagonal_iff, Fin.forall_fin_succ] at a
    fin_cases n
    · rw [show minusculeAt p _ = 1 from Units.ext (by simp [minusculeAt]), map_one]
      refine (finsum_out_eq_sum (f := fun x => φ (glEquiv ψ s * x)) (T := {()}) (m := fun _ => 1) (fun x k o => by rw [← mul_assoc, i _ _ o])
        (bijOn_orbit (fun _ _ => ⟨1, by simp⟩) (by simp) (by simp))).trans (by simp)
    exacts [a.1 (by simp), a.2.1 (by simp), a.2.2 (by simp)]

end SteinbergRankThree.Forms
