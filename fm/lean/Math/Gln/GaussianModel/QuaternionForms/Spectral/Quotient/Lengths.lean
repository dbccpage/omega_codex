import Gln.GaussianModel.QuaternionForms.Spectral.Quotient.SpectralParts

noncomputable section
namespace QuaternionForms.Refine
open GaussianFoundations.Laurent Function MulOpposite MeasureTheory Matrix
open Set hiding diagonal
open scoped ENNReal
set_option linter.unusedSectionVars false

section
variable {Z Z' B κ : Type} [Ring Z] [Ring Z'] [Ring B] {I J : RIdeal Z} {b : κ → Z} {a a' r r' : Z}

structure Scal (I : RIdeal Z) (b : κ → Z) (a r : Z) : Prop where
  stab : a ∈ RIdeal.stab I
  mem (k) : a * b k - b k * r ∈ I

namespace Scal

theorem of_commute (s : a ∈ RIdeal.stab I) (c : ∀ k, Commute a (b k)) : Scal I b a a := ⟨s, fun k => by simp [(c k).eq]⟩

theorem add (h : Scal I b a r) (k : Scal I b a' r') : Scal I b (a + a') (r + r') :=
  ⟨add_mem h.1 k.1, fun i => by simpa [add_mul, mul_add, sub_add_sub_comm] using add_mem (h.2 i) (k.2 i)⟩

theorem mul (h : Scal I b a r) (k : Scal I b a' r') : Scal I b (a * a') (r * r') :=
  ⟨mul_mem h.1 k.1, fun i => by simpa [sub_mul, mul_sub, mul_assoc] using add_mem (h.1 _ (k.2 i)) (RIdeal.mul_mem (h.2 i) r')⟩

theorem map {G : Type*} [FunLike G Z Z'] [NonUnitalRingHomClass G Z Z'] {f : Z} (h : Scal (img f) b a r) (φ : G) :
    Scal (img (φ f)) (fun k => φ (b k)) (φ a) (φ r) :=
  ⟨RIdeal.mem_stab_img.2 (by simpa using map_dvd φ (RIdeal.mem_stab_img.1 h.1)), fun k => by simpa using RIdeal.mem_push φ (h.2 k)⟩

theorem of_apart {R : Type} [NRing R] {a f : R} {b : κ → R} (h : a ⫫ f) (k : ∀ i, a ⫫ b i) : Scal (img f) b a a :=
  .of_commute h.comm.mem_stab fun i => (k i).comm

variable [Fintype κ] {C : B →+* Z} {e : κ → B}

theorem rem {p r : B} (s : Scal I b a (C r)) (h : IsBasisMod C I (fun _ => p) b) (f k) : h.rem (a * f) k = p * r * h.rem f k := by
  rw [h.rem_eq (r := fun k => r * h.rem f k), mul_assoc]
  simpa [mul_sub, sub_mul, Finset.mul_sum, mul_assoc] using
    add_mem (s.1 _ (h.sub_rem f)) (I.sum_mem (t := .univ) fun k _ => RIdeal.mul_mem (s.2 k) (C (h.rem f k)))

end Scal

theorem conj_basis [Fintype κ] [DecidableEq κ] {C : B →+* Z} {e : κ → B} (h : IsBasisMod C I e b) {S : Matrix κ κ B} {p : B} (s : S * S = 1)
    (d : S * Matrix.diagonal e * S = Matrix.diagonal fun _ => p) : IsBasisMod C I (fun _ => p) (fun k => ∑ l, b l * C (S l k)) ∧
      ∀ a r, a ∈ RIdeal.stab I → S * h.matrix a * S = diagonal (fun _ => r) → Scal I (fun k => ∑ l, b l * C (S l k)) a (C r) := by
  have t (r : κ → B) : ∑ k, (∑ l, b l * C (S l k)) * C (r k) = ∑ l, b l * C ((S *ᵥ r) l) := by
    simpa [mulVec, dotProduct, Finset.sum_mul, Finset.mul_sum, mul_assoc] using Finset.sum_comm
  have u (r : κ → B) : h.rem (∑ l, b l * C (r l)) = diagonal e *ᵥ r := funext fun i => by rw [h.rem_eq (r := r) (by simp), mulVec_diagonal]
  have c {M : Matrix κ κ B} {r} (k : S * M * S = diagonal fun _ => r) : M * S = S * diagonal fun _ => r := by simp [← k, ← mul_assoc, s]
  have c' : S * diagonal e = (diagonal fun _ => p) * S := by simp [← d, mul_assoc, s]
  have v (l k) : S l k * p = e l * S l k := by simpa using (congrFun₂ (c d) l k).symm
  refine ⟨⟨fun k => ?_, fun k => ?_, fun f => ⟨S *ᵥ h.rem f, by simpa [t, s] using h.sub_rem f⟩, fun r m k => ?_⟩, fun a r m k => ⟨m, fun i => ?_⟩⟩
  · have : S * diagonal e * S * (S * diagonal e * S) = S * diagonal e * S := by
      rw [mul_assoc _ S, ← mul_assoc S, ← mul_assoc S, s, one_mul, ← mul_assoc, mul_assoc S]; simp [h.idem]
    simpa [d] using congrFun₂ this k k
  · simp only [Finset.sum_mul, mul_assoc, ← map_mul, v]; simp [← mul_assoc, h.mul]
  · rw [t, ← h.rem_eq_zero, u] at m
    simpa [← mul_assoc, d, mulVec_diagonal] using congrArg (fun x => (S *ᵥ x) k) m
  · rw [← h.rem_eq_zero, map_sub, h.rem_stab m, u, mulVec_mulVec, ← h.matrix_one, ← h.matrix_mul m, mul_one, sub_eq_zero]
    ext l
    have x := congrFun₂ (c k) l i
    rw [mul_diagonal] at x
    rw [h.rem_mul, u, mulVec_diagonal, mul_assoc, ← x]
    simp [mul_apply, mulVec, dotProduct, Finset.mul_sum, ← mul_assoc, h.matrix_apply, h.idem_rem]

end

open MvPowerSeries (C)

variable {E R ι κ : Type} [VField E] [VComplete E] [NRing R] [Fintype κ] {θ : Act R (MvPowerSeries ι (𝒪 E))} [θ.Unital]
  {I : RIdeal (MvPowerSeries ι (𝒪 E))} {γ : Type*} [MulAction 𝔖 γ] [Nominal γ]

theorem len_of_coords (j : MvPowerSeries ι (𝒪 E) →ₗ[(𝒪 E)ᵐᵒᵖ] κ → 𝒪 E) {e r : 𝒪 E} {a} (ker : ∀ f, j f = 0 ↔ f ∈ I)
    (onto : ∀ c : κ → 𝒪 E, ∃ f, ∀ k, j f k = e * c k) (i : e * e = e) (u : ∀ f k, e * j f k = j f k) (act : ∀ f k, j (a * f) k = r * j f k) :
    Len.along C ⊤ (I ⊔ img a) = Fintype.card κ * len ((r * e + (1 - e) : 𝒪 E) : E) := by
  have h : sub (I ⊔ img a) = (Submodule.pi univ fun _ => img (r * e + (1 - e))).comap j := by
    ext f
    simp only [mem_sub, sup_comm I, mem_img_sup, ← ker, Submodule.mem_comap, Submodule.mem_pi, mem_univ, forall_const, mem_img]
    refine ⟨fun ⟨x, h⟩ k => ⟨j x k, ?_⟩, fun h => ?_⟩
    · rw [map_sub, sub_eq_zero] at h; simp [h, act, add_mul, sub_mul, mul_assoc, u]
    · choose c h using h
      refine (onto c).imp fun x m => funext fun k => ?_
      rw [← u, map_sub, Pi.sub_apply, act, m, h, add_mul, mul_assoc, add_sub_cancel_left]; simp [← mul_assoc, mul_sub, i]
  have t : j.range ⊔ (Submodule.pi univ fun _ => img (r * e + (1 - e))) = .pi univ fun _ => ⊤ := by
    refine le_antisymm (by simp) fun c _ => ?_
    obtain ⟨f, m⟩ := onto c
    refine Submodule.mem_sup.2 ⟨j f, ⟨f, rfl⟩, c - j f, fun k _ => mem_img.2 ⟨c k - j f k, ?_⟩, by simp⟩
    simp only [Pi.sub_apply, add_mul, sub_mul, mul_assoc, mul_sub e, ← m, u]; simp
  rw [along_eq, h, show sub (⊤ : RIdeal (MvPowerSeries ι (𝒪 E))) = ⊤ from rfl, ← Len.range_left, ← Len.sup_self, t, Len.pi, Len_top_img]
  simp

theorem Scal.len_eq [Nonempty κ] {b : κ → MvPowerSeries ι (𝒪 E)} {a} {e r : 𝒪 E} (s : Scal I b a (C r)) (h : IsBasisMod C I (fun _ => e) b) :
    Len.along C ⊤ (I ⊔ img a) = Fintype.card κ * len ((r * e + (1 - e) : 𝒪 E) : E) := by
  have i := h.idem (Classical.arbitrary _)
  rw [len_of_coords (Refine.rem h) (fun _ => h.rem_eq_zero) (fun c => ⟨∑ k, b k * C (c k), h.rem_eq (by simp)⟩) i h.idem_rem (s.rem h)]
  have k (x) : e * (e * x) = e * x := by rw [← mul_assoc, i]
  rw [← Len_top_img, ← Len_top_img]
  congr 2
  refine img_eq_img.2 ⟨⟨1 - (1 - e) * r * e, ?_⟩, 1 + (1 - e) * r * e, ?_⟩ <;> simp [mul_add, add_mul, mul_sub, sub_mul, mul_assoc, k] <;> abel

namespace Lat

theorem len_eq (h : Lat θ (sub I)) : ∃ z : Frame, ∀ a, a ⫫ z → Len.along C ⊤ (I ⊔ img (θ a)) = ∫⁻ p, p.len a ∂meas θ (sub I) := by
  obtain ⟨⟨m⟩⟩ := h
  refine (QuaternionForms.exists_frame (m.frame, m.ρ)).imp fun z l a p => ?_
  have p := apart_prod.1 (l.of_frame p)
  rw [len_of_coords m.j m.ker m.onto (by simp) m.unit (m.act p.1), m.meas_eq, lintegral_smul_measure, ← Act.len_pad p.2, Act.apply_mul_unit]
  rfl

theorem meas_eq [HasConst R] [Countable ι] (h : Lat θ (sub I)) (y : 𝒪 E →ᵣ R) {ν : Measure (Pt R)} [ν.Regular] (z : γ)
    (c : ∀ c, c ⫫ z → θ (y c) = C c) (n : ∀ᵐ p ∂ν, p ∈ Pt.above y) (e : ∀ a, a ⫫ z → Len.along C ⊤ (I ⊔ img (θ a)) = ∫⁻ p, p.len a ∂ν) :
    meas θ (sub I) = ν := by
  refine Pt.measure_ext_len (Pt.anchored_above y) ?_ n fun a _ _ => ?_
  · obtain ⟨⟨m⟩⟩ := h
    rw [m.meas_eq]
    obtain _ | ⟨⟨k⟩⟩ := isEmpty_or_nonempty m.κ
    · simp
    refine Measure.ae_smul_measure (Filter.mem_of_superset Measure.support_mem_ae_of_regular
      (Act.support_subset_above (z := (z, m.frame, m.ρ, m.basis k)) fun a p => ?_)) _
    have := m.act (a := y a) (by apart!) (m.basis k) k
    rw [c a (by apart!), (show C a ⫫ m.basis k by apart!).comm.eq, ← unop_op a, ← smul_eq] at this
    simpa [Model.j_basis, (show a ⫫ m.ρ 1 by apart!).comm.eq] using this.symm
  · obtain ⟨w, k⟩ := h.len_eq
    obtain ⟨g, p⟩ := exists_apart_copy a (w, z)
    simpa using (k _ (apart_prod.1 p).1).symm.trans (e _ (apart_prod.1 p).2)

end Lat

variable (θ) in
structure Symm (φ : 𝒪 E ≃+* 𝒪 E) (t : Pt R → Pt R) : Prop where
  measurable : Measurable t
  out : ∃ α : R → R, α 1 = 1 ∧ (∀ w : Frame, ∃ z : Frame, ∀ a, a ⫫ z → α a ⫫ w ∧ (θ a).map φ.toRingHom = θ (α a)) ∧
    ∀ ρ : Act R (𝒪 E), ∃ τ : Act R (𝒪 E), (∀ a, φ.symm (ρ (α a)) = τ a) ∧ τ.measure = ρ.measure.map t

theorem Symm.mem_part {φ t} (s : Symm θ φ t) {I J : Sub ι E} (h : Lat θ I) (k : Lat θ J) (l : ∀ f ∈ I, f.map φ.toRingHom ∈ J) {V W}
    (v : MeasurableSet V) (w : MeasurableSet W) (u : MapsTo t W V) {f} (m : f ∈ part θ V I) : f.map φ.toRingHom ∈ part θ W J := by
  obtain ⟨⟨n⟩⟩ := k.part w
  obtain ⟨α, o, p, q⟩ := s.out
  obtain ⟨z, p⟩ := p n.frame
  obtain ⟨τ, q, e⟩ := q n.ρ
  let L : Sub ι E := (part θ W J).comap (σ₁₂ := φ.toRingHom.op) ⟨⟨MvPowerSeries.map φ.toRingHom, map_add _⟩, by simp [smul_eq]⟩
  let N : Model θ L :=
    { κ := n.κ, ρ := τ, frame := z
      j := ⟨⟨fun f k => φ.symm (n.j (f.map φ.toRingHom) k), fun _ _ => by ext : 1; simp⟩, fun c f => by
        ext k : 1; dsimp only; rw [smul_eq, map_mul, MvPowerSeries.map_C, ← unop_op (φ.toRingHom _), ← smul_eq]; simp⟩
      ker := fun f => .trans (by simp [funext_iff]) (n.ker (f.map φ.toRingHom))
      onto := fun r => by
        obtain ⟨f, h⟩ := n.onto fun k => φ (r k)
        have e : (f.map φ.symm.toRingHom).map φ.toRingHom = f := MvPowerSeries.ext fun _ => φ.apply_symm_apply _
        exact ⟨f.map φ.symm.toRingHom, fun k => by simp only [LinearMap.coe_mk, AddHom.coe_mk, e]; simp [h, ← q, o]⟩
      act := fun h f k => by simp only [LinearMap.coe_mk, AddHom.coe_mk, map_mul, (p _ h).2, n.act (p _ h).1, q] }
  refine h.part_le ⟨⟨N⟩⟩ (fun f m => le_part (l f m)) v ?_ m
  have : meas θ (part θ W J) (t ⁻¹' Vᶜ) = 0 := by
    rw [k.meas_part w, Measure.restrict_apply' w]; exact measure_mono_null (fun _ m => m.1 (u m.2)) measure_empty
  rw [n.meas_eq] at this
  rwa [N.meas_eq, Measure.smul_apply, e, Measure.map_apply s.measurable v.compl]

end QuaternionForms.Refine
