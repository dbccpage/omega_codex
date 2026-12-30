import Gln.GaussianModel.QuaternionForms.Spectral.Quotient.Lengths
import Gln.GaussianModel.QuaternionForms.Disc.PowerSeries.SubstitutionCalculus02
import Gln.GaussianModel.QuaternionForms.Disc.Configurations.Theorems

noncomputable section
namespace QuaternionForms.Refine
open GaussianFoundations.Laurent Set Function MulOpposite MeasureTheory Filter Topology
open PowerSeries (X C)
open scoped ENNReal PowerSeries
set_option linter.unusedSectionVars false

variable {F ι : Type} [VField F] [VComplete F] {T : SeriesSpace F} {K : RIdeal (𝒪 F)⟦X⟧} {γ : Type*} [MulAction 𝔖 γ] [Nominal γ] {z : γ} {g : 𝔖}

@[elab_as_elim] theorem configuration_apart_induction [Nonempty ι] {P : ConfigurationRing F ι → Prop} {a} (h : a ⫫ z) (var : ∀ i a, a ⫫ z → P (ConfigurationRing.var F i a))
    (add : ∀ a b, P a → P b → P (a + b)) (mul : ∀ a b, P a → P b → P (a * b)) : P a := by
  have i : ι := Classical.arbitrary _
  have m : a ∈ Subring.closure {b | ∃ i a, ConfigurationRing.var F i a = b} :=
    have k {b} (h : ∃ (i : ι) (a : _), ConfigurationRing.var F i a = b) := Subring.subset_closure (s := {b | ∃ (i : ι) (a : _), ConfigurationRing.var F i a = b}) h
    RTensor.mem (fun c => k ⟨i, _, (ConfigurationRing.var F i).const c⟩) (fun i c => k ⟨i, c, rfl⟩) a
  refine Subring.closure_induction (p := fun a _ => P a) ?_ (by simpa using var i 0 zero_apart) (by simpa using var i 1 one_apart)
    (fun a b _ _ => add a b) (fun a _ k => by simpa using mul _ a (var i (-1) (by apart)) k) (fun a b _ _ => mul a b)
    (Act.mem_closure_apart (by rintro g _ ⟨i, a, rfl⟩; exact ⟨i, g • a, by simp⟩) m h)
  rintro _ ⟨⟨i, a, rfl⟩, p⟩
  obtain ⟨b, e, q⟩ := NHom.exists_preimage_apart _ p
  exact e ▸ var i b q

variable (T) in
theorem exists_onto (x : γ) : ∃ g : 𝔖, g • T.frame = T.frame ∧ Lies (range (T.frames 0)) (g • x) :=
  (T.exists_lies_frames_zero x).imp fun _ => .imp_left fun h => Frame.smul_eq_iff.2 (forall_mem_range.1 h)

theorem fixed {δ : Type*} [MulAction 𝔖 δ] {x : δ} {f : Frame} (l : Lies (range f) x) (e : g • f = f) : g • x = x :=
  l.fixed (forall_mem_range.2 (Frame.smul_eq_iff.1 e))

theorem smul_actOver (e : g • T.frame = T.frame) (a) : g • T.actOver (𝒪.ofConst F) a = T.actOver (𝒪.ofConst F) (g • a) := by
  simp [T.actOver_apply, Act.smul_eq_iff.1 (fixed T.lies e)]

variable (T K) in
structure Basis where
  {κ : Type}
  [fintype : Fintype κ]
  [nonempty : Nonempty κ]
  f : (𝒪 F)⟦X⟧
  p : Const F
  b : κ → (Const F)⟦X⟧
  lies : Lies (range (T.frames 0)) (f, p, b)
  gen : img f = K
  basis : IsBasisMod C K (fun _ => 𝒪.ofConst F p) fun k => (𝒪.ofConst F).series (b k)
  scal {a} : a ⫫ T.frames 0 → ∃ r, Scal (img f) (fun k => (𝒪.ofConst F).series (b k)) (T.actOver (𝒪.ofConst F) a) (C r)

attribute [instance] Basis.fintype Basis.nonempty

theorem nonempty_basis (h : T.IsKernel K) : Nonempty (Basis T K) := by
  obtain ⟨f, m, p, b, G, B⟩ : ∃ (f : _) (m : ℕ) (p : Option (Fin m) → Const F) (b : _ → (Const F)⟦X⟧), img f = K ∧
      IsBasisMod C K (fun k => 𝒪.ofConst F (p k)) fun k => (𝒪.ofConst F).series (b k) := by
    obtain ⟨f, m, p, b, -, rfl, -, d⟩ := h.exists_division
    have B := (d F _ (.id F) (by simp [Point.depth])).1
    exact ⟨f, m, (·.elim 0 p), (·.elim 0 b), rfl, Option.rec (by simp) B.idem, Option.rec (by simp) B.mul,
      fun f => let ⟨r, k⟩ := B.span f; ⟨(·.elim 0 r), by simpa using k⟩, fun r k => Option.rec (by simp) (B.free (r ·) (by simpa using k))⟩
  obtain ⟨e, P, -, -, U, -, n⟩ := Mx.exists_full (Const F) (Option (Fin m)) (T.frame, f, p, b)
  wlog l : Lies (range (T.frames 0)) (f, p, b, P.inj, P.proj) generalizing f p b e
  · obtain ⟨g, k, l⟩ := exists_onto T (f, p, b, P.inj, P.proj)
    exact this (g • f) (g • p) (g • b) (by rw [← RIdeal.copy_img, G, fixed h.lies k]) (by simpa [fixed h.lies k, Pi.smul_def] using B.smul (by simp) g) _
      (P.map (MulSemiringAction.toRingHom 𝔖 _ g)) (U.map _) (fun i => k ▸ (n i).imp (.smul g) (.smul g)) l
  let Q := P.map (𝒪.ofConst F)
  have c (M : Matrix _ _ (𝒪 F)) (k : ∀ i, M ⫫ P.inj i ∧ M ⫫ P.proj i) := Q.swap_conj (a := M) fun i j l =>
    ⟨(NHom.apart _ ((k l).1.entry i j).symm).comm, (NHom.apart _ ((k l).2.entry i j).symm).comm⟩
  have d := Q.swap_conj (a := .diagonal fun k => 𝒪.ofConst F (p k)) fun i j l => by
    have t (x : Const F) (k : x ⫫ (T.frame, f, p, b)) : Commute (𝒪.ofConst F x) (Matrix.diagonal (fun k => 𝒪.ofConst F (p k)) i j) := by
      have := (show p ⫫ x by apart!).apply i
      rw [Matrix.diagonal_apply]; exact Apart.comm (by apart)
    exact (n l).imp (t _) (t _)
  obtain ⟨B', s⟩ := conj_basis B (U.map (𝒪.ofConst F)).swap_swap d
  refine ⟨⟨f, Mx.pack P P (.diagonal p), fun k => ∑ l, b l * C (P.swap l k), l.of fun g e => ?_, G, ?_, fun {a} k => ?_⟩⟩
  · simp only [Prod.smul_mk, Prod.mk.injEq, funext_iff (β := fun _ : Option (Fin m) => _), Pi.smul_apply] at e ⊢
    simp [Mx.pack, Mx.Packing.swap, Finset.smul_sum, Matrix.diagonal_apply, e, -Fintype.sum_option]
  · simpa [Mx.map_pack, Mx.Packing.swap, Q, -Fintype.sum_option] using B'
  · have t (x : Const F) (u : x ⫫ (T.frame, f, p, b)) (w : Lies (range (T.frames 0)) x) : B.matrix (T.actOver (𝒪.ofConst F) a) ⫫ x :=
      B.matrix_apart (by simp) ((w.of_frame k).of₂ u.symm fun g e k => by
        simp only [Prod.smul_mk, Prod.mk.injEq, funext_iff (β := fun _ : Option (Fin m) => _), Pi.smul_apply] at k ⊢
        simp only [smul_actOver k.1, fixed h.lies k.1, ← map_smul, k, e, implies_true, and_self])
    simp only [lies_prod] at l
    have := s _ _ (h.stable (T.frames_zero_fst ▸ Frame.apart_fst k)) (c _ fun i => ⟨t _ (n i).1 (l.2.2.2.1.apply i), t _ (n i).2 (l.2.2.2.2.apply i)⟩)
    exact ⟨_, by simpa [G, Mx.Packing.swap, -Fintype.sum_option] using this⟩

namespace Basis
variable (B : Basis T K)

theorem scal_const {a : 𝒪 F} (h : a ⫫ T.frames 0) : Scal (img B.f) (fun k => (𝒪.ofConst F).series (B.b k)) (C a) (C a) := by
  obtain ⟨f, -, b⟩ := by simpa only [apart_prod] using B.lies.of_frame (Series.C_apart₁ h)
  exact .of_apart f fun i => (NHom.apart _ (b.symm.apply i)).symm

theorem scal_apart {a : 𝒪 F} (h : a ⫫ T.frames 0) (k : (a, T.frames 0) ⫫ z) :
    ∃ r, Scal (img B.f) (fun k => (𝒪.ofConst F).series (B.b k)) (T.actOver (𝒪.ofConst F) a) (C r) ∧ r ⫫ z :=
  k.exists_fresh (B.scal h) fun g e r s => by
    obtain ⟨e, k⟩ := Prod.mk.inj e
    have l := fixed B.lies k
    simp only [Prod.smul_mk, Prod.mk.injEq, funext_iff (β := fun _ : B.κ => _), Pi.smul_apply] at l e k
    simpa only [MulSemiringAction.toRingHom_apply, smul_actOver (T := T) (by rw [← T.frames_zero_fst, Frame.smul_fst, k]), ← map_smul, l, e,
      Series.copy_C₁] using s.map (MulSemiringAction.toRingHom 𝔖 _ g)

theorem scal_pair {a : Pair F} (h : a ⫫ T.frames 0) : ∃ r, Scal (img B.f) (fun k => (𝒪.ofConst F).series (B.b k)) (T.pair a) (C r) :=
  configuration_apart_induction h (Fin.forall_fin_two.2 ⟨fun a h => T.pair_fst h ▸ B.scal h, fun a h => T.pair_snd h ▸ ⟨a, B.scal_const h⟩⟩)
    (fun _ _ ⟨r, h⟩ ⟨s, k⟩ => ⟨r + s, by simpa using h.add k⟩) fun _ _ ⟨r, h⟩ ⟨s, k⟩ => ⟨r * s, by simpa using h.mul k⟩

theorem len_smul {a : Pair F} (B : Basis T K) (h : a ⫫ T.frames 0) (e : g • T.frames 0 = T.frames 0) :
    SLen ⊤ (K ⊔ img (T.pair (g • a))) = SLen ⊤ (K ⊔ img (T.pair a)) := by
  obtain ⟨r, s⟩ := B.scal_pair h
  have l := fixed B.lies e
  simp only [Prod.smul_mk, Prod.mk.injEq, funext_iff (β := fun _ : B.κ => _), Pi.smul_apply] at l
  have t := s.map (MulSemiringAction.toRingHom 𝔖 _ g)
  simp only [MulSemiringAction.toRingHom_apply, ← map_smul, l, Series.copy_C₁, ← Act.smul_eq_iff.1 (fixed T.lies_pair e), B.gen] at s t
  rw [s.len_eq B.basis, t.len_eq B.basis, ← QuaternionForms.len_smul (a := ((r * _ + _ : 𝒪 F) : F)) g, ← 𝒪.coe_smul]
  simp only [smul_add, smul_sub, smul_mul', smul_one, ← map_smul, l]

end Basis

theorem lat (h : T.IsKernel K) : Lat T.pair (sub K) :=
  let ⟨B⟩ := nonempty_basis h
  .of_basis B.basis h.lies (T.frames 0) fun _ p => let ⟨_, s⟩ := B.scal_pair p; B.gen ▸ s.1

theorem len_pair (h : T.IsKernel K) {a : Pair F} (p : a ⫫ T.frames 0) : SLen ⊤ (K ⊔ img (T.pair a)) = ∫⁻ p, p.len a ∂meas T.pair (sub K) := by
  obtain ⟨z, k⟩ := (lat h).len_eq
  obtain ⟨g, e, q⟩ := p.exists_away z
  simpa [(nonempty_basis h).some.len_smul p e] using k _ q

end QuaternionForms.Refine
