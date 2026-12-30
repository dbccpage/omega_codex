import Gln.GaussianModel.Varieties.Heart.Toric.Free
import Gln.GaussianModel.Varieties.Heart.StabilityCondition.BaseChange

noncomputable section
namespace GaussianVarieties.Heart
open CategoryTheory RamanujanBound GaussianCohomology Jets Submodule MulOpposite TensorProduct GaussianVarieties.Heart.Graded
variable {R W W' ι κ : Type} [Ring R] [AddCommGroup W] [Module R W] [AddCommGroup W'] [Module R W'] [Fintype ι] [Fintype κ]

variable (ι) in
@[simps deg] def Probe.pi {Λ G : Type} [Ring Λ] [AddCommGroup G] {forms : G → AddSubgroup Λ} (x : Probe forms R W) (c : G) : Probe forms R (ι → W) where
  act := (Marked.pi ι (J := Empty) ⟨x.act, ⊤, nofun, fun _ _ => id, nofun⟩).act
  deg a := rows ι (x.deg (a + c))
  mem h k i t := x.mem (by simpa) (k i t)

variable [Algebra Qbar R] {r : ℕ} {a b : ℤ} {φ ψ : R →ₐ[Qbar] R} {M N : Graded R r} {x : Probe (toric R r).deg R W} {y : Probe (toric R r).deg R W'}

variable (x) in
@[simps] def Probe.axial : Axial (Fin (r + 1)) R W :=
  ⟨x.deg, fun j => x.act (op ((toric R r).axis j)), fun j _ _ => x.mem (by simpa using (toric R r).axis_mem j), fun i _ => ((toric R r).central i _).op.map _⟩

variable (ψ M x) in
structure Lifts (j : M.V →ₛₗ[(φ : R →+* R)] W) : Prop where
  induced : IsInduced j
  deg (a : ℤ) : x.deg a = rise j (M.P.deg a)
  const (c : R) (v : M.V) : x.act (op (c ⊗ₜ 1)) (j v) = ψ c • j v
  axis (i : Fin (r + 1)) (v : M.V) : x.act (op ((toric R r).axis i)) (j v) = j (M.P.axis i v)

theorem line_induction {C : ℤ → Toric R r → Prop} (zero : ∀ a, C a 0) (const : ∀ c, C 0 (c ⊗ₜ 1)) (add : ∀ a f g, C a f → C a g → C a (f + g))
    (mul : ∀ a j f, C a f → C (a + 1) (f * (toric R r).axis j)) {f} (h : f ∈ (toric R r).deg a) : C a f := by
  obtain ⟨f, rfl⟩ := h
  refine f.inductionOn (fun c p => form_induction (C := fun a p => C a (c ⊗ₜ p)) (by simp [zero]) (fun a => ?_) (by simp +contextual [tmul_add, add])
    (fun _ j _ _ h => by simpa [mul_comm] using mul _ j _ h) p.2) fun _ _ => by rw [map_add]; apply add
  simpa [smul_tmul, MvPolynomial.C_eq_smul_one] using const (a • c)

omit [Algebra Qbar R] in
theorem submodule_eq_of_le_of_rdim_le [Norm R] [Neumann R] {A B D : Submodule R W} [Module.Finite R A] [Module.Finite R D] [Module.Projective R D] (h : B ≤ D) (l : A ≤ B)
    (k : rdim R B ≤ rdim R A) : A = B := by
  have := Module.Finite.equiv (comapSubtypeEquivOfLe (l.trans h)).symm
  simpa [h, l.trans h] using congrArg (Submodule.map D.subtype) (eq_of_le_of_realDim_le (N := D) (comap_mono (f := D.subtype) l)
    (((realModuleDim_congr (comapSubtypeEquivOfLe h)).trans_le k).trans (realModuleDim_congr (comapSubtypeEquivOfLe (l.trans h))).ge))

theorem exists_lifts (h : ∀ a b, Commute (φ a) (ψ b)) [∀ a, Module.Finite R (M.P.deg a)] {j : M.V →ₛₗ[(φ : R →+* R)] W} (i : IsInduced j) : ∃ x, Lifts ψ M x j := by
  let : Module Qbar W := .compHom _ (algebraMap Qbar R)
  have : IsScalarTower Qbar R W := .of_algebraMap_smul fun _ _ => rfl
  have ex (c : R) : ∃ k : Module.End R W, ∀ v, k (j v) = ψ c • j v := ⟨_, i.lift_apply ⟨⟨(ψ c • j ·), by simp⟩, fun a v => by simp [smul_smul, (h a c).eq]⟩⟩
  choose k e using ex
  obtain ⟨f, p, q⟩ := exists_toric (R := R) (B := (Module.End R W)ᵐᵒᵖ) (.ofLinearMap ⟨⟨(op <| k ·), fun _ _ => unop_injective (i.hom_ext (by simp [e, add_smul]))⟩,
    fun _ _ => unop_injective (i.hom_ext (by simp [e]))⟩ (unop_injective (i.hom_ext (by simp [e]))) fun _ _ => unop_injective (i.hom_ext (by simp [e, mul_smul])))
    (fun a => op (i.map j (M.P.axis a))) (fun a b => .op (i.hom_ext fun v => by simpa using congr(j ($(M.P.comm a b) v)))) fun c _ => .op (x := k c) (i.hom_ext (by simp [e]))
  let act := (RingEquiv.opOp _).symm.toRingHom.comp f.toRingHom.op
  have c (c v) : act (op (c ⊗ₜ 1)) (j v) = ψ c • j v := congr(unop $(p c) _).trans (e ..)
  have s (a v) : act (op ((toric R r).axis a)) (j v) = j (M.P.axis a v) := congr(unop $(q a) _).trans (i.map_apply ..)
  refine ⟨⟨act, fun a => rise j (M.P.deg a), fun {a b f v} h m => ?_⟩, i, fun _ => rfl, c, s⟩
  simpa using line_induction (C := fun c f => act (op f) v ∈ rise j (M.P.deg (a + c))) (by simp)
    (fun t => rise_le (B := comap (act (op (t ⊗ₜ 1))) (rise j (M.P.deg (a + 0)))) |>.2 (fun v m => by rw [mem_comap, c, add_zero]; exact smul_mem _ _ (mem_rise m)) m) (by simp +contextual [add_mem])
    (fun _ j _ h => by rw [op_mul, map_mul, ← add_assoc]; exact rise_mem (s j) (fun _ => M.P.axis_mem j) h) h

namespace Lifts
variable {j : M.V →ₛₗ[(φ : R →+* R)] W} {l : N.V →ₛₗ[(φ : R →+* R)] W'} (h : Lifts ψ M x j) (k : Lifts ψ N y l)
include h

theorem pi (ι : Type) [Fintype ι] (a) : Lifts ψ (.pi fun _ : ι => M.twist a) (x.pi ι a) (each j ι) :=
  ⟨h.induced.each ι, fun _ => by simp [rise_pi, h.deg], fun c v => funext fun i => h.const c (v i), fun c v => funext fun i => h.axis c (v i)⟩

include k in
theorem comm {f : M.V →ₗ[R] N.V} (c : ∀ i v, f (M.P.axis i v) = N.P.axis i (f v)) {g : W →ₗ[R] W'} (e : ∀ v, g (j v) = l (f v)) (p w) :
    g (x.act (op p) w) = y.act (op p) (g w) := by
  induction p using toric_induction generalizing w with
  | const t => exact congr($(h.induced.hom_ext (f := g ∘ₗ x.act (op (t ⊗ₜ 1))) (g := y.act (op (t ⊗ₜ 1)) ∘ₗ g) (by simp [e, h.const, k.const])) w)
  | add _ _ p q => simp [p, q]
  | mul _ i p =>
    simp only [op_mul, map_mul, Module.End.mul_apply, ← p]
    exact congr($(h.induced.hom_ext (f := g ∘ₗ x.axial.axis i) (g := y.axial.axis i ∘ₗ g) (by simp [e, h.axis, k.axis, c, -toric_axis])) _)

variable [Norm R] [Neumann R]

theorem exact (e : Exact M.P a) : Exact x.axial a := by
  have w c : kos x.axial.axis (each j _ c) = each j _ (kos M.P.axis c) := (kos_comm (f := j.toAddMonoidHom) (fun i v => (h.axis i v).symm) c).symm
  simp only [Exact, Probe.axial_deg, h.deg, ← rise_pi, map_rise w]
  exact rise_exact (h.induced.each _) (h.induced.each _) w e

theorem projective (m : M.Regular b) (a) : Module.Projective R (x.deg a) := by
  have := m.1; have := m.2
  have := (isInduced_of (φ : R →+* R) (M.P.deg a)).projective
  exact .of_equiv' ((LinearEquiv.ofInjective _ ((isInduced_of _ _).injective h.induced (Induced.lift_of (j.comp (M.P.deg a).subtype)) (subtype_injective _))).trans
    (.ofEq _ _ (range_lift.trans (h.deg a).symm)))

theorem ker_eq (m : M.Regular b) (K : Bundle R r) (le : ∀ p, b < K.tw p + a) (p) :
    x.ker (K.cx.d p) (K.tw (p + 1) + a) = (rows _ (x.deg (K.tw (p + 2) + a))).map (x.mat (K.cx.d (p + 1))) := by
  obtain ⟨c, split⟩ := K.split
  have fin : x.axial.Finite := fun g => have := x.finite g; FinDim.ne_top (R := R) (M := x.deg g)
  have hom {ι κ : Type} [Fintype ι] {f : Matrix ι κ _} {a b c} (m : (toric R r).Maps a (b + c) f) : (x.axial.pi ι a).Hom (x.axial.pi κ b) c (x.mat f) :=
    ⟨x.mat_mem (m.cast (by ring)), fun i v => (x.mat_comm (fun _ _ v => congr($(((toric R r).central i _).op.map x.act) v)) v).symm⟩
  have dd (p v) : x.mat (K.cx.d p) (x.mat (K.cx.d (p + 1)) v) = 0 := by simp [← x.mat_mul, K.cx.d_d]
  have n := Axial.homology_le (c := c) (g := a) (ε := 0) (fun q => x.axial.pi (K.cx.V (p + q)) (K.tw (p + q))) (fun _ => fin.pi) (fun q => x.mat (K.cx.d (p + q)))
    (fun q => hom ((K.cx.maps (p + q)).cast (by simp; rfl))) (fun q => dd (p + q)) (fun i => by
      obtain ⟨s, m, e⟩ := split (p + r + 2) i
      refine ⟨fun q => x.mat (s (p + q)), fun q => hom (m _), fun q l v => ?_⟩
      refine .trans (by rw [x.mat_add, LinearMap.add_apply, x.mat_mul, x.mat_mul]; rfl) (congr(x.mat $(e (p + q) (by simp at l; omega)) v).trans ((x.mat_diagonal ..).trans ?_))
      rw [op_pow, map_pow]
      exact funext fun t => (Axial.Hom.pow (P := x.axial.pi _ _) (Q := x.axial) (f := .proj t) ⟨(· t trivial), fun _ _ => rfl⟩ ..).symm)
    fun q _ _ _ => (Axial.defect_pi fin).trans (mul_nonpos_of_nonneg_of_nonpos (by simp) (@defect_le_zero _ _ _ _ _ _ _ _ _ _ _ (fun g => ⟨fin g⟩) _
      fun g l => h.exact (m.3 g (by have := le (p + (q + 1)); omega))))
  have := h.projective m
  have sub : (rows _ (x.deg (K.tw (p + 2) + a))).map (x.mat (K.cx.d (p + 1))) ≤ x.ker (K.cx.d p) (K.tw (p + 1) + a) :=
    map_le_iff_le_comap.2 fun v m => ⟨x.mat_mem ((K.cx.maps _).cast (by simp)) m, dd ..⟩
  have : Module.Projective R (K.cx.V (p + 1) → x.deg (K.tw (p + 1) + a)) := .of_equiv' DFinsupp.linearEquivFunOnFintype
  have := Module.Projective.of_equiv' (Marked.piEquiv fun _ : K.cx.V (p + 1) => x.deg (K.tw (p + 1) + a)).symm
  refine (submodule_eq_of_le_of_rdim_le inf_le_left sub ?_).symm
  change rdim R (rows _ (x.deg (a + K.tw (p + 1)))) ≤ rdim R ((rows _ (x.deg (a + K.tw (p + 1)))).map (x.mat (K.cx.d p))) +
    rdim R ((rows _ (x.deg (a + K.tw (p + 2)))).map (x.mat (K.cx.d (p + 1)))) + _ at n
  rw [add_comm a, add_comm a] at n
  linarith [realModuleDim_inf_ker_add_map (x.mat (K.cx.d p)) (rows _ (x.deg (K.tw (p + 1) + a)))]

end Lifts
end GaussianVarieties.Heart
