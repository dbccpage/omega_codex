import Gln.GaussianModel.Ramanujan.HodgeSign.UniversalHypersurface
import Gln.GaussianModel.Ramanujan.Cycles.FrobeniusGrading.Grading
import Gln.GaussianModel.Ramanujan.Cycles.BlowUp.ProjectiveBundle

namespace RamanujanBound.Sign

open Function Variety Covering Test

section

variable {E F : Type*} [AddCommGroup E] [Module ℂ E] [AddCommGroup F] [Module ℂ F] {U V : Module.End ℂ E} {U' V' : Module.End ℂ F}

theorem map_pow_apply (φ : E → F) (h : ∀ x, φ (U x) = U' (φ x)) (n : ℕ) (x : E) : φ ((U ^ n) x) = (U' ^ n) (φ x) := by
  induction n <;> simp [pow_succ', *]

variable (U V) in
def quotient (x : E) : ℕ → E
  | 0 => x
  | a + 1 => (V ^ (a + 1)) x - U (quotient x a)

theorem map_quotient (φ : E →ₗ[ℂ] F) (u : ∀ x, φ (U x) = U' (φ x)) (v : ∀ x, φ (V x) = V' (φ x)) (x : E) (a : ℕ) :
    φ (quotient U V x a) = quotient U' V' (φ x) a := by
  induction a <;> simp [quotient, map_pow_apply φ v, *]

theorem quotient_zero (x : E) (a : ℕ) : quotient U 0 x a = (-1 : ℂ) ^ a • (U ^ a) x := by
  induction a <;> simp [quotient, pow_succ', *]

theorem quotient_spec (h : ∀ x, V (U x) = U (V x)) (x : E) (a : ℕ) :
    (U + V) (quotient U V x a) = (V ^ (a + 1)) x + (-1 : ℂ) ^ a • (U ^ (a + 1)) x ∧ ∃ w, quotient U V x a = (a + 1 : ℂ) • (V ^ a) x - (U + V) w := by
  induction a with
  | zero => exact ⟨by simp [quotient, add_comm], 0, by simp [quotient]⟩
  | succ a ih =>
    obtain ⟨e, w, hw⟩ := ih
    refine ⟨?_, (a + 1 : ℂ) • (V ^ a) x - U w, ?_⟩
    · have := congrArg U e
      simp only [quotient, pow_succ', Module.End.mul_apply, LinearMap.add_apply, map_sub, map_add, map_smul, h] at this ⊢
      linear_combination (norm := module) -this
    · simp only [quotient, hw, pow_succ', Module.End.mul_apply, LinearMap.add_apply, map_sub, map_add, map_smul, h]
      module

end

variable {k : Type} [Field k] [IsGround k] {p : ℕ} [CharP k p] [Fact p.Prime] {X : Variety k} [X.Projective] {σ ι : Type} [Fintype σ] [Fintype ι]
  {Γ M : Type} [Group Γ] [AddCommGroup M] [Module ℂ M] {C : X.Covering Γ} {ρ : Representation ℂ Γ M}

variable (C ρ) in
structure Eigen (z : ι → X.Point) (h : X.G) (a : ℕ) (μ : ℂ) (f : ι → M) : Prop where
  primitive : (chern h ^ (a + 1) : Module.End ℂ _) (∑ i, C.cyc ρ (z i) (f i)) = 0
  against (j) : C.against ρ (z j) ((chern h ^ a : Module.End ℂ _) (∑ i, C.cyc ρ (z i) (f i))) = μ • f j

variable {z : ι → X.Point} {h : X.G} {a : ℕ} {μ : ℂ} {f : ι → M} {x y : X.Point} {t : C.Test ρ}

theorem Eigen.nsmul (e : Eigen C ρ z h a μ f) (n : ℕ) : Eigen C ρ z (n • h) a (n ^ a * μ) f :=
  ⟨by rw [chern_nsmul, smul_pow, LinearMap.smul_apply, e.primitive, smul_zero], fun j => by
    rw [chern_nsmul, smul_pow, LinearMap.smul_apply, map_smul, e.against, mul_smul]⟩

instance (x : X.Point) : IsDomain (X.cut x.ideal).A := Ideal.Quotient.isDomain _

theorem mem_cut (hx : x ∈ C.Z) (y) : y ∈ (C.comap (X.cutMap x.ideal)).Z :=
  (C.hom _).mem_Z.2 (mem_zeros_of_le hx ((X.range_pt_cut _).le ⟨y, rfl⟩))

theorem quot_congr {I J : Ideal X.A} [X.Homog I] [X.Homog J] (e : I = J) : X.O.quot I = X.O.quot J := by subst e; rfl

theorem smooth_of_all (h : X.SmoothAlong ⊥) : C.Smooth := ⟨fun y _ => h y (by simp)⟩

theorem push_point {Y : Variety k} [Y.Projective] {D : Y.Covering Γ} (i : D.Hom C) [i.Onto] {y : Y.Point} (hy : y ∈ D.Z) (m : M) :
    i.push (D.point ρ y m) = C.point ρ (i.pt y) m := by
  obtain ⟨w, le, max⟩ := y.exists_isMax
  obtain ⟨m, rfl⟩ := (ρ.apply_bijective (D.move y w)).2 m
  rw [point_of_le hy le, i.move_eq hy le, point_of_le (i.mem_Z.1 hy) (i.pt_mono le), point_of_isMax max, i.push_gen,
    ← point_of_isMax ((Map.Onto.isMax_pt _).2 max)]

theorem gysin_point {Y : Variety k} [Y.Projective] {D : Y.Covering Γ} (i : D.Hom C) [i.Onto] {y : Y.Point} (hy : y ∈ D.Z) (g : X.G) (m : M) :
    i.gysin g (D.point ρ y m) = C.point ρ (i.pt y) m := by
  simpa [sub_eq_zero, Hom.gysin_apply, push_point i hy] using todd_sub_mem g (point_mem_below (C := C) (ρ := ρ) (i.pt y) m)

variable [C.Smooth] [X.Integral]

theorem pull_cyc_of_gen {Y : Variety k} [Y.Projective] [Y.Integral] {D : Y.Covering Γ} [D.Smooth] (f : D.Hom C) {m : M} {t : D.Test ρ}
    (pure : t ∈ D.codim ρ (X.dim - x.dim)) (h : f.pull (C.gen ρ x m) - t ∈ D.below ρ (Y.dim - (X.dim - x.dim))) : f.pull (C.cyc ρ x m) = t := by
  have le := x.dim_le
  have := sub_mem h (f.pull_mem_below (j := Y.dim - (X.dim - x.dim)) (gen_sub_cyc (ρ := ρ) x m) (by omega))
  rw [map_sub, sub_sub_sub_cancel_left] at this
  rw [← sub_eq_zero]
  obtain l | l := le_total Y.dim (X.dim - x.dim)
  · simpa [Nat.sub_eq_zero_of_le l] using this
  · exact eq_zero_of_codim (sub_mem (f.pull_mem_codim (cyc_mem_codim (by omega) m)) pure) this (by omega)

theorem chern_pow_mem {j : ℕ} (m : t ∈ C.codim ρ j) (h : X.G) (a : ℕ) : (chern h ^ a : Module.End ℂ _) t ∈ C.codim ρ (j + a) := by
  induction a with
  | zero => exact m
  | succ a ih => rw [pow_succ']; exact chern_mem_codim h ih

theorem restrict_eq (hx : x ∈ C.Z) (s : (X.cut x.ideal).SmoothAlong ⊥) (m : t ∈ C.codim ρ x.dim) :
    (C.hom (X.cutMap x.ideal)).pull t = (C.comap (X.cutMap x.ideal)).point ρ (X.cut x.ideal).generic (C.against ρ x t) := by
  have : (C.comap (X.cutMap x.ideal)).Smooth := smooth_of_all s
  refine (point_degreeOn (mem_cut hx _) generic_le ?_).symm
  rw [below_eq_iSup]
  exact Submodule.mem_iSup_of_mem x.dim (Submodule.mem_iSup_of_mem (by simp) (Hom.pull_mem_codim _ m))

theorem chern_cyc_of_eq (hx : x ∈ C.Z) (s : X.Form) (n : s.val ∉ x.ideal) (e : y.ideal = x.ideal ⊔ .span {s.val}) (m : M) :
    chern s.deg (C.cyc ρ x m) = C.cyc ρ y (C.spread ρ x m y) := by
  have le {w} : y ≤ w ↔ x ≤ w ∧ s.val ∈ w.ideal := by simp [Point.le_def, e]
  have dim := Point.dim_of_minimal n (y := y) ⟨le.1 le_rfl, fun _ h _ => le.2 h⟩
  have cov : x ⋖ y := ⟨(le.1 le_rfl).1.lt_of_ne (by rintro rfl; omega), fun w a b => by have := Point.dim_lt a; have := Point.dim_lt b; omega⟩
  rw [chern_cyc hx s n, finsum_eq_single _ y]
  · have : x.order y s.val = 1 := by
      rw [Point.order, ← e, Localization.AtPrime.map_eq_maximalIdeal, Module.length_eq_one_iff.2]; rfl
      exact isSimpleModule_iff_isCoatom.2 (IsLocalRing.maximalIdeal.isMaximal _).out
    simp [cov, this]
  · intro w ne
    by_cases c : x ⋖ w
    swap; · simp [c]
    rw [Point.order, ← e, IsLocalization.AtPrime.map_eq_top_of_not_le (S := w.Ring) fun l : y ≤ w => c.2 cov.1 (l.lt_of_ne' ne)]
    simp

theorem against_chern (hx : x ∈ C.Z) (s : X.Form) (n : s.val ∉ x.ideal) (e : y.ideal = x.ideal ⊔ .span {s.val})
    (sy : (X.cut y.ideal).SmoothAlong ⊥) (m : t ∈ C.codim ρ y.dim) : C.against ρ x (chern s.deg t) = ρ (C.move x y) (C.against ρ y t) := by
  have le : x ≤ y := (e ▸ le_sup_left : x.ideal ≤ y.ideal)
  have hy : y ∈ C.Z := mem_zeros_of_le hx le
  have ker (x : X.Point) : RingHom.ker (X.cutMap x.ideal).ring = x.ideal := Ideal.mk_ker
  obtain ⟨i, -, hi, o⟩ := exists_factor (C.hom (X.cutMap x.ideal)) (C.hom (X.cutMap y.ideal)) (by rwa [ker, ker])
  have := o inferInstance
  have div : i.IsDivisor ((X.cutMap x.ideal).form s) := by
    refine isDivisor_of_ker ?_ fun z => n ((ker x).le z)
    rw [← Ideal.map_comap_of_surjective _ (Map.Onto.surjective (f := X.cutMap x.ideal)) (RingHom.ker i.ring), RingHom.comap_ker,
      show RingHom.ker (i.ring.comp _) = _ from (congrArg (RingHom.ker ·.ring) hi).trans ((ker y).trans e), Ideal.map_sup,
      (Ideal.map_eq_bot_iff_le_ker _).2 (ker x).ge, bot_sup_eq, Ideal.map_span, Set.image_singleton]; rfl
  have pt : (X.cutMap x.ideal).pt (i.pt (generic _)) = y := by
    rw [← Map.pt_comp, show (X.cutMap x.ideal).comp i.toMap = X.cutMap y.ideal from congrArg Hom.toMap hi, pt_generic_cut]
  rw [against, LinearMap.comp_apply, Hom.pull_chern, ← Map.form_deg, ← div.gysin_pull_comp, hi, restrict_eq hy sy m, gysin_point _ (mem_cut hy _),
    ← point_of_le (mem_cut hx _) (generic_le _), degreeOn_point (mem_cut hx _) generic_le, comap_move, pt, pt_generic_cut]

namespace Cylinder

variable [IsDomain X.A] (Q : Cylinder X σ)

instance : Q.V.Integral := .of_point (Q.slice.pt X.generic)

theorem level_mem (hx : x ∈ C.Z) (S) : Q.level x S ∈ (C.comap Q.π).Z := (C.hom Q.π).mem_Z.2 (by rwa [Q.pt_level])

theorem slice_mem (hx : x ∈ C.Z) : Q.slice.pt x ∈ (C.comap Q.π).Z := (C.hom Q.π).mem_Z.2 (by rwa [Q.pt_slice])

@[simp] theorem dim_slice : (Q.slice.pt x).dim = x.dim := (Map.Immersion.of_section Q.comp_slice).dim_pt x

theorem smooth_slice (s : (X.cut x.ideal).SmoothAlong ⊥) : (Q.V.cut (Q.slice.pt x).ideal).SmoothAlong ⊥ :=
  (Map.Immersion.of_section Q.comp_slice).smooth_pt s

theorem smooth_level (s : (X.cut x.ideal).SmoothAlong ⊥) : (Q.V.cut (Q.level x ∅).ideal).SmoothAlong ⊥ := fun w _ => by
  obtain ⟨y, e⟩ := (X.range_pt_cut x.ideal).ge ((Q.pt_level x ∅).ge.trans (Q.π.pt_mono ((Q.V.range_pt_cut _).le ⟨w, rfl⟩)))
  rw [Map.Onto.smoothAt_iff (Q.V.cutMap _)]
  convert Q.lifts (e ▸ (Map.Onto.smoothAt_iff (X.cutMap _) y).1 (s y (by simp)))
  exact Ideal.mk_ker.trans ((Q.level_ideal x ∅).trans (by rw [show RingHom.ker (X.cutMap x.ideal).ring = _ from Ideal.mk_ker]; simp))

theorem pull_cyc (hx : x ∈ C.Z) (m : M) : (C.hom Q.π).pull (C.cyc ρ x m) = (C.comap Q.π).cyc ρ (Q.level x ∅) m := by
  exact (C.hom Q.π).pull_cyc (Q.pt_level x ∅) (by simp [level_ideal]) (by rw [Q.dim, (Q.level_dim x).2]; ring) m

theorem cyc_slice (hx : x ∈ C.Z) (m : M) : (C.comap Q.π).cyc ρ (Q.slice.pt x) m =
    (chern Q.T.deg ^ Fintype.card σ : Module.End ℂ _) ((C.hom Q.π).pull (C.cyc ρ x m)) := by
  rw [← (Q.level_dim x).1, ← Finset.card_univ]
  induction (Finset.univ : Finset σ) using Finset.cons_induction with
  | empty => exact (Q.pull_cyc hx m).symm
  | cons s S n ih =>
    rw [Finset.card_cons, pow_succ', Module.End.mul_apply, ← ih]
    simpa [spread, C.move_self hx] using (chern_cyc_of_eq (ρ := ρ) (Q.level_mem hx S) (Q.T.form s) (Q.notMem_level x S n) (Q.level_cons x S n) m).symm

variable (C) in
noncomputable abbrev sliceHom : C.Hom (C.comap Q.π) := homOver (C.hom Q.π) (.id C) Q.slice Q.comp_slice

variable (C) in
noncomputable abbrev shiftHom (u : k) : (C.comap Q.π).Hom (C.comap Q.π) := homOver (C.hom Q.π) (C.hom Q.π) (Q.shift u) (Q.comp_shift u)

theorem slice_pull (t : C.Test ρ) : (Q.sliceHom C).pull ((C.hom Q.π).pull t) = t := by
  rw [← Hom.pull_comp, show (C.hom Q.π).comp (Q.sliceHom C) = .id C from hom_ext Q.comp_slice, Hom.pull_id]

theorem shift_pull (u : k) (t : C.Test ρ) : (Q.shiftHom C u).pull ((C.hom Q.π).pull t) = (C.hom Q.π).pull t := by
  rw [← Hom.pull_comp, show (C.hom Q.π).comp (Q.shiftHom C u) = C.hom Q.π from hom_ext (Q.comp_shift u)]

theorem shift_chern (u : k) (g) (t : (C.comap Q.π).Test ρ) : (Q.shiftHom C u).pull (chern g t) = chern g ((Q.shiftHom C u).pull t) := by
  rw [Hom.pull_chern]; congr 2; exact Q.shift_deg u g

theorem shift_cyc (u : k) (hx : x ∈ C.Z) (m : M) :
    (Q.shiftHom C u).pull ((C.comap Q.π).cyc ρ (Q.slice.pt x) m) = (C.comap Q.π).cyc ρ (Q.slice.pt x) m := by
  rw [Q.cyc_slice hx, map_pow_apply _ (Q.shift_chern u _), Q.shift_pull]

theorem against_slice (hx : x ∈ C.Z) (t) : (C.comap Q.π).against ρ (Q.slice.pt x) t = C.against ρ x ((Q.sliceHom C).pull t) :=
  have : (Q.sliceHom C).Linear := inferInstanceAs Q.slice.Linear
  ((Q.sliceHom C).against_pull (Map.Immersion.of_section Q.comp_slice).embeds hx t).symm

end Cylinder

variable [IsDomain X.A] (hz : ∀ i, z i ∈ C.Z) (smooth : ∀ i, (X.cut (z i).ideal).SmoothAlong ⊥) {j : ℕ}
include hz smooth

theorem Eigen.line (e : Eigen C ρ z h 0 μ f) (dim : ∀ i, (z i).dim = j) (total : X.dim = j + j) (Q : Cylinder X Unit) :
    Eigen (C.comap Q.π) ρ (fun i => Q.level (z i) ∅) (Q.π.deg h + Q.T.deg) 1 μ f := by
  have m : ∑ i, C.cyc ρ (z i) (f i) ∈ C.codim ρ j := sum_mem fun i _ => cyc_mem_codim (by rw [dim, total]) _
  have sum : ∑ i, (C.comap Q.π).cyc ρ (Q.level (z i) ∅) (f i) = (C.hom Q.π).pull (∑ i, C.cyc ρ (z i) (f i)) := by simp [Q.pull_cyc (hz _)]
  obtain ⟨prim, against⟩ := e
  generalize ∑ i, C.cyc ρ (z i) (f i) = t at *
  have prim : chern (Q.π.deg h) ((C.hom Q.π).pull t) = 0 := by rw [← Q.pull_chern, show chern h t = 0 by simpa using prim, map_zero]
  refine ⟨?_, fun i => ?_⟩ <;> rw [sum]
  · simpa [pow_succ, chern_add, chern_comm (Q.π.deg h) Q.T.deg, prim] using chern_pow_system Q.T ((C.hom Q.π).pull t)
  · have := against_chern (Q.level_mem (hz i) ∅) (Q.T.form ()) (Q.notMem_level _ _ (Finset.notMem_empty ())) (y := Q.slice.pt (z i))
      ((Q.level_dim _).1 ▸ Q.level_cons _ _ (Finset.notMem_empty ())) (Q.smooth_slice (smooth i))
      (by rw [Q.dim_slice, dim]; exact (C.hom Q.π).pull_mem_codim m)
    simpa [chern_add, prim, C.move_self (hz i), Q.against_slice (hz i), Q.slice_pull, ← against] using this

theorem Eigen.middle (e : Eigen C ρ z h a μ f) (dim : ∀ i, (z i).dim = j + a) (total : X.dim = j + a + j) (Q : Cylinder X (Fin a)) (r : ℕ) :
    ∃ ξ w : (C.comap Q.π).Test ρ, chern (Q.π.deg h + r • Q.T.deg) ξ = 0 ∧ (∀ u, (Q.shiftHom C u).pull ξ = ξ) ∧
      ξ = ((a + 1) * r ^ a : ℂ) • ∑ i, (C.comap Q.π).cyc ρ (Q.slice.pt (z i)) (f i) - chern (Q.π.deg h + r • Q.T.deg) w ∧
      ∀ i, ((C.comap Q.π).hom (Q.V.cutMap (Q.slice.pt (z i)).ideal)).pull ξ = Covering.point _ ρ (generic _) (((-1) ^ a * μ) • f i) := by
  have m : ∑ i, C.cyc ρ (z i) (f i) ∈ C.codim ρ j := sum_mem fun i _ => cyc_mem_codim (by rw [dim, total]) _
  simp only [Q.cyc_slice (hz _), ← map_sum, Fintype.card_fin, chern_add]
  obtain ⟨prim, against⟩ := e
  generalize ∑ i, C.cyc ρ (z i) (f i) = t at *
  obtain ⟨e, w, hw⟩ := quotient_spec (chern_comm (r • Q.T.deg) (Q.π.deg h)) ((C.hom Q.π).pull t) a
  refine ⟨_, w, e.trans ?_, fun u => ?_, hw.trans (by simp [chern_nsmul, smul_pow, mul_smul]), fun i => ?_⟩
  · rw [← map_pow_apply _ (Q.pull_chern h), prim]
    have := chern_pow_system Q.T ((C.hom Q.π).pull t)
    simp only [Fintype.card_option, Fintype.card_fin] at this
    simp [chern_nsmul, smul_pow, this]
  · rw [map_quotient _ (Q.shift_chern u _) (Q.shift_chern u _), Q.shift_pull]
  · rw [restrict_eq (Q.slice_mem (hz i)) (Q.smooth_slice (smooth i)), Q.against_slice (hz i),
      map_quotient (U' := chern h) (V' := 0) _ (fun t => ?_) fun t => ?_, Q.slice_pull, quotient_zero, map_smul, against, mul_smul]
    · simp [Hom.pull_chern, homOver]
    · simp [Hom.pull_chern, homOver]
    · have (a : ℕ) : quotient (chern (Q.π.deg h)) (chern (r • Q.T.deg)) ((C.hom Q.π).pull t) a ∈ (C.comap Q.π).codim ρ (j + a) := by
        have m := (C.hom Q.π).pull_mem_codim m
        induction a with
        | zero => exact m
        | succ a ih => exact sub_mem (chern_pow_mem m _ _) (chern_mem_codim _ ih)
      rw [Q.dim_slice, dim]; exact this a

end RamanujanBound.Sign
