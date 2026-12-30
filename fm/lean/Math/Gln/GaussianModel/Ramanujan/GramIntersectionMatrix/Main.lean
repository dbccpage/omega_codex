import Mathlib.SetTheory.Cardinal.Free
import Gln.GaussianModel.Ramanujan.Automorphic.Defs
import Gln.GaussianModel.Ramanujan.GramIntersectionMatrix.IntersectionNumber
import Gln.GaussianModel.Ramanujan.GramIntersectionMatrix.Tempered
import Gln.GaussianModel.Ramanujan.Lattice.Main
import Gln.GaussianModel.Ramanujan.Primitive.Main
import Gln.GaussianModel.Ramanujan.HodgeSign.Main
import Gln.GaussianModel.Ramanujan.Tube.Main

noncomputable section
namespace RamanujanBound.Tube.Setup.Carrier
open Finset Gram Variety MeasureTheory
variable {𝔖 : Setup} {Γ : Subgroup (Matrix.SpecialLinearGroup (Fin (𝔖.m + 1)) 𝔖.F.K)} (C : 𝔖.Carrier Γ) [IsSmallLattice Γ]
  {A B : Lat 𝔖.F.O 𝔖.F.K (𝔖.m + 1)} {M : Type} [AddCommGroup M] [Module ℂ M] (ρ : Representation ℂ Γ M) {α : 𝔖.N → ℂ}

private theorem window {x : ℕ} (l : x < 𝔖.m + 1) (e : A.level = x + 1) : (A.scale 1).Window A :=
  ⟨Lat.scale_le_self, le_rfl, by simp; omega, by omega⟩

private theorem le_of_supp {k : Type} [Field k] {X : Variety k} {x y : X.Point} (h : y ∈ X.supp x.sheaf) : x ≤ y :=
  Ideal.annihilator_quotient.ge.trans (Module.annihilator_le_of_mem_support h)

private instance : C.unif.cover.Smooth := ⟨C.isCarrier.smooth⟩

def degreeAt (A : Lat 𝔖.F.O 𝔖.F.K (𝔖.m + 1)) : C.unif.cover.Test ρ →ₗ[ℂ] M :=
  ρ (Classical.epsilon fun γ => (C.generic (A.scale 1) A, γ) ∈ (C.unif.component A).pts) ∘ₗ C.unif.cover.against ρ (C.generic (A.scale 1) A)

omit [IsSmallLattice Γ] in
theorem dim_component (h : (A.scale 1).Window A) : (C.generic (A.scale 1) A).dim = 𝔖.m := by have := C.dim_generic h; simp at this; omega

theorem pull_cycle (a : (A.scale 1).Window A) (b : (B.scale 1).Window B) (m : M) :
    (C.unif.cover.hom (C.X.cutMap (C.ideal A))).pull (C.cycle ρ (B.scale 1) B m) =
      (C.unif.cover.hom (C.X.cutMap (C.ideal A))).pull (C.unif.cover.of ρ ((C.unif.component B).coeff ρ m) (C.generic (B.scale 1) B).sheaf) := by
  have : (C.unif.cover.comap (C.X.cutMap (C.ideal A))).Smooth := ⟨(C.smooth_generic a).mono fun _ _ => by simp⟩
  rw [C.cycle_apply ρ b, Covering.of_sheaf ((C.unif.component B).base_subset_dom m (C.generic_mem_base b)), eq_comm, ← sub_eq_zero, ← map_sub,
    ← Submodule.mem_bot ℂ, ← Covering.below_zero]
  exact Covering.Hom.pull_mem_below _ (i := (C.generic (B.scale 1) B).dim) (Covering.gen_sub_cyc _ _)
    (by rw [dim_cut_point, C.dim_component a, C.dim_component b, C.dim_eq]; omega)

theorem on_sheaf (b : (B.scale 1).Window B) : (C.generic (B.scale 1) B).sheaf.IsCoherentSupportedIn (C.unif.component B).base :=
  ⟨.of_finite, fun _ m => (C.unif.base_piece le_rfl).ge ((C.generic_le_iff b).1 (le_of_supp m))⟩

theorem degreeAt_cycle (h : Meets A B) (m : M) : C.degreeAt ρ A (C.cycle ρ (B.scale 1) B m) = (Gram.meet 𝔖.F.p A B : ℂ) • m := by
  have w : ((A ⊔ B).scale 1).Window (A ⊓ B) := ⟨h.1, Lat.scale_le_scale.2 inf_le_sup, h.2.1, h.2.2⟩
  obtain ⟨c⟩ := nonempty_cross w.symm
  let f := C.unif.cover.hom (C.X.cutMap (C.ideal A))
  have on := C.on_sheaf w.symm.left
  have on' := on.mono ((C.unif.component B).base_subset_dom (ρ := ρ) m)
  have fin := f.finOn_tor on'
  have sheet := Classical.epsilon_spec (C.generic_mem_base w.left)
  have comm : Gram.meet 𝔖.F.p A B = Gram.meet 𝔖.F.p B A := by
    simp only [Gram.meet, h, show Meets B A from ⟨w.symm.le, w.symm.low, w.symm.high⟩, sup_comm A, inf_comm A, add_comm A.level]
  rw [comm, ← c.euler_tor C w.symm, degreeAt, Covering.against, LinearMap.comp_apply, LinearMap.comp_apply, C.pull_cycle ρ w.left w.symm.left, f.pull_of on',
    ← LinearMap.comp_apply, map_altSum _ (fin.null.mono fun _ => (Covering.isRule_of.additive _).null), Rat.cast_intCast, Int.cast_smul_eq_zsmul,
    ← zmultiplesHom_apply, map_altSum _ (fin.null.mono fun _ => (isAdditive_euler (S := .univ) 0).null)]
  generalize (Classical.epsilon fun γ => (C.generic (A.scale 1) A, γ) ∈ (C.unif.component A).pts) = γ at sheet
  refine altSum_congr fun n => ?_
  have : f.pt (C.X.cut (C.ideal A)).generic ∈ C.unif.cover.Z := C.unif.image_subset ((C.generic_le_iff w.left).1 (pt_generic_cut _).ge)
  have inside := f.mem_Z.2 this
  rw [LinearMap.comp_apply, Covering.degreeOn,
    (Covering.compatible_move inside fun y _ => Variety.generic_le y).degree_of (b := ρ γ⁻¹ m) (fin.each n) fun y s => ?_]
  · simp [f]
  have l := f.pt_mono (Variety.generic_le y)
  rw [pt_generic_cut] at l
  have hA := (C.unif.component A).spec sheet l
  obtain ⟨δ, both⟩ := (C.unif.base_piece w.scale).ge <| (C.generic_le_iff w).1 <| (C.mem_zeros_sup w).1 <| sup_le (c := (f.pt y).ideal) l <|
    (C.generic_le_iff w.symm.left).2 ((C.unif.base_piece le_rfl).le (on.supp (f.rightExact.supp_tor _ n s)))
  obtain rfl := (C.unif.component A).unique hA (C.unif.piece_mono le_rfl (by simp) (by simp) both)
  rw [Function.comp_apply, Covering.Piece.coeff_of_mem (C.unif.piece_mono le_rfl (by simp) (by simp) both), Covering.comap_move, pt_generic_cut]
  simp [f]

theorem degreeAt_apart (a : (A.scale 1).Window A) (b : (B.scale 1).Window B) (h : ∀ γ : Γ, ¬Meets A (γ • B)) (m : M) :
    C.degreeAt ρ A (C.cycle ρ (B.scale 1) B m) = 0 := by
  rw [degreeAt, Covering.against, LinearMap.comp_apply, LinearMap.comp_apply, C.pull_cycle ρ a b,
    Covering.Hom.pull_of_eq_zero _ ((C.on_sheaf b).mono ((C.unif.component B).base_subset_dom m)) fun y s => ?_, map_zero, map_zero]
  obtain ⟨x, l, top⟩ := ((C.X.cutMap (C.ideal A)).pt y).exists_isMax
  obtain ⟨z, hA, rfl⟩ := (C.exists_pair_iff le_rfl).2 ⟨(C.generic_le_iff a).1 (le_trans (Ideal.mk_ker.ge.trans (Map.Onto.ker_le (C.X.cutMap _) y)) l), top⟩
  obtain ⟨γ, hB⟩ := (C.unif.pt_mem_image le_rfl).1 <| (C.generic_le_iff b).1 (le_trans (le_of_supp s) l)
  have both := Pair.between_sup_inf.2 ⟨hA, Pair.smul_on.1 hB⟩
  rw [← Lat.scale_sup] at both
  exact h γ⁻¹ ⟨both.le, both.level_le, both.le_level⟩

theorem degreeAt_sum {f : Lat 𝔖.F.O 𝔖.F.K (𝔖.m + 1) → M} (inv : ∀ (γ : Γ) A, f (γ • A) = ρ γ (f A)) (a : (A.scale 1).Window A) {x : ℕ}
    (l : x < 𝔖.m + 1) {R} (reps : IsReps Γ (fun A : Lat 𝔖.F.O 𝔖.F.K (𝔖.m + 1) => A.level = x + 1) R) :
    C.degreeAt ρ A (∑ B ∈ R, C.cycle ρ (B.scale 1) B (f B)) = ∑ B ∈ Lat.between (A.scale 1) (A.scale (-1)) (x + 1), (Gram.meet 𝔖.F.p A B : ℂ) • f B := by
  classical
  rw [← sum_filter_of_ne (s := Lat.between ..) (p := Meets A) fun B _ n => by_contra fun h => n (by simp [Gram.meet, h]), map_sum, eq_comm]
  choose! γ m using fun B => reps.exists_smul (x := B)
  have e (γ : Γ) {B} (h : Meets A B) : (Gram.meet 𝔖.F.p A B : ℂ) • f B = C.degreeAt ρ A (C.cycle ρ ((γ • B).scale 1) (γ • B) (f (γ • B))) := by
    rw [inv, Subgroup.smul_def, ← Lat.sl_smul_scale, cycle_smul, C.degreeAt_cycle ρ h]
  have lev {B} (h : B ∈ {B ∈ Lat.between (A.scale 1) (A.scale (-1)) (x + 1) | Meets A B}) := (Lat.mem_between.1 (mem_filter.1 h).1)
  refine sum_of_injOn (fun B => γ B • B) (fun B h B' h' eq => ?_) (fun B h => m B (lev h).2.2) (fun B h n => ?_) fun B h => e _ (mem_filter.1 h).2
  · have eq : ((γ B')⁻¹ * γ B).1 • B = B' := (mul_smul ..).trans (inv_smul_eq_iff.2 eq)
    rwa [IsSmallLattice.small _ ((γ B')⁻¹ * γ B).2 B (by
      rw [eq]; exact (Lat.scale_le_scale.2 (lev h).2.1).trans (le_trans (by simpa using Lat.scale_anti (by simp)) (lev h').1)), one_smul] at eq
  refine C.degreeAt_apart ρ a (window l (reps.mem h)) (fun δ meets => n ⟨δ • B, mem_filter.2 ⟨reps.smul δ h ▸ meets.mem, meets⟩, ?_⟩) _
  have := m _ (reps.smul δ h)
  simp only [smul_smul] at this ⊢
  rw [reps.free h this, one_smul]

theorem degreeAt_eq {f : Lat 𝔖.F.O 𝔖.F.K (𝔖.m + 1) → M} (eigen : Lat.IsEigen α f) (inv : ∀ (γ : Γ) A, f (γ • A) = ρ γ (f A)) {x y : ℕ}
    (hx : x < 𝔖.m + 1) (hy : y < 𝔖.m + 1) (e : A.level = y + 1) {R} (reps : IsReps Γ (fun A : Lat 𝔖.F.O 𝔖.F.K (𝔖.m + 1) => A.level = x + 1) R) :
    C.degreeAt ρ A (∑ B ∈ R, C.cycle ρ (B.scale 1) B (f B)) =
      (scaling 𝔖.F.O (𝔖.m + 1) 𝔖.F.p y * scaling 𝔖.F.O (𝔖.m + 1) 𝔖.F.p x * form α y x / (-𝔖.F.p) ^ 𝔖.m : ℂ) • f A := by
  rw [C.degreeAt_sum ρ inv (window hy e) hx reps, sum_meet eigen (by simp) hx hy e]; simp

variable [IsGround 𝔖.k] {Ω : Type} [MeasurableSpace Ω] [MulAction Γ Ω] {𝒞 : Colours Ω} [𝒞.Invariant Γ] [C.unif.cover.IsLamination 𝒞]
  {f : Lat 𝔖.F.O 𝔖.F.K (𝔖.m + 1) → Ω → ℂ} (big : 0 < 𝔖.m) (h : IsEigenform Γ α f) (reg : ∀ A, 𝒞.Regulated (f A)) (gen : IsGeneric 𝔖.F.q α)
include C big h reg gen

theorem hasSign : HasSign 𝔖.F.p 𝒞.μ f := fun T sub c ν ⟨x₀, c0, A₀, level, live⟩ eq => by
  choose R reps using IsSmallLattice.exists_isReps Γ
  obtain ⟨H, pos⟩ := C.exists_pos
  let g A := 𝒞.toCoeff (reg A).seq
  have linear {ι : Type} (s : Finset ι) (a : ι → ℂ) (B : ι → _) (b : ℂ) A (e : ∑ i ∈ s, a i • f (B i) = b • f A) : ∑ i ∈ s, a i • g (B i) = b • g A := by
    simp only [g, ← map_smul, ← map_sum]
    congr 1; ext n ω; simpa using congrFun e ω
  have inv (γ : Γ) A : g (γ • A) = 𝒞.rep Γ γ (g A) := congrArg 𝒞.toCoeff (by ext n ω; simpa using h.invariant γ A (γ⁻¹ • ω))
  have eigen : Lat.IsEigen α g := fun j A => by simpa using linear (Lat.up j A) 1 id _ A (by simpa using h.eigen j A)
  have lt (x : T) : x.1 < 𝔖.m + 1 := mem_range.1 (sub x.2)
  let ι := (x : T) × R (x + 1)
  have w (i : ι) : (i.2.1.scale 1).Window i.2 := window (lt i.1) ((reps _).mem i.2.2)
  let γ (A : Lat 𝔖.F.O 𝔖.F.K (𝔖.m + 1)) := Classical.epsilon fun γ => (C.generic (A.scale 1) A, γ) ∈ (C.unif.component A).pts
  have test : ∑ i : ι, C.unif.cover.cyc (𝒞.rep Γ) (C.generic (i.2.1.scale 1) i.2) (c i.1 • 𝒞.rep Γ (γ i.2)⁻¹ (g i.2)) =
      ∑ x : T, c x • ∑ A ∈ R (x + 1), C.cycle (𝒞.rep Γ) (A.scale 1) A (g A) := by
    simp only [ι, Fintype.sum_sigma, smul_sum, ← sum_coe_sort (R _), map_smul]
    congr! 3 with x _ A
    simp only [cycle, w ⟨x, A⟩, ite_true]; rfl
  refine Sign.sign (𝒞 := 𝒞) (C := C.unif.cover) (f := fun i : ι => c i.1 • 𝒞.rep Γ (γ i.2)⁻¹ (g i.2))
    (fun i => C.unif.image_subset ((C.generic_le_iff (w i)).1 le_rfl)) (fun i => C.smooth_generic (w i)) (C.polarises pos).ample ?_
    (fun i => C.dim_component (w i)) C.dim_eq ?_ fun i => ?_
  · obtain ⟨δ, m⟩ := (reps _).exists_smul level
    refine ⟨⟨x₀, _, m⟩, 𝒞.rep Γ (γ (δ • A₀))⁻¹ (𝒞.rep Γ δ (star (g A₀))), ?_⟩
    simp only [inv, smul_mul_assoc, ← Colours.rep_mul, map_smul, Colours.mean_rep]
    rw [Colours.star_toCoeff, ← map_mul, Colours.mean_eq (z := (∫ ω, ‖f A₀ ω‖ ^ 2 ∂𝒞.μ : ℝ)) (by simp [Complex.mul_conj', ← integral_complex_ofReal])]
    obtain ⟨b, bound⟩ := h.bounded A₀
    rw [smul_ne_zero_iff, Complex.ofReal_ne_zero, Ne, Ne, integral_eq_zero_iff_of_nonneg (fun _ => sq_nonneg _)
      (MemLp.of_bound (h.measurable A₀).aestronglyMeasurable b (.of_forall bound)).norm.integrable_sq]
    exact ⟨c0, by simpa [Filter.EventuallyEq] using live⟩
  · rw [test, map_sum]
    exact sum_eq_zero fun x _ => by rw [map_smul, C.primitive _ big eigen gen inv (Nat.le_of_lt_succ (lt x)) (reps _), smul_zero]
  · apply (𝒞.rep Γ).apply_bijective (γ i.2) |>.1
    refine (show C.degreeAt (𝒞.rep Γ) i.2 _ = (ν * c i.1) • g i.2 from ?_).trans (by simp [mul_smul])
    have := eq i.1 i.2 ((reps _).mem i.2.2)
    rw [test, map_sum]
    simp only [map_smul, fun x => C.degreeAt_sum _ inv (w i) (lt x) (reps _), smul_sum (s := Lat.between _ _ _), smul_smul, sum_sigma'] at this ⊢
    exact linear _ _ _ _ _ this

variable [MeasurableConstSMul Γ Ω] [SMulInvariantMeasure Γ Ω 𝒞.μ]

open scoped ComplexOrder in
theorem trace_le (live : ∃ A, A.level = 0 ∧ ¬f A =ᵐ[𝒞.μ] 0) : (∑ i, α i) * ∑ i, (α i)⁻¹ ≤ (𝔖.m + 1 : ℕ) ^ 2 :=
  trace_le_of_hasSign h (IsSmallLattice.exists_isReps Γ) (by omega) live (Nat.cast_pos.2 𝔖.F.p_pos) (C.hasSign big h reg gen)

theorem tempered (live : ∃ A, ¬f A =ᵐ[𝒞.μ] 0) (unit : ‖∏ i, α i‖ = 1) : ∀ i, ‖α i‖ = 1 :=
  tempered_of_hasSign h (IsSmallLattice.exists_isReps Γ) live unit (Nat.cast_pos.2 𝔖.F.p_pos) (C.hasSign big h reg gen)
end RamanujanBound.Tube.Setup.Carrier

namespace RamanujanBound
theorem Tube.Setup.genericTempered (𝔖 : Setup) [IsGround 𝔖.k] (two : 2 ≤ 𝔖.m) : GenericTempered 𝔖.F.O 𝔖.F.K (𝔖.m + 1) := by
  have := Sign.locallyFinite 𝔖.k 𝔖.F.p
  obtain ⟨Γ, fg, algebraic, _⟩ := exists_smallLattice 𝔖.F (𝔖.m + 1)
  obtain ⟨C⟩ := 𝔖.nonempty_carrier Γ two
  refine ⟨Γ, fg, algebraic, fun Ω _ _ _ μ _ _ α f h live gen => ?_⟩
  obtain ⟨S, fin, φ, onto⟩ := Group.fg_iff_exists_freeGroup_hom_surjective.1 ((Group.fg_iff_subgroup_fg Γ).2 fg)
  have := fin.to_subtype
  have := onto.countable
  have : MeasureTheory.SMulInvariantMeasure Γ Ω (Sign.borel μ).μ := ‹_›
  have := C.unif.cover.isLamination_of_adelic 𝔖.F.p (Sign.borel μ) fun _ => id
  exact C.tempered (𝒞 := Sign.borel μ) (by omega) h
    (fun A => (h.bounded A).elim fun _ => Colours.Regulated.of_bounded (𝒞 := Sign.borel μ) (f := f A) fun _ m => h.measurable A m) gen live

instance localLaw : LocalLaw := ⟨fun p _ O K _ _ _ _ _ _ _ _ _ _ n three large => by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_one.2 (by omega : 0 < n)
  let F : Local := { p, O, K }
  exact @Tube.Setup.genericTempered ⟨F, AlgebraicClosure F.𝔽, m, F.f_pos.nat_succ_le.lt_of_ne fun e => large (F.q_eq.trans (e ▸ pow_one p))⟩
    (.of_finite F.𝔽 (AlgebraicClosure F.𝔽)) (Nat.le_of_succ_le_succ three)⟩
end RamanujanBound
