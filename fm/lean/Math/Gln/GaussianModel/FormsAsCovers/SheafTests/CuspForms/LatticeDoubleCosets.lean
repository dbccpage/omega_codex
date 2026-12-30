import Gln.GaussianModel.FormsAsCovers.SheafTests.CuspForms.IntegralBasis
import Gln.GaussianModel.FormsAsCovers.SheafTests.GlobalAtlas.Defs
import Gln.GaussianModel.Ramanujan.Automorphic.Spectrum.CongruenceSubgroups

noncomputable section

namespace FormsAsCovers.Tests.Cusp

open Grand Grand.𝔸 FormsAsCovers.Tube NumberField Global
open RamanujanBound.Cusp (GA global compArch)
open RamanujanBound.Change (detPos)
open RamanujanBound.Cusp.Spectrum (principal)
open Grand.Cusp (unitsOff mem_unitsOff_empty)

variable {n N : ℕ} [NeZero N] {x y : Frame n}

theorem adelic_injective : Function.Injective (adelic (n := n)) := fun _ _ e =>
  Prod.ext (Units.ext (Matrix.ext fun i j => congrArg (fun g => (g.1 i j).1) e))
    (Units.ext (Matrix.ext fun i j => Subtype.ext (congrArg (fun g => (g.1 i j).2) e)))

theorem realGL_adelic : realGL (adelic x) = x.1 := realGL_joinGL ..

theorem adelic_int (γ : GL (Fin n) ℤ) : adelic (intCastGL ℝ γ, intCastGL Zhat γ) = ratGL (intCastGL ℚ γ) :=
  Units.ext (Matrix.ext fun i j => (map_intCast (algebraMap ℚ 𝔸) (γ.1 i j)).symm)

theorem mark_int (γ : GL (Fin n) ℤ) : mark N (intCastGL ℝ γ, intCastGL Zhat γ) = (intCastGL ℝ γ, intCastGL _ γ) :=
  Prod.ext rfl (Units.ext (Matrix.ext fun i j => map_intCast (residue N) (γ.1 i j)))

theorem span_rat {γ} (e : adelic x * ratGL γ = adelic y) : span N x = span N y := by
  have int {γ} {x : Frame n} (e : ratGL γ = adelic x) : ∃ A, (Int.castRingHom ℚ).mapMatrix A = γ.1 := by
    choose A h using fun i j => (algebraMap_mem_Zhat (q := γ.1 i j)).1 (show ((ratGL γ).1 i j).2 ∈ Zhat from e ▸ (x.2.1 i j).2)
    exact ⟨.of A, Matrix.ext h⟩
  rw [← eq_inv_mul_iff_mul_eq, ← map_inv, ← map_mul] at e
  obtain ⟨⟨A, a⟩, B, b⟩ := And.intro (int e) (int (γ := γ⁻¹) (by rw [map_inv, e, ← map_inv]))
  have : A * B = 1 := Matrix.map_injective (Int.cast_injective (α := ℚ)) ((map_mul (Int.castRingHom ℚ).mapMatrix ..).trans (by rw [a, b]; simp))
  obtain ⟨δ, rfl⟩ : ∃ δ, intCastGL ℚ δ = γ := ⟨⟨A, B, this, mul_eq_one_comm.1 this⟩, Units.ext a⟩
  rw [← adelic_int, adelic_injective.eq_iff, eq_inv_mul_iff_mul_eq] at e
  exact Global.lattice_eq.2 ⟨δ, by rw [← e, map_mul, mark_int]; exact ⟨rfl, rfl⟩⟩

theorem mark_eq : mark N x = mark N y ↔ x.1 = y.1 ∧ ∀ i j, (x.2.1 i j).1 - (y.2.1 i j).1 ∈ multiples N := by
  refine Prod.ext_iff.trans (and_congr_right' (Units.ext_iff.trans (Matrix.ext_iff.symm.trans (forall₂_congr fun i j =>
    .trans ?_ ((Window.mk 1 N N (one_mul N) (NeZero.ne N)).residue_eq_zero (y := x.2.1 i j - y.2.1 i j))))))
  rw [map_sub, sub_eq_zero]; rfl

variable [HasField n] [IsPrincipalIdealRing (𝓞 (Fld n))] {g h : GA (frank n) (Fld n)}

theorem rep_eq_adelic : rep n g = adelic x ↔ resGL n g = Frame.toGL x := by rw [rep_eq]; exact reframe.symm_apply_eq

theorem mem_frames : x ∈ frames n ↔ ∃ g, rep n g = adelic x := by
  simp only [rep_eq_adelic, frames, ← range_restrictScalarsGL]; rfl

theorem exists_frame (m : g ∈ unitsOff (frank n) ∅) : ∃ x, rep n g = adelic x := by
  have int {g} (m : g ∈ unitsOff (frank n) ∅) : ∀ i j, ((rep n g).1 i j).2 ∈ Zhat := by
    rw [val_rep, repMat_mem]; exact fun i j => (mem_unitsOff_empty.1 m i j).1
  obtain ⟨k, e⟩ := (mem_integralGL (k := finiteGL (rep n g))).2 ⟨int m, by rw [← map_inv, ← map_inv]; exact int (inv_mem m)⟩
  exact ⟨(realGL (rep n g), k), (joinGL_parts _).symm.trans (congrArg _ e.symm)⟩

theorem mem_of_frame (e : rep n g = adelic x) : g ∈ unitsOff (frank n) ∅ := by
  have int {g x} (e : rep n g = adelic x) := (repMat_mem (A := g.1)).1 (by rw [← val_rep, e]; exact fun i j => (x.2.1 i j).2)
  exact mem_unitsOff_empty.2 fun i j => ⟨int e i j, int (g := g⁻¹) (x := x⁻¹) (by simp only [map_inv, e]) i j⟩

theorem mem_principal (e : rep n g = adelic x) : g ∈ principal (frank n) N (Fld n) ↔ mark N x = 1 := by
  have k {g x} (e : rep n g = adelic x) : (∀ i j, (g.1 - 1) i j ∈ RamanujanBound.Cusp.Spectrum.multiple N (Fld n)) ↔ mark N x = 1 := by
    have a : compArch g = 1 ↔ x.1 = 1 := by
      rw [← realGL_restrictScalarsGL_eq_one, ← reframe_rep, e]; simp [reframe, realGL_adelic]
    have b := repMat_multiples (A := g.1 - 1) (NeZero.ne N)
    rw [map_sub, map_one, ← val_rep, e, ← Units.val_one (α := Matrix (Fin n) (Fin n) 𝔸), ← map_one adelic] at b
    simp only [RamanujanBound.Cusp.Spectrum.mem_multiple, forall_and, ← RamanujanBound.Cusp.Spectrum.compArch_eq_one]
    rw [← map_one (mark N), mark_eq]
    exact a.and b.symm
  exact ((k e).and (k (g := g⁻¹) (x := x⁻¹) (by simp only [map_inv, e]))).trans (by simp only [map_inv, inv_eq_one, and_self])

theorem exists_global (g) : ∃ x γ, rep n (g * global γ) = adelic x :=
  let ⟨γ, m⟩ := exists_basis g; (exists_frame m).imp fun _ e => ⟨γ, e⟩

variable (N) in
@[irreducible] def lattice (g : GA (frank n) (Fld n)) : Lattices n N := span N (exists_global g).choose

theorem lattice_rat {γ} (e : rep n g * ratGL γ = adelic x) : lattice N g = span N x := by
  obtain ⟨δ, o⟩ := (exists_global g).choose_spec
  rw [lattice]
  exact span_rat (γ := ((coords n).mat⁻¹ * restrictScalarsRat₂ n δ * (coords n).mat)⁻¹ * γ) (by
    rw [← o, ← e, map_mul (rep n), rep_global, mul_assoc, ← map_mul, mul_inv_cancel_left])

theorem lattice_frame (e : rep n g = adelic x) : lattice N g = span N x := lattice_rat (γ := 1) (by simpa)

theorem lattice_toGL (m : x ∈ frames n) : lattice N ((resEquiv n).symm ⟨Frame.toGL x, m⟩) = span N x :=
  lattice_frame (rep_eq_adelic.2 (restrictScalarsGL_symm ..))

theorem lattice_global (γ) : lattice N (g * global γ) = lattice N g := by
  obtain ⟨x, δ, e⟩ := exists_global (g * global γ)
  exact (lattice_rat (by rwa [map_mul, rep_global] at e)).trans (lattice_rat (by rwa [mul_assoc, ← map_mul global, map_mul, rep_global] at e)).symm

theorem lattice_level (m : h ∈ principal (frank n) N (Fld n)) : lattice N (h * g) = lattice N g := by
  obtain ⟨x, γ, e⟩ := exists_global g
  obtain ⟨y, o⟩ := exists_frame (Grand.Cusp.mem_unitsOff.2 fun v _ => RamanujanBound.Cusp.Spectrum.comp_mem m v)
  rw [← lattice_global γ, ← lattice_global (g := g) γ, lattice_frame e, mul_assoc, lattice_frame (x := y * x) (by rw [map_mul, e, o, map_mul]),
    span, map_mul, (mem_principal o).1 m, one_mul, span]

theorem exists_coset (e : lattice N g = lattice N h) : ∃ k ∈ principal (frank n) N (Fld n), ∃ γ, h = k * g * global γ := by
  obtain ⟨⟨x, γ, a⟩, y, γ', b⟩ := And.intro (exists_global g) (exists_global h)
  rw [← lattice_global γ, ← lattice_global (g := h) γ', lattice_frame a, lattice_frame b] at e
  obtain ⟨δ, p, q⟩ := Global.lattice_eq.1 e
  have r : realGL (resGL n ((g * global γ)⁻¹ * (h * global γ'))) = realGL (ratGL ((coords n).mat * intCastGL ℚ δ * (coords n).mat⁻¹)) := by
    rw [← reframe_rep, map_mul (rep n), map_inv, a, b]
    simp only [reframe, MulAut.conj_apply, map_mul realGL, map_mul ratGL, map_inv, ← adelic_int, realGL_adelic, show y.1 = x.1 * _ from p, inv_mul_cancel_left]
  obtain ⟨ε, o⟩ := exists_restrictScalarsRat_eq (n := n) (g := (coords n).mat * intCastGL ℚ δ * (coords n).mat⁻¹) <| mem_linearIn.2 fun c =>
    Commute.of_map (f := (algebraMap ℚ ℝ).mapMatrix) (Matrix.map_injective (algebraMap ℚ ℝ).injective) (by
      have := mem_linearIn.1 (r ▸ (mem_linearGL_parts.1 (restrictScalarsGL_mem ..)).1) c
      rw [multIn_eq] at this; rw [multIn_rat]
      generalize (coords n).mat * intCastGL ℚ δ * (coords n).mat⁻¹ = A at this
      rwa [show (realGL (ratGL A)).1 = (algebraMap ℚ ℝ).mapMatrix A.1 from Matrix.ext fun i j => by simp [realGL, ratGL]] at this)
  have o : rep n (global ε) = adelic (intCastGL ℝ δ, intCastGL Zhat δ) := by rw [rep_global, o, adelic_int]; congr 1; group
  refine ⟨h * global γ' * (g * global γ * global ε)⁻¹, (mem_principal (x := y * (x * (intCastGL ℝ δ, intCastGL Zhat δ))⁻¹) ?_).2 ?_, γ * ε * γ'⁻¹, ?_⟩
  · rw [map_mul, b, map_inv, map_mul, a, o, map_mul, map_inv, map_mul]
  · rw [map_mul, map_inv, map_mul, mark_int, mul_inv_eq_one]; exact Prod.ext p q
  · simp only [map_mul, map_inv]; group

theorem spot_lattice : spot (lattice N g) = detPos g := by
  obtain ⟨x, γ, e⟩ := exists_global g
  rw [← lattice_global γ, lattice_frame e, spot_span, ← show absDet (adelic x) = _ from absDet_joinGL x.1 ⟨x.2, rfl⟩, ← e, absDet_rep,
    map_mul, Grand.Cusp.detNorm_global, mul_one, Grand.Cusp.log_detNorm, neg_neg]

variable {V : Type} [Zero V] {φ : GA (frank n) (Fld n) → V} {z : Lattices n N}

variable (N) in
def value (φ : GA (frank n) (Fld n) → V) : Lattices n N → V := Function.extend (lattice N) (φ ·⁻¹) 0

theorem value_lattice (left : ∀ γ g, φ (global γ * g) = φ g) (level : ∀ h ∈ principal (frank n) N (Fld n), ∀ g, φ (g * h) = φ g) :
    value N φ (lattice N g) = φ g⁻¹ :=
  Function.FactorsThrough.extend_apply (g := (φ ·⁻¹)) (fun g h e => by
    obtain ⟨k, m, γ, rfl⟩ := exists_coset e
    simp only [mul_inv_rev, ← map_inv, left, level _ (inv_mem m)]) ..

theorem value_zero (o : ¬∃ g, lattice N g = z) : value N φ z = 0 := Function.extend_apply' _ _ _ o

end FormsAsCovers.Tests.Cusp
