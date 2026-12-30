import Gln.GaussianModel.ArthurParameters.Ramified.Tempered.Main
import Gln.GaussianModel.ArthurParameters.Spectrum.Induction.LocalParabolic

set_option backward.isDefEq.respectTransparency false
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace SectionsAndComplements.Close.SplitReductiveGroups
open ArthurParameters ArthurParameters.Ramified.Tempered NumberField IsDedekindDomain Matrix
open ArthurParameters.Chevalley (char)
open scoped Pointwise
variable {ι κ n m E : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ] [Fintype n] [DecidableEq n] [Fintype m] [DecidableEq m]
  [Field E] [NumberField E] {C : Cartan ι} {D : Datum C κ} (G : Split D n) (F : Chevalley C m) (v : HeightOneSpectrum (𝓞 E))

local notation "K" => HeightOneSpectrum.adicCompletion E v
local notation "O" => HeightOneSpectrum.adicCompletionIntegers E v

def borelUnipotentImage : Subgroup (G.points K) := (((G.cover F).U K C.reg).subgroupOf _).map (G.proj F)

def tr (μ : κ → ℤ) : G.points K := G.tor ((Spectrum.disc v).τ ^ μ ·)

theorem tr_add (μ ν : κ → ℤ) : tr G v (μ + ν) = tr G v μ * tr G v ν :=
  (congrArg G.tor (funext fun k => _root_.zpow_add _ (μ k) (ν k))).trans (map_mul G.tor _ _)

theorem tr_zero : tr G v 0 = 1 := (congrArg G.tor (funext fun _ => zpow_zero _)).trans (map_one G.tor)

theorem tr_neg (μ : κ → ℤ) : tr G v (-μ) = (tr G v μ)⁻¹ := eq_inv_of_mul_eq_one_left (by rw [← tr_add, neg_add_cancel, tr_zero])

theorem mem_unip {u : G.points K} : u ∈ borelUnipotentImage G F v ↔ ∃ x : (G.cover F).points K, x.1 ∈ (G.cover F).U K C.reg ∧ G.proj F x = u := Iff.rfl

theorem twist_mem_U (χ : ι → Kˣ) {x : F.points K} (p : x.1 ∈ F.U K C.reg) : (twist F χ x).1 ∈ F.U K C.reg := by
  obtain ⟨y, q, e⟩ := F.U_le C.reg (H := (((F.U K C.reg).subgroupOf _).comap (twist F χ)).map (Subgroup.subtype _))
    (fun α pos c => ⟨Change.KatoIdentity.root F α c, by
      change (twist F χ _).1 ∈ F.U K C.reg
      rw [twist_root]
      exact F.x_mem_U α _ pos _, rfl⟩) p
  obtain rfl : y = x := Subtype.ext e
  exact q

theorem unip_tor (z : κ → Kˣ) : ∀ u ∈ borelUnipotentImage G F v, G.tor z * u * (G.tor z)⁻¹ ∈ borelUnipotentImage G F v := by
  rintro _ ⟨x, p, rfl⟩
  exact ⟨_, twist_mem_U (G.cover F) v _ p, proj_twist F G z x⟩

theorem unip_conj (μ : κ → ℤ) : ∀ u ∈ borelUnipotentImage G F v, tr G v μ * u * (tr G v μ)⁻¹ ∈ borelUnipotentImage G F v := unip_tor G F v _

theorem isUnipotent_of_mem {u : G.points K} (h : u ∈ borelUnipotentImage G F v) : G.IsUnipotent u.1 := by
  obtain ⟨x, p, rfl⟩ := h
  exact G.isUnipotent_proj F ((G.cover F).isUnipotent_iff.2 p)

theorem tor_mem_integral {z : κ → Kˣ} (h : ∀ k, z k ∈ (O).toSubring.toSubmonoid.units) : G.tor z ∈ G.integral v :=
  ⟨_, (G.tor fun k => (Units.mkOfMulEqOne ⟨_, (h k).1⟩ ⟨_, (h k).2⟩ (Subtype.ext (z k).mul_inv) : Oˣ)).2,
    (G.map_torus _ _).trans (congrArg G.torus (funext fun _ => Units.ext rfl))⟩

theorem map_le_entries {R S : Type} [CommRing R] [CommRing S] (f : R →+* S) (A : Subring S) (h : ∀ c, f c ∈ A) :
    ((G.points R).map (GeneralLinearGroup.map f)).subgroupOf (G.points S) ≤ entriesIn G A := by
  rintro ⟨_, _⟩ ⟨y, -, rfl⟩
  exact ⟨fun a b => h (y.1 a b), fun a b => h (y⁻¹.1 a b)⟩

theorem integral_le : G.integral v ≤ entriesIn G (O).toSubring := map_le_entries G (algebraMap O K) _ fun c => c.2

include F in
theorem exists_factors_of_entries {x : G.points K} (mem : x ∈ entriesIn G (O).toSubring) :
    ∃ z, (∀ k, z k ∈ (O).toSubring.toSubmonoid.units) ∧ ∃ s ∈ (G.cover F).integral v, x = G.tor z * G.proj F s := by
  obtain ⟨z, u, k, p, q, e⟩ := iwasawa F G (Spectrum.disc v) x
  replace q := ((G.cover F).mem_integral_hyper v).2 q
  rw [e, mul_mem_cancel_right ((proj_mem_over F v G).2 q)] at mem
  obtain ⟨a, b⟩ := tor_mem F G p mem
  rw [mul_mem_cancel_left a, proj_mem_over] at mem
  exact ⟨z, b, _, mul_mem mem q, by rw [e, mul_assoc, map_mul]⟩

theorem integral_eq : G.integral v = entriesIn G (O).toSubring := by
  classical
  refine le_antisymm (integral_le G v) fun x mem => ?_
  obtain ⟨z, b, s, q, rfl⟩ := exists_factors_of_entries G C.standard v mem
  exact mul_mem (tor_mem_integral G v b) ((G.proj_mem_integral _ v).2 q)

theorem mem_integral_iff {x : G.points K} : x ∈ G.integral v ↔ (∀ a b, x.1.1 a b ∈ O) ∧ ∀ a b, x⁻¹.1.1 a b ∈ O := by
  rw [integral_eq]; rfl

theorem isOpen_integral : IsOpen (G.integral v : Set (G.points K)) := by
  rw [integral_eq]
  exact (Submonoid.isOpen_units (U := ((O).toSubring.matrix (n := n)).toSubmonoid) (Valued.isOpen_valuationSubring K).matrix).preimage
    continuous_subtype_val

theorem continuous_proj : Continuous (G.proj F (R := K)) := continuous_induced_rng.2 (isBlock_proj F v G).continuous

theorem isCompact_integral : IsCompact (G.integral v : Set (G.points K)) := by
  classical
  have t := (isCompact_univ_pi fun _ : κ => Submonoid.units_isCompact (S := (O).toSubring.toSubmonoid) (Arithmetic.isCompact_integers v)).image
    (continuous_tor G)
  refine (t.mul (((G.cover C.standard).isCompact_integral v).image (continuous_proj G _ v))).of_isClosed_subset
    (Subgroup.isClosed_of_isOpen _ (isOpen_integral G v)) fun x mem => ?_
  obtain ⟨z, b, s, q, rfl⟩ := exists_factors_of_entries G C.standard v (integral_le G v mem)
  exact Set.mul_mem_mul (Set.mem_image_of_mem _ fun k _ => b k) (Set.mem_image_of_mem _ q)

end SectionsAndComplements.Close.SplitReductiveGroups
