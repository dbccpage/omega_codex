import Gln.Results.AllFields.AdelicFamilies.CentralIdeles

set_option autoImplicit false

open NumberField IsDedekindDomain Filter Matrix Topology
open scoped Classical nonZeroDivisors

noncomputable section
attribute [-instance] AutomorphicRepresentationsGL.instFintypeRP AutomorphicRepresentationsGL.instFintypeCP
namespace MainClauses.ArithmeticGeometry.Congruence.Fam
open RamanujanSelberg (G Pl Ad blockScalarDiagonal finitePlaceEmbedding KO Unif)
open AutomorphicRepresentation (InfiniteAdeleSpace FiniteAdeleRingOf jArch finiteAdelicInclusion rt)

variable {F : Type} [Field F] [NumberField F]

open GeneralLinearForms.MainStatements₂ (HasLevel FiniteLevel)
open GeneralLinearForms.MainStatements₂.Spectrum (infPart)
open FlathDecomposition (RealPlace ComplexPlace realPlaceEmbedding₂ complexPlaceAdelicEmbedding)

def sg (g : GL (Fin 2) (InfiniteAdeleSpace F)) (w : RealPlace F) : ℝ := g.val.det.1 w
theorem realPlaceFactor_mul (g h : GL (Fin 2) (InfiniteAdeleSpace F)) (w) : sg (g * h) w = sg g w * sg h w := by rw [sg, Units.val_mul, det_mul]; rfl
theorem realPlaceFactor_one (w : RealPlace F) : sg 1 w = 1 := by rw [sg, Units.val_one, det_one]; rfl
theorem realPlaceFactor_ne_zero (g : GL (Fin 2) (InfiniteAdeleSpace F)) (w) : sg g w ≠ 0 := left_ne_zero_of_mul_eq_one (b := sg g⁻¹ w) (by rw [← realPlaceFactor_mul, mul_inv_cancel, realPlaceFactor_one])
theorem realPlaceFactor_mul_pos_iff (g h : GL (Fin 2) (InfiniteAdeleSpace F)) (w) : 0 < sg (g * h) w ↔ (0 < sg g w ↔ 0 < sg h w) := by
  rw [realPlaceFactor_mul, mul_pos_iff]
  rcases (realPlaceFactor_ne_zero g w).lt_or_gt with a | a <;> rcases (realPlaceFactor_ne_zero h w).lt_or_gt with c | c <;> simp [a, c, a.not_gt, c.not_gt]
theorem pos_mul {g h : GL (Fin 2) (InfiniteAdeleSpace F)} : Positive (g * h) ↔ ∀ w, (0 < sg g w ↔ 0 < sg h w) := forall_congr' (realPlaceFactor_mul_pos_iff g h)
theorem pos_one : Positive (1 : GL (Fin 2) (InfiniteAdeleSpace F)) := fun w => one_pos.trans_eq (realPlaceFactor_one w).symm
theorem pos_of {g h : GL (Fin 2) (InfiniteAdeleSpace F)} (a : Positive g) (c : Positive h) : Positive (g * h) := pos_mul.2 fun w => iff_of_true (a w) (c w)
theorem pos_left {g h : GL (Fin 2) (InfiniteAdeleSpace F)} (a : Positive (g * h)) (c : Positive h) : Positive g := fun w => (pos_mul.1 a w).2 (c w)
theorem positive_scalarMatrix (z : (InfiniteAdeleSpace F)ˣ) : Positive (blockScalarDiagonal 2 z : GL (Fin 2) (InfiniteAdeleSpace F)) := fun w => by
  have e : sg (blockScalarDiagonal 2 z) w = sg (blockScalarDiagonal 1 z * blockScalarDiagonal 1 z) w := by
    rw [sg, sg, ← GeneralLinearGroup.val_det_apply, ← GeneralLinearGroup.val_det_apply, map_mul, det_diagonalUnit_one, det_diagonal_two]
  exact ((realPlaceFactor_mul_pos_iff _ _ w).2 Iff.rfl).trans_eq e.symm

variable {𝔫 𝔠 𝔞 : Ideals F} {I : Ideal (𝓞 F)} {k : RealPlace F → ℤ} {f : Ideals F → Pt F → ℂ} {φ : G F 2 → ℂ} {e : Ideals F → ℂ} {η : (Ad F)ˣ →* ℂ}

theorem signs (d : St_dihedral) (h : Integral 𝔫) (y : GL (Fin 2) (FiniteAdeleRingOf F)) (S : Set (RealPlace F)) :
    ∃ γ 𝔠 𝔞, AdelicLinks 𝔫 𝔠 𝔞 1 (fi γ * y) ∧ ∀ w, 0 < sg (arch γ) w ↔ w ∈ S := by
  obtain ⟨γ, 𝔠, 𝔞, p⟩ := decompose h y
  obtain ⟨t, t0, -, ht⟩ := (d F).2.2 {w | w ∈ S ↔ 0 < sg (arch γ) w} ⊤ top_ne_bot
  let u : Fˣ := Units.mk0 (t : F) (by simpa using t0)
  refine ⟨blockScalarDiagonal 1 u * γ, 1 * 𝔠, idealOfIdele (ιu u) * 𝔞, ?_, fun w => ?_⟩
  · rw [map_mul, mul_assoc, generalLinearGroup_map_diagonalUnit]
    exact (AdelicLinks.diag h _ (mul_div_cancel_right _ _).symm).mul p
  · have : sg (arch (blockScalarDiagonal 1 u)) w = (mixedEmbedding F t).1 w := by
      rw [sg, arch, generalLinearGroup_map_diagonalUnit, ← GeneralLinearGroup.val_det_apply, det_diagonalUnit_one]; rfl
    rw [map_mul, realPlaceFactor_mul_pos_iff, this, ht, Set.mem_ofPred_eq]
    tauto
theorem exists_triple (d : St_dihedral) (h : Integral 𝔫) (x : GL (Fin 2) (InfiniteAdeleSpace F)) (y : GL (Fin 2) (FiniteAdeleRingOf F)) :
    ∃ γ 𝔠 𝔞, AdelicLinks 𝔫 𝔠 𝔞 1 (fi γ * y) ∧ Positive (arch γ * x) :=
  let ⟨γ, 𝔠, 𝔞, p, s⟩ := signs d h y {w | 0 < sg x w}
  ⟨γ, 𝔠, 𝔞, p, pos_mul.2 s⟩

def Values (𝔫 : Ideals F) (k : RealPlace F → ℤ) (f : Ideals F → Pt F → ℂ) (e : Ideals F → ℂ) (φ : G F 2 → ℂ) : Prop :=
  ∀ h y γ 𝔠 𝔞, AdelicLinks 𝔫 𝔠 𝔞 1 (fi γ * y) → Positive (arch γ * h) → φ (jArch h * finiteAdelicInclusion y) = e 𝔠 * lift k (f 𝔞) (arch γ * h)

theorem Values.sum (d : St_dihedral) (h : Integral 𝔫) (V : Values 𝔫 k f e φ) (y) : ∃ (γ : Set (RealPlace F) → _) (c : _ → ℂ) (𝔞 : _ → Ideals F),
    slice φ y = ∑ S, c S • fun x => lift k (f (𝔞 S)) (arch (γ S) * x) := by
  choose γ 𝔠 𝔞 p s using signs d h y
  refine ⟨γ, fun S => e (𝔠 S), 𝔞, funext fun x => ?_⟩
  rw [Finset.sum_apply, Finset.sum_eq_single_of_mem {w | 0 < sg x w} (Finset.mem_univ _)]
  · exact V x y _ _ _ (p _) (pos_mul.2 (s _))
  · intro S _ n
    show _ * lift _ _ _ = 0
    rw [lift, if_neg fun a => n (Set.ext fun w => (s S w).symm.trans (pos_mul.1 a w)), mul_zero]

theorem rat_mul (b : Basic F 2) (γ : GL (Fin 2) F) (h y) :
    GeneralLinearGroup.map (algebraMap F (Ad F)) γ * (jArch h * finiteAdelicInclusion y) = jArch (arch γ * h) * finiteAdelicInclusion (fi γ * y) := by rw [b.parts.2.2.1, mul_parts b]
theorem value (b : Basic F 2) (inv : Invariant φ) (fix : Fixed 𝔫 φ) (cen : HasCharacter η φ) (A : Adelises I k f φ) {h y γ c}
    (p : AdelicLinks 𝔫 𝔠 𝔞 1 (fi γ * y)) (s : Positive (arch γ * h)) (hc : Centre I 𝔫 𝔠 c) : φ (jArch h * finiteAdelicInclusion y) = η (zf c) * lift k (f 𝔞) (arch γ * h) := by
  obtain ⟨t, ht⟩ := fractionalIdeal_surj 𝔞
  have κ : AdelicLinks 𝔫 1 1 1 (blockScalarDiagonal 2 c * (fi γ * y)⁻¹ * blockScalarDiagonal 1 t) :=
    ((p.inv ((MemIdealClosure.self c).cast hc.1) hc.2.1).mul (AdelicLinks.diag p.lev t (by rw [ht, div_one]))).cast (by rw [hc.1, div_self', mul_one])
  rw [← inv γ, rat_mul b, ← fix _ κ, mul_assoc, ← map_mul, scalarDiagonal_mul_comm_two, mul_assoc (fi γ * y)⁻¹, mul_inv_cancel_left, ← A.2 𝔞 t (fractionalIdeal_iff.1 ht) _ s, ← cen, scalarDiagonal_mul_comm_two (zf c),
    scalar_finiteIdele b, mul_assoc (jArch _), ← map_mul, scalarDiagonal_mul_comm_two]
theorem values (b : Basic F 2) (hn : 𝔫.val = I) (inv : Invariant φ) (o : OpenLevel φ) (cen : HasCharacter η φ) (A : Adelises I k f φ) :
    Values 𝔫 k f (fun 𝔠 => η (zf (Classical.epsilon (Centre I 𝔫 𝔠)))) φ := fun _ _ _ _ _ p s =>
  value b inv ((fixed_iff b hn φ).2 ⟨o, A.1⟩) cen A p s (Classical.epsilon_spec (exists_centre hn p.one p.int p.d))
theorem values_of_character (b : Basic F 2) (hn : 𝔫.val = I) {χ} (C : Character I χ η) (inv : Invariant φ) (o : OpenLevel φ) (cen : HasCharacter η φ)
    (A : Adelises I k f φ) : Values 𝔫 k f (fun 𝔠 => χ (num 𝔠)) φ := fun _ _ _ _ _ p s => by
  obtain ⟨c, hc⟩ := exists_centre hn p.one p.int p.d
  rw [value b inv ((fixed_iff b hn φ).2 ⟨o, A.1⟩) cen A p s hc, hc.2.2 χ η C]

theorem rightTranslate_archExtension_eq_smul_iff (b : Basic F 2) {χ : GL (Fin 2) (InfiniteAdeleSpace F) → ℂ} {r} {c : ℂ} : rt (jArch r) (up χ) = c • up χ ↔ ∀ h, χ (h * r) = c * χ h := by
  have e (g : G F 2) : rt (jArch r) (up χ) g = χ (infPart g * r) := by
    show χ (infPart (g * jArch r)) = _
    rw [map_mul, inf_jArch b]
  refine ⟨fun a h => ?_, fun a => funext fun g => (e g).trans (a _)⟩
  have : χ (infPart (jArch h) * r) = c * χ (infPart (jArch h)) := (e _).symm.trans (congrFun a _)
  rwa [inf_jArch b] at this
theorem rightTranslate_eq_smul_iff_slice (b : Basic F 2) {r} {c : ℂ} : rt (jArch r) φ = c • φ ↔ ∀ y h, slice φ y (h * r) = c * slice φ y h := by
  have e (y h) : slice φ y (h * r) = rt (jArch r) φ (jArch h * finiteAdelicInclusion y) := by
    rw [slice, rt, map_mul, mul_assoc, mul_assoc, (b.parts.2.1 r y).2.eq]
  refine ⟨fun a y h => (e y h).trans (congrFun a _), fun a => funext fun g => ?_⟩
  rw [← split b g, ← e, a]; rfl
theorem weighted_of (b : Basic F 2) {J : Type} (ψ : J → G F 2 → ℂ) (H : ∀ r (c : ℂ), (∀ i, rt (jArch r) (ψ i) = c • ψ i) → rt (jArch r) φ = c • φ)
    (h : ∀ i, Weighted k (ψ i)) : Weighted k φ := by
  have re (w : RealPlace F) (x) : (realPlaceEmbedding₂ w x : G F 2) = jArch (infPart (realPlaceEmbedding₂ w x)) := ((b.named _ b.place).1 w).1 x
  have co (w : ComplexPlace F) (x) : (complexPlaceAdelicEmbedding w x : G F 2) = jArch (infPart (complexPlaceAdelicEmbedding w x)) := ((b.named _ b.place).2 w).1 x
  refine ⟨fun w θ => ?_, fun w κ m g => ?_, fun z m => ?_⟩
  · rw [re]; exact H _ _ fun i => by rw [← re]; exact (h i).1 w θ
  · rw [co]
    exact (congrFun (H _ 1 fun i => by rw [← co, one_smul]; exact funext ((h i).2.1 w κ m)) g).trans (one_mul _)
  · exact (H _ 1 fun i => by rw [one_smul]; exact (h i).2.2 z m).trans (one_smul _ _)
theorem Values.weighted (b : Basic F 2) (g : Geometry F k) (d : St_dihedral) (h : Integral 𝔫) (V : Values 𝔫 k f e φ) : Weighted k φ := by
  refine weighted_of b (fun 𝔞 => up (lift k (f 𝔞))) (fun r c a => (rightTranslate_eq_smul_iff_slice b).2 fun y x => ?_) fun 𝔞 => (g.weighted _).1
  obtain ⟨γ, c', 𝔞, s⟩ := V.sum d h y
  rw [s, Finset.sum_apply, Finset.sum_apply, Finset.mul_sum]
  refine Finset.sum_congr rfl fun S _ => ?_
  show _ * lift _ _ _ = c * (_ * lift _ _ _)
  rw [← mul_assoc (arch _), (rightTranslate_archExtension_eq_smul_iff b).1 (a _), mul_left_comm]
theorem slice_laplace (b : Basic F 2) (φ : G F 2 → ℂ) (y) : (∀ w, laplacian (realPlaceEmbedding₂ w) (up (slice φ y)) = up (slice (laplacian (realPlaceEmbedding₂ w) φ) y)) ∧
    ∀ w, laplacian (complexPlaceAdelicEmbedding w) (up (slice φ y)) = up (slice (laplacian (complexPlaceAdelicEmbedding w) φ) y) :=
  ⟨fun w => ((b.named _ b.place).1 w).2.2.2.1 φ y, fun w => ((b.named _ b.place).2 w).2.2.2.1 φ y⟩
theorem section_value (g : Geometry F k) (u : Pt F → ℂ) {p s} (hp : p ∈ upper) (hs : IsSection p s) : lift k u s = u p := by
  rw [← (g.action u).1 p, ← ((g.sections p hp).2 s hs).2 u 1 pos_one, one_mul]

end MainClauses.ArithmeticGeometry.Congruence.Fam
