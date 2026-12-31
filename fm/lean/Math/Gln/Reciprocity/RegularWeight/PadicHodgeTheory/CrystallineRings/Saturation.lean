import Gln.Reciprocity.RegularWeight.PadicHodgeTheory.CrystallineRings.WeightRangeLaw
import Gln.Reciprocity.RegularWeight.Algebra.LiftingAlgebra.Representability
import Gln.Functoriality.SmallRank.GaloisRepresentations.LocalLiftingRings.UniversalProperty
import Gln.Reciprocity.RegularWeight.PadicHodgeTheory.CrystallineRings.LiftingStatements
section

open scoped Matrix Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing PolarisedDeformation IsLocalRing

noncomputable section
namespace FramedDeformation
namespace IdealSaturationQuotient
variable {l : ℕ} [Fact l.Prime] {E : Cf l} {m : ℕ}

def powSaturation {R : Type} [CommRing R] (J : Ideal R) (a : R) : Ideal R where
  carrier := {r | ∃ N : ℕ, a ^ N * r ∈ J}
  zero_mem' := ⟨0, by simp⟩
  add_mem' := by
    rintro x y ⟨N, hN⟩ ⟨M, hM⟩
    refine ⟨N + M, ?_⟩
    have e : a ^ (N + M) * (x + y) = a ^ M * (a ^ N * x) + a ^ N * (a ^ M * y) := by ring
    rw [e]; exact J.add_mem (J.mul_mem_left _ hN) (J.mul_mem_left _ hM)
  smul_mem' := by
    rintro c x ⟨N, hN⟩
    exact ⟨N, by rw [smul_eq_mul, mul_left_comm]; exact J.mul_mem_left c hN⟩

theorem le_powSaturation {R : Type} [CommRing R] (J : Ideal R) (a : R) : J ≤ powSaturation J a :=
  fun r h => ⟨0, by simpa using h⟩

theorem pow_cancel {S : Type} [CommRing S] {b : S} (hb : ∀ z, b * z = 0 → z = 0) :
    ∀ (N : ℕ) (z : S), b ^ N * z = 0 → z = 0
  | 0, z, h => by simpa using h
  | N + 1, z, h => pow_cancel hb N z (hb _ (by rw [← h]; ring))

theorem powSaturation_le {R S : Type} [CommRing R] [CommRing S] (f : R →+* S) {J : Ideal R} {a : R}
    (hJ : J ≤ RingHom.ker f) (ha : ∀ z, f a * z = 0 → z = 0) : powSaturation J a ≤ RingHom.ker f := by
  rintro r ⟨N, hN⟩
  have := hJ hN
  rw [RingHom.mem_ker, map_mul, map_pow] at this
  exact pow_cancel ha N _ this

theorem lift_of {c : ℕ} {B : CompleteNoetherianLocalAlgebra E} {H : Subgroup G} {s : Rep m B.R} (h : JointSmoothStatements.Cong c B H s) :
    IsLift E H (fun _ => 1) (maximalIdeal B.R) s :=
  ⟨h.1, h.2.1, fun g hg i j => ⟨if i = j then 1 else 0, by
    have := Ideal.mul_le_right (h.2.2 g hg i j)
    by_cases hij : i = j <;> simpa [hij, Matrix.sub_apply, Matrix.one_apply] using this, by
    by_cases hij : i = j <;> simp [hij, Matrix.one_apply]⟩⟩

theorem push_pt_comp {R B : CompleteNoetherianLocalAlgebra E} (b : OPt B) (φ : R.R →ₐ[OE E] B.R) (ρ : Rep m R.R) (g : G) :
    push ((OPt.pt (b.comp φ)) : R.R →+* Ql l) ρ g =
      push (b.pt : B.R →+* Ql l) (push (φ : R.R →+* B.R) ρ) g :=
  Units.ext (by ext; rfl)

theorem l_cancel_O (z : OE E) (h : (l : OE E) * z = 0) : z = 0 := by
  have := congrArg (fun w : OE E => (w : Ql l)) h
  simp only [Subring.coe_mul, Subring.coe_natCast, Subring.coe_zero, mul_eq_zero] at this
  exact Subtype.ext (this.resolve_left LocalLiftingRing.l_ne)

end IdealSaturationQuotient
end FramedDeformation
end
end
section

open scoped Matrix Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing PolarisedDeformation IsLocalRing
open FramedDeformation.PointCongruencePushforward FramedDeformation.IdealSaturationQuotient

noncomputable section
namespace FramedDeformation
namespace LocalFamilyAssembly
variable {l : ℕ} [Fact l.Prime] {E : Cf l} {m : ℕ}

section
variable {ι : Type} {H : ι → Subgroup G} {T : ι → CompleteNoetherianLocalAlgebra E} {ρ : ∀ i, Rep m (T i).R} {R : CompleteNoetherianLocalAlgebra E}
  {u : ∀ i, (T i).R →ₐ[OE E] R.R} {s : ι → Rep m R.R}

theorem pt_comp (hpu : ∀ i, ∀ g ∈ H i, push (u i : (T i).R →+* R.R) (ρ i) g = s i g) {S : Type}
    [CommRing S] (x : R.R →+* S) (i : ι) {g : G} (hg : g ∈ H i) :
    push (x.comp (u i : (T i).R →+* R.R)) (ρ i) g = push x (s i) g := by
  rw [← PointCongruencePushforward.push_push]
  show Matrix.GeneralLinearGroup.map x _ = Matrix.GeneralLinearGroup.map x _
  rw [hpu i g hg]

def imageIdealSup (u : ∀ i, (T i).R →ₐ[OE E] R.R) (I : ∀ i, Ideal (T i).R) : Ideal R.R :=
  ⨆ i, (I i).map (u i : (T i).R →+* R.R)

theorem jointIdeal_le_ker (I : ∀ i, Ideal (T i).R) {S : Type} [CommRing S] (f : R.R →+* S)
    (h : ∀ i, ∀ r ∈ I i, f (u i r) = 0) : imageIdealSup u I ≤ RingHom.ker f :=
  iSup_le fun i => Ideal.map_le_iff_le_comap.2 fun r hr => h i r hr

theorem mem_jointIdeal (I : ∀ i, Ideal (T i).R) (i : ι) {r : (T i).R} (hr : r ∈ I i) : u i r ∈ imageIdealSup u I :=
  (le_iSup (fun i => (I i).map (u i : (T i).R →+* R.R)) i) (Ideal.mem_map_of_mem _ hr)
end

theorem loc_of (h1 : JointSmoothStatements.BoxFormallySmooth) (h2 : JointSmoothStatements.Joint) : LocalFamilyStatements.Loc := by
  intro l _ m lo hi c ι _ k Q y hlh hy
  obtain ⟨E₁, fd₁, hJ⟩ := h2 l m c ι k Q y fun i => ⟨(hy i).1, (hy i).2.1, (hy i).2.2.2⟩
  refine ⟨E₁, fd₁, fun E hE fdE => ?_⟩
  obtain ⟨T, ρ, R, u, s, ξ, hSit, hpu, hcg, hξ, huq, hun, hart⟩ := hJ E hE fdE
  choose I hIp hIs using fun i => h1 l m lo hi (k i) (Q i) E (T i) (ρ i) hlh (hSit i)
  have hξI : ∀ i, ∀ r ∈ I i, ξ (u i r) = 0 := by
    intro i r hr
    have hw : IsPt (loc (k i) (Q i)) (ρ i)
        (((ξ.pt).comp (u i) : (T i).R →ₐ[OE E] Ql l) : (T i).R →+* Ql l) (y i) := fun g hg => by
      rw [show (((ξ.pt).comp (u i) : (T i).R →ₐ[OE E] Ql l) : (T i).R →+* Ql l) =
        (ξ.pt : R.R →+* Ql l).comp (u i : (T i).R →+* R.R) from rfl, pt_comp hpu _ i hg]
      exact hξ i g hg
    have := (hIp i _ _ hw).2 (hy i).2.2.1 hr
    rw [RingHom.mem_ker] at this
    exact Subtype.ext (by simpa [OPt.pt] using this)
  set J := imageIdealSup u I with hJdef
  set 𝔞 := powSaturation J (l : R.R) with h𝔞def
  have h𝔞ξ : 𝔞 ≤ RingHom.ker (ξ : R.R →+* OE E) :=
    powSaturation_le _ (jointIdeal_le_ker I _ hξI) fun z hz => l_cancel_O z (by simpa using hz)
  have h𝔞m : 𝔞 ≤ maximalIdeal R.R := h𝔞ξ.trans (ker_le_max ξ)
  have hqI : ∀ i, ∀ r ∈ I i, Ideal.Quotient.mk 𝔞 (u i r) = 0 := fun i r hr =>
    Ideal.Quotient.eq_zero_iff_mem.2 (le_powSaturation _ _ (mem_jointIdeal I i hr))
  set A := LocalLiftingRing.A.quotientCompleteLocal R 𝔞 h𝔞m with hAdef
  let q : R.R →ₐ[OE E] A.R := Ideal.Quotient.mkₐ (OE E) 𝔞
  have hq0 : ∀ i, ∀ r ∈ I i, q (u i r) = 0 := hqI
  have hqs : Function.Surjective q := Ideal.Quotient.mkₐ_surjective _ _
  let yA : OPt A := Ideal.Quotient.liftₐ 𝔞 ξ fun r hr => h𝔞ξ hr
  have hFS : FSmooth E A.R := by
    intro B C _ _ _ _ aB aC φ hφ f hf
    set f0 : R.R →+* C := f.comp (q : R.R →+* A.R) with hf0d
    have hf0 : ∀ o : OE E, f0 (algebraMap _ R.R o) = algebraMap E C ⟨o, o.2.1⟩ := fun o => by
      rw [hf0d, RingHom.comp_apply]
      show f (q (algebraMap _ R.R o)) = _
      rw [AlgHom.commutes]; exact hf o
    let fi : ∀ i, (T i).R ⧸ I i →+* C := fun i =>
      Ideal.Quotient.lift (I i) (f0.comp (u i : (T i).R →+* R.R)) fun r hr => by
        show f (q (u i r)) = 0
        rw [hq0 i r hr, map_zero]
    have hfi : ∀ i, ∀ o : OE E, fi i (algebraMap _ ((T i).R ⧸ I i) o) = algebraMap E C ⟨o, o.2.1⟩ :=
      fun i o => by
        show f0 (u i (algebraMap _ _ o)) = _
        rw [AlgHom.commutes]; exact hf0 o
    choose g' hg'c hg'φ using fun i => hIs i B C aB aC φ hφ (fi i) (hfi i)
    obtain ⟨F, hFc, hFφ, hFu⟩ := hart B C aB aC φ hφ f0 hf0
      (fun i => (g' i).comp (Ideal.Quotient.mk (I i))) (fun i o => hg'c i o)
      (fun i => by ext r; exact congrArg (fun F => F (Ideal.Quotient.mk (I i) r)) (hg'φ i))
    have hl : ∀ z : B, F (l : R.R) * z = 0 → z = 0 := by
      intro z hz
      rw [map_natCast] at hz
      have hu : IsUnit (l : B) := by
        have e : (l : B) = algebraMap E B (l : E) := by simp
        rw [e]
        exact (IsUnit.mk0 _ (Nat.cast_ne_zero.2 (Fact.out : l.Prime).ne_zero)).map _
      exact hu.mul_right_eq_zero.1 hz
    have hker : 𝔞 ≤ RingHom.ker F := powSaturation_le F (jointIdeal_le_ker I F fun i r hr => by
      show F (u i r) = 0
      exact (congrArg (fun G : (T i).R →+* B => G r) (hFu i)).trans (by
        show g' i (Ideal.Quotient.mk (I i) r) = 0
        rw [Ideal.Quotient.eq_zero_iff_mem.2 hr, map_zero])) hl
    let F' : A.R →+* B := Ideal.Quotient.lift 𝔞 F fun r hr => hker hr
    have hF' : ∀ r, F' (q r) = F r := fun r => rfl
    refine ⟨F', fun o => ?_, ?_⟩
    · rw [← AlgHom.commutes q o, hF']; exact hFc o
    · ext a
      obtain ⟨r, rfl⟩ := hqs a
      rw [RingHom.comp_apply, hF']
      exact congrArg (fun G => G r) hFφ
  refine ⟨A, fun i => push (q : R.R →+* A.R) (s i), yA, fun i => ⟨?_, ?_⟩, ?_, ?_⟩
  · show _ ∧ _ ∧ _ ∧ _
    refine ⟨hom_push _ (hcg i).1, cont_push q (hcg i).2.1, fun g hg a a' => ?_, fun z σ hz => ?_⟩
    · show ((push (q : R.R →+* A.R) (s i) g).val - 1) a a' ∈ _
      rw [sub_one_push]
      exact span_push _ (Ideal.mul_le_left ((hcg i).2.2 g hg a a'))
    · have hw : IsPt (loc (k i) (Q i)) (ρ i) ((((z.comp q).comp (u i)) :
          (T i).R →ₐ[OE E] Ql l) : (T i).R →+* Ql l) σ := fun g hg => by
        rw [show ((((z.comp q).comp (u i)) : (T i).R →ₐ[OE E] Ql l) : (T i).R →+* Ql l) =
          ((z : A.R →+* Ql l).comp (q : R.R →+* A.R)).comp (u i : (T i).R →+* R.R) from rfl,
          pt_comp hpu _ i hg, ← PointCongruencePushforward.push_push]
        exact hz g hg
      exact (hIp i _ σ hw).1 fun r hr => by
        rw [RingHom.mem_ker]
        show z (q (u i r)) = 0
        rw [hq0 i r hr, map_zero]
  · intro g hg
    show push (OPt.pt yA : A.R →+* Ql l) (push (q : R.R →+* A.R) (s i)) g = _
    rw [PointCongruencePushforward.push_push]
    exact hξ i g hg
  · intro a b hab
    obtain ⟨e, he, h⟩ := LocalLiftingRing.formallySmoothLocallyDomain_holds l E A.R (OPt.pt yA) hFS (fun a => (yA a).2.1) a b hab
    exact ⟨e, fun h0 => he (by simp [OPt.pt, h0]), h⟩
  · intro B b' s' hdom hfam
    have hl : (l : B.R) ≠ 0 := l_ne_pt b'
    have hcong : ∀ i, JointSmoothStatements.Cong c B (loc (k i) (Q i)) (s' i) := fun i =>
      ⟨(hfam i).1.1, (hfam i).1.2.1, cong_of_pt B b' (hfam i).2 (hy i).2.2.2 (hfam i).1.2.2.1⟩
    obtain ⟨φ0, hφ0⟩ := hun B s' hcong
    have hkill : ∀ i, ∀ r ∈ I i, φ0 (u i r) = 0 := by
      intro i r hr
      by_contra hne
      obtain ⟨x, -, hx⟩ := (LocalLiftingRing.dens l E B fdE).1 ⊥ Ideal.bot_prime (by simpa using hl) _
        (by simpa using hne)
      obtain ⟨σ, hσ⟩ := ((LocalLiftingRing.ptInt l E B x fdE).2.2 m _ _ (s' i) (lift_of (hcong i))).1
      have hbox := (hfam i).1.2.2.2 x σ hσ
      have hw : IsPt (loc (k i) (Q i)) (ρ i) (((x.comp φ0).comp (u i) : (T i).R →ₐ[OE E] Ql l) :
          (T i).R →+* Ql l) σ := fun g hg => by
        rw [show (((x.comp φ0).comp (u i) : (T i).R →ₐ[OE E] Ql l) : (T i).R →+* Ql l) =
          ((x : B.R →+* Ql l).comp (φ0 : R.R →+* B.R)).comp (u i : (T i).R →+* R.R) from rfl,
          pt_comp hpu _ i hg, ← PointCongruencePushforward.push_push]
        show Matrix.GeneralLinearGroup.map (x : B.R →+* Ql l) (push (φ0 : R.R →+* B.R) (s i) g) = _
        rw [hφ0 i g hg]
        exact hσ g hg
      exact hx (by simpa using (hIp i _ σ hw).2 hbox hr)
    have h𝔞φ : 𝔞 ≤ RingHom.ker (φ0 : R.R →+* B.R) := powSaturation_le _ (jointIdeal_le_ker I _ hkill) fun z hz => by
      rw [map_natCast] at hz
      exact (mul_eq_zero.1 hz).resolve_left hl
    have e : b'.comp φ0 = ξ := huq _ _ fun i g hg => by
      rw [push_pt_comp]
      show Matrix.GeneralLinearGroup.map (b'.pt : B.R →+* Ql l) (push (φ0 : R.R →+* B.R) (s i) g) = _
      rw [hφ0 i g hg]
      exact ((hfam i).2 g hg).trans (hξ i g hg).symm
    let φ : A.R →ₐ[OE E] B.R := Ideal.Quotient.liftₐ 𝔞 φ0 fun r hr => h𝔞φ hr
    refine ⟨φ, ?_, fun i g hg => ?_⟩
    · refine AlgHom.ext fun a => ?_
      obtain ⟨r, rfl⟩ := hqs a
      exact congrArg (fun F : OPt R => F r) e
    · show push (φ : A.R →+* B.R) (push (q : R.R →+* A.R) (s i)) g = _
      rw [PointCongruencePushforward.push_push]
      exact hφ0 i g hg

end LocalFamilyAssembly
end FramedDeformation
end
end
section

open scoped Matrix Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing PolarisedDeformation IsLocalRing

noncomputable section
namespace FramedDeformation
namespace JointCoordinateFamily
variable {l : ℕ} [Fact l.Prime] {E : Cf l} {m : ℕ}

theorem det_unit {A : Type} [CommRing A] [IsLocalRing A] (M : Matrix (Fin m) (Fin m) A)
    (h : ∀ a b, M a b - (1 : Matrix (Fin m) (Fin m) A) a b ∈ maximalIdeal A) : IsUnit M.det := by
  have e : (residue A).mapMatrix M = 1 := by
    ext a b
    have := (residue_eq_zero_iff _).2 (h a b)
    rw [map_sub, sub_eq_zero] at this
    rw [RingHom.mapMatrix_apply, Matrix.map_apply, this]
    by_cases hab : a = b <;> simp [Matrix.one_apply, hab]
  have h1 : residue A M.det = 1 := by rw [RingHom.map_det, e, Matrix.det_one]
  by_contra hu
  have h0 := (residue_eq_zero_iff M.det).2 ((mem_maximalIdeal _).2 hu)
  rw [h1] at h0
  exact one_ne_zero h0

variable {ι : Type} (H : ι → Subgroup G) (N : ι → ℕ)

abbrev JointCoord (m : ℕ) : Type := (Σ i, H i × Fin m × Fin m) ⊕ (Σ i, Fin (N i))

def jointCoordBasePoint : JointCoord H N m → OE E :=
  Sum.elim (fun p => if p.2.2.1 = p.2.2.2 then 1 else 0) fun _ => 0

def JointCoordVariable (i : ι) (g : H i) (a b : Fin m) : MvPolynomial (JointCoord H N m) (OE E) :=
  MvPolynomial.X (Sum.inl ⟨i, g, a, b⟩)
def KroneckerDeltaPolynomial (a b : Fin m) : MvPolynomial (JointCoord H N m) (OE E) := if a = b then 1 else 0

def mulDilationEquations (gn : ∀ i, Fin (N i) → H i × Fin m × Fin m) (c : ℕ) : Set (MvPolynomial (JointCoord H N m) (OE E)) :=
  {p | (∃ i, ∃ g h : H i, ∃ a b, p = JointCoordVariable H N i (g * h) a b - ∑ e, JointCoordVariable H N i g a e * JointCoordVariable H N i h e b) ∨
    ∃ i j, p = MvPolynomial.C ((l : OE E) ^ c) * MvPolynomial.X (Sum.inr ⟨i, j⟩) -
      (JointCoordVariable H N i (gn i j).1 (gn i j).2.1 (gn i j).2.2 - KroneckerDeltaPolynomial H N (gn i j).2.1 (gn i j).2.2)}

def continuityEquations (U : {U : Set G // U ∈ nhds (1 : G)}) : Set (MvPolynomial (JointCoord H N m) (OE E)) :=
  {p | ∃ i, ∃ g : H i, (g : G) ∈ U.1 ∧ ∃ a b, p = JointCoordVariable H N i g a b - KroneckerDeltaPolynomial H N a b}

def jointPointMatrix {A : Type} [CommRing A] (x : JointCoord H N m → A) (i : ι) (g : H i) : Matrix (Fin m) (Fin m) A :=
  fun a b => x (Sum.inl ⟨i, g, a, b⟩)

def pointFamily {A : Type} [CommRing A] (x : JointCoord H N m → A) (i : ι) : Rep m A := fun g =>
  if hg : g ∈ H i then (if hu : IsUnit (jointPointMatrix H N x i ⟨g, hg⟩).det then
    Matrix.nonsingInvUnit _ hu else 1) else 1

theorem pointFamily_val {A : Type} [CommRing A] (x : JointCoord H N m → A) (i : ι) {g : G} (hg : g ∈ H i)
    (hu : IsUnit (jointPointMatrix H N x i ⟨g, hg⟩).det) : (pointFamily H N x i g).val = jointPointMatrix H N x i ⟨g, hg⟩ := by
  simp only [pointFamily, dif_pos hg, dif_pos hu]; rfl

end JointCoordinateFamily
end FramedDeformation
end
end
section

open scoped Matrix Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing PolarisedDeformation IsLocalRing
open FramedDeformation.JointCoordinateFamily

noncomputable section
namespace FramedDeformation
namespace JointSolutionMaps
variable {l : ℕ} [Fact l.Prime] {E : Cf l} {m : ℕ}

theorem aeval_comp {I A B : Type} [CommRing A] [Algebra (OE E) A] [CommRing B] [Algebra (OE E) B]
    (f : A →ₐ[OE E] B) (x : I → A) (p : MvPolynomial I (OE E)) :
    MvPolynomial.aeval (fun i => f (x i)) p = f (MvPolynomial.aeval x p) :=
  (AlgHom.congr_fun (MvPolynomial.comp_aeval x f) p).symm

theorem sol_map {I κ : Type} {c₀ : I → OE E} {𝒥 : Set (MvPolynomial I (OE E))}
    {𝒥' : κ → Set (MvPolynomial I (OE E))} {A B : CompleteNoetherianLocalAlgebra E} (f : A.R →ₐ[OE E] B.R) {x : I → A.R}
    (hx : x ∈ Sol c₀ 𝒥 𝒥' A) : (fun i => f (x i)) ∈ Sol c₀ 𝒥 𝒥' B := by
  refine ⟨fun i => ?_, fun p hp => ?_, fun K => ?_⟩
  · have := LocalLiftingRing.A.map_max f (hx.1 i)
    rwa [map_sub, AlgHom.commutes] at this
  · rw [aeval_comp, hx.2.1 p hp, map_zero]
  · obtain ⟨n, hn⟩ := hx.2.2 K
    refine ⟨n, fun p hp => ?_⟩
    rw [aeval_comp]
    have hle : (maximalIdeal A.R ^ K).map (f : A.R →+* B.R) ≤ maximalIdeal B.R ^ K := by
      rw [Ideal.map_pow]
      exact Ideal.pow_right_mono (Ideal.map_le_iff_le_comap.2 fun r hr =>
        Ideal.mem_comap.2 (LocalLiftingRing.A.map_max f hr)) K
    exact hle (Ideal.mem_map_of_mem _ (hn p hp))

variable {ι : Type} {H : ι → Subgroup G} {N : ι → ℕ}

theorem aeval_coordinate {A : Type} [CommRing A] [Algebra (OE E) A] (x : JointCoord H N m → A) (i : ι) (g : H i)
    (a b : Fin m) : MvPolynomial.aeval x (JointCoordVariable (E := E) H N i g a b) = x (Sum.inl ⟨i, g, a, b⟩) :=
  MvPolynomial.aeval_X _ _

theorem aeval_Dp {A : Type} [CommRing A] [Algebra (OE E) A] (x : JointCoord H N m → A) (a b : Fin m) :
    MvPolynomial.aeval x (KroneckerDeltaPolynomial (E := E) H N a b) = (1 : Matrix (Fin m) (Fin m) A) a b := by
  by_cases h : a = b <;> simp [KroneckerDeltaPolynomial, h, Matrix.one_apply]

variable {gn : ∀ i, Fin (N i) → H i × Fin m × Fin m} {c : ℕ}

abbrev JointEquationSolutions (gn : ∀ i, Fin (N i) → H i × Fin m × Fin m) (c : ℕ) (A : CompleteNoetherianLocalAlgebra E) : Set (JointCoord H N m → A.R) :=
  Sol (jointCoordBasePoint H N) (mulDilationEquations H N gn c) (continuityEquations H N) A

theorem jointSolution_sub_one_mem_maximalIdeal {A : CompleteNoetherianLocalAlgebra E} {x : JointCoord H N m → A.R} (hx : x ∈ JointEquationSolutions gn c A) (i : ι) (g : H i) (a b : Fin m) :
    jointPointMatrix H N x i g a b - (1 : Matrix (Fin m) (Fin m) A.R) a b ∈ maximalIdeal A.R := by
  have := hx.1 (Sum.inl ⟨i, g, a, b⟩)
  by_cases h : a = b <;> simpa [jointCoordBasePoint, jointPointMatrix, h, Matrix.one_apply] using this

theorem jointSolution_isUnit_det {A : CompleteNoetherianLocalAlgebra E} {x : JointCoord H N m → A.R} (hx : x ∈ JointEquationSolutions gn c A) (i : ι) (g : H i) :
    IsUnit (jointPointMatrix H N x i g).det := det_unit _ (jointSolution_sub_one_mem_maximalIdeal hx i g)

theorem jointSolution_map_mul {A : CompleteNoetherianLocalAlgebra E} {x : JointCoord H N m → A.R} (hx : x ∈ JointEquationSolutions gn c A) (i : ι) (g h : H i) :
    jointPointMatrix H N x i (g * h) = jointPointMatrix H N x i g * jointPointMatrix H N x i h := by
  ext a b
  have := hx.2.1 _ (Or.inl ⟨i, g, h, a, b, rfl⟩)
  rw [map_sub, map_sum, sub_eq_zero] at this
  simp only [map_mul, aeval_coordinate] at this
  rw [Matrix.mul_apply]
  exact this

theorem jointSolution_pow_mul_coord_eq {A : CompleteNoetherianLocalAlgebra E} {x : JointCoord H N m → A.R} (hx : x ∈ JointEquationSolutions gn c A) (i : ι) (j : Fin (N i)) :
    (l : A.R) ^ c * x (Sum.inr ⟨i, j⟩) =
      jointPointMatrix H N x i (gn i j).1 (gn i j).2.1 (gn i j).2.2 -
        (1 : Matrix (Fin m) (Fin m) A.R) (gn i j).2.1 (gn i j).2.2 := by
  have := hx.2.1 _ (Or.inr ⟨i, j, rfl⟩)
  rw [map_sub, map_sub, sub_eq_zero, map_mul, MvPolynomial.aeval_C, MvPolynomial.aeval_X, aeval_coordinate,
    aeval_Dp] at this
  simpa [jointPointMatrix] using this

end JointSolutionMaps
end FramedDeformation
end
end
section

open scoped Matrix Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing PolarisedDeformation IsLocalRing
open FramedDeformation.JointCoordinateFamily FramedDeformation.JointSolutionMaps

noncomputable section
namespace FramedDeformation
namespace JointSolutionVector
variable {l : ℕ} [Fact l.Prime] {E : Cf l} {m : ℕ} {ι : Type} {H : ι → Subgroup G} {N : ι → ℕ}
  {gn : ∀ i, Fin (N i) → H i × Fin m × Fin m} {c : ℕ}

theorem pointFamily_eq {A : CompleteNoetherianLocalAlgebra E} {x : JointCoord H N m → A.R} (hx : x ∈ JointEquationSolutions gn c A) (i : ι) {g : G}
    (hg : g ∈ H i) : (pointFamily H N x i g).val = jointPointMatrix H N x i ⟨g, hg⟩ :=
  pointFamily_val H N x i hg (jointSolution_isUnit_det hx i _)

theorem pointFamily_hom {A : CompleteNoetherianLocalAlgebra E} {x : JointCoord H N m → A.R} (hx : x ∈ JointEquationSolutions gn c A) (i : ι) :
    IsHom (H i) (pointFamily H N x i) := fun a ha b hb => by
  refine Units.ext ?_
  rw [Units.val_mul, pointFamily_eq hx i ha, pointFamily_eq hx i hb, pointFamily_eq hx i (mul_mem ha hb)]
  exact jointSolution_map_mul hx i ⟨a, ha⟩ ⟨b, hb⟩

theorem pointFamily_base {A : CompleteNoetherianLocalAlgebra E} {x : JointCoord H N m → A.R} (hx : x ∈ JointEquationSolutions gn c A) (i : ι) {g : G}
    (hg : g ∈ H i) (a b : Fin m) : ((pointFamily H N x i g).val - 1) a b ∈ maximalIdeal A.R := by
  rw [Matrix.sub_apply, pointFamily_eq hx i hg]
  exact jointSolution_sub_one_mem_maximalIdeal hx i _ a b

theorem pointFamily_cont {A : CompleteNoetherianLocalAlgebra E} {x : JointCoord H N m → A.R} (hx : x ∈ JointEquationSolutions gn c A) (i : ι) :
    Cont (H i) (maximalIdeal A.R) (pointFamily H N x i) := by
  intro K
  obtain ⟨U, hU⟩ := hx.2.2 K
  refine ⟨U.1, U.2, fun g hgU hg a b => ?_⟩
  have := hU _ ⟨i, ⟨g, hg⟩, hgU, a, b, rfl⟩
  rw [map_sub, aeval_coordinate, aeval_Dp] at this
  rw [Matrix.sub_apply, pointFamily_eq hx i hg]
  exact this

theorem lift_base {A : CompleteNoetherianLocalAlgebra E} {H' : Subgroup G} {s : Rep m A.R} (hh : IsHom H' s)
    (hc : Cont H' (maximalIdeal A.R) s) (hb : ∀ g ∈ H', ∀ a b, ((s g).val - 1) a b ∈ maximalIdeal A.R) :
    IsLift E H' (fun _ => 1) (maximalIdeal A.R) s :=
  ⟨hh, hc, fun g hg a b => ⟨if a = b then 1 else 0, by
    have := hb g hg a b
    by_cases hab : a = b <;> simpa [hab, Matrix.sub_apply, Matrix.one_apply] using this, by
    by_cases hab : a = b <;> simp [hab, Matrix.one_apply]⟩⟩

theorem pointFamily_lift {A : CompleteNoetherianLocalAlgebra E} {x : JointCoord H N m → A.R} (hx : x ∈ JointEquationSolutions gn c A) (i : ι) :
    IsLift E (H i) (fun _ => 1) (maximalIdeal A.R) (pointFamily H N x i) :=
  lift_base (pointFamily_hom hx i) (pointFamily_cont hx i) fun _ hg a b => pointFamily_base hx i hg a b

theorem push_pointFamily {A B : CompleteNoetherianLocalAlgebra E} (f : A.R →ₐ[OE E] B.R) {x : JointCoord H N m → A.R} (hx : x ∈ JointEquationSolutions gn c A)
    (i : ι) {g : G} (hg : g ∈ H i) :
    push (f : A.R →+* B.R) (pointFamily H N x i) g = pointFamily H N (fun p => f (x p)) i g := by
  refine Units.ext ?_
  rw [pointFamily_eq (sol_map f hx) i hg]
  ext a b
  rw [LocalLiftingRing.push_val, pointFamily_eq hx i hg]
  rfl

def vec {A : Type} [CommRing A] (s : ι → Rep m A) (z : ∀ i, Fin (N i) → A) : JointCoord H N m → A :=
  Sum.elim (fun p => (s p.1 p.2.1).val p.2.2.1 p.2.2.2) fun p => z p.1 p.2

theorem vec_sol [Finite ι] {A : CompleteNoetherianLocalAlgebra E} (s : ι → Rep m A.R) (z : ∀ i, Fin (N i) → A.R)
    (hh : ∀ i, IsHom (H i) (s i)) (hc : ∀ i, Cont (H i) (maximalIdeal A.R) (s i))
    (hb : ∀ i, ∀ g ∈ H i, ∀ a b, ((s i g).val - 1) a b ∈ maximalIdeal A.R)
    (hz : ∀ i j, z i j ∈ maximalIdeal A.R)
    (hzl : ∀ i j, (l : A.R) ^ c * z i j = ((s i (gn i j).1).val - 1) (gn i j).2.1 (gn i j).2.2) :
    vec (H := H) (N := N) s z ∈ JointEquationSolutions gn c A := by
  refine ⟨fun p => ?_, fun p hp => ?_, fun K => ?_⟩
  · rcases p with ⟨i, g, a, b⟩ | ⟨i, j⟩
    · have := hb i g g.2 a b
      by_cases hab : a = b <;> simpa [vec, jointCoordBasePoint, hab, Matrix.sub_apply, Matrix.one_apply] using this
    · simpa [vec, jointCoordBasePoint] using hz i j
  · rcases hp with ⟨i, g, h, a, b, rfl⟩ | ⟨i, j, rfl⟩
    · rw [map_sub, map_sum, sub_eq_zero]
      simp only [map_mul, aeval_coordinate, vec, Sum.elim_inl]
      rw [show ((g * h : H i) : G) = (g : G) * h from rfl, hh i g g.2 h h.2, Units.val_mul,
        Matrix.mul_apply]
    · rw [map_sub, map_sub, map_mul, MvPolynomial.aeval_C, MvPolynomial.aeval_X, aeval_coordinate, aeval_Dp]
      simp only [vec, Sum.elim_inl, Sum.elim_inr, map_pow, map_natCast]
      rw [hzl i j, Matrix.sub_apply, sub_self]
  · obtain ⟨U, hU, hs⟩ := (show ∃ U ∈ nhds (1 : G), ∀ i, ∀ g ∈ U, g ∈ H i → ∀ a b,
        ((s i g).val - 1) a b ∈ maximalIdeal A.R ^ K from by
      choose U hU hs using fun i => hc i K
      exact ⟨⋂ i, U i, Filter.iInter_mem.2 hU, fun i g hg => hs i g (Set.mem_iInter.1 hg i)⟩)
    refine ⟨⟨U, hU⟩, fun p hp => ?_⟩
    obtain ⟨i, g, hgU, a, b, rfl⟩ := hp
    rw [map_sub, aeval_coordinate, aeval_Dp]
    simpa [vec, Matrix.sub_apply] using hs i g hgU g.2 a b

theorem pointFamily_vec {A : CompleteNoetherianLocalAlgebra E} {s : ι → Rep m A.R} {z : ∀ i, Fin (N i) → A.R}
    (hv : vec (H := H) (N := N) s z ∈ JointEquationSolutions gn c A) (i : ι) {g : G} (hg : g ∈ H i) :
    pointFamily H N (vec (H := H) (N := N) s z) i g = s i g := by
  refine Units.ext ?_
  rw [pointFamily_eq hv i hg]
  rfl

end JointSolutionVector
end FramedDeformation
end
end
section

open scoped Matrix Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing PolarisedDeformation IsLocalRing
open FramedDeformation.JointCoordinateFamily FramedDeformation.JointSolutionMaps FramedDeformation.JointSolutionVector

noncomputable section
namespace FramedDeformation
namespace JointUniversalProperty
variable {l : ℕ} [Fact l.Prime] {E : Cf l} {m : ℕ} {ι : Type} {H : ι → Subgroup G} {N : ι → ℕ}
  {gn : ∀ i, Fin (N i) → H i × Fin m × Fin m} {c : ℕ}

theorem z_max {A : CompleteNoetherianLocalAlgebra E} {x : JointCoord H N m → A.R} (hx : x ∈ JointEquationSolutions gn c A) (i : ι) (j : Fin (N i)) :
    x (Sum.inr ⟨i, j⟩) ∈ maximalIdeal A.R := by
  simpa [jointCoordBasePoint] using hx.1 (Sum.inr ⟨i, j⟩)

theorem cong_pointFamily {T : ι → CompleteNoetherianLocalAlgebra E} {ρ : ∀ i, Rep m (T i).R} {R : CompleteNoetherianLocalAlgebra E} {x : JointCoord H N m → R.R}
    (hx : x ∈ JointEquationSolutions gn c R) (u : ∀ i, (T i).R →ₐ[OE E] R.R)
    (hu : ∀ i, ∀ g ∈ H i, push (u i : (T i).R →+* R.R) (ρ i) g = pointFamily H N x i g)
    (hgen : ∀ i, ∀ g ∈ H i, ∀ a b, ((ρ i g).val - 1) a b ∈
      Ideal.span (Set.range fun j => ((ρ i (gn i j).1).val - 1) (gn i j).2.1 (gn i j).2.2)) (i : ι) :
    JointSmoothStatements.Cong c R (H i) (pointFamily H N x i) := by
  refine ⟨pointFamily_hom hx i, pointFamily_cont hx i, fun g hg a b => ?_⟩
  have e : ∀ g' ∈ H i, ∀ a' b', ((pointFamily H N x i g').val - 1) a' b' =
      u i (((ρ i g').val - 1) a' b') := fun g' hg' a' b' => by
    rw [← hu i g' hg', PointCongruencePushforward.sub_one_push]; rfl
  rw [e g hg a b]
  have hmem : Ideal.span (Set.range fun j => ((ρ i (gn i j).1).val - 1) (gn i j).2.1 (gn i j).2.2) ≤
      (Ideal.span {(l : R.R) ^ c} * maximalIdeal R.R).comap (u i : (T i).R →+* R.R) := by
    rw [Ideal.span_le]
    rintro _ ⟨j, rfl⟩
    rw [SetLike.mem_coe, Ideal.mem_comap]
    have h1 := e _ (gn i j).1.2 (gn i j).2.1 (gn i j).2.2
    rw [Matrix.sub_apply, pointFamily_eq hx i (gn i j).1.2] at h1
    show u i _ ∈ (Ideal.span {(l : R.R) ^ c} * maximalIdeal R.R)
    rw [← h1]
    convert Ideal.mul_mem_mul (Ideal.mem_span_singleton_self _) (z_max hx i j) using 1
    exact (jointSolution_pow_mul_coord_eq hx i j).symm
  exact hmem (hgen i g hg a b)

theorem pt_of_vec {R : CompleteNoetherianLocalAlgebra E} {x : JointCoord H N m → R.R} (hx : x ∈ JointEquationSolutions gn c R) (xy : JointCoord H N m → OE E)
    (ξ : OPt R) (hξ : ∀ p, ξ (x p) = xy p) {y : ι → Rep m (Ol l)}
    (hxyv : ∀ i g (hg : g ∈ H i) a b, (xy (Sum.inl ⟨i, ⟨g, hg⟩, a, b⟩) : Ql l) = (y i g).val a b) :
    ∀ i, IsPt (H i) (pointFamily H N x i) (ξ.pt : R.R →+* Ql l) (y i) := by
  intro i g hg
  refine Units.ext ?_
  ext a b
  rw [LocalLiftingRing.push_val, pointFamily_eq hx i hg]
  show ((ξ (x _) : OE E) : Ql l) = (gen (y i) g).val a b
  rw [hξ, hxyv i g hg a b]
  rfl

theorem pts_uniq (fd : FiniteDimensional ℚ_[l] E) {R : CompleteNoetherianLocalAlgebra E} {x : JointCoord H N m → R.R}
    (hx : x ∈ JointEquationSolutions gn c R)
    (huniv : ∀ v ∈ JointEquationSolutions gn c (LocalLiftingRing.integersCompleteLocal E fd), ∃! f : R.R →ₐ[OE E] (LocalLiftingRing.integersCompleteLocal E fd).R, ∀ p, f (x p) = v p)
    (ξ₁ ξ₂ : OPt R) (h : ∀ i, ∀ g ∈ H i, push (ξ₁.pt : R.R →+* Ql l) (pointFamily H N x i) g =
      push (ξ₂.pt : R.R →+* Ql l) (pointFamily H N x i) g) : ξ₁ = ξ₂ := by
  have hv := sol_map (A := R) (B := LocalLiftingRing.integersCompleteLocal E fd) ξ₂ hx
  have hX : ∀ i (g : H i) a b, ξ₁ (x (Sum.inl ⟨i, g, a, b⟩)) = ξ₂ (x (Sum.inl ⟨i, g, a, b⟩)) := by
    intro i g a b
    have := congrArg (fun M : GL (Fin m) (Ql l) => M.val a b) (h i g g.2)
    simp only [LocalLiftingRing.push_val, pointFamily_eq hx i g.2] at this
    exact Subtype.ext this
  have h1 : ∀ a b : Fin m, ξ₁ ((1 : Matrix (Fin m) (Fin m) R.R) a b) =
      ξ₂ ((1 : Matrix (Fin m) (Fin m) R.R) a b) := fun a b => by
    by_cases hab : a = b <;> simp [Matrix.one_apply, hab]
  have key : ∀ p, ξ₁ (x p) = ξ₂ (x p) := by
    intro p
    rcases p with ⟨i, g, a, b⟩ | ⟨i, j⟩
    · exact hX i g a b
    · have e1 := congrArg ξ₁ (jointSolution_pow_mul_coord_eq hx i j)
      have e2 := congrArg ξ₂ (jointSolution_pow_mul_coord_eq hx i j)
      rw [map_mul, map_pow, map_natCast, map_sub] at e1 e2
      refine sub_eq_zero.1 (IdealSaturationQuotient.pow_cancel IdealSaturationQuotient.l_cancel_O c _ ?_)
      rw [mul_sub, e1, e2, h1]
      simp only [jointPointMatrix]
      rw [hX, sub_self]
  exact (huniv _ hv).unique key fun p => rfl

theorem univ_of [Finite ι] {R : CompleteNoetherianLocalAlgebra E} {x : JointCoord H N m → R.R} (hx : x ∈ JointEquationSolutions gn c R)
    (huniv : ∀ A : CompleteNoetherianLocalAlgebra E, ∀ v ∈ JointEquationSolutions gn c A, ∃! f : R.R →ₐ[OE E] A.R, ∀ p, f (x p) = v p)
    (B : CompleteNoetherianLocalAlgebra E) (s' : ι → Rep m B.R) (hs : ∀ i, JointSmoothStatements.Cong c B (H i) (s' i)) :
    ∃ φ : R.R →ₐ[OE E] B.R, ∀ i, ∀ g ∈ H i, push (φ : R.R →+* B.R) (pointFamily H N x i) g = s' i g := by
  have hz : ∀ i j, ∃ z ∈ maximalIdeal B.R, (l : B.R) ^ c * z =
      ((s' i (gn i j).1).val - 1) (gn i j).2.1 (gn i j).2.2 := fun i j =>
    Ideal.mem_span_singleton_mul.1 ((hs i).2.2 _ (gn i j).1.2 _ _)
  choose z hzm hzl using hz
  have hv := vec_sol (gn := gn) s' z (fun i => (hs i).1) (fun i => (hs i).2.1)
    (fun i g hg a b => Ideal.mul_le_right ((hs i).2.2 g hg a b)) hzm hzl
  obtain ⟨φ, hφ, -⟩ := huniv B _ hv
  refine ⟨φ, fun i g hg => ?_⟩
  rw [push_pointFamily φ hx i hg, show (fun p => φ (x p)) = vec (H := H) (N := N) s' z from funext hφ]
  exact pointFamily_vec hv i hg

end JointUniversalProperty
end FramedDeformation
end
end
section

open scoped Matrix Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing PolarisedDeformation IsLocalRing
open FramedDeformation.JointCoordinateFamily FramedDeformation.JointSolutionMaps FramedDeformation.JointSolutionVector

noncomputable section
namespace FramedDeformation
namespace InvertiblePrimeLemmas
variable {l : ℕ} [Fact l.Prime] {E : Cf l} {m : ℕ}

theorem lift_sub_mem {A : CompleteNoetherianLocalAlgebra E} {H' : Subgroup G} {σ : Rep m A.R}
    (h : IsLift E H' (fun _ => 1) (maximalIdeal A.R) σ) :
    ∀ g ∈ H', ∀ a b, ((σ g).val - 1) a b ∈ maximalIdeal A.R := by
  intro g hg a b
  obtain ⟨o, h1, h2⟩ := h.red g hg a b
  have h3 : algebraMap (OE E) A.R o - (1 : Matrix (Fin m) (Fin m) A.R) a b ∈ maximalIdeal A.R := by
    by_cases hab : a = b
    · subst hab
      simp only [Units.val_one, Matrix.one_apply_eq] at h2 ⊢
      have := A.lam (o - 1) (LocalLiftingRing.residue_eq_zero_iff_norm_lt_one₃.1 (by rw [map_sub, h2, map_one, sub_self]))
      simpa using this
    · simp only [Units.val_one, Matrix.one_apply_ne hab] at h2 ⊢
      simpa using A.lam o (LocalLiftingRing.residue_eq_zero_iff_norm_lt_one₃.1 h2)
  convert add_mem h1 h3 using 1
  rw [Matrix.sub_apply]; ring

theorem alg_uniq {B : Type} [CommRing B] [Algebra E B] (aB : LiftingRingComputation.IsArtinLocalAlgebra E B) (π π' : B →ₐ[E] E) :
    π = π' := by
  have : IsLocalRing B := aB.2.1
  have hk : ∀ π₀ : B →ₐ[E] E, RingHom.ker (π₀ : B →+* E) = maximalIdeal B := fun π₀ =>
    IsLocalRing.eq_maximalIdeal (RingHom.ker_isMaximal_of_surjective _ fun e =>
      ⟨algebraMap E B e, π₀.commutes e⟩)
  refine AlgHom.ext fun b => ?_
  have hb : b - algebraMap E B (π b) ∈ RingHom.ker (π' : B →+* E) := by
    rw [hk π', ← hk π, RingHom.mem_ker]
    simp
  rw [RingHom.mem_ker] at hb
  simp only [AlgHom.coe_toRingHom, map_sub, AlgHom.commutes] at hb
  exact (sub_eq_zero.1 hb).symm

def ptOf {R : CompleteNoetherianLocalAlgebra E} {C : Type} [CommRing C] [Algebra E C] (f : R.R →+* C)
    (hf : ∀ o : OE E, f (algebraMap _ R.R o) = algebraMap E C ⟨o, o.2.1⟩) (π : C →ₐ[E] E) :
    R.R →ₐ[OE E] Ql l where
  toRingHom := (E.val : E →+* Ql l).comp ((π : C →+* E).comp f)
  commutes' := fun o => by
    show E.val (π (f (algebraMap _ R.R o))) = _
    rw [hf o, AlgHom.commutes]
    rfl

theorem ptOf_apply {R : CompleteNoetherianLocalAlgebra E} {C : Type} [CommRing C] [Algebra E C] (f : R.R →+* C)
    (hf : ∀ o : OE E, f (algebraMap _ R.R o) = algebraMap E C ⟨o, o.2.1⟩) (π : C →ₐ[E] E) (r : R.R) :
    ptOf f hf π r = ((π (f r) : E) : Ql l) := rfl

theorem unit_l {B : Type} [CommRing B] [Algebra E B] : IsUnit (l : B) := by
  have e : (l : B) = algebraMap E B (l : E) := by simp
  rw [e]
  exact (IsUnit.mk0 _ (Nat.cast_ne_zero.2 (Fact.out : l.Prime).ne_zero)).map _

theorem mul_inv_l {B : Type} [CommRing B] [Algebra E B] (c : ℕ) (w : B) :
    (l : B) ^ c * ((↑((unit_l (E := E) (B := B)).unit⁻¹) : B) ^ c * w) = w := by
  rw [← mul_assoc, ← mul_pow, IsUnit.mul_val_inv, one_pow, one_mul]

end InvertiblePrimeLemmas
end FramedDeformation
end
end
section

open scoped Matrix Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing PolarisedDeformation IsLocalRing
open FramedDeformation.JointCoordinateFamily FramedDeformation.JointSolutionMaps FramedDeformation.JointSolutionVector

noncomputable section
namespace FramedDeformation
namespace ArtinianProductProof
variable {l : ℕ} [Fact l.Prime] {E : Cf l} {m : ℕ}

theorem isArtinianProduct_of (hA : ArtinianFinitenessStatements.ArtFin) (fd : FiniteDimensional ℚ_[l] E) {ι : Type} [Fintype ι]
    {H : ι → Subgroup G} {N : ι → ℕ} {gn : ∀ i, Fin (N i) → H i × Fin m × Fin m} {c : ℕ}
    {T : ι → CompleteNoetherianLocalAlgebra E} {ρ : ∀ i, Rep m (T i).R} (hU : ∀ i, IsUniv E (H i) (fun _ => 1) (T i) (ρ i))
    {R : CompleteNoetherianLocalAlgebra E} {x : JointCoord H N m → R.R} (hx : x ∈ JointEquationSolutions gn c R)
    (huniv : ∀ A : CompleteNoetherianLocalAlgebra E, ∀ v ∈ JointEquationSolutions gn c A, ∃! f : R.R →ₐ[OE E] A.R, ∀ p, f (x p) = v p)
    (u : ∀ i, (T i).R →ₐ[OE E] R.R)
    (hu : ∀ i, ∀ g ∈ H i, push (u i : (T i).R →+* R.R) (ρ i) g = pointFamily H N x i g) :
    JointSmoothStatements.IsArtinianProduct T R u := by
  intro B C _ _ _ _ aB aC φ hφ f hf g hg hcomp
  obtain ⟨πC⟩ := aC.2.2
  have hent : ∀ i g' (hg' : g' ∈ H i) a b,
      u i ((ρ i g').val a b) = x (Sum.inl ⟨i, ⟨g', hg'⟩, a, b⟩) := fun i g' hg' a b => by
    have := congrArg (fun M : GL (Fin m) R.R => M.val a b) (hu i g' hg')
    simp only [LocalLiftingRing.push_val, pointFamily_eq hx i hg'] at this
    exact this
  have hφg : ∀ i r, φ (g i r) = f (u i r) := fun i r =>
    congrArg (fun F : (T i).R →+* C => F r) (hcomp i)
  let w : ∀ i, Fin (N i) → B := fun i j =>
    g i (((ρ i (gn i j).1).val - 1) (gn i j).2.1 (gn i j).2.2)
  obtain ⟨Zc, hZc⟩ : ∃ Zc : ∀ i, Fin (N i) → B, ∀ i j, (l : B) ^ c * Zc i j = w i j :=
    ⟨_, fun i j => InvertiblePrimeLemmas.mul_inv_l (E := E) c (w i j)⟩
  have hφZ : ∀ i j, φ (Zc i j) = f (x (Sum.inr ⟨i, j⟩)) := by
    intro i j
    have hlC : IsUnit ((l : C) ^ c) := (InvertiblePrimeLemmas.unit_l (E := E) (B := C)).pow c
    apply hlC.mul_left_cancel
    have e1 : (l : C) ^ c * φ (Zc i j) = φ (w i j) := by
      rw [← hZc i j, map_mul, map_pow, map_natCast]
    rw [e1, hφg, ← map_natCast f, ← map_pow, ← map_mul, jointSolution_pow_mul_coord_eq hx i j, Matrix.sub_apply, map_sub,
      hent i _ (gn i j).1.2]
    congr 1
    simp only [jointPointMatrix]
    by_cases hab : (gn i j).2.1 = (gn i j).2.2
    · rw [hab]; simp
    · simp [Matrix.one_apply, hab]
  let e := Fintype.equivFin (Σ i, Fin (N i))
  have hzπ : ∀ (π : B →ₐ[E] E) k, ‖((π (Zc (e.symm k).1 (e.symm k).2) : E) : Ql l)‖ < 1 := by
    intro π k
    have hπ : π = πC.comp φ := InvertiblePrimeLemmas.alg_uniq aB _ _
    rw [hπ, AlgHom.comp_apply, hφZ, ← InvertiblePrimeLemmas.ptOf_apply f hf πC]
    exact LocalLiftingRing.pt_lt _ (JointUniversalProperty.z_max hx _ _)
  obtain ⟨B₀, j, f₀, z₀, hjinj, hjc, hjf, hjz, hz₀⟩ :=
    hA l E ι T (Fintype.card (Σ i, Fin (N i))) B fd aB g (fun k => Zc (e.symm k).1 (e.symm k).2) hg hzπ
  let s₀ : ι → Rep m B₀.R := fun i => push (f₀ i : (T i).R →+* B₀.R) (ρ i)
  let zz : ∀ i, Fin (N i) → B₀.R := fun i j' => z₀ (e ⟨i, j'⟩)
  have hjq : ∀ q : Σ i, Fin (N i), j (z₀ (e q)) = Zc q.1 q.2 := fun q => by
    rw [hjz, e.symm_apply_apply]
  have hjzz : ∀ i j', j (zz i j') = Zc i j' := fun i j' => hjq ⟨i, j'⟩
  have hjf' : ∀ i r, j (f₀ i r) = g i r := fun i r => congrArg (fun F : (T i).R →+* B => F r) (hjf i)
  have hbase : ∀ i, ∀ g' ∈ H i, ∀ a b, ((s₀ i g').val - 1) a b ∈ maximalIdeal B₀.R :=
    fun i g' hg' a b => by
      rw [PointCongruencePushforward.sub_one_push]
      exact LocalLiftingRing.A.map_max (f₀ i) (InvertiblePrimeLemmas.lift_sub_mem (hU i).1 g' hg' a b)
  have hx₀ : vec (H := H) (N := N) s₀ zz ∈ JointEquationSolutions gn c B₀ := by
    refine vec_sol s₀ zz (fun i => PointCongruencePushforward.hom_push _ (hU i).1.hom)
      (fun i => PointCongruencePushforward.cont_push (f₀ i) (hU i).1.cont) hbase (fun i j' => hz₀ _) (fun i j' => ?_)
    apply hjinj
    rw [map_mul, map_pow, map_natCast, hjzz, hZc, PointCongruencePushforward.sub_one_push]
    exact (hjf' i _).symm
  obtain ⟨F₀, hF₀, -⟩ := huniv B₀ _ hx₀
  have hval : ∀ p, φ (j (F₀ (x p))) = f (x p) := by
    intro p
    rw [hF₀]
    rcases p with ⟨i, g', a, b⟩ | ⟨i, j'⟩
    · show φ (j (f₀ i ((ρ i g').val a b))) = _
      rw [hjf', hφg, hent i g' g'.2 a b]
    · show φ (j (zz i j')) = _
      rw [hjzz, hφZ]
  refine ⟨j.comp (F₀ : R.R →+* B₀.R), fun o => ?_, ?_, fun i => ?_⟩
  · show j (F₀ (algebraMap _ _ o)) = _
    rw [AlgHom.commutes]
    exact hjc o
  · let fb : Bool → R.R →+* C := fun b => if b then (φ : B →+* C).comp (j.comp (F₀ : R.R →+* B₀.R)) else f
    have hfb : ∀ b, ∀ o : OE E, fb b (algebraMap _ R.R o) = algebraMap E C ⟨o, o.2.1⟩ := by
      intro b o
      cases b
      · exact hf o
      · show φ (j (F₀ (algebraMap _ _ o))) = _
        rw [AlgHom.commutes, hjc o, AlgHom.commutes]
    obtain ⟨C₀, jC, h, -, hjCinj, -, hjCh, -, -⟩ :=
      hA l E Bool (fun _ => R) 0 C fd aC fb Fin.elim0 hfb fun _ k => k.elim0
    have hjh : ∀ b r, jC (h b r) = fb b r := fun b r => congrArg (fun F : R.R →+* C => F r) (hjCh b)
    have e2 : h true = h false := by
      have hv := sol_map (h false) hx
      refine (huniv C₀ _ hv).unique (fun p => hjCinj ?_) fun p => rfl
      rw [hjh, hjh]
      exact hval p
    calc (φ : B →+* C).comp (j.comp (F₀ : R.R →+* B₀.R)) = fb true := rfl
      _ = jC.comp (h true : R.R →+* C₀.R) := (hjCh true).symm
      _ = jC.comp (h false : R.R →+* C₀.R) := by rw [e2]
      _ = fb false := hjCh false
      _ = f := rfl
  · have hlift : IsLift E (H i) (fun _ => 1) (maximalIdeal B₀.R) (s₀ i) :=
      JointSolutionVector.lift_base (PointCongruencePushforward.hom_push _ (hU i).1.hom) (PointCongruencePushforward.cont_push (f₀ i) (hU i).1.cont)
        (hbase i)
    have e1 : F₀.comp (u i) = f₀ i := ((hU i).2 B₀ (s₀ i) hlift).unique (fun g' hg' => by
        rw [show ((F₀.comp (u i) : (T i).R →ₐ[OE E] B₀.R) : (T i).R →+* B₀.R) =
          (F₀ : R.R →+* B₀.R).comp (u i : (T i).R →+* R.R) from rfl, ← PointCongruencePushforward.push_push]
        show Matrix.GeneralLinearGroup.map (F₀ : R.R →+* B₀.R)
          (push (u i : (T i).R →+* R.R) (ρ i) g') = _
        rw [hu i g' hg']
        show push (F₀ : R.R →+* B₀.R) (pointFamily H N x i) g' = _
        rw [push_pointFamily F₀ hx i hg', show (fun p => F₀ (x p)) = vec (H := H) (N := N) s₀ zz from
          funext hF₀, pointFamily_vec hx₀ i hg']) fun g' hg' => rfl
    ext r
    show j (F₀ (u i r)) = g i r
    rw [← hjf' i r, ← e1]
    rfl

end ArtinianProductProof
end FramedDeformation
end
end
section

open scoped Matrix Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing PolarisedDeformation IsLocalRing
open FramedDeformation.JointCoordinateFamily FramedDeformation.JointSolutionMaps FramedDeformation.JointSolutionVector

noncomputable section
namespace FramedDeformation
namespace JointFinitenessStatements

def JointSolutionsFinite : Prop := ∀ (l : ℕ) [Fact l.Prime] (E : Cf l) (m : ℕ) (ι : Type) [Fintype ι]
  (H : ι → Subgroup G) (N : ι → ℕ) (gn : ∀ i, Fin (N i) → H i × Fin m × Fin m) (c : ℕ)
  (T : ι → CompleteNoetherianLocalAlgebra E) (ρ : ∀ i, Rep m (T i).R), FiniteDimensional ℚ_[l] E →
  (∀ i, IsUniv E (H i) (fun _ => 1) (T i) (ρ i)) →
  ∃ h : ℕ, ∀ A : CompleteNoetherianLocalAlgebra E, maximalIdeal A.R ^ 2 = ⊥ → lam A = ⊥ →
    Nat.card A.R = Nat.card (rs E).range ^ 2 →
    (JointEquationSolutions (H := H) (N := N) gn c A).Finite ∧ (JointEquationSolutions (H := H) (N := N) gn c A).ncard ≤ Nat.card (rs E).range ^ h

def JointSolutionOfCongruentReps : Prop := ∀ (l : ℕ) [Fact l.Prime] (E : Cf l) (m : ℕ) (ι : Type) [Fintype ι]
  (H : ι → Subgroup G) (N : ι → ℕ) (gn : ∀ i, Fin (N i) → H i × Fin m × Fin m) (c : ℕ)
  (fd : FiniteDimensional ℚ_[l] E) (y : ι → Rep m (Ol l)),
  (∀ i, IsRep (H i) (y i) ∧
    (∀ g ∈ H i, ∀ a b, ((y i g).val - 1) a b ∈ Ideal.span {(l : Ol l) ^ (c + 1)}) ∧
    ∀ g ∈ H i, ∀ a b, (((y i g).val a b : Ol l) : Ql l) ∈ E) →
  ∃ xy : JointCoord H N m → OE E, xy ∈ JointEquationSolutions (H := H) (N := N) gn c (LocalLiftingRing.integersCompleteLocal E fd) ∧
    ∀ i g (hg : g ∈ H i) a b, (xy (Sum.inl ⟨i, ⟨g, hg⟩, a, b⟩) : Ql l) = (y i g).val a b

end JointFinitenessStatements
end FramedDeformation
end
end
section

open scoped Matrix Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing PolarisedDeformation IsLocalRing
open FramedDeformation.JointCoordinateFamily FramedDeformation.JointSolutionMaps FramedDeformation.JointSolutionVector

noncomputable section
namespace FramedDeformation
namespace JointRingConstruction

theorem gens {A : Type} [CommRing A] [IsNoetherianRing A] {α : Type} (v : α → A) :
    ∃ (N : ℕ) (f : Fin N → α), Ideal.span (Set.range v) = Ideal.span (Set.range (v ∘ f)) := by
  obtain ⟨s, hs1, hs2⟩ := (Submodule.fg_span_iff_fg_span_finset_subset (R := A) (Set.range v)).1
    (IsNoetherian.noetherian (R := A) _)
  have hc : ∀ a ∈ s, ∃ i, v i = a := fun a ha => hs1 ha
  choose f hf using hc
  refine ⟨s.card, fun j => f (s.equivFin.symm j).1 (s.equivFin.symm j).2, ?_⟩
  rw [show Ideal.span (Set.range v) = Submodule.span A (Set.range v) from rfl, hs2]
  apply le_antisymm
  · refine Submodule.span_le.2 fun a ha => Submodule.subset_span ⟨s.equivFin ⟨a, ha⟩, ?_⟩
    simp [hf]
  · refine Submodule.span_le.2 ?_
    rintro _ ⟨j, rfl⟩
    refine Submodule.subset_span ?_
    simp only [Function.comp_apply, hf]
    exact (s.equivFin.symm j).2

theorem joint_of (hA : ArtinianFinitenessStatements.ArtFin) (hF : JointFinitenessStatements.JointSolutionsFinite) (hY : JointFinitenessStatements.JointSolutionOfCongruentReps) : JointSmoothStatements.Joint := by
  intro l _ m c ι _ k Q y hy
  have hG : ∀ i, Good l (loc (k i) (Q i)) := fun i =>
    LocalLiftingRing.goodLoc l (k i) (Q i) Fact.out (hy i).1.1 (hy i).1.2.1
  choose EL hEL using fun i => LocalLiftingRing.largeEx l (k i) (Q i) (hy i).1.1
  choose ED hED using fun i => LocalLiftingRing.defFld l m (loc (k i) (Q i)) (y i) (hG i) (hy i).2.1
  have hfd : ∀ i, FiniteDimensional ℚ_[l] ((EL i ⊔ ED i : Cf l)) := fun i => by
    have := (hEL i).1; have := (hED i).1; infer_instance
  refine ⟨⨆ i, (EL i ⊔ ED i : Cf l), IntermediateField.finiteDimensional_iSup_of_finite,
    fun E hE fdE => ?_⟩
  have hLE : ∀ i, EL i ≤ E := fun i =>
    (le_sup_left.trans (le_iSup (fun i => (EL i ⊔ ED i : Cf l)) i)).trans hE
  have hDE : ∀ i, ED i ≤ E := fun i =>
    (le_sup_right.trans (le_iSup (fun i => (EL i ⊔ ED i : Cf l)) i)).trans hE
  have hOver : ∀ i, Over E (loc (k i) (Q i)) (fun _ => (1 : GL (Fin m) (kl l))) := fun i =>
    ⟨fun _ _ _ _ => (mul_one 1).symm, ⟨k i, (hy i).1.1, fun _ _ _ => rfl⟩, fun g _ a b => by
      by_cases hab : a = b
      · exact ⟨1, by simp [hab]⟩
      · exact ⟨0, by simp [hab, Matrix.one_apply]⟩⟩
  choose T ρ hUv using fun i => LocalLiftingRing.univEx l m E (loc (k i) (Q i)) (fun _ => 1) fdE (hG i) (hOver i)
  have hfg : ∀ i, ∃ (N : ℕ) (gn : Fin N → loc (k i) (Q i) × Fin m × Fin m),
      ∀ g ∈ loc (k i) (Q i), ∀ a b, ((ρ i g).val - 1) a b ∈
        Ideal.span (Set.range fun j => ((ρ i (gn j).1).val - 1) (gn j).2.1 (gn j).2.2) := fun i => by
    obtain ⟨N, f, hf⟩ := gens (A := (T i).R)
      (fun p : loc (k i) (Q i) × Fin m × Fin m => ((ρ i p.1).val - 1) p.2.1 p.2.2)
    refine ⟨N, f, fun g hg a b => ?_⟩
    have : ((ρ i g).val - 1) a b ∈ Ideal.span (Set.range
        (fun p : loc (k i) (Q i) × Fin m × Fin m => ((ρ i p.1).val - 1) p.2.1 p.2.2)) :=
      Ideal.subset_span ⟨(⟨g, hg⟩, a, b), rfl⟩
    rw [hf] at this
    exact this
  choose N gn hgn using hfg
  obtain ⟨h, hh⟩ := hF l E m ι (fun i => loc (k i) (Q i)) N gn c T ρ fdE hUv
  obtain ⟨xy, hxy, hxyv⟩ := hY l E m ι (fun i => loc (k i) (Q i)) N gn c fdE y fun i =>
    ⟨(hy i).2.1, (hy i).2.2, fun g hg a b => hDE i ((hED i).2 g hg a b)⟩
  haveI : Nonempty {U : Set G // U ∈ nhds (1 : G)} := ⟨⟨Set.univ, Filter.univ_mem⟩⟩
  obtain ⟨R, x, -, hx, -, huniv⟩ := FramedDeformation.repr_holds l E _ {U : Set G // U ∈ nhds (1 : G)}
    (jointCoordBasePoint (E := E) (fun i => loc (k i) (Q i)) N) (mulDilationEquations (fun i => loc (k i) (Q i)) N gn c)
    (continuityEquations (fun i => loc (k i) (Q i)) N) h fdE
    (fun n n' => ⟨⟨n.1 ∩ n'.1, Filter.inter_mem n.2 n'.2⟩, fun p hp => by
      obtain ⟨i, g, hgU, a, b, rfl⟩ := hp
      exact ⟨⟨i, g, hgU.1, a, b, rfl⟩, ⟨i, g, hgU.2, a, b, rfl⟩⟩⟩)
    ⟨LocalLiftingRing.integersCompleteLocal E fdE, xy, hxy⟩ hh
  choose u hu using fun i => ((hUv i).2 R (pointFamily (fun i => loc (k i) (Q i)) N x i)
    (pointFamily_lift hx i)).exists
  obtain ⟨ξ, hξ, -⟩ := huniv (LocalLiftingRing.integersCompleteLocal E fdE) xy hxy
  exact ⟨T, ρ, R, u, pointFamily (fun i => loc (k i) (Q i)) N x, ξ,
    fun i => ⟨(hy i).1, fdE, fun j hj a ha => hLE i ((hEL i).2 j hj a ha), hUv i⟩, hu,
    fun i => JointUniversalProperty.cong_pointFamily hx u hu hgn i, JointUniversalProperty.pt_of_vec hx xy ξ hξ hxyv,
    JointUniversalProperty.pts_uniq fdE hx (huniv _), JointUniversalProperty.univ_of hx huniv,
    ArtinianProductProof.isArtinianProduct_of hA fdE hUv hx huniv u hu⟩

end JointRingConstruction
end FramedDeformation
end
end
section

open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing LocalLiftingRing.A PolarisedDeformation IsLocalRing

noncomputable section
namespace FramedDeformation
namespace LocalHomFiniteness
variable {l : ℕ} [Fact l.Prime] {E : Cf l}

theorem key {T A : CompleteNoetherianLocalAlgebra E} (hA : maximalIdeal A.R ^ 2 = ⊥) (f : T.R →ₐ[OE E] A.R) {a x : T.R}
    (hx : x ∈ maximalIdeal T.R) {o : OE E} (ho : a - algebraMap _ _ o ∈ maximalIdeal T.R) :
    f (a * x) = algebraMap _ _ o * f x := by
  have h0 : f (a - algebraMap _ _ o) * f x = 0 := by
    have : f (a - algebraMap _ _ o) * f x ∈ maximalIdeal A.R ^ 2 := by
      rw [pow_two]; exact Ideal.mul_mem_mul (map_max f ho) (map_max f hx)
    rw [hA] at this; simpa using this
  have e : a * x = algebraMap _ _ o * x + (a - algebraMap _ _ o) * x := by ring
  rw [e, map_add, map_mul, map_mul, h0, add_zero, AlgHom.commutes]

theorem eq_on_max {T A : CompleteNoetherianLocalAlgebra E} (hA : maximalIdeal A.R ^ 2 = ⊥) {s : Finset T.R}
    (hs : Ideal.span (s : Set T.R) = maximalIdeal T.R) {f g : T.R →ₐ[OE E] A.R}
    (h : ∀ t ∈ s, f t = g t) {x : T.R} (hx : x ∈ maximalIdeal T.R) : f x = g x := by
  rw [← hs] at hx
  induction hx using Submodule.span_induction with
  | mem t ht => exact h t ht
  | zero => simp
  | add x y _ _ ihx ihy => rw [map_add, map_add, ihx, ihy]
  | smul a x hx ih =>
    have hxm : x ∈ maximalIdeal T.R := hs ▸ hx
    obtain ⟨o, ho⟩ := T.res a
    rw [smul_eq_mul, key hA f hxm ho, key hA g hxm ho, ih]

theorem eq_of {T A : CompleteNoetherianLocalAlgebra E} (hA : maximalIdeal A.R ^ 2 = ⊥) {s : Finset T.R}
    (hs : Ideal.span (s : Set T.R) = maximalIdeal T.R) {f g : T.R →ₐ[OE E] A.R}
    (h : ∀ t ∈ s, f t = g t) : f = g := by
  ext r
  obtain ⟨o, ho⟩ := T.res r
  have e : r = algebraMap _ _ o + (r - algebraMap _ _ o) := by ring
  rw [e, map_add, map_add, AlgHom.commutes, AlgHom.commutes, eq_on_max hA hs h ho]

theorem card_max (A : CompleteNoetherianLocalAlgebra E) :
    Nat.card A.R = Nat.card (maximalIdeal A.R) * Nat.card (rs E).range := by
  rw [Submodule.card_eq_card_quotient_mul_card (maximalIdeal A.R)]
  congr 1
  have e1 : (rr A).range = (rs E).range := by
    ext y; constructor
    · rintro ⟨a, rfl⟩; obtain ⟨o, ho⟩ := A.res a; exact ⟨o, ((residueMap_eq_iff_sub_mem_maximalIdeal A).2 ho).symm⟩
    · rintro ⟨o, rfl⟩; exact ⟨_, residueMap_algebraMap₃ A o⟩
  exact Nat.card_congr ((Ideal.quotEquivOfEq (ker_residueMap A).symm).trans
    ((RingHom.quotientKerEquivRange (rr A)).trans (RingEquiv.subringCongr e1))).toEquiv

end LocalHomFiniteness

theorem homFin_holds : ArtinianFinitenessStatements.HomFin := by
  intro l _ E T fd
  obtain ⟨s, hs⟩ := (IsNoetherian.noetherian (maximalIdeal T.R) : (maximalIdeal T.R).FG)
  refine ⟨s.card, fun A hA _ hc => ?_⟩
  have hF : Finite (rs E).range := (oEx l E fd).1
  have hpos : 0 < Nat.card (rs E).range := Nat.card_pos
  have hm : Nat.card (maximalIdeal A.R) = Nat.card (rs E).range := by
    have := LocalHomFiniteness.card_max A
    rw [hc, pow_two] at this
    exact (Nat.eq_of_mul_eq_mul_right hpos this).symm
  have hfinA : Finite (maximalIdeal A.R) := Nat.finite_of_card_ne_zero (by rw [hm]; exact hpos.ne')
  let Φ : (T.R →ₐ[OE E] A.R) → (s → maximalIdeal A.R) := fun f t =>
    ⟨f t, map_max f (hs ▸ Ideal.subset_span t.2)⟩
  have hΦ : Function.Injective Φ := fun f g e => LocalHomFiniteness.eq_of hA hs fun t ht =>
    congrArg Subtype.val (congrFun e ⟨t, ht⟩)
  have hfin : Finite (T.R →ₐ[OE E] A.R) := Finite.of_injective Φ hΦ
  refine ⟨Set.finite_univ, ?_⟩
  rw [Set.ncard_univ]
  calc Nat.card (T.R →ₐ[OE E] A.R) ≤ Nat.card (s → maximalIdeal A.R) :=
        Nat.card_le_card_of_injective Φ hΦ
    _ = Nat.card (rs E).range ^ s.card := by rw [Nat.card_fun, hm]; congr 1; simp

end FramedDeformation
end
end
section

open scoped Matrix Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing PolarisedDeformation IsLocalRing
open FramedDeformation.JointCoordinateFamily FramedDeformation.JointSolutionMaps FramedDeformation.JointSolutionVector

noncomputable section
namespace FramedDeformation

theorem jFin_holds : JointFinitenessStatements.JointSolutionsFinite := by
  intro l _ E m ι _ H N gn c T ρ fd hU
  choose h hh using fun i => homFin_holds l E (T i) fd
  refine ⟨∑ i, h i + ∑ i, N i, fun A hA hlam hc => ?_⟩
  have hF : Finite (rs E).range := (oEx l E fd).1
  have hpos : 0 < Nat.card (rs E).range := Nat.card_pos
  have hm : Nat.card (maximalIdeal A.R) = Nat.card (rs E).range := by
    have := LocalHomFiniteness.card_max A
    rw [hc, pow_two] at this
    exact (Nat.eq_of_mul_eq_mul_right hpos this).symm
  have hfinA : Finite (maximalIdeal A.R) := Nat.finite_of_card_ne_zero (by rw [hm]; exact hpos.ne')
  have hfinH : ∀ i, Finite ((T i).R →ₐ[OE E] A.R) := fun i =>
    Set.finite_univ_iff.1 (hh i A hA hlam hc).1
  let f : ∀ x : (JointEquationSolutions (H := H) (N := N) gn c A), ∀ i, (T i).R →ₐ[OE E] A.R := fun x i =>
    ((hU i).2 A _ (pointFamily_lift x.2 i)).exists.choose
  have hf : ∀ (x : (JointEquationSolutions (H := H) (N := N) gn c A)) i, ∀ g ∈ H i,
      push (f x i : (T i).R →+* A.R) (ρ i) g = pointFamily H N x.1 i g :=
    fun x i => ((hU i).2 A _ (pointFamily_lift x.2 i)).exists.choose_spec
  let Ψ : (JointEquationSolutions (H := H) (N := N) gn c A) →
      (∀ i, (T i).R →ₐ[OE E] A.R) × ((Σ i, Fin (N i)) → maximalIdeal A.R) := fun x =>
    (f x, fun p => ⟨x.1 (Sum.inr p), by simpa [jointCoordBasePoint] using x.2.1 (Sum.inr p)⟩)
  have hΨ : Function.Injective Ψ := by
    rintro x y e
    have e1 : f x = f y := congrArg Prod.fst e
    have e2 := congrArg Prod.snd e
    apply Subtype.ext
    funext p
    rcases p with ⟨i, g, a, b⟩ | q
    · have hx := hf x i g g.2
      have hy := hf y i g g.2
      rw [e1] at hx
      have := congrArg (fun M : GL (Fin m) A.R => M.val a b) (hx.symm.trans hy)
      simp only [pointFamily_eq x.2 i g.2, pointFamily_eq y.2 i g.2] at this
      exact this
    · exact congrArg Subtype.val (congrFun e2 q)
  have hfin : Finite (JointEquationSolutions (H := H) (N := N) gn c A) := Finite.of_injective Ψ hΨ
  refine ⟨Set.toFinite _, ?_⟩
  rw [← Nat.card_coe_set_eq]
  calc Nat.card (JointEquationSolutions (H := H) (N := N) gn c A)
      ≤ Nat.card ((∀ i, (T i).R →ₐ[OE E] A.R) × ((Σ i, Fin (N i)) → maximalIdeal A.R)) :=
        Nat.card_le_card_of_injective Ψ hΨ
    _ = (∏ i, Nat.card ((T i).R →ₐ[OE E] A.R)) * Nat.card (rs E).range ^ (∑ i, N i) := by
        rw [Nat.card_prod, Nat.card_pi, Nat.card_fun, hm, Nat.card_sigma]; simp
    _ ≤ (∏ i, Nat.card (rs E).range ^ h i) * Nat.card (rs E).range ^ (∑ i, N i) := by
        refine Nat.mul_le_mul_right _ (Finset.prod_le_prod' fun i _ => ?_)
        have := (hh i A hA hlam hc).2
        rwa [Set.ncard_univ] at this
    _ = Nat.card (rs E).range ^ (∑ i, h i + ∑ i, N i) := by
        rw [Finset.prod_pow_eq_pow_sum, pow_add]

end FramedDeformation
end
end
section

open scoped Matrix Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing PolarisedDeformation IsLocalRing
open FramedDeformation.JointCoordinateFamily FramedDeformation.JointSolutionMaps FramedDeformation.JointSolutionVector

noncomputable section
namespace FramedDeformation
namespace EntryNormCoercion
variable {l : ℕ} [Fact l.Prime] {m : ℕ}

theorem norm_ent {x : Ol l} {c : ℕ} (h : x ∈ Ideal.span {(l : Ol l) ^ (c + 1)}) :
    ‖(x : Ql l)‖ ≤ ‖(l : Ql l)‖ ^ (c + 1) := by
  obtain ⟨y, rfl⟩ := Ideal.mem_span_singleton.1 h
  have e : (((l : Ol l) ^ (c + 1) * y : Ol l) : Ql l) = (l : Ql l) ^ (c + 1) * (y : Ql l) := by simp
  rw [e, norm_mul, norm_pow]
  exact mul_le_of_le_one_right (by positivity) (WeightBoxInvariance.norm_le y)

theorem coe_sub (M : Matrix (Fin m) (Fin m) (Ol l)) (a b : Fin m) :
    (((M - 1) a b : Ol l) : Ql l) = (M a b : Ql l) - if a = b then 1 else 0 := by
  by_cases h : a = b <;> simp [h]

theorem coe_sub_one_apply_eq_ite {E : Cf l} (M : Matrix (Fin m) (Fin m) (OE E)) (a b : Fin m) :
    (((M - 1) a b : OE E) : Ql l) = (M a b : Ql l) - if a = b then 1 else 0 := by
  by_cases h : a = b <;> simp [h]

end EntryNormCoercion

theorem yVec_holds : JointFinitenessStatements.JointSolutionOfCongruentReps := by
  intro l _ E m ι _ H N gn c fd y hy
  choose s hp hh hc using fun i => LocalLiftingRing.Alg.lift_self LocalLiftingRing.A.alg fd (hy i).1
    (fun g hg a b => (hy i).2.2 g hg a b)
  have hl1 : ‖(l : Ql l)‖ < 1 := LocalLiftingRing.norm_l
  have hlp : 0 < ‖(l : Ql l)‖ := norm_pos_iff.2 LocalLiftingRing.l_ne
  have hent : ∀ i, ∀ g ∈ H i, ∀ a b, (((s i g).val a b : OE E) : Ql l) = ((y i g).val a b : Ql l) :=
    fun i g hg a b => congrArg (fun M : GL (Fin m) (Ol l) => ((M.val a b : Ol l) : Ql l)) (hp i g hg)
  have hsub : ∀ i, ∀ g ∈ H i, ∀ a b,
      ((((s i g).val - 1) a b : OE E) : Ql l) = ((((y i g).val - 1) a b : Ol l) : Ql l) :=
    fun i g hg a b => by rw [EntryNormCoercion.coe_sub_one_apply_eq_ite, EntryNormCoercion.coe_sub, hent i g hg]
  have hnorm : ∀ i, ∀ g ∈ H i, ∀ a b, ‖((((y i g).val - 1) a b : Ol l) : Ql l)‖ ≤ ‖(l : Ql l)‖ ^ (c + 1) :=
    fun i g hg a b => EntryNormCoercion.norm_ent ((hy i).2.1 g hg a b)
  let q : ∀ i, Fin (N i) → Ql l := fun i j =>
    ((((y i (gn i j).1).val - 1) (gn i j).2.1 (gn i j).2.2 : Ol l) : Ql l)
  have hqE : ∀ i j, q i j ∈ E := fun i j => by
    simp only [q, EntryNormCoercion.coe_sub]
    refine sub_mem ((hy i).2.2 _ (gn i j).1.2 _ _) ?_
    split_ifs
    · exact one_mem E
    · exact zero_mem E
  have hqn : ∀ i j, ‖q i j / (l : Ql l) ^ c‖ ≤ ‖(l : Ql l)‖ := fun i j => by
    rw [norm_div, norm_pow, div_le_iff₀ (pow_pos hlp c), ← pow_succ']
    exact hnorm i _ (gn i j).1.2 _ _
  let z : ∀ i, Fin (N i) → OE E := fun i j => ⟨q i j / (l : Ql l) ^ c, mem_coefficientRing_iff.2
    ⟨div_mem (hqE i j) (pow_mem (by simp) c), (hqn i j).trans hl1.le⟩⟩
  have hv := vec_sol (A := LocalLiftingRing.integersCompleteLocal E fd) (H := H) (N := N) (gn := gn) (c := c) s z hh hc
    (fun i g hg a b => by
      have h := (hnorm i g hg a b).trans_lt (pow_lt_one₀ hlp.le hl1 (Nat.succ_ne_zero c))
      rw [← hsub i g hg a b] at h
      exact mem_lam.2 h)
    (fun i j => mem_lam.2 ((hqn i j).trans_lt hl1))
    (fun i j => Subtype.ext (by
      show (l : Ql l) ^ c * (q i j / (l : Ql l) ^ c) = _
      rw [mul_div_cancel₀ _ (pow_ne_zero _ LocalLiftingRing.l_ne)]
      exact (hsub i _ (gn i j).1.2 _ _).symm))
  exact ⟨vec (H := H) (N := N) s z, hv, fun i g hg a b => hent i g hg a b⟩

end FramedDeformation
end
end
