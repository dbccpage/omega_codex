import Gln.Reciprocity.RegularWeight.Algebra.LiftingAlgebra.Defs
section

open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing PolarisedDeformation IsLocalRing FramedDeformation

noncomputable section
namespace ChangeOfWeight.SquareZeroExtensionPoint
variable {l : ℕ} [Fact l.Prime] {E : Cf l}

abbrev opMod (Λ D : Type) [CommRing Λ] [AddCommGroup D] [Module Λ D] : Module Λᵐᵒᵖ D :=
  Module.compHom D (RingEquiv.toOpposite Λ).symm.toRingHom

theorem opCen (Λ D : Type) [CommRing Λ] [AddCommGroup D] [Module Λ D] :
    letI := opMod Λ D; IsCentralScalar Λ D :=
  letI := opMod Λ D; ⟨fun _ _ => rfl⟩

abbrev trivSqZeroExtCommRing (Λ D : Type) [CommRing Λ] [AddCommGroup D] [Module Λ D] : CommRing (TrivSqZeroExt Λ D) :=
  letI := opMod Λ D; haveI := opCen Λ D; TrivSqZeroExt.commRing

section
variable {Λ : Type} [CommRing Λ] [Algebra (OE E) Λ] {P : CompleteNoetherianLocalAlgebra E} (x : P.R →ₐ[OE E] Λ)
  (D : Type) [AddCommGroup D] [Module Λ D]

def sqSub : letI := trivSqZeroExtCommRing Λ D; Subring (TrivSqZeroExt Λ D) :=
  letI := trivSqZeroExtCommRing Λ D
  { carrier := {t | t.fst ∈ Set.range x}
    mul_mem' := by
      rintro a b ⟨p, hp⟩ ⟨q, hq⟩
      exact ⟨p * q, by rw [map_mul, hp, hq]; rfl⟩
    one_mem' := ⟨1, by rw [map_one]; rfl⟩
    add_mem' := by
      rintro a b ⟨p, hp⟩ ⟨q, hq⟩
      exact ⟨p + q, by rw [map_add, hp, hq]; rfl⟩
    zero_mem' := ⟨0, by rw [map_zero]; rfl⟩
    neg_mem' := by
      rintro a ⟨p, hp⟩
      exact ⟨-p, by rw [map_neg, hp]; rfl⟩ }

theorem mem_sqS (t : TrivSqZeroExt Λ D) : (letI := trivSqZeroExtCommRing Λ D; t ∈ sqSub x D) ↔ t.fst ∈ Set.range x :=
  Iff.rfl

end

section
variable {Λ : Type} [CommRing Λ] [Algebra (OE E) Λ] {P : CompleteNoetherianLocalAlgebra E} (x : P.R →ₐ[OE E] Λ)
  (D : Type) [AddCommGroup D] [Module Λ D]

def SquareZeroSubringType : Type := letI := trivSqZeroExtCommRing Λ D; ↥(sqSub x D)

instance sqRing : CommRing (SquareZeroSubringType x D) := letI := trivSqZeroExtCommRing Λ D; (sqSub x D).toCommRing

variable {x D}
def sqFst (t : SquareZeroSubringType x D) : Λ := letI := trivSqZeroExtCommRing Λ D; (t : ↥(sqSub x D)).1.fst
def sqSnd (t : SquareZeroSubringType x D) : D := letI := trivSqZeroExtCommRing Λ D; (t : ↥(sqSub x D)).1.snd
def sqMk (a : Λ) (d : D) (h : a ∈ Set.range x) : SquareZeroSubringType x D :=
  letI := trivSqZeroExtCommRing Λ D; (⟨(a, d), h⟩ : ↥(sqSub x D))

@[simp] theorem fs_mk (a : Λ) (d : D) (h : a ∈ Set.range x) : sqFst (sqMk a d h) = a := rfl
@[simp] theorem sqSnd_sqMk (a : Λ) (d : D) (h : a ∈ Set.range x) : sqSnd (sqMk a d h) = d := rfl
theorem fs_mem (t : SquareZeroSubringType x D) : sqFst t ∈ Set.range x := letI := trivSqZeroExtCommRing Λ D; (t : ↥(sqSub x D)).2
theorem sq_ext {t u : SquareZeroSubringType x D} (h1 : sqFst t = sqFst u) (h2 : sqSnd t = sqSnd u) : t = u :=
  letI := trivSqZeroExtCommRing Λ D; Subtype.ext (TrivSqZeroExt.ext h1 h2)
@[simp] theorem fs_mul (t u : SquareZeroSubringType x D) : sqFst (t * u) = sqFst t * sqFst u := rfl
@[simp] theorem sqSnd_mul (t u : SquareZeroSubringType x D) : sqSnd (t * u) = sqFst t • sqSnd u + sqFst u • sqSnd t := rfl
@[simp] theorem fs_add (t u : SquareZeroSubringType x D) : sqFst (t + u) = sqFst t + sqFst u := rfl
@[simp] theorem sqSnd_add (t u : SquareZeroSubringType x D) : sqSnd (t + u) = sqSnd t + sqSnd u := rfl
@[simp] theorem fs_one : sqFst (1 : SquareZeroSubringType x D) = 1 := rfl
@[simp] theorem sqSnd_one : sqSnd (1 : SquareZeroSubringType x D) = 0 := rfl
@[simp] theorem fs_zero : sqFst (0 : SquareZeroSubringType x D) = 0 := rfl
@[simp] theorem sqSnd_zero : sqSnd (0 : SquareZeroSubringType x D) = 0 := rfl
@[simp] theorem fs_neg (t : SquareZeroSubringType x D) : sqFst (-t) = -sqFst t := rfl
@[simp] theorem sqSnd_neg (t : SquareZeroSubringType x D) : sqSnd (-t) = -sqSnd t := rfl
@[simp] theorem fs_sub (t u : SquareZeroSubringType x D) : sqFst (t - u) = sqFst t - sqFst u := by
  rw [sub_eq_add_neg, fs_add, fs_neg, sub_eq_add_neg]
@[simp] theorem sqSnd_sub (t u : SquareZeroSubringType x D) : sqSnd (t - u) = sqSnd t - sqSnd u := by
  rw [sub_eq_add_neg, sqSnd_add, sqSnd_neg, sub_eq_add_neg]

variable (x D)
def sqAlg : OE E →+* SquareZeroSubringType x D where
  toFun o := sqMk (algebraMap _ Λ o) 0 ⟨algebraMap _ _ o, x.commutes o⟩
  map_one' := sq_ext (by simp) (by simp)
  map_mul' a b := sq_ext (map_mul (algebraMap (OE E) Λ) a b)
    (show (0 : D) = algebraMap _ Λ a • (0 : D) + algebraMap _ Λ b • (0 : D) by simp)
  map_zero' := sq_ext (by simp) (by simp)
  map_add' a b := sq_ext (map_add (algebraMap (OE E) Λ) a b)
    (show (0 : D) = 0 + 0 by simp)

instance sqAlgI : Algebra (OE E) (SquareZeroSubringType x D) := (sqAlg x D).toAlgebra

variable {x D}
@[simp] theorem fs_alg (o : OE E) : sqFst (algebraMap (OE E) (SquareZeroSubringType x D) o) = algebraMap _ Λ o := rfl
@[simp] theorem sqSnd_algebraMap (o : OE E) : sqSnd (algebraMap (OE E) (SquareZeroSubringType x D) o) = 0 := rfl

end
end ChangeOfWeight.SquareZeroExtensionPoint
end
end
section

open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing PolarisedDeformation IsLocalRing FramedDeformation

noncomputable section
namespace ChangeOfWeight.SquareZeroExtensionPoint
variable {l : ℕ} [Fact l.Prime] {E : Cf l}

section
variable {Λ : Type} [CommRing Λ] [Algebra (OE E) Λ] {P : CompleteNoetherianLocalAlgebra E} {x : P.R →ₐ[OE E] Λ}
  {D : Type} [AddCommGroup D] [Module Λ D]

instance sqFin [Finite Λ] [Finite D] : Finite (SquareZeroSubringType x D) :=
  Finite.of_injective (fun t => (sqFst t, sqSnd t)) fun _ _ h =>
    sq_ext (congrArg Prod.fst h) (congrArg Prod.snd h)

instance nontrivial_squareZeroSubring [Nontrivial Λ] : Nontrivial (SquareZeroSubringType x D) :=
  ⟨⟨0, 1, fun h => zero_ne_one (congrArg sqFst h)⟩⟩

theorem sq_unit (t : SquareZeroSubringType x D) (u : P.R) (h : sqFst t * x u = 1) : IsUnit t := by
  have h1 : t * sqMk (x u) (-(x u * x u) • sqSnd t) (Set.mem_range_self u) = 1 := by
    refine sq_ext ?_ ?_
    · simpa using h
    simp only [sqSnd_mul, fs_mk, sqSnd_sqMk, sqSnd_one, smul_smul, ← add_smul]
    have : sqFst t * -(x u * x u) + x u = 0 := by linear_combination (-(x u)) * h
    rw [this, zero_smul]
  exact ⟨⟨t, _, h1, by rw [mul_comm]; exact h1⟩, rfl⟩

theorem sq_jac (t : SquareZeroSubringType x D) (p : P.R) (hp : p ∈ maximalIdeal P.R) (ht : sqFst t = x p) :
    t ∈ (⊥ : Ideal (SquareZeroSubringType x D)).jacobson := by
  refine Ideal.mem_jacobson_bot.2 fun y => ?_
  obtain ⟨q, hq⟩ := fs_mem y
  have hm : p * q + 1 ∉ maximalIdeal P.R := fun h =>
    (maximalIdeal.isMaximal P.R).ne_top ((Ideal.eq_top_iff_one _).2
      (by simpa using sub_mem h (Ideal.mul_mem_right q _ hp)))
  obtain ⟨v, hv⟩ := notMem_maximalIdeal.1 hm
  refine sq_unit _ (↑v⁻¹ : P.R) ?_
  rw [fs_add, fs_mul, fs_one, ht, ← hq, ← map_mul, ← map_one x, ← map_add, ← map_mul, ← hv]
  simp

end

section
variable {Λ : Type} [CommRing Λ] [Algebra (OE E) Λ] {P : CompleteNoetherianLocalAlgebra E} (x : P.R →ₐ[OE E] Λ)
  (D : Type) [AddCommGroup D] [Module Λ D] [Finite Λ] [Finite D] [Nontrivial Λ]

theorem sq_nil : ∃ N : ℕ, (⊥ : Ideal (SquareZeroSubringType x D)).jacobson ^ N = ⊥ :=
  IsArtinianRing.isNilpotent_jacobson_bot

def squareZeroCompleteLocal : CompleteNoetherianLocalAlgebra E :=
  LocalLiftingRing.A.artinianCompleteLocal (B := SquareZeroSubringType x D) (sq_nil x D).choose_spec
    (fun o ho => sq_jac _ (algebraMap _ P.R o) (P.lam o ho) (by rw [fs_alg, x.commutes]))
    fun t => by
      obtain ⟨p, hp⟩ := fs_mem t
      obtain ⟨o, ho⟩ := P.res p
      exact ⟨o, sq_jac _ _ ho (by rw [fs_sub, fs_alg, ← hp, map_sub, x.commutes])⟩

variable {x D}
def derivationToSquareZero {A : Type} [CommRing A] [Algebra (OE E) A] (φ : A →ₐ[OE E] P.R) (δ : A → D)
    (hadd : ∀ a b, δ (a + b) = δ a + δ b) (hmul : ∀ a b, δ (a * b) = x (φ a) • δ b + x (φ b) • δ a)
    (halg : ∀ o, δ (algebraMap (OE E) A o) = 0) : A →ₐ[OE E] SquareZeroSubringType x D where
  toFun a := (sqMk (x (φ a)) (δ a) (Set.mem_range_self _) : SquareZeroSubringType x D)
  map_one' := sq_ext (by simp) (by simpa using halg 1)
  map_mul' a b := sq_ext (by simp) (by simp [hmul])
  map_zero' := sq_ext (by simp) (by simpa using halg 0)
  map_add' a b := sq_ext (by simp) (by simp [hadd])
  commutes' o := sq_ext (by simp) (by simpa using halg o)

def sqLift {A : Type} [CommRing A] [Algebra (OE E) A] (φ : A →ₐ[OE E] P.R) (δ : A → D)
    (hadd : ∀ a b, δ (a + b) = δ a + δ b) (hmul : ∀ a b, δ (a * b) = x (φ a) • δ b + x (φ b) • δ a)
    (halg : ∀ o, δ (algebraMap (OE E) A o) = 0) : A →ₐ[OE E] (squareZeroCompleteLocal x D).R :=
  derivationToSquareZero φ δ hadd hmul halg

@[simp] theorem sqFst_sqLift {A : Type} [CommRing A] [Algebra (OE E) A] (φ : A →ₐ[OE E] P.R) (δ : A → D)
    (hadd hmul halg) (a : A) : sqFst (sqLift φ δ hadd hmul halg a : SquareZeroSubringType x D) = x (φ a) := rfl
@[simp] theorem sqSnd_sqLift {A : Type} [CommRing A] [Algebra (OE E) A] (φ : A →ₐ[OE E] P.R) (δ : A → D)
    (hadd hmul halg) (a : A) : sqSnd (sqLift φ δ hadd hmul halg a : SquareZeroSubringType x D) = δ a := rfl

end
end ChangeOfWeight.SquareZeroExtensionPoint
end
end
section

open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing PolarisedDeformation IsLocalRing FramedDeformation

noncomputable section
namespace ChangeOfWeight.SquareZeroExtensionPoint
variable {l : ℕ} [Fact l.Prime] {E : Cf l}

section
variable {Λ : Type} [CommRing Λ] [Algebra (OE E) Λ] {P : CompleteNoetherianLocalAlgebra E} {x : P.R →ₐ[OE E] Λ}
  {D : Type} [AddCommGroup D] [Module Λ D] [Finite Λ] [Finite D] [Nontrivial Λ]

def sqProj : (squareZeroCompleteLocal x D).R →ₐ[OE E] (squareZeroCompleteLocal x D).R :=
  ({ toFun t := sqMk (sqFst t) 0 (fs_mem t)
     map_one' := sq_ext (by simp) (by simp)
     map_mul' a b := sq_ext (by simp) (by simp)
     map_zero' := sq_ext (by simp) (by simp)
     map_add' a b := sq_ext (by simp) (by simp)
     commutes' o := sq_ext (by simp) (by simp) } : SquareZeroSubringType x D →ₐ[OE E] SquareZeroSubringType x D)

@[simp] theorem sqFst_sqProj (t : (squareZeroCompleteLocal x D).R) : sqFst (sqProj t : SquareZeroSubringType x D) = sqFst (t : SquareZeroSubringType x D) := rfl
@[simp] theorem sqSnd_sqProj (t : (squareZeroCompleteLocal x D).R) : sqSnd (sqProj t : SquareZeroSubringType x D) = 0 := rfl
end

def PushoutUniversalProperty {R₀ R R₁ P : CompleteNoetherianLocalAlgebra E} (f : R₀.R →ₐ[OE E] R.R) (g : R₀.R →ₐ[OE E] R₁.R) (f' : R₁.R →ₐ[OE E] P.R)
    (g' : R.R →ₐ[OE E] P.R) : Prop :=
  ∀ (B : CompleteNoetherianLocalAlgebra E) (u : R.R →ₐ[OE E] B.R) (v : R₁.R →ₐ[OE E] B.R), u.comp f = v.comp g →
    ∃! w : P.R →ₐ[OE E] B.R, w.comp g' = u ∧ w.comp f' = v


section
variable {R₀ R R₁ P : CompleteNoetherianLocalAlgebra E} {f : R₀.R →ₐ[OE E] R.R} {g : R₀.R →ₐ[OE E] R₁.R}
  {f' : R₁.R →ₐ[OE E] P.R} {g' : R.R →ₐ[OE E] P.R}
  {Λ : Type} [CommRing Λ] [Algebra (OE E) Λ] [Finite Λ] {x : P.R →ₐ[OE E] Λ}
  {D : Type} [AddCommGroup D] [Module Λ D] [Finite D]

theorem sqLift_compatible_of_comp_eq [Nontrivial Λ] (hc : g'.comp f = f'.comp g) (σ : R.R → D) (h1 h2 h3)
    (hσ : ∀ r, σ (f r) = 0) :
    (sqLift (x := x) g' σ h1 h2 h3).comp f = (sqLift f' (fun _ => (0 : D)) (fun _ _ => by simp)
      (fun _ _ => by simp) fun _ => rfl).comp g :=
  AlgHom.ext fun r => sq_ext (by simpa using congrArg x (AlgHom.congr_fun hc r)) (by simpa using hσ r)

theorem der_uniq (hc : g'.comp f = f'.comp g) (hu : PushoutUniversalProperty f g f' g') (δ : P.R → D)
    (hδ : δ ∈ DerivationsAlong (f' : R₁.R →+* P.R) (x : P.R →+* Λ) D) (h0 : ∀ b, δ (g' b) = 0) : δ = 0 := by
  rcases subsingleton_or_nontrivial Λ with hs | hs
  · have : Subsingleton D := Module.subsingleton Λ D
    exact funext fun _ => Subsingleton.elim _ _
  obtain ⟨ha, hm, hk⟩ := hδ
  have halg : ∀ o, δ (algebraMap (OE E) P.R o) = 0 := fun o => by
    rw [← f'.commutes o]; exact hk _
  let w1 := sqLift (x := x) (AlgHom.id (OE E) P.R) δ ha hm halg
  let w0 := sqLift (x := x) (D := D) (AlgHom.id (OE E) P.R) (fun _ => 0) (fun _ _ => by simp)
    (fun _ _ => by simp) fun _ => rfl
  let u := sqLift (x := x) (D := D) g' (fun _ => 0) (fun _ _ => by simp) (fun _ _ => by simp) fun _ => rfl
  let v := sqLift (x := x) (D := D) f' (fun _ => 0) (fun _ _ => by simp) (fun _ _ => by simp) fun _ => rfl
  have hcomp := sqLift_compatible_of_comp_eq (x := x) (D := D) hc (fun _ => 0) (fun _ _ => by simp) (fun _ _ => by simp)
    (fun _ => rfl) fun _ => rfl
  obtain ⟨w, _, hw⟩ := hu _ u v hcomp
  have e1 : w1 = w := hw w1 ⟨AlgHom.ext fun a => sq_ext rfl (h0 a), AlgHom.ext fun b => sq_ext rfl (hk b)⟩
  have e0 : w0 = w := hw w0 ⟨AlgHom.ext fun a => sq_ext rfl rfl, AlgHom.ext fun b => sq_ext rfl rfl⟩
  funext a
  have := congrArg (fun t : (squareZeroCompleteLocal x D).R => sqSnd (t : SquareZeroSubringType x D)) (AlgHom.congr_fun (e1.trans e0.symm) a)
  exact this

end

section
variable {R₀ R R₁ P : CompleteNoetherianLocalAlgebra E} {f : R₀.R →ₐ[OE E] R.R} {g : R₀.R →ₐ[OE E] R₁.R}
  {f' : R₁.R →ₐ[OE E] P.R} {g' : R.R →ₐ[OE E] P.R}
  {Λ : Type} [CommRing Λ] [Algebra (OE E) Λ] [Finite Λ] {x : P.R →ₐ[OE E] Λ}
  {D : Type} [AddCommGroup D] [Module Λ D] [Finite D]

theorem der_ext (hc : g'.comp f = f'.comp g) (hu : PushoutUniversalProperty f g f' g') (σ : R.R → D)
    (hσ : σ ∈ DerivationsAlong (f : R₀.R →+* R.R) ((x.comp g' : R.R →ₐ[OE E] Λ) : R.R →+* Λ) D) :
    ∃ σ' ∈ DerivationsAlong (f' : R₁.R →+* P.R) (x : P.R →+* Λ) D, ∀ a, σ' (g' a) = σ a := by
  rcases subsingleton_or_nontrivial Λ with hs | hs
  · have : Subsingleton D := Module.subsingleton Λ D
    exact ⟨0, ⟨fun _ _ => by simp, fun _ _ => by simp, fun _ => rfl⟩, fun _ => Subsingleton.elim _ _⟩
  obtain ⟨ha, hm, hk⟩ := hσ
  have halg : ∀ o, σ (algebraMap (OE E) R.R o) = 0 := fun o => by
    rw [← f.commutes o]; exact hk _
  let u := sqLift (x := x) g' σ ha (fun a b => hm a b) halg
  let v := sqLift (x := x) (D := D) f' (fun _ => 0) (fun _ _ => by simp) (fun _ _ => by simp) fun _ => rfl
  obtain ⟨w, ⟨hw1, hw2⟩, -⟩ := hu _ u v (sqLift_compatible_of_comp_eq hc σ _ _ _ hk)
  let u0 := sqLift (x := x) (D := D) g' (fun _ => 0) (fun _ _ => by simp) (fun _ _ => by simp) fun _ => rfl
  obtain ⟨w', -, hw'⟩ := hu _ u0 v (sqLift_compatible_of_comp_eq (x := x) (D := D) hc (fun _ => 0) (fun _ _ => by simp)
    (fun _ _ => by simp) (fun _ => rfl) fun _ => rfl)
  have hg1 : ∀ a, sqFst (w (g' a) : SquareZeroSubringType x D) = x (g' a) := fun a =>
    congrArg (fun t : (squareZeroCompleteLocal x D).R => sqFst (t : SquareZeroSubringType x D)) (AlgHom.congr_fun hw1 a)
  have hg2 : ∀ b, sqFst (w (f' b) : SquareZeroSubringType x D) = x (f' b) := fun b =>
    congrArg (fun t : (squareZeroCompleteLocal x D).R => sqFst (t : SquareZeroSubringType x D)) (AlgHom.congr_fun hw2 b)
  have e1 : sqProj.comp w = w' := hw' _ ⟨AlgHom.ext fun a => sq_ext (hg1 a) rfl,
    AlgHom.ext fun b => sq_ext (hg2 b) rfl⟩
  have e0 : (sqLift (x := x) (D := D) (AlgHom.id (OE E) P.R) (fun _ => 0) (fun _ _ => by simp)
      (fun _ _ => by simp) fun _ => rfl) = w' := hw' _ ⟨AlgHom.ext fun a => sq_ext rfl rfl,
    AlgHom.ext fun b => sq_ext rfl rfl⟩
  have hf : ∀ a, sqFst (w a : SquareZeroSubringType x D) = x a := fun a =>
    (congrArg (fun t : (squareZeroCompleteLocal x D).R => sqFst (t : SquareZeroSubringType x D)) (AlgHom.congr_fun (e1.trans e0.symm) a) :)
  refine ⟨fun a => sqSnd (w a : SquareZeroSubringType x D), ⟨fun a b => ?_, fun a b => ?_, fun b => ?_⟩, fun a => ?_⟩
  · exact (congrArg (fun t : (squareZeroCompleteLocal x D).R => sqSnd (t : SquareZeroSubringType x D)) (map_add w a b)).trans
      (sqSnd_add (w a : SquareZeroSubringType x D) (w b))
  · have := sqSnd_mul (w a : SquareZeroSubringType x D) (w b)
    rw [hf, hf] at this
    exact (congrArg (fun t : (squareZeroCompleteLocal x D).R => sqSnd (t : SquareZeroSubringType x D)) (map_mul w a b)).trans this
  · exact congrArg (fun t : (squareZeroCompleteLocal x D).R => sqSnd (t : SquareZeroSubringType x D)) (AlgHom.congr_fun hw2 b)
  · exact congrArg (fun t : (squareZeroCompleteLocal x D).R => sqSnd (t : SquareZeroSubringType x D)) (AlgHom.congr_fun hw1 a)

end
end ChangeOfWeight.SquareZeroExtensionPoint
end
end
section

open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing PolarisedDeformation IsLocalRing FramedDeformation

noncomputable section
namespace ChangeOfWeight.SquareZeroExtensionPoint
variable {l : ℕ} [Fact l.Prime] {E : Cf l}

section
variable {R₀ R R₁ P : CompleteNoetherianLocalAlgebra E} {f : R₀.R →ₐ[OE E] R.R} {g : R₀.R →ₐ[OE E] R₁.R}
  {f' : R₁.R →ₐ[OE E] P.R} {g' : R.R →ₐ[OE E] P.R}
  {Λ : Type} [CommRing Λ] [Algebra (OE E) Λ] {x : P.R →ₐ[OE E] Λ}

theorem der_res (hc : g'.comp f = f'.comp g) {D : Type} [AddCommGroup D] [Module Λ D] (σ : P.R → D)
    (hσ : σ ∈ DerivationsAlong (f' : R₁.R →+* P.R) (x : P.R →+* Λ) D) :
    (fun a => σ (g' a)) ∈ DerivationsAlong (f : R₀.R →+* R.R) ((x.comp g' : R.R →ₐ[OE E] Λ) : R.R →+* Λ) D := by
  obtain ⟨ha, hm, hk⟩ := hσ
  refine ⟨fun a b => ?_, fun a b => ?_, fun r => ?_⟩
  · simp only [map_add, ha]
  · simp only [map_mul, hm]; rfl
  · have : g' (f r) = f' (g r) := AlgHom.congr_fun hc r
    simp only [RingHom.coe_coe] at *
    rw [this]; exact hk _

end

section
variable {R₁ P : CompleteNoetherianLocalAlgebra E} {f' : R₁.R →ₐ[OE E] P.R}
  {Λ : Type} [CommRing Λ] [Algebra (OE E) Λ] {x : P.R →ₐ[OE E] Λ}

theorem der_comb {D : Type} [AddCommGroup D] [Module Λ D] (σ : P.R → D)
    (hσ : σ ∈ DerivationsAlong (f' : R₁.R →+* P.R) (x : P.R →+* Λ) D) (β : Λ) {n : ℕ} (s : Fin n → P.R → Λ)
    (hs : ∀ i, s i ∈ DerivationsAlong (f' : R₁.R →+* P.R) (x : P.R →+* Λ) Λ) (K : Fin n → D) :
    (fun a => β • σ a - ∑ i, s i a • K i) ∈ DerivationsAlong (f' : R₁.R →+* P.R) (x : P.R →+* Λ) D := by
  obtain ⟨ha, hm, hk⟩ := hσ
  refine ⟨fun a b => ?_, fun a b => ?_, fun r => ?_⟩
  · simp only [ha, (hs _).1, add_smul, smul_add, Finset.sum_add_distrib]; abel
  · simp only [hm, (hs _).2.1, add_smul, smul_add, Finset.sum_add_distrib, smul_sub, smul_eq_mul,
      mul_smul, Finset.smul_sum]
    rw [smul_comm β _ (σ b), smul_comm β _ (σ a)]; abel
  · simp only [hk, (hs _).2.2, zero_smul, smul_zero, Finset.sum_const_zero, sub_zero]

end
end ChangeOfWeight.SquareZeroExtensionPoint
end
end
section

open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing PolarisedDeformation IsLocalRing FramedDeformation

noncomputable section
namespace ChangeOfWeight.SquareZeroExtensionPoint
variable {l : ℕ} [Fact l.Prime] {E : Cf l}

section
variable {R₀ R R₁ P : CompleteNoetherianLocalAlgebra E} {f : R₀.R →ₐ[OE E] R.R} {g : R₀.R →ₐ[OE E] R₁.R}
  {f' : R₁.R →ₐ[OE E] P.R} {g' : R.R →ₐ[OE E] P.R}
  {Λ : Type} [CommRing Λ] [Algebra (OE E) Λ] [Finite Λ] {x : P.R →ₐ[OE E] Λ}

theorem squareZero_derivation_property_one (hc : g'.comp f = f'.comp g) (hu : PushoutUniversalProperty f g f' g') (β : Λ) (n : ℕ) (s : Fin n → R.R → Λ)
    (ω : Fin n → R.R →₀ Λ)
    (hs : ∀ i, s i ∈ DerivationsAlong (f : R₀.R →+* R.R) ((x.comp g' : R.R →ₐ[OE E] Λ) : R.R →+* Λ) Λ)
    (hid : ∀ (D : Type) [AddCommGroup D] [Module Λ D] [Finite D],
      ∀ σ ∈ DerivationsAlong (f : R₀.R →+* R.R) ((x.comp g' : R.R →ₐ[OE E] Λ) : R.R →+* Λ) D, ∀ a,
        β • σ a = ∑ i, s i a • (ω i).sum fun b c => c • σ b) :
    ∃ (s' : Fin n → P.R → Λ) (ω' : Fin n → P.R →₀ Λ),
      (∀ i, s' i ∈ DerivationsAlong (f' : R₁.R →+* P.R) (x : P.R →+* Λ) Λ) ∧
      ∀ (D : Type) [AddCommGroup D] [Module Λ D] [Finite D],
        ∀ σ ∈ DerivationsAlong (f' : R₁.R →+* P.R) (x : P.R →+* Λ) D, ∀ a,
          β • σ a = ∑ i, s' i a • (ω' i).sum fun b c => c • σ b := by
  choose s' hs' hsg using fun i => der_ext (D := Λ) hc hu (s i) (hs i)
  refine ⟨s', fun i => Finsupp.mapDomain g' (ω i), hs', fun D _ _ _ σ hσ a => ?_⟩
  have e : ∀ i, ((Finsupp.mapDomain g' (ω i)).sum fun b c => c • σ b) =
      (ω i).sum fun b c => c • σ (g' b) := fun i =>
    Finsupp.sum_mapDomain_index (fun _ => zero_smul _ _) fun _ _ _ => add_smul _ _ _
  simp only [e]
  have h0 := der_uniq hc hu _ (der_comb σ hσ β s' hs' fun i => (ω i).sum fun b c => c • σ (g' b))
    fun b => by
      simp only [hsg]
      exact sub_eq_zero.2 (hid D _ (der_res hc σ hσ) b)
  exact sub_eq_zero.1 (congrFun h0 a)

end

section
variable {R₀ R R₁ P : CompleteNoetherianLocalAlgebra E} {f : R₀.R →ₐ[OE E] R.R} {g : R₀.R →ₐ[OE E] R₁.R}
  {f' : R₁.R →ₐ[OE E] P.R} {g' : R.R →ₐ[OE E] P.R}
  {Λ : Type} [CommRing Λ] [Algebra (OE E) Λ] [Finite Λ] {x : P.R →ₐ[OE E] Λ}

theorem span_range_derivations_comp_eq_top (hc : g'.comp f = f'.comp g) (hu : PushoutUniversalProperty f g f' g') (Λ' : Type) [CommRing Λ'] [Algebra Λ Λ']
    [Finite Λ'] (r : ℕ) (s : Fin r → P.R → Λ') (hs : ∀ i, s i ∈ DerivationsAlong (f' : R₁.R →+* P.R) (x : P.R →+* Λ) Λ')
    (hsp : Submodule.span Λ' (Set.range fun a i => s i a) = ⊤) :
    Submodule.span Λ' (Set.range fun a i => s i (g' a)) = ⊤ := by
  set W := Submodule.span Λ' (Set.range fun a i => s i (g' a))
  let δ : P.R → (Fin r → Λ') ⧸ W.restrictScalars Λ := fun a => Submodule.Quotient.mk fun i => s i a
  have hδ : δ ∈ DerivationsAlong (f' : R₁.R →+* P.R) (x : P.R →+* Λ) _ := by
    refine ⟨fun a b => ?_, fun a b => ?_, fun b => ?_⟩
    · rw [← Submodule.Quotient.mk_add]; exact congrArg Submodule.Quotient.mk <| funext fun i => (hs i).1 a b
    · rw [← Submodule.Quotient.mk_smul, ← Submodule.Quotient.mk_smul, ← Submodule.Quotient.mk_add]
      exact congrArg Submodule.Quotient.mk <| funext fun i => (hs i).2.1 a b
    · rw [← Submodule.Quotient.mk_zero]; exact congrArg Submodule.Quotient.mk <| funext fun i => (hs i).2.2 b
  haveI : Finite ((Fin r → Λ') ⧸ W.restrictScalars Λ) :=
    Finite.of_surjective _ (W.restrictScalars Λ).mkQ_surjective
  have h0 := der_uniq hc hu δ hδ fun b => (Submodule.Quotient.mk_eq_zero _).2
    (Submodule.subset_span ⟨b, rfl⟩)
  refine eq_top_iff.2 (hsp ▸ Submodule.span_le.2 ?_)
  rintro _ ⟨a, rfl⟩
  exact (Submodule.Quotient.mk_eq_zero _).1 (congrFun h0 a)

end

section
variable {R₀ R R₁ P : CompleteNoetherianLocalAlgebra E} {f : R₀.R →ₐ[OE E] R.R} {g : R₀.R →ₐ[OE E] R₁.R}
  {f' : R₁.R →ₐ[OE E] P.R} {g' : R.R →ₐ[OE E] P.R}
  {Λ : Type} [CommRing Λ] [Algebra (OE E) Λ] [Finite Λ] {x : P.R →ₐ[OE E] Λ}

theorem qPrj_derivationsAlong_transfer (hc : g'.comp f = f'.comp g) (hu : PushoutUniversalProperty f g f' g') (β : Λ) (G : ℕ)
    (h : QuasiProjectiveRepresenting Λ (DerivationsAlong (f : R₀.R →+* R.R) ((x.comp g' : R.R →ₐ[OE E] Λ) : R.R →+* Λ)) β G) :
    QuasiProjectiveRepresenting Λ (DerivationsAlong (f' : R₁.R →+* P.R) (x : P.R →+* Λ)) β G := by
  obtain ⟨⟨n, s, ω, hs, hid⟩, h2⟩ := h
  obtain ⟨s', ω', hs', hid'⟩ := squareZero_derivation_property_one hc hu β n s ω hs hid
  exact ⟨⟨n, s', ω', hs', hid'⟩, fun Λ' _ _ _ _ _ hβ r t ht hsp =>
    h2 Λ' hβ r _ (fun i => der_res hc (t i) (ht i)) (span_range_derivations_comp_eq_top hc hu Λ' r t ht hsp)⟩

end
end ChangeOfWeight.SquareZeroExtensionPoint
end
end
section

open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing PolarisedDeformation IsLocalRing FramedDeformation

noncomputable section
namespace ChangeOfWeight.SquareZeroExtensionPoint
variable {l : ℕ} [Fact l.Prime] {E : Cf l}

abbrev twoFam (R R₁ : CompleteNoetherianLocalAlgebra E) : Bool → CompleteNoetherianLocalAlgebra E := fun b => cond b R R₁

abbrev pairFam {R R₁ B : CompleteNoetherianLocalAlgebra E} (u : R.R →ₐ[OE E] B.R) (v : R₁.R →ₐ[OE E] B.R) :
    ∀ b, (twoFam R R₁ b).R →ₐ[OE E] B.R :=
  fun b => Bool.rec (motive := fun b => (twoFam R R₁ b).R →ₐ[OE E] B.R) v u b

theorem push_ex (R₀ R R₁ : CompleteNoetherianLocalAlgebra E) (f : R₀.R →ₐ[OE E] R.R) (g : R₀.R →ₐ[OE E] R₁.R)
    (fd : FiniteDimensional ℚ_[l] E) :
    ∃ (P : CompleteNoetherianLocalAlgebra E) (f' : R₁.R →ₐ[OE E] P.R) (g' : R.R →ₐ[OE E] P.R), g'.comp f = f'.comp g ∧
      PushoutUniversalProperty f g f' g' := by
  obtain ⟨C, fc, xc, hcop⟩ := (PolarisedDeformation.C.cop l E Bool (twoFam R R₁) 0 fd).1
  let i₁ : R.R →ₐ[OE E] C.R := fc true
  let i₂ : R₁.R →ₐ[OE E] C.R := fc false
  let I : Ideal C.R := Ideal.span (Set.range fun r : R₀.R => i₁ (f r) - i₂ (g r))
  have hI : I ≤ maximalIdeal C.R := Ideal.span_le.2 <| by
    rintro _ ⟨r, rfl⟩
    obtain ⟨o, ho⟩ := R₀.res r
    have e : i₁ (f r) - i₂ (g r) = i₁ (f (r - algebraMap _ _ o)) - i₂ (g (r - algebraMap _ _ o)) := by
      simp only [map_sub, AlgHom.commutes]; abel
    show i₁ (f r) - i₂ (g r) ∈ maximalIdeal C.R
    rw [e]
    exact sub_mem (LocalLiftingRing.A.map_max (i₁.comp f) ho) (LocalLiftingRing.A.map_max (i₂.comp g) ho)
  let P : CompleteNoetherianLocalAlgebra E := LocalLiftingRing.A.quotientCompleteLocal C I hI
  let q : C.R →ₐ[OE E] P.R := Ideal.Quotient.mkₐ (OE E) I
  refine ⟨P, q.comp i₂, q.comp i₁, AlgHom.ext fun r => ?_, fun B u v huv => ?_⟩
  · exact Ideal.Quotient.eq.2 (Ideal.subset_span ⟨r, rfl⟩)
  obtain ⟨φ, ⟨hφ, -⟩, hφu⟩ := hcop.up B (pairFam u v) (fun i => i.elim0) fun i => i.elim0
  have h1 : φ.comp i₁ = u := hφ true
  have h2 : φ.comp i₂ = v := hφ false
  have hk : ∀ a ∈ I, φ a = 0 := fun a ha => by
    refine Submodule.span_induction (fun y hy => ?_) (map_zero φ) (fun a b _ _ ha hb => ?_)
      (fun c a _ ha => ?_) ha
    · obtain ⟨r, rfl⟩ := hy
      show φ (i₁ (f r) - i₂ (g r)) = 0
      rw [map_sub, sub_eq_zero]
      exact (AlgHom.congr_fun h1 (f r)).trans ((AlgHom.congr_fun huv r).trans (AlgHom.congr_fun h2 (g r)).symm)
    · rw [map_add, ha, hb, add_zero]
    · rw [smul_eq_mul, map_mul, ha, mul_zero]
  let w : P.R →ₐ[OE E] B.R := Ideal.Quotient.liftₐ I φ hk
  have hwq : w.comp q = φ := AlgHom.ext fun a => Ideal.Quotient.lift_mk I (φ : C.R →+* B.R) hk
  refine ⟨w, ⟨?_, ?_⟩, fun w' ⟨e1, e2⟩ => ?_⟩
  · rw [← AlgHom.comp_assoc, hwq, h1]
  · rw [← AlgHom.comp_assoc, hwq, h2]
  · refine Ideal.Quotient.algHom_ext (OE E) ?_
    refine (hφu _ ⟨fun b => ?_, fun i => i.elim0⟩).trans hwq.symm
    cases b
    · exact (AlgHom.comp_assoc _ _ _).trans e2
    · exact (AlgHom.comp_assoc _ _ _).trans e1

end ChangeOfWeight.SquareZeroExtensionPoint
end
end
