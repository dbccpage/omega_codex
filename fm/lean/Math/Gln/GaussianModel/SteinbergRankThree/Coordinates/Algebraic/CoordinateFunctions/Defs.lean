import Gln.GaussianModel.SteinbergRankThree.Coordinates.Values.Approximation
import Gln.GaussianModel.Foundations.Nullstellensatz.Shadow.Defs

noncomputable section

namespace SteinbergRankThree.Coordinates
open Filter Topology GaussianFoundations GaussianFoundations.Galois GaussianFoundations.Nullstellensatz Maass Maass.Adic Half

variable [Datum] {F : Type} [NontriviallyNormedField F] [NormedAlgebra ℚ_[ℓ] F] {σ : Scale} {K K' K'' : Lin} [Tensor K] [Tensor K'] [Tensor K'']

def within [Complete K] (𝒜 : Adic σ F K) (z : Fin 3 → F) (w : ℝ) (M : Set (Mark F K)) (β : Addr → ℝ) (X : K.Sub Unit) : ℝ :=
  reading 𝒜 z w M β ⊥ - reading 𝒜 z w M β X

variable (K) in
structure Reader extends Pattern K where
  probe : Addr → ℝ
  isThickness_fixedThickness : IsThickness probe
  mass_testElement : 0 < mass probe

namespace Reader
variable (q : Reader K) (g h : Addrˣ) (u v : Addr) (s t s' t' : ℝ) (j : SitedFieldEmbedding K K') {P : Class K}

def stack (T : Set Site) (c : ℝ) (I : K.Sub Unit) : K.Sub Unit := q.label.integral (c • shadow T (.ind I) : GaussianFoundations.Flag _)

def Stacks (T : Set Site) (I : K.Sub Unit) : Prop := ∀ t, q.label.Off (shadow T (.ind I) t)

def scaledThicknessAt (x : Addr) : ℝ := q.height * q.probe x

def pull : Reader K := ⟨q.toPattern.pull g u, fun x => q.probe (x * g + u), q.isThickness_fixedThickness.pull g u, by
  rw [mass_pull]; exact div_pos q.mass_testElement (pow_pos (modulus_pos g) 3)⟩

def scale : Reader K := { q with toPattern := q.toPattern.scale s t }

def act : Reader K := (q.pull h 0).scale 0 (Real.log (modulus h))

def translate : Reader K := (q.pull h 0).scale (-Real.log (modulus h)) 0

def map : Reader K' := { q with toPattern := q.toPattern.map j }

section
variable [Complete K] (𝒜 : Adic σ F K) (z ζ : Fin 3 → F)

abbrev withinAt : K.Sub Unit → ℝ := within 𝒜 z (q.degreeAt 0) (q.problem 0 ζ) q.scaledThicknessAt

def flag : GaussianFoundations.Flag (K.Sub Unit) := shadowOf (fun _ => True) (q.withinAt 𝒜 z ζ)

def valueOver : K.Sub Unit := q.label.integral (q.flag 𝒜 z ζ)

variable [AdicAction σ K]

def value (z : Hs) (ζ : Fin 3 → Cl) : K.Sub Unit := q.valueOver (adic K (coefOf z.vec ζ)) (lower _ z.vec) (lower _ ζ)

def coord (z : Hs) : K.Sub Unit := (q.translate g).value z 0

end

structure IsSubpatternWithLabel (p : Pattern K) (l : Label K ℝ) : Prop where
  sub (a) : ∃ b, p.sub b = q.sub a
  label : q.label = l

variable {q} in
theorem IsSubpatternWithLabel.mem {p l} (o : q.IsSubpatternWithLabel p l) (a : ∀ b, P (p.sub b)) (b : l.In P) : q.In P := ⟨fun i => (o.sub i).elim fun _ e => e ▸ a _, o.label ▸ b⟩

theorem ext {q r : Reader K} (p : q.toPattern = r.toPattern) (b : ∀ x, q.probe x = r.probe x) : q = r := by cases q; cases r; congr; exact funext b

@[simp] theorem pull_toPattern : (q.pull g u).toPattern = q.toPattern.pull g u := rfl
@[simp] theorem scale_toPattern : (q.scale s t).toPattern = q.toPattern.scale s t := rfl
@[simp] theorem map_toPattern : (q.map j).toPattern = q.toPattern.map j := rfl
@[simp] theorem pull_testProfile_apply (x) : (q.pull g u).probe x = q.probe (x * g + u) := rfl
@[simp] theorem scale_testProfile : (q.scale s t).probe = q.probe := rfl
@[simp] theorem map_probe : (q.map j).probe = q.probe := rfl
@[simp] theorem act_toPattern : (q.act h).toPattern = q.toPattern.act h := rfl
@[simp] theorem translate_toPattern : (q.translate h).toPattern = q.toPattern.translate h := rfl

@[simp] theorem pull_one : q.pull 1 0 = q := ext q.toPattern.pull_one (by simp)

theorem pull_pull : (q.pull h v).pull g u = q.pull (g * h) (u * h + v) := ext (Pattern.pull_pull ..) (by simp [add_mul, mul_assoc, add_assoc])

@[simp] theorem scale_zero : q.scale 0 0 = q := ext q.toPattern.scale_zero fun _ => rfl

theorem scale_scale : (q.scale s' t').scale s t = q.scale (s + s') (t + t') := ext (Pattern.scale_scale ..) fun _ => rfl

theorem pull_scale : (q.scale s t).pull g u = (q.pull g u).scale s t := rfl

@[simp] theorem act_one : q.act 1 = q := by simp [act]

theorem act_mul : q.act (g * h) = (q.act h).act g := by simp only [act, pull_scale, pull_pull, scale_scale, log_modulus_mul, zero_mul, add_zero]

@[simp] theorem translate_one : q.translate 1 = q := by simp [translate]

theorem translate_mul : q.translate (g * h) = (q.translate h).translate g := by
  simp only [translate, pull_scale, pull_pull, scale_scale, log_modulus_mul, zero_mul, add_zero, neg_add]

theorem act_eq_scale : q.act h = (q.translate h).scale (Real.log (modulus h)) (Real.log (modulus h)) := by simp [act, translate, scale_scale]

theorem act_scale : (q.scale s t).act h = (q.act h).scale s t := by simp only [act, pull_scale, scale_scale, add_comm]

theorem translate_scale : (q.scale s t).translate h = (q.translate h).scale s t := by simp only [translate, pull_scale, scale_scale, add_comm]

theorem act_eq_pull {h} (e : modulus h = 1) : q.act h = q.pull h 0 := by simp [act, e]

theorem translate_eq_pull {h} (e : modulus h = 1) : q.translate h = q.pull h 0 := by simp [translate, e]

theorem map_pull : (q.pull g u).map j = (q.map j).pull g u := rfl
theorem map_scale : (q.scale s t).map j = (q.map j).scale s t := rfl
theorem map_act : (q.act h).map j = (q.map j).act h := rfl
theorem map_translate : (q.translate h).map j = (q.map j).translate h := rfl
theorem map_map (k : SitedFieldEmbedding K' K'') : (q.map j).map k = q.map (k.comp j) := rfl

theorem map_congr {q : Reader K} (h : q.In P) {j k : SitedFieldEmbedding K K'} (e : ∀ X : K.Sub Unit, P X → j X = k X) : q.map j = q.map k :=
  ext (Pattern.map_congr h e) fun _ => rfl

theorem map_eq_self {q : Reader K} (h : q.In P) {j : SitedFieldEmbedding K K} (e : ∀ X : K.Sub Unit, P X → j X = X) : q.map j = q :=
  ext (Pattern.map_eq_self h e) fun _ => rfl

theorem isThickness_scaledThicknessAt : IsThickness q.scaledThicknessAt := q.isThickness_fixedThickness.const_mul q.height_pos.le

theorem mass_scaledThicknessAt : 0 < mass q.scaledThicknessAt :=
  (mul_pos (pow_pos q.height_pos 3) q.mass_testElement).trans_eq (mass_const_mul _ q.height_pos.le).symm

@[simp] theorem scaledThicknessAt_pull : (q.pull g u).scaledThicknessAt = fun x => q.scaledThicknessAt (x * g + u) := rfl
@[simp] theorem scaledThicknessAt_map : (q.map j).scaledThicknessAt = q.scaledThicknessAt := rfl
@[simp] theorem scaledThicknessAt_scale : (q.scale s t).scaledThicknessAt = fun x => Real.exp t * q.scaledThicknessAt x := funext fun _ => mul_assoc ..

variable [Complete K] [AdicAction σ K]

theorem coord_mul : q.coord (g * h) = (q.translate h).coord g := by unfold coord; rw [translate_mul]

@[simp] theorem coord_one (z) : q.coord 1 z = q.value z 0 := by simp [coord]

theorem coord_eq_pull {g} (e : modulus g = 1) (z) : q.coord g z = (q.pull g 0).value z 0 := by rw [coord, q.translate_eq_pull e]

end Reader

structure Pattern.Fresh (p : Pattern K) (l : Label K ℝ) : Prop where
  uniform : l.IsUniform
  apart : ∃ S T : Set Site, S.Countable ∧ T.Countable ∧ Disjoint S T ∧ p.In (On S) ∧ l.In (On T)

def Pattern.ReadBy (p : Pattern K) (Q : Set (Reader K)) : Prop := ∀ (v : Addr) {C : Set Addrˣ}, IsCompact C → ∀ ε > 0,
  ∃ (n : ℕ) (_ : NeZero n) (q : Fin n → Reader K), (∀ k, q k ∈ Q) ∧ ∀ {σ : Scale} {L : Lin} [Tensor L] [Complete L] [IsRich L] [AdicAction σ L]
    (j : SitedFieldEmbedding K L), ∀ g ∈ Gt, ∀ h ∈ C, ∀ z,
      dist (((p.map j).slots n).mix fun k => ((q k).map j).coord (g * h) z) (((p.map j).pull 1 v).coord (g * h) z) ≤ ε

end SteinbergRankThree.Coordinates
