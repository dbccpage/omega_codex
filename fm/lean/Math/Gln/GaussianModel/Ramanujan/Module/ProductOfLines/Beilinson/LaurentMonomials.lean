import Gln.GaussianModel.Ramanujan.Module.ProjectiveSpace

noncomputable section
namespace RamanujanBound.Lines.Box
open CategoryTheory Limits Axes MvPolynomial

variable {r : ℕ} {C : Type*} [Category C] [Abelian C] [HasCoproducts.{0} C] {W Y : C}

def lin {σ M : Type*} [AddCommGroup M] (f : (σ →₀ ℕ) → M) : MvPolynomial σ ℤ →+ M := ((basisMonomials σ ℤ).constr ℤ f).toAddMonoidHom

@[simp] theorem lin_monomial {σ M : Type*} [AddCommGroup M] (f : (σ →₀ ℕ) → M) (m c) : lin f (monomial m c) = c • f m := by
  rw [← (basisMonomials σ ℤ).constr_basis ℤ f m, ← map_smul, coe_basisMonomials, smul_monomial, smul_eq_mul, mul_one]; rfl

def wt : (Fin r × Fin 2 → ℤ) →+ Fin r → ℤ := .mk' (fun d i => d (i, 0) + d (i, 1)) fun _ _ => funext fun _ => add_add_add_comm ..

@[simps!] def expo : (Fin r × Fin 2 →₀ ℕ) →+ Fin r × Fin 2 → ℤ := .mk' (fun m s => m s) fun _ _ => rfl

theorem weight_eq_weight_exponent (m : Fin r × Fin 2 →₀ ℕ) : Finsupp.weight (fun s => (Pi.single s.1 1 : Fin r → ℤ)) m = wt (expo m) := by
  ext i; simp [wt, Finsupp.weight_apply, Finsupp.sum_fintype, Fintype.sum_prod_type, Pi.single_apply, Finset.sum_add_distrib]

variable (r) in
structure Signs where
  (pos neg : Finset (Fin r × Fin 2))
  deg : Fin r → ℤ

namespace Signs
variable (U U' : Signs r) {a b c : Fin r → ℤ} {d : Fin r × Fin 2 → ℤ}

def Mem (d : Fin r × Fin 2 → ℤ) : Prop := (∀ s ∈ U.pos, 0 ≤ d s) ∧ ∀ s ∈ U.neg, d s < 0

def Has (a : Fin r → ℤ) (d : Fin r × Fin 2 → ℤ) : Prop := U.Mem d ∧ wt d + U.deg = a

def part (W : C) (a : Fin r → ℤ) : C := ∐ fun _ : {d // U.Has a d} => W

open Classical in
def ι (W : C) (a : Fin r → ℤ) (d : Fin r × Fin 2 → ℤ) : W ⟶ U.part W a :=
  if h : U.Has a d then Sigma.ι (fun _ : {d // U.Has a d} => W) ⟨d, h⟩ else 0

def desc (a : Fin r → ℤ) (f : (Fin r × Fin 2 → ℤ) → (W ⟶ Y)) : U.part W a ⟶ Y := Sigma.desc fun d => f d.1

variable {U U'}

theorem ι_zero (h : ¬ U.Has a d) : U.ι W a d = 0 := dite_eq_right h

@[reassoc] theorem ι_desc (h : U.Has a d) (f : _ → (W ⟶ Y)) : U.ι W a d ≫ U.desc a f = f d :=
  (dite_eq_left h =≫ _).trans (Sigma.ι_comp_desc ..)

theorem hom_ext {f g : U.part W a ⟶ Y} (h : ∀ d, U.Has a d → U.ι W a d ≫ f = U.ι W a d ≫ g) : f = g :=
  Sigma.hom_ext _ _ fun d => (dite_eq_left d.2 =≫ f).symm.trans ((h d d.2).trans (dite_eq_left d.2 =≫ g))

theorem isZero_part (h : ∀ d, ¬ U.Has a d) : IsZero (U.part W a) := (IsZero.iff_id_eq_zero _).2 (hom_ext (by simp [h]))

variable (U) in
def act (W : C) (a b : Fin r → ℤ) : MvPolynomial (Fin r × Fin 2) ℤ →+ (U.part W a ⟶ U.part W b) :=
  lin fun m => U.desc a fun d => U.ι W b (expo m + d)

@[reassoc] theorem ι_act (h : U.Has a d) (m k) : U.ι W a d ≫ U.act W a b (monomial m k) = k • U.ι W b (expo m + d) := by
  simp [act, ι_desc h]

theorem Has.add_iff (h : U.Has a d) (e) : U.Has b (e + d) ↔ U.Mem (e + d) ∧ wt e + a = b := by rw [Has, map_add, add_assoc, h.2]

variable (U) in
abbrev obj (W : C) : GrMod (linesDeg r) C where
  obj := U.part W
  act := U.act W
  act_of_ne {g a b x} m n := by
    induction m using IsWeightedHomogeneous.induction_on with
    | zero => simp
    | add _ _ _ _ p q => simp [p, q]
    | monomial m k e => exact hom_ext fun d h => by rw [ι_act h, ι_zero (by simp [h.add_iff, ← weight_eq_weight_exponent, e, n])]; simp
  act_one a := hom_ext fun d h => by simpa using ι_act (W := W) (b := a) h 0 1
  act_mul {g a b x} c y m e := by
    induction m using IsWeightedHomogeneous.induction_on with
    | zero => simp
    | add _ _ _ _ p q => simp [mul_add, p, q]
    | monomial m k w =>
      induction y using MvPolynomial.induction_on' with
      | add _ _ p q => simp [add_mul, p, q]
      | monomial n l =>
        refine hom_ext fun d h => ?_
        rw [monomial_mul_monomial, ι_act h, ι_act_assoc h, map_add]
        by_cases p : U.Has b (expo m + d)
        · simp [ι_act p, add_assoc, smul_smul, mul_comm]
        · rw [ι_zero p, ι_zero fun q => p ((h.add_iff _).2 ⟨⟨fun s u => ?_, fun s u => ?_⟩, by rw [← weight_eq_weight_exponent, w, e]⟩)]
          · simp
          · have := h.1.1 s u; simp; omega
          · have := q.1.2 s u; simp at this ⊢; omega

variable (U) in
def map (f : W ⟶ Y) (a : Fin r → ℤ) : U.part W a ⟶ U.part Y a := U.desc a fun d => f ≫ U.ι Y a d

@[reassoc (attr := simp)] theorem ι_map (f : W ⟶ Y) : U.ι W a d ≫ U.map f a = f ≫ U.ι Y a d := by
  by_cases h : U.Has a d
  exacts [ι_desc h _, by simp [ι_zero h]]

abbrev homMk {M : GrMod (linesDeg r) C} (f : ∀ a, U.part W a ⟶ M.obj a)
    (h : ∀ a b d m, U.Has a d → wt (expo m) + a = b → U.ι W b (expo m + d) ≫ f b = U.ι W a d ≫ f a ≫ M.act a b (monomial m 1)) : U.obj W ⟶ M :=
  ⟨f, (GrMod.homMk (E := U.obj W) f fun a b x m => by
    induction m using IsWeightedHomogeneous.induction_on with
    | zero => simp
    | add _ _ _ _ p q => simp_all
    | monomial m k w =>
      refine hom_ext fun d p => ?_
      rw [ι_act_assoc p, Preadditive.zsmul_comp, h a b d m p (by simp [← weight_eq_weight_exponent, w]),
        show monomial m k = k • monomial m (1 : ℤ) by rw [smul_monomial, smul_eq_mul, mul_one], map_zsmul]
      simp).comm⟩

variable (U C) in
abbrev functor : C ⥤ GrMod (linesDeg r) C where
  obj := U.obj
  map f := homMk (M := U.obj _) (U.map f) fun a b d m h _ => by simp [ι_act h]
  map_id _ := GrMod.hom_ext fun _ => hom_ext (by simp)
  map_comp _ _ := GrMod.hom_ext fun _ => hom_ext (by simp)

instance : (U.functor C).Additive := ⟨GrMod.hom_ext fun _ => hom_ext (by simp)⟩

abbrev compare (e : U.deg = U'.deg) (h : ∀ d m, U.Mem d → (U.Mem (expo m + d) ∧ U'.Mem (expo m + d) ↔ U'.Mem d ∧ U'.Mem (expo m + d))) :
    U.functor C ⟶ U'.functor C where
  app W := homMk (M := U'.obj W) (fun a => U.desc a (U'.ι W a)) fun a b d m p w => by
    have k := h d m p.1
    have u := p.add_iff (b := b) (expo m)
    have v : U'.Has a d ↔ U'.Mem d := and_iff_left (e ▸ p.2)
    rw [ι_desc_assoc p]
    by_cases x : U.Has b (expo m + d) <;> by_cases y : U'.Has a d
    · simp [ι_desc x, ι_act y]
    · simp [ι_desc x, ι_zero y, ι_zero (U := U') (a := b) (d := expo m + d) fun z => by have := z.1; tauto]
    · simp [ι_zero x, ι_act y, ι_zero (U := U') (a := b) (d := expo m + d) fun z => by have := z.1; tauto]
    · simp [ι_zero x, ι_zero y]
  naturality _ _ _ := GrMod.hom_ext fun _ => hom_ext fun d h => by simp [ι_desc h, ι_desc_assoc h]

variable (U C) in
abbrev split (s : Fin r × Fin 2) : ShortComplex (C ⥤ GrMod (linesDeg r) C) where
  f := compare (U := { U with pos := insert s U.pos }) (U' := U) rfl (by simp [Mem, -Prod.forall]; grind)
  g := compare (U := U) (U' := { U with neg := insert s U.neg }) rfl (by simp [Mem, -Prod.forall]; grind)
  zero := NatTrans.ext <| funext fun W => GrMod.hom_ext fun a => hom_ext fun d h => by
    dsimp
    rw [ι_desc_assoc h, ι_desc (by grind [Has, Mem]), ι_zero (by grind [Has, Mem]), comp_zero]

theorem split_exact (U : Signs r) (s : Fin r × Fin 2) (W : C) : ((U.split C s).map ((evaluation _ _).obj W)).ShortExact :=
  (GrMod.shortExact_iff _).2 fun a => ShortComplex.Splitting.shortExact
    { r := U.desc a (ι _ W a)
      s := desc _ a (U.ι W a)
      f_r := hom_ext fun d h => by
        change _ ≫ desc _ a (U.ι W a) ≫ U.desc a _ = _ ≫ 𝟙 (part _ W a)
        rw [ι_desc_assoc h, ι_desc (by grind [Has, Mem]), Category.comp_id]
      s_g := hom_ext fun d h => by
        change _ ≫ desc _ a (U.ι W a) ≫ U.desc a _ = _ ≫ 𝟙 (part _ W a)
        rw [ι_desc_assoc h, ι_desc (by grind [Has, Mem]), Category.comp_id]
      id := by
        change U.desc a (ι { U with pos := insert s U.pos } W a) ≫ desc _ a (U.ι W a) +
          U.desc a (ι { U with neg := insert s U.neg } W a) ≫ desc _ a (U.ι W a) = 𝟙 _
        refine hom_ext fun d h => ?_
        rw [Preadditive.comp_add, ι_desc_assoc h, ι_desc_assoc h, Category.comp_id]
        obtain l | l := le_or_gt 0 (d s)
        · rw [ι_desc (by grind [Has, Mem]), add_eq_left, ι_zero (by grind [Has, Mem]), zero_comp]
        · rw [add_comm, ι_desc (by grind [Has, Mem]), add_eq_left, ι_zero (by grind [Has, Mem]), zero_comp] }

theorem isIso_act {m : Fin r × Fin 2 →₀ ℕ} (h : ∀ s ∈ U.pos ∪ U.neg, m s = 0) (w : wt (expo m) + a = b) : IsIso (U.act W a b (monomial m 1)) := by
  have k (d) : U.Has b (expo m + d) ↔ U.Has a d := by
    simp +contextual [Has, Mem, -Prod.forall, h, ← w, add_assoc]
  refine ⟨U.desc b fun d => U.ι W a (d - expo m), hom_ext fun d p => ?_, hom_ext fun d p => ?_⟩
  · simp [ι_act_assoc p, ι_desc ((k d).2 p)]
  · simp [ι_desc_assoc p, ι_act ((k (d - expo m)).1 (by simpa))]

abbrev poly (a : Fin r → ℤ) : Signs r := ⟨.univ, ∅, a⟩

theorem has_poly : (poly a).Has b d ↔ ∃ m, expo m = d ∧ wt (expo m) + a = b := by
  refine ⟨fun h => ?_, by rintro ⟨m, rfl, h⟩; exact ⟨by simp [Mem], h⟩⟩
  have : expo (Finsupp.equivFunOnFinite.symm fun s => (d s).toNat) = d := funext fun s => by simpa using h.1.1 s
  exact ⟨_, this, this.symm ▸ h.2⟩

theorem Has.le (h : (poly a).Has b d) : a ≤ b := by
  obtain ⟨m, -, rfl⟩ := has_poly.1 h
  intro i; simp [wt]; omega

def value (M : GrMod (linesDeg r) C) (a b : Fin r → ℤ) : (poly a).part (M.obj a) b ⟶ M.obj b :=
  desc _ b fun d => M.act a b (monomial (Finsupp.equivFunOnFinite.symm fun s => (d s).toNat) 1)

@[reassoc] theorem ι_value (M : GrMod (linesDeg r) C) {m} (h : wt (expo m) + a = b) : ι _ _ b (expo m) ≫ value M a b = M.act a b (monomial m 1) := by
  simp [value, ι_desc (has_poly.2 ⟨m, rfl, h⟩)]

variable (C) in
abbrev counit (a : Fin r → ℤ) : GrMod.eval (linesDeg r) C a ⋙ (poly a).functor C ⟶ 𝟭 _ where
  app M := homMk (M := M) (value M a) fun b c d m h w => by
    obtain ⟨n, rfl, e⟩ := has_poly.1 h
    rw [← map_add, ι_value M (by simp only [map_add, add_assoc, e, w]), ι_value_assoc M e,
      ← M.act_mul _ _ (isWeightedHomogeneous_monomial _ n 1 (weight_eq_weight_exponent n)) e, monomial_mul_monomial, mul_one]
  naturality M N f := GrMod.hom_ext fun b => hom_ext fun d h => by
    obtain ⟨n, rfl, e⟩ := has_poly.1 h
    simp [ι_value _ e, ι_value_assoc _ e, f.comm]

variable (C) in
abbrev unit (a : Fin r → ℤ) : 𝟭 C ⟶ (poly a).functor C ⋙ GrMod.eval (linesDeg r) C a where
  app W := (poly a).ι W a 0

@[reassoc (attr := simp)] theorem unit_counit (M : GrMod (linesDeg r) C) : ι _ _ a 0 ≫ value M a a = 𝟙 _ := by
  simpa [M.act_one] using ι_value M (m := 0) (a := a) (b := a) (by simp)

instance : IsIso ((poly a).ι W a 0) := by
  refine ⟨desc _ a fun _ => 𝟙 W, ι_desc (has_poly.2 ⟨0, by simp⟩) _, hom_ext fun d h => ?_⟩
  obtain rfl : d = 0 := by
    obtain ⟨n, rfl, e⟩ := has_poly.1 h
    ext ⟨i, k⟩
    have := congr_fun e i
    fin_cases k <;> simp [wt] at this ⊢ <;> omega
  simp [ι_desc_assoc h]

end Signs
end RamanujanBound.Lines.Box
