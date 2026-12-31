import Gln.GaussianModel.SteinbergForms.Lifting.Amalgam.Main
import Gln.GaussianModel.SteinbergForms.Lifting.Amalgam.Subquotients
import Gln.GaussianModel.Ramanujan.Field.Spaces.Functor
import Mathlib.Algebra.DualNumber
import Mathlib.CategoryTheory.Preadditive.SingleObj

noncomputable section

namespace SteinbergForms.Lifting.Amalgam
open CategoryTheory Limits RamanujanBound GaussianFoundations Finset
open GaussianFoundations.Laurent (Op OpField)

variable {R R' ι κ : Type} [Ring R] [Ring R'] [Fintype ι] [Fintype κ] {D E : LenCat ℚ} {Y Y' : D} {N N' : Lin} [Ranked N] [Ranked N']

attribute [-simp] End.mul_def End.one_def
attribute [local instance] Abelian.hasFiniteBiproducts

structure IsUnits [DecidableEq ι] (u : ι → ι → R) : Prop where
  mul (i j k l) : u i j * u k l = if j = k then u i l else 0
  sum : ∑ i, u i i = 1

theorem IsUnits.map [DecidableEq ι] {u : ι → ι → R} (h : IsUnits u) (f : R →+* R') : IsUnits fun i j => f (u i j) :=
  ⟨by simp [← map_mul, h.mul, apply_ite f], by rw [← map_sum, h.sum, map_one]⟩

variable (R) in
structure Big : Prop where
  rat : Nonempty (ℚ →+* R)
  units (ι : Type) [Fintype ι] [DecidableEq ι] [Nonempty ι] {α : Type} [Finite α] (a : α → R) : ∃ u : ι → ι → R, IsUnits u ∧ ∀ x i j, Commute (a x) (u i j)

abbrev ratAlgebra (q : ℚ →+* R) : Algebra ℚ R := q.toAlgebra' fun c x => by
  refine ((Nat.cast_ne_zero (R := ℚ).2 c.den_nz).isUnit.map q).mul_left_cancel ?_
  rw [← mul_assoc, ← map_mul, map_natCast, (Nat.cast_commute ..).left_comm, ← map_natCast q c.den, ← map_mul, Rat.den_mul_eq_num, map_intCast, Int.cast_comm]

theorem Big.exists_rank (b : Big R) (f : ι → κ → R) : ∃ (c : ℝ) (x : R), ∀ {D : Type} [SmallCategory D] [Abelian D] [SemiLength D] {Y : D} (ρ : R →+* End Y),
    rank (biproduct.matrix (f := fun _ => Y) (g := fun _ => Y) fun i j => ρ (f i j)) = c * rank (ρ x) := by
  classical
  obtain ⟨u, h, c⟩ := b.units (Option (ι ⊕ κ)) fun p : ι × κ => f p.1 p.2
  have c' i j a b x : u a b * (f i j * x) = f i j * (u a b * x) := (c (i, j) a b).symm.left_comm x
  refine ⟨Fintype.card (Option (ι ⊕ κ)), ∑ i, ∑ j, f i j * u (some (.inr j)) (some (.inl i)), fun {D} _ _ _ Y ρ => ?_⟩
  obtain ⟨σ, e, m⟩ : ∃ σ : R →+ (Y ⟶ Y), (∀ x, ρ x = σ x) ∧ ∀ x y, σ x ≫ σ y = σ (y * x) := ⟨ρ.toAddMonoidHom, fun _ => rfl, fun x y => (ρ.map_mul y x).symm⟩
  let M : R →+ ((⨁ fun _ : ι => Y) ⟶ ⨁ fun _ : κ => Y) := .mk' (fun x => biproduct.matrix fun i j => σ (f i j * x)) fun _ _ => by ext; simp [mul_add]
  have one a : rank (M (u a a)) = rank (σ (∑ i, ∑ j, f i j * u (some (.inr j)) (some (.inl i)))) := by
    refine le_antisymm (le_of_eq_of_le (congrArg _ ?_) (rank_comp_comp_le (biproduct.desc fun i => σ (u (some (.inl i)) a)) _
      (biproduct.lift fun j => σ (u a (some (.inr j)))))) (le_of_eq_of_le (congrArg _ ?_) (rank_comp_comp_le
        (biproduct.lift fun i => σ (u a (some (.inl i)))) _ (biproduct.desc fun j => σ (u (some (.inr j)) a))))
    · ext; simp [M, -map_sum, m, mul_sum, sum_mul, c', mul_assoc, h.mul]
    · simp [M, biproduct.matrix_desc, biproduct.lift_desc, Preadditive.comp_sum, m, c', mul_assoc, h.mul]
  have sum (s : Finset _) : rank (M (∑ a ∈ s, u a a)) = ∑ a ∈ s, rank (M (u a a)) := by
    induction s using Finset.induction with
    | empty => simp
    | insert a s n k =>
      rw [sum_insert n, sum_insert n, ← k, map_add]
      apply rank_add_of_orthogonal (biproduct.map fun _ => σ (u a a)) (biproduct.map fun _ => σ (1 - u a a)) <;> ext <;>
        simp [M, -map_sum, -map_sub, m, mul_sum, sum_mul, sub_mul, c', mul_assoc, h.mul, n]
  simp only [one, h.sum, e] at sum ⊢
  simpa [h.sum, M, -map_sum] using sum univ

abbrev functor (f : R →+* End Y) : SingleObj R ⥤ D where
  obj _ := Y
  map := f
  map_id _ := f.map_one
  map_comp a b := f.map_mul b a

instance (f : R →+* End Y) : (functor f).Additive := ⟨f.map_add _ _⟩

open scoped RamanujanBound.Freyd in
theorem Big.exists_conj (b : Big R) (f : R →+* End Y) (g : R →+* End Y') (h : ∀ a, rank (f a) = rank (g a)) :
    ∃ (E : LenCat ℚ) (T : LenFunctor ℚ D E 1) (e : T.obj Y ≅ T.obj Y'), ∀ a, T.map (f a) ≫ e.hom = e.hom ≫ T.map (g a) := by
  let _ := ratAlgebra b.rat.some
  let _ : Linear ℚ (SingleObj R) := ⟨fun _ _ => (inferInstance : Module ℚ R), fun _ _ _ c (x y : R) => mul_smul_comm c y x,
    fun _ _ _ (x : R) c (y : R) => smul_mul_assoc c y x⟩
  obtain ⟨Q, _, ⟨e⟩⟩ := (Freyd.essentiallySmall_mat (P := SingleObj R)).equiv_smallCategory
  replace e := e.symm
  let := Preadditive.ofFullyFaithful e.fullyFaithfulFunctor
  have := e.fullyFaithfulFunctor.additive_ofFullyFaithful
  let (X Y : Q) : SMul ℚ (X ⟶ Y) := ⟨fun c f => e.functor.preimage (c • e.functor.map f)⟩
  have m {X Y : Q} (c : ℚ) (f : X ⟶ Y) : e.functor.map (c • f) = c • e.functor.map f := e.functor.map_preimage _
  let : Linear ℚ Q :=
    { homModule X Y := Function.Injective.module ℚ e.functor.mapAddHom e.functor.map_injective m
      smul_comp _ _ _ c f g := e.functor.map_injective (by simp [m])
      comp_smul _ _ _ f c g := e.functor.map_injective (by simp [m]) }
  have : HasFiniteProducts Q := ⟨fun _ => Adjunction.hasLimitsOfShape_of_equivalence e.functor⟩
  have : HasFiniteBiproducts Q := .of_hasFiniteProducts
  have _a {Y : D} (f : R →+* End Y) : (Freyd.matLift (functor f)).Additive := ⟨by intros; dsimp only; ext; simpa using! f.map_add _ _⟩
  obtain ⟨E, T, ⟨i⟩⟩ := exists_iso_of_sameRanks (F := e.functor ⋙ Freyd.matLift (functor f)) (G := e.functor ⋙ Freyd.matLift (functor g))
    fun _ _ a => let ⟨_, x, k⟩ := b.exists_rank (e.functor.map a); (k f).trans (h x ▸ (k g).symm)
  have v (Y : D) : ∃ i : (⨁ fun _ : Unit => Y) ≅ Y, ∀ x, biproduct.matrix (fun _ _ => x) ≫ i.hom = i.hom ≫ x :=
    ⟨⟨biproduct.π (fun _ => Y) (), biproduct.ι (fun _ => Y) (), by ext; simp, by simp⟩, fun _ => by ext; simp⟩
  have u {Y : D} (f : R →+* End Y) : Mat_.embedding _ ⋙ Freyd.matLift (functor f) ≅ functor f :=
    NatIso.ofComponents (fun _ => (v Y).choose) fun a => (v Y).choose_spec (f a)
  have j : functor f ⋙ T.toFunctor ≅ functor g ⋙ T.toFunctor := Functor.isoWhiskerRight (u f).symm _ ≪≫ (Mat_.embedding _).isoWhiskerLeft
    ((e.invFunIdAssoc (Freyd.matLift (functor f) ⋙ T.toFunctor)).symm ≪≫ e.inverse.isoWhiskerLeft i ≪≫ e.invFunIdAssoc (Freyd.matLift (functor g) ⋙ T.toFunctor)) ≪≫
      Functor.isoWhiskerRight (u g) _
  exact ⟨E, T, j.app (.star R), fun a => j.hom.naturality (X := .star R) (Y := .star R) a⟩

def mapEnd {C D : Type*} [Category C] [Category D] [Preadditive C] [Preadditive D] (F : C ⥤ D) [F.Additive] (Y : C) : End Y →+* End (F.obj Y) :=
  .mk' (F.mapEnd Y) fun _ _ => F.map_add

@[simp] theorem rank_mapEnd (T : LenFunctor ℚ D E 1) (x : End Y) : rank (mapEnd T.toFunctor Y x) = rank x := (rank_map T.toFunctor x).trans (one_mul _)

theorem norm_op_one : ‖(1 : Op N)‖ = 1 := (congrArg rk (Op.range_eq_top.2 Function.surjective_id)).trans (by simp)

theorem exists_lin_of_hom (φ : Op N →+* End Y) (h : ∀ x, rank (φ x) = ‖x‖) : ∃ (M : Lin) (_ : Ranked M) (ψ : End Y →+* Op M), ∀ x, ‖ψ x‖ = rank x := by
  have : len Y = 1 := by rw [← norm_op_one (N := N), ← h, map_one, End.one_def, rank_id]
  simpa only [this, div_one] using exists_lin (Y := Y) (by simp [this])

theorem Big.exists_amalgam (b : Big R) (f : R →+* Op N) (g : R →+* Op N') (h : ∀ a, ‖f a‖ = ‖g a‖) :
    ∃ (M : Lin) (_ : Ranked M) (u : Op N →+* Op M) (v : Op N' →+* Op M), (∀ x, ‖u x‖ = ‖x‖) ∧ (∀ x, ‖v x‖ = ‖x‖) ∧ ∀ a, u (f a) = v (g a) := by
  obtain ⟨D, Y, φ, p⟩ := exists_object (f.comp b.rat.some)
  obtain ⟨D', Y', φ', p'⟩ := exists_object (g.comp b.rat.some)
  obtain ⟨_, ⟨I⟩, ⟨J⟩⟩ := exists_common D D'
  obtain ⟨E, T, e, k⟩ := b.exists_conj ((mapEnd I.toFunctor Y).comp (φ.comp f)) ((mapEnd J.toFunctor Y').comp (φ'.comp g)) fun a => by
    simp only [RingHom.comp_apply, rank_mapEnd, p, p', h]
  let u := (mapEnd T.toFunctor _).comp ((mapEnd I.toFunctor Y).comp φ)
  have r x : rank (u x) = ‖x‖ := by simp only [u, RingHom.comp_apply, rank_mapEnd, p]
  obtain ⟨M, _, ψ, q⟩ := exists_lin_of_hom u r
  refine ⟨M, inferInstance, ψ.comp u, ψ.comp ((conjRingHom e).comp ((mapEnd T.toFunctor _).comp ((mapEnd J.toFunctor Y').comp φ'))),
    fun x => (q _).trans (r x), fun x => (q _).trans ?_, fun a => congrArg ψ (((e.eq_comp_inv).2 (k a)).trans (Category.assoc ..))⟩
  exact (rank_epi_comp ..).trans ((rank_comp_mono ..).trans ((rank_mapEnd ..).trans ((rank_mapEnd ..).trans (p' x))))

open TrivSqZeroExt in
theorem Big.dual (b : Big R) : Big (DualNumber R) where
  rat := ⟨(inlHom R R).comp b.rat.some⟩
  units ι _ _ _ _ _ a := (b.units ι (Sum.elim (a · |>.fst) (a · |>.snd))).elim fun _ ⟨h, c⟩ =>
    ⟨_, h.map (inlHom R R), fun x i j => TrivSqZeroExt.ext (c (.inl x) i j) (by simpa using (c (.inr x) i j).eq)⟩

theorem exists_dual {R : Type} [OpField R] : ∃ c d : DualNumber R → ℝ, ∀ {D : LenCat ℚ} {Y : D} (ρ : R →+* End Y) (ε : End Y), ε * ε = 0 →
    (∀ a, Commute ε (ρ a)) → ∃ f : DualNumber R →+* End Y, ∀ a, f a = ρ a.fst + ρ a.snd * ε ∧ rank (f a) = len Y * c a + rank ε * d a := by
  choose i e using OpField.regular (R := R)
  refine ⟨(‖·.fst‖), fun a => ‖(1 - a.fst * i a.fst) * a.snd * (1 - i a.fst * a.fst)‖, fun {D Y} ρ ε z c => ?_⟩
  have c' a x : ε * (ρ a * x) = ρ a * (ε * x) := (c a).left_comm x
  have z' x : ε * (ε * x) = 0 := by rw [← mul_assoc, z, zero_mul]
  have l (x y : End Y) : rank (x * y) ≤ rank x := rank_comp_le_right ..
  have r (x y : End Y) : rank (x * y) ≤ rank y := rank_comp_le_left ..
  have o {f g : End Y} (p q : End Y) : f * p = f → g * p = 0 → q * f = 0 → q * g = g → rank (f + g) = rank f + rank g := rank_add_of_orthogonal p q
  have m a b : ρ a * ε * ρ b = ρ (a * b) * ε := by simp [mul_assoc, (c _).eq]
  have m' a b : ρ a * (ρ b * ε) = ρ (a * b) * ε := by simp [mul_assoc]
  have u := rank_unique (r := fun a => rank (ρ a * ε)) (fun _ _ => m .. ▸ l ..) (fun _ _ => m' .. ▸ r ..) fun {e f} a b p q => by
    rw [map_add, add_mul]; apply o (ρ e) (ρ f) <;> simp only [m, m', a, b, q, map_zero, zero_mul]
  refine ⟨.mk' ⟨⟨fun a => ρ a.fst + ρ a.snd * ε, by simp⟩, fun a b => by simp [mul_add, add_mul, mul_assoc, c', z, (c _).eq]; abel⟩
    fun a b => by simp [add_mul]; abel, fun ⟨x, y⟩ => ⟨rfl, ?_⟩⟩
  change rank (ρ x + ρ y * ε) = len Y * ‖x‖ + rank ε * ‖(1 - x * i x) * y * (1 - i x * x)‖
  have w (a b : R) (f : End Y) : rank ((1 - ρ a * ε) * f * (1 - ρ b * ε)) = rank f := ((l ..).trans (r ..)).antisymm <|
    le_of_eq_of_le (congrArg _ (by simp [mul_add, add_mul, mul_sub, sub_mul, mul_assoc, c', z, z'])) ((l _ (1 + ρ b * ε)).trans (r (1 + ρ a * ε) _))
  simp only [map_one, one_mul] at u
  rw [← u, ← rank_action ρ, ← o (ρ (i x * x)) (ρ (1 - x * i x)), ← w (y * i x) (i x * y * (1 - i x * x))]
  · congr 1; simp [mul_add, add_mul, mul_sub, sub_mul, mul_assoc, c', z, (c _).eq]; abel
  all_goals
    have e' t : x * (i x * (x * t)) = x * t := by simp only [← mul_assoc, e]
    have e₁ := e' 1; rw [mul_one] at e₁
    simp only [m, m', ← map_mul]; simp only [mul_sub, sub_mul, mul_assoc, e', e₁, mul_one, one_mul, sub_self, map_zero, zero_mul, sub_zero]

theorem Big.exists_factor {R : Type} [OpField R] (b : Big R) (ρ : R →+* Op N) {r s : Op N} (c : ∀ a, Commute r (ρ a)) (d : ∀ a, Commute s (ρ a))
    (n : ‖r‖ = ‖s‖) : ∃ (M : Lin) (_ : Ranked M) (h : Op N →+* Op M), (∀ x, ‖h x‖ = ‖x‖) ∧
      ∃ u v, (∀ a, Commute u (h (ρ a))) ∧ (∀ a, Commute v (h (ρ a))) ∧ h r = u * h s * v := by
  obtain ⟨D, Y, φ, p⟩ := exists_object (ρ.comp b.rat.some)
  let δ : End Y →+* End (Y ⊞ Y) := mapEnd (sum (𝟭 D) (𝟭 D)) Y
  let ε (x : Y ⟶ Y) : Y ⊞ Y ⟶ Y ⊞ Y := biprod.fst ≫ x ≫ biprod.inr
  obtain ⟨_, _, H⟩ := exists_dual (R := R)
  have k {r} (c : ∀ a, Commute r (ρ a)) := H (δ.comp (φ.comp ρ)) (ε (φ r)) ((by simp [ε] : ∀ x, ε x ≫ ε x = 0) _) fun a =>
    (fun x y e => by ext <;> simp [ε, e] : ∀ x y, y ≫ x = x ≫ y → biprod.map y y ≫ ε x = ε x ≫ biprod.map y y) _ _ ((c a).map φ)
  obtain ⟨⟨f, hf⟩, g, hg⟩ := And.intro (k c) (k d)
  have q x : rank (ε (φ x)) = ‖x‖ := (rank_epi_comp ..).trans ((rank_comp_mono ..).trans (p x))
  obtain ⟨E, T, e, k⟩ := b.dual.exists_conj f g fun a => by rw [(hf a).2, (hg a).2, q, q, n]
  let t := (mapEnd T.toFunctor Y).comp φ
  have i x : rank (t x) = ‖x‖ := (rank_mapEnd ..).trans (p x)
  obtain ⟨M, _, ψ, w⟩ := exists_lin_of_hom t i
  have one a : T.map (δ (φ (ρ a))) ≫ e.hom = e.hom ≫ T.map (δ (φ (ρ a))) := by simpa [(hf _).1, (hg _).1] using k (.inl a)
  have two : T.map (ε (φ r)) ≫ e.hom = e.hom ≫ T.map (ε (φ s)) := by simpa [(hf _).1, (hg _).1] using k .eps
  have up {x y : T.obj Y ⟶ T.obj Y} (h : y ≫ x = x ≫ y) : Commute (ψ x) (ψ y) := Commute.map (M := End _) h ψ
  have comm {x : Y ⟶ Y} {θ} (h : T.map (biprod.map x x) ≫ θ = θ ≫ T.map (biprod.map x x)) {i : Y ⟶ Y ⊞ Y} {p : Y ⊞ Y ⟶ Y}
      (a : ∀ x, x ≫ i = i ≫ biprod.map x x) (b : ∀ x, p ≫ x = biprod.map x x ≫ p) : T.map x ≫ T.map i ≫ θ ≫ T.map p = (T.map i ≫ θ ≫ T.map p) ≫ T.map x := by
    rw [← T.map_comp_assoc, a, T.map_comp_assoc, reassoc_of% h, ← T.map_comp, ← b]; simp
  refine ⟨M, inferInstance, ψ.comp t, fun x => (w _).trans (i x), ψ (T.map biprod.inr ≫ e.inv ≫ T.map biprod.snd), ψ (T.map biprod.inl ≫ e.hom ≫ T.map biprod.fst),
    fun a => up (comm ?_ (by simp) (by simp)), fun a => up (comm (one a) (by simp) (by simp)), ?_⟩
  · rw [e.comp_inv_eq, Category.assoc, e.eq_inv_comp]; exact (one a).symm
  simp only [RingHom.comp_apply, ← map_mul]
  refine congrArg ψ ((fun x y h => ?_ : ∀ x y, T.map (ε x) = (e.hom ≫ T.map (ε y)) ≫ e.inv →
    T.map x = (T.map biprod.inl ≫ e.hom ≫ T.map biprod.fst) ≫ T.map y ≫ T.map biprod.inr ≫ e.inv ≫ T.map biprod.snd) _ _ (e.eq_comp_inv.2 two))
  rw [show x = biprod.inl ≫ ε x ≫ biprod.snd by simp [ε], T.map_comp, T.map_comp, h]; simp [ε]

end SteinbergForms.Lifting.Amalgam
