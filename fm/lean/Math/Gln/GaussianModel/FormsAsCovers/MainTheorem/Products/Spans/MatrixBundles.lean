import Gln.GaussianModel.FormsAsCovers.MainTheorem.Products.Spans.FreeRingActions
import Gln.GaussianModel.FormsAsCovers.MainTheorem.Products.Spans.MatrixExtensionChain
import Gln.GaussianModel.FormsAsCovers.MainTheorem.Products.Spans.SymmetricPowers

set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace FormsAsCovers.Summit.Products.Spans
open CategoryTheory Limits FormsAsCovers.Hall.Angles.Regular FormsAsCovers.Hall.Angles MvPolynomial Fintype ZeroObject
variable {r q t : ℕ} {a b : ℚ} {α β γ α' β' : Type} [Fintype α] [Fintype β] [Fintype γ] [Fintype α'] [Fintype β']

def level (q : ℕ) : MvPolynomial (Var r) ℤ →ₐ[ℤ] Pol r := aeval fun v => if ⌊v.1.1 * q⌋₊ = v.1.1 * q then X v.2 ^ ⌊v.1.1 * q⌋₊ else 0

theorem level_X {v : Var r} (e : t = v.1.1 * q) : level q (X v) = X v.2 ^ t := by simp [level, ← e]

theorem level_forms (f : Free r a) (e : t = a * q) : (level q f.1).IsHomogeneous t := by
  obtain ⟨f, h⟩ := f
  induction h using IsWeightedHomogeneous.induction_on with
  | zero => simpa using isHomogeneous_zero ..
  | add _ _ _ _ a b => simpa using a.add b
  | monomial d c eq =>
    obtain z | ⟨n, k, h⟩ : level q (monomial d c) = 0 ∨ ∃ n : ℕ, n = d.weight (·.1.1) * q ∧ (level q (monomial d c)).IsHomogeneous n := by
      clear eq
      induction d using Finsupp.induction with
      | zero => exact .inr ⟨0, by simp, by rw [monomial_zero', algHom_C]; exact isHomogeneous_C ..⟩
      | single_add v m d _ _ ih =>
        rw [monomial_single_add, map_mul, map_pow]
        obtain z | ⟨n, k, h⟩ := ih; simp [z]
        by_cases g : ⌊v.1.1 * q⌋₊ = v.1.1 * q; swap; simp [level, *]
        exact .inr ⟨_, by push_cast; simp [Finsupp.weight_single, g, k]; ring, level_X g ▸ ((isHomogeneous_X_pow ..).pow m).mul h⟩
    exacts [z ▸ isHomogeneous_zero .., Nat.cast_injective (k.trans (eq ▸ e.symm)) ▸ h]

variable (r) in
abbrev copies (α : Type) [Fintype α] (a : ℚ) : Mat_ (TwistingLineBundle r) := ⟨α, fun _ => ⟨a⟩⟩

def entries (y : copies r α a ⟶ copies r β b) : Matrix β α (MvPolynomial (Var r) ℤ) := .of fun j i => (y i j).1

theorem entries_inj {x y : copies r α a ⟶ copies r β b} (h : entries x = entries y) : x = y := funext₂ fun i j => Subtype.ext congr($h j i)
@[simp] theorem entries_comp (x : copies r α a ⟶ copies r β b) {c} (y : _ ⟶ copies r γ c) : entries (x ≫ y) = entries y * entries x :=
  Matrix.ext fun _ _ => (Submodule.coe_sum ..).trans (Finset.sum_congr rfl fun _ _ => mul_comm ..)
@[simp] theorem entries_add (x y : copies r α a ⟶ copies r β b) : entries (x + y) = entries x + entries y := rfl
@[simp] theorem entries_zero : entries (0 : copies r α a ⟶ copies r β b) = 0 := rfl
@[simp] theorem entries_id [DecidableEq α] : entries (𝟙 (copies r α a)) = 1 := Matrix.ext fun j i => by
  obtain rfl | ne := eq_or_ne j i
  · rw [entries, Matrix.of_apply, Mat_.id_apply_self, Matrix.one_apply_eq]; rfl
  · rw [entries, Matrix.of_apply, Mat_.id_apply_of_ne _ _ _ ne.symm, Matrix.one_apply_ne ne]; rfl

def const (m : Matrix β α ℤ) : copies r α a ⟶ copies r β a := fun i j => ⟨C (m j i), (sub_self a).symm ▸ isWeightedHomogeneous_C ..⟩
theorem entries_const (m : Matrix β α ℤ) : entries (const (r := r) (a := a) m) = m.map C := rfl

open Matrix in
theorem exists_sum (a) [DecidableEq α] [DecidableEq β] :
    ∃ e : copies r α a ⊞ copies r β a ≅ copies r (α ⊕ β) a, entries (biprod.inl ≫ e.hom) = fromRows 1 0 ∧ entries (biprod.inr ≫ e.hom) = fromRows 0 1 ∧
      entries (e.inv ≫ biprod.fst) = fromCols 1 0 ∧ entries (e.inv ≫ biprod.snd) = fromCols 0 1 := by
  refine ⟨⟨biprod.desc (const (fromRows 1 0)) (const (fromRows 0 1)), biprod.lift (const (fromCols 1 0)) (const (fromCols 0 1)), ?_, entries_inj ?_⟩, ?_⟩
  · refine biprod.hom_ext _ _ ?_ ?_ <;> refine biprod.hom_ext' _ _ ?_ ?_ <;> simp <;> refine entries_inj ?_ <;>
      simp [entries_const, fromRows_map, fromCols_map, fromCols_mul_fromRows]
  · simp [entries_const, fromRows_map, fromCols_map, -fromRows_mul, -mul_fromCols, fromRows_mul_fromCols, fromBlocks_add]
  · simp [entries_const, fromRows_map, fromCols_map]

theorem exists_copies {A : Mat_ (TwistingLineBundle r)} (e : A ≅ copies r α a) : ∀ n, ∃ (β : Type) (_ : Fintype β), card β = card α * n ∧ Nonempty (pow A n ≅ copies r β a)
  | 0 => ⟨Empty, inferInstance, rfl, ⟨(isZero_zero _).iso ((IsZero.iff_id_eq_zero _).2 (Mat_.hom_ext _ _ fun i => Empty.elim i))⟩⟩
  | n + 1 => open Classical in let ⟨β, _, c, ⟨f⟩⟩ := exists_copies e n; ⟨β ⊕ α, inferInstance, by simp [c, mul_add], ⟨biprod.mapIso f e ≪≫ (exists_sum a).choose⟩⟩

theorem nonempty_iso {m n : ℕ} (h : card α = m * n) : Nonempty (pow (pow ((freeRingMonomialData r).O a) m) n ≅ copies r α a) := by
  classical
  obtain ⟨_, _, c, ⟨e⟩⟩ := exists_copies (A := (freeRingMonomialData r).O a) (α := Unit) (a := a) (.refl _) m
  obtain ⟨β, _, c', ⟨e⟩⟩ := exists_copies e n
  have f : β ≃ α := equivOfCardEq (by simp [*])
  refine ⟨e ≪≫ ⟨const (.submatrix 1 id f), const (.submatrix 1 f id), entries_inj ?_, entries_inj ?_⟩⟩ <;> rw [entries_comp, entries_const, entries_const, ← Matrix.map_mul]
  · rw [← Matrix.submatrix_mul _ _ _ id _ Function.bijective_id]; simp
  · simp

theorem block_eq {C : Type*} [Category C] [Preadditive C] [HasBinaryBiproducts C] {A A' B B' P P' Q Q' U V : C} (x : A ⟶ B) (y : A ⟶ B') (x' : A' ⟶ B')
    (e : A ≅ P) (e' : A' ≅ P') (f : B ≅ Q) (f' : B' ≅ Q') (u : _ ≅ U) (v : _ ≅ V) :
    (biprod.mapIso e e' ≪≫ u).inv ≫ block x y x' ≫ (biprod.mapIso f f' ≪≫ v).hom = (u.inv ≫ biprod.fst) ≫ (e.inv ≫ x ≫ f.hom) ≫ (biprod.inl ≫ v.hom) +
      (u.inv ≫ biprod.fst) ≫ (e.inv ≫ y ≫ f'.hom) ≫ (biprod.inr ≫ v.hom) + (u.inv ≫ biprod.snd) ≫ (e'.inv ≫ x' ≫ f'.hom) ≫ (biprod.inr ≫ v.hom) := by
  rw [← cancel_epi u.hom]; refine biprod.hom_ext' _ _ ?_ ?_ <;> simp [biprod.lift_eq]

structure Either (d : Ordinary.Datum) (k t : ℕ) (x : Matrix β α (Pol r)) : Prop where
  ker : d.b ≤ d.a → IsDeep k t x
  coker : d.a < d.b → IsDeep k t x.transpose

variable (r) in
def IsSeed (L : ℕ) (d : Ordinary.Datum) (n : ℕ) : MorphismProperty (Mat_ (TwistingLineBundle r)) := fun A B x =>
  ∃ (α β : Type) (_ : Fintype α) (_ : Fintype β) (e : A ≅ copies r α 0) (f : B ≅ copies r β d.η), card α = n * d.a ∧ card β = n * d.b ∧
    ∀ q t : ℕ, t = d.η * q → Either d ⌊r * L / d.η⌋₊ t ((entries (e.inv ≫ x ≫ f.hom)).map (level q))

theorem isClosed_seed (L d) : Spans.IsClosed (IsSeed r L d) := by
    classical
    have zero (a) : 0 ≅ copies r Empty a := (isZero_zero _).iso ((IsZero.iff_id_eq_zero _).2 (Mat_.hom_ext _ _ fun i => Empty.elim i))
    refine ⟨⟨_, _, _, _, zero _, zero _, by simp, by simp, fun _ _ _ => ⟨fun _ => .empty, fun _ => .empty⟩⟩, ?_,
      fun u v ⟨_, _, _, _, e, f, h⟩ => ⟨_, _, _, _, u.symm ≪≫ e, v.symm ≪≫ f, by simpa using h⟩⟩
    rintro _ _ _ _ x x' m n y ⟨α, β, _, _, e, f, a, b, h⟩ ⟨α', β', _, _, e', f', a', b', h'⟩
    obtain ⟨u, -, -, u₁, u₂⟩ := exists_sum (r := r) (α := α) (β := α') 0
    obtain ⟨v, v₁, v₂, -⟩ := exists_sum (r := r) (α := β) (β := β') d.η
    refine ⟨_, _, _, _, biprod.mapIso e e' ≪≫ u, biprod.mapIso f f' ≪≫ v, by rw [card_sum, a, a', add_mul], by rw [card_sum, b, b', add_mul], fun q t eq => ?_⟩
    have : entries ((biprod.mapIso e e' ≪≫ u).inv ≫ block x y x' ≫ (biprod.mapIso f f' ≪≫ v).hom) =
        .fromBlocks (entries (e.inv ≫ x ≫ f.hom)) 0 (entries (e.inv ≫ y ≫ f'.hom)) (entries (e'.inv ≫ x' ≫ f'.hom)) := by
      rw [block_eq]; simp only [entries_add, entries_comp, u₁, u₂, v₁, v₂]
      ext (i | i) (j | j) : 1 <;> simp
    have hy : Forms t ((entries (e.inv ≫ y ≫ f'.hom)).map (level q)) := fun _ _ => level_forms _ (by rw [sub_zero]; exact eq)
    rw [this, Matrix.fromBlocks_map, Matrix.map_zero _ (map_zero _)]
    exact ⟨fun l => ((h q t eq).1 l).lower ((h' q t eq).1 l) hy, fun l => Matrix.fromBlocks_transpose .. ▸ ((h q t eq).2 l).upper ((h' q t eq).2 l) hy.transpose⟩

theorem exists_seed {L : ℕ} {d : Ordinary.Datum} (fits : 1 ≤ L * |d.q|) :
    ∃ n > 0, ∃ x : pow (pow ((freeRingMonomialData r).O 0) n) d.a ⟶ pow (pow ((freeRingMonomialData r).O d.η) n) d.b, IsSeed r L d n x := by
    obtain ⟨η0, -⟩ := d.pos
    have eq : (d.a : ℚ) = (1 - d.η * d.q) * d.b := mod_cast d.eq
    have big := (div_lt_iff₀ η0).1 (Nat.lt_floor_add_one (r * L / d.η))
    generalize hk : ⌊r * L / d.η⌋₊ = k at *
    replace big : r * d.b ≤ (k + 1) * |(d.b - d.a : ℚ)| := by
      rw [show (d.b - d.a : ℚ) = d.η * d.q * d.b by linarith, abs_mul, abs_mul, abs_of_pos η0, Nat.abs_cast, ← mul_assoc, ← mul_assoc]
      grw [← big.le, mul_assoc (r : ℚ), ← fits, mul_one]
    obtain ⟨n, n0, α, β, _, _, x, a, b, h, deep⟩ : ∃ n > 0, ∃ (α β : Type) (_ : Fintype α) (_ : Fintype β) (x : Matrix β α (Pol r)),
        card α = n * d.a ∧ card β = n * d.b ∧ Forms 1 x ∧ ∀ t, Either d k t (x.map (expand t)) := by
      obtain l | l := le_or_gt d.b d.a
      · rw [abs_of_nonpos (sub_nonpos.2 (Nat.cast_le.2 l))] at big
        obtain ⟨n, n0, _, _, _, _, x, a, b, h, deep⟩ := exists_deep (r := r) (a := d.a) (b := d.b) (k := k) (by qify; linarith)
        exact ⟨n, n0, _, _, _, _, x, a, b, h, fun t => ⟨fun _ => deep t, fun _ => by omega⟩⟩
      rw [abs_of_pos (sub_pos.2 (Nat.cast_lt.2 l))] at big
      obtain ⟨n, n0, _, _, _, _, x, a, b, h, deep⟩ := exists_deep (r := r) (a := d.b) (b := d.a) (k := k) (by have := Nat.mul_le_mul_left r l.le; qify at this ⊢; linarith)
      exact ⟨n, n0, _, _, _, _, x.transpose, b, a, h.transpose, fun t => ⟨fun _ => by omega, fun _ => deep t⟩⟩
    obtain ⟨⟨e⟩, ⟨f⟩⟩ := And.intro (nonempty_iso (r := r) (a := 0) a) (nonempty_iso (r := r) (a := d.η) b)
    let y : copies r α 0 ⟶ copies r β d.η := fun i j => ⟨rename (fun i => (⟨_, η0⟩, i)) (x j i), by
      refine (show homogeneousSubmodule (Fin (r + 1)) ℤ 1 ≤ (Free r (d.η - 0)).comap (rename fun i => (⟨_, η0⟩, i)).toLinearMap from ?_) (h j i)
      rw [homogeneousSubmodule_one_eq_span_X, Submodule.span_le, Set.range_subset_iff]
      exact fun i => by simpa using isWeightedHomogeneous_X ℤ (fun v : Var r => v.1.1) (⟨_, η0⟩, i)⟩
    refine ⟨n, n0, e.hom ≫ y ≫ f.inv, _, _, _, _, e, f, a, b, fun q t eq => ?_⟩
    have : (level q).comp (rename fun i => (⟨_, η0⟩, i)) = expand (σ := Fin (r + 1)) t := algHom_ext fun i => by simpa using level_X (v := (⟨_, η0⟩, i)) eq
    rw [Category.assoc, Category.assoc, Iso.inv_hom_id, Category.comp_id, Iso.inv_hom_id_assoc,
      show (entries y).map (level q) = x.map (expand t) from Matrix.ext fun j i => congr($this (x j i))]
    exact hk ▸ deep t

variable (r) in
def seeds (L : ℕ) : Seeds (freeRingMonomialData r) := ⟨fun d => d.η ≤ 1 ∧ 1 ≤ L * |d.q| ∧ |d.q| ≤ L, IsSeed r L, isClosed_seed L, fun _ h => exists_seed h.2.1⟩

end FormsAsCovers.Summit.Products.Spans
