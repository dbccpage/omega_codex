import Gln.GaussianModel.SteinbergForms.Lifting.Functionals.TowerStep

noncomputable section

namespace SteinbergForms.Lifting.Nets
open CategoryTheory Limits RamanujanBound Finset Degrees Function

variable {ι ι₁ ι₂ κ : Type} [Fintype ι] [DecidableEq ι] [Fintype ι₁] [DecidableEq ι₁] [Fintype ι₂] [DecidableEq ι₂] [Fintype κ] [DecidableEq κ] {n : ℕ}

def within (κ : Type) [Fintype κ] [DecidableEq κ] (V : ℕ) : Submodule ℝ (((κ → ℕ) → ℝ) →ₗ[ℝ] ℝ) where
  carrier := {ν | ∀ f, (∀ a ∈ window κ V, f a = 0) → ν f = 0}
  zero_mem' _ _ := rfl
  add_mem' p q f h := by simp [p f h, q f h]
  smul_mem' _ _ p f h := by simp [p f h]

theorem sum_within {V ν} (h : ν ∈ within κ V) (f) : ∑ a ∈ window κ V, ν (Pi.single a 1) * f a = ν f := by
  have := h (∑ a ∈ window κ V, f a • Pi.single a 1 - f) fun a m => by simp [Pi.single_apply, m]
  rw [ν.map_sub] at this
  simpa [sub_eq_zero, mul_comm] using this

section
variable (V : ι → ℕ) (ν : ι → ((κ → ℕ) → ℝ) →ₗ[ℝ] ℝ) (φ : (ι × κ → ℕ) → ℝ)

theorem piForm_apply : piForm V ν φ = ∑ a ∈ Fintype.piFinset fun i => window κ (V i), (∏ i, ν i (Pi.single (a i) 1)) * φ (uncurry a) := by simp [piForm]

theorem piForm_empty [IsEmpty ι] : piForm V ν φ = φ 0 := by simp [piForm_apply, Subsingleton.elim (uncurry _ : ι × κ → ℕ) 0]

theorem piForm_unique [Unique ι] (h : ν default ∈ within κ (V default)) : piForm V ν φ = ν default fun a => φ (inc default a) := by
  rw [piForm_apply, ← sum_within h]
  refine sum_equiv (.funUnique ..) (by simp [Unique.forall_iff]) fun a _ => ?_
  rw [Fintype.prod_unique]; congr 2; ext ⟨i, _⟩; simp [inc_apply, Unique.eq_default i]

theorem piForm_split {f : ι₁ → ι} {g : ι₂ → ι} (h : Bijective (Sum.elim f g)) :
    piForm V ν φ = piForm (V <| g ·) (ν <| g ·) fun b => piForm (V <| f ·) (ν <| f ·) fun a => φ (pi.push g b + pi.push f a) := by
  simp only [piForm_apply, mul_sum, ← sum_product_right']
  refine sum_equiv ((Equiv.arrowCongr (.ofBijective _ h) (.refl _)).symm.trans (.sumArrowEquivProdArrow ..)) (fun a => ?_) fun a _ => ?_
  · simp only [mem_product, Fintype.mem_piFinset]; exact h.2.forall.trans Sum.forall
  · have : uncurry a = ∑ i, inc i (a i) := by ext ⟨_, _⟩; simp [inc_apply]
    rw [this, ← h.prod_comp, ← h.sum_comp, Fintype.prod_sum_type, Fintype.sum_sum_type, add_comm, mul_assoc, mul_left_comm]; rfl

end

theorem piForm_two (V : Fin 2 → ℕ) {ν : Fin 2 → _} (h : ∀ i, ν i ∈ within κ (V i)) (φ) :
    piForm V ν φ = ν 0 fun a => ν 1 fun b => φ (inc 0 a + inc 1 b) := by
  rw [piForm_split (f := fun _ : Unit => 1) (g := fun _ : Unit => 0) _ _ _ (by decide)]
  simp only [fun i => (piForm_unique (ι := Unit) (fun _ => V i) (fun _ => ν i) · (h i)), pi.push_inc]

abbrev piSides (V : ι → ℕ) (ν : ι → Bool → ((κ → ℕ) → ℝ) →ₗ[ℝ] ℝ) : Sides ι (ι × κ) := fun p => piForm V fun i => ν i (p i)

theorem piSides_le (V : ι → ℕ) (ν : ι → Bool → ((κ → ℕ) → ℝ) →ₗ[ℝ] ℝ) :
    ∀ᶠ W : ℕ in .atTop, ∀ p f, |piSides V ν p f| ≤ W * ∑ b ∈ window _ W, |f b| := Filter.eventually_all.2 fun p => by
  filter_upwards [Filter.eventually_all.2 (Filter.eventually_ge_atTop <| V ·), tendsto_natCast_atTop_atTop.eventually_ge_atTop
    (∑ a ∈ Fintype.piFinset fun i => window κ (V i), |∏ i, ν i (p i) (Pi.single (a i) 1)|)] with W a b f
  grw [← b, piForm_apply, abs_sum_le_sum_abs, sum_mul]
  exact sum_le_sum fun c m => (abs_mul ..).trans_le <| mul_le_mul_of_nonneg_left (single_le_sum (fun b _ => abs_nonneg (f b))
    (mem_window.2 fun k => (mem_window.1 (Fintype.mem_piFinset.1 m k.1) k.2).trans (a _))) (abs_nonneg _)

def pi.peel {A : ι → Nets κ n} (S : ∀ i, (A i).Parts) (i : ι) : Splitting (fun _ : Unit => S i) (fun j => pi.parts (A := fun j : {j // j ≠ i} => A j) (S j.1))
    (fun i => pi.parts (S i)) (inc i) (pi.push Subtype.val) (fun _ => i) Subtype.val :=
  ⟨pi.factor A i, pi.hom A Subtype.val_injective, fun _ => pi.lift_comm (A := fun j : {j // j ≠ i} => A j) _ _ fun j _ => pi.single_comm j.2.symm ..,
    fun _ => pi.factor_keeps A _, fun _ => pi.hom_keeps A _ _⟩

theorem exists_factors (n : ℕ) (V U : ι → ℕ) (K : ι → ℝ) (ν : ι → Bool → _) (h : ∀ i p, ν i p ∈ within κ (V i)) : ∃ W, ∀ {A : ι → Nets κ n}
    (S : ∀ i, (A i).Parts), (∀ i (C : LenCat ℚ), ∃ ρ, IsSections (C := C) (S i) (ν i) (U i) (K i) ρ) → ∀ C : LenCat ℚ,
      letI T (i) := pi.parts (S i)
      ∃ (D : LenCat ℚ) (Φ : TorsCat T C ⥤ D), Φ.Additive ∧ IsTower (piSides V ν) W Φ ∧ Long T W (extend fun N => len (Φ.obj N)) := by
  induction e : Fintype.card ι generalizing ι with
  | zero =>
    have := Fintype.card_eq_zero_iff.1 e
    refine ⟨1, fun {A} S _ C => ⟨C, (Tors _).ι ⋙ Mod.eval _ C 0, inferInstance, ⟨⟨fun N => by simpa using (pi A).len_le_size (W := 1) (a := 0) N.obj (by simp),
      fun s => (s.shortError 0).trans_le (by simp [defect])⟩, fun _ => by simp [piForm_empty, defect]⟩, fun k N P _ e => ?_⟩⟩
    simp only [extend_eq (show Tors (fun i => pi.parts (S i)) _ from isEmptyElim)]
    simpa [defect, sub_eq_zero] using (sum_range_sub' (len <| N · |>.obj 0) k).symm.trans <| sum_congr rfl fun j l =>
      let ⟨_, _, s⟩ := e j (mem_range.1 l); sub_eq_of_eq_add (s.len_eq 0)
  | succ m ih =>
    obtain ⟨i⟩ := Fintype.card_pos_iff.1 (show 0 < Fintype.card ι by omega)
    obtain ⟨W', ih⟩ := ih (ι := {j // j ≠ i}) (V ·) (U ·) (K ·) (ν ·) (h ·) (by simp [e])
    obtain ⟨W, o, p, q⟩ := ((piSides_le (ι := {j // j ≠ i}) (V ·) (ν ·)).and ((Filter.eventually_ge_atTop (W' + U i)).and
      (tendsto_natCast_atTop_atTop.eventually_ge_atTop (K i)))).exists
    let g : {j // j ≠ i} → ι := Subtype.val
    obtain ⟨a, tower⟩ := Splitting.Step.exists_tower n W (inc (κ := κ) i) (pi.push g) (fun _ : Unit => i) g
    obtain ⟨b, long⟩ := Splitting.Step.exists_long n W (inc (κ := κ) i) (pi.push g) (fun _ : Unit => i) g
    refine ⟨a + b, fun {A} S s C => ?_⟩
    obtain ⟨D, Φ, _, t, c⟩ := (s i C).choose_spec.tower (le_of_add_le_right p) q
    obtain ⟨E, Ψ, _, u, l⟩ := ih (A := (A ·)) (S ·) (s ·) D
    replace u := u.mono (le_of_add_le_left p)
    refine ⟨E, (pi.peel S i).after Φ ⋙ Ψ, inferInstance, .mono ?_ (a.le_add_right b), .mono ?_ (b.le_add_left a)⟩
    · refine (congrArg (IsTower · a _) (funext fun p => LinearMap.ext fun φ => ?_)).mpr (tower ⟨pi.peel S i, Φ, t⟩ u o)
      refine (piForm_split (f := fun _ : Unit => i) (g := g) V _ φ ⟨Injective.sumElim (injective_of_subsingleton _) Subtype.val_injective fun _ j => j.2.symm,
        fun j => if z : j = i then ⟨.inl (), z.symm⟩ else ⟨.inr ⟨j, z⟩, rfl⟩⟩).trans (congrArg _ (funext fun b => ?_))
      rw [piForm_unique _ _ _ (h _ _)]; simp only [pi.push_inc]; rfl
    · refine (congrArg (Long _ b <| extend ·) (funext fun N => ?_)).mp (long ⟨pi.peel S i, Φ, t⟩ c u.valid.1 (l.mono (le_of_add_le_left p)))
      exact extend_eq (((pi.peel S i).after Φ).obj N).2

end SteinbergForms.Lifting.Nets
