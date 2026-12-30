import Gln.GaussianModel.Ramanujan.GramIntersectionMatrix.Frames.GaussIwasawa
import Gln.GaussianModel.Ramanujan.GramIntersectionMatrix.Frames.ClosedImmersion
import Gln.GaussianModel.Ramanujan.Primitive.FramesIrreducible

noncomputable section
namespace RamanujanBound.Gram
open Matrix Tube Function Frame
variable {k S T L : Type} [Field k] [CommRing S] [CommRing T] [CommRing L] {m r r' : ℕ} {I : Finset (Fin (m + 1))} {u w w' : Frame S r r' I}

variable (I) in
def block (i : Fin (m + 1)) : ℕ := if i ∈ I then 0 else if i = 0 then 1 else 2

theorem triangular_iff {M : Matrix _ _ S} : M.BlockTriangular (block I) ↔ Keeps I M ∧ Keeps (insert 0 I) M := by
  simp only [BlockTriangular, Keeps, block]; grind

def mat (w : Frame S r r' I) (b : Bool) : GL (Fin (m + 1)) S := cond b w.A w.B
def rel (w w' : Frame S r r' I) (b : Bool) : GL (Fin (m + 1)) S := (mat w b)⁻¹ * mat w' b
def entry (w : Frame S r r' I) (c : Bool × Bool × Fin (m + 1) × Fin (m + 1)) : S := (cond c.1 (mat w c.2.1) (mat w c.2.1)⁻¹).1 c.2.2.1 c.2.2.2

theorem mat_map (f : S →+* T) (b) : mat (w.map f) b = .map f (mat w b) := by cases b <;> rfl
theorem rel_map (f : S →+* T) (b) : (rel (w.map f) (w'.map f) b).1 = (rel w w' b).1.map f := by
  rw [rel, mat_map, mat_map, ← map_inv, ← map_mul]; rfl
theorem rel_mul (b) : rel u w b * rel w w' b = rel u w' b := by simp [rel, mul_assoc]
@[simp] theorem entry_map (f : S →+* T) (c) : entry (w.map f) c = f (entry w c) := by obtain ⟨_ | _, _ | _, _⟩ := c <;> rfl
theorem entry_ext (h : ∀ c, entry w c = entry w' c) : w = w' := by
  ext i j
  exacts [h (true, true, i, j), h (true, false, i, j)]

theorem same_iff : w.Same w' ↔ ∀ b, (rel w w' b).1.BlockTriangular (block I) := by
  simp only [triangular_iff, Bool.forall_bool]
  exact ⟨fun h => ⟨⟨h.B, h.B'⟩, h.A, h.A'⟩, fun h => ⟨h.2.1, h.2.2, h.1.1, h.1.2⟩⟩
theorem same_refl (w : Frame S r r' I) : w.Same w := same_iff.2 fun b => by rw [rel, inv_mul_cancel]; exact blockTriangular_one
theorem same_symm (h : w.Same w') : w'.Same w := same_iff.2 fun b => by
  rw [show rel w' w b = (rel w w' b)⁻¹ by simp [rel]]
  exact triangular_iff.2 ((triangular_iff.1 (same_iff.1 h b)).imp .inv .inv)
theorem same_trans (h : u.Same w) (h' : w.Same w') : u.Same w' := same_iff.2 fun b => by
  rw [← rel_mul (w := w)]; exact (same_iff.1 h b).mul (same_iff.1 h' b)
theorem same_map (h : w.Same w') (f : S →+* T) : (w.map f).Same (w'.map f) := same_iff.2 fun b => by
  rw [rel_map]; exact (same_iff.1 h b).map f
theorem same_of_map {f : S →+* T} (inj : Injective f) (h : (w.map f).Same (w'.map f)) : w.Same w' :=
  same_iff.2 fun b _ _ l => inj (by simpa [rel_map] using same_iff.1 h b l)

theorem exists_entry {τ : Type} (f : τ → S →+* T) (inj : ∀ a b, (∀ t, f t a = f t b) → a = b) (w : τ → Frame T r r' I) (x : _ → S)
    (h : ∀ t c, f t (x c) = entry (w t) c) : ∃ u : Frame S r r' I, entry u = x := by
  let M (s b) : Matrix _ _ S := .of fun i j => x (s, b, i, j)
  have e t s b : (M s b).map (f t) = (cond s (mat (w t) b) (mat (w t) b)⁻¹).1 := by ext; exact h ..
  have one b : M true b * M false b = 1 := by
    ext i j
    exact inj _ _ fun t => congr($(show (M true b * M false b).map (f t) = .map 1 (f t) by simp [e, -coe_units_inv]) i j)
  have keeps {J b b' n} (K : ∀ t, Keeps J ((mat (w t) b)⁻¹.1 * (mat (w t) b').1.map (· ^ (n : ℕ)))) : Keeps J (M false b * (M true b').map (· ^ n)) :=
    fun i a j c => inj _ _ fun t => by simpa [mul_apply, M, h, entry] using K t i a j c
  let G b : GL _ S := ⟨_, _, one b, mul_eq_one_comm.1 (one b)⟩
  exact ⟨⟨G true, G false, keeps fun t => (w t).upper, keeps fun t => (w t).lower⟩, by ext ⟨_ | _, _ | _, _⟩ <;> rfl⟩

theorem exists_lift (f : S →+* T) (inj : Injective f) (w : Frame T r r' I) (h : ∀ c, ∃ a, f a = entry w c) : ∃ u : Frame S r r' I, u.map f = w := by
  choose x e using h
  obtain ⟨u, rfl⟩ := exists_entry (fun _ : Unit => f) (fun _ _ h => inj (h ())) (fun _ => w) x fun _ => e
  exact ⟨u, entry_ext fun c => by simp [e]⟩

theorem funs_eq_adjoin_entries : funs k r r' I = Algebra.adjoin k (.range fun c w => entry w c) := by
  rw [funs]; congr 1; ext f
  simp only [Set.mem_iUnion, Set.mem_insert_iff, Set.mem_singleton_iff, Set.mem_range, Prod.exists, Bool.exists_bool, entry, mat, cond, exists_or,
    eq_comm (a := f)]
  exact (by tauto : ∀ a b c d : Prop, a ∨ b ∨ c ∨ d ↔ (d ∨ b) ∨ c ∨ a) _ _ _ _

instance : Algebra.FiniteType k (funs k r r' I) := by rw [funs_eq_adjoin_entries]; exact .adjoin_of_finite (Set.finite_range _)
instance : IsReduced (funs k r r' I) := isReduced_of_injective (funs k r r' I).val Subtype.val_injective

def value (w : Frame k r r' I) : funs k r r' I →ₐ[k] k := (Pi.evalAlgHom k _ w).comp (funs k r r' I).val
@[simp] theorem value_apply (w : Frame k r r' I) (φ) : value w φ = φ.1 w := rfl

theorem exists_universal : ∃ u : Frame (funs k r r' I) r r' I, entry u = fun c => ⟨(entry · c), funs_eq_adjoin_entries.ge (Algebra.subset_adjoin ⟨c, rfl⟩)⟩ :=
  exists_entry (fun w => (value w).toRingHom) (fun _ _ h => Subtype.ext (funext h)) id _ fun _ _ => rfl

def universal : Frame (funs k r r' I) r r' I := exists_universal.choose
theorem entry_universal (c) : (entry (universal : Frame (funs k r r' I) r r' I) c).1 = (entry · c) := 
  congrArg Subtype.val (congrFun exists_universal.choose_spec c)

variable [Algebra k S] [Algebra k T]

abbrev frameOf (φ : funs k r r' I →ₐ[k] S) : Frame S r r' I := universal.map φ.toRingHom
variable (S) in
abbrev const (w : Frame k r r' I) : Frame S r r' I := w.map (algebraMap k S)

theorem const_map (w : Frame k r r' I) (f : S →ₐ[k] T) : (const S w).map f.toRingHom = const T w := entry_ext (by simp)
theorem frameOf_comp (φ : funs k r r' I →ₐ[k] S) (f : S →ₐ[k] T) : frameOf (f.comp φ) = (frameOf φ).map f.toRingHom := entry_ext (by simp)
@[simp] theorem frameOf_value (w : Frame k r r' I) : frameOf (value w) = w := entry_ext (by simp [entry_universal])

theorem adjoin_universal : Algebra.adjoin k (.range (entry (universal : Frame (funs k r r' I) r r' I))) = ⊤ := by
  apply Subalgebra.map_injective (f := (funs k r r' I).val) Subtype.val_injective
  simpa [Subalgebra.range_val, AlgHom.map_adjoin, ← Set.range_comp, comp_def, entry_universal] using (funs_eq_adjoin_entries (k := k) (r := r) (r' := r') (I := I)).symm

theorem frameOf_injective : Injective (frameOf : (funs k r r' I →ₐ[k] S) → _) := fun _ _ h =>
  AlgHom.ext_of_adjoin_eq_top adjoin_universal <| Set.forall_mem_range.2 fun c => by simpa using congrArg (entry · c) h

@[simp] theorem value_frameOf (v : funs k r r' I →ₐ[k] k) : value (frameOf v) = v := frameOf_injective (frameOf_value _)

theorem mem_of_entry {φ : funs k r r' I →ₐ[k] S} {C : Subalgebra k S} (h : ∀ c, entry (frameOf φ) c ∈ C) (a) : φ a ∈ C :=
  Algebra.adjoin_le (S := C.comap φ) (Set.range_subset_iff.2 fun c => by simpa using h c) ((adjoin_universal (k := k)).ge trivial)

theorem frameOf_surjective [IsAlgClosed k] [IsReduced S] : Surjective (frameOf : (funs k r r' I →ₐ[k] S) → _) := fun w => by
  have onto : Surjective (MvPolynomial.aeval (R := k) (entry (universal : Frame (funs k r r' I) r r' I))) := by
    rw [← AlgHom.range_eq_top, ← Algebra.adjoin_range_eq_range_aeval, adjoin_universal]
  refine ⟨.liftOfSurjective _ onto (MvPolynomial.aeval (entry w)) fun P (z : MvPolynomial.aeval _ P = 0) => ?_, entry_ext fun c => ?_⟩
  · refine eq_zero_of_points k (Set.finite_range (entry w)) fun C l _ v => ?_
    obtain ⟨u, rfl⟩ := exists_lift C.val.toRingHom Subtype.val_injective w fun c => ⟨⟨_, l ⟨c, rfl⟩⟩, rfl⟩
    have := congr(value (u.map v.toRingHom) $z)
    simp only [MvPolynomial.comp_aeval_apply, map_zero] at this
    trans v (MvPolynomial.aeval (entry u) P)
    · congr 1; ext; exact ((MvPolynomial.comp_aeval_apply _ C.val P).trans (by simp [funext (entry_map _)])).symm
    · simpa [MvPolynomial.comp_aeval_apply, entry_universal] using this
  · rw [entry_map, ← MvPolynomial.aeval_X (R := k) (entry universal)]
    exact (AlgHom.liftOfSurjective_apply ..).trans (MvPolynomial.aeval_X ..)

variable (k) in
def IsPower (r : ℕ) : Prop := ∀ (S : Type) [CommRing S] [Nontrivial S] [Algebra k S], ∃ σ : S →+* S, (· ^ r) = ⇑σ

theorem isPower_pow (p n : ℕ) [Fact p.Prime] [CharP k p] : IsPower k (p ^ n) := fun S _ _ _ =>
  have := charP_of_injective_algebraMap' k (A := S) p
  ⟨iterateFrobenius S p n, rfl⟩

theorem exists_change [Nontrivial S] (hr : IsPower k r) (hr' : IsPower k r') (w : Frame S r r' I) (P : Bool → GL (Fin (m + 1)) S)
    (h : ∀ b, (P b).1.BlockTriangular (block I)) : ∃ w', w.Same w' ∧ ∀ b, mat w' b = mat w b * P b := by
  have keeps {J n} {A B P Q : GL (Fin (m + 1)) S} (hn : IsPower k n) (p : Keeps J P.1) (q : Keeps J Q.1) (h : Keeps J (B⁻¹.1 * A.1.map (· ^ n))) :
      Keeps J ((B * Q)⁻¹.1 * (A * P).1.map (· ^ n)) := by
    obtain ⟨σ, e⟩ := hn S
    rw [e] at h ⊢
    simpa [mul_assoc, -coe_units_inv] using q.inv.mul (h.mul (p.map σ.map_zero))
  have t b := triangular_iff.1 (h b)
  refine ⟨⟨w.A * P true, w.B * P false, keeps hr (t _).2 (t _).2 w.upper, keeps hr' (t _).1 (t _).1 w.lower⟩, same_iff.2 ?_, by simp [mat]⟩
  simpa [rel, mat] using h

def Normal (u w : Frame S r r' I) : Prop := ∀ b, Lower (block I) (rel u w b).1

theorem Normal.refl (w : Frame S r r' I) : Normal w w := fun b _ _ _ => by rw [rel, inv_mul_cancel]; rfl
theorem Normal.unique (h : Normal u w) (h' : Normal u w') (s : w.Same w') : w = w' := by
  have e b : mat w b = mat w' b := inv_mul_eq_one.1 <| Units.ext <|
    (h b).unique (P := (rel w w' b).1) (by rw [← Units.val_mul, rel_mul]; exact h' b) (same_iff.1 s b)
  exact Frame.ext (e true) (e false)

variable {u : Frame k r r' I}
theorem Normal.map (h : Normal (const S u) w) (f : S →ₐ[k] T) : Normal (const T u) (w.map f.toRingHom) := fun b => by
  rw [← const_map u f, rel_map]; exact (h b).map _
theorem Normal.of_map {f : S →ₐ[k] T} (inj : Injective f) (h : Normal (const T u) (w.map f.toRingHom)) : Normal (const S u) w := fun b => by
  have := h b
  rw [← const_map u f, rel_map] at this; exact this.of_map inj

theorem exists_normal [Nontrivial S] (hr : IsPower k r) (hr' : IsPower k r') {u : Frame S r r' I} (h : ∀ b, IsUnit (big (block I) (rel u w b).1)) :
    ∃ w', w.Same w' ∧ Normal u w' := by
  choose P t l using fun b => exists_lower _ (h b)
  exact (exists_change hr hr' w P t).imp fun w' ⟨s, e⟩ => ⟨s, fun b => by rw [rel, e, ← mul_assoc]; exact l b⟩

def minors (u : Frame k r r' I) (b : Bool) : funs k r r' I := big (block I) (rel (const _ u) universal b).1

theorem map_minors (φ : funs k r r' I →ₐ[k] S) (b) : φ (minors u b) = big (block I) (rel (const S u) (frameOf φ) b).1 := by
  rw [← const_map u φ, rel_map]; exact map_big φ.toRingHom _

theorem minors_ne {w : Frame k r r' I} (h : u.Same w) (b) : value w (minors u b) ≠ 0 := by
  rw [map_minors, frameOf_value]; exact big_ne_zero (same_iff.1 h b)
end RamanujanBound.Gram
