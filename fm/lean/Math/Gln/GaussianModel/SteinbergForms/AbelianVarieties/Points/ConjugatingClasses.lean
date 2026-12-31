import Gln.GaussianModel.SteinbergForms.AbelianVarieties.Points.SpecialFibres
import Gln.GaussianModel.SteinbergForms.AbelianVarieties.SpecialFibre.EndomorphismsIsogenies

noncomputable section
namespace SteinbergForms.Abelian
open NumberField Function Module Matrix ComplexConjugate Scheme Scheme.Hom
open scoped ComplexOrder
set_option linter.unusedSectionVars false

theorem Torus.Rational.exists_end {V ι : Type} [AddCommGroup V] [Module ℚ V] [Fintype ι] {A B : Torus V ι} {H G} (r : A.Rational H) (p : H.PosDef)
    (g : B.Rational G) (e : End ℚ V) : (∀ a a', (∀ b, A.form H a b = A.form H a' b) → a = a') ∧ ∃ S : End ℚ V, ∀ a b, A.form H (S a) b = B.form G a (e b) := by
  have inj (a a') (h : ∀ b, A.form H a b = A.form H a' b) : a = a' := A.emb_injective <| sub_eq_zero.1 <| by_contra fun z => (re_herm_pos p z).ne' <| by
    simpa [-herm_sub_left, -herm_sub_right] using A.denseRange_emb.induction_on (p := fun w => (herm H (A.emb a - A.emb a') w).im = 0)
      (Complex.I • (A.emb a - A.emb a')) (isClosed_eq (by unfold herm; fun_prop) continuous_const) fun b => by simpa [sub_eq_zero, form] using h b
  have bil {A : Torus V ι} {H} (r : A.Rational H) : ∃ B : LinearMap.BilinForm ℚ V, ∀ a b, A.form H a b = B a b := by
    choose q h using r.2
    exact ⟨.mk₂ ℚ q (fun _ _ _ => Rat.cast_injective (α := ℝ) (by simp [← h])) (fun _ _ _ => Rat.cast_injective (α := ℝ) (by simp [← h]))
      (fun _ _ _ => Rat.cast_injective (α := ℝ) (by simp [← h])) fun _ _ _ => Rat.cast_injective (α := ℝ) (by simp [← h]), h⟩
  obtain ⟨B, b⟩ := bil r; obtain ⟨C, c⟩ := bil g
  have := A.finite
  have n : B.Nondegenerate := .ofSeparatingLeft fun a h => inj a 0 (by simp [b, h])
  exact ⟨inj, (B.toDual n).symm ∘ₗ C.compl₂ e, by simp [b, c]⟩

variable [Datum] {s s' : Set Col} {H H' : Matrix Ix Ix ℂ} {r : Col → ℝ}

def diagOf (z : Col → ℂ) : Mats := fun w => .diagonal fun j => z (w, j)

theorem mats_ofM_eq (s) (x : M) : mats (ofM x : D) = diagOf fun c => flip s c (toC (type s c x)) := funext fun w => by simp [mats_ofM, diagOf, toComplex_type]

def part (s : Set Col) (H : Matrix Ix Ix ℂ) (c : Col) (a b : Mats) : ℂ := ∑ i, ∑ j, conj (coords s b (c, i)) * (H (c, i) (c, j) * coords s a (c, j))

theorem Columns.herm_eq (h : Columns H) (a b) : herm H (coords s a) (coords s b) = ∑ c, part s H c a b := by
  rw [herm, dotProduct, Fintype.sum_prod_type]
  refine Fintype.sum_congr _ _ fun c => Fintype.sum_congr _ _ fun i => ?_
  rw [mulVec, dotProduct, Fintype.sum_prod_type, Fintype.sum_eq_single c fun d z => by simp [fun j => h (c, i) (d, j) z.symm], Finset.mul_sum]; rfl

theorem part_left (c a b z) : part s H c (a * diagOf z) b = flip s c (z c) * part s H c a b := by
  simp only [part, Finset.mul_sum]; congr! 2; simp [coords_apply, diagOf]; ring

theorem part_right (c a b z) : part s H c a (b * diagOf z) = conj (flip s c (z c)) * part s H c a b := by
  simp only [part, Finset.mul_sum]; congr! 2; simp [coords_apply, diagOf]; ring

theorem Columns.form_mul (h : Columns H) (a b : D) (x : M) : (point s).form H a (b * ofM x) = (point s).form H (a * ofM (IsCMField.complexConj M x)) b := by
  simp only [Torus.form, emb_point, h.herm_eq, map_mul, mats_ofM_eq s, part_left, part_right, flip_flip, toComplex_complexConj]

variable (s s') in
def transfer (r : Col → ℝ) (H : Matrix Ix Ix ℂ) : Matrix Ix Ix ℂ :=
  .of fun k l => (r k.1 * ‖(period s' k.1).1‖ ^ 2 / ‖(period s k.1).1‖ ^ 2 : ℝ) * flip s k.1 (flip s' k.1 (H k l))

protected theorem Columns.transfer (h : Columns H) : Columns (transfer s s' r H) := fun k l z => by simp [transfer, h k l z]

theorem Columns.isHermitian (h : Columns H) (k : H.IsHermitian) : (transfer s s' r H).IsHermitian := .ext fun i j => by
  obtain e | z := eq_or_ne i.1 j.1
  · simp only [transfer, of_apply, e, ← k.apply i j]; simp [flip_conj]
  · simp [h.transfer _ _ z, h.transfer _ _ z.symm]

theorem part_transfer (c a b) : part s (transfer s s' r H) c a b = r c * flip s c (flip s' c (part s' H c a b)) := by
  simp only [part, map_sum, Finset.mul_sum]; congr! 2 with i _ j
  have : conj (period s c).1 ≠ 0 := by simp
  by_cases m : c ∈ s <;> by_cases m' : c ∈ s' <;> simp [coords_apply, transfer, m, m', flip_of_mem, ← Complex.mul_conj'] <;> field_simp

theorem Columns.quad_transfer (h : Columns H) {z : Col → ℂ} (e : ∀ c, ‖z c‖ ^ 2 = r c) (a) : quad s (transfer s s' r H) a = quad s' H (a * diagOf z) := by
  simp only [quad, h.transfer.herm_eq, h.herm_eq, part_left, part_right, part_transfer, ← mul_assoc, Complex.mul_conj', Complex.conj_mul', norm_flip,
    ← Complex.ofReal_pow, e, Complex.re_sum, Complex.re_ofReal_mul, re_flip]

theorem isUnit_diagOf {z : Col → ℂ} (h : ∀ c, z c ≠ 0) : IsUnit (diagOf z) := by simp [diagOf, Pi.isUnit_iff, h]

theorem Columns.posDef (h : Columns H) (p : H.PosDef) (z : ∀ c, 0 < r c) : (transfer s s' r H).PosDef :=
  .of_dotProduct_mulVec_pos (h.isHermitian p.1) <| (coords s).surjective.forall.2 fun a n => Complex.pos_iff.2 ⟨(re_herm_pos p <| by
    simpa [(isUnit_diagOf (z := fun c => √(r c)) fun c => by simp [Real.sqrt_ne_zero'.2 (z c)]).mul_left_eq_zero] using n).trans_eq
      (h.quad_transfer (s' := s') (z := fun c => √(r c)) (fun c => by simp [(z c).le]) a).symm, (im_herm_self (h.isHermitian p.1) _).symm⟩

variable (s s') in
open Classical in
def signed (η : M) (c : Col) : ℝ := if (c ∈ s ↔ c ∈ s') then (toC (type s' c η)).re else -(toC (type s' c η)).re

theorem Columns.form_transfer (h : Columns H) {η : M} (e : IsCMField.complexConj M η = η) (a b) :
    (point s).form (transfer s s' (signed s s' η) H) a b = (point s').form H (a * ofM η) b := by
  simp only [Torus.form, emb_point, h.transfer.herm_eq, h.herm_eq, map_mul, mats_ofM_eq s', part_left, part_transfer, flip_flip, Complex.im_sum]
  congr! 1 with c
  have := Complex.conj_eq_iff_im.1 ((toComplex_complexConj (type s' c) η).symm.trans (by rw [e]))
  by_cases m : c ∈ s <;> by_cases m' : c ∈ s' <;> simp [signed, m, m', flip_of_mem, this]

def commutingEndomorphisms : Subalgebra ℚ (End ℚ D) := .centralizer ℚ (Set.range (action ∅).act)

theorem mem_linears {e} : e ∈ commutingEndomorphisms ↔ ∀ x a, e (a * ofM x) = e a * ofM x := by
  rw [commutingEndomorphisms, Subalgebra.mem_centralizer_iff, Set.forall_mem_range]; simp [LinearMap.ext_iff, eq_comm]

theorem mulLeft_mem (d : D) : .mulLeft ℚ d ∈ commutingEndomorphisms := mem_linears.2 (by simp [mul_assoc])
theorem act_mem (x) : (action s).act x ∈ commutingEndomorphisms := mem_linears.2 (by simp [mul_assoc, ← map_mul, mul_comm x])

variable (s) in
theorem exists_linear {e} (m : e ∈ commutingEndomorphisms) : ∃ u : (point s).Hom (point s), u.map = e :=
  (action s).exists_hom (action s) (action_pure s) subset_rfl e (mem_linears.1 m)

theorem Columns.exists_linear (h : Columns H) (r : (point s).Rational H) (p : H.PosDef) (h' : Columns H') (r' : (point s).Rational H') :
    ∃ e ∈ commutingEndomorphisms, ∀ a b, (point s).form H ((1 + e) a) ((1 + e) b) - (point s).form H a b - (point s).form H (e a) (e b) = (point s).form H' a b := by
  obtain ⟨i, e, k⟩ := r.exists_end p r' ((2 : ℚ)⁻¹ • 1)
  refine ⟨e, mem_linears.2 fun x a => i _ _ fun b => ?_, fun a b => ?_⟩
  · obtain ⟨x, rfl⟩ := (IsCMField.complexConj M).surjective x
    simp [← h.form_mul, ← h'.form_mul, k]
  · simp [Torus.form_comm p.1 a (e b), k, Torus.form_comm r'.1 b a]; ring

variable {Λ Λ' Λ'' : Submodule ℤ D} [Λ.IsLattice ℚ] [Λ'.IsLattice ℚ] [Λ''.IsLattice ℚ] {p : ℕ} [Fact p.Prime] {e e' e'' : End ℚ D}

theorem Intertwines.comp {f : tame Λ p →+ tame Λ' p} {g : tame Λ' p →+ tame Λ'' p} : Intertwines f e e' → Intertwines g e' e'' → Intertwines (g.comp f) e e'' :=
  fun ⟨k, z, h⟩ ⟨l, w, t⟩ => ⟨k * l, mul_pos z w, fun a c u => by
    obtain ⟨b, v⟩ := toTame_surjective (f (toTame Λ p a))
    rw [mul_nsmul, g.comp_apply, ← map_nsmul g k, h a b v.symm, map_nsmul, smul_comm, t b c (v ▸ u), mul_nsmul']⟩

variable {P : QPlace} {X : Model (point s) Λ P} {Y : Model (point s') Λ' P} {φ : X.fibre.Hom Y.fibre}

theorem Scheme.Hom.Is.intertwines {u : End ℚ D} (h : φ.Is u) (c : ∀ a, u (e a) = e' (u a)) : Intertwines φ.addr e e' := by
  obtain ⟨k, z, l⟩ := Tame.exists_nsmul_map Λ' Λ' e'
  obtain ⟨g, t⟩ := Tame.exists_lift (Λ := Λ') ((toTame Λ' P.p).comp (k • e').toAddMonoidHom) fun a m => toTame_of_mem (l a m)
  exact ⟨k, z, fun a b v => by simpa [-nsmul_eq_mul, h.eq, t, c] using congrArg g v⟩

def Pull (φ : X.fibre.Hom Y.fibre) (H' H : Matrix Ix Ix ℂ) : Prop := ∀ d : X.fibre.State, (d.push φ).cls H' = d.cls H

theorem Pull.cls (h : Pull φ H' H) (r' : (point s').Rational H') (r : (point s).Rational H) {u : (point s).Hom (point s)} {u' : (point s').Hom (point s')}
    (i : Intertwines φ.addr u.map u'.map) : Pull φ (u'.cls H') (u.cls H) := fun d => by
  obtain ⟨j, z, i⟩ := i
  obtain ⟨k, ε, w, a⟩ := X.exists_nsmul_is X u
  obtain ⟨l, ε', y, b⟩ := Y.exists_nsmul_is Y u'
  have e : l • φ.comp ε = k • ε'.comp φ := nsmul_right_injective z.ne' <| ext_tame fun x => by
    obtain ⟨y, v⟩ := toTame_surjective (φ.addr (toTame Λ P.p x))
    simp only [nsmul_addr, comp_addr, AddMonoidHom.nsmul_apply, AddMonoidHom.comp_apply, a.eq, ← v, b.eq, map_nsmul]
    linear_combination (norm := module) (l * k) • i x y v.symm
  have := congr((d.push $e).cls H')
  rw [d.push_nsmul _ _ r', d.push_nsmul _ _ r', d.push_comp, d.push_comp, h, a.nsmul_cls r, b.nsmul_cls r', mul_left_comm] at this
  exact (mul_left_cancel₀ (by positivity) (mul_left_cancel₀ (by positivity) this)).symm

structure Scales (φ : X.fibre.Hom Y.fibre) (r : Col → ℝ) : Prop where
  linear : ∀ e ∈ commutingEndomorphisms, Intertwines φ.addr e e
  pos (c : Col) : 0 < r c
  rational {H : Matrix Ix Ix ℂ} : Columns H → (point s').Rational H → (point s).Rational (transfer s s' r H)
  pull {H : Matrix Ix Ix ℂ} : Columns H → (point s').Rational H → Pull φ H (transfer s s' r H)

theorem Pull.scales {η} (h : Pull φ H (transfer s s' (signed s s' η) H)) (e : IsCMField.complexConj M η = η) (c : Columns H) (r : (point s').Rational H)
    (p : H.PosDef) (z : ∀ c, 0 < signed s s' η c) (l : ∀ e ∈ commutingEndomorphisms, Intertwines φ.addr e e) : Scales φ (signed s s' η) := by
  have rat {H} (c : Columns H) (r : (point s').Rational H) : (point s).Rational (transfer s s' (signed s s' η) H) :=
    ⟨c.isHermitian r.1, fun a b => by rw [c.form_transfer e]; exact r.2 _ _⟩
  refine ⟨l, z, rat, fun {G} c' r' d => ?_⟩
  obtain ⟨S, m, k⟩ := c.exists_linear r p c' r'
  have m' := add_mem (one_mem _) m
  obtain ⟨u, a⟩ := exists_linear s m; obtain ⟨u', a'⟩ := exists_linear s' m
  obtain ⟨v, b⟩ := exists_linear s m'; obtain ⟨v', b'⟩ := exists_linear s' m'
  have x : G = v'.cls H - H - u'.cls H := (point s').ext_form fun x y => by simp only [Torus.sub_form, Torus.Hom.form_cls, a', b', k]
  have y : transfer s s' (signed s s' η) G = v.cls (transfer s s' (signed s s' η) H) - transfer s s' (signed s s' η) H - u.cls (transfer s s' (signed s s' η) H) :=
    (point s).ext_form fun x y => by
      simp only [Torus.sub_form, Torus.Hom.form_cls, a, b, c.form_transfer e, c'.form_transfer e, ← k, mem_linears.1 m, mem_linears.1 m']
  rw [y, x, map_sub, map_sub, map_sub, map_sub, h, h.cls r (rat c r) (u := v) (by rw [b, b']; exact l _ m'), h.cls r (rat c r) (u := u) (by rw [a, a']; exact l _ m)]

variable (s Λ) in
theorem exists_ample_diag : ∃ H : Matrix Ix Ix ℂ, H.IsDiag ∧ (point s).Ample Λ H := by
  obtain ⟨H, d, p, r⟩ := Torus.HasCM.exists_class (A := point s)
  obtain ⟨k, z, v⟩ := r.exists_divisible Λ 24 (by simp)
  exact ⟨_, d.smul k, Nat.cast_smul_eq_nsmul ℝ k H ▸ p.smul (Nat.cast_pos.2 z), v⟩

theorem Intertwines.comm (h : Intertwines φ.addr e e') {ε : X.fibre.Hom X.fibre} {ε' : Y.fibre.Hom Y.fibre} (a : ε.Is e) (b : ε'.Is e') : φ.comp ε = ε'.comp φ :=
  let ⟨_, z, i⟩ := h; nsmul_right_injective z.ne' <| ext_tame fun x => by
    obtain ⟨y, v⟩ := toTame_surjective (φ.addr (toTame Λ P.p x))
    simpa [a.eq, ← v, b.eq] using i x y v.symm

theorem Model.exists_is_ofM (X : Model (point s) Λ P) (φ : X.fibre.Hom X.fibre) (h : ∀ e ∈ commutingEndomorphisms, Intertwines φ.addr e e) :
    ∃ x, IsIntegral ℤ x ∧ φ.Is ((action s).act x) :=
  let ⟨_, _, c, _, l⟩ := X.exists_central (action s) (action_pure s)
  l φ fun i _ a => (h _ (mem_linears.2 fun x a => congr($((c i x).eq) a).symm)).comm a a

end SteinbergForms.Abelian
