import Gln.GaussianModel.SteinbergForms.AbelianVarieties.Reduction.Translates

noncomputable section
namespace SteinbergForms.Abelian.Reduction
open Submodule

theorem mem_of_sum_mem {R M X L : Type*} [CommRing R] [AddCommGroup M] [Module R M] (N : Submodule R M) (T : L → M →ₗ[R] M) (st : ∀ l, ∀ x ∈ N, T l x ∈ N)
    (χ : X → L → R) {x₀ : X} {s : Finset X} {e : X → M} (he : ∀ x l, T l (e x) = χ x l • e x) (sep : ∀ x ∈ s, ∃ l, IsUnit (χ x₀ l - χ x l))
    (h : e x₀ + ∑ x ∈ s, e x ∈ N) : e x₀ ∈ N := by
  induction s using Finset.cons_induction generalizing e with
  | empty => simpa using h
  | cons x s _ ih =>
    obtain ⟨l, u⟩ := sep x (by simp)
    refine (N.smul_mem_iff_of_isUnit u).1 (ih (e := fun y => (χ y l - χ x l) • e y) (fun y k => by rw [map_smul, he, smul_comm]) (fun y m => sep y (by simp [m])) ?_)
    convert sub_mem (st l _ h) (N.smul_mem (χ x l) h) using 1
    simp only [Finset.sum_cons, map_add, map_sum, he, sub_smul, Finset.sum_sub_distrib, smul_add, Finset.smul_sum]; abel

variable {V ι : Type} [AddCommGroup V] [Module ℚ V] [Fintype ι] {A : Torus V ι} {H H' : Matrix ι ι ℂ} {Λ Λ' : Submodule ℤ V} {f g θ : Fn ι}
  {O : ValuationSubring ℂ} {m : ℕ}

theorem valuation_sub (u : O.valuation m = 1) {x y : ℂ} (a : O.valuation x = 1) (b : O.valuation y = 1) (e : x ^ m = y ^ m) (n : x ≠ y) : O.valuation (x - y) = 1 := by
  lift x to O using O.mem_of_valuation_le_one _ a.le
  lift y to O using O.mem_of_valuation_le_one _ b.le
  have z := geom_sum₂_mul x y m
  rw [show x ^ m = y ^ m from Subtype.ext e, sub_self, mul_eq_zero, or_iff_left (sub_ne_zero.2 (by simpa using n))] at z
  have k (x : O) : O.valuation x = 1 ↔ IsLocalRing.residue O x ≠ 0 := by simp [O.valuation_eq_one_iff]
  refine (k (x - y)).2 fun h => ?_
  rw [map_sub, sub_eq_zero] at h
  replace z := congrArg (IsLocalRing.residue O) z
  simp only [map_sum, map_mul, map_pow, ← h, geom_sum₂_self, map_zero] at z
  exact mul_ne_zero (by simpa using (k m).1 u) (pow_ne_zero _ ((k x).1 a)) z

theorem smul_mem_of_le {M : Type*} [AddCommGroup M] [Module ℂ M] {N : Submodule O M} {c : ℂ} (l : O.valuation c ≤ 1) {f} (h : f ∈ N) : c • f ∈ N :=
  N.smul_mem ⟨c, O.mem_of_valuation_le_one _ l⟩ h

theorem tr_nsmul (h : H.IsHermitian) (m : ℕ) (l) : tr A H (m • l) = tr A H l ^ m := by
  induction m with
  | zero => exact LinearMap.ext (by simp)
  | succ m ih =>
    have z : A.form H (m • l) l = 0 := by rw [form_nsmul, show A.form H l l = 0 by linarith [form_swap (A := A) h l l], mul_zero]
    refine LinearMap.ext fun f => ?_
    rw [pow_succ, ← ih, Module.End.mul_apply, tr, tr, tr, shift_shift h, ← Torus.form, z, succ_nsmul]; simp

variable (A H Λ) in
def dual : AddSubgroup V := .ofSub {b | ∀ a ∈ Λ, ∃ k : ℤ, A.form H b a = k} ⟨0, fun _ _ => ⟨0, by simp [Torus.form, herm]⟩⟩ fun _ x _ y a h =>
  let ⟨i, x⟩ := x a h; let ⟨j, y⟩ := y a h; ⟨i - j, by simp [← sub_eq_add_neg, form_sub, x, y]⟩

theorem mem_dual {b} : b ∈ dual A H Λ ↔ ∀ a ∈ Λ, root (A.form H b a) = 1 := by simp only [root_eq_one]; rfl

variable (A H Λ O) in
def orbit (f : Fn ι) : Submodule O (Fn ι) := span O ((tr A H · f) '' Λ)

theorem mem_orbit : f ∈ orbit A H Λ O f := subset_span ⟨0, zero_mem _, tr_zero⟩

theorem orbit_mono (l : Λ ≤ Λ') : orbit A H Λ O f ≤ orbit A H Λ' O f := span_mono (Set.image_mono l)

theorem orbit_le_iff {N} : orbit A H Λ O f ≤ N ↔ ∀ b ∈ Λ, tr A H b f ∈ N := span_le.trans Set.image_subset_iff

theorem Pos.tr_mem (p : Pos A H) {b} (i : b ∈ Λ) (h : g ∈ orbit A H Λ O f) : tr A H b g ∈ orbit A H Λ O f := by
  refine orbit_le_iff (N := (orbit A H Λ O f).comap ((tr A H b).restrictScalars O)).2 (fun a j => ?_) h
  obtain ⟨c, r, e⟩ := p.tr_tr b a
  exact (e f ▸ smul_mem_of_le (valuation_root O r).le (subset_span ⟨_, add_mem i j, rfl⟩) : tr A H b (tr A H a f) ∈ orbit A H Λ O f)

theorem Pos.orbit_le (p : Pos A H) (h : g ∈ orbit A H Λ O f) : orbit A H Λ O g ≤ orbit A H Λ O f := orbit_le_iff.2 fun _ i => p.tr_mem i h

theorem Pos.smul_tr_mem (p : Pos A H) {a b} (i : a - b ∈ Λ) {c d : ℂ} (l : O.valuation c ≤ O.valuation d) : c • tr A H a f ∈ orbit A H Λ O (d • tr A H b f) := by
  obtain ⟨x, rfl⟩ := (O.valuation_le_iff ..).1 l
  obtain ⟨c, r, e⟩ := p.tr_tr (a - b) b
  convert smul_mem_of_le (c := x * c⁻¹) (by simpa [valuation_root O r] using O.valuation_le_one x) (p.tr_mem i (mem_orbit (O := O) (f := d • tr A H b f))) using 1
  rw [map_smul, e, sub_add_cancel, smul_smul, smul_smul, mul_right_comm _ d, inv_mul_cancel_right₀ r.isUnit.ne_zero]

theorem Pos.components (p : Pos A H) (u : O.valuation m = 1) {W : Submodule ℂ (Fn ι)} {sign : V → ℂ} (sq : ∀ l ∈ Λ, O.valuation (sign l) = 1)
    (eig : ∀ l ∈ Λ, ∀ g ∈ W, tr A H l g = sign l • g) (st : ∀ b ∈ dual A H Λ, ∀ g ∈ W, tr A H b g ∈ W) (iso : ∀ l ∈ Λ, l ∈ dual A H Λ)
    (s : Sec A H f) (t : Sec A H θ) (n : θ ≠ 0) (i : θ ∈ W) {c : V → ℂ} (hc : ∀ l ∈ Λ, tr A H (m • l) f = c l • f) :
    f ∈ span O {g | g ∈ orbit A H Λ O f ∧ ∃ b, g ∈ W.map (tr A H b) ∧ ∀ l ∈ Λ, (root (A.form H b l) * sign l) ^ m = c l} := by
  classical
  have k : f ∈ ⨆ x : V ⧸ dual A H Λ, W.map (tr A H x.out) := by
    obtain ⟨_, _, a⟩ := s.2
    obtain ⟨_, _, b⟩ := t.2
    refine (Torus.theta_le_span p.1 p.2 b n).trans (c := ⨆ x : V ⧸ dual A H Λ, W.map (tr A H x.out)) ?_ a
    rw [span_le]
    rintro _ ⟨b, rfl⟩
    rw [SetLike.mem_coe]
    refine mem_iSup_of_mem (QuotientAddGroup.mk b) ?_
    obtain ⟨d, e⟩ := QuotientAddGroup.mk_out_eq_add (dual A H Λ) b
    obtain ⟨z, r, k⟩ := p.tr_tr (b + d) (-d)
    exact e ▸ (smul_mem_iff _ r.isUnit.ne_zero).1 ⟨_, st _ (neg_mem d.2) _ i, by rw [k, add_neg_cancel_right]; rfl⟩
  obtain ⟨e, mem, sum⟩ := (mem_iSup_iff_exists_finsupp ..).1 k
  let χ (x : V ⧸ dual A H Λ) (l : Λ) := root (A.form H x.out l) * sign l
  have he (x) (l : Λ) : tr A H l (e x) = χ x l • e x := by
    obtain ⟨g, w, k⟩ := mem x
    rw [← k, tr_comm p.2.1, eig l l.2 g w, map_smul, smul_smul]
  have one (x l) : O.valuation (χ x l) = 1 := by
    obtain ⟨r, k⟩ := p.2.2 x.out l
    simp [χ, k, sq l l.2, valuation_root O (isOfFinOrder_root r)]
  have sep {x y} (n : y ≠ x) : ∃ l, χ x l ≠ χ y l := by
    contrapose! n
    rw [← x.out_eq', ← y.out_eq']
    refine QuotientAddGroup.eq_iff_sub_mem.2 (mem_dual.2 fun l h => mul_right_cancel₀ (b := χ x ⟨l, h⟩) (fun z => by simpa [z] using one x ⟨l, h⟩) ?_)
    rw [one_mul, ← mul_assoc, ← root_add, form_sub, sub_add_cancel]; exact (n ⟨l, h⟩).symm
  have split {x} (h : x ∈ e.support) : e x + ∑ y ∈ e.support.erase x, e y = f := (Finset.add_sum_erase _ _ h).trans sum
  have pow {x} (h : x ∈ e.support) (l : Λ) : χ x l ^ m = c l := by
    have := mem_of_sum_mem (Module.End.eigenspace (tr A H (m • l)) (c l)) (fun l : Λ => tr A H l) (fun k g h => by
      rw [Module.End.mem_eigenspace_iff] at h ⊢
      rw [tr_comm p.2.1, h, mem_dual.1 (iso k k.2) _ (nsmul_mem l.2 m), one_smul, map_smul]) χ he
      (fun y i => (sep (Finset.ne_of_mem_erase i)).imp fun _ n => (sub_ne_zero.2 n).isUnit) (split h ▸ Module.End.mem_eigenspace_iff.2 (hc l l.2))
    rw [Module.End.mem_eigenspace_iff, tr_nsmul p.2.1, Module.End.HasEigenvector.pow_apply ⟨Module.End.mem_eigenspace_iff.2 (he x l), by simpa using h⟩] at this
    exact smul_left_injective ℂ (by simpa using h) this
  nth_rw 2 [← sum]
  refine sum_mem fun x h => subset_span ⟨?_, x.out, mem x, fun l i => pow h ⟨l, i⟩⟩
  exact mem_of_sum_mem _ (fun l : Λ => (tr A H l).restrictScalars O) (fun l _ => p.tr_mem l.2) (fun x l => ⟨χ x l, O.mem_of_valuation_le_one _ (one x l).le⟩) he
    (fun y i => (sep (Finset.ne_of_mem_erase i)).imp fun l n => (O.valuation_eq_one_iff _).2
      (valuation_sub u (one x l) (one y l) ((pow h l).trans (pow (Finset.mem_of_mem_erase i) l).symm) n)) (split h ▸ mem_orbit)

variable (A H Λ f) in
def Signs : Prop := ∀ l ∈ Λ, ∃ c : ℂ, c ^ 2 = 1 ∧ tr A H l f = c • f

theorem valuation_sign {c : ℂ} (h : c ^ 2 = 1) : O.valuation c = 1 := valuation_root O (isOfFinOrder_iff_pow_eq_one.2 ⟨2, two_pos, h⟩)

namespace Signs

theorem of (h : f ∈ A.theta Λ H) : Signs A H Λ f := fun l i => ⟨1, by simp, (h.2 l i).trans (one_smul ..).symm⟩

theorem mul (s : Signs A H Λ f) (t : Signs A H' Λ g) : Signs A (H + H') Λ (f * g) := fun l i =>
  let ⟨c, a, e⟩ := s l i; let ⟨d, b, k⟩ := t l i; ⟨c * d, by simp [mul_pow, a, b], by rw [tr_mul, e, k, smul_mul_smul_comm]⟩

theorem pow (s : Signs A H Λ f) (n : ℕ) : Signs A (n • H) Λ (f ^ n) := fun l i =>
  let ⟨c, a, e⟩ := s l i; ⟨c ^ n, by rw [pow_right_comm, a, one_pow], by rw [tr_pow, e, _root_.smul_pow]⟩

theorem periodic (s : Signs A H Λ f) (p : Pos A H) (O : ValuationSubring ℂ) : ∀ l ∈ Λ, Function.Periodic (fun a => O.valuation (val A H f a)) l := fun l i a => by
  obtain ⟨c, k, e⟩ := s l i
  simp [← p.val_tr, e, valuation_sign k]

theorem mem (s : Signs A H Λ f) (t : Sec A H f) : f ∈ A.theta (divide Λ 2⁻¹) H := ⟨t.differentiable, fun l i => by
  obtain ⟨c, k, e⟩ := s _ (mem_divide.1 i)
  rw [← tr, show l = 2 • (2⁻¹ : ℚ) • l by module, tr_nsmul t.1.2.1, sq, Module.End.mul_apply, e, map_smul, e, smul_smul, ← sq, k, one_smul]⟩

end Signs

variable (A H Λ θ) in
structure IsPrincipalTheta : Prop where
  sec : Sec A H θ
  ne_zero : θ ≠ 0
  lattice : Λ.IsLattice ℚ
  mem_iff (b) : b ∈ Λ ↔ b ∈ dual A H Λ
  signs : Signs A H Λ θ

protected theorem IsPrincipalTheta.dilate (P : IsPrincipalTheta A H Λ θ) {r : ℚ} (z : r ≠ 0) : IsPrincipalTheta A (r ^ 2 • H) (divide Λ r) (dilate r θ) := by
  refine ⟨P.sec.dilate z, dilate_ne_zero z P.ne_zero, isLattice_divide P.lattice z, fun b => ?_,
    fun l i => (P.signs _ (mem_divide.1 i)).imp fun c h => ⟨h.1, by rw [tr_dilate, h.2, map_smul]⟩⟩
  rw [mem_divide, P.mem_iff, mem_dual, mem_dual, (LinearEquiv.smulOfNeZero ℚ V r z).surjective.forall]
  simp [smul_form, form_smul, form_smul', sq, mul_assoc]

theorem IsPrincipalTheta.of (p : Pos A H) (P : A.Principal H) : IsPrincipalTheta A H P.level P.θ :=
  ⟨⟨p, divide P.level 2⁻¹, isLattice_divide P.isLattice (by simp), P.differentiable, fun a h => by convert P.shift_two (mem_divide.1 h); module⟩,
    P.ne_zero, P.isLattice, P.mem_iff, fun l i => ⟨_, P.sign_sq l, P.shift_eq l i⟩⟩

theorem Pos.exists_smul_isPrincipalTheta (p : Pos A H) (Λ : Submodule ℤ V) [Λ.IsLattice ℚ] : ∃ (n : ℕ) (H₀ Λ₀ θ : _), H = n • H₀ ∧ Λ₀ ≤ Λ ∧ IsPrincipalTheta A H₀ Λ₀ θ := by
  obtain ⟨P⟩ := Torus.nonempty_principal p.1 p.2
  obtain ⟨n, z, l⟩ := exists_nsmul_le Λ P.isLattice.fg
  have z : (n : ℚ) ≠ 0 := by positivity
  exact ⟨n ^ 2, _, _, _, by rw [← Nat.cast_smul_eq_nsmul ℚ, smul_smul]; simp [z],
    fun a h => by simpa [← Nat.cast_smul_eq_nsmul ℚ, smul_inv_smul₀ z] using l _ (mem_divide.1 h), (IsPrincipalTheta.of p P).dilate (inv_ne_zero z)⟩

theorem IsPrincipalTheta.exists_orbit (P : IsPrincipalTheta A H Λ θ) (u : O.valuation m = 1) (s : Sec A H f) (e : ∀ l ∈ Λ, ∃ c : ℂ, c ^ 2 = 1 ∧ tr A H (m • l) f = c • f) :
    ∃ (c : ℂ) (b : V), (m * 2) • b ∈ Λ ∧ f ∈ orbit A H (divide Λ m) O (c • tr A H b θ) ∧ c • tr A H b θ ∈ orbit A H (divide Λ m) O f := by
  choose! c c2 hc using e
  choose! sign sq eig using P.signs
  have p := s.1
  have eig' : ∀ l ∈ Λ, ∀ g ∈ ℂ ∙ θ, tr A H l g = sign l • g := fun l i g h => by
    obtain ⟨x, rfl⟩ := mem_span_singleton.1 h
    rw [map_smul, eig l i, smul_comm]
  have comp := p.components (Λ := Λ) (W := ℂ ∙ θ) (sign := sign) (c := c) u (fun l i => valuation_sign (sq l i)) eig'
    (fun b i g h => by rw [eig' b ((P.mem_iff b).2 i) g h]; exact smul_mem _ _ h) (fun l => (P.mem_iff l).1) s P.sec P.ne_zero (mem_span_singleton_self θ) hc
  obtain ⟨t, sub, mem⟩ := mem_span_finite_of_mem_span comp
  obtain rfl | ne := t.eq_empty_or_nonempty
  · obtain rfl : f = 0 := by simpa using mem
    exact ⟨0, 0, by simp⟩
  have k : ∀ g ∈ t, ∃ (x : ℂ) (b : V), x • tr A H b θ = g ∧ ∀ l ∈ Λ, (root (A.form H b l) * sign l) ^ m = c l := fun g h => by
    obtain ⟨-, b, ⟨_, w, rfl⟩, k⟩ := sub h
    obtain ⟨x, rfl⟩ := mem_span_singleton.1 w
    exact ⟨x, b, by simp, k⟩
  choose! x b eq pow using k
  obtain ⟨g, i, max⟩ := t.exists_max_image (fun g => O.valuation (x g)) ne
  refine ⟨x g, b g, (P.mem_iff _).2 (mem_dual.2 fun l h => ?_), ?_, ?_⟩
  · rw [form_nsmul, root_mul, ← c2 l h, ← pow g i l h, pow_right_comm, mul_pow, sq l h, mul_one, pow_mul']
  swap
  · rw [eq g i]; exact orbit_mono (Λ := Λ) (fun a h => by simpa [Nat.cast_smul_eq_nsmul] using nsmul_mem h m) (sub i).1
  refine SetLike.le_def.1 ?_ mem
  rw [span_le]
  intro k j
  rw [SetLike.mem_coe, ← eq k j]
  refine p.smul_tr_mem (mem_divide.2 <| (P.mem_iff _).2 (mem_dual.2 fun l h => mul_right_cancel₀ (b := c l) (fun z => by simpa [z] using c2 l h) ?_)) (max k j)
  nth_rw 1 [← pow g i l h]
  rw [form_smul, Rat.cast_natCast, root_mul, ← mul_pow, ← mul_assoc, ← root_add, form_sub, sub_add_cancel, pow k j l h, one_mul]

theorem sq_smul (m : ℕ) (H : Matrix ι ι ℂ) : (m : ℚ) ^ 2 • H = m ^ 2 • H := by rw [← Nat.cast_smul_eq_nsmul ℚ, Nat.cast_pow]

theorem IsPrincipalTheta.exists_dilate (P : IsPrincipalTheta A H Λ θ) (u : O.valuation m = 1) (s : Sec A (m ^ 2 • H) f) (e : Signs A (m ^ 2 • H) Λ f) :
    ∃ (c : ℂ) (b : V), (m ^ 2 * 2) • b ∈ Λ ∧ f ∈ orbit A (m ^ 2 • H) (divide Λ (m ^ 2 : ℕ)) O (c • tr A (m ^ 2 • H) b (dilate m θ)) ∧
      c • tr A (m ^ 2 • H) b (dilate m θ) ∈ orbit A (m ^ 2 • H) (divide Λ (m ^ 2 : ℕ)) O f := by
  have Q := sq_smul m H ▸ P.dilate (r := m) (by rintro z; simp [Nat.cast_eq_zero.1 z] at u)
  obtain ⟨c, b, i, h⟩ := Q.exists_orbit u s fun l i => e _ (by simpa [Nat.cast_smul_eq_nsmul] using i)
  rw [show divide (divide Λ m) m = divide Λ (m ^ 2 : ℕ) by ext; simp [sq, mul_smul]] at h
  exact ⟨c, b, by simpa [Nat.cast_smul_eq_nsmul, sq, mul_smul] using i, h⟩

end SteinbergForms.Abelian.Reduction
