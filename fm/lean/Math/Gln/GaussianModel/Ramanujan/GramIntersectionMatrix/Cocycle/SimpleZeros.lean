import Gln.GaussianModel.Ramanujan.GramIntersectionMatrix.Cocycle.Duality

noncomputable section
namespace RamanujanBound.Gram.Cocycle
open Matrix Tube MvPolynomial
variable {k : Type} [Field k] {m r r' : ℕ} {I : Finset (Fin (m + 1))}

abbrev ev (w : Frame k r r' I) : Frame.funs k r r' I →ₐ[k] k := (Pi.evalAlgHom k _ w).comp (Subalgebra.val _)

structure Reg {Φ ι : Type} [Fintype ι] [DecidableEq ι] (R : Subalgebra k (Φ → k)) (G : Φ → GL ι k) : Prop where
  val (i j) : (fun w => (G w).1 i j) ∈ R
  inv_val (i j) : (fun w => (G w)⁻¹.1 i j) ∈ R

theorem reg_A : Reg (Frame.funs k r r' I) (·.A) := by constructor <;> exact fun i j => Algebra.subset_adjoin (Set.mem_iUnion₂.2 ⟨i, j, by simp⟩)
theorem reg_B : Reg (Frame.funs k r r' I) (·.B) := by constructor <;> exact fun i j => Algebra.subset_adjoin (Set.mem_iUnion₂.2 ⟨i, j, by simp⟩)

theorem exists_universal : ∃ W : Frame (Frame.funs k r r' I) r r' I, ∀ w, W.map (ev w).toRingHom = w := by
  have lift {G : _ → GL (Fin (m + 1)) k} (h : Reg (Frame.funs k r r' I) G) : ∃ A : GL (Fin (m + 1)) (Frame.funs k r r' I), ∀ w, A.map (ev w).toRingHom = G w := by
    have : (of fun i j => (⟨_, h.val i j⟩ : Frame.funs k r r' I)) * (of fun i j => (⟨_, h.inv_val i j⟩ : Frame.funs k r r' I)) = 1 := by
      ext i j w
      simpa [mul_apply, one_apply, apply_ite Subtype.val, ite_apply, -coe_units_inv] using congr($((G w).mul_inv) i j)
    exact ⟨⟨_, _, this, mul_eq_one_comm.1 this⟩, fun _ => Units.ext rfl⟩
  obtain ⟨A, a⟩ := lift reg_A
  obtain ⟨B, b⟩ := lift reg_B
  have keeps {A B : GL (Fin (m + 1)) (Frame.funs k r r' I)} {J n} (h : ∀ w, Keeps J ((A.map (ev w).toRingHom)⁻¹.1 * (B.map (ev w).toRingHom).1.map (· ^ (n : ℕ)))) :
      Keeps J (A⁻¹.1 * B.1.map (· ^ n)) := fun i x j y => Subtype.ext <| funext fun w => by
    have := h w i x j y
    rw [← map_inv] at this
    simpa [-map_inv, -coe_units_inv, mul_apply] using this
  exact ⟨⟨A, B, keeps fun w => by rw [a, b]; exact w.upper, keeps fun w => by rw [a, b]; exact w.lower⟩, fun w => Frame.ext (a w) (b w)⟩

variable [Infinite k] [IsFrobenius k r] [IsFrobenius k r'] {w : Frame k r r' I}

theorem aeval_same {D : Type} [CommRing D] [Algebra k D] {P : MvPolynomial _ k} (h : ∀ w', w.Same w' → aeval w'.entries P = 0) {W : Frame D r r' I}
    (s : (w.map (algebraMap k D)).Same W) : aeval (fun p => (cond p.2.1 W.A W.B).1 p.1 p.2.2) P = 0 := by
  let M (b) : Matrix _ _ (MvPolynomial (Fin (m + 1) × Bool × Fin (m + 1)) k) :=
    .of fun i j => if (j ∈ I → i ∈ I) ∧ (j ∈ insert 0 I → i ∈ insert 0 I) then X (i, b, j) else 0
  have key : aeval (fun p => ∑ l, (cond p.2.1 w.A w.B).1 p.1 l • M p.2.1 l p.2.2) P * ∏ b, (M b).det = 0 := MvPolynomial.funext fun g => by
    change aeval g _ = aeval g _
    simp only [map_mul, map_prod, AlgHom.map_det, map_zero, mul_eq_zero, Finset.prod_eq_zero_iff, comp_aeval_apply, or_iff_not_imp_right, not_exists]
    intro n
    let G (b) := GeneralLinearGroup.mkOfDetNeZero _ fun z => n b ⟨Finset.mem_univ _, z⟩
    have (b : Bool) : Keeps I (G b).1 ∧ Keeps (insert 0 I) (G b).1 := by
      constructor <;> exact fun i x j y => (congrArg (aeval g) (ite_eq_right (by tauto))).trans (map_zero _)
    obtain ⟨w', s, a, b⟩ := exists_same w (this true).1 (this _).2 (this false).1 (this _).2
    refine .trans (congrArg (aeval · P) (_root_.funext ?_)) (h w' s)
    rintro ⟨i, _ | _, j⟩ <;> simp [Frame.entries, a, b, mul_apply, G]
  let G (b) := cond b ((w.map (algebraMap k D)).A⁻¹ * W.A) ((w.map (algebraMap k D)).B⁻¹ * W.B)
  obtain ⟨f, e⟩ : ∃ f : _ →ₐ[k] D, ∀ b i j, f (M b i j) = (G b).1 i j := ⟨aeval fun p => (G p.2.1).1 p.1 p.2.2, fun b i j => by
    have : Keeps I (G b).1 ∧ Keeps (insert 0 I) (G b).1 := by cases b; exacts [⟨s.B, s.B'⟩, ⟨s.A, s.A'⟩]
    simp only [M, of_apply, apply_ite (aeval _), aeval_X, map_zero]
    unfold Keeps at this
    grind⟩
  have := congr(f $key)
  have unit (b) : IsUnit (f (M b).det) := by
    rw [AlgHom.map_det, show f.mapMatrix (M b) = G b from Matrix.ext (e b)]
    exact isUnits_det_units _
  rw [map_mul, map_zero, map_prod, (IsUnit.prod_univ_iff.2 unit).mul_left_eq_zero, comp_aeval_apply] at this
  convert this with p
  obtain ⟨i, b, j⟩ := p
  rw [show cond b W.A W.B = (cond b w.A w.B).map (algebraMap k D) * G b by cases b <;> simp [G]]
  simp [e, mul_apply, Algebra.smul_def]

theorem mem_of_slope (F : Local) [Algebra F.𝔽 k] (hq : r * r' = F.q) (hr : 2 ≤ r) (hr' : 2 ≤ r') {zero : 0 ∉ I} (z : slope w zero = 0)
    (J : Ideal (Frame.funs k r r' I)) (mem : ∀ i (φ : Frame.funs k r r' I), φ.1 = (slope · zero i) → φ ∈ J)
    (sq : ∀ φ : Frame.funs k r r' I, φ.1 w = 0 → φ * φ ∈ J) (φ : Frame.funs k r r' I) (h : ∀ w', w.Same w' → φ.1 w' = 0) : φ ∈ J := by
  obtain ⟨D, _, _, f, iff⟩ : ∃ (D : Type) (_ : CommRing D) (_ : Algebra k D) (f : Frame.funs k r r' I →ₐ[k] D), ∀ φ, φ ∈ J ↔ f φ = 0 :=
    ⟨Frame.funs k r r' I ⧸ J, inferInstance, inferInstance, Ideal.Quotient.mkₐ k J, fun _ => Ideal.Quotient.eq_zero_iff_mem.symm⟩
  simp only [iff] at mem sq ⊢
  have pows (S : Type) [CommRing S] [Algebra k S] : IsFrobenius S r ∧ IsFrobenius S r' :=
    let _ := Algebra.compHom S (algebraMap F.𝔽 k)
    ⟨isFrobenius S F (Dvd.intro _ hq), isFrobenius S F (Dvd.intro_left _ hq)⟩
  obtain ⟨_, _⟩ := pows D
  obtain ⟨_, _⟩ := pows (Frame.funs k r r' I)
  have sq (φ) : (f φ - algebraMap k D (φ.1 w)) ^ 2 = 0 := by simpa [pow_two] using sq (φ - algebraMap k _ (φ.1 w)) (by simp)
  have pow {n} [a : IsFrobenius D n] (l : 2 ≤ n) (A : GL (Fin (m + 1)) (Frame.funs k r r' I)) :
      frobeniusGL n ((A.map (ev w).toRingHom).map (algebraMap k D)) = frobeniusGL n (A.map f.toRingHom) := Units.ext <| Matrix.ext fun i j => by
    simpa [pow_eq_zero_of_le l (sq _)] using (a.add (f (A.1 i j) - algebraMap k D ((A.1 i j).1 w)) (algebraMap k D ((A.1 i j).1 w))).symm
  obtain ⟨W, u⟩ := exists_universal (k := k) (r := r) (r' := r') (I := I)
  have s : (w.map (algebraMap k D)).Same (W.map f.toRingHom) := same_of_pow (zero := zero) (_root_.funext (by simp [slope_map, z]))
    (_root_.funext fun i => (slope_map ..).trans (mem i _ (_root_.funext fun w => (slope_map (ev w).toRingHom i).symm.trans (by rw [u]))))
    (by rw [← u w]; exact pow hr _) (by rw [← u w]; exact pow hr' _)
  obtain ⟨P, Q, e⟩ := Frame.exists_fraction φ.2
  let g : MvPolynomial (_ × Bool × _) k →ₐ[k] _ := aeval fun p => (cond p.2.1 W.A W.B).1 p.1 p.2.2
  have val (P w) : (g P).1 w = aeval w.entries P := (comp_aeval_apply _ (ev w) P).trans <| by
    congr; ext ⟨i, b, j⟩
    conv_rhs => rw [← u w]
    cases b <;> rfl
  have : f (g P) = 0 := by
    rw [comp_aeval_apply]
    convert aeval_same (P := P) (fun w' s => by rw [(e w').2, h w' s, mul_zero]) s with p
    obtain ⟨i, _ | _, j⟩ := p <;> rfl
  rw [show g P = g Q * φ from Subtype.ext (_root_.funext fun w => by simpa [val] using (e w).2), map_mul] at this
  refine (IsUnit.mul_right_eq_zero ?_).1 this
  rw [← sub_add_cancel (f (g Q)) (algebraMap k D ((g Q).1 w))]
  exact IsNilpotent.isUnit_add_right_of_commute ⟨2, sq (g Q)⟩ ((val Q w ▸ (e w).1).isUnit.map (algebraMap k D)) (.all ..)
end RamanujanBound.Gram.Cocycle
