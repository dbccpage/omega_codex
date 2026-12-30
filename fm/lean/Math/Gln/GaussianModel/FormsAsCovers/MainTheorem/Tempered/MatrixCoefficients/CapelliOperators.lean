import Gln.GaussianModel.FormsAsCovers.MainTheorem.Tempered.Defs

noncomputable section

namespace FormsAsCovers.Summit.Tempered

open Infinity Finset Newton
open Capelli hiding Q word
open scoped MatrixGroups

variable {n : ℕ} {g : Mat n} {e e' : Bool}

theorem rightEnd_apply (h : g ∈ invertibles n) (e a b) (f : Weights n) : rightEnd e a b f g = wirtingerDeriv e f g fun i j => (if b = j then 1 else 0) * g i a :=
  Weights.of_apply (s := fun g h => by
    have := (f.smooth h).fderiv_right (m := (⊤ : ℕ∞)) (by simp)
    exact ((this.clm_apply (by fun_prop)).sub ((this.clm_apply (by fun_prop)).const_smul _)).const_smul _) h

theorem wirtinger_left_eq_sum (h : g ∈ invertibles n) (e) (f : Weights n) (ξ : Matrix (Fin n) (Fin n) ℂ) {v : Mat n} (eq : Matrix.of v = ξ * .of g) :
    wirtingerDeriv e f g v = ∑ a, ∑ b, tw e (ξ a b) * leftDer e a b f g := by
  rw [show v = ∑ a, ∑ b, ξ a b • leftField a b g by ext a l; exact congr($eq a l).trans (by simp [leftField, Matrix.mul_apply])]
  simp [wirtinger_sum_right, wirtinger_smul_right, leftDer_apply h]

theorem wirtinger_right_eq_sum (h : g ∈ invertibles n) (e) (f : Weights n) (ξ : Matrix (Fin n) (Fin n) ℂ) {v : Mat n} (eq : Matrix.of v = .of g * ξ) :
    wirtingerDeriv e f g v = ∑ a, ∑ b, tw e (ξ a b) * rightEnd e a b f g := by
  rw [show v = ∑ a, ∑ b, ξ a b • fun i j => (if b = j then 1 else 0) * g i a by ext a l; exact congr($eq a l).trans (by simp [Matrix.mul_apply, mul_comm])]
  simp only [wirtinger_sum_right, wirtinger_smul_right, rightEnd_apply h, smul_eq_mul]

def IsField (e : Bool) (D : Module.End ℂ (Weights n)) (A : Mat n → Mat n) : Prop := IsLinearMap ℂ A ∧ ∀ f, ∀ g ∈ invertibles n, D f g = wirtingerDeriv e f g (A g)

theorem IsField.commute {D D'} {A A' : Mat n → _} (h : IsField e D A) (k : IsField e' D' A') (c : e = e' → ∀ g, A (A' g) = A' (A g)) : Commute D D' := by
  have key {e e' D D'} {A A' : Mat n → _} (h : IsField e D A) (k : IsField e' D' A') (f g) (m : g ∈ invertibles n) :
      D (D' f) g = wirtingerSecondDeriv e e' f g (A g) (A' g) + wirtingerDeriv e' f g (if e != e' then 0 else A' (A g)) := by
    rw [h.2 _ g m, wirtingerDeriv_congr (Filter.eventually_of_mem (isOpen_det.mem_nhds m) (k.2 f))]
    exact (wirtinger_wirtinger (f.smooth m) (k.1.mk'.toContinuousLinearMap.differentiableAt.restrictScalars ℝ) e e' _).trans (by rw [wirtinger_linear]; rfl)
  refine LinearMap.ext fun f => Weights.ext fun g m => (key h k f g m).trans (.trans ?_ (key k h f g m).symm)
  rw [wirtingerSecondDeriv_symm (f.smooth m)]; cases e <;> cases e' <;> simp_all

theorem isField_left (e) (a b : Fin n) : IsField e (leftDer e a b) (leftField a b) :=
  ⟨⟨fun _ _ => funext₂ fun _ _ => mul_add .., fun _ _ => funext₂ fun _ _ => mul_left_comm ..⟩, fun _ _ m => leftDer_apply m ..⟩

theorem isField_right (e) (a b : Fin n) : IsField e (rightEnd e a b) fun g i j => (if b = j then 1 else 0) * g i a :=
  ⟨⟨fun _ _ => funext₂ fun _ _ => mul_add .., fun _ _ => funext₂ fun _ _ => mul_left_comm ..⟩, fun _ _ m => rightEnd_apply m ..⟩

theorem commute_traceless {A : Type*} [Ring A] [Algebra ℂ A] {L : Fin n → Fin n → A} {x : A} (h : ∀ a b, Commute x (L a b)) (a b) : Commute x (traceless L a b) :=
  (h a b).sub_right (by split_ifs; exacts [.smul_right (.sum_right _ _ _ fun _ _ => h ..) _, .zero_right _])

theorem commute_envelope {x D : Module.End ℂ (Weights n)} (h : ∀ e a b, Commute x (leftDer e a b)) (m : D ∈ envelope n) : Commute x D :=
  Algebra.commute_of_mem_adjoin_of_forall_mem_commute m (by rintro _ ⟨e, a, b, rfl⟩; apply h)

theorem leftDer_mem (e) (a b : Fin n) : leftDer e a b ∈ envelope n := Algebra.subset_adjoin ⟨e, a, b, rfl⟩

theorem leftF_mem_envelope (e) (a b : Fin n) : leftFunDerivation e a b ∈ envelope n := traceless_mem (L := leftDer e) (leftDer_mem e) a b

theorem commute_rightF {D} (m : D ∈ envelope n) (e a b) : Commute D (rightF e a b) := commute_traceless (fun _ _ =>
  (commute_envelope (fun _ _ _ => (isField_right ..).commute (isField_left ..) fun _ _ => funext₂ fun _ _ => mul_left_comm ..) m).symm) a b

theorem rightF_mixed (ne : e ≠ e') (a b c d : Fin n) : Commute (rightF e a b) (rightF e' c d) :=
  commute_traceless (fun _ _ => (commute_traceless (fun _ _ => (isField_right ..).commute (isField_right ..) (absurd · ne.symm)) a b).symm) c d

theorem commute_leftF_of_ne (ne : e ≠ e') (a b c d : Fin n) : Commute (leftFunDerivation e a b) (leftFunDerivation e' c d) :=
  commute_traceless (fun _ _ => (commute_traceless (fun _ _ => (isField_left ..).commute (isField_left ..) (absurd · ne.symm)) a b).symm) c d

def flip : Weights n ≃ₗ[ℂ] Weights n := .ofInvolutive
  { toFun f := ⟨fun g => f fun a b => g b a, fun g d => ContDiffAt.comp (g := f) g (f.smooth ((Matrix.det_transpose (.of g)).trans_ne d)) (by fun_prop),
      fun g d => f.eq_zero ((Matrix.det_transpose (.of g)).trans d)⟩
    map_add' _ _ := rfl
    map_smul' _ _ := rfl } fun _ => rfl

def flipped : Module.End ℂ (Weights n) →ₐ[ℂ] Module.End ℂ (Weights n) := (flip.conjAlgEquiv ℂ).toAlgHom

theorem flipped_leftDer (e) (a b : Fin n) : flipped (leftDer e a b) = rightEnd e b a := LinearMap.ext fun f => Weights.ext fun g d => by
  have d' : (Matrix.of fun a b => g b a).det ≠ 0 := (Matrix.det_transpose (.of g)).trans_ne d
  rw [rightEnd_apply d]
  exact (leftDer_apply d' e a b (flip f)).trans (wirtinger_eq_of_eq_on_line ((flip f).diff d') (f.diff d) (fun c => congrArg f (by ext; simp [leftField, eq_comm])) _)

theorem flipped_leftF (e) (a b : Fin n) : flipped (leftFunDerivation e a b) = rightF e a b := by simp [leftFunDerivation, rightF, traceless, less_apply, apply_ite flipped, flipped_leftDer]

theorem isGL_rightF (e) : HasGLCommutators (rightF (n := n) e) := fun a b c d => by simpa [apply_ite flipped, flipped_leftF] using congrArg flipped (hasGLCommutators_leftFunDerivation e a b c d)

def transposed (h : GL (Fin n) ℂ) : GL (Fin n) ℂ :=
  ⟨h.1.transpose, h⁻¹.1.transpose, by rw [← Matrix.transpose_mul, h.inv_mul, Matrix.transpose_one], by rw [← Matrix.transpose_mul, h.mul_inv, Matrix.transpose_one]⟩

theorem translate_apply (h k : GL (Fin n) ℂ) (f : Weights n) (g) : Capelli.translate h k f g = f (Matrix.of.symm (h.1 * .of g * k.1)) := rfl

theorem flipped_translate (h k : GL (Fin n) ℂ) : flipped (Capelli.translate (transposed k) (transposed h)) = Capelli.translate h k :=
  LinearMap.ext fun f => Weights.ext fun g _ => congrArg f (show (k.1.transpose * (Matrix.of g).transpose * h.1.transpose).transpose = h.1 * .of g * k.1 by simp [mul_assoc])

theorem leftF_mul_translate (h k : GL (Fin n) ℂ) (e i j) :
    leftFunDerivation e i j * Capelli.translate h k = Capelli.translate h k * ∑ a, ∑ b, (tw e (h.1 a i) * tw e (h⁻¹.1 j b)) • leftFunDerivation e a b := by
  have one : (h.1.map (tw e)).transpose * (h⁻¹.1.map (tw e)).transpose = 1 := by rw [← Matrix.transpose_mul, ← Matrix.map_mul, Units.inv_mul]; simp
  change _ = _ * between (h.1.map (tw e)).transpose (h⁻¹.1.map (tw e)).transpose (leftFunDerivation e) i j
  have law := leftDer_translate h k e
  generalize (h.1.map (tw e)).transpose = u, (h⁻¹.1.map (tw e)).transpose = v at one law
  have tr : ∑ i, between u v (.of (leftDer e)) i i = ∑ i, leftDer e i i := by
    simp only [between, Matrix.of_apply]
    rw [sum_comm]; refine sum_congr rfl fun a _ => ?_; rw [sum_comm]
    simp only [← sum_smul, mul_comm (u _ a), ← Matrix.mul_apply, mul_eq_one_comm.1 one]; simp [Matrix.one_apply]
  rw [leftFunDerivation, traceless, ← less_between one, less_apply, less_apply, sub_mul, mul_sub, Matrix.of_apply, law]
  simp [sum_mul, law, ← mul_sum, tr]

theorem rightF_translate (h k : GL (Fin n) ℂ) (e i j) :
    rightF e i j * Capelli.translate h k = Capelli.translate h k * ∑ a, ∑ b, (tw e (k.1 i a) * tw e (k⁻¹.1 b j)) • rightF e a b := by
  simpa only [map_mul flipped, map_sum, map_smul, flipped_leftF, flipped_translate] using! congrArg flipped (leftF_mul_translate (transposed k) (transposed h) e i j)

theorem translate_rightF (h : GL (Fin n) ℂ) (e i j) : Commute (Capelli.translate h 1) (rightF e i j) :=
  ((rightF_translate h 1 e i j).trans (by simp [Matrix.one_apply])).symm

section
variable {A : Type*} [Ring A] [Algebra ℂ A] (r : Matrix (Fin n) (Fin n) A)

def spread : List ℂ → (Matrix (Fin n) (Fin n) ℂ → ℂ) → A
  | [], w => algebraMap ℂ A (w 0)
  | s :: S, w => ∑ p : Fin n × Fin n, less r (algebraMap ℂ A s) p.1 p.2 * spread S fun m => w (.single p.1 p.2 1 + m)

theorem spread_swap (s t S w) : spread r (s :: t :: S) w = spread r (t :: s :: S) w := by
  have e (s : ℂ) (a b) : less r (algebraMap ℂ A s) a b = r a b - (s * if a = b then 1 else 0) • 1 := by simp [less_apply, Algebra.algebraMap_eq_smul_one]
  refine sub_eq_zero.1 (eq_zero_of_neg ?_)
  simp only [spread, mul_sum, ← sum_sub_distrib, ← sum_neg_distrib, ← mul_assoc, ← sub_mul, ← neg_mul]
  refine sum_comm.trans (sum_congr rfl fun p _ => sum_congr rfl fun q _ => congrArg₂ _ ?_ (by simp only [add_left_comm]))
  simp only [e, mul_sub, sub_mul, mul_smul_comm, smul_mul_assoc, mul_one, one_mul]; module

theorem spread_cons (s S w) : spread r (s :: S) w = ∑ p : Fin n × Fin n, (spread r S fun m => w (.single p.1 p.2 1 + m)) * less r (algebraMap ℂ A s) p.1 p.2 := by
  induction S generalizing w s with
  | nil => simp only [spread, Algebra.commutes]
  | cons t S i =>
    refine (spread_swap r s t S w).trans ?_
    conv_lhs => rw [spread]; enter [2, p, 2]; rw [i]
    simp only [spread, mul_sum, sum_mul]; rw [sum_comm]; simp only [mul_assoc, add_left_comm]

theorem spread_word (m : ℕ) (c w) : spread r (.iterate (· + 1) c m) w =
    ∑ i : Fin m → Fin n, ∑ j : Fin m → Fin n, w (∑ t, .single (i t) (j t) 1) • Capelli.word (less r (algebraMap ℂ A c)) i j := by
  induction m generalizing c w with
  | zero => simp [spread, Capelli.word, Algebra.algebraMap_eq_smul_one]
  | succ m ih =>
    have : less (less r (algebraMap ℂ A c)) 1 = less r (algebraMap ℂ A (c + 1)) := by ext a b; by_cases h : a = b <;> simp [less_apply, h, sub_sub]
    simp only [List.iterate, spread, ih, Fintype.sum_prod_type, Capelli.sum_cons, Capelli.word, this, Fin.sum_univ_succ, Fin.cons_zero, Fin.cons_succ, mul_sum, mul_smul_comm]
    exact sum_congr rfl fun _ _ => sum_comm

theorem spread_det (h : HasGLCommutators r) (c) : spread r (.iterate (· + 1) c n) Matrix.det = (n.factorial : ℂ) • capAt r c := by
  have split (i j : Fin n → Fin n) : (∑ t, Matrix.single (i t) (j t) (1 : ℂ)).det = (Matrix.submatrix (1 : Matrix _ _ ℂ) i id).det * (Matrix.submatrix (1 : Matrix _ _ ℂ) j id).det := by
    rw [← Matrix.det_transpose (Matrix.submatrix 1 i id), ← Matrix.det_mul]; congr 1; ext a b
    simp only [Matrix.sum_apply, Matrix.mul_apply, Matrix.single_apply, Matrix.transpose_apply, Matrix.submatrix_apply, Matrix.one_apply, id, ite_zero_mul_ite_zero, mul_one]
  have perm (F : (Fin n → Fin n) → A) : ∑ i, (Matrix.submatrix (1 : Matrix _ _ ℂ) i id).det • F i = ∑ σ : Equiv.Perm (Fin n), (σ.sign : ℤ) • F σ :=
    (sum_injective _ fun i a b ne e => by rw [Matrix.det_zero_of_row_eq (M := Matrix.submatrix (1 : Matrix _ _ ℂ) i id) ne (congrArg (1 : Matrix (Fin n) (Fin n) ℂ) e), zero_smul]).trans (by simp [Matrix.det_permute, Int.cast_smul_eq_zsmul])
  simp only [spread_word, split, mul_smul, ← smul_sum, perm]
  refine (sum_congr rfl (g := fun _ => capAt r c) fun σ _ => (congrArg _ (minor_perm (h.less fun _ _ => Algebra.commutes ..) σ id)).trans ?_).trans
    (by rw [sum_const, card_univ, Fintype.card_perm, Fintype.card_fin, Nat.cast_smul_eq_nsmul])
  rw [smul_smul, ← Units.val_mul, Int.units_mul_self]; exact one_smul ..

end

theorem flipped_capAt (e c) : flipped (capAt (leftFunDerivation (n := n) e) c) = capAt (rightF e) c := (capAt_map _ c).trans (congrArg (capAt · c) (Matrix.ext (flipped_leftF e)))

theorem capAt_rightF (e c) : capAt (rightF (n := n) e) c = capAt (leftFunDerivation e) c := by
  have mem : Matrix.of.symm 1 ∈ invertibles n := by simp [invertibles]
  have first (a b) (f : Weights n) : (leftDer e a b f).on 1 = (rightEnd e a b f).on 1 :=
    (leftDer_apply mem ..).trans (.trans (congrArg _ (funext₂ fun _ _ => mul_comm ..)) (rightEnd_apply mem ..).symm)
  have key (S w) (f : Weights n) : (spread (leftFunDerivation e) S w f).on 1 = (spread (rightF e) S (w ·.transpose) f).on 1 := by
    induction S generalizing w f with
    | nil => rfl
    | cons s S i =>
      rw [spread_cons, spread, LinearMap.sum_apply, LinearMap.sum_apply, map_sum, map_sum]
      refine Fintype.sum_equiv (.prodComm ..) _ _ fun ⟨a, b⟩ => ?_
      have comm (S w) : Commute (less (leftFunDerivation e) (algebraMap ℂ _ s) a b) (spread (rightF e) S w) := by
        induction S generalizing w with
        | nil => exact Algebra.commute_algebraMap_right ..
        | cons t S j => exact .sum_right _ _ _ fun p _ => .mul_right ((commute_rightF (less_mem _ (leftF_mem_envelope e) _ _ _) ..).sub_right
            (by split_ifs; exacts [Algebra.commute_algebraMap_right .., .zero_right _])) (j _)
      rw [Module.End.mul_apply, i, ← Module.End.mul_apply, ← (comm ..).eq]
      by_cases h : a = b <;> simp [leftFunDerivation, rightF, traceless, less_apply, first, h, eq_comm (a := b)]
  refine LinearMap.ext fun f => Weights.ext_on fun g => ?_
  have := key (.iterate (· + 1) c n) Matrix.det (Capelli.translate g 1 f)
  have comm := (capAt_translate (transposed 1) (transposed g) e c).map flipped
  rw [flipped_capAt, flipped_translate] at comm
  simp only [Matrix.det_transpose, spread_det _ (hasGLCommutators_leftFunDerivation e), spread_det _ (isGL_rightF e), LinearMap.smul_apply, ← Module.End.mul_apply] at this
  simpa [comm.eq, (capAt_translate g 1 e c).eq, Nat.factorial_ne_zero] using this.symm

theorem hasCharacter_iff {μ} {f : Weights n} : HasCharacter μ f ↔ ∀ e, HasParameters (rightF e) (μ e) f := by simp only [HasCharacter, HasParameters, capAt_rightF]

end FormsAsCovers.Summit.Tempered
