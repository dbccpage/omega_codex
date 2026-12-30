import Gln.GaussianModel.FormsAsCovers.FormsAtInfinity.Smoothing.SmoothedCoefficients

noncomputable section

namespace FormsAsCovers.Summit.Tempered.Leaf

open Infinity Infinity.Newton Infinity.Tail Finset Matrix Asymptotics

attribute [-simp] Complex.coe_smul

variable {n k : ℕ} {κ : Type} {H : ℝ} {d : ℤ}

def perp (j : Option (Fin n)) (p : Fin n → ℂ) : Fin n → ℂ := j.elim p fun i => Pi.single i 1 - tauCovector p i • p

def basic (q : Bool × Option (Fin n)) (p : Fin n → ℂ) (x : Point n) : Flat n := cond q.1 (Sum.elim (0 : Fin n → ℂ) (wV q.2 p ᵥ* gm x)) (Sum.elim (perp q.2 p) 0)

def cost (q : Bool × Option (Fin n)) : ℤ := cond q.1 (1 - wt q.2) (1 + wt q.2)

def contr (p : Fin n → ℂ) (x : Point n) : List (Bool × Bool × Option (Fin n)) → ExteriorFockSpace (Idx n) →ₗ[ℂ] ℂ
  | [] => .proj ∅
  | q :: L => contr p x L ∘ₗ clL false q.1 (basic q.2 p x)

def Graded (σ : κ × Datum k H → ℝ) (w : κ × Datum k H → ExteriorFockSpace (Idx (k + 2))) : Prop :=
  ∀ L, (fun a => contr a.2.x.2.1 a.2.x L (w a)) =O[⊤] fun a => a.2.R ^ (L.map (cost ·.2)).sum * σ a

variable {σ ρ : κ × Datum k H → ℝ} {w w' : κ × Datum k H → ExteriorFockSpace (Idx (k + 2))}

theorem Graded.add (h : Graded σ w) (j : Graded σ w') : Graded σ fun a => w a + w' a := fun L => ((h L).add (j L)).congr_left (by simp)

def Moves (ρ : κ × Datum k H → ℝ) (v : κ × Datum k H → Flat (k + 2)) : Prop :=
  ∀ e σ w, Graded σ w → Graded (fun a => ρ a * σ a) fun a => clL false e (v a) (w a)

lemma Moves.add {v v'} (p : Moves ρ v) (q : Moves ρ v') : Moves ρ fun a => v a + v' a := fun e σ w h => by
  simp only [clL_apply, clAt_add]; exact (p e σ w h).add (q e σ w h)

lemma Moves.sum {J} (s : Finset J) {v : J → _} (p : ∀ j, Moves ρ (v j)) : Moves ρ fun a => ∑ j ∈ s, v j a := by
  classical induction s using Finset.induction with
  | empty => exact fun _ _ _ _ L => (isBigO_zero ..).congr_left (by simp [clL_apply, clAt])
  | insert a s m h => simpa [m] using (p a).add h

theorem moves_basic (q) {f : κ × Datum k H → ℂ} (b : f =O[⊤] fun a => ρ a / a.2.R ^ d) (e : cost q = d := by rfl) :
    Moves ρ fun a => f a • basic q a.2.x.2.1 a.2.x := fun o σ w h L =>
  ((((IsBigO.of_bound' (f := fun a => tw o (f a)) (by simp)).trans b).mul (h ((o, q) :: L)))).congr
    (fun a => by simp [contr, clL_apply, clAt_smul]) fun a => by have := a.2.R_pos; simp only [List.map_cons, List.sum_cons, e, zpow_add₀ this.ne']; field_simp

open Datum in
lemma parts (c : Flat (k + 2)) : ∃ (f : Fin (k + 1) → κ × Datum k H → ℂ) (v : _), Moves (·.2.R) v ∧
    (∀ j, Moves (fun a => a.2.R * a.2.ratio j) fun a => f j a • Sum.elim (a.2.b j.succ) 0) ∧
    ∀ a, per false a.2.l a.2.x c = v a + ∑ j, f j a • Sum.elim (a.2.b j.succ) 0 := by
  have up {f : Datum k H → ℂ} {g : Datum k H → ℝ} (h : f =O[⊤] g) : (fun a : κ × Datum k H => f a.2) =O[⊤] fun a => g a.2 := h.comp_tendsto le_top
  have ne (a : Datum k H) : (a.l : ℂ) ≠ 0 := lam_ne a
  have l : (fun a : Datum k H => (a.l : ℂ) ^ 2) =O[⊤] fun a => a.R := isBigO_top.2 ⟨H, fun a => by simpa [abs_of_pos a.R_pos] using a.near⟩
  have one (a : κ × Datum k H) : 1 = a.2.R / a.2.R ^ (1 : ℤ) := by simp [a.2.R_pos.ne']
  have s := (sym_g (ι := Datum k H)).mulVec (.const (c ∘ .inl))
  have p := moves_basic (false, none) ((up (bound (sym_t.dot s))).congr_right one)
  have q := Moves.sum univ fun j => moves_basic (d := 1 - wt j) (true, j) (ρ := fun a : κ × Datum k H => a.2.R)
    (f := fun a => ((a.2.l : ℂ) • (c ∘ .inr) ᵥ* (gm a.2.x)⁻¹) ⬝ᵥ uV j a.2.x.2.1) (by
      rcases j with _ | j
      · exact (up (bound ((IsVectorSymbol.const (c ∘ .inr)).dot nat_p))).congr (by simp [uV, Tail.nat, pt, pS, lam, dotProduct_mulVec]) one
      · exact (up (l.mul (bound ((IsVectorSymbol.const (c ∘ .inr)).vecMul sym_i j)))).congr
          (fun a => by simp [uV, iS, pt, lam, vecMul_smul]; field_simp [ne a.2]) (by simp [wt]))
  refine ⟨fun j a => star (a.2.b j.succ) ⬝ᵥ gS a.2.pt *ᵥ c ∘ .inl, _, p.add q, fun j => ?_, fun ⟨_, a⟩ => ?_⟩
  · have dot {r : Datum k H → Fin (k + 2) → ℂ} (b : Bd r) : (fun a => r a ⬝ᵥ c ∘ .inl) =O[⊤] fun _ => (1 : ℝ) :=
      .fun_sum fun i _ => ((b i).const_mul_left _).congr_left fun _ => mul_comm ..
    have inv : (fun a : Datum k H => (a.l : ℂ)⁻¹) =O[⊤] fun a => a.l⁻¹ := .of_bound' (by simp)
    have : (fun a : Datum k H => star (a.b j.succ) ⬝ᵥ gS a.pt *ᵥ c ∘ .inl) =O[⊤] fun a => (a.l ^ if j = 0 then 2 else 1)⁻¹ := by
      split_ifs with h
      · exact ((inv.pow 2).mul (dot bd_tiny)).congr (fun a => by simp [h, gS, pt, lam, dotProduct_mulVec, vecMul_smul]; field_simp [ne a]) (by simp)
      · exact (inv.mul (dot (bd_flat (Datum.sym_b j.succ).star fun a => a.adapted.p j.succ_ne_zero))).congr
          (by simp [gS, pt, lam, dotProduct_mulVec, vecMul_smul]) (by simp)
    convert Moves.sum univ fun i => moves_basic (d := 2) (false, some i)
      (ρ := fun a : κ × Datum k H => a.2.R * a.2.ratio j)
      ((up (this.mul (bd (Datum.sym_b j.succ) i))).congr_right fun a => by have := a.2.R_pos; unfold ratio; field_simp) using 2
    rename_i a
    simp only [mul_smul, ← smul_sum]; congr 1
    have := a.2.adapted.tau j.succ_ne_zero
    rw [dotProduct_comm, dotProduct] at this
    ext (_ | _) <;> simp [basic, perp, Pi.single_apply, pt, mul_sub, ← mul_assoc, ← sum_mul, tauCovector_eq_tau, this]
  have full (s : Fin (k + 2) → ℂ) : s = (star (a.b 0) ⬝ᵥ s) • a.b 0 + ∑ j : Fin (k + 1), (star (a.b j.succ) ⬝ᵥ s) • a.b j.succ := by
    have : a.bᵀ * a.b.map star = 1 := mul_eq_one_comm.1 (Matrix.ext a.adapted.orth)
    rw [← Fin.sum_univ_succ fun j => (star (a.b j) ⬝ᵥ s) • a.b j]
    conv_lhs => rw [← one_mulVec s, ← this, ← mulVec_mulVec, mulVec_transpose, vecMul_eq_sum]
    rfl
  have full (s : Fin (k + 2) → ℂ) : s = (tau a.x ⬝ᵥ s) • a.x.2.1 + ∑ j : Fin (k + 1), (star (a.b j.succ) ⬝ᵥ s) • a.b j.succ := by
    have p := full a.x.2.1; simp only [a.adapted.p (Fin.succ_ne_zero _), zero_smul, sum_const_zero, add_zero] at p
    have o := congr(tau a.x ⬝ᵥ $p); rw [tau_p a.nat.mem, dotProduct_smul, smul_eq_mul] at o
    have z := congr(tau a.x ⬝ᵥ $(full s)); simp [dotProduct_sum, a.adapted.tau] at z
    refine (full s).trans (congrArg (· + _) ?_)
    rw [p, smul_smul, z]; congr 1; linear_combination star (a.b 0) ⬝ᵥ s * o
  ext (i | i)
  · simpa [basic, perp, per_false, gS, pt, lam, smul_mulVec, tS] using congr($(full (gS a.pt *ᵥ c ∘ .inl)) i)
  · simpa [basic, perp, per_false, sum_vecMul, smul_vecMul, inv_gm a.nat.mem, -Fintype.sum_option] using
      congr(($(sum_w a.x.2.1 ((a.l : ℂ) • (c ∘ .inr) ᵥ* (gm a.x)⁻¹)) ᵥ* gm a.x) i).symm

lemma Graded.words (L : List (Bool × Flat (k + 2))) (F : Finset (Bool × Fin (k + 1))) (h : Graded σ w)
    (z : ∀ q ∉ F, ∀ a, clL false q.1 (Sum.elim (a.2.b q.2.succ) 0) (w a) = 0) :
    (fun a => word a.2.l a.2.x L (w a)) =O[⊤] fun a => (∏ q ∈ F, a.2.ratio q.2) * (a.2.R ^ L.length * σ a) := by
  induction L generalizing F σ w with
  | nil =>
    refine ((IsBigO.finsetProd (s := F) (f := fun _ _ => (1 : ℂ)) (g := fun q (a : κ × Datum k H) => a.2.ratio q.2) fun q _ =>
      isBigO_top.2 ⟨H, fun ⟨_, a⟩ => ?_⟩).mul (h [])).congr (by simp [Tail.word, contr]) (by simp)
    have := a.R_pos; have := one_pos.trans_le a.one
    rw [norm_one, Datum.ratio, Real.norm_of_nonneg (by positivity), ← mul_div_assoc, one_le_div (by positivity)]
    exact (pow_le_pow_right₀ a.one (by split_ifs <;> omega)).trans a.near
  | cons q L p =>
    obtain ⟨f, v, r, s, e⟩ := parts (κ := κ) (H := H) q.2
    have anti (e e' h g) (w : ExteriorFockSpace (Idx (k + 2))) : clL false e h (clL false e' g w) = -clL false e' g (clL false e h w) :=
      eq_neg_of_add_eq_zero_left ((clL_anticomm ..).trans (by simp))
    refine (((p F (r q.1 σ w h) fun j m a => by simp [anti j.1, z j m a]).congr_right fun a => by simp only [List.length_cons]; ring).add
      (IsBigO.fun_sum (s := univ) (A := fun j a => Tail.word a.2.l a.2.x L (clL false q.1 (f j a • Sum.elim (a.2.b j.succ) 0) (w a)))
        fun j _ => ?_)).congr_left fun a => ?_
    · have sm (c : ℂ) (h) (w : ExteriorFockSpace (Idx (k + 2))) : clL false q.1 (c • h) w = tw q.1 c • clL false q.1 h w := clAt_smul ..
      by_cases m : (q.1, j) ∈ F; swap
      · exact (isBigO_zero ..).congr_left fun a => by rw [sm, z _ m a]; simp
      refine (p (F.erase (q.1, j)) (s j q.1 σ w h) fun i o a => ?_).congr_right fun a => by rw [← mul_prod_erase _ _ m, List.length_cons]; ring
      by_cases y : i = (q.1, j)
      · subst y; rw [sm, map_smul, self_eq_neg.1 (anti ..), smul_zero]
      · rw [anti, z i (by simpa [y] using o) a]; simp
    · rw [← map_sum, ← map_add, word_cons, e, clL_apply _ _ (_ + _), clAt_add]; congr 2
      exact (map_sum (AddMonoidHom.mk' _ (clAt_add false q.1 (w a))) _ _).symm

def HasWordCoefficientBounds (σ : κ × Datum k H → ℝ) (w : κ × Datum k H → ExteriorFockSpace (Idx (k + 2))) : Prop :=
  ∀ L, (fun a => word a.2.l a.2.x L (w a)) =O[⊤] fun a => (∏ q : Bool × _, a.2.ratio q.2) * (a.2.R ^ L.length * σ a)

theorem Graded.worded (h : Graded σ w) : HasWordCoefficientBounds σ w := fun L => h.words L univ (by simp)

namespace HasWordCoefficientBounds

theorem zero : HasWordCoefficientBounds σ fun _ => 0 := fun _ => (isBigO_zero ..).congr_left (by simp)

variable (h : HasWordCoefficientBounds σ w)
include h

theorem add (j : HasWordCoefficientBounds σ w') : HasWordCoefficientBounds σ fun a => w a + w' a := fun L => ((h L).add (j L)).congr_left (by simp)

theorem sub (j : HasWordCoefficientBounds σ w') : HasWordCoefficientBounds σ fun a => w a - w' a := fun L => ((h L).sub (j L)).congr_left (by simp)

theorem congr (e : ∀ a, w a = w' a) : HasWordCoefficientBounds σ w' := funext e ▸ h

theorem mono (l : σ =O[⊤] ρ) : HasWordCoefficientBounds ρ w := fun L => (h L).trans ((isBigO_refl ..).mul ((isBigO_refl ..).mul l))

theorem smul {f : κ × Datum k H → ℂ} {g : _ → ℝ} (b : f =O[⊤] g) (e : ∀ a, g a * σ a = ρ a) : HasWordCoefficientBounds ρ fun a => f a • w a :=
  fun L => (b.mul (h L)).congr (by simp) fun a => by rw [← e]; ring

theorem contract {c : κ × Datum k H → Flat (k + 2)} (b : ∀ i, (c · i) =O[⊤] fun _ => (1 : ℝ)) :
    HasWordCoefficientBounds (fun a => a.2.R * σ a) fun a => clAt false false (w a) (per false a.2.l a.2.x (c a)) := fun L =>
  (IsBigO.fun_sum (s := univ) fun i _ => ((b i).mul (h ((false, Pi.single i 1) :: L))).congr_right fun a => by rw [List.length_cons]; ring).congr_left fun a => by
    let F : Flat (k + 2) →ₗ[ℂ] _ := ⟨⟨clAt false false (w a), clAt_add _ _ _⟩, clAt_smul _ _ _⟩
    change _ = (word a.2.l a.2.x L ∘ₗ F ∘ₗ per false a.2.l a.2.x) (c a)
    conv_rhs => rw [pi_eq_sum_univ' (c a)]
    simp only [map_sum, map_smul]; rfl

theorem wedge {v : κ × Datum k H → Flat (k + 2)} (b : ∀ c, (fun a => per false a.2.l a.2.x c ⬝ᵥ v a) =O[⊤] fun _ => (1 : ℝ)) :
    HasWordCoefficientBounds (fun a => σ a / a.2.R) fun a => clAt true false (w a) (v a) := fun L => by
  induction L generalizing σ w with
  | nil => exact (isBigO_zero ..).congr_left (by simp [word, clAt, cl, ExteriorFockSpace.wedge_apply])
  | cons q L p =>
    have one : (fun a => if q.1 = false then tw q.1 (per false a.2.l a.2.x q.2 ⬝ᵥ v a) else 0) =O[⊤] fun _ => (1 : ℝ) :=
      .trans (.of_bound' (.of_forall fun a => by split <;> simp)) (b q.2)
    refine (((one.mul (h L)).congr_right fun a => ?_).sub ((p (σ := fun a => a.2.R * σ a) (w := fun a => clL false q.1 (per false a.2.l a.2.x q.2) (w a))
      fun L => (h (q :: L)).congr_right fun a => by rw [List.length_cons]; ring).congr_right fun a => by rw [List.length_cons]; ring)).congr_left fun a => ?_
    · have := a.2.R_pos; rw [List.length_cons, pow_succ]; field_simp
    · beta_reduce; rw [word_cons, ← clL_apply true _ _ (w a), eq_sub_of_add_eq (clL_anticomm true ..), map_sub, map_smul]; simp [clL_apply]

end HasWordCoefficientBounds

end FormsAsCovers.Summit.Tempered.Leaf
