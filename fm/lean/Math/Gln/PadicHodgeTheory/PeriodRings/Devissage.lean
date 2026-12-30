import Gln.PadicHodgeTheory.PeriodRings.BlockTriangularSplitting

open Polynomial
noncomputable section
namespace PeriodRingTheory

structure Per (p : ℕ) (G B D : Type) [Group G] [TopologicalSpace G] [CommRing B]
    [TopologicalSpace B] [CommRing D] where
  φ : B →+* B
  a : G →* (B →+* B)
  b : G →* (D →+* D)
  j : B →+* D
  τ : G → B
  u : D
  φ_a : ∀ g x, φ (a g x) = a g (φ x)
  j_a : ∀ g x, j (a g x) = b g (j x)
  φ_τ : ∀ g, φ (τ g) = p * τ g
  j_τ : ∀ g, j (τ g) = b g u - u
  τ_mul : ∀ g g', τ (g * g') = τ g + a g (τ g')
  cont_a : ∀ x, Continuous fun g => a g x
  cont_τ : Continuous τ

variable {p : ℕ} {G B D : Type} [Group G] [TopologicalSpace G] [CommRing B]
  [TopologicalSpace B] [CommRing D] (P : Per p G B D) (J : Subgroup G) (h : ℕ)

structure Per.Ext : Prop where
  split : ∀ (a : ℕ) (c : J → B), 0 < a → Continuous c →
    (∀ g g', c (g * g') = c g + P.a g (c g')) → (∀ g, P.φ^[h] (c g) = p ^ a * c g) →
    (∀ i < h, ∃ x, ∀ g : J, P.j (P.φ^[i] (c g)) = P.b g x - x) →
    ∃ y α, P.φ^[h] y = p ^ a * y ∧ p ^ h * P.φ^[h] α = p ^ a * α ∧ (∀ g ∈ J, P.a g α = α) ∧
      ∀ g : J, c g = P.a g y - y + α * P.τ g
  fixed : ∀ (a b : ℕ) y, a ≠ b → p ^ b * P.φ^[h] y = p ^ a * y → (∀ g ∈ J, P.a g y = y) → y = 0
  not_split : ∀ y α, P.φ^[h] α = α → (∀ g ∈ J, P.a g y - y = α * P.τ g) → α = 0

def Per.act (g : G) : B[X] →+* B[X] := eval₂RingHom (C.comp (P.a g)) (X + C (P.τ g))

def blocks {d : ℕ} (s : Fin d → ℕ) (U : Matrix (Fin d) (Fin d) B) : Matrix (Fin d) (Fin d) B :=
  fun j k => if s j = s k then U j k else 0

def Per.fr (i : ℕ) : B[X] →+* B[X] := eval₂RingHom (C.comp (P.φ ^ i)) (C (p ^ i : B) * X)

def Per.ev : B[X] →+* D[X] := eval₂RingHom (C.comp P.j) (X + C P.u)

theorem coeff_shift {S : Type} [CommRing S] (F : B →+* S) (r : S) {f : B[X]} {m : ℕ}
    (hf : ∀ n, m + 1 < n → f.coeff n = 0) : (eval₂RingHom (C.comp F) (X + C r) f).coeff m =
      F (f.coeff m) + (m + 1) * F (f.coeff (m + 1)) * r := by
  have hd : (hasseDeriv m (f.map F)).natDegree ≤ 1 := by
    have := natDegree_le_iff_coeff_eq_zero.2 hf
    have := natDegree_map_le (p := f) (f := F)
    have := natDegree_hasseDeriv_le (f.map F) m
    omega
  rw [coe_eval₂RingHom, ← eval₂_map, ← comp, ← taylor_apply, taylor_coeff,
    eq_X_add_C_of_natDegree_le_one hd]
  simp [hasseDeriv_coeff, add_comm]

theorem coeff_shift_top {S : Type} [CommRing S] (F : B →+* S) (r : S) {f : B[X]} {m : ℕ}
    (hf : ∀ n, m < n → f.coeff n = 0) :
    (eval₂RingHom (C.comp F) (X + C r) f).coeff m = F (f.coeff m) := by
  rw [coeff_shift F r fun n hn => hf n (by omega), hf _ m.lt_succ_self]
  simp

theorem Per.coeff_fr (i m : ℕ) (f : B[X]) :
    (P.fr i f).coeff m = p ^ (m * i) * P.φ^[i] (f.coeff m) := by
  rw [Per.fr, coe_eval₂RingHom, ← eval₂_map, ← comp, comp_C_mul_X_coeff, coeff_map,
    RingHom.coe_pow, ← pow_mul, mul_comm, mul_comm i]

theorem Per.fr_act (i : ℕ) (g : G) (f : B[X]) : P.fr i (P.act g f) = P.act g (P.fr i f) := by
  have h1 : ∀ x, P.φ^[i] (P.a g x) = P.a g (P.φ^[i] x) :=
    Function.Commute.iterate_left (P.φ_a g) i
  have h2 : P.φ^[i] (P.τ g) = p ^ i * P.τ g := by
    induction i with
    | zero => simp
    | succ i ih =>
      rw [Function.iterate_succ_apply', ih (Function.Commute.iterate_left (P.φ_a g) i), map_mul,
        P.φ_τ, map_pow, map_natCast, pow_succ, mul_assoc]
  exact RingHom.congr_fun (ringHom_ext (f := (P.fr i).comp (P.act g))
    (g := (P.act g).comp (P.fr i)) (by simp [Per.act, Per.fr, h1])
    (by simp [Per.act, Per.fr, h2, mul_add, eval₂_pow])) f

theorem Per.ev_act' (g : G) (f : B[X]) : P.ev (P.act g f) = (P.ev f).map (P.b g) :=
  RingHom.congr_fun (ringHom_ext (f := P.ev.comp (P.act g))
    (g := (mapRingHom (P.b g)).comp P.ev) (by simp [Per.act, Per.ev, P.j_a])
    (by simp [Per.act, Per.ev, P.j_τ])) f

theorem Per.act_mul (g g' : G) (f : B[X]) : P.act (g * g') f = P.act g (P.act g' f) :=
  RingHom.congr_fun (ringHom_ext (f := P.act (g * g')) (g := (P.act g).comp (P.act g'))
    (by simp [Per.act]) (by simp [Per.act, P.τ_mul, add_assoc])) f

theorem Per.continuous_act [IsTopologicalRing B] (f : B[X]) (m : ℕ) :
    Continuous fun g => (P.act g f).coeff m := by
  induction f using Polynomial.induction_on' with
  | add f f' hf hf' => simpa using hf.fun_add hf'
  | monomial n x =>
    have := P.cont_a x
    have := P.cont_τ
    simp only [Per.act, coe_eval₂RingHom, eval₂_monomial, RingHom.comp_apply, coeff_C_mul,
      coeff_X_add_C_pow]
    fun_prop

variable {P J h}

theorem Per.Ext.poly_fixed [Algebra ℚ B] (hp : p ≠ 0) (hE : P.Ext J h) {a b : ℕ} (hab : a ≠ b)
    {f : B[X]} (hφ : p ^ b * P.fr h f = p ^ a * f) (hf : ∀ g ∈ J, P.act g f = f) : f = 0 := by
  have unit : ∀ n : ℕ, n ≠ 0 → IsUnit (n : B) := fun n hn => by
    simpa using (IsUnit.mk0 (n : ℚ) (by simpa)).map (algebraMap ℚ B)
  have hd : ∀ n, f.natDegree < n → f.coeff n = 0 := fun n => coeff_eq_zero_of_natDegree_lt
  have e := congrArg (coeff · f.natDegree) hφ
  simp only [← C_eq_natCast, ← C_pow, coeff_C_mul, P.coeff_fr, ← mul_assoc, ← pow_add] at e
  rw [← leadingCoeff_eq_zero, leadingCoeff]
  by_cases hs : a = b + f.natDegree * h
  · obtain ⟨m, hm⟩ := Nat.exists_eq_succ_of_ne_zero (n := f.natDegree) (by rintro e; simp_all)
    rw [← hs, ((unit p hp).pow _).mul_right_inj] at e
    have top : ∀ g ∈ J, P.a g (f.coeff (m + 1)) = f.coeff (m + 1) := fun g hg =>
      (coeff_shift_top _ _ fun n hn => hd n (by omega)).symm.trans (congrArg (coeff · _) (hf g hg))
    rw [hm] at e ⊢
    have := hE.not_split (f.coeff m) (-((m + 1 : ℕ) * f.coeff (m + 1)))
      (by rw [← RingHom.coe_pow] at e ⊢; rw [map_neg, map_mul, map_natCast, e]) fun g hg => by
        have := congrArg (coeff · m) (hf g hg)
        simp only [Per.act] at this
        rw [coeff_shift _ _ fun n hn => hd n (by omega), top g hg] at this
        push_cast
        linear_combination this
    exact (unit _ m.succ_ne_zero).mul_right_eq_zero.1 (neg_eq_zero.1 this)
  · exact hE.fixed _ _ _ hs e fun g hg =>
      (coeff_shift_top _ _ hd).symm.trans (congrArg (coeff · _) (hf g hg))

theorem Per.Ext.poly_split [IsTopologicalRing B] [Algebra ℚ B] (hp : p ≠ 0) (hE : P.Ext J h)
    {a b : ℕ} (n : ℕ) (c : J → B[X]) (hc : ∀ m, Continuous fun g => (c g).coeff m)
    (hmul : ∀ g g', c (g * g') = c g + P.act g (c g'))
    (hφ : ∀ g, p ^ b * P.fr h (c g) = p ^ a * c g)
    (hdR : ∀ i < h, ∃ x : D[X], ∀ g : J, P.ev (P.fr i (c g)) = x.map (P.b g) - x)
    (hd : ∀ g m, n ≤ m ∨ a ≤ b + m * h → (c g).coeff m = 0) :
    ∃ y : B[X], p ^ b * P.fr h y = p ^ a * y ∧ (∀ m, a < b + m * h → y.coeff m = 0) ∧
      ∀ g : J, c g = P.act g y - y := by
  have unit : ∀ n : ℕ, n ≠ 0 → IsUnit (n : B) := fun n hn => by
    simpa using (IsUnit.mk0 (n : ℚ) (by simpa)).map (algebraMap ℚ B)
  induction n generalizing c with
  | zero => exact ⟨0, by simp, by simp, fun g => by ext m; simp [hd]⟩
  | succ n ih =>
    by_cases hn : a ≤ b + n * h
    · refine ih c hc hmul hφ hdR fun g m hm => hd g m ?_
      rcases eq_or_ne m n with rfl | _ <;> omega
    obtain ⟨e, rfl⟩ := Nat.exists_eq_add_of_le (not_le.1 hn).le
    have hz : ∀ g m, n < m → (c g).coeff m = 0 := fun g m hm => hd g m (.inl hm)
    obtain ⟨y, α, hy, hα, hfix, hsplit⟩ := hE.split e (fun g => (c g).coeff n) (by omega) (hc n)
      (fun g g' => by rw [hmul, coeff_add, Per.act, coeff_shift_top _ _ (hz g')])
      (fun g => by
        have := congrArg (coeff · n) (hφ g)
        simp only [← C_eq_natCast, ← C_pow, coeff_C_mul, P.coeff_fr, pow_add, mul_assoc] at this
        simpa [((unit p hp).pow _).mul_right_inj] using this)
      fun i hi => by
        obtain ⟨x, hx⟩ := hdR i hi
        obtain ⟨z, hz'⟩ := (((unit p hp).map P.j).pow (n * i)).exists_right_inv
        rw [map_natCast] at hz'
        refine ⟨z * x.coeff n, fun g => ?_⟩
        have e1 := congrArg (coeff · n) (hx g)
        simp only [Per.ev] at e1
        rw [coeff_shift_top _ _ fun m hm => by simp [P.coeff_fr, hz g m hm]] at e1
        simp only [P.coeff_fr, map_mul, map_pow, map_natCast, coeff_sub, coeff_map] at e1
        have e2 := congrArg (P.b g) hz'
        rw [map_mul, map_pow, map_natCast, map_one] at e2
        have e3 : P.b g z = z := by linear_combination z * e2 - P.b g z * hz'
        rw [map_mul, e3]
        linear_combination z * e1 - P.j (P.φ^[i] ((c g).coeff n)) * hz'
    obtain ⟨β, rfl⟩ := (unit _ n.succ_ne_zero).dvd (a := α)
    have hβ : p ^ h * P.φ^[h] β = p ^ e * β := by
      apply (unit _ n.succ_ne_zero).mul_left_cancel
      rw [← RingHom.coe_pow] at hα ⊢
      rw [map_mul, map_natCast] at hα
      linear_combination hα
    have hβ' : ∀ g ∈ J, P.a g β = β := fun g hg =>
      (unit _ n.succ_ne_zero).mul_left_cancel (by simpa only [map_mul, map_natCast] using hfix g hg)
    set f : B[X] := monomial n y + monomial (n + 1) β with hf
    have hf1 : ∀ m, n + 1 < m → f.coeff m = 0 := fun m hm => by
      simp [hf, coeff_monomial, show n ≠ m by omega, hm.ne]
    have hfφ : p ^ b * P.fr h f = p ^ (b + n * h + e) * f := by
      ext m
      simp only [← C_eq_natCast, ← C_pow, coeff_C_mul, P.coeff_fr, hf, coeff_add, coeff_monomial]
      split_ifs with h1 h2 h2
      · omega
      · subst h1
        rw [add_zero, hy]
        ring
      · subst h2
        rw [zero_add]
        linear_combination (p : B) ^ (b + n * h) * hβ
      · simp
    obtain ⟨y', h1, h2, h3⟩ := ih (fun g => c g - (P.act g f - f))
      (fun m => by
        simpa using (hc m).fun_sub (((P.continuous_act f m).comp' continuous_subtype_val).fun_sub
          continuous_const))
      (fun g g' => by simp only [hmul, Subgroup.coe_mul, P.act_mul, map_sub]; ring)
      (fun g => by
        have := congrArg (P.act g) hfφ
        simp only [map_sub, P.fr_act, map_mul, map_pow, map_natCast] at this ⊢
        linear_combination hφ g - this + hfφ)
      (fun i hi => (hdR i hi).imp' (· - P.ev (P.fr i f)) fun x hx g => by
        simp only [map_sub, hx, P.fr_act, P.ev_act', Polynomial.map_sub]; ring)
      fun g m hm => by
        have hm : n ≤ m := by
          by_contra! hlt
          have := Nat.mul_le_mul_right h hlt.le
          omega
        simp only [coeff_sub, Per.act]
        rw [coeff_shift _ _ fun k hk => hf1 k (by omega)]
        rcases hm.eq_or_lt with rfl | hm
        · simp [hf, coeff_monomial, hsplit, hβ' g g.2]
          ring
        · rw [hz g m hm, hf1 (m + 1) (by omega)]
          simp [hf, coeff_monomial, hm.ne, apply_ite (P.a g), hβ' g g.2]
    refine ⟨y' + f, by rw [map_add]; linear_combination h1 + hfφ, fun m hm => ?_, fun g => ?_⟩
    · simp only [coeff_add, h2 m hm, hf, coeff_monomial]
      split_ifs with k1 k2 k2
      · omega
      · subst k1
        omega
      · subst k2
        simpa using hE.fixed e h β (by rintro rfl; simp [add_mul] at hm; omega) hβ hβ'
      · simp
    · rw [map_add]
      linear_combination h3 g

section
variable {S : Type} [CommRing S] {d : ℕ} {s : Fin d → ℕ}

theorem blocks_mul {A A' : Matrix (Fin d) (Fin d) S} (hA : A.BlockTriangular s)
    (hA' : A'.BlockTriangular s) : blocks s (A * A') = blocks s A * blocks s A' := by
  ext j k
  simp only [blocks, Matrix.mul_apply]
  split_ifs with e
  · refine Finset.sum_congr rfl fun l _ => ?_
    rcases lt_trichotomy (s l) (s j) with h | h | h
    · simp [hA h]
    · simp [h, e]
    · simp [hA' (e ▸ h)]
  · refine (Finset.sum_eq_zero fun l _ => ?_).symm
    split_ifs <;> first | omega | simp

theorem sum_unipotent {A : Matrix (Fin d) (Fin d) B} (hA : A.BlockTriangular s)
    (h1 : blocks s A = 1) (F : B →+* S) {w : Fin d → S} {l : Fin d} (hw : ∀ m, s l < s m → w m = 0) :
    ∑ m, F (A l m) * w m = w l := by
  have e : ∀ m, s l = s m → A l m = if l = m then 1 else 0 := fun m hm => by
    simpa [blocks, hm, Matrix.one_apply] using congrFun₂ h1 l m
  rw [Finset.sum_eq_single l (fun m _ hm => ?_) (by simp), e l rfl, if_pos rfl, map_one, one_mul]
  rcases lt_trichotomy (s m) (s l) with h | h | h
  · simp [hA h]
  · simp [e m h.symm, hm.symm]
  · simp [hw m h]

theorem sum_eigen (F : S →+* S) {A w : Fin d → S} {a b : ℕ}
    (hA : ∀ m, p ^ a * F (A m) = p ^ s m * A m) (hw : ∀ m, p ^ s m * F (w m) = p ^ b * w m) :
    p ^ a * F (∑ m, A m * w m) = p ^ b * ∑ m, A m * w m := by
  simp only [map_sum, Finset.mul_sum, map_mul]
  exact Finset.sum_congr rfl fun m _ => by linear_combination F (w m) * hA m + A m * hw m

open Matrix in
theorem exists_invariant_lift {ι : Type} (β : ι → S →+* S) (U : ι → Matrix (Fin d) (Fin d) S)
    {W : Matrix (Fin d) (Fin d) S} (hW : W.BlockTriangular s) (hu : IsUnit W.det)
    (hU : ∀ g, U g * W.map (β g) = W) (v : Fin d → S) (σ : ℕ)
    (hv : ∀ g l, σ < s l → ∑ m, U g l m * β g (v m) = v l) :
    ∃ v' : Fin d → S, (∀ g l, ∑ m, U g l m * β g (v' m) = v' l) ∧ ∀ l, σ < s l → v' l = v l := by
  have tri : ∀ M : Matrix (Fin d) (Fin d) S, M.BlockTriangular s → ∀ x y : Fin d → S,
      (∀ l, σ < s l → x l = y l) → ∀ l, σ < s l → (M *ᵥ x) l = (M *ᵥ y) l :=
    fun M hM x y h l hl => by
      simp only [mulVec, dotProduct]
      refine Finset.sum_congr rfl fun m _ => ?_
      by_cases hm : σ < s m
      · rw [h m hm]
      · simp [hM (show s m < s l by omega)]
  have act : ∀ g w, U g *ᵥ (β g ∘ (W *ᵥ w)) = W *ᵥ (β g ∘ w) := fun g w => by
    rw [show β g ∘ (W *ᵥ w) = W.map (β g) *ᵥ (β g ∘ w) from funext fun l =>
      RingHom.map_mulVec _ _ _ l, mulVec_mulVec, hU]
  have := W.invertibleOfIsUnitDet hu
  obtain ⟨w, rfl⟩ : ∃ w, v = W *ᵥ w := ⟨W⁻¹ *ᵥ v, by simp⟩
  have hw : ∀ g l, σ < s l → β g (w l) = w l := fun g l hl => by
    simpa using tri _ (blockTriangular_inv_of_blockTriangular hW) _ _
      (fun l hl => (congrFun (act g w) l).symm.trans (hv g l hl)) l hl
  refine ⟨W *ᵥ fun l => if σ < s l then w l else 0, fun g l => ?_,
    tri W hW _ _ fun l hl => if_pos hl⟩
  refine (congrFun (act g _) l).trans (congrArg (fun x => (W *ᵥ x) l) (funext fun m => ?_))
  by_cases hm : σ < s m <;> simp [hm, hw g m]

end

variable (P J h)

theorem Per.devissage [IsTopologicalRing B] [Algebra ℚ B] [IsLocalRing D] (hp : p ≠ 0)
    (hh : 0 < h) (hE : P.Ext J h) {d : ℕ} (s : Fin d → ℕ) (U : G → Matrix (Fin d) (Fin d) B)
    (hc : Continuous U) (hmul : ∀ g g', U (g * g') = U g * (U g').map (P.a g))
    (htri : ∀ g, (U g).BlockTriangular s)
    (hφ : ∀ g j k, p ^ s j * P.φ^[h] (U g j k) = p ^ s k * U g j k)
    (hJ : ∀ g ∈ J, blocks s (U g) = 1)
    (hdR : ∀ i < h, ∃ W : Matrix (Fin d) (Fin d) D, IsUnit W.det ∧
      ∀ g, (U g).map (fun x => P.j (P.φ^[i] x)) * W.map (P.b g) = W) :
    ∃ Y : Matrix (Fin d) (Fin d) B[X], IsUnit Y.det ∧ ∀ g, (∀ x ∈ J, g⁻¹ * x * g ∈ J) →
      (U g).map C * Y.map (P.act g) = Y * (blocks s (U g)).map C := by
  have eU : ∀ g j k, p ^ s j * P.fr h (C (U g j k)) = p ^ s k * C (U g j k) := fun g j k => by
    simpa [Per.fr] using congrArg C (hφ g j k)
  have eA : ∀ g (f : B[X]) (a b : ℕ), p ^ a * P.fr h f = p ^ b * f →
      p ^ a * P.fr h (P.act g f) = p ^ b * P.act g f := fun g f a b e => by
    simpa only [map_mul, map_pow, map_natCast, P.fr_act] using congrArg (P.act g) e
  have cocycle : ∀ g g' l (v : Fin d → B[X]), ∑ m, C (U (g * g') l m) * P.act (g * g') (v m) =
      ∑ m, C (U g l m) * P.act g (∑ n, C (U g' m n) * P.act g' (v n)) := fun g g' l v => by
    simp only [hmul, Matrix.mul_apply, map_sum, map_mul, Finset.sum_mul, Finset.mul_sum, P.act_mul]
    rw [Finset.sum_comm]
    simp [Per.act, mul_assoc]
  have col : ∀ k n, ∃ v : Fin d → B[X], (∀ l, p ^ s l * P.fr h (v l) = p ^ s k * v l) ∧
      (∀ l m, s k < s l + m * h → (v l).coeff m = 0) ∧
      (∀ l, s l = s k → v l = if l = k then 1 else 0) ∧ (∀ l, s l + n < s k → v l = 0) ∧
      ∀ g ∈ J, ∀ l, s k ≤ s l + n → ∑ m, C (U g l m) * P.act g (v m) = v l := by
    intro k n
    induction n with
    | zero =>
      refine ⟨fun l => if l = k then 1 else 0, fun l => ?_, fun l m hm => ?_, fun _ _ => rfl,
        fun l hl => if_neg (by rintro rfl; omega), fun g hg l hl => ?_⟩
      · by_cases e : l = k <;> simp [e]
      · by_cases e : l = k
        · simp [e, coeff_one, show m ≠ 0 by rintro rfl; simp [e] at hm]
        · simp [e]
      · rw [sum_unipotent (htri g) (hJ g hg) C fun m hm => by simp [show m ≠ k by rintro rfl; omega]]
        by_cases e : l = k <;> simp [e]
    | succ n ih =>
      obtain ⟨v, h1, h2, h3, h4, h5⟩ := ih
      have : ∀ l, ∃ y : B[X], p ^ s l * P.fr h y = p ^ s k * y ∧
          (∀ m, s k < s l + m * h → y.coeff m = 0) ∧ (s l + n + 1 ≠ s k → y = 0) ∧
          (s l + n + 1 = s k →
            ∀ g : J, ∑ m, C (U g l m) * P.act g (v m) - v l = P.act g y - y) := by
        intro l
        by_cases hl : s l + n + 1 = s k
        swap
        · exact ⟨0, by simp, by simp, by simp, by simp [hl]⟩
        simp only [hl, ne_eq, not_true, false_imp_iff, true_and, true_imp_iff]
        refine hE.poly_split hp (s k) _ (fun m => ?_) (fun g g' => ?_) (fun g => ?_)
          (fun i hi => ?_) fun g m hm => ?_
        · simp only [coeff_sub, finsetSum_coeff, coeff_C_mul]
          refine (continuous_finsetSum _ fun j _ => Continuous.mul ?_ ?_).fun_sub continuous_const
          · exact (hc.comp continuous_subtype_val).matrix_elem l j
          · exact (P.continuous_act _ m).comp continuous_subtype_val
        · rw [Subgroup.coe_mul, cocycle, ← sum_unipotent (htri g) (hJ g g.2) C (l := l)
            (w := fun m => P.act g (∑ n, C (U g' m n) * P.act g' (v n) - v m))
            fun m hm => by rw [h5 g' g'.2 m (by omega), sub_self, map_zero]]
          simp only [map_sub, mul_sub, Finset.sum_sub_distrib]
          ring
        · rw [map_sub, mul_sub, mul_sub, h1, sum_eigen _ (eU g l) fun m => eA g _ _ _ (h1 m)]
        · obtain ⟨W, hW, hUW⟩ := hdR i hi
          obtain ⟨W', htr, hW', hUW'⟩ := exists_blockTriangular s W hW
          let F := (C.comp P.j).comp (P.φ ^ i)
          have eF : ∀ (g : G) l, P.ev (P.fr i (∑ m, C (U g l m) * P.act g (v m))) =
              ∑ m, F (U g l m) * (P.ev (P.fr i (v m))).map (P.b g) := fun g l => by
            simp only [map_sum, map_mul, P.fr_act, P.ev_act']
            simp [F, Per.fr, Per.ev]
          obtain ⟨v', i1, i2⟩ := exists_invariant_lift (s := s)
            (fun g : J => mapRingHom (P.b g)) (fun g => (U g).map F) (W := W'.map C)
            (htr.map C) (by simpa [RingHom.map_det] using hW'.map C)
            (fun g => by
              have := hUW' _ _ ((htri g).map (P.j.comp (P.φ ^ i))) (hUW g)
              ext j l : 1
              simpa [Matrix.mul_apply, F] using congrArg C (congrFun₂ this j l))
            (fun m => P.ev (P.fr i (v m))) (s l) fun g m hm =>
              (eF g m).symm.trans (by rw [h5 g g.2 m (by omega)])
          refine ⟨P.ev (P.fr i (v l)) - v' l, fun g => ?_⟩
          have e1 := i1 g l
          rw [map_sub, map_sub, eF, ← sum_unipotent (htri g) (hJ g g.2) F (l := l)
            (w := fun m => (P.ev (P.fr i (v m)) - v' m).map (P.b g)) fun m hm => by simp [i2 m hm]]
          simp only [Polynomial.map_sub, mul_sub, Finset.sum_sub_distrib, Matrix.map_apply,
            coe_mapRingHom] at e1 ⊢
          linear_combination e1
        · have hm : s k ≤ s l + m * h := hm.elim (fun e => by nlinarith) id
          rw [h4 l (by omega), sub_zero, finsetSum_coeff]
          refine Finset.sum_eq_zero fun j _ => ?_
          by_cases hj : s l < s j
          · rw [coeff_C_mul, Per.act, coeff_shift_top _ _ fun n hn => h2 j n (by nlinarith),
              h2 j m (by omega), map_zero, mul_zero]
          · simp [h4 j (by omega)]
      choose y y1 y2 y3 y4 using this
      refine ⟨fun l => v l - y l, fun l => ?_, fun l m hm => by simp [h2 l m hm, y2 l m hm],
        fun l hl => by simp [h3 l hl, y3 l (by omega)],
        fun l hl => by simp [h4 l (by omega), y3 l (by omega)], fun g hg l hl => ?_⟩
      · rw [map_sub]
        linear_combination h1 l - y1 l
      · simp only [map_sub, mul_sub, Finset.sum_sub_distrib]
        rw [sum_unipotent (htri g) (hJ g hg) C (w := fun m => P.act g (y m))
          fun m hm => by simp [y3 m (by omega)]]
        by_cases e : s l + n + 1 = s k
        · linear_combination y4 l e ⟨g, hg⟩
        · simp [y3 l e, h5 g hg l (by omega)]
  choose v h1 h2 h3 _ h5 using fun k => col k (s k)
  have tri : (Matrix.of fun l k => v k l).BlockTriangular s := fun l k e =>
    Polynomial.ext fun m => h2 k l m (by omega)
  have uni : blocks s (Matrix.of fun l k => v k l) = 1 := by
    ext l k : 1
    by_cases e : s l = s k
    · simp [blocks, e, h3 k l e, Matrix.one_apply]
    · simp [blocks, e, Matrix.one_apply_ne (ne_of_apply_ne s e)]
  refine ⟨.of fun l k => v k l, ?_, fun g hg => ?_⟩
  · rw [tri.det, IsUnit.prod_iff]
    intro a _
    suffices e : Matrix.toSquareBlock _ s a = 1 by rw [e, Matrix.det_one]; exact isUnit_one
    ext l k : 1
    simpa [blocks, l.2, k.2, Matrix.one_apply, Subtype.ext_iff, Matrix.toSquareBlock_def] using congrFun₂ uni l k
  have conj : ∀ x, x * g = g * (g⁻¹ * x * g) := fun x => by group
  have bfix : ∀ x ∈ J, ∀ j k, P.a x (blocks s (U g) j k) = blocks s (U g) j k := by
    intro x hx j k
    have bm : ∀ a b, blocks s (U (a * b)) = blocks s (U a) * (blocks s (U b)).map (P.a a) := by
      intro a b
      rw [hmul, blocks_mul (htri a) ((htri b).map _)]
      congr 1
      ext
      simp [blocks, apply_ite (P.a a)]
    have := bm x g
    rw [conj, bm, hJ x hx, hJ _ (hg x hx), Matrix.map_one _ (map_zero _) (map_one _), mul_one,
      one_mul] at this
    exact (congrFun₂ this j k).symm
  rw [← sub_eq_zero]
  set Z := (U g).map C * (Matrix.of fun l k => v k l).map (P.act g) -
    (Matrix.of fun l k => v k l) * (blocks s (U g)).map C with hZ
  have eZ : ∀ l k, Z l k = ∑ m, C (U g l m) * P.act g (v k m) -
      ∑ m, v m l * C (blocks s (U g) m k) := fun _ _ => rfl
  have inv : ∀ x ∈ J, ∀ l k, ∑ m, C (U x l m) * P.act x (Z m k) = Z l k := fun x hx l k => by
    simp only [eZ, map_sub, mul_sub, Finset.sum_sub_distrib]
    rw [← cocycle, conj, cocycle]
    simp only [h5 k _ (hg x hx) _ le_add_self, map_sum, map_mul, Finset.mul_sum, ← mul_assoc]
    rw [Finset.sum_comm]
    simp only [← Finset.sum_mul, show ∀ b, P.act x (C b) = C (P.a x b) by simp [Per.act],
      bfix x hx, h5 _ x hx _ le_add_self]
  have key : ∀ n l k, s k ≤ s l + n → Z l k = 0 := by
    intro n
    induction n with
    | zero =>
      intro l k e
      have btri : (blocks s (U g)).BlockTriangular s := fun j k e => if_neg e.ne'
      have t1 := (htri g).map C |>.mul (tri.map (P.act g))
      have t2 := tri.mul (btri.map C)
      rcases (show s k ≤ s l from e).eq_or_lt with e | e
      · have b1 := congrFun₂ (blocks_mul ((htri g).map C) (tri.map (P.act g))) l k
        have b2 := congrFun₂ (blocks_mul tri (btri.map C)) l k
        have uni' : blocks s ((Matrix.of fun l k => v k l).map (P.act g)) = 1 := by
          ext l k : 1
          simpa [blocks, apply_ite (P.act g), Matrix.one_apply] using
            congrArg (P.act g) (congrFun₂ uni l k)
        rw [uni', mul_one] at b1
        rw [uni, one_mul] at b2
        simp only [blocks, e, if_true, Matrix.map_apply] at b1 b2
        rw [hZ, Matrix.sub_apply]
        simp only [blocks, b1, b2, sub_self]
      · rw [hZ, Matrix.sub_apply, t1 e, t2 e, sub_self]
    | succ n ih =>
      intro l k e
      by_cases e' : s k ≤ s l + n
      · exact ih l k e'
      refine hE.poly_fixed hp (a := s k) (b := s l) (by omega) ?_ fun x hx => ?_
      · rw [eZ, map_sub, mul_sub, mul_sub, sum_eigen _ (eU g l) fun m => eA g _ _ _ (h1 k m),
          sum_eigen _ (fun m => h1 m l) fun m => ?_]
        simp only [blocks]
        split_ifs
        · exact eU g m k
        · simp
      · exact (sum_unipotent (htri x) (hJ x hx) C (w := fun m => P.act x (Z m k))
          fun m hm => by rw [ih m k (by omega), map_zero]).symm.trans (inv x hx l k)
  ext l k : 1
  exact key _ l k le_add_self

end PeriodRingTheory
