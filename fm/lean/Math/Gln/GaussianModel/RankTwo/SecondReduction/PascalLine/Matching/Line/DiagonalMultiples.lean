import Gln.GaussianModel.RankTwo.Points.Grid.Action.KroneckerProduct
import Gln.GaussianModel.RankTwo.SecondReduction.PascalLine.Intrinsic.PolynomialTerms
import Gln.GaussianModel.RankTwo.Planes.Matrices.Main

noncomputable section
namespace RankTwoForms.Integers.Pascal.Matching
open GaussianFoundations Maass Planes Intrinsic Lin.Sub Filter Polynomial Finset
open GaussianFoundations.Motives (Qbar)
open scoped Kronecker
variable {τ : Scale} {L : Lin} [World L] {W : AllFields τ L} {Q Q' : Width τ} {κ κ' : Type} [Finite κ] [Finite κ']

def tensSpace {ι ι' : τ → Type} (A : Space Q ι κ) (B : Space Q' ι' κ') : Space (Q.mul Q') (fun i => ι i × ι' i) (κ × κ') where
  emb i u := (((A.emb i u.1).1, (B.emb i u.2).1), (Q.split Q' i).symm ((A.emb i u.1).2, (B.emb i u.2).2))
  inj := (A.inj.and B.inj).mono fun _ h _ _ e => by
    simp only [Prod.mk.injEq, Equiv.apply_eq_iff_eq] at e
    exact Prod.ext (h.1 (Prod.ext e.1.1 e.2.1)) (h.2 (Prod.ext e.1.2 e.2.2))

variable (W Q Q') in
structure Pair where
  F : Frame W Q
  F' : Frame W Q'
  H : Frame W (Q.mul Q')
  apart : Disjoint F.sites F'.sites
  act_eq (a b) : Entries Adm a → Entries Adm b → (H.act fun i => (a i ⊗ₖ b i).submatrix (Q.split Q' i) (Q.split Q' i)) = F.act a * F'.act b

@[simps] def coeffs (n n' : ℕ) : Qbar[X][X] →ₗ[Qbar] Fin n × Fin n' → Qbar where
  toFun f u := (f.coeff u.1).coeff u.2
  map_add' _ _ := by ext; simp
  map_smul' _ _ := by ext; simp

theorem exists_powers [Q.Linear] (F : Frame W Q) (b : Qbar) {k n ε v} (r : Q.Ratio k ε) (r' : Q.Ratio n v) (l : ε ≤ v) : ∃ T, IsOper Adm T ∧
    (∀ x, F.oper κ κ T x ∈ F.kernel κ v b ε) ∧ ∀ i j, k i ≤ j → j < n i → T i (X ^ j) = (X - C b) ^ j := by
  have c := (IsOper.cut (R := Adm) n).sub (.cut k)
  have a := IsOper.affine (τ := τ) (.adm 1) (.adm (-b))
  refine ⟨_, a.comp c, fun x => ?_, fun i j p q => ?_⟩
  · rw [← F.oper_oper a c fun _ _ => (degree_sub_le ..).trans (max_le degree_modByMonic_le_left degree_modByMonic_le_left), F.oper_sub (.cut n) (.cut k)]
    change F.affine κ 1 (-b) ((F.rem κ _ - F.rem κ _) x) ∈ _
    rw [F.rem_X_pow r, F.rem_X_pow r']
    refine mem_inf.2 ⟨F.affine_mem_polys (.adm _) (.adm _) (IsMonic.X_pow (R := Adm) r').nonneg ?_, ?_⟩
    · simp [F.mem_polys, F.cut_cut, l]
    · simp [F.jet_eq (.adm b), F.affine_affine, F.cut_cut, l]
  · rw [cut_eq_self (by simpa), (modByMonic_eq_zero_iff_dvd (monic_X_pow _)).2 (pow_dvd_pow _ p)]; simp [sub_eq_add_neg]

def triangle (a w : ℕ) : Finset (ℕ × ℕ) := {u ∈ range w ×ˢ range w | a ≤ u.1 ∧ u.1 + u.2 < w}

@[simp] theorem mem_triangle {a w u} : u ∈ triangle a w ↔ a ≤ u.1 ∧ u.1 + u.2 < w := by simp [triangle]; omega

theorem card_triangle (a w) : (#(triangle a w) : ℝ) = (w - a : ℕ) * ((w - a : ℕ) + 1) / 2 := by
  rw [show #(triangle a w) = #((range (w - a)).sigma fun k => range (k + 1)) from
    card_nbij' (fun u => ⟨u.1 + u.2 - a, u.2⟩) (fun u => (u.1 + a - u.2, u.2)) (fun _ => by simp; omega) (fun _ => by simp; omega)
      (fun ⟨_, _⟩ => by simp; omega) fun ⟨_, _⟩ => by simp; omega, card_sigma]
  induction w - a with
  | zero => simp
  | succ n h => rw [sum_range_succ, Nat.cast_add, h]; simp; ring

theorem independent_mon {a w n n'} (l : w ≤ n) (l' : w ≤ n') : LinearIndependent Qbar fun u : triangle a w => coeffs n n' (mon 1 0 0 u.1.1 u.1.2) := by
  refine Fintype.linearIndependent_iff.2 fun g e u => ?_
  have m : ∑ u, g u • mon (1 : Qbar) 0 0 u.1.1 u.1.2 ∈ terms (0 : Qbar) 0 0 (· < n ∧ · < n') := sum_mem fun u _ => Submodule.smul_mem _ _ fun i j h =>
    mon_mem_terms _ _ i j fun k => h (by have := mem_triangle.1 u.2; have := k.2.1; omega)
  have z : ∑ u, g u • mon (1 : Qbar) 0 0 u.1.1 u.1.2 = 0 := by
    ext i j : 2
    by_cases h : i < n ∧ j < n'
    · simpa using congrFun e (⟨i, h.1⟩, ⟨j, h.2⟩)
    · simpa [Intrinsic.term] using m i j h
  have := congrArg (Intrinsic.term 1 0 0 · u.1.1 u.1.2) z
  simp only [Intrinsic.term, map_sum, map_smul, finsetSum_coeff, coeff_smul] at this
  rw [sum_eq_single u] at this
  · simpa [mon, taylor_apply, -map_pow] using this
  · intro v _ n
    have : u.1.1 ≠ v.1.1 ∨ u.1.2 ≠ v.1.2 := by grind
    by_cases u.1.1 = v.1.1 <;> simp_all [mon, taylor_apply, -map_pow]
  · simp

theorem coeff_mon (i j k l) : ((mon (1 : Qbar) 0 0 i j).coeff k).coeff l = if l = j + (i - k) then (-1 : Qbar) ^ (i - k) * i.choose k else 0 := by
  rw [← coeff_C_mul_X_pow, mon, coeff_C_mul, sub_eq_add_neg X (C (_ + _)), ← C_neg, coeff_X_add_C_pow, neg_pow]
  congr 1; simp; ring

namespace Pair
variable (P : Pair W Q Q') {Y Y' : τ → Submodule Qbar Qbar[X][X]} {Z Z' : L.Sub (κ × κ')}

theorem op_mem {ι ι' : τ → Type} [∀ i, Fintype (ι i)] [∀ i, Fintype (ι' i)] (A : Space Q ι κ) (B : Space Q' ι' κ') {a b} (p : Entries Adm a) (q : Entries Adm b) (x) :
    P.H.op (tensSpace A B) (tensSpace A B) (fun i => a i ⊗ₖ b i) x ∈ (P.F.op A A a).range.tens (P.F'.op B B b).range := by
  have := Fintype.ofFinite κ; have := Fintype.ofFinite κ'
  have e (k l) : Space.part (tensSpace A B) (tensSpace A B) (fun i => a i ⊗ₖ b i) k l =
      fun i => (A.part A a k.1 l.1 i ⊗ₖ B.part B b k.2 l.2 i).submatrix (Q.split Q' i) (Q.split Q' i) := by
    have m (i) : (tensSpace A B).mat i = (A.mat i ⊗ₖ B.mat i).submatrix (fun u => ((u.1.1, (Q.split Q' i u.2).1), u.1.2, (Q.split Q' i u.2).2)) id := by
      ext u v : 1; simp [Space.mat, tensSpace, Prod.ext_iff, Equiv.eq_symm_apply]; grind
    ext i u v : 2
    have h := Matrix.mul_kronecker_mul (A.mat i * a i) (A.mat i).transpose (B.mat i * b i) (B.mat i).transpose
    rw [Matrix.mul_kronecker_mul (A.mat i)] at h
    simp only [Space.part_eq, m]
    exact (congrFun₂ h ((k.1, _), k.2, _) ((l.1, _), l.2, _)).symm
  have : P.H.op (tensSpace A B) (tensSpace A B) (fun i => a i ⊗ₖ b i) x = (P.F.op A A a).left κ' ((P.F'.op B B b).right κ x) := by
    ext k
    simp only [Acts.op_apply, e, P.act_eq _ _ (p.part ..) (q.part ..), Fintype.sum_prod_type, Lin.Map.left_apply, Lin.Map.right_apply]
    refine sum_congr rfl fun l _ => ?_
    rw [← Finset.sum_fn, map_sum]; simp
  rw [this]
  refine mem_inf.2 ⟨mem_left.2 fun _ => ?_, P.F.op_mem_right A A p (P.F.stable (On.compl ((P.F'.on_op B B q).image (Class.top _)) P.apart)) (mem_right.2 fun _ => ?_)⟩ <;>
    simp [Lin.Map.range]

variable (Q Q' κ κ') in
abbrev plane := tensSpace (.monomials Q κ) (.monomials Q' κ')

variable (Y Z) in
def Lies : Prop := ∃ Y' Z', P.H.Rep (plane Q Q' κ κ') Y' Z' ∧ Z' ≤ Z ∧ ∀ᶠ i in τ.𝒰, Y i ≤ (Y' i).comap (coeffs ..)

variable {P}

theorem Lies.mono : P.Lies Y Z → (∀ᶠ i in τ.𝒰, Y' i ≤ Y i) → Z ≤ Z' → P.Lies Y' Z'
  | ⟨_, _, r, l, h⟩, y, z => ⟨_, _, r, l.trans z, (y.and h).mono fun _ h => h.1.trans h.2⟩

theorem Lies.sup : P.Lies Y Z → P.Lies Y' Z' → P.Lies (fun i => Y i ⊔ Y' i) (Z ⊔ Z')
  | ⟨_, _, r, l, h⟩, ⟨_, _, r', l', h'⟩ => ⟨_, _, r.sup r', sup_le_sup l l', (h.and h').mono fun _ h =>
    sup_le (h.1.trans (Submodule.comap_mono le_sup_left)) (h.2.trans (Submodule.comap_mono le_sup_right))⟩

theorem lies_cover {b : Qbar} {Γ : τ → ℕ → ℕ → Prop} {Δ : ℕ → τ → ℕ → ℕ → Prop} (w : ℕ) (h : ∀ k < w, P.Lies (fun i => terms 0 b b (Δ k i)) Z)
    (c : ∀ i x y, Γ i x y → ∃ k < w, Δ k i x y) : P.Lies (fun i => terms 0 b b (Γ i)) Z := by
  refine Lies.mono (Y := fun i => (range w).sup fun k => terms 0 b b (Δ k i)) ?_ (.of_forall fun i => terms_le fun x y m => ?_) le_rfl
  · clear c
    induction w with
    | zero => exact ⟨_, _, .bot _ _, bot_le, by simp⟩
    | succ w t => simpa [range_add_one] using (h w (by omega)).sup (t fun k _ => h k (by omega))
  · obtain ⟨k, l, m⟩ := c i x y m
    exact le_sup (f := fun k => terms 0 b b (Δ k i)) (mem_range.2 l) (mon_mem m)

variable (P) [Q.Linear] [Q'.Linear]

theorem lies_rectangle (b : Qbar) {k n k' n' ε v ε' v'} (r : Q.Ratio k ε) (s : Q.Ratio n v) (r' : Q'.Ratio k' ε') (s' : Q'.Ratio n' v') (l : ε ≤ v) (l' : ε' ≤ v')
    (c : v < Nat.card κ) (c' : v' < Nat.card κ') :
    P.Lies (fun i => terms 0 b b fun x y => (k i ≤ x ∧ x < n i) ∧ k' i ≤ y ∧ y < n' i) ((P.F.kernel κ v b ε).tens (P.F'.kernel κ' v' b ε')) := by
  obtain ⟨T, t, m, e⟩ := exists_powers (κ := κ) P.F b r s l
  obtain ⟨T', t', m', e'⟩ := exists_powers (κ := κ') P.F' b r' s' l'
  refine ⟨_, _, .range _ (plane Q Q' κ κ') _ (t.block.kronecker t'.block fun _ _ => Adm.mul), Lin.Map.image_le_iff.2 fun x _ => Lin.Map.mem_preimage.2 ?_, ?_⟩
  · exact tens_mono (Lin.Map.image_le_iff.2 fun x _ => Lin.Map.mem_preimage.2 (m x)) (Lin.Map.image_le_iff.2 fun x _ => Lin.Map.mem_preimage.2 (m' x))
      (P.op_mem _ _ t.block t'.block x)
  filter_upwards [Q.le_len s c, Q'.le_len s' c'] with i c c'
  rw [Width.len_nat] at c c'
  refine terms_le fun x y h => ⟨Pi.single (⟨x, by omega⟩, ⟨y, by omega⟩) 1, funext fun u => ?_⟩
  have : mon 0 b b x y = C ((X - C b) ^ y) * ((X - C b) ^ x).map C := by simp [mon]
  rw [coeffs_apply, this, coeff_C_mul, coeff_map, coeff_mul_C]
  simp [operMatrix, e i x h.1.1 h.1.2, e' i y h.2.1 h.2.2, mul_comm]

omit [Q'.Linear] in
theorem exists_triangle [Nonempty κ] [Nonempty κ'] {a w : τ → ℕ} {α β} (l : ∀ᶠ i in τ.𝒰, w i ≤ Nat.card κ * Q i ∧ w i ≤ Nat.card κ' * Q' i)
    (r : Q.Ratio (fun i => w i - a i) α) (r' : Q'.Ratio (fun i => w i - a i) β) :
    ∃ D : L.Sub (κ × κ'), rk D = α * β / 2 ∧ ∀ Z, P.Lies (fun i => terms 1 0 0 fun x y => a i ≤ x ∧ x + y < w i) Z ↔ D ≤ Z := by
  obtain ⟨A⟩ := Space.nonempty (Q := Q.mul Q') (ι := fun i => triangle (a i) (w i)) (κ := κ × κ') <| l.mono fun i l => by
    grw [Fintype.card_coe, triangle, card_filter_le, card_product, card_range, Nat.mul_le_mul l.1 l.2]; simp [mul_mul_mul_comm]
  let c i : Matrix (Fin (Nat.card κ * Q i) × Fin (Nat.card κ' * Q' i)) (triangle (a i) (w i)) Qbar := .of fun u v => coeffs _ _ (mon 1 0 0 v.1.1 v.1.2) u
  have e : Entries Adm c := by
    refine .of_fun (fun _ (x : ℕ × ℕ × ℕ × ℕ) => ((mon 1 0 0 x.1 x.2.1).coeff x.2.2.1).coeff x.2.2.2) (fun i x => x.1 ≤ Nat.card κ * Q i)
      (l.mono fun i l u v => ⟨(v.1.1, v.1.2, u.1, u.2), by have := mem_triangle.1 v.2; dsimp only; omega, rfl⟩) fun x h => ?_
    have s := (Width.Linear.short.mul _).mono h
    simp only [coeff_mon]
    exact SumClosed.ite (P := Adm) (fun _ => (Adm.pow _ (s.mono (.of_forall fun _ => Nat.sub_le ..))).mul (.choose s _)) fun _ => SumClosed.zero
  have R := Acts.Rep.range P.H.toActs A (plane Q Q' κ κ') e
  simp only [Matrix.range_mulVecLin] at R
  refine ⟨_, R.rk_eq ?_, fun Z => ⟨fun ⟨_, _, r, l, h⟩ => (R.le r (h.mono fun i h => ?_)).trans l, fun l => ⟨_, _, R, l, .of_forall fun i => ?_⟩⟩⟩
  · have := (r.mul (r'.add (tendsto_inv_atTop_nhds_zero_nat.comp Q'.tendsto))).div_const 2
    rw [add_zero] at this
    refine this.congr' (l.mono fun i l => ?_)
    dsimp only; rw [finrank_span_eq_card (b := (c i).col) (independent_mon l.1 l.2), Fintype.card_coe, card_triangle]
    simp; ring
  · exact Submodule.span_le.2 (Set.range_subset_iff.2 fun u => h (mon_mem (mem_triangle.1 u.2)))
  · exact terms_le fun x y h => Submodule.subset_span ⟨⟨(x, y), mem_triangle.2 h⟩, rfl⟩

theorem exists_diagonal [Nonempty κ] [Nonempty κ'] {d α β} {T : ℕ} (r : Q.Ratio d α) (r' : Q'.Ratio d β) (c : T * α < Nat.card κ) (c' : T * β < Nat.card κ') :
    ∃ G : ℕ → L.Sub (κ × κ'), Antitone G ∧ ∀ a Z, ∀ w < T,
      ((∀ k < w, (P.F.kernel κ ((k + 1 : ℕ) * α) 0 0).tens (P.F'.kernel κ' ((w - k : ℕ) * β) 0 0) ≤ Z) → (w - a : ℕ) ^ 2 * α * β / 2 ≤ rk (G a ⊓ Z)) ∧
      ∀ b, (∀ k ≤ w, (P.F.kernel κ (T * α) b (k * α)).tens (P.F'.kernel κ' (T * β) b ((w - k : ℕ) * β)) ≤ Z) → exc (G a) Z ≤ (w + 1 - a : ℕ) ^ 2 * α * β / 2 := by
  have times {Q : Width τ} {α} (r : Q.Ratio d α) (k : ℕ) : Q.Ratio (fun i => k * d i) (k * α) := by simpa [Width.Ratio, mul_div_assoc] using r.const_mul (k : ℝ)
  have le {k} (l : k ≤ T) : k * α ≤ T * α := mul_le_mul_of_nonneg_right (mod_cast l) (IsMonic.X_pow (R := Adm) r).nonneg
  have le' {k} (l : k ≤ T) : k * β ≤ T * β := mul_le_mul_of_nonneg_right (mod_cast l) (IsMonic.X_pow (R := Adm) r').nonneg
  choose! D rank spec using fun a w (l : w ≤ T) => P.exists_triangle (κ := κ) (κ' := κ') (a := fun i => a * d i) (w := fun i => w * d i)
    (α := (w - a : ℕ) * α) (β := (w - a : ℕ) * β)
    (by simpa only [Width.len_nat] using (Q.le_len (times r w) ((le l).trans_lt c)).and (Q'.le_len (times r' w) ((le' l).trans_lt c')))
    (by simpa only [Nat.sub_mul] using times r (w - a)) (by simpa only [Nat.sub_mul] using times r' (w - a))
  have mono {a a' w} (l : w ≤ T) (k : a' ≤ a) : D a w ≤ D a' T := (spec a w l _).1 <| ((spec a' T le_rfl _).2 le_rfl).mono
    (.of_forall fun i => terms_le fun x y h => mon_mem ⟨by grw [k, h.1], by grw [← l]; exact h.2⟩) le_rfl
  have move {r m b r' m' b' : Qbar} {i j} {Γ : ℕ → ℕ → Prop} (h : ∀ k l, k + l ≤ i + j → (r = r' → m = m' → i ≤ k) →
      (b = b' → r * b + m = r' * b + m' → i + j ≤ k + l) → Γ k l) : mon r m b i j ∈ terms r' m' b' Γ := fun k l n =>
    mon_mem_terms i j k l fun m => n (h k l m.2.1 (fun e => (m.2.2.1 e).2) fun e => (m.2.2.2 e).2)
  refine ⟨(D · T), fun _ _ => mono le_rfl, fun a Z w l => ⟨fun h => ?_, fun b h => ?_⟩⟩
  · refine le_trans (by rw [rank a w l.le]; linarith) (rk_mono (le_inf (mono l.le le_rfl) ((spec a w l.le _).1 ?_)))
    refine (lies_cover (b := 0) (Γ := fun i x y => x + y < w * d i) w (fun k m => (P.lies_rectangle 0 (times r 0) (times r (k + 1)) (times r' 0) (times r' (w - k))
      ?_ ?_ ((le (by omega)).trans_lt c) ((le' (by omega)).trans_lt c')).mono (.of_forall fun _ => le_rfl) (by simpa using h k m)) fun i x y h => ?_).mono
      (.of_forall fun i => terms_le fun x y h => move fun _ _ _ _ _ => by omega) le_rfl
    · simpa using (IsMonic.X_pow (R := Adm) (times r (k + 1))).nonneg
    · simpa using (IsMonic.X_pow (R := Adm) (times r' (w - k))).nonneg
    have p : 0 < d i := Nat.pos_of_lt_mul_left h
    have := Nat.div_mul_le_self x (d i); have := Nat.lt_div_mul_add (a := x) p
    exact ⟨x / d i, (Nat.div_lt_iff_lt_mul p).2 (by omega), by simp only [Nat.sub_mul, add_mul]; omega⟩
  suffices D a T ≤ D a (w + 1) ⊔ Z by dsimp only; grw [this]; simp only [exc, sup_assoc, sup_idem]; linarith [rank a (w + 1) l, rk_sup_le (D a (w + 1)) Z]
  refine (spec a T le_rfl _).1 <| (((spec a (w + 1) l _).2 le_rfl).sup (lies_cover (b := b) (Γ := fun i x y => (w + 1) * d i ≤ x + y ∧ x + y < T * d i) (w + 1)
    (fun k m => (P.lies_rectangle b (times r k) (times r T) (times r' (w - k)) (times r' T) (le (by omega)) (le' (by omega)) c c').mono (.of_forall fun _ => le_rfl)
      (h k (by omega))) fun i x y h => ?_)).mono (.of_forall fun i => ?_) le_rfl
  · have p : 0 < d i := Nat.pos_of_lt_mul_left h.2
    have := Nat.div_mul_le_self x (d i); have := Nat.lt_div_mul_add (a := x) p
    exact ⟨min (x / d i) w, by omega, by simp only [Nat.sub_mul, add_mul, ← Nat.mul_min_mul_right] at h ⊢; omega⟩
  refine le_trans (b := terms 1 0 b fun x y => a * d i ≤ x ∧ x + y < T * d i) (terms_le fun x y h => move fun _ _ _ k _ => by have := k rfl rfl; omega) <|
    terms_le fun x y h => ?_
  by_cases x + y < (w + 1) * d i
  · exact Submodule.mem_sup_left (move fun _ _ _ k _ => by have := k rfl rfl; omega)
  · exact Submodule.mem_sup_right (move fun _ _ _ _ k => by have := k rfl (by simp); omega)

end Pair
end RankTwoForms.Integers.Pascal.Matching
