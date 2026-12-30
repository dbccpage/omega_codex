import Gln.GaussianModel.SteinbergForms.Sheets.ZeroEstimates.SlowlyVaryingMatrices
import Gln.GaussianModel.SteinbergForms.Sheets.ZeroEstimates.MeromorphicMarks
import Gln.GaussianModel.SteinbergForms.Local.MatrixTests.Basic

noncomputable section
namespace SteinbergForms.Sheets.Zeros
open GaussianFoundations Maass RankTwoForms ValuedField Filter Topology SteinbergRankThree SteinbergRankThree.Bop Matrix Polynomial Stack
open SteinbergRankThree.Half (Cl Coef)
open SteinbergRankThree.Datum (ℓ)
open SteinbergForms.Local (opLength ApproxAnnihilates)
open Fintype (card)
open scoped Kronecker

variable [SteinbergRankThree.Datum] {σ : Scale} {K : Lin} [Tensor K] [ValuedField K] [AdicField σ K] {κ : σ → Type} [∀ i, Fintype (κ i)] {D : ℝ} {𝕜 : Coef}

section
variable {α β γ V : Type} [Fintype α] [Fintype β] [Fintype V] [DecidableEq V]

theorem exists_rows {a : Matrix α β Cl} (h : ∀ u v, a u v ∈ 𝕜.int) :
    ∃ (c : Matrix β α Cl) (d : Matrix α β Cl), (∀ u v, c u v ∈ 𝕜.int) ∧ (∀ u v, d u v ∈ 𝕜.int) ∧ d * (c * a) = a := by
  obtain ⟨s, e⟩ := Coef.exists_columns (show 𝕜.columns aᵀ ≤ 𝕜.cube _ 1 from Coef.columns_le_cube.2 fun u v => by simpa using Coef.mem_int'.1 (h v u)) (one_mem _)
  obtain ⟨⟨c, x, rfl⟩, d, y, k⟩ := And.intro (Coef.columns_le_columns.1 e.le) (Coef.columns_le_columns.1 e.ge)
  exact ⟨cᵀ, dᵀ, fun _ _ => x .., fun _ _ => y .., by simpa using congr($kᵀ)⟩

variable (𝕜) in
def intPolys : Subring Cl[X] where
  carrier := {f | ∀ n, f.coeff n ∈ 𝕜.int}
  zero_mem' := by simp
  one_mem' _ := by rw [coeff_one]; exact ite_mem ..
  neg_mem' := by simp
  add_mem' a b n := coeff_add (R := Cl) .. ▸ add_mem (a n) (b n)
  mul_mem' a b n := by rw [coeff_mul]; exact sum_mem fun _ _ => mul_mem (a _) (b _)

theorem C_mem {c : Cl} (h : c ∈ 𝕜.int) : C c ∈ intPolys 𝕜 := fun n => by rw [coeff_C]; split <;> simp [h]
theorem X_mem : X ∈ intPolys 𝕜 := fun n => by rw [coeff_X]; exact ite_mem ..

omit [SteinbergRankThree.Datum] [Fintype α] in
theorem entry_mul_mem {R : Type} [Ring R] {S : Subring R} {a : Matrix α β R} {b : Matrix β γ R} (h : ∀ u v, a u v ∈ S) (k : ∀ u v, b u v ∈ S) (u v) : (a * b) u v ∈ S :=
  sum_mem fun _ _ => mul_mem (h ..) (k ..)

theorem lift_pow [DecidableEq α] (W : Matrix V V Cl) (m : Matrix α α Cl[X]) : ∀ n : ℕ, lift W m ^ n = lift W (m ^ n)
  | 0 => by simpa using (lift_C (W := W) (1 : Matrix α α Cl)).symm
  | n + 1 => by rw [pow_succ, pow_succ, lift_mul, lift_pow W m n]
end

theorem exists_inv_of_nilpotent [∀ i, DecidableEq (κ i)] {R : Chart κ} (o : ordMap K R (fun _ => 1) = 1) {a : ∀ i, Matrix (κ i) (κ i) Cl}
    (h : ∀ᶠ i in σ.𝒰, a i ∈ 𝕜.int.matrix) (n : σ → ℕ) (z : ∀ i, (1 - a i) ^ n i = 0) : ∃ v, ‖v‖ ≤ 1 ∧ v * ordOp K R a = 1 := by
  have O {a : ∀ i, Matrix (κ i) (κ i) Cl} (h : ∀ᶠ i in σ.𝒰, a i ∈ 𝕜.int.matrix) : Ordinary a :=
    .of_le (r := 1) 𝕜 (h.mono fun _ h u v => by simpa using Coef.mem_int'.1 (h u v))
  have k : ∀ᶠ i in σ.𝒰, ∑ t ∈ .range (n i), (1 - a i) ^ t ∈ 𝕜.int.matrix := h.mono fun i h => sum_mem fun _ _ => pow_mem (sub_mem (one_mem _) h) _
  refine ⟨_, norm_ordOp_le_one R (C := 1) (k.mono fun _ h u v => (h u v).2), ?_⟩
  rw [← ordOp_mul _ (O k) (O h), ordOp_eq_one, ← o]
  exact congrArg _ (funext fun i => by simpa [z] using geom_sum_mul_neg (1 - a i) (n i))

variable [HasChart κ]

theorem exists_rowSlow [∀ i, DecidableEq (κ i)] {ρ : σ → Type} {a : Cl → ∀ i, Matrix (ρ i) (κ i) Cl} (h : IsSlowLine D a) {R : Chart κ}
    (one : ordMap K R (fun _ => 1) = 1) : ∃ s : Cl → ∀ i, Matrix (κ i) (κ i) Cl, (∀ w, Local.IsInt (s w)) ∧
      (∀ w, ‖w‖ ≤ 1 → ∀ i v r, 0 ≤ r → (ApproxAnnihilates (s w i) r v ↔ ApproxAnnihilates (a w i) r v)) ∧ IsRowSlow R.sites D fun w => ordOp K R (s w) := by
  classical
  have int := @h.isInt
  obtain ⟨_, ⟨𝕜, poly⟩, slow⟩ := h
  have H (w) : ∃ s : ∀ i, Matrix (κ i) (κ i) Cl, Local.IsInt s ∧ (‖w‖ ≤ 1 → ∃ (c : ∀ i, Matrix (κ i) (ρ i) Cl) (d : ∀ i, Matrix (ρ i) (κ i) Cl),
      Local.IsInt c ∧ Local.IsInt d ∧ ∀ i, c i * a w i = s i ∧ d i * s i = a w i) := by
    by_cases l : ‖w‖ ≤ 1
    · obtain ⟨𝕜, h⟩ := int l
      choose c d x y e using fun i => exists_rows (h i)
      exact ⟨_, ⟨𝕜, fun i => entry_mul_mem (x i) (h i)⟩, fun _ => ⟨c, d, ⟨_, x⟩, ⟨_, y⟩, fun i => ⟨rfl, e i⟩⟩⟩
    · exact ⟨_, Local.Lengths.isInt_zero, (l · |>.elim)⟩
  choose s is rows using H
  choose m im val using poly
  refine ⟨s, is, fun w l i v r p => ?_, fun w => Local.Lengths.norm_op (is w), fun _ => on_ordOp .., fun {x} lx => ?_⟩
  · obtain ⟨c, d, x, y, e⟩ := rows w l
    constructor <;> intro k <;> [rw [← (e i).2]; rw [← (e i).1]] <;> rw [Local.Lengths.approxKernel_mul_iff]
    exacts [fun u => Local.Lengths.dot_le p (Local.Lengths.entry_le y i u) k, fun u => Local.Lengths.dot_le p (Local.Lengths.entry_le x i u) k]
  obtain ⟨c, ic, ec⟩ : ∃ c : ∀ i, Matrix (κ i) (ρ i) Cl, Local.IsInt c ∧ ∀ i, c i * a x i = s x i := by
    obtain ⟨c, _, h, -, e⟩ := rows x lx; exact ⟨c, h, (e · |>.1)⟩
  have E := @Local.Lengths.eventually_entries _ σ
  have I : IntPoly fun i => (c i).map C * Matrix.of (m i) := ((eventually_ge_atTop 𝕜).and (E ic)).exists.imp fun 𝕜' ⟨l, h⟩ => .of_forall fun i =>
    entry_mul_mem (S := intPolys 𝕜') (fun _ _ => C_mem (h ..)) fun u v n => int_mono l (im i u v n)
  refine ⟨_, I.isNatural K R, fun ε p => ?_⟩
  filter_upwards [slow ε p, tendsto_norm_zero.eventually_le_const one_pos] with r slow lr P f w lw
  obtain ⟨U, iU, eU, unit⟩ : ∃ U : ∀ i, Matrix (κ i) (κ i) Cl, Local.IsInt U ∧ (∀ i, U i * s w i = c i * a w i) ∧ (w = x → ∀ i, U i = 1) := by
    obtain rfl | n := eq_or_ne w x
    · exact ⟨fun _ => 1, by fun_prop, by simp [ec]⟩
    · obtain ⟨_, d, -, h, e⟩ := rows w lw
      exact ⟨fun i => c i * d i, by fun_prop, by simp [Matrix.mul_assoc, e, n]⟩
  obtain ⟨⟨_, d, -, id, ed⟩, 𝕜', slow⟩ := And.intro (rows w lw) (slow w lw)
  obtain ⟨bad, slow⟩ := Filter.skolem.1 slow
  obtain ⟨B, slow⟩ := Filter.skolem.1 slow
  obtain ⟨𝕂, l, l', ic, id, iU, ia, mw, mr⟩ := ((eventually_ge_atTop 𝕜).and <| (eventually_ge_atTop 𝕜').and <| (E ic).and <| (E id).and <| (E iU).and <|
    (E (int lw)).and <| (Coef.eventually_mem w).and (Coef.eventually_mem r)).exists
  let u (i) := (U i).map C + (X : Cl[X]) • ((c i).map C * B i * (d i).map C)
  let N (i) := (Matrix.of (m i)).map (·.comp (C w + C r * X)) - (a w i).map C - (X : Cl[X]) • (B i * (a w i).map C)
  have iu : ∀ᶠ i in σ.𝒰, ∀ x y, u i x y ∈ intPolys 𝕂 := slow.mono fun i h x y => add_mem (C_mem (iU ..)) (mul_mem X_mem
    (entry_mul_mem (S := intPolys 𝕂) (entry_mul_mem (fun x y => C_mem (ic i x y)) fun x y n => int_mono l' (h.2.1 x y n)) (fun x y => C_mem (id i x y)) x y))
  have iN : ∀ᶠ i in σ.𝒰, ∀ x y, N i x y ∈ intPolys 𝕂 := slow.mono fun i h x y => sub_mem (sub_mem (by
    change (m i x y).comp _ ∈ _
    rw [comp_eq_sum_left]
    exact sum_mem fun n _ => mul_mem (C_mem (int_mono l (im ..))) (pow_mem (add_mem (C_mem ⟨mw, lw⟩) (mul_mem (C_mem ⟨mr, lr⟩) X_mem)) _)) (C_mem (ia ..)))
    (mul_mem X_mem (entry_mul_mem (S := intPolys 𝕂) (fun x y n => int_mono l' (h.2.1 x y n)) (fun x y => C_mem (ia i x y)) x y))
  let part (F : ∀ i, Finset (ρ i)) (i) := (c i).map C * ((diagonal fun t => if t ∈ F i then (1 : Cl) else 0).map C * N i)
  have ip (F) : IntPoly (part F) := ⟨𝕂, iN.mono fun i h => entry_mul_mem (S := intPolys 𝕂) (fun _ _ => C_mem (ic ..))
    (entry_mul_mem (fun _ _ => C_mem (diagonal_mem (fun _ => ite_mem ..) ..)) h)⟩
  let W := P.thin fun _ => 0
  have iW (i) : W i ∈ 𝕂.int.matrix := add_mem (diagonal_mem fun _ => zero_mem _) fun _ _ => 𝕂.int.mul_mem (ite_mem ..) (ite_mem ..)
  have nat := IntPoly.isNatural K R ⟨𝕂, iu⟩
  refine ⟨_, nat.on P W, nat.norm_le f ⟨𝕂, iW⟩, fun e => ?_, fun θ ⟨pθ, lθ⟩ => ?_⟩
  · rw [liftOp, dite_eq_left f.disjoint]
    refine exists_inv_of_nilpotent (𝕜 := 𝕂) (chart_one_tens f.one one _) (iu.mono fun i h _ _ => aeval_entry (r := 1) (h _ _) (iW i) ..)
      (fun i => ⌊P.η * σ.N i⌋₊) fun i => ?_
    rw [← pow_zero (lift _ (u i)), lift_pow, ← lift_sub, lift_pow]
    simp only [u, unit e, pow_zero, Matrix.map_one _ C_0 C_1, sub_add_cancel_left, ← smul_neg, _root_.smul_pow]
    ext x y
    simp only [lift, of_apply, W, aeval_thin, kroneckerMap_apply, aeval_jordan]; simp [mul_assoc, coeff_X_pow_mul']
  have O (F) := (ip F).ordinary ⟨𝕂, iW⟩
  have os := Local.Lengths.ordinary (is w)
  have ou := IntPoly.ordinary ⟨𝕂, iu⟩ ⟨𝕂, iW⟩
  have e : liftOp K R (fun i => (c i).map C * Matrix.of (m i)) P (fun i => w • 1 + r • W i) - liftOp K R u P W * ordOp K R (s w) =
      liftOp K R (part bad) P W + liftOp K R (part badᶜ) P W := by
    simp only [liftOp, dite_eq_left f.disjoint]
    rw [← ordOp_one_kronecker (R := R) f.one f.disjoint os, ← ordOp_mul _ ou (.kronecker .one os),
      ← ordOp_sub _ (I.ordinary (isInt_scaled P lw lr)) (ou.mul (.kronecker .one os)), ← ordOp_add _ (O _) (O _)]
    refine congrArg _ (funext fun i => ?_)
    have a : lift (w • 1 + r • W i) (Matrix.of (m i)) = lift (W i) ((Matrix.of (m i)).map (·.comp (C w + C r * X))) := by
      ext; simp [lift, aeval_comp, Algebra.algebraMap_eq_smul_one]
    rw [lift_mul, a, lift_C, ← sub_eq_iff_eq_add]
    simp only [← lift_C (W := W i), ← lift_mul, ← lift_sub]
    refine congrArg _ (sub_eq_of_eq_add (.trans (b := (c i).map C * N i) ?_ ?_))
    · simp only [u, N, Matrix.mul_sub, Matrix.add_mul, Matrix.smul_mul, Matrix.mul_smul, Matrix.mul_assoc, ← Matrix.map_mul, eU, ed, sub_sub, Matrix.mul_add]
    · simp only [part, ← Matrix.mul_add]; congr 1; ext x y : 1; by_cases h : x ∈ bad i <;> simp [h]
  grw [e, len_add_le, len_le_rank (t := 0) (by simpa using ((ip _).isNatural K R).norm_le f ⟨𝕂, iW⟩) pθ.le, len_le_rank (t := θ) ?_ le_rfl]
  · simp only [sub_self, zero_mul, add_zero, sub_zero, liftOp, dite_eq_left f.disjoint]
    gcongr
    refine (rank_ordOp_le ..).trans (ordRank_le_of_rank (nonempty_of_chart_one (chart_one_tens f.one one f.disjoint)) fun t l => slow.mono fun i h => ?_)
    simp only [part, lift_mul, lift_C]
    grw [Matrix.rank_mul_le_right, Matrix.rank_mul_le_left, ← diagonal_one, diagonal_kronecker_diagonal, rank_diagonal,
      Fintype.card_of_subtype (Finset.univ ×ˢ bad i) (by simp), Finset.card_product, Finset.card_univ, Fintype.card_prod _ (κ i)]
    push_cast; grw [h.1, l.le]; exact le_of_eq (by ring)
  rw [liftOp, dite_eq_left f.disjoint]
  refine norm_ordOp_le _ (by positivity) ?_
  obtain ⟨𝕜, ip⟩ := ip badᶜ
  filter_upwards [slow, ip] with i h ip x y
  rw [← Local.Lengths.small_eq_pow]
  refine (aeval_entry (𝕜 := 𝕜 ⊔ 𝕂) (fun n => ⟨(int_mono le_sup_left (ip _ _ n)).1, norm_coeff_le (fun z k => ?_) n⟩)
    (fun _ _ => int_mono le_sup_right (iW ..)) ..).2.trans (Local.Lengths.small_le_small lθ i)
  have q := (Local.Lengths.small_gt D i).le
  simp only [part]; rw [Matrix.mul_apply, eval_finsetSum]
  refine IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg q fun t _ => ?_
  grw [eval_mul, norm_mul, map_apply, eval_C, (Coef.mem_int'.1 (ic ..)).2, one_mul]
  by_cases b : t ∈ bad i
  · simpa [b]
  · simp only [diagonal_map C_0, diagonal_mul]
    simpa [b, N, val, Matrix.mul_apply, eval_finsetSum, Finset.mul_sum, mul_assoc] using h.2.2 z k t b y.2

variable {J : Type} [Fintype J] {ρ : J → σ → Type} {a : Cl → ∀ j i, Matrix (ρ j i) (κ i) Cl}

theorem exists_ops (h : ∀ j, IsSlowLine D (a · j)) {R : Chart κ} {α : Type} {Y : α → K.Sub Unit} (f : Local.Fits R Y) : ∃ s : J → Cl → Bop K,
    (∀ j, IsRowSlow R.sites D (s j)) ∧ ∀ w, ‖w‖ ≤ 1 → ∀ Y θ, Local.Fits R Y → Local.length (a w) Y θ = opLength (s · w) Y θ := by
  classical
  choose s i e k using fun j => exists_rowSlow (h j) (ordOp_eq_one.1 f.one)
  exact ⟨_, k, fun w l Y θ f => Local.Lengths.length_eq_op f (fun j => (h j).isInt l) (i · w) (e · w l)⟩

theorem isTame_length (h : ∀ j, IsSlowLine D (a · j)) (Y : J → K.Sub Unit) : IsTame σ K D fun θ w => Local.length (a w) Y θ := by
  classical
  choose e n i r using fun j => exists_proj (Y j)
  obtain ⟨S, c, o⟩ := exists_on_family e
  obtain ⟨R, f, d⟩ := Local.exists_fits κ Y c
  obtain ⟨s, slow, eq⟩ := exists_ops h f
  have N (j) : ‖1 - e j‖ ≤ 1 := by rw [sub_eq_add_neg]; exact add_le norm_one.le (by simp [n])
  let H (j) : Matrix Unit (Unit ⊕ Empty) (Bop K) := .of fun _ _ => 1 - e j
  have E (w θ) (l : ‖w‖ ≤ 1) (p : 0 ≤ θ) : Local.length (a w) Y θ = matLen (big H (s · w)) θ := by
    have M (j) : markMod (H j) θ = sub (Y j) ⊔ ball θ := by
      have z : toMap (H j).toCols₂ = 0 := by ext; simp [toMap_apply]
      refine le_antisymm (fun x m => ?_) (sup_le ?_ (ball_le_markMod (fun _ _ => N j) θ))
      · rw [← add_sub_cancel (sub.onMap (e j).val x) x]
        exact add_mem ((le_sup_left : sub (Y j) ≤ _) (by simp [← r])) ((le_sup_right : ball θ ≤ sub (Y j) ⊔ _) (by simpa [markMod, z, H, mem_preact] using m))
      · rw [markMod, ← act_le_iff, act_sub, ← r, toMap_unit, ← range_mul]; simp [H, sub_mul, i]
    rw [eq w l _ _ f, matLen_big (H := H) (fun j _ _ => N j) (slow · |>.1 w), Finset.sum_eq_zero fun _ _ => matLen_eq_zero (by simp), zero_add, opLength]
    have k : Local.opSol (s · w) Y θ = (Local.Lengths.tuple (s · w)).submodulePreimage (.pi fun j => markMod (H j) θ) := by
      ext; simp only [Local.Lengths.mem_opSol, mem_preact, Lin.Sub.mem_pi, M, Local.Lengths.onMap_tuple_apply]
    rw [k, len_act_eq _ _ _ ((within_ball (Local.Lengths.act_tuple_le (slow · |>.1 w)) θ).trans (.of_le (ball_le_marks (H := H) (fun j _ _ => N j) θ)))]
  intro x l
  obtain ⟨α, β, _, _, T, A, t, nat, k⟩ := isTame_big (H := fun _ => H) slow (c.union R.sites.countable_toSet) d.symm
    (fun j _ _ => .const (c := 1 - e j) (.sub .one (o j)) (N j)) x l
  exact ⟨α, β, ‹_›, ‹_›, T, A, t, nat, fun θ m => by simpa +contextual only [E _ _ _ m.1.le, l] using k θ m⟩

end SteinbergForms.Sheets.Zeros
