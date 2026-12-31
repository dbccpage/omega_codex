import Gln.GaussianModel.RationalPoints.Construction.Transport.Chain.QuotientSectionCount
import Gln.GaussianModel.RationalPoints.Construction.Transport.Chain.ChernFormTwist

noncomputable section
namespace GaussianFoundations.Points.Construction.Transport
open Filter Matrix Lin.Sub LineBundle Fam
variable {k : Type} [Field k] [Ground k] {L : Lin} [Module k L.M] [Linear k L] [Ranked L] [Complete L] {ι J : Type} [Finite ι]
  [Finite J] (A : Matrix J (Fin 2) ℤ) (g : (Fin 2 → ℤ) → ℝ) {ω x : Torus k}

def coordinate (ω : Torus k) (i : Fin 3) (x : Torus k) : M k := ∑ j, Twist.row g i j • (x j - ω j)

@[fun_prop] theorem morphism_coordinate {X : Type} [Variety k X] {φ : X → Torus k} (m : Morphism φ) (i) : Morphism fun p => coordinate g ω i (φ p) :=
  .sum _ fun j _ => (((Morphism.apply j).comp m).sub (.const _)).zsmul _

section
omit [Ground k] [Finite J]

@[simp] theorem coordinate_self (i) : coordinate g ω i ω = 0 := by simp [coordinate]

@[simp] theorem coordinate_along (i t s) : coordinate g ω i (along x t s) = coordinate g ω i x + (Twist.row g i ⬝ᵥ t) • s := by
  simp only [coordinate, along, dotProduct, Fin.sum_univ_two]; module

theorem coordinate_two : -(coordinate g ω 0 x + coordinate g ω 1 x) = coordinate g ω 2 x := by simp [coordinate, Twist.row]; module

theorem coordinate_mem (h : ∀ j, ω j ∈ tors k) (h' : ∀ j, x j ∈ tors k) (i) : coordinate g ω i x ∈ tors k := sum_mem fun j _ => zsmul_mem (sub_mem (h' j) (h j)) _

theorem move_coordinate (p) : move (A *ᵥ ![0, Twist.sign g]) (coordinate g ω 1 x) (move (A *ᵥ ![1, -1]) (coordinate g ω 0 x) (place A p ω)) = place A p x := by
  rw [← place_along, ← place_along]; congr 1; ext j
  rcases Twist.sign_eq g with e | e <;> fin_cases j <;> simp [along, coordinate, Twist.row, e.1] <;> abel

end

variable [Uncountable k] [CharZero k] {Y Y' : (Fam (J → M k) L).Sub ι} {P : Class L} [P.HasScalars k]

abbrev net (a b : ℕ) : Net J := ⟨A *ᵥ ![1, -1], A *ᵥ ![0, Twist.sign g], a, b⟩

omit [Complete L] [CharZero k] in
theorem Net.fibre_fibre (n : Net J) (Y : (Fam (J → M k) L).Sub ι) (s) : ∀ᶠ p in general _, (n.fibre Y s).fibre p = Y.fibre (move n.v' s.2 (move n.v s.1 p)) := by
  rw [Net.fibre, Fam.pull_pull]; exact fibre_pull ..

omit [Complete L] [CharZero k] in
theorem fibre_lies {a b} (Y) (N : (Fam (J → M k) L).Sub ((net A g a b).Index k × ι)) : ∀ᶠ p in general _, ∀ ω ω' : Torus k, (∀ j, ω j ∈ tors k) → (∀ j, ω' j ∈ tors k) →
    ∀ t, ∀ q ∈ insert 0 (poles k), ∀ x, along ω' t q = x → N ≤ (net A g a b).lies Y (coordinate g ω 0 x, coordinate g ω 1 x) →
      N.fibre (place A p ω) ≤ (Y.fibre (place A p x)).scalarComap (evalAt ι ((net A g a b).funs k) (coordinate g ω 0 x, coordinate g ω 1 x)) := by
  have (s : M k × M k) : ∀ᶠ p in general _, N ≤ (net A g a b).lies Y s →
      N.fibre p ≤ (Y.fibre (move (A *ᵥ ![0, Twist.sign g]) s.2 (move (A *ᵥ ![1, -1]) s.1 p))).scalarComap (evalAt ι ((net A g a b).funs k) s) := by
    exact eventually_imp_distrib_left.2 fun l => (fibre_le_scalarComap l).mp (((net A g a b).fibre_fibre Y s).mono fun _ e l => l.trans_eq (congrArg _ e))
  filter_upwards [general_place A (eventually_countable_forall.2 fun c : (Fin 3 → tors k) × (Fin 3 → ℤ) =>
    (eventually_countable_ball ((countable_poles (k := k)).insert 0)).2 fun q _ => this (c.1 0 + c.2 0 • q, c.1 1 + c.2 1 • q))]
  rintro p h ω ω' m m' t q o _ rfl
  have := h ω m (fun i => ⟨_, coordinate_mem g m m' i⟩, fun i => Twist.row g i ⬝ᵥ t) q o
  simpa only [← coordinate_along, move_coordinate] using this

theorem exists_values (le : Y ≤ Y') (closed : P.Closed) (y : P.fam _ Y) (y' : P.fam _ Y') (a b : ℕ) (c : Fin 3 → ℕ) :
    ∀ᶠ p in general _, ∀ ω : Torus k, (∀ j, ω j ∈ tors k) → ∀ (twist) (ζ : Fin 3 → LineBundle (M k)), (∀ i, ![(a : ℤ), b, 0] i + 2 ≤ (ζ i).deg + c i) →
      ∀ {F : Type} [Finite F] (z : F → Torus k), (∀ a j, z a j ∈ tors k) → let W := Fibres.of A p Y Y' twist; let n := net A g a b
      ∃ N, W.Has P z N ∧ exc N (W.bot z) = exc (n.sect Y Y' (marks k 0 (c 0)) (marks k 1 (c 1)) (marks k 2 (c 2)))
        (Curve.cut (n.funs k) (points fun a => (coordinate g ω 0 (z a), coordinate g ω 1 (z a))) (n.fibre Y)) ∧
        ∀ {ω' t ξ R}, (∀ j, ω' j ∈ tors k) → (∀ i, |Twist.row g i ⬝ᵥ t| ≤ 2) → (∀ a s, R a s → z a = along ω' t s) →
          ξ * onLine ω' t twist = onLine ω' t (∏ i, LineBundle.pull (coordinate g ω i ·) (by fun_prop) (ζ i)) → W.Valued ω' t ξ R N := by
  let n := net A g a b
  let N := n.sect Y Y' (marks k 0 (c 0)) (marks k 1 (c 1)) (marks k 2 (c 2))
  have cnt := (countable_tors (k := k)).prod (countable_tors (k := k))
  filter_upwards [fibre_lies A g Y N, fibre_lies A g Y' N, general_place A (show P.fam _ N from Net.sect_mem closed y y'), general_place A y,
    general_place A (Fam.le_iff.1 le), general_place A ((eventually_countable_ball cnt).2 fun s _ => n.fibre_fibre Y s),
    general_place A (eventually_finset cnt fun S => (Fam.fibre_cut (n.funs k) S (n.fibre Y)).and (eventually_excess_fibre_eq N (Curve.cut (n.funs k) S (n.fibre Y))))]
    with p lo hi mem y le fibre ranks ω m twist ζ deg F _ z tor
  replace hi ω' m' t q o x e := hi ω ω' m m' t q o x e (inf_le_left.trans (Net.all_le _))
  choose f sec ne using fun i => exists_multiplier (ζ i) (Q := marks k i (c i)) ((deg i).trans (by simp)) fun a => coordinate g ω i (z a)
  let G x := ∏ i, f i (coordinate g ω i x)
  let w i x := n.funs k i (coordinate g ω 0 x, coordinate g ω 1 x)
  refine ⟨(N.fibre (place A p ω)).scalarMap₂ (valMat ι w G z) ⊔ (Fibres.of A p Y Y' twist).bot z, ⟨P.sup (P.kmap (mem ω m)) (P.pi fun a => y _ (tor a)), le_sup_right,
    sup_le (valMat_le (Y := fun x => Y'.fibre (place A p x)) fun a => hi _ (tor a) 0 0 (.inl rfl) _ along_zero)
      fun x h => Lin.Sub.mem_pi.2 fun a => le _ (tor a) (Lin.Sub.mem_pi.1 h a)⟩, ?_, fun {ω' t ξ R} m' short pos eq => .sup ?_ (Fibres.valued_lo pos)⟩
  · have o a : (coordinate g ω 0 (z a), coordinate g ω 1 (z a)) ∈ (tors k ×ˢ tors k : Set (M k × M k)) := ⟨coordinate_mem g m (tor a) 0, coordinate_mem g m (tor a) 1⟩
    obtain ⟨e, e'⟩ := ranks ω m (points fun a => (coordinate g ω 0 (z a), coordinate g ω 1 (z a))) fun _ h => (mem_points.1 h).elim fun a e => e ▸ o a
    rw [exc, sup_right_idem, ← exc, excess_scalarMap_eq_excess_scalarComap, ← e', e]; congr 1
    refine (kcomap_valMat (Y := fun x => Y.fibre (place A p x)) fun a => Finset.prod_ne_zero_iff.2 fun i _ => ne i a).trans (Lin.Sub.ext fun x => ?_)
    simp only [Curve.mem_cut, mem_points, forall_exists_index, forall_apply_eq_imp_iff, fibre ω m _ (o _)]
    simp only [n, move_coordinate]; rfl
  obtain ⟨Q, van, pole, cross⟩ := exists_crossings (coordinate_mem g m m') short c
  refine ⟨Q, pole, fun _ image => ?_⟩
  obtain ⟨x, h, rfl⟩ := mem_scalarMap.1 image
  refine ⟨fun s => G (along ω' t s) • act (evalAt ι w (along ω' t s)) x, van.secs (f := fun s => G (along ω' t s) • act (evalAt ι w (along ω' t s)) x) pole ?_
    (fun q o => Lin.Sub.smul_mem _ _ (hi ω' m' t q (.inr o) _ rfl h))
    (fun q o => Lin.Sub.smul_mem _ _ (lo ω ω' m m' t q (.inr (pole o)) _ rfl (Net.sect_le ?_) h)) (by simp), fun a s r => by simp [Pi.smul_def, pos a s r]⟩
  · have := comp_mem_vec (mul_mem_vec (eval_mem_vec (w := w) (fun i => mul_mem (comp_mem (mem_std a i.2) (coordinate g ω 0 ·)) (comp_mem (mem_std b i.1) (coordinate g ω 1 ·))) x)
      (LineBundle.prod_mem (s := .univ) fun i _ => comp_mem (sec i) (coordinate g ω i ·))) (along ω' t ·)
    refine (congrArg (_ ∈ LineBundle.vec _ ·) ?_).mp this
    rw [Fibres.of_twist, eq]
    simp only [onLine, Fin.prod_univ_three, map_mul, map_div, LineBundle.pull_pull, coordinate_along, cons_val, _root_.map_one, div_one,
      show std k 0 = 1 by simpa [std] using ofDiv_add (k := k) 0 0]
    have cancel (a b x y z u v w : LineBundle (M k)) : a * b * (x * u / a * (y * v / b) * (z * w)) = x * y * z * (u * v * w) := by
      apply Additive.ofMul.injective; simp only [ofMul_mul, ofMul_div]; abel
    exact cancel ..
  · obtain ⟨i, o⟩ := cross q o
    rw [← coordinate_along] at o
    rw [coordinate_two]
    fin_cases i; exacts [.inl o, .inr (.inl o), .inr (.inr o)]

variable {A g} {φ : Fin 3 → ℝ → ℝ} {δ E : Fin 3 → ℝ} {D ε w K : ℝ}

open Twist in
theorem Counts.surface (h : Counts (A *ᵥ ![1, -1]) (A *ᵥ ![0, sign g]) Y Y' (Twist.coeff g) φ) (t : ∀ i, Tail (φ i) (δ i) (E i)) (pos : 0 < ε)
    (start : ∃ᶠ a in atTop, ∃ b ≥ a, (net A g a b).deficit Y Y' (Twist.coeff g) ≤ D) (closed : P.Closed) (y : P.fam _ Y) (y' : P.fam _ Y')
    (first : 8 * (rk Y' - rk Y) + δ 0 + δ 1 ≤ K) (second : D + 2 * (E 0 + E 1) + ε ≤ K * w) :
    ∀ᶠ p in general _, (Fibres.of A p Y Y' (centringLineBundle k g)).Surface ![1, -1] ![0, 1] (rk Y' - rk Y) K w P := by
  obtain ⟨l, hl⟩ := Int.eq_ofNat_of_zero_le (a := 2 - 2 * power g 2) (by rify; linarith [power_le g 2, show 0 ≤ Twist.coeff g 2 from abs_nonneg _])
  have hl' : (2 - 2 * power g 2 : ℝ) = l := mod_cast hl
  have room (i) {a : ℕ} (p : 100 ≤ a) : (a + 2 * power g i - 2 : ℤ) + Twist.coeff g i + (Twist.coeff g 2 - l) ∈ Set.Icc (0 : ℝ) a := by
    rify at p; push_cast; constructor <;> linarith [power_le g i, le_power g i, power_le g 2, le_power g 2]
  choose! a' b' i j ha hb large using fun (a b) p q => h.exists_sect t pos start _ _ l a b (room 0 p) (room 1 q)
  filter_upwards [eventually_countable_forall.2 fun a => eventually_countable_forall.2 fun b => exists_values A g h.le closed y y' (a' a b) (b' a b) ![i a b, j a b, l]]
    with p gen ω ξ η F _ z m inj pa pb card
  obtain ⟨a, ea⟩ := Int.eq_ofNat_of_zero_le (a := ξ.deg) (by omega)
  obtain ⟨b, eb⟩ := Int.eq_ofNat_of_zero_le (a := η.deg) (by omega)
  specialize ha a b (by omega) (by omega)
  specialize hb a b (by omega) (by omega)
  have tor (u u' : tors k) (j) : along (along ω ![1, -1] u) ![0, 1] u' j ∈ tors k := add_mem (add_mem (m j) (zsmul_mem u.2 _)) (zsmul_mem u'.2 _)
  have sq : sign g * sign g = 1 := by rcases sign_eq g with e | e <;> simp [e.1]
  let C i := LineBundle.pull (fun s : M k => ∑ j, Twist.row g i j • ω j + s) (by fun_prop) (ofMap fun s => s)
  obtain ⟨N, has, rank, valued⟩ := gen a b ω m (centringLineBundle k g) (fun i => ![ξ, LineBundle.pull (fun s : M k => sign g • s) (by fun_prop) η, 1] i * C i ^ power g i)
    (fun i => by
      rw [deg_mul, deg_zpow, show (C i).deg = 2 from (LineBundle.deg_pull _ _ 1 fun _ => by rw [one_smul]).trans (by simp)]
      have := LineBundle.deg_pull (ξ := η) (φ := fun s => sign g • s) (by fun_prop) 0 (sign g) (by simp [Int.cast_smul_eq_zsmul])
      rw [Zsqrtd.norm_intCast, sq] at this
      fin_cases i <;> simp <;> omega)
    (fun p : F × F => along (along ω ![1, -1] (z p.1)) ![0, 1] (z p.2)) fun _ => tor _ _
  have c₀ u u' : coordinate g ω 0 (along (along ω ![1, -1] u) ![0, 1] u') = u := by simp [Twist.row]
  have c₁ u u' : coordinate g ω 1 (along (along ω ![1, -1] u) ![0, 1] u') = sign g • u' := by simp [Twist.row]
  refine ⟨N, has, ?_, fun d o u u' => valued (tor u u') (fun i => ?_) (fun a s r => ?_) ?_⟩
  · have i₀ : Function.Injective fun a => (z a).1 := Subtype.val_injective.comp inj
    have i₁ : Function.Injective fun a => (sign g • z a).1 := fun _ _ e => i₀ (by simpa [smul_smul, sq] using congrArg (sign g • ·) e)
    have := large a b (by omega) (by omega) _ _ (points_subset z) (points_subset (sign g • z ·)) (by rw [card_points i₀]; omega) (by rw [card_points i₁]; omega)
    rw [rank, ea, eb]
    refine le_trans ?_ (this.trans_eq (by simp only [c₀, c₁]; congr 2; ext; simp [Prod.ext_iff]))
    have vol : a * b - 8 * (a + b) ≤ volume ((a + 2 * power g 0 - 2 : ℤ) + Twist.coeff g 0) ((b + 2 * power g 1 - 2 : ℤ) + Twist.coeff g 1) (Twist.coeff g 2 - l) := by
      have key {x y z a b : ℝ} (p : 0 ≤ a - 8) (q : 0 ≤ b - 8) (u : a - 8 ≤ x + z) (v : b - 8 ≤ y + z) (l : -4 ≤ z) (l' : z ≤ 4) : a * b - 8 * (a + b) ≤ volume x y z := by
        rw [volume]; nlinarith [mul_le_mul u v q (p.trans u)]
      rw [ea] at pa; rw [eb] at pb; rify at pa pb; push_cast
      apply key <;> linarith [le_power g 0, le_power g 1, le_power g 2, power_le g 2]
    have := mul_le_mul_of_nonneg_left vol (sub_nonneg.2 (rk_mono h.le))
    simp only [Int.cast_natCast]
    linarith [mul_le_mul_of_nonneg_right first (by positivity : (0 : ℝ) ≤ a + b), mul_nonneg (t 0).bound_nonneg b.cast_nonneg, mul_nonneg (t 1).bound_nonneg a.cast_nonneg]
  · rcases o with rfl | rfl | rfl <;> rcases sign_eq g with e | e <;> fin_cases i <;> simp [Twist.row, e.1]
  · ext; simp only [along, r.1, r.2, Pi.add_apply, Pi.smul_apply, smul_eq_mul]; module
  · simp only [map_mul, Finset.prod_mul_distrib]; congr 1
    · simp only [Fin.prod_univ_three, map_mul, onLine, cons_val, _root_.map_one, mul_one, LineBundle.pull_pull]
      congr 1 <;> refine pull_congr _ _ fun s => ?_ <;> simp [Twist.row, add_comm, smul_smul, ← mul_add, ← mul_assoc, sq]
    · refine congrArg _ (Finset.prod_congr rfl fun i _ => ?_)
      rw [map_zpow, LineBundle.pull_pull, pull_ofMap _ .id]
      simp only [coordinate, smul_sub, Finset.sum_sub_distrib, add_sub_cancel]

end GaussianFoundations.Points.Construction.Transport
