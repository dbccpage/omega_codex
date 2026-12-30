import Gln.GaussianModel.FormsAsCovers.MainTheorem.Transport.Defs
import Gln.GaussianModel.FormsAsCovers.QuantitativeTransport.Descent.Pencil

noncomputable section
namespace FormsAsCovers.Summit.Transport
open CategoryTheory Limits RamanujanBound RamanujanBound.Axes RamanujanBound.Axes.Large FormsAsCovers.Language Finset Grand.GradedComplexes
open RamanujanBound.Descent (cone toCone tri_cone)
open FormsAsCovers.Shear (tw twAdd twZero)
open FormsAsCovers.Rate.Fast (IsSemi)
open FormsAsCovers.Tests.Mods (IsKoszul noZero_mul)
open scoped ENNReal

section
variable {D D' : Type*} [Category D] [Preadditive D] [HasZeroObject D] [HasShift D ℤ] [∀ n : ℤ, (shiftFunctor D n).Additive] [Pretriangulated D]
  [Category D'] [Preadditive D'] [HasZeroObject D'] [HasShift D' ℤ] [∀ n : ℤ, (shiftFunctor D' n).Additive] [Pretriangulated D'] {μ : D → ℝ}

structure IsSize (μ : D → ℝ) : Prop extends IsSemi μ where
  retract {X Y : D} : Retract X Y → μ X ≤ μ Y

theorem IsSize.comp (m : IsSize μ) (F : D' ⥤ D) [F.CommShift ℤ] [F.IsTriangulated] : IsSize fun X => μ (F.obj X) :=
  ⟨⟨fun t => m.le_add (t.map F), fun t => m.le₁ (t.map F), fun t => m.le₃ (t.map F), (m.iso F.mapZeroObject).trans m.zero⟩, fun e => m.retract (e.map F)⟩

theorem IsSize.sum {ι : Type*} (s : Finset ι) {μ : ι → D → ℝ} (m : ∀ i, IsSize (μ i)) : IsSize fun X => ∑ i ∈ s, μ i X :=
  ⟨⟨fun t => (sum_le_sum fun i _ => (m i).le_add t).trans sum_add_distrib.le, fun t => (sum_le_sum fun i _ => (m i).le₁ t).trans sum_add_distrib.le,
    fun t => (sum_le_sum fun i _ => (m i).le₃ t).trans sum_add_distrib.le, sum_eq_zero fun i _ => (m i).zero⟩, fun e => sum_le_sum fun i _ => (m i).retract e⟩

theorem exists_ghost [IsTriangulated D] {A B C X Y S S' : D} {f : A ⟶ B} {g : B ⟶ C} (t : IsTri f g) {u : X ⟶ B} {v : B ⟶ Y} {a : X ⟶ S} {b} {c : A ⟶ S'} {d}
    (e : a ≫ b = u ≫ g) (e' : c ≫ d = f ≫ v) : ∃ (V : D) (p : X ⟶ V) (q : V ⟶ Y), IsExt S' V S ∧ p ≫ q = u ≫ v := by
  obtain ⟨U, q, tq⟩ := IsTri.cocone (biprod.desc g (-b))
  obtain ⟨_, ti⟩ := (IsTri.biprod B S).inv
  obtain ⟨_, f', tf, -, w⟩ := ti.octahedral_cocone tq (s := f) (by simpa)
  obtain ⟨u', hu⟩ := tq.lift (biprod.lift u a) (by simp [e])
  obtain ⟨_, tf⟩ := tf.rot
  obtain ⟨V, s, ts⟩ := IsTri.cone (biprod.lift (-c) f')
  obtain ⟨_, tp⟩ := (IsTri.biprod S' U).rot
  obtain ⟨_, _, tv, -⟩ := ts.exists_octahedron tp (by rw [biprod.lift_snd]; exact tf)
  obtain ⟨v', hv⟩ := ts.desc (biprod.desc d (q ≫ biprod.fst ≫ v)) (by simp [reassoc_of% w, e'])
  exact ⟨V, u' ≫ biprod.inr ≫ s, v', tv.isExt.of_rot.iso₃ (shiftNegShift S (1 : ℤ)), by simp [hv, reassoc_of% hu]⟩

end

variable {G B S : Type} [AddCommGroup G] [DecidableEq G] [Ring B] [SetLike S B] [AddSubgroupClass S B] {𝒜 : G → S} [GradedRing 𝒜] {r : ℕ}
  {𝔸 : Axes 𝒜 r} {R : Type} [Ring R] [BigLength R] {μ : 𝔸.Mod R → ℝ} {g h h' a : G} {K : ℝ}

def IsSize.rankFn (m : IsSize μ) : RankFn (𝔸.Large R) where
  rk f := ⨅ S : {S : 𝔸.Mod R // ∃ (a : _ ⟶ S.obj) (b : _), a ≫ b = f}, .ofReal (μ S)
  zero := le_zero_iff.1 (iInf_le_of_le ⟨_, 0, 0, zero_comp⟩ (by rw [m.zero]; simp))
  mono := fun ⟨u, v, e⟩ => le_iInf fun ⟨S, a, b, k⟩ => iInf_le_of_le ⟨S, u ≫ a, b ≫ v, by simp [← e, ← k]⟩ le_rfl
  ghost t _ _ := ENNReal.le_iInf_add_iInf fun ⟨S, _, _, e⟩ ⟨S', _, _, e'⟩ => by
    obtain ⟨V, p, q, x, k⟩ := exists_ghost t e e'
    let W : 𝔸.Mod R := ⟨V, x.prop₂ (isFin _) S'.2 S.2⟩
    exact iInf_le_of_le ⟨W, p, q, k⟩ ((ENNReal.ofReal_le_ofReal ((m.le_add (FinPart.isExt_iff.2 x : IsExt S' W S)).trans (add_comm ..).le)).trans ENNReal.ofReal_add_le)

theorem IsSize.rk_le (m : IsSize μ) {E F : 𝔸.Large R} (S : 𝔸.Mod R) (a : E ⟶ S.obj) (b : _ ⟶ F) {f} (e : a ≫ b = f) : m.rankFn.rk f ≤ .ofReal (μ S) :=
  iInf_le_of_le ⟨S, a, b, e⟩ le_rfl

theorem IsSize.rk_map (m : IsSize μ) (Φ : 𝔸.Large R ⥤ 𝔸.Large R) (p : 0 < K) (l : ∀ S : 𝔸.Mod R, ∃ (T : 𝔸.Mod R) (_ : T.obj ≅ Φ.obj S.obj), μ T ≤ K * μ S)
    {E F} (f : E ⟶ F) : m.rankFn.rk (Φ.map f) ≤ .ofReal K * m.rankFn.rk f := by
  refine le_of_le_of_eq (le_iInf fun ⟨S, a, b, e⟩ => ?_) (ENNReal.mul_iInf_of_ne (by simpa) ENNReal.ofReal_ne_top).symm
  obtain ⟨T, i, l⟩ := l S
  grw [m.rk_le T (Φ.map a ≫ i.inv) (i.hom ≫ Φ.map b) (by simp [← e]), l, ENNReal.ofReal_mul p.le]

theorem rk_id_le (ρ : RankFn (𝔸.Large R)) (shift : ∀ {E F} (f : E ⟶ F) (n : ℤ), ρ.rk (f⟦n⟧') ≤ ρ.rk f) {n : ℕ} {K c : ℝ≥0∞} (two : 2 ≤ K)
    (twist : ∀ {E F} (f : E ⟶ F), ρ.rk ((𝔸.twist R h).map f) ≤ K * ρ.rk f) (s : Fin n → Form 𝒜) (deg : ∀ i, (s i).g = h) {E : 𝔸.Large R}
    (no : ∀ F : 𝔸.Large R, (∀ z, Nil z E → Nil z F) → (∀ i, Nil (s i) F) → IsZero F) (l : ∀ i, ρ.rk (E.times (s i).cen (s i).g) ≤ c) :
    ρ.rk (𝟙 E) ≤ K ^ 6 ^ n * c := by
  induction n generalizing h K c E with
  | zero => simp [(no E (fun _ => id) nofun).eq_of_src (𝟙 E) 0, ρ.zero]
  | succ n ih =>
    have one : 1 ≤ K := one_le_two.trans two
    have add (k : ℕ) : c + K ^ k * c ≤ K ^ (k + 1) * c := calc
      _ ≤ 2 * (K ^ k * c) := two_mul (K ^ k * c) ▸ add_le_add (le_mul_of_one_le_left' (one_le_pow₀ one)) le_rfl
      _ ≤ _ := by rw [pow_succ', mul_assoc]; gcongr
    have t := tri_cone (E.times (s 0).cen (s 0).g)
    generalize toCone (E.times (s 0).cen (s 0).g) = p at t
    obtain ⟨⟨δ, t₁⟩, ε, t₂⟩ := And.intro t.rot t.inv
    generalize cone (E.times (s 0).cen (s 0).g) = C at p δ ε t t₁ t₂
    have twice {E F : 𝔸.Large R} (f : E ⟶ F) : ρ.rk ((𝔸.twist R ((1 + 1) • h)).map f) ≤ K ^ 2 * ρ.rk f := by
      rw [← NatIso.naturality_1 (𝔸.twistAdd R h h ((1 + 1) • h) (two_nsmul h).symm) f, ρ.iso_comp, ρ.comp_iso, sq, mul_assoc]
      exact (twist _).trans (mul_le_mul' le_rfl (twist f))
    have square (y : Form 𝒜) (e : y.g = h) (l : ρ.rk (E.times y.cen y.g) ≤ c) : ρ.rk (C.times (y.cen ^ (1 + 1)) ((1 + 1) • y.g)) ≤ K ^ 3 * c := by
      refine (rk_times_sq ρ y 1 t₁).trans (le_trans (add_le_add ?_ ?_) (add 2)) <;> rw [one_smul, pow_one]
      · grw [ρ.le_right, rk_times_shift, shift, l]
      · subst e; grw [twist, comp_times, ρ.le_left, rk_times_twist, deg, twist, l, sq, mul_assoc]
    have := ih (two.trans (le_self_pow₀ one two_ne_zero)) twice (fun i => .of ((s i.succ).cen ^ (1 + 1)) ((s i.succ).pow_mem (1 + 1) rfl))
      (fun i => congrArg ((1 + 1) • ·) (deg i.succ)) (E := C) (fun F a b => no F (fun z k => a z (Nil.ext t₁.isExt k.twist k.shift))
        (Fin.cases (a _ (Nil.cone (n := 1) t (pow_one _) (one_smul ..))) fun i => (b i).elim fun k z => ⟨(1 + 1) * k, by rw [pow_mul, mul_nsmul]; exact z⟩))
      fun i => square _ (deg _) (l i.succ)
    calc _ ≤ c + K ^ (2 * 6 ^ n + 3) * c := by
          grw [ρ.le_comp_add t₂ (𝟙 E), Category.id_comp, l 0, ← Category.id_comp ε, ρ.le_left, ← CategoryTheory.Functor.map_id, shift, this, pow_add, pow_mul, mul_assoc]
      _ ≤ _ := (add _).trans (by gcongr; have := Nat.one_le_pow n 6; omega)

theorem koszul_le (m : IsSemi μ) {n} {N : ℕ → 𝔸.Mod R} (k : IsKoszul g n N) {d : G} (e : d = g ∨ d = -g) {c : ℝ}
    (l : ∀ j < n, μ ((tw 𝔸 R (a - (j + 1) • d)).obj (N 0)) ≤ c) : μ ((tw 𝔸 R a).obj (N 0)) ≤ (2 ^ n - 1) * c := by
  induction n generalizing N a c with
  | zero => simp [m.iso ((tw 𝔸 R a).map_isZero (k.1 0 le_rfl)).isoZero, m.zero]
  | succ n ih =>
    let f i a := μ ((tw 𝔸 R a).obj (N i))
    obtain ⟨b, t⟩ : ∃ b, ∀ a a' a'', a - d = a' → a + b = a'' → f 0 a ≤ f 0 a' + f 1 a'' ∧ f 1 a'' ≤ f 0 a' + f 0 a := by
      obtain rfl | rfl := e
      · exact ⟨0, fun a a' a'' x y => by obtain rfl : a = a'' := by simpa using y
                                         exact ⟨m.le_add (k.ext (by grind)), m.le₃ (k.ext (by grind))⟩⟩
      · exact ⟨g, fun a a' a'' x y => by obtain rfl : a' = a'' := by grind
                                         exact ⟨m.le₁ (k.ext (by grind)), (m.le₃ (k.ext (b := a) (by grind))).trans (add_comm ..).le⟩⟩
    have := ih k.tail (a := a + b) (c := c + c) fun j u => (t _ _ _ (by module) (by module)).2.trans (add_le_add (l (j + 1) (by omega)) (l j (by omega)))
    exact (t _ _ _ (by module) rfl).1.trans ((add_le_add (l 0 n.succ_pos) this).trans (le_of_eq (by ring)))

def total (μ : 𝔸.Mod R → ℝ) (h : G) (X : 𝔸.Mod R) : ℝ := ∑ n ∈ range (r + 1), μ ((tw 𝔸 R (n • h)).obj X)

def step (r : ℕ) : ℝ := (r + 1) * 2 ^ (r + 1)

theorem two_le_step (r) : 2 ≤ step r := (le_self_pow₀ one_le_two r.succ_ne_zero).trans (le_mul_of_one_le_left (by positivity) (by simp))

def leap (r : ℕ) (K : ℝ) : ℝ := (step r ^ (6 ^ ((r + 1) * (r + 1)) + 1)) ^ (3 * (⌈K⌉₊ + 1))

theorem one_le_leap (r K) : 1 ≤ leap r K := one_le_pow₀ (one_le_pow₀ (one_le_two.trans (two_le_step r)))

irreducible_def cost (r : ℕ) (K : ℝ) : ℝ := (r + 2) * leap r K ^ (r + 1)

theorem cost_leap_add_one_le_const (r K) : leap r K + 1 ≤ cost r K := by
  have := one_le_leap r K
  grw [cost, ← le_self_pow₀ this r.succ_ne_zero]; nlinarith [r.cast_nonneg (α := ℝ)]

theorem cost_one_le_constant (r K) : 1 ≤ cost r K := by linarith [cost_leap_add_one_le_const r K, one_le_leap r K]

theorem cost_twist_constant_pos (r K) : 0 < cost r K := one_pos.trans_le (cost_one_le_constant r K)

theorem tw_nsmul_le (m : IsSemi μ) {C : ℝ} (p : 0 ≤ C) (l : ∀ X, μ ((tw 𝔸 R g).obj X) ≤ C * μ X) (n : ℕ) (X) : μ ((tw 𝔸 R (n • g)).obj X) ≤ C ^ n * μ X := by
  induction n with
  | zero => rw [m.iso (twZero (zero_smul ..) X)]; simp
  | succ n ih => grw [← m.iso (twAdd (succ_nsmul g n).symm X), l, ih, pow_succ', mul_assoc]

namespace IsSize
variable (m : IsSize μ)
include m

protected theorem total (h : G) : IsSize (total μ h) := .sum _ fun _ => m.comp _

theorem term_le {n : ℕ} (l : n ≤ r) (e : n • h = a) (X) : μ ((tw 𝔸 R a).obj X) ≤ total μ h X :=
  e ▸ single_le_sum (f := fun n : ℕ => μ ((tw 𝔸 R (n • h)).obj X)) (fun _ _ => m.nonneg _) (mem_range_succ_iff.2 l)

theorem le_total (h : G) (X) : μ X ≤ total μ h X := (m.iso (twZero rfl X)).ge.trans (m.term_le r.zero_le (zero_smul ..) X)

variable [Module ℝ G] {A : Rich 𝔸} (nef : h ∈ A.nef)
include nef

theorem total_step (e : g = h ∨ g = -h) (X) : total μ h ((tw 𝔸 R g).obj X) ≤ step r * total μ h X := by
  obtain ⟨N, rfl, k⟩ := A.koszul nef X
  have p := (m.total h).nonneg (N 0)
  have big : (2 ^ (r + 1) - 1) * total μ h (N 0) ≤ 2 ^ (r + 1) * total μ h (N 0) := by linarith
  have small := le_mul_of_one_le_left p (one_le_pow₀ one_le_two (n := r + 1))
  refine (sum_le_card_nsmul _ _ (2 ^ (r + 1) * total μ h (N 0)) fun n l => ?_).trans (by simp [step, mul_assoc])
  rw [m.iso (twAdd rfl _)]
  obtain rfl | rfl := e
  · obtain l | rfl := (mem_range_succ_iff.1 l).lt_or_eq
    · exact (m.term_le l (by rw [Nat.succ_eq_add_one]; module) _).trans small
    refine (koszul_le m.1 k (.inl rfl) fun j u => ?_).trans big
    obtain ⟨i, rfl⟩ := Nat.exists_eq_add_of_le (Nat.le_of_lt_succ u)
    exact m.term_le (Nat.le_add_left i j) (by module) _
  · obtain _ | n := n
    · exact (koszul_le m.1 k (.inr rfl) fun j u => m.term_le (Nat.le_of_lt_succ u) (by module) _).trans big
    · exact (m.term_le (n := n) (by grind) (by module) _).trans small

theorem total_nef (u : g ∈ A.nef) (v : h - g ∈ A.nef) (X) : total μ h ((tw 𝔸 R g).obj X) ≤ step r ^ (6 ^ ((r + 1) * (r + 1)) + 1) * total μ h X := by
  obtain ⟨⟨s, d, no⟩, t, d', no'⟩ := And.intro (A.sections u) (A.sections v)
  have n := m.total h
  have p := two_pos.trans_le (two_le_step r)
  let y (i : Fin ((r + 1) * (r + 1))) := t (finProdFinEquiv.symm i).1 * s (finProdFinEquiv.symm i).2
  have deg i : (y i).g = h := by change (t _).g + (s _).g = h; rw [d, d', sub_add_cancel]
  have := rk_id_le n.rankFn (fun f k => by simpa using n.rk_map (shiftFunctor _ k) one_pos (fun S => ⟨S⟦k⟧, FinPart.shiftIso .., by rw [n.shift, one_mul]⟩) f)
    (by simpa using two_le_step r) (n.rk_map (𝔸.twist R h) p fun S => ⟨(tw 𝔸 R h).obj S, .refl _, m.total_step nef (.inl rfl) S⟩) y deg
    (E := (𝔸.twist R g).obj X.obj) (fun F _ k => isZero_of_nil (noZero_mul no' no (T := .range fun i => (y i).x)
      fun i j => ⟨finProdFinEquiv (i, j), by simp only [y, Equiv.symm_apply_apply]; rfl⟩) fun _ ⟨i, e⟩ => ⟨y i, e, k i⟩)
    (c := .ofReal (total μ h ((tw 𝔸 R h).obj X))) fun i => n.rk_le _ ((𝔸.mul R (t (finProdFinEquiv.symm i).1).cen g h).app _)
      ((𝔸.mul R (s (finProdFinEquiv.symm i).2).cen h _).app _ ≫ (𝔸.twistAdd R g (y i).g _ rfl).inv.app _) <| by
        refine (mul_comp_assoc _ _ _ _ _ (d' _ ▸ (t _).mem) _).trans ?_
        exact (((𝔸.twistAdd R g (y i).g _ rfl).app X.obj).eq_comp_inv.2 (toTwist_twist ..)).symm
  grw [m.total_step nef (.inl rfl), ← ENNReal.ofReal_pow p.le, ← ENNReal.ofReal_mul (by positivity), ← mul_assoc, ← pow_succ] at this
  refine (ENNReal.ofReal_le_ofReal_iff (mul_nonneg (by positivity) (n.nonneg X))).1 (le_trans (le_iInf fun ⟨S, a, b, e⟩ => ?_) this)
  exact ENNReal.ofReal_le_ofReal (n.retract ⟨⟨a⟩, ⟨b⟩, ObjectProperty.hom_ext _ e⟩)

theorem total_leap (d : Dom A (K • h) g) (X) : total μ h ((tw 𝔸 R g).obj X) ≤ leap r K * total μ h X := by
  have n := (m.total h).1
  have one := one_le_two.trans (two_le_step r)
  have l : K ≤ (⌈K⌉₊ + 1 : ℕ) := (Nat.le_ceil K).trans (by simp)
  have p : (0 : ℝ) < (⌈K⌉₊ + 1 : ℕ) := by positivity
  unfold leap
  generalize ⌈K⌉₊ + 1 = k at l p
  have e {x} (u : K • h + x ∈ A.nef) : (2 * k : ℝ)⁻¹ • (k • h + x) ∈ A.nef :=
    A.nef.smul_mem (by positivity) (by convert add_mem u (A.nef.smul_mem (sub_nonneg.2 l) nef) using 1; module)
  have up := tw_nsmul_le n (by positivity) (m.total_nef nef (e d.1) (by convert e (sub_eq_add_neg (K • h) g ▸ d.2) using 1; match_scalars <;> field_simp; norm_num)) (2 * k)
  have down := tw_nsmul_le n (C := step r ^ (6 ^ ((r + 1) * (r + 1)) + 1)) (by positivity) (fun X => (m.total_step nef (.inr rfl) X).trans
    (mul_le_mul_of_nonneg_right (le_self_pow₀ one (Nat.succ_ne_zero _)) (n.nonneg X))) k
  grw [← n.iso (twAdd (a := k • -h) (b := (2 * k) • (2 * k : ℝ)⁻¹ • (k • h + g)) (c := g) (by match_scalars <;> field_simp; norm_num) X), up, down, ← mul_assoc, ← pow_add, ← Nat.succ_mul]

theorem total_tw (d : Dom A (K • h) g) (X) : total μ h ((tw 𝔸 R g).obj X) ≤ cost r K * total μ h X :=
  (m.total_leap nef d X).trans (mul_le_mul_of_nonneg_right (by linarith [cost_leap_add_one_le_const r K]) ((m.total h).nonneg X))

theorem total_le (d : Dom A (K • h) h') (X) : total μ h' X ≤ cost r K * total μ h X := by
  have one := one_le_leap r K
  have := (m.total h).nonneg X
  refine (sum_le_card_nsmul _ _ (leap r K ^ (r + 1) * total μ h X) fun n l => ?_).trans ?_
  · grw [m.le_total h, tw_nsmul_le (m.total h).1 (by positivity) (m.total_leap nef d)]; gcongr; grind
  · rw [card_range, nsmul_eq_mul, cost, mul_assoc]; gcongr; push_cast; linarith

end IsSize
end FormsAsCovers.Summit.Transport
