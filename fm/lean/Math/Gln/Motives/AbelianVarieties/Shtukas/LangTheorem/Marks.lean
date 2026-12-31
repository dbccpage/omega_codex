import Gln.Motives.AbelianVarieties.Shtukas.Count.Defs
import Gln.Motives.AbelianVarieties.Shtukas.Chart.ReadingFlags
import Gln.Motives.AbelianVarieties.Shtukas.Basic.Adic
import Gln.Motives.AbelianVarieties.Shtukas.State.Basic
open scoped FiniteCoverTheory.Flags

noncomputable section
namespace ShtukaTheory.Lang
open FiniteCoverTheory.Flags hiding dist_sq_eq gap_dil displ_second clip_apply₂ step_eq_top step_eq_bot inf_apply_le_add_apply gap_eq_integral d1_eq_integral len_eq_integral pair_eq_integral pair_indic Steps clamp quadrilateral d1_sq_le dist_sq_le_d1 dist_sq_eq_calls excess_add_add_le pair_supermodular dist_sq_clamp tendsto_truncation excess_map_add_independent_of_capped
open AbelianMotives.Flags Filter _root_.ShtukaTheory.Count Function

open TensorProduct in
theorem free_of_prod {A P Q M : Type} [CommRing A] [Finite (MaximalSpectrum A)] [AddCommGroup P] [Module A P]
    [AddCommGroup Q] [Module A Q] [AddCommGroup M] [Module A M] {r k : ℕ} (e : (P × Q) ≃ₗ[A] M)
    (b : Module.Basis (Fin r) A P) (c : Module.Basis (Fin (r + k)) A M) : Nonempty (Module.Basis (Fin k) A Q) := by
  have := Module.Free.of_basis c
  have := Module.Finite.of_basis c
  have := Module.Finite.of_basis b
  have : Module.Finite A Q := .of_surjective (.snd A P Q ∘ₗ e.symm.toLinearMap) (Prod.snd_surjective.comp e.symm.surjective)
  have : Module.Flat A Q := .of_retract (e.toLinearMap ∘ₗ .inr A P Q) (.snd A P Q ∘ₗ e.symm.toLinearMap) (by ext; simp)
  refine Module.nonempty_basis_of_flat_of_finrank_eq A Q k fun m => ?_
  let := Ideal.Quotient.field m.1
  have := ((prodRight A (A ⧸ m.1) (A ⧸ m.1) P Q).symm.trans (e.baseChange A (A ⧸ m.1))).finrank_eq
  rw [Module.finrank_prod, Module.finrank_eq_card_basis (b.baseChange _),
    Module.finrank_eq_card_basis (c.baseChange _)] at this
  simpa using this

variable {R X X' Q : Type} [CommRing R] [Adic R] [AddCommGroup X] [AddCommGroup X'] [AddCommGroup Q] {n r k : ℕ}

theorem free_complement (e : (Fin r → Res R R n) × Q ≃+ (Fin (r + k) → Res R R n)) :
    Nonempty (Q ≃+ (Fin k → Res R R n)) := by
  let z (m : ℕ) : (Fin m → Res R R n) ≃+ (Fin m → ZMod (Adic.L R ^ n)) := .piCongrRight fun _ => Res.zmod R n
  let _ : Module (ZMod (Adic.L R ^ n)) Q := AddCommGroup.zmodModule fun x => by
    have : e (Adic.L R ^ n • (0, x)) = 0 := (map_nsmul e _ _).trans (funext fun j => Res.pow_nsmul_eq_zero (e (0, x) j))
    exact congrArg Prod.snd (e.map_eq_zero_iff.1 this)
  let e' := (((z r).symm.prodCongr (.refl Q)).trans e).trans (z _)
  obtain ⟨b⟩ := free_of_prod (e'.toLinearEquiv (R := ZMod (Adic.L R ^ n)) (ZMod.map_smul e'))
    (Pi.basisFun _ _) (Pi.basisFun _ _)
  exact ⟨b.equivFun.toAddEquiv.trans (z k).symm⟩

variable {N : System}

def HasDepth (N : System) (y : N.Flag X) (D : ℝ) : Prop := ∀ b, GaussianFoundations.Flag.pair y (N.whole X b) = -b * D

variable (R) in
def IsMark (N : System) (n r : ℕ) (y : N.Flag X) : Prop := ∃ (e : X ≃+ (Fin r → Res R R n)) (t : Fin r → ℕ),
  (∀ j, t j ≤ n) ∧ y = mark N e t

theorem cell_apply {ι : Type} (e : X ≃+ (ι → Res R R n)) (t : ι → ℕ) (x y : X) :
    cell e t x y ↔ ∀ j, Res.val (e x j) / Adic.L R ^ t j = Res.val (e y j) / Adic.L R ^ t j := funext_iff

theorem isChart_digits {t : ℕ} (h : t ≤ n) : IsChart ![Setoid.ker fun x : Res R R n => Res.val x % Adic.L R ^ t,
    Setoid.ker fun x => Res.val x / Adic.L R ^ t] := by
  have key {f g : Res R R n → ℕ} (h : (∀ x y, f x = f y ∧ g x = g y → x = y) ∧
      ∀ a : Fin 2 → _, ∃ x, f x = f (a 0) ∧ g x = g (a 1)) : IsChart ![Setoid.ker f, Setoid.ker g] :=
    isChart_iff.2 ⟨fun x y e => h.1 x y ⟨e 0, e 1⟩, fun a => (h.2 a).imp fun _ e => Fin.forall_fin_two.2 e⟩
  apply key
  have p := Adic.pow_pos R t
  refine ⟨fun x y e => Res.val_injective (by rw [← Nat.mod_add_div (Res.val x) (Adic.L R ^ t), e.1, e.2, Nat.mod_add_div]),
    fun a => ⟨Res.mk R n ((Res.val (a 0) % Adic.L R ^ t + Adic.L R ^ t * (Res.val (a 1) / Adic.L R ^ t) : ℕ) : R), ?_⟩⟩
  have lt := Nat.div_lt_div_of_lt_of_dvd (pow_dvd_pow _ h) (Res.val_lt (a 1))
  have := Nat.mul_div_cancel' (pow_dvd_pow (Adic.L R) h)
  have m := Nat.mod_lt (Res.val (a 0)) p
  rw [Res.val_natCast, Nat.mod_eq_of_lt (b := Adic.L R ^ n) (by nlinarith)]
  simp [Nat.add_mul_div_left _ _ p]

def append (e : X ≃+ (Fin r → Res R R n)) (e' : X' ≃+ (Fin k → Res R R n)) : X × X' ≃+ (Fin (r + k) → Res R R n) :=
  (e.prodCongr e').trans {Fin.appendEquiv r k with
    map_add' x y := funext (Fin.addCases (by simp) (by simp))}

theorem cell_append (e : X ≃+ (Fin r → Res R R n)) (e' : X' ≃+ (Fin k → Res R R n)) (t t') :
    cell (append e e') (Fin.append t t') = (cell e t).prod (cell e' t') := Setoid.ext fun x y => by
  rw [Setoid.prod_apply, cell_apply, cell_apply, cell_apply, Fin.forall_fin_add]
  simp [append, AddEquiv.prodCongr]

variable (R n) in
def single : Res R R n ≃+ (Fin 1 → Res R R n) := (AddEquiv.funUnique _ _).symm

theorem cell_single (t : ℕ) : cell (single R n) (fun _ => t) = Setoid.ker fun x => Res.val x / Adic.L R ^ t :=
  Setoid.ext fun x y => (cell_apply ..).trans Fin.forall_fin_one

theorem snoc_eq (t : Fin (r + 1) → ℕ) : t = Fin.append (Fin.init t) fun _ => t (.last r) := by
  rw [Fin.append_right_eq_snoc, Fin.snoc_init_self]

theorem cell_eq {ι : Type} (e : X ≃+ (ι → Res R R n)) (e' : X' ≃+ (ι → Res R R n)) (t) :
    cell e' t = (cell e t).comap (e.trans e'.symm).toEquiv.symm := Setoid.ext fun x y => by
  exact (cell_apply ..).trans (.trans (by simp) (cell_apply e t _ _).symm)

theorem isReading_cell_of_le (e : X ≃+ (Fin r → Res R R n)) {t : Fin r → ℕ} (h : ∀ j, t j ≤ n) : IsEquipartitionReading₂ (cell e t) := by
  induction r generalizing X with
  | zero => exact (Setoid.ext fun x y => by simp [cell_apply] : ⊤ = cell e t) ▸ isReading_top
  | succ r ih =>
    rw [cell_eq (append (.refl _) (single R n)) e, snoc_eq t, cell_append, cell_single]
    exact ((ih _ fun _ => h _).prod ((isChart_digits (h _)).isReading 1)).comap _

theorem mark_single {t : ℕ} (h : t ≤ n) : mark N (single R n) (fun _ => t) = N.β R n t := by
  have c := isChart_digits (R := R) h
  rw [mark, cell_single]
  refine (congrArg₂ (@HAdd.hAdd (GaussianFoundations.Flag _) _ _ instHAdd) (N.read_eq_chart c 1) (N.whole_eq_chart c _)).trans ((N.chart_add_chart₂ c _ _).trans ?_)
  congr 1; ext j; fin_cases j <;> simp

variable [Finite X] [Finite X']

theorem mark_zero {ι : Type} (e : X ≃+ (ι → Res R R n)) : mark N e 0 = 0 := by
  rw [mark, (Setoid.ext fun x y => ?_ : cell e 0 = ⊥), N.read_bot, N.whole_add_whole₂]
  · simp
  · simp [cell_apply, Res.val_injective.eq_iff, ← funext_iff]

theorem mark_full {ι : Type} (e : X ≃+ (ι → Res R R n)) : mark N e (fun _ => n) = N.whole X (-1) := by
  rw [mark, (Setoid.ext fun x y => ?_ : cell e _ = ⊤), N.read_top, FiniteCoverTheory.Flags.flag_zero_add]
  simp [cell_apply, Nat.div_eq_of_lt (Res.val_lt _)]

omit [Finite X'] in
theorem move_mark (e : X ≃+ (Fin r → Res R R n)) (f : X ≃+ X') {t} (h : ∀ j, t j ≤ n) :
    N.move f.toEquiv (mark N e t) = mark N (f.symm.trans e) t := by
  rw [mark, N.move_add₃, N.move_whole, N.move_read _ (isReading_cell_of_le e h)]; rfl

theorem oplus_mark (ex : N.Exact) (e : X ≃+ (Fin r → Res R R n)) (e' : X' ≃+ (Fin k → Res R R n)) {t t'}
    (h : ∀ j, t j ≤ n) (h' : ∀ j, t' j ≤ n) :
    N.oplus (mark N e t) (mark N e' t') = mark N (append e e') (Fin.append t t') := by
  rw [mark, mark, ← N.oplus_add_oplus₃ _ _ _ _ ex, N.oplus_whole, N.oplus_read (isReading_cell_of_le e h) (isReading_cell_of_le e' h'),
    mark, cell_append]

omit [Finite X] in
theorem mark_succ (ex : N.Exact) (e : X ≃+ (Fin (r + 1) → Res R R n)) {t} (h : ∀ j, t j ≤ n) :
    mark N e t = N.move ((append (.refl _) (single R n)).trans e.symm).toEquiv
      (N.oplus (mark N (.refl (Fin r → Res R R n)) (Fin.init t)) (N.β R n (t (.last r)))) := by
  rw [← mark_single (h _), oplus_mark ex _ _ (t := Fin.init t) (t' := fun _ => t (.last r)) (fun _ => h _) fun _ => h _,
    ← snoc_eq, move_mark _ _ h]
  congr 1; ext1; simp

theorem hasDepth_β {t : ℕ} (h : t ≤ n) : HasDepth N (N.β R n t) (t * Real.log (Adic.L R)) := fun b => by
  have c := isChart_digits (R := R) h
  have e : (Setoid.ker fun x : Res R R n => Res.val x % Adic.L R ^ t) = Setoid.ker (Res.down R R n t) :=
    Setoid.ext fun x y => by simp only [Setoid.ker_def, ← Res.val_down h, Res.val_injective.eq_iff]
  have := IsEquipartitionReading₂.ent_ker (e ▸ c.isReading 0 :) (Res.down_surjective (R := R) (M := R) h)
  rw [N.whole_eq_chart c, Spaces.β, N.pair_chart c, Fin.sum_univ_two]
  simp [e, this, Res.card_self]

theorem hasDepth_mark (ex : N.Exact) (e : X ≃+ (Fin r → Res R R n)) {t} (h : ∀ j, t j ≤ n) :
    HasDepth N (mark N e t) ((∑ j, (t j : ℝ)) * Real.log (Adic.L R)) := by
  induction r generalizing X with
  | zero => intro b; rw [Subsingleton.elim t 0, mark_zero]; simp
  | succ r ih =>
    intro b
    rw [mark_succ ex e h, ← N.move_whole b ((append (.refl _) (single R n)).trans e.symm).toEquiv, N.pair_move,
      ← N.oplus_whole, N.pair_oplus _ _ _ _ ex, ih _ (t := Fin.init t) (fun _ => h _), hasDepth_β (h _), Fin.sum_univ_castSucc]
    simp [Fin.init]; ring

namespace IsMark
variable {y : N.Flag X} {y' : N.Flag X'}

theorem β {t : ℕ} (h : t ≤ n) : IsMark R N n 1 (N.β R n t) := ⟨_, _, fun _ => h, (mark_single h).symm⟩

theorem zero (e : X ≃+ (Fin r → Res R R n)) : IsMark R N n r (0 : N.Flag X) := ⟨e, 0, by simp, (mark_zero e).symm⟩

theorem whole (e : X ≃+ (Fin r → Res R R n)) : IsMark R N n r (N.whole X (-1)) :=
  ⟨e, _, fun _ => le_rfl, (mark_full e).symm⟩

omit [Finite X'] in
theorem move (h : IsMark R N n r y) (f : X ≃+ X') : IsMark R N n r (N.move f.toEquiv y) := by
  obtain ⟨e, t, h, rfl⟩ := h
  exact ⟨_, t, h, move_mark e f h⟩

theorem oplus (ex : N.Exact) (h : IsMark R N n r y) (h' : IsMark R N n k y') : IsMark R N n (r + k) (N.oplus y y') := by
  obtain ⟨e, t, h, rfl⟩ := h
  obtain ⟨e', t', h', rfl⟩ := h'
  exact ⟨_, _, Fin.addCases (by simpa using h) (by simpa using h'), oplus_mark ex e e' h h'⟩

theorem along (ex : N.Exact) (h : IsMark R N n r y) (j : X →+ X') (p : X' →+ X) (hp : ∀ x, p (j x) = x)
    (e' : X' ≃+ (Fin k → Res R R n)) (le : r ≤ k) : IsMark R N n k (N.along j y) := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le le
  obtain ⟨f, -, eq⟩ := exists_along j p hp
  obtain ⟨q⟩ := free_complement (((h.choose.symm.prodCongr (.refl _)).trans f).trans e')
  exact eq N y ▸ (h.oplus ex (zero q)).move f

end IsMark

theorem state_mark [StateTheory] {I : Index} {S : I → System} (φ : Fibre I S) (ex : ∀ i, (S i).Exact) {X : I → Type}
    [∀ i, AddCommGroup (X i)] [∀ i, Finite (X i)] {n : I → ℕ} (hn : I.Modulus n) {y : ∀ i, (S i).Flag (X i)}
    (h : ∀ i, IsMark R (S i) (n i) r (y i)) : ∃ D, φ.Box y D := by
  choose e t ht eq using h
  obtain rfl := funext eq
  clear eq
  induction r generalizing X with
  | zero =>
    refine ⟨fun _ => ⊥, (Fibre.box_whole ((Index.Sample.const Unit).of_equiv fun i =>
      (Equiv.ofUnique _ _).trans (e i).symm.toEquiv)).congr (.of_eq (.of_forall fun i => ?_))⟩
    rw [Subsingleton.elim (t i) fun _ => n i, mark_full]
  | succ r ih =>
    obtain ⟨D, b⟩ := ih (fun i => .refl (Fin r → Res R R (n i))) (fun i => Fin.init (t i)) fun i _ => ht i _
    simp only [fun i => mark_succ (ex i) (e i) (ht i)]
    exact ⟨_, (b.oplus ((Fibre.isLattice_β R).box n (fun i => t i (.last r)) hn fun i => ht i _)).move _⟩

end ShtukaTheory.Lang
