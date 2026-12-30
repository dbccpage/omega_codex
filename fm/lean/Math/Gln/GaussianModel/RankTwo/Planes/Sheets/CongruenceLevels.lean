import Gln.GaussianModel.RankTwo.Planes.Sheets.Isomorphisms
import Gln.GaussianModel.RankTwo.Planes.ExactCongruences

noncomputable section
namespace RankTwoForms.Planes.Sheets
open GaussianFoundations Maass Lattices Letters Filter NumberField IsDedekindDomain Matrix
open GaussianFoundations.Motives (Qbar)
variable {τ : Scale} {L : Lin} [World L] {W : AllFields τ L} {V : L.Div} {B : G} {s w : Leg} {h h' lip : ℝ} {d : ℕ} {P Q R : Problem}

def shallow : Residue (datum.N ^ (d + 1)) →+* ModN := Ideal.Quotient.factor (Ideal.pow_le_self d.succ_ne_zero)
@[simp] theorem shallow_residue (a) : shallow (d := d) (Letters.residue a) = toModN a := rfl

theorem isUnit_of_shallow {x} (h : IsUnit (shallow (d := d) x)) : IsUnit x := by
  obtain ⟨x, rfl⟩ := residue_surjective x
  obtain ⟨y, e⟩ := toModN_surjective.exists.1 h.exists_right_inv
  have : IsNilpotent (Letters.residue (x * y - 1) : Residue (datum.N ^ (d + 1))) :=
    ⟨d + 1, by rw [← map_pow]; exact residue_eq_zero.2 (Ideal.pow_mem_pow (toModN_eq_zero.1 (by simpa [sub_eq_zero] using e)) _)⟩
  exact isUnit_of_mul_isUnit_left (y := Letters.residue y) (by simpa using this.isUnit_add_one)

instance : Clear (datum.N ^ (d + 1)) := { out := pow_ne_zero _ datum.N_ne_bot, isUnit := isUnit_of_shallow (by simp) }

def period (d : ℕ) : ℕ := 2 * Fintype.card (Residue (datum.N ^ (d + 1)))ˣ
instance : NeZero (period d) := ⟨by simp [period]⟩

abbrev Stage (d : ℕ) : Type := Level (datum.N ^ (d + 1)) × Multiplicative (ZMod (period d))

def down : Stage d →* GL (Fin 2) ModN := (GeneralLinearGroup.map shallow).comp (.fst ..)
@[simp] theorem down_apply (u : Stage d) (i j) : (down u).1 i j = shallow (u.1.1 i j) := rfl

def level : G →* GL (Fin 2) ModN := SpecialLinearGroup.toGL.comp (SpecialLinearGroup.map (RingHom.snd Arch ModN))
@[simp] theorem level_apply (g i j) : (level g).1 i j = (g i j).2 := rfl

@[simp] theorem level_dil (r) : level (dil r) = 1 := by ext i j; fin_cases i <;> fin_cases j <;> rfl

theorem level_upper {x : Adele} (e : x.2 = 0) : level (upper x) = 1 := by ext i j; fin_cases i <;> fin_cases j <;> simp [e]

theorem level_eq_one (l : move B < 1) : level B = 1 := by
  ext i j; refine (sub_eq_zero.1 (Adele.snd_eq_zero ((abs_le_nrm _ i j).trans_lt l))).trans ?_
  fin_cases i <;> fin_cases j <;> rfl

theorem exists_level (d) {Z : Matrix (Fin 2) (Fin 2) FldInt} (h : IsUnit (toModN Z.det)) : ∃ u : Level (datum.N ^ (d + 1)), u.1 = Z.map Letters.residue :=
  (isUnit_iff_isUnit_det _).2 (isUnit_of_shallow (by simpa [det_fin_two] using h))

theorem down_surjective : Function.Surjective (down (d := d)) := fun g => by
  choose a e using fun i j => toModN_surjective (g.1 i j)
  obtain ⟨u, k⟩ := exists_level d (Z := .of a) (by simpa [det_fin_two, e] using (isUnit_iff_isUnit_det _).1 g.isUnit)
  exact ⟨(u, 1), by ext; simp [k, e]⟩

theorem exists_diagonal (d) {x} (a : toModN x = 1) (e : Fin 2 → ℕ) : ∃ u : Level _, u.1 = diagonal (Letters.residue x ^ e ·) ∧ ∀ σ, down (d := d) (u, σ) = 1 :=
  (exists_level d (Z := diagonal (x ^ e ·)) (by simp [a])).imp fun u e => ⟨by simp [e], fun _ => by ext i j; fin_cases i <;> fin_cases j <;> simp [e, a]⟩

def step (P : Problem) (σ : Multiplicative (ZMod (period d))) : ℤ := period d * first P + σ.toAdd.val

theorem le_step (P σ) : first P ≤ step (d := d) P σ :=
  le_add_of_le_of_nonneg (le_mul_of_one_le_left (by positivity) (mod_cast NeZero.one_le)) (by positivity)
@[simp] theorem cast_step (P σ) : step (d := d) P σ = σ.toAdd := by simp [step]

theorem frequently_cast (x : ZMod (period d)) : ∃ᶠ i : ℤ in atTop, i = x := frequently_atTop.2 fun a =>
  ⟨period d * |a| + x.val, le_add_of_le_of_nonneg ((le_abs_self a).trans (le_mul_of_one_le_left (by positivity) (mod_cast NeZero.one_le))) (by positivity), by simp⟩

theorem linked_period {i j} (a : first P ≤ i) (b : first P ≤ j) (e : (i : ZMod (period d)) = j) : Linked W (datum.N ^ (d + 1)) lip V 0 (board P i) (board P j) 1 := by
  wlog l : i ≤ j generalizing i j
  · simpa using (this b a e.symm (le_of_not_ge l)).symm
  obtain ⟨q, rfl⟩ := Int.le.dest l
  obtain ⟨q, rfl⟩ : period d ∣ q := by simpa [ZMod.natCast_eq_zero_iff] using e
  rw [period, mul_assoc, two_mul, Nat.cast_add] at b ⊢
  obtain ⟨u, e⟩ := Clear.isUnit (n := datum.N ^ (d + 1))
  refine Iso.linked (Z := diagonal fun _ => auxMu ^ (Fintype.card (Residue (datum.N ^ (d + 1)))ˣ * q)) (k := 0) ?_ ?_ a b
  · convert (Iso.refl (P := P)).smul (Fintype.card (Residue (datum.N ^ (d + 1)))ˣ * q) using 1 <;> simp [smul_one_eq_diagonal]
  · simp [← e, pow_mul, ← Units.val_pow_eq_pow_val]

variable (W d lip V h P Q) in
def Tied (u : Stage d) : Prop := ∀ σ, Linked W _ lip V h (board P (step P (σ * u.2))) (board Q (step Q σ)) u.1

namespace Tied
variable {u v : Stage d}

theorem of_eventually {u : Level (datum.N ^ (d + 1))} (t : ℤ) (H : ∀ᶠ i : ℤ in atTop, Linked W _ lip V h (board P i) (board Q (i + t)) u) :
    Tied W V h lip d P Q (u, .ofAdd (-t)) := fun σ => by
  obtain ⟨i, e, H, a, b⟩ := ((frequently_cast (d := d) (σ.toAdd - t)).and_eventually
    (H.and ((eventually_ge_atTop (first P)).and (eventually_ge_atTop (first Q - t))))).exists
  have x := (linked_period (le_step (d := d) P (σ * .ofAdd (-t))) a (by simp [e, sub_eq_add_neg])).trans H
  have y := x.trans (linked_period (P := Q) (i := i + t) (by omega) (le_step Q σ) (by simp [e]))
  rwa [zero_add, add_zero, one_mul, mul_one] at y

theorem of_one (H : ∀ᶠ i in atTop, Linked W (datum.N ^ (d + 1)) lip V h (board P i) (board Q i) 1) : Tied W V h lip d P Q 1 := by
  simpa only [Int.cast_zero, neg_zero, ofAdd_zero, Prod.one_eq_mk] using of_eventually 0 (by simpa only [add_zero] using H)

theorem nonneg (c : Tied W V h lip d P Q u) (l : 0 ≤ lip) : 0 ≤ h := by
  have this {n h P Q u} (c : Linked W n lip V h P Q u) : 0 ≤ h := by
    induction c with
    | close a => exact mul_nonneg l ((norm_nonneg' _).trans a)
    | _ => linarith
  exact this (c 1)

theorem symm (c : Tied W V h lip d P Q u) : Tied W V h lip d Q P u⁻¹ := fun σ => by simpa using (c (σ * u.2⁻¹)).symm
theorem trans (c : Tied W V h lip d P Q u) (k : Tied W V h' lip d Q R v) : Tied W V (h + h') lip d P R (v * u) := fun σ => by
  simpa [mul_assoc] using (c _).trans (k σ)
theorem mono (c : Tied W V h lip d P Q u) (l : h ≤ h') : Tied W V h' lip d P Q u := fun σ => (c σ).mono l

theorem directions {c} {K : Type} [Field K] [NumberField K] (e : K →+* Qbar) (α α' : K) (S : Finset (HeightOneSpectrum (𝓞 K))) (D : _ → ℝ) (l : (w : ℝ) ≤ s) (z : 0 ≤ h)
    (H : ∀ 𝔭 ∈ S, 0 ≤ D 𝔭 ∧ ∀ k : ℕ, (k : ℝ) ≤ s / w →
      Spot.abs (some 𝔭) (Ring.choose α k) ≤ 1 ∧ Spot.abs (some 𝔭) (Ring.choose α k - Ring.choose α' k) ≤ Real.exp (-D 𝔭))
    (le : V ≤ ∑ 𝔭 ∈ S, (h * w * D 𝔭) • (W.wide e).div (some 𝔭)) (o : c = 0 ∨ ∀ 𝔭 ∈ S, OffAux e 𝔭) : Tied W V h lip d (.on c B s w (e α)) (.on c B s w (e α')) 1 := by
  refine of_one ((eventually_ge_atTop (first (.on c B s w 0))).mono fun i p => Linked.directions (P := board (.on c B s w 0) i) e α α' S D l z H le (o.imp ?_ fun o 𝔭 m => ?_))
  · rintro rfl a; simp only [board_ideal p, mem_natIdeal (problemExponentAt_nonneg p _)]
    exact (weaken · fun _ => by simp [problemExponentAt, expo]; omega)
  obtain ⟨f, k, n⟩ := o 𝔭 m
  exact ⟨_, n, by simp [intEmb, ← k, isIntegral_one]⟩

end Tied

variable (W d lip V h P Q) in
def Joined : Prop := ∃ u, Tied W V h lip d P Q u ∧ (h < 1 → level P.B = level Q.B * down u)

theorem Iso.joined {A k t} (H : Iso P Q A k t) : Joined W V 0 lip d P Q := by
  obtain ⟨⟨_, q, rfl⟩, e⟩ := IsLocalization.exist_integer_multiples_of_finite (.powers auxMu) fun z : _ × _ => A z.1 z.2
  choose Z e using e
  replace H := H.smul q
  rw [show algebraMap _ AuxInt auxMu ^ q • A = (Matrix.of fun i j => Z (i, j)).map (algebraMap _ _) by ext1; simp [e, Algebra.smul_def (R := FldInt)]] at H
  generalize Matrix.of (α := FldInt) _ = Z at H
  obtain ⟨u, e⟩ := exists_level d (Z := Z) (.of_mul_eq_one 1 (by simpa [det_fin_two] using congrArg Prod.snd H.det))
  refine ⟨_, .of_eventually _ (((eventually_ge_atTop _).and (eventually_ge_atTop _)).mono fun i l => H.linked e l.1 (sub_le_iff_le_add.1 l.2)), fun _ => ?_⟩
  ext i j; simpa [mul_apply, e] using congr(($(H.site.symm) i j).2)

namespace Joined

theorem symm : Joined W V h lip d P Q → Joined W V h lip d Q P := fun ⟨_, c, e⟩ => ⟨_, c.symm, fun l => by simp [e l]⟩

theorem mono (l : h ≤ h') : Joined W V h lip d P Q → Joined W V h' lip d P Q := fun ⟨_, c, e⟩ => ⟨_, c.mono l, (e <| l.trans_lt ·)⟩

theorem frobenius {g c} (p : RayPrime) (i j : ℕ) (k : 0 ≤ h) (a : i ≠ 0 → V ≤ power W p (h * s)) (b : j ≠ 0 → V ≤ power W p (h * w)) :
    Joined W V h lip d (.ofPoint g s w c) (.ofPoint g (p.leg ^ i * s) (p.leg ^ j * w) c) := by
  obtain ⟨u, e, o⟩ := exists_diagonal d (x := p.gen) (Ideal.Quotient.eq.2 (datum.dvd_gen _)) ![i, j]
  refine ⟨_, .of_eventually (u := u) 0 ?_, by simp [o]⟩
  filter_upwards [eventually_ge_atTop (first (.ofPoint g s w c)), eventually_ge_atTop (first (.ofPoint g (p.leg ^ i * s) (p.leg ^ j * w) c))] with n x y
  have r (i : ℕ) (s : Leg) : (p.leg ^ i * s : Leg) = (p.1 ^ i * s : ℝ) := by rw [Leg.coe_mul, Leg.coe_pow, p.coe_leg]
  rw [add_zero]
  refine .frobenius p ![i, j] e (fun m => FractionalIdeal.coeIdeal_injective (K := Fld) ?_) ?_ rfl rfl (r ..) (r ..) k a b
  · have : ∏ i, (datum.aux (some i)).asIdeal ^ p.natCls i = natIdeal (wide p.cls) := by simp [natIdeal, p.cls_apply]
    simp only [board_ideal x, board_ideal y, p.span_gen_eq, this, FractionalIdeal.coeIdeal_mul, FractionalIdeal.coeIdeal_pow, coe_natIdeal (problemExponentAt_nonneg x m),
      coe_natIdeal (problemExponentAt_nonneg y m), coe_natIdeal (a := wide p.cls) (by rintro (_ | i) <;> simp [p.cls_apply])]
    rw [mul_pow, mul_assoc, ← zpow_natCast (ideal _), ← ideal_zsmul, ← ideal_add]; congr 2
    ext (_ | z) <;> fin_cases m <;> simp [problemExponentAt, expo, Leg.cls, RayPrime.cls] <;> omega
  have val (k : ℕ) : (p.leg ^ k).val = toAdele p.gen ^ k := by induction k <;> simp only [pow_succ, pow_zero, Leg.val_one, Leg.val_mul, p.val_leg, *]
  refine (congrArg _ ?_).trans (axes_mul (by rw [board_area x, board_area y]; simp only [Problem.ofPoint]; ac_rfl) (site_ofPoint (g := g) (s := s) (w := w) (p.leg ^ i) (p.leg ^ j)))
  simp [val]

variable (o : 1 ≤ lip)
include o

theorem trans : Joined W V h lip d P Q → Joined W V h' lip d Q R → Joined W V (h + h') lip d P R := fun ⟨_, c, e⟩ ⟨_, k, f⟩ =>
  ⟨_, c.trans k, fun l => by rw [e (by linarith [k.nonneg (by linarith)]), f (by linarith [c.nonneg (by linarith)]), map_mul, mul_assoc]⟩

theorem near (c : Near h P Q) : Joined W V (lip * h) lip d P Q := by
  induction c with try rw [mul_zero]
  | @close P v a b h x y z =>
    obtain l | l := le_or_gt 1 h
    · have l := one_le_mul_of_one_le_of_one_le o l
      exact ⟨1, fun _ => Linked.far.mono l, (absurd · l.not_gt)⟩
    have c {a : Leg} (x : ‖a‖ ≤ h) : a.log.2.2 = 0 := funext fun i => by
      have := ((norm_le_pi_norm _ i).trans ((norm_snd_le _).trans ((norm_snd_le a.log).trans x))).trans_lt l
      rw [Int.norm_eq_abs] at this; exact Int.abs_lt_one_iff.1 (mod_cast this)
    refine ⟨1, .of_one (.of_forall fun i => .close x y z rfl rfl rfl rfl ?_ ?_), by simp [level_eq_one (z.trans_lt l)]⟩ <;>
      simp [board, first, problemExponentAt, Leg.cls, c x, c y]; ac_rfl
  | basis γ l e => exact (Iso.basis γ l e).choose_spec.choose_spec.joined
  | carry γ l m e => exact (Iso.carry l m e).joined
  | mirrorOn => exact Iso.mirror.joined
  | unit k l => exact (Iso.unit k l).choose_spec.joined.symm
  | legs k s t => exact (Iso.legs s t).choose_spec.joined.symm
  | symm _ i => exact i.symm
  | trans _ _ i j => exact mul_add lip .. ▸ i.trans o j
  | mono _ l i => exact i.mono (by gcongr)

theorem exact (c : Exact W V h P Q) : Joined W V h lip d P Q := by
  induction c with
  | near n => simpa using near o n
  | frobenius p i j a b c => exact frobenius p i j a b c
  | directions e α α' S D a b c f => exact ⟨_, .directions e α α' S D a b c f (.inl rfl), by simp⟩
  | symm _ i => exact i.symm
  | trans _ _ i j => exact i.trans o j

theorem congruent (c : Congruent W V h P Q) : Joined W V (lip * h) lip d P Q := by
  induction c with
  | near n => exact near o n
  | frobenius p i j a b c => exact (frobenius p i j a b c).mono (le_mul_of_one_le_left a o)
  | directionsOn e α α' S D a b c f k => exact ⟨_, (Tied.directions e α α' S D a b c f k).mono (le_mul_of_one_le_left b o), by simp⟩
  | symm _ i => exact i.symm
  | trans _ _ i j => exact mul_add lip .. ▸ i.trans o j
  | mono _ l i => exact i.mono (by gcongr)

end Joined
end RankTwoForms.Planes.Sheets
