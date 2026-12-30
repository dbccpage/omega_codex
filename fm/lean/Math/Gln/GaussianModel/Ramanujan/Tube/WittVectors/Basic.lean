import Gln.GaussianModel.Ramanujan.Tube.WittVectors.GhostComponents

noncomputable section
namespace RamanujanBound
open MvPolynomial IsLocalRing
variable {F : Local} {R S T : Type} [CommRing R] [CommRing S] [CommRing T]

@[ext] structure Witt (ι : F.𝔽 →+* R) where
  coeff : ℕ → R

namespace Witt
open Ghost
variable {ι : F.𝔽 →+* R} {κ : F.𝔽 →+* S} {μ : F.𝔽 →+* T} {τ : Type}

variable (ι) in
def op (Φ : MvPolynomial τ F.O) (x : τ → Witt ι) : Witt ι := ⟨fun i => eval₂Hom (ι.comp (residue _)) (fun a => (x a.1).coeff a.2) (poly Φ i)⟩

instance instZero : Zero (Witt ι) := ⟨⟨fun _ => 0⟩⟩
instance instOne : One (Witt ι) := ⟨⟨fun i => if i = 0 then 1 else 0⟩⟩
instance instAdd : Add (Witt ι) := ⟨fun x y => op ι (X 0 + X 1) ![x, y]⟩
instance instMul : Mul (Witt ι) := ⟨fun x y => op ι (X 0 * X 1) ![x, y]⟩
instance instNeg : Neg (Witt ι) := ⟨fun x => op ι (-X ()) fun _ => x⟩

namespace Ghost
variable (ι) in
def ev : MvPolynomial R F.O →+* R := eval₂Hom (ι.comp (residue _)) id

@[simp] theorem ev_X (a : R) : ev ι (X a) = a := by simp [ev]
@[simp] theorem ev_C (c : F.O) : ev ι (C c) = ι (residue _ c) := by simp [ev]

def Rep (x : Witt ι) (s : ℕ → MvPolynomial R F.O) : Prop :=
  ∃ y, (∀ i, ev ι (y i) = x.coeff i) ∧ ∀ n, algebraMap F.O _ F.ϖ ^ n ∣ ghost F y n - s n

variable {x y : Witt ι} {s t : ℕ → MvPolynomial R F.O}

theorem rep (x : Witt ι) : Rep x (ghost F fun i => X (x.coeff i)) := ⟨fun i => X (x.coeff i), by simp⟩

theorem Rep.congr (h : Rep x s) (e : ∀ n, algebraMap F.O _ F.ϖ ^ n ∣ s n - t n) : Rep x t :=
  h.imp fun _ h => ⟨h.1, fun n => by simpa using (h.2 n).add (e n)⟩

theorem Rep.eq (h : Rep x s) (h' : Rep y t) (e : s = t) : x = y := by
  subst e
  obtain ⟨a, e, h⟩ := h
  obtain ⟨b, e', h'⟩ := h'
  ext i
  have := dvd_of_ghost (x := a) (y := b) (fun n _ => by simpa using (h n).sub (h' n)) (Nat.lt_succ_self i)
  simpa [e, e', sub_eq_zero] using map_dvd (ev ι) this

theorem Rep.op (Φ : MvPolynomial τ F.O) {x : τ → Witt ι} {s : τ → ℕ → MvPolynomial R F.O} (h : ∀ a, Rep (x a) (s a)) :
    Rep (op ι Φ x) fun n => aeval (s · n) Φ := by
  choose y e h using h
  refine .congr ⟨_, fun i => ?_, ghost_poly Φ y⟩ fun n => ?_
  · simp only [Witt.op, map_aeval, e]; congr 2; ext; simp
  · simp only [← Ideal.mem_span_singleton, ← Ideal.Quotient.eq, map_aeval] at h ⊢; simp only [h]

theorem Rep.add (h : Rep x s) (h' : Rep y t) : Rep (x + y) (s + t) :=
  (Rep.op (X 0 + X 1) (x := ![x, y]) (s := ![s, t]) (by simp [h, h'])).congr (by simp)

theorem Rep.mul (h : Rep x s) (h' : Rep y t) : Rep (x * y) (s * t) :=
  (Rep.op (X 0 * X 1) (x := ![x, y]) (s := ![s, t]) (by simp [h, h'])).congr (by simp)

theorem Rep.neg (h : Rep x s) : Rep (-x) (-s) := (Rep.op (-X ()) fun _ => h).congr (by simp)

theorem rep_single (a : MvPolynomial R F.O) : Rep (⟨fun i => if i = 0 then ev ι a else 0⟩ : Witt ι) (term F 0 a) :=
  ⟨fun i => if i = 0 then a else 0, by simp [apply_ite (ev ι)], by rintro (_ | n) <;> simp [ghost, Finset.sum_range_succ', term]⟩

theorem rep_zero : Rep (0 : Witt ι) 0 := ⟨0, fun _ => map_zero _, by simp [ghost, term]⟩

theorem rep_one : Rep (1 : Witt ι) 1 := by
  have := (rep_single (ι := ι) 1).congr (t := 1) (by simp [term]); rwa [map_one] at this

theorem rep_const (c : F.O) : Rep (op ι (C c) Empty.elim) (algebraMap _ _ c) := (Rep.op (C c) (s := Empty.elim) nofun).congr (by simp)
end Ghost

instance instCommRing : CommRing (Witt ι) := .ofMinimalAxioms
  (fun x y z => (((rep x).add (rep y)).add (rep z)).eq ((rep x).add ((rep y).add (rep z))) (add_assoc ..))
  (fun x => (rep_zero.add (rep x)).eq (rep x) (zero_add _))
  (fun x => ((rep x).neg.add (rep x)).eq rep_zero (neg_add_cancel _))
  (fun x y z => (((rep x).mul (rep y)).mul (rep z)).eq ((rep x).mul ((rep y).mul (rep z))) (mul_assoc ..))
  (fun x y => ((rep x).mul (rep y)).eq ((rep y).mul (rep x)) (mul_comm ..))
  (fun x => (rep_one.mul (rep x)).eq (rep x) (one_mul _))
  fun x y z => ((rep x).mul ((rep y).add (rep z))).eq (((rep x).mul (rep y)).add ((rep x).mul (rep z))) (mul_add ..)

instance : Algebra F.O (Witt ι) := RingHom.toAlgebra
  { toFun c := op ι (C c) Empty.elim
    map_one' := (rep_const 1).eq rep_one (map_one _)
    map_zero' := (rep_const 0).eq rep_zero (map_zero _)
    map_add' a b := (rep_const _).eq ((rep_const a).add (rep_const b)) (map_add ..)
    map_mul' a b := (rep_const _).eq ((rep_const a).mul (rep_const b)) (map_mul ..) }

@[simp] theorem coeff_zero (i : ℕ) : (0 : Witt ι).coeff i = 0 := rfl
theorem coeff_one (i : ℕ) : (1 : Witt ι).coeff i = if i = 0 then 1 else 0 := rfl

theorem map_op (g : R →+* S) (h : ∀ c, g (ι c) = κ c) (Φ : MvPolynomial τ F.O) {x : τ → Witt ι} {y : τ → Witt κ}
    (e : ∀ a i, g ((x a).coeff i) = (y a).coeff i) : ⟨fun i => g ((op ι Φ x).coeff i)⟩ = op κ Φ y := by
  ext; simp only [op, map_eval₂Hom, e]; congr 2; ext; simp [h]

def map (g : R →+* S) (h : ∀ c, g (ι c) = κ c) : Witt ι →ₐ[F.O] Witt κ where
  toFun x := ⟨fun i => g (x.coeff i)⟩
  map_zero' := by ext; simp
  map_one' := by ext; simp [coeff_one]
  map_add' _ _ := map_op g h _ (by simp)
  map_mul' _ _ := map_op g h _ (by simp)
  commutes' _ := map_op g h _ nofun

@[simp] theorem coeff_map (g : R →+* S) (h : ∀ c, g (ι c) = κ c) (x : Witt ι) (i : ℕ) : (map g h x).coeff i = g (x.coeff i) := rfl

theorem Ghost.Rep.coeff_zero {x : Witt ι} {s} (h : Rep x s) : x.coeff 0 ^ F.p ^ F.f = ev ι (s 1) := by
  obtain ⟨y, e, h⟩ := h
  simpa [ghost, term, e, sub_eq_zero] using map_dvd (ev ι) (h 1)

theorem coeff_op_zero (Φ : MvPolynomial τ F.O) (x : τ → Witt ι) : (op ι Φ x).coeff 0 = eval₂Hom (ι.comp (residue _)) (fun a => (x a).coeff 0) Φ := by
  let y (a) : Witt (C : F.𝔽 →+* MvPolynomial R F.𝔽) := ⟨fun i => X ((x a).coeff i)⟩
  have e : (op C Φ y).coeff 0 = eval₂Hom (C.comp (residue _)) (fun a => (y a).coeff 0) Φ := by
    apply iterateFrobenius_inj _ F.p F.f
    rw [iterateFrobenius_def, (Rep.op Φ fun a => rep (y a)).coeff_zero, map_aeval, map_eval₂Hom]
    congr 2
    · ext : 1; simp [iterateFrobenius_def, ← map_pow, F.pow_p_pow dvd_rfl, -map_pow]; rw [← C_pow, F.pow_p_pow dvd_rfl]
    · ext : 1; simp [ghost, term, iterateFrobenius_def]
  rw [← map_op (ι := C) (eval₂Hom ι id) (by simp) Φ (x := y) (y := x) (by simp [y])]
  simp only [e, map_eval₂Hom]; congr 2 <;> ext <;> simp [y]

def res : Witt ι →+* R where
  toFun x := x.coeff 0
  map_zero' := rfl
  map_one' := rfl
  map_add' _ _ := (coeff_op_zero ..).trans (by simp)
  map_mul' _ _ := (coeff_op_zero ..).trans (by simp)

theorem res_apply (x : Witt ι) : res x = x.coeff 0 := rfl
@[simp] theorem res_algebraMap (c : F.O) : res (algebraMap F.O (Witt ι) c) = ι (residue _ c) := (coeff_op_zero ..).trans (by simp)
@[simp] theorem res_map (g : R →+* S) (h : ∀ c, g (ι c) = κ c) (x : Witt ι) : res (map g h x) = g (res x) := rfl

variable (ι) in
def teich : R →*₀ Witt ι where
  toFun a := ⟨fun i => if i = 0 then a else 0⟩
  map_zero' := by ext; simp
  map_one' := rfl
  map_mul' a b := by
    have := (rep_single (ι := ι) (X a * X b)).eq ((rep_single (X a)).mul (rep_single (X b))) (by ext : 1; simp [term, mul_pow])
    rwa [map_mul, ev_X, ev_X] at this

theorem coeff_teich (a : R) (i : ℕ) : (teich ι a).coeff i = if i = 0 then a else 0 := rfl
@[simp] theorem coeff_teich_succ (a : R) (i : ℕ) : (teich ι a).coeff (i + 1) = 0 := rfl
@[simp] theorem res_teich (a : R) : res (teich ι a) = a := rfl
@[simp] theorem map_teich (g : R →+* S) (h : ∀ c, g (ι c) = κ c) (a : R) : map g h (teich ι a) = teich κ (g a) := by
  ext; simp [coeff_teich, apply_ite g]

variable (ι) in
def ϖ : Witt ι := algebraMap F.O _ F.ϖ

@[simp] theorem algebraMap_ϖ : algebraMap F.O _ F.ϖ = ϖ ι := rfl
@[simp] theorem res_ϖ : res (ϖ ι) = 0 := (res_algebraMap _).trans (by simp)
@[simp] theorem map_ϖ (g : Witt ι →ₐ[F.O] Witt κ) : g (ϖ ι) = ϖ κ := g.commutes _

@[simp] theorem coeff_ϖ_mul (x : Witt ι) (i : ℕ) : (ϖ ι * x).coeff (i + 1) = x.coeff i ^ F.p := by
  suffices ϖ ι * x = ⟨fun i => i.casesOn 0 fun i => x.coeff i ^ F.p⟩ by rw [this]
  refine ((rep_const F.ϖ).mul (rep x)).eq ⟨fun i => i.casesOn 0 fun i => X (x.coeff i) ^ F.p, by rintro (_ | _) <;> simp, ?_⟩ rfl
  rintro (_ | n)
  · simp
  rw [Pi.mul_apply, ghost, ghost, Finset.sum_range_succ', Finset.sum_range_succ, mul_add, Finset.mul_sum, add_sub_add_comm, ← Finset.sum_sub_distrib]
  refine (Finset.dvd_sum fun i m => ?_).add (by simp [term, ← mul_assoc, ← pow_succ'])
  have := le_mul (F := F) (n + 1)
  have := Finset.mem_range.1 m
  convert dvd_zero _
  simp only [term, Pi.algebraMap_apply]
  rw [show F.f * (n + 1) - i = F.f * (n + 1) - (i + 1) + 1 by omega]; ring

theorem coeff_add_of_disjoint {x y : Witt ι} (h : ∀ i, x.coeff i = 0 ∨ y.coeff i = 0) (i : ℕ) : (x + y).coeff i = x.coeff i + y.coeff i := by
  classical
  suffices x + y = ⟨x.coeff + y.coeff⟩ by rw [this]; rfl
  let l (a : R) : MvPolynomial R F.O := if a = 0 then 0 else X a
  have e (a) : ev ι (l a) = a := by by_cases h : a = 0 <;> simp [l, h]
  have r (x : Witt ι) : Rep x (ghost F fun i => l (x.coeff i)) := ⟨_, fun _ => e _, by simp⟩
  refine ((r x).add (r y)).eq ⟨fun i => l (x.coeff i) + l (y.coeff i), by simp [e], fun n => ?_⟩ rfl
  simp only [Pi.add_apply, ghost, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
  exact Finset.dvd_sum fun i _ => by obtain h | h := h i <;> simp [h, show l 0 = 0 by simp [l], term]

attribute [irreducible] op

variable (ι) in
def frob (e : ℕ) : R →+* R where
  toFun a := a ^ F.p ^ e
  map_zero' := by simp
  map_one' := by simp
  map_mul' _ _ := mul_pow ..
  map_add' a b := by
    nontriviality R
    have := charP_of_injective_ringHom ι.injective F.p
    exact add_pow_char_pow ..

@[simp] theorem frob_apply (e : ℕ) (a : R) : frob ι e a = a ^ F.p ^ e := rfl

def σ : Witt ι →ₐ[F.O] Witt ι := map (frob ι F.f) fun c => by rw [frob_apply, ← map_pow, F.pow_p_pow dvd_rfl]

@[simp] theorem coeff_σ (x : Witt ι) (i : ℕ) : (σ x).coeff i = x.coeff i ^ F.q := by rw [F.q_eq]; rfl
@[simp] theorem res_σ (x : Witt ι) : res (σ x) = res x ^ F.q := coeff_σ x 0
@[simp] theorem σ_teich (a : R) : σ (teich ι a) = teich ι (a ^ F.q) := by rw [σ, map_teich, F.q_eq]; rfl
theorem map_σ (g : R →+* S) (h : ∀ c, g (ι c) = κ c) (x : Witt ι) : map g h (σ x) = σ (map g h x) := by ext; simp

theorem map_injective {g : R →+* S} (h : ∀ c, g (ι c) = κ c) (inj : Function.Injective g) : Function.Injective (map g h) :=
  fun _ _ e => by ext i; exact inj congr(($e).coeff i)

theorem map_surjective {g : R →+* S} (h : ∀ c, g (ι c) = κ c) (sur : Function.Surjective g) : Function.Surjective (map g h) :=
  fun x => ⟨⟨fun i => (sur (x.coeff i)).choose⟩, by ext i; exact (sur _).choose_spec⟩

end Witt

variable (F R) in
abbrev Local.W [Algebra F.𝔽 R] : Type := Witt (algebraMap F.𝔽 R)

def Witt.mapₐ [Algebra F.𝔽 R] [Algebra F.𝔽 S] (g : R →ₐ[F.𝔽] S) : F.W R →ₐ[F.O] F.W S := Witt.map g.toRingHom g.commutes

@[simp] theorem Witt.coeff_mapₐ [Algebra F.𝔽 R] [Algebra F.𝔽 S] (g : R →ₐ[F.𝔽] S) (x : F.W R) (i : ℕ) : (mapₐ g x).coeff i = g (x.coeff i) := rfl

end RamanujanBound
