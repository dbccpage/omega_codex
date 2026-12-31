import Gln.GaussianModel.RationalPoints.Construction.Fourier.PoincarePairing
import Gln.GaussianModel.RationalPoints.Construction.Fourier.DivisorOfLineBundle

noncomputable section
namespace GaussianFoundations.Points.Construction
open Filter Variety LineBundle Herm Module
open Pic (Mor quad pair form)
variable {k : Type} [Field k] [Ground k] {σ τ : Type} [Fintype σ] [Fintype τ] {ξ η : LineBundle (M k)}

namespace LineBundle

theorem exists_ofDiv : ∃ O : (M k →₀ ℤ) → LineBundle (M k), (∀ D E, O (D + E) = O D * O E) ∧ ∀ D, (O D).sec = Sec D := exists_ofDiv'

def ofDiv : (M k →₀ ℤ) → LineBundle (M k) := exists_ofDiv.choose

theorem ofDiv_add (D E : M k →₀ ℤ) : ofDiv (D + E) = ofDiv D * ofDiv E := exists_ofDiv.choose_spec.1 D E
@[simp] theorem sec_ofDiv (D : M k →₀ ℤ) : (ofDiv D).sec = Sec D := exists_ofDiv.choose_spec.2 D
@[simp] theorem ofDiv_zero : ofDiv (0 : M k →₀ ℤ) = 1 := by simpa using ofDiv_add (k := k) 0 0
theorem ofDiv_sub (D E : M k →₀ ℤ) : ofDiv (D - E) = ofDiv D / ofDiv E := eq_div_of_mul_eq' (by simp [← ofDiv_add])

def divCls : (M k →₀ ℤ) →+ Pic (M k) := .mk' (fun D => (ofDiv D).cls) (by simp [ofDiv_add])

theorem exists_div (ξ : LineBundle (M k)) : ∃ D, ξ.cls = (ofDiv D).cls := by
  obtain ⟨_, _, _, _, u, v, a, b, e⟩ := ξ.exists_frames
  obtain ⟨D, d⟩ := exists_cls_of sec_ofDiv a
  obtain ⟨E, c⟩ := exists_cls_of sec_ofDiv b
  exact ⟨D - E, by simp [ofDiv_sub, ← d, ← c, ← e]⟩

end LineBundle

theorem Pic.exists_deg : ∃ d : Pic (M k) →+ ℤ, ∀ ξ : LineBundle (M k), IsSystem ξ.sec (d ξ.cls) := by
  have s : (divCls (k := k) : _ → _).Surjective := fun x => x.out.exists_div.imp fun _ e => e.symm.trans x.cls_out
  have l (D : M k →₀ ℤ) (h : divCls D = 0) : 0 ≤ D.degree := not_lt.1 fun l => by
    obtain ⟨c, m, n⟩ := cls_eq_zero.1 h
    rw [sec_ofDiv, (isSystem_sec D).eq_bot l] at m; exact n 0 (congrFun m 0)
  refine ⟨divCls.liftOfSurjective s ⟨Finsupp.degree, fun D h => le_antisymm (by simpa using l (-D) (by simpa using h)) (l D h)⟩, fun ξ => ?_⟩
  obtain ⟨D, e⟩ := ξ.exists_div
  obtain ⟨c, n, h⟩ := exists_scaled e
  exact ⟨c, D, n, by rw [show ξ.cls = divCls D from e]; simp, by simpa using h⟩

def Pic.deg : Pic (M k) →+ ℤ := Pic.exists_deg.choose

def Pic.Mor.id : Mor (M k) := Mor.of fun p => p
def Pic.Mor.proj (j : σ) : Mor (σ → M k) := Mor.of (· j)

@[simp] theorem Pic.Mor.id_apply (p : M k) : Mor.id.1 p = p := rfl
@[simp] theorem Pic.Mor.proj_apply (j) (p : σ → M k) : (Mor.proj j).1 p = p j := rfl

namespace LineBundle

def deg (ξ : LineBundle (M k)) : ℤ := Pic.deg ξ.cls

theorem isSystem (ξ : LineBundle (M k)) : IsSystem ξ.sec ξ.deg := Pic.exists_deg.choose_spec ξ

instance : FiniteDimensional k ξ.sec := ξ.isSystem.finite

@[simp] theorem deg_one : (1 : LineBundle (M k)).deg = 0 := by simp [deg]
@[simp] theorem deg_mul : (ξ * η).deg = ξ.deg + η.deg := by simp [deg]
@[simp] theorem deg_inv : ξ⁻¹.deg = -ξ.deg := by simp [deg]
@[simp] theorem deg_div : (ξ / η).deg = ξ.deg - η.deg := by simp [deg]
@[simp] theorem deg_pow (n : ℕ) : (ξ ^ n).deg = n * ξ.deg := by simp [deg]
@[simp] theorem deg_zpow (n : ℤ) : (ξ ^ n).deg = n * ξ.deg := by simp [deg]

theorem deg_eq {a} (h : IsSystem ξ.sec a) (l : 2 ≤ a) : ξ.deg = a := by
  have r := h.finrank_eq (by omega)
  obtain n | n | n := lt_trichotomy ξ.deg 0
  · rw [ξ.isSystem.eq_bot n, finrank_bot] at r; omega
  · have := (n ▸ ξ.isSystem).finrank_le_one; omega
  · exact (ξ.isSystem.finrank_eq n).symm.trans r

@[simp] theorem deg_ofDiv (D : M k →₀ ℤ) : (ofDiv D).deg = D.degree := by
  have e (D : M k →₀ ℤ) := deg_eq (sec_ofDiv D ▸ isSystem_sec D)
  have a := e (.single 0 (max 2 (2 - D.degree))); have b := e (D + .single 0 (max 2 (2 - D.degree)))
  simp only [map_add, Finsupp.degree_single, ofDiv_add, deg_mul] at a b; omega

theorem cls_ofMap_eq {φ m} (h : Morphism φ) (n : ∀ p, m p ≠ 0) (e : ∀ a, (fun p => pen (φ p) a) ∈ scaled m ξ.sec) : (ofMap φ).cls = ξ.cls := by
  choose f s e using fun a => mem_scaled.1 (e a)
  refine cls_eq_of_span (v := fun p a => f a p) (pencil_comp_mem φ ·) s fun p => ⟨pencil_ne_zero _, ?_⟩
  exact (congrArg (k ∙ ·) (funext fun a => congrFun (e a) p)).symm.trans (Submodule.span_singleton_smul_eq (n p).isUnit (f · p))

theorem quad_id : quad Mor.id = divCls (.single (0 : M k) 2) :=
  let ⟨_, n, e⟩ := forms_eq_sec (k := k) (.single () 1); cls_ofMap_eq .id n fun a => by simpa using e.le (IsForm.pen (X := M k) () a)

@[simp] theorem deg_quad_id : Pic.deg (quad (Mor.id (k := k))) = 2 := by rw [quad_id]; exact (deg_ofDiv _).trans (by simp)
@[simp] theorem deg_ofMap_id : (ofMap fun p : M k => p).deg = 2 := deg_quad_id

theorem vanishing_sec (ξ : LineBundle (M k)) (S) : vanishing ξ.sec S = scaled (theta S) (ξ / ofDiv (divOf S)).sec := by
  obtain ⟨D, e⟩ := ξ.exists_div
  obtain ⟨c, m, n⟩ := cls_eq_iff.1 e
  have a := sec_mul_eq m n (ofDiv D); have b := sec_mul_eq m n (ofDiv (D - divOf S))
  rw [sec_ofDiv, div_mul_cancel] at a; rw [sec_ofDiv, ofDiv_sub, div_mul_div_cancel] at b
  rw [a, b, vanishing_scaled n, Construction.vanishing_sec, scaled_scaled, scaled_scaled, mul_comm]

theorem generated_of_deg (h : 2 ≤ ξ.deg) : ξ.Generated := free_of_isSystem ξ.isSystem h

theorem sec_pull_eq {X Y : Type} [Variety k X] [Variety k Y] (ξ : LineBundle X) {φ : Y → X} (m : Morphism φ) (ψ : X → Y)
    (e : ∀ p, ψ (φ p) = p) (e' : ∀ p, φ (ψ p) = p) (m' : Morphism ψ := by fun_prop) : (pull φ m ξ).sec = composed φ ξ.sec :=
  le_antisymm (fun f h => mem_composed.2 ⟨_, mem_cast (comp_mem h ψ) (by simp [e']), by simp [e]⟩)
    (Submodule.map_le_iff_le_comap.2 fun _ h => comp_mem h φ)

@[simp] theorem deg_pair (c : M k) : Pic.deg (pair (Mor.id (k := k)) (Mor.const c)) = 0 := by
  have h := (ofMap fun p : M k => p).isSystem.add c
  rw [← sec_pull_eq _ (by fun_prop) (· - c) (by simp) (by simp), deg_ofMap_id, pull_ofMap _ .id] at h
  have : Pic.deg (quad (Mor.id + Mor.const c)) = 2 := deg_eq h le_rfl
  simpa [Pic.quad_add]

theorem exists_pair {x : Pic (M k)} (h : Pic.deg x = 0) : ∃ c, x = pair Mor.id (Mor.const c) := by
  have s := (x + quad Mor.id).out.isSystem
  rw [show deg (Pic.out (x + quad Mor.id)) = (ofMap fun p : M k => p).deg by rw [deg_ofMap_id]; simp [deg, h]] at s
  obtain ⟨c, m, n, e⟩ := (isSystem _).exists_translate s (by simp)
  have : quad (Mor.id + Mor.const c) = (x + quad Mor.id).out.cls := cls_ofMap_eq (m := m⁻¹) (Mor.morphism _) (by simpa) fun a => by
    rw [e, scaled_inv_scaled n]; exact mem_composed.2 ⟨_, pencil_comp_mem _ a, rfl⟩
  exact ⟨c, by simpa [Pic.quad_add, add_comm x] using this.symm⟩

theorem deg_quad (c : M k) (a : GaussianInt) : Pic.deg (quad (a • Mor.id (k := k) + Mor.const c)) = a.norm * 2 := by
  simp only [Pic.quad_add, Pic.pair_smul, ← map_smul, map_add, deg_pair]; simp [Pic.quad_smul]

theorem deg_pair_affine (b c : M k) (a : GaussianInt) : Pic.deg (pair (a • Mor.id (k := k) + Mor.const b) (Mor.const c)) = 0 := by
  simp only [map_add, AddMonoidHom.add_apply, Pic.pair_smul, ← map_smul, deg_pair]; simp

theorem deg_pull {φ : M k → M k} (m : Morphism φ) (c : M k) (a : GaussianInt) (e : ∀ s, φ s = c + a • s) : (pull φ m ξ).deg = a.norm * ξ.deg := by
  obtain ⟨b, h⟩ := exists_pair (x := 2 • ξ.cls - ξ.deg • quad Mor.id) (by simp [deg, mul_comm])
  have q : Mor.comp m Mor.id = a • Mor.id + Mor.const c := by ext; simp [e, add_comm]
  replace h := congrArg (fun x => Pic.deg (Pic.pull φ m x)) h
  simp only [map_sub, map_nsmul, map_zsmul, Pic.pull_quad, Pic.pull_pair, q, Mor.comp_const, deg_quad, deg_pair_affine] at h
  simp [deg] at h ⊢; linarith

theorem deg_pull_nsmul (n : ℕ) (m) : (pull (fun s : M k => n • s) m ξ).deg = n ^ 2 * ξ.deg := by
  rw [deg_pull m 0 n (by simp [Nat.cast_smul_eq_nsmul])]; simp [sq]

end LineBundle

theorem Pic.deg_line {φ : M k → σ → M k} (m : Morphism φ) (c : σ → M k) (t : σ → GaussianInt) (e : ∀ s j, φ s j = c j + t j • s) (N : Herm σ) :
    Pic.deg (Pic.pull φ m (Pic.L k N)) = 2 * (∑ j, ∑ l, star (t j) * N j l * t l).re := by
  let f : Herm σ →+ ℤ := .mk' (fun N => 2 * (∑ j, ∑ l, star (t j) * N j l * t l).re) (by simp [mul_add, add_mul, Finset.sum_add_distrib])
  refine DFunLike.congr_fun (hom_ext (f := deg.comp ((pull φ m).comp (L k))) (g := f) fun a => ?_) N
  have s : ∑ j, ∑ l, star (t j) * square a j l * t l = (∑ j, a j * t j).norm := by
    rw [Zsqrtd.norm_eq_mul_conj, mul_comm, star_sum, Finset.sum_mul_sum]; congr! 2; simp; ring
  simp only [f, AddMonoidHom.comp_apply, AddMonoidHom.mk'_apply, pull_square, s]
  rw [cls_ofMap ((∑ j, a j * t j) • Mor.id + Mor.const (M.row a c)) (by simp [M.row, e, Finset.sum_add_distrib, Finset.sum_smul, mul_smul, add_comm]), deg_quad]
  simp [mul_comm]

def LineBundle.HasMatrix (ξ : LineBundle (σ → M k)) (N : Herm σ) : Prop :=
  ∃ x : σ → Pic (M k), (∀ j, Pic.deg (x j) = 0) ∧ ξ.cls = Pic.L k N + ∑ j, Pic.pull (· j) (.apply j) (x j)

def Pic.ofPoint : (σ → M k) →+ Pic (σ → M k) := .mk' (fun c => ∑ j, pair (Mor.proj j) (Mor.const (c j))) (by simp [Finset.sum_add_distrib])

namespace LineBundle.HasMatrix
variable {ξ η : LineBundle (σ → M k)} {N N' : Herm σ}

theorem iff_mem : ξ.HasMatrix N ↔ ξ.cls - Pic.L k N ∈ Pic.ofPoint.range := by
  have p (j : σ) (c : M k) : Pic.pull (· j) (.apply j) (pair Mor.id (Mor.const c)) = pair (Mor.proj j) (Mor.const c) := Pic.pull_pair ..
  refine ⟨fun ⟨x, d, e⟩ => ?_, fun ⟨c, e⟩ => ⟨_, fun j => deg_pair (c j), by simp only [p]; exact eq_add_of_sub_eq' e.symm⟩⟩
  choose c h using fun j => exists_pair (d j)
  exact ⟨c, by simp [e, h, p, Pic.ofPoint]⟩

theorem of_cls (h : ξ.cls = Pic.L k N) : ξ.HasMatrix N := ⟨0, by simp, by simpa⟩
theorem cast (h : ξ.HasMatrix N) (e : N = N') : ξ.HasMatrix N' := e ▸ h

theorem mul (h : ξ.HasMatrix N) (h' : η.HasMatrix N') : (ξ * η).HasMatrix (N + N') := by
  rw [iff_mem] at *; convert add_mem h h' using 1; simp; abel

theorem inv (h : ξ.HasMatrix N) : ξ⁻¹.HasMatrix (-N) := by rw [iff_mem] at *; convert neg_mem h using 1; simp; abel
theorem div (h : ξ.HasMatrix N) (h' : η.HasMatrix N') : (ξ / η).HasMatrix (N - N') := by rw [div_eq_mul_inv, sub_eq_add_neg]; exact h.mul h'.inv

protected theorem pull (h : ξ.HasMatrix N) {φ : (τ → M k) → σ → M k} (m : Morphism φ) (c : σ → M k) (A : σ → τ → GaussianInt)
    (e : ∀ p j, φ p j = c j + M.row (A j) p) : (pull φ m ξ).HasMatrix (Herm.pull A N) := by
  obtain ⟨b, h⟩ := iff_mem.1 h
  let ψ (j : σ) : Mor (τ → M k) := ∑ l, A j l • Mor.proj l
  have s (j : σ) (c : M k) : pair (ψ j) (Mor.const c) ∈ Pic.ofPoint.range := ⟨fun l => star (A j l) • c, by simp [ψ, Pic.ofPoint, Pic.pair_smul]⟩
  have q (j : σ) : Mor.comp m (Mor.proj j) = ψ j + Mor.const (c j) := by ext; simp [ψ, e, M.row, add_comm]
  rw [iff_mem, cls_pull, eq_add_of_sub_eq' h.symm, map_add, Pic.pull_L_eq m (ψ + fun j => Mor.const (c j)) fun p j => congrArg (·.1 p) (q j), Pic.form_add,
    ← Pic.pull_L_eq (f := fun p j => M.row (A j) p) (by fun_prop) ψ (by simp [ψ, M.rows, M.row]), Pic.pull_L _ A (by intros; rfl), Pic.form_const, add_zero, add_assoc, add_sub_cancel_left]
  refine add_mem (sum_mem fun j _ => by simp only [← map_smul, ← map_sum]; exact s ..) ?_
  rw [show Pic.ofPoint b = ∑ j, _ from rfl, map_sum]
  exact sum_mem fun j _ => by simpa [Pic.pull_pair, q] using s j (b j)

theorem nsmul_add (h : ξ.HasMatrix N) {φ} (m : Morphism φ) (c) (n : ℕ) (e : ∀ p : σ → M k, φ p = c + n • p) : (pull φ m ξ).HasMatrix (n ^ 2 • N) := by
  classical
  exact (h.pull m c (fun j => Pi.single j n) (by simp [e, Nat.cast_smul_eq_nsmul])).cast (ext' fun j l => by
    simp [pull_apply, Pi.single_apply, apply_ite star]; ring)

theorem translate (h : ξ.HasMatrix N) {φ} (m : Morphism φ) (c) (e : ∀ p : σ → M k, φ p = c + p) : (pull φ m ξ).HasMatrix N := by
  simpa using h.nsmul_add m c 1 (by simpa)

theorem nsmul (h : ξ.HasMatrix N) {φ} (m : Morphism φ) (n : ℕ) (e : ∀ p : σ → M k, φ p = n • p) : (pull φ m ξ).HasMatrix (n ^ 2 • N) :=
  h.nsmul_add m 0 n (by simpa)

theorem generated (h : ξ.HasMatrix N) (e : Effective (N - 1)) : ξ.Generated := by
  classical
  obtain ⟨c, h⟩ := iff_mem.1 h
  refine ((Pic.generated_L e).mul ((Pic.generated_L .one).pull (fun p j => p j + c j))).of_cls ?_
  rw [cls_mul, cls_pull, Pic.cls_out, Pic.cls_out, Pic.pull_L_eq _ (Mor.proj + fun j => Mor.const (c j)) (by intros; rfl), Pic.form_add,
    ← Pic.pull_L_eq .id Mor.proj (by intros; rfl), eq_add_of_sub_eq' h.symm]
  simp only [one_apply, ite_smul, one_smul, zero_smul, Fintype.sum_ite_eq]; simp [Pic.ofPoint]; abel

theorem deg_line (h : ξ.HasMatrix N) {φ : M k → σ → M k} (m : Morphism φ) (c : σ → M k) (t : σ → GaussianInt) (e : ∀ s j, φ s j = c j + t j • s) :
    (pull φ m ξ).deg = 2 * (∑ j, ∑ l, star (t j) * N j l * t l).re := by
  obtain ⟨b, h⟩ := iff_mem.1 h
  have q (j : σ) : Mor.comp m (Mor.proj j) = t j • Mor.id + Mor.const (c j) := by ext; simp [e, add_comm]
  rw [deg, cls_pull, eq_add_of_sub_eq' h.symm, map_add, map_add, Pic.deg_line m c t e]
  simp only [Pic.ofPoint, AddMonoidHom.mk'_apply, map_sum, Pic.pull_pair, q, Mor.comp_const, deg_pair_affine]; simp

theorem of_deg [DecidableEq σ] {ξ : LineBundle (M k)} {q : ℤ} (h : ξ.deg = 2 * q) (j : σ) : (pull (· j) (.apply j) ξ).HasMatrix (q • square (Pi.single j 1)) := by
  refine ⟨Pi.single j (ξ.cls - q • quad Mor.id), fun l => by rw [Pi.single_apply]; split <;> simp [show Pic.deg ξ.cls = _ from h, mul_comm], ?_⟩
  rw [Fintype.sum_eq_single j fun l n => by simp [n], map_zsmul, Pic.L_square, Pic.cls_ofMap (Mor.comp (.apply j) Mor.id) (by simp)]
  simp [Pic.pull_quad]

end LineBundle.HasMatrix

variable (k) in
def torsion (n : ℕ) : AddSubgroup (M k) := (nsmulAddMonoidHom n).ker

omit [Ground k] in
@[simp] theorem mem_torsion {n : ℕ} {p : M k} : p ∈ torsion k n ↔ n • p = 0 := .rfl

instance (n : ℕ) [NeZero n] : Finite (torsion k n) :=
  ((finite_torsion (k := k) (a := n) (by simp [NeZero.ne])).subset (t := torsion k n) fun _ => by simp).to_subtype

theorem LineBundle.sec_diagonal (d : ℕ) : (diagonal (M k) (.single () d)).sec = forms (.single () d) := by
  obtain rfl | p := d.eq_zero_or_pos
  · refine le_antisymm (fun f h => ?_) fun _ => IsForm.mem_sec
    rw [Finsupp.single_zero] at *; rw [diagonal_zero, ← ofDiv_zero, sec_ofDiv, mem_sec_zero] at h
    exact h.elim fun c e => e ▸ .const c
  refine (Submodule.eq_of_le_of_finrank_eq (fun _ => IsForm.mem_sec) (Int.ofNat_inj.1 ?_)).symm
  rw [(isSystem_forms _).finrank_eq (by simpa), (isSystem _).finrank_eq (by simpa)]; simp [mul_comm]

open Polynomial in
theorem exists_polynomial_pencil_nsmul (n : ℕ) : ∃ (m : M k → k) (A : Fin 2 → k[X]), (∀ p, m p ≠ 0) ∧ (∀ a, (A a).coeff (n ^ 2) = m 0 * pen 0 a) ∧
    ∀ a x y h, (A a).eval x = m (.mk x y h) * pen (n • M.mk x y h) a := by
  obtain ⟨m, s, z⟩ := cls_eq_iff.1 (show (diagonal (M k) (.single () (n ^ 2))).cls = (ofMap (n • ·)).cls by
    rw [Pic.cls_ofMap ((n : GaussianInt) • Mor.id) (by simp [Nat.cast_smul_eq_nsmul]), Pic.quad_smul, diagonal_single]; simp [sq, mul_smul]; rfl)
  obtain ⟨c, e⟩ : ∃ c, (fun p => m (-p) * (m p)⁻¹) = fun _ => c := by
    rw [← mem_sec_zero, ← sec_ofDiv, ofDiv_zero]
    refine mem_cast (mul_mem (comp_mem s (-·)) (inv_mem s z)) (mul_inv_eq_one.2 ?_)
    simp (disch := fun_prop) [pull_ofMap]; simp [ofMap]
  have even (p : M k) : m (-p) = m p := by have a := congrFun e p; have b := congrFun e 0; have := z 0; have := z p; rw [neg_zero] at b; grind
  have f (a : Fin 2) : IsForm (X := M k) (.single () (n ^ 2)) fun p => m p * pen (n • p) a :=
    (sec_diagonal _).le (mem_cast (mul_mem s (pencil_comp_mem (n • ·) a)) (div_mul_cancel ..))
  classical
  choose A B l e using fun a => (f a).exists_polynomials 0 ()
  simp only [show ∀ f : Idx (M k) → M k, proj.symm f = f () from fun _ => rfl, Function.update_self, smul_zero] at l e
  refine ⟨m, A, z, fun a => ((l a).trans (congrArg _ Finsupp.single_eq_same)).symm, fun a x y h => ?_⟩
  have p : m (.mk x y h) * pen (n • M.mk x y h) a = _ := e a x y h
  have q : m (.mk x (-y) (by simpa)) * pen (n • M.mk x (-y) _) a = _ := e a x (-y) (by simpa)
  rw [← M.neg_mk h, even, smul_neg, M.pencil_neg₂] at q
  exact mul_left_cancel₀ Ground.two_ne (by linear_combination -p - q)

open Polynomial in
theorem card_torsion [CharZero k] (n : ℕ) : Nat.card (torsion k n) = n ^ 2 := by
  classical
  obtain rfl | _ := eq_zero_or_neZero n
  · simp [torsion, Nat.card_eq_zero_of_infinite]
  have := Fintype.ofFinite (torsion k n)
  have n₀ : (n : ℤ) ≠ 0 := by simp [NeZero.ne]
  choose Y hY using fun x : k => IsAlgClosed.exists_pow_nat_eq (x ^ 3 - x) two_pos
  apply le_antisymm
  · by_contra! l
    obtain ⟨s, e⟩ := zsmul_surjective n₀ (M.mk 0 _ (hY 0))
    have := (isSystem _).determined (S := (torsion k n : Set (M k)).toFinset) (by
      rw [deg_pull_nsmul, deg_ofDiv, degree_divOf, ← Nat.card_eq_card_toFinset]; exact_mod_cast (mul_one _).trans_lt l) _
        (comp_mem ((sec_ofDiv _).ge (theta_mem_sec {(0 : M k)})) (n • ·)) (by simp)
    simp at e; simpa [e] using congrFun this s
  obtain ⟨m, A, z, top, e⟩ := exists_polynomial_pencil_nsmul (k := k) n
  have co : IsCoprime (A 0) (A 1) := (isCoprime_iff_aeval_ne_zero_of_isAlgClosed k k _ _).2 fun x => by
    simpa [e _ x _ (hY x), z, -pencil_ne_zero] using Function.ne_iff.1 (pencil_ne_zero (n • M.mk x _ (hY x)))
  have big (c : k) : n ^ 2 ≤ (A 1 - C c * A 0).natDegree := le_natDegree_of_ne_zero (by simp [top, z])
  have w : wronskian (A 0) (A 1) ≠ 0 := fun h => by
    simpa [derivative_eq_zero.1 (co.wronskian_eq_zero_iff.1 h).2, NeZero.ne] using big 0
  obtain ⟨c, hc⟩ := Infinite.exists_notMem_finset ({0, 1, -1} ∪ (wronskian (A 0) (A 1)).roots.toFinset.image fun x => (A 1).eval x / (A 0).eval x)
  have y₀ : Y c ≠ 0 := by have := hY c; simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_singleton, not_or] at hc; obtain ⟨⟨_, _, _⟩, -⟩ := hc; grind only
  have root (x : k) (r : (A 1).eval x = c * (A 0).eval x) : (A 0).eval x ≠ 0 ∧ ∃ s, n • s = M.mk c _ (hY c) ∧ pen s 1 = x := by
    simp only [e _ x _ (hY x)] at r ⊢
    cases q : n • M.mk x _ (hY x) using M.cases with
    | zero => simp [q, z] at r
    | mk a b h =>
      obtain rfl : a = c := by simpa [q, z, mul_comm c] using r
      refine ⟨by simp [z], ?_⟩
      obtain rfl | rfl := sq_eq_sq_iff_eq_or_eq_neg.1 (h.trans (hY a).symm)
      exacts [⟨_, q, rfl⟩, ⟨-M.mk x _ (hY x), by rw [smul_neg, q]; simp, by simp⟩]
  have sep : (A 1 - C c * A 0).Separable := (isCoprime_iff_aeval_ne_zero_of_isAlgClosed k k _ _).2 fun x => by
    by_contra! h
    simp [sub_eq_zero] at h
    exact hc (Finset.mem_union_right _ (Finset.mem_image.2 ⟨x, by simp [w]; simp [wronskian, h]; ring, div_eq_of_eq_mul (root x h.1).1 h.1⟩))
  obtain ⟨b, hb⟩ := zsmul_surjective n₀ (M.mk c _ (hY c))
  simp only [natCast_zsmul] at hb
  grw [big c, ← IsAlgClosed.card_roots_eq_natDegree, ← Multiset.toFinset_card_of_nodup (nodup_roots sep), Nat.card_eq_fintype_card]
  refine Finset.card_le_card_of_surjOn (s := .univ) (fun t : torsion k n => pen (t + b : M k) 1) fun x h => ?_
  obtain ⟨-, s, q, r⟩ := root x (by simpa [sub_eq_zero] using isRoot_of_mem_roots (Multiset.mem_toFinset.1 h))
  exact ⟨⟨s - b, by simp [smul_sub, q, hb]⟩, by simp, by simpa⟩

end GaussianFoundations.Points.Construction
