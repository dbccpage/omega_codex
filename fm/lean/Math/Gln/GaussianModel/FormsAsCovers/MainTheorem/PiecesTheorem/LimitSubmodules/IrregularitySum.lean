import Gln.GaussianModel.FormsAsCovers.MainTheorem.PiecesTheorem.LimitSubmodules.TwistInequalities

noncomputable section
namespace FormsAsCovers.Summit.Prime.Ends
open QuaternionForms hiding len img
open GaussianFoundations GaussianFoundations.Laurent Grand Grand.Variety Model Model.Over FormsAsCovers.Tuples
open Grand.Limit (Divisors)
open Yoneda hiding stack blocks along
open RamanujanBound.Koszul (coef)

variable {P κ ν : Type} [Divisors P] [Fintype κ] [DecidableEq κ] [Fintype ν] [DecidableEq ν] {d : ℕ} {X : Model P d} {Y : X.Over} {H : (convex P).Convex} {h : Deg H}

section
variable {L : Lin} [Tensor L] [Complete L] [Products L] {Z : L.Sub Unit}

theorem rk_img_eq (a : Op L) (Z : L.Sub Unit) : rk (img a Z) = mass ((inside Z).map (left a)) := by rw [← inside_img, mass, Rk_inside, ENNReal.toReal_ofReal (rk_nonneg _)]

theorem rk_img_le (a : Op L) (Z : L.Sub Unit) : rk (img a Z) ≤ rk Z :=
  (rk_img_eq ..).trans_le (ENNReal.toReal_le_of_le_ofReal (rk_nonneg _) (((Rk.anti_right (Submodule.map_bot _).le).trans (Rk.map_le (left a) (inside Z) ⊥)).trans (Rk_inside _).le))

theorem Keeps.mem {a x : Op L} (k : Keeps a Z) (m : x ∈ inside Z) : a * x ∈ inside Z := le_trans ((inside_img a Z).ge ⟨x, m, rfl⟩) k

theorem mass_eq_sum {J : Submodule (Op L)ᵐᵒᵖ (Op L)} {e : ν → Op L} (o : CompleteOrthogonalIdempotents e) (k : ∀ i, ∀ x ∈ J, e i * x ∈ J) : mass J = ∑ i, mass (J.map (left (e i))) := by
  have inj : Function.Injective (LinearMap.pi fun i => left (e i)) := Function.LeftInverse.injective (g := (∑ i, · i)) fun x => (Finset.sum_mul ..).symm.trans (by rw [o.complete, one_mul])
  rw [mass, ← Rk.map_eq inj, Submodule.map_bot, ← Submodule.pi_univ_bot, show J.map _ = .pi .univ fun i => J.map (left (e i)) from le_antisymm ?_ fun v m => ?_, Rk.pi]
  · exact ENNReal.toReal_sum fun _ _ => Rk_finite _ _
  · rintro _ ⟨x, m, rfl⟩ i _; exact ⟨x, m, rfl⟩
  choose x mem eq using (m · trivial)
  exact ⟨∑ i, e i * x i, J.sum_mem fun i _ => k i _ (mem i), funext fun i => by simp [← eq, ← mul_assoc, o.mul_eq]⟩

end

variable {l : κ × ν → ℕ}

theorem val_place (k : ν) (x m) : (place (Y := Y) (l := l) (h := h) (·, k) x m).1 = Matrix.blockDiagonal (Pi.single k (.of fun i j _ => (x i j).1)) := Matrix.ext fun ⟨i, a⟩ ⟨j, b⟩ => by
  simp only [place, AddSubmonoidClass.coe_finsetSum, Matrix.sum_apply, alone, Matrix.single_apply, Matrix.blockDiagonal_apply]
  obtain rfl | n := eq_or_ne k a
  exacts [by by_cases e : k = b <;> simp [e, ite_and], by simp [n]]

theorem val_cut (k : ν) : (cut (Y := Y) (l := l) (h := h) (·, k)).1 = Matrix.blockDiagonal (Pi.single k 1) :=
  (val_place ..).trans (congrArg _ (congrArg _ (Matrix.map_one (fun x : Subring.center Y.Ring => fun _ => x.1) rfl rfl)))

variable {B : Ground} {A : B.Tame tripleUltrafilter} {R : Inner Y H A} (G : R.Folding (l · • h)) {Z : A.L.Sub Unit} (keeps : ∀ s, Lies B.rows (G.fold s) → Keeps (G.fold s) Z)
include keeps

theorem keeps_place (k : ν) (x m) : Keeps (G.fold (place (·, k) x m)) Z := keeps _ <| (G.lies_fold (S := ∅) <| .of_fixed fun γ => by
  rw [val_place]; ext ⟨i, a⟩ ⟨j, b⟩ q : 2
  simp only [Matrix.smul_apply, Pi.smul_apply, Matrix.blockDiagonal_apply, Pi.single_apply]; split_ifs; exacts [smul_central γ _, smul_zero γ, smul_zero γ]).mono (by simp)

theorem irregularity_eq (D : blocks Y (l · • h)) (x : ν → κ → κ → Subring.center Y.Ring) (m) (e : D.1 = Matrix.blockDiagonal fun k => .of fun i j _ => (x k i j : Subring.center Y.Ring).1) :
    rk Z - 2 * rk (img (G.fold D) Z) = ∑ k, (rk (img (G.fold (cut (·, k))) Z) - 2 * rk (img (G.fold (place (·, k) (x k) ((m : ∀ k, _) k))) Z)) := by
  have o : CompleteOrthogonalIdempotents fun k : ν => G.fold (cut (·, k)) := CompleteOrthogonalIdempotents.map (f := G.fold) (e := fun k : ν => cut (·, k)) <|
    (CompleteOrthogonalIdempotents.map_injective_iff (blocks Y (l · • h)).subtype Subtype.val_injective).1 <| by
      convert (CompleteOrthogonalIdempotents.single fun _ : ν => Matrix κ κ (ℕ × ℕ × ℕ → Y.Ring)).map (Matrix.blockDiagonalRingHom κ ν _) using 1; exact funext val_cut
  have comm (k) : cut (·, k) * D = place (·, k) (x k) (m k) ∧ D * cut (·, k) = place (·, k) (x k) (m k) := by
    simp only [Subtype.ext_iff, Subring.coe_mul, val_cut, val_place, e, ← Matrix.blockDiagonal_mul]
    constructor <;> exact congrArg _ (funext fun j => by by_cases j = k <;> simp [*])
  rw [Finset.sum_sub_distrib, ← Finset.mul_sum]; nth_rw 1 [← show img 1 Z = Z from Tuples.img_one]; simp only [rk_img_eq]
  rw [mass_eq_sum o, mass_eq_sum (J := .map (left (G.fold D)) _) o]
  · simp only [← (comm _).1, map_mul, ← inside_img, img_mul, Tuples.img_one]
  · rintro k _ ⟨y, mem, rfl⟩
    exact ⟨_, Keeps.mem (keeps_place G keeps k _ _) mem, show G.fold D * (G.fold (cut (·, k)) * y) = _ * (G.fold D * y) by simp only [← mul_assoc, ← map_mul, comm]⟩
  rw [← inside_img, Tuples.img_one]; exact fun k _ => Keeps.mem (keeps_place G keeps k _ _)

theorem contractible (k : ν) {x y : Matrix κ κ (Subring.center Y.Ring)} (m) (n : ∀ i j, (y i j).1 ∈ Y.all.sec ↑(l (i, k) • h - l (j, k) • h)) (e : x * y + y * x = 1) :
    rk (img (G.fold (cut (·, k))) Z) ≤ 2 * rk (img (G.fold (place (·, k) x m)) Z) := by
  have eq : cut (l := l) (h := h) (·, k) = place (·, k) x m * place (·, k) y n + place (·, k) y n * place (·, k) x m := Subtype.ext <| by
    simp only [Subring.coe_add, Subring.coe_mul, val_cut, val_place k x m, val_place k y n, ← Matrix.blockDiagonalRingHom_apply, ← map_mul, ← map_add, ← Pi.single_mul, ← Pi.single_add]
    have k := congrArg ((Pi.constRingHom (ℕ × ℕ × ℕ) _).comp (Subring.center Y.Ring).subtype).mapMatrix e.symm
    rw [map_one, map_add, map_mul, map_mul] at k; exact congrArg _ (congrArg _ k)
  rw [eq, map_add, map_mul, map_mul, two_mul]
  refine (rk_mono (img_add_le ..)).trans ((rk_sup_le ..).trans ?_)
  rw [img_mul, img_mul]; exact add_le_add (rk_mono (img_mono (keeps_place G keeps k y n))) (rk_img_le ..)

omit keeps

theorem exists_contract {C σ : Type} [CommRing C] [LinearOrder σ] [Fintype σ] {x : σ → C} {i} (e : x i = 1) : 
    ∃ y : Matrix (Finset σ) (Finset σ) C, (∀ U T, ∃ n : ℤ, n = y U T) ∧ .of (coef x) * y + y * .of (coef x) = 1 := by
  let c : Module.End C (Finset σ → C) := .pi fun T => if i ∈ T then 0 else RamanujanBound.Koszul.sign i T • .proj (insert i T)
  have val (v) : c v = RamanujanBound.Koszul.contract i v := funext fun T => by by_cases m : i ∈ T <;> simp [c, RamanujanBound.Koszul.contract, m]
  have diff (v : Finset σ → C) : (Matrix.of (coef x)).mulVec v = RamanujanBound.Koszul.d x v := funext fun _ => by rw [RamanujanBound.Koszul.d_eq_sum]; rfl
  exact ⟨LinearMap.toMatrix' c, fun U T => ⟨RamanujanBound.Koszul.contract i (Pi.single T 1) U, by simp [val, RamanujanBound.Koszul.contract, Pi.single_apply]⟩, Matrix.ext_iff_mulVec.2 fun v => funext fun T => by
    simp only [Matrix.add_mulVec, ← Matrix.mulVec_mulVec, LinearMap.toMatrix'_mulVec, val, diff, Pi.add_apply, RamanujanBound.Koszul.d_contract, e, one_smul, Matrix.one_mulVec]⟩

variable {F : Type} [OpField F] [Consts Y.C F] [Serves Y.C F] {S : Exchange Y.C F} {T : NearSectionPair H S} {V : Wide Y H} {N : Sites T A} {M : Y.Mod H} {K₀ : Products.GradedSubmodules M} {E : Term Y H} {o : Deg H}
  {l : Finset (Fin (d + 1)) × ν → ℕ} {σ : Scaled (Y := Y) (Products.GradedSubmodules.quot K₀) N o (l · • E.h)} {m : ℝ} {W : E.Twists σ m}

theorem Term.Twists.Good.irregularity_le {K γ model} (g : W.Good (V := V) K Z γ model) (D : blocks Y (l · • E.h)) {x : ν → Fin (d + 1) → Subring.center Y.Ring}
    (e : D.1 = Matrix.blockDiagonal fun k => .of fun i j _ => (coef (x k) i j).1)
    (all : ∀ k, ∃ a, (x k 0 = 1 ∧ ∀ U, l (U, k) = a) ∨ x k = E.x ∧ (∀ U, l (U, k) = a + U.card * E.step) ∧ E.margin ≤ a ∧ a + E.margin ≤ E.q) :
    rk Z - 2 * rk (img (σ.G.fold D) Z) ≤ Fintype.card ν • max 0 (E.cost * (E.C * (g.r E.q - E.l * g.r 0 + (E.C * E.ε + 2 * E.δ) * m) + E.η * m)) := by
  have keeps (s) (o : Lies B.rows (σ.G.fold s)) := g.keeps s (o.mono (Set.subset_compl_comm.1 ((Set.image_subset_range ..).trans N.range_site.le)))
  have mem (k i j) : (coef (x k) i j).1 ∈ Y.all.sec ↑(l (i, k) • E.h - l (j, k) • E.h) := by simpa only [e, Matrix.blockDiagonal_apply_eq, Matrix.of_apply] using D.2 (i, k) (j, k) 0
  rw [irregularity_eq σ.G keeps D (coef <| x ·) mem e]
  refine Finset.sum_le_card_nsmul _ _ _ fun k _ => ?_
  obtain ⟨a, ⟨one, flat⟩ | ⟨same, step, p, q⟩⟩ := all k
  · obtain ⟨y, int, e⟩ := exists_contract one
    exact le_max_of_le_left (sub_nonpos.2 (contractible σ.G keeps k (y := y) (mem k)
      (fun i j => (int i j).elim fun n e => by rw [← e, flat, flat, Subring.coe_intCast, ← zsmul_one]; exact zsmul_mem (Y.all.one_mem_sub _) n) e))
  exact le_max_of_le_right (by simpa only [← same] using g.fault (f := (·, k)) (same ▸ mem k) (Prod.mk_left_injective k) step p q)

end FormsAsCovers.Summit.Prime.Ends
