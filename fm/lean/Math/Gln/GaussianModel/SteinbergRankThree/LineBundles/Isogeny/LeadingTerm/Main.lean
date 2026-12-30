import Gln.GaussianModel.SteinbergRankThree.LineBundles.Isogeny.LeadingTerm.Kunneth
import Gln.GaussianModel.SteinbergRankThree.LineBundles.Isogeny.LeadingTerm.TopFormProduct
import Gln.GaussianModel.SteinbergRankThree.LineBundles.IntersectionForm.Quotient.ForestDimension
import Gln.GaussianModel.SteinbergRankThree.LineBundles.IntersectionNumber.ThickGraph

noncomputable section
namespace SteinbergRankThree.Bundles
open GaussianFoundations Maass RankTwoForms Half Lam Curves Function Isogeny.Leading

variable [Datum] [TatePeriod] {σ : Scale} {K : Lin} [Tensor K] [ValuedField K] [AdicField σ K] {I A κ : Type} [Fintype I] [Fintype A] [DecidableEq A] [DecidableEq κ]

def Twist.unit (τ : Twist K) : ℝ := (∏ k, realModuleDim₂ ((τ.torus k).sections (Torus.polarisation.cocycle 1))) ^ 2 / 16

theorem Twist.unit_pos (τ : Twist K) : 0 < τ.unit := div_pos (pow_pos (Finset.prod_pos fun k _ =>
  let ⟨c, p, e⟩ := (τ.torus k).exists_realModuleDim_sections_eq Torus.polarisation; by simpa [e 1]) _) (by simp)

theorem Pieces.Saturates.toReal_length {M : Weights} {V : Type} [AddCommGroup V] [Module (UnitBallSubring₆ K) V] {φ : M.S →+* Module.End (UnitBallSubring₆ K) V} {A B : Pieces φ}
    (h : A.Saturates B) {a b : M.nef} {δ} (p : 0 ≤ δ) (w : b - a = M.wt δ) (c) :
    (((A.modulo B).quot a b).length c).toReal = Bundles.rlen (A.obj (b + c)) (A.obj (a + c)) - Bundles.rlen (B.obj (b + c)) (B.obj (a + c)) := by
  have e := h.length_add p w c
  have ⟨x, y⟩ := ENNReal.add_ne_top.1 (e.trans_ne ((h.flat.near p w).finite c))
  rw [Bundles.rlen, ← e, ENNReal.toReal_add x y, Bundles.rlen, add_sub_cancel_right]

namespace Leading

def torusWt (b : I × Fin 2) : (weights I).Λ := (⟨_, Map.tame_y I b⟩, 0)

theorem torusWt_nef (b : I × Fin 2) : torusWt b ∈ (weights I).nef := ⟨Map.nef _ (nef_line _), le_rfl⟩

def link (b c : I) : Line.tame (Tr Empty I) (polar Empty I) := ⟨poincare Empty b c, tame_poincare b c⟩

def yNef (b : I) : nefSubmonoid Empty I := ⟨⟨_, Map.tame_y Empty b⟩, Map.nef _ (nef_line _)⟩

def mulNef (b c : I) : nefSubmonoid Empty I :=
  have n := (Map.mul Empty b c).nef (nef_line (H := Odometer) Torus.polarisation)
  ⟨⟨_, by
    obtain ⟨ν, k, a, e⟩ := (Line.Tame.add (link b c).2 (((Map.tame_y Empty b).add (Map.tame_y Empty c)).nsmul 3)).1
    refine ⟨⟨_, k, (n.add n).add a, fun γ z => .trans ?_ (e γ z)⟩, _, 0, n, by simp⟩
    change (_ + (_ + _ + ν)).factor γ z = (3 • square Empty b c + 3 • (_ + _) + ν).factor γ z
    congr 1; simp only [square, AddMonoidHom.sub_apply]; module⟩, n⟩

theorem map_poincare (f : Line.tame (Tr Empty I) (polar Empty I) →+ ℝ) (h : ∀ μ ν : nefSubmonoid Empty I, μ.1.1.factor = ν.1.1.factor → f μ = f ν) (b c : I) :
    f (link b c) = 3 * (f (mulNef b c) - f (yNef b) - f (yNef c)) := by
  obtain ⟨ν, p, n⟩ := Line.Tame.exists_nef (link b c).2
  let k : nefSubmonoid Empty I := ⟨⟨ν, tame_of_mem_powers p⟩, p.1⟩
  have := h (⟨k + (link b c), n⟩ + 3 • (yNef b + yNef c)) (k + 3 • mulNef b c) (by
    change (ν + 3 • square Empty b c + 3 • (_ + _)).factor = (ν + 3 • _).factor
    congr 1; simp only [square, AddMonoidHom.sub_apply, yNef, mulNef]; module)
  simp only [AddSubmonoid.coe_add, AddSubmonoidClass.coe_nsmul, map_add, map_nsmul, nsmul_eq_mul] at this
  push_cast at this; linarith

theorem pull_poincare (i j : I) (a b) : pullWt Empty.elim id (link (i, a) (j, b)) = (Number.linked i j a b, 0) :=
  Prod.ext (Subtype.ext (Line.ext rfl (funext₂ fun g z => by
    change (stairs Empty _).interp _ _ = (stairs I _).interp _ _; simp [interp_stairs]))) rfl

variable {τ : Twist K} {Z : τ.Stage (Fin 2)} (R : Z.Row A)

theorem realDim_tori_sections : realModuleDim₂ ((tori R).sections ((toriPolar _).cocycle 1)) = 16 * τ.unit := by
  have e (L : Label K Clˣ Period Odometer) (g j) : realModuleDim₂ ((L.copy g).sections j) = realModuleDim₂ (L.sections j) := by
    rw [← (IsCopy.copy L g).equiv.realDim_perm_sub (L.sections j), IsCopy.sub_sections]; rfl
  rw [show (toriPolar _).cocycle (σ := σ) 1 = .pi fun _ => Torus.polarisation.cocycle 1 by ext; simp [Finset.prod_pow]]
  refine (Apart.realModuleDim_sections_pi ..).trans ((Finset.prod_congr rfl fun (b : Fin 2 × Fin 2) _ => e (τ.torus b.2) (Z.copy b.1) _).trans ?_)
  simp only [Twist.unit, Fintype.prod_prod_type, Fin.prod_univ_two]; ring

variable [τ.Sound] [τ.Leading]

theorem tori_eq {B : MultilinearMap ℤ (fun _ : Fin 6 => (weights (Fin 2)).Λ) ℝ} {u v m} (h : ∀ w x y z, B ![u, v, toriWt w, toriWt x, toriWt y, toriWt z] =
    m * mixed [w, x, y, z] fun ν => (toriSetup R).count ((toriPolar _).cocycle 1) (degree ν)) :
    B ![u, v, torusWt (0, 0), torusWt (0, 1), torusWt (1, 0), torusWt (1, 1)] = m * τ.unit ∧
    B ![u, v, .pencil 0, (Number.linked 0 1 0 0, 0), (Number.linked 0 1 1 1, 0), .pencil 1] -
      B ![u, v, .pencil 0, (Number.linked 0 1 0 1, 0), (Number.linked 0 1 1 0, 0), .pencil 1] = -36 * (m * τ.unit) := by
  simp only [← mixed_map degree, List.map_cons, List.map_nil] at h
  obtain ⟨a, b⟩ := Twist.Leading.eq (toriSetup R) fun _ _ => rfl
  have c := realDim_tori_sections R
  have y (b : Fin 2 × Fin 2) : degree (σ := σ) (yNef b, 0) = (Character.eval b).degree := rfl
  have z (b c : Fin 2 × Fin 2) : degree (σ := σ) (mulNef b c, 0) = (Character.eval b * .eval c).degree := rfl
  refine ⟨(h (yNef _, 0) (yNef _, 0) (yNef _, 0) (yNef _, 0)).trans (congrArg _ (a.trans (by rw [c]; ring))), ?_⟩
  let π := pullWt (I := Fin 2) Empty.elim id
  let F (x y) := B ![u, v, .pencil 0, π x, π y, .pencil 1]
  have p (i : Fin 2) : toriWt (0, .single i 1) = (.pencil i : (weights _).Λ) ∧ degree (σ := σ) (0, .single i 1) = (0, .single i 1) :=
    ⟨Prod.ext rfl (funext fun j => show (Finsupp.single i 1 j : ℕ) = (LinePencilWeight.pencil i : (weights _).Λ).2 j by fin_cases i <;> fin_cases j <;> simp [LinePencilWeight.pencil]),
      Prod.ext (congrArg Prod.fst (degree (σ := σ) (I := Fin 2)).map_zero :) rfl⟩
  have k (x y : nefSubmonoid Empty (Fin 2 × Fin 2)) :
      F x y = m * mixed [(0, .single 0 1), degree (x, 0), degree (y, 0), (0, .single 1 1)] ((toriSetup R).count ((toriPolar _).cocycle 1)) := by
    have := h (0, .single 0 1) (x, 0) (y, 0) (0, .single 1 1)
    simp only [p] at this; exact this
  have d {x y : nefSubmonoid Empty (Fin 2 × Fin 2)} (e : x.1.1.factor = y.1.1.factor) : degree (σ := σ) (x, 0) = degree (y, 0) :=
    Prod.ext (Cocycle.ext <| funext₃ fun _ _ _ => congrArg (· ^ _) (congrFun₂ e ..)) rfl
  have r (x : nefSubmonoid Empty (Fin 2 × Fin 2)) (b c) : F x (link b c) = 3 * (F x (mulNef b c) - F x (yNef b) - F x (yNef c)) :=
    map_poincare ((slot B (![u, v, .pencil 0, π x, ·, .pencil 1]) 4).comp π) (fun μ ν e => show F x μ = F x ν by rw [k, k, d e]) b c
  have l (b c b' c') : letI y := (link b' c'); F (link b c) y = 3 * (F (mulNef b c) y - F (yNef b) y - F (yNef c) y) :=
    map_poincare ((slot B (![u, v, .pencil 0, ·, π (link b' c'), .pencil 1]) 3).comp π)
      (fun μ ν e => show F μ _ = F ν _ by simp only [r, k, d e]) b c
  simp only [← pull_poincare]
  change F _ _ - F _ _ = _
  simp only [l, r, k, y, z]
  simp only [determinant, c] at b
  linear_combination 9 * m * b

def defect (B : MultilinearMap ℤ (fun _ : Fin 6 => (weights (Fin 2)).Λ) ℝ) (u v : (weights (Fin 2)).Λ) : ℝ :=
  B ![u, v, .pencil 0, (Number.linked 0 1 0 0, 0), (Number.linked 0 1 1 1, 0), .pencil 1] -
    B ![u, v, .pencil 0, (Number.linked 0 1 0 1, 0), (Number.linked 0 1 1 0, 0), .pencil 1] -
      -36 * B ![u, v, torusWt (0, 0), torusWt (0, 1), torusWt (1, 0), torusWt (1, 1)]

theorem defect_eq_zero {B} (h : ∀ u v, defect B (halfWt u).1 (halfWt v).1 = 0) (u v) : defect B (pullWt id Empty.elim u) (pullWt id Empty.elim v) = 0 := by
  have k (a : Line.tame _ (polar (Fin 2) Empty)) : ∃ x y, pullWt id Empty.elim a = (halfWt x).1 - (halfWt y).1 :=
    let ⟨ν, p, n⟩ := Line.Tame.exists_nef a.2
    ⟨⟨⟨ν, tame_of_mem_powers p⟩ + a, n⟩, ⟨⟨ν, tame_of_mem_powers p⟩, p.1⟩, eq_sub_of_add_eq' ((pullWt ..).map_add ..).symm⟩
  have l (x y v a b c d) : B ![x - y, v, a, b, c, d] = B ![x, v, a, b, c, d] - B ![y, v, a, b, c, d] := map_sub (slot B (![·, v, a, b, c, d]) 0) x y
  have r (x y u a b c d) : B ![u, x - y, a, b, c, d] = B ![u, x, a, b, c, d] - B ![u, y, a, b, c, d] := map_sub (slot B (![u, ·, a, b, c, d]) 1) x y
  obtain ⟨⟨a, b, e⟩, c, d, f⟩ := And.intro (k u) (k v)
  simp only [defect, e, f, l, r] at h ⊢
  linear_combination h a c - h a d - h b c + h b d

end Leading

namespace Twist.Stage.Row
open SteinbergRankThree.Bundles.Leading

variable {τ : Twist K} [τ.Sound] [τ.Leading] {Z : τ.Stage (Fin 2)} (R : Z.Row A) {D : ThickGraphForest σ A κ} {w : A → ℝ} (h : D.Wide w) {𝔉 : Finset (Finset κ)}
  {B : (weights (Fin 2)).Vert →+ MultilinearMap ℤ (fun _ : Fin 6 => (weights (Fin 2)).Λ) ℝ} (t : ((R.sum h {∅}).modulo (R.sum h 𝔉)).IsTop B)
include t

private theorem defect_nef {δ} (p : 0 ≤ δ) {a b : nefSubmonoid (Fin 2) Empty} (k : (halfWt b).1 - (halfWt a).1 = (weights _).wt δ) (e : a.1.1.factor = b.1.1.factor)
    (l : a.1.1.log ≤ b.1.1.log) (u v) : Bundles.Leading.defect (B δ) (halfWt u).1 (halfWt v).1 = 0 := by
  replace l (𝔉 c) := rlen_eq_sum_halfLat_mul_count R h 𝔉 (a := a + c) (b := b + c) (by ext; simp [e]) fun g z => by simpa using l g z
  simp only [halfWt.map_add, add_assoc] at l
  have len (c ν) := (((R.saturates h 𝔉).toReal_length p k (halfWt c + toriWt ν)).trans (congrArg₂ (· - ·) (l {∅} c ν) (l 𝔉 c ν))).trans (sub_mul ..).symm
  have top := t.product p k len u v
  obtain ⟨x, y⟩ := tori_eq R top
  rw [Bundles.Leading.defect, x, y, sub_self]

theorem linkedForm_eq (δ u v : verticalFunctions (Fin 2 → Hs) (Fin 2 → Γ) (Fin 2 → G)) : letI π := (Pt.kinds (Fin 2) (Fin 2 × Fin 2)).proj
    Number.linkedForm B 0 1 ⟨_, π.isVertical δ.2⟩ ⟨_, π.isVertical u.2⟩ ⟨_, π.isVertical v.2⟩ = -36 * B ⟨_, π.isVertical δ.2⟩
      ![(weights _).wt ⟨_, π.isVertical u.2⟩, (weights _).wt ⟨_, π.isVertical v.2⟩, torusWt (0, 0), torusWt (0, 1), torusWt (1, 0), torusWt (1, 1)] := by
  let ψ : verticalFunctions (Fin 2 → Hs) (Fin 2 → Γ) (Fin 2 → G) →+ (weights (Fin 2)).Vert := .mk' (fun δ => ⟨_, (Pt.kinds _ _).proj.isVertical δ.2⟩) fun _ _ => rfl
  let π := pullWt (I := Fin 2) id Empty.elim
  let ι (δ : verticalFunctions (Fin 2 → Hs) (Fin 2 → Γ) (Fin 2 → G)) := (Pt.kinds _ Empty).proj.isVertical δ.2
  have e (δ) : (weights _).wt (ψ δ) = π ⟨_, tame_vert ..⟩ := Prod.ext (Subtype.ext ((Map.pull id Empty.elim).line_vert (ι δ)).symm) rfl
  suffices ∀ δ u v, Bundles.Leading.defect (B (ψ δ)) (π u) (π v) = 0 from
    sub_eq_zero.1 ((congrArg₂ (Bundles.Leading.defect (B (ψ δ))) (e u) (e v)).trans (this ..))
  clear δ u v; intro δ u v
  wlog p : 0 ≤ δ generalizing δ
  · rw [← posPart_sub_negPart δ]; simp only [Bundles.Leading.defect, map_sub, sub_apply] at this ⊢
    linear_combination this _ (posPart_nonneg δ) - this _ (negPart_nonneg δ)
  obtain ⟨ν, o, n⟩ := (tame_vert (polar (Fin 2) Empty) fun g z => δ.1 ((Pt.kinds _ Empty).proj.base g) ((Pt.kinds _ Empty).proj.leaf z)).exists_nef
  let a : nefSubmonoid (Fin 2) Empty := ⟨⟨ν, tame_of_mem_powers o⟩, o.1⟩
  refine defect_eq_zero (defect_nef R h t (δ := ψ δ) (fun _ _ => p _ _) (a := a) (b := ⟨a + ⟨_, tame_vert ..⟩, n⟩) ?_ (by ext; simp) fun g z => ?_) u v
  · rw [e]; exact sub_eq_of_eq_add' (π.map_add ..)
  · exact le_add_of_nonneg_right ((p _ _).trans_eq (congrFun₂ (log_vert (ι δ)) g z).symm)

theorem top_unit (i : Fin 2) :
    letI v (n : ℕ) := update w (R.active i) (w (R.active i) + (2 * n : ℕ))
    letI r (n) := realModuleDim₂ (D.ideals (.pi _ R.apart) (v n) {∅}) - realModuleDim₂ (D.ideals (.pi _ R.apart) (v n) 𝔉)
    B (constant _ 1) ![(⟨_, Map.tame_x _ i⟩, 0), (⟨_, Map.tame_x _ i⟩, 0), torusWt (0, 0), torusWt (0, 1), torusWt (1, 0), torusWt (1, 1)] =
      τ.unit * (r 2 - 2 * r 1 + r 0) := by
  let x : nefSubmonoid (Fin 2) Empty := ⟨⟨_, Map.tame_x _ i⟩, Map.nef _ (nef_line _)⟩
  have p : 0 ≤ constant (Fin 2) (1 : ℕ) := fun _ _ => by simp [constant]
  let r (𝔉 : Finset _) (μ : nefSubmonoid (Fin 2) Empty) := realModuleDim₂ (𝔉.sup fun F => .span (Bop K)ᵐᵒᵖ (halfLat R w (D.mono F) μ.1 : Set (halves R).Fun))
  have e (𝔉) (n : ℕ) : realModuleDim₂ (D.ideals (.pi _ R.apart) (update w (R.active i) (w (R.active i) + (2 * n : ℕ))) 𝔉) = r 𝔉 (n • x) :=
    congrArg realModuleDim₂ (Finset.sup_congr rfl fun F _ => by rw [← Label.span_lat, ← halfLat_power R (h F)]; rfl)
  refine (tori_eq R (t.product p (zero_sub_negConstWeight 1) (f := halfWt) (e := toriWt) (l := r {∅} - r 𝔉) (fun c ν => ?_) x x)).1.trans ?_
  · simp only [(R.saturates h 𝔉).toReal_length p (zero_sub_negConstWeight 1), ← (R.lattices h _).deep, zero_add, Nat.cast_one, Pi.sub_apply, sub_mul, r]
    rw [rlen_eq_sum_span_halfLat_mul_count R h, rlen_eq_sum_span_halfLat_mul_count R h]
  · simp only [e]; simp [fwdDiff, two_nsmul]; ring

end Twist.Stage.Row
end SteinbergRankThree.Bundles
