import Gln.GaussianModel.SteinbergRankThree.LineBundles.Isogeny.Twist.Pencils
import Gln.GaussianModel.SteinbergRankThree.LineBundles.Isogeny.TateCurve.JacobiQuarticGroupLaw
namespace SteinbergRankThree.Isogeny
open Lam
variable {A E V G S : Type*} [CommRing A] [Ring E] [AddCommGroup V] [Module E V] [Module A V] [AddCommMonoid G] [SetLike S V] [AddSubgroupClass S V]
  {T : G → S} {d e μ ν : G} {m : Matrix (Fin 2) (Fin 2) A}

@[simp] theorem adj_adj (m : Matrix (Fin 2) (Fin 2) E) : adj (adj m) = m := by simpa [adj] using m.eta_fin_two.symm

variable (V) in
def matEnd (m : Matrix (Fin 2) (Fin 2) A) : Module.End A (Fin 2 → V) where
  toFun s k := ∑ l, m k l • s l
  map_add' _ _ := by ext; simp; module
  map_smul' _ _ := by ext; simp; module

@[simp] theorem matEnd_apply (s k) : matEnd V m s k = m k 0 • s 0 + m k 1 • s 1 := by simp [matEnd]

structure IsRankOne (T : G → S) (m : Matrix (Fin 2) (Fin 2) A) (μ : G) : Prop where
  det : m 0 0 * m 1 1 = m 0 1 * m 1 0
  deg (i j) : HasDeg T (m i j) μ
  gen : ∃ (X Y : Fin 2 → A) (d e ν : G), IsNet T X d ∧ IsNet T Y e ∧ μ + ν = d + e ∧
    ∀ a b, ∃ c : Matrix (Fin 2) (Fin 2) A, (∀ i j, HasDeg T (c i j) ν) ∧ ∑ i, ∑ j, c i j * m i j = X a * Y b

theorem HasDeg.adj (h : ∀ i j, HasDeg T (m i j) μ) : ∀ i j, HasDeg T (adj m i j) μ := by simp [Isogeny.adj, h, (h _ _).neg]

namespace IsRankOne
variable (h : IsRankOne T m μ)
include h

protected theorem adj : IsRankOne T (adj m) μ :=
  let ⟨X, Y, d, e, ν, p, q, l, g⟩ := h.gen
  ⟨by simp [adj, ← h.det, mul_comm], HasDeg.adj h.deg, X, Y, d, e, ν, p, q, l, fun a b =>
    let ⟨c, k, e⟩ := g a b; ⟨adj c, HasDeg.adj k, by simp [← e, adj]; ring⟩⟩

theorem exact (b a s) : s ∈ vectors (Fin 2) T (a + μ + 2 • μ) ∧ matEnd V (bif !b then m else adj m) s = 0 ↔
    ∃ r ∈ vectors (Fin 2) T (a + 2 • μ), matEnd V (bif b then m else adj m) r = s := by
  have k (b) : IsRankOne T (bif b then m else adj m) μ := by cases b; exacts [h.adj, h]
  have n (b) : (bif !b then m else adj m) = adj (bif b then m else adj m) := by cases b <;> simp
  have P : IsPeriodic (vectors (Fin 2) T) (fun b => matEnd V (bif b then m else adj m)) μ := by
    refine ⟨fun b a s p i => by simpa using add_mem ((k b).deg i 0 (p 0)) ((k b).deg i 1 (p 1)), fun b s => ?_⟩
    have := (k b).det
    rw [n]; generalize (bif b then m else adj m) = m at this
    simp [funext_iff, adj]; constructor
    · linear_combination (norm := module) this • s 0
    · linear_combination (norm := module) this • s 1
  obtain ⟨X, Y, d, e, ν, p, q, l, g⟩ := h.gen
  have K (i j) : KillsHomology (vectors (Fin 2) T) (fun b => matEnd V (bif b then m else adj m)) μ (X i * Y j) (d + e) := fun b a s o z => by
    obtain ⟨c, k, e⟩ : ∃ c : Matrix (Fin 2) (Fin 2) A, (∀ i j, HasDeg T (c i j) ν) ∧ ∑ i, ∑ j, c i j * (bif b then m else adj m) i j = X i * Y j := by
      obtain ⟨c, k, e⟩ := g i j
      cases b; exacts [⟨adj c, HasDeg.adj k, by simp [← e, adj]; ring⟩, ⟨c, k, e⟩]
    simp only [n, ← e, ← l] at z ⊢; generalize (bif b then m else adj m) = m at z
    refine ⟨![c 0 0 • s 0 + c 1 0 • s 1, c 0 1 • s 0 + c 1 1 • s 1], Fin.forall_fin_two.2 ⟨?_, ?_⟩, ?_⟩
    iterate 2 exact add_mem ((k ..).mem (o _)) ((k ..).mem (o _))
    simp [funext_iff, adj] at z ⊢; constructor
    · linear_combination (norm := module) c 1 0 • z.2 - c 1 1 • z.1
    · linear_combination (norm := module) c 0 1 • z.1 - c 0 0 • z.2
  replace K (j) := P.glue (p.pi _).isPencil ((q.pi _).deg j) (K 0 j) (K 1 j)
  simpa only [two_smul, add_assoc] using
    IsPeriodic.exact ⟨fun b => (P.deg b).shift μ, P.comp⟩ (((q.pi _).isPencil.pow 2).shift μ) (K 0) (K 1) b a s

end IsRankOne

structure IsParam (T : G → S) (t w : E) : Prop where
  deg : HasDeg T t 0
  inv : HasDeg T w 0
  eq : w * (4 * (1 - t ^ 2)) = 1

structure IsPoint (T : G → S) (t : E) (P : Pt E) (d : G) : Prop where
  lies : P.Lies t
  pencil : IsPencil T P.x₀ P.x₁ d d
  deg : HasDeg T P.η (2 • d)

theorem HasDeg.segre {P Q : Pt E} (x₀ : HasDeg T P.x₀ d) (x₁ : HasDeg T P.x₁ d) (p : HasDeg T P.η (2 • d)) (y₀ : HasDeg T Q.x₀ e)
    (y₁ : HasDeg T Q.x₁ e) (q : HasDeg T Q.η (2 • e)) : ∀ i j, HasDeg T (P.segre Q i j) (2 • (d + e)) := by
  have a := (x₀.mul x₁).mul q
  have b := (p.mul y₀).mul y₁
  simp only [Fin.forall_fin_two]
  exact ⟨⟨(((x₀.pow 2).mul (y₀.pow 2)).sub ((x₁.pow 2).mul (y₁.pow 2))).cast, .sub a.cast b.cast⟩, .add a.cast b.cast,
    (((x₁.pow 2).mul (y₀.pow 2)).sub ((x₀.pow 2).mul (y₁.pow 2))).cast⟩

variable {t w : A} {P Q : Pt A}

theorem IsPoint.turn (h : IsPoint T t P d) {i} (k : HasDeg T i 0) (e : i ^ 4 = 1) (f : t * i ^ 2 = t) : IsPoint T t (P.turn i) d :=
  ⟨h.lies.turn e f, by simpa using ((IsPencil.unit k (k.pow 3).cast (by rw [← e]; ring) h.pencil.left).mul h.pencil.symm).symm, h.deg⟩

theorem IsParam.segre (h : IsParam T t w) (p : IsPoint T t P d) (q : IsPoint T t Q e) : IsRankOne T (P.segre Q) (2 • (d + e)) := by
  have ⟨x₀, x₁, _, _, _⟩ := p.pencil
  have ⟨y₀, y₁, _, _, _⟩ := q.pencil
  refine ⟨by simpa [Matrix.det_fin_two, sub_eq_zero] using p.lies.det_segre q.lies, HasDeg.segre x₀ x₁ p.deg y₀ y₁ q.deg, (P.x · ^ 6),
    (Q.x · ^ 4), 6 • d, 4 • e, 4 • d + 2 • e, IsPencil.isNet (p.pencil.pow 6) (.all ..), IsPencil.isNet (q.pencil.pow 4) (.all ..), by module, ?_⟩
  have key {x x' y y' : A} (a : HasDeg T x d) (a' : HasDeg T x' d) (b : HasDeg T y e) (b' : HasDeg T y' e)
      (l : Q.η ^ 2 = y ^ 4 - 2 * t * y ^ 2 * y' ^ 2 + y' ^ 4) : ∃ f g k : A, (∀ c ∈ [f, g, k, -f, -g], HasDeg T c (4 • d + 2 • e)) ∧
      f * (x ^ 2 * y ^ 2 - x' ^ 2 * y' ^ 2) + g * (x' ^ 2 * y ^ 2 - x ^ 2 * y' ^ 2) + k * (2 * x * x' * Q.η) = x ^ 6 * y ^ 4 := by
    have c := (h.inv.add h.inv).const_mul ((a.mul a').pow 2)
    have f := ((a.pow 4).mul (b.pow 2)).add (c.mul ((b'.pow 2).sub (h.deg.const_mul (b.pow 2)))).cast
    have g := (c.mul ((h.deg.const_mul (b'.pow 2)).sub (b.pow 2))).cast (e := 4 • d + 2 • e)
    have k := ((h.inv.const_mul ((h.deg.const_mul (a.pow 2)).add (a'.pow 2))).mul ((a.mul a').mul q.deg)).cast (e := 4 • d + 2 • e)
    simp only [List.forall_mem_cons]
    exact ⟨_, _, _, ⟨f, g, k, f.neg, g.neg, nofun⟩, by linear_combination x ^ 6 * y ^ 4 * h.eq - x ^ 4 * y ^ 2 * (x ^ 2 * y ^ 2 - x' ^ 2 * y' ^ 2) * h.eq +
      2 * w * (t * x ^ 2 + x' ^ 2) * (x * x') ^ 2 * l⟩
  have l : Q.η ^ 2 = Q.x₁ ^ 4 - 2 * t * Q.x₁ ^ 2 * Q.x₀ ^ 2 + Q.x₀ ^ 4 := q.lies.trans (by ring)
  refine Fin.forall_fin_two.2 ⟨Fin.forall_fin_two.2 ⟨?_, ?_⟩, Fin.forall_fin_two.2 ⟨?_, ?_⟩⟩
  · obtain ⟨f, g, k, a, b⟩ := key x₀ x₁ y₀ y₁ q.lies
    exact ⟨!![f, k; k, g], by simp [a], by simp [Pt.segre, ← b]; ring⟩
  · obtain ⟨f, g, k, a, b⟩ := key x₀ x₁ y₁ y₀ l
    exact ⟨!![-g, k; k, -f], by simp [a], by simp [Pt.segre, ← b]; ring⟩
  · obtain ⟨f, g, k, a, b⟩ := key x₁ x₀ y₀ y₁ q.lies
    exact ⟨!![g, k; k, f], by simp [a], by simp [Pt.segre, ← b]; ring⟩
  · obtain ⟨f, g, k, a, b⟩ := key x₁ x₀ y₁ y₀ l
    exact ⟨!![-f, k; k, -g], by simp [a], by simp [Pt.segre, ← b]; ring⟩

end SteinbergRankThree.Isogeny
