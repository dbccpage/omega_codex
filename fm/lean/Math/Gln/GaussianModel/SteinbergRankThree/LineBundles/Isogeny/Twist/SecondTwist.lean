import Gln.GaussianModel.SteinbergRankThree.LineBundles.Isogeny.Twist.SegreRankOne
namespace SteinbergRankThree.Isogeny
open Lam
variable {A V : Type} {R G J : Type*} [CommRing A] [Ring R] [AddCommGroup V] [Module A V] [Module R V] [AddCommMonoid G] {T M M' : G → Submodule R V}
  {μ : G} {m : Matrix (Fin 2) (Fin 2) A} {z : Fin 2 → A}

structure IsRow (T : G → Submodule R V) (m : Matrix (Fin 2) (Fin 2) A) (z : Fin 2 → A) (μ : G) : Prop extends IsRankOne T m μ where
  row : ∃ t, HasDeg T t 0 ∧ ∀ k, z k = m 0 k + t * m 1 k
  inj (a) : ∀ s ∈ T a, z 0 • s = 0 → z 1 • s = 0 → s = 0

def IsNext (z : Fin 2 → A) (T M : G → Submodule R V) : Prop := ∀ a s, s ∈ M a ↔ ∃ u ∈ T a, ∃ v ∈ T a, z 0 • u + z 1 • v = s

variable (V) in
@[simps!] def rowHom (z : Fin 2 → A) : (Fin 2 → V) →+ V := .mk' (fun s => z 0 • s 0 + z 1 • s 1) fun _ _ => by simp; module

namespace IsRow
variable (h : IsRow T m z μ)
include h

theorem inherit (k : Inherits A T M) : IsRow M m z μ :=
  let ⟨X, Y, d, e, ν, p, q, l, g⟩ := h.gen
  ⟨⟨h.det, fun _ _ => k.deg (h.deg ..), X, Y, d, e, ν, k.net p, k.net q, l, fun a b => (g a b).imp fun _ => .imp_left fun c i j => k.deg (c i j)⟩,
    h.row.imp fun _ => .imp_left k.deg, fun a s m => let ⟨b, l⟩ := k.le a; h.inj b s (l m)⟩

theorem deg_row (k) : HasDeg T (z k) μ := let ⟨_, t, e⟩ := h.row; e k ▸ (h.deg ..).add (t.const_mul (h.deg ..))

theorem cross (i) : m i 0 * z 1 = m i 1 * z 0 := by
  obtain ⟨t, -, e⟩ := h.row
  have := h.det
  revert i; simp only [Fin.forall_fin_two, e]; constructor <;> grind

theorem ext {a u v} (p : u ∈ T a) (q : v ∈ T a) (e : z 0 • u = z 0 • v) (f : z 1 • u = z 1 • v) : u = v :=
  sub_eq_zero.1 (h.inj a _ (sub_mem p q) (by simp [smul_sub, e]) (by simp [smul_sub, f]))

theorem syzygy {a u v} (p : u ∈ T a) (q : v ∈ T a) (e : z 0 • u + z 1 • v = 0) (i) : m i 0 • u + m i 1 • v = 0 :=
  h.inj _ _ (add_mem (h.deg i 0 p) (h.deg i 1 q)) (by linear_combination (norm := module) m i 0 • e - h.cross i • v)
    (by linear_combination (norm := module) m i 1 • e + h.cross i • u)

theorem glue (n : IsNext z T M) {a u v} (p : u ∈ M a) (q : v ∈ M a) (e : z 1 • u = z 0 • v) : ∃ s ∈ T a, z 0 • s = u ∧ z 1 • s = v := by
  have sat {X : Fin 2 → A} {d} (P : IsNet T X d) {a u v} (p : u ∈ T (a + μ)) (q : v ∈ T (a + μ))
      (k : ∀ i, ∃ s ∈ T (a + d), z 0 • s = X i • u ∧ z 1 • s = X i • v) : ∃ s ∈ T a, z 0 • s = u ∧ z 1 • s = v := by
    choose r o e f using k
    obtain ⟨s, l, g, k⟩ := P.isPencil.glue a _ (o 0) _ (o 1) <|
      h.ext (P.deg _ (o _)) (P.deg _ (o _)) (by simp only [smul_comm (z _), e]; module) (by simp only [smul_comm (z _), f]; module)
    refine ⟨s, l, P.isPencil.ext (h.deg_row _ l) p ?_ ?_, P.isPencil.ext (h.deg_row _ l) q ?_ ?_⟩ <;> simp only [smul_comm (X _) (z _), g, k, e, f]
  obtain ⟨u₀, p₀, u₁, p₁, U⟩ := (n ..).1 p
  obtain ⟨v₀, q₀, v₁, q₁, W⟩ := (n ..).1 q
  replace p : u ∈ T (a + μ) := U ▸ add_mem (h.deg_row _ p₀) (h.deg_row _ p₁)
  replace q : v ∈ T (a + μ) := W ▸ add_mem (h.deg_row _ q₀) (h.deg_row _ q₁)
  have f := h.syzygy q (neg_mem p) (by simp [e])
  have k (i) : ∀ j, ∃ s ∈ T (a + μ), z 0 • s = m i j • u ∧ z 1 • s = m i j • v := by
    refine Fin.forall_fin_two.2 ⟨⟨_, add_mem (h.deg i 0 p₀) (h.deg i 1 p₁), ?_, ?_⟩, _, add_mem (h.deg i 0 q₀) (h.deg i 1 q₁), ?_, ?_⟩
    · linear_combination (norm := module) m i 0 • U - h.cross i • u₁
    · linear_combination (norm := module) m i 1 • U + h.cross i • u₀ - f i
    · linear_combination (norm := module) m i 0 • W - h.cross i • v₁ + f i
    · linear_combination (norm := module) m i 1 • W + h.cross i • v₀
  choose s o e f using k
  obtain ⟨X, Y, d, d', ν, P, Q, l, g⟩ := h.gen
  refine sat P p q fun i => sat Q ((P.deg i).mem p) ((P.deg i).mem q) fun j => ?_
  obtain ⟨c, k, g⟩ := g i j
  refine ⟨∑ i, ∑ j, c i j • s i j, sum_mem fun _ _ => sum_mem fun _ _ => (k ..).mem (o ..) (by simp [add_assoc, l]), ?_, ?_⟩ <;>
    simp only [Finset.smul_sum, smul_comm (z _), e, f] <;> simp only [← mul_smul, ← Finset.sum_smul, g, mul_comm (X i)]

theorem next (n : IsNext z T M) (k : ∀ {E ι : Type} [Ring E] [Module E V] [SMulCommClass A E V] [LinearOrder ι] [Fintype ι] {q : ι → E} {d},
    IsNet M' q d → ∃ K : G → AddSubgroup (Fin 2 → V), IsNet K q d ∧ ∀ a s, s ∈ K a ↔ s ∈ vectors _ T a ∧ rowHom V z s = 0) (i : Inherits A M' T) :
    Inherits A M' M where
  le a := (i.le (a + μ)).imp fun b l s p => let ⟨_, p, _, q, e⟩ := (n ..).1 p; l (e ▸ add_mem (h.deg_row _ p) (h.deg_row _ q))
  deg f a s p := let ⟨_, p, _, q, e⟩ := (n ..).1 p; (n ..).2 ⟨_, i.deg f p, _, i.deg f q, by simp [← e, smul_comm (z _)]⟩
  net q := let ⟨K, p, e⟩ := k q; ((i.net q).pi _).image (rowHom V z) (by simp [smul_comm (z _)]) p e fun a s => (n a s).trans
    ⟨fun ⟨u, p, v, q, e⟩ => ⟨![u, v], Fin.forall_fin_two.2 ⟨p, q⟩, e⟩, fun ⟨_, p, e⟩ => ⟨_, p 0, _, p 1, e⟩⟩

theorem chain {M : ℕ → G → Submodule R V} (o : M 0 = T) (n : ∀ c, IsNext z (M c) (M (c + 1))) (c) : Inherits A T fun a => M c (a + 2 • μ) := by
  have b : Inherits A T fun a => M 0 (a + 2 • μ) := o ▸ Inherits.refl.shift _
  induction c using Nat.twoStepInduction with
  | zero => exact b
  | one =>
    refine (h.inherit b).next (fun _ => n _ _) (fun q => ⟨fun a => vectors _ T (a + 2 • μ) ⊓ (matEnd V m).toAddMonoidHom.ker,
      ((q.pi _).shift (2 • μ)).ker (fun b => (matEnd V (bif b then m else adj m)).toAddMonoidHom)
        (fun _ _ _ => by ext; simp [smul_comm (_ : A)]) h.exact true fun _ _ => .rfl, fun a s => ?_⟩) b
    rw [o]
    refine and_congr_right fun p => ⟨fun e => ?_, fun e => funext fun i => (matEnd_apply ..).trans (h.syzygy (p 0) (p 1) e i)⟩
    obtain ⟨t, -, f⟩ := h.row
    simp [funext_iff, f] at e ⊢; linear_combination (norm := module) e.1 + t • e.2
  | more c i j =>
    let φ : V →+ Fin 2 → V := .mk' (fun s => ![z 1 • s, -(z 0 • s)]) (by simp [add_comm])
    refine (h.inherit j).next (fun _ => n _ _) (fun q => ⟨_, (i.net q).map φ (by simp [φ, smul_comm (z _)])
      fun a s p e => (h.inherit i).inj a s p (neg_eq_zero.1 congr($e 1)) congr($e 0), fun a s => ⟨?_, fun ⟨p, e⟩ => ?_⟩⟩) j
    · rintro ⟨r, p, rfl⟩
      exact ⟨Fin.forall_fin_two.2 ⟨(n ..).2 ⟨0, zero_mem _, r, p, by simp [φ]⟩, (n ..).2 ⟨-r, neg_mem p, 0, zero_mem _, by simp [φ]⟩⟩,
        by simp [φ]; module⟩
    · obtain ⟨r, p, e, f⟩ := (h.inherit i).glue (fun _ => n _ _) (neg_mem (p 1)) (p 0) (by simpa using (eq_neg_of_add_eq_zero_left e).symm)
      exact ⟨r, p, by simp [φ, e, f, funext_iff]⟩

end IsRow

theorem IsRow.kosExact {M : ℕ → G → Submodule R V} (h : IsRow (M 0) m z μ) (n : ∀ c, IsNext z (M c) (M (c + 1))) {E : Type*} [Ring E] [Module E V]
    {q : Fin 2 → Module.End E V} (e : ∀ k s, q k s = z k • s) (a) : KosExact q fun I => M I.card a := by
  simp only [kosExact_two (M · a), e]
  exact ⟨h.inj a, fun _ p _ q => h.glue (n 0) p q, fun s m => let ⟨u, p, v, q, e⟩ := (n 1 a s).1 m; ⟨v, q, u, p, by rwa [add_comm]⟩⟩

theorem IsRow.several {m : J → Matrix (Fin 2) (Fin 2) A} {z : J → Fin 2 → A} {μ : J → G} {N : (J →₀ ℕ) → G → Submodule R V}
    (h : ∀ j, IsRow (N 0) (m j) (z j) (μ j)) (n : ∀ c j, IsNext (z j) (N c) (N (c + .single j 1))) (S : Finset J) (c : J →₀ ℕ)
    (o : ∀ j ∉ S, c j = 0) : Inherits A (N 0) fun a => N c (a + ∑ j ∈ S, 2 • μ j) := by
  classical
  induction S using Finset.cons_induction generalizing c with
  | empty => obtain rfl : c = 0 := by ext; simp [o]
             exact Inherits.refl.shift _
  | cons j S _ i =>
    replace i := i (c.erase j) fun k p => by simp +contextual [Finsupp.erase_apply, o, p]
    have := ((h j).inherit i).chain (M := fun k a => N (c.erase j + .single j k) (a + ∑ j ∈ S, 2 • μ j)) (by simp)
      (fun k a => by simpa only [Finsupp.single_add, ← add_assoc] using n _ j _) (c j)
    simpa only [Finsupp.erase_add_single, Finset.sum_cons, add_assoc] using i.trans this

end SteinbergRankThree.Isogeny
