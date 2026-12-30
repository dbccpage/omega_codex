import Gln.GaussianModel.SteinbergForms.HodgeMetric.GaussUnits.NearlyPlurisubharmonic
import Gln.GaussianModel.SteinbergForms.Leaf.PotentialTheory.LocalMaximumPrinciple

namespace SteinbergForms.Atom
open Filter Topology Set SteinbergForms.Leaf SteinbergForms.Leaf.Potential Filling.Schwarz
open SteinbergRankThree.Datum (ℓ)
open scoped MatrixGroups Pointwise NNReal

variable [SteinbergRankThree.Datum] {m : ℕ} {B C P U : Set (Pt (m + 1))} {𝒜 : Set (Set (Pt (m + 1)))} {f w : Pt (m + 1) → ℝ} {ε : ℝ}

def SubIn (𝒜 : Set (Set (Pt (m + 1)))) (U : Set (Pt (m + 1))) (ε : ℝ) (f : Pt (m + 1) → ℝ) : Prop := ∀ V ⊆ U, V ∈ 𝒜 → Affinoid V → NearSub V ε f

theorem SubIn.subset (h : SubIn 𝒜 P ε f) (l : U ⊆ P) : SubIn 𝒜 U ε f := fun V k => h V (k.trans l)

theorem SubIn.add_logs (h : SubIn 𝒜 U ε f) (k : ∀ V ⊆ U, w ∈ logs V) (c : ℝ) : SubIn 𝒜 U ε fun z => f z + c * w z :=
  fun V l i a => (h V l i a).add_logs (g := (c * w ·)) (Submodule.smul_mem _ c (k V l))

theorem local_face (h : 𝒜 ∈ fine B) : ∃ D > 0, ∀ {κ : Type} [Finite κ] {a b : κ → Pt (m + 1) → ℝ≥0} {S W C V f ε}, Walled S W C →
    (∀ i, Modulus W (a i) ∧ Modulus W (b i) ∧ Above W (b i)) → Nat.card κ ≤ 2 * m → V = {z ∈ W | ∀ i, a i z ≤ b i z} → V ⊆ S → V ⊆ B → 0 < ε → BddAbove (f '' V) →
      SubIn 𝒜 V ε f → ∀ x ∈ V, ∃ z ∈ V, z ∈ C ∧ f x ≤ f z + D * ε := by
  obtain ⟨D, p, H⟩ := peaks_of_fine h
  refine ⟨12 * D, by positivity, ?_⟩
  rintro κ _ a b S W C _ f ε ⟨T, h, L⟩ k few rfl l sub e bd near x i
  obtain ⟨g, h, -⟩ := Walled.exists_edge h k
  obtain ⟨𝒰, t, M, F, H⟩ := H f (6 * (2 * ε)) (by positivity) _ sub bd (fun U l c => .of_rough (fun a => (near U l c a).rough e) (by positivity)) _
    (h.subset fun _ h => l h.1) _ (.const 0) x i
  obtain ⟨z, ⟨i, l⟩, o⟩ := (H.and (eventually_all.2 F.eventually_norm)).exists
  refine ⟨z, i, of_not_not fun h => ?_, by linarith⟩
  choose u e using fun j => (M j).resolve_left fun x => h (L _ x z i.1 (o j))
  have := Nat.card_le_card_of_injective u fun j j' h => free_injective F (by rw [← e, h, e])
  rw [Nat.card_fin] at this; omega

def Region (P C : Set (Pt (m + 1))) (g : Fin 2 × Fin m → Pt (m + 1) → ℝ≥0) (s : ℚ) : Prop := ∃ (W y : _) (q : ℚ), Walled P W {z | z ∈ P → z ∈ C} ∧
  (∀ j, Modulus W (g j)) ∧ P = {z ∈ W | ‖z.base - y‖₊ ≤ pw q ∧ ∀ j, g j z ≤ pw s}

theorem exists_chamber (h : 𝒜 ∈ fine B) : ∃ D > 0, ∀ {P C g x} {s t : ℚ} {r : ℝ}, Region P C g s → P ⊆ B → x ∈ P → (∀ j, g j x ≤ pw r) → (s : ℝ) ≤ t → r ≤ t →
    ∃ U ⊆ P, x ∈ U ∧ ∃ w, (∀ V ⊆ U, w ∈ logs V) ∧ r ≤ w x ∧ (∀ z ∈ U, w z ∈ Icc (s : ℝ) t) ∧ ∀ f, ∀ ε > 0, BddAbove (f '' U) → SubIn 𝒜 U ε f →
      ∃ z ∈ U, (z ∈ C ∨ w z = s ∨ w z = t ∧ ∀ j, g j z ≤ pw t) ∧ f x ≤ f z + D * ε := by
  classical
  obtain ⟨D, p, face⟩ := local_face h
  refine ⟨D, p, ?_⟩
  rintro P C g x s t r ⟨W, y, q, wall, G, eq⟩ sub hx low st rt
  obtain ⟨deep, h⟩ | deep := em (∃ k, pw t < g k x); swap
  · exact ⟨P, le_rfl, hx, _, fun _ _ => const_mem_logs t, rt, fun _ _ => ⟨st, le_rfl⟩, fun f ε e _ _ =>
      ⟨x, hx, .inr (.inr ⟨rfl, by simpa using deep⟩), le_add_of_nonneg_right (by positivity)⟩⟩
  have : Nonempty (Fin 2 × Fin m) := ⟨deep⟩
  obtain ⟨k, top⟩ := Finite.exists_max (g · x)
  have bd : Leaf.Bounded W := wall.choose_spec.1.1.1
  have mem := eq ▸ hx
  replace wall : Walled P W {z | z ∈ P → z ∈ C ∨ g k z = pw s ∨ g k z = pw t} := wall.imp fun _ => .imp_right fun h t i z w e m => .inl (h t i z w e m)
  replace wall := (wall.ge (fun _ : Unit => t) (fun _ => G k) fun _ _ _ e _ => .inr (.inr e)).all
    (fun _ : Unit => ⟨(G k).subset fun _ => And.left, .pw s, .const (negPower_pos _)⟩) fun _ _ _ _ e _ => .inr (.inl e)
  let U := {z ∈ W | g k z ∈ Icc (pw t) (pw s) ∧ ‖z.base - y‖₊ ≤ pw q ∧ ∀ j, g j z ≤ g k z}
  have UP : U ⊆ P := fun z h => eq ▸ ⟨h.1, h.2.2.1, fun j => (h.2.2.2 j).trans h.2.1.2⟩
  have xU : x ∈ U := ⟨mem.1, ⟨h.le.trans (top _), mem.2.2 k⟩, mem.2.1, top⟩
  have le {z r} (u : z ∈ U) (l : g k z ≤ pw r) : r ≤ -lg (g k z) := le_neg.2 (log_negPower ▸ log_le_log₂ ((negPower_pos _).trans_le u.2.1.1) l)
  refine ⟨U, UP, xU, (-lg <| g k ·), fun V l => neg_mem (mem_logs ((G k).subset fun _ h => (l h).1) ⟨_, negPower_pos t, fun _ h => (l h).2.1.1⟩), le xU (low k),
    fun z u => ⟨le u u.2.1.2, neg_le.2 (neg_le_log₂ u.2.1.1)⟩, fun f ε e top near => ?_⟩
  obtain ⟨z, u, c, l⟩ := face (V := U) (κ := Option {j // j ≠ k}) (a := (·.elim (‖·.base - y‖₊) (g ·))) (b := (·.elim (fun _ => pw q) fun _ => g k)) wall
    (Option.rec ⟨⟨_, (bd.leading_coord y).subset fun _ h => h.1.1, by simp⟩, .pw q, .const (negPower_pos _)⟩
      fun j => ⟨(G j).subset fun _ h => h.1.1, (G k).subset fun _ h => h.1.1, _, negPower_pos _, fun _ h => h.1.2 ()⟩)
    (by have := k.2.pos; simp; omega) (by ext z; simp only [U, mem_ofPred_eq, Option.forall, Option.elim, Subtype.forall, mem_Icc, forall_const]; clear * -; grind)
    UP (UP.trans sub) e top near x xU
  exact ⟨z, u, (c (UP u)).imp_right (.imp (fun e => by simp [e]) fun e => ⟨by simp [e], fun j => (u.2.2.2 j).trans_eq e⟩), l⟩

theorem exists_two (h : 𝒜 ∈ fine B) : ∃ D > 0, ∀ {P C g x f} {s t : ℚ} {r ε L c : ℝ}, Region P C g s → P ⊆ B → x ∈ P → (∀ j, g j x ≤ pw r) → (s : ℝ) ≤ t → r ≤ t → 0 < ε →
    0 ≤ c → SubIn 𝒜 P ε f → (∀ z ∈ P, f z ≤ L + c * (t - s)) → (∀ z ∈ P, z ∈ C ∨ (∀ j, g j z ≤ pw t) → f z ≤ L) → f x ≤ L + c * (t - r) + D * ε := by
  obtain ⟨D, p, H⟩ := exists_chamber h
  refine ⟨D, p, fun {P C g x f s t r ε L c} R sub hx mid st rt e c0 near top low => ?_⟩
  obtain ⟨U, l, -, w, logs, big, bd, H⟩ := H R sub hx mid st rt
  have le (z) (u : z ∈ U) := mul_le_mul_of_nonneg_left (bd z u).2 c0
  obtain ⟨z, u, edge, k⟩ := H _ ε e ⟨_, forall_mem_image.2 fun z u => add_le_add (top z (l u)) (le z u)⟩ ((near.subset l).add_logs logs c)
  have := mul_le_mul_of_nonneg_left big c0
  obtain h | h | h := edge
  · linarith [low z (l u) (.inl h), le z u]
  · rw [h] at k; linarith [top z (l u)]
  · linarith [low z (l u) (.inr h.2), le z u]

end SteinbergForms.Atom
