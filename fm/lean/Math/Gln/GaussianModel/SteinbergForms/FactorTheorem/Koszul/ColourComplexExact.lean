import Gln.GaussianModel.SteinbergForms.FactorTheorem.Koszul.LocalCocycle

namespace SteinbergForms.Factor

open GaussianFoundations Maass RankTwoForms SteinbergRankThree.Half SteinbergRankThree.Lam MeasureTheory Filter Finset Koszul
open SteinbergRankThree (AdicField ℓ Bop)
open scoped NNReal

noncomputable section

variable [SteinbergRankThree.Datum] {σ : Scale} {K : Lin} [Tensor K] [ValuedField K] [AdicField σ K] {P Γ H : Type} [Leaf P] [TopologicalSpace H]
  [MeasureSpace H] [Group Γ] [MulAction Γ P] [MulAction Γ H] {μ ν ρ τ : σ → H → P → ℝ≥0} {L : Label K P Γ H} {j j' : Cocycle σ P Γ} {n R : ℕ}
  {p p' : Polarisation P Γ} {W B : Set H} {Φ : L.End} {r : ℝ≥0}

theorem IsForm.mono (h : IsForm L j μ Φ) (l : μ ≤ ν) : IsForm L j ν Φ :=
  { h with le w b := (h.le w b).trans (mul_le_mul_left l _) }

theorem isForm_one : IsForm L 1 1 1 := ⟨⟨continuous_id, by simp, by simp, by simp⟩, by simp⟩

theorem Row.mem_target {X : Row L n j μ} {s} : s ∈ X.target ↔ ∀ a, X.e a s = s := by simp [target]

theorem Row.exists_bound (X : Row L n j μ) : ∃ t : ℤ, ∀ a, IsForm L j (sz t * μ) (X.Φ a) :=
  (eventually_all.2 fun a => let ⟨t, h⟩ := X.form a
    (tendsto_intCast_atTop_atTop.eventually_ge_atTop t).mono fun _ l => h.mono fun _ _ _ => mul_le_mul_left (size_mono l) _).exists

def Row.weight (X : Row L n j μ) := sz X.exists_bound.choose * μ

variable [IsLamination P Γ H]

theorem IsLocal.commute_scalar (h : IsLocal L.toCuts μ Φ) {α : Type} {Z : α → Set H} {f} (k : IsScalar Z f) : Commute (L.scalar Z f) Φ := by
  lamination_instances P Γ H
  exact k.commute_of h.continuous fun a => (h.commute_only (k.measurable a)).mul_left (h.commute_mul (k.isMult a))

theorem IsLocal.commute_colour (h : IsLocal L.toCuts μ Φ) (C : Colouring p W) (a k) : Commute (scalar C a L k) Φ :=
  h.commute_scalar (C.net.isScalar (by positivity) a)

structure Koszul.Setting (X : Row L n j μ) (C : Colouring p W) (B : Set H) (R : ℕ) (r : ℝ≥0) : Prop where
  nef : IsNef μ
  poly : Poly μ
  keeps : j.Keeps μ
  many : C.m < n
  window : W ⊆ L.window
  measurable : MeasurableSet B
  lt_one : r < 1
  region : ∀ a, {z | r < rel C a z} ⊆ region P R
  onto : ∀ a, ¬C.Z a ⊆ B → X.Onto (C.Z a) {z | r < rel C a z}

namespace Koszul.Setting

variable {X : Row L n j μ} {C : Colouring p W} (h : Setting X C B R r)

def family : Family (Fin (C.m + n)) L where
  q k := Fin.append (scalar C · L k) X.Φ
  e := Fin.append 1 X.e
  j k := Fin.append (fun _ => p.cocycle (k + 1)) fun _ => j
  μ k := Fin.append (fun _ => p.weight (k + 1)) fun _ => X.weight
  form k := Fin.addCases (by simp [isForm_scalar]) (by simpa [Row.weight] using X.exists_bound.choose_spec)
  nef k := Fin.addCases (by simp [p.isNef]) fun _ => by rw [Fin.append_right]; exact (isNef_sz _).mul h.nef
  keeps k := Fin.addCases (by simp [p.keeps_weight]) fun _ => by simp only [Fin.append_right]; exact h.keeps.mul_left (.const _)
  proj := Fin.addCases (by simp [isForm_one]) (by simp [X.proj])
  e_mul_e := Fin.addCases (by simp) (by simp [X.e_mul_e])
  e_mul k := Fin.addCases (by simp) (by simp [X.e_mul])
  commute k := Fin.addCases (fun a => Fin.addCases (by simp [(isForm_scalar ..).commute_colour])
    (by simp [(X.exists_bound.choose_spec _).commute_colour])) fun a => Fin.addCases
      (by simp [((X.exists_bound.choose_spec _).commute_colour ..).symm]) fun b => by by_cases e : a = b <;> simp [e, X.commute]
  commute_e k {c d} := by
    cases c using Fin.addCases <;> cases d using Fin.addCases <;> simp +contextual [(X.proj _).commute_colour, X.commute]
  commute_forms₂ := Fin.addCases (by simp) fun a => Fin.addCases (by simp) fun b => by by_cases e : a = b <;> simp [e, X.commute]

def _root_.SteinbergForms.Factor.Koszul.copies (m n : ℕ) : Finset (Fin (m + n)) := univ.map (Fin.natAddEmb m)

@[simp] theorem _root_.SteinbergForms.Factor.Koszul.notMem_copies {m} (a : Fin m) : a.castAdd n ∉ copies m n := by simp [copies, Fin.ext_iff]; omega

open Classical in
def slots (_ : Setting X C B R r) := copies C.m n ∪ (univ.filter (C.Z · ⊆ B)).image (Fin.castAdd n)

theorem isColour (a) : h.family.IsColour C a (a.castAdd n) := by constructor <;> simp [family]

theorem cc_copies (k) : h.family.cc j' k (copies ..) = j' * j ^ n := by simp [Family.cc, copies, family]

theorem wt_copies (k) : h.family.wt ρ k (copies ..) = ρ * X.weight ^ n := by simp [Family.wt, copies, family]

theorem mem_ball {k s} : s ∈ h.family.ball ρ k (copies ..) ↔ L.Le s (ρ * X.weight ^ n) ∧ s ∈ X.target :=
  and_congr (by rw [wt_copies]) (by simp [copies, family, Row.mem_target])

theorem onto_near {a} (g : ¬C.Z a ⊆ B) (w : IsWeight ρ) (b) : (h.family.near (C.measurable a) {z | r < rel C a z} w).Onto (.natAdd _ b) := by
  obtain ⟨Ψ, t, l, c, e⟩ := h.onto a g b
  refine h.family.onto_near _ w (h.region a) (ν := X.weight) (Φ := X.Φ b) (by simp [family]) ((Poly.size _).mul h.poly) (.growth t) l
    (Fin.addCases (by simp [family, (l.commute_colour ..).symm]) (by simpa [family] using c)) ?_ (by simpa only [family, Fin.append_right] using e)
  exact ⟨((Poly.size (-1)).sup (.growth t)).mono (isWeight_ite (Poly.size _).1 (Poly.growth t).1 _) (.of_forall fun _ _ _ => by split_ifs <;> simp),
    .of_forall fun _ _ _ m => by simp only [m, ↓reduceIte]; simp⟩

theorem exact (w : IsWide p'.ω ρ) (q : j'.Keeps ρ) {N} (l : n ≤ N) : (h.family.global j' w.1).Exact ∅ h.slots N := by
  classical
  suffices ∀ G : Finset _, (∀ a ∈ G, ¬C.Z a ⊆ B) → (h.family.global j' w.1).Exact ∅ (copies C.m n ∪ Gᶜ.image (Fin.castAdd n)) N by
    simpa [slots] using this {a | ¬C.Z a ⊆ B}
  intro G
  induction G using Finset.induction with
  | empty =>
    exact fun _ => (Norms.exact_union (by simp [disjoint_right]) fun A s => Family.exact_colours (f := Fin.castAddOrderEmb n) h.isColour
      (fun a => notMem_mono s (notMem_copies a)) w q).degree N
  | insert a G m i =>
    intro g
    refine (h.isColour a).drop (by simp) h.lt_one q h.window (by rw [← union_insert, ← image_insert, insert_compl_insert m]; exact i (by grind))
      (Norms.exact_of_onto (forall_mem_map.2 fun b _ => h.onto_near (g a (by simp)) _ b) subset_union_left fun S s c => ?_)
    by_contra! k
    have := (card_le_card (s := S) fun c m => (mem_union.1 (s m)).resolve_left (k c · m)).trans (card_image_le.trans (card_finset_fin_le _))
    have := h.many; omega

end Koszul.Setting

end

end SteinbergForms.Factor
