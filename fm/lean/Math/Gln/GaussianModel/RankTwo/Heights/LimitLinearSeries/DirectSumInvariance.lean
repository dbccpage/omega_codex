import Gln.GaussianModel.RankTwo.Heights.LimitLinearSeries.ModuleEquivalence
import Gln.GaussianModel.RankTwo.Foundations.LangtonValuedLattices.HallLemma.Packing

noncomputable section
namespace RankTwoForms.Heights
open GaussianFoundations GaussianFoundations.Galois Maass Lin.Sub ValuedField ValuedField.Hall
variable {K : Lin} [Tensor K] [ValuedField K] {α ι κ μ : Type} [Finite ι] [Finite κ] [Finite μ] {S T : Set Site} {ε t : ℝ}

theorem isPacking_of_graphIso {E : Lin} [Tensor E] [Nonempty μ] {Φ : E.Sub (μ ⊕ Unit)} {U : E.Sub Unit} (i : GraphIso Φ ⊥ (U.pow μ) ⊥ ⊤) :
    IsPacking Φ ∧ packBase Φ = U := by
  refine ⟨⟨⟨U, i.source⟩, i.target, ?_, ?_⟩, by rw [packBase, i.source]; ext; simp⟩ <;> rw [← rk_eq_zero]
  · have := rk_map_fst_add Φ; rw [i.slack, rk_bot] at this; linarith [rk_exact .fst Φ]
  · have := rk_map_snd_add Φ; rw [i.kernel, rk_bot] at this; linarith [rk_exact .snd Φ]

theorem exists_packing_base {E : Lin} [Tensor E] [Complete E] {k : SubField E} (h : k.Rich) (c : T.Countable) {U : E.Sub Unit} (n : k U) (o : On Tᶜ U)
    (r : Nat.card μ * rk U = 1) : ∃ Φ : E.Sub (μ ⊕ Unit), IsPacking Φ ∧ k Φ ∧ On Tᶜ Φ ∧ packBase Φ = U := by
  obtain ⟨Φ, m, i⟩ := h.exists_graphIso (E' := ⊥) (E := U.pow μ) (F' := ⊥) (F := (⊤ : E.Sub Unit)) (Class.bot _) (Class.pow _ n) (Class.bot _) (Class.top _)
    bot_le bot_le (by simpa [rk_bot] using r)
  have : Nonempty μ := (Nat.card_ne_zero.1 fun z => by simp [z] at r).1
  obtain ⟨p, e⟩ := isPacking_of_graphIso i
  obtain ⟨g, f, q⟩ := exists_perm_off c o Φ
  refine ⟨_, p.perm g, k.perm_mem g m, q, ?_⟩
  rw [← Hom.map_packBase, e, f]

namespace FinModule
variable (y : FinModule K α ι)

@[simps] def left (μ : Type) [Finite μ] : FinModule K α (ι × μ) := ⟨y.lattice.left μ, fun i => (y.rel i).left μ, Nat.card μ * y.unit⟩

theorem matches_of_iff {y' : FinModule K α κ} (R : K.Mod (ι ⊕ κ)) (a : y.lattice ≤ R.map .fst) (b : y'.lattice ≤ R.map .snd)
    (h : ∀ x x', R.Rel x x' → (x ∈ y.lattice ↔ x' ∈ y'.lattice) ∧ ∀ i, x ∈ y.rel i ↔ x' ∈ y'.rel i) : Matches 0 y y' (R ⊓ y.lattice.prod y'.lattice) where
  le := inf_le_right
  fst := .of_le fun _ m => let ⟨x, r⟩ := mem_map_fst.1 (a m); mem_map_fst.2 ⟨x, r, rel_prod.2 ⟨m, (h _ _ r).1.1 m⟩⟩
  snd := .of_le fun _ m => let ⟨x, r⟩ := mem_map_snd.1 (b m); mem_map_snd.2 ⟨x, r, rel_prod.2 ⟨(h _ _ r).1.2 m, m⟩⟩
  image i := .of_le fun _ m => let ⟨_, m, r⟩ := mem_relImage.1 m; ((h _ _ r.1).2 i).1 m
  preimage i := .of_le fun _ m => let ⟨_, m, r⟩ := mem_relPreimage.1 m; ((h _ _ r.1).2 i).2 m

variable {y} [Countable α] (cT : T.Countable) (o : ValuedField.Lies Tᶜ y.lattice) (p : 0 < y.unit)
include cT o p

theorem alike_left (μ : Type) [Finite μ] [Nonempty μ] : Alike T 0 (y.left μ) y := by
  obtain ⟨S, cS, a⟩ := y.exists_lies
  obtain ⟨Φ, h, c, f⟩ : ∃ Φ : K.Sub (μ ⊕ Unit), IsPacking Φ ∧ Data.const Φ ∧ On (T ∪ S)ᶜ Φ := by
    obtain ⟨Φ, h, c⟩ := (const_isRich (K := K)).1 μ
    obtain ⟨g, -, f⟩ := exists_perm_off (X := (⊤ : K.Sub Unit)) (cT.union cS) (Class.top _) Φ
    exact ⟨_, h.perm g, Data.const.perm_mem g c, f⟩
  have b := (On _).packBase f
  have b' := (ValuedField.Lies _).packAlong (κ := ι) (lies_sub.2 f)
  have q := (h.hom sub).along ι
  have e : rk (packBase Φ) * (y.left μ).unit = y.unit := by rw [h.rk_base, left_unit, inv_mul_cancel_left₀ (Nat.cast_ne_zero.2 Nat.card_pos.ne')]
  refine ⟨T ∪ S, _, ⊤, _, by simp, ⟨by rw [left_lattice]; sites [a.1], fun i => by rw [left_rel]; sites [a.2 i]⟩, a.mono (by simp), b, Class.top _, ?_, e ▸ p, by simpa using e,
    (matches_of_iff _ (packAlong ι (sub Φ)) (by rw [q.map_fst, ← Hom.map_packBase]; exact inf_le_right) (by simp [q.map_snd]) fun x x' r => ?_).mono (by simp)⟩
  · simp only [times_lattice, left_lattice]; sites
  have k {Y : K.Mod ι} (l : ValuedField.Lies S Y) : x ∈ Y.left μ ↔ x' ∈ Y :=
    mem_left.trans (mem_iff_of_packing h (unimodular_const c) (mem_packAlong.1 r)).symm
  have := (q.source x).1 ⟨_, r⟩
  exact ⟨by rw [times_top, times_lattice, left_lattice, mem_inf, k a.1, Hom.map_packBase]; tauto, fun i => k (a.2 i)⟩

theorem alike_times {Z : K.Sub Unit} (a : y.Lies S) (z : On (T ∪ S)ᶜ Z) (n : 0 < rk Z) : Alike T 0 (y.times Z) y := by
  obtain ⟨A, l, cA, a⟩ := a.exists_countable
  obtain ⟨Q, l', cQ, z⟩ := On.exists_countable z
  obtain ⟨Z', z', r⟩ : ∃ Z' : K.Sub Unit, On (T ∪ A ∪ Q)ᶜ Z' ∧ rk Z = rk Z' :=
    let ⟨g, _, f⟩ := exists_perm_off (X := (⊤ : K.Sub Unit)) ((cT.union cA).union cQ) (Class.top _) Z; ⟨_, f, by simp⟩
  obtain ⟨R, f, i, e⟩ : ∃ R, On (T ∪ A)ᶜ R ∧ GraphIso (sub R) ⊥ (sub Z) ⊥ (sub Z') ∧ ∀ x x', (sub R).Rel x x' → (x ∈ (ball 0 : K.Mod Unit) ↔ x' ∈ (ball 0 : K.Mod Unit)) := by
    obtain ⟨b, f⟩ := exists_basis_off (M := lat Z') (E := Z) (by simpa) (cT.union cA) (by sites) (by sites)
    exact ⟨b.rel, f, by simpa using b.sub_iso, fun x x' r => ⟨fun m => (b.image.le (mem_relImage.2 ⟨x, m, r⟩)).2, fun m =>
      (b.down_self.le (mem_relPreimage.2 ⟨x', ⟨by simpa using b.up_le ⊤ (mem_relImage.2 ⟨x, trivial, r⟩), m⟩, r⟩)).2⟩⟩
  have rel (x x') : (inter fun i : ι => (sub R).comap ((Mat.pull fun _ => i).prod (.pull fun _ => i))).Rel x x' ↔ ∀ i, (sub R).Rel (fun _ => x i) fun _ => x' i :=
    mem_inter.trans (forall_congr' fun k => rel_comap_prod.trans (by simp [Function.comp_def]))
  refine ⟨T ∪ A ∪ Q, ⊤, Z', _, by grind, (a.mono (by grind)).times (by sites), a.mono (by grind), Class.top _, z', ?_, by simpa using mul_pos n p, by simp [r],
    (matches_of_iff _ (inter fun i : ι => (sub R).comap ((Mat.pull fun _ => i).prod (.pull fun _ => i))) (fun x m => ?_) (fun x m => ?_) fun x x' r => ?_).mono (by simp)⟩
  · exact Class.inf _ (Class.inter _ fun _ => by sites) (by simp only [times_lattice]; sites)
  · choose v h using fun k => mem_map_fst.1 (i.source.ge (mem_pow.1 m.1.2 k))
    exact mem_map_fst.2 ⟨(v · ()), (rel ..).2 h⟩
  · choose v h using fun k => mem_map_snd.1 (i.target.ge (mem_pow.1 m.2 k))
    exact mem_map_snd.2 ⟨(v · ()), (rel ..).2 h⟩
  rw [rel] at r
  have k {Y : K.Mod ι} (l : ValuedField.Lies A Y) : x ∈ Y ↔ x' ∈ Y := by
    have h {R : K.Sub (Unit ⊕ Unit)} {x x' : ι → _} (f : On (T ∪ A)ᶜ R) (z : ∀ v, (sub R).Rel 0 v → v = 0)
        (e : ∀ x x', (sub R).Rel x x' → x ∈ (ball 0 : K.Mod Unit) → x' ∈ (ball 0 : K.Mod Unit))
        (r : ∀ i, (sub R).Rel (fun _ => x i) fun _ => x' i) (m : x ∈ Y) : x' ∈ Y := by
      have : (lat R).map .fst = lat (R.map .fst) := (lat_map_le ..).antisymm fun x ⟨a, b⟩ =>
        let ⟨v, r⟩ := mem_map_fst.1 ((sub.map_map ..).le a); mem_map_fst.2 ⟨v, r, (ball_prod 0).le (rel_prod.2 ⟨b, e _ _ r b⟩)⟩
      obtain ⟨u, m, s⟩ : (fun q => x q.1) ∈ (Y ⊡ lat R).map (Mat.fst.right ι) := by
        rw [← product_map _, this, product_lat, Hom.map_map]
        exact ⟨mem_left.2 fun _ => m, mem_right.2 fun i => mem_map_fst.2 ⟨_, r i⟩⟩
      rw [product_lat] at m
      convert mem_left.1 m.1 (.inr ()) with i
      have := (r i).sub (mem_iff_rel.1 (mem_right.1 m.2 i))
      exact sub_eq_zero.1 (congrFun (z (_ - _) (by convert this; ext; simpa [sub_eq_zero, eq_comm] using congrFun s (i, ()))) ())
    exact ⟨h f (fun v r => mem_bot.1 (i.slack.le (by simpa [Lin.Sub.Rel] using r))) (fun _ _ r => (e _ _ r).1) r,
      h (Class.relSymm _ f) (fun v r => mem_bot.1 (i.kernel.le (by simpa [Lin.Sub.Rel] using (show (sub R).Rel v 0 by simpa using r)))) (fun _ _ r => (e _ _ (by simpa using r)).2) (by simpa using r)⟩
  have h₁ : x ∈ (sub Z).pow ι := mem_pow.2 fun k => i.source.le (mem_map_fst.2 ⟨_, r k⟩)
  have h₂ : x' ∈ (sub Z').pow ι := mem_pow.2 fun k => i.target.le (mem_map_snd.2 ⟨_, r k⟩)
  exact ⟨by rw [times_top, times_lattice, times_lattice, mem_inf, mem_inf, k a.1]; tauto, fun i => k (a.2 i)⟩

end FinModule
end RankTwoForms.Heights
