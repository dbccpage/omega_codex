import Gln.GaussianModel.RankTwo.BaseChange.ClassCalculus.TiltedHeights
import Gln.GaussianModel.MaassForms.Variety.Cut.Subspaces
import Gln.GaussianModel.MaassForms.Variety.Hull.Basic
import Gln.GaussianModel.MaassForms.RichFields.Subfield

noncomputable section
namespace RankTwoForms.Change
open GaussianFoundations GaussianFoundations.Galois Maass Lin.Sub Filter Topology

variable {Ω : Lin} [Tensor Ω] {V : Variety Ω (Fin 2)} {P : Class Ω} {c : Ω.Sub Unit → ℝ} {ι κ : Type} [Finite ι] [Finite κ] {Y : Ω.Sub ι} {N A N' A' Q : Ω.Sub Unit}

theorem indep_prod {μ : Type} [Finite μ] {X : Ω.Sub ι} {Y : Ω.Sub κ} {Z : Ω.Sub μ} : Indep (X.prod Y) Z ↔ Indep X Z ∧ Indep Y Z := by
  refine ⟨fun i => ⟨?_, ?_⟩, fun h => (Apart Z).prod h.1 h.2⟩
  · rw [show X = (X.prod Y).comap .inl by ext; simp]; exact (Apart Z).comap i
  · rw [show Y = (X.prod Y).comap .inr by ext; simp]; exact (Apart Z).comap i

variable (V) in
def Reaches (Y : Ω.Sub ι) (Z : Ω.Sub κ) : Prop := ∃ R, V.const R ∧ relImage R Y = Z

theorem Reaches.trans {μ : Type} [Finite μ] {Z : Ω.Sub κ} {W : Ω.Sub μ} : Reaches V Y Z → Reaches V Z W → Reaches V Y W :=
  fun ⟨_, r, e⟩ ⟨_, s, f⟩ => ⟨_, Class.relComp _ s r, by simp [e, f]⟩

theorem reaches_inf {C} (c : V.const C) (Y : Ω.Sub ι) : Reaches V Y (Y ⊓ C) := ⟨relOfMat 1 ⊓ C.comap .snd, Class.inf _ (by simp) (Class.comap _ c), by ext; simp⟩

theorem reaches_map (f : Mat ι κ) (Y : Ω.Sub ι) : Reaches V Y (Y.map f) := ⟨relOfMat f, by simp⟩

theorem Reaches.refl (Y : Ω.Sub ι) : Reaches V Y Y := ⟨relOfMat 1, by simp⟩

variable (V P c) in
structure IsMultiplicativeRankFunctionalCost : Prop where
  le : V.const.toClass ≤ P
  nonneg (A : _) : 0 ≤ c A
  const {Q : Ω.Sub Unit} : V.const Q → c Q = 0
  submodular {A B : Ω.Sub Unit} : P A → P B → c (A ⊔ B) + c (A ⊓ B) ≤ c A + c B
  sup {A Q : Ω.Sub Unit} : P A → V.const Q → Indep A Q → c (A ⊔ Q) = (1 - rk Q) * c A

namespace IsMultiplicativeRankFunctionalCost
variable (h : IsMultiplicativeRankFunctionalCost V P c)
include h

theorem sup_le (a : P A) (q : V.const Q) : c (A ⊔ Q) ≤ c A := by linarith [h.submodular a (h.le q), h.const q, h.nonneg (A ⊓ Q)]

theorem inf_le (a : P A) (q : V.const Q) : c (A ⊓ Q) ≤ c A := by linarith [h.submodular a (h.le q), h.const q, h.nonneg (A ⊔ Q)]

theorem reaches (r : Reaches V A A') (a : P A) : c A' ≤ c A := by
  obtain ⟨R, r, rfl⟩ := r
  obtain ⟨Φ, p, k, i⟩ := V.exists_indep_packing (Unit ⊕ Unit) (A.prod R)
  have ⟨ia, ir⟩ := indep_prod.1 i
  have key {B} (b : P B) (i : Indep B Φ) (e : Unit → Unit ⊕ Unit) : c (pack Φ (comap (.pull e) B)) = 2⁻¹ * c B := by
    have z : V.const (pack Φ (ker (.pull e))) := Class.pack _ k (by in_class)
    have m (B : Ω.Sub Unit) : (B.pow _).map (.pull e) = B := Lin.Sub.ext fun x =>
      ⟨fun m => by obtain ⟨y, n, rfl⟩ := mem_map.1 m; simpa using mem_pow.1 n (e ()), fun m => mem_map.2 ⟨fun _ => x (), mem_pow.2 fun _ => m, by simp⟩⟩
    have r := rk_exact (.pull e) (⊤ : Ω.Sub _)
    rw [top_inf_eq, show map (.pull e) (⊤ : Ω.Sub _) = ⊤ by simpa using m ⊤] at r
    rw [show comap (.pull e) B = B.pow _ ⊔ ker (.pull e) by rw [← Lin.Sub.comap_map, m], p.packs.pack_sup (.base (by sites)) (.base (by sites)), p.packs.pack_pow i.symm,
      Cut.pow_unit, h.sup b z (by sites), p.rk_pack (by sites), eq_sub_of_add_eq r]
    norm_num
  have x : P (pack Φ (A.comap .fst)) := Class.pack _ (h.le k) (Class.comap _ a)
  have y := Class.pack _ k r
  have z : V.const (pack Φ (ker .snd)) := Class.pack _ k (by in_class)
  have l := (h.sup_le (Class.inf _ x (h.le y)) z).trans (h.inf_le x y)
  rw [← p.packs.pack_inf, ← p.packs.pack_sup (.base (by sites)) (.base (by sites)), ← Lin.Sub.comap_map, ← relImage, key (Class.relImage _ (h.le r) a) (by sites), key a ia] at l
  linarith

variable [Complete Ω]

theorem inf (a : P A) (q : V.const Q) (i : Indep A Q) : c (A ⊓ Q) = rk Q * c A := by
  obtain ⟨R, U, r, -, _, _, _⟩ := i.exists_countable
  obtain ⟨C, k, _, e⟩ := V.rich.exists_isCompl_off (le_baseConstantPart q) r (by sites)
  have l := h.sup_le (Class.inf _ a (h.le q)) k
  rw [show A ⊓ Q ⊔ C = A ⊔ C by rw [← sup_of_le_right (inf_le_right (a := A) (b := C)), ← sup_assoc, ← i.inf_sup (by sites), e.sup_eq_top]; simp,
    h.sup a k (by sites), show rk C = 1 - rk Q by simpa [eq_sub_iff_add_eq'] using rk_add_of_isCompl e] at l
  linarith [h.submodular a (h.le q), h.const q, h.sup a q i]

private theorem pack_le_aux {R : Ω.Sub (ι ⊕ κ)} {Φ Ψ} (r : V.const R) (y : P Y) (p : IsPacking Φ) (q : IsPacking Ψ) (k : V.const Φ) (d : V.const Ψ)
    (i : Indep Y Φ ∧ Indep R Φ ∧ Indep Y Ψ ∧ Indep R Ψ ∧ Indep Φ Ψ) : Nat.card κ * c (pack Ψ (R.relImage Y)) ≤ Nat.card ι * c (pack Φ Y) := by
  obtain ⟨_, _, _, _, _⟩ := i
  have a := Class.pack _ (h.le k) y
  have b := Class.pack _ (h.le d) (Class.relImage _ (h.le r) y)
  have k' := Class.packBase _ k
  have d' := Class.packBase _ d
  have pw (μ : Type) [Finite μ] : (packBase Φ ⊓ packBase Ψ).pow μ = (packBase Φ).pow μ ⊓ (packBase Ψ).pow μ := by ext; simp [forall_and]
  have e {Q} (i : Indep (Y.comap .fst ⊓ R) Q) : R.relImage (Y ⊓ pow ι Q) ⊓ Q.pow κ = R.relImage Y ⊓ Q.pow κ := by
    refine le_antisymm (by gcongr; simp) (le_inf ?_ inf_le_right)
    rw [relImage, ← map_inf_pow i]
    exact Lin.Sub.map_mono _ fun x => by simp +contextual
  have l : Reaches V (pack Φ Y ⊓ packBase Ψ) (pack Ψ (R.relImage Y) ⊓ packBase Φ) := by
    refine .trans (Z := Y ⊓ (packBase Φ ⊓ packBase Ψ).pow ι) ⟨_, Class.relSymm _ k, ?_⟩
      (.trans ⟨R, r, rfl⟩ ((reaches_inf (Class.pow _ (Class.inf _ k' d')) _).trans ⟨Ψ, d, ?_⟩))
    · rw [relImage_relSymm, relPreimage, inf_comm, ← unpack, pw, ← inf_assoc, ← p.packs.unpack_pack, ← p.packs.unpack_inf_pow (.base ‹_›), Cut.pow_unit]
    · rw [e (by unfold packBase; sites), relImage, inf_comm, ← pack, pw, ← inf_assoc, q.packs.pack_inf_base, q.packs.pack_inf_pow (.base (by sites)), Cut.pow_unit]
  replace l := h.reaches l (Class.inf _ a (h.le d'))
  have := p.nonempty; have := q.nonempty
  rw [h.inf a d' (.base (by sites)), h.inf b k' (.base (by sites)), p.rk_base, q.rk_base, inv_mul_eq_div, inv_mul_eq_div,
    div_le_div_iff₀ (Nat.cast_pos.2 Nat.card_pos) (Nat.cast_pos.2 Nat.card_pos)] at l
  linarith

theorem pack_congr {Φ Ψ} (y : P Y) (p : IsPacking Φ) (q : IsPacking Ψ) (k : V.const Φ) (d : V.const Ψ) (i : Indep Y Φ) (j : Indep Y Ψ) : c (pack Ψ Y) = c (pack Φ Y) := by
  have := p.nonempty
  have key {Φ Ψ} (p : IsPacking Φ) (q : IsPacking Ψ) (k : V.const Φ) (d : V.const Ψ) (i : Indep Y Φ) (j : Indep Y Ψ) (l : Indep Φ Ψ) : c (pack Ψ Y) ≤ c (pack Φ Y) := by
    simpa using h.pack_le_aux (Class.relOfMat (f := 1) _) y p q k d ⟨i, (Apart Φ).relOfMat, j, (Apart Ψ).relOfMat, l⟩
  obtain ⟨Θ, t, e, l⟩ := V.exists_indep_packing ι (Y.prod (Φ.prod Ψ))
  obtain ⟨l, a, b⟩ := by simpa only [indep_prod] using l
  exact ((key t q e d l j b.symm).trans (key p t k e i l a)).antisymm ((key t p e k l i a.symm).trans (key q t d e j l b))

theorem pack_le {Z : Ω.Sub κ} {Φ Ψ} (r : Reaches V Y Z) (y : P Y) (p : IsPacking Φ) (q : IsPacking Ψ) (k : V.const Φ) (d : V.const Ψ) (i : Indep Y Φ) (j : Indep Z Ψ) :
    Nat.card κ * c (pack Ψ Z) ≤ Nat.card ι * c (pack Φ Y) := by
  obtain ⟨R, r, rfl⟩ := r
  have := p.nonempty; have := q.nonempty
  obtain ⟨Φ', p', k', a⟩ := V.exists_indep_packing ι (Y.prod R)
  obtain ⟨Ψ', q', d', b⟩ := V.exists_indep_packing κ (Y.prod (R.prod Φ'))
  simp only [indep_prod] at a b
  rw [h.pack_congr y p' p k' k a.1 i, h.pack_congr (Class.relImage _ (h.le r) y) q' q d' d ((Apart Ψ').relImage b.2.1 b.1) j]
  exact h.pack_le_aux r y p' q' k' d' ⟨a.1, a.2, b⟩

theorem le_pack {Φ} (r : Reaches V Y A) (y : P Y) (p : IsPacking Φ) (k : V.const Φ) (i : Indep Y Φ) : c A ≤ Nat.card ι * c (pack Φ Y) := by
  obtain ⟨Ψ, q, d, j⟩ := V.exists_indep_packing Unit A
  simpa [show pack Ψ A = A by simpa using q.packs.pack_pow j.symm] using h.pack_le r y p q k d i j

end IsMultiplicativeRankFunctionalCost

variable {k : SubField Ω} {M X : Sys Ω} {Λ ε : ℝ}

theorem preHull_mul_submodular (l : 0 ≤ Λ) (N A N' A' : Ω.Sub Unit) (M : Sys Ω) :
    (Maass.sys (N ⊔ N') (A ⊔ A') * M).raw k Λ + (Maass.sys (N ⊓ N') (A ⊓ A') * M).raw k Λ ≤ (Maass.sys N A * M).raw k Λ + (Maass.sys N' A' * M).raw k Λ := by
  obtain ⟨P, D, R, h₁, h₂, h₃, h₄, p, d, rfl⟩ := M.exists_apart₄ N A N' A'
  have h := unnormalisedHull_submodular (k := k) l (N ⊓ P) (A ⊔ D) (N' ⊓ P) (A' ⊔ D)
  rw [← Indep.sup_inf (by sites) (by sites), ← sup_sup_distrib_right, ← inf_inf_distrib_right,
    show (A ⊔ D) ⊓ (A' ⊔ D) = A ⊓ A' ⊔ D by simpa using (inf_sup_pow (On.indep_compl h₂ d) (On.indep_compl h₄ d)).symm] at h
  simpa only [sys_mul h₁ h₂ p d, sys_mul h₃ h₄ p d, sys_mul (Class.sup _ h₁ h₃) (Class.sup _ h₂ h₄) p d, sys_mul (Class.inf _ h₁ h₃) (Class.inf _ h₂ h₄) p d, Sys.raw_sys_eq_unnormalisedHull]

def cost (k : SubField Ω) (M : Sys Ω) (Λ : ℝ) (A : Ω.Sub Unit) : ℝ := exc ⊤ A * ((Maass.sys ⊤ A * M).hull k Λ - M.hull k Λ)

theorem cost_functional_eq_div_rank_sub_hull (m : M.Over k ⊤) (l : 0 ≤ Λ) (A) : cost k M Λ A = (Maass.sys ⊤ A * M).raw k Λ / M.rank - exc ⊤ A * M.hull k Λ := by
  rw [cost, mul_sub, Sys.excess_mul_hull_mul k.top m l]

theorem cost_functional_le_add_dist (m : M.Over k ⊤) (l : 0 ≤ Λ) (A A') : cost k M Λ A ≤ cost k M Λ A' + Λ * dist A A' := by
  have h := div_le_div_of_nonneg_right (Sys.mul_le_add_inf k.top m.source l A A') m.pos.le
  rw [add_div, ← mul_assoc, mul_div_cancel_right₀ _ m.pos.ne', top_inf_eq] at h
  rw [cost_functional_eq_div_rank_sub_hull m l, cost_functional_eq_div_rank_sub_hull m l, dist_eq_excess_add_excess]
  linarith [mul_le_mul_of_nonneg_right (excess_triangle₄ ⊤ A A') (Sys.hull_nonneg (X := M) (k := k) l), mul_le_mul_of_nonneg_left (m.hull_le l) (exc_nonneg A A')]

variable [Complete Ω]

theorem cost_isMultiplicativeRankFunctional₂ (m : M.Over V.const ⊤) (l : 0 ≤ Λ) : IsMultiplicativeRankFunctionalCost V ⊤ (cost V.const M Λ) := by
  have o {A} (p : 0 < exc ⊤ A) {F : SubField Ω} (a : F A) := (Sys.over_sys (k := V.const)).2 ⟨V.const.top, a, p⟩
  have sup {A Q} (q : V.const Q) (i : Indep A Q) : cost V.const M Λ (A ⊔ Q) = (1 - rk Q) * cost V.const M Λ A := by
    obtain z | p := (exc_nonneg ⊤ Q).eq_or_lt
    · simp [cost, top_unique (excess_eq_zero₂.1 z.symm)]
    rw [cost, cost, Cut.excess_sup_of_indep₃ (by simp) i, ← top_inf_eq ⊤, ← Cut.sys_mul (by sites), top_inf_eq, mul_right_comm _ _ M,
      Sys.hull_mul_const V.rich (Sys.source_mem_mul (by simp) m.source) (o p q) l]; ring
  refine ⟨fun _ _ _ _ => trivial, fun A => ?_, fun q => ?_, fun {A B} _ _ => ?_, fun _ => sup⟩
  · obtain z | p := (exc_nonneg ⊤ A).eq_or_lt
    · simp [cost, ← z]
    exact mul_nonneg p.le (sub_nonneg.2 (mul_comm M _ ▸ Sys.hull_le_mul V.rich m.source (o p (F := ⊤) trivial) l))
  · simpa [cost, ← Sys.one_def] using sup (A := ⊥) q (by simp)
  · have h := div_le_div_of_nonneg_right (preHull_mul_submodular (k := V.const) l ⊤ A ⊤ B M) m.pos.le
    simp only [cost_functional_eq_div_rank_sub_hull m l, excess_eq_rank_sub_rank_inf₂, add_div, sup_idem, top_inf_eq] at h ⊢
    linear_combination h + M.hull V.const Λ * rk_sup_add_inf A B

theorem cost_excess_mul_hull_sub_le (m : M.Over V.const ⊤) (l : 0 ≤ Λ) (n : V.const N) (A) :
    exc N A * ((Maass.sys N A * M).hull V.const Λ - M.hull V.const Λ) ≤ cost V.const M Λ (N ⊓ A) := by
  have h := Sys.hull_mul_add_quot n V.const.top m l le_top (N ⊓ A)
  have z := (cost_isMultiplicativeRankFunctional₂ m l).nonneg N
  rw [Hulls.excess_self_inf₃, sup_of_le_right inf_le_left, Sys.hull_mul_congr (A' := A) n m.source l (by simp)] at h
  simp only [cost, Hulls.excess_inf_eq_add₂, top_inf_eq] at h z ⊢
  linarith

variable {Ω' : Lin} [Tensor Ω'] [Complete Ω'] {V' : Variety Ω' (Fin 2)} (e : Change V V')

theorem exists_reaches {Z : Ω'.Sub κ} (z : V'.field Z) (p : 0 < ε) : ∃ (ι : Type) (_ : Finite ι) (Y : Ω.Sub ι) (Z' : _), V.field Y ∧ Reaches V' (e Y) Z' ∧ dist Z Z' < ε := by
  let A (g : Σ n, {Y : Ω.Sub (Fin n) // V.field Y}) := e g.2.1
  have h : V'.const.adjoin A Z := e.generate (SubField.le_adjoin ..) (fun ι _ X x => by
    obtain ⟨n, ⟨f⟩⟩ := Finite.exists_equiv_fin ι
    convert (V'.const.adjoin A).reindex (e := f.symm) (SubField.adjoin_self (k := V'.const) (A := A) ⟨n, X.reindex f, Class.reindex _ x⟩)
    ext; simp [A, x]) z
  obtain ⟨α, _, s, g, R, r, d⟩ := SubField.exists_expr h p
  have y a := V.field.perm_mem (s a) (g a).2.2
  exact ⟨_, inferInstance, _, _, Class.sigma _ y, ⟨R, r, by rw [e.map_sigma y]; simp only [e.map_perm _ (g _).2.2, A]⟩, d⟩

theorem exists_hull_le {X : Sys Ω'} (x : X.Over V'.const V'.field) (p : 0 < ε) : ∃ Z : Sys Ω, Z.Over V.const V.field ∧ ∃ C ≥ 0, ∀ M : Sys Ω', M.Over V'.const ⊤ → ∀ Λ, 0 ≤ Λ →
    (X * M).hull V'.const Λ - M.hull V'.const Λ ≤ C * ((e.sys Z * M).hull V'.const Λ - M.hull V'.const Λ) + ε * Λ := by
  obtain ⟨N, A, rfl⟩ := X.exists_rep
  obtain ⟨n, a, r⟩ := Sys.over_sys.1 x
  obtain ⟨ι, _, Y, B, y, b, d⟩ := e.exists_reaches (Class.inf _ (V'.le n) a) (mul_pos p r)
  obtain ⟨Φ, q, k, i⟩ := V.exists_indep_packing (ι ⊕ Unit) (Y.prod (⊥ : Ω.Sub Unit))
  have y' : V.field (Y.prod (⊥ : Ω.Sub Unit)) := by in_class
  have z := Class.pack _ (V.le k) y'
  have key {M : Sys Ω'} (m : M.Over V'.const ⊤) {Λ} (l : 0 ≤ Λ) : (Maass.sys N A * M).hull V'.const Λ - M.hull V'.const Λ ≤
      Nat.card (ι ⊕ Unit) / exc N A * cost V'.const M Λ (e (pack Φ (Y.prod ⊥))) + ε * Λ := by
    have h := (cost_isMultiplicativeRankFunctional₂ m l).le_pack (Y := e (Y.prod (⊥ : Ω.Sub Unit))) (.trans ⟨(relOfMat .inl).relSymm, Class.relSymm _ (by simp), by ext; simp [y]⟩ b) trivial
      (isPacking_emb e.toPartialFieldEmb (V.le k) q) (e.const k) (e.toPPoint.indep y' (V.le k) i)
    rw [← emb_pack _ (V.le k) y'] at h
    rw [← sub_le_iff_le_add, div_mul_eq_mul_div, le_div_iff₀ r]
    linarith [cost_excess_mul_hull_sub_le m l n A, cost_functional_le_add_dist m l (N ⊓ A) B, mul_le_mul_of_nonneg_left d.le l]
  generalize pack Φ _ = Z at z key
  have r' : exc ⊤ (e Z) = exc ⊤ Z := by simpa using e.exc_apply_apply V.field.top z
  simp only [cost, r', ← mul_assoc] at key
  obtain h | h := (exc_nonneg ⊤ Z).eq_or_lt
  · exact ⟨1, .one, 0, le_rfl, fun M m Λ l => by simpa [← h] using key m l⟩
  refine ⟨_, Sys.over_sys.2 ⟨V.const.top, z, h⟩, Nat.card (ι ⊕ Unit) / exc N A * exc ⊤ Z, by positivity, fun M m Λ l => ?_⟩
  simpa [Change.sys, Sys.map_sys _ V.field.top z] using key m l

end RankTwoForms.Change
