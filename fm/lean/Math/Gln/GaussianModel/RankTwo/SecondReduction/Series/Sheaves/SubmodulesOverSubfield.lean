import Gln.GaussianModel.RankTwo.SecondReduction.Series.Sheaves.Defs
import Gln.GaussianModel.RankTwo.SecondReduction.Series.Gauss.SharedOperators
import Gln.GaussianModel.RankTwo.Foundations.LatticeBases.ReducedTests

noncomputable section
namespace RankTwoForms.Integers
open GaussianFoundations hiding red
open GaussianFoundations.Galois Maass Lin.Sub Filter Topology ValuedField
open Gauss (each)
open IsScalingEmbedding (lat_map_snd)

variable {K : Lin} [Tensor K] [ValuedField K] {ι κ α : Type} [Finite ι] [Finite κ] [Finite α] {P : SubField K} {X : K.Sub ι} {E : K.Sub κ}
  {Y M : K.Mod ι} {t : ℝ}

namespace ModOver

protected theorem sub (x : P X) : ModOver P (sub X) :=
  ⟨Unit, inferInstance, X.comap .snd, P.comap x, by ext; simpa using fun _ => ⟨0, zero_mem _⟩⟩

theorem ball_zero : ModOver P (ball 0 : K.Mod ι) := ⟨ι, ‹_›, relOfMat 1, P.relOfMat, by simp⟩

protected theorem lat (x : P X) : ModOver P (lat X) := (ModOver P).inf (ModOver.sub x) ball_zero

protected theorem span : ModOver P Y → P (span Y) := by
  rintro ⟨κ, _, R, r, rfl⟩; simpa [span_sub] using P.relImage r P.top

protected theorem core : ModOver P Y → P (core Y) := by
  rintro ⟨κ, _, R, r, rfl⟩; simpa using P.relImage r P.bot

protected theorem move (g) : ModOver P Y → ModOver P (move g Y) := by
  rintro ⟨κ, _, R, r, rfl⟩; exact ⟨κ, ‹_›, perm g R, P.perm_mem g r, by simp⟩

protected theorem act {a : K.Map ι κ} (h : P a.graph) (y : ModOver P Y) : ModOver P (a.act Y) :=
  act_eq_relImage a Y ▸ (ModOver P).relImage (ModOver.sub h) y

protected theorem modOver_preact₂ {a : K.Map κ ι} (h : P a.graph) (y : ModOver P Y) : ModOver P (a.submodulePreimage Y) :=
  preact_eq_relPreimage a Y ▸ (ModOver P).relPreimage (ModOver.sub h) y

protected theorem mono {P'} (l : P ≤ P') : ModOver P Y → ModOver P' Y := fun ⟨κ, i, R, r, e⟩ => ⟨κ, i, R, l r, e⟩

end ModOver

theorem act_each_eq_twist {ϖ : K.Map Unit Unit} {S : Set Site} (e : ϖ.act (ball 0) = ball t) (c : S.Countable) (o : On S ϖ.graph) (y : Lies Sᶜ Y) :
    (each ι ϖ).act Y = twist t Y := by
  obtain ⟨R, r⟩ := exists_image Y
  obtain ⟨T, l, c', y⟩ := Lies.exists_countable y
  obtain ⟨g, U, f, -, -, d, i⟩ := exists_perm_fresh c' c R
  obtain rfl : (sub (perm g R)).relImage (ball 0) = Y := by simpa [Lies.fixed y f] using congr(move g $r)
  have p := congr(sub $(Gauss.preimage_each o (Gauss.bijective_of_act e.ge) (X := perm g R) (by sites)))
  have k (x y) : (sub (perm g R)).Rel (sub.onMap (each ι ϖ) x) (sub.onMap (each ι ϖ) y) ↔ (sub (perm g R)).Rel x y := by
    conv_rhs => rw [← p, Hom.map_preimage, Lin.Sub.Rel, Lin.Map.mem_preimage]
    rw [Lin.Sub.Rel]; congr! 1; ext (_ | _) <;> simp [Gauss.each_apply]
  have b := sub.onMap_bijective (Gauss.bijective_each (κ := ι) (Gauss.bijective_of_act e.ge))
  rw [Hom.map_relImage, twist_sub, twist_ball, add_zero, ← Gauss.act_each_ball e]
  refine SetLike.ext (b.2.forall.2 fun y => ?_)
  simp [-Gauss.hom_each, mem_act, b.1.eq_iff, k]

theorem preact_each_eq_twist {ϖ : K.Map Unit Unit} {S : Set Site} (e : ϖ.act (ball 0) = ball t) (c : S.Countable) (o : On S ϖ.graph) (y : Lies Sᶜ Y) :
    (each ι ϖ).submodulePreimage Y = twist (-t) Y := by
  have := congr((each ι ϖ).submodulePreimage $(act_each_eq_twist e c o (Lies.twist y (-t))))
  rw [preact_act, (Lin.Map.injective_iff _).1 (Gauss.bijective_each (Gauss.bijective_of_act e.ge)).1, twist_twist] at this
  simpa [twist_zero] using this.symm

namespace IsValued
variable (h : IsValued P)
include h

theorem rich_valuedSubfield : P.Rich := let ⟨_, l, r, o, _⟩ := h.const; r.hasPackingsAndSwaps_of_le_of_le l o

theorem exists_res : ∃ k : SubField K.Res, k.Rich ∧ (∀ {ι : Type} [Finite ι] {X : K.Sub ι}, P X → old k (red X)) ∧
    ∀ {ι : Type} [Finite ι] {Z : K.Res.Sub ι}, k Z → ∃ X, P X ∧ red X = Z := by
  obtain ⟨k, l, r, o, s⟩ := h.const
  let σ := (red.toPPoint k).toPartialFieldEmb fun _ _ X Y x y => by simp [← s x y]
  exact ⟨σ.range, r.range σ, fun x => r.value_mem_overfield (y := red.toPPoint ⊤) (σ := σ) ⟨le_top, fun _ => rfl⟩ (fun _ _ X x => ⟨X, x, rfl⟩) trivial (o x),
    fun ⟨X, x, e⟩ => ⟨X, l x, e⟩⟩

theorem exists_compl (x : P X) : ∃ C, P C ∧ IsCompl (red X) (red C) := by
  obtain ⟨k, r, o, s⟩ := h.exists_res
  obtain ⟨_, z, i⟩ := r.exists_isCompl (o x)
  obtain ⟨C, c, rfl⟩ := s z
  exact ⟨C, c, i⟩

theorem exists_lat_le (y : ModOver P Y) : ∃ X, P X ∧ lat X ≤ Y ∧ red X = fib Y := by
  obtain ⟨κ, _, R, p, rfl⟩ := y
  obtain ⟨k, r, o, s⟩ := h.exists_res
  obtain ⟨_, z, i⟩ := r.exists_isCompl (X := red R ⊓ Lin.Sub.ker .snd) ((old k).inf (o p) ((old k).comap (Class.bot _)))
  obtain ⟨C, c, rfl⟩ := s z
  have e := red_inf_of_codisjoint (i.codisjoint.mono_left inf_le_left)
  have m : (red (R ⊓ C)).map .snd = (red R).map .snd := by
    have := congr(Lin.Sub.map .snd $(sup_inf_assoc_of_le (red C) (inf_le_left : red R ⊓ Lin.Sub.ker .snd ≤ _)))
    rw [i.sup_eq_top, top_inf_eq, Lin.Sub.map_sup, show (red R ⊓ Lin.Sub.ker .snd).map .snd = ⊥ from le_bot_iff.1 (map_le_iff.2 inf_le_right)] at this
    rw [e, this, inf_comm, bot_sup_eq]
  have n := rk_exact .snd (red (R ⊓ C))
  rw [e, inf_right_comm, i.inf_eq_bot, ← e, rk_bot, zero_add] at n
  have q := (eq_of_le_of_rk_le (red.map_le (R ⊓ C) .snd) (by simpa [n] using rk_map_le .snd (R ⊓ C))).symm
  refine ⟨(R ⊓ C).map .snd, P.map (P.inf p c), ?_, ?_⟩
  · grw [lat_map q, inf_le_left, lat_map_snd, inf_le_left]
  · rw [q, m, ← fib_lat_map, lat_map_snd, fib_inf_ball]

theorem exists_iso (x : P X) (e : P E) (n : rk E = rk X) : ∃ R, P R ∧ GraphIso R ⊥ E ⊥ X ∧ (sub R).relImage (ball 0) = lat X := by
  obtain ⟨k, r, o, s⟩ := h.exists_res
  obtain ⟨_, z, i⟩ := r.exists_graphIso_of_rk_sub_eq (Class.bot _) (o e) (Class.bot _) (o x) bot_le bot_le (by simpa)
  obtain ⟨C, c, rfl⟩ := s z
  obtain ⟨R, p, l, q⟩ : ∃ R, P R ∧ R ≤ E.prod X ∧ red R = red C ⊓ red (E.prod X) := by
    obtain ⟨_, c', j⟩ := r.exists_isCompl ((old k).sup (o c) (o (P.prod e x)))
    obtain ⟨D, d, rfl⟩ := s c'
    have u := red_sup_of_disjoint (j.disjoint.mono_left le_sup_left)
    refine ⟨(C ⊔ D) ⊓ E.prod X, P.inf (P.sup c d) (P.prod e x), inf_le_right, ?_⟩
    rw [red_inf_of_codisjoint (codisjoint_iff.2 (by rw [u, sup_right_comm, j.sup_eq_top])), u, ← inf_eq_right.2 (le_sup_right (a := red C) (b := red (E.prod X))),
      ← inf_assoc, sup_inf_assoc_of_le _ le_sup_left, j.symm.inf_eq_bot]
    simp
  replace i : GraphIso (red R) ⊥ (red E) ⊥ (red X) := by simpa [q] using i
  exact ⟨R, p, graphIso_of_red l i, relImage_ball_of_graphIso (graphIso_of_red l i) i⟩

theorem exists_basis (m : ModOver P M) (p : P E) (r : rk E = freeRk M) : ∃ b : Basis M E, P b.rel := by
  obtain ⟨μ, _, S, s, rfl⟩ := m
  obtain ⟨C, c, i⟩ := h.exists_compl (P.comap (f := .inl) s)
  have k {L : Lin} (S : L.Sub (μ ⊕ ι)) (E X : L.Sub μ) : (S ⊓ E.comap .fst).relImage X = S.relImage (E ⊓ X) := by ext; simp; grind
  let b : Basis ((sub S).relImage (ball 0)) _ := ⟨S ⊓ C.comap .fst, rfl, by rw [← (isCompl_of_red i).inf_eq_bot]; ext; simp, by
    conv_rhs => rw [← lat_sup_of_codisjoint i.symm.codisjoint, relImage_sup_of_le_kernel _ ((lat_le_sub _).trans_eq (by simp))]
    simp [k, lat]⟩
  have q : P b.rel := P.inf s (P.comap c)
  obtain ⟨R, p, j, l⟩ := h.exists_iso (P.map (f := .fst) q) p (r.trans b.rk_eq.symm)
  exact ⟨⟨b.rel.relComp R, (b.iso.relComp j).source, (b.iso.relComp j).kernel, by rw [Hom.map_relComp, relImage_relComp, l]; exact b.up_lat⟩, P.relComp q p⟩

theorem exists_act (m : ModOver P M) (w : M ≲ ball 0 := by within) (w' : ball 0 ≲ M := by within) :
    ∃ a : K.Map ι ι, P a.graph ∧ Function.Bijective a ∧ a.act (ball 0) = M := by
  have s : span M = ⊤ := by simpa using w'.span_le
  obtain ⟨b, p⟩ := h.exists_basis (κ := ι) m P.top (by simp [freeRk_eq M, s])
  let a := Lin.Map.ofGraph b.rel b.source (b.iso.slack.trans core_eq_bot)
  have e : a.act (ball 0) = M := by simpa [a, act_eq_relImage] using b.image
  obtain ⟨_, l⟩ := ball_within_iff.1 w'
  exact ⟨a, by simpa [a], Gauss.bijective_of_act (l.trans e.ge), e⟩

protected theorem twist (t) (y : ModOver P Y) : ModOver P (twist t Y) := by
  have k {t} (p : 0 < t) : ModOver P (twist t Y) ∧ ModOver P (twist (-t) Y) := by
    obtain ⟨ϖ, p, -, e⟩ := h.exists_act (h.ball p)
    obtain ⟨T, c, l⟩ := exists_lies Y
    obtain ⟨g, S, -, c, -, d, o⟩ := exists_perm_fresh Set.countable_empty c ϖ.graph
    replace e : ((perm g).onMap ϖ).act (ValuedField.ball 0) = ValuedField.ball t := by simpa [move_act] using congr(move g $e)
    replace p := P.perm_mem g p
    rw [Hom.map_graph] at p o; rw [Set.empty_union] at o
    rw [← act_each_eq_twist e c o (by sites), ← preact_each_eq_twist e c o (by sites)]
    exact ⟨ModOver.act (Gauss.hasMap_each p) y, ModOver.modOver_preact₂ (Gauss.hasMap_each p) y⟩
  obtain l | rfl | l := lt_trichotomy t 0
  exacts [by simpa using (k (neg_pos.2 l)).2, by rwa [twist_zero], (k l).1]

theorem modOver_ball (t) : ModOver P (ValuedField.ball t : K.Mod ι) := by simpa using h.twist t (ModOver.ball_zero (ι := ι))

theorem exists_red_eq_lead (t) (y : ModOver P Y) : ∃ X, P X ∧ red X = lead t Y := (h.exists_lat_le (h.twist (-t) y)).imp fun _ h => ⟨h.1, h.2.2⟩

end IsValued
end RankTwoForms.Integers
