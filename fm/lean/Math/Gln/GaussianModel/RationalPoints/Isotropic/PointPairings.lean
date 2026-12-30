import Gln.GaussianModel.RationalPoints.Height.Main
import Gln.GaussianModel.RationalPoints.Elliptic.CommutingPairs.Defs
import Gln.GaussianModel.Foundations.Galois.Label.Basic

noncomputable section
namespace GaussianFoundations.Points.Point
open Lin.Sub Galois Filter
variable {k ι : Type} [Field k] [Ground k] [Finite ι] {L : Lin} [World L] [Module k L.M] [Scalars k L] {P Q P' Q' : Point k L} {u u' : Label L Prop}

instance : u.Inv.HasScalars k := ⟨fun a => Label.inv_of_indep fun _ => (Apart _).scalar a⟩

omit [Module k L.M] in
theorem ht_split {X : L.Sub ι} (n : u.In Neutral) (i : u.Inv X) (b : Bdl X) (V) : ht X = ht (X ⊓ (u V).pow ι) + ht (X ⊓ (u Vᶜ).pow ι) := by
  have x V := Bdl.inf b (Bdl.pow (n V).1)
  rw [← ht_prod (x _) (x _), ← ht_map_of_injOn (f := .fst + .snd) (Bdl.prod (x V) (x Vᶜ)) (Neutral.prod (Neutral.pow (n V)) (Neutral.pow (n Vᶜ))),
    ← Lin.Sub.sup_eq_map, ← (Label.inv_iff.1 i V .of_discrete).antisymm (by simp)]
  · exact fun _ h => ⟨h.1.2, h.2.2⟩
  · refine le_bot_iff.1 fun v ⟨m, z⟩ => ?_
    have := u.add_unique .of_discrete m.1 m.2 (ZeroMemClass.zero_mem _) (ZeroMemClass.zero_mem _) (by simpa using z)
    simp_all [funext_iff]

def sumFormula (k : Type) [Field k] [Ground k] (a : GaussianInt) := formula fun p : Fin 2 → M k => line (M.row ![1, a] p)

theorem add_smul_eq (i : Indep (P line) (Q line)) (a : GaussianInt) : (P + a • Q) line = pi ![P, Q] fun p => line (M.row ![1, a] p) := by
  rw [← comb_apply _ _ .line, (joint_of_indep i).comb_pair, one_smul]

theorem add_smul_line (i : Indep (P line) (Q line)) (a : GaussianInt) : (P + a • Q) line = (sumFormula k a).eval ⊤ ![P line, Q line] := by
  rw [add_smul_eq i, (joint_of_indep i).pi_eq_eval]; congr 1; exact funext (Fin.forall_fin_two.2 ⟨rfl, rfl⟩)

theorem add_smul_congr (i : Indep (P line) (Q line)) (i' : Indep (P' line) (Q' line)) (p : u.Inv (P line)) (q : u.Inv (Q line))
    (p' : u.Inv (P' line)) (q' : u.Inv (Q' line)) {V} (e : P line ⊓ (u V).pow _ = P' line ⊓ (u V).pow _) (e' : Q line ⊓ (u V).pow _ = Q' line ⊓ (u V).pow _)
    (a : GaussianInt) : (P + a • Q) line ⊓ (u V).pow _ = (P' + a • Q') line ⊓ (u V).pow _ := by
  suffices ∀ {P Q : Point k L}, Indep (P line) (Q line) → u.Inv (P line) → u.Inv (Q line) →
      (P + a • Q) line ⊓ (u V).pow _ = (sumFormula k a).eval (u V) ![P line ⊓ (u V).pow _, Q line ⊓ (u V).pow _] by rw [this i p q, this i' p' q', e, e']
  intro P Q i p q
  have l := congrFun (joint_of_indep i).lines
  obtain ⟨R, b, h⟩ := LPoint.exists_restrict (P := pi ![P, Q]) (u.isCompl (V := V) .of_discrete) (Label.inv_iff.1 (by simp) _ .of_discrete) fun j =>
    Label.inv_iff.1 (by rw [l]; revert j; exact Fin.forall_fin_two.2 ⟨p, q⟩) _ .of_discrete
  rw [add_smul_eq i, ← h, R.eq_eval, b, LPoint.base_eq_top, top_inf_eq]; congr 1
  exact funext fun j => (h _).trans (congr($(l j) ⊓ _).trans (by revert j; exact Fin.forall_fin_two.2 ⟨rfl, rfl⟩))

structure Taut (P : Point k L) : Prop where
  isBundleTautologicalLine : Bdl (P line)
  eq : P.naive = P.canonical

theorem taut_zero : (0 : Point k L).Taut := ⟨zero_mem, by simp⟩
theorem Taut.copy (p : P.Taut) (g) : (P.copy g).Taut := ⟨bundle_copy_line p.1 g, by rw [naive_copy p.1, canonical_copy p.1, p.2]⟩

theorem Taut.naive_add (p : P.Taut) (q : Q.Taut) (i : Indep (P line) (Q line)) (a : GaussianInt) :
    (P + a • Q).naive = P.naive + ‖(a : ℂ)‖ ^ 2 * Q.naive + 2 * (a * P.pairing Q).re := by
  have t {P : Point k L} (p : P.Taut) : Tight (hyperfilter ℕ : Filter ℕ) fun _ => P := ⟨fun _ => p.1, ⟨_, .of_forall fun _ => le_rfl⟩, by simp [slack, p.2]⟩
  have := (Tight.comb (P := fun _ => ![P, Q]) (Fin.forall_fin_two.2 ⟨t p, t q⟩) (fun _ => on_distinct_sites_pair.2 i) ![1, a]).slack
  rw [tendsto_const_nhds_iff, (joint_of_indep i).comb_pair, one_smul, slack, sub_eq_zero] at this
  rw [this, canonical_add_smul p.1 q.1 i, p.2, q.2]

theorem pairing_of_le (p : Bdl (P line)) (q : Bdl (Q line)) (i : Indep (P line) (Q line)) {b : ℂ}
    (h : ∀ a : GaussianInt, ‖(a : ℂ)‖ = 1 → (P + a • Q).naive ≤ P.canonical + Q.canonical + 2 * (a * b).re) : P.pairing Q = b := by
  have this (a : GaussianInt) (n : ‖(a : ℂ)‖ = 1) : (a * P.pairing Q).re ≤ (a * b).re := by
    simpa [canonical_add_smul p q i, n] using (canonical_le_naive (add_smul_line i a ▸ Formula.mem _ Bdl.top (Fin.forall_fin_two.2 ⟨p, q⟩))).trans (h a n)
  exact Complex.ext (le_antisymm (by simpa using this 1) (by simpa using this (-1)))
    (le_antisymm (by simpa [GaussianInt.toComplex_def] using this ⟨0, -1⟩) (by simpa [GaussianInt.toComplex_def] using this ⟨0, 1⟩))

def window (P : Point k L) (u : Label L Prop) : Point k L := ofLine k (P line ⊓ (u {p | p}).pow _ ⊔ (0 : Point k L) line ⊓ (u {p | p}ᶜ).pow _)

section
variable (i : u.Inv (P line)) (E : M k → Submodule k (ι → k))
include i

theorem window_apply : P.window u E = P E ⊓ (u {p | p}).pow _ ⊔ (0 : Point k L) E ⊓ (u {p | p}ᶜ).pow _ := by
  obtain ⟨R, h⟩ := exists_window (P := P) (Q := 0) (u.isCompl (V := {p | p}) .of_discrete) (Label.inv_iff.1 i _ .of_discrete) (Label.inv_iff.1 zero_mem _ .of_discrete)
  rw [window, ← h, ← h, ofLine_line]

theorem window_mem {K : Class L} [K.HasScalars k] (p : K (P line)) (m : u.In K) : K (P.window u line) :=
  window_apply i line ▸ K.sup (K.inf p (K.pow (m _))) (K.inf zero_mem (K.pow (m _)))

theorem window_inside : P.window u E ⊓ (u {p | p}).pow _ = P E ⊓ (u {p | p}).pow _ := by
  rw [window_apply i, sup_inf_assoc_of_le _ inf_le_right, inf_assoc, (u.isCompl_pow (ι := ι) (V := {p | p}) .of_discrete).symm.inf_eq_bot]; simp

theorem window_outside : P.window u E ⊓ (u {p | p}ᶜ).pow _ = (0 : Point k L) E ⊓ (u {p | p}ᶜ).pow _ := by
  rw [window_apply i, sup_comm, sup_inf_assoc_of_le _ inf_le_right, inf_assoc, (u.isCompl_pow (ι := ι) (V := {p | p}) .of_discrete).inf_eq_bot]; simp

theorem ht_window (b : Bdl (P line)) (n : u.In Neutral) : ht (P.window u E) = ht (P E ⊓ (u {p | p}).pow _) := by
  rw [ht_split n (mem (window_mem i i u.in_inv) E) (mem (window_mem i b (n.mono neutral_class_le_bdl)) E) {p | p}, window_inside i, window_outside i,
    (Neutral.inf zero_mem (Neutral.pow (n _))).2, add_zero]

theorem Taut.window (p : P.Taut) (n : u.In Neutral) : (P.window u).Taut := by
  have i' := u.inv_le_map (f := Not) (k := .of_discrete) i
  have b := window_mem i p.1 (n.mono neutral_class_le_bdl); have b' := window_mem i' p.1 (n.map.mono neutral_class_le_bdl)
  have e (E : M k → Submodule k (Fin 4 → k)) : ht (P E) = ht (P.window u E) + ht (P.window (u.map Not .of_discrete) E) := by
    rw [ht_window i E p.1 n, ht_window i' E p.1 n.map, Label.map_apply _ .of_discrete]; exact ht_split n (mem i E) (mem p.1 E) _
  have := tendsto_nhds_unique (tendsto_tate p.1) (((tendsto_tate b).add (tendsto_tate b')).congr fun r => by simp only [tateHeightQuotient, e, add_div])
  have x := canonical_le_naive b; have y := canonical_le_naive b'; have z := p.2
  exact ⟨b, by simp only [naive] at *; linarith [e line]⟩

end

theorem pairing_window {S : Set Site} (p : P.Taut) (q : Q.Taut) (oP : On S (P line)) (oQ : On Sᶜ (Q line)) (o : u.In (On S)) (o' : u'.In (On Sᶜ))
    (i : u.Inv (P line)) (i' : u'.Inv (Q line)) (n : u.In Neutral) (n' : u'.In Neutral) {b : ℂ}
    (h : ∀ a : GaussianInt, ‖(a : ℂ)‖ = 1 → ht ((P + a • Q) line ⊓ (u {p | p}).pow _ ⊓ (u' {p | p}).pow _) ≤
      ht (P line ⊓ (u {p | p}).pow _ ⊓ (u' {p | p}).pow _) + ht (Q line ⊓ (u {p | p}).pow _ ⊓ (u' {p | p}).pow _) + 4 * (a * b).re) :
    (P.window u).pairing (Q.window u') = b := by
  have p' := p.window i n; have q' := q.window i' n'
  have oP' := window_mem i oP o; have oQ' := window_mem i' oQ o'
  have l {X : L.Sub (Fin 4)} (x : On Sᶜ X) : u.Inv X := Label.inv_of_indep fun V => (On.indep_compl (o V) x).symm
  have r {X : L.Sub (Fin 4)} (x : On S X) : u'.Inv X := Label.inv_of_indep fun V => On.indep_compl x (o' V)
  refine pairing_of_le p'.1 q'.1 (On.indep_compl oP' oQ') fun a e => ?_
  have m {K : Class L} [K.HasScalars k] (x : K (P.window u line)) (y : K (Q.window u' line)) : K ((P.window u + a • Q.window u') line) :=
    add_smul_line (On.indep_compl oP' oQ') a ▸ Formula.mem _ K.top (Fin.forall_fin_two.2 ⟨x, y⟩)
  have left {R : Point k L} (x : On S (R line)) y {V} e := add_smul_congr (On.indep_compl oP' oQ') (On.indep_compl x oQ') (window_mem i i u.in_inv)
    (l oQ') y (l oQ') (V := V) e rfl a
  have right {R : Point k L} (x : On Sᶜ (R line)) y {V} e := add_smul_congr (On.indep_compl oP oQ') (On.indep_compl oP x) (r oP)
    (window_mem i' i' u'.in_inv) (r oP) y (V := V) rfl e a
  have cut {X : L.Sub (Fin 4)} {V} (b : Bdl X) (n : Neutral V) (i : Indep X V) : ht (X ⊓ V.pow _) = rk V * ht X := by simp [ht_inf_pow b n.1 i, n.2]
  have cutP V := cut (Bdl.inf p.1 (Bdl.pow (n {p | p}).1)) (n' V) (On.indep_compl ((On _).inf oP ((On _).pow (o _))) (o' V))
  have co (u : Label L Prop) V : rk (u Vᶜ) = 1 - rk (u V) := by simp [u.rk_eq .of_discrete, MeasureTheory.measureReal_compl (.of_discrete (s := V))]
  have turn := taut_zero.naive_add q' (On.indep_compl zero_mem oQ') a
  rw [Point.zero_add, e, naive_zero, ← inner_cls zero_mem q'.1, cls_zero, inner_zero_left, naive, naive, div_eq_iff two_ne_zero] at turn
  specialize h a e
  rw [cutP, inf_right_comm (Q line), cut (Bdl.inf q.1 (Bdl.pow (n' _).1)) (n _) (On.indep_compl (o _) ((On _).inf oQ ((On _).pow (o' _)))).symm, inf_right_comm] at h
  rw [← p'.2, ← q'.2, naive, ht_split n (m (window_mem i i u.in_inv) (l oQ')) (m p'.1 q'.1) {p | p},
    ht_split n' (u'.Inv.inf (m (r oP') (window_mem i' i' u'.in_inv)) (r ((On _).pow (o {p | p})))) (Bdl.inf (m p'.1 q'.1) (Bdl.pow (n _).1)) {p | p},
    left oP i (window_inside i _), left zero_mem zero_mem (window_outside i _), inf_right_comm, right oQ i' (window_inside i' _),
    inf_right_comm ((P + a • Q.window u') line), right zero_mem zero_mem (window_outside i' _), show a • (0 : Point k L) = 0 by
      rw [← Point.zero_smul P, smul_smul, mul_zero], Point.add_zero, Point.zero_add, inf_right_comm (P line), cutP,
    cut (smul_mem a q'.1) (n _) (On.indep_compl (o _) (smul_mem a oQ')).symm, turn, co, co, naive, naive, ht_window i _ p.1 n, ht_window i' _ q.1 n']
  rw [mul_zero, Complex.zero_re]; linarith

end GaussianFoundations.Points.Point
