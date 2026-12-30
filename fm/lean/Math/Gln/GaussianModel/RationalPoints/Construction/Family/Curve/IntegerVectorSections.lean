import Gln.GaussianModel.RationalPoints.Construction.Family.Curve.Sections
import Gln.GaussianModel.RationalPoints.Construction.Family.Defs

noncomputable section
namespace GaussianFoundations.Points.Construction
open Filter Topology Lin.Sub Curve
open scoped ENNReal
variable {k : Type} [Field k] [Ground k] [Uncountable k] {ι κ β J J' : Type} [Finite ι] [Finite κ] [Finite β] [Finite J] [Finite J']
  {L L' : Lin}

def move (t : J → ℤ) (u : M k) (p : J → M k) (j : J) : M k := p j + t j • u

omit [Uncountable k] in
@[fun_prop] theorem morphism_move {X : Type} [Variety k X] (t : J → ℤ) {u : X → M k} {p : X → J → M k} (h : Morphism u) (h' : Morphism p) :
    Morphism fun q => move t (u q) (p q) := .pi fun j => ((Morphism.apply j).comp h').add (h.zsmul _)

omit [Ground k] [Uncountable k] [Finite J] in
theorem move_move (t : J → ℤ) (u v : M k) (p) : move t u (move t v p) = move t (u + v) p := by ext; simp only [move, smul_add]; abel

omit [Ground k] [Uncountable k] [Finite J] in
@[simp] theorem move_zero (t : J → ℤ) (p : J → M k) : move t 0 p = p := by ext; simp [move]

omit [Ground k] [Uncountable k] [Finite J] in
theorem move_surjective (t : J → ℤ) (u : M k) : (move t u).Surjective := fun p => ⟨move t (-u) p, by simp [move_move]⟩

omit [Uncountable k] in
theorem exists_grids : ∃ S : ℕ → Finset (M k), Monotone S ∧ Tendsto (fun n => (S n).card) atTop atTop :=
  ⟨fun n => (Finset.range n).map (Infinite.natEmbedding _), fun _ _ h => by simpa, by simpa using! tendsto_id⟩

omit [Ground k] [Uncountable k] in
theorem tendsto_degree_single : Tendsto (fun a : ℕ => (Finsupp.single (0 : M k) (a : ℤ)).degree) atTop atTop := by simpa using tendsto_natCast_atTop_atTop

variable [Module k L.M] [Linear k L] [Module k L'.M] [Linear k L'] [Ranked L] [Ranked L']

theorem Fam.fibre_cut {X Ω : Type} [Variety k X] (w : β → Ω → k) (S : Finset Ω) (F : Ω → (Fam X L).Sub ι) :
    ∀ᶠ p in general X, (cut w S F).fibre p = cut w S fun u => (F u).fibre p := by
  filter_upwards [fibre_finsetInf S fun u => (F u).scalarComap (evalAt ι w u), S.eventually_all.2 fun u _ => fibre_kcomap (F u) (evalAt ι w u)] with p a b
  exact a.trans (Finset.inf_congr rfl b)

variable [Complete L] [Complete L']

theorem Curve.Tame.map_sections {G G'} {F : M k → L.Sub ι} {w : β → M k → k} (t : Tame G F) (φ : Emb L L') [φ.KeepsScalars k]
    (t' : Tame G' fun u => φ (F u)) (s : InSystem w) : φ (sections w F) = sections w fun u => φ (F u) := by
  let e := ((infinite_of_general (G := G ∩ G') (t.general.and t'.general)).natEmbedding _).trans (.subtype _)
  have l n : ↑((Finset.range n).map e) ⊆ G ∩ G' := by rintro _ m; obtain ⟨j, -, rfl⟩ := Finset.mem_map.1 m; exact Subtype.prop _
  have m : Monotone fun n => (Finset.range n).map e := fun _ _ h => by simpa
  have c : Tendsto (fun n => ((Finset.range n).map e).card) atTop atTop := by simpa using! tendsto_id
  refine tendsto_nhds_unique ((φ.continuous.tendsto _).comp (t.tendsto_cut s (fun n _ m => (l n m).1) m c)) ?_
  simpa only [Function.comp_def, map_cut] using t'.tendsto_cut s (fun n _ m => (l n m).2) m c

namespace Fam
variable (t : J → ℤ) (w : β → M k → k) (Y Y' : (Fam (J → M k) L).Sub ι)

abbrev shift (u : M k) : Emb (Fam (J → M k) L) (Fam (J → M k) L) := pull (move t u) (move_surjective t u)

def height : ℝ≥0∞ := Curve.height fun u => shift t u Y

protected def deg : ℝ := -(height t Y).toReal

def Γ : (Fam (J → M k) L).Sub (β × ι) := Curve.sections w fun u => shift t u Y

section
omit [Complete L]

@[simp] theorem genericRank_shift : (generalFibreRank fun u => shift t u Y) = rk Y := genericRank_eq_of_eventually (by simp)

theorem goodAt_line (u : M k) : ∀ᶠ p in general _, GoodAt (fun u => Y.fibre (move t u p)) u :=
  ((Morphism.general (φ := move t u) (by fun_prop) (move_surjective t u)).eventually (isFamily Y).goodAt).mono fun p h =>
    h.comp (φ := (move t · p)) (by fun_prop)

theorem tame_line : ∀ᶠ p in general _, Tame {u | GoodAt (fun u => Y.fibre (move t u p)) u} fun u => Y.fibre (move t u p) :=
  (goodAt_line t Y 0).mono fun _ h => h.isFamily.tame

theorem _root_.Filter.Eventually.line {P : (J → M k) → Prop} (h : ∀ᶠ p in general _, P p) : ∀ᶠ p in general _, ∀ᶠ u in general (M k), P (move t u p) :=
  h.slide.mono fun p h => h (φ := (move t · p)) (by fun_prop) 0 (by simp)

theorem eventually_genericRank_fibre_line : ∀ᶠ p in general _, (generalFibreRank fun u => Y.fibre (move t u p)) = rk Y := ((fibre_rk Y).line t).mono fun _ => genericRank_eq_of_eventually

end

theorem tame : Curve.Tame .univ fun u => shift t u Y where
  general := by simp
  rk_eq := by simp
  le {β _ w N u} s i _ := by
    have e v : ∀ᶠ p in general _, ((shift t v Y).scalarComap (evalAt ι w v)).fibre p = (Y.fibre (move t v p)).scalarComap (evalAt ι w v) := by
      filter_upwards [fibre_kcomap (shift t v Y) (evalAt ι w v), fibre_pull Y (move_surjective t v) (by fun_prop)] with p a b; rw [a, b]
    obtain ⟨S, l, c, i⟩ := i.exists_subset_countable_infinite
    rw [le_iff]
    filter_upwards [tame_line t Y, e u, goodAt_line t Y u,
      (eventually_countable_ball c).2 fun v m => (goodAt_line t Y v).and ((e v).and (le_iff.1 (l m).2))] with p a b g h
    exact b ▸ a.le s (i.mono fun v m => ⟨(h v m).1, (h v m).2.1 ▸ (h v m).2.2⟩) g

variable {w}

theorem le_Γ_iff (h : InSystem w) {N} : N ≤ Γ t w Y ↔ ∀ u, N ≤ (shift t u Y).scalarComap (evalAt ι w u) :=
  ⟨fun l _ => l.trans ((tame t Y).sections_le h trivial), fun l => le_sections.2 (.of_forall l)⟩

theorem tendsto_cut (h : InSystem w) {S : ℕ → Finset (M k)} (m : Monotone S) (large : Tendsto (fun n => (S n).card) atTop atTop) :
    Tendsto (fun n => Curve.cut w (S n) fun u => shift t u Y) atTop (𝓝 (Γ t w Y)) := (tame t Y).tendsto_cut h (by simp) m large

omit [Complete L] in
variable (w) in
theorem fibre_cut_shift (S) : ∀ᶠ p in general _, (cut w S fun u => shift t u Y).fibre p = cut w S fun u => Y.fibre (move t u p) := by
  filter_upwards [fibre_cut w S fun u => shift t u Y, S.eventually_all.2 fun u _ => fibre_pull Y (move_surjective t u) (by fun_prop)] with p a b
  exact a.trans (Finset.inf_congr rfl fun u m => congrArg _ (b u m))

theorem fibre_Γ (h : InSystem w) : ∀ᶠ p in general _, (Γ t w Y).fibre p = Curve.sections w fun u => Y.fibre (move t u p) := by
  obtain ⟨S, m, large⟩ := exists_grids (k := k)
  filter_upwards [tendsto_fibre (tendsto_cut t Y h m large), tame_line t Y, eventually_countable_forall.2 fun n => fibre_cut_shift t w Y (S n),
    eventually_countable_forall.2 fun n => (S n).eventually_all.2 fun u _ => goodAt_line t Y u] with p a b e g
  exact tendsto_nhds_unique (a.congr e) (b.tendsto_cut h g m large)

theorem height_fibre : ∀ᶠ p in general _, (Curve.height fun u => Y.fibre (move t u p)) = height t Y := by
  filter_upwards [tame_line t Y, eventually_genericRank_fibre_line t Y, eventually_countable_forall.2 fun a : ℕ => fibre_Γ t Y (inSystem_sec (.single 0 a)),
    eventually_countable_forall.2 fun a : ℕ => fibre_rk (Γ t (secBasis (.single 0 a)) Y)] with p a g e r
  refine tendsto_nhds_unique (a.tendsto_defect tendsto_degree_single) (((tame t Y).tendsto_defect tendsto_degree_single).congr fun n => ?_)
  rw [defect, defect, ← e, r, g, genericRank_shift, Γ]

omit [Complete L] in
theorem pull_mem {X X' : Type} [Variety k X] [Variety k X'] {P : Class L} {Y : (Fam X L).Sub ι} (y : P.fam _ Y) {φ : X' → X} (s m) :
    P.fam _ (pull φ s m Y) := by
  rw [Class.fam_apply]; filter_upwards [fibre_pull Y s m, (m.general s).eventually y] with p e h using e ▸ h

theorem Γ_mem (h : InSystem w) {P : Class L} [P.HasScalars k] (c : P.Closed) (y : P.fam _ Y) : P.fam _ (Γ t w Y) :=
  let ⟨_, m, large⟩ := exists_grids (k := k)
  c.fam.of_tendsto (tendsto_cut t Y h m large) (.of_forall fun _ => Class.finsetInf _ fun _ _ => Class.kcomap _ (pull_mem y ..))

theorem Γ_inf : Γ t w (Y ⊓ Y') = Γ t w Y ⊓ Γ t w Y' := by simp [Γ, sections_inf]
@[simp] theorem Γ_top : Γ t w (⊤ : (Fam (J → M k) L).Sub ι) = ⊤ := by simp [Γ]
theorem Sections_scalarComap (f : Matrix ι κ k) : Γ t w (Y.scalarComap f) = (Γ t w Y).scalarComap (kroneckerOneLeft β f) := by simp [Γ, sections_kcomap]

omit [Finite J] in
theorem _root_.GaussianFoundations.Points.Construction.Curve.sections_const {a} (h : IsBasis w a) (N : L.Sub ι) : sections w (fun _ => N) = N.right β := by
  have := Fintype.ofFinite β
  have t := (IsFamily.const (X := M k) N).tame
  obtain ⟨S, c⟩ := Infinite.exists_subset_card_eq (M k) (a.toNat + 1)
  refine (eq_of_le_of_rk_le (le_sections.2 (.of_forall fun u x m => ?_)) ?_).symm
  · simpa [act_evalAt, Finset.sum_fn] using sum_mem (t := .univ) fun b _ => smul_mem N (w b u) (mem_right.1 m b)
  · grw [t.sections_le_cut (S := S) h.inSystem fun _ _ => .const N, rk_cut_of_gt h (fun _ _ => rfl) (by omega) (rk_nonneg N), rk_right]

theorem Γ_const {a} (h : IsBasis w a) (N : L.Sub ι) : Γ t w (const _ N) = const _ (N.right β) := by simp [Γ, sections_const h]

variable {t} in
theorem pull_shift {φ : (J' → M k) → J → M k} (s m) {t' : J' → ℤ} (e : ∀ u p, φ (move t' u p) = move t u (φ p)) (u) :
    pull φ s m (shift t u Y) = shift t' u (pull φ s m Y) := by simp only [pull_pull, e]

variable {t} in
theorem pull_Γ {φ : (J' → M k) → J → M k} (s m) {t' : J' → ℤ} (e : ∀ u p, φ (move t' u p) = move t u (φ p)) (h : InSystem w) :
    pull φ s m (Γ t w Y) = Γ t' w (pull φ s m Y) := by
  simpa only [pull_shift Y s m e] using! (tame t Y).map_sections (pull φ s m) (by simpa only [pull_shift Y s m e] using tame t' _) h

theorem shift_Γ (h : InSystem w) (v u) : shift v u (Γ t w Y) = Γ t w (shift v u Y) := pull_Γ Y _ _ (fun _ _ => funext fun _ => add_right_comm ..) h

omit [Complete L] in
theorem shift_comp (u v) : shift t u (shift t v Y) = shift t (u + v) Y := by simp only [pull_pull, move_move, add_comm]

def count (a : ℕ) : ℝ := rk (Γ t (secBasis (.single (0 : M k) a)) Y)

theorem rk_Γ {a : ℕ} (h : IsBasis w a) (pos : 0 < a) : rk (Γ t w Y) = count t Y a := by
  have b := isBasis_sec (.single (0 : M k) a)
  rw [Finsupp.degree_single] at b
  obtain ⟨c, m, n, e⟩ := b.system.exists_translate h.system (by omega)
  rw [← (shift t c).rk_eq, shift_Γ t Y h.inSystem, Γ, rk_sections_eq h.indep (b.add c).indep (by rw [e, composed, Submodule.map_span, ← Set.range_comp]; rfl) n]
  refine congrArg rk (eq_of_forall_le_iff fun N => (le_Γ_iff t _ (b.add c).inSystem).trans (.trans ?_ (le_Γ_iff t _ b.inSystem).symm))
  simp only [shift_comp]; exact Iff.symm (add_right_surjective c).forall

theorem defect_single (a : ℕ) : defect (fun u => shift t u Y) (.single 0 a) = a * rk Y - count t Y a := by simp [defect, count, Γ]

theorem antitone_count : Antitone fun a : ℕ => count t Y a - a * rk Y := antitone_nat_of_succ_le fun a => by
  have := (tame t Y).defect_le_of_sum (T := {0}) (D := .single 0 a) (E := .single 0 (a + 1 : ℕ)) (by simp) (by simp) (by simp)
  rw [defect_single, defect_single] at this; linarith

theorem count_le {a : ℕ} (pos : 0 < a) : count t Y a ≤ a * rk Y :=
  sub_nonneg.1 (defect_single t Y a ▸ (tame t Y).defect_nonneg (by simpa))

theorem tendsto_height : Tendsto (fun a : ℕ => .ofReal (a * rk Y - count t Y a)) atTop (𝓝 (height t Y)) := by
  simpa only [defect_single] using! (tame t Y).tendsto_defect tendsto_degree_single

end Fam
end GaussianFoundations.Points.Construction
