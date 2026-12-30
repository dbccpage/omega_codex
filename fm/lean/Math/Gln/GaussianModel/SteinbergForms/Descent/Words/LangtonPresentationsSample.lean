import Gln.GaussianModel.SteinbergForms.Descent.Words.Faces

noncomputable section

namespace SteinbergForms.ModuleWords
open GaussianFoundations GaussianFoundations.Galois Maass Finset Descent
variable {Ω L L' : Lin} [Tensor Ω] [Complete Ω] [Tensor L] [Tensor L'] {J : Type} [Fintype J] [Preorder J]
set_option linter.unusedSectionVars false

def block (D : Diagram Ω J) (i j : J) (X : Ω.Sub Unit) (Z : Obj Ω) : ℝ := exc (X ⊓ D.top i) (Z * D.obj j).rel / D.unit

@[simp] theorem rank_map (ψ : Emb L Ω) (D : Diagram L J) (j) : (D.map ψ.toHom).rank j = D.rank j := by simp [Diagram.rank]

theorem formula_map (φ : Formula L' J) (e : GaussianFoundations.Hom L' L) (ψ : Emb L Ω) (D : Diagram L J) {χ : GaussianFoundations.Hom L' Ω} {E : Diagram Ω J}
    (a : ∀ j, ψ (e (φ.src j)) = χ (φ.src j)) (b : ∀ j, ψ (D.top j) = E.top j ∧ ψ (D.bot j) = E.bot j) (c : D.unit = E.unit) : φ.rank e D = φ.rank χ E := by
  rw [Formula.rank, ← ψ.excess_hom_eq]; simp only [Formula.rank, Hom.map_finsetSup, Hom.map_inf, Lax.map_pow, Lax.map_pi, a, b, c]

structure Placed (ψ : Emb L Ω) (k : SubField Ω) (g : Equiv.Perm Site) : Prop where
  rich : k.Rich
  onto {n : Type} [Finite n] {X : Ω.Sub n} : k X ↔ ∃ Y, ψ Y = X
  on_iff {n : Type} [Finite n] {X : L.Sub n} {U : Set Site} : On (g '' U) (ψ X) ↔ On U X

theorem range_iff {j : SitedFieldEmbedding L Ω} [Complete L] {n : Type} [Finite n] {X : Ω.Sub n} : j.range X ↔ ∃ Y, j Y = X := exists_congr fun _ => and_iff_right trivial

theorem placed [Complete L] [IsRich L] (j : SitedFieldEmbedding L Ω) (g) : Placed ((perm g : Emb Ω Ω).comp j.toEmb) j.range g :=
  ⟨j.rich_range, ⟨fun h => (range_iff.1 (j.range.perm_mem g⁻¹ h)).imp fun _ e => by simp [e], fun ⟨Y, e⟩ => e ▸ j.range.perm_mem g ⟨Y, trivial, rfl⟩⟩, by simp⟩

namespace Placed
variable {ψ : Emb L Ω} {k : SubField Ω} {g : Equiv.Perm Site} (h : Placed ψ k g) {U : J → Set Site} (mono : Monotone U) (count : ∀ j, (U j).Countable)
include h

theorem off {n : Type} [Finite n] {X : L.Sub n} {U} (o : On (g '' U)ᶜ (ψ X)) : On Uᶜ X := h.on_iff.1 (by rwa [Set.image_compl_eq g.bijective])

include mono count

theorem exists_block {i j : J} {X} {Z : Obj Ω} (l : i ≤ j) (le : X ≤ Z.top) (x : k X) (z : Z.In k.toClass) (a : On (g '' U i)ᶜ X) (b : Z.In (On (g '' U j)ᶜ)) :
    ∃ φ : Formula L J, φ.Off U ∧ (∀ w : J → ℝ, 0 ≤ w → φ.size w ≤ w i * exc X Z.rel + w j * Z.dim) ∧
      ∀ D : Diagram Ω J, D.LiesOn (g '' U ·) → φ.rank ψ.toHom D = block D i j X Z := by
  classical
  let R (v) := if v = j then Z.rel else ⊥
  let P (v) : Pair Ω := (if v = j then Z.top else ⊥, R v ⊔ if v = i then X else ⊥)
  have ite {K : Class Ω} {v w : J} {X : Ω.Sub Unit} (h : v = w → K X) : K (if v = w then X else ⊥) := by split; exacts [h ‹_›, K.bot]
  obtain ⟨φ, o, s, e⟩ := IsPres.exists_formula' (V := U) h.rich ψ h.onto.1 (fun _ _ l => Set.image_mono (f := g) (mono l)) (count · |>.image g) h.off (P := P) (R := R)
    ⟨fun _ => ⟨ite fun _ => z.top, Class.sup _ (ite fun _ => z.rel) (ite fun _ => x)⟩, fun _ => ⟨ite (· ▸ b.top), Class.sup _ (ite (· ▸ b.rel)) (ite (· ▸ a))⟩,
      by simpa [P, apply_ite rk, rk_bot] using rk_mono (le_sup (f := (P · |>.1)) (mem_univ j)), fun v => sup_le
        (by dsimp only [R]; split; exacts [le_sup_of_le (b := j) (by simp [*]) (by simp [P, Z.le]), bot_le])
        (by split; exacts [le_sup_of_le (b := j) (by simp [*]) (by simp [P, le]), bot_le])⟩
    fun v => ⟨ite fun _ => z.rel, ite (· ▸ b.rel), le_inf (by dsimp only [R, P]; split <;> simp [Z.le]) le_sup_left⟩
  have t (v) : rk (φ.tgt v) = if v = j then Z.dim else 0 := (s v).2.trans (by dsimp only [P, R]; split <;> simp [Obj.dim])
  refine ⟨φ, o, fun w p => ?_, fun D d => ?_⟩
  · have this (v) : rk (φ.src v) ≤ if v = i then exc X Z.rel else 0 := by
      grw [(s v).1, excess_sup_le₂, excess_eq_zero₂.2 (le_sup (mem_univ v)), zero_add, ← le_sup (mem_univ j)]; split <;> simp [R, exc]
    refine (sum_le_sum fun v _ => mul_le_mul_of_nonneg_left (add_le_add (this v) (t v).le) (p v)).trans (by simp [mul_add, sum_add_distrib])
  replace e := e D d
  rw [show eval P (D.obj · |>.pair) = ((Z * D.obj j).top, (Z * D.obj j).rel ⊔ X ⊓ D.top i) from eq_of_forall_ge_iff fun Y => by
    have this (v) : (P v).2 ⊓ D.top v = R v ⊓ D.top v ⊔ (if v = i then X else ⊥) ⊓ D.top v :=
      (On.indep_compl (d v).1 (ite (· ▸ b.rel))).symm.sup_inf (On.indep_compl (d v).1 (ite (· ▸ a))).symm
    have k (w : J) (A Y : Ω.Sub Unit) (f : J → _) : (∀ v, (if v = w then A else ⊥) ⊓ f v ≤ Y) ↔ A ⊓ f w ≤ Y :=
      ⟨fun h => by simpa using h w, fun h v => by split <;> simp [*]⟩
    simp only [eval, Finset.sup_le_iff, mem_univ, true_imp_iff, Pair.mul, Obj.pair, Diagram.obj, this, Prod.le_def, _root_.sup_le_iff, forall_and]
    simp only [P, R, k, Obj.mul_top, Obj.mul_rel, _root_.sup_le_iff, and_right_comm]] at e
  have k := (Obj.dim_mul (A := (g '' U j)ᶜ) b (by rw [compl_compl]; exact ⟨(d j).1, (d j).2⟩ : (D.obj j).In _)).symm.trans
    (exc_eq_exc_sup_add (inf_le_inf le (D.top_mono l)) _)
  rw [Pair.dim, Obj.mul_top, show (D.obj j).top = D.top j from rfl, eq_sub_of_add_eq k.symm] at e; simpa [Formula.coker, t, sub_div, mul_div_assoc, block, Diagram.rank, Obj.dim, Diagram.obj] using e

end Placed

variable {h s d : ℕ} {K α : Type} [Fintype K] [DecidableEq K]

structure Sample (h s d : ℕ) (Y : α → Diagram Ω (Finset K)) (rest : Set Site) (zone : K → Set Site) (k 𝔽 𝕟 : SubField Ω) (μ B ε η size : ℝ) where
  pick : Fin h × Fin s ↪ K
  x : K → Ω.Sub Unit
  own : K → Set Site
  sites : Finset (Fin h × Fin s) → Set Site
  (wild flat : α → Diagram Ω (Finset (Fin h × Fin s ⊕ Fin h)))
  p : Finset (Fin h) → Finset K → ℝ
  pos : 0 < μ
  mono : Monotone sites
  countable : (sites univ ∪ ⋃ j, own j).Countable
  disjoint : Pairwise fun i j => Disjoint (own i) (own j)
  x_spec (j : K) : k (x j) ∧ On (own j) (x j) ∧ rk (x j) = μ ∧ zone j ⊆ own j ∧ Disjoint rest (own j)
  rest_subset : rest ⊆ sites ∅ ∧ ∀ j ∉ Set.range pick, own j ⊆ sites ∅
  off {j : Fin h × Fin s} {S : Finset (Fin h × Fin s)} : j ∉ S → Disjoint (sites S) (own (pick j))
  zone_subset {j : Fin h × Fin s} {S : Finset (Fin h × Fin s)} : j ∈ S → zone (pick j) ⊆ sites S
  regular (a : α) : (Y a).Regular x pos d ε
  wild_spec (a : α) : (wild a).LiesOn (sites ·.toLeft) ∧ ∀ S, ((wild a).obj S).In 𝔽.toClass
  flat_spec (a : α) : (flat a).LiesOn (sites ·.toLeft) ∧ ∀ S, ((flat a).obj S).In 𝕟.toClass
  p_spec (T : Finset (Fin h)) : (∀ R, 0 ≤ p T R) ∧ ∑ R, p T R ≤ size ∧ ∀ R, p T R ≠ 0 → #R ≤ d ∧ ∀ j, pick j ∉ R
  sum_p : ∑ T, (-1) ^ (h - #T) * p T ∅ = 1
  rank_eq (a : α) : (flat a).rank = (wild a).rank
  rank_wild (a : α) (S : Finset (Fin h × Fin s)) (T : Finset (Fin h)) :
    |(wild a).rank (S.disjSum T) - ∑ R, p T R * ((Y a).restrict x pos R).rank (S.map pick)| ≤ 2 * ε * μ ^ #S
  coker (a : α) (T : Finset (Fin h)) {Λ : Type} [Fintype Λ] {P : Λ → Pair Ω} {c : Λ → Finset (Fin h × Fin s)} {Z : Λ → Ω.Sub Unit} : IsPres P c sites 𝔽.toClass →
    (∀ w, 𝔽 (Z w) ∧ On (sites (c w))ᶜ (Z w) ∧ Z w ≤ (P w).1 ⊓ (P w).2) → (eval P fun w => ((wild a).obj ((c w).disjSum T)).pair).dim / (wild a).unit ≤
      ∑ R, p T R * ((eval P fun w => (((Y a).restrict x pos R).obj ((c w).map pick)).pair).dim / ((Y a).unit * μ ^ #R)) +
        2 * ε * ∑ w, μ ^ #(c w) * (exc (P w).2 (univ.sup Z) + exc (P w).1 (Z w))
  block_le (a : α) (T : Finset (Fin h)) {i j : Finset (Fin h × Fin s)} {X : Ω.Sub Unit} {Z : Obj Ω} : i ⊆ j → X ≤ Z.top → k X → Z.In k.toClass → On (sites i)ᶜ X →
    Z.In (On (sites j)ᶜ) → block (flat a) (i.disjSum T) (j.disjSum T) X Z ≤ block (wild a) (i.disjSum T) (j.disjSum T) X Z ∧
      block (wild a) (i.disjSum T) (j.disjSum T) X Z ≤ B * ∑ R with ∀ j, pick j ∉ R, block (Y a) (i.map pick ∪ R) (j.map pick ∪ R) X Z / μ ^ #R +
        ε * (μ ^ #i * exc X Z.rel + μ ^ #j * Z.dim)
  defect (a : α) (i : Fin h → Fin s) (S : Finset (Fin h × Fin s)) : (∀ b, (b, i b) ∉ S) →
    ((flat a).toTwoTermComplex.koszul (Sum.elim (x <| pick ·) ⊤) (.ofFn (fun b => .inl (b, i b)) ++ .ofFn .inr)).size (S.disjSum ∅) ≤ η * (flat a).unit * μ ^ (#S + h)

end SteinbergForms.ModuleWords
