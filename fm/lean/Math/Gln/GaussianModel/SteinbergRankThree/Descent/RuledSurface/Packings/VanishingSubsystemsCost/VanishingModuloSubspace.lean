import Gln.GaussianModel.SteinbergRankThree.Descent.RuledSurface.Packings.Nagata.Defs
import Gln.GaussianModel.SteinbergRankThree.Surface.FunctionField.ConstantApproximation

noncomputable section
namespace SteinbergRankThree.Surface.Var.Fresh
open GaussianFoundations GaussianFoundations.Galois Lin.Sub Maass Hulls Filter Topology Hodge Hodge.Variety
variable {Ω : Lin} [Tensor Ω] [Complete Ω] [IsRich Ω] {G : HaarGroup} {P : Type} [MulAction G P] {S : Surface Ω G P} {v : S.Var} {z : P}
  {o : v.Fresh z} {T : Frame Ω G P} {E E' α : Profile G} {X Y Y' Z Z' D : Sys Ω} {N A B B' C C' : Ω.Sub Unit}
  {δ δ' e e' ε θ η Λ : ℝ}

section
variable (o) {ι : Type} [Finite ι] {M : Ω.Sub ι}

theorem value_const (c : o.old.const M) : o.value M = M := (o.var.exists_emb o.generic).choose_spec.1 c
theorem value_K (m : T ∈ o.old.frames) (ψ) : o.value (T.K v.pt ψ) = T.K z ψ := (o.var.exists_emb o.generic).choose_spec.2 T m ψ

theorem field_value (a : o.var.field M) : o.centre.field (o.value M) :=
  Map.field (v := o.var) (v' := o.centre) (τ := 1) ⟨o.value, le_rfl, fun c => (o.value_const c).symm ▸ c,
    fun m => ⟨_, m, (one_mul _).symm, fun ψ => by rw [Scaling.one_app]; exact o.value_K m ψ⟩⟩ a

theorem excess_value_eq (c : o.old.const C) (a : o.var.field A) : exc C (o.value A) = exc C A := by
  have := o.value.map_sup (o.var.const_le c) a
  rw [o.value_const c] at this
  rw [exc, ← this, o.value.rk_eq (Class.sup _ (o.var.const_le c) a), o.value.rk_eq a, exc]

theorem exists_minimiser (n : o.old.const N) (a : o.var.field A) (l : 0 ≤ Λ) : ∃ M, o.old.const M ∧ IsMinimiser v.const Λ N A M :=
  have h := isMinimiser n l A
  ⟨_, h.mem, isMinimiser_of_le (o.le.const n) l (o.le.const h.mem) h.le <|
    (le_rawHull fun _ => h.cost_minimiser_excess_add_le).trans (o.var.rawHull_eq o.le v.generic n a l).ge⟩

theorem vanishes_mod_of_const_of_le (c : o.old.const B) (l : C ≤ B) : o.VanishesOnCellModulo E C B := by
  have b := o.centre.const_le c
  refine ⟨o.var.const_le c, ?_⟩
  rw [o.value_const c]
  exact (o.centre.vanishes_of_le c b le_rfl).mono le_rfl l le_rfl b

theorem vanishesOnCellModulo_zero : o.VanishesOnCellModulo 0 C ⊥ := ⟨Class.bot _, o.centre.vanishes_zero (o.field_value (Class.bot _))⟩

end

namespace VanishesOnCellModulo
variable (h : o.VanishesOnCellModulo E C B)
include h

theorem mono (e : E' ≤ E) (c : C' ≤ C) : o.VanishesOnCellModulo E' C' B := ⟨h.1, h.2.mono e c le_rfl h.2.1⟩

theorem enlarge (l : B ≤ B') (b : o.var.field B') : o.VanishesOnCellModulo E C B' := ⟨b, h.2.mono le_rfl le_rfl (o.value.mono h.1 b l) (o.field_value b)⟩

theorem sup (k : o.VanishesOnCellModulo E C' B') : o.VanishesOnCellModulo E (C ⊔ C') (B ⊔ B') :=
  have b := Class.sup _ h.1 k.1
  ⟨b, (h.enlarge le_sup_left b).2.sup (k.enlarge le_sup_right b).2⟩

theorem inf (k : o.VanishesOnCellModulo E C B') : o.VanishesOnCellModulo E C (B ⊓ B') := ⟨Class.inf _ h.1 k.1, by simpa only [o.value.map_inf h.1 k.1, inf_idem] using h.2.inf k.2⟩

protected theorem perm (g) : o.VanishesOnCellModulo E (perm g C) (perm g B) := ⟨o.var.field.perm_mem g h.1, by rw [o.value.map_perm g h.1]; exact h.2.perm g⟩

theorem mul {R : Set Site} (k : o.VanishesOnCellModulo E' C' B') (b : On R B) (c : On Rᶜ C') : o.VanishesOnCellModulo (E + E') (C ⊓ C') (B ⊔ B') :=
  ⟨Class.sup _ h.1 k.1, by rw [o.value.map_sup h.1 k.1]; exact h.2.mul k.2 (On.indep_compl (o.value.on h.1 b) c)⟩

end VanishesOnCellModulo

variable (o) in
def Low (E : Profile G) (e : ℝ) (Z : Sys Ω) : Prop := ∃ C A B, sys C A = Z ∧ exc B A ≤ e ∧ o.VanishesOnCellModulo E C B

theorem low_sys : o.Low E e (sys C A) ↔ ∃ B, exc B A ≤ e ∧ o.VanishesOnCellModulo E C B := by
  refine ⟨fun ⟨_, _, B, s, l, h⟩ => ?_, fun ⟨B, h⟩ => ⟨C, A, B, rfl, h⟩⟩
  obtain ⟨g, rfl, rfl⟩ := sys_eq_iff.1 s
  exact ⟨_, by simpa, h.perm g⟩

theorem Low.mono (h : o.Low E e Z) (a : E' ≤ E) (b : e ≤ e') : o.Low E' e' Z :=
  let ⟨C, A, B, s, l, h⟩ := h; ⟨C, A, B, s, l.trans b, h.mono a le_rfl⟩

theorem low_zero (p : 0 ≤ e) : o.Low 0 e Z := ⟨_, _, ⊥, Z.sys_source, (excess_eq_zero₂.2 bot_le).trans_le p, o.vanishesOnCellModulo_zero⟩

theorem van_sys : o.Van E δ Z (sys N A) ↔ ∃ C B, sys C A = Z ∧ v.const C ∧ C ≤ N ∧ B ≤ N ∧ exc B A ≤ δ * exc N A ∧ o.VanishesOnCellModulo E C B := by
  refine ⟨fun ⟨C, _, _, B, s, x, c, l, b, e, h⟩ => ?_, fun ⟨C, B, s, h⟩ => ⟨C, N, A, B, s, rfl, by rwa [Sys.rank_sys]⟩⟩
  obtain ⟨g, rfl, rfl⟩ := sys_eq_iff.1 x
  exact ⟨_, _, by simpa, v.const.perm_mem g c, (perm g).mono l, (perm g).mono b, by simpa using e, h.perm g⟩

theorem Van.isSub (h : o.Van E δ Z X) : Z.IsSub v.const X := let ⟨C, N, A, _, s, x, c, l, _⟩ := h; ⟨C, N, A, c, l, s, x⟩
theorem Van.low (h : o.Van E δ Z X) : o.Low E (δ * X.rank) Z := let ⟨C, _, A, B, s, _, _, _, _, h⟩ := h; ⟨C, A, B, s, h⟩

theorem Low.van (h : o.Low E e Z) (s : Z.IsSub v.const X) (x : o.old.const X.source) (l : e ≤ δ * X.rank) : o.Van E δ Z X := by
  obtain ⟨C, N, A, c, i, rfl, rfl⟩ := s
  obtain ⟨B, b, h⟩ := low_sys.1 h
  exact ⟨C, N, A, B ⊓ N, rfl, rfl, c, i, inf_le_right, by grw [inf_le_left, b, l], h.inf (o.vanishes_mod_of_const_of_le (by simpa using x) i)⟩

theorem Low.mul {F : Profile G} (h : o.Low E e Z) (k : o.Low F e' Z) (w : o.Van E' δ Z' X) (x : o.old.const X.source) (l : E ≤ F + E') :
    o.Low E ((e' + e * δ) * X.rank) (Z * Z') := by
  obtain ⟨C, A, rfl⟩ := Z.exists_rep
  obtain ⟨B, b, h⟩ := low_sys.1 h
  obtain ⟨K, c, k⟩ := low_sys.1 k
  obtain ⟨R, r, oC, oA, oB, oK⟩ := Site.exists_large ((eventually_on C).and <| (eventually_on A).and <| (eventually_on B).and (eventually_on K))
  obtain ⟨C', N, A', B', ⟨pC, pN, pA, pB⟩, rfl, rfl, i, d, w⟩ : ∃ C' N A' B', (On Rᶜ C' ∧ On Rᶜ N ∧ On Rᶜ A' ∧ On Rᶜ B') ∧ sys C' A' = Z' ∧
      sys N A' = X ∧ C' ≤ N ∧ exc B' A' ≤ δ * X.rank ∧ o.VanishesOnCellModulo E' C' B' := by
    obtain ⟨C, N, A, B, s, x, -, i, -, d, w⟩ := w
    obtain ⟨U, u, pC, pN, pA, pB⟩ := Site.exists_large ((eventually_on C).and <| (eventually_on N).and <| (eventually_on A).and (eventually_on B))
    obtain ⟨g, j⟩ := Site.exists_disjoint u r
    have off {M : Ω.Sub Unit} (p : On U M) : On Rᶜ (perm g M) := On.compl (On.image p g) j
    exact ⟨_, _, _, _, ⟨off pC, off pN, off pA, off pB⟩, by simpa, by simpa, (perm g).mono i, by simpa, w.perm g⟩
  rw [sys_mul oC oA pC pA, Sys.rank_sys] at *
  refine low_sys.2 ⟨_, ?_, ((h.mono le_rfl inf_le_left).inf (o.vanishes_mod_of_const_of_le (Sys.source_mem_sys.1 x) (inf_le_right.trans i))).inf
    ((k.mul w oK pC).mono l le_rfl)⟩
  have := (exc_nonneg B A).trans b
  have := exc_nonneg N A'; have := exc_nonneg B' A'
  rw [kernel_inf_sup oB oK pN pB]
  grw [excess_sup_le₂, inf_le_right (a := B) (b := K), inf_le_right (a := N), excess_inf_sup_of_on_compl₂ oK oA pN pA, excess_inf_sup_of_on_compl₂ oB oA pB pA, c, b, d]
  exact le_of_eq (by ring)

end SteinbergRankThree.Surface.Var.Fresh
