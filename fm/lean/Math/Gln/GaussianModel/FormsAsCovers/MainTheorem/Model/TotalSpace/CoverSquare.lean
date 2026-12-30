import Gln.GaussianModel.FormsAsCovers.MainTheorem.Model.TotalSpace.Atlas
import Gln.GaussianModel.FormsAsCovers.MainTheorem.Model.TotalSpace.Phase

noncomputable section
namespace FormsAsCovers.Summit
open Filter Grand Grand.Limit FormsAsCovers.Graph FormsAsCovers.Period FormsAsCovers.Cover.Model NumberField
open GaussianFoundations (Lin World)
open Infinity.Phase (inPhasePairs)

variable {L : Lin} [World L] [Arith L] {n : ℕ} [HasField n] [NeZero n] [IsPrincipalIdealRing (𝓞 (Fld n))] [IsGauss (Fld n)] (𝓖 : Grand.Setting L n)
  (𝓗 : Grand.Setting L (Graph.base n)) (S : Total.Surface L n)

variable (n) in
structure Total.Bases where
  i : 𝓞 (Fld n)
  hi : i * i = -1
  two : fdeg n = 2
  K : Infinity.Patch.Complexify n (frank n)
  K' : Infinity.Patch.Complexify (Graph.base n) 1
  rot : K.rot = GraphBandOrders.acting n i
  rot' : K'.rot = GraphBandOrders.acting (Graph.base n) i

structure Total extends Total.Core 𝓖 𝓗 S where
  P : Type
  [meets : Meets (2 * frank n - 1) P]
  [action : MulAction (Special n) P]
  place : P → Pair n × (ℕ → ℝ)
  base : Set (Chain (Graph.base n) × (ℕ → ℝ))
  bases : Total.Bases n
  δ₀ : Circle
  ε : ℝ
  pos : 0 < ε
  spreads : toCore.Spreads (inPhasePairs bases.K bases.K' ε δ₀)
  places : ArePlaces {q | (q.1.det, q.2) ∈ base ∧ q.1 ∈ inPhasePairs bases.K bases.K' ε δ₀} count.total place
  bounded : Cover.Model.IsBounded {q : Pair n × (ℕ → ℝ) | (q.1.det, q.2) ∈ base}
  moves : Moves place
  full : ∃ (P₀ : Type) (_ : Meets (2 * frank n - 1) P₀) (x₀ : P₀ → _), Carries x₀ count.numbers count.total.Q {q | q.1 ∈ inPhasePairs bases.K bases.K' ε δ₀} ∧
    ∀ᶠ p in almost P₀, ((x₀ p).1.det, (x₀ p).2) ∈ base

attribute [instance] Total.meets Total.action

namespace Total
variable {𝓖 𝓗 S}

theorem Core.exists_total (T : Core 𝓖 𝓗 S) (B : Bases n) {Q : Set (Chain (Graph.base n) × (ℕ → ℝ)) → Prop}
    (h : ∀ A (P : Type) [Meets (2 * frank n - 1) P] (x : P → _), Over.Realises x T.variety.numbers A →
      ∃ G, Q G ∧ (∀ᶠ p in almost P, ((x p).1.det, (x p).2) ∈ G) ∧ Cover.Model.IsBounded {q : Pair n × _ | (q.1.det, q.2) ∈ G}) :
    ∃ X : Total 𝓖 𝓗 S, X.toCore = T ∧ X.bases = B ∧ Q X.base := by
  obtain ⟨δ₀, ε, pos, spreads⟩ := T.exists_phase B.hi B.two B.rot B.rot'
  obtain ⟨P₀, _, x₀, c⟩ := exists_carries (T.variety.sized S.steady) spreads.livesOn
  obtain ⟨G, q, full, bounded⟩ := h _ P₀ x₀ c.toRealises
  obtain ⟨P, _, x, places⟩ := exists_places (S := {q | (q.1.det, q.2) ∈ G ∧ q.1 ∈ inPhasePairs B.K B.K' ε δ₀}) T.variety S.steady T.rank
    (c.lives (full.mono fun p m => ⟨m, c.mem p⟩)) (bounded.mono fun _ => And.left)
  obtain ⟨_, moves⟩ := T.acts.exists_moves' places fun q m g => ⟨by simpa using m.1,
    Set.mem_of_eq_of_mem (by ext : 1; exacts [rfl, congrArg (· • q.1.det) (detGL_special g).symm]) (Infinity.Phase.mapsTo_inPhasePairs B.hi B.two B.rot B.rot' g.toGL m.2)⟩
  exact ⟨⟨T, P, x, G, B, δ₀, ε, pos, spreads, places, bounded, moves, P₀, _, x₀, c, full⟩, rfl, rfl, q⟩

variable (T : Total 𝓖 𝓗 S)

abbrev pairs : Set (Pair n) := inPhasePairs T.bases.K T.bases.K' T.ε T.δ₀

theorem mem_pairs (p) : (T.place p).1 ∈ T.pairs := (T.places.mem p).1.2

theorem good : ∃ ε > 0, ∀ p, (T.place p).1 ∈ Infinity.Pole.good n ε := ⟨_, T.pos, (T.mem_pairs · |>.1)⟩

theorem mem_base (p) : ((T.place p).1.det, (T.place p).2) ∈ T.base := (T.places.mem p).1.1

abbrev coverPlaces : Covered.CoverPlaces n T.P := T.places.toCarries.coverPlaces (T.bounded.mono fun _ m => m.1.1)

def val (p : T.P) : Val (Exponents 𝓖 𝓗 S) := (Over.val (T.place p)).comp (back 𝓖 𝓗 S)

@[simp] theorem val_exponent (p φ) : T.val p (exponent 𝓖 𝓗 S φ) = Over.val (T.place p) φ := congrArg (Over.val _) (back_exponent φ)

theorem mem_units (u) : u ∈ units T.P ↔ ∃ ψ, (T.val · ψ) = u :=
  (T.places.mem_units u).trans (Function.LeftInverse.surjective (back_exponent (𝓖 := 𝓖) (𝓗 := 𝓗) (S := S))).exists

theorem computes : Computes T.source.numbers T.val := fun j D h => (T.places.computes fun i => (h i).comp (back 𝓖 𝓗 S)).trans <| by
  rw [T.num_eq, Numbers.comap_num T.count.numbers, map_prod (Chow.map _)]; simp only [Chow.map_of _ (h _)]

theorem exists_dense : ∃ s : Set (Exponents 𝓖 𝓗 S), s.Countable ∧ ∀ ψ, ∀ ε > 0, ∃ χ ∈ s, ∀ p, |T.val p χ - T.val p ψ| ≤ ε * majorant p := by
  let _ : ∀ b : Bool, HasField (bif b then n else Graph.base n) := Bool.rec (baseField n) ‹HasField n›
  refine separable T.mem_units (n := fun b : Bool => bif b then n else Graph.base n) (c := Bool.rec (T.place · |>.1.det) (T.place · |>.1.chain))
    (Bool.rec T.places.dets T.places.chains) (Set.countable_range fun i p => (T.place p).2 i)
    (Set.range_subset_iff.2 fun i => (T.places.mem_units _).2 ⟨(0, .single i 1), by simp [Over.val, Over.extra]⟩) fun u m => ?_
  obtain ⟨φ, rfl⟩ := (T.places.mem_units _).1 m
  refine add_mem (b := fun p => Over.extra (T.place p).2 φ.2)
    (add_mem (Submodule.subset_span (.inr (Set.mem_iUnion.2 ⟨true, φ.1.1, rfl⟩))) (Submodule.subset_span (.inr (Set.mem_iUnion.2 ⟨false, φ.1.2, rfl⟩))))
    (Submodule.span_mono Set.subset_union_left (Finsupp.mem_span_range_iff_exists_finsupp.2 ⟨φ.2, funext fun p => ?_⟩))
  simp [Over.extra, Finsupp.linearCombination_apply, Finsupp.sum]

abbrev counted : Counted T.P where
  toSource := T.source
  val := T.val
  mem_units := T.mem_units
  computes := T.computes
  separable := T.exists_dense.imp fun _ => .imp_right fun h ψ ε q => (h ψ ε q).imp fun _ => .imp_right fun l p => (l p).trans (mul_le_mul_of_nonneg_left (le_weak p) q.le)

theorem val_symmetry (g : Special n) (p ψ) : T.val (g • p) ((T.symmetry g).exp ψ) = T.val p ψ := by
  have e (c : Chain n) (a) : c.val (anomalyExponent a) = c.fieldAnomaly a := by simp [anomalyExponent, Chain.fieldAnomaly]
  have leg (q : Pair n) (r) : (shift g q).chain.val (legs n r) = q.chain.val (legs n r) := by
    simp only [legs, Fintype.linearCombination_apply, Fin.sum_univ_two, map_add, map_rat_smul, Matrix.cons_val, ← Chain.fieldMirror_val, e, ← Pair.first, ← Pair.second, shift_det]
  have (q : Pair n × _) (a r b χ) : Over.val (q.map (shift g) id) (-((resGL n g.toGL • a + legs n r, b), χ)) = Over.val q (-((a + legs n r, b), χ)) := by
    simp only [map_neg, Over.val, Pair.val, AddMonoidHom.coprod_apply, map_add, Prod.map_fst, leg]
    rw [shift_chain, Chain.smul_val, inv_smul_smul, shift_det]; rfl
  rw [val, T.moves.eq]
  exact this _ (parts 𝓖 𝓗 S ψ).1 ..

end Total
end FormsAsCovers.Summit
