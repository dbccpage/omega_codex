import Gln.GaussianModel.FormsAsCovers.MainTheorem.PiecesTheorem.Matrices.ConcreteModel.ShallowSubspaces
import Gln.GaussianModel.FormsAsCovers.MainTheorem.PiecesTheorem.AlgebraicClosure.TameField.ShallowSubmodules
import Gln.GaussianModel.FormsAsCovers.MainTheorem.PiecesTheorem.AlgebraicClosure.TameField.BandTameField

noncomputable section
namespace FormsAsCovers.Summit.Prime.Yoneda
open GaussianFoundations GaussianFoundations.Galois GaussianFoundations.Laurent Grand Grand.Variety Filter Topology Powers FormsAsCovers.Near Model Closed
open Grand.Limit (Divisors)
open OpHom (ofFEmb)
open Maass FormsAsCovers.Near.Diagonal
open Fintype (card)
open FormsAsCovers.Labels (Kron)

local notation "I" => ℕ × ℕ × ℕ

variable {L : Lin} [World L] [Arith L] {F : CoverField L} [IsCover F] {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G] [T2Space G] (z : Zone (Weil L) G)
  {rows shared : Set Site} (count : (rows ∪ shared).Countable) (apart : Disjoint rows shared) {𝓣 : F.Two} {S : Set (Op F.lin)} {B : Diagonal.Base 𝓣 S}

theorem built_up {K Ω : Lin} [Tensor K] [Complete K] [Products K] [Tensor Ω] [Complete Ω] [Products Ω] (j : SitedFieldEmbedding K Ω) {R : Set (Op K)} {T c Z} (m : ∀ a ∈ R, ofFEmb j a ∈ T) :
    FormsAsCovers.Labels.Built R c Z → FormsAsCovers.Labels.Built T c (j Z) := by
  rintro ⟨a, k, rfl⟩
  refine ⟨(ofFEmb j <| a · ·), fun _ _ => m _ (k ..), ?_⟩
  have pre (a : Op K) (X) : j (FormsAsCovers.Tuples.pre a X) = FormsAsCovers.Tuples.pre (ofFEmb j a) (j X) := (FormsAsCovers.Tuples.pre_map j.toHom).symm
  clear k; induction c generalizing a <;> simp [FormsAsCovers.Labels.formula, ← FormsAsCovers.Tuples.img_up, *]

variable (F) in
def Decides (k₀ : Lin) [Ranked k₀] (ι : Type) [Fintype ι] (S T : Set Site) (n c : ℕ) (θ γ ζ : ℝ) (N : ℕ) : Prop :=
  ∀ {Ω : Lin} [Tensor Ω] [Complete Ω] [Products Ω] {k : SubField Ω} [Grand.Volume.Exact k] (_ : Emb k₀ k.lin) {σ : SitedFieldEmbedding F.Sq Ω} {h : IsGeneric k σ} {M : Kron (h.seqs tripleUltrafilter).lin ι} {d Γ} {w : ℝ},
    M.sites = S → M.spare = T → Holds M d Γ → 0 < w →
    (∀ ε > (0 : ℝ), ∃ g : ℕ, (ε⁻¹ ≤ N → g ≤ height L ⌈522 * n ^ 2 / ε⌉₊) ∧ ∀ a ∈ Γ, h.Low tripleUltrafilter (g * w) ε (ofFEmb (h.seqs tripleUltrafilter).incl a).graph) →
      ∃ b ≤ N, ∃ R ⊆ words (Γ ∪ spanned h tripleUltrafilter M.sites (b * w)) b, ∀ U P, IsModuleOn M U P → Reduces M d R c θ γ ζ (1 / (b + 1)) U P

theorem exists_decides (k₀ : Lin) [Ranked k₀] [RamanujanBound.IsHard k₀] (ι : Type) [Fintype ι] {θ : ℝ} (pos : 0 < θ) :
    ∃ γ > 0, ∀ ζ > 0, ∃ c, ∀ (F : CoverField L) [IsCover F] (S T n), ∃ N, Decides F k₀ ι S T n c θ γ ζ N :=
  (exists_depth (L := L) (J := I) k₀ ι pos).imp fun _ => .imp_right fun all ζ p => (all ζ p).imp fun _ all F _ S T n =>
    (all F S T fun ε => height L ⌈522 * n ^ 2 / ε⌉₊).imp fun _ h _ _ _ _ _ _ e _ _ _ _ _ _ => h e

namespace IsBase
variable {z count apart} {P P' : Type} {d d' : ℕ} [FormsAsCovers.Graph.Meets d P] [Divisors P'] {X : Model P' d'} {Y : X.Over} {K : (convex P').Convex} {W : Counted P} {H : Marked F W} {A : W.Atlas}
  {pull : (P → ℝ) → P' → ℝ} {f : A.model.Lower X pull} {h : IsBase H B A} {U : ConstantCompositum (toFn H f Y)} {Λ : (thin U.change B).Layout} {dom : ∀ v, pull (poles H v) ∈ Deg K}
  {i : Op (Far.Const L) →ₒ Y.C} {M : ClosureSquareData i} {E : M.CompositumEmbedding U.change} {inf : rows.Infinite} {ρ : Type} [Fintype ρ] [DecidableEq ρ] {deg : ρ → Deg K} {o : Deg K} {V : Y.Mod K}
  {flat : Model.Over.Flat fun _ => V} {k : Deg K → ℕ} {R : ∀ a : Deg K, Grand.Limit.IsConvex a.1 → (h.sites U Λ dom E z count apart inf).Row flat (a + o) (k a)}
  (Φ : (Sites.inner R).Folding deg) {ε : ℝ}

local notation "𝐍" => IsBase.sites h U Λ dom E z count apart inf
local notation "𝐀" => ClosureSquareData.tame M z count apart
local notation "𝐠" => ContainsCurveConstants.isGeneric (ClosureSquareData.hosts M)
local notation "𝐢" => ofFEmb (SubField.incl (IsGeneric.whole tripleUltrafilter 𝐠))

variable [IsChain Y deg] {H₀ : W.Holds 𝓣} {e₀ : (toFn H f Y).j = (toFn (marked H₀) f Y).j} (Γ : h.Line U Λ dom H₀ e₀) {k₀ : Lin} [Ranked k₀] {ι : Type} [Fintype ι] {c N w C : ℕ} {θ γ ζ : ℝ}
  (hard : Emb k₀ M.k.lin) (inj : Sites.Injects R) (one : ∀ i, k (deg i) ≤ 1 ∧ k (deg i + (h.baseComparison₂ U Λ dom).deg 1) ≤ 1)
  (wide : ∀ i j (s : ℕ × ℕ × ℕ → Y.Ring), (∀ q, s q ∈ Y.all.sec ↑(deg i + (h.baseComparison₂ U Λ dom).deg 1 - deg j)) → Y.seq s ∈ Y.wideSec ↑(deg i + (h.baseComparison₂ U Λ dom).deg 1 - deg j))
  (four : 4 ≤ C) (w0 : 0 < w) (settled : Settled Φ ((h.baseComparison₂ U Λ dom).isConvex zero_le_one) w (522 * card ρ ^ 2 * N + 2 : ℝ)⁻¹) (div : Divides H₀ A ε C) (ε0 : 0 ≤ ε)
include hard inj one wide four w0 settled ε0

set_option maxHeartbeats 800000 in
theorem exists_reduces {J : SubField (FieldUltrapower tripleUltrafilter M.Ω)} [Products J.lin] (eq : E.generic.seqs tripleUltrafilter = J) (j : SitedFieldEmbedding J.lin (𝐀).L) (same : ∀ a, 𝐢 (ofFEmb j a) = ofFEmb J.incl a) {Q : Kron J.lin ι}
    (all : Decides F k₀ ι Q.sites Q.spare (card ρ) c θ γ ζ N) (sub : rows ⊆ Q.sites) {δ} {T : Set (Op J.lin)} (mem : ∀ a ∈ T, ofFEmb j a ∈ Sites.polar Φ)
    (holds : ∀ (k : SubField J.lin) [Grand.Volume.Exact k], Holds Q δ (lowest rows T k)) :
    ∃ b ≤ N, ∃ R, (∀ U P, IsModuleOn Q U P → Reduces Q δ R c θ γ ζ (1 / (b + 1)) U P) ∧
      ∀ {Ω' : Type} [OpField Ω'] {ψ : U.F →ₒ Ω'} (Γ : Standard Λ.exchange ψ (h.baseComparison₂ U Λ dom).reserved), Divided Φ Γ ε C ∧ HasConstants Φ Γ → ∀ Z, FormsAsCovers.Labels.Built R c Z →
      ∃ T : (𝐀).L.Sub Unit, FormsAsCovers.Labels.Built (Sites.level Γ Φ (2 ^ N * (C * ((N + 1) * w)))) c T ∧ dist (j Z) T ≤ 5 * (4 ^ N * ε) * (3 ^ c - 1) := by
  subst eq
  have := exact_preimage (k := M.k.upow tripleUltrafilter) (isBounded tripleUltrafilter (fun _ => E.generic) fun _ => one_pos).const_le
  specialize holds ((M.k.upow tripleUltrafilter).preimage (E.generic.seqs tripleUltrafilter).incl)
  have const {a} (m : (M.k.upow tripleUltrafilter).preimage (E.generic.seqs tripleUltrafilter).incl (Op.graph a) ∧ Lies rowsᶜ a) :=
    exists_constant (h := h) (Λ := Λ) (dom := dom) (E := E) (z := z) (count := count) (apart := apart) (inf := inf) (x := ofFEmb j a) (by rw [same, graph_ofFEmb]; exact m.1) ((ofFEmb j).lies_iff.2 m.2)
  have inside : lowest rows T ((M.k.upow tripleUltrafilter).preimage (E.generic.seqs tripleUltrafilter).incl) ≤ (plain Φ).comap (ofFEmb j).toRingHom.toAddMonoidHom := (AddSubgroup.closure_le _).2 <| by
    rintro _ ⟨a, m, b, c, p, q, rfl⟩
    obtain ⟨⟨_, p, x⟩, _, q, y⟩ := And.intro (const p) (const q)
    exact AddSubgroup.subset_closure ⟨_, mem a m, _, _, p, q, by rw [x, y, ← map_mul, ← map_mul]; rfl⟩
  obtain ⟨b, le, R, words, red⟩ := all hard (w := w) rfl rfl holds (mod_cast w0) fun ε p => (exists_low Φ inj one w0 p).imp fun g ⟨small, low⟩ => ⟨fun l => small fun i => by
    refine (settled i).imp (·.trans_le ?_) (·.trans_le ?_) <;> gcongr <;> exact_mod_cast Nat.ceil_le.2 (by push_cast; rw [div_eq_mul_inv]; gcongr), fun a m => same a ▸ low _ (inside m)⟩
  refine ⟨b, le, R, red, fun Γ div Z built => exists_built Φ wide Γ div ε0 (by positivity) four (built_up j (fun a m => words_mono _ le (words_map (ofFEmb j) ?_ b (words m))) built)⟩
  rintro a (m | ⟨o, x, e, s⟩)
  exacts [.inl (inside m), .inr ⟨(ofFEmb j).lies_iff.2 (o.mono (Set.compl_subset_compl.2 sub)), x, (same a).trans e, s.mono fun _ s => s.mono (mod_cast Nat.mul_le_mul_right w (by omega))⟩]

set_option maxHeartbeats 800000 in
theorem exists_decided {closed} {Ψ : Tuple 𝐀} (O : (tames M.hosts z count apart closed tripleUltrafilter).Over Ψ F) (a : ι → Op (𝐀).L) (mem) {T} (sub : T ⊆ Ψ.ops) (low : T ⊆ Sites.polar Φ)
    (has : 1 ∈ T ∧ (∀ b, O.row b ∈ T) ∧ Ψ.d ∈ T ∧ ∀ i, a i ∈ T)
    (same : Spanning Ψ T)
    (all : Decides F k₀ ι (O.frame.withLetters a mem).sites (O.frame.withLetters a mem).spare (card ρ) c θ γ ζ N) :
    ∃ b ≤ N, ∃ R, Decided O.frame a mem R c θ γ ζ (1 / (b + 1)) ∧
      ∀ {Ω' : Type} [OpField Ω'] {ψ : U.F →ₒ Ω'} (Γ : Standard Λ.exchange ψ (h.baseComparison₂ U Λ dom).reserved), Divided Φ Γ ε C ∧ HasConstants Φ Γ → ∀ Z, FormsAsCovers.Labels.Built R c Z →
      ∃ T : (𝐀).L.Sub Unit, FormsAsCovers.Labels.Built (Sites.level Γ Φ (2 ^ N * (C * ((N + 1) * w)))) c T ∧ dist (O.frame.j Z) T ≤ 5 * (4 ^ N * ε) * (3 ^ c - 1) :=
  exists_reduces Φ hard inj one wide four w0 settled ε0 E.seqs_eq O.frame.j
    (fun _ => Op.graph_inj.1 (by simp only [graph_ofFEmb]; exact (tames M.hosts z count apart closed tripleUltrafilter).emb_lift ..)) all (fun _ m => by first | exact m | exact Or.inl m)
    (T := O.frame.val '' T) (Set.forall_mem_image.2 fun _ m => (O.frame.up_val (sub m)).symm ▸ low m) fun k _ => holds O.frame a mem k sub has same

end FormsAsCovers.Summit.Prime.Yoneda.IsBase
