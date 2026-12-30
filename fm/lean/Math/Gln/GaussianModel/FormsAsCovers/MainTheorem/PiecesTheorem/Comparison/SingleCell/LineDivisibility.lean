import Gln.GaussianModel.FormsAsCovers.MainTheorem.PiecesTheorem.Comparison.SingleCell.BoundedFieldSections
import Gln.GaussianModel.FormsAsCovers.MainTheorem.PiecesTheorem.Comparison.Cells.BoundedField
import Gln.GaussianModel.FormsAsCovers.MainTheorem.PiecesTheorem.Comparison.FinerBases.FixingAllFunctions
import Gln.GaussianModel.FormsAsCovers.MainTheorem.PiecesTheorem.Comparison.FinerBases.WithLine
import Gln.GaussianModel.FormsAsCovers.MainTheorem.PiecesTheorem.Matrices.ConcreteModel.ShallowSubspaces

noncomputable section
namespace FormsAsCovers.Summit.Prime.Yoneda
open GaussianFoundations GaussianFoundations.Galois GaussianFoundations.Laurent QuaternionForms Grand Grand.Variety Filter Topology Powers FormsAsCovers.Near Model Model.Over Closed
open Grand.Limit (Divisors)
open OpHom (ofFEmb)
open Submodule (span)
local notation "I" => ℕ × ℕ × ℕ
variable {L : Lin} [World L] [Arith L] {F : CoverField L} [IsCover F]
variable {P P' : Type} {d d' : ℕ} [FormsAsCovers.Graph.Meets d P] [Divisors P'] {X : Model P' d'} {Y : X.Over} {K : (convex P').Convex} {𝓣 : F.Two} {S : Set (Op F.lin)} {W : Counted P}
  {H : W.Holds 𝓣} {B : FormsAsCovers.Near.Diagonal.Base 𝓣 S} {A : W.Atlas} {pull : (P → ℝ) → P' → ℝ} {f : A.model.Lower X pull} {ε : ℝ}
namespace IsBase
variable {H : Marked F W} (h : IsBase H B A) (U : ConstantCompositum (toFn H f Y)) (Λ : (thin U.change B).Layout) (dom : ∀ v, pull (poles H v) ∈ Deg K)
variable {i : Op (Far.Const L) →ₒ Y.C} {M : ClosureSquareData i} (E : M.CompositumEmbedding U.change) {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G] [T2Space G]
  (z : Zone (Weil L) G) {rows shared : Set Site} (count : (rows ∪ shared).Countable) (apart : Disjoint rows shared) (inf : rows.Infinite)
variable {h U Λ dom E z count apart inf} {ρ : Type} [Fintype ρ] [DecidableEq ρ] {deg : ρ → Deg K} {o : Deg K} {V : Y.Mod K} {flat : Flat fun _ => V} {k : Deg K → ℕ}
  {R : ∀ a : Deg K, Grand.Limit.IsConvex a.1 → (h.sites U Λ dom E z count apart inf).Row flat (a + o) (k a)} (Φ : (Sites.inner R).Folding deg)
  {H₀ : W.Holds 𝓣} {e₀ : (toFn H f Y).j = (toFn (marked H₀) f Y).j} (Γ : h.Line U Λ dom H₀ e₀)
variable [IsChain Y deg]
variable {Ω' : Type} [OpField Ω'] {ψ : U.F →ₒ Ω'} (Γ' : Standard Λ.exchange ψ (h.baseComparison₂ U Λ dom).reserved)

section

variable (jets : ∀ (D : ℕ) (u : I → U.F), Tendsto ((U.along _ e₀).ι <| u ·) tripleUltrafilter ((f.under Y).nearby (poles (marked H₀) (D, D))) → Lies (h.baseComparison₂ U Λ dom).reservedᶜ u →
  (h.sites U Λ dom E z count apart inf).Φ (mk₃ u) ∈ Set.range (M.inner F z count apart).ι → ∃ z, Γ'.Jets D (up ψ (mk₃ u)) z)
include jets

theorem mem_dividingLine {D : ℕ} {u : I → U.F} {x} (t : Tendsto ((U.along _ e₀).ι <| u ·) tripleUltrafilter ((f.under Y).nearby (poles (marked H₀) (D, D)))) (l : ∀ q, Lies (h.outer U Λ dom (M := M) z count apart inf) (u q))
    (e : (M.tame z count apart).ι x = (h.sites U Λ dom E z count apart inf).Φ (mk₃ u))
    (low : (M.tame z count apart).ι x ∈ Set.range (M.inner F z count apart).ι) : x ∈ Sites.level Γ' Φ D := by
  obtain ⟨z, j⟩ := jets D u t (lies_pi.2 fun q => ((l q).mono fun t n m => n ((h.placing U Λ dom (C := M.ground z count apart) inf).rest t m))) (e ▸ low)
  exact Set.mem_of_eq_of_mem ((congrArg (· * x) Φ.fold.map_one).trans (one_mul x)).symm (Sites.Entry.mem Φ ⟨1, x, _, z, lies_of_outer l e, e, j⟩)

include Γ in
set_option maxHeartbeats 800000 in
theorem isFrac_dividingLine {C s : ℕ} (div : Divides H₀ A ε C) (pos : 0 < s) {x} {y : I → Op M.Ω} (off : Lies rowsᶜ x) (e : (M.tame z count apart).ι x = UltraPower.mk tripleUltrafilter y)
    (small : ∀ᶠ j in tripleUltrafilter, Spanned M.k E.σ s ![y j]) : IsFrac (Sites.level Γ' Φ (C * s)) ε x := fun T few => by
  classical
  obtain ⟨n, m⟩ := Γ.base.units
  have rows' := count.mono Set.subset_union_left
  obtain ⟨V, a, b, t, mem, near⟩ := div (f.under Y) n m s pos E.generic small _ (few.union rows')
  have entry (c) (i : c ∈ [a, b]) (g : 𝔖) (l : ∀ᶠ j in tripleUltrafilter, Lies rowsᶜ (g • c j)) : ∃ w ∈ Sites.level Γ' Φ (C * s), (M.tame z count apart).ι w = g • UltraPower.mk tripleUltrafilter c := by
    obtain ⟨w, e⟩ := (range_graph_iff (M.hosts.isGeneric.whole tripleUltrafilter).incl (y := ultraproductOpHom tripleUltrafilter c)).1 ((SubField.range_incl _).ge (M.hosts.isGeneric.inner_le F _ (E.seqs_eq.le (mem c i).1)))
    replace e : (M.tame z count apart).ι (g • w) = g • UltraPower.mk tripleUltrafilter c := (OpHom.map_smul' ..).trans (congrArg _ ((congrArg (toUltra tripleUltrafilter) e).trans (toUltra_ultraproductOpHom ..)))
    have low : g • UltraPower.mk tripleUltrafilter c ∈ Set.range (M.inner F z count apart).ι := by
      obtain ⟨w, e⟩ := (range_graph_iff (M.hosts.isGeneric.inner F tripleUltrafilter).incl (y := ultraproductOpHom tripleUltrafilter c)).1 ((SubField.range_incl _).ge (E.seqs_eq.le (mem c i).1))
      exact ⟨g • w, (OpHom.map_smul' ..).trans (congrArg _ ((congrArg (toUltra tripleUltrafilter) e).trans (toUltra_ultraproductOpHom ..)))⟩
    have : Nonempty {u : U.F // Lies (h.outer U Λ dom (M := M) z count apart inf) u} := ⟨0, .of_fixed smul_zero⟩
    obtain ⟨u, k⟩ := Eventually.choice (r := fun j (u : {u : U.F // Lies (h.outer U Λ dom (M := M) z count apart inf) u}) =>
        placed (B := M.ground z count apart) E.ψ (h.placing U Λ dom (C := M.ground z count apart) inf).J u.1 = g • c j ∧ ∃ γ : 𝔖, γ • u.1 ∈ span Y.Cᵐᵒᵖ (U.change.hom '' V j)) <|
      (l.and (mem c i).2).mono fun j ⟨l, γ, m⟩ =>
        let ⟨u, a, b, c⟩ := E.exists_pull (h.placing U Λ dom (C := M.ground z count apart) inf).onto (V := V j) (g := γ * g⁻¹) l (by rwa [mul_smul, inv_smul_smul]); ⟨⟨u, b⟩, a, c⟩
    refine ⟨_, mem_dividingLine Φ Γ' jets (u := (u ·)) (fun N v => ?_) (u · |>.2) (e.trans (.trans ((UltraPower.smul_mk ..).trans (UltraPower.mk_congr _ (k.mono fun _ k => k.1.symm)))
      (limHom_mk (placed (B := M.ground z count apart) E.ψ _) (u · |>.1)).symm)) (Set.mem_of_eq_of_mem e low), e⟩
    rw [mem_map]
    filter_upwards [k, t.eventually (eventually_pull (D := C * s) (N := N) (U.along _ e₀) m v)] with j k all using all (V j) rfl (u j).1 k.2
  have far : Lies (T ∪ rows)ᶜ (UltraPower.mk tripleUltrafilter b) := by
    rw [← UltraPower.mk_congr _ (near.mono fun j k => show (if Lies (T ∪ rows)ᶜ (b j) then b j else 0) = b j from ite_eq_left k.2.1)]
    exact UltraPower.lies_mk _ fun j => by split; exacts [‹_›, .of_fixed smul_zero]
  obtain ⟨g, fix, away⟩ := Lies.exists_copy ((lying _ _).mul_mem ((M.tame z count apart).ι.lies_iff.2 off) (far.mono (by simp))) rows' (Nominal.lies a)
  obtain ⟨⟨p, mp, ep⟩, q, mq, eq⟩ := And.intro (entry a (by simp) g (.of_forall away.apply)) (entry b (by simp) 1 (near.mono fun _ k => (one_smul 𝔖 (b _)).symm ▸ k.2.1.mono (by simp)))
  rw [one_smul] at eq
  have z : 0 ≤ ε := near.exists.elim fun _ k => (norm_nonneg _).trans k.2.2
  refine ⟨q, (OpHom.lies_iff _).1 (eq ▸ far.mono (by simp)), ?_, ⟨q, mq, by simpa⟩, p, mp, ?_⟩ <;> rw [← (Ground.Tame.ι _).rank_map]
  · rw [eq]; exact ge_of_tendsto (UltraPower.tendsto_rank ..) (near.mono fun _ k => by rw [isUnit_iff_rank.1 k.1]; linarith)
  rw [map_sub, map_mul, eq, ep, ← fix, ← smul_sub, Laurent.rank_smul, e, ← map_mul, ← map_sub]
  exact le_of_tendsto (UltraPower.tendsto_rank ..) (near.mono fun _ k => k.2.2)

theorem constant_dividingLine (within : (h.sites U Λ dom E z count apart inf).Within (M.inner F z count apart)) {c}
    (l : Lies (h.outer U Λ dom (M := M) z count apart inf)ᶜᶜ c) : (h.sites U Λ dom E z count apart inf).constant c ∈ Sites.level Γ' Φ 0 := by
  obtain ⟨u, l, e⟩ := exists_outer (E := E) l
  choose c k using fun q => UltraPower.mk_surjective late (u q)
  refine mem_dividingLine Φ Γ' jets ?_ l e (Set.mem_of_eq_of_mem (e.trans (congrArg _ (emb_mk₃ u).symm)) (within.const (mk₃ u)))
  rw [show poles (marked H₀) (↑(0 : ℕ), ↑(0 : ℕ)) = 0 from funext (by simp [poles])]
  exact (Model.Over.nearby_sec (Y := f.under Y) (l := tripleUltrafilter.1) (.of_forall fun q => (f.under Y).const_mem_sec (c q))).congr fun q =>
    ((Model.Over.fn_const ..).trans (congrArg _ (k q))).trans ((U.along _ e₀).const _).symm

end

end IsBase
end FormsAsCovers.Summit.Prime.Yoneda

namespace FormsAsCovers.Summit.Prime.Yoneda
open GaussianFoundations GaussianFoundations.Galois GaussianFoundations.Laurent QuaternionForms Grand Grand.Variety Filter Topology Powers FormsAsCovers.Near Model Model.Over Closed
open Grand.Limit (Divisors)
open OpHom (ofFEmb)
open Submodule (span)
local notation "I" => ℕ × ℕ × ℕ
namespace IsBase
variable {L : Lin} [World L] [Arith L] {F : CoverField L} [IsCover F]
variable {P P' : Type} {d d' : ℕ} [FormsAsCovers.Graph.Meets d P] [Divisors P'] {X : Model P' d'} {Y : X.Over} {K : (convex P').Convex} {𝓣 : F.Two} {S : Set (Op F.lin)} {W : Counted P}
  {H : W.Holds 𝓣} {B : FormsAsCovers.Near.Diagonal.Base 𝓣 S} {A : W.Atlas} {pull : (P → ℝ) → P' → ℝ} {f : A.model.Lower X pull} {ε : ℝ}
variable {H : Marked F W} (h : IsBase H B A) (U : ConstantCompositum (toFn H f Y)) (Λ : (thin U.change B).Layout) (dom : ∀ v, pull (poles H v) ∈ Deg K)

set_option maxHeartbeats 1600000 in
theorem hasRatios {Y : X.Over} (U : ConstantCompositum (toFn H f Y.flat)) (Λ : (thin U.change B).Layout) (two : d + 1 = 2) (fixes : ∀ s, Fixes B s) {H₀ : W.Holds 𝓣} (h₀ : IsBase (marked H₀) B A)
    (e₀ : (toFn H f Y.flat).j = (toFn (marked H₀) f Y.flat).j) (𝒪 : Order Y.flat.C U.F) (D : ℕ) {u : I → U.F}
    (near : Tendsto ((U.along _ e₀).ι <| u ·) tripleUltrafilter ((f.under Y.flat).nearby (poles (marked H₀) (D, D)))) : Λ.exchange.HasRatios (Y := Y.flat) D u := by
  obtain ⟨K, big, low⟩ := h₀.exists_big
  have pencils := h₀.lowPencils (U.along _ e₀) Λ low
  have free (r : ℝ) (p : 0 < r) : ∃ E : (f.under Y.flat).Sheaf K, HasSectionRanks E r ∧ E.IsTidy (CategoryTheory.CategoryStruct.id E.M) :=
    let ⟨V, g, a, b⟩ := exists_tidy (Free.sheaf (f.under Y) p K); ⟨V, (hasSectionRanks_sheaf _ p K).of_iso g a.iso, b⟩
  have base := h₀.big
  obtain ⟨⟨_, one⟩, E, fair, tidy⟩ := And.intro (free 1 one_pos) (free _ (inv_pos.2 base))
  obtain ⟨L⟩ : Nonempty (Flat fun _ => E.M) := nonempty_flat big (fun a => (ENNReal.exists_nat_gt (E.plain.isOver a).finite).imp fun _ l _ => l.le) tidy.thick
  obtain ⟨line, even⟩ := pencils.isLine L big base tidy fair fun p => by
    rw [pencils.vol_eq two one.1 p]; first | exact inv_mul_cancel_left₀ base.ne' _ | exact (mul_comm ..).trans (mul_inv_cancel_right₀ base.ne' _)
  obtain ⟨R⟩ := line.nonempty_trivial 𝒪
  have sub : Λ.A ∪ Λ.B ⊆ (h₀.baseComparison (U.along _ e₀) Λ low).reserved := Set.subset_union_left
  exact R.hasRatios even (mem_of_generates U.generates (Exchange.const_mem_fixedElements sub) (fun s g => Exchange.smul_mem_fixedElements g (fixes s U.change Λ sub))
    (fun _ => Exchange.inv_mem_fixedElements sub) Exchange.isClosed_fixedElements) base D.cast_nonneg near

end IsBase
end FormsAsCovers.Summit.Prime.Yoneda
