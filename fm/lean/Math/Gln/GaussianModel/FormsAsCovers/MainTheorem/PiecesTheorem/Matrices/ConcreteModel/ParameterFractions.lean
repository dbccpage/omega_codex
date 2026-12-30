import Gln.GaussianModel.FormsAsCovers.MainTheorem.PiecesTheorem.Matrices.ConcreteModel.Main
import Gln.GaussianModel.FormsAsCovers.MainTheorem.PiecesTheorem.Matrices.ConcreteModel.EvenLine
import Gln.GaussianModel.FormsAsCovers.MainTheorem.PiecesTheorem.Matrices.ConjugateConstants
import Gln.GaussianModel.FormsAsCovers.MainTheorem.PiecesTheorem.Matrices.ClearingDenominators
import Gln.GaussianModel.FormsAsCovers.MainTheorem.PiecesTheorem.AlgebraicClosure.FractionsOfSections

noncomputable section
namespace FormsAsCovers.Summit.Prime.Yoneda
open GaussianFoundations GaussianFoundations.Galois GaussianFoundations.Laurent QuaternionForms Grand Grand.Variety Filter Topology Powers FormsAsCovers.Near Model Model.Over Closed
open Grand.Limit (Divisors)
open OpHom (ofFEmb)
open Submodule (span)

local notation "I" => ℕ × ℕ × ℕ

theorem map_span {K F E : Type} [OpField K] [OpField F] [OpField E] [Consts K F] [Consts K E] (ι : F →ₒ E) (const : ∀ a : K, ι (emb _ _ a) = emb _ _ a) {γ : 𝔖} {N V u}
    (h : ∀ s ∈ V, γ⁻¹ • ι s ∈ N) (m : γ • u ∈ span Kᵐᵒᵖ V) : ι u ∈ span Kᵐᵒᵖ N :=
  inv_smul_smul γ u ▸ Submodule.span_induction (p := fun x _ => ι (γ⁻¹ • x) ∈ span Kᵐᵒᵖ N) (fun s m => Submodule.subset_span (by rw [map_smul]; exact h s m)) (by simp)
    (fun _ _ _ _ => by rw [smul_add, map_add]; exact Submodule.add_mem _)
    (fun a _ _ m => by rw [Variety.smul_eq, smul_mul', map_mul, ← map_smul (emb K F), const]; exact Submodule.smul_mem _ (MulOpposite.op (γ⁻¹ • a.unop)) m) m

variable {L : Lin} [World L] [Arith L] {F : CoverField L} [IsCover F]

theorem ClosureSquareData.CompositumEmbedding.exists_pull {K R : Type} [OpField K] [OpField R] [Consts K R] [Serves K R] {i : Op (Far.Const L) →ₒ K} {M : ClosureSquareData i} {c : Change (Op F.sqConsts.lin) (Op F.Sq) K R}
    (E : M.CompositumEmbedding c) {J : Site ↪ Site} {T : Set Site} (onto : bunch ⁻¹' T ⊆ .range J) {V : Finset (Op F.Sq)} {x : Op M.Ω} (o : Lies T x) {g : 𝔖}
    (m : g • x ∈ span (Op M.k.lin)ᵐᵒᵖ (ofFEmb E.σ '' V)) :
    ∃ u, E.ψ (Bunch.of (QuaternionForms.move J u)) = x ∧ Lies (J ⁻¹' (bunch ⁻¹' T)) u ∧ ∃ γ : 𝔖, γ • u ∈ span Kᵐᵒᵖ (c.hom '' V) := by
  obtain ⟨U, count, on⟩ := exists_lies_all V.countable_toSet
  obtain ⟨γ, e⟩ := Site.exists_extend count head.injective.injOn
  obtain ⟨t, mem, k⟩ : ∃ t ∈ span Kᵐᵒᵖ (c.hom '' V), E.ψ (Bunch.of (γ • t)) = g • x := by
    refine Submodule.span_induction ?_ ⟨0, zero_mem _, by simp⟩ ?_ ?_ m
    · rintro _ ⟨s, m, rfl⟩; exact ⟨_, Submodule.subset_span ⟨s, m, rfl⟩, move_eq _ (c.hom.lies_iff.2 (on s m)) e ▸ E.same s⟩
    · rintro _ _ - - ⟨s, m, rfl⟩ ⟨t, n, rfl⟩; exact ⟨_, add_mem m n, by simp⟩
    rintro a _ - ⟨t, m, rfl⟩
    obtain ⟨b, e⟩ := (M.mem _).1 ((Grand.Volume.const_iff _).2 ⟨a.unop, rfl⟩)
    obtain ⟨b, rfl⟩ := Bunch.of.surjective b
    refine ⟨_, Submodule.smul_mem _ (.op (γ⁻¹ • b)) m, ?_⟩
    rw [Variety.smul_eq, smul_mul', MulOpposite.unop_op, ← map_smul (emb K R), smul_inv_smul, map_mul, map_mul]; exact congrArg _ ((E.const _).trans e)
  replace k : E.ψ (Bunch.of (lift g⁻¹ • γ • t)) = x := by rw [← Bunch.smul_of, map_smul, k, inv_smul_smul]
  obtain ⟨S, sub, few, fix⟩ := E.ψ.lies_iff.1 (k ▸ o)
  obtain ⟨u, l, e⟩ := exists_moved ((Bunch.lies_of (X := R) few fix).mono ((Set.preimage_mono sub).trans (Set.image_preimage_eq_of_subset onto).ge))
  obtain ⟨δ, d⟩ := exists_move_eq J u
  exact ⟨u, e ▸ k, l, γ⁻¹ * ((lift g⁻¹)⁻¹ * δ), by rwa [mul_smul, mul_smul, ← d, show QuaternionForms.move J u = lift g⁻¹ • γ • t from e, inv_smul_smul, inv_smul_smul]⟩

variable {P P' : Type} {d d' : ℕ} [FormsAsCovers.Graph.Meets d P] [Divisors P'] {X : Model P' d'} {Y : X.Over} {K : (convex P').Convex} {𝓣 : F.Two} {S : Set (Op F.lin)} {W : Counted P}
  {H : W.Holds 𝓣} {B : Diagonal.Base 𝓣 S} {A : W.Atlas} {pull : (P → ℝ) → P' → ℝ} {f : A.model.Lower X pull} {ε : ℝ}

variable (H A) in
def Divides (ε : ℝ) (C : ℕ) : Prop := ∀ (Y : A.model.Over) n (m : ∀ j, H.half j ∈ (A.piece n).V) (s : ℕ), 0 < s → ∀ {Ω : Lin} [Tensor Ω] [Complete Ω] [Products Ω] {k : SubField Ω}
  [Grand.Volume.Exact k] {σ : SitedFieldEmbedding F.Sq Ω} (h : IsGeneric k σ) {x : I → Op Ω}, (∀ᶠ j in tripleUltrafilter, Spanned k σ s ![x j]) → ∀ U : Set Site, U.Countable →
    ∃ (V : I → Finset (Op F.Sq)) (a b : I → Op Ω), Tendsto (fun j => Y.change.hom '' (H.hom '' V j)) tripleUltrafilter ((Y.variety n).sections (((C * s : ℕ) : ℝ) • bothPoles H m)) ∧
      (∀ c ∈ [a, b], h.seqs tripleUltrafilter (ultraproductOpHom tripleUltrafilter c).graph ∧ ∀ᶠ j in tripleUltrafilter, ∃ g : 𝔖, g • c j ∈ span (Op k.lin)ᵐᵒᵖ (ofFEmb σ '' V j)) ∧
      ∀ᶠ j in tripleUltrafilter, IsUnit (b j) ∧ Lies Uᶜ (b j) ∧ ‖x j * b j - a j‖ ≤ ε

omit [IsCover F] in
theorem eventually_pull (U : ConstantCompositum (toFn (marked H) f Y)) {n} (m : ∀ j, H.half j ∈ (A.piece n).V) {D : ℕ} {N} (v : N ∈ (f.under Y).nearby (poles (marked H) (D, D))) :
    ∀ᶠ Z in ((f.under Y).variety n).sections ((D : ℝ) • bothPoles H m), ∀ V : Set (Op F.Sq), (f.under Y).change.hom '' (H.hom '' V) = Z →
      ∀ u : U.F, (∃ γ : 𝔖, γ • u ∈ span Y.Cᵐᵒᵖ (U.hom '' V)) → U.ι u ∈ N := by
  have q : IsPolytope ((D : ℝ) • bothPoles H m) := by convert isPolytope_poles (marked H) m D.cast_nonneg D.cast_nonneg; ext; simp [bothPoles, mul_add]
  rw [show poles (marked H) (D, D) = ((D : ℝ) • bothPoles H m) ∘ A.model.val n from funext fun p => (mul_add ..).symm.trans (congrArg _ (Fin.sum_univ_two fun j => max (W.val p (H.half j)) 0).symm)] at v
  filter_upwards [Free.eventually_copy ((f.under Y).eventually_nearby (n := n) q v)]
  rintro _ all V rfl u ⟨γ, m⟩
  exact all γ⁻¹ _ (map_span U.ι U.const (Set.forall_mem_image.2 fun s m => ⟨_, ⟨_, ⟨_, ⟨s, m, rfl⟩, rfl⟩, rfl⟩, (Y.embed.map_smul' ..).trans (congrArg _ (U.same s).symm)⟩) m)

namespace IsBase
variable {H : Marked F W} (h : IsBase H B A) (U : ConstantCompositum (toFn H f Y)) (Λ : (thin U.change B).Layout) (dom : ∀ v, pull (poles H v) ∈ Deg K)

structure Line (H₀ : W.Holds 𝓣) (e₀ : (toFn H f Y).j = (toFn (marked H₀) f Y).j) extends Standard Λ.exchange (U.along _ e₀).ι (h.baseComparison₂ U Λ dom).reserved where
  base : IsBase (marked H₀) B A
  jets (D : ℕ) (y : I → Y.Fn) : Tendsto y tripleUltrafilter ((f.under Y).nearby (poles (marked H₀) (D, D))) → Lies (h.baseComparison₂ U Λ dom).reservedᶜ y → ∃ z, toStandard.Jets D (mk₃ y) z

theorem nonempty_line {Y : X.Over} (U : ConstantCompositum (toFn H f Y.flat)) (Λ : (thin U.change B).Layout) (two : d + 1 = 2) {K : (convex P).Convex} (big : A.model.IsBig K) {H₀ : W.Holds 𝓣}
    (h₀ : IsBase (marked H₀) B A) (e₀) (low : ∀ v, poles (marked H₀) v ∈ Deg K) (𝒪 : Order Y.flat.C U.F) : Nonempty (h.Line U Λ dom H₀ e₀) := by
  obtain ⟨W, k⟩ := (h₀.lowPencils (U.along _ e₀) Λ low).exists_standard two big h₀.big 𝒪 fun r p =>
    let ⟨V, g, a, b⟩ := exists_tidy (Free.sheaf (f.under Y) p K); ⟨V, (hasSectionRanks_sheaf _ p K).of_iso g a.iso, b⟩
  exact ⟨W, h₀, k⟩

variable {i : Op (Far.Const L) →ₒ Y.C} {M : ClosureSquareData i} (E : M.CompositumEmbedding U.change) {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G] [T2Space G]
  (z : Zone (Weil L) G) {rows shared : Set Site} (count : (rows ∪ shared).Countable) (apart : Disjoint rows shared) (inf : rows.Infinite)

def outer : Set Site := (h.placing U Λ dom (C := M.ground z count apart) inf).J ⁻¹' (bunch ⁻¹' rowsᶜ)

variable {h U Λ dom E z count apart inf} {ρ : Type} [Fintype ρ] [DecidableEq ρ] {deg : ρ → Deg K} {o : Deg K} {V : Y.Mod K} {flat : Flat fun _ => V} {k : Deg K → ℕ}
  {R : ∀ a : Deg K, Grand.Limit.IsConvex a.1 → (h.sites U Λ dom E z count apart inf).Row flat (a + o) (k a)} (Φ : (Sites.inner R).Folding deg)
  {H₀ : W.Holds 𝓣} {e₀ : (toFn H f Y).j = (toFn (marked H₀) f Y).j} (Γ : h.Line U Λ dom H₀ e₀)

theorem free_outer : Set.range (h.baseComparison₂ U Λ dom).free ⊆ h.outer U Λ dom (M := M) z count apart inf := Set.range_subset_iff.2 fun t =>
  let p := h.placing U Λ dom (C := M.ground z count apart) inf; p.range_site.le ⟨t, (bunch_pair ..).symm.trans (congrArg bunch (p.free t).symm)⟩

theorem lies_of_outer {u : I → U.F} {x} (l : ∀ q, Lies (h.outer U Λ dom (M := M) z count apart inf) (u q)) (e : (M.tame z count apart).ι x = (h.sites U Λ dom E z count apart inf).Φ (mk₃ u)) :
    Lies rowsᶜ x := (M.tame z count apart).ι.lies_iff.1 <| (e.trans (limHom_mk ..)) ▸ UltraPower.lies_mk _ fun q => E.ψ.lies_iff.2 <|
  let ⟨S, sub, c, on⟩ := (lies_move _ (l q)).exists_countable
  ⟨bunch '' S, Set.image_subset_iff.2 (sub.trans (Set.image_preimage_subset ..)), c.image _, fun _ f => on.fixed fun t m => lift_fix (f _ ⟨t, m, rfl⟩)⟩

variable [IsChain Y deg]

theorem mem_level {D : ℕ} {u : I → U.F} {x} (t : Tendsto ((U.along _ e₀).ι <| u ·) tripleUltrafilter ((f.under Y).nearby (poles (marked H₀) (D, D)))) (l : ∀ q, Lies (h.outer U Λ dom (M := M) z count apart inf) (u q))
    (e : (M.tame z count apart).ι x = (h.sites U Λ dom E z count apart inf).Φ (mk₃ u)) : x ∈ Sites.level Γ.1 Φ D := by
  obtain ⟨z, j⟩ := Γ.jets D _ t (lies_pi.2 fun q => (U.along _ e₀).ι.lies_iff.2 ((l q).mono fun t n m => n ((h.placing U Λ dom (C := M.ground z count apart) inf).rest t m)))
  exact Set.mem_of_eq_of_mem ((congrArg (· * x) Φ.fold.map_one).trans (one_mul x)).symm (Sites.Entry.mem Φ ⟨1, x, _, z, lies_of_outer l e, e, up_mk (U.along _ e₀).ι u ▸ j⟩)

def Divided {Ω : Type} [OpField Ω] {ψ : U.F →ₒ Ω} (Γ : Standard Λ.exchange ψ (h.baseComparison₂ U Λ dom).reserved) (ε : ℝ) (C : ℕ) : Prop := ∀ ⦃s : ℕ⦄, 0 < s → ∀ ⦃x⦄ ⦃y : I → Op M.Ω⦄, Lies rowsᶜ x →
  (M.tame z count apart).ι x = UltraPower.mk tripleUltrafilter y → (∀ᶠ j in tripleUltrafilter, Spanned M.k E.σ s ![y j]) → IsFrac (Sites.level Γ Φ (C * s)) ε x

set_option maxHeartbeats 600000 in
theorem isFrac {C s : ℕ} (div : Divides H₀ A ε C) (pos : 0 < s) {x} {y : I → Op M.Ω} (off : Lies rowsᶜ x) (e : (M.tame z count apart).ι x = UltraPower.mk tripleUltrafilter y)
    (small : ∀ᶠ j in tripleUltrafilter, Spanned M.k E.σ s ![y j]) : IsFrac (Sites.level Γ.1 Φ (C * s)) ε x := fun T few => by
  classical
  obtain ⟨n, m⟩ := Γ.base.units
  have rows' := count.mono Set.subset_union_left
  obtain ⟨V, a, b, t, mem, near⟩ := div (f.under Y) n m s pos E.generic small _ (few.union rows')
  have entry (c) (i : c ∈ [a, b]) (g : 𝔖) (l : ∀ᶠ j in tripleUltrafilter, Lies rowsᶜ (g • c j)) : ∃ w ∈ Sites.level Γ.1 Φ (C * s), (M.tame z count apart).ι w = g • UltraPower.mk tripleUltrafilter c := by
    obtain ⟨w, e⟩ := (range_graph_iff (M.hosts.isGeneric.whole tripleUltrafilter).incl (y := ultraproductOpHom tripleUltrafilter c)).1 ((SubField.range_incl _).ge (M.hosts.isGeneric.inner_le F _ (E.seqs_eq.le (mem c i).1)))
    replace e : (M.tame z count apart).ι (g • w) = g • UltraPower.mk tripleUltrafilter c := (OpHom.map_smul' ..).trans (congrArg _ ((congrArg (toUltra tripleUltrafilter) e).trans (toUltra_ultraproductOpHom ..)))
    have : Nonempty {u : U.F // Lies (h.outer U Λ dom (M := M) z count apart inf) u} := ⟨0, .of_fixed smul_zero⟩
    obtain ⟨u, k⟩ := Eventually.choice (r := fun j (u : {u : U.F // Lies (h.outer U Λ dom (M := M) z count apart inf) u}) =>
        placed (B := M.ground z count apart) E.ψ (h.placing U Λ dom (C := M.ground z count apart) inf).J u.1 = g • c j ∧ ∃ γ : 𝔖, γ • u.1 ∈ span Y.Cᵐᵒᵖ (U.change.hom '' V j)) <|
      (l.and (mem c i).2).mono fun j ⟨l, γ, m⟩ =>
        let ⟨u, a, b, c⟩ := E.exists_pull (h.placing U Λ dom (C := M.ground z count apart) inf).onto (V := V j) (g := γ * g⁻¹) l (by rwa [mul_smul, inv_smul_smul]); ⟨⟨u, b⟩, a, c⟩
    refine ⟨_, mem_level Φ Γ (u := (u ·)) (fun N v => ?_) (u · |>.2) (e.trans (.trans ((UltraPower.smul_mk ..).trans (UltraPower.mk_congr _ (k.mono fun _ k => k.1.symm)))
      (limHom_mk (placed (B := M.ground z count apart) E.ψ _) (u · |>.1)).symm)), e⟩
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

end FormsAsCovers.Summit.Prime.Yoneda.IsBase
