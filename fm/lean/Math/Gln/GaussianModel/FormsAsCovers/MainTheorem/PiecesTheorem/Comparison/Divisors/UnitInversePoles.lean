import Gln.GaussianModel.FormsAsCovers.MainTheorem.PiecesTheorem.Comparison.Boxes.LongBoxLattice
import Gln.GaussianModel.FormsAsCovers.MainTheorem.PiecesTheorem.Matrices.ConcreteModel.FactorFlows

set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace FormsAsCovers.Summit.Prime.Yoneda
open GaussianFoundations GaussianFoundations.Galois GaussianFoundations.Laurent QuaternionForms Grand Grand.Variety Filter Topology Powers FormsAsCovers.Near FormsAsCovers.Near.Diagonal Model Model.Over
open Grand.Limit (Divisors)
open Grand.Volume (Exact ofMap)
open OpHom (ofFEmb)
open scoped Grand.Volume

variable {L L₂ Ω : Lin} [World L] [Arith L] {F : CoverField L} [Closed.IsCover F] {x : ℕ → InvertibleMatrixClass F.Sq} [World L₂] [Sheaves L₂] [Places L₂] [Tensor Ω] [Complete Ω] [Products Ω]
  {𝓡 : Integers.Realisation (absolute L) L₂} {k : SubField Ω} [Exact k] [Wild k] {σ : SitedFieldEmbedding (CoverField.closure L).Sq Ω} {hosts : ContainsCurveConstants 𝓡 k σ} {G : Type} [Group G] [TopologicalSpace G]
  [IsTopologicalGroup G] [CompactSpace G] [T2Space G] {z : Zone (Weil L) G} {P : Type} {d : ℕ}

theorem _root_.FormsAsCovers.Summit.Prime.ContainsCurveConstants.Kills.inv {ρ} (kills : hosts.Kills (z := z) ρ x) {ε} (pos : 0 < ε) {θ : (Op Ω)ˣ} (m₁ : θ.1 ∈ (hosts.banded z).ring)
    (m₂ : θ⁻¹.1 ∈ (hosts.banded z).ring) : ∀ᶠ l in atTop, ∀ a, matrixClass a = (x l)⁻¹ →
      ∃ t g : (hosts.banded z).ring, θ * ofFEmb (turned F σ) (ofMap a.1) * θ⁻¹.1 * t = g ∧ 1 - ε ≤ ‖ρ g‖ ∧ ‖ρ t‖ ≤ ε := (kills.rep pos).mono fun l terms a inv => by
  specialize terms a⁻¹ (by rw [matrixClass_inv, inv, inv_inv])
  have cancel := congrArg (ofFEmb (turned F σ)) (ofAuto_mul_inv a)
  rw [map_mul, map_one] at cancel
  clear kills
  generalize ofFEmb (turned F σ) (ofMap a.1) = b, ofFEmb (turned F σ) (ofMap a⁻¹.1) = c at terms cancel
  generalize (hosts.banded z).ring = A at ρ m₁ m₂ terms
  obtain ⟨q, g, t, e, one, small⟩ := terms
  let o : Aˣ := ⟨⟨_, m₁⟩, ⟨_, m₂⟩, Subtype.ext θ.mul_inv, Subtype.ext θ.inv_mul⟩
  have le (o : Aˣ) (a) : ‖ρ (o.1 * a * o⁻¹.1)‖ ≤ ‖ρ a‖ := by rw [map_mul, map_mul]; exact (Laurent.rank_mul_le_left ..).trans (Laurent.rank_mul_le_right ..)
  refine ⟨o.1 * t * o⁻¹.1, o.1 * g * o⁻¹.1, ?_, le_trans (b := ‖ρ g‖) ?_ (by simpa [mul_assoc] using le o⁻¹ (o.1 * g * o⁻¹.1)), (le o t).trans small⟩
  · change _ * (θ.1 * t.1 * θ⁻¹.1) = θ.1 * g.1 * θ⁻¹.1
    simp only [← e, mul_assoc, θ.inv_mul_cancel_left]; rw [← mul_assoc b, cancel, one_mul]
  have := congrArg (‖ρ ·‖) one |>.ge
  simp only [_root_.map_one, norm_one, map_sub, map_mul] at this; grw [norm_sub_le, Laurent.rank_mul_le_right] at this; linarith

theorem Host.hasPoles {R : Type} [OpField R] [Divisors P] {X : Model P d} {Y : X.Over} {H : (convex P).Convex} [Consts Y.C R] [Serves Y.C R] {S : Exchange Y.C R} {T : NearSectionPair H S}
    {rows shared : Set Site} {count : (rows ∪ shared).Countable} {apart : Disjoint rows shared} {A : ((hosts.banded z).ground count apart).Tame tripleUltrafilter} (h : Host A S.toTwin)
    (p : Placing _ T) {m n} {ζ : X.E n} {w D} (kills : hosts.Kills ((hosts.banded z).box m).ρ x) (mats : T.AreMatrices ζ w)
    (same : ∀ l, ∃ a, matrixClass a = (x l)⁻¹ ∧ h.ψ (Bunch.incl (w l)) = ofFEmb (turned F σ) (ofMap a.1)) (le : ∀ v, X.val n v ζ ≤ D v) (c) : (h.sites p).HasPoles c m D := by
  obtain ⟨θ, m₁, m₂, conj⟩ := h.exists_conj (T.free.trans p.J) w
  refine mats.hasPoles (N := h.sites p) (ψ := fun x => placed h.ψ p.J (QuaternionForms.move T.free x)) (fun _ => (limHom_move ..).trans (limHom_mk ..))
    (fun ε pos => ((kills.inv pos (Ground.le _ m₁) (Ground.le _ m₂)).filter_mono Nat.hyperfilter_le_atTop).mono fun l terms => ?_) le c
  obtain ⟨a, inv, eq⟩ := same l
  obtain ⟨t, g, e, large, small⟩ := terms a inv
  have val : placed h.ψ p.J (QuaternionForms.move T.free (w l)) * t.1 = g.1 :=
    (congrArg (· * t.1) ((congrArg (h.ψ <| Bunch.of ·) (move_trans ..)).trans ((conj l).symm.trans (congrArg (θ.1 * · * θ⁻¹.1) eq)))).trans e
  refine ⟨t.1, t.2, ?_⟩
  rw [val, Banded.ground_depth, Banded.ground_depth]; exact ⟨g.2, large, small⟩

set_option maxHeartbeats 400000 in
theorem IsBase.exists_poles [FormsAsCovers.Graph.Meets d P] {W : Counted P} {𝓣 : F.Two} {S} {B : Diagonal.Base 𝓣 S} {H₀ : W.Holds 𝓣} {H : Marked F W} {A χ ρ} (h : IsBase H B A)
    (scales : H.Scales H₀ ρ) (fixes : ∀ s, Fixes B s) (absorbs : Absorbs (marked H₀) A χ x⁻¹) {P' : Type} [Divisors P'] {d'} {X : Model P' d'} {pull} {f : A.model.Lower X pull}
    {Y : X.Over} (U : ConstantCompositum (toFn H f Y)) (Λ : (thin U.change B).Layout) {K₀ : (convex P).Convex} (low : ∀ v, poles H v ∈ Deg K₀) {M : (f.under Y).Mod K₀}
    {flat : Flat fun _ => M} (R : (h.baseComparison U Λ low).Trivial flat) (even : (h.baseComparison U Λ low).IsEven flat) {K : (convex P').Convex} (dom : ∀ v, pull (poles H v) ∈ Deg K) :
    ∃ (n : ℕ) (ζ : X.E n), (X.val n · ζ) = pull (W.val · χ) ∧ (∃ y, (h.baseComparison₂ U Λ dom).IsMonomial ζ y) ∧
      ∀ {rows shared : Set Site} {count : (rows ∪ shared).Countable} {apart : Disjoint rows shared} {𝓐 : ((hosts.banded z).ground count apart).Tame tripleUltrafilter}
        (host : Host 𝓐 Λ.exchange.toTwin) (p : Placing _ (h.baseComparison₂ U Λ dom)) {m D},
        (∀ a, host.ψ (Bunch.incl (U.hom a)) = ofFEmb ((σ.comp (Closed.toClosure F)).comp (turn F (.log (ρ 0)) (.log (ρ 1)))) a) → pull (W.val · χ) ≤ D →
          hosts.Kills ((hosts.banded z).box m).ρ x → ∀ c, (host.sites p).HasPoles c m D := by
  have ⟨n, mem, _⟩ := absorbs
  have mats := h.areMatrices U Λ low dom (h.lowMatrices U Λ low R even (absorbs.hasMatrices scales fixes) mem)
  obtain ⟨_, -, mono⟩ := mats (.of_forall fun _ => trivial)
  refine ⟨n, _, f.val n ⟨χ, mem⟩, ⟨_, mono⟩, fun host p m D same le kills => host.hasPoles p kills mats (fun l => ⟨(x⁻¹ l).rep, InvertibleMatrixClass.matrixClass_rep _, (same _).trans ?_⟩)
    ((f.val n ⟨χ, mem⟩).trans_le le)⟩
  generalize ofMap (x⁻¹ l).rep.1 = a; exact Op.graph_inj.1 (by simp)

end FormsAsCovers.Summit.Prime.Yoneda
