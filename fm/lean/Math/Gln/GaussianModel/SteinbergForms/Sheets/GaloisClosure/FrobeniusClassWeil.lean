import Gln.GaussianModel.SteinbergForms.Sheets.GaloisClosure.Defs
import Gln.GaussianModel.SteinbergForms.Sheets.Valuations.RankPreservation
import Gln.GaussianModel.SteinbergForms.Legs.WeilGroups

noncomputable section

namespace SteinbergForms.Sheets
open GaussianFoundations GaussianFoundations.Galois GaussianFoundations.Integers Maass RankTwoForms ValuedField Filter Topology SteinbergRankThree
open SteinbergRankThree.Constants (Enlargement)

namespace Sheet
variable [SteinbergRankThree.Datum] {L k E K : Lin} [World L] [Tensor k] [Complete k] [Tensor E] {Θ : GaussianFoundations.Integers.Theta L} {Z Z' : GaussianFoundations.Flow}
  {N : GaussianFoundations.Integers.Cover Θ Z} {M : GaussianFoundations.Integers.Cover Θ Z'} {σ : Scale} [Tensor K] [ValuedField K] [AdicField σ K] {𝒦 : Ultrafilter ℕ}
  {e : Maass.PPoint N.field K} {φ : Z} (s : Sheet N e φ 𝒦) {Λ A ι : Type} [Finite ι]

theorem act_conj (γ : Z) (n : ℤ) {X : L.Sub ι} (m : N.field X) : N.act γ (N.act ((γ * φ * γ⁻¹) ^ n) X) = N.act (φ ^ n) (N.act γ X) := by simp [m]

def twist (γ : Z) : Sheet N (e.comp (N.act γ).toPPoint fun _ _ _ => N.act.mem γ) (γ * φ * γ⁻¹) 𝒦 where
  leg F := (s.leg F).comp (N.act γ) fun _ _ _ => N.act.mem γ
  mem F _ _ _ m := s.mem F (N.act.mem γ m)
  transport t m := s.transport t (N.act.mem γ m)
  type F _ _ _ Y m := (s.type F Y (N.act.mem γ m)).congr fun n => congrArg (fun X => rk (Y ⊓ e X)) (by simp [m])
  smul k m := (s.smul k (N.act.mem γ m)).trans (congrArg (s.leg _ ·) (act_conj γ _ m).symm)
  near m := s.near (N.act.mem γ m)
  order Y m := s.order Y (N.act.mem γ m)

variable {s}

theorem Follows.twist {ρ : Λ → Λ} {c : Λ → SteinbergForms.Theta.Family K A} {x} (h : s.Follows ρ c x) (γ) : (s.twist γ).Follows ρ c x :=
  ⟨fun F T _ _ m Y _ mem => (h.tendsto F T m Y fun a => N.act.mem γ (mem a)).congr fun n =>
    congrArg _ (funext fun a => congrArg (fun X => (Y a ⊓ e X).map (m a)) (by simp [mem a])), h.near⟩

@[simps] def Below.twist {𝓔 : Enlargement M k E} (B : s.Below 𝓔) (γ : Z') : (s.twist (B.f γ)).Below 𝓔 :=
  ⟨by simp [B.pos], B.f, B.restricts, B.j, B.ξ.comp (M.act γ) fun _ _ _ => M.act.mem γ, fun _ _ _ n => (congrArg (B.ξ ·) (M.act.const γ n)).trans (B.point n),
    fun _ _ _ m => (B.first (N.act.mem _ m)).trans (congrArg (fun X => B.j (B.ξ X)) (B.restricts.act_eq γ m))⟩

@[simps] def Below.Branch.shift {𝓔 : Enlargement M k E} {B : s.Below 𝓔} {P : Power K 𝒦} {F F' : Fibre P} (b : B.Branch F) {c : ℚ_[ℓ]} (h : F'.pt = c • F.pt) {z : Z'}
    (lift : B.f z = φ ^ c.valuation) : B.Branch F' :=
  ⟨b.V, b.emb.comp (𝓔.act z), fun Y => by rw [SitedFieldEmbedding.comp_apply, 𝓔.act_const, b.const], fun m => by
    rw [SitedFieldEmbedding.comp_apply, 𝓔.act_original _ (B.restricts.le m), ← B.restricts.act_eq _ m, lift, b.old (N.act.mem _ m), s.smul h m]⟩

end Sheet

variable {O : Origin} {Z Z' : GaussianFoundations.Flow} {N : GaussianFoundations.Integers.Cover O.codes.Θ Z}

theorem _root_.SteinbergForms.GroundField.leg_restrict [SteinbergRankThree.Datum] {S : O.Stretch} {𝒱} (𝔊 : GroundField S 𝒱) {M : GaussianFoundations.Integers.Cover O.codes.Θ Z'} {f : Z'.Hom Z}
    (r : Maass.Legs.Restricts M N f.1) {ι : Type} [Finite ι] {X : O.L.Sub ι} (m : N.field X) : 𝔊.leg N X = 𝔊.leg M X := by
  have := S.stretches M (r.le m)
  simp only [← r.act_eq _ m, show ∀ t, f.1 (Z'.real t) = Z.real t from f.map_real'] at this
  exact congrArg (𝔊.point ·) ((S.stretches N m).unique this)

variable [Sheaves O.L] [Places O.L] (C : TrueCover O)

theorem exists_artin {f} (r : Maass.Legs.Restricts C.N N f) (lie : Z.Lie) {F : Type} [Field F] [NumberField F] (i : F →+* Motives.Qbar) {m : ℕ} (n : m ≠ 0) :
    ∃ Q, (∀ᶠ x in GaussianFoundations.Integers.likely O.codes.Θ.primes, Q x) ∧ ∀ p 𝔭, Ideles.pnorm 𝔭 = p.1 → ∀ φ ∈ frobeniusAt N i Q p 𝔭,
      ∃ z, f z = φ ∧ ∃ u ∈ Ideles.U F m, (z, Ideles.primeClass 𝔭 * u) ∈ (C.W.artin i).rel := by
  refine ⟨_, ((C.isTrue i).frobenius n).and (C.N.exists_period.and (LanglandsGroupTheory.likely_unramified N lie)), fun p 𝔭 e φ mem => ?_⟩
  have c := (((isCompact_range (continuous_subtype_val (p := (· ∈ C.Z.ker)))).image (continuous_const_mul (C.Z.real (Real.log p)))).prod
    ((Ideles.isCompact_U (K := F) (N := m)).image (continuous_const_mul (Ideles.primeClass 𝔭)))).inter_right (C.W.artin i).closed
  obtain ⟨⟨z, _⟩, ⟨⟨-, u, k, rfl⟩, rel⟩, eq⟩ := Set.mem_of_mem_of_subset mem <| (c.image (f.continuous.comp continuous_fst)).isClosed.closure_subset_iff.2 <| by
    rintro w ⟨v, ⟨law, ⟨z, per, pos⟩, unr⟩, sel, per', pos'⟩
    obtain ⟨u, k, rel⟩ := law 𝔭 sel z per (e ▸ pos)
    refine ⟨(z, _), ⟨⟨⟨C.Z.phase z, ⟨⟨_, by simp⟩, rfl⟩, pos ▸ C.Z.real_mul_phase z⟩, u, k, rfl⟩, rel⟩, inv_mul_eq_one.1 (unr _ (mul_mem (inv_mem ?_) per') ?_)⟩
    · exact fun _ _ X x => (congrArg (Places.val v ·) (r.act_eq z x)).trans (per _ _ (r.le x))
    · simp [r.pos_eq, pos, pos']
  exact ⟨z, eq, u, k, rel⟩

end SteinbergForms.Sheets
