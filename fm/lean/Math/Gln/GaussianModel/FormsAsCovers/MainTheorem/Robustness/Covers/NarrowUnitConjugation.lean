import Gln.GaussianModel.FormsAsCovers.MainTheorem.Robustness.Covers.GradingTwist
import Gln.GaussianModel.FormsAsCovers.MainTheorem.Robustness.Covers.GroundRingLattices
import Gln.GaussianModel.FormsAsCovers.MainTheorem.Diagonal.ShtukaModels.CompositumExtension

noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace FormsAsCovers.Summit.Robustness.Covers
open CategoryTheory GaussianFoundations QuaternionForms Grand Grand.Variety Grand.Limit RamanujanBound Ram Filter Topology Summit.Model Summit.Model.Over Tests.Filtration MulOpposite
open GaussianFoundations.Laurent hiding reach
open Summit.Transport (Dom IsAmple cost thinAt Rounding ground)
open Summit.Transport (Rating Twist Shifts slight hasBasis_slight tendsto_slight along' slight_along' norm_along' along'_mul)
open Diagonal.PartialClassEmbedding (groundFn)
open scoped ENNReal
local notation "I" => ℕ × ℕ × ℕ

variable {P : Type} [Divisors P] {d : ℕ} {X : Summit.Model P d} {Y : X.Over}

variable (X) in
structure HomogeneouslyGeneratedBase (𝓐 : Set X.F) extends Rating X where
  F : Type
  [opField : OpField F]
  ι : F →ₒ X.F
  consts (c : X.k) : emb X.k X.F c ∈ Set.range ι
  unit : E → ℕ → X.F
  isUnit (φ j) : IsUnit (unit φ j)
  narrow (φ) : Tendsto (X.self.embed <| unit φ ·) late (X.self.nearby 0)
  pair (φ j) : unit φ j * unit (-φ) j ∈ Set.range ι
  copy (J) {f w} : Has f w → Has (QuaternionForms.move J f) w
  le : 𝓐 ⊆ Diagonal.True.field {f | ∃ w, Has f w ∧ ∀ φ j, ev f * od (od (unit (w + φ) j * unit (-φ) j)) ∈ Set.range ι}

attribute [instance] HomogeneouslyGeneratedBase.opField

def onEven (J : Site ↪ Site) : Site ↪ Site := ⟨Function.extend TestsBoundedBy.even (J.trans TestsBoundedBy.even) id, fun a b e => by
  have this (s) : (∃ t, TestsBoundedBy.even t = s) ∨ ¬∃ t, TestsBoundedBy.even t = s := em _
  obtain ⟨a, rfl⟩ | x := this a <;> obtain ⟨b, rfl⟩ | y := this b <;> simp_all [TestsBoundedBy.even.injective.extend_apply, Function.extend_apply', eq_comm]⟩

theorem onEven_even (J s) : onEven J (TestsBoundedBy.even s) = TestsBoundedBy.even (J s) := TestsBoundedBy.even.injective.extend_apply ..

theorem move_onEven {F : Type} [OpField F] (J) (f : F) : moveHom (onEven J) (ev f) = ev (QuaternionForms.move J f) ∧ moveHom (onEven J) (od f) = od f :=
  ⟨(Transport.move_trans ..).trans (.trans (congrArg (QuaternionForms.move · f) (show TestsBoundedBy.even.trans (onEven J) = J.trans TestsBoundedBy.even from Function.Embedding.ext (onEven_even J))) (Transport.move_trans ..).symm),
    (Transport.move_trans ..).trans (congrArg (QuaternionForms.move · f) (Function.Embedding.ext fun s => Function.extend_apply' _ _ _ (disjoint_halves.notMem_of_mem_right ⟨s, rfl⟩)))⟩

def twistHom (T : Twist Y) : X.F →+* Y.flat.F := T.ψ.comp T.change.hom.toRingHom

def Conj (T : Twist Y) (D : ℕ → Y.Fn) (f : X.F) (z : ℕ → X.F) : Prop :=
  UltraPower.mk late (Transport.ground Y <| z ·) * .mk late D = .mk late D * twistHom T f

set_option maxHeartbeats 800000 in
theorem HomogeneouslyGeneratedBase.exists_twist {𝓐} (U : HomogeneouslyGeneratedBase X 𝓐) (Y : X.Over) : ∃ (T₀ : Twist X.self) (Z : Shifts Y.C U.E) (T : U.Twisted Z) (D : ℕ → X.self.Fn), Tendsto D late (slight X.self) ∧
    (∀ f, U.Has f 0 → Conj T.toTwist (groundFn Y <| D ·) f fun _ => ev f) ∧
    ∀ J, ∀ f ∈ 𝓐, ∃ z : ℕ → U.F, Conj T₀ D f (U.ι <| z ·) ∧ Conj T.toTwist (groundFn Y <| D ·) (QuaternionForms.move J f) fun j => QuaternionForms.move (onEven J) (U.ι (z j)) := by
  have Z := Classical.arbitrary (Shifts X.k U.E)
  have := fun j => (Z.nonempty j).to_subtype
  let on (Y : X.Over) : Shifts Y.C U.E := { Z with κ := fun j => Y.full.change.j.toRingHom.comp (ev.comp (Z.κ j)) }
  have T (Y) := Classical.arbitrary (U.Twisted (on Y))
  let k j := (emb X.self.C X.self.Fn).toRingHom.comp (od.comp ((on X.self).κ j))
  have const (Y : X.Over) (j m) : emb Y.C Y.Fn (od ((on Y).κ j m)) = Transport.ground Y (od (ev (emb X.k X.F (Z.κ j m)))) := by
    rw [← map_ev, ← map_oddEmbedding (emb X.k X.F)]; exact (congrArg _ (map_oddEmbedding Y.full.change.j _).symm).trans (Y.full.change.const _).symm
  let u φ j := X.self.embed (od (od (U.unit φ j)))
  have comm (j m φ i) : Commute (k j m) (u φ i) := (const X.self j m ▸ ((commute_evenEmbedding_oddEmbedding ..).map od).map X.self.embed : Commute (emb X.self.C X.self.Fn _) _)
  have apart (j m f) : Commute (k j m) (ev f) := (map_oddEmbedding (emb X.self.C X.self.Fn) _ ▸ (commute_evenEmbedding_oddEmbedding f _).symm : Commute (emb X.self.C X.self.Fn (od _)) _)
  have rank (φ j) : ‖u φ j‖ = 1 := isUnit_iff_rank.1 ((((U.isUnit φ j).map od).map od).map _)
  choose ν small using fun j : ℕ => (hasBasis_slight.tendsto_right_iff.1 (slight_along' (Y := X.self) (od.comp ((on X.self).κ j)) (u := fun i a => u a.1 i) (fun _ _ _ => comm ..)
    fun a => tendsto_slight.2 ⟨by simpa only [u, map_oddEmbedding] using! (nearby_move TestsBoundedBy.odd 0).comp ((nearby_move TestsBoundedBy.odd 0).comp (U.narrow a.1)), by simp [rank]⟩) _
      (Nat.one_div_pos_of_nat (n := j))).exists
  let D (s : U.E → U.E) j := along' (k j) fun a => u (s a.1) (ν j)
  have unit (s) : IsUnit (UltraPower.mk late (D s)) := (Pi.isUnit_iff.2 fun j => isUnit_iff_rank.2 <| by
    simpa [rank, on, (Z.nonempty j).ne_empty] using norm_along' (k j) (u := fun a => u (s a.1) (ν j)) fun _ _ => comm ..).map _
  let ι := (UltraPower.map late (X.self.embed.comp U.ι)).toRingHom
  let ψ := twistHom (T X.self).toTwist
  have mem {f w} (has : U.Has f w) (h : ∀ φ j, ev f * od (od (U.unit (w + φ) j * U.unit (-φ) j)) ∈ Set.range U.ι) : .mk late (D id) * ψ f * .mk late (D (-·)) ∈ ι.range := by
    suffices h : ∀ j, D id j * (ev (X.self.embed f) * k j (Transport.Toeplitz.slide _ w)) * D (-·) j ∈ (X.self.embed.comp U.ι).toRingHom.range by
      choose z e using h
      exact ⟨.mk late z, (UltraPower.map_mk ..).trans (by rw [show ψ f = _ from ((T X.self).has has).terms, ← map_mul, ← map_mul]; exact congrArg _ (funext e))⟩
    refine fun j => along'_mul (k j) (fun _ _ => comm ..) (fun _ _ => comm ..) (apart j · _) _ ▸ sum_mem fun a _ => sum_mem fun b _ => ?_
    by_cases e : w + b.1 = a.1
    · obtain ⟨⟨x, h⟩, y, l⟩ := And.intro (h b (ν j)) (U.consts (Z.κ j (.single a b (Transport.Toeplitz.slide _ w a b))))
      refine mul_mem ⟨x, (congrArg X.self.embed (h.trans ?_)).trans ((map_mul ..).trans (congrArg (· * _) ((map_mul ..).trans (congrArg _ (map_ev X.self.embed f)))))⟩
        ⟨od (ev y), .trans (congrArg X.self.embed (by rw [← l, ← map_ev, ← map_oddEmbedding]; rfl)) (const X.self ..).symm⟩
      rw [map_mul, map_mul, ← mul_assoc, (commute_evenEmbedding_oddEmbedding ..).eq, e]; rfl
    simp [Transport.Toeplitz.slide, e]
  have one := mem (map_one (emb X.k X.F) ▸ U.const 1) fun φ j => let ⟨x, e⟩ := U.pair φ j; ⟨od (od x), by simp [← e, map_oddEmbedding]⟩
  rw [map_one, mul_one] at one
  let up J := Transport.ultraMap (pullFn Y (onEven J)) (norm_hom _)
  have fixed (J f) : pullFn Y (onEven J) (Transport.ground X.self f) = Transport.ground Y (moveHom (onEven J) f) := (congrArg (QuaternionForms.move (onEven J)) (groundFn_embed Y f)).trans (Transport.hom_move ..).symm
  have same (J) {f} (m : f ∈ Diagonal.True.field {f | ∃ w, U.Has f w}) : up J (ψ f) = twistHom (T Y).toTwist (QuaternionForms.move J f) :=
    Diagonal.True.field_le (s := {f | ∃ w, U.Has f w}) (Diagonal.True.isSub_eq ((up J).comp ψ) ((twistHom (T Y).toTwist).comp (moveHom J))) (fun f ⟨w, h⟩ =>
      (congrArg (up J) ((T X.self).has h).terms).trans (((Transport.ultraMap_mk ..).trans (congrArg _ (funext fun _ => by
        rw [const, const, ← map_ev (Transport.ground X.self), ← map_ev (Transport.ground Y), ← map_mul, ← map_mul, fixed, map_mul (moveHom _), (move_onEven ..).1, (move_onEven ..).2]))).trans
          ((T Y).has (U.copy J h)).terms.symm)) m
  have odd (J j) : pullFn Y (onEven J) (D id j) = groundFn Y (D id j) := by
    obtain ⟨x, e⟩ : D id j ∈ (od : X.self.Fn →+* _).range :=
      sum_mem fun a _ => mul_mem ⟨_, (map_oddEmbedding (emb X.self.C X.self.Fn) _).symm⟩ ⟨_, (map_oddEmbedding X.self.embed _).symm⟩
    change moveHom _ (groundFn Y _) = _
    rw [← e, map_oddEmbedding, (move_onEven ..).2]
  have lift (J) {f z} (m : f ∈ Diagonal.True.field {f | ∃ w, U.Has f w}) (h : Conj (T X.self).toTwist (D id) f z) :
      Conj (T Y).toTwist (groundFn Y <| D id ·) (QuaternionForms.move J f) fun j => moveHom (onEven J) (z j) := by
    replace h := congrArg (up J) h
    rw [map_mul, map_mul, show up J (twistHom _ f) = _ from same J m] at h
    simpa only [up, Transport.ultraMap_mk, odd, fixed] using! h
  refine ⟨(T X.self).toTwist, _, T Y, D id, hasBasis_slight.tendsto_right_iff.2 fun ε z => ((tendsto_one_div_add_atTop_nhds_zero_nat.mono_left
    Nat.hyperfilter_le_atTop).eventually_le_const z).mono fun j => (small j).mono, fun f h => ?_, fun J f m => ?_⟩
  · suffices k : Conj (T X.self).toTwist (D id) f fun _ => Variety.ev f by
      simpa only [(move_onEven _ f).1, Transport.move_id] using lift (.refl _) (Diagonal.True.subset_field {f | ∃ w, U.Has f w} ⟨0, h⟩) k
    rw [Conj, show twistHom _ f = _ from (T X.self).has h, show (on X.self).op 0 = 1 from (on X.self).char.map_zero_eq_one, map_one, map_one, mul_one,
      show Variety.ev _ = _ from Transport.move_flat TestsBoundedBy.even f, ← map_mul, ← map_mul]
    refine congrArg _ (funext fun j => (congrArg (· * _) (map_ev _ f)).trans (Commute.sum_right _ _ _ fun a _ => (apart ..).symm.mul_right ?_).eq)
    simp only [u, map_oddEmbedding]; exact commute_evenEmbedding_oddEmbedding ..
  let θ := (unit id).unit
  obtain ⟨z, e⟩ := Diagonal.True.field_le ((Diagonal.True.isSub_range ι).comap ((MulSemiringAction.toRingHom _ _ (ConjAct.toConjAct θ)).comp ψ)) (fun f k => by
    obtain ⟨w, has, h⟩ := k
    have := mul_mem (mem has h) ((Diagonal.True.isSub_range ι).inv (u := θ * (unit (-·)).unit) one)
    rwa [mul_inv_rev, Units.val_mul, mul_assoc, ← mul_assoc (UltraPower.mk late (D (-·))), IsUnit.mul_val_inv, one_mul] at this) (U.le m)
  obtain ⟨z, rfl⟩ := UltraPower.mk_surjective late z
  have h : Conj (T X.self).toTwist (D id) f (U.ι <| z ·) := (Units.eq_mul_inv_iff_mul_eq θ).1 ((UltraPower.map_mk (X.self.embed.comp U.ι) z).symm.trans e)
  exact ⟨z, h, lift J (Diagonal.True.field_mono (fun _ => .imp fun _ => And.left) (U.le m)) h⟩

end FormsAsCovers.Summit.Robustness.Covers
