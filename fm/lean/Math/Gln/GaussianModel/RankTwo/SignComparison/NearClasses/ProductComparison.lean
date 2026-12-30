import Gln.GaussianModel.RankTwo.SignComparison.NearClasses.Series
import Gln.GaussianModel.RankTwo.SignComparison.Defs

noncomputable section
namespace RankTwoForms.Same.Near
open GaussianFoundations GaussianFoundations.Galois Maass Planes Points Descent Filter Lift.Near Real
open scoped RealInnerProductSpace

variable {τ : Scale} {L Ω : Lin} [World L] [Sheaves L] [Places L] {W : AllFields τ L} {Θ : Integers.Theta L} {Q : Square Θ} [Tensor Ω] [Complete Ω]
  {S : GenericSurface Ω} {Y : Coordinate W} (R : S.Realises Y) {φ : Lattices.Lat → ℝ} {ξ : LogLeg}

abbrev View.mirrored (ξ : LogLeg) : View R (.id L S) ξ where
  twist := (Symmetry.act S (.ofLegs (.exp ξ) 1)).const.comp (Symmetry.mirror S).const
  Q good := good.mirrored (.exp ξ) 1
  μ m := m.mirror * Member.ofLegs (.exp ξ) 1
  steady {F f} _ _ _ p _ := F.sample_steady (R := R) (f := f) p _
  mean _ _ _ := by simp only [Quadrics.above, Symmetry.act_member, Symmetry.mirror_member, Set.preimage_preimage]
  const := by simp
  member _ := rfl

variable (Θ) in
abbrev View.scaled {s w : Leg} (k : .exp ξ * s = w) : View R (.turn Θ S s) ξ :=
  haveI e : Member.ofLegs 1 (.exp ξ) * .ofLegs s s = .ofLegs s w := by ext : 1 <;> simp [funext_iff, Fin.forall_fin_two, k]
  { twist := (Symmetry.act S (.ofLegs s w)).const
    Q good := good.scaled s w
    μ m := m * Member.ofLegs s w
    steady {F f} _ _ _ p _ := F.sample_steady (R := R) (f := f) p _
    mean _ _ _ := rfl
    const := by simp [← e, S.mirror_act, S.mirror_mirror, S.act.mul_apply]
    member := by simp [← e, mul_assoc] }

variable {R} {𝒥 : Series L S} {𝓔 𝓔' : End L S} {F F' : Far W} {f : SitedFieldEmbedding S.const.lin F.K} {f' : SitedFieldEmbedding S.const.lin F'.K}

theorem Thrice.exists_near (h : Thrice F (𝒥.Gives R φ 𝓔)) (fn : ∀ a n, Q.IsFn₂ (𝓔.op (𝒥.J a n))) (v : View R 𝓔 ξ) (good : F.IsGood R f) :
    ∃ η, NearAt φ (v.shallow good) η ∧ ∀ (V : ValuedPow (hyperfilter ℕ) 1 F.K) {E N : Coeff S} (e : E.Hom (v.shallow good).coeff) (j : E.Hom N) (σ : SitedFieldEmbedding N.k V.K) y,
      σ.comp j.emb = (V.diag one_pos).comp e.emb → (∀ a, σ (y a) = V.lim fun n => F.limit.lim fun i => 𝓔.op (𝒥.J a n) (F.p i).frob) →
        ∀ ν, ⟪e.prim ν, η⟫ = ⟪j.prim ν, 𝒥.η ξ N y⟫ := by
  obtain ⟨c, ⟨-, h⟩, k⟩ := h
  let z a := F.limit.lim fun i => 𝓔.op (𝒥.J a (c i)) (F.p i).frob
  have one (X) : (v.shallow good).coeff.id.prim X = X := (v.shallow good).coeff.id.prim.injective (Coeff.Hom.prim_comp ..).symm
  refine ⟨_, one _ ▸ h v good _ (Coeff.id _) z fun _ => rfl, fun V E N e j σ y comm eq ν => ?_⟩
  obtain ⟨⟨⟨g, good'⟩, slow⟩, -, first⟩ := k V
  obtain rfl : g = (V.diag one_pos).comp f := (Far.embeds_iff.1 good'.embeds).unique
    ⟨fun b => by rw [lim_iterate, ← V.diag_apply one_pos, ← good.embeds.base b]; rfl,
      fun g m e => by rw [Far.member, lim_iterate]; exact (congrArg (V.diag one_pos ·) (good.embeds.value g m e)).trans (V.diag_apply ..)⟩
  let d : (v.shallow good).coeff.Hom (v.shallow good').coeff := ⟨V.diag one_pos, rfl⟩
  let s : N.Hom (v.shallow good').coeff := ⟨σ, (congrArg σ.comp j.comm).symm.trans ((congrArg (·.comp E.f) comm).trans (congrArg (V.diag one_pos).comp e.comm))⟩
  have lim a (c : ℕ × F.I → ℕ) := (@lim_iterate _ _ _ _ _ _ _ _ F V _ (hasLim_of_isFn (fn a) c fun i => (F.p i.2).frob)).symm
  have same := (slow v good' _ d z fun a => (V.diag_apply one_pos (z a)).trans (lim a (c ·.2))).unique (first v good' N s y fun a => (eq a).trans (lim a Prod.fst))
  rw [← d.prim.inner_map_map, same, ← s.prim.inner_map_map (j.prim ν), ← d.prim_comp, ← s.prim_comp, show s.comp j = d.comp e from Coeff.Hom.ext comm]

theorem Thrice.inner_eq (h : Thrice F (𝒥.Gives R φ 𝓔)) (h' : Thrice F' (𝒥.Gives R φ 𝓔')) (fn : ∀ a n, Q.IsFn₂ (𝒥.J a n) ∧ Q.IsFn₂ (𝓔.op (𝒥.J a n)) ∧ Q.IsFn₂ (𝓔'.op (𝒥.J a n)))
    (v : View R 𝓔 ξ) (v' : View R 𝓔' ξ) {good : F.IsGood R f} {good' : F'.IsGood R f'} {η η'} (near : NearAt φ (v.shallow good) η) (near' : NearAt φ (v'.shallow good') η')
    {E : Coeff S} (e : E.Hom (v.shallow good).coeff) (e' : E.Hom (v'.shallow good').coeff)
    (m : Matches (K := F.K) (K' := F'.K) Q e.emb e'.emb (fun A => F.limit.lim fun i => 𝓔.op A (F.p i).frob) fun A => F'.limit.lim fun i => 𝓔'.op A (F'.p i).frob)
    (ν) : ⟪e.prim ν, η⟫ = ⟪e'.prim ν, η'⟫ := by
  obtain ⟨_, n, h⟩ := h.exists_near (fun a n => (fn a n).2.1) v good; obtain rfl := near.unique n
  obtain ⟨_, n, h'⟩ := h'.exists_near (fun a n => (fn a n).2.2) v' good'; obtain rfl := near'.unique n
  obtain ⟨V, -⟩ := exists_valuedPow (hyperfilter ℕ) F.K one_pos; obtain ⟨V', -⟩ := exists_valuedPow (hyperfilter ℕ) F'.K one_pos
  obtain ⟨⟨c, p, tests⟩, ⟨k, r, o, const⟩, values⟩ := m
  obtain ⟨N, _, _, _, j, σ, σ', comm, comm', all⟩ := exists_field V V' p r o tests const
  choose X x x' using fun a n => values (fn a n).1
  choose y k k' using fun a => all (X a)
  let j : E.Hom ⟨N, j.comp E.f⟩ := ⟨j, rfl⟩
  exact (h V e j σ y comm (by simpa only [x] using k) ν).trans (h' V' e' j σ' y comm' (by simpa only [x'] using k') ν).symm

end RankTwoForms.Same.Near
