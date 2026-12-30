import Gln.GaussianModel.SteinbergForms.Sheets.GaloisClosure.IndependentLegs
import Gln.GaussianModel.SteinbergForms.Model.Reduction.GroundFieldPoints
import Gln.GaussianModel.SteinbergForms.Legs.FarPoints.ShimuraReciprocity

noncomputable section

namespace SteinbergForms.Sheets.Sheet.Below
open GaussianFoundations GaussianFoundations.Galois GaussianFoundations.Integers Maass RankTwoForms ValuedField Filter Topology Closure
open SteinbergRankThree (AdicField)
open SteinbergRankThree.Constants (Enlargement)
open SteinbergForms.Theta (Family HaveSameType Config)

section
variable [SteinbergRankThree.Datum] {L k E K : Lin} [World L] [GaussianFoundations.Integers.Large L] [Tensor k] [Complete k] [IsRich k] [Tensor E] [Complete E] {Θ : GaussianFoundations.Integers.Theta L}
  {Z Z' : GaussianFoundations.Flow} {N : GaussianFoundations.Integers.Cover Θ Z} {M : GaussianFoundations.Integers.Cover Θ Z'} {σ : Scale} [Tensor K] [ValuedField K] [AdicField σ K] {𝒦 𝒥 : Ultrafilter ℕ}
  {P : Power K 𝒦} {e : Maass.PPoint N.field K} {φ : Z} {s : Sheet N e φ 𝒦} {Λ A : Type} {𝓔 : Enlargement M k E} {B : s.Below 𝓔} {F : Fibre P}

variable (B) in
@[simps] def legs : Legs M E := ⟨𝓔.const.compPartialFieldEmb B.ξ, 𝓔.old, fun {_ _ X Y} x y => by
  have := (tendsto_far 𝓔 (j := .id k) (ξ := B.ξ.toPPoint) (fun T m => have m := field_of_mem_farTests M T m
    ((B.ξ.rk_eq (M.field.map m)).symm.trans (congrArg rk (B.ξ.map_map _ m))).le) B.point y (B.ξ X)).mono_left
    ((Filter.comap_mono atTop_le_cocompact).trans (comap_cocompact_le (f := Z'.pos) (by fun_prop)))
  rw [inf_comm] at this
  exact this.congr fun z => (congrArg rk ((inf_comm ..).trans (B.ξ.map_inf x (M.act.mem z y)).symm)).trans (B.ξ.rk_eq (M.field.inf x (M.act.mem z y)))⟩

theorem Branch.Agrees.value {ρ : Λ → Λ} {c : Λ → Family K A} {x} {v : SitedFieldEmbedding E (FieldUltrapower 𝒥 K)} {b : B.Branch F} (same : b.Agrees ρ c x v) {t} (far : IsFarLeg 𝓔 B.j B.ξ 𝒥 t v)
    {p : SteinbergForms.Theta.Pattern k A} {l d r} (reg : ∀ᶠ n in 𝒥, (p.map B.j).Regular (c (ρ^[n] l)) d r) {X}
    (eq : v X = ulim 𝒥 fun n => (p.map B.j).value (c (ρ^[n] l))) : b.V.emb ((p.map (P.diag.comp B.j)).value (x F l)) = b.emb X := by
  have : Unbounded (𝒥 : Filter ℕ) := .of_le_atTop far.free
  have : IsRich E := ⟨𝓔.const.rich_range.hasPackingsAndSwaps_of_le_of_le le_top (top_le_from_base_const_range 𝓔)⟩
  have lim := Family.isLimit_ultralimit (𝒰 := 𝒥) fun n => c (ρ^[n] l)
  have e₁ : p.map (.ulim 𝒥 fun _ => B.j) = (p.map 𝓔.const).map v := congrArg p.map (a₂ := v.comp 𝓔.const) (SitedFieldEmbedding.ext fun _ _ Y => (far.const Y).symm)
  have e₂ : (p.map (P.diag.comp B.j)).map b.V.emb = (p.map 𝓔.const).map b.emb :=
    congrArg p.map (a₁ := b.V.emb.comp (P.diag.comp B.j)) (a₂ := b.emb.comp 𝓔.const) (SitedFieldEmbedding.ext fun _ _ Y => (b.const Y).symm)
  have type := (HaveSameType.symm same).sameType (fun _ : Unit => p.map 𝓔.const) (fun _ => l) fun _ => ⟨d, r, e₁ ▸ lim.regular reg⟩
  rw [← lim.value reg, e₁] at eq
  rw [SteinbergForms.Theta.Pattern.map_value, e₂]
  exact (type.extend_gen ()).symm.trans ((congrArg (type.extend ·) eq.symm).trans ((type.extend_const (v.range_self X)).trans (SitedFieldEmbedding.transfer_apply ..)))

end

variable [Datum] [SteinbergRankThree.Datum] {O : SteinbergRankThree.Origin} [Sheaves O.L] [Places O.L] [SteinbergForms.Legs.Claims O.W] {C : TrueCover O} [C.Large] {S : O.Stretch} {𝒱 𝒦 : Ultrafilter ℕ}
  {𝔊 : GroundField S 𝒱} {k E : Lin} [Tensor k] [Complete k] [IsRich k] [Tensor E] [Complete E] {Z : GaussianFoundations.Flow} {N : GaussianFoundations.Integers.Cover O.codes.Θ Z}
  {e : Maass.PPoint N.field 𝔊.K} {φ : Z} {s : Sheet N e φ 𝒦} {𝓔 : Enlargement C.N k E} {B : s.Below 𝓔} {A I : Type} (γ : C.Z) (sp : CM.Special) (addr : A → D)
  (x : ∀ ⦃P : Power 𝔊.K 𝒦⦄, Fibre P → CM.Label → Family P.V.K A)

variable (C 𝔊) in
def _root_.SteinbergForms.TrueCover.Keeps (p : CM.NeutralPattern O) : Prop :=
  ∀ g ∈ CM.fits ∅, ∀ B t, 𝔊.leg C.N (p.val (CM.family O.W ∅ g B 1 t)) = (p.map 𝔊.const.toSitedFieldEmbedding).value (CM.adicAt 𝔊.K 𝔊.deep.num ∅ g B t)

theorem _root_.SteinbergForms.TrueCover.eventually_keeps (p : CM.NeutralPattern O) : ∀ᶠ 𝔊 in generalGround S 𝒱, C.Keeps 𝔊 p :=
  (C.eventually_val_adic S 𝒱 p ∅ 1).mono fun _ h g m B t => h g m B t (.inl rfl)

def Branch.IsSpecial {P : Power 𝔊.K 𝒦} {F : Fibre P} (b : B.Branch F) : Prop := ∀ p : SteinbergForms.Theta.Pattern (constants O.L).lin A, C.Keeps 𝔊 (p.push addr) → ∀ l,
  b.V.emb ((p.map (P.diag.comp 𝔊.const.toSitedFieldEmbedding)).value (x F l)) = b.emb (B.legs.emb ((SteinbergForms.legs C.N).act (γ, γ) (C.cmValue sp (p.push addr) l)))

theorem exists_regular : ∃ d c, ∀ (p : SteinbergForms.Theta.Pattern 𝔊.K A) g t, p.Regular ((CM.adicAt 𝔊.K 𝔊.deep.num ∅ g sp.frame t).comap addr) d c :=
  let ⟨R, round⟩ := CM.exists_round
  let ⟨c, _, reg⟩ := SteinbergForms.Reduction.exists_regular Abelian.Ix R
  ⟨_, c, fun _ g t => SteinbergForms.Theta.Pattern.regular_push.1 (SteinbergForms.Theta.Pattern.regular_push.1
    (((reg (round (s := ∅) (g := g) (B := sp.frame) (.inl rfl) (by simp) t)).1 𝔊.deep.num).regular _))⟩

omit [SteinbergRankThree.Datum] in
theorem exists_tends {𝒥} (i : Idem 𝒥) {π : Ideles.Idele sp.K} (pos : 0 < Ideles.pos (π : Ideles.Class sp.K)⁻¹) (p : CM.NeutralPattern O) (l : CM.Label) :
    ∃ z, C.Z.pos z = Ideles.pos (π : Ideles.Class sp.K)⁻¹ ∧ Tends (𝒥 : Filter ℕ) (z ^ ·)
      (fun n => C.N.act γ (p.val (CM.family O.W ∅ (sp.idele (π ^ n) * l.1) sp.frame 1 l.2))) ((SteinbergForms.legs C.N).act (γ, γ) (C.cmValue sp p l)) := by
  obtain ⟨z, rel⟩ := (C.W.artin sp.emb).surjective (π : Ideles.Class sp.K)⁻¹
  have e := (C.W.artin sp.emb).pos_eq rel
  have along : Tendsto (fun n : ℕ => (z ^ n, π ^ n)) 𝒥 (C.along sp.emb) :=
    tendsto_inf.2 ⟨tendsto_comap_iff.2 (i.remote (pos.trans_eq e.symm)), tendsto_principal.2 (.of_forall fun n => by simpa using pow_mem rel n)⟩
  have := ((C.tends_cmValue sp p l).comp along).act (γ, γ) (.of_forall fun n => (C.act_val p (.inl rfl) (by simp) 1 l.2).1)
  have conj (n : ℕ) : γ⁻¹ * z ^ n * γ = (γ⁻¹ * z * γ) ^ n := by simpa using (conj_pow (a := γ⁻¹) (b := z) (i := n)).symm
  exact ⟨γ⁻¹ * z * γ, by rw [← e]; simp, by simpa only [conj, Function.comp_apply, CM.far] using this⟩

variable {γ sp addr x} {π : Ideles.Idele sp.K} (first : ∀ {ι : Type} [Finite ι] {X : O.L.Sub ι}, C.N.field X → B.j (B.ξ (C.N.act γ X)) = 𝔊.leg C.N X)
  (pos : Ideles.pos (π : Ideles.Class sp.K)⁻¹ = Real.log SteinbergRankThree.Datum.ℓ)
include first pos

theorem Branch.Agrees.isSpecial {P : Power 𝔊.K 𝒦} {F : Fibre P} {b : B.Branch F} {𝒥 v} (far : IsFarLeg 𝓔 B.j B.ξ 𝒥 (Real.log SteinbergRankThree.Datum.ℓ) v)
    (same : b.Agrees (fun l : CM.Label => (sp.idele π * l.1, l.2)) (fun l => (CM.adicAt 𝔊.K 𝔊.deep.num ∅ l.1 sp.frame l.2).comap addr) x v) :
    b.IsSpecial γ sp addr x := fun p keeps l => by
  obtain ⟨z, eq, tends⟩ := exists_tends γ sp far.toIdem (far.pos.trans_eq pos.symm) (p.push addr) l
  have fits (g) : g ∈ CM.fits ∅ := by simp
  have iter (n : ℕ) : (fun l : CM.Label => (sp.idele π * l.1, l.2))^[n] l = (sp.idele (π ^ n) * l.1, l.2) := by
    induction n with
    | zero => simp
    | succ n ih => rw [Function.iterate_succ_apply', ih, pow_succ', map_mul, mul_assoc]
  have const : 𝔊.const.toSitedFieldEmbedding = B.j.comp 𝓔.base.toSitedFieldEmbedding := SitedFieldEmbedding.ext fun _ _ X => by
    have n : Neutral _ := (constants O.L).incl_mem X
    show 𝔊.const ((constants O.L).incl X) = B.j (𝓔.base ((constants O.L).incl X))
    rw [← 𝔊.leg_neutral C.N n, ← first (C.N.act.constants_le n), C.N.act.const γ n, B.point n]
  obtain ⟨d, c, reg⟩ := exists_regular (𝔊 := 𝔊) sp addr
  have mem (n : ℕ) := (C.act_val (p.push addr) (B := sp.frame) (.inl rfl) (fits (sp.idele (π ^ n) * l.1)) 1 l.2).1
  have e₁ {Ω : Lin} [Tensor Ω] (j : SitedFieldEmbedding k Ω) : (p.push addr).map (j.comp 𝓔.base.toSitedFieldEmbedding) = ((p.map 𝓔.base.toSitedFieldEmbedding).map j).push addr := rfl
  have e₂ {Ω Ω' : Lin} [Tensor Ω] [Tensor Ω'] (i : SitedFieldEmbedding Ω Ω') (j : SitedFieldEmbedding k Ω) : p.map (i.comp (j.comp 𝓔.base.toSitedFieldEmbedding)) = (p.map 𝓔.base.toSitedFieldEmbedding).map (i.comp j) := rfl
  rw [const, e₂]
  refine same.value far (.of_forall fun n => reg ..) ?_
  rw [far.emb_eq (l := B.legs) (eq.trans pos) (fun _ => rfl) (fun _ => rfl) tends (.of_forall fun n => C.N.act.mem γ (mem n))]
  refine congrArg (ulim 𝒥) (funext fun n => ?_)
  rw [iter, first (mem n), keeps _ (fits _), const, e₁, SteinbergForms.Theta.Pattern.value_push]

variable (h : s.Follows (fun l : CM.Label => (sp.idele π * l.1, l.2)) (fun l => (CM.adicAt 𝔊.K 𝔊.deep.num ∅ l.1 sp.frame l.2).comap addr) x)
include h

theorem exists_special {P : Power 𝔊.K 𝒦} (F : Fibre P) : ∃ b : B.Branch F, Nonempty b.Grid ∧ b.IsSpecial γ sp addr x :=
  let ⟨_, i⟩ := Closure.exists_idempotent
  let ⟨_, far⟩ := i.exists_farLeg 𝓔 B.j (Real.log_pos SteinbergRankThree.Bop.one_lt) B.point
  let ⟨b, ⟨G⟩⟩ := B.exists_grid F
  let ⟨_, one, same⟩ := b.exists_agrees h far
  ⟨_, ⟨G.twist one⟩, same.isSpecial first pos far⟩

theorem exists_special_approach {𝒰 : Ultrafilter I} {Q : I → Power 𝔊.K 𝒦} {F : ∀ i, Fibre (Q i)} {R : I → ℝ} (big : Tendsto R 𝒰 atTop)
    (circle : ∀ᶠ i in 𝒰, (F i).OnCircle (R i)) : ∃ b : ∀ i, B.Branch (F i), (∀ i, (b i).IsSpecial γ sp addr x) ∧
      ∃ (W : ValuedProd 𝒰 (fun i => (b i).V.Ω) R) (y : SitedFieldEmbedding E W.K), IsDiagonal 𝓔 B.ξ y ∧ ∀ {ι : Type} [Finite ι] (X : E.Sub ι), y X = W.lim fun i => (b i).emb X :=
  let ⟨_, i⟩ := Closure.exists_idempotent
  let ⟨_, far⟩ := i.exists_farLeg 𝓔 B.j (Real.log_pos SteinbergRankThree.Bop.one_lt) B.point
  (exists_approach h far big circle).imp fun _ k => ⟨fun i => (k.1 i).isSpecial first pos far, k.2⟩

end SteinbergForms.Sheets.Sheet.Below
