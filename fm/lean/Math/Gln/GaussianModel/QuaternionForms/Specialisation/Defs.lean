import Gln.GaussianModel.QuaternionForms.Specialisation.Subfield.Defs

noncomputable section
namespace QuaternionForms
open GaussianFoundations.Laurent Set Function

variable {L E R R' : Type} [CField L] [OpField E] [NRing R] [NRing R']

def CSubring.Resolves (R : CSubring L) : Prop := ∀ a : L, ∃ γ ∈ consts L, ∃ ρ ∈ R, (a - γ) * ρ = 1

structure Special (L E : Type) [CField L] [OpField E] where
  finite : CSubring L
  toFun : L → E
  junk {a : L} : a ∉ finite → toFun a = 0
  protected map_one : toFun 1 = 1
  protected map_add {a b : L} : a ∈ finite → b ∈ finite → toFun (a + b) = toFun a + toFun b
  protected map_mul {a b : L} : a ∈ finite → b ∈ finite → toFun (a * b) = toFun a * toFun b
  protected map_smul (g : 𝔖) (a : L) : toFun (g • a) = g • toFun a
  exists_inverse {a : L} : IsUnit (toFun a) → ∃ b ∈ finite, a * b = 1
  resolves : finite.Resolves

namespace Special

instance : CoeFun (Special L E) fun _ => L → E := ⟨toFun⟩
attribute [simp] Special.map_one Special.map_smul

variable (z : Special L E)

structure Vanishes (a : L) : Prop where
  finite : a ∈ z.finite
  eq : z a = 0

def pol (a : L) : ℝ := Metric.infDist a z.finite

structure Scale where
  Has : ℝ → ℝ → L → Prop
  isUnit {s s' τ} : Has s s' τ → IsUnit τ
  smul {s s' τ} (g : 𝔖) : Has s s' τ → Has s s' (g • τ)
  mul {s s' t t' τ σ} : Has s s' τ → Has t t' σ → τ ⫫ σ → Has (s + t) (s' + t') (τ * σ)
  inverse {s s' τ} : Has s s' τ → Has (-s') (-s) (Ring.inverse τ)
  exists_has {s s'} : s < s' → ∃ t t' τ, s ≤ t ∧ t' ≤ s' ∧ Has t t' τ
  vanishes {s s' τ} : Has s s' τ → 0 < s → z.Vanishes τ

def Scale.val {z : Special L E} (S : z.Scale) (a : L) : EReal :=
  sSup ((↑) '' {s : ℝ | ∀ t t' τ, S.Has t t' τ → -s < t → a ⫫ τ → a * τ ∈ z.finite})

def Centred {F : Type} [VField F] (z : Special F E) : Prop := ∀ ⦃a : F⦄, 0 < v a → z.Vanishes a

end Special

variable (L) in
def entire : CSubring L where
  carrier := {a | ∀ (E : Type) [OpField E] (z : Special L E), a ∈ z.finite}
  mul_mem' h k E _ z := mul_mem (h E z) (k E z)
  one_mem' _ _ _ := one_mem _
  add_mem' h k E _ z := add_mem (h E z) (k E z)
  zero_mem' _ _ _ := zero_mem _
  neg_mem' h E _ z := neg_mem (h E z)
  const_le _ h _ _ z := z.finite.const_mem h
  smul_mem' g _ h E _ z := z.finite.smul_mem g (h E z)

theorem mem_entire {a : L} : a ∈ entire L ↔ ∀ (E : Type) [OpField E] (z : Special L E), a ∈ z.finite := .rfl
theorem Special.entire_le (z : Special L E) : entire L ≤ z.finite := fun _ h => h E z

variable (L) in
abbrev Entire : Type := (entire L).Ty

def Special.restrict (z : Special L E) {R : CSubring L} (l : R ≤ z.finite) : R.Ty →ᵣ E :=
  ⟨.mk' ⟨⟨fun a => z a, z.map_one⟩, fun a b => z.map_mul (l a.mem) (l b.mem)⟩ fun a b => z.map_add (l a.mem) (l b.mem), fun g a => z.map_smul g a⟩

@[simp] theorem Special.restrict_apply (z : Special L E) {R : CSubring L} (l : R ≤ z.finite) (a : R.Ty) : z.restrict l a = z a := rfl
@[simp] theorem Special.coe_entire_mem (z : Special L E) (a : Entire L) : (a : L) ∈ z.finite := z.entire_le a.mem

def Special.hom (z : Special L E) : Entire L →ᵣ E := z.restrict z.entire_le

@[simp] theorem Special.hom_apply (z : Special L E) (a : Entire L) : z.hom a = z a := rfl

@[ext] structure RankType (R : Type) [NRing R] where
  rank : R → ℝ
  out : ∃ (E : Type) (_ : OpField E) (x : R →ᵣ E), ∀ a, rank a = ‖x a‖

instance : TopologicalSpace (RankType R) := .induced RankType.rank inferInstance
instance : MeasurableSpace (RankType R) := borel _
instance : BorelSpace (RankType R) := ⟨rfl⟩

def NHom.tp (x : R →ᵣ E) : RankType R := ⟨_, E, _, x, fun _ => rfl⟩

namespace RankType

def comap (φ : R →ᵣ R') (τ : RankType R') : RankType R := ⟨fun a => τ.rank (φ a), let ⟨E, _, x, e⟩ := τ.out; ⟨E, _, x.comp φ, fun a => e (φ a)⟩⟩

@[simp] theorem rank_type_hom (x : R →ᵣ E) (a) : x.tp.rank a = ‖x a‖ := rfl
@[simp] theorem rank_comap (φ : R →ᵣ R') (τ : RankType R') (a) : (τ.comap φ).rank a = τ.rank (φ a) := rfl
@[simp] theorem comap_type₂ (φ : R →ᵣ R') (x : R' →ᵣ E) : x.tp.comap φ = (x.comp φ).tp := rfl
@[simp] theorem comap_id (τ : RankType R) : τ.comap (.id R) = τ := rfl
theorem comap_comap {A : Type} [NRing A] (ψ : A →ᵣ R) (φ : R →ᵣ R') (τ : RankType R') : (τ.comap φ).comap ψ = τ.comap (φ.comp ψ) := rfl
theorem exists_eq_type (τ : RankType R) : ∃ (E : Type) (_ : OpField E) (x : R →ᵣ E), τ = x.tp := let ⟨E, _, x, e⟩ := τ.out; ⟨E, _, x, RankType.ext (funext e)⟩
theorem isEmbedding_rank : Topology.IsEmbedding (rank (R := R)) := ⟨⟨rfl⟩, fun _ _ => RankType.ext⟩
instance instT2Space : T2Space (RankType R) := isEmbedding_rank.t2Space
@[fun_prop] theorem continuous_rank (a : R) : Continuous fun τ : RankType R => τ.rank a := (continuous_apply a).comp isEmbedding_rank.continuous

theorem continuous_iff {X : Type*} [TopologicalSpace X] {f : X → RankType R} : Continuous f ↔ ∀ a, Continuous fun x => (f x).rank a :=
  isEmbedding_rank.continuous_iff.trans continuous_pi_iff

@[fun_prop] theorem continuous_comap (φ : R →ᵣ R') : Continuous (comap φ) := continuous_iff.2 fun a => continuous_rank (φ a)
@[simp] theorem rank_nonneg (τ : RankType R) (a) : 0 ≤ τ.rank a := by obtain ⟨E, _, x, rfl⟩ := τ.exists_eq_type; exact norm_nonneg _
@[simp] theorem rank_le_one (τ : RankType R) (a) : τ.rank a ≤ 1 := by obtain ⟨E, _, x, rfl⟩ := τ.exists_eq_type; exact GaussianFoundations.Laurent.rank_le_one _

end RankType

def Special.tp (z : Special L E) : RankType (Entire L) := z.hom.tp

@[simp] theorem Special.rank_type_special (z : Special L E) (a : Entire L) : z.tp.rank a = ‖z a‖ := rfl

end QuaternionForms
