import Gln.GaussianModel.RankTwo.Foundations.LangtonValuedLattices.Defs
import Gln.GaussianModel.RankTwo.Foundations.TensorProducts.Multiplication

noncomputable section
namespace RankTwoForms.Heights
open GaussianFoundations GaussianFoundations.Galois Maass ValuedField

@[ext] structure Space (K : Lin) (P : Type) where
  sites : Set Site
  source : K.Sub Unit
  kernel : P → K.Sub Unit
  rank : ℝ

namespace Space
variable {K : Lin} {P : Type}

@[simps] instance instMul : Mul (Space K P) := ⟨fun N M => ⟨N.sites ∪ M.sites, N.source ⊓ M.source, fun z => N.kernel z ⊔ M.kernel z, N.rank * M.rank⟩⟩
@[simps] instance inst : One (Space K P) := ⟨⟨∅, ⊤, fun _ => ⊥, 1⟩⟩

instance : CommMonoid (Space K P) where
  mul_assoc _ _ _ := by ext : 1 <;> simp [Set.union_assoc, inf_assoc, sup_assoc, mul_assoc, funext_iff]
  one_mul _ := by ext : 1 <;> simp [funext_iff]
  mul_one _ := by ext : 1 <;> simp [funext_iff]
  mul_comm _ _ := by ext : 1 <;> simp [Set.union_comm, inf_comm, sup_comm, mul_comm, funext_iff]

variable [Tensor K] (N N' : Space K P)

@[simps] def const (S : Set Site) (Γ : K.Sub Unit) : Space K P := ⟨S, Γ, fun _ => ⊥, rk Γ⟩

structure Valid : Prop where
  countable : N.sites.Countable
  source_on : On N.sites N.source
  kernel_on (z) : On N.sites (N.kernel z)
  rank_eq (z) : exc N.source (N.kernel z) = N.rank
  rank_pos : 0 < N.rank

def IsConst : Prop := N.Valid ∧ N = const N.sites N.source

def toSample₂ : Samp K P := RankTwoForms.sampledSystem₂ N.source N.kernel

variable [ValuedField K] (v : Weight P) (m : P → ℝ)

abbrev lat : K.Mod Unit := ValuedField.lat N.source

abbrev vanish : P → K.Mod Unit := ValuedField.vanish N.lat N.kernel m

def share (X : K.Mod Unit) : ℝ := v.lenShare (N.vanish m) X / N.rank

def HasExponent (e : ℝ) : Prop := ∃ I ≤ N.lat, N.lat ≲ I ∧ Lies N.sites I ∧ N.share v m I ≤ e ∧
  (v fun z => len (twist (m z) N.lat) (I ⊔ sub (N.kernel z))) ≤ e * N.rank

def Carries (A : P → K.Sub Unit) (H η : ℝ) : Prop :=
  (v fun z => len (N'.lat ⊓ (twist H N.lat ⊔ sub (A z))) (N'.vanish (fun _ => H) z)) ≤ η * H * N'.rank

def Fills (R : K.Sub Unit) (H c : ℝ) : Prop := len N'.lat (N.lat ⊔ sub R ⊔ twist H N'.lat) ≤ c * N'.rank

end Space
end RankTwoForms.Heights
