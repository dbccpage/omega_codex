import Gln.GaussianModel.SteinbergRankThree.Line.Theta.ExactValues

noncomputable section
namespace SteinbergRankThree.Line.Theta
open GaussianFoundations GaussianFoundations.Galois Maass Maass.Legs Filter Topology Finset NumberField.mixedEmbedding
open GaussianFoundations.Ideles (Idele Adele arch site primeIdele primeClass atFin)
open Maass.Legs.Theta (red)
open Away (adele)
open scoped Classical Pointwise

variable {τ : Scale} {F : Type} [Field F] [NumberField F] {𝔩 : Ideles.Place F} {L k : Lin} [World L] [Tensor k] {𝒱 : Ultrafilter ℕ}
  (𝓦 : Wide τ F L) (hat : Point (FieldUltrapower 𝒱 L) k) (emb : PartialFieldEmb (Integers.constants L) k) (C : Curve k (Shift 𝔩) (Away 𝔩))

structure Setting extends Design 𝔩 𝓦 where
  le : (𝒱 : Filter ℕ) ≤ atTop
  bridge : SteinbergRankThree.Legs.Bridge (FieldUltraproduct.ultra 𝒱 _) hat 𝓦.toMatrices C
  const (X : L.Sub Unit) : hat (ulim 𝒱 fun _ => X) = emb X

variable {𝓦 hat emb C}

namespace Setting
open Design
variable (S : Setting 𝓦 hat emb C) {v w : Away 𝔩} {s ε : ℝ}

def Θ (v : Away 𝔩) (c : Cl F) (s : ℝ) : k.Sub Unit := red hat fun m => S.V v (c * primeClass 𝔩 ^ m) s

theorem Θ_unit (b : v ∈ S.B) (p : 0 < s) {x : (𝔩.adicCompletion F)ˣ} (m : ‖x.1‖ = 1) (c) : S.Θ v (c * atFin 𝔩 x) s = S.Θ v c s := by
  simp only [Θ, mul_right_comm c (atFin 𝔩 x : Cl F), S.V_unit b p m]

variable [Boxes]

theorem exists_isTheta (t : (Away 𝔩)ˣ) : ∃ O, ∀ j : ℤ, ∀ s > 0,
    IsTheta C emb (fun v => S.μ (t • v)) (height 𝔩 S.real / modulus t) s S.gain (S.R ∪ S.dial.sites) O {v | t • v ∈ S.B}
      fun v => S.Θ (t • v) (idele t * primeClass 𝔩 ^ j) s := by
  have H := ExactLines.out 𝓦
  choose! δ p near using Boxes.near 𝓦 S.dial S.P S.off
  refine ⟨fun ε => {v | t • v ∈ ball 𝔩 ∧ ‖arch (adele (t • v))‖ ≤ δ ε ∧ t • v ∈ Line.integral 𝔩}, fun j s s0 => ?_⟩
  have cls (m : ℕ) : idele t * primeClass 𝔩 ^ j * primeClass 𝔩 ^ m = ↑(idele t * primeIdele 𝔩 ^ (m + j)) := by simp [add_comm _ j, zpow_add, mul_assoc, primeClass]
  refine isTheta H S.le S.bridge S.const (S.marking.pull t) (S.areBoxes t j) s0 (fun _ => S.on_μ _) S.spec.1
    (((tendsto_zpow _ _ j).eventually S.big).mono fun _ h => h _ s s0) S.dial S.spec.2.1 S.gain_nonneg
    (fun ε e => (continuous_const_smul t).tendsto' 0 0 (smul_zero _) (inter_mem (exists_compact_mem_nhds _).choose_spec.2 (small_mem (p ε e))))
    ((Homeomorph.smul t).isClosedEmbedding.tendsto_cocompact S.far) (fun v b _ => S.on_V b s0 _) (fun v b => ?_) fun ε e v b => ?_
  · filter_upwards [(S.P.tendsto_card_support (tendsto_zpow 𝔩 (idele t) j) fun _ => adele (t • v)).eventually_const_lt S.P.mass_pos] with m n
    rw [cls, Design.V, S.P.box_mk H _ (S.unmarked b) s0, H.rk_value _ s0 (by simpa only [Pattern.line_toFun, site, map_zero, mul_zero, add_zero] using S.unmarked b) fun _ => S.P.class_mark S.off _, Marked.mean,
      expect_congr rfl (g := fun _ => 1 / 2) fun a i => ?_, expect_const (nonempty_iff_ne_empty.2 fun z => by rw [z] at n; simp at n)]
    obtain ⟨x, y⟩ := S.P.mark_ne_top.1 (Marked.mem_support.1 i)
    exact (congrArg rk (ite_eq_left y)).trans (S.balanced.rk_eq _ (not_not.1 (mt (S.balanced.eq_top _) x)))
  filter_upwards [(tendsto_pow 𝔩 (idele t * primeClass 𝔩 ^ j)).eventually (near ε e)] with m near a d ⟨close, small, int⟩
  have top := b _ (smul_sub t _ v ▸ close)
  have free : S.P.mark (site (idele t * primeIdele 𝔩 ^ (m + j)) (adele (0 : Away 𝔩)) a) = ⊤ := (S.areBoxes t j m a).trans ((ite_eq_left d).trans top)
  refine ⟨top, (excess_le_dist₂ ..).trans (le_of_eq_of_le ?_ (near _ _ (S.unmarked b) free ?_ s s0))⟩
  · rw [dist_comm, Design.V, cls, S.P.box_mk H _ free s0]
    exact congrArg _ (Maass.Legs.Box.value_affine H _ s0 free one_ne_zero fun x => by simp [site, mul_add]).symm
  rw [smul_sub, sub_eq_neg_add] at small int
  rw [show site _ _ _ - _ = site (idele t * primeIdele 𝔩 ^ (m + j)) (adele (-(t • v))) a by simp only [site, map_zero, map_neg]; abel,
    mem_small, arch_site, site_mem_integral]
  exact ⟨small, d, int⟩

end Setting
end SteinbergRankThree.Line.Theta
