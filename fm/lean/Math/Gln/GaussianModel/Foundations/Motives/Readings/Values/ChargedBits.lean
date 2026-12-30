import Gln.GaussianModel.Foundations.Motives.Readings.Defs
import Gln.GaussianModel.Foundations.Motives.Reductions.Automorphisms
import Gln.GaussianModel.Foundations.Motives.FlagGeometry.Symmetry
import Gln.GaussianModel.Foundations.Motives.FlagGeometry.TensorFactors
import Gln.GaussianModel.Foundations.Statement.ChargedCategory

noncomputable section
namespace GaussianFoundations.Motives.Readings.Values
open Set Function Equiv _root_.GaussianFoundations.Flag Finsupp
variable {L : Lin} [World L] {S T : Set Site} {i j s t : Site}

abbrev copy (g : Perm Site) (y : L.SubspaceFlag) : L.SubspaceFlag := y.map (.ofEmb (perm g))

theorem isEmb_copy (g) : (Map.ofEmb (ι := Unit) (perm (L := L) g)).IsEmb := Map.isEmb_ofEmb _

structure Centred (S : Set Site) (y : L.SubspaceFlag) : Prop where
  lies : y.In (On S ·)
  neutral : y.In (Neutral ·)
  mean : y.mean = 0

namespace Centred
variable {y z : L.SubspaceFlag}

theorem mono (h : Centred S y) (l : S ⊆ T) : Centred T y := ⟨fun t => On.mono (h.lies t) l, h.neutral, h.mean⟩
theorem zero : Centred S (0 : L.SubspaceFlag) := ⟨(isLat_class _).zero, (isLat_class _).zero, mean_zero⟩

theorem add (h : Centred S y) (k : Centred S z) : Centred S (y + z) :=
  ⟨h.lies.add k.lies (isLat_class _) (On.closed S _), h.neutral.add k.neutral (isLat_class _) (closed_neutral _), by simp [h.mean, k.mean]⟩

theorem smul (h : Centred S y) (c : ℝ) : Centred S (c • y) :=
  ⟨h.lies.smul (isLat_class _) c, h.neutral.smul (isLat_class _) c, by rw [← smul_max, mean_smul _ (le_max_right ..), h.mean, mul_zero]⟩

theorem pair (h : Centred S y) (k : Centred T z) (d : Disjoint S T) : pair y z = 0 := by simp [(factors_on d).pair_eq h.lies k.lies, h.mean]

end Centred

variable (L) in
structure Bits where
  gate : Gate Site Bool →* Aut L
  on_gate {γ T} : GateOn T γ.1 → On T (Aut.graph (gate γ))
  copy_gate_smul {γ δ : Gate Site Bool} {g : Perm Site} : (∀ x, δ.1 x ∘ g = γ.1 (x ∘ g)) → ∀ y : L.SubspaceFlag, copy g (gate γ • y) = gate δ • copy g y
  q : (Site →₀ ℝ) → L.SubspaceFlag
  centred (ξ) : Centred ξ.support (q ξ)
  copy_q (g ξ) : copy g (q ξ) = q (ξ.equivMapDomain g)
  q_add (ξ η) : q (ξ + η) = q ξ + q η
  pair_q (ξ η) : pair (q ξ) (q η) = ξ.sum fun s x => x * η s
  gate_q {γ} {T : Finset Site} {ξ : Site →₀ ℝ} : GateOn T γ.1 → (∀ a ∈ T, ∀ b ∈ T, ξ a = ξ b) → gate γ • q ξ = q ξ
  move_q {γ : Gate Site Bool} {T : Finset Site} {g : Perm Site} (ξ) : (∀ s ∉ T, g s = s) → (∀ x, γ.1 x ∘ g = x) →
    gate γ • q ξ = q (ξ.equivMapDomain g)

theorem gateOn_inter_of_gateOn {I A : Type} {S T : Set I} {γ : Perm (I → A)} (h : GateOn S γ) (k : GateOn T γ) : GateOn (S ∩ T) γ := by
  classical
  refine ⟨fun x i m => (not_and_or.1 m).elim (h.writes x i) (k.writes x i), fun {x y} e i m => ?_⟩
  exact (h.reads (S.piecewise_eqOn x y) m.1).symm.trans (k.reads (fun j n => by by_cases s : j ∈ S <;> simp [s]; exact e ⟨s, n⟩) m.2)

theorem exists_bits (B : Statement.BitPermutationGraphs L) : Nonempty (Bits L) := by
  have obj538 {T : Set Site} {γ} (h : GateOn T γ) : IsGate T γ := ⟨h.writes, fun _ _ => h.reads⟩
  have fin (γ : Gate Site Bool) : ∃ T : Finset Site, GateOn T γ.1 := let ⟨_, f, h⟩ := γ.2; ⟨f.toFinset, by simpa⟩
  let m γ : L.Map Unit Unit := ⟨fun x i => B.gate γ (x i), B.graph γ, fun x y => by simp [Lin.Sub.Rel, B.mem_graph, funext_iff, Unique.forall_iff]⟩
  have app γ x : m γ x = fun i => B.gate γ (x i) := rfl
  have graph γ : (m γ).graph = B.graph γ := by ext x; simp [Lin.Map.mem_graph, B.mem_graph, app, funext_iff, Unique.forall_iff]
  let F : Gate Site Bool →* L.Map Unit Unit := ⟨⟨(m ·.1), by ext; simp [app, B.gate_one]⟩, fun γ δ => by
    obtain ⟨S, h⟩ := fin γ; obtain ⟨T, k⟩ := fin δ
    ext; simp [app, B.gate_mul (I := S ∪ T) (obj538 (h.mono (by simp))) (obj538 (k.mono (by simp)))]⟩
  have neutral (γ : Gate Site Bool) : Neutral (m γ).graph := let ⟨_, h⟩ := fin γ; graph γ ▸ (B.const_graph (obj538 h)).2
  let G := F.toHomUnits.codRestrict (Aut L) fun γ => ⟨neutral γ, neutral γ⁻¹⟩
  replace graph γ : Aut.graph (G γ) = B.graph γ := graph γ
  have move (γ : Gate Site Bool) ξ η (h : ∀ t, ∀ x ∈ B.q ξ t, (fun i => B.gate γ.1 (x i)) ∈ B.q η t) : G γ • B.q ξ = B.q η :=
    eq_of_le_of_mean_le (fun t => Lin.Map.image_le_iff.2 fun x k => Lin.Map.mem_preimage.2 (h t x k)) (by simp [B.mean_q])
  refine ⟨G, fun {γ T} h => ?_, fun {γ δ g} e y => Flag.ext fun t => ?_, B.q,
    fun ξ => ⟨fun t => (B.const_q ξ t).1, fun t => (B.const_q ξ t).2, B.mean_q ξ⟩, fun g ξ => Flag.ext (B.perm_q g ξ), B.q_add, B.pair_q,
    fun h e => move _ _ _ fun t => B.gate_q t (obj538 h) e, fun ξ h e => move _ _ _ fun t => B.move_q ξ t h e⟩
  · obtain ⟨S, f, k⟩ := γ.2
    exact graph γ ▸ On.mono (B.const_graph (I := (f.inter_of_left T).toFinset) (obj538 (by simpa using gateOn_inter_of_gateOn k h))).1 (by simp)
  · obtain ⟨S, h⟩ := fin γ
    have : Aut.copy g (G γ) = G δ := Subtype.ext <| Units.ext <| Lin.Map.graph_injective <| (Aut.graph_copy ..).trans <|
      (graph γ ▸ B.perm_graph g (obj538 h) e).trans (graph δ).symm
    exact this ▸ Aut.perm_smul (G γ) g (y t)

def addBit (i s : Site) : Gate Site Bool :=
  ⟨Involutive.toPerm (fun x t => if t = s ∧ i ≠ s then x s ^^ x i else x t) fun x => funext fun t => by aesop, {i, s}, toFinite _,
    fun x t => by simp [Involutive.toPerm]; grind, fun {x y} e t m => by simp [Involutive.toPerm, e m, e (.inl rfl), e (.inr rfl)]⟩

theorem addBit_apply (x) : (addBit i s).1 x t = if t = s ∧ i ≠ s then x s ^^ x i else x t := rfl

theorem addBit_on (i s : Site) : GateOn ({i, s} : Finset Site) (addBit i s).1 :=
  ⟨fun x t => by simp [addBit_apply]; grind, fun {x y} e t m => by simp [addBit_apply, e m, @e i (by simp), @e s (by simp)]⟩

theorem gate_ext {I A : Type} {γ δ : Gate I A} (h : ∀ x i, γ.1 x i = δ.1 x i) : γ = δ := Subtype.ext (Equiv.ext fun x => funext (h x))

namespace Bits
variable (B : Bits L) {γ : Gate Site Bool} {y : L.SubspaceFlag}

def neg : Bits L where
  __ := B
  q ξ := B.q (-ξ)
  centred ξ := by simpa using B.centred (-ξ)
  copy_q g ξ := (B.copy_q ..).trans (congrArg _ (by ext; simp))
  q_add ξ η := by rw [neg_add, B.q_add]
  pair_q ξ η := by simp [B.pair_q, Finsupp.sum]
  gate_q h e := B.gate_q h (by simpa)
  move_q ξ h e := (B.move_q _ h e).trans (congrArg _ (by ext; simp))

theorem gate_smul_eq_self_of_disjoint (g : GateOn T γ.1) (h : Centred S y) (d : Disjoint T S) : B.gate γ • y = y :=
  Aut.smul_flag_eq_self (B.on_gate g) fun t => On.compl (h.lies t) d

theorem centred_gate_smul (g : GateOn T γ.1) (h : Centred T y) : Centred T (B.gate γ • y) :=
  ⟨h.lies.aut (B.on_gate g), (in_neutral_aut _).2 h.neutral, by simp [h.mean]⟩

def bit (s : Site) : L.SubspaceFlag := B.q (single s 1)

theorem centred_bit : Centred {s} (B.bit s) := by simpa [bit] using B.centred (single s 1)
theorem pair_bit (ξ) : pair (B.bit s) (B.q ξ) = ξ s := by simp [bit, B.pair_q]

@[simp] theorem norm_bit : ‖B.bit s‖ = 1 := by
  rw [← sq_eq_sq₀ (Flag.norm_nonneg _) zero_le_one, ← pair_self]; exact (B.pair_bit _).trans (by simp)

def added (i s : Site) : L.SubspaceFlag := B.gate (addBit i s) • B.bit s

theorem copy_bit (g) : copy g (B.bit s) = B.bit (g s) := by simp [bit, B.copy_q]

theorem copy_added (g) : copy g (B.added i s) = B.added (g i) (g s) := by
  rw [added, B.copy_gate_smul (δ := addBit (g i) (g s)) fun x => funext fun t => by simp [addBit_apply], copy_bit, added]

theorem cost_exists_d2_added_bit_eq : ∃ α, ∀ i s, i ≠ s → d2 (B.added i s) (B.bit s) = α := by
  obtain ⟨j, t, n⟩ := exists_pair_ne Site
  refine ⟨d2 (B.added j t) (B.bit t), fun i s h => ?_⟩
  obtain ⟨g, e⟩ := Site.exists_perm (u := (cond · i s)) (v := (cond · j t)) (by simp; grind)
  rw [← (isEmb_copy g).d2, ← copy, ← copy, copy_added, copy_bit, show g i = j from e true, show g s = t from e false]

include B in
theorem exists_sign : ∃ B : Bits L, ∃ α ≥ √2 / 3, ∀ i s, i ≠ s → d2 (B.added i s) (B.bit s) = α := by
  obtain ⟨α, target⟩ := B.cost_exists_d2_added_bit_eq
  obtain ⟨β, opposite⟩ := B.neg.cost_exists_d2_added_bit_eq
  obtain ⟨i, s, n⟩ := exists_pair_ne Site
  have source : d2 (B.gate (addBit s i) • B.bit s) (B.bit s) ≤ β := by
    rw [show B.bit s = B.q (-single i 1) + B.q (single i 1 + single s 1) by simp [← B.q_add, bit], aut_add,
      B.gate_q (ξ := _ + _) (addBit_on s i) (by simp [n, n.symm]), ← opposite s i n.symm]
    exact d2_add_le ..
  have swap : B.gate (addBit i s * addBit s i * addBit i s) • B.bit s = B.bit i :=
    (B.move_q (T := {i, s}) (g := Equiv.swap i s) _ (by grind) fun x => funext fun t => by
      by_cases a : t = i <;> by_cases b : t = s <;> simp [addBit_apply, swap_apply_def, a, b, n, n.symm] <;> cases x s <;> simp).trans (by simp [bit])
  have mul (σ τ : Aut L) (y : L.SubspaceFlag) : d2 ((σ * τ) • y) y ≤ d2 (τ • y) y + d2 (σ • y) y := by
    simpa [mul_smul] using d2_triangle (σ • τ • y) (σ • y) y
  have : √2 ≤ α + (β + α) := by
    rw [show √2 = d2 (B.bit i) (B.bit s) by rw [d2_eq, norm_bit, norm_bit, bit.eq_1 B s, pair_bit]; norm_num [n], ← swap, map_mul, map_mul]
    grw [mul, mul, source, ← added, target i s n]
  obtain l | l := le_total α β
  exacts [⟨B.neg, β, by linarith, opposite⟩, ⟨B, α, by linarith, target⟩]

end Bits
end GaussianFoundations.Motives.Readings.Values
