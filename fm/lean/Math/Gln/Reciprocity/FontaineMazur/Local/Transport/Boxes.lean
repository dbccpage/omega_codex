import Gln.Reciprocity.FontaineMazur.Local.Transport.RegisterMatricesModuloPower
import Gln.Reciprocity.FontaineMazur.Local.Transport.Defs
import Gln.Reciprocity.FontaineMazur.Local.Transport.Generic

noncomputable section

open NumberField Real Filter FontaineMazurTheory.Boxes FontaineMazurTheory.Fine FontaineMazurTheory.Traces

namespace FontaineMazurTheory.Local.Transport

variable {K : Type} [Group K] [TowerGroup K] {Ω : Type} [Field Ω] [CharZero Ω] [IsGalois ℚ Ω]
  {Λ : DepthSpace} {G : Ground Λ} [Registers G] (T : Tower K Ω G) (q : ℕ) {B : Base} {r : ℕ} (w : ℕ)
  (R : Gal(Ω/ℚ) →* Matrix (Fin r) (Fin r) B.Adic)

variable (B) in
def growth : Radii B := fun _ => w / 2 * log q

structure FarBoxes where
  level : ℕ → Level Ω
  mild : T.IsMild q level
  start : ℕ → ℝ
  point : Radii B → ∀ k, Pt K → G.points.Point (AdicReg B r k × NoDigits r)
  regular : ∀ {D}, Fits D → T.IsRegularFamily level 1 (point D)
  crude : ∀ (s : Situation T.toSites q) D {x : ℕ → Pt K}, (∀ k, start k ≤ (x k).u) →
    s.scale.IsCrudeSubgroup₂ fun k => point D k (x k)
  flat : ∀ {s : Situation T.toSites q} (E : s.Model G) {D} {x : ℕ → Pt K}, Fits D → (∀ k, start k ≤ (x k).u) →
    ∀ (g : ℕ → K) {m}, (E.pair m 0 ∈ E.group fun k => point D k (x k * ⟨0, g k⟩)) →
      E.pair (E.map (fun k => acts k R (T.gal (g k))) m) 0 ∈ E.group fun k => point D k (x k)
  dim_eq : ∀ {s : Situation T.toSites q} (E : s.Model G) {D}, Fits D → (∀ k, start k ≤ s.u k) →
    E.dim (E.group fun k => point D k (s.point k)) = len E (r ^ 2 * degree D)
  smul_mem : ∀ {s : Situation T.toSites q} (E : s.Model G) {D D' a m}, Fits D → Fits D' → (∀ k, start k ≤ s.u k) →
    HasSize s.scale a (D' - D) → (E.pair m 0 ∈ E.group fun k => point D k (s.point k)) →
    E.pair ((fun k => algebraMap _ B.Adic (a k)) • m) 0 ∈ E.group fun k => point D' k (s.point k)
  nested : ∀ {s : Situation T.toSites q} (E : s.Model G) {D j ε}, Fits D → Fits (D + ε • growth q B w) →
    (∀ k, start k ≤ s.u k) → HasRate s.scale j ε →
    (E.group fun k => point D k (.central (s.u k + j k * log q))) ≤ E.group fun k => point (D + ε • growth q B w) k (s.point k)
  complement : ∀ {s : Situation T.toSites q} (E : Elements s.scale fun k => G.pairingAt (s.δ k • T.primes q)) {D},
    Fits D → (∀ k, start k ≤ s.u k) → ∃ t, HasRate s.scale t (degree D / B.unit) ∧ ∀ m : E.El (AdicReg B r),
    (E.pair ((fun k => B.gen ^ t k) • m) 0 ∈ E.group fun k => point D k (s.point k)) → (fun k => B.gen ^ t k) • m = 0

namespace FarBoxes

variable {T q w R} (Z : FarBoxes T q w R) {s : Situation T.toSites q} (far : ∀ k, Z.start k ≤ s.u k) (E : s.Model G)
  {D : Radii B} {m : E.El (AdicReg B r)}

def system : BoxSystem B E (AdicReg B r) (r ^ 2) :=
  have crude D := Z.crude s D (x := s.point) far
  { box D := (E.group fun k => Z.point D k (s.point k)).comap (E.map fun _ => .inl _ _)
    isDef D := have := crude D; inferInstance
    dim_box {D} h := by
      have := crude D
      rw [← Z.dim_eq E h far]
      refine E.dim_eq_of_bijOn _ _ (E.map fun _ => .inl _ _) (fun _ h => h) (by simp) (E.forall_pair.2 fun m z h => ?_)
      obtain rfl := noDigits_eq E z
      exact ⟨m, by simpa using h, by simp⟩
    smul_mem' h h' size := by simpa using Z.smul_mem E h h' far size
    rank_le := rank_pow_le E }

theorem mem_box : m ∈ (Z.system far E).box D ↔ E.pair m 0 ∈ E.group fun k => Z.point D k (s.point k) := by
  simp [system]

include far in
theorem isBoxFamily (h : Fits D) : T.IsBoxFamily s (fun k => acts k R) (Z.point D) where
  isCrudeBox _ le := Z.crude s D fun k => (far k).trans (le k)
  equivariant x le g _ E m z := by
    obtain rfl := noDigits_eq E z
    refine ⟨Z.flat E h (fun k => (far k).trans (le k)) g, fun mem => ?_⟩
    have e (k : ℕ) : x k * ⟨0, g k⟩ * ⟨0, (g k)⁻¹⟩ = x k := by ext <;> simp
    have := Z.flat E (x := fun k => x k * ⟨0, g k⟩) h (fun k => by simpa using (far k).trans (le k)) (fun k => (g k)⁻¹)
      (by simpa only [e] using mem)
    rwa [E.map_map_eq_self (by simp [acts_acts])] at this

theorem acts_mem_box {j ε} {φ : ℕ → Pt K} (h : Fits D) (h' : Fits (D + ε • growth q B w)) (rate : HasRate s.scale j ε)
    (deg : ∀ k, (φ k).u = j k * log q) {z} (mem : E.pair m z ∈ E.group fun k => Z.point D k (s.point k * φ k)) :
    E.map (fun k => acts k R (T.gal (φ k).sheet)) m ∈ (Z.system far E).box (D + ε • growth q B w) := by
  obtain rfl := noDigits_eq E z
  have e (k : ℕ) : s.point k * φ k = .central (s.u k + j k * log q) * ⟨0, (φ k).sheet⟩ := by ext <;> simp [deg]
  simp only [e] at mem
  exact (Z.mem_box far E).2 (Z.nested E h h' far rate
    (Z.flat E h (fun k => le_add_of_le_of_nonneg (far k) (by positivity)) _ mem))

theorem eventually_good (h : Fits D) : ∀ᶠ s in T.generic q, ∀ far (E : s.Model G), (Z.system far E).Good D := by
  have unit := B.unit_pos
  have lt : degree D / B.unit < 1 := (div_lt_one unit).2 h.2
  obtain ⟨e, rate⟩ : ∃ e, ∀ S, HasRate S e (1 - degree D / B.unit) := ⟨_, fun _ => hasRate_ceil (by linarith)⟩
  refine (T.generic_injOn (q := q) (V := fun k => AdicReg B r k × NoDigits r)
    (fun k => (DistribSMul.toAddMonoidHom (AdicReg B r k) (B.gen ^ e k)).comp (.fst _ _))
    (fun k u => Z.point D k (.central u)) Z.start (fun s far => Z.crude s D far)
    fun s far E => E.forall_pair.2 fun m z mem zero => ?_).mono fun s inj far E e' η rate' le m mem zero => ?_
  · obtain rfl := noDigits_eq E z
    obtain ⟨t, ht, miss⟩ := Z.complement E h far
    simp only [E.comp_map, E.fst_map, E.fst_pair] at zero
    have rest : HasRate s.scale (fun k => k - t k) (1 - degree D / B.unit) := Scale.Small.mono ht fun k => by
      obtain le | le := le_total k (t k)
      · have : (k : ℝ) ≤ t k := by gcongr
        have : degree D / B.unit * k ≤ 1 * k := by gcongr
        simp only [Nat.sub_eq_zero_of_le le, Nat.cast_zero]
        rw [abs_sub_comm]; exact abs_le_abs (by linarith) (by linarith)
      · simp only [Nat.cast_sub le]; rw [abs_sub_comm]; exact (congrArg _ (by ring)).le
    obtain ⟨y, rfl⟩ := E.exists_map (f := fun k => DistribSMul.toAddMonoidHom (AdicReg B r k) (B.gen ^ t k))
      (g := fun k => DistribSMul.toAddMonoidHom (AdicReg B r k) (B.gen ^ (k - t k))) (fun k b (hb : B.gen ^ _ • b = 0) => by
        obtain le | le := le_total k (t k)
        · exact ⟨0, by simpa [le] using hb.symm⟩
        choose y hy using fun i j => exists_of_pow_smul_eq_zero (congrFun₂ hb i j)
        exact ⟨.of y, Matrix.ext (by simpa [Nat.sub_sub_self le] using hy)⟩)
      (pow_smul_eq_zero_of_rate E (rate _) rest le_rfl zero)
    exact E.pair_eq_zero.2 ⟨miss y mem, rfl⟩
  · refine (E.pair_eq_zero.1 (inj E _ ((Z.mem_box far E).1 mem) ?_)).1
    simp only [E.comp_map, E.fst_map, E.fst_pair]
    exact pow_smul_eq_zero_of_rate E rate' (rate _) (by rw [le_sub_comm, div_le_iff₀ unit]; linarith) zero

end FarBoxes

end FontaineMazurTheory.Local.Transport
