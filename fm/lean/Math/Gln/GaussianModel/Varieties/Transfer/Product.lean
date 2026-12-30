import Gln.GaussianModel.Varieties.Transfer.MatrixAction
noncomputable section
namespace GaussianVarieties.Transfer
open Matrix GaussianCohomology Filter Topology
open Fintype (card)
open scoped Kronecker
variable {I 𝒪 B Λ J α Φ V ι κ : Type} [CommRing 𝒪] [CommRing B] [Ring Λ] [Fintype J] [Fintype α] [Fintype Φ] [DecidableEq Φ] [Fintype V] [DecidableEq V] [Fintype ι] [Fintype κ]

structure Near (r s : ℝ) (y : J → Matrix ι ι B) (q : J → Matrix κ κ B) : Prop where
  le : Below r y q
  ge : Below r q y
  left (j) : Small s (y j)
  right (j) : Small s (q j)

theorem Near.map {r s} {y : J → Matrix ι ι 𝒪} {q : J → Matrix κ κ 𝒪} (h : Near r s y (copies V q)) (e : 𝒪 →+* B) :
    Near r s (fun j => (y j).map e) (copies V fun j => (q j).map e) := by
  convert Near.mk (h.le.map e) (h.ge.map e) (fun j => (h.left j).map e) fun j => (h.right j).map e
  ext; simp [copies, one_apply, apply_ite e]

variable (Φ) in
@[simps] def oneKroneckerHom [DecidableEq ι] : Matrix ι ι B →+* Matrix (Φ × ι) (Φ × ι) B where
  toFun := (1 ⊗ₖ ·)
  map_one' := one_kronecker_one
  map_mul' := by simp [← mul_kronecker_mul]
  map_zero' := kronecker_zero _
  map_add' := kronecker_add _

theorem kron_single {Θ : V → Type} [∀ k, DecidableEq (Θ k)] (k) (a : Matrix (Θ k) (Θ k) B) (p q) :
    kron (Pi.mulSingle (M := fun k => Matrix (Θ k) (Θ k) B) k a) p q = a (p k) (q k) * ∏ j ∈ {k}ᶜ, (1 : Matrix _ _ B) (p j) (q j) := by
  rw [kron, of_apply, Fintype.prod_eq_mul_prod_compl k, Pi.mulSingle_eq_same]
  exact congrArg _ (Finset.prod_congr rfl (by simp +contextual))

def slot (Θ : V → Type) [∀ k, Fintype (Θ k)] [∀ k, DecidableEq (Θ k)] (k) : Matrix (Θ k) (Θ k) B →+* Matrix (∀ k, Θ k) (∀ k, Θ k) B where
  toFun a := kron (Pi.mulSingle (M := fun k => Matrix (Θ k) (Θ k) B) k a)
  map_one' := by rw [Pi.mulSingle_one]; exact kron_one
  map_mul' _ _ := by rw [Pi.mulSingle_mul, kron_mul]; rfl
  map_zero' := by ext; simp [kron_single]
  map_add' _ _ := by ext; simp [kron_single, add_mul]

theorem span_product {M : V → Type} [∀ k, Monoid (M k)] (φ : (∀ k, M k) →* Λ) {e : ∀ k, M k} (h : ∀ k, e k * e k = e k) : Λ ∙ φ e = ⨅ k, Λ ∙ φ (Pi.mulSingle k (e k)) := by
  let H (v : Λ) : Submonoid (∀ k, M k) := ⟨⟨{a | v * φ a = v}, by simp +contextual [← mul_assoc]⟩, by simp⟩
  refine le_antisymm (le_iInf fun k => (Submodule.span_singleton_le_iff_mem ..).2 (Submodule.mem_span_singleton.2 ⟨φ e, (map_mul ..).symm.trans (congrArg φ ?_)⟩))
    fun v m => Submodule.mem_span_singleton.2 ⟨v, Submonoid.pi_mem_of_mulSingle_mem (H := H v) e fun k => ?_⟩
  · ext j; obtain rfl | n := eq_or_ne j k <;> simp [*]
  · obtain ⟨v, rfl⟩ := Submodule.mem_span_singleton.1 ((Submodule.mem_iInf _).1 m k)
    simp [H, mul_assoc, ← map_mul, ← Pi.mulSingle_mul, h]

theorem ker_product {M : V → Type} [∀ k, Monoid (M k)] (φ : (∀ k, M k) →* Λ) {e : ∀ k, M k} (h : ∀ k, e k * e k = e k) :
    (LinearMap.mulRight Λ (φ e)).ker = ⨆ k, Λ ∙ (1 - φ (Pi.mulSingle k (e k))) := by
  refine le_antisymm (fun v (z : v * φ e = 0) => ?_) (iSup_le fun k => (Submodule.span_singleton_le_iff_mem ..).2 ?_)
  · let Y := ⨆ k, Λ ∙ (1 - φ (Pi.mulSingle k (e k)))
    let H : Submonoid (∀ k, M k) := ⟨⟨{a | 1 - φ a ∈ Y}, fun {a b} x y => by simpa [mul_sub] using Y.add_mem x (Y.smul_mem (φ a) y)⟩, by simp⟩
    have : 1 - φ e ∈ Y := Submonoid.pi_mem_of_mulSingle_mem (H := H) e fun k => Submodule.mem_iSup_of_mem k (Submodule.mem_span_singleton_self _)
    simpa [mul_sub, z] using Y.smul_mem v this
  · have : Pi.mulSingle k (e k) * e = e := by ext j; obtain rfl | n := eq_or_ne j k <;> simp [*]
    simp [← map_mul, this, sub_mul]

namespace Action
variable {l : Ultrafilter I} {Ω Ω' : I → Type} [∀ i, Fintype (Ω i)] [∀ i, DecidableEq (Ω i)] [∀ i, Fintype (Ω' i)] [∀ i, DecidableEq (Ω' i)]

def comap (𝒜 : Action B Λ l Ω) (φ : ∀ i, Matrix (Ω' i) (Ω' i) 𝒪 →+* Matrix (Ω i) (Ω i) B) : Action 𝒪 Λ l Ω' :=
  ⟨𝒜.act.comp (.pi fun i => (φ i).comp (Pi.evalRingHom _ i)), fun h => 𝒜.congr (h.mono fun i => congrArg (φ i))⟩

theorem comap_act (𝒜 : Action B Λ l Ω) (φ : ∀ i, Matrix (Ω' i) (Ω' i) 𝒪 →+* _) (a) : (𝒜.comap φ).act a = 𝒜.act fun i => φ i (a i) := rfl

theorem product [Norm Λ] [Neumann Λ] {Θ : I → V → Type} [∀ i k, Fintype (Θ i k)] [∀ i k, DecidableEq (Θ i k)] (𝒜 : Action B Λ l fun i => Ω i × ∀ k, Θ i k) {f : J → α → Λ}
    (comm : ∀ a j p, Commute (𝒜.act a) (f j p)) {n c : V → I → ℕ} {vol : V → I → ℝ} {κ : V → ℝ} {θ s ρ : ℝ} {y : ∀ k i, J → Matrix (Θ i k) (Θ i k) B}
    {q : ∀ k i, J → Matrix (Fin (c k i)) (Fin (c k i)) B} {p : J → Matrix Φ Φ B} {Q : ∀ i, J → Matrix (Ω i) (Ω i) B} (hθ : 0 ≤ θ) (hs : 0 ≤ s) (hκ : ∀ k, 0 < κ k) (hρ : 0 < ρ)
    (t : ∀ k, Tendsto (fun i => n k i * vol k i / card (Θ i k)) l (𝓝 (κ k))) (t' : Tendsto (fun i => card (Ω i) / ∏ k, vol k i) l (𝓝 ρ))
    (near : ∀ k, ∀ᶠ i in l, Near (θ * (n k i * vol k i)) (s * (n k i * vol k i)) (y k i) (copies (Fin (n k i)) (q k i)))
    (iso : ∀ᶠ i in l, Below 0 (Q i) (fun j => p j ⊗ₖ kron (q · i j)) ∧ Below 0 (fun j => p j ⊗ₖ kron (q · i j)) (Q i)) :
    |ρ * mrank (of fun a j => 𝒜.act (Q · j ⊗ₖ 1) * f j a) - (∏ k, κ k)⁻¹ *
      mrank (of fun (a : α × Φ) (j : J × Φ) => (𝒜.act fun i => p j.1 a.2 j.2 • 1 ⊗ₖ kron (y · i j.1)) * f j.1 a.1)| ≤ 2 * card J * card Φ * ((θ + s) ^ card V - s ^ card V) := by
  have pos : 0 < ∏ k, κ k := Finset.prod_pos fun k _ => hκ k
  have hε : 0 ≤ (θ + s) ^ card V - s ^ card V := sub_nonneg.2 (by gcongr; linarith)
  replace t := tendsto_finsetProd .univ fun k _ => t k
  simp only [Finset.prod_div_distrib, Finset.prod_mul_distrib] at t
  let A (i j) := p j ⊗ₖ copies (Ω i) (fun j => kron (y · i j)) j
  let A' (i j) : Matrix (Unit × Ω i × ∀ k, Θ i k) (Unit × Ω i × ∀ k, Θ i k) B := (Q i j ⊗ₖ 1).submatrix (·.2) (·.2)
  have a : 𝒜.rank f A' = mrank (of fun a j => 𝒜.act (Q · j ⊗ₖ 1) * f j a) := by
    rw [← mrank_submatrix _ (.prodPUnit α) (.prodPUnit J), rank]; exact congrArg mrank rfl
  have b : 𝒜.rank f A = mrank (of fun (a : α × Φ) (j : J × Φ) => (𝒜.act fun i => p j.1 a.2 j.2 • 1 ⊗ₖ kron (y · i j.1)) * f j.1 a.1) := by rw [rank]; exact congrArg mrank rfl
  rw [← a, ← b]
  clear a b
  have r : Tendsto (fun i => (card (Ω i × ∀ k, Fin (n k i)) / card (∀ k, Θ i k) : ℝ)) l (𝓝 (ρ * ∏ k, κ k)) := (t'.mul t).congr' <| (t'.eventually_ne hρ.ne').mono fun i h => by
    have := (div_ne_zero_iff.1 h).2
    simp; field_simp
  set ε := 2 * card Φ * ((θ + s) ^ card V - s ^ card V) * ∏ k, κ k
  have key : ∀ᶠ i in l, Below (ε * card (Ω i × ∀ k, Θ i k)) (A i) (copies (Ω i × ∀ k, Fin (n k i)) (Q i)) ∧
      Below (ε * card (Ω i × ∀ k, Θ i k)) (copies (Ω i × ∀ k, Fin (n k i)) (Q i)) (A i) := by
    filter_upwards [eventually_all.2 near, iso, t.eventually_ne pos.ne', t.eventually_le_const (lt_two_mul_self pos)] with i near iso ne le
    rw [div_le_iff₀ (lt_of_le_of_ne' (by positivity) (div_ne_zero_iff.1 ne).2)] at le
    have small : card Φ * (card (Ω i) * (∏ k, (θ * (n k i * vol k i) + s * (n k i * vol k i)) - ∏ k, s * (n k i * vol k i))) ≤ ε * card (Ω i × ∀ k, Θ i k) := by
      convert mul_le_mul_of_nonneg_left le (show 0 ≤ card Φ * card (Ω i) * ((θ + s) ^ card V - s ^ card V) by positivity) using 1 <;> simp [← add_mul, Finset.prod_mul_distrib, ε] <;> ring
    let e : (Ω i × ∀ k, Fin (n k i)) × Φ × (∀ k, Fin (c k i)) ≃ Φ × Ω i × ∀ k, Fin (n k i) × Fin (c k i) :=
      ⟨fun x => (x.2.1, x.1.1, fun k => (x.1.2 k, x.2.2 k)), fun x => ((x.2.1, fun k => (x.2.2 k).1), x.1, fun k => (x.2.2 k).2), fun _ => rfl, fun _ => rfl⟩
    have eq (j x z) : copies _ (fun j => p j ⊗ₖ kron (q · i j)) j x z = (p j ⊗ₖ copies (Ω i) (fun j => kron fun k => copies (Fin (n k i)) (q k i) j) j) (e x) (e z) := by
      simp only [copies, ← one_kronecker_one, ← kron_one]
      simp [kron, e, Finset.prod_mul_distrib]; ring
    exact ⟨(((((Below.kron (fun k => (near k).le) fun k => (near k).right).copies _).kronecker p).right (.of_eq e.symm e.symm (by simp [eq]))).right
      ((iso.2.copies _).mono (mul_zero _).le)).mono small,
      (((((Below.kron (fun k => (near k).ge) fun k => (near k).left).copies _).kronecker p).left (.of_eq e e eq)).left ((iso.1.copies _).mono (mul_zero _).le)).mono small⟩
  have le (i) : Below 0 (copies (∀ k, Θ i k) (Q i)) (A' i) := .of_eq (fun x => ((), x.2, x.1)) (fun x => ((), x.2, x.1)) (by simp [copies, A', mul_comm])
  have ge (i) : Below 0 (A' i) (copies (∀ k, Θ i k) (Q i)) := .of_eq (fun x => (x.2.2, x.2.1)) (fun x => (x.2.2, x.2.1)) (by simp [copies, A', mul_comm])
  have x := compare comm (by positivity) le_rfl (by positivity) r (key.mono fun i h => ⟨h.1, (le i).mono (zero_mul _).ge⟩)
  have z := compare comm le_rfl (by positivity) (by positivity) ((r.inv₀ (by positivity)).congr fun _ => inv_div ..) (key.mono fun i h => ⟨(ge i).mono (zero_mul _).ge, h.2⟩)
  rw [mul_zero, zero_add, le_inv_mul_iff₀ (by positivity)] at z
  rw [abs_sub_le_iff]
  constructor <;> refine le_of_mul_le_mul_left ?_ pos <;> rw [mul_sub, mul_inv_cancel_left₀ pos.ne'] <;> simp only [ε] at x z <;> linarith only [x, z]

end Action
end GaussianVarieties.Transfer
