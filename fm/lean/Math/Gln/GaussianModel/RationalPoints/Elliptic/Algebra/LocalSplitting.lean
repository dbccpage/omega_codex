import Gln.GaussianModel.RationalPoints.Elliptic.Algebra.Forms
import Gln.GaussianModel.RationalPoints.Elliptic.Algebra.FibreRanks

noncomputable section
namespace GaussianFoundations.Points
open Module Submodule Matrix
variable {k : Type} [Field k] {ι α X : Type} [Finite ι] [Finite α] [Variety k X] {E : X → Submodule k (ι → k)}

def Spanned (E : X → Submodule k (ι → k)) : Prop := ∀ p, ∀ v ∈ E p, ∃ u : X → ι → k, Homog u ∧ (∀ q, u q ∈ E q) ∧ u p = v

omit [Finite ι] in
theorem Spanned.of_span {β : Type} {u : β → X → ι → k} (h : ∀ b, Homog (u b)) (e : ∀ p, E p = .span k (.range (u · p))) : Spanned E := by
  intro p v m
  rw [e] at m
  induction m using span_induction with
  | mem v m => exact m.elim fun b q => ⟨u b, h b, fun q => e q ▸ subset_span ⟨b, rfl⟩, q⟩
  | zero => exact ⟨_, .const 0, by simp, rfl⟩
  | smul c v _ ih =>
    obtain ⟨u, ⟨d, h⟩, m, rfl⟩ := ih
    exact ⟨c • u, ⟨d, fun i => (h i).const_mul c⟩, fun q => smul_mem _ c (m q), rfl⟩
  | add v v' _ _ ih ih' =>
    obtain ⟨u, ⟨d, h⟩, m, rfl⟩ := ih
    obtain ⟨u', ⟨d', h'⟩, m', rfl⟩ := ih'
    choose f hf one using fun d => IsForm.exists_eq_one d p
    exact ⟨fun q => f d' q • u q + f d q • u' q, ⟨d' + d, fun i => ((hf d').mul (h i)).add (((hf d).mul (h' i)).cast (add_comm ..))⟩,
      fun q => add_mem (smul_mem _ _ (m q)) (smul_mem _ _ (m' q)), by simp [one]⟩

theorem IsForm.matrix_mul {ι κ μ : Type} [Fintype κ] {A : X → Matrix ι κ k} {B : X → Matrix κ μ k} {d e} (h : ∀ a i, IsForm d (A · a i))
    (h' : ∀ a i, IsForm e (B · a i)) (a i) : IsForm (d + e) fun p => (A p * B p) a i := by
  simp only [Matrix.mul_apply]; exact .sum fun b _ => (h a b).mul (h' b i)

theorem exists_local_inverse {U : X → Matrix ι α k} {d p} (h : ∀ i b, IsForm d (U · i b)) (m : ∀ q x, act (U q) x ∈ E q)
    (onto : ∀ v ∈ E p, ∃ x, act (U p) x = v) (r : ∀ q, finrank k (E p) = finrank k (E q)) :
    ∃ (e : Idx X →₀ ℕ) (δ : X → k) (G : X → Matrix α ι k), IsForm (d + e) δ ∧ δ p ≠ 0 ∧ (∀ b i, IsForm e (G · b i)) ∧
      ∀ q, ∀ v ∈ E q, act (U q) (act (G q) v) = δ q • v := by
  have := Fintype.ofFinite ι
  have := Fintype.ofFinite α
  obtain ⟨f, g, hf, l, -⟩ := exists_frame (E p)
  generalize finrank k (E p) = n at f g hf l r
  obtain ⟨C, e⟩ : ∃ C : Matrix α (Fin n) k, U p * C = f := by
    choose x e using fun a => onto _ (hf (Pi.single a 1))
    exact ⟨(of x)ᵀ, Matrix.ext fun i a => by simpa [act_apply, mul_apply, Pi.single_apply] using congrFun (e a) i⟩
  let A q := g * (U q * C)
  have one : A p = 1 := ext_act fun x => by simp only [A, e, act_mul, l, act_one]
  have hA a b : IsForm d (A · a b) := .sum fun i _ => .const_mul (.sum fun c _ => (h i c).mul_const _) _
  obtain ⟨η, hη, η1⟩ := IsForm.exists_eq_one d p
  have adj a b : IsForm (∑ _ : Fin n, d) fun q => (η q • (A q).adjugate) a b := by
    simp only [Matrix.smul_apply, smul_eq_mul, adjugate_apply, ← det_updateRow_smul]
    exact .det fun c i => by by_cases e : c = b <;> simp [updateRow_apply, e, hA, hη.mul_const]
  have det := IsForm.det hA
  refine ⟨_, _, fun q => (A q).det • (C * (η q • (A q).adjugate) * g), hη.mul (det.mul det), by simp [η1, one],
    fun b i => det.mul ?_, fun q v hv => ?_⟩
  · simp only [Matrix.mul_apply]; exact .sum fun a _ => .mul_const (.sum fun c _ => (adj c a).const_mul _) _
  by_cases z : (A q).det = 0
  · simp [z]
  have inv (x : Fin n → k) : act (A q).adjugate (act g (act (U q) (act C x))) = (A q).det • x := by
    simp only [← act_mul, A, adjugate_mul, smul_act, act_one]
  have inj : Function.Injective (actₗ k (U q * C)) := fun x y e => smul_right_injective _ z (by
    simp only [actₗ_apply, act_mul] at e; simp only [← inv, e])
  obtain ⟨x, rfl⟩ : v ∈ LinearMap.range (actₗ k (U q * C)) := (eq_of_le_of_finrank_eq (by rintro _ ⟨x, rfl⟩; simp [act_mul, m])
    (by simpa [LinearMap.finrank_range_of_inj inj] using r q)).ge hv
  simp only [actₗ_apply, smul_act, act_mul, inv, act_smul]; module

theorem Spanned.exists_projection (h : Spanned E) (r : ∀ p q, finrank k (E p) = finrank k (E q)) (p) :
    ∃ (d : Idx X →₀ ℕ) (δ : X → k) (π : X → Matrix ι ι k), IsForm d δ ∧ δ p ≠ 0 ∧ (∀ a i, IsForm d (π · a i)) ∧ (∀ q v, act (π q) v ∈ E q) ∧
      ∀ q, ∀ v ∈ E q, act (π q) v = δ q • v := by
  obtain ⟨f, g, hf, -, e⟩ := exists_frame (E p)
  choose u hu m eu using fun a => h p _ (hf (Pi.single a 1))
  choose d hu using hu
  choose η hη one using fun a => IsForm.exists_eq_one (∑ b ∈ .erase .univ a, d b) p
  let U q := of fun i a => η a q * u a q i
  have hU i a : IsForm (∑ b, d b) (U · i a) := ((hη a).mul (hu a i)).cast (Finset.sum_erase_add _ _ (by simp))
  have mU q x : act (U q) x ∈ E q := by
    convert (E q).sum_mem (t := .univ) fun a _ => smul_mem _ (x a) (smul_mem _ (η a q) (m a q))
    ext; simp [act_apply, U, mul_comm]
  have eU : U p = f := by ext; simp [U, one, eu, act_apply, Pi.single_apply]
  obtain ⟨e, δ, G, hδ, n, hG, inv⟩ := exists_local_inverse hU mU (fun v m => ⟨_, eU ▸ e v m⟩) (r p)
  exact ⟨_, δ, fun q => U q * G q, hδ, n, IsForm.matrix_mul hU hG, by simp [act_mul, mU], by simpa [act_mul]⟩

protected theorem Spanned.perp (h : Spanned E) (r : ∀ p q, finrank k (E p) = finrank k (E q)) : Spanned fun p => perp (E p) := by
  have := Fintype.ofFinite ι
  intro p w hw
  obtain ⟨d, δ, π, hδ, n, hπ, m, e⟩ := h.exists_projection r p
  have adj q v : v ⬝ᵥ act (π q)ᵀ w = act (π q) v ⬝ᵥ w := by simp [act_eq_mulVec, dotProduct_mulVec, vecMul_transpose]
  have z : act (π p)ᵀ w = 0 := dotProduct_eq_zero _ fun v => by rw [dotProduct_comm, adj, mem_perp.1 hw _ (m p v)]
  refine ⟨fun q => (δ p)⁻¹ • (δ q • w - act (π q)ᵀ w), ⟨d, fun i => ?_⟩, fun q => mem_perp.2 fun v m => by simp [adj, e q v m], by simp [z, n]⟩
  exact ((hδ.mul_const _).sub (IsForm.act_const (A := fun q => (π q)ᵀ) (hπ · i) w)).const_mul _

theorem subbundle_iff_perp : Subbundle E ↔ (∀ p q, finrank k (E p) = finrank k (E q)) ∧ Spanned fun p => perp (E p) := by
  have := Fintype.ofFinite ι
  constructor
  · refine fun h => ⟨h.rank_eq, .of_span (u := fun u : {u : X → ι → k // Homog u ∧ ∀ q, u q ∈ perp (E q)} => u.1) (·.2.1) fun p => ?_⟩
    rw [← perp_perp (span ..)]; congr 1; ext v
    simp only [mem_perp_span, Set.forall_mem_range]
    refine ⟨fun m u => mem_iff_perp.1 m _ (u.2.2 p), fun z => by_contra fun n => ?_⟩
    obtain ⟨u, h, m, n⟩ := h.cut n
    exact n (by simpa [finsum_eq_sum_of_fintype, dotProduct, mul_comm] using z ⟨u, h, m⟩)
  · refine fun ⟨r, h⟩ => ⟨r, fun {p v} n => ?_⟩
    rw [mem_iff_perp] at n; push Not at n
    obtain ⟨w, m, n⟩ := n
    obtain ⟨u, h, m', rfl⟩ := h p w m
    exact ⟨u, h, m', by simpa [finsum_eq_sum_of_fintype, dotProduct, mul_comm] using n⟩

theorem subbundle_iff_spanned : Subbundle E ↔ (∀ p q, finrank k (E p) = finrank k (E q)) ∧ Spanned E :=
  subbundle_iff_perp.trans (and_congr_right fun r => ⟨fun h => by simpa using h.perp fun p q => by simp only [finrank_perp, r p q], (·.perp r)⟩)

theorem Subbundle.spanned (h : Subbundle E) : Spanned E := (subbundle_iff_spanned.1 h).2

end GaussianFoundations.Points
