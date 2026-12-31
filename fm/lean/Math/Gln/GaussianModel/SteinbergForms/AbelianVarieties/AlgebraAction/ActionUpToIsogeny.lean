import Gln.GaussianModel.SteinbergForms.AbelianVarieties.AlgebraAction.Generator

noncomputable section
namespace SteinbergForms.Abelian
open Module Function Scheme Scheme.Hom NumberField
set_option linter.unusedSectionVars false

variable [Datum] {P : QPlace} {c : Col} {h : P.Over c} {X : Model (point {c}) order P} {φ ψ : X.fibre.Hom X.fibre} {α β : AddMonoid.End (Alg D Scal)}

local notation "gen" => (Cyclic.gen : D)

theorem mem_of_linear {E : Subring (End ℚ D)} (l : ∀ d, .mulLeft ℚ d ∈ E) (r : ∀ x, (action ∅).act x ∈ E) {e} (m : e ∈ commutingEndomorphisms) : e ∈ E := by
  obtain ⟨θ, inj⟩ := Hasse.generates_inv.exists_moved
  have (i : Fin n) (t : Finset (Fin n)) : ∃ f ∈ E, f ∈ commutingEndomorphisms ∧ f (gen ^ i.1) = 1 ∧ ∀ k ∈ t, k ≠ i → f (gen ^ k.1) = 0 := by
    induction t using Finset.induction with
    | empty => exact ⟨_, l (gen ^ i.1)⁻¹, mulLeft_mem _, by simp [gen_ne_zero]⟩
    | insert k t _ ih =>
      obtain ⟨f, a, b, one, z⟩ := ih
      obtain rfl | ne := eq_or_ne i k
      · exact ⟨f, a, b, one, by simpa⟩
      obtain ⟨g, u, v, w⟩ : ∃ g ∈ E, g ∈ commutingEndomorphisms ∧ ∀ j : Fin n,
          g (gen ^ j.1) = gen ^ j.1 * ofM (((frob⁻¹ ^ j.1) θ - (frob⁻¹ ^ k.1) θ) * ((frob⁻¹ ^ i.1) θ - (frob⁻¹ ^ k.1) θ)⁻¹) :=
        ⟨(action ∅).act ((frob⁻¹ ^ i.1) θ - (frob⁻¹ ^ k.1) θ)⁻¹ * (.mulLeft ℚ (ofM θ) - (action ∅).act ((frob⁻¹ ^ k.1) θ)), mul_mem (r _) (sub_mem (l _) (r _)),
          mul_mem (act_mem _) (sub_mem (mulLeft_mem _) (act_mem _)), fun j => by
          rw [map_mul ofM, ← mul_assoc, map_sub ofM, mul_sub (gen ^ _), gen_pow_mul, inv_pow frob j, ← AlgEquiv.mul_apply, mul_inv_cancel]; rfl⟩
      refine ⟨f * g, mul_mem a u, mul_mem b v, ?_, (Finset.forall_mem_insert ..).2 ⟨fun _ => by simp [w], fun j m n => ?_⟩⟩
      · rw [End.mul_apply, w, mul_inv_cancel₀ (sub_ne_zero.2 (inj.ne ne)), map_one, mul_one, one]
      · rw [End.mul_apply, w, mem_linears.1 b, z j m n, zero_mul]
  choose f a b one z using (this · .univ)
  convert sum_mem (t := .univ) fun i _ => mul_mem (l (e (gen ^ i.1))) (a i)
  refine LinearMap.ext (ofParts.surjective.forall.2 fun x => ?_)
  simp only [ofParts_apply, map_sum]
  refine Fintype.sum_congr _ _ fun i => ?_
  rw [LinearMap.sum_apply, Fintype.sum_eq_single i fun j n => by simp [mem_linears.1 (b _), z j i (by simp) n.symm]]
  simp [mem_linears.1 (b _), mem_linears.1 m, one]

variable (h X) in
def Times (φ : X.fibre.Hom X.fibre) (k : ℕ) (α : AddMonoid.End (Alg D Scal)) : Prop := ∀ a, φ.addr (h.omits.point order a) = k • h.omits.point order (α a)

theorem Times.comp {k l} (a : Times h X φ k α) (b : Times h X ψ l β) : Times h X (φ.comp ψ) (k * l) (α * β) := fun x => by
  rw [comp_addr, AddMonoidHom.comp_apply, b, map_nsmul, a, mul_nsmul]; rfl

theorem Times.nsmul {k} (a : Times h X φ k α) (l : ℕ) : Times h X (l • φ) (k * l) α := fun x => by rw [nsmul_addr, mul_nsmul, ← a]; rfl

theorem Times.add {k} (a : Times h X φ k α) (b : Times h X ψ k β) : Times h X (φ + ψ) k (α + β) := fun x =>
  congr($(a x) + $(b x)).trans (by rw [← nsmul_add, ← map_add]; rfl)

theorem Times.neg {k} (a : Times h X φ k α) : Times h X (-φ) k (-α) := fun x => congr(-$(a x)).trans (by rw [← neg_nsmul, ← map_neg]; rfl)

theorem exists_times (u : (point {c}).Hom (point {c})) (t : Continuous α) (e : ∀ a, α (Alg.of _ a) = Alg.of _ (u.map a)) : ∃ k > 0, ∃ φ, Times h X φ k α := by
  obtain ⟨k, φ, z, i⟩ := X.exists_nsmul_is X u
  obtain ⟨N, w, p⟩ := h.omits.exists_point_eq order
  refine ⟨k, z, φ, fun a => ?_⟩
  obtain ⟨d, x, y⟩ := (Alg.denseRange_of ⟨_, lam_mem 0⟩).exists_mem_open (((Addr.isOpen_multiples w).preimage (continuous_sub_right a)).inter
    ((Addr.isOpen_multiples w).preimage ((continuous_sub_right (α a)).comp t))) ⟨a, by simp⟩
  rw [← p _ _ x, ← p _ _ y, e, Omits.point_of, Omits.point_of, i, map_nsmul]

namespace Generator
variable (G : Generator h X)

theorem rep_eq (δ) : G.rep δ = G.twist⁻¹.1 * agree.symm (addr δ) * G.twist := by rw [← G.agree_rep, agree.symm_apply_apply]; simp [mul_assoc]

@[simp] theorem rep_ofM (x) : G.rep (ofM x) = Alg.of _ (ofM x) := by
  rw [rep_eq, ← agree_ofM, agree.symm_apply_apply, mul_assoc, ← (G.commute x).eq, Units.inv_mul_cancel_left]

theorem rep_smul (a : F) (δ) : G.rep (a • δ) = algebraMap F Scal a • G.rep δ := by
  rw [Algebra.smul_def, map_mul, ← (ofM : M →ₐ[F] D').commutes, rep_ofM, AlgHom.commutes, Alg.of_algebraMap, ← Algebra.smul_def]

theorem root_ne_zero : G.root ≠ 0 := fun e => by simpa [e, (Nat.pos_of_mul_pos_left G.weil.pos).ne', (map_ne_zero _).1 G.weil.ne_zero] using G.v_π (embeddingQbar c.1)

theorem bijective : Bijective G.pres.lin := G.pres.bijective Hasse.generates_inv (div_ne_zero G.root_ne_zero Cyclic.param_ne_zero) Cyclic.finrank_eq

def two : D →+ D' →+ AddMonoid.End (Alg D Scal) := .mk' (fun d => .mk' (fun δ => (AddMonoidHom.mulRight (G.rep δ)).comp (.mulLeft (Alg.of _ d)))
  fun _ _ => AddMonoidHom.ext fun _ => (congrArg _ (map_add G.rep ..)).trans (mul_add ..))
  fun d e => AddMonoidHom.ext fun δ => AddMonoidHom.ext fun a =>
    show Alg.of _ (d + e) * a * G.rep δ = Alg.of _ d * a * G.rep δ + Alg.of _ e * a * G.rep δ by simp [add_mul]

@[simp] theorem two_apply (d δ a) : G.two d δ a = Alg.of _ d * a * G.rep δ := rfl
theorem two_mul (d e δ ε) : G.two d δ * G.two e ε = G.two (d * e) (ε * δ) := DFunLike.ext _ _ (by simp [mul_assoc])
theorem two_one : G.two 1 1 = 1 := DFunLike.ext _ _ (by simp)

def normal : (Fin (n ^ 2) → D) →+ AddMonoid.End (Alg D Scal) := .mk' (fun z => ∑ k, G.two (z k) (basisD D' k)) (by simp [Finset.sum_add_distrib])

theorem two_mem_range (d δ) : G.two d δ ∈ G.normal.range := ⟨fun k => (basisD D').repr δ k • d, by
  conv_rhs => rw [← (basisD D').sum_repr δ, map_sum]
  rw [normal, AddMonoidHom.mk'_apply]
  exact Fintype.sum_congr _ _ fun k => DFunLike.ext _ _ fun a => by simp only [two_apply, rep_smul, Alg.of_smul, smul_mul_assoc, mul_smul_comm]⟩

def ring : Subring (AddMonoid.End (Alg D Scal)) where
  __ := G.normal.range
  one_mem' := G.two_one ▸ G.two_mem_range 1 1
  mul_mem' := by
    rintro _ _ ⟨x, rfl⟩ ⟨y, rfl⟩
    show (∑ k, _) * (∑ k, _) ∈ G.normal.range
    simp only [Finset.sum_mul_sum, two_mul]; exact sum_mem fun _ _ => sum_mem fun _ _ => G.two_mem_range ..

theorem two_mem (d δ) : G.two d δ ∈ G.ring := G.two_mem_range d δ

theorem normal_apply (z a) : G.normal z a = ∑ k, Alg.of _ (z k) * a * G.rep (basisD D' k) := AddMonoidHom.finsetSum_apply ..

theorem continuous (α : G.ring) : Continuous α.1 := by obtain ⟨_, z, rfl⟩ := α; exact .congr (by fun_prop) fun a => (G.normal_apply z a).symm

theorem ring_le {E : Subring _} (l : ∀ d x, G.two d (ofM x) ∈ E) (u : G.two gen G.pres.j ∈ E) : G.ring ≤ E := by
  have (i : ℕ) (d x) : G.two d (ofM x * G.pres.j ^ i) ∈ E := by
    induction i generalizing d with
    | zero => simpa using l d x
    | succ i ih => simpa [two_mul, gen_ne_zero, pow_succ, mul_assoc] using mul_mem u (ih (gen⁻¹ * d))
  rintro _ ⟨z, rfl⟩
  rw [normal, AddMonoidHom.mk'_apply]
  refine sum_mem fun k _ => ?_
  obtain ⟨x, e⟩ := G.bijective.2 (basisD D' k)
  rw [← e, G.pres.lin_apply, map_sum, G.pres_ι]; exact sum_mem fun _ _ => this ..

theorem exists_extension {e} (m : e ∈ commutingEndomorphisms) : ∃ α : G.ring, ∀ a, α.1 (Alg.of _ a) = Alg.of _ (e a) :=
  mem_of_linear (E := {
    carrier := {e | ∃ α : G.ring, ∀ a, α.1 (Alg.of _ a) = Alg.of _ (e a)}, one_mem' := ⟨1, fun _ => rfl⟩, zero_mem' := ⟨0, by simp⟩
    add_mem' := fun ⟨α, x⟩ ⟨β, y⟩ => ⟨α + β, fun a => congr($(x a) + $(y a)).trans (map_add (Alg.of Scal) ..).symm⟩
    neg_mem' := fun ⟨α, x⟩ => ⟨-α, fun a => congr(-$(x a)).trans (map_neg (Alg.of Scal) _).symm⟩
    mul_mem' := fun ⟨α, x⟩ ⟨β, y⟩ => ⟨α * β, by simp [x, y]⟩ })
    (fun d => ⟨⟨_, G.two_mem d 1⟩, by simp⟩) (fun x => ⟨⟨_, G.two_mem 1 (ofM x)⟩, by simp⟩) m

theorem exists_hom (α : G.ring) : ∃ k > 0, ∃ φ, Times h X φ k α :=
  G.ring_le (E := {
    carrier := {α | ∃ k > 0, ∃ φ, Times h X φ k α}, one_mem' := ⟨1, one_pos, 1, by simp [Times]⟩, zero_mem' := ⟨1, one_pos, 0, by simp [Times]⟩
    add_mem' := fun ⟨k, z, _, a⟩ ⟨l, w, _, b⟩ => ⟨_, mul_pos z w, _, (a.nsmul l).add (mul_comm l k ▸ b.nsmul k)⟩
    neg_mem' := fun ⟨k, z, _, a⟩ => ⟨k, z, _, a.neg⟩
    mul_mem' := fun ⟨_, z, _, a⟩ ⟨_, w, _, b⟩ => ⟨_, mul_pos z w, _, a.comp b⟩ })
    (fun d x => exists_times (mulHom {c} d (ofM x) (.inr ⟨x, rfl⟩)) (G.continuous ⟨_, G.two_mem ..⟩) (by simp))
    ⟨1, one_pos, G.hom, fun a => (G.realises a).trans (one_smul ..).symm⟩ α.2

theorem eq_zero_of_real {z : Fin (n ^ 2) → Mats} (e : ∀ a, ∑ k, z k * a * realMat (G.rep (basisD D' k)) = 0) : z = 0 := by
  ext k w i j
  refine Fintype.linearIndependent_iff.1 (linearIndependent_of_top_le_span_of_card_eq_finrank (R := ℂ) (b := fun k => realMat (G.rep (basisD D' k)) w) (fun x _ => ?_)
    (by simp [finrank_matrix, sq])) (z · w i j) (Matrix.ext fun a b => ?_) k
  · obtain ⟨y, rfl⟩ : ∃ y : Addr, (realSplit D lams w).mat (G.twist⁻¹.1 * agree.symm y * G.twist) = x :=
      ⟨agree (G.twist * (realSplit D lams w).single x * G.twist⁻¹.1), by
        simp only [agree.symm_apply_apply, mul_assoc, Units.inv_mul, mul_one, Units.inv_mul_cancel_left, Split.mat_single]⟩
    rw [← Alg.sum_coord y]
    simp only [map_sum, map_smul, Finset.mul_sum, Finset.sum_mul, mul_smul_comm, smul_mul_assoc, ← G.rep_eq, Split.mat_smul]
    exact (Submodule.mem_span_range_iff_exists_fun ℂ).2 ⟨_, rfl⟩
  · simpa [Matrix.sum_apply, Matrix.mul_apply, Matrix.single_apply, ite_and] using congr($(e fun _ => .single j a 1) w i b)

end Generator
end SteinbergForms.Abelian
