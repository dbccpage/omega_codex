import Gln.GaussianModel.FormsAsCovers.QuantitativeTransport.Ambient.Subquotients
import Gln.GaussianModel.QuaternionForms.GlobalCurve.Chart.LinearFunctional

noncomputable section
namespace FormsAsCovers.Summit.Model
open GaussianFoundations GaussianFoundations.Laurent QuaternionForms Matrix MulOpposite
open GaussianFoundations.TestsBoundedBy (even odd)
open Grand.Variety (ev od)
open scoped ENNReal

variable {K M N α β γ κ : Type} [OpField K] [AddCommGroup M] [Module Kᵐᵒᵖ M] [AddCommGroup N] [Module Kᵐᵒᵖ N] [Fintype α] [Fintype β] [Fintype γ] {n : ℕ}

theorem exists_functionals {X : Submodule Kᵐᵒᵖ M} (h : Rk X ⊥ = n) : ∃ f : Fin n → M →ₗ[Kᵐᵒᵖ] K, Rk (X ⊓ (LinearMap.pi f).ker) ⊥ = 0 := by
  induction n generalizing X with
  | zero => exact ⟨0, le_zero_iff.1 ((Rk.mono_left inf_le_left).trans (mod_cast h.le))⟩
  | succ n ih =>
    obtain ⟨π, -, d⟩ := Global.Charts.exists_dense (X := X) (Y := ⊥) (by simp [h])
    have a := Rk.add_of_le (le_top (a := X.map π)) bot_le
    have b := Rk.map_add_ker π X
    rw [d, zero_add, Rk_top] at a
    rw [a, h, Nat.cast_succ, add_comm, ENNReal.add_left_inj (by simp)] at b
    obtain ⟨f, z⟩ := ih b
    refine ⟨Fin.cons π f, le_zero_iff.1 (z ▸ Rk.mono_left fun v m => ⟨⟨m.1, congrFun m.2 0⟩, funext fun i => congrFun m.2 i.succ⟩)⟩

theorem exists_embedding (h : Rk (⊤ : Submodule Kᵐᵒᵖ M) ⊥ ≤ n) : ∃ ι : M →ₗ[Kᵐᵒᵖ] Fin n → K, Rk ι.ker ⊥ = 0 := by
  obtain ⟨r, e⟩ : ∃ r : NNReal, ↑r = Rk (⊤ : Submodule Kᵐᵒᵖ M) ⊥ := ⟨_, ENNReal.coe_toNNReal (ne_top_of_le_ne_top (by simp) h)⟩
  have l : (r : ℝ) ≤ n := mod_cast e.trans_le h
  obtain ⟨c, -, k⟩ := exists_idempotent K (r := (n - r) / n) (by bound) (by bound)
  obtain ⟨f, z⟩ := exists_functionals (n := n) (X := (⊤ : Submodule Kᵐᵒᵖ M).prod (Mx.img (diagonal fun _ : Fin n => c))) <| by
    have : n * ((n - r) / n) = (n - r : ℝ) := mul_div_cancel_of_imp' fun _ => by linarith [r.coe_nonneg]
    rw [← Submodule.prod_bot, Rk.prod]
    simp only [← e, Mx.Rk_img, Mx.rk_diagonal, rkOf_field, k, Fin.sum_const, nsmul_eq_mul, this]
    rw [← ENNReal.ofReal_coe_nnreal, ← ENNReal.ofReal_add r.coe_nonneg (by linarith)]; simp
  refine ⟨.pi f ∘ₗ .inl .., le_zero_iff.1 ?_⟩
  rw [← z, ← Rk.map_eq (LinearMap.inl_injective (M₂ := Fin n → K)), Submodule.map_bot]
  exact Rk.mono_left (Submodule.map_le_iff_le_comap.2 fun v m => ⟨⟨trivial, zero_mem _⟩, m⟩)

theorem eq_zero_of_null [IsLat K N] {X Y : Submodule Kᵐᵒᵖ M} (h : Rk X Y = 0) {f : M →ₗ[Kᵐᵒᵖ] N} (l : Y ≤ f.ker) : X ≤ f.ker :=
  ((saturated_bot (M := N)).comap f).eq_zero_iff.1 (le_zero_iff.1 (h ▸ Rk.anti_right l))

theorem exists_lin (f : (α → K) →ₗ[Kᵐᵒᵖ] β → K) : ∃ A : Matrix β α K, ∀ v, A *ᵥ v = f v := by
  classical
  refine ⟨.of fun j i => f (Pi.single i 1) j, fun v => ?_⟩
  conv_rhs => rw [show v = ∑ i, op (v i) • Pi.single i 1 by ext; simp [Pi.single_apply]]
  ext; simp [mulVec, dotProduct]

theorem mulVec_ext {A B : Matrix κ α K} (h : ∀ v, A *ᵥ v = B *ᵥ v) : A = B := by classical exact ext_of_mulVec_single fun _ => h _

structure Shows (ι : M →ₗ[Kᵐᵒᵖ] α → K) (E : Matrix α α K) : Prop where
  ker : Rk ι.ker ⊥ = 0
  fix (v) : E *ᵥ ι v = ι v
  dense : Rk (Mx.img E) ι.range = 0

variable {ι : M →ₗ[Kᵐᵒᵖ] α → K} {ι' : N →ₗ[Kᵐᵒᵖ] β → K} {E : Matrix α α K} {E' : Matrix β β K}

theorem exists_shows (h : Rk ι.ker ⊥ = 0) : ∃ E, Shows ι E := (Mx.saturated_iff_img.1 (Rk.closed_closure ι.range)).imp fun E ⟨i, e⟩ =>
  ⟨h, fun v => by obtain ⟨x, q⟩ := Mx.mem_img.1 (e ▸ Rk.le_closure ι.range ⟨v, rfl⟩); rw [← q, mulVec_mulVec, i], e ▸ Rk.closure_self _⟩

namespace Shows
variable (h : Shows ι E)
include h

theorem ext {A B : Matrix β α K} (e : ∀ v, A *ᵥ ι v = B *ᵥ ι v) : A * E = B * E := mulVec_ext fun x => by
  simpa [sub_mulVec, sub_eq_zero] using eq_zero_of_null h.dense (f := Mx.lin A - Mx.lin B) (by rintro _ ⟨v, rfl⟩; simp [e]) (Mx.mem_img.2 ⟨x, rfl⟩)

theorem idem : E * E = E := by classical simpa using h.ext (A := E) (B := 1) (by simpa using h.fix)

theorem exists_matrix (f : M →ₗ[Kᵐᵒᵖ] β → K) : ∃ A : Matrix β α K, A * E = A ∧ ∀ v, A *ᵥ ι v = f v := by
  choose π e using fun j => Global.Charts.exists_through (X := ⊤) ι (.proj j ∘ₗ f) fun v _ z => congrFun (eq_zero_of_null h.ker (f := f) bot_le z) j
  obtain ⟨A, q⟩ := exists_lin (.pi π)
  exact ⟨A * E, by rw [Matrix.mul_assoc, h.idem], fun v => by rw [← mulVec_mulVec, h.fix, q]; exact funext (e · v trivial)⟩

theorem rank {f : M →ₗ[Kᵐᵒᵖ] N} (k : Rk ι'.ker ⊥ = 0) {A : Matrix β α K} (r : A * E = A) (e : ∀ v, A *ᵥ ι v = ι' (f v)) : Rk f.range ⊥ = .ofReal (Mx.rk A) := by
  have q : ι.range.map (Mx.lin A) = f.range.map ι' := by rw [← LinearMap.range_comp, ← LinearMap.range_comp]; exact congrArg _ (LinearMap.ext e)
  have z := (Rk.map_le (Mx.lin A) ..).trans h.dense.le
  rw [← Mx.img_mul, r, le_zero_iff] at z
  rw [← Mx.Rk_img, ← Rk.add_of_le (X := Mx.img A) (LinearMap.map_le_range (f := Mx.lin A) (p := ι.range)) bot_le, z, q, ← Rk.map_add_ker ι',
    le_zero_iff.1 ((Rk.mono_left inf_le_right).trans k.le), add_comm]

theorem exists_odd (e : ∀ (c : K) v, ev c • ι v ∈ ι.range) : ∃ F, Lies (.range odd) F ∧ Shows ι F := by
  classical
  obtain ⟨F, l, a, b⟩ := Rate.exists_odd E fun c => h.ext fun v => by
    obtain ⟨w, q⟩ := e c v
    rw [← mulVec_mulVec, show scalar α (ev c) *ᵥ ι v = ι w by rw [q]; ext; simp, h.fix]
  exact ⟨F, l, h.ker, fun v => by rw [← h.fix, mulVec_mulVec, a], le_zero_iff.1 (h.dense ▸ Rk.mono_left fun _ ⟨x, q⟩ => ⟨F *ᵥ x, by simpa [b] using q⟩)⟩

end Shows

theorem odd_mulVec {A : Matrix κ α K} (l : ∀ i j, Lies (.range odd) (A i j)) (c : K) (v : α → K) : A *ᵥ (ev c • v) = ev c • (A *ᵥ v) := funext fun i => by
  simp only [mulVec, dotProduct, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  obtain ⟨t, e⟩ := Grand.Variety.exists_oddEmbedding_eq (l i j)
  exact e ▸ ((Grand.Variety.evenEmbedding_apart_oddEmbedding c t).commute.left_comm _).symm

theorem exists_compress (i : E * E = E) (l : Mx.rk E ≤ n) : ∃ (U : Matrix (Fin n) α K) (V : Matrix α (Fin n) K), V * U = E := by
  have := Mx.rk_nonneg E
  obtain ⟨c, j, k⟩ := exists_idempotent K (r := Mx.rk E / n) (by bound) (by bound)
  obtain ⟨V, U, e, -⟩ := Mx.exists_equivalent (q := diagonal fun _ : Fin n => c) i (by simp [j]) <| by
    simpa [k] using (mul_div_cancel_of_imp' fun _ => by linarith).symm
  exact ⟨U, V, e⟩

variable {ρ : κ → M → M} {ρ' : κ → N → N} {c : κ → K}

def IsEven (ρ : κ → M → M) (c : κ → K) (ι : M →ₗ[Kᵐᵒᵖ] α → K) : Prop := Rk ι.ker ⊥ = 0 ∧ ∀ k v, ι (ρ k v) = ev (c k) • ι v

theorem IsEven.exists_odd (h : IsEven ρ c ι) (onto : Function.Surjective c) : ∃ F, Lies (.range odd) F ∧ Shows ι F :=
  (exists_shows h.1).elim fun _ s => s.exists_odd (onto.forall.2 fun k v => ⟨_, h.2 k v⟩)

omit [Fintype α] in
theorem IsEven.sub (h : IsEven ρ c ι) {f : N →ₗ[Kᵐᵒᵖ] M} (z : Rk f.ker ⊥ = 0) (e : ∀ k v, f (ρ' k v) = ρ k (f v)) : IsEven ρ' c (ι ∘ₗ f) :=
  ⟨Rk.zero_trans (le_zero_iff.1 ((Rk.comap_le f ι.ker ⊥).trans h.1.le)) z, by simp [e, h.2]⟩

theorem IsEven.pi (h : IsEven ρ c ι) : ∃ (n : ℕ) (j : (β → M) →ₗ[Kᵐᵒᵖ] Fin n → K), IsEven (fun k v i => ρ k (v i)) c j := by
  let e := (Fintype.equivFin (β × α)).symm
  have := Rk.pi (fun _ : β => ι.ker) fun _ => ⊥
  simp only [h.1, Finset.sum_const_zero, Submodule.pi_univ_bot] at this
  exact ⟨_, .pi fun q => .proj (e q).2 ∘ₗ ι ∘ₗ .proj (e q).1, le_zero_iff.1 (this.le.trans' (Rk.mono_left fun v z i _ => funext fun k => by
    simpa using congrFun z (e.symm (i, k)))), fun k v => funext fun _ => congrFun (h.2 k _) _⟩

theorem IsEven.shrink (h : IsEven ρ c ι) (onto : Function.Surjective c) (l : Rk (⊤ : Submodule Kᵐᵒᵖ M) ⊥ ≤ n) : ∃ j : M →ₗ[Kᵐᵒᵖ] Fin n → K, IsEven ρ c j := by
  obtain ⟨F, o, s⟩ := h.exists_odd onto
  obtain ⟨G, rfl⟩ : ∃ G : Matrix α α K, G.map od = F := by
    choose G e using fun i j => Grand.Variety.exists_oddEmbedding_eq ((o.apply i).apply j)
    exact ⟨G, Matrix.ext e⟩
  have r := s.rank (f := .id) s.ker s.idem s.fix
  rw [LinearMap.range_id, Mx.rk_map (by simp)] at r
  obtain ⟨U, V, e⟩ := exists_compress (n := n) (E := G) (Matrix.map_injective (f := od) (AddMonoidHomClass.isometry_of_norm _ (by simp)).injective
    ((Matrix.map_mul ..).trans s.idem)) (by simpa [r] using l)
  refine ⟨Mx.lin (U.map od) ∘ₗ ι, le_zero_iff.1 (h.1.le.trans' (Rk.mono_left fun v (z : U.map od *ᵥ ι v = 0) => ?_)), fun k v => ?_⟩
  · rw [LinearMap.mem_ker, ← s.fix, ← e, Matrix.map_mul, ← mulVec_mulVec, z, mulVec_zero]
  · simpa [h.2] using odd_mulVec (A := U.map od) (fun _ _ => Grand.Variety.lies_range_odd_oddEmbedding _) (c k) (ι v)

theorem IsEven.quot (h : IsEven ρ c ι) (onto : Function.Surjective c) {ρ' : κ → N →ₗ[Kᵐᵒᵖ] N} {f : M →ₗ[Kᵐᵒᵖ] N} (z : Rk ⊤ f.range = 0)
    (e : ∀ k v, f (ρ k v) = ρ' k (f v)) : ∃ j : N →ₗ[Kᵐᵒᵖ] α → K, IsEven (ρ' ·) c j := by
  classical
  obtain ⟨F, o, s⟩ := (h.sub (f := f.ker.subtype) (ρ' := fun k v => ⟨ρ k v, by simp [e]⟩) (by simp) fun _ _ => rfl).exists_odd onto
  choose π p using fun i => Global.Charts.exists_through (X := ⊤) f (.proj i ∘ₗ (ι - Mx.lin F ∘ₗ ι)) fun v _ z => sub_eq_zero.2 (congrFun (s.fix ⟨v, z⟩) i).symm
  have q v : LinearMap.pi π (f v) = ι v - F *ᵥ ι v := funext (p · v trivial)
  generalize LinearMap.pi π = j at q
  refine ⟨j, Rk.zero_trans (Y := f.range ⊓ j.ker) (le_zero_iff.1 (by rw [Rk.inf_self, ← z]; exact Rk.mono_left le_top)) ?_, fun k w => ?_⟩
  · have a : Rk (j.ker.comap f) (f.ker ⊔ ι.ker) = 0 := by
      rw [← Rk.map_map, ← le_zero_iff, ← s.dense, LinearMap.range_comp, Submodule.range_subtype]
      exact Rk.mono_left (Submodule.map_le_iff_le_comap.2 fun v m => ⟨_, (sub_eq_zero.1 ((q v).symm.trans m)).symm⟩)
    have b := Rk.zero_trans a (Z := f.ker) (le_zero_iff.1 (by rw [Rk.self_sup, ← h.1]; exact Rk.anti_right bot_le))
    rwa [← Rk.map_bot, Submodule.map_comap_eq] at b
  · refine sub_eq_zero.1 (eq_zero_of_null z (f := j ∘ₗ ρ' k - ev (c k) • j) ?_ (Submodule.mem_top (x := w)))
    rintro _ ⟨v, rfl⟩
    simp [← e, q, h.2, odd_mulVec (A := F) fun i j => (o.apply i).apply j, smul_sub]

theorem rk_frobenius [Fintype κ] (A : Matrix α β K) (B : Matrix β γ K) (C : Matrix γ κ K) : Mx.rk (A * B) + Mx.rk (B * C) ≤ Mx.rk B + Mx.rk (A * B * C) := by
  have k {γ : Type} [Fintype γ] (B : Matrix β γ K) := Rk.map_add_ker (Mx.lin A) (Mx.img B)
  simp only [← Mx.img_mul, Mx.Rk_img] at k
  have l : Mx.img (B * C) ≤ Mx.img B := fun _ ⟨x, q⟩ => ⟨C *ᵥ x, by simpa using q⟩
  rw [← ENNReal.ofReal_le_ofReal_iff (add_nonneg (Mx.rk_nonneg _) (Mx.rk_nonneg _))]
  simp only [ENNReal.ofReal_add, Mx.rk_nonneg]
  grw [← k B, ← k (B * C), l, Matrix.mul_assoc]; exact le_of_eq (by ring)

end FormsAsCovers.Summit.Model
