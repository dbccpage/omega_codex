import Gln.GaussianModel.Ramanujan.Laminations.Symbols.Division
import Gln.GaussianModel.Ramanujan.Laminations.Symbols.Cartier
import Gln.GaussianModel.Ramanujan.Variety.Smooth.FrobeniusPowerBases

noncomputable section

namespace RamanujanBound.Symbols

open TensorProduct Variety Covering Filter

variable {k Λ Γ : Type} [Field k] {X : Variety k} [Group Γ] {C : X.Covering Γ} [Ring Λ] [Algebra k Λ] {p d e : ℕ} {g h : X.G}

abbrev Idx (p d e : ℕ) : Type := Fin d → Fin (p ^ e)

variable (k p Λ) in
structure Twist where
  root : ℕ → Λ →+* Λ
  root_smul (e : ℕ) (c : k) (x : Λ) : root e (c ^ p ^ e • x) = c • root e x

variable (k) in
@[simps] def entry (α β : Idx p d e) : Mats Λ (Idx p d) →ₗ[k] Λ := ⟨⟨fun x => x e α β, fun _ _ => rfl⟩, fun _ _ => rfl⟩

theorem entry_bijective : Function.Bijective fun (x : Mats Λ (Idx p d)) (i : Σ e, Idx p d e × Idx p d e) => entry k i.2.1 i.2.2 x :=
  ⟨fun _ _ h => funext₃ fun e α β => congrFun h ⟨e, α, β⟩, fun x => ⟨fun e α β => x ⟨e, α, β⟩, rfl⟩⟩

theorem change_mul_sum {R ι : Type} [Ring R] [Algebra k R] [Fintype ι] {f : R →ₗ[k] Λ} {l l' : ι → R →ₗ[k] Λ}
    (H : ∀ a b, f (a * b) = ∑ i, l i a * l' i b) (Φ Ψ : C.Germs (X.A ⊗[k] R)) : change C f (Φ * Ψ) = ∑ i, change C (l i) Φ * change C (l' i) Ψ := by
  funext x n γ
  simp only [Finset.sum_apply, Pi.mul_apply, change, mapGerms_apply]
  induction Φ x n γ using pure_induction with
  | add _ _ a b => simp only [add_mul, map_add, a, b, Finset.sum_add_distrib]
  | pure o v =>
    induction Ψ x n γ using pure_induction with
    | add _ _ a b => simp only [mul_add, map_add, a, b, Finset.sum_add_distrib]
    | pure o v => simp [H, tmul_sum]

theorem change_mem_near {V W : Type} [AddCommGroup V] [Module k V] [AddCommGroup W] [Module k W] (f : V →ₗ[k] W) (φ : C.Germs (X.A ⊗[k] V))
    {q : Spot C} {j : ℕ} (H : ∀ i (χ : q.pt.Germ (C.I ^ i) →ₗ[k] k), (∀ a ∈ q.pt.ideal ^ j, ∀ o, χ (a • o) = 0) → f (test χ q.sheet φ) = 0) :
    change C f φ ∈ q.near j := mem_near.2 fun i => mem_of_contract _ fun χ z => by rw [← test_apply, test_change, H i χ z]

variable [hp : Fact p.Prime] [CharP k p] [IsAlgClosed k] (B : X.PBasis p d) (r : Twist k Λ p)

instance : Nonempty (Idx p d e) := ⟨fun _ => ⟨0, pow_pos hp.out.pos e⟩⟩

def coord (α : Idx p d e) : X.A ⊗[k] Λ →+ X.A ⊗[k] Λ :=
  liftAddHom (.mk' (fun a => .mk' (fun x => B.θ α a ⊗ₜ r.root e x) (by simp [tmul_add])) fun _ _ => by ext; simp [add_tmul]) fun c a x => by
    obtain ⟨c, rfl⟩ := IsAlgClosed.exists_pow_nat_eq c (pow_pos hp.out.pos e)
    simp only [AddMonoidHom.mk'_apply, r.root_smul, ← smul_tmul]
    simp only [Algebra.smul_def, map_pow, B.θ_mul]

omit [CharP k p] in
@[simp] theorem coord_tmul (α : Idx p d e) (a x) : coord B r α (a ⊗ₜ x) = B.θ α a ⊗ₜ r.root e x := rfl

omit [CharP k p] in
theorem isRoot_coord (α : Idx p d e) : IsRoot X (p ^ e) (coord B r α) := fun a m => by
  induction m with
  | tmul b x => simp [smul_tmul', B.θ_mul]
  | add _ _ a b => simp [a, b]

omit [CharP k p] in
theorem coord_mul (α : Idx p d e) (m) {n} (h : n ∈ X.constDeg Λ (p ^ e • g)) :
    ∑ β : Idx p d e, coord B r α (B.s.monomial B.u β • m) * coord B r β n = B.s.val ^ (B.b + d) • coord B r α (m * n) := by
  refine constDeg_induction h (fun b hb y => ?_) fun _ _ a b => by simp only [map_add, mul_add, Finset.sum_add_distrib, a, b, smul_add]
  induction m with
  | add _ _ a b => simp only [map_add, add_mul, Finset.sum_add_distrib, a, b, smul_add]
  | tmul a x =>
    simp only [smul_tmul', coord_tmul, Algebra.TensorProduct.tmul_mul_tmul, ← sum_tmul, smul_eq_mul, map_mul]
    rw [← B.θ_mul, mul_comm a, ← mul_assoc, ← B.sum_θ e hb]
    simp only [Finset.sum_mul, map_sum, mul_assoc, B.θ_mul, mul_comm (B.θ α _)]

variable [X.Projective]

variable (C) in
def cartier (α : Idx p d e) : C.Germs (X.A ⊗[k] Λ) →+ C.Germs (X.A ⊗[k] Λ) := (isRoot_coord B r α).germs C

theorem cartier_change (α : Idx p d e) {l l' : Λ →ₗ[k] Λ} (H : ∀ x, r.root e (l x) = l' (r.root e x)) (φ) :
    cartier C B r α (change C l φ) = change C l' (cartier C B r α φ) :=
  IsRoot.mapGerms_germs _ (fun m => by induction m <;> simp [*]) φ

theorem cartier_mem (α : Idx p d e) {φ} (h : φ ∈ C.formal (X.const Λ) (p ^ e • g)) : cartier C B r α φ ∈ C.formal (X.const Λ) (g + B.b • B.s.deg) :=
  IsRoot.germs_mem (M := X.const Λ) (N := X.const Λ) (isRoot_coord B r α) (fun _ _ h => constDeg_induction h
    (fun _ h _ => tmul_mem_constDeg (B.θ_mem _ h) _) fun _ _ a b => by rw [map_add]; exact add_mem a b) h

theorem cartier_near (α : Idx p d e) {q : Spot C} {φ j} (h : φ ∈ q.near (p ^ e * (width p q.pt.ideal * j))) : cartier C B r α φ ∈ q.near j :=
  mem_near.2 fun n => ((isRoot_coord B r α).isRoot_germ (C := C) q.pt n).mem (pow_width_le p e _ j) (mem_near.1 h _)

theorem Slight.rankLE {q : Spot C} {i j n : ℕ} {ρ : ℝ} {v : Idx p d e → C.Germs (X.A ⊗[k] Λ)} (s : Slight q (p ^ e * n) v ρ)
    (l : width p q.pt.ideal * j ≤ n) (χ : q.pt.Germ (C.I ^ i) →ₗ[k] k) (z : ∀ a ∈ q.pt.ideal ^ j, ∀ o, χ (a • o) = 0) :
    RankLE (.of fun α β : Idx p d e => test χ q.sheet (cartier C B r α (v β))) ρ := by
  refine s _ (r.root e) (fun α => (test χ q.sheet).toAddMonoidHom.comp (cartier C B r α)) (fun α φ x => ?_) fun α φ m => ?_ <;>
    simp only [AddMonoidHom.comp_apply, LinearMap.toAddMonoidHom_coe]
  · rw [mul_constant, cartier_change B r α (l' := .mulRight k (r.root e x)) (by simp), test_change, LinearMap.mulRight_apply]
  · rw [test_apply]; exact contract_eq_zero z (mem_near.1 (cartier_near B r α (near_mono m (Nat.mul_le_mul_left _ l))) i)

theorem cartier_mul (α : Idx p d e) (φ) {ψ} (h : ψ ∈ C.formal (X.const Λ) (p ^ e • g)) :
    ∑ β : Idx p d e, cartier C B r α (B.s.monomial B.u β • φ) * cartier C B r β ψ = B.s.val ^ (B.b + d) • cartier C B r α (φ * ψ) := by
  funext y n γ
  obtain ⟨s, hs, m, a⟩ := exists_pow_fraction p e (φ y (p ^ e * (width p C.I * n)) γ)
  obtain ⟨t, ht, m', hm, b⟩ := exists_pow_agree h y (p ^ e * (width p C.I * n)) γ
  replace b : t.val ^ p ^ e • ψ y _ γ = 1 ⊗ₜ m' := b.apply
  have h₁ (β : Idx p d e) : s.val • cartier C B r α (B.s.monomial B.u β • φ) y n γ = 1 ⊗ₜ coord B r α (B.s.monomial B.u β • m) :=
    IsRoot.smul_germs _ (by rw [tmul_smul, ← a]; simp only [Pi.smul_apply, smul_smul, mul_comm])
  have h₂ (β : Idx p d e) : t.val • cartier C B r β ψ y n γ = 1 ⊗ₜ coord B r β m' := IsRoot.smul_germs _ b
  have h₃ : (s.val * t.val) • cartier C B r α (φ * ψ) y n γ = 1 ⊗ₜ coord B r α (m * m') :=
    IsRoot.smul_germs _ (by simp only [Pi.mul_apply, mul_pow, ← smul_mul_smul_comm, a, b, Algebra.TensorProduct.tmul_mul_tmul, mul_one])
  rw [← Point.germ_cancel (s := s * t) (y.isPrime.mul_notMem hs ht)]
  simp only [Finset.sum_apply, Pi.mul_apply, Pi.smul_apply, Form.val_mul, Finset.smul_sum, ← smul_mul_smul_comm, h₁, h₂,
    Algebra.TensorProduct.tmul_mul_tmul, mul_one, ← tmul_sum]
  rw [coord_mul B r α m hm, smul_comm, h₃, tmul_smul]

variable (v w : ∀ e, Idx p d e → C.Germs (X.A ⊗[k] Λ))

def IsMatrix (Φ : C.Germs (X.A ⊗[k] Mats Λ (Idx p d))) : Prop := ∀ e (α β : Idx p d e), change C (entry k α β) Φ = cartier C B r α (v e β)

def columns : C.Germs (X.A ⊗[k] Lim Λ (Idx p d)) := change C (Lim.mkₐ _ k).toLinearMap (Classical.epsilon (IsMatrix B r v))

def HasDegree (g : X.G) : Prop := ∀ e β, v e β ∈ C.formal (X.const Λ) (p ^ e • g)

variable {v w} {B r}

theorem IsMatrix.eq {Φ} (H : IsMatrix B r v Φ) : columns B r v = change C (Lim.mkₐ _ k).toLinearMap Φ :=
  congrArg _ (eq_of_change _ entry_bijective.1 fun _ => (Classical.epsilon_spec ⟨Φ, H⟩ ..).trans (H ..).symm)

variable (B r)

theorem columns_one : columns B r (fun _ β => B.s.monomial B.u β • (1 : C.Germs (X.A ⊗[k] Λ))) = B.s.val ^ (B.b + d) • 1 := by
  rw [IsMatrix.eq (Φ := B.s.val ^ (B.b + d) • 1) fun e α β => ?_, map_smul, change_one]
  rw [← map_one (constant C), ← map_one (constant C), ← toGerms_tmul, ← toGerms_tmul, cartier, IsRoot.germs_toGerms, change_toGerms]
  by_cases c : α = β <;> simp [B.θ_monomial, c]

variable [C.Small] (hv : HasDegree v g)

include hv

theorem HasDegree.exists_matrix : ∃ Φ ∈ C.formal (X.const (Mats Λ (Idx p d))) (g + B.b • B.s.deg), IsMatrix B r v Φ := by
  obtain ⟨Φ, m, H⟩ := exists_of_change (C := C) (fun i : Σ e, Idx p d e × Idx p d e => entry k (Λ := Λ) i.2.1 i.2.2) entry_bijective.1 entry_bijective.2
    fun i => cartier_mem B r i.2.1 (hv i.1 i.2.2)
  exact ⟨Φ, m, fun e α β => H ⟨e, α, β⟩⟩

theorem columns_mem : columns B r v ∈ C.formal (X.const _) (g + B.b • B.s.deg) := let ⟨_, m, H⟩ := hv.exists_matrix B r; H.eq ▸ change_mem _ m

theorem columns_sub (hw : HasDegree w h) : columns B r (fun e β => v e β - w e β) = columns B r v - columns B r w := by
  obtain ⟨Φ, -, a⟩ := hv.exists_matrix B r
  obtain ⟨Ψ, -, b⟩ := hw.exists_matrix B r
  rw [a.eq, b.eq, ← map_sub]; exact IsMatrix.eq fun e α β => by rw [map_sub, map_sub, a, b]

theorem columns_smul (x : X.A) : columns B r (fun e β => x ^ p ^ e • v e β) = x • columns B r v := by
  obtain ⟨Φ, -, a⟩ := hv.exists_matrix B r
  rw [a.eq, ← map_smul]; exact IsMatrix.eq fun e α β => by rw [map_smul, a]; exact (IsRoot.isRoot_germs ..).symm

theorem shift_columns (γ : Γ) : columns B r (fun e β => C.shift γ (v e β)) = C.shift γ (columns B r v) := by
  obtain ⟨Φ, -, a⟩ := hv.exists_matrix B r
  rw [a.eq, shift_change]; exact IsMatrix.eq fun e α β => congrArg (C.shift γ) (a e α β)

theorem change_columns {l : Λ →ₗ[k] Λ} {l' : Lim Λ (Idx p d) →ₗ[k] _} (H : ∀ e x, r.root e (l x) = l (r.root e x))
    (H' : ∀ x : Mats Λ (Idx p d), l' (Lim.mk _ x) = Lim.mk _ fun e => (x e).map l) :
    columns B r (fun e β => change C l (v e β)) = change C l' (columns B r v) := by
  obtain ⟨Φ, -, a⟩ := hv.exists_matrix B r
  rw [a.eq, IsMatrix.eq (Φ := change C (.piMap fun _ => l.mapMatrix) Φ) fun e α β => ?_]
  · exact germs_eq fun _ _ _ _ => by simp only [contract_change]; exact (H' _).symm
  · rw [cartier_change B r α (H e), ← a, change_change, change_change]; rfl

theorem columns_mul {φ : ℕ → C.Germs (X.A ⊗[k] Λ)} (hφ : ∀ e, φ e ∈ C.formal (X.const Λ) (p ^ e • h)) :
    columns B r (fun e β => B.s.monomial B.u β • φ e) * columns B r v = B.s.val ^ (B.b + d) • columns B r fun e β => φ e * v e β := by
  obtain ⟨Φ, -, a⟩ := HasDegree.exists_matrix B r fun e β => smul_mem_formal (B.monomial_mem β) (hφ e) (smul_add ..).symm
  obtain ⟨Ψ, -, b⟩ := hv.exists_matrix B r
  obtain ⟨Θ, -, c⟩ := HasDegree.exists_matrix B r fun e β => mul_mem_formal (hφ e) (hv e β) (smul_add ..).symm
  rw [a.eq, b.eq, c.eq, ← change_mul, ← map_smul]
  refine congrArg _ (eq_of_change _ entry_bijective.1 fun ⟨e, α, β⟩ => ?_)
  rw [change_mul_sum (l := entry k α) (l' := (entry k · β)) fun _ _ => rfl]
  simp only [map_smul, a e, b e, c e, cartier_mul B r α _ (hv e β)]

theorem columns_near {q : Spot C} {j n : ℕ} {c : ℝ} (l : width p q.pt.ideal * j ≤ n) (s : ∀ e, Slight q (p ^ e * n) (v e) (c / p ^ e * (p ^ e) ^ d)) :
    columns B r v ∈ q.near j := by
  obtain ⟨Φ, -, a⟩ := hv.exists_matrix B r
  rw [a.eq]
  refine change_mem_near _ Φ fun i χ z => ?_
  have E e (α β : Idx p d e) : entry k α β (test χ q.sheet Φ) = test χ q.sheet (cartier C B r α (v e β)) := by rw [← test_change, a]
  generalize test χ q.sheet Φ = x at E
  rw [AlgHom.toLinearMap_apply, Lim.mkₐ_apply, Lim.mk_eq_zero]
  intro ε pos
  filter_upwards [((tendsto_pow_atTop_atTop_of_one_lt (Nat.one_lt_cast.2 hp.out.one_lt)).const_div_atTop c).eventually_le_const pos] with e small
  have := (s e).rankLE B r l χ z
  simp only [← E] at this
  refine this.mono ?_
  simp only [Fintype.card_fun, Fintype.card_fin, Nat.cast_pow]
  exact mul_le_mul_of_nonneg_right small (by positivity)

end RamanujanBound.Symbols
