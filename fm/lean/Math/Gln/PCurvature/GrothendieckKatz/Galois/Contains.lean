import Gln.PCurvature.GrothendieckKatz.Basic.Frobenius

noncomputable section

open scoped Matrix

namespace GrothendieckKatz

namespace Contains

variable {k L ι : Type} [Field k] [Field L] [Algebra k L] [Fintype ι] {B : Subring L} {n p : ℕ}

variable (L) in
def largeSubrings : Filter (Subring L) where
  sets := {P | ∃ u : Set L, u.Finite ∧ ∀ B : Subring L, u ⊆ B → B ∈ P}
  univ_sets := ⟨∅, Set.finite_empty, fun _ _ => trivial⟩
  sets_of_superset := fun ⟨u, hu, h⟩ hle => ⟨u, hu, fun B hB => hle (h B hB)⟩
  inter_sets := fun ⟨u, hu, h⟩ ⟨u', hu', h'⟩ => ⟨u ∪ u', hu.union hu', fun B hB =>
    ⟨h B (Set.subset_union_left.trans hB), h' B (Set.subset_union_right.trans hB)⟩⟩

theorem eventually_mem (z : L) : ∀ᶠ B in largeSubrings L, z ∈ B :=
  ⟨{z}, Set.finite_singleton z, fun _ h => h rfl⟩

theorem eventually_forall_mem (z : ι → L) : ∀ᶠ B in largeSubrings L, ∀ i, z i ∈ B :=
  Filter.eventually_all.2 fun i => eventually_mem (z i)

def multiples (B : Subring L) (p : ℕ) : AddSubgroup L :=
  B.toAddSubgroup.map (AddMonoidHom.mulLeft (p : L))

theorem mem_multiples {z : L} : z ∈ multiples B p ↔ ∃ b ∈ B, p * b = z := Iff.rfl

theorem sub_mem_multiples {y z : L} : y - z ∈ multiples B p ↔ ∃ b ∈ B, y = z + p * b :=
  mem_multiples.trans <| exists_congr fun _ =>
    and_congr_right' (eq_comm.trans sub_eq_iff_eq_add')

theorem mul_mem_multiples {y z : L} (hy : y ∈ multiples B p) (hz : z ∈ B) :
    y * z ∈ multiples B p := by
  obtain ⟨b, hb, rfl⟩ := mem_multiples.1 hy
  exact mem_multiples.2 ⟨b * z, mul_mem hb hz, (mul_assoc _ _ _).symm⟩

theorem eventually_apply_mem_multiples (ℓ : Module.Dual L (ι → L)) : ∀ᶠ B in largeSubrings L,
    ∀ (p : ℕ) (v : ι → L), (∀ s, v s ∈ multiples B p) → ℓ v ∈ multiples B p := by
  classical
  filter_upwards [eventually_forall_mem fun s => ℓ fun t => if s = t then 1 else 0] with B hB p v hv
  rw [LinearMap.pi_apply_eq_sum_univ]
  exact sum_mem fun s _ => mul_mem_multiples (hv s) (hB s)

theorem sum_choose_sub_mem (hp : p.Prime) (f : ℕ → L) (hf : ∀ i, f i ∈ B) :
    ∑ i ∈ Finset.range (p + 1), p.choose i * f i - f p - f 0 ∈ multiples B p := by
  obtain ⟨r, rfl⟩ := Nat.exists_eq_add_one.2 hp.pos
  rw [Finset.sum_range_succ, Finset.sum_range_succ']
  simp only [Nat.choose_self, Nat.choose_zero_right, Nat.cast_one, one_mul, add_sub_cancel_right]
  refine sum_mem fun i hi => mul_mem_multiples ?_ (hf _)
  obtain ⟨m, hm⟩ := hp.dvd_choose_self i.add_one_ne_zero (by simpa using hi)
  exact mem_multiples.2 ⟨m, natCast_mem B m, by rw [hm, Nat.cast_mul]⟩

def nabla (D : Derivation k L L) (M : Matrix ι ι L) : (ι → L) →+ ι → L :=
  AddMonoidHom.mk' (fun w => D ∘ w + M *ᵥ w) fun v w => by
    ext s
    simp only [Matrix.mulVec_add, Pi.add_apply, Function.comp_apply, map_add]
    ring

theorem nabla_apply (D : Derivation k L L) (M : Matrix ι ι L) (w : ι → L) (s : ι) :
    nabla D M w s = D (w s) + (M *ᵥ w) s := rfl

theorem nabla_smul (D : Derivation k L L) (M : Matrix ι ι L) (f : L) (w : ι → L) :
    nabla D M (f • w) = D f • w + f • nabla D M w := by
  ext s
  simp only [nabla_apply, Matrix.mulVec_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
    Derivation.leibniz]
  ring

variable [DecidableEq ι] {D D' : Derivation k L L} {M : Matrix ι ι L}

theorem iterate_nabla_single (m : ℕ) (t : ι) :
    (nabla D M)^[m] (Pi.single t 1) = fun s => iterMatrix D M m s t := by
  induction m with
  | zero => exact funext fun s => Pi.single_apply t 1 s
  | succ m ih =>
    rw [Function.iterate_succ_apply', ih]
    rfl

theorem iterate_nabla_apply (m : ℕ) (w : ι → L) (s : ι) : (nabla D M)^[m] w s =
    ∑ i ∈ Finset.range (m + 1), m.choose i * (iterMatrix D M (m - i) *ᵥ (D^[i] ∘ w)) s := by
  have hw : (nabla D M)^[m] w = ∑ t, (nabla D M)^[m] (w t • Pi.single t 1) := by
    conv_lhs => rw [pi_eq_sum_univ' w]
    exact map_sum (AddMonoidHom.mk' (nabla D M)^[m] (iterate_map_add (nabla D M) m)) _ _
  simp only [hw, iterate_smul (nabla_smul D M), iterate_nabla_single, Finset.sum_apply,
    Pi.smul_apply]
  rw [Finset.sum_comm]
  simp only [Matrix.mulVec, dotProduct, Finset.mul_sum, nsmul_eq_mul, smul_eq_mul,
    Function.comp_apply, mul_comm (iterMatrix D M _ _ _)]

theorem iterMatrix_apply_mem (hD : Set.MapsTo D B B) (hM : ∀ s t, M s t ∈ B) (m : ℕ) (s t : ι) :
    iterMatrix D M m s t ∈ B := by
  induction m generalizing s with
  | zero =>
    rw [iterMatrix, Matrix.one_apply]
    split_ifs <;> simp
  | succ m ih => exact B.add_mem (hD (ih s)) (B.sum_mem fun r _ => B.mul_mem (hM s r) (ih r))

theorem iterate_nabla_sub_mem (hp : p.Prime) (hD : Set.MapsTo D B B) (hM : ∀ s t, M s t ∈ B)
    {w : ι → L} (hw : ∀ s, w s ∈ B) (s : ι) :
    (nabla D M)^[p] w s - D^[p] (w s) - (iterMatrix D M p *ᵥ w) s ∈ multiples B p := by
  have h := sum_choose_sub_mem hp (fun i => (iterMatrix D M (p - i) *ᵥ (D^[i] ∘ w)) s) fun i =>
    B.sum_mem fun t _ => B.mul_mem (iterMatrix_apply_mem hD hM _ s t) (hD.iterate i (hw t))
  rw [iterate_nabla_apply]
  simpa [iterMatrix] using h

def lieActLinear (c : Construction) :
    Matrix (Fin n) (Fin n) L →ₗ[L] Matrix (c.Index n) (c.Index n) L where
  toFun := c.lieAct
  map_add' := c.lieAct_add
  map_smul' := c.lieAct_smul

theorem lieAct_apply_mem (c : Construction) {N : Matrix (Fin n) (Fin n) L} (hN : ∀ i j, N i j ∈ B)
    (s t : c.Index n) : c.lieAct N s t ∈ B := by
  obtain ⟨N', rfl⟩ : ∃ N' : Matrix (Fin n) (Fin n) B, N'.map B.subtype = N :=
    ⟨Matrix.of fun i j => ⟨N i j, hN i j⟩, rfl⟩
  rw [c.lieAct_map]
  exact (c.lieAct N' s t).2

structure IsPowerLift (B : Subring L) (p : ℕ) (D D' : Derivation k L L) : Prop where
  prime : p.Prime
  mapsTo : Set.MapsTo D B B
  iterate_eq : ∀ f ∈ B, ∃ b ∈ B, D^[p] f = D' f + p * b

variable {A : Derivation k L L → Matrix (Fin n) (Fin n) L}

theorem IsPowerLift.lieAct_sub_mem (h : IsPowerLift B p D D') (hB : DefinedOver A B)
    (c : Construction) {w : c.Index n → L} (hw : ∀ s, w s ∈ B) (s : c.Index n) :
    (c.lieAct (iterMatrix D (A D) p - A D') *ᵥ w -
      ((nabla D (c.lieAct (A D)))^[p] w - nabla D' (c.lieAct (A D')) w)) s ∈ multiples B p := by
  have h₁ := iterate_nabla_sub_mem h.prime h.mapsTo (lieAct_apply_mem c (hB D h.mapsTo)) hw s
  have h₂ := sub_mem_multiples.2 (h.iterate_eq _ (hw s))
  have h₃ : ((iterMatrix D (c.lieAct (A D)) p - c.lieAct (iterMatrix D (A D) p)) *ᵥ w) s ∈
      multiples B p :=
    AddSubgroup.sum_mem _ fun t _ => mul_mem_multiples
      (sub_mem_multiples.2 (iterMatrix_lieAct h.prime B D h.mapsTo _ (hB D h.mapsTo) c s t)) (hw t)
  have hsub (N N' : Matrix (Fin n) (Fin n) L) : c.lieAct (N - N') = c.lieAct N - c.lieAct N' :=
    (lieActLinear c).map_sub N N'
  convert neg_mem (add_mem (add_mem h₁ h₂) h₃) using 1
  simp only [hsub, Matrix.sub_mulVec, Pi.sub_apply, nabla_apply]
  ring

variable (A) in
def equations : Submodule L (Module.Dual L (Matrix (Fin n) (Fin n) L)) where
  carrier := {ℓ | ∀ᶠ B in largeSubrings L, ∀ (p : ℕ) (D D' : Derivation k L L),
    IsPowerLift B p D D' → ℓ (iterMatrix D (A D) p - A D') ∈ multiples B p}
  zero_mem' := by simp
  add_mem' hℓ hℓ' := by
    rw [Set.mem_ofPred_eq] at hℓ hℓ' ⊢
    filter_upwards [hℓ, hℓ'] with B hB hB' p D D' h
    exact (multiples B p).add_mem (hB p D D' h) (hB' p D D' h)
  smul_mem' z ℓ hℓ := by
    rw [Set.mem_ofPred_eq] at hℓ ⊢
    filter_upwards [hℓ, eventually_mem z] with B hB hz p D D' h
    rw [LinearMap.smul_apply, smul_eq_mul, mul_comm]
    exact mul_mem_multiples (hB p D D' h) hz

theorem mem_equations {ℓ : Module.Dual L (Matrix (Fin n) (Fin n) L)} : ℓ ∈ equations A ↔
    ∀ᶠ B in largeSubrings L, ∀ (p : ℕ) (D D' : Derivation k L L), IsPowerLift B p D D' →
      ℓ (iterMatrix D (A D) p - A D') ∈ multiples B p := Iff.rfl

theorem eventually_pCurvatureMem {𝔥 : Set (Matrix (Fin n) (Fin n) L)}
    (h𝔥 : ∀ N, (∀ ℓ ∈ equations A, ℓ N = 0) → N ∈ 𝔥) :
    ∀ᶠ B : Subring L in largeSubrings L, ∀ p : ℕ, p.Prime → PCurvatureMem A 𝔥 B p := by
  obtain ⟨π, hπ⟩ := (equations A).dualCoannihilator.subtype.exists_leftInverse_of_injective
    (Submodule.ker_subtype _)
  have hmem (i j : Fin n) : Matrix.entryLinearMap L L i j ∘ₗ
      (LinearMap.id - (equations A).dualCoannihilator.subtype ∘ₗ π) ∈ equations A := by
    refine (Subspace.dualCoannihilator_dualAnnihilator_eq (W := equations A)).le
      ((Submodule.mem_dualAnnihilator _).2 fun N hN => ?_)
    have hfix : π N = ⟨N, hN⟩ := LinearMap.congr_fun hπ ⟨N, hN⟩
    simp [hfix]
  simp only [mem_equations, ← Filter.eventually_all] at hmem
  filter_upwards [hmem] with B hB p hp D D' hD _ hpow
  exact ⟨π (iterMatrix D (A D) p - A D'), h𝔥 _ ((Submodule.mem_dualCoannihilator _).1 (π _).2),
    fun i j => sub_mem_multiples.1 (hB i j p D D' ⟨hp, hD, hpow⟩)⟩

variable [CharZero k] [Algebra.EssFiniteType k L]

theorem eventually_definedOver (hA : IsConnection A) :
    ∀ᶠ B : Subring L in largeSubrings L, DefinedOver A B := by
  obtain ⟨d, x, hx⟩ := exists_basis k L
  obtain ⟨δ, hδ⟩ := exists_dual hx
  filter_upwards [eventually_forall_mem x,
    eventually_forall_mem fun t : Fin d × Fin n × Fin n => A (δ t.1) t.2.1 t.2.2]
    with B hxB hAB D hD i j
  have hsum : D = ∑ l, D (x l) • δ l := by
    ext z
    rw [chain_rule hx hδ D z, ← Derivation.coeFnAddMonoidHom_apply (∑ l, D (x l) • δ l), map_sum]
    simp [mul_comm]
  have hAD : A D = ∑ l, A (D (x l) • δ l) :=
    (congrArg A hsum).trans (map_sum (AddMonoidHom.mk' A hA.add) _ _)
  simp only [hAD, hA.smul, Matrix.sum_apply]
  exact B.sum_mem fun l _ => B.mul_mem (hD (hxB l)) (hAB (l, i, j))

theorem mem_galoisLie_of_equations (hA : IsConnection A) (N : Matrix (Fin n) (Fin n) L)
    (hN : ∀ ℓ ∈ equations A, ℓ N = 0) : N ∈ galoisLie A := by
  intro c W hW w hw
  refine (Subspace.forall_mem_dualAnnihilator_apply_eq_zero_iff W _).1 fun ℓ hℓ => ?_
  refine hN (ℓ ∘ₗ (Matrix.mulVecBilin L L).flip w ∘ₗ lieActLinear c) (mem_equations.2 ?_)
  filter_upwards [eventually_definedOver hA, eventually_forall_mem w,
    eventually_apply_mem_multiples ℓ] with B hB hwB hℓB p D D' h
  have hmem : (nabla D (c.lieAct (A D)))^[p] w - nabla D' (c.lieAct (A D')) w ∈ W :=
    W.sub_mem (iterate_of_stable (· ∈ W) (hW D) hw p) (hW D' w hw)
  have hcong := hℓB p _ (h.lieAct_sub_mem hB c hwB)
  rw [ℓ.map_sub, (Submodule.mem_dualAnnihilator ℓ).1 hℓ _ hmem, sub_zero] at hcong
  exact hcong

end Contains

variable {k L : Type} [Field k] [CharZero k] [Field L] [Algebra k L] [Algebra.EssFiniteType k L]

theorem pCurvatureMem_galoisLie {n : ℕ} {A : Derivation k L L → Matrix (Fin n) (Fin n) L}
    (hA : IsConnection A) : ∃ u : Set L, u.Finite ∧ ∀ B : Subring L, u ⊆ B →
      DefinedOver A B ∧ ∀ p : ℕ, p.Prime → PCurvatureMem A (galoisLie A) B p :=
  (Contains.eventually_definedOver hA).and
    (Contains.eventually_pCurvatureMem (Contains.mem_galoisLie_of_equations hA))

end GrothendieckKatz
