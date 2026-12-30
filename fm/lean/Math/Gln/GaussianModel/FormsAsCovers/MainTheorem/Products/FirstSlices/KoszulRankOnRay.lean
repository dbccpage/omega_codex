import Gln.GaussianModel.FormsAsCovers.MainTheorem.Products.FirstSlices.GradedDensity
import Gln.GaussianModel.FormsAsCovers.MainTheorem.Products.FirstSlices.RegularSequence

noncomputable section

namespace FormsAsCovers.Summit.Products.First

open CategoryTheory QuaternionForms RamanujanBound Finset
open Summit.Model (block block_apply)
open scoped ENNReal

variable {R : Type} [Ring R] (Γ : Gauge R) {e k m n p T : ℕ}

theorem sum_le_of_leading {ι : Type} [Fintype ι] {V : ι → Type} [∀ i, AddCommGroup (V i)] [∀ i, Module R (V i)] (w : ι → ℕ) {X : Submodule R (∀ i, V i)}
    {Z : ∀ i, Submodule R (V i)} (h : ∀ i, Z i ≤ (X ⊓ .pi {j | j ≠ i ∧ w j ≤ w i} ⊥).map (.proj i)) : ∑ i, Γ (Z i) ⊥ ≤ Γ X ⊥ := by
  classical
  suffices ∀ s : Finset ι, ∑ i ∈ s, Γ (Z i) ⊥ ≤ Γ X (s.inf fun i => (LinearMap.proj i).ker) from (this _).trans (Γ.anti_right bot_le)
  intro s
  induction s using Finset.induction_on_max_value w with
  | empty => simp
  | insert a s n l ih =>
    rw [sum_insert n, inf_insert, inf_comm, Γ.inf_right, add_comm, ← Γ.map_bot]
    refine add_le_add ih (Γ.mono_left ((h a).trans (Submodule.map_mono (inf_le_inf_left _ (Finset.le_inf fun j m _ z => ?_)))))
    exact z j ⟨ne_of_mem_of_not_mem m n, l j m⟩

def leading (p m : ℕ) (U : Finset (Fin (e + 1))) := {α ∈ mons e (m + #U * p) | ∃ i, (∀ j ≤ i, j ∈ U) ∧ p ≤ α i}

theorem card_leading (big : (e + 1) * p ≤ m) : ∑ U : Finset (Fin (e + 1)), #(mons e (m + #U * p)) ≤ 2 * ∑ U : Finset (Fin (e + 1)), #(leading p m U) := by
  simp only [← fun U : Finset (Fin (e + 1)) => card_sdiff_add_card_eq_card (s := leading p m U) (filter_subset ..), sum_add_distrib, two_mul, add_le_add_iff_right, ← card_sigma]
  refine card_le_card_of_forall_subsingleton (fun a b => ∃ i : Fin (e + 1), i ∉ a.1 ∧ (∀ j < i, a.2 j < p) ∧
    b = ⟨insert i a.1, a.2 + Pi.single i p⟩) (fun ⟨U, α⟩ h => ?_) ?_
  · obtain ⟨a, bad⟩ := mem_sdiff.1 (mem_sigma.1 h).2
    replace bad i (k : ∀ j ≤ i, j ∈ U) : α i < p := not_le.1 fun q => bad (mem_filter.2 ⟨a, i, k, q⟩)
    obtain ⟨i, out, least⟩ := wellFounded_lt.has_min {i : Fin (e + 1) | i ∉ U} (not_forall.1 fun k => by
      have := sum_lt_sum_of_nonempty univ_nonempty fun i _ => bad i fun j _ => k j
      simp only [sum_const, card_fin, smul_eq_mul, mem_monomials₂] at this a; omega)
    have low j (k : j < i) : j ∈ U := by_contra (least j · k)
    refine ⟨_, mem_sigma.2 ⟨mem_univ _, mem_filter.2 ⟨?_, i, fun j k => ?_, by simp⟩⟩, i, out, fun j k => bad j fun _ q => low _ (q.trans_lt k), rfl⟩
    · dsimp only; rw [card_insert_of_notMem out, add_one_mul, ← add_assoc]; exact add_mem_monomials a (by simp)
    · exact mem_insert.2 (k.eq_or_lt.imp_right (low j))
  · rintro _ - ⟨U, α⟩ ⟨-, i, a, b, rfl⟩ ⟨V, β⟩ ⟨-, j, c, d, h⟩
    simp only [Sigma.mk.injEq, heq_eq_eq] at h b d
    obtain rfl : i = j := le_antisymm (not_lt.1 fun k => by have := congrFun h.2 j; have := b j k; simp_all [k.ne])
      (not_lt.1 fun k => by have := (congrFun h.2 i).symm; have := d i k; simp_all [k.ne])
    rw [add_right_cancel h.2, ← erase_insert (s := U) a, h.1, erase_insert c]

variable {G B S : Type} [AddCommGroup G] [DecidableEq G] [Ring B] [SetLike S B] [AddSubgroupClass S B] {𝒜 : G → S} [GradedRing 𝒜]
  (M : GrMod 𝒜 (ModuleCat.{0} R)) {h : G} {z : Fin (e + 1) → Subring.center B} {α : Fin (e + 1) → ℕ} {a : ℕ → G}

def monomial (z : Fin (e + 1) → Subring.center B) (α : Fin (e + 1) → ℕ) : Subring.center B := ∏ i, z i ^ α i

theorem monomial_add (α β) : monomial z (α + β) = monomial z β * monomial z α := by simp [monomial, pow_add, prod_mul_distrib, mul_comm]

@[simp] theorem monomial_single (i p) : monomial z (Pi.single i p) = z i ^ p := by simp [monomial, Pi.single_apply]

variable (𝒜) in
structure IsRay (a : ℕ → G) (h : G) (z : Fin (e + 1) → Subring.center B) : Prop where
  add (n m : ℕ) : m • h + a n = a (n + m)
  mem (i : Fin (e + 1)) : (z i).1 ∈ 𝒜 h

namespace IsRay

variable (ρ : IsRay 𝒜 a h z)
include ρ

theorem monomial_mem (k : α ∈ mons e m) : (monomial z α).1 ∈ 𝒜 (m • h) := by
  rw [← mem_monomials₂.1 k, monomial]
  induction (univ : Finset (Fin (e + 1))) using Finset.cons_induction with
  | empty => simpa using SetLike.one_mem_graded 𝒜
  | cons i s _ ih => rw [prod_cons, sum_cons, add_smul]; exact SetLike.mul_mem_graded (SetLike.pow_mem_graded _ (ρ.mem i)) ih

abbrev on : Graded R e where
  obj n := M.obj (a n)
  mul n n' α := (M.act (a n) (a n') (monomial z α)).hom
  one n := by simp [monomial]
  comp k _ i _ := by rw [monomial_add, Subring.coe_mul, M.act_mul _ _ (ρ.monomial_mem k) (i ▸ ρ.add ..)]; rfl

variable {M}

theorem spans {η : ℝ≥0∞} {N : ∀ n, Submodule R (M.obj (a n))} (step : ∀ j < m, Γ (N (k + j + 1)) (⨆ i, (N (k + j)).map (M.act _ _ (z i)).hom) ≤ η) :
    Γ (N (k + m)) ((ρ.on M).gen (k + m) (k := k) (N k)) ≤ ((e + 2) ^ m : ℕ) * η := by
  induction m with
  | zero => exact (Γ.eq_zero (Graded.gen_self (V := ρ.on M) (k := k)).ge).trans_le zero_le
  | succ m ih =>
    refine (Γ.triangle ..).trans ((add_le_add (step m m.lt_succ_self) ((Γ.iSup_le_sum ..).trans (sum_le_card_nsmul _ _ (((e + 2) ^ m : ℕ) * η) fun i _ => ?_))).trans ?_)
    · refine le_trans (Γ.anti_right ?_) ((Γ.map_le ..).trans (ih fun j l => step j (by omega)))
      simpa using! Graded.keeps_gen (V := ρ.on M) (k := k) (N k) (α := Pi.single i 1) (a := k + m) (m := 1) (by simp) rfl
    · rw [nsmul_eq_mul, ← mul_assoc, ← one_add_mul, card_fin]; gcongr; norm_cast
      linarith [Nat.one_le_pow m (e + 2) (by simp), pow_succ (e + 2) m]

theorem le_koszul {x : Fin (e + 1) → Subring.center B} (pow : ∀ i, x i = z i ^ p) (Y : Submodule R (M.obj (a k))) :
    ∑ U, Γ ((ρ.on M).span (leading p m U) (k + m + #U * p) Y) ⊥ ≤
      Γ (block M (fun U => a (k + m + #U * p)) (fun U => a (k + m + #U * p)) fun U T => (Koszul.coef x U T).1).range ⊥ := by
  refine sum_le_of_leading Γ (∑ i ∈ ·, i.1) fun U => Finset.sup_le fun α mem => ?_
  obtain ⟨deg, i, full, big⟩ := mem_filter.1 mem
  obtain ⟨T, out, rfl⟩ : ∃ T, i ∉ T ∧ insert i T = U := ⟨_, notMem_erase _ U, insert_erase (full i le_rfl)⟩
  obtain ⟨β, rfl⟩ := le_iff_exists_add'.1 (show Pi.single i p ≤ α from update_le_iff.2 ⟨big, by simp⟩)
  replace deg : β ∈ mons e (m + #T * p) := by simpa [card_insert_of_notMem out, sum_add_distrib, add_one_mul, ← add_assoc] using deg
  rintro _ ⟨v, -, rfl⟩
  have value w U : block M (fun U => a (k + m + #U * p)) (fun U => a (k + m + #U * p)) (fun U T => (Koszul.coef x U T).1) (Pi.single T w) U =
      M.act _ _ (Koszul.coef x U T).1 w := by rw [block_apply, Fintype.sum_eq_single T fun _ n => by simp [n], Pi.single_eq_same]
  refine ⟨_, ⟨⟨Pi.single T (Koszul.sign i (insert i T) • M.act _ _ (monomial z β) v), rfl⟩, fun U ⟨ne, le⟩ => ?_⟩, (value ..).trans ?_⟩
  · rw [SetLike.mem_coe, value, show Koszul.coef x U T = 0 from sum_eq_zero fun j m => ite_eq_right fun e => ?_]
    · simp
    subst e
    rw [sum_insert out, ← add_sum_erase _ _ m, add_le_add_iff_right] at le
    obtain e : j = i := (mem_insert.1 (full j le)).resolve_right (notMem_erase j U)
    exact ne (by rw [← e, insert_erase m])
  · rw [Koszul.coef, sum_insert out, ite_eq_left (erase_insert out), sum_eq_zero fun j m => ite_eq_right fun e => notMem_erase j _ (e ▸ m)]
    simp only [monomial_add, Subring.coe_mul, M.act_mul (b := a (k + m + #T * p)) _ _ (ρ.monomial_mem deg) (add_assoc k m _ ▸ ρ.add k _), add_zero, AddSubgroupClass.coe_zsmul, map_zsmul]
    simp [smul_smul, Koszul.sign_mul_self, pow]

end IsRay

end FormsAsCovers.Summit.Products.First
