import Gln.GaussianModel.Varieties.Descent.SubspaceExtensions
import Gln.GaussianModel.Varieties.Jets.ChangeOfAxes
import Gln.GaussianModel.Varieties.Jets.SplitComplex
noncomputable section
namespace GaussianVarieties.Descent
open GaussianCohomology Formula Jets Finset MulOpposite
open Fintype (card)
variable {N M σ τ ι : Type} [Ring N] [AddCommGroup M] [Module N M] [LinearOrder σ] [LinearOrder τ]

def Acyclic (x : σ → Module.End N M) (D : ℕ → Submodule N M) : Prop :=
  ∀ c : Finset σ → M, (∀ T, c T ∈ D #T) → kos x c = 0 → ∃ b : Finset σ → M, (∀ T, b T ∈ D #T) ∧ kos x b = c

section
variable {x : σ → Module.End N M} {D D' : ℕ → Submodule N M}

theorem kos_mem (h : ∀ j k, ∀ m ∈ D k, x j m ∈ D (k + 1)) {c : Finset σ → M} (m : ∀ T, c T ∈ D #T) (T) : kos x c T ∈ D #T :=
  kos_apply x c T ▸ sum_mem fun j k => zsmul_mem (card_erase_add_one k ▸ h j _ _ (m _)) _

theorem Acyclic.congr [Fintype σ] (h : Acyclic x D) (e : ∀ k ≤ card σ, D k = D' k) : Acyclic x D' := by
  simpa only [Acyclic, e _ (card_le_univ _)] using h

theorem Acyclic.retract (h : Acyclic x D) (o : Module.End N M) (c : ∀ j, Commute o (x j)) (into : ∀ k, ∀ m ∈ D k, o m ∈ D' k)
    (fix : ∀ k, ∀ m ∈ D' k, m ∈ D k ∧ o m = m) : Acyclic x D' := fun v m z =>
  let ⟨b, k, e⟩ := h v (fun T => (fix _ _ (m T)).1) z
  ⟨o.compLeft _ b, fun T => into _ _ (k T), by rw [← kos_comp fun j => LinearMap.congr_fun (c j), e]; exact funext fun T => (fix _ _ (m T)).2⟩

theorem Acyclic.sup (h : Acyclic x D) (h' : Acyclic x D') (k : Acyclic x (D ⊓ D')) (c : ∀ i j, Commute (x i) (x j)) (r : ∀ j k, ∀ m ∈ D k, x j m ∈ D (k + 1))
    (r' : ∀ j k, ∀ m ∈ D' k, x j m ∈ D' (k + 1)) : Acyclic x (D ⊔ D') := fun v m z => by
  choose a ma b mb e using fun T => Submodule.mem_sup.1 (m T)
  obtain rfl : a + b = v := funext e
  rw [map_add] at z
  obtain ⟨w, mw, e⟩ := k (kos x a) (fun T => ⟨kos_mem r ma T, eq_neg_of_add_eq_zero_left z ▸ neg_mem (kos_mem r' mb T)⟩) (kos_kos c a)
  obtain ⟨p, mp, ep⟩ := h (a - w) (fun T => sub_mem (ma T) (mw T).1) (by simp [e])
  obtain ⟨q, mq, eq⟩ := h' (w + b) (fun T => add_mem (mw T).2 (mb T)) (by simp [e, z])
  exact ⟨p + q, fun T => Submodule.add_mem_sup (mp T) (mq T), by simp [ep, eq, ← add_assoc]⟩

theorem acyclic_iff [Norm N] [Neumann N] [Fintype σ] [Module.Projective N M] (P : Axial σ N M) [∀ g, Module.Finite N (P.deg g)] (g) :
    Acyclic P.axis (fun k => P.deg (g + k)) ↔ P.defect g ≤ 0 := by
  have fin : P.Finite := fun _ => FinDim.ne_top
  have : Module.Finite N (P.chains g) := Module.Finite.iff_fg.2 (Submodule.fg_pi fun _ => Module.Finite.iff_fg.1 inferInstance)
  have : Module.Projective N (Finset σ → M) := .of_equiv' (DFinsupp.linearEquivFunOnFintype (M := fun _ => M))
  rw [← ENNReal.ofReal_eq_zero, Axial.ofReal_defect fin, Axial.homOf_one]
  refine ⟨fun h => gap_eq_zero fun c m => (h c (m.1 · trivial) m.2).imp fun _ => And.imp_left fun h T _ => h T, fun h c m z => ?_⟩
  exact (((LinearMap.le_ker_iff_map.2 (eq_bot_of_null h)).trans (Submodule.ker_mkQ _).le) ⟨fun T _ => m T, z⟩).imp fun _ => And.imp_left (· · trivial)
end

abbrev act [Module Nᵐᵒᵖ M] [SMulCommClass Nᵐᵒᵖ N M] (f : N) : Module.End N M := DistribSMul.toLinearMap N M (op f)

theorem commute_act [Module Nᵐᵒᵖ M] [SMulCommClass Nᵐᵒᵖ N M] {f g : N} (h : Commute f g) : Commute (act (M := M) f) (act g) := h.op.map (Module.toModuleEnd N M)

variable [Fintype ι] [Fintype σ] [Fintype τ]

structure Splitting (ops : ℤ → Set N) (z : σ → N) (c d : ℕ) (f g : ι → N) : Prop where
  axis_mem (j) : z j ∈ ops 1
  mem (i) : f i ∈ ops d
  zero (i k) : f i * g k = 0
  out : ∃ e : ι → ℤ, (∀ i, g i ∈ ops (e i)) ∧ ∀ j, ∃ h h' : ι → N, (∀ i, h i ∈ ops (c - e i) ∧ h' i ∈ ops (c - d)) ∧ ∑ i, g i * h i + ∑ i, h' i * f i = z j ^ c

def kernel (g : ι → N) : Submodule N N := ⨅ i, pre ⊥ (g i)

omit [Fintype ι] in
@[simp] theorem mem_kernel {g : ι → N} {m} : m ∈ kernel g ↔ ∀ i, m * g i = 0 := by simp [kernel]

namespace Splitting
variable {ops : ℤ → Set N} {z : σ → N} {c d : ℕ} {f g : ι → N} (s : Splitting ops z c d f g)
include s

theorem map {N' : Type} [Ring N'] (j : N →+* N') {ops' : ℤ → Set N'} (l : ∀ e, ∀ o ∈ ops e, j o ∈ ops' e) : Splitting ops' (j <| z ·) c d (j <| f ·) (j <| g ·) :=
  ⟨fun _ => l _ _ (s.1 _), fun _ => l _ _ (s.2 _), by simp [← map_mul, s.3], s.4.imp fun _ ⟨m, k⟩ => ⟨fun _ => l _ _ (m _), fun a => let ⟨_, _, m, e⟩ := k a
    ⟨_, _, fun i => (m i).imp (l _ _) (l _ _), by simpa using congrArg j e⟩⟩⟩

variable [Norm N] [Neumann N] (comm : ∀ e, ∀ o ∈ ops e, ∀ j, Commute (z j) o)
include comm

theorem exact [Module Nᵐᵒᵖ M] [SMulCommClass Nᵐᵒᵖ N M] [Module.Projective N M] {P : ℤ → Submodule N M} [∀ q, Module.Finite N (P q)]
    (st : ∀ e, ∀ o ∈ ops e, ∀ q, ∀ m ∈ P q, op o • m ∈ P (q + e)) (reg : ∀ q : ℤ, |q| ≤ card σ * c + d → Acyclic (act <| z ·) fun k => P (q + k))
    {m} (mem : m ∈ P 0) (ker : ∀ i, op (g i) • m = 0) : ∃ v : ι → M, (∀ i, v i ∈ P (-d)) ∧ ∑ i, op (f i) • v i = m := by
  obtain ⟨e, mg, out⟩ := s.out
  let A : Axial σ N M := ⟨P, (act <| z ·), fun j _ _ => st 1 _ (s.1 j) _ _, fun i j => commute_act (comm 1 _ (s.1 j) i)⟩
  have fin : A.Finite := fun _ => FinDim.ne_top
  let A' (a : ι → ℤ) : Axial σ N (ι → M) := { A.pi ι 0 with
    deg q := .pi .univ (P <| q + a ·), axis_mem j q _ m i k := by simpa only [add_right_comm q _ 1] using! A.axis_mem j (m i k) }
  have fin' a q : Module.Finite N ((A' a).deg q) := Module.Finite.iff_fg.2 (Submodule.fg_pi fun _ => Module.Finite.iff_fg.1 inferInstance)
  have row {f : ι → N} {e a : ι → ℤ} {b} (h : ∀ i, f i ∈ ops (e i)) (k : ∀ i, a i + e i = b) : (A' a).Hom A b (∑ i, act (f i) ∘ₗ .proj i) :=
    ⟨fun m => by rw [LinearMap.sum_apply]; exact sum_mem fun i _ => by simpa [add_assoc, k] using st _ _ (h i) _ _ (m i trivial), fun j m => by simp [A, A', smul_sum, smul_smul, (comm _ _ (h _) j).op.eq]⟩
  have col {f : ι → N} {e a : ι → ℤ} {b} (h : ∀ i, f i ∈ ops (e i)) (k : ∀ i, b + a i = e i) : A.Hom (A' a) b (.pi fun i => act (f i)) :=
    ⟨fun m i _ => by simpa [← k, ← add_assoc] using st _ _ (h i) _ _ m, fun j m => by ext; simp [A, A', smul_smul, (comm _ _ (h _) j).op.eq]⟩
  have le := Axial.exact_le (fun _ => FinDim.ne_top) fin (fun _ => FinDim.ne_top) (row s.2 fun _ => neg_add_cancel _) (col mg fun _ => zero_add _) (c := c) (ε := 0)
    (fun m => by ext; simp [smul_smul, ← op_mul, s.3]) (fun j => let ⟨h, h', m, e⟩ := out j; ⟨_, _, row (m · |>.1) (by grind), col (m · |>.2) (by grind), fun v => by
      rw [show A.axis j ^ c = act (z j ^ c) from ((Module.toModuleEnd N M).map_pow (op (z j)) c).symm, ← e]; simp [add_smul, sum_smul, mul_smul]⟩) fun q l =>
    ⟨(Axial.defect_pi fin).trans (mul_nonpos_of_nonneg_of_nonpos (by simp) ((acyclic_iff A _).1 (reg _ (by grind)))), (acyclic_iff A _).1 (reg _ (by grind))⟩
  have : FinDim N ↥(P 0 ⊓ (LinearMap.pi fun i => act (M := M) (g i)).ker) := .of_injective _ (Submodule.inclusion_injective inf_le_left)
  obtain ⟨v, m, e⟩ := (eq_of_le_of_realDim_le (A := ((A' fun _ => -d).deg 0).map (∑ i, act (f i) ∘ₗ .proj i)) (B := P 0 ⊓ (LinearMap.pi fun i => act (g i)).ker)
    (by rintro _ ⟨v, m, rfl⟩; exact ⟨(row s.2 fun _ => neg_add_cancel _).mem m, by ext; simp [smul_smul, ← op_mul, s.3]⟩)
    (le_of_add_le_add_right ((realModuleDim_inf_ker_add_map ..).trans_le (le.trans_eq (by rw [mul_zero, add_zero, add_comm]; rfl))))).ge ⟨mem, funext ker⟩
  exact ⟨v, by simpa [A'] using m, by simpa using e⟩

theorem acyclic {y : τ → N} (cy : ∀ e, ∀ o ∈ ops e, ∀ j, Commute (y j) o) (yy : ∀ i j, Commute (y i) (y j)) {P : ℤ → ℕ → Submodule N N} [∀ q k, Module.Finite N (P q k)]
    (st : ∀ e, ∀ o ∈ ops e, ∀ q k, ∀ m ∈ P q k, m * o ∈ P (q + e) k) (sy : ∀ q j k, ∀ m ∈ P q k, m * y j ∈ P q (k + 1))
    (reg : ∀ q : ℤ, |q| ≤ card σ * c + d → ∀ k ≤ card τ, Acyclic (act <| z ·) fun n => P (q + n) k)
    (reg' : ∀ q : ℤ, |q| ≤ card σ * c + d + card σ → Acyclic (act <| y ·) (P q)) : Acyclic (act <| y ·) (P 0 · ⊓ kernel g) := fun v m closed => by
  set D := kos (M := N) (act <| y ·)
  have lin {e o} (m : o ∈ ops e) v : D (op o • v) = op o • D v := (kos_comp (f := act o) (fun j => LinearMap.congr_fun (commute_act (cy e o m j).symm)) v).symm
  have fin (q : ℤ) : Module.Finite N (Submodule.pi .univ fun T : Finset τ => P q #T) := Module.Finite.iff_fg.2 (Submodule.fg_pi fun _ => Module.Finite.iff_fg.1 inferInstance)
  obtain ⟨w, mw, e⟩ := s.exact comm (P := fun q => .pi .univ (P q #·) ⊓ D.ker) (m := v)
    (fun e o h q v m => ⟨fun T _ => st e o h _ _ _ (m.1 T trivial), by simp [lin h, show D v = 0 from m.2]⟩) (fun q l u m cl => by
      let K := kos (M := Finset τ → N) (act <| z ·)
      have swap u : D.compLeft _ (K u) = K (D.compLeft _ u) := kos_comp (fun j => lin (s.1 j)) u
      have entry u U T : K u U T = kos (act <| z ·) (u · T) U := by simp [K, kos_apply]
      obtain ⟨n, top⟩ : ∃ n, ∀ U T, n ≤ #T → u U T = 0 := ⟨card τ + 1, fun _ T l => by have := T.card_le_univ; omega⟩
      induction n generalizing u with
      | zero => exact ⟨0, by simp, by ext; simp [top]⟩
      | succ n ih =>
        choose b mb e using fun U : Finset σ => reg' (q + #U) ((abs_add_le ..).trans (add_le_add l (by simpa using U.card_le_univ))) (u U) ((m U).1 · trivial) (m U).2
        let a U (T : Finset τ) := if #T < n then b U T else 0
        have ma U T : a U T ∈ P (q + #U) #T := by simp only [a]; split <;> simp [mb]
        have ea : D.compLeft _ a = u := funext₂ fun U T => by
          have k j (m : j ∈ T) := card_erase_add_one m
          by_cases l : n + 1 ≤ #T
          · exact ((kos_apply ..).trans (sum_eq_zero fun j m => by simp only [a, show ¬#(T.erase j) < n by grind]; simp)).trans (top U T l).symm
          · rw [← e, kos_apply]; exact (kos_apply ..).trans (sum_congr rfl fun j m => by simp only [a, show #(T.erase j) < n by grind]; simp)
        obtain ⟨p, mp, ep⟩ := ih (K a) (fun U => ⟨fun T _ => entry a U T ▸ kos_mem (D := fun k => P (q + k) #T)
          (fun j k v m => by simpa [add_assoc] using st _ _ (s.1 j) _ _ v m) (ma · T) U, congrFun (show D.compLeft _ (K a) = 0 by rw [swap, ea, cl]) U⟩)
          (kos_kos (fun i j => commute_act (comm 1 _ (s.1 j) i)) a) fun U T l => by simp [entry, kos_apply, a, l.not_gt]
        choose r mr er using fun T : Finset τ => reg q l #T T.card_le_univ ((a - p) · T) (fun U => sub_mem (ma U T) ((mp U).1 T trivial))
          (funext fun U => by rw [← entry, map_sub, ep]; simp)
        refine ⟨D.compLeft _ fun U T => r T U, fun U => ⟨fun T _ => kos_mem (sy _) (mr · U) T, kos_kos (fun i j => commute_act (yy i j)) _⟩, ?_⟩
        rw [← swap, show K (fun U T => r T U) = a - p from funext₂ fun U T => by rw [entry, er], map_sub, ea, sub_eq_self]
        exact funext fun U => (mp U).2) ⟨fun T _ => (m T).1, closed⟩ fun i => funext fun T => mem_kernel.1 (m T).2 i
  choose b mb eb using fun i => reg' (-d) (by simp; nlinarith) (w i) ((mw i).1 · trivial) (mw i).2
  exact ⟨∑ i, op (f i) • b i, fun T => Finset.sum_apply T _ (fun i => op (f i) • b i) ▸ sum_mem fun i _ => ⟨by simpa using st _ _ (s.2 i) _ _ _ (mb i T), by simp [mul_assoc, s.3]⟩,
    by simp only [map_sum, lin (s.2 _), ← e, ← eb]; rfl⟩
end Splitting
end GaussianVarieties.Descent
