import Gln.GaussianModel.MaassForms.AdicConstants.OneNumberField.Defs
import Gln.GaussianModel.MaassForms.AdicConstants.OneNumberField.OperatorEntries
import Gln.GaussianModel.Foundations.Cube.InfinitelyManySites.AdmissibleCoefficients

noncomputable section
namespace Maass.First
open GaussianFoundations Filter Function Equiv Matrix
open scoped Nat
variable {K R : Type} [Field K] [NumberField K] [Ring R] {ι κ ι' κ' : ℕ → Type} {I J : Finset Site} {D : Spot K →₀ ℝ}

abbrev Adm (a : ∀ n, Matrix (ι n) (κ n) K) : Prop := Adic.Admissible (τ := .factorial) a
abbrev Small (a : ∀ n, Matrix (ι n) (κ n) K) (D : Spot K →₀ ℝ) : Prop := Adic.SizeLe (τ := .factorial) a D

def Among (b : ∀ n, Matrix (ι' n) (κ' n) K) (a : ∀ n, Matrix (ι n) (κ n) K) : Prop :=
  ∀ᶠ n in hyperfilter ℕ, ∀ x y, b n x y = 0 ∨ ∃ u v, b n x y = a n u v

section
variable {a a' : ∀ n, Matrix (ι n) (κ n) K} {b : ∀ n, Matrix (ι' n) (κ' n) K}

theorem Among.of_eq (e : ∀ᶠ n in hyperfilter ℕ, a n = a' n) : Among a a' := e.mono fun _ e x y => .inr ⟨x, y, by rw [e]⟩

theorem Among.adm (e : Among b a) (h : Adm a) : Adm b := h.imp fun _ h => (h.and e).mono fun n h v x y => by
  obtain e | ⟨_, _, e⟩ := h.2 x y <;> rw [e]; exacts [by simp [Real.exp_nonneg], h.1 ..]

theorem Among.small (e : Among b a) (h : Small a D) : Small b D := fun v c l => ((h v c l).and e).mono fun n h x y => by
  obtain e | ⟨_, _, e⟩ := h.2 x y <;> rw [e]; exacts [by simp [Real.exp_nonneg], h.1 ..]

theorem exists_small (h : Adm a) : ∃ D, Small a D := h.imp fun _ h v _ l => h.mono fun _ h x y => (h v x y).trans (by gcongr)

theorem exists_found (h : Adm a) : ∃ b, GaussianFoundations.Admissible b ∧ (∀ᶠ n in hyperfilter ℕ, b n = a n) ∧ ∀ᶠ S in atTop, ∀ n x y, b n x y ∈ Cube.outside S := by
  obtain ⟨D, h⟩ := h
  obtain ⟨b, l, e⟩ : ∃ b : ∀ n, Matrix (ι n) (κ n) K, (∀ v n x y, Spot.abs v (b n x y) ≤ Real.exp (D v * n !)) ∧ ∀ᶠ n in hyperfilter ℕ, b n = a n := by
    classical
    refine ⟨fun n => if ∀ v x y, Spot.abs v (a n x y) ≤ Real.exp (D v * n !) then a n else 0, fun v n x y => ?_, h.mono fun _ h => ite_eq_left h⟩
    dsimp only; split_ifs with h; exacts [h .., by simp [Real.exp_nonneg]]
  exact ⟨b, ⟨D, l⟩, e, (eventually_ge_atTop D.support.eraseNone).mono fun S s n x y p m =>
    (l (some p) ..).trans (by simp [show D (some p) = 0 by simpa using mt (@s p) m])⟩

end

variable (K) in
abbrev Kernel := ∀ n, Ker (Fin n !) K

abbrev Kernel.res (k : Kernel K) (I : Finset Site) (n : ℕ) := (k n).res (fun _ => ⟨0, n.factorial_pos⟩) I

structure Good (I : Finset Site) (k : Kernel K) : Prop where
  loc (n) : (k n).Local I
  adm : Adm fun n => of (k n)

theorem among_res (k : Kernel K) (I) : Among (k.res I) fun n => of (k n) := .of_forall fun _ _ _ => .inr ⟨_, _, rfl⟩

theorem among_kernel (C : Chart (σ := .factorial) ι) (a : ∀ n, Matrix (ι n) (ι n) K) : Among (fun n => of (C.kernel a n)) a :=
  .of_forall fun n x y => by simp only [of_apply, Chart.kernel]; split; exacts [.inr ⟨_, _, rfl⟩, .inl rfl]

theorem small_index (g) : Small (fun n => of (.index g : Ker (Fin n !) K)) 0 :=
  fun v c (l : 0 < c) => .of_forall fun n x y => by simp only [Ker.index, of_apply]; split <;> simp <;> positivity

namespace Good
variable {k l : Kernel K}

theorem kernel (C : Chart (σ := .factorial) ι) {a : ∀ n, Matrix (ι n) (ι n) K} (h : Adm a) : Good C.sites (C.kernel a) :=
  ⟨local_kernel C a, (among_kernel C a).adm h⟩

theorem index {g : Perm Site} (h : ∀ s ∉ I, g s = s) : Good (K := K) I fun _ => .index g :=
  ⟨fun _ => Ker.local_index h, .of_found (.of_zero_one fun n x y => by simp only [Ker.index, of_apply]; split <;> simp)⟩

theorem mono (h : Good I k) (le : I ⊆ J) : Good J k := ⟨fun n => (h.loc n).mono le, h.adm⟩

theorem move (h : Good I k) (g : Perm Site) : Good (I.image g) fun n => (k n).move g :=
  ⟨fun n => (h.loc n).move g, Among.adm (.of_forall fun _ x y => .inr ⟨x ∘ g, y ∘ g, by rfl⟩) h.adm⟩

theorem add (h : Good I k) (h' : Good I l) : Good I fun n => k n + l n := by
  obtain ⟨⟨a, x, e, -⟩, b, y, f, -⟩ := And.intro (exists_found h.adm) (exists_found h'.adm)
  exact ⟨fun n => (h.loc n).add (h'.loc n), Among.adm (.of_eq ((e.and f).mono fun n h => by simp [h])) (.of_found (x.add y))⟩

theorem eventually (h : Good I k) : ∀ᶠ S in atTop, ∀ T : Finset Site, ∃ c : Cube.Adm T S, ∀ᶠ n in hyperfilter ℕ, c.1 n = k.res T n := by
  obtain ⟨a, x, e, o⟩ := exists_found h.adm
  exact o.mono fun S o T => ⟨⟨Kernel.res (fun n => of.symm (a n)) T, x.imp fun _ h v n _ _ => h v n _ _, fun n _ _ => o n _ _⟩, e.mono fun n e => by simp [Kernel.res, e]⟩

theorem comp (h : Good I k) (h' : Good I l) : Good I fun n => (k n).comp (l n) := by
  obtain ⟨S, a, b⟩ := (h.eventually.and h'.eventually).exists
  obtain ⟨⟨a, e⟩, b, f⟩ := And.intro (a I) (b I)
  have o n := (h.loc n).comp (h'.loc n)
  refine ⟨o, Among.adm ((e.and f).mono fun n e x y => ?_) (.of_found (a * b).2.1)⟩
  by_cases! z : ∃ s ∉ I, x s ≠ y s
  · obtain ⟨s, m, z⟩ := z; exact .inl ((o n).off s m z)
  refine .inr ⟨(x ·), (y ·), ?_⟩
  rw [Subring.coe_mul, Pi.mul_apply, e.1, e.2, ← (h.loc n).res_comp]
  apply (o n).same <;> simp +contextual [updateFinset, z]

end Good

variable (K R) in
structure Kernels where
  act : Kernel K → R
  act_one : act (fun _ => .index 1) = 1
  act_congr {I : Finset Site} {k l} : Good I k → Good I l → (∀ᶠ n in hyperfilter ℕ, k n = l n) → act k = act l
  act_add {I : Finset Site} {k l} : Good I k → Good I l → act (fun n => k n + l n) = act k + act l
  act_comp {I : Finset Site} {k l} : Good I k → Good I l → act (fun n => (k n).comp (l n)) = act k * act l

namespace Kernels
variable (ρ : Kernels K R) {k l : Kernel K}

theorem mul (h : Good I k) (h' : Good J l) : ρ.act k * ρ.act l = ρ.act fun n => (k n).comp (l n) :=
  (ρ.act_comp (h.mono Finset.subset_union_left) (h'.mono Finset.subset_union_right)).symm

theorem comm (h : Good I k) (h' : Good J l) (d : Disjoint I J) : Commute (ρ.act k) (ρ.act l) := by
  simp only [commute_iff_eq, ρ.mul h h', ρ.mul h' h, (h.loc _).comm (h'.loc _) d]

theorem conj {g : Perm Site} (f : ∀ s ∉ J, g s = s) (h : Good I k) : SemiconjBy (ρ.act fun _ => .index g) (ρ.act k) (ρ.act fun n => (k n).move g) := by
  simp only [SemiconjBy, ρ.mul (.index f) h, ρ.mul (h.move g) (.index f), Ker.index_move]

theorem add_kernel (C : Chart (σ := .factorial) ι) {a b} (h : Adm a) (h' : Adm b) : ρ.act (C.kernel fun n => a n + b n) = ρ.act (C.kernel a) + ρ.act (C.kernel b) :=
  (congrArg _ (kernel_add C a b)).trans (ρ.act_add (.kernel C h) (.kernel C h'))

theorem mul_kernel [∀ n, Fintype (ι n)] (C : Chart (σ := .factorial) ι) {a b} (h : Adm a) (h' : Adm b) :
    ρ.act (C.kernel fun n => a n * b n) = ρ.act (C.kernel a) * ρ.act (C.kernel b) := (congrArg _ (kernel_mul C a b)).trans (ρ.act_comp (.kernel C h) (.kernel C h'))

def large (s : Site) : Large K →+* R :=
  .mk' ⟨⟨fun a => ρ.act ((Chart.site .factorial s).kernel a.1), (congrArg _ ((Chart.kernel_site_one (τ := .factorial) s).trans kernel_unit)).trans ρ.act_one⟩,
    fun a b => ρ.mul_kernel _ (.of_found a.2) (.of_found b.2)⟩ fun a b => ρ.add_kernel _ (.of_found a.2) (.of_found b.2)

theorem index_large {g : Perm Site} (f : ∀ s ∉ J, g s = s) (s a) : SemiconjBy (ρ.act fun _ => .index g) (ρ.large s a) (ρ.large (g s) a) := by
  have e : (Chart.site .factorial (g s)).kernel a.1 = ((Chart.site .factorial s).move g).kernel a.1 :=
    Chart.kernel_eq (fun _ u => u) (by simp [Chart.Links, Chart.move, Chart.site]) (by simp) (by simp)
  have := ρ.conj f (.kernel (.site .factorial s) (.of_found a.2))
  rwa [← e.trans (kernel_move ..)] at this

end Kernels
end Maass.First
