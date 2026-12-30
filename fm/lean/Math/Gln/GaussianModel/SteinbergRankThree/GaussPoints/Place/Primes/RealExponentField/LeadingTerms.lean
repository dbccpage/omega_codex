import Gln.GaussianModel.SteinbergRankThree.GaussPoints.Place.Primes.RealExponentField.Polynomials

noncomputable section
namespace SteinbergRankThree.Gauss.Primes.Numbers
open GaussianFoundations GaussianFoundations.Galois Lin.Sub Maass Function
open Maass.Reduction.ValuationRanks.Valuations (diag diag_mem pol HasValue exists_value)

variable {K k : Lin} {ι κ α β : Type} [Finite ι] [Finite κ] [Fintype α] [Fintype β] {e : α → ℝ}

open scoped Classical in
def vanishing (p : α → Prop) : k.Sub (α × ι) := .pi fun a => if p a then ⊥ else ⊤

@[simp] theorem mem_vanishing {p : α → Prop} {y : α × ι → k.M} : y ∈ vanishing p ↔ ∀ a, p a → ∀ i, y (a, i) = 0 :=
  mem_pi.trans (forall_congr' fun a => by split_ifs <;> simp [*, funext_iff])

def lowest (e : α → ℝ) (B : k.Sub (α × ι)) : k.Sub ι := (B ⊓ vanishing (e · < 0)).map (total (e · = 0))

theorem mem_lowest {B : k.Sub (α × ι)} {u} :
    u ∈ lowest e B ↔ ∃ y ∈ B, (∀ a, e a < 0 → ∀ i, y (a, i) = 0) ∧ (fun i => ∑ a with e a = 0, y (a, i)) = u := by simp [lowest, total_app, and_assoc]

theorem map_lowest (φ : Hom K k) (B : K.Sub (α × ι)) {c : ℝ} (p : 0 < c) : φ (lowest e B) = lowest (c * e ·) (φ B) := by
  simp [lowest, vanishing, apply_ite φ.toFun, p.ne', mul_neg_iff, p, p.not_gt]

theorem sum_rk_lowest [Ranked k] (i : Injective e) (B : k.Sub (α × ι)) : ∑ b, rk (lowest (e · - e b) B) = rk B := by
  classical
  suffices ∀ s : Finset α, (∀ b ∈ s, ∀ a, e a < e b → a ∈ s) → rk (B ⊓ vanishing (· ∈ s)) + ∑ b ∈ s, rk (lowest (e · - e b) B) = rk B by
    simpa [show vanishing (fun _ => True) = (⊥ : k.Sub (α × ι)) by ext; simp [funext_iff]] using this .univ
  intro s; induction s using Finset.induction_on_max_value e with
  | empty => simp [show vanishing (fun _ => False) = (⊤ : k.Sub (α × ι)) by ext; simp]
  | insert b s n max h =>
    intro low
    have iff (a) : a ∈ s ↔ e a < e b := ⟨fun m => (max a m).lt_of_ne (i.ne (by grind)), fun l => by have := low b (by simp) a l; grind⟩
    rw [← h (by grind), Finset.sum_insert n, ← rk_exact (total (e · - e b = 0)) (B ⊓ vanishing (· ∈ s)), add_assoc]
    congr 2
    · ext; simp [total_app, sub_eq_zero, i.eq_iff, Finset.sum_filter, funext_iff]; tauto
    · simp [lowest, iff]

variable [Tensor K] [Tensor k] (x : Galois.Point K k)

theorem hasValue_weigh {c : ι → K.Map Unit Unit} {d} (h : ∀ i, HasValue x.toSpec (c i) (d i)) : HasValue x.toSpec (weigh c) (weigh d) :=
  (HasValue.ofMat _).comp ((HasValue.pi h).comp (.ofMat _))

def lead (w : ℝ → (K.Map Unit Unit)ˣ) (e : α → ℝ) (Y : K.Sub (α × ι)) : k.Sub ι := lowest e (x ((weigh fun p => (w (e p.1)).1).image Y))

variable (w : ℝ → (K.Map Unit Unit)ˣ) (Y : K.Sub (α × ι))

@[gcongr] theorem lead_mono {Y Y' : K.Sub (α × ι)} (l : Y ≤ Y') : lead x w e Y ≤ lead x w e Y' := by unfold lead lowest; gcongr

theorem app_mem_image {f : Mat ι κ} {a : K.Map ι ι} {b : K.Map κ κ} {X y} (m : y ∈ x (a.image X)) (c : ∀ u, b (f.app u) = f.app (a u)) :
    f.app y ∈ x (b.image (X.map f)) :=
  x.le_comap (f := f) (Lin.Map.image_le_iff.2 fun u m => by simpa using ⟨u, m, c u⟩) m

theorem lead_push (d : β → ℝ) (h : α → β) : lead x w (fun a => d (h a)) Y ≤ lead x w d (Y.map (push h)) := fun _ m => by
  classical
  obtain ⟨y, o, z, rfl⟩ := mem_lowest.1 m
  refine mem_lowest.2 ⟨_, app_mem_image x o fun u => ?_, fun b l i => ?_, ?_⟩ <;> simp only [push_app, weigh_apply]
  · simp +contextual [Finset.smul_sum, Finset.sum_filter]
  · exact Finset.sum_eq_zero fun a m => z a (by simp_all) i
  · ext i; simpa using Finset.sum_fiberwise_eq_sum_filter .univ {b | d b = 0} h fun a => y (a, i)

theorem lead_each (f : Mat ι κ) : (lead x w e Y).map f ≤ lead x w e (Y.map (each f)) := map_le_iff.2 fun _ m => by
  obtain ⟨y, o, z, rfl⟩ := mem_lowest.1 m
  refine mem_lowest.2 ⟨_, app_mem_image x o fun u => ?_, fun b l i => ?_, ?_⟩ <;> simp only [each_app, weigh_apply]
  · ext p; exact (f.app_natural (DistribSMul.toAddMonoidHom K.M (w (e p.1)).1) ..).symm
  · simp only [z b l]; exact congrFun (map_zero f.app) i
  · rw [← Finset.sum_fn _ fun a i => y (a, i), map_sum, Finset.sum_fn]

theorem map_lead {φ : Emb K K} {ψ : Emb k k} (h : ∀ ⦃ι : Type⦄ [Finite ι] (X : K.Sub ι), x (φ X) = ψ (x X)) {c : ℝ} (p : 0 < c) :
    ψ (lead x w e Y) = lead x (fun s => mapAut φ.toHom (w (s / c))) (c * e ·) (φ Y) := by
  simp [lead, map_lowest ψ.toHom _ p, ← h, p.ne']

variable {x w} {R : Ruler x} {w' : ℝ → (K.Map Unit Unit)ˣ} {τ τ' : (K.Map Unit Unit)ˣ} {s : ℝ}

theorem exists_ratio (h : R.Pure s τ) (h' : R.Pure s τ') : ∃ u : (k.Map Unit Unit)ˣ, HasValue x.toSpec (τ' * τ⁻¹).1 u.1 := by
  obtain ⟨a, p⟩ := exists_value (R.unit (add_neg_cancel s ▸ R.mul h' (R.inv h)))
  obtain ⟨b, q⟩ := exists_value (R.unit (add_neg_cancel s ▸ R.mul h (R.inv h')))
  exact ⟨⟨a, b, (p.comp q).unique (by simpa [← Lin.Map.mul_eq_comp, mul_assoc] using .one),
    (q.comp p).unique (by simpa [← Lin.Map.mul_eq_comp, mul_assoc] using .one)⟩, p⟩

theorem exists_pure_indep (R : Ruler x) (s) (X : K.Sub ι) : ∃ τ, R.Pure s τ ∧ (diag ι τ.1).image X = X := by
  obtain ⟨τ, p⟩ := R.exists_pure s; obtain ⟨g, i⟩ := exists_indep X τ.1.graph
  exact ⟨_, R.copy g p, eq_of_le_of_rk_le (Lin.Map.image_le_iff.2 fun u m => by simpa using diag_mem (by simpa using i) m)
    (Lin.Map.rk_image_eq _ _ (Lin.Map.isUnit_iff.1 ((Units.isUnit _).map (diag ι))).1).ge⟩

variable (h : ∀ s, R.Pure s (w s)) (h' : ∀ s, R.Pure s (w' s))
include h

include h' in
theorem lead_change : rk (lead x w e Y) ≤ rk (lead x w' e Y) ∧ (w 0 = w' 0 → lead x w e Y ≤ lead x w' e Y) := by
  choose u v using fun s => exists_ratio (h s) (h' s)
  have : (diag ι (u 0).1).image (lead x w e Y) ≤ lead x w' e Y := Lin.Map.image_le_iff.2 fun _ m => by
    obtain ⟨y, o, z, rfl⟩ := mem_lowest.1 m
    refine Lin.Map.mem_preimage.2 <| mem_lowest.2 ⟨_, (hasValue_weigh x fun p : α × ι => v (e p.1)).mem o fun _ m => ?_, by simp +contextual [z],
      by ext; simp +contextual [diag_eq_smul, Finset.smul_sum, Finset.sum_filter]⟩
    obtain ⟨y, o, rfl⟩ := Lin.Map.mem_image.1 m; exact Lin.Map.mem_image.2 ⟨y, o, by simp [smul_smul]⟩
  exact ⟨(Lin.Map.rk_image_eq _ _ (Lin.Map.isUnit_iff.1 ((u 0).isUnit.map (diag ι))).1).ge.trans (rk_mono this),
    fun e => by simpa [(v 0).unique (b := 1) (by simpa [e] using .one)] using this⟩

theorem sum_rk_lead (i : Injective e) : ∑ b, rk (lead x w (e · - e b) Y) = rk Y := by
  rw [← (weigh fun p : α × ι => (w (e p.1)).1).rk_image_eq Y (LeftInverse.injective (g := weigh fun p => (w (e p.1))⁻¹.1) fun _ => by simp [smul_smul]),
    ← x.rk_eq, ← sum_rk_lowest i]
  refine Finset.sum_congr rfl fun b _ => ?_
  obtain ⟨τ, p, f⟩ := exists_pure_indep R (-e b) Y
  have h' (s) : R.Pure s (w (s + e b) * τ) := by simpa using R.mul (h (s + e b)) p
  rw [(lead_change Y h h').1.antisymm (lead_change Y h' h).1, lead]; conv_rhs => rw [← f, ← Lin.Map.image_comp]
  congr 4; ext; simp [diag_eq_smul, mul_smul]

end SteinbergRankThree.Gauss.Primes.Numbers
