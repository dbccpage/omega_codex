import Gln.GaussianModel.SteinbergForms.FilledFibre.Forms.CechExactness
import Gln.GaussianModel.SteinbergForms.FilledFibre.Forms.Units

noncomputable section
namespace SteinbergForms.Filling
open GaussianFoundations Maass RankTwoForms ValuedField Filter Topology Lin.Sub
open SteinbergRankThree (Bop)
open SteinbergRankThree.Datum (ℓ)
open Divisor (Ample)
open scoped NNReal

variable [SteinbergRankThree.Datum] {n : ℕ} {K : Lin} [Tensor K] [ValuedField K] {D : Divisor n} {k : Fin 2} {e : Fin n → ℝ}

def Divisor.powers (l : Fin n → Wall n) (e : Fin n → ℝ) (I : Finset (Fin n)) : Divisor n := ∑ i ∈ I, .single (l i) (e i)

theorem Divisor.powers_mono {l : Fin n → Wall n} (p : ∀ i, 0 ≤ e i) : Monotone (powers l e) :=
  fun _ _ h => Finset.sum_le_sum_of_subset_of_nonneg h fun i _ _ => Finsupp.single_nonneg.2 (p i)
theorem Divisor.powers_nonneg {l : Fin n → Wall n} (p : ∀ i, 0 ≤ e i) (I) : 0 ≤ powers l e I := powers_mono p I.empty_subset

theorem Frames.Vertex.Graded.exists_cech {Y : Frames n K} {v : Y.Vertex} {l} (g : v.Graded l) (h : ∀ i, (l k i).side = k) (p : ∀ i, 0 ≤ e i)
    (le : ∑ i, e i ≤ Divisor.deg D k) {ω : Finset (Fin n) → _} (m : ∀ I, ω I ∈ v.lattice D ⊓ sub (Y.part D (.powers (l k) e Iᶜ))) (z : cech ω = 0) :
    ∃ η : Finset (Fin n) → _, (∀ I, η I ∈ v.lattice D ⊓ sub (Y.part D (.powers (l k) e Iᶜ))) ∧ cech η = ω := by
  let G (M : K.Mod (Fin (Y.dim D))) := AddSubgroup.ofClass M
  have sup (S : Finset (Fin n)) (M : Fin n → _) : (S.sup fun s => G (M s)) = G (S.sup M) :=
    (Finset.apply_sup_eq_sup_comp G (fun _ _ => AddSubgroup.ext fun _ => Lin.Sub.mem_sup.trans (AddSubgroup.mem_sup (s := G _) (t := G _)).symm)
      (AddSubgroup.ext fun _ => Lin.Sub.mem_bot)).symm
  refine (Filling.exists_cech .univ (P := fun I => G (v.lattice D ⊓ sub (Y.part D (.powers (l k) e Iᶜ)))) (fun I J s => ?_) (fun I S J => ?_) m ?_
    fun I _ => congr($z I)).imp fun _ h => ⟨h.1, funext fun I => h.2 I I.subset_univ⟩
  · exact inf_le_inf_left (v.lattice D) (sub_le_sub_iff_le.2 (part_anti (Divisor.powers_nonneg p _) (Divisor.powers_mono p (compl_le_compl s))))
  · rw [sup, sup]
    refine (show ∀ {M N Z}, M ⊓ N ≤ Z → G M ⊓ G N ≤ G Z from fun l _ m => l (Lin.Sub.mem_inf.2 m)) ?_
    lift e to Fin n → ℝ≥0 using p
    let x (I : Finset (Fin n)) : Fin 2 → Fin n → ℝ≥0 := fun j i => if j = k ∧ i ∈ Iᶜ then e i else 0
    have a (I) : Divisor.powers (l k) (e ·) Iᶜ = .mono l (x I) := by
      rw [Divisor.mono, Fintype.sum_eq_single k fun _ h => by simp [x, h], Divisor.powers, ← Finset.sum_ite_mem_eq]
      exact Finset.sum_congr rfl fun i _ => by by_cases h : i ∈ I <;> simp [x, h]
    have b (I J) : x (I ∩ J) = x J ⊔ x I := by funext j i; by_cases a : j = k <;> by_cases b : i ∈ I <;> by_cases c : i ∈ J <;> simp [x, a, b, c]
    have c (J : Fin n → _) := g.saturated D (S.image J)
    have d := g.distrib D (S.image (x <| J ·)) (x I)
    simp only [Finset.sup_image, Function.comp_def] at c d
    simp only [a, b, ← c, ← d, Hom.map_inf]; order
  · rw [sup]
    change _ ∈ (_ : K.Mod (Fin (Y.dim D)))
    simpa [Divisor.powers] using (g.lattice_eq h p le).le (m .univ).1

theorem Fibre.height_powers (Y : Fibre n K) (k e I) : Y.gauss.height (.powers (.coord k) e I) = 0 :=
  (map_sum ..).trans (Finset.sum_eq_zero fun i _ => by rw [← Finsupp.smul_single_one, map_smul, Y.gauss_height, smul_zero])

theorem Fibre.exists_cech (Y : Fibre n K) (p : ∀ i, 0 ≤ e i) (le : ∑ i, e i ≤ Divisor.deg D k) {ω : Finset (Fin n) → Y.Pt → Bop K}
    (m : ∀ I, Y.Integral (D - .powers (.coord k) e Iᶜ) (ω I) ∧ Off Y.sites (ω I)) (z : ∀ I, cech ω I =ᶠ[Y.large] 0) :
    ∃ η : Finset (Fin n) → Y.Pt → Bop K, (∀ I, Y.Integral (D - .powers (.coord k) e Iᶜ) (η I) ∧ Off Y.sites (η I)) ∧ ∀ I, cech η I =ᶠ[Y.large] ω I := by
  have pos := Divisor.powers_nonneg (l := .coord k) p
  let G (D E) : AddSubgroup (Y.Pt → Bop K) := ⟨⟨⟨{a | Y.Acts D E a}, .add⟩, .zero⟩, .neg⟩
  have key {D E} {ω : Finset (Fin n) → _} (h : ∀ I, Y.Acts D E (ω I)) (I) :
      Y.Acts D E (cech ω I) ∧ ∀ x, Y.app D E (cech ω I) x = cech (fun J => Y.app D E (ω J) x) I := by
    refine ⟨(G D E).sum_mem fun _ _ => (G D E).zsmul_mem (h _) _, fun x => ?_⟩
    let f : G D E →+ _ := .mk' (fun a => Y.app D E a.1 x) fun a b => by simp [Frames.app, Frames.Acts.act_add a.2 b.2]
    have : f (cech (fun J => ⟨ω J, h J⟩) I) = cech (fun J => f ⟨ω J, h J⟩) I := by simp only [cech, _root_.map_sum, map_zsmul]
    simpa only [f, cech, AddMonoidHom.mk'_apply, AddSubmonoidClass.coe_finsetSum, AddSubgroupClass.coe_zsmul] using this
  have one {D E} (l : D ≤ E) (J I : Finset (Fin n)) : Y.Acts D E (if I = J then 1 else 0) := by split; exacts [.one l, .zero]
  obtain ⟨η, a, b⟩ := Y.gauss.solve_eq (D := fun J => D - .powers (.coord k) e Jᶜ) (F := fun _ => D) (f := ω)
    (fun I J => (key (one (sub_le_self D (pos _)) J) I).1) (fun I => ⟨Y.forms_mono (by simp [pos]) (m I).1.1, (m I).2⟩) fun E amp x i => by
      have acts (I) : Y.Acts E (D + E) (ω I) := ⟨Y.forms_mono (by simp [pos]) (m I).1.1, (m I).2⟩
      have l (J) : D - .powers (.coord k) e J + E ≤ D + E := by simp [pos]
      have part (J) := Y.gauss.lattice_inf_part (D := D + E) (D' := D - .powers (.coord k) e J + E) (pos J) (by abel)
      simp only [Y.height_powers, neg_zero, twist_zero] at part
      obtain ⟨η, a, b⟩ := Y.graded.exists_cech (D := D + E) (k := k) (fun _ => rfl) p (le.trans (by simpa using (amp k).le)) (ω := fun I => Y.app E (D + E) (ω I) x)
        (fun I => by
          have h : Y.gauss.Integral (D - .powers (.coord k) e Iᶜ + E - E) (ω I) := integral_iff.2 (by simpa using (m I).1)
          rw [part, ← one_mul (ω I), Frames.app, (Frames.Acts.one (l _)).act_mul ⟨h.1, (m I).2⟩]
          exact (mem_act _).2 ⟨_, Y.gauss.act_le_lattice h (m I).2 ((mem_act _).2 ⟨x, i, rfl⟩), by simp⟩)
        (funext fun I => by rw [← (key acts I).2, Frames.app, Y.gauss.act_congr (key acts I).1 .zero (z I)]; simp)
      simp only [part, mem_act] at a
      choose y a s using a
      refine ⟨y, a, fun I => ?_⟩
      simp only [fun J => (key (one (l Jᶜ) J) I).2, ← congr($b I)]
      refine Finset.sum_comm.trans (Finset.sum_congr rfl fun j _ => ?_)
      rw [Fintype.sum_eq_single (I.erase j) fun _ h => by simp [h.symm, Frames.app]]; simp [s]
  refine ⟨η, fun I => ⟨integral_iff.1 (a I).1, (a I).2⟩, fun I => .trans (.of_eq ?_) (b I)⟩
  simp only [cech, Finset.sum_mul]; rw [Finset.sum_comm]; simp

end SteinbergForms.Filling
