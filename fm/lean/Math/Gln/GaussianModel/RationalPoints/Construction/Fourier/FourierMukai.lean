import Gln.GaussianModel.RationalPoints.Construction.Fourier.Translates

noncomputable section
namespace GaussianFoundations.Points.Construction.Fourier
open LineBundle Module
open Pic (Mor quad pair form)
variable {k : Type} [Field k] [Ground k] {ξ : LineBundle (M k)} {n q K : ℕ}

@[simp] theorem deg_twist (u : M k) : (twist n u).deg = 0 := (congrArg Pic.deg (cls_poincare Mor.id (Mor.const u))).trans (by simp)

theorem exists_global (d : ξ.deg = 2 * q) (v : q ∣ K) (n : ℕ) : ∃ y, Global (family ξ n K 1) (finrank k ξ.sec) y := by
  obtain ⟨b, e⟩ := exists_pair (x := ξ.cls - (q : ℤ) • quad Mor.id) (by simp [show Pic.deg ξ.cls = _ from d, mul_comm])
  exact (Int.natCast_dvd_natCast.2 v).elim fun _ v => ⟨_, global_family (eq_add_of_sub_eq' e) v 1⟩

theorem exists_span (d : ξ.deg = 2 * q) (v : q ∣ K) (n : ℕ) : ∃ (η : LineBundle (M k)) (r : ℕ) (f : Fin r → M k × M k → k),
    (∀ i, f i ∈ (pull Prod.fst (by fun_prop) ξ * ((ofMap fun p : M k × M k => n • p.1 - K • p.2) / ofMap fun p : M k × M k => n • p.1) * pull Prod.snd (by fun_prop) η).sec) ∧
      ∀ w, transform ξ n (K • w) = .span k (.range fun i (s : torsion k n) => f i (s, w)) := by
  obtain ⟨y, f, m, s⟩ := exists_global d v n
  simp only [pull_family, zpow_one] at s; rw [family, zpow_one] at m
  exact ⟨_, _, f, m, fun w => by rw [transform, s, composed_span]⟩

variable (k n) in
def grid : torsion k n ↪ M k := .subtype _

variable [CharZero k] [NeZero n]

theorem finrank_torsion (pos : 0 < ξ.deg) (l : ξ.deg < n ^ 2) : finrank k (composed ((↑) : torsion k n → M k) ξ.sec) = ξ.deg :=
  have := Fintype.ofFinite (torsion k n); finrank_values (grid k n) pos (by rw [Fintype.card_eq_nat_card, card_torsion]; exact_mod_cast l)

theorem finrank_transform (pos : 0 < ξ.deg) (l : ξ.deg < n ^ 2) (u) : finrank k (transform ξ n u) = ξ.deg :=
  (finrank_torsion (by simpa) (by simpa)).trans (by simp)

theorem subbundle_transform (d : ξ.deg = 2 * q) (v : q ∣ K) (pos : 0 < q) (l : 2 * q < n ^ 2) : Subbundle fun w => transform ξ n (K • w) := by
  obtain ⟨y, g⟩ := exists_global d v n
  have s := g.spanned ((↑) : torsion k n → M k) (ζ := poincare n (fun _ => 0) (K • ·)) fun s => by simp (disch := fun_prop) [family, pull_poincare, poincare_torsion]
  simp only [pull_family, zpow_one] at s
  exact Splits.subbundle ⟨s, fun _ => Int.ofNat_inj.1 ((finrank_transform (by omega) (by rw [d]; exact_mod_cast l) _).trans (ξ.isSystem.finrank_eq (by omega)).symm)⟩

end GaussianFoundations.Points.Construction.Fourier
