import Gln.GaussianModel.Ramanujan.Variety.CechCohomology.SerreTheorems

noncomputable section
namespace RamanujanBound.Variety
open CategoryTheory Function Filter
variable {k : Type} [Field k] {X : Variety k} {M N P : X.Mod} {h d : X.G} {ι : Type}

namespace Mod

def rankIn (f : M ⟶ N) (d : X.G) : ℕ := Module.finrank k (f.part d).range

theorem rank_le_left (f : M ⟶ N) (d : X.G) [Module.Finite k (M.deg d)] : rankIn f d ≤ Module.finrank k (M.deg d) := LinearMap.finrank_range_le _
theorem rank_le_right (f : M ⟶ N) (d : X.G) [Module.Finite k (N.deg d)] : rankIn f d ≤ Module.finrank k (N.deg d) := Submodule.finrank_le _

theorem rank_of_injective (f : M ⟶ N) (h : Injective f.hom) (d : X.G) : rankIn f d = Module.finrank k (M.deg d) :=
  LinearMap.finrank_range_of_inj fun _ _ e => Subtype.ext (h (congrArg Subtype.val e))

theorem finrank_eq (f : M ⟶ N) (g : N ⟶ P) (e : Function.Exact f.hom g.hom) (_ : Module.Finite k (N.deg d)) :
    Module.finrank k (N.deg d) = rankIn f d + rankIn g d := by
  have : (f.part d).range = (g.part d).ker := le_antisymm (by rintro _ ⟨m, rfl⟩; exact Subtype.ext (e.apply_apply_eq_zero m))
    fun (n : N.deg d) (h : g.part d n = 0) => let ⟨m, hm, l⟩ := exists_preimage f n.2 ((e n).1 (congrArg Subtype.val h)); ⟨⟨m, hm⟩, Subtype.ext l⟩
  rw [rankIn, rankIn, this, add_comm, LinearMap.finrank_range_add_finrank_ker]

theorem finrank_le (f : M ⟶ N) (g : N ⟶ P) (e : Function.Exact f.hom g.hom) (a : Module.Finite k (M.deg d)) (b : Module.Finite k (P.deg d)) :
    Module.finrank k (N.deg d) ≤ Module.finrank k (M.deg d) + Module.finrank k (P.deg d) :=
  (finrank_eq f g e (Module.Finite.iff_fg.2 (fg_of_exact f g e (Module.Finite.iff_fg.1 a) (Module.Finite.iff_fg.1 b)))).trans_le
    (add_le_add (rank_le_left ..) (rank_le_right ..))

theorem finrank_pi_deg [Fintype ι] (L : ι → X.Mod) (d : X.G) [∀ j, Module.Finite k ((L j).deg d)] :
    Module.finrank k ((pi L).deg d) = ∑ j, Module.finrank k ((L j).deg d) := by
  rw [← Module.finrank_pi_fintype]
  exact (LinearEquiv.ofBijective (.pi fun j => (piProj L j).part d) (bijective_iff_has_inverse.2
    ⟨fun x => ⟨fun j => x j, fun j _ => (x j).2⟩, fun _ => rfl, fun _ => rfl⟩)).finrank_eq

theorem h_eq_zero {i : ℕ} (h : (M.H i).deg d = ⊥) : M.h i d = 0 := (LinearEquiv.ofEq _ _ h).finrank_eq.trans (finrank_bot ..)

end Mod

theorem Mod.h_congr (f : M ⟶ N) (h : X.IsoOn .univ f.hom) : M.h = N.h :=
  funext₂ fun i d => (partEquiv (isoOfBijective (mapH f i) (mapH_bijective h i)) d).finrank_eq

theorem Mod.euler_congr (f : M ⟶ N) (h : X.IsoOn .univ f.hom) : M.euler = N.euler := by unfold euler; rw [h_congr f h]
theorem Mod.euler_of_null (h : X.Null M) (d : X.G) : M.euler d = 0 := by simp [euler, h_eq_zero (h.H_eq_bot _ d)]
theorem Mod.euler_eq_sum {r : ℕ} (h : ∀ i ≥ r, (M.H i).deg d = ⊥) : M.euler d = ∑ i ∈ .range r, (-1) ^ i * (M.h i d : ℤ) :=
  finsum_eq_sum_of_support_subset _ fun i n => Finset.mem_range.2 (not_le.1 fun l => n (by simp [h_eq_zero (h i l)]))

theorem Mod.euler_eq_h (h : ∀ i, (M.H (i + 1)).deg d = ⊥) : M.euler d = M.h 0 d := by
  rw [euler_eq_sum (r := 1) fun | i + 1, _ => h i]
  simp

theorem Mod.Good.h_zero (h : M.Good d) : M.h 0 d = Module.finrank k (M.deg d) :=
  (LinearEquiv.ofBijective (M.toH.part d) h.bijOn.bijective).finrank_eq.symm

theorem Mod.Good.euler (h : M.Good d) : M.euler d = Module.finrank k (M.deg d) := by rw [euler_eq_h h.higher, h.h_zero]

variable [X.Projective]

namespace ShortExact
variable {f : M ⟶ N} {g : N ⟶ P} (E : X.ShortExact f.hom g.hom) (hN : X.Coherent N)
include E hN

theorem h_le₀ (d : X.G) : M.h 0 d ≤ N.h 0 d := by
  have := hN.finite_H 0 d
  exact (Mod.rank_of_injective (Mod.mapH f 0) E.injective d).ge.trans (Mod.rank_le_right ..)

theorem h_le₁ (i : ℕ) (d : X.G) : M.h (i + 1) d ≤ P.h i d + N.h (i + 1) d :=
  Mod.finrank_le (E.delta i) (Mod.mapH f _) (E.exact₁ i) ((E.coherent₃ hN).finite_H ..) (hN.finite_H ..)

theorem h_le₂ (i : ℕ) (d : X.G) : N.h i d ≤ M.h i d + P.h i d :=
  Mod.finrank_le (Mod.mapH f i) (Mod.mapH g i) (E.exact₂ i) ((E.coherent₁ hN).finite_H ..) ((E.coherent₃ hN).finite_H ..)

theorem h_le₃ (i : ℕ) (d : X.G) : P.h i d ≤ N.h i d + M.h (i + 1) d :=
  Mod.finrank_le (Mod.mapH g i) (E.delta i) (E.exact₃ i) (hN.finite_H ..) ((E.coherent₁ hN).finite_H ..)

theorem euler (d : X.G) : N.euler d = M.euler d + P.euler d := by
  obtain ⟨r, hr⟩ := X.exists_H_eq_zero
  have z (L : X.Mod) : ∀ i ≥ r, (L.H i).deg d = ⊥ := fun i l => eq_bot_iff.2 fun c _ => hr L i l c
  have key (r : ℕ) : ∑ i ∈ .range r, (-1) ^ i * (N.h i d : ℤ) = ∑ i ∈ .range r, (-1) ^ i * (M.h i d : ℤ) + ∑ i ∈ .range r, (-1) ^ i * (P.h i d : ℤ) +
      (-1) ^ r * (M.h r d - Mod.rankIn (Mod.mapH f r) d) := by
    induction r with
    | zero => rw [Mod.rank_of_injective (Mod.mapH f 0) E.injective d]; simp [Mod.h]
    | succ r ih =>
      have a : M.h (r + 1) d = _ := Mod.finrank_eq (E.delta r) (Mod.mapH f _) (E.exact₁ r) ((E.coherent₁ hN).finite_H ..)
      have b : N.h r d = _ := Mod.finrank_eq (Mod.mapH f r) (Mod.mapH g r) (E.exact₂ r) (hN.finite_H ..)
      have c : P.h r d = _ := Mod.finrank_eq (Mod.mapH g r) (E.delta r) (E.exact₃ r) ((E.coherent₃ hN).finite_H ..)
      simp only [Finset.sum_range_succ, ih, a, b, c, Nat.cast_add]
      ring
  have := (E.coherent₁ hN).finite_H r d
  rw [Mod.euler_eq_sum (z M), Mod.euler_eq_sum (z N), Mod.euler_eq_sum (z P), key,
    Nat.le_zero.1 ((Mod.rank_le_left (Mod.mapH f r) d).trans (Mod.h_eq_zero (z M r le_rfl)).le), Mod.h_eq_zero (z M r le_rfl)]
  simp

end ShortExact

theorem Mod.h_pi [Fintype ι] {L : ι → X.Mod} (hL : ∀ j, X.Coherent (L j)) (i : ℕ) (d : X.G) : (pi L).h i d = ∑ j, (L j).h i d := by
  have := fun j => (hL j).finite_H i d
  exact (partEquiv (isoOfBijective (piLift fun j => mapH (piProj L j) i) (X.piH i fun j => L j).bijective) d).finrank_eq.trans (finrank_pi_deg ..)

theorem Mod.euler_pi [Fintype ι] {L : ι → X.Mod} (hL : ∀ j, X.Coherent (L j)) (d : X.G) : (pi L).euler d = ∑ j, (L j).euler d := by
  obtain ⟨r, hr⟩ := X.exists_H_eq_zero
  have z (L : X.Mod) : ∀ i ≥ r, (L.H i).deg d = ⊥ := fun i l => eq_bot_iff.2 fun c _ => hr L i l c
  simp only [euler_eq_sum (z _), h_pi hL, Nat.cast_sum, Finset.mul_sum]
  exact Finset.sum_comm

theorem Mod.euler_prod (hM : X.Coherent M) (hN : X.Coherent N) (d : X.G) : (M.prod N).euler d = M.euler d + N.euler d :=
  ShortExact.euler (f := inl M N) (g := snd M N) (.of_exact LinearMap.inl_injective .inl_snd LinearMap.snd_surjective) (hM.prod hN) d

theorem Mod.euler_sub (hM : X.Coherent M) (S : Submodule X.A M) [M.Homog S] (d : X.G) : M.euler d = (M.sub S).euler d + (M.quot S).euler d :=
  ShortExact.euler (f := M.incl S) (g := M.toQuot S) (.sub S) hM d

theorem Mod.IsSlice.euler {s : X.Form} {q : N.twist s.deg ⟶ P} (S : N.IsSlice s q) (hN : X.Coherent N) : fwdDiff s.deg N.euler = P.euler :=
  funext fun d => by rw [fwdDiff, ← euler_twist, S.short.euler hN, add_sub_cancel_left]

end RamanujanBound.Variety
