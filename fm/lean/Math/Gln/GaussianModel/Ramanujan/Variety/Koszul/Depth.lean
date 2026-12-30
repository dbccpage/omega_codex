import Gln.GaussianModel.Ramanujan.Variety.Koszul.Regularity

namespace RamanujanBound.Variety.Mod
open Finset CategoryTheory Filter

variable {k : Type} [CommRing k] {X : Variety k} {M N P : X.Mod} {g h : X.G} {D : ℕ} {f : M ⟶ N} {f' : N ⟶ P}

theorem deep₁ (E : X.ShortExact f.hom f'.hom) (hN : N.Deep (D + 1) h g) (hP : P.Deep D h g) : M.Deep (D + 1) h g
  | 0, l, n => E.bot₀ (hN 0 l n)
  | i + 1, l, n => E.bot₁ (hP i (by omega) n) (hN _ l n)

theorem deep₂ (E : X.ShortExact f.hom f'.hom) (hM : M.Deep D h g) (hP : P.Deep D h g) : N.Deep D h g := fun i l n => E.bot₂ (hM i l n) (hP i l n)

theorem deep₃ (E : X.ShortExact f.hom f'.hom) (hM : M.Deep (D + 1) h g) (hN : N.Deep D h g) : P.Deep D h g :=
  fun i l n => E.bot₃ (hN i l n) (hM _ (by omega) n)

theorem deep_zero : M.Deep 0 h g := nofun

theorem deep_twist {e : X.G} : (M.twist e).Deep D h g ↔ M.Deep D h (g + e) :=
  forall₃_congr fun i _ n => by rw [add_sub_right_comm]; exact Eq.congr_left (M.cohomologyDegreePart_twist e i _)

theorem deep_congr (f : M ⟶ N) (iso : X.IsoOn .univ f.hom) : M.Deep D h g ↔ N.Deep D h g := forall₃_congr fun i _ n => by
  rw [← Submodule.subsingleton_iff_eq_bot, ← Submodule.subsingleton_iff_eq_bot]
  exact (partEquiv (isoOfBijective (mapH f i) (mapH_bijective iso i)) _).toEquiv.subsingleton_congr

theorem deep_pi {ι : Type} [Finite ι] {L : ι → X.Mod} (H : ∀ j, (L j).Deep D h g) : (pi L).Deep D h g := fun i l n => H_pi_eq_bot.2 (H · i l n)

theorem deep_sum {ι : Type} {L : ι → X.Mod} (H : ∀ j, (L j).Deep D h g) : (sum L).Deep D h g := fun i l n => H_sum_eq_bot.2 (H · i l n)

theorem _root_.RamanujanBound.Variety.Ample.exists_system_mem (hh : X.Ample h) {J : Ideal X.A} (hJ : X.irr ≤ J.radical) :
    ∃ (m n : ℕ) (S : X.System (Fin n)), S.deg = m • h ∧ ∀ j, S.val j ∈ J := by
  obtain ⟨l, hl⟩ := Ideal.exists_pow_le_of_le_radical_of_fg hJ X.irr_fg
  obtain ⟨m, hm⟩ := (hh.eventually_cut (I := X.irr) X.irr_fg 0).exists
  obtain ⟨n, s, hs, z⟩ := exists_forms_of_closed (X := X) isClosed_univ (P := fun s => s.val ∈ X.deg ((l * m) • h) ∧ s.val ∈ J) fun x _ => by
    obtain ⟨a, ha, i, nx⟩ := hm x x.relevant
    exact ⟨⟨_, _, X.pow_mem ha l⟩, mt (x.isPrime.mem_of_pow_mem l) nx, by simpa [mul_smul] using X.pow_mem ha l, hl (Ideal.pow_mem_pow i l)⟩
  exact ⟨_, n, ⟨_, fun j => (s j).val, fun j => (hs j).1, (irr_le_radical_span s).2 (z · trivial)⟩, rfl, fun j => (hs j).2⟩

theorem exists_deep_of_smul (hh : X.Ample h) (J : Ideal X.A) (hJ : X.irr ≤ J.radical) (D : ℕ) (g : X.G) : ∃ r : ℕ, ∀ M : X.Mod,
    (∀ i < D, ∀ n : ℕ, ∀ c ∈ (M.H i).deg (g - n • h), ∀ a ∈ J, a • c = 0) → M.Deep D h (g - r • h) := by
  obtain ⟨m, _, S, e, hS⟩ := hh.exists_system_mem hJ
  induction D with
  | zero => exact ⟨0, fun _ _ => deep_zero⟩
  | succ D ih =>
    obtain ⟨r, hr⟩ := ih
    refine ⟨r + (D + 1) * m, fun M z i hi n => (Submodule.eq_bot_iff _).2 fun c hc => H_eq_zero_of_smul (s := S.form) S.irr_le (fun T j _ _ => ?_) hc
      fun j => z i hi (r + (D + 1) * m + n) c ((M.H i).mem_of_eq hc (by module)) _ (hS j)⟩
    obtain ⟨t, ht⟩ := exists_add_of_le (by omega : #T ≤ D + 1)
    convert hr M (fun i l => z i (by omega)) j (by omega) (n + t * m) using 2
    simp only [System.form_deg, sum_const, ht, e]
    module

theorem eventually_deep (hh : X.Ample h) (D : ℕ) (g a : X.G) : ∀ᶠ r : ℕ in atTop, ∀ M : X.Mod, M.Deep D h g → M.Deep D h (a - r • h) := by
  obtain ⟨m, hm⟩ := (hh.eventually_generated (g - a)).exists
  obtain ⟨r, hr⟩ := exists_deep_of_smul hh _ (generated_iff.1 hm) D (a - m • h)
  filter_upwards [eventually_ge_atTop (m + r)] with _ l M d
  refine .mono ?_ l
  rw [add_smul, ← sub_sub]
  exact hr M fun i hi n c hc _ ht => (Ideal.span_le (I := Ideal.torsionOf X.A _ c)).2 (fun t ht => (d i hi n).le ((M.H i).smul_mem' ht hc)) ht

theorem exists_deep {h' : X.G} (hh : X.Ample h) (hh' : X.Ample h') (D : ℕ) (g a : X.G) :
    ∃ r : ℕ, ∀ M : X.Mod, M.Deep D h g → M.Deep D h' (a - r • h') := by
  obtain ⟨m, pos, hm, he⟩ := ((eventually_gt_atTop 0).and (hh'.generated.and (hh'.eventually_generated (-h)))).exists
  obtain ⟨r, hr⟩ := (eventually_all.2 fun (j : Fin m × Fin D × Fin D) =>
    eventually_deep hh D g (a - j.1.1 • h' - j.2.1.1 • m • h' - j.2.2.1 • (-h + m • h'))).exists
  refine ⟨r * m, fun M d i hi n => ?_⟩
  convert deep_of_box (M := M) (g := a - (r * m + n % m) • h') hm (fun i hi u hu => ?_) i hi (n / m) using 2
  · linear_combination (norm := module) (Nat.div_add_mod n m) • h'
  convert deep_of_box (M := M) (g := a - (n % m) • h' - u • m • h' - r • h) he (fun i hi v hv => ?_) i hi r using 2
  · module
  convert hr (⟨_, Nat.mod_lt n pos⟩, ⟨u, hu⟩, ⟨v, hv⟩) M d i hi 0 using 2
  module

theorem Deep.eq_zero_of_smul (hh : X.Ample h) (d : M.Deep D h g) {t : X.Form} {u : Fin D → X.A} (hu : ∀ j, u j ∈ X.deg h)
    (z : ∀ x ∈ X.zeros (Module.annihilator X.A M), t.val ∈ x.ideal → ∃ j, u j ∉ x.ideal) {a : X.G} {m : X.H 0 M} (hm : m ∈ (M.H 0).deg a)
    (zero : t.val • m = 0) : m = 0 := by
  obtain ⟨n, h₀, h₁⟩ := ((eventually_deep hh D g a).and (eventually_deep hh D g (a + t.deg))).exists
  let s : Fin (D + 1) → X.Form := Fin.cons t fun j => ⟨_, _, X.pow_mem (hu j) n⟩
  have sum (T : Finset (Fin (D + 1))) (h0 : 0 ∉ T) : ∑ j ∈ T, (s j).deg = #T • n • h :=
    sum_eq_card_nsmul fun j hj => by cases j using Fin.cases; exacts [(h0 hj).elim, rfl]
  have bot j (T : Finset (Fin (D + 1))) (l : j + #T < D) : (M.H j).deg (a - D • n • h + ∑ i ∈ T, (s i).deg) = ⊥ := by
    obtain ⟨v, e⟩ := Nat.exists_eq_add_of_lt (by omega : #T < D)
    by_cases h0 : 0 ∈ T
    · convert h₁ M d j (by omega) ((v + 1) * n) using 2
      rw [← add_sum_erase _ _ h0, sum _ (notMem_erase 0 _), show s 0 = t from rfl]
      linear_combination (norm := module) ((card_erase_add_one h0) * n) • h - (e * n) • h
    · convert h₀ M d j (by omega) (v * n) using 2
      rw [sum _ h0]
      linear_combination (norm := module) -((e * n) • h)
  have ex : (M.H 0).KoszulExact s D (a - D • n • h) := by
    refine koszulExact_H' (zeros_eq_empty_iff.1 (Set.eq_empty_of_forall_notMem fun x hx => ?_)) (by simp)
      fun j q _ _ => .of_eq_bot fun T _ => bot j T (by omega)
    obtain ⟨hs, ann⟩ := sup_le_iff.1 (X.mem_zeros.1 hx)
    obtain ⟨j, hj⟩ := z x ann (hs (Ideal.subset_span ⟨0, rfl⟩))
    exact hj (x.isPrime.mem_of_pow_mem n (hs (Ideal.subset_span ⟨j.succ, rfl⟩)))
  suffices (fun T : Finset (Fin (D + 1)) => if T = univ.erase 0 then m else 0) = 0 by simpa using congrFun this (univ.erase 0)
  refine (ex.cases ⟨fun T => ?_, fun T n => ite_eq_right_iff.2 fun e => (n (by simp [e])).elim⟩
    (funext fun T => sum_eq_zero fun j _ => ?_)).elim id fun ⟨q, b, _, hb, e⟩ => ?_
  · split_ifs with e
    exacts [(M.H 0).mem_of_eq hm (by rw [e, sum _ (notMem_erase 0 _)]; simp), zero_mem _]
  · beta_reduce
    split_ifs with e
    · obtain rfl : j = 0 := by simpa using Finset.ext_iff.1 e j
      exact smul_eq_zero_of_right _ zero
    · simp
  · rw [← e, hb.eq_zero fun T _ => (bot 0 T (by omega)).le (hb.mem T), map_zero]

end RamanujanBound.Variety.Mod
