import Gln.GaussianModel.Ramanujan.Variety.Koszul.RightResolution
import Gln.GaussianModel.Ramanujan.Variety.Constructions
import Gln.GaussianModel.Ramanujan.Variety.CechCohomology.GoodDegrees
import Gln.GaussianModel.Ramanujan.Variety.Points.Ample
import Gln.GaussianModel.Ramanujan.Variety.Points.Coherent

namespace RamanujanBound.Variety.Mod
open Finset

variable {k : Type} [CommRing k] {X : Variety k} {σ : Type} {M : X.Mod} {s : σ → X.Form} {g : X.G} {p i : ℕ}

theorem _root_.RamanujanBound.Variety.Generated.exists_fin {h : X.G} (hh : X.Generated h) : ∃ (n : ℕ) (S : X.System (Fin n)), S.deg = h :=
  have ⟨n, s, a, b⟩ := hh.exists_forms
  ⟨n, ⟨h, s, a, b⟩, rfl⟩

section
variable [LinearOrder σ]

theorem koszulExact_of_good (hs : X.NoZero s) (h : ∀ T : Finset σ, #T ≤ p → M.Good (g + ∑ j ∈ T, (s j).deg)) : M.KoszulExact s p g :=
  (koszulExact_H (i := 0) hs (by simp) fun _ _ _ _ => .of_eq_bot fun T _ => (h T (by omega)).bot (by omega)).of_hom M.toH
    (fun T e => (h T e.le).toCohomology_injective_of_good) fun T _ => (h T (by omega)).toCohomology_surjective_of_good

theorem eq_zero_of_koszulExact {ι : Type} [Fintype ι] {σ : ι → Type} [∀ a, Finite (σ a)] [∀ a, LinearOrder (σ a)] {s : ∀ a, σ a → X.Form}
    (irr : ∀ j : ∀ a, σ a, ∏ a, (s a (j a)).val ∈ X.irr.radical) {R : Set X.G} (hR : ∀ g ∈ R, ∀ a j, g + (s a j).deg ∈ R)
    (h : ∀ g ∈ R, ∀ a, M.KoszulExact (s a) 0 g) (hg : g ∈ R) {m : M} (hm : m ∈ M.deg g) (t : m ∈ X.torsion M) : m = 0 := by
  let Q (I : Ideal X.A) := ∀ g ∈ R, ∀ m ∈ M.deg g, (∀ a ∈ I, a • m = 0) → m = 0
  let S : Submonoid (Ideal X.A) := ⟨⟨{J | ∀ I, Q I → Q (I * J)}, fun a b I q => mul_assoc I _ _ ▸ b _ (a I q)⟩, by simp⟩
  let J := ∏ a, Ideal.span (.range fun j => (s a j).val)
  have hJ : J ∈ S := prod_mem fun a _ I q g hg m hm z => (h g hg a).eq_zero hm fun j => q _ (hR g hg a j) _ (M.smul_mem' (s a j).mem hm)
    fun b hb => by rw [← mul_smul, z _ (Ideal.mul_mem_mul hb (Ideal.subset_span ⟨j, rfl⟩))]
  obtain ⟨l, hl⟩ := Ideal.exists_pow_le_of_le_radical_of_fg (Ideal.span_le.2 (Set.range_subset_iff.2 irr)) (Submodule.fg_span (Set.finite_range _))
  have : J ^ l ≤ X.irr := by
    refine (Ideal.pow_right_mono ((Ideal.prod_span ..).trans_le (Ideal.span_mono fun x hx => ?_)) l).trans hl
    obtain ⟨f, hf, rfl⟩ := (Set.mem_fintype_prod _ _).1 hx
    choose j hj using hf
    exact ⟨j, by simp [← hj]⟩
  obtain ⟨n, hn⟩ := mem_torsion_iff_pow.1 t
  exact S.pow_mem (S.pow_mem hJ l) n ⊤ (fun _ _ m _ z => by simpa using z 1 trivial) g hg m hm fun a ha =>
    hn a (Ideal.pow_right_mono this n (by simpa using ha))

theorem good_of_koszulExact {ι : Type} [Fintype ι] {σ : ι → Type} [∀ a, Finite (σ a)] [∀ a, LinearOrder (σ a)] (s : ∀ a, σ a → X.Form)
    (hs : ∀ a, X.NoZero (s a)) (irr : ∀ j : ∀ a, σ a, ∏ a, (s a (j a)).val ∈ X.irr.radical) {R : Set X.G}
    (hR : ∀ g ∈ R, ∀ a j, g + (s a j).deg ∈ R) (h : ∀ g ∈ R, ∀ a p, M.KoszulExact (s a) p g) (hg : g ∈ R) : M.Good g := by
  have mem {g} (hg : g ∈ R) {a} (T : Finset (σ a)) : g + ∑ j ∈ T, (s a j).deg ∈ R := by
    induction T using Finset.cons_induction with
    | empty => simpa
    | cons j T _ ih => rw [sum_cons, add_comm (s a j).deg, ← add_assoc]; exact hR _ ih a j
  have null {N : X.Mod} (n : X.Null N) (h : ∀ g ∈ R, ∀ a, N.KoszulExact (s a) 0 g) {g} (hg : g ∈ R) : N.deg g = ⊥ :=
    (Submodule.eq_bot_iff _).2 fun m hm => eq_zero_of_koszulExact irr hR h hg hm (n m)
  have inj {g} (hg : g ∈ R) m (hm : m ∈ M.deg g) (z : M.toH m = 0) : m = 0 :=
    eq_zero_of_koszulExact irr hR (fun g hg a => h g hg a 0) hg hm (toH_eq_zero.1 z)
  have surj {g} (hg : g ∈ R) c (hc : c ∈ (M.H 0).deg g) : ∃ m, M.toH m = c := by
    refine (Submodule.Quotient.mk_eq_zero M.toH.hom.range).1 ((null (N := coker M.toH) (X.null_coker_toH M) (fun g hg a => ?_) hg).le ⟨c, hc, rfl⟩)
    exact koszul₃ (f := incl _ M.toH.hom.range) (f' := toQuot _ _) Subtype.val_injective (LinearMap.exact_subtype_mkQ _) (Submodule.mkQ_surjective _)
      ((h g hg a 1).map (toImage M.toH) (fun T _ m hm z => inj (mem hg T) m hm (congrArg Subtype.val z)) fun _ _ n _ => toImage_surjective _ n)
      (koszulExact_H (hs a) (by simp) (by simp))
  suffices ∀ i ≠ 0, ∀ g ∈ R, (M.H i).deg g = ⊥ from .of (fun m hm t => inj hg m hm (toH_eq_zero.2 t)) (surj hg) fun i => this _ i.succ_ne_zero g hg
  intro i
  induction i using Nat.strong_induction_on with | _ i ih =>
  intro hi g hg
  obtain ⟨i, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hi
  refine null (X.null_H M i) (fun g hg a => koszulExact_H (hs a) (fun j q l _ => ?_) (by omega)) hg
  obtain rfl | n := eq_or_ne j 0
  · exact (h g hg a q).map M.toH (fun T _ => inj (mem hg T)) fun T _ => surj (mem hg T)
  · exact .of_eq_bot fun T _ => ih j l n _ (mem hg T)

theorem good_iff_koszulExact {ι : Type} [Fintype ι] {σ : ι → Type} [∀ a, Finite (σ a)] [∀ a, LinearOrder (σ a)] (S : ∀ a, X.System (σ a))
    (hS : X.Polarises (∑ a, (S a).deg)) {R : Set X.G} (hR : ∀ g ∈ R, ∀ a, g + (S a).deg ∈ R) :
    (∀ g ∈ R, M.Good g) ↔ ∀ g ∈ R, ∀ a p, M.KoszulExact (S a).form p g := by
  refine ⟨fun h g hg a p => koszulExact_of_good (s := (S a).form) (S a).irr_le fun T _ => h _ ?_, fun h g =>
    good_of_koszulExact (fun a => (S a).form) (fun a => (S a).irr_le) (fun j => hS.mem_radical (SetLike.prod_mem_graded _ _ _ fun a _ => (S a).mem _))
      (fun g hg a _ => hR g hg a) h⟩
  simp only [System.form_deg, sum_const]
  induction #T <;> simp_all [succ_nsmul, ← add_assoc]

theorem regular_iff [Finite σ] (S : X.System σ) (hS : X.Polarises S.deg) :
    M.Regular S.deg g ↔ ∀ n p : ℕ, M.KoszulExact S.form p (g + n • S.deg) := by
  simpa [Regular] using good_iff_koszulExact (M := M) (fun _ : Unit => S) (by simpa) (R := .range fun n : ℕ => g + n • S.deg)
    (Set.forall_mem_range.2 fun n _ => ⟨n + 1, by module⟩)

theorem H_succ_eq_bot_iff (hs : X.NoZero s) (h : ∀ T : Finset σ, T.Nonempty → M.Good (g + ∑ j ∈ T, (s j).deg)) :
    (M.H (i + 1)).deg g = ⊥ ↔ M.KoszulExact s (i + 2) g := by
  simp only [← card_pos] at h
  have ex j q (hj : j ≠ 0) (hq : q ≠ 0) : (M.H j).KoszulExact s q g := .of_eq_bot fun T _ => (h T (by omega)).bot hj
  refine ⟨fun z => ?_, fun e => (Submodule.eq_bot_iff _).2 fun c hc => ?_⟩
  · refine (koszulExact_H (i := 0) hs (by simp) fun j q _ _ => ?_).of_hom M.toH (fun T _ => (h T (by omega)).toCohomology_injective_of_good)
      fun T _ => (h T (by omega)).toCohomology_surjective_of_good
    obtain ⟨rfl, rfl⟩ | n : q = 0 ∧ j = i + 1 ∨ q ≠ 0 := by omega
    exacts [.of_eq_bot (by simpa using z), ex j q (by omega) n]
  refine (koszulExact_H hs (fun j q _ _ => ?_) (by omega)).eq_zero hc fun j =>
    ((h {j} (by simp)).higher i).le ((M.H _).smul_mem' (s j).mem hc (by simp [add_comm]))
  obtain ⟨rfl, rfl⟩ | n : j = 0 ∧ q = i + 2 ∨ j ≠ 0 := by omega
  exacts [e.map M.toH (fun T _ => (h T (by omega)).toCohomology_injective_of_good) fun T _ => (h T (by omega)).toCohomology_surjective_of_good, ex j q n (by omega)]

theorem H_zero_eq_bot_iff (hs : X.NoZero s) (h : ∀ T : Finset σ, T.Nonempty → M.Good (g + ∑ j ∈ T, (s j).deg)) :
    (M.H 0).deg g = ⊥ ↔ ∀ c, M.Cochain s 1 g c → Koszul.d (fun j => (s j).val) c = 0 → c = 0 := by
  simp only [← card_pos] at h
  have ex p (hp : p ≤ 1) : (M.H 0).KoszulExact s p g := koszulExact_H hs (by simp) (by omega)
  have inj {p c} (hc : M.Cochain s (p + 1) g c) (z : M.toH.hom ∘ c = 0) : c = 0 :=
    hc.eq_zero fun T _ => (h T (by omega)).toCohomology_injective_of_good _ (hc.mem T) (congrFun z T)
  refine ⟨fun bot c hc z => inj hc ?_, fun e => (Submodule.eq_bot_iff _).2 fun m hm => ?_⟩
  · obtain e | ⟨q, b, hq, hb, e⟩ := (ex 1 le_rfl).cases (hc.map M.toH) (by rw [Koszul.d_comp, z]; ext; simp)
    · exact e
    rw [← e, hb.eq_zero fun T _ => bot.le (by simpa [card_eq_zero.1 (by omega : #T = 0)] using hb.mem T), map_zero]
  have hb : (M.H 0).Cochain s 0 g fun T => if T = ∅ then m else 0 := ⟨fun T => by split_ifs <;> simp_all, by simp +contextual⟩
  obtain ⟨c, hc, eq⟩ := hb.d.lift M.toH fun T _ => (h T (by omega)).toCohomology_surjective_of_good _ (hb.d.mem T)
  obtain rfl := e c hc (inj hc.d (by rw [← Koszul.d_comp, eq, Koszul.d_d]))
  exact (ex 0 zero_le_one).eq_zero hm fun j => by simpa [Koszul.d_apply, Koszul.sign] using (congrFun eq {j}).symm

end

variable [Fintype σ]

theorem H_eq_bot_of_sub (hs : X.NoZero s) (h : ∀ (T : Finset σ) j, 0 < #T → j + 1 = i + #T → (M.H j).deg (g - ∑ a ∈ T, (s a).deg) = ⊥) :
    (M.H i).deg g = ⊥ := (Submodule.eq_bot_iff _).2 fun c hc => by
  let _ := LinearOrder.lift' _ (Fintype.equivFin σ).injective
  obtain ⟨v, hv, rfl⟩ := KoszulExact.exists_sum (koszulExact_H hs (fun j q _ _ => .of_eq_bot fun T _ => absurd (card_le_univ T) (by omega))
    fun j q _ _ => .of_eq_bot fun T _ => by
      have := card_compl T
      convert h Tᶜ j (by omega) (by omega) using 2
      rw [← sum_add_sum_compl T]; abel) hc
  exact sum_eq_zero fun j _ => smul_eq_zero_of_right _ ((h {j} i (by simp) rfl).le (by simpa using hv j))

theorem H_eq_zero_of_smul (hs : X.NoZero s) (h : ∀ (T : Finset σ), ∀ j < i, j + #T = i + 1 → (M.H j).deg (g + ∑ a ∈ T, (s a).deg) = ⊥)
    {c : X.H i M} (hc : c ∈ (M.H i).deg g) (z : ∀ j, (s j).val • c = 0) : c = 0 :=
  let _ := LinearOrder.lift' _ (Fintype.equivFin σ).injective
  (koszulExact_H hs (fun j _ l _ => .of_eq_bot fun T _ => h T j l (by omega)) (by omega)).eq_zero hc z

theorem H_eq_bot_of_diagonal (S : X.System σ) {q : ℕ} (h : ∀ i ≥ q, (M.H i).deg (g - i • S.deg) = ⊥) (hi : q ≤ i) (n : ℕ) :
    (M.H i).deg (g - i • S.deg + n • S.deg) = ⊥ := by
  induction n generalizing i with
  | zero => simpa using h i hi
  | succ n ih =>
    refine H_eq_bot_of_sub (s := S.form) S.irr_le fun T j _ e => ?_
    convert ih (i := j) (by omega) using 2
    simp only [System.form_deg, sum_const]
    linear_combination (norm := module) e • S.deg

theorem H_eq_bot_of_box (S : X.System σ) (h : ∀ n < Fintype.card σ, ∀ i, (M.H (i + 1)).deg (g + n • S.deg) = ⊥) (n i : ℕ) :
    (M.H (i + 1)).deg (g + n • S.deg) = ⊥ := by
  induction n using Nat.strong_induction_on generalizing i with | _ n ih =>
  refine (lt_or_ge _ _).elim (h n · i) fun l => H_eq_bot_of_sub (s := S.form) S.irr_le fun T j _ _ => ?_
  obtain ⟨m, rfl⟩ := exists_add_of_le ((card_le_univ T).trans l)
  obtain ⟨j, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : j ≠ 0)
  convert ih m (by omega) j using 2
  simp only [System.form_deg, sum_const]
  module

theorem deep_of_box {h : X.G} {D : ℕ} (hh : X.Generated h) (box : ∀ i < D, ∀ n < D, (M.H i).deg (g - n • h) = ⊥) : M.Deep D h g := by
  obtain ⟨r, S, rfl⟩ := hh.exists_fin
  intro i hi n
  induction n using Nat.strong_induction_on generalizing i with | _ n ih =>
  refine (lt_or_ge _ _).elim (box i hi n) fun l => (Submodule.eq_bot_iff _).2 fun c hc => ?_
  have key j t (_ : j < D) (_ : 0 < t) (ht : t ≤ n) : (M.H j).deg (g - n • S.deg + t • S.deg) = ⊥ := by
    obtain ⟨m, rfl⟩ := exists_add_of_le ht
    convert ih m (by omega) j ‹_› using 2
    module
  exact H_eq_zero_of_smul (s := S.form) S.irr_le (fun T j _ _ => by simpa using key j #T (by omega) (by omega) (by omega)) hc fun j =>
    (key i 1 hi one_pos (by omega)).le ((M.H i).smul_mem' (S.mem j) hc)

end RamanujanBound.Variety.Mod
