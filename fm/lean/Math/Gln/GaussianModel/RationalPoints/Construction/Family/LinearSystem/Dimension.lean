import Gln.GaussianModel.RationalPoints.Construction.Family.LinearSystem.Abel
import Mathlib.Algebra.Module.Submodule.Union

noncomputable section
namespace GaussianFoundations.Points.Construction
open Finsupp Module Filter Roch
variable {k : Type} [Field k] [Ground k] {D E : M k →₀ ℤ} {W : Submodule k (M k → k)} {S : Finset (M k)} {f g : M k → k}

theorem exists_sec_zeros (h : 0 ≤ E) (d : D.degree = E.degree) (s : divSum D = divSum E) : ∃ f ∈ Sec D, ∀ p, f p = 0 ↔ E p ≠ 0 :=
  let ⟨m, a, n⟩ := exists_unit_sec (E := D - E) (by simp [d]) (by simp [s])
  ⟨m * theta E.support, by simpa using mul_mem_sec a (theta_support_mem_sec h), by simp [n]⟩

theorem Roch.exists_sec (h : 0 < D.degree) : ∃ f ∈ Sec D, f (divSum D) = 0 ∧ ∀ᶠ p in cofinite, f p ≠ 0 := by
  have : 0 ≤ single (0 : M k) (D.degree - 1) := single_nonneg.2 (by omega)
  obtain ⟨f, a, z⟩ := exists_sec_zeros (D := D) (E := single (divSum D) 1 + _) (add_nonneg (by simp) this) (by simp) (by simp)
  refine ⟨f, a, (z _).2 ?_, (Finset.eventually_cofinite_notMem _).mono fun p n e => n (mem_support_iff.2 ((z p).1 e))⟩
  rw [Finsupp.add_apply, single_eq_same]; exact (add_pos_of_pos_of_nonneg one_pos (this _)).ne'

theorem sec_eq_bot_of_neg (h : D.degree < 0) : Sec D = ⊥ := (Submodule.eq_bot_iff _).2 fun f a => by
  obtain ⟨g, b, z, n⟩ := exists_sec (D := -D) (by simpa)
  obtain ⟨c, e⟩ := mem_sec_zero.1 (add_neg_cancel D ▸ mul_mem_sec a b)
  exact sec_ext a (zero_mem _) (n.mono fun p n => mul_right_cancel₀ n (((congrFun e p).trans (congrFun e (divSum (-D))).symm).trans (by rw [Pi.mul_apply, z]; simp))).frequently

theorem determined_sec (h : D.degree < S.card) : Determined (Sec D) S := by
  rw [determined_iff, vanishing_sec, sec_eq_bot_of_neg (by simpa), scaled, Submodule.map_bot]

instance (D : M k →₀ ℤ) : FiniteDimensional k (Sec D) := by
  obtain ⟨S, e⟩ := Infinite.exists_subset_card_eq (M k) (D.degree.toNat + 1)
  exact .of_injective (LinearMap.funLeft k k ((↑) : S → M k) ∘ₗ (Sec D).subtype) <| (injective_iff_map_eq_zero _).2 fun f z =>
    Subtype.ext (determined_sec (S := S) (by omega) f f.2 fun p m => congrFun z ⟨p, m⟩)

theorem sec_eq_bot (h : E.degree = 0) (h' : divSum E ≠ 0) : Sec E = ⊥ := (Submodule.eq_bot_iff _).2 fun f a => by
  classical
  obtain ⟨g, b, z⟩ := exists_sec_zeros (D := single 0 1 - E) (E := single (-divSum E) 1) (by simp) (by simp [h]) (by simp)
  have c : f * g ∈ Sec (single 0 1) := by simpa using mul_mem_sec a b
  let T : Finset (M k) := {.mk 0 0 (by simp), .mk 1 0 (by simp)}
  have := congrFun (determined_sec (S := T) (by simp [T]) _
    (sub_mem c (neg_mem_sec c (by simp [single_apply, eq_comm]))) (by simp [T])) 0
  have n : g 0 ≠ 0 := by simp [z, single_apply, h']
  have := Ground.two_ne (k := k)
  exact determined_sec (S := {0}) (by simp [h]) f a (by clear z a b c; simp_all; grind)

theorem finrank_scaled_sec (n : ∀ᶠ p in cofinite, f p ≠ 0) (D) : finrank k (scaled f (Sec D)) = finrank k (Sec D) := by
  rw [scaled, ← LinearMap.range_domRestrict]
  exact LinearMap.finrank_range_of_inj fun a b e => Subtype.ext (sec_ext a.2 b.2 (n.mono fun p n => mul_left_cancel₀ n (congrFun e p)).frequently)

theorem finrank_vanishing_sec (D : M k →₀ ℤ) (S) : finrank k (vanishing (Sec D) S) = finrank k (Sec (D - divOf S)) := by
  rw [vanishing_sec, finrank_scaled_sec ((eventually_theta S).mono fun _ e => e ▸ one_ne_zero)]

theorem Roch.interpolates_iff : Interpolates (Sec D) S ↔ finrank k (Sec D) = S.card + finrank k (Sec (D - divOf S)) := by
  let r := LinearMap.funLeft k k ((↑) : S → M k) ∘ₗ (Sec D).subtype
  have : vanishing (Sec D) S = r.ker.map (Sec D).subtype := by ext; simp [r, funext_iff (g := (0 : S → k)), and_comm]
  rw [← finrank_vanishing_sec, this, Submodule.finrank_map_subtype_eq, ← r.finrank_range_add_finrank_ker, Nat.add_right_cancel_iff,
    show S.card = finrank k (S → k) by simp, ← Submodule.eq_top_iff_finrank_eq, LinearMap.range_eq_top, Function.Surjective,
    (LinearMap.funLeft_surjective_of_injective k k ((↑) : S → M k) Subtype.val_injective).forall]
  simp [Interpolates, r, funext_iff]

theorem finrank_sec (h : 0 < D.degree) : (finrank k (Sec D) : ℤ) = D.degree := by
  induction d : D.degree.toNat generalizing D with | zero => omega | succ j ih => ?_
  obtain ⟨f, a, -, n⟩ := exists_sec h
  obtain ⟨u, n, z⟩ := (n.and (eventually_cofinite_ne (divSum D))).exists
  rw [(interpolates_iff (S := {u})).1 fun v => ⟨(v u / f u) • f, (Sec D).smul_mem _ a, by simp [n]⟩]
  by_cases e : D.degree = 1
  · rw [sec_eq_bot (by simp [e]) (by simp [sub_eq_zero, z.symm])]; simp [e]
  · rw [Nat.cast_add, ih (by simp; omega) (by simp; omega)]; simp

theorem interpolates_sec (h : S.card < D.degree) : Interpolates (Sec D) S := by
  rw [interpolates_iff]; zify; rw [finrank_sec (by omega), finrank_sec (by simpa)]; simp

theorem finrank_sec_eq_zero (h : D.degree = 0) : finrank k (Sec D) = 0 ↔ divSum D ≠ 0 :=
  Submodule.finrank_eq_zero.trans ⟨fun e z => let ⟨_, a, n⟩ := exists_unit_sec h z; n 0 (congrFun (e.le a) 0), sec_eq_bot h⟩

theorem interpolates_sec_iff (h : D.degree = S.card) (n : S.Nonempty) : Interpolates (Sec D) S ↔ divSum D ≠ ∑ p ∈ S, p := by
  have : finrank k (Sec D) = S.card := mod_cast (finrank_sec (by simpa [h])).trans h
  rw [interpolates_iff, this, left_eq_add, finrank_sec_eq_zero] <;> simp [h, sub_eq_zero]

theorem determined_sec_iff (h : D.degree = S.card) : Determined (Sec D) S ↔ divSum D ≠ ∑ p ∈ S, p := by
  have : FiniteDimensional k (vanishing (Sec D) S) := Submodule.finiteDimensional_inf_left ..
  rw [determined_iff, ← Submodule.finrank_eq_zero, finrank_vanishing_sec, finrank_sec_eq_zero] <;> simp [h, sub_eq_zero]

theorem exists_sec_div {ι : Type*} {f g : ι → M k → k} (h : ∀ i, f i ∈ Sec D) (h' : ∀ i, g i ∈ Sec E) (free : ∀ p, ∃ i, f i p ≠ 0)
    (e : ∀ i j, f i * g j = f j * g i) : ∃ r ∈ Sec (E - D), ∀ i, g i = f i * r := by
  choose j n using free
  have q (i p) : g i p = f i p * (g (j p) p / f (j p) p) := by have := n p; field_simp; exact (mul_comm ..).trans (congrFun (e ..) p)
  refine ⟨_, mem_sec.2 fun u => ((mem_sec.1 (h' (j u)) u).div (mem_sec.1 (h (j u)) u) (n u)).congr ?_, fun i => funext (q i)⟩
  filter_upwards [eventually_ne_zero_of_mem_sec (h (j u)) (Function.ne_iff.2 ⟨u, n u⟩)] with p n
  rw [q (j u) p]; field_simp

theorem mul_sec_eq (h : W ≤ Sec D) (free : ∀ p, ∃ f ∈ W, f p ≠ 0) (n : D.degree < E.degree) : W * Sec E = Sec (D + E) := by
  obtain ⟨f, a, z⟩ := free 0
  have d : 0 ≤ D.degree := not_lt.1 fun l => z (congrFun ((sec_eq_bot_of_neg l).le (h a)) 0)
  replace z := eventually_ne_zero_of_mem_sec (h a) (Function.ne_iff.2 ⟨0, z⟩)
  have := ((eventually_cofinite.1 z).insert 0).to_subtype
  obtain ⟨g, b, w⟩ := Dual.exists_forall_mem_ne_zero_of_forall_exists W (fun p : ↥(insert 0 {p | ¬f p ≠ 0}) => .proj p.1) fun p => free p
  have z' := eventually_ne_zero_of_mem_sec (h b) (Function.ne_iff.2 ⟨0, w ⟨0, .inl rfl⟩⟩)
  have fin (f D) : FiniteDimensional k (scaled f (Sec (k := k) D)) := Module.Finite.map ..
  have i : scaled f (Sec E) ⊓ scaled g (Sec E) ≤ scaled (f * g) (Sec (E - D)) := by
    rintro _ ⟨⟨r, hr, rfl⟩, s, hs, e : g * s = f * r⟩
    obtain ⟨t, c, q⟩ := exists_sec_div (D := D) (E := E) (f := ![f, g]) (g := ![s, r]) (by simp [h a, h b]) (by simp_all)
      (fun p => by by_cases z : f p ≠ 0; exacts [⟨0, z⟩, ⟨1, w ⟨p, .inr z⟩⟩]) (by simp [e])
    exact ⟨t, c, by simp [show r = g * t from q 1]⟩
  have l : scaled f (Sec E) ⊔ scaled g (Sec E) ≤ W * Sec E := by apply sup_le <;> rintro _ ⟨r, m, rfl⟩ <;> exact Submodule.mul_mem_mul ‹_› m
  have l' := (mul_le_mul_left h _).trans (sec_mul_le D E)
  refine l'.antisymm ((Submodule.eq_of_le_of_finrank_le (l.trans l') ?_).ge.trans l)
  have := (Submodule.finrank_mono i).trans (Submodule.finrank_map_le ..)
  have e := Submodule.finrank_sup_add_finrank_inf_eq (scaled f (Sec E)) (scaled g (Sec E))
  rw [finrank_scaled_sec z, finrank_scaled_sec z'] at e
  have x := finrank_sec (D := E); have y := finrank_sec (D := E - D); have z := finrank_sec (D := D + E)
  rw [map_sub] at y; rw [map_add] at z; omega

theorem forms_eq (d : Idx (M k) →₀ ℕ) : Points.forms d = Sec (single 0 (2 * d ())) := by
  obtain ⟨n, rfl⟩ : ∃ n, d = single () n := ⟨d (), by ext ⟨⟩; simp⟩
  let F (n : ℕ) := Points.forms (X := M k) (single () n)
  have le (n) : F n ≤ Sec (single 0 (2 * n)) := fun _ h => by simpa only [single_eq_same] using form_mem_sec h
  have small (n) (z : 0 < n) (v : Fin (2 * n) → M k → k) (h : ∀ i, v i ∈ F n) (i : ∀ c : _ → k, (∀ p, ∑ i, c i * v i p = 0) → ∀ i, c i = 0) :
      F n = Sec (single 0 (2 * n)) := Submodule.eq_of_le_of_finrank_le (le n) <| by
    have := LinearIndependent.fintype_card_le_finrank (R := k) (b := fun i => (⟨v i, h i⟩ : F n))
      (Fintype.linearIndependent_iff.2 fun c e => i c fun p => by simpa using congr(($e).1 p))
    zify at this ⊢; rw [finrank_sec (by rw [degree_single]; omega), degree_single]; simpa using this
  have one := small 1 one_pos (fun a p => pen p a) isForm_pencil fun (c : Fin 2 → k) h => by
    have a := h 0; have b := h (.mk 0 0 (by simp)); clear h small le; simp_all
  rw [single_eq_same]; change F n = _
  induction n with
  | zero => exact (le 0).antisymm fun f h => by obtain ⟨c, rfl⟩ := mem_sec_zero.1 (by simpa using h); simpa [F] using .const c
  | succ n ih =>
    obtain _ | _ | n := n
    · exact one
    · refine small 2 two_pos (fun a p => coord p a) form_coord fun (c : Fin 4 → k) (h : ∀ p, ∑ i : Fin 4, _ = _) => ?_
      have i := Ground.i_sq (k := k); have t := Ground.two_ne (k := k)
      have a := h 0; have b := h (.mk 0 0 (by simp)); have d := h (.mk 1 0 (by simp)); have e := h (.mk Ground.i (1 - Ground.i) (by grind))
      clear h small le one ih; simp [Fin.sum_univ_four] at a b d e; show ∀ i : Fin 4, _; intro j; fin_cases j <;> simp <;> grind
    refine (le _).antisymm ?_
    have := mul_sec_eq (le 1) (fun p => let ⟨a, e⟩ := exists_pencil_eq_one p; ⟨_, isForm_pencil a, by simp [e]⟩)
      (E := single 0 (2 * (n + 2 : ℕ))) (by simp only [degree_single]; omega)
    rw [← single_add, ← mul_add, ← Nat.cast_add, add_comm 1, ← ih] at this
    exact this.ge.trans (Submodule.mul_le.2 fun _ a _ b => (IsForm.mul a b).cast (by rw [← single_add, add_comm]))

end GaussianFoundations.Points.Construction
