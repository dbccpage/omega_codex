import Gln.GaussianModel.Foundations.SlidingFunctions.Systems.Semisimple
import Gln.GaussianModel.Foundations.SlidingFunctions.Systems.Constituents

noncomputable section
namespace GaussianFoundations.SlidingFunctions.Systems
open Set Matrix Module MonoidAlgebra
open scoped Classical
variable {G K : Type} [Group G] [Field K] {H H' : Subgroup G} {d r : ℕ}

section
variable {f x : G → K} {a : K[H]}

theorem IsChar.shift_eq_smul [CharZero K] (h : IsChar H f) {c : K} (e : shift a f = c • f) (m : x ∈ translates H f) : shift a x = c • x := by
  obtain ⟨_, ρ, t, rfl⟩ := h.exists_tight
  obtain ⟨b, rfl⟩ := Systems.mem_translates.1 m
  have : alg ρ a = c • 1 := by simpa [sub_eq_zero] using t (a - c • 1) (by simp [← shift_char, e])
  rw [shift_char, shift_entry, this]; simp

theorem IsChar.shift_eq_zero [CharZero K] (h : IsChar H f) (e : shift a f = 0) (m : x ∈ translates H f) : shift a x = 0 := by
  simpa using h.shift_eq_smul (c := 0) (by simpa) m

theorem unit_mul_mem (o : ∀ σ ∉ H, f σ = 0) (m : x ∈ translates H' f) : unit H * x ∈ translates H f := by
  refine (translates_le (V := (translates H f).comap (.mulLeft K (unit H)))).2 (fun g _ => ?_) m
  change unit H * _ ∈ translates H f
  by_cases k : g ∈ H
  · rw [unit_mul fun σ n => o _ (mt (H.mul_mem_cancel_right k).1 n)]; exact translate_mem f k
  · convert zero_mem (translates H f)
    ext σ; by_cases i : σ ∈ H <;> simp [i, o, H.mul_mem_cancel_left, k]

theorem translates_equiv (o : ∀ σ ∉ H, f σ = 0) (l : H ≤ H') (i : H.relIndex H' ≠ 0) :
    Nonempty ((reps H H' → translates H f) ≃ₗ[K] translates H' f) := by
  let Φ : (reps H H' → translates H f) →ₗ[K] G → K := ∑ g, LinearMap.funLeft K K (· * g.1) ∘ₗ (translates H f).subtype ∘ₗ .proj g
  refine ⟨(LinearEquiv.ofInjective Φ ((injective_iff_map_eq_zero _).2 fun x e => ?_)).trans (.ofEq _ _ (le_antisymm ?_ (translates_le.2 fun τ m => ?_)))⟩
  · ext g σ
    refine (em (σ ∈ H)).elim (fun m => ?_) (eq_zero_of_mem_translates (x g).2 o)
    have : ∑ a, (x a).1 (σ * (g.1⁻¹ * a)) = 0 := by simpa [Φ, mul_assoc] using congrFun e (σ * g.1⁻¹)
    rw [Fintype.sum_eq_single g fun a ne => eq_zero_of_mem_translates (x a).2 o fun k => ne (Subtype.ext
      ((existsUnique_reps i (mem_of_mem_reps a.2)).unique ⟨a.2, by simp⟩ ⟨g.2, (H.mul_mem_cancel_left m).1 k⟩))] at this
    simpa using this
  · rintro _ ⟨x, rfl⟩
    rw [LinearMap.sum_apply]
    exact sum_mem fun g _ => translate_mem_of_mem (translates_mono l (x g).2) (mem_of_mem_reps g.2)
  · obtain ⟨g, ⟨a, b⟩, -⟩ := existsUnique_reps i m
    refine ⟨Pi.single ⟨g, a⟩ ⟨_, translate_mem f b⟩, ?_⟩
    rw [LinearMap.sum_apply, Fintype.sum_eq_single ⟨g, a⟩ fun _ ne => by simp [ne]]
    ext; simp

def spread (a : K[H]) : G →₀ K := a.coeff.embDomain (.subtype _)

theorem support_spread : ↑(spread a).support ⊆ (H : Set G) := by simp +contextual [spread, subset_def]

theorem convolve_spread (h : x ∈ classes K H) : convolve (spread a) x = shift a x := by
  ext; simp [convolve, spread, shift_apply, Finsupp.sum_embDomain, h.2]

end

variable {ρ : H →* Matrix (Fin d) (Fin d) ℂ} {π : H →* Matrix (Fin r) (Fin r) ℂ} {f u : G → ℂ}

private theorem factor {A B C : Type} [Ring A] [Ring B] [Ring C] [Algebra ℂ A] [Algebra ℂ B] [Algebra ℂ C] (f : A →ₐ[ℂ] B) (g : A →ₐ[ℂ] C)
    (s : Function.Surjective f) (h : ∀ a, f a = 0 → g a = 0) : ∃ φ : B →ₐ[ℂ] C, ∀ a, φ (f a) = g a :=
  ⟨(Ideal.Quotient.liftₐ (RingHom.ker f) g h).comp (Ideal.quotientKerAlgEquivOfSurjective s).symm.toAlgHom, fun _ => by simp; rfl⟩

theorem exists_alg_eq_one (h : IsIrreducible ρ) (k : IsIrreducible π) (ne : char π ≠ char ρ) : ∃ a, alg ρ a = 1 ∧ alg π a = 0 := by
  obtain ⟨a, z, n⟩ : ∃ a, alg π a = 0 ∧ alg ρ a ≠ 0 := by
    contrapose! ne
    have : Nonempty (Fin d) := ⟨0, h.1⟩
    have : Nonempty (Fin r) := ⟨0, k.1⟩
    obtain ⟨φ, e⟩ : ∃ φ : _ →ₐ[ℂ] _, ∀ a, φ (alg π a) = alg ρ a := factor _ _ (alg_surjective k) ne
    refine char_eq (fun _ => char_of_notMem _) fun g => ?_
    rw [← Matrix.trace_map (AlgEquiv.ofBijective φ ⟨φ.toRingHom.injective, (alg_surjective h).forall.2 fun a => ⟨_, e a⟩⟩) (π g)]
    simpa [-Matrix.trace_map] using! congrArg trace (e (.single g 1))
  obtain ⟨i, j, n⟩ : ∃ i j, alg ρ a i j ≠ 0 := by simpa [← Matrix.ext_iff] using n
  choose b e using alg_surjective h
  exact ⟨∑ t, b (.single t i (alg ρ a i j)⁻¹) * a * b (.single j t 1), by simp [e, n, sum_single_one], by simp [z]⟩

theorem exists_alg_eq (h : IsIrreducible ρ) (A) (s : Finset (G → ℂ)) : ∃ a, alg ρ a = A ∧ ∀ u ∈ s, IsIrr H u → u ≠ char ρ → shift a u = 0 := by
  induction s using Finset.induction with
  | empty => simpa using alg_surjective h A
  | insert u s _ ih =>
    obtain ⟨a, e, z⟩ := ih
    simp only [Finset.forall_mem_insert]
    by_cases c : IsIrr H u ∧ u ≠ char ρ
    · obtain ⟨⟨_, π, k, rfl⟩, ne⟩ := c
      obtain ⟨b, o, y⟩ := exists_alg_eq_one h k ne
      exact ⟨b * a, by simp [o, e], fun _ _ => by rw [shift_char]; simp [y], by simp +contextual [z]⟩
    · exact ⟨a, e, by tauto, z⟩

theorem shift_sum {s : Multiset (G → ℂ)} {a : ℂ[H]} (z : ∀ v ∈ s, v ≠ u → shift a v = 0) : shift a s.sum = s.count u • shift a u := by
  rw [map_multiset_sum, Multiset.sum_map_eq_nsmul_single u fun v n m => z v m n]

theorem IsIrr.exists_shift (h : IsIrr H u) (s : Multiset (G → ℂ)) : ∃ a : ℂ[H], shift a u = u ∧ ∀ v ∈ s, IsIrr H v → v ≠ u → shift a v = 0 := by
  obtain ⟨_, ρ, i, rfl⟩ := h
  obtain ⟨a, e, z⟩ := exists_alg_eq i 1 s.toFinset
  exact ⟨a, by simp [shift_char, e], by simpa using z⟩

namespace Proof

theorem pieces_sum {s : Multiset _} (h : ∀ u ∈ s, IsIrr H u) : pieces H s.sum = s := by
  have e : (pieces H s.sum).sum = s.sum := by rw [pieces, dite_eq_left ⟨s, h, rfl⟩]; generalize_proofs k; exact k.choose_spec.2
  ext u
  by_cases i : IsIrr H u
  · obtain ⟨a, o, z⟩ := i.exists_shift (s + pieces H s.sum)
    have := congrArg (shift a) e
    rw [shift_sum fun v m => z v (by simp [m]) (isIrr_of_mem m), shift_sum fun v m => z v (by simp [m]) (h v m), o] at this
    simpa [i.one_ne_zero] using congrFun this 1
  · rw [Multiset.count_eq_zero.2 (mt (h u) i), Multiset.count_eq_zero.2 (mt isIrr_of_mem i)]

theorem sum_pieces (h : IsChar H f) : (pieces H f).sum = f := by
  obtain ⟨s, i, rfl⟩ := AddSubmonoid.exists_multiset_of_mem_closure (h.induction (Q := (· ∈ AddSubmonoid.closure {u | IsIrr H u})) (zero_mem _)
    (fun _ _ => add_mem) fun d ρ i => AddSubmonoid.subset_closure ⟨d, ρ, i, rfl⟩)
  rw [pieces_sum i]

theorem exists_alg (h : IsChar H f) (i : IsIrreducible ρ) (A) : ∃ a, alg ρ a = A ∧ shift a f = (mult H f (char ρ) : ℂ) • entry ρ A := by
  obtain ⟨a, rfl, z⟩ := exists_alg_eq i A (parts H f)
  refine ⟨a, rfl, ?_⟩
  rw [← shift_char, Nat.cast_smul_eq_nsmul, mult, ← shift_sum fun v m => z v (mem_parts.2 m) (isIrr_of_mem m), sum_pieces h]

theorem mem_pieces_iff (h : IsChar H f) (l : H ≤ H') : u ∈ pieces H f ↔ IsIrr H u ∧ u ∈ translates H' f := by
  rw [← and_iff_right_of_imp isIrr_of_mem]
  refine and_congr_right fun k => ?_
  obtain ⟨_, ρ, i, rfl⟩ := id k
  obtain ⟨a, o, e⟩ := exists_alg h i 1
  refine ⟨fun m => translates_mono l ?_, fun m => by_contra fun n => k.ne_zero ?_⟩
  · rw [entry_one] at e
    exact (Submodule.smul_mem_iff _ (mod_cast (mult_pos.2 m).ne')).1 (mem_translates.2 ⟨a, e⟩)
  · simpa [k.isChar.unit_mul, shift_char, o] using h.shift_eq_zero (e.trans (by simp [mult_eq_zero.2 n])) (unit_mul_mem (fun _ => h.eq_zero) m)

theorem translates_eq (h : IsChar H f) (l : H ≤ H') : translates H' f = ⨆ u ∈ pieces H f, translates H' u := by
  refine le_antisymm (translates_le.2 fun g m => ?_) (iSup₂_le fun u m => translates_le_of_mem ((mem_pieces_iff h l).1 m).2)
  have := multiset_sum_mem (S := (⨆ u ∈ pieces H f, translates H' u).comap (LinearMap.funLeft ℂ ℂ (· * g))) (pieces H f)
    fun u k => le_iSup₂ (f := fun u _ => translates H' u) u k (translate_mem u m)
  rwa [sum_pieces h] at this

theorem exists_smul (h : IsChar H f) {a : ℂ[H]} (c : shift a f ∈ classes ℂ H) (m : u ∈ pieces H f) : ∃ z : ℂ, shift a u = z • u := by
  have z (b : ℂ[H]) : shift (b * a - a * b) f = 0 := by
    obtain ⟨_, ρ, rfl⟩ := h
    rw [shift_char] at c ⊢
    simp only [map_sub, sub_eq_zero, map_mul]
    induction b using induction_linear with
    | zero => simp
    | add _ _ h k => simp [add_mul, mul_add, h, k]
    | single g z =>
      refine entry_eq ρ (fun _ => entry_of_notMem ρ _) fun σ => ?_
      have := c.2 g g.2 σ
      simp only [← H.coe_mul, entry_coe, map_mul, mul_assoc, trace_mul_comm (ρ g)] at this
      simp [this]
  obtain ⟨⟨_, ρ, i, rfl⟩, t⟩ := (mem_pieces_iff h le_rfl).1 m
  obtain ⟨c, e⟩ := (Algebra.IsCentral.mem_center_iff ℂ (x := alg ρ a)).1 <| Subalgebra.mem_center_iff.2 <| (alg_surjective i).forall.2 fun b => by
    have := isSemisimple_iff.1 i.semisimple _ (shift_char ρ _ ▸ h.shift_eq_zero (z b) t)
    rwa [map_sub, map_mul, map_mul, sub_eq_zero] at this
  exact ⟨c, by simp [shift_char, e, Algebra.algebraMap_eq_smul_one]⟩

theorem finrank_sup (s : Finset (G → ℂ)) (h : ∀ u ∈ s, IsIrr H u) :
    FiniteDimensional ℂ ↥(s.sup (translates H)) ∧ finrank ℂ ↥(s.sup (translates H)) = ∑ u ∈ s, dim u ^ 2 := by
  induction s using Finset.induction with
  | empty => exact ⟨finiteDimensional_bot .., finrank_bot ..⟩
  | insert u s n ih =>
    obtain ⟨k, h⟩ := Finset.forall_mem_insert .. |>.1 h
    obtain ⟨_, ih⟩ := ih h
    obtain ⟨a, o, z⟩ := k.exists_shift s.1
    have dis : translates H u ⊓ s.sup (translates H) = ⊥ := eq_bot_iff.2 fun x ⟨i, j⟩ => by
      simpa [k.isChar.shift_eq_smul (o.trans (one_smul ..).symm) i] using
        Finset.sup_le (a := (shift a).ker) (fun v m _ => (h v m).isChar.shift_eq_zero (z v m (h v m) (ne_of_mem_of_not_mem m n))) j
    obtain ⟨d, ρ, i, rfl⟩ := k
    have e := (LinearEquiv.ofInjective (entry ρ) ((injective_iff_map_eq_zero _).2 ((alg_surjective i).forall.2 (isSemisimple_iff.1 i.semisimple)))).trans
      (.ofEq _ (translates H (char ρ)) (by ext; simp [mem_translates, shift_char, (alg_surjective i).exists]))
    have := e.finiteDimensional
    have := Submodule.finrank_sup_add_finrank_inf_eq (translates H (char ρ)) (s.sup (translates H))
    rw [dis, ← e.finrank_eq, ih] at this
    rw [Finset.sup_insert]
    exact ⟨inferInstance, by simpa [n, sq, finrank_matrix] using this⟩

theorem mem_pieces_iff_hom (i : IsIrreducible ρ) (s : IsSemisimple π) :
    char ρ ∈ pieces H (char π) ↔ ∃ A : Matrix (Fin r) (Fin d) ℂ, A ≠ 0 ∧ ∀ σ, π σ * A = A * ρ σ := by
  choose a o e using exists_alg (isChar_char π) i
  simp only [shift_char] at e
  have t := isSemisimple_iff.1 s
  refine ⟨fun m => ?_, fun ⟨A, n, c⟩ => by_contra fun m => n ?_⟩
  · have : NeZero d := ⟨i.1.ne'⟩
    obtain ⟨j, -, n⟩ := Finset.exists_ne_zero_of_sum_ne_zero (show (alg π (a (.single 0 0 1))).trace ≠ 0 by
      have := congrFun (e (.single 0 0 1)) (1 : H)
      simp only [Pi.smul_apply, entry_coe, map_one, one_mul] at this
      simpa [this, mult_eq_zero])
    refine ⟨.of fun x y => alg π (a (.single y 0 1)) x j, fun z => n (congrFun₂ z j 0), fun σ => ?_⟩
    ext x y
    have := t (.single σ 1 * a (.single y 0 1) - ∑ z, ρ σ z y • a (.single z 0 1)) (by
      simp only [map_sub, map_mul, map_sum, map_smul, ← shift_entry, e, sub_eq_zero, smul_comm (ρ σ _ y), ← Finset.smul_sum]
      simp only [shift_entry, ← map_smul, ← map_sum]
      congr 2; ext; simp [Matrix.mul_apply, Matrix.sum_apply, Matrix.single_apply, ite_and])
    simpa [Matrix.mul_apply, Matrix.sum_apply, sub_eq_zero, mul_comm (ρ σ _ y)] using congrFun₂ this x j
  · have k b : alg π b * A = A * alg ρ b := by
      induction b using induction_linear with
      | zero => simp
      | add _ _ h k => simp [Matrix.add_mul, Matrix.mul_add, h, k]
      | single => simp [c]
    simpa [o, t (a 1) (by simp [e, mult_eq_zero.2 m])] using (k (a 1)).symm

end Proof

instance characters : Characters G where
  sum_pieces := Proof.sum_pieces
  pieces_sum := Proof.pieces_sum
  independent H := linearIndepOn_iff'.2 fun s c i e u m => by
    obtain ⟨a, o, z⟩ := IsIrr.exists_shift (i m) s.1
    have := congrArg (shift a) e
    rw [map_sum, Finset.sum_eq_single_of_mem u m fun v m n => by simp [z v m (i m) n]] at this
    simpa [o, IsIrr.ne_zero (i m)] using this
  separate {H _ ρ} A s i := by
    obtain ⟨a, rfl, z⟩ := exists_alg_eq i A s
    exact ⟨spread a, support_spread, (convolve_spread (isChar_char ρ).mem_classes).trans (shift_char ..),
      fun u m k n => (convolve_spread k.isChar.mem_classes).trans (z u m k n)⟩
  span_eq_top i := Submodule.eq_top_iff'.2 <| (alg_surjective i).forall.2 fun a => by
    rw [alg, lift_apply]; exact sum_mem fun g _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨g, rfl⟩)
  mem_pieces_iff_hom := Proof.mem_pieces_iff_hom
  mem_translates_char s := ⟨fun m => let ⟨_, e⟩ := mem_translates.1 m; ⟨_, e.symm.trans (shift_char ..)⟩, fun ⟨A, e⟩ => e ▸ tight_iff.1 (isSemisimple_iff.1 s) A⟩
  mem_pieces_iff := Proof.mem_pieces_iff
  translates_eq := Proof.translates_eq
  inf_classes {H H' f} h l := by
    refine le_antisymm (fun x ⟨m, c⟩ => ?_) (Submodule.span_le.2 fun u m =>
      have ⟨i, t⟩ := (Proof.mem_pieces_iff h l).1 (mem_parts.1 m); ⟨t, i.isChar.mem_classes⟩)
    obtain ⟨a, rfl⟩ := mem_translates.1 (unit_mul c.1 ▸ unit_mul_mem (fun _ => h.eq_zero) m)
    have := multiset_sum_mem (S := (Submodule.span ℂ ↑(parts H f)).comap (shift a)) (pieces H f) fun u m => by
      obtain ⟨z, e⟩ := Proof.exists_smul h c m
      rw [Submodule.mem_comap, e]; exact Submodule.smul_mem _ _ (Submodule.subset_span (mem_parts.2 m))
    rwa [Proof.sum_pieces h] at this
  finrank_translates {H H' f} h l i := by
    obtain ⟨e⟩ := translates_equiv (fun _ => h.eq_zero) l i
    have := Proof.finrank_sup (parts H f) fun _ m => isIrr_of_mem (mem_parts.1 m)
    rw [show (parts H f).sup (translates H) = translates H f by simp [Finset.sup_eq_iSup, Proof.translates_eq h]] at this
    obtain ⟨_, k⟩ := this
    exact ⟨e.finiteDimensional, by simp [← e.finrank_eq, finrank_pi_fintype, k, card_reps i]⟩

end GaussianFoundations.SlidingFunctions.Systems
