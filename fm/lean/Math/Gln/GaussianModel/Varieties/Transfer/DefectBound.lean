import Gln.GaussianModel.Varieties.Transfer.SolutionKernel
import Gln.GaussianModel.Varieties.Transfer.Koszul
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace GaussianVarieties.Transfer
open Filter Contract RamanujanBound Local.Value Blocks
open Jets (rlen)
variable {A Λ J α : Type} [CommRing A] [IsDomain A] [IsPrincipalIdealRing A] [Algebra A Qbar] [Rational A] [Ring Λ] [Fintype J] [Fintype α] [DecidableEq α]
  {S T : Blocks} {G : Local A} {Q : G.Value Λ} {N : Submodule Λ Q}

structure Shifting (M : G.Value Λ) (top : (S.ι → ℕ) → Submodule Λ M) (mark : S.Mark → Submodule Λ M) (μ : (S.Var → ℕ) → Module.End Λ M) : Prop where
  zero : mark .zero = ⊥
  add (E E' s) : μ (E + E') s = μ E (μ E' s)
  linear (E) : M.Linear M (μ E)
  eq_zero {E d s} : s ∈ top d → μ E s = 0 → s = 0
  mem_top {E d s} : s ∈ top d → μ E s ∈ top fun k => d k + ∑ j, E ⟨k, j⟩
  mem_mark {E m s} : s ∈ mark m → μ E s ∈ mark (m.shift E)
  divisor (E k s) : μ E s ∈ mark (.divisor E k)

theorem exponents_add (ν ν') : S.exponents (ν + ν') = S.exponents ν + S.exponents ν' := by ext; simp [exponents, ← Finset.sum_add_distrib, ite_add_ite]

theorem Shifting.defect_le [BigLength Λ] {M : G.Value Λ} {top mark μ} (h : Shifting (S := S) M top mark μ) [∀ d, FinLen Λ (top d)] (m : J → S.Mark) (f : J → α → G.Coef)
    {d : S.ι → ℕ} {N g} (eq : ∀ n : ℕ, N (g + n : ℤ) = M.sol mark (.range fun j => (m j, f j)) (top (d · + n))) :
    Contract.defect (fun j => (μ (S.exponents (Pi.single j 1))).compLeft α) N g ≤
      2 * rlen Λ (M.sol mark (.range fun j => (cycleMarks α m j, cycleCoefs f j)) (top (d · + (S.width + 1)))) -
        ∑ T : Face S, rlen Λ (M.sol mark (.range fun j => (m j, f j)) (top (d · + T.card))) := by
  let C (T : Face S) := M.sol mark (.range fun j => (m j, f j)) (top (d · + T.card))
  let K := Jets.kos fun j => (μ (S.exponents (Pi.single j 1))).compLeft α
  suffices rlen Λ ↥(Submodule.pi .univ C ⊓ K.ker) ≤ rlen Λ (M.sol mark (.range fun j => (cycleMarks α m j, cycleCoefs f j)) (top (d · + (S.width + 1)))) by
    rw [Contract.defect, funext fun T : Face S => eq T.card]; linarith [rlen_eq_rlen_inf_ker_add_rlen_map (Submodule.pi .univ C) K, realLength_pi C]
  obtain ⟨i, hi⟩ : ∃ i : (Face S → α → M) →ₗ[Λ] Face S × α → M, ∀ c p, i c p = μ (S.exponents (outside p.1)) (c p.1 p.2) :=
    ⟨.pi fun p => μ _ ∘ₗ .proj p.2 ∘ₗ .proj p.1, fun _ _ => rfl⟩
  refine ENNReal.toReal_mono GaussianVarieties.Fibre.FinLen.out (moduleLength_le_of_injective (i.restrict fun c ⟨k, z⟩ => ?_) ((injective_iff_map_eq_zero _).2 fun c z =>
    Subtype.ext (funext₂ fun T a => h.eq_zero ((mem_sol.1 (c.2.1 T trivial)).1 a) ((hi c (T, a)).symm.trans congr(($z).1 (T, a))))))
  replace k (T) := mem_sol.1 (k T trivial)
  refine mem_sol.2 ⟨fun p => ?_, Set.forall_mem_range.2 ?_⟩
  · rw [hi]; convert h.mem_top ((k p.1).1 p.2) using 3
    simp only [exponents]; rw [Finset.sum_comm, add_assoc]
    simp only [Fintype.sum_ite_eq, outside, ← Finset.card_eq_sum_ite (Finset.subset_univ _), Finset.card_add_card_compl, Fintype.card_fin]
  have ite (p) [Decidable p] (x : G.Coef) (s) : M.op (if p then x else 0).unop s = if p then M.op x.unop s else 0 := by split_ifs <;> simp
  rintro ⟨T, j | ⟨_ | j, a⟩⟩ <;> simp only [form_apply, cycleCoefs, cycleMarks, ite, hi]
  · simpa [Fintype.sum_prod_type_right, form_apply, h.linear _ _ _] using h.mem_mark (E := S.exponents (outside T)) ((k T).2 _ ⟨j, rfl⟩)
  · rw [h.zero]
    refine Eq.trans ?_ (congr(μ (S.exponents (outside T)) ($(LinearMap.mem_ker.1 z) T a)).trans (map_zero _))
    simp only [Fintype.sum_prod_type, Fintype.sum_ite_eq', MulOpposite.unop_intCast, SubringClass.coe_intCast, map_intCast, Module.End.intCast_apply, Koszul.coef,
      Finset.sum_smul, K, Jets.kos_apply, Finset.sum_apply, map_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j m => ?_
    simp [show outside (T.erase j) = outside T + Pi.single j 1 by ext k; by_cases h : k = j <;> simp [outside, h, m], exponents_add, h.add]
  · simpa using h.divisor ..

section
variable (X : Variety A) [e : Embedded X S]

def cancels : Submonoid X.A where
  carrier := {b | IsLeftRegular b ∧ ∀ (a : A) p, a ≠ 0 → b ∣ a • p → b ∣ p}
  one_mem' := ⟨isRegular_one.1, by simp⟩
  mul_mem' {b c} x y := ⟨x.1.mul y.1, fun a p n d => by
    obtain ⟨p, rfl⟩ := x.2 a p n (dvd_of_mul_right_dvd d)
    exact mul_dvd_mul_left _ (y.2 a p n (d.imp fun _ h => x.1 (by simpa [mul_assoc] using h)))⟩

def Cancels : Prop := ∀ v, e.reduce (.X v) ∈ cancels X

variable (S) in
theorem exists_cancels : ∃ D : ℤ, D ≠ 0 ∧ ∀ (A : Type) [CommRing A] [IsDomain A] [IsPrincipalIdealRing A] [Algebra A Qbar] [Rational A], IsUnit (D : A) →
    ∀ (X : Variety A) [Embedded X S] [Jets.Base X], Cancels X := by
  choose D ne pure using fun v : S.Var => exists_pure (insert (.X v) (S.ideal ℤ))
  refine ⟨∏ v, D v, Finset.prod_ne_zero_iff.2 fun v _ => ne v, fun A _ _ _ _ _ u X e b v => ⟨isLeftRegular_iff_right_eq_zero_of_mul.2 (e.surjective.forall.2 fun f z => ?_),
    fun a => e.surjective.forall.2 fun f n d => ?_⟩⟩
  · have := b.flat
    refine Algebra.TensorProduct.includeRight_injective (R := A) (A := Qbar) Rational.injective ((bar_map X f).symm.trans (Eq.trans ?_ (map_zero _).symm))
    refine (Layout.bar_zero e (u := 1) fun _ => one_pos).le (Ideal.mem_map_of_mem _ (Mark.le_ideal (Ideal.Quotient.eq_zero_iff_mem.1
      (eq_zero_of_monomial (u := 1) (E := Pi.single v 1) ?_))))
    simpa [Blocks.monomial, Pi.single_apply, mul_comm] using! Ideal.Quotient.eq_zero_iff_mem.2
      (Blocks.map_ideal.le (Ideal.mem_map_of_mem (MvPolynomial.map (algebraMap A Qbar)) (e.reduce_eq_zero.1 ((map_mul ..).trans z))))
  have key (f) : e.reduce (.X v) ∣ e.reduce f ↔ f ∈ Transfer.ideal A (insert (.X v) (S.ideal ℤ)) := by
    rw [Transfer.ideal, Set.image_insert_eq, Ideal.mem_span_insert, ← Ideal.map, ← algebraMap_int_eq, Blocks.map_ideal]
    refine e.surjective.exists.trans (exists_congr fun g => ?_)
    simp [← sub_eq_iff_eq_add', ← e.reduce_eq_zero, sub_eq_zero, mul_comm]
  rw [← map_smul, key, MvPolynomial.smul_eq_C_mul] at d
  rw [Int.cast_prod, IsUnit.prod_univ_iff] at u
  exact (key f).2 (pure v A (FractionRing A) (u v) f ((Ideal.unit_mul_mem_iff_mem _ ((Ne.isUnit (a := algebraMap A (FractionRing A) a) (by simpa)).map MvPolynomial.C)).1
    (by simpa using map_mem_ideal (algebraMap A (FractionRing A)) d)))

omit e in
theorem exists_divide [X.Projective] {b h} (c : b ∈ cancels X) (m : b ∈ X.deg h) (g) : ∃ ρ : X.A →ₗ[A] X.A, ∀ p ∈ X.deg g, ρ (b * p) = p := by
  have : Module.Finite A (X.deg (h + g)) := .of_fg (X.fg_deg _)
  let μ := LinearMap.mulLeft A b
  have mem (p) : μ.range.mkQ p = 0 ↔ b ∣ p := (Submodule.Quotient.mk_eq_zero _).trans (exists_congr fun _ => eq_comm)
  have : Module.IsTorsionFree A (_ ⧸ μ.range) := .of_smul_eq_zero fun a => μ.range.mkQ_surjective.forall.2 fun p z =>
    or_iff_not_imp_left.2 fun n => (mem p).2 (c.2 a p n ((mem _).1 z))
  obtain ⟨r, hr⟩ := exists_retraction (μ.range.mkQ ∘ₗ (X.deg (h + g)).subtype)
  refine ⟨(LinearEquiv.ofInjective μ c.1).symm ∘ₗ ((X.deg _).subtype ∘ₗ r).codRestrict _ (fun x => (Submodule.Quotient.mk_eq_zero _).1 (hr x).1) ∘ₗ
    (X.O.proj _).codRestrict _ (X.O.proj_mem _), fun p k => (LinearEquiv.symm_apply_eq _).2 (Subtype.ext ?_)⟩
  have := X.O.proj_of_mem (X.mul_mem m k rfl)
  exact congr(($((hr _).2 ((mem _).2 ⟨p, this⟩))).1).trans this

def mono (u : S.ι → ℕ) (E : S.Var → ℕ) : X.A := e.reduce (∏ v, .X v ^ (E v * u v.1))

theorem mono_mem (u E) : mono X u E ∈ X.deg (e.degree fun k => (∑ j, E ⟨k, j⟩ : ℕ) * u k) := e.reduce_mem <| by
  convert MvPolynomial.IsWeightedHomogeneous.prod .univ _ _ fun (v : S.Var) _ =>
    (MvPolynomial.isWeightedHomogeneous_X A (fun s : S.Var => (Pi.single s.1 1 : S.ι → ℤ)) v).pow (E v * u v.1) using 0
  refine iff_of_eq (congrArg (MvPolynomial.IsWeightedHomogeneous _ _) (funext fun k => ?_))
  rw [Finset.sum_apply, Fintype.sum_sigma, Fintype.sum_eq_single k (by simp +contextual)]; simp [Finset.sum_mul]

theorem monomial_eq_mono (u j) : e.monomial u j = mono X u fun v => if j v.1 = v.2 then 1 else 0 := by simp [Embedded.monomial, mono, Fintype.prod_sigma, -map_prod]

variable (L : Layout S G)

theorem has_mono (E) : (e.bounds L.u).Has fun i => mono X (L.u i) E := ⟨_, ⟨_, Finset.univ.sup fun k => ∑ j, E ⟨k, j⟩,
  fun _ k => by gcongr; exact Finset.le_sup (f := fun k => ∑ j, E ⟨k, j⟩) (Finset.mem_univ k), fun _ => le_rfl⟩, fun i => mono_mem X (L.u i) E⟩

def times (Q : G.Value Λ) (E : S.Var → ℕ) : Module.End Λ (L.sec X Q) := (L.sec X Q).smul fun i => mono X (L.u i) E

theorem eval_times (E l s) : Q.eval l (times X L Q E s) = Q.eval (fun i u => l i u ∘ₗ Algebra.lsmul A A X.A (mono X (L.u i) E)) s := Q.eval_smul (has_mono ..) ..

theorem times_mem {I I' : G.I → Ideal (S.Poly Qbar)} {E} {s : L.sec X Q} (m : s ∈ Q.mark _ _ N fun i => (I i).map e.bar)
    (h : ∀ i, ∀ F ∈ I i, F * ∏ v, .X v ^ (E v * L.u i v.1) ∈ I' i) : times X L Q E s ∈ Q.mark _ _ N fun i => (I' i).map e.bar := mem_mark.2 fun n ω l z => by
  rw [Finset.sum_congr rfl fun k _ => congrArg (Q.scalar (ω k)) (eval_times X L E (l k) s)]
  refine mem_mark.1 m n ω _ fun i u x k => Eq.trans ?_ (z i u (x * 1 ⊗ₜ mono X (L.u i) E) ?_)
  · clear k; congr! 2; induction x <;> simp [add_mul, mul_comm, *]
  · obtain ⟨F, hF, rfl⟩ := (Ideal.mem_map_iff_of_surjective _ (bar_surjective X)).1 k
    rw [mono, ← bar_map]; simpa using Ideal.mem_map_of_mem e.bar (h i F hF)

theorem times_mark {E m} {s : L.sec X Q} (h : s ∈ L.mark X Q N m) : times X L Q E s ∈ L.mark X Q N (m.shift E) := times_mem X L h fun i F k => by
  rw [show (m.shift E).turn L.conj = (m.turn L.conj).shift E from funext fun _ => by simp [Mark.turn, Mark.shift], ← Mark.reduce_mem]
  simpa [Blocks.monomial] using (Mark.mul_mem_shift (E := E)).2 (Mark.reduce_mem.2 k)

theorem times_divisor (E k s) : times X L Q E s ∈ L.mark X Q N (.divisor E k) := by
  refine times_mem X L (I := ⊤) (mem_mark.2 fun n ω l z => ?_) fun i F _ => Ideal.mul_mem_left _ _ ?_
  · convert N.zero_mem
    induction s using Tens.induction with
    | pure v q =>
      simpa [scalar, Algebra.smul_def] using congr(Q.op ($(eq_zero_of_pairs (sum_mem_pairs L.frame ω fun k => pair (l k) v.1) (.of_forall fun i => Matrix.ext fun p u => by
        simpa [pair, Algebra.smul_def] using z i u (1 ⊗ₜ v.1 i p) (by simp [Ideal.map_top])))).unop q)
    | zero => simp
    | add _ _ a b => simp [Finset.sum_add_distrib, a, b]
  rw [Fintype.prod_sigma]
  refine Ideal.prod_mem _ (Finset.mem_univ k) (Ideal.mem_iSup_of_mem k ?_)
  simpa [Mark.turn, Mark.divisor, pow_mul, Finset.prod_pow] using Ideal.mem_map_of_mem (MvPolynomial.rename (R := Qbar) (τ := S.Var) (⟨k, ·⟩))
    ((Factor.Mark.mul_mem_cons (m := []) (E := (E ⟨k, ·⟩)) (u := L.u i k) (f := 1)).2 (by simp [Factor.Mark.mem_ideal, Factor.Mark.product]))

theorem shifting (c : Cancels X) : Shifting (L.sec X Q).toValue (topAt X L Q N) (L.mark X Q ⊥) (times X L Q) where
  zero := Layout.mark_bot
  add E E' s := Eq.trans (by simp [times, mono, add_mul, pow_add, Finset.prod_mul_distrib, Pi.mul_def]) congr($((has_mono X L E).smul (L.sec X Q) (has_mono X L E')) s)
  linear _ := (has_mono ..).linear _
  eq_zero {E d s} m z := Tens.ext fun l => by
    choose ρ h using fun i => exists_divide X (by rw [mono, map_prod]; exact prod_mem fun v _ => by rw [map_pow]; exact pow_mem (c v) _) (mono_mem X (L.u i) E)
      (e.degree fun k => d k * L.u i k)
    have := (eval_times X L E (fun i u => l i u ∘ₗ ρ i) s).symm
    rw [z, map_zero] at this
    rw [map_zero, ← this, ← sub_eq_zero]
    exact (map_sub (evalHom s) ..).symm.trans (mem_part.1 m.2 _ fun i u p m => by simp [h i p m])
  mem_top {E d s} m := ⟨mem_sub.2 fun l => eval_times X L E l s ▸ mem_sub.1 m.1 _, mem_part.2 fun l z => (eval_times ..).trans (mem_part.1 m.2 _ fun i u p m =>
    z i u _ (X.mul_mem (mono_mem ..) m (by rw [← map_add]; congr; ext; simp; ring)))⟩
  mem_mark := times_mark X L
  divisor := times_divisor X L

theorem Shifting.prod {M : G.Value Λ} {top mark μ} (h : Shifting (S := T) M top mark μ) (c : Cancels X) (whole : ∀ m, M.Whole (mark m)) :
    Shifting (S := T.prod S) (L.sec X M).toValue (fun d => topAt X L M (top (d <| .inl ·)) (d <| .inr ·)) (fun m => L.mark X M (mark (m <| .inl ·)) (m <| .inr ·))
      fun E => M.map _ _ _ M (μ (E ∘ T.inl S)) * times X L M (E ∘ T.inr S) := by
  have ev (E l s) : M.eval l ((M.map _ _ _ M (μ (E ∘ T.inl S)) * times X L M (E ∘ T.inr S) : Module.End Λ (L.sec X M)) s) =
    μ (E ∘ T.inl S) (M.eval l (times X L M (E ∘ T.inr S) s)) := (h.linear _).hom.eval ..
  have one (N) := shifting (Q := M) (N := N) X L c
  constructor
  · exact (congrArg (L.mark X M · .zero) h.zero).trans Layout.mark_bot
  · refine fun E E' s => Tens.ext fun l => ?_
    rw [ev, ev, eval_times X L (E ∘ T.inr S), ev, ← eval_times, Pi.add_comp, Pi.add_comp, (one ⊥).add, h.add]
  · intro E x s
    rw [Module.End.mul_apply, Module.End.mul_apply, (one ⊥).linear _ x s]; exact (h.linear _).tens x _
  · refine fun {E d s} m z => (one _).eq_zero (E := E ∘ T.inr S) m <| Tens.ext fun l => ?_
    rw [map_zero]
    exact h.eq_zero (mem_sub.1 ((one _).mem_top m).1 l) ((ev E l s).symm.trans (by rw [z, map_zero]))
  · intro E d s m
    replace m := (one _).mem_top (E := E ∘ T.inr S) m
    exact ⟨mem_sub.2 fun l => by rw [ev]; exact h.mem_top (E := E ∘ T.inl S) (mem_sub.1 m.1 l), mem_part.2 fun l z => by rw [ev, mem_part.1 m.2 l z, map_zero]⟩
  · intro E m s k
    have := Layout.mark_map (h.linear (E ∘ T.inl S)).hom (fun _ => h.mem_mark) (times_mark (E := E ∘ T.inr S) X L k)
    rw [Module.End.mul_apply]; exact this
  rintro E (k | k) s
  · have a : (Mark.divisor E (.inl k) <| .inl ·) = Mark.divisor (E ∘ T.inl S) k := Function.update_comp_eq_of_injective' _ Sum.inl_injective ..
    have b : (Mark.divisor E (.inl k) <| .inr ·) = (.zero : S.Mark) := funext fun _ => Function.update_of_ne Sum.inr_ne_inl ..
    rw [a, b, Layout.mark_zero (whole _)]
    exact mem_sub.2 fun l => by rw [ev]; exact h.divisor ..
  · rw [show (Mark.divisor E (.inr k) <| .inr ·) = Mark.divisor (E ∘ T.inr S) k from Function.update_comp_eq_of_injective' _ Sum.inr_injective .., Module.End.mul_apply]
    exact Layout.mark_map (N := ⊥) (h.linear _).hom (by simp) (times_divisor X L _ k s)

end
end GaussianVarieties.Transfer
