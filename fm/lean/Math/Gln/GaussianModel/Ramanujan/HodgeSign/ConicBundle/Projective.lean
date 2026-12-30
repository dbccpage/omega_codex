import Gln.GaussianModel.Ramanujan.HodgeSign.ConicBundle.Defs
import Gln.GaussianModel.Ramanujan.Variety.Points.LargeDegrees

namespace RamanujanBound.Sign.Conic

open MvPolynomial Variety Filter

variable {k : Type} [Field k] {W : Variety k} {M : ℕ} {y : Fin M → W.Form} (Q : Conic y)

theorem val_rel (j : Fin M) : (Q.u j.castSucc).val * (Q.v j.succ).val = Q.π.ring (y j).val := congrArg Form.val (Q.rel j)

theorem deg_rel (j : Fin M) : (Q.u j.castSucc).deg + (Q.v j.succ).deg = Q.π.deg (y j).deg := congrArg Form.deg (Q.rel j)

@[simp] theorem e_succ (j : Fin M) : Q.e (Q.v j.succ).deg = ((y j).deg, -Pi.single j.castSucc 1) := by
  rw [eq_sub_of_add_eq' (Q.deg_rel j)]; simp

theorem deg_zero : (Q.v 0).deg = ∑ i, (Q.u i).deg := Q.e.injective (by ext <;> simp [Prod.fst_sum, Prod.snd_sum])

theorem notMem (x : Q.V.Point) {i l : Fin (M + 1)} (h : l ≤ i) (m : (Q.u i).val ∈ x.ideal) : (Q.v l).val ∉ x.ideal := fun m' =>
  x.relevant ((Q.irr_le _).2 (.inr ⟨i, l, h, m, m'⟩))

theorem comap_map (I : Ideal (MvPolynomial (Var M) W.A)) : (I.map Q.ev).comap Q.ev = rels (fun j => (y j).val) ⊔ I := by
  rw [Ideal.comap_map_of_surjective' _ Q.surjective, Q.ker, sup_comm]

theorem isPrime_of_comap {I : Ideal Q.V.A} (h : (I.comap Q.ev).IsPrime) : I.IsPrime := by
  rw [← Ideal.map_comap_of_surjective _ Q.surjective I]
  exact Ideal.map_isPrime_of_surjective Q.surjective (Ideal.ker_le_comap _)

theorem comap_map_ring (P : Ideal W.A) : (P.map Q.π.ring).comap Q.ev = rels (fun j => (y j).val) ⊔ P.map C := by
  rw [← Q.comap_map, Ideal.map_map]; congr 2; ext; simp

section

variable (P : Ideal W.A) [hP : P.IsPrime] (h : ∀ j, (y j).val ∉ P)
include h

theorem isPrime_map : (P.map Q.π.ring).IsPrime := Q.isPrime_of_comap (Q.comap_map_ring P ▸ (isPrime _ P h).1)

theorem mem_map_iff {a : W.A} : Q.π.ring a ∈ P.map Q.π.ring ↔ a ∈ P :=
  ⟨fun m => (isPrime _ P h).2 0 a (by simpa [← Q.comap_map_ring]), Ideal.mem_map_of_mem _⟩

theorem var_notMem (s : Var M) : (s.elim Q.u Q.v).val ∉ P.map Q.π.ring := fun m =>
  P.one_notMem ((isPrime _ P h).2 (.single s 1) 1 (by rw [← Q.comap_map_ring, ← X]; simpa))

end

section

variable [IsDomain W.A] (h : ∀ j, (y j).val ≠ 0)
include h

theorem isDomain : IsDomain Q.V.A := 
  have : (⊥ : Ideal Q.V.A).IsPrime := by simpa using Q.isPrime_map ⊥ h
  .of_bot_isPrime _

theorem u_ne (i) : (Q.u i).val ≠ 0 := by simpa using Q.var_notMem ⊥ h (.inl i)

theorem v_ne (i) : (Q.v i).val ≠ 0 := by simpa using Q.var_notMem ⊥ h (.inr i)

theorem prime_last : (Ideal.span {(Q.u (.last M)).val}).IsPrime ∧ ∀ j : Fin M, (Q.u j.castSucc).val ∉ Ideal.span {(Q.u (.last M)).val} := by
  obtain ⟨r, hr, e⟩ := exists_retraction fun j => (y j).val
  rw [← Q.comap_map, Ideal.map_span, Set.image_singleton, ev_X, Sum.elim_inl, ← Q.ker] at e
  have := Q.isDomain h
  have := RingHom.ker_isPrime Q.ev
  refine ⟨Q.isPrime_of_comap (e ▸ inferInstance), fun j m => Q.u_ne h j.castSucc ?_⟩
  simpa [hr] using e.le (x := X (.inl j.castSucc)) (by simpa)

end

theorem ring_induction {P : Q.V.A → Prop} (ring : ∀ a, P (Q.π.ring a)) (add : ∀ p q, P p → P q → P (p + q))
    (mul : ∀ p (s : Var M), P p → P (p * (s.elim Q.u Q.v).val)) (p) : P p := by
  obtain ⟨p, rfl⟩ := Q.surjective p
  induction p using MvPolynomial.induction_on <;> simp only [ev_C, map_add, map_mul, ev_X, *]

noncomputable def mon (d : Var M →₀ ℕ) : Q.V.Form := ∏ s, s.elim Q.u Q.v ^ d s

theorem ev_monomial (d : Var M →₀ ℕ) (a : W.A) : Q.ev (monomial d a) = Q.π.ring a * (Q.mon d).val := by
  simp [monomial_eq, mon]

theorem form_induction {l : Q.V.G} {S : AddSubmonoid Q.V.A}
    (h : ∀ d (a : W.Form), Reduced d → Q.π.deg a.deg + (Q.mon d).deg = l → Q.π.ring a.val * (Q.mon d).val ∈ S) {p} (hp : p ∈ Q.V.deg l) : p ∈ S := by
  rw [← Q.V.O.proj_of_mem hp]; clear hp
  obtain ⟨p, rfl⟩ := Q.surjective p
  induction p using induction_on' with
  | add p q => simp only [map_add]; exact add_mem ‹_› ‹_›
  | monomial d a =>
  induction d using reduced_induction generalizing a with
  | step d j ih => rw [(RingHom.sub_mem_ker_iff Q.ev).1 (Q.ker ▸ monomial_pair _ d j a)]; exact ih _
  | reduced d r =>
  induction a using W.O.induction with
  | add a b => simp only [map_add]; exact add_mem ‹_› ‹_›
  | mem g a m =>
    rw [ev_monomial, Q.V.O.proj_eq_ite (Q.V.mul_mem (Q.π.map_mem m) (Q.mon d).mem rfl)]
    split_ifs with e
    exacts [h d ⟨g, a, m⟩ r e, zero_mem _]

theorem e_mon (d : Var M →₀ ℕ) : (Q.e (Q.mon d).deg).1 = ∑ j : Fin M, d (.inr j.succ) • (y j).deg ∧
    (Q.e (Q.mon d).deg).2 (.last M) = d (.inl (.last M)) + d (.inr 0) ∧
    ∀ j : Fin M, (Q.e (Q.mon d).deg).2 j.castSucc = d (.inl j.castSucc) + d (.inr 0) - d (.inr j.succ) := by
  rw [mon, Form.deg_prod, Fintype.sum_sum_type, Fin.sum_univ_succ fun i => (Sum.elim Q.u Q.v (.inr i) ^ d (.inr i)).deg]
  simp [Prod.fst_sum, Prod.snd_sum, Pi.single_apply, (Fin.castSucc_ne_last _).symm, sub_eq_add_neg, add_assoc]

theorem exists_pencil (i : Fin (M + 1)) : ∃ s t : Q.V.Form, Q.e s.deg = (0, fun l => if i ≤ l then 1 else 0) ∧
    Q.e t.deg = (∑ j with j.castSucc < i, (y j).deg, fun l => if i ≤ l then 1 else 0) ∧ ∀ x : Q.V.Point, s.val ∉ x.ideal ∨ t.val ∉ x.ideal := by
  refine ⟨∏ l with i ≤ l, Q.u l, Q.v 0 * ∏ j : Fin M with j.castSucc < i, Q.v j.succ, ?_, ?_, fun x => ?_⟩
  · ext <;> simp [Prod.fst_sum, Prod.snd_sum]
  · refine Prod.ext (by simp [Prod.fst_sum]) (funext fun l => ?_)
    cases l using Fin.lastCases <;> simp [Prod.snd_sum, Pi.single_apply, (Fin.castSucc_ne_last _).symm, Fin.le_last]
    grind
  · simp only [Form.val_mul, Form.val_prod, x.isPrime.mul_mem_iff_mem_or_mem, Ideal.IsPrime.prod_mem_iff, ← not_and_or, Finset.mem_filter_univ]
    rintro ⟨⟨l, a, m⟩, b | ⟨j, b, c⟩⟩
    exacts [Q.notMem x (Fin.zero_le _) m b, Q.notMem x ((Fin.castSucc_lt_iff_succ_le.1 b).trans a) m c]

variable [W.Projective]

theorem exists_ample : ∃ g : Q.V.G, (∀ l, (Q.e g).2 l = l + 1) ∧ ∀ h, W.Ample h → W.Generated h → Q.V.Ample (g + Q.π.deg h) := by
  have (i : Fin (M + 1)) : ∃ g, Q.V.Generated g ∧ (Q.e g).2 = fun l => if i ≤ l then 1 else 0 := by
    obtain ⟨s, t, hs, ht, n⟩ := Q.exists_pencil i
    obtain ⟨a, b, -, ha, -, hb, e⟩ := W.exists_ample.choose_spec.exists_sub (∑ j with j.castSucc < i, (y j).deg)
    refine ⟨s.deg + Q.π.deg a, fun x => (n x).elim (fun n => add_mem ⟨_, s.mem, n⟩ (ha.comap Q.π x)) fun n => ?_, by simp [hs]⟩
    convert x.cone.add_mem ⟨_, t.mem, n⟩ (hb.comap Q.π x) using 1
    exact Q.e.injective (by simp [hs, ht, e])
  choose g gen hg using this
  refine ⟨∑ i, g i, fun l => by simp [Prod.snd_sum, hg, Finset.filter_ge_eq_Iic], fun h hh free =>
    ((Generated.sum fun i _ => gen i).add (free.comap Q.π)).ample fun x => ?_⟩
  let S : AddSubmonoid Q.V.G := ⟨⟨{a | ∃ n : ℕ, a + n • (∑ i, g i + Q.π.deg h) ∈ x.cone},
    fun ⟨m, a⟩ ⟨n, b⟩ => ⟨m + n, by convert add_mem a b using 1; module⟩⟩, 0, by simp⟩
  have hS {a} (m : a ∈ x.cone) : a ∈ S := ⟨0, by simpa⟩
  have hπ a : Q.π.deg a ∈ S := (hh (Q.π.pt x) a).exists.imp fun n m => by
    convert add_mem (Q.π.mem_cone m) (nsmul_mem (sum_mem (t := .univ) fun i _ => gen i x) n) using 1
    simp only [map_add, map_nsmul]; module
  have neg i : -g i ∈ S := by
    have : -g i - Q.π.deg h ∈ S := ⟨1, by convert sum_mem (t := Finset.univ.erase i) fun i _ => gen i x using 1; simp; abel⟩
    simpa using add_mem this (hπ h)
  have smul (n : ℤ) i : n • g i ∈ S := by
    obtain ⟨n, rfl | rfl⟩ := n.eq_nat_or_neg
    · simpa using nsmul_mem (hS (gen i x)) n
    · simpa using nsmul_mem (neg i) n
  suffices ∀ n a, (∀ l : Fin (M + 1), l + n ≤ M → (Q.e a).2 l = 0) → a ∈ S from fun a => this (M + 1) a (by omega)
  intro n
  induction n with
  | zero => exact fun a z => by convert hπ (Q.e a).1; exact Q.e.injective (by ext l <;> simp; exact z l l.is_le)
  | succ n ih =>
    intro a z
    let i : Fin (M + 1) := ⟨M - n, by omega⟩
    rw [← sub_add_cancel a ((Q.e a).2 i • g i)]
    refine add_mem (ih _ fun l le => ?_) (smul _ _)
    obtain rfl | lt := eq_or_lt_of_le (show l ≤ i from by simp only [Fin.le_def, i]; omega)
    · simp [hg]
    · simp [hg, lt.not_ge, z l (by simp only [Fin.lt_def, i] at lt; omega)]

theorem exists_polarises : ∃ h, Q.V.Polarises h := by
  obtain ⟨h, hh⟩ := Projective.exists_polarises (X := W)
  obtain ⟨g, hg, ample⟩ := Q.exists_ample
  obtain ⟨c, hc⟩ := hh.cone_irrelevant fun j => -(y j).deg
  obtain ⟨N, hN, free, big⟩ := ((hh.ample.eventually (-(Q.e g).1)).and ((hh.ample.eventually_generated (-(Q.e g).1)).and
    (eventually_gt_atTop (c * (M * (M + 1)))))).exists
  refine ⟨_, ample _ hN free, fun {n p} pos hp => ?_⟩
  rw [Ideal.radical_eq_sInf, Ideal.mem_sInf]
  rintro P ⟨le, hP⟩
  refine Q.form_induction (S := P.toAddSubmonoid) (fun d a r e => ?_) hp
  obtain ⟨m1, m2, m3⟩ := Q.e_mon d
  have e1 : a.deg + ∑ j : Fin M, d (.inr j.succ) • (y j).deg = n • N • h := by simpa [m1] using congrArg (fun g => (Q.e g).1) e
  have e2 : (d (.inl (.last M)) + d (.inr 0) : ℤ) = n * (M + 1) := by simpa [m2, hg] using congrArg (fun g => (Q.e g).2 (.last M)) e
  have e3 (j : Fin M) : (d (.inl j.castSucc) + d (.inr 0) - d (.inr j.succ) : ℤ) = n * (j + 1) := by
    simpa [m3, hg] using congrArg (fun g => (Q.e g).2 j.castSucc) e
  obtain le | ⟨i, l, le, hu, hv⟩ := (Q.irr_le P).1 le
  · refine P.mul_mem_right _ ((hP.comap Q.π.ring).radical_le_iff.2 (Ideal.map_le_iff_le_comap.1 le) (hc (fun j => d (.inr j.succ)) (n * N) ?_ _ ?_))
    · have (j : Fin M) : d (.inr j.succ) ≤ n * (M + 1) := by
        have := e3 j
        obtain r | r := r j <;> simp [r] at this ⊢
        zify; nlinarith [Int.natCast_nonneg (d (.inl (.last M))), Int.natCast_nonneg (n * (j + 1))]
      calc _ ≤ c * ∑ _ : Fin M, n * (M + 1) := by gcongr; exact this _
        _ = n * (c * (M * (M + 1))) := by simp; ring
        _ < _ := by gcongr
    · convert a.mem; simp [mul_smul, ← e1]
  · have key (s : Var M) (m : (s.elim Q.u Q.v).val ∈ P) (p : 0 < d s) : Q.π.ring a.val * (Q.mon d).val ∈ P :=
      P.mul_mem_left _ (by rw [mon, Form.val_prod]; exact P.prod_mem (Finset.mem_univ s) (P.pow_mem_of_mem m _ p))
    obtain z | p := (d (.inl i)).eq_zero_or_pos
    swap; · exact key (.inl i) hu p
    refine key (.inr l) hv ?_
    have lower : (n * (i + 1) : ℤ) ≤ d (.inr 0) := by
      cases i using Fin.lastCases with
      | last => simp [← e2, z]
      | cast j => simp [← e3, z]
    rw [Fin.le_def] at le
    zify at pos le ⊢
    cases l using Fin.cases with
    | zero => nlinarith
    | succ j => have := e3 j; simp only [Fin.val_succ, Nat.cast_succ] at le; nlinarith [Int.natCast_nonneg (d (.inl j.castSucc))]

instance : Q.V.Projective where
  noetherian := inferInstance
  finiteType := .of_surjective (⟨Q.ev, fun c => (Q.ev_C _).trans (Q.π.alg.commutes c)⟩ : _ →ₐ[k] _) Q.surjective
  fg_zero := by
    refine ((Projective.fg_zero (X := W)).map Q.π.alg.toLinearMap).of_le fun p =>
      Q.form_induction (S := ((W.deg 0).map Q.π.alg.toLinearMap).toAddSubmonoid) fun d a r e => ?_
    obtain ⟨m1, m2, m3⟩ := Q.e_mon d
    have e2 : (d (.inl (.last M)) + d (.inr 0) : ℤ) = 0 := by simpa [m2] using congrArg (fun g => (Q.e g).2 (.last M)) e
    have e3 (j : Fin M) : (d (.inl j.castSucc) + d (.inr 0) - d (.inr j.succ) : ℤ) = 0 := by
      simpa [m3] using congrArg (fun g => (Q.e g).2 j.castSucc) e
    obtain rfl : d = 0 := by
      ext (i | i) <;> rw [Finsupp.zero_apply]
      · cases i using Fin.lastCases with
        | last => omega
        | cast j => have := r j; have := e3 j; omega
      · cases i using Fin.cases with
        | zero => omega
        | succ j => have := r j; have := e3 j; omega
    have e1 : a.deg = 0 := by simpa [m1] using congrArg (fun g => (Q.e g).1) e
    exact ⟨a.val, e1 ▸ a.mem, by simp [mon]⟩
  fg_group := AddGroup.fg_of_surjective (f := Q.e.symm.toAddMonoidHom) Q.e.symm.surjective
  exists_polarises := Q.exists_polarises

end RamanujanBound.Sign.Conic
