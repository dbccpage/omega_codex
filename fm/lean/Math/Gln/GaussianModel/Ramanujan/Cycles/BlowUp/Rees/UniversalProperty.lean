import Gln.GaussianModel.Ramanujan.Cycles.BlowUp.Defs
import Gln.GaussianModel.Ramanujan.Cycles.BlowUp.Rees.Defs
import Gln.GaussianModel.Ramanujan.Variety.Points.ProjectivityCriteria
import Gln.GaussianModel.Ramanujan.Variety.Dimension.FibreDimension
import Gln.GaussianModel.Ramanujan.Variety.Dimension.IntegralVarieties

noncomputable section
namespace RamanujanBound.Blowing.Rees
open Function Variety Filter
variable {k ι : Type} [Field k] [DecidableEq ι] {X Y : Variety k} {z : ι → X.Point} (R : Rees z) {d : R.W.G} {r : R.W.A} {h : X.G} {i : ι}

theorem mem (j : R.κ) : (R.a j).val ∈ (z (R.b j)).ideal := (R.span _).le (Ideal.subset_span ⟨j, rfl, rfl⟩)

theorem le {J : Ideal X.A} (h : ∀ j, R.b j = i → (R.a j).val ∈ J) : (z i).ideal ≤ J := R.span i ▸ Ideal.span_le.2 (Set.image_subset_iff.2 h)

theorem dvd {a : X.A} (h : a ∈ (z i).ideal) : (R.f i).val ∣ R.map.ring a :=
  Ideal.mem_span_singleton.1 (R.le (J := .comap R.map.ring (.span {(R.f i).val})) (fun j e => Ideal.mem_span_singleton.2 ⟨_, e ▸ R.eq j⟩) h)

theorem injective : Injective R.map.ring :=
  have ⟨_, h, _⟩ := R.hom (.id _) 1 _ (fun _ => isRegular_one) fun _ => (one_mul _).symm
  LeftInverse.injective h

theorem ne_zero (i : ι) : (R.f i).val ≠ 0 := fun e => by
  have := R.map.ring.domain_nontrivial
  obtain ⟨_, -, h, -⟩ := R.hom (.id _) 1 _ (fun _ => isRegular_one) fun _ => (one_mul _).symm
  simpa [e] using h i

theorem ring_induction {P : R.W.A → Prop} (base : ∀ a, P (R.map.ring a)) (add : ∀ r s, P r → P s → P (r + s))
    (mul : ∀ v r, P r → P ((Sum.elim R.f R.t v).val * r)) (r : R.W.A) : P r := by
  obtain ⟨p, rfl⟩ := R.gen r
  induction p using MvPolynomial.induction_on with
  | C a => simpa using base a
  | add _ _ h h' => simpa using add _ _ h h'
  | mul_X p v h => simpa [mul_comm] using mul v _ h

@[elab_as_elim] theorem induction {P : R.W.G → R.W.A → Prop} (hr : r ∈ R.W.deg d) (base : ∀ g, ∀ a ∈ X.deg g, P (R.map.deg g) (R.map.ring a))
    (zero : ∀ d, P d 0) (add : ∀ d r s, P d r → P d s → P d (r + s)) (f : ∀ i d r, P d r → P ((R.f i).deg + d) ((R.f i).val * r))
    (t : ∀ j d r, P d r → P ((R.t j).deg + d) ((R.t j).val * r)) : P d r := by
  rw [← R.W.O.proj_of_mem hr]
  refine R.ring_induction (P := fun r => ∀ d, P d (R.W.O.proj d r)) (fun a d => ?_) (fun _ _ a b d => by simpa using add d _ _ (a d) (b d)) (fun v r h d => ?_) r d
  · induction a using X.O.induction with
    | mem g a h => rw [R.W.O.proj_eq_ite (R.map.map_mem h)]; split_ifs with e; exacts [e ▸ base g a h, zero d]
    | add _ _ a b => simpa using add d _ _ a b
  · rw [← smul_eq_mul, R.W.O.proj_smul (Form.mem _)]
    obtain i | j := v
    · simpa using f i _ _ (h (d - (R.f i).deg))
    · simpa using t j _ _ (h (d - (R.t j).deg))

theorem exists_monomial (hr : r ∈ R.W.deg d) (p q : Multiset ι) (e : ∀ i, (R.e d).2 i + q.count i = p.count i) :
    ∃ a ∈ X.deg (R.e d).1, r * (p.map fun i => (R.f i).val).prod = R.map.ring a * (q.map fun i => (R.f i).val).prod := by
  revert p q
  refine R.induction hr (fun g a h p q e => ?_) (fun _ _ _ _ => ⟨0, by simp⟩) (fun d r s hr hs p q e => ?_) (fun i d r h p q e => ?_) fun j d r h p q e => ?_
  · exact ⟨a, by simpa, by rw [Multiset.ext' (s := q) (t := p) (by simpa using e)]⟩
  · obtain ⟨a, ha, x⟩ := hr p q e
    obtain ⟨b, hb, y⟩ := hs p q e
    exact ⟨a + b, add_mem ha hb, by simp [add_mul, x, y]⟩
  · obtain ⟨a, ha, x⟩ := h (i ::ₘ p) q fun l => by have := e l; simp [Multiset.count_cons, Pi.single_apply] at this ⊢; omega
    exact ⟨a, by simpa, by simp [← x]; ring⟩
  · obtain ⟨a, ha, x⟩ := h p (R.b j ::ₘ q) fun l => by have := e l; simp [Multiset.count_cons, Pi.single_apply] at this ⊢; omega
    exact ⟨_, X.mul_mem (R.a j).mem ha (by simp), by rw [mul_assoc, x, map_mul, R.eq, Multiset.map_cons, Multiset.prod_cons]; ring⟩

theorem exists_base (hr : r ∈ R.W.deg d) (e : ∀ i, (R.e d).2 i = 0) : ∃ a ∈ X.deg (R.e d).1, r = R.map.ring a := by
  simpa using R.exists_monomial hr 0 0 (by simpa)

theorem mem_span (hr : r ∈ R.W.deg d) : 0 < (R.e d).2 i → r ∈ Ideal.span (.range fun j : {j // R.b j = i} => (R.t j).val) := by
  refine R.induction hr (by simp) (by simp) (fun _ _ _ a b h => add_mem (a h) (b h)) (fun l d r h pos => ?_) fun j d r h pos => ?_
  · exact Ideal.mul_mem_left _ _ (h (by simp [Pi.single_apply] at pos; omega))
  · by_cases e : R.b j = i
    · exact Ideal.mul_mem_right _ _ (Ideal.subset_span ⟨⟨j, e⟩, rfl⟩)
    · exact Ideal.mul_mem_left _ _ (h (by simpa [Ne.symm e] using pos))

theorem exists_coefficient {P : Ideal R.W.A} (p : Multiset ι) (hr : r ∈ R.W.deg d) (n : r ∉ P) (e : ∀ i, (R.e d).2 i = p.count i) :
    ∃ v : R.κ → ℕ, ∑ j, v j = p.card ∧ ∃ a ∈ X.deg (∑ j, v j • -(R.a j).deg + (R.e d).1), R.map.ring a ∉ P := by
  induction p using Multiset.induction generalizing d r with
  | empty => obtain ⟨a, h, rfl⟩ := R.exists_base hr e; exact ⟨0, by simp, a, by simpa, n⟩
  | cons i p ih =>
    have := mt (R.W.O.mem_span_deg (fun j : {j // R.b j = i} => (R.t j).mem) hr (R.mem_span hr (by simp [e])) (V := P.restrictScalars k)) n
    push Not at this
    obtain ⟨⟨j, rfl⟩, s, hs, n⟩ := this
    obtain ⟨v, sum, a, ha, n⟩ := ih hs (fun m => n (P.mul_mem_right _ m)) (by simp [e, Multiset.count_cons, Pi.single_apply])
    classical
    refine ⟨v + Pi.single j 1, by simp [Finset.sum_add_distrib, sum], a, ?_, n⟩
    convert ha using 2
    simp [add_smul, Finset.sum_add_distrib, Pi.single_apply]; abel

variable [Fintype ι]

theorem irr_le {P : Ideal R.W.A} [h : P.IsPrime] : R.W.irr ≤ P ↔ X.irr ≤ P.comap R.map.ring ∨ ∃ i, ∀ j, R.b j = i → (R.t j).val ∈ P := by
  rw [R.irr, h.mul_le, ← Finset.inf_univ_eq_iInf, h.inf_le', Ideal.map_le_iff_le_comap]
  simp [Ideal.span_le, Set.range_subset_iff]

theorem exists_notMem (w : R.W.Point) : ∀ i, ∃ j, R.b j = i ∧ (R.t j).val ∉ w.ideal := by
  simpa using (not_or.1 (R.irr_le.not.1 w.relevant)).2

theorem exceptional (i : ι) : R.map.Exceptional (z i) (R.f i) := ⟨.of_ne_zero (R.ne_zero i), fun _ => R.dvd, fun w => by
  obtain ⟨j, rfl, n⟩ := R.exists_notMem w i
  exact ⟨_, R.mem j, _, n, R.eq j⟩⟩

theorem ample (hh : X.Ample h) : ∀ᶠ n : ℕ in atTop, R.W.Ample (R.map.deg (n • h) - ∑ i, (R.f i).deg) := by
  filter_upwards [eventually_all.2 fun j : ι → R.κ => hh.eventually (-∑ i, (R.a (j i)).deg)] with n ample w l
  choose j b hj using R.exists_notMem w
  filter_upwards [ample j (R.map.pt w) ((R.e l).1 - ∑ i, (R.e l).2 i • (R.a (j i)).deg),
    eventually_all.2 fun i => eventually_ge_atTop ((R.e l).2 i).natAbs] with m c le
  choose v hv using fun i => Int.eq_ofNat_of_zero_le (a := (R.e l).2 i + m) (by have := le i; omega)
  convert add_mem (sum_mem (t := .univ) fun i _ => w.cone.nsmul_mem ⟨_, Form.mem _, hj i⟩ (v i)) (R.map.mem_cone c) using 1
  simp only [← natCast_zsmul _ (v _), ← hv]
  refine R.e.injective (Prod.ext ?_ (funext fun i => ?_))
  · simp [Prod.fst_sum, add_smul, Finset.sum_add_distrib, Finset.smul_sum]; abel
  · simp [Prod.snd_sum, b, Pi.single_apply]

theorem lift (g : Map Y X) [lin : g.Linear] (s : ι → Y.Form) (H : ∀ i, g.Exceptional (z i) (s i)) :
    ∃ g' : Map Y R.W, g'.Linear ∧ R.map.comp g' = g ∧ ∀ i, g'.form (R.f i) = s i := by
  have (j : R.κ) : ∃ v ∈ Y.deg (g.deg (R.a j).deg - (s (R.b j)).deg), g.ring (R.a j).val = (s (R.b j)).val * v := by
    obtain ⟨v, e⟩ := (H _).dvd _ (R.mem j)
    exact ⟨_, Y.O.proj_mem _ v, (Y.O.proj_of_mem (g.map_mem (R.a j).mem)).symm.trans (e ▸ Y.O.proj_smul (Form.mem _) _ v)⟩
  choose v mem eq using this
  obtain ⟨φ, hπ, hf, ht⟩ := R.hom g.ring _ v (fun i => (H i).regular) eq
  obtain ⟨D, dπ, df, dt⟩ : ∃ D : R.W.G →+ Y.G, (∀ l, D (R.map.deg l) = g.deg l) ∧ (∀ i, D (R.f i).deg = (s i).deg) ∧
      ∀ j, D (R.t j).deg = g.deg (R.a j).deg - (s (R.b j)).deg :=
    ⟨(g.deg.coprod (Fintype.linearCombination ℤ fun i => -(s i).deg).toAddMonoidHom).comp R.e, by simp [sub_eq_add_neg]⟩
  refine ⟨⟨φ, D, fun {d r} hr => ?_, ?_⟩, ⟨fun c => ?_⟩, Map.ext (RingHom.ext hπ) (AddMonoidHom.ext dπ), fun i => Form.ext (df i) (hf i)⟩
  · exact R.induction hr (fun _ _ h => by simpa [hπ, dπ] using g.map_mem h) (by simp) (fun _ _ _ a b => by simpa using add_mem a b)
      (fun i _ _ h => by simpa [hf, df] using Y.mul_mem (s i).mem h rfl) fun j _ _ h => by simpa [ht, dt] using Y.mul_mem (mem j) h rfl
  · rw [Ideal.radical_eq_sInf]
    refine le_sInf fun P ⟨l, prime⟩ => ?_
    obtain l | ⟨i, l⟩ := R.irr_le.1 (Ideal.map_le_iff_le_comap.1 l)
    · exact g.irr_le.trans (prime.radical_le_iff.2 (Ideal.map_le_iff_le_comap.2 fun a m => by simpa [hπ] using l m))
    by_contra n
    obtain ⟨a, m, c, nc, e⟩ := (H i).free (.of P n)
    have le : (z i).ideal ≤ (Ideal.span {(s i).val} * Y.core P).comap g.ring := R.le fun j e => by
      rw [Ideal.mem_comap, eq, e]
      exact Ideal.mul_mem_mul (Ideal.mem_span_singleton_self _) ((mem_core (mem j)).2 (ht j ▸ l j e))
    obtain ⟨c', m, e'⟩ := Ideal.mem_span_singleton_mul.1 (Ideal.mem_comap.1 (le m))
    exact nc ((H i).regular.left (e'.trans e) ▸ m)
  · exact (congrArg φ (R.linear.commutes c)).symm.trans ((hπ _).trans (lin.commutes c))

variable [X.Projective]

theorem polarises (hh : X.Polarises h) : ∀ᶠ n : ℕ in atTop, R.W.Polarises (R.map.deg (n • h) - ∑ i, (R.f i).deg) := by
  obtain ⟨c, hc⟩ := hh.cone_irrelevant fun j => -(R.a j).deg
  filter_upwards [R.ample hh.ample, eventually_gt_atTop (c * Fintype.card ι)] with n ample large
  refine ⟨ample, fun {m r} pos hr => ?_⟩
  have wt (i) : (R.e (m • (R.map.deg (n • h) - ∑ i, (R.f i).deg))).2 i = m := by simp [Prod.snd_sum]
  rw [Ideal.radical_eq_sInf, Ideal.mem_sInf]
  rintro P ⟨l, prime⟩
  obtain l | ⟨i, l⟩ := R.irr_le.1 l
  · by_contra nr
    obtain ⟨v, sum, a, ha, na⟩ := R.exists_coefficient (m • Finset.univ.val) hr nr fun i => by rw [wt]; simp
    refine na ((prime.comap _).radical_le_iff.2 l (hc v (m * n) ?_ a (by simpa [Prod.fst_sum, mul_smul] using ha)))
    simpa [sum, mul_left_comm c, pos]
  · exact Ideal.span_le.2 (Set.range_subset_iff.2 fun j => l _ j.2) (R.mem_span (i := i) hr (by rw [wt]; omega))

instance : R.W.Projective := by
  refine ⟨inferInstance, R.map.finiteType_of ?_, ((X.fg_deg 0).map R.map.alg.toLinearMap).of_le fun r hr => ?_, ?_, ?_⟩
  · simpa using (RingHom.FiniteType.of_surjective _ R.gen).comp (RingHom.finiteType_algebraMap (A := X.A).2 inferInstance)
  · simpa [eq_comm] using R.exists_base hr (by simp)
  · exact AddGroup.fg_of_surjective (f := R.e.symm.toAddMonoidHom) R.e.symm.surjective
  · obtain ⟨h, hh⟩ := Projective.exists_polarises (X := X)
    exact (R.polarises hh).exists.elim fun _ h => ⟨_, h⟩

variable (n : ∀ i, (z i).ideal ≠ ⊥)
include n

theorem surjective : Surjective R.map.pt := R.map.surjective_of_le fun x => by
  have l : Ideal.comap R.map.ring ⊥ ≤ x.ideal := (Ideal.comap_bot_of_injective _ R.injective).trans_le bot_le
  refine ⟨⟨⊥, fun h => ?_⟩, core_le.trans l⟩
  obtain h | ⟨i, h⟩ := R.irr_le.1 h
  · exact x.relevant (h.trans l)
  · exact n i (bot_unique (R.le fun j e => R.injective (by simp [R.eq, Ideal.mem_bot.1 (h j e)])))

theorem dim : R.W.dim = X.dim := by
  refine le_antisymm (dim_le_iff.2 fun y => ?_) (R.map.dim_le_of_surjective (R.surjective n))
  let η : R.W.Point := ⟨⊥, fun h => y.relevant (h.trans bot_le)⟩
  refine (Point.dim_anti (x := η) (Point.le_def.2 bot_le)).trans ((R.map.dim_pt_eq_iff.2 fun w l e => l.antisymm' ?_).ge.trans (Point.dim_le _))
  have zero {g a} (h : a ∈ X.deg g) (m : R.map.ring a ∈ w.ideal) : R.map.ring a = 0 := (R.map.mem_pt (y := η) h).1 (e ▸ (R.map.mem_pt h).2 m)
  have free (i) : (R.f i).val ∉ w.ideal := fun m =>
    n i (bot_unique (le_of_forms fun s h => R.injective (by simpa using zero s.mem (w.ideal.mem_of_dvd (R.dvd h) m))))
  refine le_of_forms fun s m => ?_
  obtain ⟨a, h, e⟩ := R.exists_monomial s.mem (∑ i, .replicate ((R.e s.deg).2 i).toNat i) (∑ i, .replicate (-(R.e s.deg).2 i).toNat i) fun i => by
    simp only [Multiset.count_sum', Multiset.count_replicate, Finset.sum_ite_eq', Finset.mem_univ, ite_true]; omega
  rw [zero h ((w.isPrime.mem_or_mem (e ▸ w.ideal.mul_mem_right _ m)).resolve_right
    (w.ideal.primeCompl.multiset_prod_mem _ (Multiset.forall_mem_map_iff.2 fun i _ => free i)))] at e
  simpa [η, R.ne_zero] using e

end RamanujanBound.Blowing.Rees
