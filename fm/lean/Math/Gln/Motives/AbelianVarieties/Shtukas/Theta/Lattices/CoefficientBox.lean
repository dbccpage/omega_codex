import Gln.Motives.AbelianVarieties.Shtukas.Theta.Lattices.IteratedAverages
import Gln.Motives.AbelianVarieties.Shtukas.Theta.Lattices.Depth
open scoped FiniteCoverTheory.Flags

noncomputable section
namespace ShtukaTheory.Theta.Lattices
open FiniteCoverTheory.Flags hiding dist_sq_eq gap_dil displ_second clip_apply₂ step_eq_top step_eq_bot inf_apply_le_add_apply gap_eq_integral d1_eq_integral len_eq_integral pair_eq_integral pair_indic Steps clamp quadrilateral d1_sq_le dist_sq_le_d1 dist_sq_eq_calls excess_add_add_le pair_supermodular dist_sq_clamp tendsto_truncation excess_map_add_independent_of_capped
open AbelianMotives.Flags Filter Topology Fibre

variable {W : HeightedPlaceSystem} {I : Index} {ℓ : ℕ} [Fact ℓ.Prime] {ι : Type} [Fintype ι] [DecidableEq ι]
  {V V' : I → Type} [∀ i, AddCommGroup (V i)] [∀ i, AddCommGroup (V' i)]
  {n : I → ℕ} {y : ∀ i, W.Flag (V i)} {y' : ∀ i, W.Flag (V' i)} {D : ∀ i, AddSubgroup (V i)} {D' : ∀ i, AddSubgroup (V' i)}

variable (ℓ n y D) in
structure IsCoeff : Prop where
  modulus : I.Modulus n
  coords : ∃ r : ℕ, ∀ i, ∃ (e : V i ≃+ (Fin r → ZMod (ℓ ^ n i))) (t : Fin r → ℕ), (∀ k, t k ≤ n i) ∧
    ∀ x, x ∈ D i ↔ ∀ k, (ℓ : ZMod (ℓ ^ n i)) ^ t k ∣ e x k
  box : (W.generic I).Box y D
  low : W.Low y fun _ => 1
  smul (m : I → ℤ) : I.Negligible (fun i => m i) → (W.generic I).Mor y y fun i => m i • .id _

variable [StateTheory] [HeightAverageLaws]

omit [Fact ℓ.Prime] in
theorem IsCoeff.oplus (h : IsCoeff ℓ n y D) (h' : IsCoeff ℓ n y' D') :
    IsCoeff ℓ n (fun i => W.oplus (y i) (y' i)) fun i => (D i).prod (D' i) := by
  have s := h.box.toState; have s' := h'.box.toState
  have := s.finite; have := s'.finite
  refine ⟨h.modulus, ?_, h.box.oplus h'.box, h.low.oplus h'.low, fun m hm => ?_⟩
  · obtain ⟨r, c⟩ := h.coords
    obtain ⟨r', c'⟩ := h'.coords
    refine ⟨r + r', fun i => ?_⟩
    obtain ⟨e, t, le, k⟩ := c i
    obtain ⟨e', t', le', k'⟩ := c' i
    refine ⟨(e.prodCongr e').trans ⟨Fin.appendEquiv r r', fun a b => funext (Fin.addCases (by simp) (by simp))⟩,
      Fin.append t t', Fin.addCases (by simpa using le) (by simpa using le'), fun x => ?_⟩
    change _ ↔ ∀ k, _ ∣ Fin.append (e x.1) (e' x.2) k
    simp [AddSubgroup.mem_prod, k, k', Fin.forall_fin_add]
  · exact ((((Arr.fst s s').trans ⟨s, s, h.smul m hm⟩).trans (.inl s s')).mor.add
      (((Arr.snd s s').trans ⟨s', s', h'.smul m hm⟩).trans (.inr s s')).mor).ext fun i x => by ext <;> simp

omit [HeightAverageLaws] in
theorem cancel {φ : W.Fibre I} {Z Z' : ∀ i, W.Flag (V' i)} (s : (W.generic I).State y) (t : (W.generic I).State Z)
    (t' : (W.generic I).State Z') (e : φ.Same (fun i => W.oplus (y i) (Z i)) fun i => W.oplus (y i) (Z' i)) : φ.Same Z Z' :=
  have := s.finite; have := t.finite
  (e.of_oplus s.tame s.tame t.tame t'.tame s.mean s.mean).2

omit [StateTheory] in
theorem light_div {Ω : I → Type} [∀ i, Finite (Ω i)] [∀ i, Nonempty (Ω i)] {y : ∀ i, W.Flag (Ω i)} {H H' m : I → ℝ}
    (h : W.Low y H) (le : ∀ i, 0 < H i ∧ H i ≤ H' i) (hm : I.HasSize m 0) : W.Light y fun i => H' i / m i := by
  have p (i) := (le i).1.trans_le (le i).2
  refine (h.mono (hm.pos.mono fun i => div_pos (p i)) (hm.sizeLE.of_le (hm.pos.mono fun i q => ?_))).light
  rw [abs_of_pos (div_pos (le i).1 (div_pos (p i) q)), div_le_iff₀ (div_pos (p i) q), mul_div_cancel₀ _ q.ne']
  exact (le i).2

variable [∀ i, Module ℤ_[ℓ] (V i)] [∀ i, Module ℤ_[ℓ] (V' i)]

def IsCoeff.coeff (h : IsCoeff ℓ n y D) {a : ℝ} (pos : 0 < a) (s : I.HasSize (fun i => (D i).index) a) : Coeff W I ℓ :=
  have := h.box.finite
  ⟨V, n, h.modulus, y, D, h.coords, h.box, h.low, h.smul, a, pos, s⟩

omit [Fact ℓ.Prime] [HeightAverageLaws] [∀ i, Module ℤ_[ℓ] (V i)] in
theorem IsCoeff.cases (h : IsCoeff ℓ n y D) :
    (I.HasSize (fun i => (D i).index) 0 ∧ (W.generic I).Same y fun _ => 0) ∨ ∃ a > 0, I.HasSize (fun i => (D i).index) a := by
  have := h.box.finite
  obtain ⟨a, le, s⟩ := (Index.Moderate.of_le (m := fun i => (D i).index) h.box.sample (.of_forall fun i => by
    simpa using Nat.le_of_dvd Nat.card_pos (D i).index_dvd_card)).exists_hasSize
      (.of_forall fun i => Nat.one_le_cast.2 (Nat.pos_of_ne_zero (D i).index_ne_zero_of_finite))
  obtain rfl | lt := le.eq_or_lt
  · refine .inl ⟨s, (same_iff_pairing h.box.normed .zero).2 ?_⟩
    simp [h.box.pairing_self, Index.lim_eq (I := I) s.tendsto]
  · exact .inr ⟨a, lt, s⟩

omit [DecidableEq ι] in
theorem IsMarking.low {w : I → Weight} {Ψ : I → AlgebraicPrime → TensorFlagOperation W ℓ ι} (k : IsMarking w Ψ) (h : IsCoeff ℓ n y D) {H : I → ℝ}
    (one : ∀ i, 1 ≤ H i) (den : ∀ i v, H i * (w i).d v ≤ 1)
    (low : W.Low (fun i => W.oplus (y i) (W.avg (w i) (H i) fun v => Ψ i v _ (y i))) H)
    (same : ∀ᶠ ω in I.nearly fun i => W.weighted (w i), W.SameAt ω (fun _ => 1)
      (fun i => W.oplus (y i) (W.avg (w i) (H i) fun v => Ψ i v _ (y i))) fun i => W.oplus (y i) (Ψ i (W.pri (ω i)) _ (y i))) :
    W.Low (fun i => W.avg (w i) (H i) fun v => Ψ i v _ (y i)) H := by
  have s := h.box.toState; have := s.finite
  have pos (i) := one_pos.trans_le (one i)
  refine HeightedPlaceSystem.low_of_light fun m hm => ?_
  let r i := max (m i) 1 * I.U i
  have hr : I.HasSize r 0 := (hm.max .one).mul₀ (Index.hasSize_U (I := I))
  have ge (i) : I.U i ≤ r i := le_mul_of_one_le_left (I.U_nonneg i) (le_max_right ..)
  have rp (i) := (I.U_pos i).trans_le (ge i)
  have sp (i) := div_pos (pos i) (rp i)
  have t := (k.avg pos).state s
  have M : W.Marking w fun i v => W.oplus (y i) (Ψ i v _ (y i)) :=
    ⟨.of_forall fun i => (k.marks i _ _).comp _, fun v _ => (s.oplus ((k.functor v).state s)).tame⟩
  have a := (marking_const (s.oplus t).tame).same_avg_local (s := fun i => H i / r i) M (.of_forall fun i => ⟨sp i, fun v => by
    rw [div_mul_eq_mul_div, div_mul_eq_mul_div, div_le_one (rp i)]
    exact (mul_le_of_le_one_left (I.U_nonneg i) (den i v)).trans (ge i)⟩) (same.mono fun _ e => e.same)
  have b := (light_div low (fun i => ⟨pos i, le_rfl⟩) hr).avg_const (w := w) (.of_forall sp)
  have c := (light_div h.low (fun i => ⟨one_pos, one i⟩) hr).avg_const (w := w) (.of_forall sp)
  have e := cancel s t ((k.avg sp).state s) <| ((b.symm.trans a).trans
    (.of_eq (.of_forall fun i => W.avg_oplus (.const _) (k.marks i _ _)))).trans (c.oplus (.refl _))
  refine (((k.marking s).light_avg (.of_forall sp)).congr e.symm).mono one_pos (hm.pos.mono fun i p => ?_)
  rw [one_mul, ← div_div, div_mul_cancel₀ _ (I.U_ne_zero i)]
  exact div_le_div_of_nonneg_left (pos i).le p (le_max_left ..)

variable [Core W] {X : Family ℓ ι} {𝒞 : X.Curves} {x x' : I → X.Pt} {Φ Φ' : I → TensorFlagOperation W ℓ ι} {ω : I → W.Place} {Δ : I → ℝ}

omit [StateTheory] [HeightAverageLaws] [Core W] in
variable (W 𝒞) in
theorem isOp_ten_of_small (sm : X.Small x) : IsOp (W := W) 𝒞 x fun i _ _ _ y => X.bettiFlagAverage W (x i) y := .inl ⟨sm, rfl⟩

omit [StateTheory] [HeightAverageLaws] [Core W] in
theorem IsOp.made (o : IsOp 𝒞 x Φ) (Y : Coeff W I ℓ) : Made W 𝒞 Y x fun i => Φ i _ (Y.y i) := by
  obtain ⟨s, rfl⟩ | ⟨N, rfl⟩ := o
  exacts [.inl ⟨s, rfl⟩, .inr ⟨N, rfl⟩]

variable (𝒞) in
include 𝒞 in
theorem IsCoeff.low_ten_of_isCoeff_of_small (h : IsCoeff ℓ n y D) (sm : X.Small x) : W.Low (fun i => X.bettiFlagAverage W (x i) (y i)) fun _ => 1 := by
  have s := h.box.toState; have := s.finite
  obtain ⟨-, e⟩ | ⟨a, pos, sz⟩ := h.cases
  · exact (HeightedPlaceSystem.Low.of_neutral (.of_forall fun _ => W.height_zero)).congr ((isFunctor_ten_holds W x).null s e).symm
  · have c := (Core.out 𝒞 (h.coeff pos sz)).small sm
    exact (isMarking_betti W x).low h (fun _ => le_rfl) (fun _ v => by dsimp only [atInfinity]; split_ifs <;> simp)
      c.1 (c.2 _ (.const 1))

theorem IsCoeff.low_near (h : IsCoeff ℓ n y D) (N : Nears 𝒞 x) : W.Low (fun i => (N i).nearbyTensorFlag W (y i)) fun i => X.h (x i) := by
  have s := h.box.toState; have := s.finite
  obtain ⟨-, e⟩ | ⟨a, pos, sz⟩ := h.cases
  · exact (HeightedPlaceSystem.Low.of_neutral (.of_forall fun _ => W.height_zero)).congr ((IsOp.functor (.inr ⟨N, rfl⟩)).null s e).symm
  · have c := (Core.out 𝒞 (h.coeff pos sz)).near N
    refine (isMarking_near W N).low h (fun _ => X.one_le_h _) (fun i v => ?_) c.1 c.2
    nlinarith [(N i).density v, Real.one_le_exp (I.U_nonneg i), mul_nonneg ((N i).w.nonneg v) (zero_le_one.trans (X.one_le_h (x i)))]

variable (𝒞) in
include 𝒞 in
theorem IsCoeff.betti (h : IsCoeff ℓ n y D) (sm : X.Small x) (hΔ : I.Negligible Δ) : ∀ᶠ ω in I.nearly fun _ => W.above 0,
    (W.fibre I ω Δ).Same (fun i => X.bettiFlagAverage W (x i) (y i)) fun i => bettiFlag W.toSpaces (X.betti (x i) (W.pri (ω i))) (y i) := by
  have s := h.box.toState; have := s.finite
  obtain ⟨-, e⟩ | ⟨a, pos, sz⟩ := h.cases
  · exact .of_forall fun ω => (W.generic_finer _).same
      (((isFunctor_ten_holds W x).null s e).trans (((isMarking_betti W x).functor _).null s e).symm)
  · have c := ((Core.out 𝒞 (h.coeff pos sz)).small sm).2 Δ hΔ
    rw [show W.weighted atInfinity = _ from W.weighted_single (.inl rfl)] at c
    exact c.mono fun ω e => cancel s ((isFunctor_ten_holds W x).state s) (((isMarking_betti W x).functor _).state s) e.same

omit [StateTheory] [HeightAverageLaws] in
theorem bound : ∀ᶠ i in I.𝒰, 0 < max (Δ i) 1 ∧ Δ i ≤ max (Δ i) 1 := by simp

theorem IsCoeff.cong (h : IsCoeff ℓ n y D) (o : IsOp 𝒞 x Φ) (o' : IsOp 𝒞 x' Φ') (b : (W.fibre I ω Δ).Box y D)
    (c : X.CongAt W ω Δ x x') : (W.fibre I ω Δ).Same
      (fun i => W.move (actEquiv _ (X.carry (W.pri (ω i)) (x i) (x' i))).toEquiv (Φ i _ (y i))) fun i => Φ' i _ (y i) := by
  have s := h.box.toState; have := s.finite
  have f := o.functor.move fun i => X.carry (W.pri (ω i)) (x i) (x' i)
  obtain ⟨-, e⟩ | ⟨a, pos, sz⟩ := h.cases
  · exact (W.generic_finer _).same ((f.null s e).trans (o'.functor.null s e).symm)
  obtain ⟨e, m, hm, c⟩ := c
  refine cancel s (f.state s) (o'.functor.state s) <| fib_sameErr.1 <| (fib_of_box b).transfer cont_oppErr cont_sameErr
    (b := fun i => max (m i) 1 * (e i * Real.log (W.char (ω i)))) (c.mono fun i ⟨p, c, le⟩ => ?_) fun δ p le k => ?_
  · have q := mul_pos p (Real.log_pos (Nat.one_lt_cast.2 (W.underlyingPrime_p_eq_char (ω i) ▸ (X.prime (X.good p c).1).one_lt)))
    exact ⟨mul_pos (by simp) q, le.trans (mul_le_mul_of_nonneg_right (le_max_left ..) q.le)⟩
  · exact at_sameErr.2 <| (Core.out 𝒞 (h.coeff pos sz)).cong (o.made _) (o'.made _) p (at_oppErr.1 k)
      ⟨e, _, hm.max (.const 1), (c.and le).mono fun i ⟨c, le⟩ => ⟨c.1, c.2.1, le⟩⟩

theorem IsCoeff.good (h : IsCoeff ℓ n y D) (o : IsOp 𝒞 x Φ) (b : (W.fibre I ω Δ).Box y D)
    (g : ∀ᶠ i in I.𝒰, X.Good (x i) (W.pri (ω i))) :
    (W.fibre I ω Δ).Box (fun i => Φ i _ (y i)) fun i => .pi .univ fun _ => D i := by
  have s := h.box.toState; have := s.finite
  have t := (W.generic_finer (W.fibre I ω Δ)).state (o.functor.state s)
  obtain ⟨sz, e⟩ | ⟨a, pos, sz⟩ := h.cases
  · have z : (I.lim fun i => Real.log (AddSubgroup.pi .univ fun _ : ι => D i).index / I.U i) = 0 :=
      Index.lim_eq (I := I) ((sz.pow₀ (Fintype.card ι)).cast (fun i => by simp) rfl).tendsto
    have e := (W.generic_finer (W.fibre I ω Δ)).same (o.functor.null s e)
    exact t.box (z.trans_le (t.rk_nonneg _)) (by rw [z, pairing_congr e e t.normed t.normed, pairing_zero_left])
  · exact box_of_fib b t <| (fib_of_box b).transfer cont_oppErr cont_oppErr bound fun δ p _ k =>
      at_oppErr.2 ((Core.out 𝒞 (h.coeff pos sz)).box (o.made _) p (at_oppErr.1 k) g)

theorem IsCoeff.generic (h : IsCoeff ℓ n y D) (o : IsOp 𝒞 x Φ) :
    (W.generic I).Box (fun i => Φ i _ (y i)) fun i => .pi .univ fun _ => D i := by
  have := h.box.finite
  choose p₀ near using fun i => 𝒞.near (x i)
  choose p le hp using fun i => Nat.exists_infinite_primes (p₀ i + 1)
  have (i : I) := W.isProbability_above (.inr (hp i))
  obtain ⟨ω, b, c⟩ := (((HeightedPlaceSystem.load_above (W := W) p (.of_forall fun _ => one_pos)).box h.box h.low.light).and
    (Index.nearly_of_ae (I := I) (.of_forall fun i => W.ae_above (p i)))).exists
  refine (W.generic_finer _).box (o.functor.state h.box.toState) (h.good o b (c.mono fun i c => ?_))
  obtain ⟨x', -, k⟩ := near i (W.pri (ω i)) (by rw [W.underlyingPrime_p_eq_char, c]; exact le i)
  exact (X.good (inv_pos.2 (one_pos.trans_le 𝒞.one_le)) k).2

theorem IsCoeff.fix (h : IsCoeff ℓ n y D) (o : IsOp 𝒞 x Φ) (b : (W.fibre I ω Δ).Box y D)
    (good : ∀ᶠ i in I.𝒰, X.Good (x i) (W.pri (ω i))) (g : ∀ i, V i ≃+ V i)
    (fix : (W.fibre I ω Δ).Same (fun i => W.move (g i).toEquiv (y i)) y) :
    (W.fibre I ω Δ).Same (fun i => W.move (AddEquiv.piCongrRight fun _ => g i).toEquiv (Φ i _ (y i))) fun i => Φ i _ (y i) := by
  have s := h.box.toState; have := s.finite
  have t := o.functor.state s
  obtain ⟨-, e⟩ | ⟨a, pos, sz⟩ := h.cases
  · have e := (W.generic_finer (W.fibre I ω Δ)).same (o.functor.null s e)
    exact (e.move _).trans (by simpa only [System.move_zero] using e.symm)
  have k : Fib (fun i δ => max (oppErr ω y (fun i => W.quot (D i)) i δ) (sameErr ω (fun i => W.move (g i).toEquiv (y i)) y i δ)) Δ :=
    fun ε hε => ((fib_of_box b ε hε).and (fib_sameErr.2 fix ε hε)).mono fun _ p => (p.1.and p.2).mono fun _ => max_le_iff.2
  refine (Same.of_oplus ?_ (s.move g).tame s.tame (t.move _).tame t.tame (s.move g).mean s.mean).2
  simp only [← System.move_oplus]
  exact fib_sameErr.1 <| k.transfer (fun i d hd => (cont_oppErr i d hd).max (cont_sameErr i d hd)) cont_sameErr bound
    fun δ p _ k => at_sameErr.2 <| (Core.out 𝒞 (h.coeff pos sz)).map g (o.made _) p
      (at_oppErr.1 fun ε hε => (k ε hε).mono fun _ => le_of_max_le_left) good
      (at_sameErr.1 fun ε hε => (k ε hε).mono fun _ => le_of_max_le_right)

omit [StateTheory] [Core W] in
theorem Arr.fibre {f} (a : Arr (W.generic I) y y' f) (φ : W.Fibre I) : Arr φ y y' f :=
  have := a.src.finite; have := a.tgt.finite; have F := W.generic_finer φ
  ⟨F.state a.src, F.state a.tgt, F.mor a.mor⟩

theorem IsCoeff.map (h : IsCoeff ℓ n y D) (h' : IsCoeff ℓ n y' D') (o : IsOp 𝒞 x Φ) (b : (W.fibre I ω Δ).Box y D)
    (b' : (W.fibre I ω Δ).Box y' D') (good : ∀ᶠ i in I.𝒰, X.Good (x i) (W.pri (ω i))) {f} (m : (W.fibre I ω Δ).Mor y y' f) :
    Arr (W.fibre I ω Δ) (fun i => Φ i _ (y i)) (fun i => Φ i _ (y' i)) fun i => (f i).compLeft ι := by
  have s := h.box.toState; have s' := h'.box.toState
  let g i : V i × V' i ≃+ V i × V' i := ⟨shear (f i), fun a b => by simp [add_add_add_comm]⟩
  have e := (h.oplus h').fix o (b.oplus b') good g m
  have l := (o.functor.arr (.inl s s')).fibre (W.fibre I ω Δ)
  have r := (o.functor.arr (.snd s s')).fibre (W.fibre I ω Δ)
  have c := Arr.toMove l.tgt fun i => AddEquiv.piCongrRight fun _ : ι => g i
  exact (((l.trans c).trans (.of_same c.tgt e)).trans r).ext' fun i x => funext fun k => zero_add _

theorem IsCoeff.near_same (h : IsCoeff ℓ n y D) (N : Nears 𝒞 x) (sm : X.Small x) :
    (W.generic I).Same (fun i => (N i).nearbyTensorFlag W (y i)) fun i => X.bettiFlagAverage W (x i) (y i) := by
  classical
  have s := h.box.toState; have := s.finite
  have pos (i) := one_pos.trans_le (X.one_le_h (x i))
  have den (i v) : X.h (x i) * (N i).w.d v * I.U i ≤ 1 := by
    nlinarith [(N i).density v, Real.add_one_le_exp (I.U i), mul_nonneg ((N i).w.nonneg v) (pos i).le]
  refine Same.trans ?_ (((h.low_ten_of_isCoeff_of_small 𝒞 sm).light.mono one_pos (.of_forall fun i => by simpa using X.one_le_h (x i))).avg_const
    (w := fun i => (N i).w) (s := fun i => X.h (x i)) (.of_forall pos))
  refine ((isMarking_near W N).marking s).same_avg_local (Δ := fun _ => 1) (marking_const ((isFunctor_ten_holds W x).state s).tame)
    (.of_forall fun i => ⟨pos i, den i⟩) ?_
  have L : W.Load (fun i => W.weighted (N i).w) (fun _ => 1) fun _ => 1 :=
    HeightedPlaceSystem.load_weighted <| .of_forall fun i => ⟨one_pos, fun v => le_trans (mul_le_mul_of_nonneg_right (X.one_le_h _) ((N i).w.nonneg v))
      ((le_mul_of_one_le_right (mul_nonneg (pos i).le ((N i).w.nonneg v)) (I.one_le i)).trans (den i v))⟩
  filter_upwards [L.box h.box h.low.light, Index.nearly_of_ae (I := I) (.of_forall fun i => W.ae_weighted (N i).w)] with ω b ne
  have C := one_pos.trans_le 𝒞.one_le
  have sm' : X.Small fun i => (N i).pt (W.pri (ω i)) := (Index.SizeLE.const 𝒞.C).of_le <| ne.mono fun i ne =>
    (abs_of_nonneg (zero_le_one.trans (X.one_le_h _))).trans_le ((N i).small ne)
  suffices c : X.CongAt W ω (fun _ => 1) (fun i => (N i).pt (W.pri (ω i))) x by
    have e := h.cong (isOp_ten_of_small W 𝒞 sm') (isOp_ten_of_small W 𝒞 sm) b c
    exact e
  refine ⟨fun _ => 𝒞.C⁻¹, _, .const (2 * 𝒞.C),
    ne.mono fun i ne => ⟨inv_pos.2 C, (N i).cong ne, ?_⟩⟩
  have two : (2 : ℝ) ≤ W.char (ω i) := mod_cast W.underlyingPrime_p_eq_char (ω i) ▸ (X.prime (X.good (inv_pos.2 C) ((N i).cong ne)).1).two_le
  rw [mul_assoc, mul_inv_cancel_left₀ C.ne']
  linarith [Real.log_le_log two_pos two, Real.log_two_gt_d9]

end ShtukaTheory.Theta.Lattices
