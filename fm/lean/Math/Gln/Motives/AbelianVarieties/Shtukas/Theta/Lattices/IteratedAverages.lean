import Gln.Motives.AbelianVarieties.Shtukas.Theta.ProofSteps
import Gln.Motives.AbelianVarieties.Shtukas.Average.Defs
import Gln.Motives.AbelianVarieties.Shtukas.State.Basic
import Gln.Motives.AbelianVarieties.Shtukas.Basic.AlmostAll
import Gln.Motives.AbelianVarieties.Shtukas.Basic.Places
open scoped FiniteCoverTheory.Flags

noncomputable section
namespace ShtukaTheory.Theta.Lattices
open FiniteCoverTheory.Flags hiding dist_sq_eq gap_dil displ_second clip_apply₂ step_eq_top step_eq_bot inf_apply_le_add_apply gap_eq_integral d1_eq_integral len_eq_integral pair_eq_integral pair_indic Steps clamp quadrilateral d1_sq_le dist_sq_le_d1 dist_sq_eq_calls excess_add_add_le pair_supermodular dist_sq_clamp tendsto_truncation excess_map_add_independent_of_capped
open AbelianMotives.Flags Filter Fibre

section Arr
variable {I : Index} {S : I → System} {φ : Fibre I S} {V V' V'' : I → Type}
  [∀ i, AddCommGroup (V i)] [∀ i, AddCommGroup (V' i)] [∀ i, AddCommGroup (V'' i)]
  {y z : ∀ i, (S i).Flag (V i)} {y' : ∀ i, (S i).Flag (V' i)} {y'' : ∀ i, (S i).Flag (V'' i)}
  {f f' : ∀ i, V i →+ V' i} {g : ∀ i, V' i →+ V'' i}

variable (φ y y' f) in
structure Arr : Prop where
  src : φ.State y
  tgt : φ.State y'
  mor : φ.Mor y y' f

theorem Arr.ext' (a : Arr φ y y' f) (e : ∀ i x, f i x = f' i x) : Arr φ y y' f' := ⟨a.src, a.tgt, a.mor.ext e⟩

theorem Arr.of_same [StateTheory] (h : φ.State y) (e : φ.Same y z) : Arr φ y z fun _ => .id _ :=
  have := h.finite
  ⟨h, h.congr e, h.self.congr (.refl _) e⟩

variable [StateTheory]

theorem Arr.trans (a : Arr φ y y' f) (b : Arr φ y' y'' g) : Arr φ y y'' fun i => (g i).comp (f i) :=
  ⟨a.src, b.tgt, b.mor.comp a.mor a.src a.tgt b.tgt⟩

theorem Arr.toMove (h : φ.State y) (e : ∀ i, V i ≃+ V' i) :
    Arr φ y (fun i => (S i).move (e i).toEquiv (y i)) fun i => (e i).toAddMonoidHom := ⟨h, h.move e, h.mor_move e⟩

theorem Arr.ofMove (h : φ.State y) (e : ∀ i, V i ≃+ V' i) :
    Arr φ (fun i => (S i).move (e i).toEquiv (y i)) y fun i => (e i).symm.toAddMonoidHom := ⟨h.move e, h, h.move_mor e⟩

theorem Arr.move {T T' : I → Type} [∀ i, AddCommGroup (T i)] [∀ i, AddCommGroup (T' i)] {k : ∀ i, T i →+ T' i}
    (a : Arr φ y y' f) (e : ∀ i, V i ≃+ T i) (e' : ∀ i, V' i ≃+ T' i) (h : ∀ i x, f i ((e i).symm x) = (e' i).symm (k i x)) :
    Arr φ (fun i => (S i).move (e i).toEquiv (y i)) (fun i => (S i).move (e' i).toEquiv (y' i)) k :=
  (((Arr.ofMove a.src e).trans a).trans (.toMove a.tgt e')).ext' fun i x => by simp [h]

section
variable (h : φ.State y) (h' : φ.State y')
include h h'
theorem Arr.inl : Arr φ y (fun i => (S i).oplus (y i) (y' i)) fun _ => .inl _ _ := ⟨h, h.oplus h', h.mor_inl h'⟩
theorem Arr.inr : Arr φ y' (fun i => (S i).oplus (y i) (y' i)) fun _ => .inr _ _ := ⟨h', h.oplus h', h.mor_inr h'⟩
theorem Arr.fst : Arr φ (fun i => (S i).oplus (y i) (y' i)) y fun _ => .fst _ _ := ⟨h.oplus h', h, h.mor_fst h'⟩
theorem Arr.snd : Arr φ (fun i => (S i).oplus (y i) (y' i)) y' fun _ => .snd _ _ := ⟨h.oplus h', h', h.mor_snd h'⟩
end

variable (φ y) in
structure IsPower {ι : Type} [DecidableEq ι] (Z : ∀ i, (S i).Flag (ι → V i)) : Prop where
  state : φ.State Z
  eval (k) : Arr φ Z y fun i => Pi.evalAddMonoidHom (fun _ => V i) k
  single (k) : Arr φ y Z fun i => .single (fun _ => V i) k

theorem isPower_powFin (h : φ.State y) : ∀ n, IsPower φ y fun i => powFin (S i).toSpaces (y i) n
  | 0 => have := h.finite; ⟨state_zero (.pi fun _ => h.sample), (·.elim0), (·.elim0)⟩
  | n + 1 => by
    have p := isPower_powFin h n
    let e i : V i × (Fin n → V i) ≃+ (Fin (n + 1) → V i) :=
      ⟨Fin.consEquiv fun _ => V i, fun a b => funext (Fin.cases rfl fun _ => rfl)⟩
    have a := Arr.ofMove (h.oplus p.state) e
    have b := Arr.toMove (h.oplus p.state) e
    refine ⟨a.src, Fin.cases ?_ fun k => ?_, Fin.cases ?_ fun k => ?_⟩
    · exact (a.trans (.fst h p.state)).ext' fun _ _ => rfl
    · exact ((a.trans (.snd h p.state)).trans (p.eval k)).ext' fun _ _ => rfl
    · exact ((Arr.inl h p.state).trans b).ext' fun i x => funext (Fin.cases (by simp [e]) (by simp [e]))
    · exact (((p.single k).trans (.inr h p.state)).trans b).ext' fun i x =>
        funext (Fin.cases (by simp [e]) (by simp [e, Pi.single_apply]))

variable (ι : Type) [Fintype ι] [DecidableEq ι]

theorem isPower_power (h : φ.State y) : IsPower φ y fun i => power (S i).toSpaces ι (y i) := by
  have p := isPower_powFin h (Fintype.card ι)
  let e i : (Fin (Fintype.card ι) → V i) ≃+ (ι → V i) := ⟨(Fintype.equivFin ι).symm.arrowCongr (.refl _), fun _ _ => rfl⟩
  refine ⟨p.state.move e, fun k => ?_, fun k => ?_⟩
  · exact ((Arr.ofMove p.state e).trans (p.eval (Fintype.equivFin ι k))).ext' fun i x => congrArg x (Equiv.symm_apply_apply ..)
  · exact ((p.single (Fintype.equivFin ι k)).trans (.toMove p.state e)).ext' fun i x => funext fun j =>
      show Pi.single (M := fun _ => V i) (Fintype.equivFin ι k) x (Fintype.equivFin ι j) = _ by simp [Pi.single_apply]

variable {ι} in
theorem IsPower.desc {Z : ∀ i, (S i).Flag (ι → V i)} (p : IsPower φ y Z) (h : φ.State y') {f : ∀ i, (ι → V i) →+ V' i}
    (a : ∀ k, Arr φ y y' fun i => (f i).comp (.single (fun _ => V i) k)) : Arr φ Z y' f :=
  have := h.finite; have := p.state.finite
  ⟨p.state, h, (Mor.finsetSum .univ fun k _ => ((p.eval k).trans (a k)).mor).ext fun i x => by
    simp [← map_sum, Finset.univ_sum_single]⟩

end Arr

variable {W : HeightedPlaceSystem} {I : Index} {ℓ : ℕ} [Fact ℓ.Prime] {ι : Type} [Fintype ι] [DecidableEq ι]

section Finite
variable {V V' : Type} [AddCommGroup V] [Module ℤ_[ℓ] V] [Finite V] [AddCommGroup V'] [Module ℤ_[ℓ] V'] [Finite V']

variable (ℓ V) in
theorem eventually_smul : ∀ᶠ n in atTop, ∀ (r : ℤ_[ℓ]) (x : V), r • x = (PadicInt.toZModPow n r).val • x := by
  have ne : (Nat.card V : ℤ_[ℓ]) ≠ 0 := Nat.cast_ne_zero.2 Nat.card_pos.ne'
  filter_upwards [eventually_ge_atTop (Nat.card V : ℤ_[ℓ]).valuation] with n le r x
  have d : (Nat.card V : ℤ_[ℓ]) ∣ ℓ ^ n := by
    rw [PadicInt.unitCoeff_spec ne, Units.mul_left_dvd]; exact pow_dvd_pow _ le
  obtain ⟨c, e⟩ := d.trans (show _ ∣ r - (PadicInt.toZModPow n r).val by
    rw [← Ideal.mem_span_singleton, ← PadicInt.ker_toZModPow, RingHom.mem_ker, map_sub, map_natCast, ZMod.natCast_zmod_val, sub_self])
  rw [← sub_eq_zero, ← Nat.cast_smul_eq_nsmul ℤ_[ℓ], ← sub_smul, e, mul_smul, Nat.cast_smul_eq_nsmul, card_nsmul_eq_zero']

omit [DecidableEq ι] in
theorem compLeft_act (f : V →+ V') (A : Matrix ι ι ℤ_[ℓ]) (x : ι → V) : f.compLeft ι (act V A x) = act V' A (f.compLeft ι x) := by
  obtain ⟨n, a, b⟩ := ((eventually_smul ℓ V).and (eventually_smul ℓ V')).exists
  ext; simp [a, b]

variable (V) in
theorem marks_actEquiv {w : Weight} {B : AlgebraicPrime → GL ι ℤ_[ℓ]} (h : ∀ n, w.Marks fun v => padicMatrixToZModPow n (B v).val) :
    w.Marks fun v => actEquiv V (B v) := by
  obtain ⟨n, a⟩ := (eventually_smul ℓ V).exists
  refine (h n).imp fun H k g hg v hv => AddEquiv.ext fun x => funext fun j => Finset.sum_congr rfl fun l _ => ?_
  rw [a, a]
  exact congrArg (fun A => (A j l).val • x l) (k g hg v hv)

end Finite

variable (W ℓ ι) in
abbrev TensorFlagOperation := ∀ (V : Type) [AddCommGroup V] [Module ℤ_[ℓ] V], W.Flag V → W.Flag (ι → V)

structure IsFunctor (Φ : I → TensorFlagOperation W ℓ ι) : Prop where
  zero (V : I → Type) [∀ i, AddCommGroup (V i)] [∀ i, Module ℤ_[ℓ] (V i)] [∀ i, Finite (V i)] (i) : Φ i (V i) 0 = 0
  arr {V V' : I → Type} [∀ i, AddCommGroup (V i)] [∀ i, Module ℤ_[ℓ] (V i)] [∀ i, AddCommGroup (V' i)]
      [∀ i, Module ℤ_[ℓ] (V' i)] {y : ∀ i, W.Flag (V i)} {y' : ∀ i, W.Flag (V' i)} {f} : Arr (W.generic I) y y' f →
    Arr (W.generic I) (fun i => Φ i (V i) (y i)) (fun i => Φ i (V' i) (y' i)) fun i => (f i).compLeft ι
  whole {V : I → Type} [∀ i, AddCommGroup (V i)] [∀ i, Module ℤ_[ℓ] (V i)] {y : ∀ i, W.Flag (V i)} {b : ℝ} : 0 < b →
    (W.generic I).State y → (W.generic I).Mor y (fun i => W.whole (V i) (-b)) (fun _ => .id _) →
    (W.generic I).Mor (fun i => Φ i (V i) (y i)) (fun i => W.whole (ι → V i) (-b)) fun _ => .id _

variable {V : I → Type} [∀ i, AddCommGroup (V i)] [∀ i, Module ℤ_[ℓ] (V i)] {y z : ∀ i, W.Flag (V i)} {Φ : I → TensorFlagOperation W ℓ ι}

omit [Fintype ι] [DecidableEq ι] in
theorem IsFunctor.state (h : IsFunctor Φ) (s : (W.generic I).State y) : (W.generic I).State fun i => Φ i (V i) (y i) :=
  (h.arr ⟨s, s, s.self⟩).src

variable [StateTheory]

omit [Fintype ι] [DecidableEq ι] in
theorem IsFunctor.null (h : IsFunctor Φ) (s : (W.generic I).State y) (e : (W.generic I).Same y fun _ => 0) :
    (W.generic I).Same (fun i => Φ i (V i) (y i)) fun _ => 0 := by
  have := s.finite
  have a := h.arr (.of_same s e)
  have b := h.arr (.of_same (s.congr e) e.symm)
  simpa only [h.zero V] using Mor.same a.mor b.mor a.src a.tgt

theorem arr_generic_whole_neg {V V' : I → Type} [∀ i, AddCommGroup (V i)] [∀ i, AddCommGroup (V' i)] [∀ i, Finite (V i)]
    [∀ i, Finite (V' i)] (s : I.Sample V) (s' : I.Sample V') {b : ℝ} (hb : 0 < b) (f : ∀ i, V i →+ V' i) :
    Arr (W.generic I) (fun i => W.whole (V i) (-b)) (fun i => W.whole (V' i) (-b)) f :=
  ⟨state_whole s hb.le, state_whole s' hb.le, whole_mor le_rfl f⟩

theorem isFunctor_power : IsFunctor (W := W) (ℓ := ℓ) fun (_ : I) _ _ _ y => power W.toSpaces ι y where
  zero V _ _ _ i := by
    have (n : ℕ) : powFin W.toSpaces (0 : W.Flag (V i)) n = 0 := by
      induction n with
      | zero => rfl
      | succ n h => rw [powFin, h, W.zero_oplus_zero, W.move_zero]
    rw [power, this, W.move_zero]
  arr a := (isPower_power ι a.src).desc (isPower_power ι a.tgt).state fun k =>
    (a.trans ((isPower_power ι a.tgt).single k)).ext' fun i x => by ext j; by_cases h : j = k <;> simp [h]
  whole {V} _ _ {y b} hb s m := by
    have := s.finite
    have p := isPower_power ι s
    exact (p.desc (state_whole p.state.sample hb.le) fun k =>
      ((Arr.mk s (state_whole s.sample hb.le) m).trans
        (arr_generic_whole_neg s.sample p.state.sample hb fun i => .single (fun _ => V i) k)).ext' fun _ _ => rfl).mor

theorem IsFunctor.move (h : IsFunctor Φ) (B : I → GL ι ℤ_[ℓ]) :
    IsFunctor (ℓ := ℓ) fun i V _ _ y => W.move (actEquiv V (B i)).toEquiv (Φ i V y) where
  zero V _ _ _ i := by rw [h.zero V, W.move_zero]
  arr a := have := a.src.finite; have := a.tgt.finite; (h.arr a).move _ _ fun i x => compLeft_act ..
  whole {V} _ _ {y b} hb s m := by
    have := s.finite
    have t := h.state s
    exact (((Arr.ofMove t fun i => actEquiv (V i) (B i)).trans ⟨t, state_whole t.sample hb.le, h.whole hb s m⟩).trans
      (arr_generic_whole_neg t.sample t.sample hb fun i => (actEquiv (V i) (B i)).toAddMonoidHom)).mor.ext fun i x => by simp

variable [HeightAverageLaws]

structure IsMarking (w : I → Weight) (Ψ : I → AlgebraicPrime → TensorFlagOperation W ℓ ι) : Prop where
  marks (i) (V : Type) [AddCommGroup V] [Module ℤ_[ℓ] V] [Finite V] (y) : (w i).Marks fun v => Ψ i v V y
  functor (v : I → AlgebraicPrime) : IsFunctor fun i => Ψ i (v i)

variable {w : I → Weight} {Ψ : I → AlgebraicPrime → TensorFlagOperation W ℓ ι}

omit [Fintype ι] [DecidableEq ι] [StateTheory] [HeightAverageLaws] in
theorem IsMarking.marking (h : IsMarking w Ψ) (s : (W.generic I).State y) : W.Marking w fun i v => Ψ i v (V i) (y i) :=
  have := s.finite
  ⟨.of_forall fun i => h.marks i _ _, fun v _ => ((h.functor v).state s).tame⟩

omit [StateTheory] [HeightAverageLaws] in
theorem marking_const {Ω : I → Type} {y : ∀ i, W.Flag (Ω i)} (h : I.Tame y) : W.Marking w fun i _ => y i :=
  ⟨.of_forall fun _ => .const _, fun _ _ => h⟩

omit [DecidableEq ι] in
theorem IsMarking.avg (h : IsMarking w Ψ) {s : I → ℝ} (pos : ∀ i, 0 < s i) :
    IsFunctor (ℓ := ℓ) fun i V _ _ y => W.avg (w i) (s i) fun v => Ψ i v V y := by
  have st {V : I → Type} [∀ i, AddCommGroup (V i)] [∀ i, Module ℤ_[ℓ] (V i)] {y : ∀ i, W.Flag (V i)}
      (t : (W.generic I).State y) : (W.generic I).State fun i => W.avg (w i) (s i) fun v => Ψ i v (V i) (y i) := by
    have := t.finite
    obtain ⟨b, hb, m⟩ := t.whole
    exact (h.marking t).state_avg (.of_forall pos) hb (.of_forall fun v => ⟨(h.functor v).state t, (h.functor v).whole hb t m⟩)
  refine ⟨fun V _ _ _ i => ?_, fun a => ?_, fun {V} _ _ {y b} hb t m => ?_⟩
  · have (v : AlgebraicPrime) := (h.functor fun _ => v).zero V i
    simp only [this, W.avg_zero]
  · have := a.src.finite; have := a.tgt.finite
    exact ⟨st a.src, st a.tgt, (h.marking a.src).mor_avg (h.marking a.tgt) (.of_forall pos)
      (.of_forall fun v => ((h.functor v).arr a).mor)⟩
  · have := t.finite
    have u : (W.generic I).State fun i => W.whole (ι → V i) (-b) := state_whole (st t).sample hb.le
    exact ((h.marking t).mor_avg (marking_const u.tame) (.of_forall pos) (.of_forall fun v => (h.functor v).whole hb t m)).congr
      (.refl _) ((HeightedPlaceSystem.Light.of_neutral (.of_forall fun _ => W.height_whole _)).avg_const (.of_forall pos))

variable {X : Family ℓ ι} {𝒞 : X.Curves} {x : I → X.Pt}

omit [HeightAverageLaws] in
variable (W x) in
theorem isMarking_betti : IsMarking (W := W) (ℓ := ℓ) (fun _ => atInfinity) fun i v _ _ _ y => bettiFlag W.toSpaces (X.betti (x i) v) y :=
  ⟨fun i V _ _ _ y => (marks_actEquiv V fun n => (X.locConst_betti (x i) n).marks).comp
    fun e => W.move e.toEquiv (power W.toSpaces ι y), fun _ => isFunctor_power.move _⟩

variable (W x) in
theorem isFunctor_ten_holds : IsFunctor (ℓ := ℓ) fun i _ _ _ y => X.bettiFlagAverage W (x i) y := (isMarking_betti W x).avg fun _ => one_pos

variable (W) in
theorem isMarking_near (N : Nears 𝒞 x) : IsMarking (ℓ := ℓ) (fun i => (N i).w) fun i v _ _ _ y => (N i).mark W y v :=
  ⟨fun i V _ _ _ y => (marks_actEquiv V (N i).marks_carry).comp₂ (N i).marks fun e x' => W.move e.toEquiv (X.bettiFlagAverage W x' y),
    fun _ => (isFunctor_ten_holds W _).move _⟩

variable (𝒞 x) in
def IsOp (Φ : I → TensorFlagOperation W ℓ ι) : Prop :=
  (X.Small x ∧ @Eq (I → TensorFlagOperation W ℓ ι) Φ fun i _ _ _ y => X.bettiFlagAverage W (x i) y) ∨
    ∃ N : Nears 𝒞 x, @Eq (I → TensorFlagOperation W ℓ ι) Φ fun i _ _ _ y => (N i).nearbyTensorFlag W y

theorem IsOp.functor (h : IsOp 𝒞 x Φ) : IsFunctor Φ := by
  obtain ⟨-, rfl⟩ | ⟨N, rfl⟩ := h
  · exact isFunctor_ten_holds W x
  · exact (isMarking_near W N).avg fun _ => one_pos.trans_le (X.one_le_h _)

end ShtukaTheory.Theta.Lattices
