import Gln.GaussianModel.Foundations.Motives.GaloisCurves.Places
import Gln.GaussianModel.Foundations.Motives.GaloisCurves.MeasurableSelection
import Gln.GaussianModel.Foundations.Motives.GaloisCurves.Transfer
import Gln.GaussianModel.Foundations.Motives.GaloisCurves.Codes
import Gln.GaussianModel.Foundations.Motives.GaloisCurves.Equidistribution
import Gln.GaussianModel.Foundations.Motives.Conductors.Main

noncomputable section
namespace GaussianFoundations.Motives.GaloisCurveConstruction
open Filter Topology Set Integers Galois Places MeasureTheory Rules
variable {L L' : Lin} [World L] [Sheaves L] [Places L] [World L'] [Sheaves L'] [Places L'] {Z Z' : Flow} {Θ : Integers.Theta L}
  {D : PrimeDivisors L Nat.Primes} {N : Cover Θ Z}

variable (D N) in
structure Choice where
  toFun : PrimePlace L → Z
  measurable (p) : Measurable fun v => toFun (p, v)
  pos (x) : Z.pos (toFun x) = Real.log x.1
  period (p) : ∀ᵐ v ∂placesOver D p, toFun (p, v) ∈ N.act.periods v

instance : CoeFun (Choice D N) fun _ => PrimePlace L → Z := ⟨Choice.toFun⟩

theorem Choice.measurable' (θ : Choice D N) : Measurable θ := measurable_from_prod_countable_right θ.measurable

theorem isClosed_frobenius (p : Nat.Primes) : IsClosed {τ | ∃ σ, IsFrobenius p σ ∧ σ⁻¹ * τ ∈ inertia p} := by
  by_cases! h : ∃ σ, IsFrobenius p σ
  swap; · simp [h]
  obtain ⟨σ, f⟩ := h
  convert isClosed_exists_mem (Γ := fun τ => {g | (g * σ * g⁻¹)⁻¹ * τ ∈ inertia p}) isCompact_univ
    ((Subgroup.isClosed_topologicalClosure _).preimage (f := fun x : GalQ × GalQ => (x.2 * σ * x.2⁻¹)⁻¹ * x.1) (by fun_prop)) using 3
  refine ⟨fun ⟨τ, f', m⟩ => (f.exists_conj p.2 f').imp fun g i => ⟨trivial, ?_⟩, fun ⟨g, _, m⟩ => ⟨_, f.conj g, m⟩⟩
  simpa [mul_assoc] using (inertia p).mul_mem (Subgroup.le_topologicalClosure _ (Subgroup.subset_closure i)) m

variable [Integers.Large L] [AllCrossings] (R : Realisation N L')

instance : PrimeCrossings R.curve := (AllCrossings.out (arithmetic R)).2
instance : LocalCrossings R.curve := (AllCrossings.out (arithmetic R)).1

variable (D) in
def Bounds (p : Nat.Primes) (H : Subgroup Z) : Prop := ∀ᵐ v ∂placesOver (R.ext.weak.primes D) p, ∀ u ∈ R.curve.stab v, Z.pos u = 0 → u ∈ H

omit [Sheaves L] [Places L] [Integers.Large L] [AllCrossings] in
variable (D) in
theorem exists_inertia (p) : ∃ I, ∀ H : Subgroup Z, IsClosed (H : Set Z) → (Bounds D R p H ↔ I ≤ H) := by
  obtain ⟨T, c, e⟩ := TopologicalSpace.isOpen_iUnion_countable (fun H : {H : Subgroup Z // IsClosed (H : Set Z) ∧ Bounds D R p H} => (H.1 : Set Z)ᶜ)
    fun H => H.2.1.isOpen_compl
  simp only [← compl_iInter, compl_inj_iff] at e
  refine ⟨⨅ H ∈ T, H.1, fun H k => ⟨fun b u m => mem_iInter.1 (e.subset (by simpa using m)) ⟨H, k, b⟩, fun l => ?_⟩⟩
  filter_upwards [(ae_ball_iff c).2 fun H _ => H.2.2] with v h u m z using l (by simpa only [Subgroup.mem_iInf] using fun H t => h H t u m z)

omit [AllCrossings] in
theorem exists_choice [Saturated L] {S : Nat.Primes → Set Z} (c : ∀ p, IsClosed (S p))
    (h : ∀ p : Nat.Primes, ∀ᵐ v ∂placesOver (R.ext.weak.primes D) p, ∃ u ∈ Z.pos ⁻¹' {Real.log p} ∩ S p, u ∈ R.curve.stab v) :
    ∃ θ : Choice D N, ∀ p, (Measurable[parts D p] fun v => θ (p, v)) ∧ ∀ᵐ v ∂placesOver D p, θ (p, v) ∈ S p := by
  have k (p : Nat.Primes) := (Z.isCompact_preimage_pos (isCompact_singleton (x := Real.log p))).inter_right (c p)
  choose f m e using fun p : Nat.Primes => @exists_selection _ _ (parts D p) _ _ _ _ (fun v => Z.pos ⁻¹' {Real.log p} ∩ S p ∩ N.act.periods v)
    (Z.real (Real.log p)) (fun v => (k p).isClosed.inter ((isClosed_periods N.act).preimage (.prodMk_right v)))
    fun T t => (@measurableSet_setOfPred _ (parts D p) _).1 (by simpa only [mem_inter_iff, and_assoc] using parts_periods D p N.act (t.inter (k p)))
  have ae p := (ae_periods R (k p) (h p)).mono fun v n => (e p v).resolve_right (·.1 n)
  exact ⟨⟨fun x => f x.1 x.2, fun p _ t => (m p t).1, fun x => (e x.1 x.2).elim (·.1.1) fun h => by rw [h.2, Z.pos_real], fun p => (ae p).mono fun _ => (·.2)⟩,
    fun p => ⟨m p, (ae p).mono fun _ => (·.1.2)⟩⟩

omit [AllCrossings] in
theorem Restricts.exists_choice {M : Cover Θ Z'} {q} (r : Restricts N M q) (θ : Choice D M) : ∃ θ' : Choice D N, ∀ p, ∀ᵐ v ∂placesOver D p, q (θ' (p, v)) = θ (p, v) := by
  let Γ (x : L.Place × Z') := {u ∈ N.act.periods x.1 | q u = x.2}
  have c : IsClosed {x : _ × Z | x.2 ∈ Γ x.1} :=
    ((isClosed_periods N.act).preimage (continuous_fst.prodMap continuous_id)).inter (isClosed_eq q.hom.continuous.snd' continuous_snd.fst')
  choose f m e using fun p : Nat.Primes => exists_selection (Γ := Γ) (Z.real (Real.log p)) (fun x => c.preimage (.prodMk_right x))
    fun S s => measurableSet_setOfPred.1 (isClosed_exists_mem s c).measurableSet
  have ae p := (θ.period p).mono fun v h => (e p (v, θ (p, v))).resolve_right (·.1 (r.lift h))
  exact ⟨⟨fun x => f x.1 (x.2, θ x), fun p => (m p).comp (measurable_id.prodMk (θ.measurable p)),
    fun x => (e x.1 (x.2, θ x)).elim (fun h => by rw [← q.pos_hom, h.2, θ.pos]) fun h => by rw [h.2, Z.pos_real], fun p => (ae p).mono fun _ => (·.1)⟩,
    fun p => (ae p).mono fun _ => (·.2)⟩

namespace Spread
variable (s : Spread Θ D)
include s

theorem ae_hasLength (p : Nat.Primes) : ∀ᵐ v ∂placesOver (R.ext.weak.primes D) p, Z.HasLength (R.curve.stab v) (Real.log p) := by
  filter_upwards [ae_order_pos (R.ext.weak.primes D) p, (placesOver_ac _ p).ae_le ((s.ord_eq R p).and (R.curve.ord_pos_iff p))] with v a b using b.2.1 (b.1 ▸ a)

theorem exists_curve (θ : Choice D N) (q : Onto Z Z') (lie : Z'.Lie) : ∃ C : FullCurve D Z', Inside N.act q C ∧ C.frob = q ∘ θ ∧
    (∀ w ψ u, q u = 1 → N.act u (C.K w ψ) = C.K w ψ) ∧ (∀ ψ, C.energy ψ = R.curve.energy (ψ ∘ q)) ∧ ∀ p, p ∈ C.good ↔ Bounds D R p q.hom.toMonoidHom.ker := by
  obtain ⟨M, K, energy, good, -⟩ := R.curve.exists_curve q (s.ord_eq R) lie
  obtain ⟨S, sep, mem, h⟩ := exists_copy M D
  obtain ⟨t, div, dom, alg⟩ := exists_span R sep D.div
  replace alg {w : ℕ} {ψ} (o : IsOpenProfile ψ) (m : mass ψ < w) := alg _ (mem o m) (K w ψ ▸ (R.curve.factor w).alg_K _)
  have act u {w : ℕ} {ψ} (o : IsOpenProfile ψ) (m : mass ψ < w) : N.act u (t.j (t.inv (M.K w ψ))) = t.j (t.inv (M.K w (Z'.shift (q u) ψ))) := by
    rw [(alg o m).2, K, K]; congr 2
    exact ((R.curve.factor w).tr_K (q.isOpenProfile o).profile u).trans (congrArg _ (by ext; simp [Flow.shift]))
  obtain ⟨C, g, f, e, k⟩ := h t dom div (q ∘ θ) (q.hom.continuous.measurable.comp θ.measurable') (fun x => (q.pos_hom _).trans (θ.pos x))
    fun p => (θ.period p).mono fun v h w ψ o m => (congrArg (val v ·) (act _ o m).symm).trans (h _ _ (alg o m).1)
  refine ⟨C, ⟨fun w ψ => ?_, fun u w ψ o m => by simpa [k, o, m, o.shift] using act u o m⟩, f, fun w ψ u e => ?_, e ▸ energy, g ▸ good⟩
  all_goals rw [k]; split_ifs with h
  exacts [(alg h.1 h.2).1, by simp, by simp [act u h.1 h.2, e], by simp]

variable [Saturated L]

theorem nonempty_choice (N : Cover Θ Z) : Nonempty (Choice D N) :=
  let ⟨_, _, _, _, ⟨R⟩⟩ := CoversAreCurves.out N
  (exists_choice R (fun _ => isClosed_univ) fun p => (s.ae_hasLength R p).mono fun _ h => h.mem.imp fun _ h => ⟨⟨h.2, trivial⟩, h.1⟩).nonempty

theorem exists_tower {M : Cover Θ (.prod GalQ)} (t : TrueFrobenius M) : ∃ F : Frobenii D, ∀ {Z : Flow} (N : Cover Θ Z), M.field ≤ N.field →
    ∃ T : Tower F N.act, (∃ (L' : Lin) (_ : World L') (_ : Sheaves L') (_ : Places L') (R : Realisation N L'), T.energy = R.curve.energy) ∧
      (∀ p, ∀ᵐ v ∂placesOver D p, T.frob (p, v) ∈ N.act.periods v) ∧
      ∀ {Z' : Flow} (q : Onto Z Z') (lie w ψ u), q u = 1 → N.act u ((T.curve q lie).K w ψ) = (T.curve q lie).K w ψ := by
  obtain ⟨θ₀, h⟩ : ∃ θ : Choice D M, ∀ p : Nat.Primes, (Measurable[parts D p] fun v => θ (p, v)) ∧
      ∀ᵐ v ∂placesOver D p, ∃ σ, IsFrobenius p σ ∧ σ⁻¹ * Flow.snd GalQ (θ (p, v)) ∈ inertia p := by
    obtain ⟨L', _, _, _, ⟨R⟩⟩ := CoversAreCurves.out M
    refine exists_choice R (fun p => (isClosed_frobenius p).preimage (Flow.snd GalQ).continuous) fun p => ?_
    have r : Restricts M M (.ofHom (.id _)) := ⟨by simp +contextual, fun _ _ => rfl⟩
    filter_upwards [s.ae_hasLength R p, (placesOver_ac _ p).ae_le (Conductors.AllPrimes.out (matches_of_true R t r))] with v l h
    obtain ⟨u, m, e⟩ := l.mem
    exact ⟨u, ⟨e, (h p p.2 l).imp fun _ h => ⟨h.1, h.2 u m e⟩⟩, m⟩
  have meas {U : Set GalQ} (o : IsOpen U) := (o.preimage (Flow.snd GalQ).continuous).measurableSet
  refine ⟨⟨fun x => Flow.snd GalQ (θ₀ x), fun o => θ₀.measurable' (meas o), fun p => (h p).2, fun p _ c => Saturated.out ((h p).1 (meas c.2)).2⟩, fun {Z} N le => ?_⟩
  obtain ⟨L', _, _, _, ⟨R⟩⟩ := CoversAreCurves.out N
  obtain ⟨q, r⟩ := exists_restricts N M le
  obtain ⟨θ, lift⟩ := r.exists_choice θ₀
  choose I least using exists_inertia D R
  choose C inside frob fixed energy good using fun Z' => s.exists_curve (Z' := Z') R θ
  have mat := matches_of_true R t r
  refine ⟨{
    frob := θ, measurable_frob := θ.measurable', pos_frob := θ.pos, curve := C _, energy := R.curve.energy, inertia := I, galois := (Flow.snd GalQ).comp q.hom
    equidistributed := equidistributed_of_lie θ.measurable' θ.pos fun _ q l => (frob _ (.ofHom q) l).subst (C ..).equidistributed
    isCode := isCode_of_curves fun _ q l => ⟨_, inside _ q l, frob ..⟩
    exists_lie m e := by
      obtain ⟨Z', f, M, lie, le, act, Y, y, d⟩ := N.exists_lie m e
      exact ⟨Z', .ofHom f, Y, lie, le y, d, fun u (h : f u = 1) => by rw [← act u y, h, M.act.one_apply y]⟩
    frob_curve q l := congrFun (frob _ q l)
    mem_K q l := (inside _ q l).mem
    act_K q l := (inside _ q l).act
    energy_curve q l _ _ := energy ..
    good_iff q l p := (good ..).trans (least p _ (isClosed_singleton.preimage q.hom.continuous))
    pos_inertia p := (least p Z.ker Z.isCompact_ker.isClosed).1 (.of_forall fun _ _ _ => id)
    surjective := Function.Surjective.comp (g := Flow.snd GalQ) (fun g => ⟨_, Flow.snd_inr g⟩) q.surjective
    galois_frob p := (lift p).mono fun _ => congrArg (Flow.snd GalQ)
    galois_inertia p := (least p ((inertia p).comap ((Flow.snd GalQ).comp q.hom).toMonoidHom)
        ((Subgroup.isClosed_topologicalClosure _).preimage ((Flow.snd GalQ).comp q.hom).continuous)).1 <| by
      filter_upwards [s.ae_hasLength R p, (placesOver_ac _ p).ae_le (Conductors.AllPrimes.out mat)] with v l h u using (h p p.2 l).inertia l
    energy_strip := (Conductors.Strips.out mat).imp fun _ H E _ _ g ξ h p ι m =>
      (ite_eq_left (H E g ξ h p ι m).1).trans_le (ENNReal.ofReal_le_ofReal (H E g ξ h p ι m).2) }, ⟨_, _, _, _, R, rfl⟩, θ.period, fixed _⟩

end Spread
end GaussianFoundations.Motives.GaloisCurveConstruction
