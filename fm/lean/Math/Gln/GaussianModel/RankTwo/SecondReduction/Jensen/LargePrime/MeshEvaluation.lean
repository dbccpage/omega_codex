import Gln.GaussianModel.RankTwo.SecondReduction.Jensen.LargePrime.WideFrameValues
import Gln.GaussianModel.RankTwo.MainComponent.ConservationLaw.FarLegs
import Gln.GaussianModel.RankTwo.SecondReduction.Frobenius.ShiftSubstitution

noncomputable section
namespace RankTwoForms.Integers.Jensen.Far
open GaussianFoundations GaussianFoundations.Galois Maass Planes Frobenius Polynomial Filter Component
open GaussianFoundations.Motives (Qbar)
open Points.Grid (LocalRingAtPrime)

theorem ev_single {p : RayPrime} {π a : LocalRingAtPrime p} {d L Q : ℕ} (k l : Fin L) (u v : Fin Q) : JetRanks.ev π a d L Q (Pi.single l (Pi.single v 1)) k u =
    (subst L (JetRanks.fermat π a) k.rev l.rev * X ^ v.1 %ₘ (X - C a) ^ d).coeff u := by
  have coeff {A : Type} [CommRing A] (f : A) : (X ^ l.1 * (1 + C f * X) ^ (L - 1 - l)).coeff k = subst L f k.rev l.rev := by
    rw [coeff_X_pow_mul', show (1 + C f * X) ^ (L - 1 - l) = ((1 + X) ^ (L - 1 - l) : A[X]).comp (C f * X) by simp, comp_C_mul_X_coeff, coeff_one_add_X_pow]
    split; swap; exact (subst_of_lt _ (Fin.rev_lt_rev.2 (not_le.1 ‹_›))).symm
    rw [subst, Matrix.of_apply, nsmul_eq_mul, ← Nat.choose_symm (by omega)]; simp only [Fin.val_rev]; congrm (Nat.choose ?_ ?_ : A) * f ^ ?_ <;> omega
  refine .trans ?_ (congrFun (JetRanks.remainder_aeval (a := a) (d := d) (Q := Q) _) u)
  rw [JetRanks.ev_apply, JetRanks.ofPoly_apply, JetRanks.value_apply, Fintype.sum_eq_single l (by simp +contextual)]
  congr 2
  rw [JetRanks.evalAt_C, coeff_C_mul, JetRanks.denom, coeff]; simp [subst, Points.Grid.evalAt, mul_comm]

theorem toQbar_ev {p : RayPrime} {a : LocalRingAtPrime p} {b : Fld} (e : LocalRingAtPrime.toQbar p a = datum.emb b) {d L Q : ℕ} (k l : Fin L) (u v : Fin Q) :
    LocalRingAtPrime.toQbar p (JetRanks.ev (LocalRingAtPrime.gen p) a d L Q (Pi.single l (Pi.single v 1)) k u) =
      datum.emb (shiftMatrix L Q ((X - C b) ^ d) (fermat p p.gen b) (k.rev, u) (l.rev, v)) := by
  have gen : LocalRingAtPrime.toQbar p (LocalRingAtPrime.gen p) = datum.emb p.gen := LocalRingAtPrime.toQbar_algebraMap
  have : (JetRanks.fermat (LocalRingAtPrime.gen p) a).map (LocalRingAtPrime.toQbar p) = (fermat p p.gen b).map datum.emb := by
    have := congr(C (datum.emb p.gen)⁻¹ * ($(JetRanks.mul_fermat (LocalRingAtPrime.associated_gen p) a)).map (LocalRingAtPrime.toQbar p))
    rw [Polynomial.map_mul, map_C, ← mul_assoc, ← C_mul, gen, inv_mul_cancel₀ (by simp)] at this
    simpa [fermat, e] using this
  rw [ev_single, ← coeff_map]; refine .trans ?_ (coeff_map datum.emb _)
  rw [map_modByMonic _ ((monic_X_sub_C _).pow _), map_modByMonic _ ((monic_X_sub_C _).pow _)]; simp [subst, this, e]

theorem toQbar_block {τ : Scale} {Q : Width τ} {R} {K : Lin} [Tensor K] [ValuedField K] {B} {𝒜 : Orbits.Ordinary Q R K} {M m n ρ γ ε} {E : JetRanks.Plane B 𝒜 M}
    (G : JetRanks.Mesh E ρ γ n ε) (r j) {a : Fld} (π : G.π j = LocalRingAtPrime.gen _) (y : LocalRingAtPrime.toQbar _ (G.y r j) = datum.emb a) (k l : Fin m) (u v : Fin (Q j) × Fin (E.var.Q j))
    {L} (e : L = Nat.card (Fin m) * Q j) (k' l' : Fin L) (s : k'.rev.1 = u.1 + Q j * Finite.equivFin _ k) (t : l'.rev.1 = v.1 + Q j * Finite.equivFin _ l) :
    LocalRingAtPrime.toQbar _ ((E.proj k j ∘ₗ G.ev _ r j ∘ₗ E.inj l j) (Pi.single v.1 (Pi.single v.2 1)) u.1 u.2) =
      datum.emb (shiftMatrix L _ ((X - C a) ^ ⌊(n : ℝ)⁻¹ * E.var.Q j⌋₊) (fermat (B.p j) (B.p j).gen a) (k', u.2) (l', v.2)) := by
  subst e
  have inj (x) : E.inj l j (Pi.single v.1 x) = Pi.single ((JetRanks.Plane.index Q _ j).symm (l, v.1)) x := by
    ext1 z; simp only [JetRanks.Plane.inj, LinearMap.pi_apply, Pi.single_apply, Equiv.eq_symm_apply, Prod.ext_iff, ite_and]
    split <;> simp [Pi.single_apply, *]
  replace s : (JetRanks.Plane.index Q _ j).symm (k, u.1) = k'.rev := Fin.ext s.symm
  replace t : (JetRanks.Plane.index Q _ j).symm (l, v.1) = l'.rev := Fin.ext t.symm
  rw [inv_mul_eq_div, Nat.floor_div_eq_div, ← k'.rev_rev, ← l'.rev_rev, ← toQbar_ev y, ← s, ← t, ← π, ← inj]; rfl

variable {τ : Scale} {L : Lin} [World L] {W : AllFields τ L} [Sheaves L] [Places L] {F : Points.Far W} [F.Principal] [Countable F.I] {Q : Width τ} [Q.Linear] {Ψ : Frame W Q}
  {P : F.Polys} {m : ℕ} [NeZero m] (w : Wide P.frame m Ψ) {Λ : Levels W} (d : Disjoint P.low.sites Λ.sites) {M n : ℕ} [NeZero M] {ρ γ : Type} {ε : ℝ}

set_option maxHeartbeats 400000 in
theorem Wide.preimage_ev (apart : Disjoint Ψ.sites Λ.sites) (G : JetRanks.Mesh (JetRanks.plane M P d) ρ γ n ε) {r} {a : Fld} (π : ∀ j, G.π j = LocalRingAtPrime.gen _)
    (y : ∀ᶠ i in F.𝒰, ∀ n, LocalRingAtPrime.toQbar _ (G.y r (i, n)) = datum.emb a) (J) :
    (ValuedField.red (F.limit.lim fun i => (shift Ψ (Λ.frame (F.p i * M)) (fun j => (X - C a) ^ (Λ.width (F.p i * M)).len (n : ℝ)⁻¹ j)
      (fermat (F.p i) (F.p i).gen a)).graph)).relPreimage ((w.far F).preimage J) = (w.far F).preimage (((JetRanks.plane M P d).res (G.ev (Fin m) r)).preimage J) := by
  have dis (i) : Disjoint Ψ.chart.sites (Λ.frame (F.p i * M)).chart.sites := Finset.disjoint_coe.1 (apart.mono_right (Λ.sites_frame _).le)
  have adm (i) := admissible_shift (Width.Linear.short (Q := Q)) (Width.Linear.short (Q := Λ.width (F.p i * M))) a (fermat (F.p i) (F.p i).gen a)
    (Frobenius.len_le (Nat.cast_inv_le_one n))
  let entry {K : Lin} (g : K.Map (Fin m) (Fin m)) (k l : Fin m) : K.Map Unit Unit :=
    (Lin.Map.ofMat (.pull fun _ => k)).comp (g.comp (.ofMat (.of fun x i => if i = l then x () else 0)))
  obtain ⟨f, v, comm⟩ := w.exists_intertwined (F := F) dis (fun _ => JetRanks.disjoint_charts P d _) adm
    (e := entry ((JetRanks.plane M P d).res (G.ev (Fin m) r))) (g := (JetRanks.plane M P d).res (G.ev (Fin m) r)) (fun k l => by
      have red : Reduction.Reduces ValuedField.red.toSpec (entry ((JetRanks.plane M P d).op (G.ev _ r)) k l) (entry ((JetRanks.plane M P d).res (G.ev _ r)) k l) :=
        (Reduction.Reduces.mat _).comp ((reduces_of ((JetRanks.plane M P d).red_op _)).comp (.mat _))
      refine .trans (congrArg _ ?_) (Lin.Sub.rel_ext fun x y => (red.rel_iff (fun _ _ => Lin.Map.rel_graph) x y).trans Lin.Map.rel_graph.symm)
      refine (JetRanks.plane_both M P d (c := fun j => (JetRanks.plane M P d).proj k j ∘ₗ G.ev _ r j ∘ₗ (JetRanks.plane M P d).inj l j)
        (fun i => (adm i).submatrix ..) (y.mono fun i y j u v => ?_)).symm.trans ?_
      · exact toQbar_block G r (i, j) (π _) (y j) k l u v (w.width j) _ _ (val_index w.width j k u.1) (val_index w.width j l v.1)
      rw [← JetRanks.graph_toMap]; congr 1; ext x
      simp [entry, JetRanks.Plane.op, apply_ite]; rfl)
    fun x k => by
      conv_lhs => rw [← Finset.univ_sum_single x, map_sum, Finset.sum_apply]
      simp [entry, ← Pi.single_apply]
  simp only [shift, dis, dite_true]
  rw [v, ← Lin.Map.preimage, ← Lin.Map.preimage_comp, comm, Lin.Map.preimage_comp]

end RankTwoForms.Integers.Jensen.Far
