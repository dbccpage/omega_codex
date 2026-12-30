import Gln.GaussianModel.RankTwo.Points.Grid.Filling.FibreRanks
import Gln.GaussianModel.RankTwo.Points.Grid.TwoVariablePolynomials

noncomputable section
namespace RankTwoForms.Points.Grid
open GaussianFoundations Maass ValuedField Filter Finset TensorProduct Polynomial Function
open Module (End)

section
variable {p : RayPrime} {α : Type} {n e Q Q' k k' w d : ℕ}

theorem evalAt_cutAt_mem {R A : Type} [CommRing R] [CommRing A] [Algebra R A] (x : A) (f) : evalAt R Q x (cutAt R Q k f) ∈ below R x k := by
  rw [evalAt, Fintype.linearCombination_apply]; refine Submodule.sum_mem _ fun m _ => ?_
  rw [cutAt_apply]; split; exacts [Submodule.smul_mem _ _ (pow_mem_below ‹_›), by simp]

theorem Net.dominated_cut {a b : Side n} {Z : _ → _ → Submodule (LocalRingAtPrime p) ((Fin Q → LocalRingAtPrime p) ⊗[LocalRingAtPrime p] (Fin Q' → LocalRingAtPrime p))} (N : Net e p a b Z)
    (q : a.d ≤ Q) (q' : b.d ≤ Q') (l : k ≤ a.ℓ * w) (l' : k' ≤ b.ℓ * w) (s m) (r c : α → Fin n) :
    Dominated s m ((TensorProduct.map (cutAt _ Q k) (cutAt _ Q' k')) * (((p : ℕ) : LocalRingAtPrime p) ^ w • 1 : End (LocalRingAtPrime p) _)).range
      (fun i => (TensorProduct.map (jet Q (a.pt (r i) : LocalRingAtPrime p) a.d) (jet Q' (b.pt (c i) : LocalRingAtPrime p) b.d)).ker)
      (⨅ i, (((p : ℕ) : LocalRingAtPrime p) ^ w • 1 : End (LocalRingAtPrime p) _).range ⊔ Z (r i) (c i)) fun i => Z (r i) (c i) := by
  simp only [← N.ker_eval]
  refine .of_maps (fun _ => TensorProduct.map_surjective (jet_surjective q) (jet_surjective q'))
    (fun i => (N.iso (r i) (c i)).symm.toLinearMap ∘ₗ .mulRight _ ((N.u _ _ ^ a.ℓ - N.x _ _ ^ b.ℓ) ^ w)) ?_
  rintro _ ⟨f, rfl⟩
  obtain ⟨v, h⟩ := (N.mem_ring_at r c (f := fun i => N.t _ _ ^ w * N.iso _ _ (TensorProduct.map (jet ..) (jet ..)
      (TensorProduct.map (cutAt _ Q k) (cutAt _ Q' k') f)))).1 <| by
    induction f with
    | add _ _ h k => simp only [map_add, mul_add]; exact add_mem h k
    | tmul f g =>
      convert below_mem_ring (l := a.ℓ) (m := b.ℓ) (e := e) (t := fun i => N.t (r i) (c i)) w
        (below_mono (by nlinarith) (evalAt_cutAt_mem (k := k) (fun i => N.u (r i) (c i)) f))
        (below_mono (by nlinarith) (evalAt_cutAt_mem (k := k') (fun i => N.x (r i) (c i)) g)) using 1
      funext i
      have (x : ∀ i, N.T (r i) (c i)) (Q f) : evalAt (LocalRingAtPrime p) Q x f i = evalAt _ Q (x i) f := map_evalAt (Pi.evalAlgHom (LocalRingAtPrime p) (fun i => N.T (r i) (c i)) i) x f
      have u := map_evalAt ((N.iso (r i) (c i)).toAlgHom.comp Algebra.TensorProduct.includeLeft) (Jet.var ..) (cutAt _ Q k f)
      have x := map_evalAt ((N.iso (r i) (c i)).toAlgHom.comp Algebra.TensorProduct.includeRight) (Jet.var ..) (cutAt _ Q' k' g)
      simp [N.iso_u, N.iso_x] at u x
      simp [this, ← u, ← x, mul_assoc, ← map_mul]
  refine ⟨v, Submodule.mem_iInf _ |>.2 fun i => ?_, fun i _ => ⟨0, ?_⟩⟩
  · obtain ⟨z, e⟩ := (N.isUnit (r i) (c i)).dvd_mul_right.1 (N.t_mul _ _).symm.dvd
    obtain ⟨g, e⟩ : ((p : ℕ) : N.T _ _) ^ w ∣ N.eval (r i) (c i) v := by rw [h, e, mul_pow, mul_assoc]; simp
    obtain ⟨g, rfl⟩ := N.surjective _ _ g
    exact Submodule.mem_sup.2 ⟨_, ⟨g, rfl⟩, _, by simp [e, Algebra.smul_def (A := N.T _ _)], add_sub_cancel ..⟩
  · rw [smul_zero, sub_eq_zero]; refine (N.iso _ _).symm_apply_eq.2 ?_
    rw [LinearMap.mulRight_apply, h, mul_right_comm, ← mul_pow, N.t_mul]; simp [Algebra.smul_def (A := N.T _ _)]

theorem cut_inf_sup_ker (s : Finset α) {y : α → ℕ} {x : ℕ} (ne : ∀ i ∈ s, (x : ZMod p) ≠ y i) (l : (#s + 1) * d ≤ k) (q : k ≤ Q) :
    (cutAt _ Q k).range ⊓ s.inf (fun i => (jet Q (y i : LocalRingAtPrime p) d).ker) ⊔ (jet Q (x : LocalRingAtPrime p) d).ker = ⊤ := top_unique fun f _ => by
  let E (y : ℕ) : (LocalRingAtPrime p)[X] := (X - C (y : LocalRingAtPrime p)) ^ d
  have o (y) : (E y).Monic := (monic_X_sub_C _).pow d
  have z (y : ℕ) : aeval (Jet.var p y d) (E y) = 0 := by simpa [E] using Jet.var_pow (c := (y : LocalRingAtPrime p)) (d := d)
  have u : IsUnit (aeval (Jet.var p x d) (∏ i ∈ s, E (y i))) := by
    rw [map_prod]; refine IsUnit.prod_iff.2 fun i m => ?_
    simpa [E] using (isUnit_pow_sub_pow (p := p) (u := Jet.var p x d) (x := y i) (y := x) (c := y i) (d := d) (d' := 1) (l := 1) (m := 1)
      (by simpa [E] using z x) (by simp) (by simpa using ne i m)).pow d
  obtain ⟨g, e⟩ := u.dvd (a := jet Q _ d f)
  obtain ⟨g, rfl⟩ := jet_surjective le_rfl g
  have m := monic_prod_of_monic s _ fun i _ => o (y i)
  obtain ⟨v, h⟩ := (range_evalAt_cutAt (X : (LocalRingAtPrime p)[X]) q).ge <| aeval_mem_below <|
    (degree_modByMonic_lt ((∏ i ∈ s, E (y i)) * evalAt _ d X g) (m.mul (o x))).trans_le <| degree_le_of_natDegree_le <| by
      have (y : ℕ) : (E y).natDegree = d := by rw [natDegree_pow, natDegree_X_sub_C, mul_one]
      rw [m.natDegree_mul (o x), natDegree_prod_of_monic _ _ fun _ _ => o _]; simpa [this, add_mul] using l
  have val (c : ℕ) (r : aeval (Jet.var p c d) ((∏ i ∈ s, E (y i)) * E x) = 0) :
      jet Q (c : LocalRingAtPrime p) d (cutAt _ Q k v) = aeval (Jet.var p c d) (∏ i ∈ s, E (y i)) * jet d _ d g := by
    have := congrArg (aeval (Jet.var p c d)) h
    rwa [aeval_X_left_apply, aeval_modByMonic_eq_self_of_root r, map_mul, LinearMap.comp_apply, map_evalAt, map_evalAt, aeval_X] at this
  refine Submodule.mem_sup.2 ⟨_, ⟨⟨v, rfl⟩, Submodule.mem_finsetInf.2 fun i m => ?_⟩, _, by simp [e, val x (by simp [z])], add_sub_cancel ..⟩
  have : aeval (Jet.var p (y i) d) (∏ i ∈ s, E (y i)) = 0 := (map_prod ..).trans (prod_eq_zero m (z _))
  rw [LinearMap.mem_ker, val _ (by rw [map_mul, this, zero_mul]), this, zero_mul]

end

variable {K : Lin} [Tensor K] [ValuedField K] {B : Base} {S S' : Set Site} {α : Type} {M n : ℕ} {A : α → K.Sub Unit} {v τ Θ ρ : ℝ}

theorem Var.le_excess_of_small_mass (a : Var B M) (ψ : Rep K B a.Block S) {y : α → B.J → ℕ}
    (inj : ∀ᶠ j in B.𝒱, Injective fun r => (y r j : ZMod (B.p j))) (o : ∀ k, On Sᶜ (A k)) (e : ∀ k, exc ⊤ (A k) = ρ) (one : v ≤ 1)
    (s : Finset α) (l : #s / n ≤ v) :
    #s * ((n : ℝ)⁻¹ * ρ) ≤ exc (red (ψ.polys v)) (s.inf fun k => red (ψ.zeros (y k ·) n) ⊔ red (A k)) := by
  induction s using cons_induction with
  | empty => simp
  | cons r s m ih =>
    rw [card_cons] at l ⊢; push_cast at l ⊢
    have ih := ih (le_trans (by gcongr; simp) l)
    let U j := (cutAt _ (a.Q j) ⌊v * a.Q j⌋₊).range ⊓ s.inf fun i => (jet (a.Q j) (y i j : LocalRingAtPrime (B.p j)) (a.Q j / n)).ker
    have top := ψ.mod_mono (U := fun _ => ⊤) <| inj.mono fun j h =>
      (cut_inf_sup_ker (Q := a.Q j) (k := ⌊v * a.Q j⌋₊) (d := a.Q j / n) s (y := (y · j)) (fun i k => h.ne (ne_of_mem_of_not_mem k m).symm)
        (Nat.le_floor (by push_cast; grw [Nat.cast_div_le, ← l]; apply le_of_eq; ring)) (Nat.floor_le_of_le (mul_le_of_le_one_left (by simp) one))).ge
    rw [ψ.mod_top, ψ.mod_sup U, ← fib_eq_top, fib_sup ψ.mod_le_ball] at top
    have le {Z} (h : ∀ j, U j ≤ (Z : ∀ j, Submodule _ _) j) : fib (ψ.mod U) ≤ red (ψ.space Z) := (fib.mono (ψ.mod_mono (.of_forall h))).trans (fib_le_red_span _)
    have step : exc ⊤ (red (ψ.zeros (y r ·) n) ⊔ red (A r)) ≤
        exc (red (ψ.polys v) ⊓ s.inf fun k => red (ψ.zeros (y k ·) n) ⊔ red (A k)) (red (ψ.zeros (y r ·) n) ⊔ red (A r)) := by
      unfold exc; gcongr 2; rw [top_sup_eq, ← top]
      exact sup_le_sup (le_inf (le fun _ => inf_le_left) (Finset.le_inf fun k m => le_sup_of_le_left (le fun _ => inf_le_of_right_le (inf_le m))))
        (le_sup_of_le_left (fib_le_red_span _))
    have := ψ.on_zeros (y r ·) n
    rw [top_sup_indep, excess_top_red, excess_top_red, e, a.exc_top_zeros] at step
    rw [inf_cons, inf_comm]; simp only [excess_eq_rank_sub_rank_inf₂, inf_assoc] at ih step ⊢; linarith

theorem Pair.mul_exc_le_lenAt₂ (E : Pair K B S S' M) {y x : Fin n → B.J → ℕ} (P : E.Plot y x) (s : Finset α) (r c : α → Fin n)
    (o : ∀ k, On (S ∪ S')ᶜ (A k)) (p : 0 ≤ v) (l : v * M < τ) (lt : τ < Θ) :
    (Θ - τ) * exc (red (E.fst.polys v) ⊓ red (E.snd.polys v))
        (s.inf fun k => red (E.fst.zeros (y (r k) ·) n) ⊔ red (E.snd.zeros (x (c k) ·) n) ⊔ red (A k)) ≤
      lenAt s Θ (ball 0 ⊓ s.inf fun k => ball τ ⊔ sub (E.both.space (P.Z (r k) (c k)))) fun k => E.both.space (P.Z (r k) (c k)) ⊔ A k := by
  have t : 0 < τ := l.trans_le' (by positivity)
  have small (a : Var B M) : ∀ᶠ j in B.𝒱, ⌊v * a.Q j⌋₊ ≤ a.ℓ j * B.nat τ j := (B.eventually_lt (a.ratio_floor p) (B.ratio_nat t.le) l).mono
    fun j l => mod_cast (div_le_iff₀' (mod_cast a.level_pos j)).1 l.le
  have h := E.both.len_le ((P.net.and ((small E.a).and (small E.b))).mono fun j h =>
    h.1.some.dominated_cut (Nat.div_le_self ..) (Nat.div_le_self ..) h.2.1 h.2.2 s _ r c) (B.ratio_nat (t.trans lt).le) le_rfl (lies_ball ..) o
  have := E.disjoint; have := E.fst.on_zeros; have := E.snd.on_zeros; have := E.fst.on_polys v; have := E.snd.on_polys v
  simp only [mul_ball_eq, twist_zero, E.isProd.space_ker (fun _ => jet_surjective (Nat.div_le_self ..)) fun _ => jet_surjective (Nat.div_le_self ..)] at h
  refine le_trans ?_ (h.trans (lenAt_mono (le_inf E.both.mod_le_ball (Finset.le_inf fun k _ => ?_)) inf_le_left))
  · convert! mul_excess_le_lenAt (X := E.fst.polys v ⊓ E.snd.polys v) (s := s) (E := fun k => E.fst.zeros (y (r k) ·) n ⊔ E.snd.zeros (x (c k) ·) n ⊔ A k) lt using 2
    · simp (disch := sites) only [red.map_sup_of_indep, red.map_inf_of_indep]
    · simp only [Module.End.mul_eq_comp, LinearMap.range_comp]
      rw [E.both.mod_map, E.both.mod_scalar (B.ratio_nat t.le), ← E.both.mod_range_mul _ (lies_ball ..), E.isProd.mod_range E.disjoint,
        ← Rep.lat_polys, ← Rep.lat_polys, lat_mul_lat, mul_ball_eq]
  · refine (E.both.mod_mono (.of_forall fun _ => iInf_le _ k)).trans ?_
    rw [E.both.mod_sup, E.both.mod_scalar (B.ratio_nat t.le)]; exact sup_le_sup_left (le_sub_span _) _

end RankTwoForms.Points.Grid
