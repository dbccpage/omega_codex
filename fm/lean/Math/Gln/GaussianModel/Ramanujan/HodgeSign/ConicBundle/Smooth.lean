import Gln.GaussianModel.Ramanujan.HodgeSign.ConicBundle.Projective
import Gln.GaussianModel.Ramanujan.HodgeSign.SmoothAtPrime

namespace RamanujanBound.Sign.Conic

open MvPolynomial Variety Algebra

variable {k : Type} [Field k] {W : Variety k} {M : ℕ} {y : Fin M → W.Form} (Q : Conic y)

theorem exists_lift {B : Type} [CommRing B] [Algebra k B] (ψ : W.A →ₐ[k] B) (u v : Fin (M + 1) → B)
    (h : ∀ j : Fin M, u j.castSucc * v j.succ = ψ (y j).val) :
    ∃ φ : Q.V.A →ₐ[k] B, (∀ a, φ (Q.π.ring a) = ψ a) ∧ (∀ i, φ (Q.u i).val = u i) ∧ ∀ i, φ (Q.v i).val = v i := by
  have le : RingHom.ker Q.ev ≤ RingHom.ker (eval₂Hom ψ.toRingHom (Sum.elim u v)) := by
    rw [Q.ker]; exact Ideal.span_le.2 (Set.range_subset_iff.2 (by simp [h]))
  obtain ⟨φ, e⟩ : ∃ φ : Q.V.A →+* B, ∀ p, φ (Q.ev p) = eval₂Hom ψ.toRingHom (Sum.elim u v) p := ⟨_, Q.ev.liftOfSurjective_comp_apply Q.surjective ⟨_, le⟩⟩
  have ring a : φ (Q.π.ring a) = ψ a := by simpa using e (C a)
  exact ⟨⟨φ, fun c => by simpa [Map.Linear.commutes] using ring (algebraMap k _ c)⟩, ring, fun i => by simpa using e (X (.inl i)),
    fun i => by simpa using e (X (.inr i))⟩

theorem deg_injective : Function.Injective Q.π.deg := fun g h e => by simpa using congrArg Q.e e

theorem mem_pt (x : Q.V.Point) (a : W.A) : a ∈ (Q.π.pt x).ideal ↔ Q.π.ring a ∈ x.ideal :=
  ⟨fun h => core_le (I := x.ideal.comap Q.π.ring) h, fun h => W.O.mem_of_proj_mem fun g => (Q.π.mem_pt (W.O.proj_mem g a)).2 <| by
    rw [← W.O.proj_comm Q.V.O Q.π.ring Q.deg_injective fun _ _ => Q.π.map_mem]; exact Q.V.O.proj_mem_of_mem h _⟩

theorem isSmoothAt (x : Q.V.Point) (h : IsSmoothAt k (Q.π.pt x).ideal)
    (moves : ∀ j, (y j).val ∈ (Q.π.pt x).ideal → Moves k (Q.π.pt x).ideal (y j).val) : IsSmoothAt k x.ideal := by
  refine isSmoothAt_iff_lifts.2 fun B _ _ N hN φ unit _ => ?_
  have unit' a (n : a ∉ (Q.π.pt x).ideal) := unit _ (mt (Q.mem_pt x a).2 n)
  obtain ⟨ψ₀, -, e₀⟩ := isSmoothAt_iff_lifts.1 h B N hN (φ.comp Q.π.alg) unit' (by simp)
  choose up hup using fun a => Ideal.Quotient.mk_surjective (φ a)
  obtain ⟨ψ, e, node⟩ : ∃ ψ : W.A →ₐ[k] B, (∀ a, Ideal.Quotient.mk N (ψ a) = φ (Q.π.ring a)) ∧ ∀ j : Fin M,
      (Q.u j.castSucc).val ∈ x.ideal → (Q.v j.succ).val ∈ x.ideal → up (Q.u j.castSucc).val * up (Q.v j.succ).val = ψ (y j).val := by
    by_cases c : ∃ j : Fin M, (Q.u j.castSucc).val ∈ x.ideal ∧ (Q.v j.succ).val ∈ x.ideal
    swap; · exact ⟨ψ₀, e₀, fun j a b => (c ⟨j, a, b⟩).elim⟩
    obtain ⟨j, a, b⟩ := c
    have m : up (Q.u j.castSucc).val * up (Q.v j.succ).val - ψ₀ (y j).val ∈ N := Ideal.Quotient.eq.1 (by simp [hup, e₀, ← Q.val_rel])
    obtain ⟨ψ, e, near⟩ := moves j (by rw [Q.mem_pt, ← Q.val_rel]; exact Ideal.mul_mem_left _ _ b) B ψ₀
      (fun a n => isUnit_of_mk hN (e₀ a ▸ unit' a n)) _ (by simpa [← sq, hN] using Ideal.mul_mem_mul m m)
    refine ⟨ψ, fun a => (Ideal.Quotient.eq.2 (N.mem_of_dvd (near a) m)).trans (e₀ a), fun i a' b' => ?_⟩
    obtain rfl : i = j := le_antisymm (not_lt.1 fun l => Q.notMem x (Fin.succ_le_castSucc_iff.2 l) a' b)
      (not_lt.1 fun l => Q.notMem x (Fin.succ_le_castSucc_iff.2 l) a b')
    simp [e]
  have solve {s t : Q.V.A} {c : W.A} (n : s ∉ x.ideal) (r : s * t = Q.π.ring c) : ∃ b, up s * b = ψ c ∧ Ideal.Quotient.mk N b = φ t := by
    obtain ⟨b, hb⟩ := (isUnit_of_mk hN (hup s ▸ unit s n)).dvd (a := ψ c)
    exact ⟨b, hb.symm, (unit s n).mul_left_cancel (by rw [← map_mul, r, ← e, hb, map_mul, hup])⟩
  have (j : Fin M) : ∃ u v, u * v = ψ (y j).val ∧ Ideal.Quotient.mk N u = φ (Q.u j.castSucc).val ∧ Ideal.Quotient.mk N v = φ (Q.v j.succ).val := by
    by_cases a : (Q.u j.castSucc).val ∈ x.ideal
    · by_cases b : (Q.v j.succ).val ∈ x.ideal
      · exact ⟨_, _, node j a b, hup _, hup _⟩
      obtain ⟨b, r, e⟩ := solve b ((mul_comm ..).trans (Q.val_rel j))
      exact ⟨_, _, (mul_comm ..).trans r, e, hup _⟩
    obtain ⟨b, r, e⟩ := solve a (Q.val_rel j)
    exact ⟨_, _, r, hup _, e⟩
  choose u v r hu hv using this
  obtain ⟨φ', a, b, c⟩ := Q.exists_lift ψ (Fin.snoc u (up (Q.u (.last M)).val)) (Fin.cons (up (Q.v 0).val) v) (by simpa)
  refine ⟨φ', by simp, Q.ring_induction (by simp [a, e]) (by simp +contextual) ?_⟩
  rintro p (i | i) h
  · cases i using Fin.lastCases <;> simp [h, b, hu, hup]
  · cases i using Fin.cases <;> simp [h, c, hv, hup]

theorem exists_section : ∃ σ : Map W Q.V, σ.Linear ∧ Q.π.comp σ = .id W ∧ (∀ i, σ.form (Q.u i) = 1) ∧ σ.ring (Q.v 0).val = 0 := by
  obtain ⟨φ, a, b, c⟩ := Q.exists_lift (.id k W.A) 1 (Fin.cons 0 fun j => (y j).val) (by simp)
  have mem (s : Var M) : φ (s.elim Q.u Q.v).val ∈ W.deg (Q.e (s.elim Q.u Q.v).deg).1 := by
    obtain i | i := s
    · simp [b, W.one_mem]
    · cases i using Fin.cases <;> simp [c, Form.mem]
  refine ⟨⟨φ, (AddMonoidHom.fst ..).comp Q.e.toAddMonoidHom, fun {g p} => ?_, Ideal.le_radical.trans (Ideal.radical_le_radical_iff.2 ?_)⟩,
    ⟨φ.commutes⟩, by ext <;> simp [a], fun i => by ext <;> simp [b], by simp [c]⟩
  · refine Q.form_induction (S := (W.deg (Q.e g).1).toAddSubmonoid.comap φ) ?_
    rintro d s - rfl
    simpa [a, mon, Prod.fst_sum] using W.mul_mem s.mem (SetLike.prod_pow_mem_graded W.deg _ _ d (F := .univ) fun s _ => mem s) rfl
  · rw [Ideal.radical_eq_sInf]
    refine le_sInf fun P ⟨le, hP⟩ => ?_
    obtain le | ⟨i, l, -, m, -⟩ := (Q.irr_le _).1 (Ideal.map_le_iff_le_comap.1 le)
    · exact fun t m => by simpa [a] using le (Ideal.mem_map_of_mem _ m)
    · exact (P.one_notMem (by simpa [b] using m)).elim

end RamanujanBound.Sign.Conic
