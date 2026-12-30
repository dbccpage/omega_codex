import Gln.Motives.AbelianVarieties.Shtukas.Noise.Basic
open scoped FiniteCoverTheory.Flags

set_option backward.isDefEq.respectTransparency false
namespace ShtukaTheory.Shtuka.Loc
open Filter

variable [ElementFunctorNoiseTheory] {I : Index} {S : I → System} {φ : Fibre I S} {R M M' : Type} [CommRing R] [Adic R]
  [AddCommGroup M] [Module R M] [Module.Free R M] [Module.Finite R M]
  [AddCommGroup M'] [Module R M'] [Module.Free R M'] [Module.Finite R M']
  {Y : ∀ i, (S i).Boxes R M} {Y' : ∀ i, (S i).Boxes R M'} {f : I → M →ₗ[R] M'} {a : ℝ}

theorem bdd_of_rat (h : φ.IsLattice Y) (h' : φ.IsLattice Y')
    (m : ∀ k q q' : ℚ, 0 ≤ (q : ℝ) → 0 ≤ (q' : ℝ) → (q : ℝ) ≤ k → (q' : ℝ) ≤ k → q + a ≤ q' →
      φ.Mor (fun i => Y i (I.digits (Adic.L R) k i) (I.digits (Adic.L R) q i))
        (fun i => Y' i (I.digits (Adic.L R) k i) (I.digits (Adic.L R) q' i))
        fun i => Res.map (I.digits (Adic.L R) k i) (f i)) : φ.Bdd Y Y' f a := by
  have B := ElementFunctorNoiseTheory.balls h
  have B' := ElementFunctorNoiseTheory.balls h'
  have L := Adic.one_lt_real R
  have key (q q' : ℚ) (q0 : 0 ≤ (q : ℝ)) (q0' : 0 ≤ (q' : ℝ)) (le : q + a ≤ q') (x) (hx : x ∈ φ.ball Y q) :
      φ.act f x ∈ φ.ball Y' q' := by
    refine Fibre.mem_ball.2 fun n t hn ht st => ?_
    obtain ⟨ν, hν⟩ := hn.exists_powSize (R := R)
    obtain ⟨k, hk⟩ := exists_rat_gt (max ν (max (q : ℝ) q'))
    simp only [max_lt_iff] at hk
    obtain ⟨N, hN, nN, kN, e⟩ : ∃ N, I.Modulus N ∧ n ≤ N ∧ I.digits (Adic.L R) k ≤ N ∧
        ∀ᶠ i in I.𝒰, N i = I.digits (Adic.L R) k i :=
      ⟨_, hn.max (Index.modulus_digits L k), fun _ => le_max_left _ _, fun _ => le_max_right _ _,
        (hν.lt (Index.hasSize_digits L (q0.trans hk.2.1.le)) hk.1).mono fun i h =>
          max_eq_right ((pow_lt_pow_iff_right₀ L).1 h).le⟩
    have tN := (I.digits_mono L hk.2.1.le).trans kN
    have tN' := (I.digits_mono L hk.2.2.le).trans kN
    have mor : φ.Mor (fun i => Y i (N i) (I.digits (Adic.L R) q i)) (fun i => Y' i (N i) (I.digits (Adic.L R) q' i))
        fun i => Res.map (N i) (f i) := fun ε hε => by
      filter_upwards [m k q q' q0 q0' hk.2.1.le hk.2.2.le le ε hε] with c hc
      filter_upwards [hc, e] with i hc e
      let y (n : ℕ) := (S i).oplus (Y i n (I.digits (Adic.L R) q i)) (Y' i n (I.digits (Adic.L R) q' i))
      exact (congrArg (fun n => dist ((φ.red c i).flag ((S i).move (shear (Res.map n (f i))) (y n)))
        ((φ.red c i).flag (y n))) e).trans_le hc
    have z := ((h.box _ _ hN tN).toState.mor_iff (h'.box _ _ hN tN').toState).1 mor _
      ((B.map_proj hN tN (Index.hasSize_digits L q0)).le ⟨x, hx, rfl⟩)
    obtain ⟨y, hy, e⟩ := (B'.map_proj hN tN' (Index.hasSize_digits L q0')).ge z
    rw [← Fibre.down_proj hN nN, Fibre.proj_act, ← e, Fibre.down_proj hN nN]
    exact Fibre.mem_ball.1 hy n t hn ht st
  refine (ElementFunctorNoiseTheory.bdd_iff h h').2 fun τ x hx => ?_
  rcases le_or_gt τ 0 with τ0 | τ0
  · rw [B.nonpos τ0, AddSubgroup.mem_bot] at hx
    rw [hx, map_zero]; exact zero_mem _
  have all (ε : ℝ) (hε : 0 < ε) : (φ.ball Y τ).map (φ.act f) ≤ φ.ball Y' (max (τ + a) 0 + ε) := by
    rintro _ ⟨x, hx, rfl⟩
    obtain ⟨q, a1, a2⟩ := exists_rat_btwn (show τ < τ + ε / 2 by linarith)
    obtain ⟨q', b1, b2⟩ := exists_rat_btwn (show max (τ + a) 0 + ε / 2 < max (τ + a) 0 + ε by linarith)
    exact B'.mono b2.le (key q q' (by linarith) (by linarith [le_max_right (τ + a) 0])
      (by linarith [le_max_left (τ + a) 0]) x (B.mono a1.le hx))
  have ins : φ.Inside Y' ((φ.ball Y τ).map (φ.act f)) := ⟨h', ⟨_, all 1 one_pos⟩, fun n hn => by
    rw [AddSubgroup.map_map, show (φ.proj n).comp (φ.act f) = (φ.hom fun i => Res.map (n i) (f i)).comp (φ.proj n) from
      AddMonoidHom.ext (Fibre.proj_act n f), ← AddSubgroup.map_map]
    have d := (B.inside τ).proj n hn
    exact d.map _⟩
  have r := B'.le_of_forall ins all ⟨x, hx, rfl⟩
  rcases le_total (τ + a) 0 with c | c
  · rwa [max_eq_right c, B'.nonpos le_rfl, ← B'.nonpos c] at r
  · rwa [max_eq_left c] at r

end ShtukaTheory.Shtuka.Loc
