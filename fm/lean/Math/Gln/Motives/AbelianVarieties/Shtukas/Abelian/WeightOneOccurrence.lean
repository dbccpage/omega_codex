import Gln.Motives.Shtukas.AbelianVarieties.Statement.Hypotheses
import Gln.Motives.AbelianVarieties.Shtukas.Abelian.Curves.Main
import Gln.Motives.AbelianVarieties.Shtukas.Abelian.Vectors.Traces
import Gln.Motives.AbelianVarieties.Shtukas.Abelian.FixedLattice.Main
import Gln.Motives.AbelianVarieties.Shtukas.Abelian.Order.Main
import Gln.Motives.AbelianVarieties.Shtukas.Abelian.Twist.Main

namespace ShtukaTheory.Abelian

structure Works [ElementFunctorNoiseTheory] (W : HeightedPlaceSystem) : Prop where
  shtukas : W.HasShtukas
  speed : W.HasSpeed
  theta : Theta.Theorem W
  corollary : Theta.Corollary W
  gluing : Gluing.Theorem W
  entries : Gluing.Entries W

theorem occurs_of_data [Chebotarev] [StateTheory] [ElementFunctorNoiseTheory] [HeightAverageLaws] {M : Moduli 2} {V : WeightOne 2} {e}
    (D : Reference.Data M V e) (le : M.p₁ D.dim_pos ≤ D.v₁.p) (pairing : M.Pairing) (curves : M.HasCurves) (N : Hodge 2)
    (con : V.Connected) (world : ∀ m : ℕ → Positive.Motive, ∃ W, Works W ∧ ∀ n, (m n).IsPositive W) : V.Occurs := by
  have := curves.germs
  have : Nonempty D.primes := by
    obtain ⟨x, h, pos⟩ := (D.many.and_eventually (Filter.eventually_gt_atTop 0)).exists
    obtain ⟨p, hp⟩ := Finset.card_pos.1 (Nat.cast_pos.1 ((Real.sqrt_pos.2 (Nat.cast_pos.2 pos)).trans_le h))
    classical exact ⟨p, (Finset.mem_filter.1 hp).2⟩
  obtain ⟨f, hf⟩ := exists_surjective_nat D.primes
  obtain ⟨W, ⟨_, _, _, _, _, _⟩, pos⟩ := world fun n => Fixed.motive D (f n)
  have pos : ∀ a, (Fixed.motive D a).IsPositive W := hf.forall.2 pos
  exact (Order.glued D W fun _ _ h => ⟨Fixed.fixed_of_positiveAt D pairing
    (fun a => Fixed.positiveAt (pos a) (D.isPrime a) (D.good a) (D.frob a)) h
    (Vectors.traces D (Order.Lifts.factors _ (M.basic D.dim_pos)) le h), Vectors.coacts D le h⟩).occurs N con

end ShtukaTheory.Abelian
