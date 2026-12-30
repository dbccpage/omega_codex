import Gln.Motives.AbelianVarieties.Shtukas.FixedLattice.Defs
import Gln.Motives.AbelianVarieties.Shtukas.Noise.IntegralMaps
import Gln.Motives.AbelianVarieties.Shtukas.Shtuka.Vectors
import Gln.Motives.AbelianVarieties.Shtukas.Shtuka.GaloisLevels
import Gln.Motives.AbelianVarieties.Shtukas.Basic.AlmostAllPlaces

noncomputable section
set_option linter.unusedSectionVars false
namespace ShtukaTheory.Speed
open Filter Module TensorProduct Fibre Shtuka

variable {I : Index} {R O M : Type} [CommRing R] [Adic R] [Ring O] [Algebra R O] [AddCommGroup M] [Module R M]
  [Free R M] [Module.Finite R M] {W : HeightedPlaceSystem} {V : I → GalRep R O} {tr : O →ₗ[R] R} {d : I → O →ₗ[R] O} {w : ℕ}
  {s Δ : I → ℝ} {Y : I → W.Boxes R M} {p : I → ℕ} {a : ℝ} {v : I → AlgebraicPrime} {σ : I → GalQ} {ω : I → W.Place}

theorem frequently_anchored (W : HeightedPlaceSystem) (h : Small V tr) (hp : Good V fun i => (v i).p)
    (hv : ∀ᶠ i in I.𝒰, (v i).frob ∈ (V i).G) : ∃ᶠ ω in I.nearly fun i => W.above (v i).p, ∃ σ, Anchored W V v σ ω := by
  choose g e using fun i => (v i).exists_smul_base
  let u (i) : Spot := ⟨(v i).p, g i⟩
  have o : ∀ᶠ i in I.𝒰, IsOpen ((V i).G : Set GalQ) := .of_forall fun i => (V i).isOpen_G
  have := W.neBot_anchored (v := u) o hp.prime
  obtain ⟨C, hC⟩ := h.degree
  refine ((W.nearly_anchored o u).frequently.filter_mono (W.nearly_anchored_le_above hC u)).mono fun ω k =>
    ⟨fun i => W.mover (u i) (ω i), hp, hv, k.mono fun _ => And.right, k.mono fun i k => ?_⟩
  rw [Preworld.prime_eq_mover_smul k.1, Spot.pri, e]

theorem anchored_frob (h : Anchored W V v σ ω) : ∀ᶠ i in I.𝒰,
    W.char (ω i) = (v i).p ∧ W.frob (ω i) ∈ (V i).G ∧ (V i).ρ (W.frob (ω i)) = (V i).conj (σ i) ((V i).ρ (v i).frob) := by
  filter_upwards [h.prime, h.notMem, h.mem, h.frob, h.pri] with i using (V i).anchored_frob

theorem anchored_good (h : Anchored W V v σ ω) : GoodPlace W V ω :=
  ⟨h.toGood.of_eq ((anchored_frob h).mono fun _ => And.left), (anchored_frob h).mono fun _ e => e.2.1⟩

variable [StateTheory] [ElementFunctorNoiseTheory] [HeightAverageLaws] [W.HasShtukas]

theorem dagger (h : HasWeight V tr d w) (hs : ∀ i, 0 < s i) (hY : W.LowLattice Y s) :
    (W.generic I).Bdd (tensor W V s Y) (tensor W V s Y) (fun i => (d i).rTensor M) 0 := by
  have := h.small.free; have := h.small.finite
  have f := HeightedPlaceSystem.HasShtukas.facts h.small hs hY
  have st := standard_self hs
  refine f.into f.low st (AtLarge.atWindow (.of_forall fun p hp ad => ?_))
  filter_upwards [f.right p s hp ad.negligible st.sizeLE, nearly_isLattice f.low hs st p, nearly_isLattice hY hs st p,
    nearly_char_eq W p] with ω r l l' ch deg
  replace r := r deg
  obtain ⟨C, hC⟩ := h.frob
  let F i := (V i).ρ (W.frob (ω i))
  have mul : ∀ᶠ i in I.𝒰, F i * d i (F i) = (p i : O) ^ w := by
    filter_upwards [hC, ch, deg, hp.prime, hp.notMem, (tendsto_of_admissible ad).eventually_ge_atTop C] with i k e g a b c
    rw [← e] at a b c ⊢
    have := k (W.pri (ω i))
    rw [place_p, (V i).place_mem a b, (V i).place_eq a b g] at this
    exact (this a c b g).1
  have hm : I.IntSize (fun i => p i ^ w) 0 := Index.Negligible.intSize (by simpa using ad.negligible.pow w)
    (hp.prime.mono fun i a => pow_ne_zero _ (by simpa using a.ne_zero))
  have inv (y) : (W.fibre I ω s).act (fun i => (LinearMap.mulRight R (d i (F i))).rTensor M)
      ((W.fibre I ω s).act (fun i => (LinearMap.mulRight R (F i)).rTensor M) y) = (fun i => (p i : ℤ) ^ w) • y := by
    rw [act_act, Fibre.smul_def]
    refine DFunLike.congr_fun (act_congr (mul.mono fun i e => TensorProduct.ext' fun z y => ?_)) y
    change (z * F i * d i (F i)) ⊗ₜ[R] y = (p i : ℤ) ^ w • z ⊗ₜ[R] y
    rw [mul_assoc, e, smul_tmul', zsmul_eq_mul']; simp
  have onto := ((l.inside 1).map l r).eq_of_le_of_hdim_le (l.inside 1) (by rintro _ ⟨y, k, rfl⟩; simpa using r.mem l l k)
    ((l.inside 1).hdim_map_eq_of_injOn l r fun y _ z => ElementFunctorNoiseTheory.eq_zero hm (by rw [← inv, z, map_zero])).ge
  have b := l.bdd_of_ball l (f := fun i => (LinearMap.mulRight R (d i (F i))).rTensor M) (a := 0) one_pos fun y k => by
    obtain ⟨z, hz, rfl⟩ := onto.ge k
    exact (inv z).symm ▸ l.smul_mem hm.int_sizeLE hz
  refine ((((W.generic_finer _).bdd f.trace).comp b l l l').of_eq (h.adjoint.mono fun i e => ?_)).mono (by simp)
  exact TensorProduct.ext' fun z y => by simp [e, F]

theorem frob_bdd (h : HasWeight V tr d w) (hs : ∀ i, 0 < s i) (hY : W.LowLattice Y s) (hp : Good V p)
    (ha : I.SizeLE (fun i => p i) a) (hΔ : I.HasSize (Δ / s) 0) : HoldsAtPlacesOverPrimeSequence W V p fun ω =>
      (W.fibre I ω Δ).Bdd Y (tensor W V s Y) (fun i => TensorProduct.mk R O M ((V i).ρ (W.frob (ω i)))) (w / 2 * a) ∧
      (W.fibre I ω Δ).Bdd Y (tensor W V s Y) (fun i => TensorProduct.mk R O M (d i ((V i).ρ (W.frob (ω i))))) (w / 2 * a) := by
  have := h.small.free; have := h.small.finite
  have f := HeightedPlaceSystem.HasShtukas.facts h.small hs hY
  filter_upwards [f.frob (θ := w / 2) hp ha (by positivity) hΔ.sizeLE
    (h.frob.imp fun C e => e.mono fun i e v a b c d => (e v a b c d).2), nearly_isLattice f.low hs hΔ p,
    nearly_isLattice hY hs hΔ p, f.tfae hp hΔ] with ω b l l' t deg
  replace b := (t (fun i => (V i).ρ (W.frob (ω i))) (w / 2 * a) _ (.head _) _ (.tail _ (.tail _ (.tail _ (.head _))))).2 (b deg)
  exact ⟨b, (((W.generic_finer _).bdd (dagger h hs hY)).comp b l' l l).cast (fun _ _ => rfl) (by simp)⟩

end ShtukaTheory.Speed
