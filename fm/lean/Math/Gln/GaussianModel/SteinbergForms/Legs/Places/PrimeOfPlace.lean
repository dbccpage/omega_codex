import Gln.GaussianModel.SteinbergForms.Legs.Places.AlgebraicIntegerPrimes
import Gln.GaussianModel.RankTwo.BaseField.Existence.NumberFieldCodesDefs
import Gln.GaussianModel.Foundations.Motives.Reductions.Main
import Gln.GaussianModel.Foundations.Motives.Reductions.TypicalPlaces
import Gln.GaussianModel.Foundations.Motives.NumberFields.Cover.FrobeniusClasses

noncomputable section
namespace SteinbergForms.Legs
open GaussianFoundations GaussianFoundations.Motives GaussianFoundations.Integers GaussianFoundations.Places GaussianFoundations.Sheaf Maass Maass.Adic NumberField Filter Topology MeasureTheory
open GaussianFoundations.Motives.Fields GaussianFoundations.Motives.Fields.NumberFieldEmbedding
open Maass.Legs (primesAbove mem_primesAbove)
open NumberField.RingOfIntegers (mapRingHom)

variable {τ : Scale} {L : Lin} [World L] {W : AllFields τ L} {F K : Type} [Field F] [NumberField F] [Field K] [NumberField K] {P : Prime}

theorem Prime.part_le (P : Prime) (i : K →+* Qbar) (f : F →+* K) : W.part i (some (P.under i)) ≤ W.part (i.comp f) (some (P.under (i.comp f))) :=
  (Finset.single_le_sum (fun v _ => W.part_nonneg _ v) ((mem_placesAbove₂ f (v := some (P.under i))).2 rfl)).trans_eq (W.sum_part i f _)

variable [Sheaves L] [Places L] (G : RayClassTheory.Ground W) {x : PrimePlace L} {v : L.Place}

theorem eq_of_hasOrder {V s t} {i : F →+* Qbar} {𝔭 𝔮} (h : HasOrder v V s) (k : HasOrder v (W.part i (some 𝔮)) t) (l : V ≤ W.part i (some 𝔭)) (a : 0 < s)
    (b : 0 < t) : 𝔭 = 𝔮 := by_contra fun n =>
  ((h.inf k).le (.zero v) ((inf_le_inf_right _ l).trans (W.part_inf i (by simpa)).le)).not_gt (lt_min a b)

structure Prime.Selects (P : Prime) (x : PrimePlace L) : Prop where
  p_eq : P.p = x.1
  pos : 0 < order (G.Θ.primes.div x.1) x.2
  hasOrder (n) : HasOrder x.2 (W.splitting.part n (P.under (algebraMap _ Qbar))) (order (G.Θ.primes.div x.1) x.2)

theorem ae_selects (p) : ∀ᵐ v ∂placesOver G.Θ.primes p, ∃ P : Prime, P.Selects G (p, v) := by
  have ex n := W.splitting.ae_exists (n := n) (p := p) (s := primesAbove _ p) fun _ => mem_primesAbove
  simp only [← G.primes_eq] at ex
  filter_upwards [ae_order_pos _ p, ae_all_iff.2 ex, (placesOver_ac _ p).ae_le (ae_all_iff.2 fun n => ae_all_iff.2 fun 𝔭 : primesAbove (layer n) p =>
    ae_hasOrder (W.splitting.part_nonneg n 𝔭))] with v pos h k
  choose 𝔭 e using h
  have lift n : ∃ P : Prime, P.p = p ∧ P.under (algebraMap (layer n) Qbar) = 𝔭 n := by
    obtain ⟨𝔔, i, ⟨e⟩⟩ := Ideal.nonempty_primesOver (S := 𝓞 Qbar) (𝔭 n).1.asIdeal
    exact ⟨⟨p, 𝔔, by simpa [e] using mem_primesAbove.1 (𝔭 n).2⟩, rfl, IsDedekindDomain.HeightOneSpectrum.ext e.symm⟩
  choose Q q u using lift
  have same {m n} (l : m ≤ n) : (Q n).under (algebraMap (layer m) Qbar) = 𝔭 m := eq_of_hasOrder (k n (𝔭 n)) (k m (𝔭 m))
    (u n ▸ (Q n).part_le (algebraMap (layer n) Qbar) (IntermediateField.inclusion (layer_mono l)).toRingHom) (e n ▸ pos) (e m ▸ pos)
  let I : Ideal (𝓞 Qbar) := ⟨⟨⟨{x | ∀ᶠ n in hyperfilter ℕ, x ∈ (Q n).ideal}, fun a b => (Eventually.and a b).mono fun _ h => add_mem h.1 h.2⟩, by simp⟩,
    fun c _ a => Eventually.mono a fun _ => Ideal.mul_mem_left _ c⟩
  have : I.IsPrime := ⟨(Ideal.ne_top_iff_one _).2 fun h => let ⟨n, h⟩ := Eventually.exists h; (Q n).isPrime.one_notMem h,
    fun h => Ultrafilter.eventually_or.1 (Eventually.mono h fun n => (Q n).isPrime.mem_or_mem)⟩
  refine ⟨⟨p, I, Eventually.of_forall fun n => q n ▸ (Q n).mem⟩, rfl, pos, fun m => ?_⟩
  convert (k m (𝔭 m)).congr (e m).symm
  ext x
  exact (eventually_congr (((eventually_ge_atTop m).filter_mono Nat.hyperfilter_le_atTop).mono fun n l => by rw [← same l]; rfl)).trans eventually_const

theorem likely_selects : ∀ᶠ x in likely G.Θ.primes, ∃ P : Prime, P.Selects G x := likely_of_ae (.of_forall (ae_selects G))

theorem likely_large {Q : Prime → Prop} (h : ∀ᶠ P in Prime.large, Q P) : ∀ᶠ x in likely G.Θ.primes, ∀ P : Prime, P.Selects G x → Q P :=
  likely_of_ae ((eventually_comap.1 h).mono fun _ h => .of_forall fun _ P s => h P s.p_eq)

theorem exists_factor (i : F →+* Qbar) : ∃ (n : ℕ) (f : F →+* layer n), (algebraMap _ Qbar).comp f = i := (Fields.NumberFieldEmbedding.eventually_factors i).exists

variable {G} in
theorem Prime.Selects.under_eq (s : P.Selects G x) {i : F →+* Qbar} {𝔮 t} (k : HasOrder x.2 (W.part i (some 𝔮)) t) (p : 0 < t) : P.under i = 𝔮 := by
  obtain ⟨n, f, rfl⟩ := exists_factor i
  exact eq_of_hasOrder (s.hasOrder n) k (P.part_le _ f) s.pos p

theorem ae_under_eq (i : F →+* Qbar) : ∀ᵐ v : L.Place, ∀ 𝔮, 0 < order (RayClassTheory.primeDiv W i 𝔮) v → ∀ (P : Prime) p, P.Selects G (p, v) → P.under i = 𝔮 :=
  have := Maass.Legs.countable_place (F := F)
  ae_all_iff.2 fun 𝔮 => (ae_hasOrder ((W.wide i).div_nonneg (some 𝔮))).mono fun _ h p _ _ s =>
    s.under_eq (h.smul (weight_cast_pos _).le) (mul_pos (weight_cast_pos _) p)

theorem likely_under (i : F →+* Qbar) : ∀ᶠ x in likely G.Θ.primes, ∀ P : Prime, P.Selects G x →
    Maass.Legs.Selects G.Θ.primes (RayClassTheory.primeDiv W i) x.1 x.2 (P.under i) := likely_of_ae <| (G.factors i).ae_selects.mono fun p h => by
  filter_upwards [h, (placesOver_ac _ p).ae_le (ae_under_eq G i)] with v ⟨𝔮, s⟩ k P t using k 𝔮 s.pos P p t ▸ s

theorem likely_cls {θ : Classes W.splitting.toPrimeDivisors (.prod GalQ)} (s : W.splitting.Selects θ) (a : Qbar) :
    ∀ᶠ x in likely G.Θ.primes, ∀ P : Prime, P.Selects G x → ∀ σ, P.IsFrob σ → Flow.snd GalQ (θ.cls x) a = σ a := by
  obtain ⟨n, m⟩ := Fields.exists_mem_layer a
  have := Maass.Legs.countable_place (F := layer n)
  refine likely_of_ae ?_
  filter_upwards [s.above n, eventually_comap.1 (Prime.eventually_eq (layer n))] with p h k
  simp only [← G.same] at h
  filter_upwards [(congrArg (fun D => ae (placesOver D p)) G.primes_eq).le h,
    (placesOver_ac _ p).ae_le (ae_all_iff.2 fun 𝔭 => ae_hasOrder (W.splitting.part_nonneg n 𝔭))] with v ⟨𝔭, f, l⟩ o P t σ g
  obtain rfl := t.under_eq (o 𝔭) (t.pos.trans_le l)
  refine RingHom.congr_fun (k P t.p_eq (turn _ (algebraMap ..)) (turn σ (algebraMap ..)) fun y => ?_) ⟨a, m⟩
  have e := (P.mem_under _).1 (f.sub_mem y)
  rw [map_sub, map_pow] at e
  have := sub_mem e (g (mapRingHom (algebraMap _ Qbar) y))
  rwa [t.p_eq, sub_sub_sub_cancel_right, show mapRingHom (algebraMap _ Qbar) (GalQ.res (layer n) _ • y) = _ from GalQ.res_smul ..] at this

variable {G}

theorem Prime.Selects.regular (s : P.Selects G x) : RegularPlace x.2 := (s.hasOrder 0).regular s.pos

theorem Congruent.redAt_eq [Locals L] {ι : Type} [Finite ι] {X Y : L.Sub ι} {Δ a : ℝ} (h : Congruent W P Δ X Y) (s : P.Selects G x) (p : 0 < a) (l : a ≤ Δ) :
    redAt x.2 (a * order (G.Θ.primes.div x.1) x.2) X = redAt x.2 _ Y := by
  obtain ⟨b, c, n, h⟩ := h
  have o := (s.hasOrder n).smul (p.le.trans l)
  generalize Δ • W.splitting.part n _ = V at h o
  have q := mul_pos p s.pos
  have e := (mul_distAt_eq_len o.effective b c).symm.trans_le (mul_nonpos_of_nonneg_of_nonpos ((Degrees.divisors L).degree_nonneg V o.effective) h)
  have key {X Y : L.Sub ι} (b : Bdl X) (c : Bdl Y) (h : len (sheaf X) (sheaf Y ⊔ (ideal V).pow ι) ≤ 0) :
      redAt x.2 (a * order (G.Θ.primes.div x.1) x.2) X ≤ redAt x.2 _ Y := by
    simpa [b, c, s.regular.imAt_ideal q o, twistAt_eq_bot q (mul_le_mul_of_nonneg_right l s.pos.le)] using
      (imAt x.2 (a * order (G.Θ.primes.div x.1) x.2)).mono (le_of_len_le (by simp) h)
  have := len_nonneg (F := sheaf X) (G := sheaf Y ⊔ (ideal V).pow ι) (by simp); have := len_nonneg (F := sheaf Y) (G := sheaf X ⊔ (ideal V).pow ι) (by simp)
  exact (key b c (by linarith)).antisymm (key c b (by linarith))

end SteinbergForms.Legs
