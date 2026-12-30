import Gln.GaussianModel.LanglandsGroup.PrimeDivisors.EvenDivisors
import Gln.GaussianModel.Foundations.Motives.GaloisCurves.HeightPreservingCopies
import Gln.GaussianModel.Foundations.Motives.GaloisCurves.ArithmeticCurve
import Gln.GaussianModel.MaassForms.RichFields.Subfield
import Gln.GaussianModel.MaassForms.TwoLegs.FixedLeg.ConstantOnOrbits

namespace LanglandsGroupTheory.Primes
open GaussianFoundations GaussianFoundations.Galois GaussianFoundations.Integers GaussianFoundations.Places GaussianFoundations.Sheaf GaussianFoundations.Graphs Lin.Sub Filter Topology MeasureTheory Set
open GaussianFoundations.Motives.GaloisCurveConstruction (Span spans)

variable {L D : Lin} [World L] [Integers.Large L] [World D] {Θ : Integers.Theta L} {Z : Flow} {N : Cover Θ Z} {p : Nat.Primes}

theorem frequently_swaps (φ : Ext L D) (k : φ.Keeps) (sw : (Neutral : Class D).HasSwaps) : ∃ᶠ s in spans φ, (Neutral : Class s.P).HasSwaps :=
  frequently_iff.2 fun h => by
    obtain ⟨S, l, c, h⟩ := mem_countableGenerate_iff.1 h
    have := c.to_subtype
    choose r e using fun t : S => l t.2
    obtain ⟨f, m⟩ := countable_iff_exists_subset_range.1 (countable_range r)
    let T : ℕ ⊕ ℕ → Σ ι : {ι : Type // Finite ι}, D.Sub ι × L.Sub ι × L.Div :=
      Sum.elim (fun n => ⟨⟨Fin (f n).1.1, inferInstance⟩, (f n).1.2, (⊥ : L.Sub (Fin _)), 0⟩) fun n => ⟨⟨Unit, inferInstance⟩, (⊥ : D.Sub Unit), (f n).2⟩
    obtain ⟨g, onto⟩ := exists_surjective_nat (ℕ ⊕ ℕ)
    have (n : ℕ) : Finite (T (g n)).1 := (T (g n)).1.2
    obtain ⟨P, _, i, j, swaps, -, kj, H⟩ := Integers.Large.copy φ k.slopes sw (fun n => (T (g n)).2.2.1) (fun n => (T (g n)).2.2.2) fun n => (T (g n)).2.1
    replace H := (onto.forall (p := fun x => haveI := (T x).1.2; (∃ Z, i Z = (T x).2.1) ∧ (∃ Z, i Z = φ (T x).2.2.1 ∧ j Z = (T x).2.2.1) ∧
      ∃ U, i.div U = φ.div (T x).2.2.2 ∧ j.div U = (T x).2.2.2)).2 H
    refine ⟨⟨P, i, j, kj⟩, h fun t k => (e ⟨t, k⟩).subset ?_, swaps⟩
    obtain ⟨n, e⟩ := m ⟨⟨t, k⟩, rfl⟩
    rw [← e]; exact ⟨(H (.inl n)).1, (H (.inr n)).2⟩

theorem arith [Sheaves D] [Places D] (R : Realisation N D) [MovingDivisors R.curve] [Graphs R.curve] [GraphBoxes R.curve] : Crossings.Arith R.curve :=
  have := (Join.weilBound ℚ).zeta
  Crossings.arith ⟨R.base_box.imp fun _ h a b p q l k => (SameBoxes.out R zero_le_one p q).trans (h a b p q l k),
    (eventually_prime (exists_of_likely (Motives.GaloisCurveConstruction.likely_hasLength R))).mono fun _ h p => (h p).imp fun _ h => ⟨_, 1, h, by simp⟩⟩

variable [Sheaves L] [Places L]

theorem exists_isEven [Sheaves D] [Places D] (R : Realisation N D) {v} (l : Z.HasLength (R.curve.stab v) (Real.log p)) :
    ∃ J, IsEven N.field.toClass (Translates N.field.toClass (N.act · ·)) p
      {u | Z.pos u = Real.log p → u ∈ Cross.classes (R.curve.stab v) (Real.log p)} J := by
  have := arith R
  have := (isEven_ord R.curve l).eventually (l := spans R.ext) (Q := Span.algebraic R) (O' := fun s => Translates (s.algebraic R) (R.curve.tr · ·))
    (fun ⟨I, m, T⟩ => by
      choose κ _ X f x b e using m
      filter_upwards [eventually_countable_forall.2 fun n => Motives.GaloisCurveConstruction.eventually_algebraic R (x n)] with s h
      exact ⟨I, fun n => ⟨_, _, _, _, h n, b n, e n⟩, T⟩)
    fun B m => ⟨.id D, ⟨(⟨·, rfl⟩), by simp⟩, fun n => (Motives.GaloisCurveConstruction.eventually_algebraic R (m n).1).mono fun _ h => ⟨h, (m n).2⟩⟩
  obtain ⟨s, swaps, h⟩ := ((frequently_swaps R.ext R.keeps R.swaps).and_eventually this).exists
  let j := s.i.toFieldEmbedding.transfer s.j.toFieldEmbedding
  have rel {ι : Type} [Finite ι] {Y : D.Sub ι} {X} : s.Rel Y X → s.i.toFieldEmbedding.range Y ∧ j Y = X := by
    rintro ⟨A, rfl, rfl⟩; exact ⟨⟨A, trivial, rfl⟩, congrArg (s.j ·) (s.i.toFieldEmbedding.invOn_apply (X := A))⟩
  have mem ⦃ι : Type⦄ [Finite ι] ⦃Y : D.Sub ι⦄ : s.algebraic R Y → s.i.toFieldEmbedding.range Y ∧ N.field (j Y) := fun ⟨_, X, x, h⟩ => by
    have := rel (h 1)
    rw [R.curve.tr_one, N.act.one_apply x] at this
    exact ⟨this.1, this.2 ▸ x⟩
  have const : (constants s.P).image s.i.toFieldEmbedding ≤ s.i.toFieldEmbedding.range ⊓ constants D := by
    rintro ι _ _ ⟨X, n, rfl⟩; exact ⟨⟨X, trivial, rfl⟩, s.i.neutral_iff.2 n⟩
  obtain ⟨J, i⟩ := exists_image (j := j) (by
      rintro ι _ _ ⟨X, -, rfl⟩ b
      replace b := s.i.bdl_iff.1 b
      erw [(rel ⟨X, rfl, rfl⟩).2]; exact ⟨s.j.bdl_iff.2 b, (s.j.ht_eq b).trans (s.i.ht_eq b).symm⟩)
    (((hasPackings le_rfl).image _).mono const) (((SubField.Swaps.of_hasSwaps (k := constants s.P) swaps).image _).mono const le_rfl) h.1
    fun _ l => (h.isOver l).mono fun _ _ _ m => (mem m).1
  refine ⟨J, h.map i mem fun {A} ⟨m, t⟩ => ?_⟩
  have ⟨_, X, x, h⟩ := m
  simp only [t] at h
  exact ⟨fun u => (rel (h u)).1, (mem m).2, fun u => by simp only [(rel (h _)).2, N.act.one_apply x]⟩

end LanglandsGroupTheory.Primes
