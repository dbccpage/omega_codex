import Gln.GaussianModel.Foundations.LargeExtensions.Roots.DirectImage
import Gln.GaussianModel.Foundations.LargeExtensions.Roots.FiniteHeight
import Gln.GaussianModel.Foundations.Galois.Label.IndependentProducts
import Gln.GaussianModel.Foundations.Galois.Defs

noncomputable section
namespace GaussianFoundations.Roots
open Lin.Sub Galois Set
variable {L Ω : Lin} [World L] [Tensor Ω] [Complete Ω] {ι G : Type} [Finite ι] [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [SecondCountableTopology G] {T : Set Site} {j : SitedFieldEmbedding L Ω} {N : SubField Ω}

def neutralSubfield (L : Lin) [World L] : SubField L := ⟨Neutral, closed_neutral, fun g _ => (neutral_perm g).2⟩

theorem rich_neutrals_of_hasSwaps (s : (Neutral : Class L).HasSwaps) : (neutralSubfield L).Rich := .of_hasSwaps (k := neutralSubfield L) World.exists_packing s le_rfl

variable (E : GalExt ((neutralSubfield L).image j) N G)

theorem rk_inf_conjugate [MeasurableSpace G] [BorelSpace G] {u} (n : E.NormalBasis u T) (f : E.NormalFacts u T) {Y : L.Sub Unit}
    {B : Ω.Sub Unit} (y : Bdl Y) (oY : On Tᶜ Y) (m : N B) (oB : On Tᶜ B) (a b : G) : rk (j Y ⊓ E b B) ≤ rk (j Y ⊓ E a B) := by
  have on {B : Ω.Sub Unit} {S} (m : N B) (o : On S B) t : On S (E t B) :=
    let ⟨R, l, c, h⟩ := o; ⟨R, l, c, fun g k => by rw [← (E t).map_perm g m, h g k]⟩
  have im {B : Ω.Sub Unit} (m : N B) (o : On Tᶜ B) : ∃ C, Neutral C ∧ u.HasIntegral (E · B) (j C) :=
    let ⟨C, c, h⟩ := f.direct_image m o
    ⟨C, c, (Label.hasIntegral_of_continuous (E.continuous m) n.on (on m o)).1, h.symm⟩
  have level {B : Ω.Sub Unit} (m : N B) (o : On Tᶜ B) {p q} (p0 : 0 ≤ p) (l : p < q) (q1 : q ≤ 1) :
      ∃ s ∈ Ioo p q, ∃ Z, Bdl Z ∧ j Z = u {t | s < rk (j Y ⊓ E t B)} := by
    obtain ⟨C, c, h⟩ := im m o
    obtain ⟨R, r, oY', oB'⟩ := Site.exists_large ((eventually_on Y).and (eventually_on B))
    exact exists_finiteHeight_event (R := Tᶜ ∩ R) (by simpa using (Label.hasIntegral_on n.on (j.on oY)).inf h) (Bdl.inf y c.1) n.countable
      (r.mono inter_subset_right) (by grind) n.on (fun t => (On _).inf (j.on (On.inter oY oY')) (on m (On.inter o oB') t)) p0 l q1
  let r t := rk (j Y ⊓ E t B)
  have cr : Continuous r := by have := E.continuous m; fun_prop
  change r b ≤ r a
  refine le_of_forall_pos_le_add fun ε p => not_lt.1 fun l => ?_
  have a0 : 0 ≤ r a := rk_nonneg _; have b1 : r b ≤ 1 := rk_le_one _
  obtain ⟨s, hs, Z, z, eZ⟩ := level m oB (p := r a + ε) (by positivity) l b1
  choose s' hs' Z' z' eZ' using fun g : G => level (E.mem g⁻¹ m) (on m oB _) a0 (q := r a + ε / 2) (by linarith) (by linarith)
  simp only [← E.mul_apply _ _ m] at eZ'
  let O g := {x : G | dist (E (g⁻¹ * x) B) B < ε / 2}
  have op g : IsOpen (O g) := isOpen_lt (((E.continuous m).comp (continuous_const_mul _)).dist continuous_const) continuous_const
  obtain ⟨F, cover⟩ := isCompact_univ.elim_finite_subcover O op fun g _ => mem_iUnion.2 ⟨g, by simpa [O, E.one_apply m]⟩
  obtain ⟨π, d⟩ := Site.exists_disjoint n.countable n.countable
  have off V : On Tᶜ (perm π (u V)) := On.compl (On.image (n.on V) π) d
  have i V V' : Indep (u V) (u.image (perm π) V') := ⟨T, n.on V, off V'⟩
  have cocycle {V} (v : MeasurableSet V) : ∃ C, Neutral C ∧ j C = u.prod _ i {p | p.2 * p.1⁻¹ ∈ V} :=
    (im (N.perm_mem π (n.mem V)) (off V)).imp fun C h => ⟨h.1, h.2.unique (u.hasIntegral_prod _ i (v.preimage (by fun_prop))) fun t => by
      rw [(E t).map_perm _ (n.mem V), n.normal t v]; rfl⟩
  have fst := u.prod_fst _ i (m := measurable_fst); have snd := u.prod_snd _ i (m := measurable_snd)
  generalize u.prod _ i = w at cocycle fst snd
  have mO g : MeasurableSet {p : G × G | p.2 * p.1⁻¹ ∈ O g} := (op g).measurableSet.preimage (by fun_prop)
  have cuts g : ∃ c : Cut L, j c.E = w {p | p.2 * p.1⁻¹ ∈ O g} ∧ j c.E' = w {p | p.2 * p.1⁻¹ ∈ O g}ᶜ := by
    obtain ⟨C, c, e⟩ := cocycle (op g).measurableSet; obtain ⟨C', c', e'⟩ := cocycle (op g).measurableSet.compl
    have h : IsCompl (j C) (j C') := e ▸ e' ▸ w.isCompl (mO g)
    exact ⟨⟨C, C', .of_eq (j.eq_iff.1 (by simp [h.inf_eq_bot])) (j.eq_iff.1 (by simp [h.sup_eq_top])), c, c'⟩, e, e'⟩
  choose c e e' using cuts
  have splits g {X : L.Sub Unit} {W} (h : j X = w W) : (c g).Splits X := j.le_iff.1 <| by
    simpa only [Cut.part, Cut.symm, Hom.map_sup, Hom.map_inf, Lax.map_pow, e, e', h] using Label.inv_iff.1 (w.in_inv W) _ (mO g)
  have none {R : L.Sub Unit} {V x} (k : Neutral R) (v : IsOpen V) (h : x ∈ V) (l : j R ≤ u Vᶜ) : R = ⊥ := by
    have k := E.fixed_iff.1 (⟨R, k, rfl⟩ : (neutralSubfield L).image j (j R))
    refine j.eq_iff.1 ((eq_bot_of_translates (u := u) v h fun t => ?_).trans j.map_bot.symm)
    rw [← n.normal t v.measurableSet.compl, ← k.2 t]; exact (E t).mono k.1 (n.mem _) l
  have v : IsOpen {t | s < r t} := isOpen_lt continuous_const cr
  have v' g : MeasurableSet {t | s' g < r (g⁻¹ * t)} := measurableSet_lt measurable_const (by fun_prop)
  have wZ : j Z = w (Prod.fst ⁻¹' {t | s < r t}) := by rw [eZ, ← fst]; exact w.map_apply v.measurableSet
  obtain ⟨g, R, k, l, ne⟩ := exists_neutral_le (T := T) (c := c) (F := F) (Y := fun g => perm π (Z' g)) z
    (fun h => by
      have t := (u.isCompl v.measurableSet).sup_eq_top
      rw [← eZ, h] at t
      simpa using congrArg rk (none Neutral.top v (x := b) hs.2 (by simpa using t)))
    (j.on_iff.1 (eZ ▸ n.on _)) (by simpa using z') (fun g => j.on_iff.1 (by rw [j.map_perm, eZ']; exact off _)) (splits · wZ)
    (fun g k => splits g (e' k))
    (by
      have h (F : Finset G) : j (F.inf fun g => (c g).E') = w (⋂ g ∈ F, {p | p.2 * p.1⁻¹ ∈ O g}ᶜ) := by
        classical induction F using Finset.induction with
        | empty => simp
        | insert g F _ ih =>
          rw [Finset.inf_insert, j.map_inf, ih, e', Finset.set_biInter_insert, w.inter (mO g).compl (F.measurableSet_biInter fun g _ => (mO g).compl)]
      rw [← j.eq_iff, h, j.map_bot, ← w.empty]; congr 1; ext p; simpa using cover (mem_univ _))
    fun g => j.le_iff.1 <| by
      rw [Cut.part, pow_unit, j.map_inf, wZ, e, ← w.inter (measurable_fst v.measurableSet) (mO g), j.map_perm, eZ', ← u.image_apply, ← snd, w.map_apply (v' g)]
      refine w.mono (measurable_snd (v' g)) fun ⟨t, x⟩ ⟨(h : s < r t), (k : dist _ B < _)⟩ => show s' g < r (g⁻¹ * x) from ?_
      rw [← (E t).dist_eq (E.mem _ m) m, ← E.mul_apply _ _ m, mul_assoc, inv_mul_cancel_right] at k
      have := neg_le_of_abs_le ((abs_rk_sub_le ..).trans (dist_inf_inf (j Y) (E (g⁻¹ * x) B) (j Y) (E t B)))
      rw [dist_self] at this; simp only [r] at *; linarith [hs.1, (hs' g).2]
  have o : IsOpen {t | r (g⁻¹ * t) < s' g} := isOpen_lt (by fun_prop) continuous_const
  refine ne ((perm π⁻¹).eq_iff.1 ((none ((neutral_perm π⁻¹).2 k) o (x := g * a) (by simpa using (hs' g).1) ?_).trans (by simp)))
  exact (j.mono ((perm π⁻¹).mono l)).trans (by rw [perm_inv_perm, eZ']; exact u.mono o.measurableSet.compl fun _ h => lt_asymm (α := ℝ) h)

theorem fixed_of_mem [Theory] [T2Space G] (s : (Neutral : Class L).HasSwaps) {X : L.Sub ι} (m : N (j X)) (g) : E g (j X) = j X := by
  borelize G
  have unit {X : L.Sub Unit} (m : N (j X)) : j X ≤ E g (j X) := by
    have := le_of_le_on_bundle (F := fun Y => rk (j Y ⊓ E 1 (j X))) (G := fun Y => rk (j Y ⊓ E g (j X))) (fun Y y => by
      obtain ⟨R, c, o, o'⟩ := Site.exists_large ((eventually_on Y).and (eventually_on (j X)))
      obtain ⟨u, T, d, n⟩ := (Theory.out Ω).exists_normal E ((rich_neutrals_of_hasSwaps s).image j) c
      exact rk_inf_conjugate E n ((Theory.out Ω).normalFacts ((rich_neutrals_of_hasSwaps s).image j) n) y (On.compl o d.symm) m (On.compl o' d.symm) ..)
      (by fun_prop) (by fun_prop) X
    exact inf_eq_left.1 (eq_of_le_of_rk_le inf_le_left (by simpa [E.one_apply m] using this))
  cases isEmpty_or_nonempty ι
  · ext x; simp [Subsingleton.elim x 0]
  obtain ⟨R, c, o, o'⟩ := Site.exists_large ((eventually_on (j X)).and (eventually_on (E g (j X))))
  obtain ⟨Φ, p, b, h, off⟩ := exists_fresh_packing L ι c
  obtain ⟨k, e⟩ := E.fixed_iff.1 (⟨Φ, ⟨b, h⟩, rfl⟩ : (neutralSubfield L).image j (j Φ))
  have p := p.hom j.toHom
  refine (eq_of_le_of_rk_le ((p.packs.pack_le_iff (Indep.base ⟨R, o, j.on off⟩) (Indep.base ⟨R, o', j.on off⟩) p.base_ne_bot).1 ?_) ((E g).rk_eq m).le).symm
  have := unit (X := pack Φ X) (by rw [Hom.map_pack]; exact N.pack k m)
  rwa [Hom.map_pack, pack, (E g).map_map _ (N.inf k (N.comap m)), (E g).map_inf k (N.comap m), (E g).map_comap _ m, e] at this

end GaussianFoundations.Roots
