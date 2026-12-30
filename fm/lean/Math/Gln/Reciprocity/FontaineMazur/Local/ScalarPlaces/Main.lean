import Gln.Reciprocity.FontaineMazur.Local.ScalarPlaces.DivisorRay
import Gln.Reciprocity.FontaineMazur.Local.ScalarPlaces.IdealExistence
import Gln.Reciprocity.FontaineMazur.Local.ScalarPlaces.DescendingIdeals
import Gln.Reciprocity.FontaineMazur.Local.ScalarPlaces.Descent
import Gln.Reciprocity.FontaineMazur.Local.ScalarPlaces.RayExtension
import Gln.Reciprocity.FontaineMazur.Local.Kernel.Germs
import Gln.Reciprocity.FontaineMazur.Extension.BaseChange.Curve
import Gln.Reciprocity.FontaineMazur.Extension.Scalars

noncomputable section

open MetricLattice Topology
open Filter hiding map_sup map_inf map_top map_bot

namespace FontaineMazurTheory.Local.NewPlaces

open Cover Kernel Kernel.Value

variable {Λ Λ' Λ'' : DepthSpace} {G : Ground Λ} {G' : Ground Λ'} {G'' : Ground Λ''} {φ : DepthHom Λ Λ'} {ψ : DepthHom Λ' Λ''}
  {P : PrimeDepths Λ}

namespace Divisible

variable {K : Type} [Group K] [SheetGroup K] {law : FrobeniusLaw K} {V : Cover.Places P law} {Q : Form K} {f g : Pt K → ℝ}
  {e : G.Extension G' φ}

variable (K) in
theorem exists_cofinal : ∃ χ : ℕ → Pt K → ℝ, (∀ n, Off (χ n) ∧ IsTest (χ n)) ∧ ∀ f, Off f → ∃ n, f ≤ χ n := by
  let b (n : ℕ) (x : Pt K) : ℝ := max 0 (min (n - dist x 1) (n * dist x 1 - 1))
  have off n : Off (b n) := by
    refine off_of_eventually ⟨fun _ => le_max_left .., by fun_prop, .intro (isCompact_closedBall 1 n) fun x hx => ?_⟩ ?_
    · exact max_eq_left (min_le_of_left_le (sub_nonpos.2 (not_le.1 hx).le))
    · have : ContinuousAt (fun x : Pt K => n * dist x 1 - 1) 1 := by fun_prop
      exact (this.eventually_le_const (u := 0) (by simp)).mono fun _ h => max_eq_left (min_le_of_right_le h)
  choose χ test hχ one using fun n => Germs.exists_cover (off n)
  refine ⟨fun n => (n : ℝ) • χ n, fun n => ⟨off_smul (hχ n) n.cast_nonneg, (test n).1.smul _⟩, fun f hf => ?_⟩
  obtain ⟨C, hC⟩ := hf.continuous.bddAbove_range_of_hasCompactSupport hf.hasCompactSupport
  obtain ⟨R, hR⟩ := hf.hasCompactSupport.isBounded.subset_closedBall 1
  obtain ⟨r, pos, hr⟩ := Metric.eventually_nhds_iff.1 (eventually_zero hf.2)
  obtain ⟨n, hn⟩ := exists_nat_gt (max C (max R (1 / r)))
  simp only [max_lt_iff, div_lt_iff₀ pos] at hn
  refine ⟨n, fun x => ?_⟩
  by_cases zero : f x = 0
  · exact zero.trans_le (mul_nonneg n.cast_nonneg ((hχ n).nonneg x))
  have : 0 < b n x := lt_max_of_lt_right <| lt_min (sub_pos.2 ((hR (subset_tsupport _ zero)).trans_lt hn.2.1))
    (sub_pos.2 (hn.2.2.trans_le (mul_le_mul_of_nonneg_left (not_lt.1 fun h => zero (hr h)) n.cast_nonneg)))
  simpa [one n x (subset_tsupport _ this.ne')] using (hC ⟨x, rfl⟩).trans hn.1.le

theorem size_eq_of_le {κ} (k : IsKernel G V Q κ) (hf : Off f) (tf : IsTest f) (hg : Off g) (tg : IsTest g) (le : f ≤ g)
    (h : Q g 1 ≤ size (κ g)) : size (κ f) = Q f 1 := by
  have off := off_of_le hg (IsTestDivisor.sub ⟨tg, hg.nonneg⟩ ⟨tf, hf.nonneg⟩ le).isBump (sub_le_self _ hf.nonneg)
  have := congrArg size (k.map_add hf off)
  rw [add_sub_cancel, size_add] at this
  linarith [k.size_le hf tf, k.size_le off (tg.sub tf), form_sub Q tg tf 1]

variable (e V Q) in
def Holds (f : Pt K → ℝ) : Prop :=
  ∃ δ : Λ', 0 ≤ δ ∧ ∀ ε > 0, ∀ᶠ j in jets G V Q, (Q f 1 - ε) * j.dim ≤ contact δ (e.sub (j.S f)) (e.sub (j.S j.ξ))

theorem Holds.trans (h : Holds V Q e f) (e' : G'.Extension G'' ψ) : Holds V Q (e.trans e') f :=
  let ⟨δ, nonneg, h⟩ := h
  ⟨ψ δ, ψ.nonneg nonneg, by simpa only [Ground.Extension.trans_sub, BundleMap.contact_sub]⟩

theorem Holds.le_size (H : Holds V Q e f) (h : G.HasCurve V Q) (hf : Off f) {κ} (k : IsKernel G' (V.map φ) Q κ) : Q f 1 ≤ size (κ f) := by
  obtain ⟨δ, nonneg, H⟩ := H
  have := neBot_jets h
  refine le_of_forall_pos_le_add fun ε pos => ?_
  have near : ∀ᶠ j in jets G V Q, (size δ - size (δ ⊓ κ f) - ε / 2) * j.dim ≤ lengthMod δ (e.sub (j.S f)) (e.sub (j.S j.ξ)) := by
    rw [eventually_jets]
    filter_upwards [Germs.lengthMod_near k hf (half_pos pos)] with d near S curve
    filter_upwards [Germs.eventually_iff.1 (near (curve.baseChange e.toBaseChange))] with θ near ξ tame pos thin
    rw [Jet.dim, ← mul_div_assoc, div_le_iff₀' curve.pos]
    linarith [(abs_le.1 (near ξ tame thin pos δ nonneg)).1]
  obtain ⟨j, near, le, dim⟩ := (near.and ((H _ (half_pos pos)).and (jets_relVal hf))).exists
  rw [contact, e.relVal_sub, dim] at le
  nlinarith [j.dim_pos, size_mono (inf_le_right : δ ⊓ κ f ≤ _)]

variable [G.SplitPlaces] (h : G.HasCurve V Q) (hf : Off f)
include h hf

theorem holds_of_nonpos (le : lack G V Q f ≤ 0) : Holds V Q e f :=
  ⟨_, φ.nonneg (isValue h hf).nonneg, fun ε pos => (jets_le_contact h hf pos).mono fun j con => by
    rw [lack] at le
    rw [e.contact_sub]; nlinarith [j.dim_pos]⟩

theorem holds_of_le (tf : IsTest f) {I : Ideals G} {a b : I.Lat} {ω : Λ'} (ha : IsLimit (pairs G V Q 0 f) (lack G V Q f) a)
    (le : b ≤ a) (hb : OnNoFactor b) (size_eq : val b = -size ω) (apart : ∀ δ : Λ, 0 ≤ δ → φ δ ⊓ ω = 0)
    (length : ∀ {S T : G.Sub}, S.FinDeg → T.FinDeg → lengthMod ω (e.sub S) (e.sub T) = I.loss (I.add T b) S) : Holds V Q e f := by
  have disj := apart _ (isValue h hf).nonneg
  refine ⟨_, add_nonneg (Depth.nonneg_left disj) (Depth.nonneg_right disj), fun ε pos => ?_⟩
  filter_upwards [jets_le_contact h hf (half_pos pos), eventually_map.1 (ha.2 _ (half_pos pos)), jets_relVal hf,
    jets_finDeg ⟨tf, hf.nonneg⟩] with j old new dim fin
  have := remainder_le_add fin.1 fin.2 a b
  rw [remainder_eq fin.1 fin.2 hb, ← length fin.1 fin.2, lengthMod_eq, e.relVal_sub, relVal_of_ge le, ha.1, size_eq, lack, dim] at this
  simp only [zero_add, dim] at new
  rw [contact_add disj, e.contact_sub]; linarith

end Divisible

open Divisible

variable {ι : Type} [Countable ι] {K : ι → Type} [∀ i, Group (K i)] [∀ i, SheetGroup (K i)] {law : ∀ i, FrobeniusLaw (K i)}
  {V : ∀ i, Cover.Places P (law i)} {Q : ∀ i, Form (K i)}

theorem exists_holds [G.SplitPlaces] (desc : Descends G) (h : ∀ i, G.HasCurve (V i) (Q i)) {f : ∀ i, Pt (K i) → ℝ}
    (hf : ∀ i, Off (f i) ∧ IsTest (f i)) :
    ∃ (Λ' : DepthSpace) (G' : Ground Λ') (φ : DepthHom Λ Λ') (e : G.Extension G' φ), ∀ i, Holds (V i) (Q i) e (f i) := by
  let J := {i // 0 < lack G (V i) (Q i) (f i)}
  rcases isEmpty_or_nonempty J with none | some
  · obtain ⟨_, _, _, e, -⟩ := G.exists_extension_splitPlaces
    exact ⟨_, _, _, e, fun i => holds_of_nonpos (h i) (hf i).1 (not_lt.1 fun pos => none.false ⟨i, pos⟩)⟩
  obtain ⟨I, closed⟩ := (nonempty_ideals G).some.exists_isClosed
  have := closed.complete
  choose a ha using fun i : J => exists_ray I (h i) (hf i).1 (hf i).2 i.2
  obtain ⟨b, below⟩ := closed.exists_ray_le a
  obtain ⟨_, _, φ, e, ω, one, apart, length⟩ := b.exists_extension desc closed
  refine ⟨_, _, _, e, fun i => (le_or_gt _ 0).elim (holds_of_nonpos (h i) (hf i).1) fun pos => ?_⟩
  obtain ⟨s, hs, le⟩ := below ⟨i, pos⟩ _ pos.le
  exact holds_of_le (h i) (hf i).1 (hf i).2 (ω := s • ω) (ha ⟨i, pos⟩) le (b.rename_eq hs) (by simp [b.val_eq hs, one])
    (fun δ h => by simpa using Depth.smul_inf_smul_eq_zero (apart δ h) zero_le_one hs) (length hs)

theorem exists_extension (h : ∀ i, G.HasCurve (V i) (Q i)) :
    ∃ (Λ' : DepthSpace) (G' : Ground Λ') (φ : DepthHom Λ Λ') (_ : G.Extension G' φ), G'.SplitPlaces ∧
      ∀ i κ, IsKernel G' ((V i).map φ) (Q i) κ → ∀ f, Off f → IsTest f → size (κ f) = Q i f 1 := by
  obtain ⟨_, G₁, _, e₁, split, desc⟩ := exists_descends G
  choose χ hχ cofinal using fun i => exists_cofinal (K i)
  obtain ⟨_, G₂, _, e₂, holds⟩ := exists_holds (K := fun p : ι × ℕ => K p.1) desc (fun p => (h p.1).extension e₁) fun p => hχ p.1 p.2
  obtain ⟨_, G₃, _, e₃, split, -⟩ := G₂.exists_extension_splitPlaces
  refine ⟨_, G₃, _, e₁.trans (e₂.trans e₃), split, fun i κ k f hf tf => ?_⟩
  obtain ⟨n, le⟩ := cofinal i f hf
  exact size_eq_of_le k hf tf (hχ i n).1 (hχ i n).2 le (((holds (i, n)).trans e₃).le_size ((h i).extension e₁) (hχ i n).1 k)

end FontaineMazurTheory.Local.NewPlaces
