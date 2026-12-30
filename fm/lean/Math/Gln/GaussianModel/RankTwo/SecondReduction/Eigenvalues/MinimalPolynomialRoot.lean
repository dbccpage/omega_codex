import Gln.GaussianModel.RankTwo.SecondReduction.Eigenvalues.CommutingOperators
import Gln.GaussianModel.Foundations.Galois.NormalBasis.ConjugateSums
import Gln.GaussianModel.Foundations.Nullstellensatz.MeanField.Main
import Gln.GaussianModel.MaassForms.RichFields.CompleteLattice
import Gln.GaussianModel.MaassForms.RichFields.Point

noncomputable section
namespace RankTwoForms.Eigen
open GaussianFoundations GaussianFoundations.Galois Maass Lin.Sub Equiv Topology GaussianFoundations.Nullstellensatz

variable {K L Ω : Lin} [Tensor K] [Tensor L] [Tensor Ω] {ι κ μ : Type} [Finite ι] [Finite κ] [Finite μ] {S T : Set Site}

theorem image_left_tens {a : L.Map ι κ} {X : L.Sub ι} {Z : L.Sub μ} (i : Indep a.graph Z) (j : Indep X Z) : (a.left μ).image (X.tens Z) = (a.image X).tens Z := by
  refine eq_of_le_of_rk_le (le_inf (((a.left μ).image_mono inf_le_left).trans (by simp))
    (Lin.Map.image_le_iff.2 (inf_le_right.trans (preserves_iff_le.1 (preserves_iff_rk.2 (rk_tens i).ge))))) ?_
  have e := (a.left μ).rk_exact (X.tens Z)
  have m : (Apart Z).HasMap a := i
  rw [tens_inf_left_ker, rk_tens j, rk_tens (j.inf_left (m.preimage (Class.bot _)))] at e
  rw [rk_tens (m.image j)]; linear_combination rk Z * a.rk_exact X - e

theorem eventually_disjoint (s : S.Countable) (t : T.Countable) : ∀ᶠ g in freshPerms ∅, Disjoint S ((g : Perm Site) '' T) :=
  eventually_freshPerms.2 ((Site.eventually_subset (s.union t)).mono fun _ _ _ _ _ => by grind)

structure Stable (i : SitedFieldEmbedding K L) (z : Galois.Point K Ω) where
  Mem {ι : Type} [Finite ι] : L.Sub ι → Ω.Sub ι → Prop
  image {ι κ : Type} [Finite ι] [Finite κ] {a : K.Map ι κ} {a' : Ω.Map ι κ} {A B X Y} : z a.graph = a'.graph → Mem A X → (i.onMap a).image A ≤ B →
    Y ≤ a'.image X → Mem B Y
  sup {ι : Type} [Finite ι] {A : L.Sub ι} {X Y} : Mem A X → Mem A Y → Mem A (X ⊔ Y)
  copy {ι : Type} [Finite ι] {A : L.Sub ι} {X} (g) : Mem A X → Mem (perm g A) (perm g X)

namespace Stable
variable {i : SitedFieldEmbedding K L} {z : Galois.Point K Ω} (P : Stable i z) {A : L.Sub ι} {X : Ω.Sub ι} {B : L.Sub κ} {Y : Ω.Sub κ}

theorem map (f : Mat ι κ) (h : P.Mem A X) (l : A.map f ≤ B) (k : Y ≤ X.map f) : P.Mem B Y :=
  P.image ((OpHom.ofSpec z.toSpec).ofMat f).2 h (by simpa) (by simpa)

variable (i z) in
def bound : Stable i z where
  Mem A X := ∀ Z, A ≤ i Z → X ≤ z Z
  image e h l k Z m := k.trans (Lin.Map.image_le_iff.2 ((h _ (by simpa using Lin.Map.image_le_iff.1 (l.trans m))).trans (z.preimage_le e Z)))
  sup h k Z l := sup_le (h Z l) (k Z l)
  copy g h Z l := by simpa using (perm g).mono (h (perm g⁻¹ Z) (by simpa using (perm g⁻¹).mono l))

def all {α : Sort*} (P : α → Stable i z) : Stable i z :=
  ⟨fun A X => ∀ a, (P a).Mem A X, fun e h l k a => (P a).image e (h a) l k, fun h k a => (P a).sup (h a) (k a), fun g h a => (P a).copy g (h a)⟩

theorem eventually_of {u v : Perm Site} (s : S.Countable) (t : T.Countable) (d : Disjoint (u '' S) (v '' T)) (a : On S A ∧ On S X) (b : On T B ∧ On T Y)
    (h : P.Mem ((perm u A).tens (perm v B)) ((perm u X).tens (perm v Y))) (k) :
    ∀ᶠ g in freshPerms ∅, P.Mem ((perm k A).tens (perm g B)) ((perm k X).tens (perm g Y)) := (eventually_disjoint (s.image k) t).mono fun g e => by
  obtain ⟨π, p, q⟩ := Site.exists_glue₂ (s.image u) (t.image v) (k * u⁻¹) (g * v⁻¹) d (by simpa [Set.image_image] using e)
  replace p x (m : x ∈ S) : (π * u) x = k x := by simp [p _ ⟨x, m, rfl⟩]
  replace q x (m : x ∈ T) : (π * v) x = g x := by simp [q _ ⟨x, m, rfl⟩]
  simpa only [perm_tens, ← perm_mul, On.congr a.1 p, On.congr a.2 p, On.congr b.1 q, On.congr b.2 q] using P.copy π h

def colon (B : L.Sub κ) (Y : Ω.Sub κ) : Stable i z where
  Mem A X := ∀ᶠ g in freshPerms ∅, P.Mem (A.tens (perm g B)) (X.tens (perm g Y))
  image {_ _ _ _ a a' A _ X _} e h l k := by
    filter_upwards [h, eventually_indepOver ∅ (i.onMap a).graph B, eventually_indepOver ∅ A B, eventually_indepOver ∅ a'.graph Y, eventually_indepOver ∅ X Y]
    simp only [indepOver_empty]; intro g h p q r s
    exact P.image (OpHom.Rel.left (μ := κ) ((OpHom.ofSpec_rel (x := z.toSpec)).2 e)).2 h
      (by rw [Hom.onMap_left, image_left_tens p q]; exact tens_mono l le_rfl) (by rw [image_left_tens r s]; exact tens_mono k le_rfl)
  sup {_ _ _ X X'} h k := by
    filter_upwards [h, k, eventually_indepOver ∅ X Y, eventually_indepOver ∅ X' Y] with g h k p q
    rw [sup_tens (indepOver_empty.1 p) (indepOver_empty.1 q)]; exact P.sup h k
  copy {_ _ A X} k h := by
    obtain ⟨S, s, a⟩ := Site.exists_large ((eventually_on A).and (eventually_on X))
    obtain ⟨T, t, b⟩ := Site.exists_large ((eventually_on B).and (eventually_on Y))
    obtain ⟨g, -, d, h⟩ := exists_freshPerm Set.countable_empty ((eventually_disjoint s t).and h)
    exact P.eventually_of (u := 1) (v := g) s t (by simpa) a b (by simpa) k

theorem colon_symm (h : (P.colon B Y).Mem A X) : (P.colon A X).Mem B Y := by
  obtain ⟨S, s, a⟩ := Site.exists_large ((eventually_on A).and (eventually_on X))
  obtain ⟨T, t, b⟩ := Site.exists_large ((eventually_on B).and (eventually_on Y))
  obtain ⟨g, -, d, h⟩ := exists_freshPerm Set.countable_empty ((eventually_disjoint s t).and h)
  have e {L : Lin} (A : L.Sub ι) (B : L.Sub κ) : (A.tens B).map (.pull (prodComm ι κ).symm) = B.tens A := by rw [← reindex_eq_map]; ext; simp [and_comm]
  simpa [colon] using P.eventually_of (u := g) (v := 1) t s (by simpa using d.symm) b a (by simpa using P.map _ h (e ..).le (e ..).ge) 1

theorem tens_unit {B : L.Sub Unit} {Y : Ω.Sub Unit} (h : P.Mem (A ⊓ B.pow ι) (X ⊓ Y.pow ι)) : P.Mem (A.tens B) (X.tens Y) :=
  have e {L : Lin} (A : L.Sub ι) (B : L.Sub Unit) : (A ⊓ B.pow ι).map (.pull (prodPUnit ι).symm.symm) = A.tens B := by
    rw [← reindex_eq_map]; ext; simp [Unique.forall_iff]
  P.map _ h (e ..).le (e ..).ge

def multipliers : Stable i z := all fun μ : Type => all fun _ : Finite μ => all fun B : L.Sub μ => all fun Y => all fun _ : P.Mem B Y => P.colon B Y

variable [Complete K] [Complete L] {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G] {ρ : Action G L}

theorem rk_le (fix : ρ.fixed = i.range) (top : P.Mem (⊤ : L.Sub Unit) ⊤) (le : ∀ {ι : Type} [Finite ι] {A : L.Sub ι} {X}, P.Mem A X → (bound i z).Mem A X)
    (h : P.multipliers.Mem A X) (t : ρ.Tame A) : rk X ≤ rk A := le_of_forall_pos_le_add fun ε p => by
  obtain ⟨C, l, near⟩ := t ε p
  obtain ⟨N, span⟩ := ρ.exists_rk_span_le near
  have pow n : ∃ (μ : Type) (_ : Finite μ) (B D : L.Sub μ) (Y : _), P.Mem B Y ∧ rk Y = rk X ^ n ∧ rk D = rk C ^ n ∧ ∀ g, ρ g A ≤ C → ρ g B ≤ D := by
    induction n with
    | zero => exact ⟨Unit, _, ⊤, ⊤, ⊤, top, by simp⟩
    | succ n ih =>
      obtain ⟨μ, _, B, D, Y, m, r, s, l⟩ := ih
      obtain ⟨g, -, m, p, q⟩ := exists_freshPerm Set.countable_empty (.and (h μ _ B Y m) ((eventually_indepOver ∅ X Y).and (eventually_indepOver ∅ C D)))
      exact ⟨_, _, _, C.tens (perm g D), _, m, by simp [rk_tens (indepOver_empty.1 p), r, pow_succ'], by simp [rk_tens (indepOver_empty.1 q), s, pow_succ'],
        fun k m => by simpa [tens] using tens_mono m ((perm g).mono (l k m))⟩
  refine l.trans' (not_lt.1 fun lt => ?_)
  have pos := (rk_nonneg C).trans_lt lt
  obtain ⟨n, small⟩ := (((tendsto_pow_atTop_nhds_zero_of_lt_one (div_nonneg (rk_nonneg C) pos.le) ((div_lt_one pos).2 lt)).const_mul (N : ℝ)).eventually_lt_const
    (show _ < (1 : ℝ) by simp)).exists
  obtain ⟨μ, _, B, D, Y, m, r, s, l⟩ := pow n
  obtain ⟨Z, e⟩ := i.range_apply.1 (fix.le (ρ.fixed_span (A := B)))
  rw [div_pow, ← mul_div_assoc, div_lt_one (by positivity), ← r, ← s] at small
  refine small.not_ge ((rk_mono (le m Z (e ▸ ρ.self_le_span trivial))).trans ?_)
  rw [z.rk_eq, ← i.rk_eq, e]; refine (span B).trans ?_
  gcongr; exact ρ.span_le_iff.2 l

end Stable

theorem move_copy (P : Spins) {X : L.Sub Unit} (o : On (P.sites {0}) X) (π : Perm ℕ) (n) : perm (P.move π) (P.copy n X) = P.copy (π n) X := by
  rw [← perm_mul]; refine On.congr o ?_
  rintro _ ⟨⟨_, q⟩, rfl, rfl⟩; simp [Spins.move, Perm.viaEmbedding_apply]

variable [Complete K] [Complete L] [Complete Ω] {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G] {ρ : Action G L} {i : SitedFieldEmbedding K L}

theorem exists_stable [IsRich Ω] (fix : ρ.fixed = i.range) (z : Galois.Point K Ω) (A : L.Sub Unit) :
    ∃ (E : Extension Ω) (P : Stable i (E.j.toPoint.comp z)) (X : _), P.Mem (⊤ : L.Sub Unit) ⊤ ∧ P.Mem A X ∧ rk A ≤ rk X ∧
      ∀ {ι : Type} [Finite ι] {B : L.Sub ι} {Y}, P.Mem B Y → ρ.Tame B → rk Y ≤ rk B := by
  obtain ⟨S, s, o⟩ := exists_on A
  obtain ⟨P, rfl, -⟩ := exists_spins s s
  choose Z e using fun d => i.range_apply.1 (fix.le (ρ.fixed_span (A := P.power A d)))
  have least {d W} : Z d ≤ W ↔ P.power A d ≤ i W := by
    rw [← i.le_iff, e]
    exact ⟨(ρ.self_le_span (Set.mem_univ _)).trans, fun l => ρ.span_le_iff.2 fun g _ => ((ρ g).mono l).trans (ρ.fixed_apply.1 (fix.ge (i.range_self W)) g).le⟩
  obtain ⟨E, X, -, ⟨oX, solves⟩, lim, -⟩ := theoremA Ω IsRich.out P (fun d => z (Z d)) fun d _ => z.on (i.on_iff.1 (e d ▸ ρ.on_span (P.on_power o d)))
  let step (n : ℕ) := (fun Q : Stable i (E.j.toPoint.comp z) => Q.colon A X)^[n] (.bound ..)
  have succ n : step (n + 1) = (step n).colon A X := Function.iterate_succ_apply' ..
  have top n d : (step n).Mem (P.power A d) (P.power X d) := by
    induction n generalizing d with
    | zero =>
      intro W l
      obtain rfl | p := d.eq_zero_or_pos
      · simp [i.eq_iff.1 (show i W = i ⊤ by simpa [Spins.power] using l)]
      · exact (solves d p).trans (E.j.mono (z.mono (least.2 l)))
    | succ n ih =>
      rw [succ]
      have := (step n).eventually_of (u := 1) (v := P.move (swap 0 d)) (S := P.sites (Set.Iio d)) ((Set.to_countable _).image _) s (by
        rw [Set.disjoint_left]; rintro _ ⟨_, ⟨⟨k, p⟩, l : k < d, rfl⟩, rfl⟩ ⟨_, ⟨⟨_, q⟩, rfl, rfl⟩, e⟩
        simp [Spins.move, Perm.viaEmbedding_apply, l.ne'] at e) ⟨P.on_power o d, P.on_power oX d⟩ ⟨o, oX⟩
          (Stable.tens_unit _ (by simpa [Spins.power, Finset.range_add_one, inf_comm] using ih (d + 1))) 1
      simpa only [perm_one, Stable.colon] using this
  refine ⟨E, (Stable.all step).multipliers, X, fun _ _ _ _ m => Stable.colon_symm _ (.of_forall fun _ => Stable.tens_unit _ (by simpa using m)),
    fun _ _ _ _ m => Stable.colon_symm _ (eventually_countable_forall.2 fun n => by have := m (n + 1); rwa [succ] at this),
    ge_of_tendsto lim ((Filter.eventually_gt_atTop 0).mono fun m p => ?_), Stable.rk_le _ fix (fun n => top n 0) fun m => m 0⟩
  have r m : rk (P.power A m) = rk A ^ m := P.rk_power o m
  rw [Real.le_rpow_inv_iff_of_pos (rk_nonneg _) (rk_nonneg _) (by positivity), Real.rpow_natCast, ← r]
  refine (rk_mono (least.1 le_rfl)).trans ?_
  rw [i.rk_eq, ← z.rk_eq]
  refine rk_mono (Finset.le_inf fun d l => Finset.le_inf fun π _ => (z.mono (least.2 ?_)).trans (z.map_perm ..).le)
  rw [i.map_perm]; refine le_trans ?_ ((perm _).mono (least.1 le_rfl))
  rw [Spins.power, Spins.power, Hom.map_finsetInf]
  refine Finset.le_inf fun n k => (Finset.inf_le ?_).trans (move_copy P o _ n).ge
  exact Finset.mem_range.2 ((π.viaEmbedding_apply Fin.valEmbedding ⟨n, by grind⟩).trans_lt (Fin.is_lt _))

end RankTwoForms.Eigen
