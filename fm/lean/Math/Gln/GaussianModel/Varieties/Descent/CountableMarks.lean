import Gln.GaussianModel.Varieties.Descent.QuiverCode
import Gln.GaussianModel.Varieties.Descent.SubspaceExtensions
import Gln.GaussianModel.Varieties.Descent.NearlyBalancedLimit
noncomputable section
namespace GaussianVarieties.Descent
open GaussianCohomology Formula Slices GaussianFoundations.Laurent Filter Topology Function
open GaussianFoundations (Site)
open RamanujanBound (IsHard)
variable {F U ι κ I : Type} [OpField F] [OpField U] {S S' C T : Set Site} {q : ℕ → Fin 2 → Fin 2 → F} {μ : ℕ → F} {x y : F} {lo hi δ ε : ℝ}

variable (S μ x) in
structure IsSummand : Prop where
  lies : Lies S x
  idem : x * x = x
  commute (j) : Commute x (μ j)

theorem IsSummand.map (h : IsSummand S μ x) (φ : F →ₒ U) : IsSummand S (φ <| μ ·) (φ x) := ⟨φ.lies_iff.2 h.1, by rw [← map_mul, h.2], fun j => (h.3 j).map φ⟩

theorem IsSummand.smul (h : IsSummand S μ x) (g : Sym) : IsSummand (g '' S) (g • μ ·) (g • x) :=
  ⟨h.1.image g, by rw [← smul_mul', h.2], fun j => (h.3 j).map (MulSemiringAction.toRingHom _ _ g)⟩

variable (S μ x y lo hi δ) in
def IsTamed (T : Set Site) (A B : Submodule F F) : Prop := ∃ S' q, IsCode S S' q μ ∧ Disjoint T S' ∧
  letI P := Made (F ∙ μ ·) (withQubits q .univ (lying F (S ∪ S')ᶜ)); Near P A ∧ Near P B ∧ Balanced P x y lo hi δ A B

namespace IsCode
variable (h : IsCode S S' q μ) (hx : IsSummand S μ x) (hy : IsSummand S μ y) {A B : Submodule F F}
include h hx

theorem commute_summand (i a b) : Commute x (q i a b) := (hx.1.apart (h.lies ..) h.disjoint).commute

theorem commute_vertices : Commute (vertices q μ) x := .symm <|
  ((h.commute_summand hx ..).mul_right (.one_right _)).add_right ((h.commute_summand hx ..).mul_right (commute_pack (h.commute_summand hx <| · + 1) hx.3))

include hy
theorem isRep : IsRep (S ∪ S') (arrows q μ) (vertices q μ * x) (vertices q μ * y) :=
  have l {x} (k : IsSummand S μ x) : vertices q μ * x ∈ lying F (S ∪ S') := mul_mem h.lies_all.2 (k.1.mono Set.subset_union_left)
  have i {x} (k : IsSummand S μ x) := IsIdempotentElem.mul_of_commute (h.commute_vertices k) h.vertices_idem k.2
  have c {x} (k : IsSummand S μ x) := (h.hom (h.commute_summand k) fun j => (projects_span (h.idem j)).keeps (k.3 j).symm).2
  ⟨h.countable, lies_prod.2 ⟨h.lies_all.1, lies_prod.2 ⟨l hx, l hy⟩⟩, i hx, i hy, c hx, c hy⟩

theorem balanced (d : IsFormula (ratWords (S ∪ S') (arrows q μ)) A B) (b : Between (ratWords (S ∪ S') (arrows q μ)) (vertices q μ * x) (vertices q μ * y) lo hi δ A B) :
    Balanced (Made (F ∙ μ ·) (withQubits q .univ (lying F (S ∪ S')ᶜ))) x y lo hi δ (img A (vertices q μ)) (img B (vertices q μ)) := fun W m => by
  have w := (h.definable_pre (fun _ l => Lies.mono l (by grind)) m).1
  refine ⟨(b.2 _ (w.sup d.bot) le_sup_right).trans_eq' ?_, (b.1 _ (w.inf d.top) inf_le_right).trans_eq ?_⟩
  · simp only [theta, ← pre_sup_img, ← relDim_img_eq_relDim_pre, img_img, (h.commute_vertices hx).symm.right_comm, (h.commute_vertices hy).symm.right_comm, h.vertices_idem]
  · simp only [theta, inf_img, ← img_img, img_comm (h.commute_vertices hx), img_comm (h.commute_vertices hy),
      relDim_img_img_of_idempotent h.vertices_idem (h.isHom.keeps (coeffs_lying h.countable).off d.bot)]

theorem between (l : lo ∈ Set.Icc 0 1) (u : hi ∈ Set.Icc 0 1) (k : q 0 0 0 ∈ keeping A) (b : Balanced (Made (F ∙ μ ·) (lying F Sᶜ)) x y lo hi δ A ⊥) :
    Between (ratWords (S ∪ S') (arrows q μ)) (vertices q μ * x) (vertices q μ * y) lo hi δ (img A (q 0 0 0)) ⊥ := by
  have o i a b : q i a b ∈ lying F Sᶜ := (h.lies ..).mono h.disjoint.subset_compl_left
  have i : q 0 0 0 * q 0 0 0 = q 0 0 0 := (h.units 0).mul ..
  replace b := (b.row (fun _ m => ⟨m.pre (o ..), m.img (o ..)⟩) i k (mem_keeping.2 (by simp)) (h.commute_summand hx ..).symm (h.commute_summand hy ..).symm).near l u
  have fix {v} (m : v ∈ img A (q 0 0 0)) : v * vertices q μ = v := by
    obtain ⟨v, -, rfl⟩ := mem_img.1 m
    rw [mul_assoc]; simp [vertices, mul_add, ← mul_assoc, (h.units 0).mul]
  have same {W} (l : W ≤ img A (q 0 0 0)) : img W (vertices q μ) = W := le_antisymm (img_le.2 fun _ m => by rwa [fix (l m)]) fun v m => ⟨v, m, fix (l m)⟩
  have near {W} (d) := b _ ((h.near_made (X := W) d).mono fun _ m => m.mono (withQubits_le (fun i _ => o i) fun _ l => Lies.mono l (by grind)))
  simp only [img_bot, sup_bot_eq] at near
  refine ⟨fun W d l => ?_, fun W d _ => ?_⟩
  · simpa only [theta, ← img_img, same l, inf_of_le_left l] using (near d).2
  · have := (near d).1
    rw [← same le_rfl] at this
    simpa only [theta, ← img_img, img_comm (h.commute_vertices hx), img_comm (h.commute_vertices hy),
      relDim_img_img_of_idempotent h.vertices_idem (h.isHom.keeps (coeffs_lying h.countable).off d)] using this

theorem tamed [IsHard (lin F)] (φ : F →ₒ U) (d : IsFormula (ratWords (S ∪ S') (arrows q μ)) A B) (t : Disjoint T S') {o : F} (i : o * o = o) (l : Lies (S ∪ S')ᶜ o)
    (kA : o ∈ keeping A) (kB : o ∈ keeping B) (b : Between (ratWords (S ∪ S') (arrows q μ)) (vertices q μ * x) (vertices q μ * y) lo hi δ A B) :
    IsTamed S (φ <| μ ·) (φ x) (φ y) lo hi δ T (along φ.toRingHom (img A (vertices q μ * o))) (along φ.toRingHom (img B (vertices q μ * o))) := by
  have hz : φ ∘ arrows q μ = _ := h.map_arrows φ.toRingHom φ.continuous
  have hv : φ (vertices q μ) = _ := h.map_vertices φ.toRingHom φ.continuous
  replace b := b.along (B := ratWords _ (φ ∘ arrows q μ)) (h.isRep hx hy) d φ.toRingHom (words_mono (lying_subset_off φ))
  replace d := d.along (j := φ.toRingHom) (C := ratWords (S ∪ S') (φ ∘ arrows q μ))
    (words_le (B := .comap _ _) (arrow_mem_words (φ ∘ arrows q μ) _) fun _ l => Subring.mem_comap.2 (mem_words (φ.lies_iff.2 l)))
  simp only [map_mul, hz, hv, along_img, OpHom.coe_toRingHom, ← img_img] at b d ⊢
  replace l := φ.lies_iff.2 l
  have K := h.map φ
  have k {A} (k : o ∈ keeping A) := keeping_img (keeps_along φ.toRingHom k) (l.apart K.lies_all.2 disjoint_compl_left).commute
  have c {x} (k : IsSummand S μ x) := (l.apart (k.map φ).1 (by grind)).commute
  exact ⟨_, _, K, t, (K.near_made d.top).img (mem_words l), (K.near_made d.bot).img (mem_words l), (K.balanced (hx.map φ) (hy.map φ) d b).row
    (fun _ m => ⟨m.pre (mem_words l), m.img (mem_words l)⟩) (by rw [← map_mul, i]) (k kA) (k kB) (c hx) (c hy)⟩
end IsCode

set_option maxHeartbeats 600000 in
theorem exists_tamed [IsHard (lin F)] [Saturated F] [Fintype ι] [Finite κ] (h : IsCode S S' q μ) (hx : IsSummand S μ x) (hy : IsSummand S μ y) (φ : F →ₒ U)
    (c : C.Countable) (d : Disjoint (S ∪ S') C) {l : Filter I} [l.NeBot] {W : I → Submodule U U} (made : ∀ k, Made (fun j => U ∙ φ (μ j)) (lying U C) (W k))
    (lo0 : 0 ≤ lo) (le : lo ≤ hi) (hi1 : hi ≤ 1) (bal : ∀ δ > 0, ∀ᶠ k in l, Balanced (Made (fun j => U ∙ φ (μ j)) (lying U Sᶜ)) (φ x) (φ y) lo hi δ (W k) ⊥) (γ : ι → Sym)
    (apart : Pairwise fun i j => Disjoint (γ i '' (S ∪ S' ∪ C)) (γ j '' (S ∪ S' ∪ C))) (cT : T.Countable) (sT : ∀ i, γ i '' S ⊆ T) (dT : ∀ i, Disjoint T (γ i '' (S' ∪ C)))
    {w : F → ℝ} (lim : ∀ f, Tendsto (fun k => rdim U (img (⨅ i, γ i • img (W k) (φ (q 0 0 0))) (φ f))) l (𝓝 (w f)))
    (a : κ → ℝ) (f : κ → F) (lies : ∀ k, Lies T (f k)) (hom : ∀ k i j, f k ∈ keeping (F ∙ γ i • μ j)) (idem : ∀ k, a k < 0 → f k * f k = f k) (pos : 0 < ε) :
    ∃ r > 0, ∃ A B : Submodule F F, Module.Finite F A ∧ Module.Finite F B ∧ B ≤ A ∧ (∀ k, a k * (r * exc (img A (f k)) B - w (f k)) < ε) ∧
      (∀ i, IsTamed (γ i '' S) (φ <| γ i • μ ·) (φ (γ i • x)) (φ (γ i • y)) lo hi (ε / r) T (along φ.toRingHom A) (along φ.toRingHom B)) ∧
      ∃ D : Set Site, D.Countable ∧ Disjoint T D ∧ Lies ((⋃ i, γ i '' S) ∪ D) (A, B) ∧ ∀ f : U, Lies Dᶜ f → (∀ i j, f ∈ keeping (U ∙ φ (γ i • μ j))) →
        f ∈ keeping (along φ.toRingHom A) ∧ f ∈ keeping (along φ.toRingHom B) := by
  classical
  have H i := h.smul (γ i)
  have rep := h.isRep hx hy
  have hz i : γ i • arrows q μ = _ := h.map_arrows (MulSemiringAction.toRingHom _ _ (γ i)) (continuous_const_smul (γ i))
  have hv i : γ i • vertices q μ = _ := h.map_vertices (MulSemiringAction.toRingHom _ _ (γ i)) (continuous_const_smul (γ i))
  have hz' {S S' q μ} (h : IsCode S S' q μ) : φ ∘ arrows q μ = _ := h.map_arrows φ.toRingHom φ.continuous
  have hv' {S S' q μ} (h : IsCode S S' q μ) : φ (vertices q μ) = _ := h.map_vertices φ.toRingHom φ.continuous
  simp only [MulSemiringAction.toRingHom_apply, OpHom.coe_toRingHom] at hz hv hz' hv'
  let T' := T ∪ ⋃ i, γ i '' S'
  have reps : IsReps T' (γ · '' (S ∪ S')) (γ · • arrows q μ) _ _ := ⟨cT.union (Set.countable_iUnion fun i => (H i).countable.mono Set.subset_union_right),
    fun i => (Set.image_union ..).subset.trans (Set.union_subset_union (sT i) (Set.subset_iUnion (γ · '' S') i)), fun _ => rep.smul _,
    fun _ _ n => (apart n).mono (Set.image_mono (by grind)) (Set.image_mono (by grind))⟩
  have pair : Pairwise (Commute on (γ · • vertices q μ)) := fun i j n => ((h.lies_all.2.image _).apart (h.lies_all.2.image _) (reps.disjoint n)).commute
  let P (s : Finset ι) := s.noncommProd _ (pair.set_pairwise _)
  have Phom s : IsHom T' (uncurry (γ · • arrows q μ)) (P s) := (homRing _ _).toSubmonoid.noncommProd_mem _ _ _ fun i _ =>
    reps.isHom (i := i) (by rw [hz, hv, Set.image_union]; exact (H i).isHom)
  have Pmul s (f : U) (k : ∀ i, φ (γ i • vertices q μ) * f * φ (γ i • vertices q μ) = φ (γ i • vertices q μ) * f) : φ (P s) * f * φ (P s) = φ (P s) * f :=
    s.noncommProd_induction _ _ (φ (P s) * f * φ · = φ (P s) * f) (by simp +contextual [← mul_assoc]) (by simp) fun i m => by
      simp only [P]; rw [← s.noncommProd_erase_mul m (γ · • vertices q μ) (pair.set_pairwise _), map_mul, mul_assoc _ _ f, mul_assoc, k]
  have Pidem s : P s * P s = P s := φ.injective (by simpa using Pmul s 1 fun i => by rw [mul_one, ← map_mul, ← smul_mul', h.vertices_idem])
  have Psplit i : P .univ = γ i • vertices q μ * P (.erase .univ i) := (Finset.mul_noncommProd_erase _ (Finset.mem_univ i) (γ · • vertices q μ) _).symm
  have Plies i : Lies (γ i '' (S ∪ S'))ᶜ (P (.erase .univ i)) := (lying F _).toSubmonoid.noncommProd_mem _ _ _ fun j m =>
    (h.lies_all.2.image _).mono (reps.disjoint (Finset.ne_of_mem_erase m)).subset_compl_right
  have lift (f : U) (o : ∀ i, Lies (γ i '' S')ᶜ f) (k : ∀ i j, f ∈ keeping (U ∙ φ (γ i • μ j))) :
      φ (P .univ) * f * φ (P .univ) = φ (P .univ) * f ∧ ∀ i j, Commute (φ ((γ i • arrows q μ) j)) (φ (P .univ) * f) := by
    have one i {f} (o : Lies (γ i '' S')ᶜ f) := ((H i).map φ).hom fun _ _ _ => (o.apart (((H i).map φ).lies ..) disjoint_compl_left).commute
    refine ⟨Pmul _ _ fun i => by rw [hv, hv' (H i)]; exact (one i (o i) (k i)).1, fun i j => ?_⟩
    have l := φ.lies_iff.2 (Plies i)
    rw [Psplit i, map_mul, mul_assoc, hv, hv' (H i), hz, ← comp_apply (f := φ), hz' (H i)]
    exact (one i ((lying ..).mul_mem (l.mono (by grind)) (o i)) fun j => mul_mem (keeps_apart (span_apart ((((H i).map φ).marks j).apart l (by grind)))) (k i j)).2 j
  have lifts k := lift (φ (f k)) (fun i => φ.lies_iff.2 ((lies k).mono ((dT i).mono_right (by grind)).subset_compl_right)) fun i j => by
    simpa only [along_span] using! keeps_along φ.toRingHom (hom k i j)
  have kp k : φ (q 0 0 0) ∈ keeping (W k) := (made k).keeps (fun j => (projects_span ((h.map φ).idem j)).keeps ((h.map φ).commute_mark ..).symm)
    fun _ l => (Lies.apart l ((h.map φ).lies ..) (by grind)).commute
  have same f : w (P .univ * f) = w f := tendsto_nhds_unique (lim _) <| (lim f).congr fun k => by
    have fix {v} (m : v ∈ ⨅ i, γ i • img (W k) (φ (q 0 0 0))) : v * φ (P .univ) = v :=
      Finset.noncommProd_induction _ _ _ (v * φ · = v) (by simp +contextual [← mul_assoc]) (by simp) fun i _ => by
        obtain ⟨v, -, rfl⟩ := mem_img.1 (copy_img.le ((Submodule.mem_iInf _).1 m i))
        rw [mul_assoc, ← map_smul, ← map_mul, ← smul_mul']; congr 3; simp [vertices, mul_add, ← mul_assoc, (h.units 0).mul]
    rw [map_mul, ← img_img, le_antisymm (img_le.2 fun _ m => by rwa [fix m]) fun v m => mem_img.2 ⟨v, m, fix m⟩]
  obtain ⟨r, r0, δ, A, B, tame, small, tests⟩ := Descent.exists_degeneration rep φ c d (U := fun k => img (W k) (φ (q 0 0 0))) (fun k => by
    convert ((h.map φ).definable_pre (Λ := lying U C) (fun _ l => Lies.mono l (by grind)) ((made k).mono fun _ => mem_words)).2 using 1
    · rw [hz' h]
    exact le_antisymm (img_mono (kp k)) (img_le.2 fun v m => ⟨_, m, by simp [mul_assoc, ← map_mul, (h.units 0).mul]⟩)) lo0 le hi1
    (fun δ p => (bal δ p).mono fun k b => by
      simpa only [map_mul, hz' h, hv' h] using (h.map φ).between (hx.map φ) (hy.map φ) ⟨lo0, le.trans hi1⟩ ⟨lo0.trans le, hi1⟩ (kp k) b)
    γ apart reps.countable reps.subset (fun i => .union_left ((dT i).mono_right (by grind)) <| Set.disjoint_iUnion_left.2 fun j => by
      obtain rfl | n := eq_or_ne j i
      exacts [Set.disjoint_image_of_injective (γ j).injective (by grind), (apart n).mono (Set.image_mono (by grind)) (Set.image_mono (by grind))])
    lim a (P .univ * f ·) (fun k => ⟨(lying ..).mul_mem (Phom _).lies ((lies k).mono Set.subset_union_left), fun j => φ.injective (by simpa [uncurry] using ((lifts k).2 j.1 j.2).eq)⟩)
    (fun k n => φ.injective (by simp only [map_mul, ← mul_assoc, (lifts k).1]; rw [mul_assoc, ← map_mul, idem k n])) pos
  obtain ⟨X, cX, dA, dB⟩ := Site.exists_large (tame.top.eventually_lying.and tame.bot.eventually_lying)
  have := dA.finite; have := dB.finite
  have keeps s {A} (d : Definable (ratWords T' (uncurry (γ · • arrows q μ))) A) : P s ∈ keeping A := (Phom s).keeps (coeffs_lying reps.countable).off d
  have cD : (X \ T' ∪ ⋃ i, γ i '' S').Countable := (cX.mono Set.sdiff_subset).union (reps.countable.mono Set.subset_union_right)
  refine ⟨r, r0, img A (P .univ), img B (P .univ), inferInstance, inferInstance, img_mono tame.le, fun k => ?_, fun i => ?_, _, cD,
    .union_right (by grind) (Set.disjoint_iUnion_right.2 fun i => (dT i).mono_right (by grind)), ?_, fun f o k => ?_⟩
  · have e : P .univ * f k * P .univ = P .univ * f k := φ.injective (by simpa using (lifts k).1)
    rw [img_img, ← e, ← img_img, relDim_img_img_of_idempotent (Pidem _) (keeps _ tame.bot), img_img, e, ← same]; exact tests k
  · rw [Psplit i, hv]
    exact (H i).tamed (hx.smul _) (hy.smul _) φ (by simpa only [hz, Set.image_union] using tame.toIsFormula.mono (reps.le_ratWords i))
      ((dT i).mono_right (Set.image_mono Set.subset_union_left)) (Pidem _) (Set.image_union .. ▸ Plies i) (keeps _ tame.top) (keeps _ tame.bot)
      (by simpa only [hz, hv, smul_mul', Set.image_union] using (tame.between i).mono ((le_div_iff₀' r0).2 small.le))
  · have sub i : γ i '' (S ∪ S') ⊆ (⋃ i, γ i '' S) ∪ (X \ T' ∪ ⋃ i, γ i '' S') :=
      (Set.image_union ..).subset.trans (Set.union_subset_union (Set.subset_iUnion (γ · '' S) i) ((Set.subset_iUnion (γ · '' S') i).trans Set.subset_union_right))
    have l {A} (d : Definable (words (uncurry (γ · • arrows q μ)) (lying F (X \ T'))) A) : Lies _ (img A (P .univ)) :=
      lies_of_definable ((cT.mono (Set.iUnion_subset sT)).union cD) <| .img (d.mono <| words_le (fun j => ((h.lies_all.1.apply j.2).image _).mono (sub j.1))
        fun _ l => Lies.mono l fun _ m => .inr (.inl m)) ((lying ..).toSubmonoid.noncommProd_mem _ _ _ fun i _ => (h.lies_all.2.image _).mono (sub i))
    exact lies_prod.2 ⟨l dA, l dB⟩
  · obtain ⟨e, c⟩ := lift f (fun i => o.mono (Set.compl_subset_compl.2 ((Set.subset_iUnion (γ · '' S') i).trans Set.subset_union_right))) k
    suffices ∀ {A}, Definable (words (uncurry (γ · • arrows q μ)) (lying F (X \ T'))) A → f ∈ keeping (along φ.toRingHom (img A (P .univ))) from ⟨this dA, this dB⟩
    intro A d
    rw [mem_keeping, along_img, img_img, φ.coe_toRingHom, ← e, ← img_img]
    refine img_mono (mem_keeping.1 ((d.along (C := .centralizer {φ (P .univ) * f}) ?_).keeps fun _ m => (m _ rfl).symm))
    refine words_le (B := .comap φ.toRingHom (.centralizer {φ (P .univ) * f})) (fun j => ?_) fun b (l : Lies (X \ T') b) => ?_ <;> rintro _ rfl
    exacts [(c j.1 j.2).symm, (((Phom _).lies.apart l Set.disjoint_sdiff_right).commute.map φ).mul_left
      (o.apart (φ.lies_iff.2 (l.mono Set.subset_union_left)) disjoint_compl_left).commute]
end GaussianVarieties.Descent
