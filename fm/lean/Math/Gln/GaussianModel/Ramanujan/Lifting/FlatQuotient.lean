import Gln.GaussianModel.Ramanujan.Lifting.Quotient
import Gln.GaussianModel.Ramanujan.Lifting.FlatModel
import Gln.GaussianModel.Ramanujan.Lifting.LargeDegrees
import Mathlib.LinearAlgebra.TensorProduct.Vanishing

noncomputable section

namespace RamanujanBound.Lift
open CategoryTheory Limits Variety TensorProduct Finset
open scoped PowerSeries

attribute [local instance] Abelian.hasFiniteBiproducts

section
variable {k : Type} [CommRing k] {P : Variety k} {ι : Type} [Fintype ι] {b : P.G}

theorem exists_relations [IsNoetherianRing P.A] (s : ι → P.Form) : ∃ (n : ℕ) (e : Fin n → P.G) (r : Fin n → ι → P.A),
    (∀ l i, r l i ∈ P.deg (e l - (s i).deg)) ∧ (∀ l, ∑ i, r l i * (s i).val = 0) ∧
      ∀ c : ι → P.A, ∑ i, c i * (s i).val = 0 → ∃ u : Fin n → P.A, ∀ i, ∑ l, u l * r l i = c i := by
  let F : P.Mod := .pi fun i => P.O.twist (-(s i).deg)
  let f : F ⟶ P.O := ⟨Fintype.linearCombination P.A fun i => (s i).val, fun h => sum_mem fun i _ => P.O.smul_mem' (h i trivial) (s i).mem⟩
  obtain ⟨n, e, r, hr, t⟩ := F.exists_generators (S := f.hom.ker) (IsNoetherian.noetherian (M := ι → P.A) _)
  exact ⟨n, e, r, fun l i => sub_eq_add_neg (e l) _ ▸ hr l i trivial, fun l => t.le (Submodule.subset_span ⟨l, rfl⟩), fun c h =>
    ((Submodule.mem_span_range_iff_exists_fun _).1 (t.ge h)).imp fun u e i => (Finset.sum_apply i _ fun l => u l • r l).symm.trans (congrFun e i)⟩

end

variable {k : Type} [Field k] {P : Variety k} {ι : Type} [Fintype ι] {a b : P.G} {I : Ideal (P.extend k⟦X⟧).A} {s : ι → (P.extend k⟦X⟧).Form}

abbrev specialForm (s : (P.extend k⟦X⟧).Form) : P.Form := ⟨s.deg, special P s.val, special_mem s.mem⟩

omit [Fintype ι] in
theorem span_special (hs : Ideal.span (.range fun i => (s i).val) = I) : Ideal.span (.range fun i => special P (s i).val) = I.map (special P) := by
  rw [← hs, Ideal.map_span, ← Set.range_comp]; rfl

variable (s) in
def lifted (L : P.Mod) : Submodule P.A (ι → L) :=
  .span P.A {c | ∃ (r : ι → k⟦X⟧ ⊗[k] P.A) (t : L), ∑ i, r i * (s i).val = 0 ∧ c = fun i => special P (r i) • t}

variable (s) in
def Lifts (L : P.Mod) (b : P.G) : Prop := ∀ m : ι → L, (∀ i, m i ∈ L.deg (b - (s i).deg)) → ∑ i, special P (s i).val • m i = 0 → m ∈ lifted s L

theorem lifts_of_koszul [LinearOrder ι] {L : P.Mod} (h : ∀ p ≠ Fintype.card ι, L.KoszulExact (fun i => specialForm (s i)) p (b - ∑ i, (s i).deg)) :
    Lifts s L b := by
  intro m hm z
  obtain _ | _ := isEmpty_or_nonempty ι
  · exact Subsingleton.elim 0 m ▸ zero_mem _
  have pos : 0 < Fintype.card ι := Fintype.card_pos
  let c (T : Finset ι) : L := ∑ j, if univ.erase j = T then Koszul.sign j univ • m j else 0
  have val (j) : Koszul.sign j univ • c (univ.erase j) = m j := by simp [c, erase_inj, smul_smul, Koszul.sign_mul_self]
  have hc : L.Cochain (fun i => specialForm (s i)) (Fintype.card ι - 1) (b - ∑ i, (s i).deg) c := by
    refine ⟨fun T => sum_mem fun j _ => ?_, fun T n => sum_eq_zero fun j _ => if_neg fun e => n (by simp [← e])⟩
    split_ifs with e
    exacts [zsmul_mem (by simpa [← e] using hm j) _, zero_mem _]
  obtain ⟨u, e⟩ := h _ (by omega) c hc <| funext fun T => by
    obtain rfl | n := eq_or_ne T univ
    · simpa only [Koszul.d_apply, smul_comm (Koszul.sign _ _), val, Pi.zero_apply] using z
    · exact hc.d.zero T (by have := (card_eq_iff_eq_univ T).not.2 n; omega)
  have : m = ∑ T, fun j => special P (Koszul.sign j univ • Koszul.coef (fun i => (s i).val) (univ.erase j) T) • u T := by
    ext j; rw [← val, ← e, Koszul.d_eq_sum, Finset.sum_apply, Finset.smul_sum]
    simp only [Koszul.coef, map_zsmul, map_sum, apply_ite (special P), map_zero, smul_assoc]
  refine this ▸ sum_mem fun T _ => Submodule.subset_span ⟨_, _, ?_, rfl⟩
  refine Eq.trans ?_ (congrFun (Koszul.d_d (fun i => (s i).val) (Pi.single T (1 : (P.extend k⟦X⟧).A))) univ)
  rw [Koszul.d_apply]
  exact sum_congr rfl fun j _ => by rw [Koszul.d_eq_sum, Fintype.sum_eq_single T (by simp +contextual)]; simp; ring

theorem lifts_of_tensor {L : P.Mod} {J : Ideal P.A} [P.Homog J] (hs : Ideal.span (.range fun i => (s i).val) = saturate I)
    (hJ : (saturate I).map (special P) = J) (inj : ∀ t ∈ ((P.O.sub J).tensor L).deg b, J.subtype.rTensor L t = 0 → t = 0) : Lifts s L b := by
  intro m hm z
  rw [← span_special hs] at hJ
  let y (i) : J := ⟨_, hJ.le (Ideal.subset_span ⟨i, rfl⟩)⟩
  obtain ⟨n, c, t, e, r⟩ := vanishesTrivially_of_sum_tmul_eq_zero P.A (m := y) (n := m) ((Submodule.span_range_subtype_eq_top_iff ..).2 hJ) <|
    inj _ (sum_mem fun i _ => Mod.tmul_mem (P.O.sub J) L (m := y i) (g := (s i).deg) (special_mem (s i).mem) (hm i)) <|
      (TensorProduct.lid P.A L).injective (by simpa using z)
  have : m = ∑ j, fun i => c i j • t j := funext fun i => by simpa using e i
  refine this ▸ sum_mem fun j _ => ?_
  obtain ⟨u, hu, e⟩ := exists_relation hs (c := (c · j)) (by simpa using congrArg J.subtype (r j))
  exact Submodule.subset_span ⟨u, t j, hu, by simp only [e]⟩

variable {𝒜 : P.Alg} {C : ℕ → LenCat k} {M N : GrMod 𝒜.deg (Fam C)} {n : ℕ} {U : Tors (C n)} {q : M ⟶ N}

abbrev red (M : GrMod 𝒜.deg (Fam C)) (U : Tors (C n)) : P.Sheaf (C (n + 1)) := under (M.map (Fam.val U))

variable [Lin M]

theorem val_act (t : Thin U) (y) : (Fam.val U).map (act M a b y) = (red M U).act a b (special P y) := by
  induction y with
  | add _ _ a b => simp only [map_add, Functor.map_add, a, b]
  | tmul l x =>
    have : (under M).act a b (l.constantCoeff • x) = algebraMap k k⟦X⟧ l.constantCoeff • (under M).act a b x :=
      (congrArg (M.act a b) ((Algebra.linearMap P.A 𝒜.B).map_smul_of_tower _ x)).trans (Lin.out ..)
    rw [act_tmul, Fam.val_smul t, special_tmul]
    exact .symm (((Fam.val U).congr_map this).trans (by rw [Fam.val_smul t]; simp))

theorem of_act (t : Thin U) {y} (h : y ∈ (P.extend k⟦X⟧).deg (b - a)) (m) :
    (red M U).of (FreydMitchellEmbedding _) b ((Fam.val U ⋙ FreydMitchellEmbedding _).map (act M a b y) m) = special P y • (red M U).of (FreydMitchellEmbedding _) a m := by
  rw [Functor.comp_map, val_act t]; exact (red M U).of_act _ (special_mem h) m

theorem of_desc (t : Thin U) (w) : (red M U).of (FreydMitchellEmbedding _) b ((Fam.val U ⋙ FreydMitchellEmbedding _).map (biproduct.desc fun i => act M (b - (s i).deg) b (s i).val) w) =
    ∑ i, special P (s i).val • (red M U).of (FreydMitchellEmbedding _) (b - (s i).deg) (sumEquiv (Fam.val U ⋙ FreydMitchellEmbedding _) _ w i) := by
  rw [map_desc]; exact (map_sum ..).trans (sum_congr rfl fun i _ => of_act t ((sub_sub_cancel b _).symm ▸ (s i).mem) _)

variable [P.Projective]

theorem IsQuot.ker [(P.extend k⟦X⟧).Homog I] (h : IsQuot I q b) (t : Thin U) (m) :
    (FreydMitchellEmbedding _).map ((Fam.val U).map (q.app b)) m = 0 ↔ (red M U).of (FreydMitchellEmbedding _) b m ∈ I.map (special P) • (⊤ : Submodule P.A (red M U).el) := by
  obtain ⟨_, s, hs⟩ := exists_forms (IsNoetherian.noetherian I)
  have x := exact_iff_function.1 ((((isQuot_iff (d := fun i => b - (s i).deg) hs (by simp)).1 h).2.map (Fam.val U)).map (FreydMitchellEmbedding _))
  rw [← span_special hs]
  refine (x m).trans (.trans ⟨fun ⟨w, e⟩ => ⟨_, fun _ => GrMod.of_mem .., (of_desc t w).symm.trans (congrArg _ e)⟩, fun ⟨v, hv, e⟩ => ?_⟩
    (mem_smul_iff (fun i => specialForm (s i)) (GrMod.of_mem ..)).symm)
  choose w hw using fun i => ((red M U).mem_deg _).1 (hv i)
  refine ⟨(sumEquiv (Fam.val U ⋙ FreydMitchellEmbedding _) _).symm w, (red M U).of_injective _ b (((of_desc t _).trans ?_).trans e)⟩
  simp only [LinearEquiv.apply_symm_apply, ← hw]

theorem IsQuot.flat (h : IsQuot I q b) (flat : ∀ a, Fam.Flat (M.obj a)) (hs : Ideal.span (.range fun i => (s i).val) = I)
    (lifts : ∀ n (U : Tors (C n)), Thin U → Lifts s (red M U).el b) : Fam.Flat (N.obj b) := by
  obtain ⟨l, e, r, hr, rel, gen⟩ := exists_relations s
  replace hr (l i) : r l i ∈ (P.extend k⟦X⟧).deg (b - (s i).deg - (b - e l)) := sub_sub_sub_cancel_left _ (e l) b ▸ hr l i
  let f := biproduct.matrix fun l i => act M (b - e l) (b - (s i).deg) (r l i)
  have z : f ≫ biproduct.desc (fun i => act M (b - (s i).deg) b (s i).val) = 0 := biproduct.hom_ext' _ _ fun l => by
    rw [biproduct.ι_matrix_assoc, biproduct.lift_desc, comp_zero, ← (act M _ b).map_zero, ← rel l, map_sum]
    exact sum_congr rfl fun i _ => by rw [mul_comm, act_mul M (b := b - (s i).deg) (by rw [sub_sub_cancel]; exact (s i).mem)]
  refine Fam.flat_coker (Fam.exact_of_thin (Fam.flat_sum fun _ => flat _) (Fam.flat_sum fun _ => flat _) (flat _) z fun n U t => ?_)
    ((isQuot_iff hs (by simp)).1 h).2 h.epi (Fam.flat_sum fun _ => flat _) (Fam.flat_sum fun _ => flat _) (flat _)
  refine ⟨((ShortComplex.mk _ _ z).map (Fam.val U)).zero, (FreydMitchellEmbedding _).reflects_exact_of_faithful _ ((ShortComplex.moduleCat_exact_iff _).2 fun w hw => ?_)⟩
  let L := (red M U).el
  have le : lifted s L ≤ (LinearMap.pi fun i => ∑ j, special P (r j i) • .proj j : (Fin l → L) →ₗ[P.A] ι → L).range := Submodule.span_le.2 <| by
    rintro _ ⟨c, t, h, rfl⟩
    obtain ⟨u, e⟩ := gen c h
    exact ⟨fun j => special P (u j) • t, funext fun i => by simp [← e, sum_smul, smul_smul, mul_comm]⟩
  obtain ⟨v, hv⟩ := le (lifts n U t _ (fun _ => GrMod.of_mem ..) ((of_desc t w).symm.trans ((congrArg _ hw).trans (map_zero _))))
  choose u hu using fun j => ((red M U).mem_deg _).1 (L.proj_mem (b - e j) (v j))
  refine ⟨(sumEquiv (Fam.val U ⋙ FreydMitchellEmbedding _) _).symm u, (sumEquiv (Fam.val U ⋙ FreydMitchellEmbedding _) _).injective (funext fun i =>
    (sumEquiv_matrix (Fam.val U ⋙ FreydMitchellEmbedding _) ..).trans ((red M U).of_injective (FreydMitchellEmbedding _) (b - (s i).deg) ?_))⟩
  refine .trans ?_ ((congrArg (L.proj (b - (s i).deg)) (congrFun hv i)).trans (L.proj_of_mem (GrMod.of_mem ..)))
  rw [LinearMap.pi_apply, LinearMap.sum_apply, map_sum (L.proj _), LinearEquiv.apply_symm_apply]
  refine (map_sum ..).trans (sum_congr rfl fun j _ => (of_act t (hr j i) _).trans ?_)
  rw [hu, LinearMap.smul_apply, L.proj_smul (special_mem (hr j i)), sub_sub_cancel]; rfl

end RamanujanBound.Lift
