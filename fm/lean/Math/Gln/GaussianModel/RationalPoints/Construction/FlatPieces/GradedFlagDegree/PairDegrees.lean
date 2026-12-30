import Gln.GaussianModel.RationalPoints.Construction.FlatPieces.GradedFlagDegree.PairSlopes
import Gln.GaussianModel.RationalPoints.Construction.FlatPieces.GradedFlagDegree.ConstantFactors
import Gln.GaussianModel.RationalPoints.Construction.Sheaf.Main

noncomputable section
namespace GaussianFoundations.Points.Construction.GaussianMixingBounds.Loss
open Finset Lin.Sub Rules Vars
variable {L : Lin} [World L] {ι Λ : Type} [Finite ι] [Fintype Λ] [DecidableEq Λ]

theorem pieces {S : Λ → Set Site} {B T : Λ → L.Sub Unit} {u r : Λ → ℝ} (d : Pairwise fun a b => Disjoint (S a) (S b)) (b : ∀ ℓ, On (S ℓ) (B ℓ))
    (t : ∀ ℓ, On (S ℓ) (T ℓ)) (v : ∀ ℓ, Within ⊥ (B ℓ) (u ℓ) (r ℓ)) (w : ∀ ℓ, Within (B ℓ) (T ℓ) (u ℓ) (r ℓ)) {X Y : Finset Λ → L.Sub Unit}
    (y : ∀ a, Y a = a.inf B ⊓ univ.inf T) (x : ∀ a, X a = aᶜ.sup fun ℓ => B ℓ ⊓ Y a) :
    (∀ a, Within (X a) (Y a) (∑ ℓ, u ℓ) (∑ ℓ, r ℓ) ∧ character (X a) (Y a) = ∏ ℓ, if ℓ ∈ a then character ⊥ (B ℓ) else character (B ℓ) (T ℓ)) ∧
      Within ⊥ (univ.inf T) (∑ ℓ, u ℓ) (∑ ℓ, r ℓ) ∧ ∑ a, character (X a) (Y a) = character ⊥ (univ.inf T) := by
  refine (and_iff_left_of_imp fun k => ?_).2 fun a => ?_
  · have p := product (A := fun _ => ⊥) d (fun _ => Class.bot _) t (fun ℓ => ⟨isSubbundlePair_bot (w ℓ).isSubbundlePair₃.2, (v ℓ).le.trans (w ℓ).le (v ℓ).isSubbundlePair₃ (w ℓ).isSubbundlePair₃,
      (v ℓ).ge.trans (w ℓ).ge (v ℓ).isSubbundlePair₃ (w ℓ).isSubbundlePair₃⟩) univ
    simp only [floor, bot_inf_eq, sup_bot] at p
    refine ⟨p.1, ?_⟩
    rw [p.2, prod_congr rfl fun ℓ _ => show character ⊥ (T ℓ) = character ⊥ (B ℓ) + character (B ℓ) (T ℓ) by ext <;> simp; ring, Fintype.prod_add]
    exact sum_congr rfl fun a _ => by simp [(k a).2, prod_ite, filter_not, compl_eq_univ_sdiff]
  have p := product (A := fun ℓ => if ℓ ∈ a then ⊥ else B ℓ) (B := fun ℓ => if ℓ ∈ a then B ℓ else T ℓ) (u := u) (r := r) d
    (fun ℓ => by split; exacts [Class.bot _, b ℓ]) (fun ℓ => by split; exacts [b ℓ, t ℓ]) (fun ℓ => by split; exacts [v ℓ, w ℓ]) univ
  have e : (univ.inf fun ℓ => if ℓ ∈ a then B ℓ else T ℓ) = Y a := by
    ext z; have k (ℓ) (m : z ∈ B ℓ) : z ∈ T ℓ := (w ℓ).isSubbundlePair₃.le m
    simp only [y, Lin.Sub.mem_inf, mem_finsetInf, mem_univ, true_imp_iff, apply_ite (z ∈ ·)]; grind
  simpa [floor, e, x, apply_ite (· ⊓ Y a), sup_ite, apply_ite₂ character, filter_not, compl_eq_univ_sdiff] using p

variable [Sheaves L] [Places L] {Z : Flow} {c : Curve L Z} [c.Spectral] [c.spectrum.Growth] {V : Vars c} {x : Axis c → c.spectrum.N}

theorem sup_inf_ambient_distrib {X Y : L.Sub ι} (h : V.SubsheafClass X) (k : V.SubsheafClass Y) : (X ⊔ Y) ⊓ V.amb.pow ι = X ⊓ V.amb.pow ι ⊔ Y ⊓ V.amb.pow ι := by
  rw [Lin.Sub.sup_eq_map, Lin.Sub.sup_eq_map, map_inf_ambient (Class.prod _ h k)]
  congr 1; ext; simp; tauto

variable (V x) in
def degree : Degree c.C.toClass V.sites :=
  let C : Class L :=
    { Mem {ι} _ X := V.SubsheafClass X ∧ V.Fin x (X ⊓ V.amb.pow ι)
      top := ⟨Class.top _, Class.inf _ (Class.top _) (Class.pow _ finite_ambient)⟩
      inf h k := ⟨Class.inf _ h.1 k.1, by rw [inf_inf_distrib_right]; exact Class.inf _ h.2 k.2⟩
      map h := ⟨Class.map _ h.1, by rw [map_inf_ambient h.1]; exact Class.map _ h.2⟩
      comap h := ⟨Class.comap _ h.1, by rw [comap_inf_pow]; exact Class.inf _ (Class.comap _ h.2) (Class.pow _ finite_ambient)⟩ }
  { C
    d {ι} _ X := V.deg x (X ⊓ V.amb.pow ι) + -V.deg x V.amb * rk X
    coef k o := ⟨sh_of_coef ⟨k, o⟩, Class.inf _ (fin_of_coef ⟨k, o⟩) (Class.pow _ finite_ambient)⟩
    closed {ι} _ := by
      refine SlopeInstability.IsClosedDegree.add ⟨⟨Flag.isLat_class C, by simp, fun h k => ?_, 0, fun _ h => deg_nonpos h.2 inf_le_right⟩, fun t => ?_⟩ (by fun_prop)
        (fun a b => by rw [← mul_add, ← mul_add, rk_sup_add_inf]) ⟨|-V.deg x V.amb| * Nat.card ι, fun a => by grw [← rk_le_card a, ← le_abs_self]; simp⟩ (by simp)
      · rw [sup_inf_ambient_distrib h.1 k.1, inf_inf_distrib_right]; exact deg_super h.2 k.2
      · simp only [C, and_assoc]; exact (V.closed_sh ι).inter ((V.isClosed_deg x t).preimage (f := (· ⊓ V.amb.pow ι)) (by fun_prop))
    stairs {ι _ P Q' Q A B} t k' k q a b p := by
      have co {Q : L.Sub ι} (k : c.C Q) (o : On Pᶜ Q) : V.Coef Q := ⟨k, On.mono o (Set.compl_subset_compl.2 t)⟩
      have amb : On P V.amb := Class.finsetInf _ fun F m => F.on_T ((V.sites_subset m).trans t)
      have e : stairs Q' Q A B ⊓ V.amb.pow ι = stairs Q' Q (A ⊓ V.amb.pow _) (B ⊓ V.amb.pow _) := by
        rw [stairs, sup_inf_ambient_distrib (Class.inf _ (sh_of_coef (co k' q.1)) (Class.pow _ b.1)) (Class.inf _ (sh_of_coef (co k q.2)) (Class.pow _ a.1))]
        simp [stairs, inf_assoc, pow_inf]
      have p' : PairOn P (A ⊓ V.amb.pow _) (B ⊓ V.amb.pow _) := ⟨Class.inf _ p.1 (Class.pow _ amb), Class.inf _ p.2 (Class.pow _ amb), inf_le_inf_right _ p.le⟩
      have a := a.2; have b := b.2
      rw [e, rk_stairs q p]
      generalize A ⊓ V.amb.pow _ = A at a p'; generalize B ⊓ V.amb.pow _ = B at b p'
      have ma := moving_of_subsheaf a.1; have mb := moving_of_subsheaf b.1
      have r' := rat_of_coef (co k' q.1); have r := rat_of_coef (co k q.2)
      have on {A : L.Sub Unit} (m : V.Mov A) := (V.lifts x).fits.on_ev m t
      have e : V.ev (V.lift x) (stairs Q' Q A B) = stairs Q' Q (V.ev (V.lift x) A) (V.ev (V.lift x) B) := by
        have := moving_of_rational r; have := moving_of_rational r'
        simp (disch := in_class) only [stairs, PHom.map_sup, PHom.map_inf, PHom.map_pow, ev_rat r, ev_rat r']
      have s := (adds_pow (X' := Q') (X := Q) ⟨(c.C.neutral k').1, (c.C.neutral k).1, q.le⟩ ⟨a.2.2, b.2.2, PHom.mono _ ma mb p'.le⟩
        (On.indep_compl (Class.prod _ (on ma p'.1) (on mb p'.2)) (Class.prod _ q.1 q.2)).symm).ht_eq
      rw [ht_inf_pow (c.C.neutral k).1 b.2.2 (On.indep_compl (on mb p'.2) q.2).symm, (c.C.neutral k).2, (c.C.neutral k').2] at s
      simp only [Vars.deg, e, rk_stairs q p']; rw [stairs]; linarith
    copy {g A} f h := by
      have k := copy_self f
      have e : perm g A ⊓ V.amb.pow Unit = perm g (A ⊓ V.amb.pow Unit) := by simp [← k.amb]
      simp only [C, e, Emb.rk_eq, add_left_inj]
      exact ⟨⟨k.sh_iff.2 h.1, ((k.agree x).fin ⟨h.2.1, inf_le_right⟩).2 h.2⟩, (k.agree x).deg ⟨h.2.1, inf_le_right⟩ h.2⟩ }

theorem degree_C {X : L.Sub ι} : (degree V x).C X ↔ V.SubsheafClass X ∧ V.Fin x (X ⊓ V.amb.pow ι) := .rfl
theorem degree_d (X : L.Sub ι) : (degree V x).d X = V.deg x (X ⊓ V.amb.pow ι) + -V.deg x V.amb * rk X := rfl
theorem slope_degree : (degree V x).slope = 0 := by simp [Degree.slope, degree_d]

variable (b : WeightedConfiguration.Bond c.spectrum) {F G : Λ → Axis c} {A : Finset Λ} {z : c.spectrum.N} {B : Λ → L.Sub Unit} {X Y : Finset Λ → L.Sub Unit}

theorem one_pair (d : Pairwise fun a b => Disjoint ((F a).sites ∪ (G a).sites) ((F b).sites ∪ (G b).sites)) (d' : ∀ ℓ, Disjoint (F ℓ).sites (G ℓ).sites)
    (inj : G.Injective) (wide : ∀ ℓ, 1 ≤ (F ℓ).width) (axes : V.axes = A.image G) (w : ∀ ℓ ∈ A, V.w (G ℓ) = 1) (probe : ∀ ℓ ∈ A, x (G ℓ) = z)
    (bond : ∀ ℓ, B ℓ = (G ℓ).Γ ((F ℓ).K b.ψ) ⊓ ((F ℓ).T 1 ⊓ (G ℓ).T 1)) (hy : ∀ a, Y a = a.inf B) (hx : ∀ a, X a = aᶜ.sup fun ℓ => B ℓ ⊓ Y a) :
    V.deg x V.amb ∈ Set.Icc (-(#A * reach z)) 0 ∧ (∀ a r, #A * reach z ≤ r → (degree V x).Bounded (X a) (Y a) r) ∧
      ∑ a, ((degree V x).d (Y a) - (degree V x).d (X a)) = 0 ∧
      (degree V x).d (Y A) - (degree V x).d (X A) = (rk (Y A) - rk (X A)) * (-(#A * (b.a * ‖z‖ ^ 2 / b.rank)) - V.deg x V.amb) := by
  have lifts := V.lifts x
  set D := V.lift x with hD
  let T (ℓ) := if ℓ ∈ A then (G ℓ).K (D (G ℓ)) ⊓ (G ℓ).T (1 + mass (D (G ℓ))) else ⊤
  let u (ℓ) := if ℓ ∈ A then -comass (D (G ℓ)) else 0
  let r (ℓ) := if ℓ ∈ A then reach z else 0
  let E (X : L.Sub Unit) := V.ev D (X ⊓ V.amb)
  have const (ℓ) : c.C (B ℓ) := by rw [bond]; in_class
  have on (ℓ) : On ((F ℓ).sites ∪ (G ℓ).sites) (B ℓ) := by rw [bond]; in_class <;> simp
  have n₁ (ℓ) := Within.neutral (Class.bot _) (c.C.neutral (const ℓ)) bot_le
  have n₂ (ℓ) := Within.neutral (c.C.neutral (const ℓ)) (Class.top _) le_top
  have link (ℓ) : V.SubsheafClass (B ℓ) ∧ On ((F ℓ).sites ∪ (G ℓ).sites) (V.ev D (B ℓ)) ∧ On ((F ℓ).sites ∪ (G ℓ).sites) (T ℓ) ∧
      Within ⊥ (V.ev D (B ℓ)) (u ℓ) (r ℓ) ∧ Within (V.ev D (B ℓ)) (T ℓ) (u ℓ) (r ℓ) ∧
      ht (V.ev D (B ℓ)) = rk (V.ev D (B ℓ)) * if ℓ ∈ A then comass (D (G ℓ)) + b.a * ‖z‖ ^ 2 / b.rank else 0 := by
    have f : (F ℓ).sites ⊆ V.sitesᶜ := Disjoint.subset_compl_right <| by
      simp only [Vars.sites, axes, Set.disjoint_iUnion_right, forall_mem_image]
      exact fun j _ => (eq_or_ne ℓ j).elim (· ▸ d' ℓ) fun e => (d e).mono Set.subset_union_left Set.subset_union_right
    by_cases m : ℓ ∈ A <;> simp only [T, u, r, m, ↓reduceIte]
    · have mem : G ℓ ∈ V.axes := axes ▸ mem_image_of_mem G m
      have rat : V.Rat ((F ℓ).K b.ψ) := ⟨Axis.alg_K _ _, Axis.on_K _ f⟩
      have co : V.Coef ((F ℓ).T 1) := ⟨Axis.const_T .., Axis.on_T _ f⟩
      have e : B ℓ = (G ℓ).Γ ((F ℓ).K b.ψ) ⊓ ((G ℓ).T (V.w (G ℓ))).pow Unit ⊓ (F ℓ).T 1 := by rw [bond, w ℓ m, pow_unit]; ac_rfl
      have k : V.ev D (B ℓ) = (G ℓ).Γ ((F ℓ).K b.ψ) ⊓ ((G ℓ).K (D (G ℓ)) ⊓ (G ℓ).T (1 + mass (D (G ℓ))) ⊓ (F ℓ).T 1) := by
        rw [e, PHom.map_inf _ (moving_of_subsheaf (sh_Γ mem rat)) (moving_of_subsheaf (sh_of_coef co)), lifts.fits.ev_Γ mem rat, ev_rat (rat_of_coef co), w ℓ m, pow_unit, inf_assoc]
      refine ⟨e ▸ Class.inf _ (sh_Γ mem rat) (sh_of_coef co), by rw [k]; in_class <;> simp, by in_class <;> simp, ?_⟩
      rw [← probe ℓ m, ← lifts.classOf mem]
      exact bond_slopes b (d' ℓ) (lifts.divisor mem) (wide ℓ) (w ℓ m ▸ (lifts.lt mem).le) rfl k
    · have co : V.Coef (B ℓ) := ⟨const ℓ, On.mono (on ℓ) <| Disjoint.subset_compl_right <| by
        simp only [Vars.sites, axes, Set.disjoint_iUnion_right, forall_mem_image]
        exact fun j k => (d (ne_of_mem_of_not_mem k m).symm).mono_right Set.subset_union_right⟩
      rw [ev_rat (rat_of_coef co), mul_zero]
      exact ⟨sh_of_coef co, on ℓ, Class.top _, n₁ ℓ, n₂ ℓ, (c.C.neutral (const ℓ)).2⟩
  choose sh o₁ o₂ w₁ w₂ height using link
  have shY (a) : V.SubsheafClass (Y a) := hy a ▸ Class.finsetInf _ fun ℓ _ => sh ℓ
  have shX (a) (s : Finset Λ) : V.SubsheafClass (s.sup fun ℓ => B ℓ ⊓ Y a) := Class.finsetSup _ fun ℓ _ => Class.inf _ (sh ℓ) (shY a)
  have mov {X : L.Sub Unit} (h : V.SubsheafClass X) := moving_of_subsheaf (Class.inf _ h V.subsheaf_ambient)
  have amb : V.ev D V.amb = univ.inf T := by
    rw [lifts.fits.eval_ambient, axes]; ext y; simp +contextual [T, apply_ite (fun X : L.Sub Unit => y ∈ X), w]
  obtain ⟨each, whole, sum⟩ := pieces d o₁ o₂ w₁ w₂ (X := fun a => E (X a)) (Y := fun a => E (Y a))
    (fun a => by
      simp only [E]; rw [PHom.map_inf _ (moving_of_subsheaf (shY a)) (moving_of_subsheaf V.subsheaf_ambient), amb, hy, PHom.map_finsetInf _ fun ℓ _ => moving_of_subsheaf (sh ℓ)])
    fun a => by
      rw [hx]
      induction aᶜ using Finset.induction with
      | empty => simp [E]
      | insert ℓ s _ ih =>
        have k := Class.inf _ (sh ℓ) (shY a)
        have e := sup_inf_ambient_distrib k (shX a s)
        simp only [pow_unit] at e
        simp only [sup_insert, ← ih]; simp only [E]
        rw [e, PHom.map_sup _ (mov k) (mov (shX a s)), inf_assoc, PHom.map_inf _ (moving_of_subsheaf (sh ℓ)) (mov (shY a))]
  have one := congrArg TrivSqZeroExt.fst (pieces d on (fun _ => Class.top _) n₁ n₂ (by simpa using hy) hx).2.2
  have ν : ∑ ℓ ∈ A, comass (D (G ℓ)) = V.ν D := by rw [Vars.ν, axes, sum_image inj.injOn]
  simp only [u, r, Fintype.sum_ite_mem, sum_neg_distrib, ν, sum_const, nsmul_eq_mul, ← amb] at each whole sum
  have shX (a) : V.SubsheafClass (X a) := hx a ▸ shX a aᶜ
  have rank {X} (h : V.SubsheafClass X) : rk (E X) = rk (X ⊓ V.amb) := PartialRankEmbedding.rk_eq _ (mov h)
  have val {X} (h : V.SubsheafClass X) : (degree V x).d X = V.ν D * rk (E X) - ht (E X) - V.deg x V.amb * rk X := by
    rw [degree_d, pow_unit, rank h, Vars.deg]; ring
  have top : V.deg x V.amb = V.ν D * rk (V.ev D V.amb) - ht (V.ev D V.amb) := by rw [PartialRankEmbedding.rk_eq _ (moving_of_subsheaf V.subsheaf_ambient)]; rfl
  have pos : 0 ≤ #A * reach z := mul_nonneg (by simp) (reach_nonneg z)
  have range : V.deg x V.amb ∈ Set.Icc (-(#A * reach z)) 0 := by
    have := whole.ge.le_deg whole.isSubbundlePair₃
    simp only [deg_zero, rk_bot, ht_bot] at this
    exact ⟨by nlinarith [rk_le_one (V.ev D V.amb)], deg_nonpos finite_ambient (by simp)⟩
  have mono {X Y} (h : V.SubsheafClass X) (k : V.SubsheafClass Y) (l : X ≤ Y) : E X ≤ E Y := PHom.mono _ (mov h) (mov k) (inf_le_inf_right _ l)
  have iff {X} : (degree V x).C X ↔ V.SubsheafClass X ∧ Bdl (E X) := by
    rw [degree_C, pow_unit]; exact and_congr_right fun h => ⟨(·.2.2), fun b => ⟨Class.inf _ h V.subsheaf_ambient, mov h, b⟩⟩
  refine ⟨range, fun a r le => ?_, ?_, ?_⟩
  · have k := (each a).1
    refine ⟨iff.2 ⟨shX a, k.isSubbundlePair₃.1⟩, iff.2 ⟨shY a, k.isSubbundlePair₃.2⟩, fun W m p q => ?_, fun W m p q => ?_⟩
    · have := k.le _ (iff.1 m).2 (mono (shX a) m.1 p) (mono m.1 (shY a) q)
      simp only [deg_zero] at this
      rw [val m.1, val (shX a)]; nlinarith [rk_mono p, range.1]
    · have := k.ge _ (iff.1 m).2 (mono (shX a) m.1 p) (mono m.1 (shY a) q)
      have e := Flag.rectangle q (le_top (a := V.amb))
      rw [← rank m.1, ← rank (shY a), inf_top_eq, inf_top_eq] at e
      simp only [deg_zero] at this
      rw [val m.1, val (shY a)]; nlinarith [rk_mono q, range.2]
  · obtain ⟨p, q⟩ := TrivSqZeroExt.ext_iff.1 sum
    simp only [TrivSqZeroExt.fst_sum, TrivSqZeroExt.snd_sum, fst_character, snd_character, sum_sub_distrib, rk_bot, ht_bot, Finset.inf_top, rk_top,
      Nat.card_unique, Nat.cast_one] at p q one
    simp only [val (shX _), val (shY _), sum_sub_distrib, ← mul_sum]
    linear_combination V.ν D * p + q - V.deg x V.amb * one - top
  · have := snd_prod (f := fun ℓ => if ℓ ∈ A then character ⊥ (V.ev D (B ℓ)) else character (V.ev D (B ℓ)) (T ℓ))
      (g := fun ℓ => -if ℓ ∈ A then comass (D (G ℓ)) + b.a * ‖z‖ ^ 2 / b.rank else 0) (fun ℓ => by by_cases m : ℓ ∈ A <;> simp [m, height, T, -neg_add_rev]) univ
    simp only [← (each A).2, fst_character, snd_character, sum_neg_distrib, Fintype.sum_ite_mem, sum_add_distrib, ν, sum_const, nsmul_eq_mul] at this
    have p : Y A ≤ V.amb := by
      rw [hy, Vars.amb, axes, inf_image]
      exact inf_mono_fun fun ℓ m => by rw [bond, Function.comp_apply, w ℓ m]; exact inf_le_right.trans inf_le_right
    have q : X A ≤ V.amb := hx A ▸ Finset.sup_le fun _ _ => inf_le_right.trans p
    rw [val (shX A), val (shY A)]
    rw [rank (shX A), rank (shY A), inf_eq_left.2 p, inf_eq_left.2 q] at this ⊢; linarith

end GaussianFoundations.Points.Construction.GaussianMixingBounds.Loss
