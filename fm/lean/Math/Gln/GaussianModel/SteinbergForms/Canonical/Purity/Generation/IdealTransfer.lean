import Gln.GaussianModel.SteinbergForms.Canonical.Purity.Generation.Corners
import Gln.GaussianModel.SteinbergForms.Crossing.Sections.ConstantRelations

namespace SteinbergForms.Canonical.Folding.Generate
open GaussianFoundations GaussianFoundations.Galois Maass RankTwoForms ValuedField Lin.Sub Filling Filter Topology PairedFactors
open SteinbergRankThree (Bop)
open Cover.Lengths (sections Reads value)
open SteinbergForms.Atom (rg range_mul_eq_image)
open Lin.Map (image_le_iff image_mono image_comp)
open Finset (univ mem_univ le_sup_of_le)
variable [SteinbergRankThree.Datum] {n : ℕ} [n.AtLeastTwo] {K : Lin} [Tensor K] [ValuedField K] {Y : Fibre n K} {s : Scales} {ι α : Type} [Finite ι] [Fintype α] {S U V : Set Site}
  {a b e δ θ ν ρ t u k w : ℝ} {F κ : Y.Pt → Bop K} {A B : Y.Pt → K.Sub Unit} {D E : Filling.Divisor n} {q : Bop K} {c : α → Bop K}
set_option linter.unusedSectionVars false

theorem dep_le_gens (p : 0 ≤ θ) {M : K.Mod ι} (i : M ≤ ball 0) (N) : dep θ M N ≤ θ * gens M N :=
  (dep_eq i N).trans_le <| le_trans (len_mono_right _ (sup_le le_sup_right (le_sup_of_le_left (by simpa using (twist θ).mono i)))) (len_sup_twist_le _ _ p)

theorem dep_sub_le_mul_excess_span (p : 0 ≤ θ) (M : K.Mod ι) (Z) : dep θ M (sub Z) ≤ θ * exc (span M) Z := by
  grw [← dep_inf_ball, dep_le_gens p inf_le_right, SteinbergForms.Pure.generators_le_excess₂ _ _, inf_le_left]

theorem excess_le_add_inf (X Z W : K.Sub ι) : exc X W ≤ exc X Z + exc (X ⊓ Z) W := by simpa using excess_triangle₄ X (X ⊓ Z) W

theorem excess_inf_pow₂ {X Z : K.Sub ι} {Q} (x : On S X) (z : On S Z) (o : On Sᶜ Q) : exc (X ⊓ Lin.Sub.pow ι Q) Z = rk Q * exc X Z := by
  rw [excess_eq_rank_sub_rank_inf₂, excess_eq_rank_sub_rank_inf₂, inf_right_comm, rk_inf_pow (On.indep_compl x o), rk_inf_pow (On.indep_compl (Class.inf _ x z) o)]; ring

theorem on_range₂ (o : q.On S) : On S (rg q) := Class.HasMap.image o (Class.top _)

theorem image_const {X} (o : q.On S) (d : Disjoint Y.sites S) (x : On Sᶜ X) (l : X ≤ Y.frame D) : (Y.act D D fun _ => q).image X = X ⊓ (rg q).pow _ := by
  simpa [span_smul, Bop.lattice] using congr(span $(act_const o d (lies_lat.2 x) (lat_mono l)))

theorem sections_inf (h : Fam Y U A) (k : Fam Y V B) : (sections Y D fun y => A y ⊓ B y) = sections Y D A ⊓ sections Y D B :=
  eq_of_forall_le_iff fun _ => by simp [sections, (h.reads.inf k.reads).value_eq, pow_inf, Lin.Map.preimage_inf, forall_and]; tauto

theorem exists_sections_semicontinuous (h : Fam Y U A) (cU : U.Countable) (D) (p : 0 < e) : ∃ C : ℝ, 0 ≤ C ∧ ∀ {V B Q}, Fam Y V B → On (Y.sites ∪ U)ᶜ Q →
    exc (sections Y D B ⊓ Lin.Sub.pow _ Q) (sections Y D A) ≤ C * (Y.gauss.mean fun y => exc (B y) (A y)) + rk Q * e := by
  obtain ⟨s, near⟩ := (Metric.tendsto_nhds.1 (h.reads.tendsto_sections (D := D)) e p).exists
  refine ⟨Nat.card (Cover.Lengths.Index Y s), by positivity, fun {V B Q} b o => (excess_le_add_inf _ ((Cover.Lengths.probe Y s D).preimage ((value Y A).pow _)) _).trans (add_le_add ?_ ?_)⟩
  · grw [inf_le_left, FilledFibreForms.excess_preimage₄, b.reads.image_sections, excess_pow, b.reads.excess_eq_gauss_mean h.reads]
  have := rk_nonneg Q
  grw [← near, ← excess_le_dist₂, ← excess_inf_pow₂ _ (h.reads.on_sections cU h.on) o]
  · exact excess_mono₃ (le_inf (inf_le_inf_right _ (inf_le_left.trans inf_le_left)) (inf_le_left.trans inf_le_right)) le_rfl
  rw [Cover.Lengths.preimage_probe_eq_inf_preimage_jet]
  exact Class.inf _ (On.inl (Y.on_frame D)) (Class.finsetInf _ fun _ _ => Class.HasMap.preimage (On.inl (Y.gauss.on_jet ..)) (Class.pow _ (h.reads.on cU h.on)))

variable (s) in
structure Trivial (V : Set Site) (B : Y.Pt → K.Sub Unit) (κ : Y.Pt → Bop K) (q : Bop K) (ν a b t δ ρ : ℝ) : Prop where
  countable : V.Countable
  disjoint : Disjoint Y.sites V
  fam : Fam Y V B
  form : Form Y s (t - a) κ
  on (y) : (κ y).On V
  source : q.lattice ≤ ball 0 ∧ q.On V ∧ q.rank ≤ ν
  le : b ≤ t
  into : (1 - ρ) * ν ≤ Y.gauss.mean fun y => exc (rg (κ y * q)) (B y)
  onto : exc (op Y s b t 1).range ((op Y s a t (κ * fun _ => q)).range ⊔ sec Y s t B) ≤ ν * δ

theorem excess_preimage_le₂ {f : Bop K} {Q M A B : K.Sub Unit} (d : Disjoint U V) (a : On U A) (b : On V B) (o : f.On V) (q : On V Q) :
    exc (Q ⊓ (Bop.val f).preimage (M ⊔ B)) A ≤ exc M (A ⊔ B) + (rk Q - exc ((Bop.val f).image Q) B) := by
  refine (excess_le_add_inf _ ((Bop.val f).preimage (A ⊔ B)) _).trans (add_le_add ?_ ?_)
  · grw [inf_le_right, FilledFibreForms.excess_preimage₄, image_le_iff.2 le_rfl, excess_sup_le₂, excess_eq_zero₂.2 (le_sup_right : B ≤ _), add_zero]
  have x := FilledFibreForms.excess_preimage₄ (Bop.val f) Q (A ⊔ B)
  have z := (excess_le_rk₂ ((Bop.val f).image Q) B).trans (Lin.Map.rk_image_le ..)
  rw [excess_eq_rank_sub_rank_inf₂, exc, sup_comm A, ← sup_assoc, (On.indep (Class.sup _ (Class.HasMap.image o q) b) a d.symm).rk_sup, (On.indep b a d.symm).rk_sup] at x
  grw [inf_le_left (a := Q), excess_eq_rank_sub_rank_inf₂, inf_assoc, inf_eq_right.2 (image_le_iff.1 (le_sup_of_le_left (Atom.image_le_self (o.mono d.subset_compl_left) a))), (On.indep q a d.symm).rk_inf, sup_comm A]
  unfold exc at z ⊢; nlinarith [rk_nonneg A]

variable (Y s) in
noncomputable def ideal (c : α → Bop K) (A : Y.Pt → K.Sub Unit) (t : ℝ) := univ.sup fun l => (op Y s t t fun _ => c l).image (sec Y s t A)

theorem on_ideal (h : Fam Y U A) (cU : U.Countable) (d : Disjoint Y.sites U) (o : ∀ l, (c l).On U) : On (Y.sites ∪ U) (ideal Y s c A t) :=
  Class.finsetSup _ fun l _ => Class.HasMap.image ((Frames.Acts.const ((o l).mono d.subset_compl_left)).on fun _ => o l) (h.reads.on_sections cU h.on)

theorem eventually_values (h : Fam Y U A) (cU : U.Countable) (a) (p : 0 < e) : ∀ᶠ ρ in 𝓝 0, ∀ {V B κ q ν b t δ M}, Trivial s V B κ q ν a b t δ ρ → Disjoint U V →
    Fam Y (U ∪ V) (fun _ => M) → (Y.gauss.mean fun y => exc M (A y ⊔ B y)) ≤ ρ * ν →
      exc ((op Y s b t 1).range ⊓ sec Y s t fun y => M ⊔ B y) ((op Y s a t (κ * fun _ => q)).image (sec Y s a A) ⊔ sec Y s t B) ≤ ν * (δ + e) := by
  obtain ⟨C, pC, robust⟩ := exists_sections_semicontinuous h cU (level s n a) (half_pos p)
  filter_upwards [(Continuous.tendsto' (f := fun ρ => C * (2 * ρ)) (by fun_prop) 0 0 (by simp)).eventually_le_const (half_pos p)] with ρ small V B κ q ν b t δ M T d m near
  have pν : 0 ≤ ν := (rk_nonneg _).trans T.source.2.2
  have fq : Form Y s 0 fun _ => q := .const T.source.1 (T.source.2.1.mono T.disjoint.subset_compl_left)
  have big := m.sup T.fam.inr
  have pre := T.form.preimage big fun y => (T.on y).mono le_sup_right
  have cut := (Fam.const (on_range₂ T.source.2.1) T.disjoint).inr.inf pre
  have far : Disjoint (Y.sites ∪ U) V := T.disjoint.union_left d
  have k := robust cut (On.compl (on_range₂ T.source.2.1) far)
  grw [Y.gauss.mean.mono (g := fun y => exc M (A y ⊔ B y) + (ν - exc (rg (κ y * q)) (B y))) fun y => (excess_preimage_le₂ d (h.on y) (T.fam.on y) (T.on y) (on_range₂ T.source.2.1)).trans
    (by rw [range_mul_eq_image]; gcongr; exact T.source.2.2), Weight.map_add, Weight.map_sub, mean_const, near, ← T.into, show rk (rg q) ≤ ν from T.source.2.2] at k
  grw [excess_le_add_inf _ ((op Y s a t (κ * fun _ => q)).range ⊔ sec Y s t B), mul_add]
  refine add_le_add ((excess_mono₃ inf_le_left le_rfl).trans T.onto) (le_trans ?_ (k.trans (by nlinarith)))
  rw [inf_assoc, inf_comm (sec Y s t _), sup_comm _ (sec Y s t B), sup_inf_assoc_of_le _ (T.fam.reads.sections_mono big.reads fun _ => le_sup_right)]
  grw [inf_le_right, excess_sup_le₂, excess_eq_zero₂.2 (le_sup_right : sec Y s t B ≤ _), zero_add, T.form.op_mul fq a a t le_rfl, image_comp _ _ (sec ..),
    image_const T.source.2.1 T.disjoint (On.compl (h.reads.on_sections cU h.on) far.symm) inf_le_left]
  refine (excess_mono₃ ?_ le_rfl).trans ((excess_image_le₂ (op Y s a t κ) (sec Y s a (fun y => rg q ⊓ (Bop.val (κ y)).preimage (M ⊔ B y)) ⊓ (rg q).pow _) le_sup_left).trans ?_)
  · rw [Lin.Map.range, image_comp, ← Lin.Map.image_inf_preimage, ← Lin.Map.range, ← (fq.acts a a).image_frame,
      image_const T.source.2.1 T.disjoint (On.compl (Y.on_frame _) T.disjoint.symm) le_rfl]
    refine image_mono _ (le_inf ?_ (inf_le_of_left_le inf_le_right))
    rw [sec, sections_inf (.const (on_range₂ T.source.2.1) T.disjoint) pre, big.reads.sections_preimage (T.form.acts a t le_rfl),
      SteinbergForms.Sections.sections_eq (On.compl (on_range₂ T.source.2.1) T.disjoint)]
    order
  simp [excess_eq_rank_sub_rank_inf₂, inf_assoc, inf_left_comm, inf_comm]

theorem eventually_slides (h : Fam Y U A) (cU : U.Countable) (dU : Disjoint Y.sites U) (o : ∀ l, (c l).On U) (form : Form Y s k F) (oF : ∀ y, (F y).On U)
    (near : dist (ideal Y s c A (k + u)) (op Y s u (k + u) F).range ≤ e) (p : 0 < e) :
    ∀ᶠ ρ in 𝓝 0, ∀ {V B κ q ν b t δ M} {z : Bop K}, Trivial s V B κ q ν (k + u) b t δ ρ → Disjoint U V → On (U ∪ V) M → (Y.gauss.mean fun y => exc M (A y ⊔ B y)) ≤ ρ * ν →
      z.On Y.sitesᶜ → (rg z ≤ univ.sup fun l => (Bop.val (c l)).image M) →
        exc (op Y s b t fun _ => z).range ((op Y s u t (F * (κ * fun _ => q))).range ⊔ sec Y s t B) ≤ ν * (Fintype.card α * (δ + e) + e) := by
  filter_upwards [eventually_values (s := s) h cU (k + u) p] with ρ H V B κ q ν b t δ M z T d oM close oz le
  have dis := dU.union_right T.disjoint
  have m : Fam Y _ fun _ => M := .const oM dis
  replace H := H T d m close
  have fq : Form Y s 0 fun _ => q := .const T.source.1 (T.source.2.1.mono T.disjoint.subset_compl_left)
  have act := (T.form.mul fq).acts (k + u) t
  have off : Off U (κ * fun _ => q) := fun y => ((T.on y).mul T.source.2.1).mono d.subset_compl_left
  have ac (l t) : Y.Acts (level s n t) (level s n t) fun _ => c l := .const ((o l).mono dU.subset_compl_left)
  have one : Y.Acts (level s n b) (level s n t) 1 := .one (s.div_mono fun _ => T.le)
  obtain ⟨x, ox, eq⟩ := exists_const (lat_le_ball M) Y.countable (lies_lat.2 (On.compl oM dis))
  obtain rfl : rg x = M := by simpa [Bop.lattice] using congr(span $eq)
  have range {z : Bop K} (o : z.On Y.sitesᶜ) : (op Y s b t fun _ => z).range = (op Y s b t 1).image (span (z.lattice • R Y s b)) := by
    rw [← act_const o disjoint_compl_right (by simpa using Y.on_frame _) le_rfl, span_act, span_lat, ← image_comp, ← one.act_mul (.const o), (one.mul (.const o)).image_frame, one_mul]
  have split : (op Y s b t fun _ => z).range ≤ univ.sup fun l => (op Y s t t fun _ => c l).image (op Y s b t fun _ => x).range := by
    have ax : Y.Acts (level s n b) (level s n t) fun _ => x := by simpa using one.mul (.const ox)
    have oo (l) := ((o l).mono dU.subset_compl_left).mul ox
    simp only [← image_comp, ← (ac ..).act_mul ax, Pi.mul_def, range (oo _), range oz, ← SteinbergForms.Sections.image_finsetSup]
    rw [← Hom.map_finsetSup, ← finsetSup_smul (I := fun l => (c l * x).lattice) fun l _ => Lies.apart (Lies.act (by simp) (oo l)) (lies_lat.2 (Y.on_frame _)) disjoint_compl_left, span_smul, span_smul]
    refine image_mono _ (inf_le_inf_left _ (pow_mono ?_)); simpa [Bop.lattice, Hom.map_finsetSup, ← image_comp] using! le
  grw [excess_triangle₄ _ ((op Y s _ t (κ * fun _ => q)).image (ideal Y s c A (k + u)) ⊔ sec Y s t B), mul_add ν, split]
  refine add_le_add ((excess_sup_le_card_mul (fun l => le_trans ?_ H) _).trans_eq (by simp; ring)) ?_
  · refine (excess_image_le₂ _ _ ?_).trans (excess_mono₃ (le_inf ((range ox).trans_le (image_mono _ le_top))
      (range_le_sections (by simpa using one.mul (.const ox)) (m.sup T.fam.inr) fun _ => le_sup_left)) le_rfl)
    rw [Lin.Map.image_sup, ← image_comp, ← (ac ..).act_mul act, ← (off.commute fun _ => o l).eq, act.act_mul (ac ..), image_comp]
    exact sup_le_sup (image_mono _ (le_sup_of_le (mem_univ l) le_rfl)) (T.fam.reads.act_sections (ac ..) fun y => On.indep (o l) (T.fam.on y) d)
  have far := (T.disjoint.union_left d).symm
  have o₁ := on_ideal (s := s) (t := k + u) h cU dU o
  have o₂ : On (Y.sites ∪ U) (op Y s u (k + u) F).range := Class.HasMap.image ((form.acts u (k + u)).on oF) (Class.top _)
  grw [excess_sup_le₂, excess_eq_zero₂.2 (le_sup_right : sec Y s t B ≤ _), add_zero, ← (off.commute oF).eq, (T.form.mul fq).op_mul form u (k + u) t, T.form.op_mul fq _ (k + u) t le_rfl]
  simp only [image_comp]
  grw [excess_image_le₂ _ _ le_sup_left, image_const T.source.2.1 T.disjoint (On.compl o₁ far) (Finset.sup_le fun _ _ => (ac ..).image_le _),
    image_const T.source.2.1 T.disjoint (On.compl o₂ far) ((form.acts u (k + u)).image_le _), ← T.source.2.2, ← near, ← excess_le_dist₂]
  · exact le_of_eq_of_le (by simp [excess_eq_rank_sub_rank_inf₂, inf_assoc, inf_left_comm, inf_comm]) (excess_inf_pow₂ o₁ o₂ (On.compl (on_range₂ T.source.2.1) far.symm)).le
  all_goals exact rk_nonneg _

end SteinbergForms.Canonical.Folding.Generate
