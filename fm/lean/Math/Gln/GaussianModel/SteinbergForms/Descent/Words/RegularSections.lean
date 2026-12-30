import Gln.GaussianModel.SteinbergForms.Descent.Words.CubeRanks
import Gln.GaussianModel.SteinbergForms.Descent.Words.StarCoranks
import Gln.GaussianModel.SteinbergForms.Descent.Words.Forests
import Gln.GaussianModel.SteinbergForms.Cycles.ScalarSections.CubeCohomology
import Gln.GaussianModel.SteinbergForms.Cycles.ScalarSections.GeneralSection
import Gln.GaussianModel.SteinbergForms.Cycles.Flatness.LeafCube
import Gln.GaussianModel.MaassForms.RichFields.Hall

noncomputable section

namespace SteinbergForms.ModuleWords
open GaussianFoundations GaussianFoundations.Galois Maass Filter Topology Finset
open Minors.Modules (Plain on_D)
variable {Ω : Lin} [Tensor Ω] [Complete Ω] [IsRich Ω] {G : DimGroup} {P I J ι : Type} [MulAction G P] {S : Variety Ω G P} [S.Smooth] {k : S.Ground}
  [Fintype J] [DecidableEq J] [Fintype I] [Fintype ι] {R Q : Set Site} {t u δ ε : ℝ}
set_option linter.unusedSectionVars false

variable (B : Family J k) (M : J → Frame Ω G P) (α : Cell G)

structure Sections (u δ : ℝ) extends Choice B.zone (B.frame · |>.space) fun _ => u * α.area where
  const (j : J) : k.const (sub j)
  best (j : J) {Q : Set Site} {E X Z y : Ω.Sub Unit} : Q.Countable → Disjoint ((M j).sites ∪ B.zone j ∪ spare j) Q → On (B.zone j ∪ spare j ∪ Q)ᶜ X →
    On (B.zone j ∪ spare j ∪ Q)ᶜ Z → On ((M j).sites ∪ B.zone j ∪ spare j)ᶜ E → X ≤ E → RelationsCompatible E Z → On (B.zone j ∪ Q) y → y ≤ (B.frame j).space →
      rk y = u * α.area → exc (X ⊓ y) ((M j).D (B.frame j) α ⊔ Z) ≤ exc (X ⊓ sub j) ((M j).D (B.frame j) α ⊔ Z) + δ * rk E

variable {B M α}

@[simps!] def Sections.comap (x : Sections B M α u δ) (e : I → J) (i : e.Injective) : Sections (B.comap e i) (M <| e ·) α u δ :=
  ⟨⟨(x.sub <| e ·), (x.spare <| e ·), fun _ => x.countable _, fun _ _ => x.fresh .., fun _ _ n => x.disjoint (i.ne n), fun _ => x.on_sub _, fun _ => x.le _,
    fun _ => x.rk_sub _⟩, fun _ => x.const _, fun _ => x.best _⟩

theorem rk_space_pos (T : Frame Ω G P) : 0 < rk T.space := T.rk_space ▸ mul_pos T.unit_pos (G.vol_pos T.width_pos)

theorem thin_sections (m : ∀ j, M j ∈ k.frames ∧ Disjoint (M j).sites (B.zone j)) (p : 0 ≤ u) :
    ∀ᶠ α in G.thin, ∀ δ > 0, ∀ R : Set Site, R.Countable → ∃ x : Sections B M α u δ, ∀ j, Disjoint R (x.spare j) := by
  filter_upwards [eventually_all.2 fun j => (Cell.tendsto_area_thin.const_mul u).eventually_le_const ((mul_zero u).trans_lt (rk_space_pos (B.frame j))),
    eventually_all.2 fun j => (S.thin_fits (k.subset (m j).1)).and (S.thin_fits (k.subset (B.mem j)))] with α l f δ d R c
  obtain ⟨x, a, b, h⟩ : ∃ x : Choice B.zone (B.frame · |>.space) fun _ => u * α.area, (∀ j, k.const (x.sub j)) ∧ (∀ j, Disjoint R (x.spare j)) ∧
      ∀ j, ∃ C, IsHall (B.zone j) (x.spare j) (B.frame j).space (x.sub j) (δ / 2) C ∧ ∃ D, C D ∧ dist ((M j).D (B.frame j) α) D < δ / 2 := by
    obtain ⟨Q, dQ, h⟩ := Scalar.exists_pairwise_disjoint (p := fun j Q => Disjoint (R ∪ B.sites) Q ∧ ∃ x C, k.const x ∧ rk x = u * α.area ∧
        IsHall (B.zone j) Q (B.frame j).space x (δ / 2) C ∧ ∃ D, C D ∧ dist ((M j).D (B.frame j) α) D < δ / 2) fun j U cU =>
      have ⟨Q, x, C, a, r, far, h, near⟩ := HallLemma.general (J := fun _ : Unit => (M j).D (B.frame j) α) k.rich (B.countable j) (cU.union (c.union B.countable_sites))
        (k.const_space (B.mem j)) (B.on_space j) (mul_nonneg p α.area_nonneg) (l j) (half_pos d)
          fun _ => le_baseConstantPart (k.const_D (m j).1 (B.mem j) ((m j).2.mono_right (B.subset j)) (f j).1 (f j).2)
      ⟨Q, h.countable, far.mono_left Set.subset_union_left, far.mono_left Set.subset_union_right, x, C, a, r, h, (near ()).2⟩
    choose far x C a r h near using h
    exact ⟨⟨x, Q, (h · |>.countable), fun i j => (far j).mono_left (Set.subset_union_of_subset_right (B.zone_subset i) _), dQ, (h · |>.on_sites), (h · |>.le), r⟩, a,
      (far · |>.mono_left Set.subset_union_left), fun j => ⟨_, h j, near j⟩⟩
  refine ⟨⟨x, a, fun j Q E X Z y cQ dQ oX oZ oE le neat oy l r => ?_⟩, b⟩
  obtain ⟨C, hall, D, c, near⟩ := h j; clear a b h f
  obtain ⟨U, cU, oU⟩ := exists_on D; obtain ⟨V, cV, oV⟩ := exists_on E
  obtain ⟨g, fix, far⟩ := exists_perm_disjoint (A := U \ ((M j).sites ∪ B.zone j ∪ x.spare j)) (((M j).countable.union (B.countable j)).union (x.countable j))
    (cV.union cQ) (cU.mono Set.sdiff_subset) Set.disjoint_sdiff_left
  have oD : On ((M j).sites ∪ B.zone j ∪ x.spare j) ((M j).D (B.frame j) α) := On.inl (on_D Set.subset_union_left ((B.subset j).trans Set.subset_union_right))
  have e₁ := Site.image_of_fix (S := B.zone j) fun x m => fix x (.inl (.inr m)); have e₂ := Site.image_of_fix (S := x.spare j) fun x m => fix x (.inr m)
  obtain ⟨D, rfl⟩ : ∃ A, perm g A = D := ⟨_, perm_perm_inv g D⟩
  have o : On ((V ∪ Q) \ ((M j).sites ∪ B.zone j ∪ x.spare j))ᶜ D := On.mono (on_perm.1 oU) fun s m n =>
    far.notMem_of_mem_right ⟨s, n.1, rfl⟩ ⟨m, fun h => n.2 (g.injective (fix _ h) ▸ h)⟩
  rw [← On.fixed oD fix, Emb.dist_eq] at near
  have move {A B : Ω.Sub Unit} (a : Indep E A) (b : Indep E B) (w) : exc (X ⊓ w) (A ⊔ Z) ≤ exc (X ⊓ w) (B ⊔ Z) + exc B A * rk E := by
    refine (excess_triangle₄ _ (E ⊓ (Z ⊔ B)) _).trans (add_le_add (quotRank_le_of_inf_le (inf_le_inf (inf_le_left.trans le) (sup_comm ..).le)) ?_)
    grw [neat.eq b, ← quotRank_inf_eq_mul_rk b.symm a.symm, inf_le_right (b := Z), sup_comm, inf_comm, excess_sup_right_le]
  replace oX := On.image oX g; replace oZ := On.image oZ g; replace oy := On.image oy g
  have oQ := On.image (show On Qᶜ D by sites) g
  simp only [Set.image_compl_eq g.bijective, Set.image_union, e₁, e₂] at oX oZ oy oQ
  have a := excess_le_hallRank (X := perm g X) (J := perm g D ⊔ perm g Z) (B.on_space j) oy
    (((perm g).mono l).trans_eq (On.fixed (On.inl (On.inr (B.on_space j))) fix)) (by sites) (by sites)
  have b := hall.hall (X := perm g X) (by sites) (C.sup c (hall.off (X := perm g Z) (by sites)))
  rw [x.rk_sub] at b; rw [Emb.rk_eq, r] at a; replace a := a.trans b
  rw [← On.fixed (X := x.sub j) (by sites [x.on_sub j]) fix] at a; simp only [pow_unit, ← Hom.map_inf, ← Hom.map_sup, Emb.excess_hom_eq, Emb.rk_eq] at a
  have i : Indep E D := by sites
  have j := (On.indep_compl oD oE).symm
  rw [dist_eq_excess_add_excess] at near; linarith [move j i y, move i j (x.sub ‹J›), mul_le_mul_of_nonneg_right near.le (rk_nonneg E), mul_le_mul_of_nonneg_left (rk_mono le) d.le]

namespace Tree
variable (X : Tree S t) (v : J → X.V) (b : Finset X.E) (s : Finset J) (e : I ↪ s)

variable (α) in
def twigs : Twigs G (X.V ⊕ s) (b ⊕ s) I where
  src := .inl ∘ Sum.elim (X.W.src ·) (v ·)
  tip := Sum.map (X.W.tip ·) id
  cell := Sum.elim (X.W.cell ·) fun _ => α
  injective := (X.W.injective.comp Subtype.val_injective).sumMap Function.injective_id
  depth := have ⟨d, h⟩ := X.W.depth; ⟨Sum.elim d fun c => d (v c) + 1, Sum.forall.2 ⟨(h ·), fun _ => Nat.lt_succ_self _⟩⟩
  thin := univ.map .inr
  edges i := {.inr (e i)}
  subset := by simp
  disjoint i j n := by simpa
  leaf {c} h := by obtain ⟨c, -, rfl⟩ := Finset.mem_map.1 h; exact fun _ => Sum.inl_ne_inr

variable (B) in
def frames : X.V ⊕ s → Frame Ω G P := Sum.elim X.T.frame (B.frame ·)

theorem joint_frames : Frame.joint (X.frames B s) = X.T.space ⊓ s.inf (B.frame · |>.space) := by ext; simp [Frame.joint, frames, Tuple.space]

variable (B t) in
def maximalWidth : Width := (fun _ => |t| + 1) + ∑ j, (B.frame j).width

theorem thin_fits (w : ∀ j a, 2 ≤ (M j).width a) {η} (p : 0 < η) : ∀ᶠ α in G.thin, ∀ (X : Tree S t) (v : J → X.V), (∀ j, X.T.frame (v j) = M j) →
    Disjoint X.T.sites B.sites → ∀ {I : Type} [Fintype I] b (s : Finset J) (e : I ↪ s), (X.twigs α v b s e).Fits S.toFrames (X.frames B s) η (maximalWidth t B) := by
  have lim (a) := (tendsto_pi_nhds.1 (Cell.tendsto_peak_thin (G := G)) a).const_mul (S.bound * Fintype.card J)
  filter_upwards [eventually_all.2 fun a => (lim a).eventually_le_const (show _ < (1 : ℝ) by simp), eventually_all.2 fun j => (S.thin_fits (k.subset (B.mem j))).and
    ((Cell.thin_peak_le (w := η • (M j).width) fun a => mul_pos p (Frame.width_pos _ a)).and
      (Cell.thin_peak_le (w := η • (B.frame j).width) fun a => mul_pos p (Frame.width_pos _ a)))] with α small f X v m d I _ b s e
  have pos (j) (_ : j ∈ univ) : 0 ≤ (B.frame j).width := fun a => (Frame.width_pos _ a).le
  refine ⟨⟨⟨Sum.rec (X.frame · |>.1) fun j => k.subset (B.mem j), ?_⟩, Sum.rec (X.small ·) fun j => ⟨1, 1, .inl (by simpa using! (f j).1.small)⟩, ?_⟩,
    Sum.rec (fun v => le_add_of_le_of_nonneg (fun a => ((X.frame v).2 a).2.trans ((le_abs_self _).trans (by simp))) (sum_nonneg pos))
      fun j => le_add_of_nonneg_of_le (fun _ => by dsimp; positivity) (single_le_sum pos (mem_univ j.1)), 
    fun {c} h => by obtain ⟨j, -, rfl⟩ := Finset.mem_map.1 h; exact (f j).1.small,
    fun {c} h => by obtain ⟨j, -, rfl⟩ := Finset.mem_map.1 h; exact ⟨(f j).2.1.trans_eq congr(η • $((m j).symm).width), (f j).2.2⟩⟩
  · rintro (a | a) (b | b) n
    exacts [X.T.disjoint (by simpa using n), d.mono (X.T.subset_sites a) (B.frame_subset b), d.symm.mono (B.frame_subset a) (X.T.subset_sites b),
      B.tuple.disjoint (by simpa using n)]
  classical
  rintro (z | j) a <;> rw [Pi.smul_apply, smul_eq_mul, load_eq, Fintype.sum_sum_type]; swap
  · simpa [twigs, frames] using (f j).1.wide a
  have n (ψ : Cell G) (p : Prop) [Decidable p] : 0 ≤ if p then ψ.peak a else 0 := by split; exacts [ψ.peak_nonneg a, le_rfl]
  refine (mul_le_mul_of_nonneg_left (add_le_add (b := X.W.load z a) (d := if ∃ j, v j = z then Fintype.card J * α.peak a else 0) ?_ ?_) S.bound_pos.le).trans ?_
  · rw [load_eq]; refine le_trans ?_ (sum_le_univ_sum_of_nonneg (s := b) fun _ => n ..)
    rw [← sum_coe_sort b]; exact (sum_congr rfl (by simp [twigs])).le
  · split
    · refine (sum_le_card_nsmul _ _ (α.peak a) fun _ _ => by split; exacts [le_rfl, α.peak_nonneg a]).trans ?_
      rw [nsmul_eq_mul]; exact mul_le_mul_of_nonneg_right (by simpa using card_le_univ s) (α.peak_nonneg a)
    · next h => exact (sum_eq_zero fun j _ => if_neg (by simpa [twigs] using not_exists.1 h j)).le
  split
  · next h => obtain ⟨j, rfl⟩ := h; change _ ≤ (X.T.frame _).width a; rw [m]; linarith [w j a, X.load (v j) a, small a]
  · simpa using! X.wide.wide z a

theorem plain_edges : Plain (Minors.Modules.factors X.T) (b.sup X.edge) := .finsetSup fun _ _ => .D (.inl ⟨_, rfl⟩) (.inl ⟨_, rfl⟩) _
theorem cuts : Minors.Modules.Cuts (Minors.Modules.factors X.T) X.T.space := .finsetInf fun v _ => .frame (Minors.Modules.factors X.T) v

theorem inf_relations_of_disjoint_sites (d : Disjoint X.T.sites B.sites) (b : Finset X.E) : letI T := X.T.space ⊓ s.inf (B.frame · |>.space)
    letI D := s.sup fun j => (X.T.frame (v j)).D (B.frame j) α; T ⊓ (D ⊔ b.sup X.edge) = T ⊓ (D ⊔ X.T.space ⊓ b.sup X.edge) := by
  simp only [inf_right_comm X.T.space (s.inf _)]
  rw [← inf_sup_assoc_of_le _ (inf_le_left (a := X.T.space) (b := b.sup X.edge)),
    (X.cuts (.finsetSup fun j _ => .D (.inl ⟨_, rfl⟩) (.inr (d.symm.mono_left (B.frame_subset j))) _)).2 (X.plain_edges b)]

theorem exists_cut [LinearOrder I] (unit : ∀ j, (B.frame j).unit = u) {r} (h : (X.twigs α v b s e).CohLe (X.frames B s) 1 (range (Fintype.card I)) r) (p : 0 < ε) :
    letI f (s : Finset J) (Z) := exc (X.T.space ⊓ s.inf (B.frame · |>.space)) ((s.sup fun j => (X.T.frame (v j)).D (B.frame j) α) ⊔ b.sup X.edge ⊔ Z)
    Disjoint X.T.sites B.sites → ∃ y : (X.twigs α v b s e).Sections (X.frames B s) 1, (∀ v i, Disjoint (X.frames B s v).sites (y.spare i)) ∧
      f s (univ.sup (X.T.space ⊓ s.inf (B.frame · |>.space) ⊓ y.sub ·)) ≤
        ∑ c : Finset I, (-1) ^ #c * (f (s \ c.map (e.trans (.subtype _))) ⊥ * (u * α.area) ^ #c) + (r + ε) := by
  intro d
  obtain ⟨y, off, h⟩ := h ε p
  let A (c : Finset I) := Frame.joint (X.frames B s) ⊓ cᶜ.inf y.sub
  let Z (s : Finset J) := (s.sup fun j => (X.T.frame (v j)).D (B.frame j) α) ⊔ b.sup X.edge
  have rel (c) : (X.twigs α v b s e).rel (X.frames B s) c = Z (s \ cᶜ.map (e.trans (.subtype _))) := eq_of_forall_ge_iff fun Y => by
    simp only [Twigs.rel, Finset.sup_le_iff, Finset.mem_filter]
    have k (j m i) : e i = ⟨j, m⟩ ↔ (e i).1 = j := Subtype.ext_iff
    have k' (j m i) : ⟨j, m⟩ = e i ↔ (e i).1 = j := eq_comm.trans (k j m i)
    simp [twigs, frames, Z, edge, Forest.diag, k', not_imp_not]; simp only [k]; exact and_comm
  have a : Monotone A := fun _ _ l => inf_le_inf_left _ (inf_mono (compl_subset_compl.2 l))
  have sum := SteinbergForms.Cube.sum_coh (B := (X.twigs α v b s e).rel (X.frames B s)) a fun _ _ l => by simp only [rel, Z]; gcongr
  have oy (i) : On ((B.frame (e i)).sites ∪ y.spare i) (y.sub i) := by simpa [Twigs.sites, twigs, frames] using y.on_sub i
  have ly (i) : y.sub i ≤ (B.frame (e i)).space := by simpa [Twigs.space, twigs, frames] using y.le i
  have far (i) {v} (n : v ≠ .inr (e i)) : (X.frames B s v).sites ⊆ ((B.frame (e i)).sites ∪ y.spare i)ᶜ := Disjoint.subset_compl_right <| .union_right (by
    rcases v with v | j; exacts [d.mono (X.T.subset_sites v) (B.frame_subset _), B.tuple.disjoint (by simpa using n)]) (off v i)
  have oE (i) {c : Finset J} (l : c ⊆ s) (n : (e i).1 ∉ c) : On ((B.frame (e i)).sites ∪ y.spare i)ᶜ (X.T.space ⊓ c.inf (B.frame · |>.space)) ∧
      On ((B.frame (e i)).sites ∪ y.spare i)ᶜ (Z c) :=
    have a (v) := far i (v := .inl v) nofun; have b (j m) := far i (v := .inr ⟨j, l m⟩) fun h => n (Sum.inr.inj h ▸ m)
    ⟨Class.inf _ (Class.finsetInf _ fun v _ => On.mono (Frame.on_space _) (a v)) (Class.finsetInf _ fun j m => On.mono (Frame.on_space _) (b j m)),
      Class.sup _ (Class.finsetSup _ fun j m => on_D (a _) (b j m)) (Class.finsetSup _ fun _ _ => on_D (a _) (a _))⟩
  have term (c : Finset I) : exc (A cᶜ) ((X.twigs α v b s e).rel (X.frames B s) cᶜ) =
      exc (X.T.space ⊓ (s \ c.map (e.trans (.subtype _))).inf (B.frame · |>.space)) (Z (s \ c.map (e.trans (.subtype _)))) * (u * α.area) ^ #c := by
    have o (i) (m : i ∈ c) := oE i (c := s \ c.map (e.trans (.subtype _))) sdiff_subset (notMem_sdiff_of_mem_right (mem_map_of_mem _ m))
    have r (c : Finset I) : rk (c.inf y.sub) = (u * α.area) ^ #c := by
      induction c using Finset.induction_on with
      | empty => simp
      | insert i c n h =>
        rw [inf_insert, Indep.rk_inf, h, y.rk_sub, card_insert_of_notMem n, pow_succ']; · simp [Twigs.jets, twigs, frames, unit]
        refine On.indep_compl (oy i) (Class.finsetInf _ fun j m => On.mono (oy j) ?_)
        have n := ne_of_mem_of_not_mem m n
        exact Set.union_subset (far i (v := .inr (e j)) (by simpa)) ((off (.inr (e i)) j).symm.union_right (y.disjoint n)).subset_compl_right
    rw [← r, ← quotRank_inf_eq_mul_rk (Indep.symm ((Apart _).finsetInf fun i m => On.indep_compl (oy i) (o i m).1))
      (Indep.symm ((Apart _).finsetInf fun i m => On.indep_compl (oy i) (o i m).2)), rel]
    simp only [A, compl_compl, joint_frames, inf_assoc]; congr 2
    refine le_antisymm (inf_le_inf_right _ (inf_mono sdiff_subset)) (le_inf (Finset.le_inf fun j m => ?_) inf_le_right)
    by_cases n : j ∈ c.map (e.trans (.subtype _))
    · obtain ⟨i, z, rfl⟩ := Finset.mem_map.1 n; exact inf_le_right.trans ((inf_le z).trans (ly i))
    · exact inf_le_left.trans (inf_le (mem_sdiff.2 ⟨m, n⟩))
  refine ⟨y, off, le_trans (excess_mono₃ (by simp [A, joint_frames]) (sup_le_sup (by simp [rel, Z]) (sup_mono_fun fun i _ => by simp [A, joint_frames])))
    ((SteinbergForms.Cube.coh_top A ((X.twigs α v b s e).rel (X.frames B s))).trans ?_)⟩
  have sign (c : Finset I) : (-1 : ℝ) ^ Fintype.card I * (-1) ^ #cᶜ = (-1) ^ #c := by
    rw [← c.card_add_card_compl, pow_add, mul_assoc, ← mul_pow]; simp
  replace sum := congr((-1) ^ Fintype.card I * $sum)
  rw [← compl_bijective.sum_comp, sum_range_succ, mul_add, mul_sum, mul_sum, ← mul_assoc, ← mul_pow] at sum
  simp only [← mul_assoc _ ((-1 : ℝ) ^ _), sign, term, neg_mul_neg, one_mul, one_pow, ← pow_add] at sum
  simp only [sup_bot_eq]; grw [← sum, ← h]
  rw [add_right_comm, le_add_iff_nonneg_left, ← sum_add_distrib]
  refine sum_nonneg fun n _ => ?_
  obtain p | p := neg_one_pow_eq_or ℝ (Fintype.card I + n) <;> simp [p, Twigs.coh, A, SteinbergForms.Cube.coh_nonneg]

end Tree

theorem Sections.replace (x : Sections B M α u δ) {s : Finset J} (e : I ↪ s) {y : I → Ω.Sub Unit} {Q : I → Set Site} {E E' Z : Ω.Sub Unit}
    (lZ : Z ≤ E) (lE : E ≤ E') (o' : ∀ j, On (R \ (M j).sites) E') (count : ∀ i, (Q i).Countable)
    (h : ∀ i, On (B.zone (e i) ∪ Q i) (y i) ∧ y i ≤ (B.frame (e i)).space ∧ rk (y i) = u * α.area) (d : Pairwise fun i j => Disjoint (Q i) (Q j))
    (far : ∀ i j, Disjoint (R ∪ B.zone j ∪ x.spare j) (Q i)) (off : ∀ j, Disjoint R (B.zone j ∪ x.spare j)) (m : ∀ j, (M j).sites ⊆ R) (oE : On R E) (oZ : On R Z) :
    letI T := E ⊓ s.inf (B.frame · |>.space); letI f (y : I → _) := exc T ((s.sup fun j => (M j).D (B.frame j) α) ⊔ Z ⊔ univ.sup (T ⊓ y ·))
    f (x.sub <| e ·) ≤ f y + Fintype.card I * (δ * rk E') := by
  classical
  let W (i) := B.zone (e i) ∪ x.spare (e i) ∪ Q i
  have r (i) : R ⊆ (W i)ᶜ := by have := far i (e i); have := off (e i); unfold W; clear d; sites
  have z (i) {j} (n : j ≠ (e i).1) : B.zone j ∪ x.spare j ⊆ (W i)ᶜ := by
    have := far i j; have := B.disjoint n; have := x.disjoint n; have := x.fresh j (e i); have := x.fresh (e i) j; unfold W; clear d; sites
  set T := E ⊓ s.inf (B.frame · |>.space); set D := fun j => (M j).D (B.frame j) α
  suffices ∀ c : Finset I, exc T (s.sup D ⊔ Z ⊔ univ.sup (T ⊓ c.piecewise (x.sub <| e ·) y ·)) ≤ exc T (s.sup D ⊔ Z ⊔ univ.sup (T ⊓ y ·)) + #c * (δ * rk E') by
    simpa using this univ
  intro c; induction c using Finset.induction_on with
  | empty => simp
  | insert i c n ih =>
    let N := (B.frame (e i)).space; let X := E ⊓ (s.erase (e i)).inf (B.frame · |>.space)
    let Y := (univ.erase i).sup (X ⊓ c.piecewise (x.sub <| e ·) y ·); let K := (s.erase (e i)).sup D ⊔ Z
    have z' {j} (m : j ∈ s.erase (e i)) := Set.subset_union_left.trans (z i (ne_of_mem_erase m))
    have oX : On (W i)ᶜ X := Class.inf _ (On.mono oE (r i)) (Class.finsetInf _ fun j m => On.mono (B.on_space j) (z' m))
    have oK : On (W i)ᶜ K := Class.sup _ (Class.finsetSup _ fun j h => on_D ((m j).trans (r i)) ((B.subset j).trans (z' h))) (On.mono oZ (r i))
    have oY (j) (m : j ∈ univ.erase i) : On (W i)ᶜ (X ⊓ c.piecewise (x.sub <| e ·) y j) := Class.inf _ oX <| by
      have n := ne_of_mem_erase m; have a := z i (j := e j) (by simpa)
      unfold piecewise; split
      exacts [On.mono (x.on_sub _) a, On.mono (h j).1 (Set.union_subset (Set.subset_union_left.trans a)
        (((far j (e i)).symm.mono_right (Set.union_subset_union_left _ Set.subset_union_right)).union_right (d n)).subset_compl_right)]
    have iN {Y : Ω.Sub Unit} (o : On (W i)ᶜ Y) : Indep N Y := On.indep_compl (On.inl (On.inl (B.on_space _))) o
    have eT : T = N ⊓ X := by rw [inf_left_comm, ← inf_insert (f := (B.frame · |>.space)), insert_erase (e i).2]
    have eD : s.sup D ⊔ Z = D (e i) ⊔ K := by rw [← sup_assoc, ← sup_insert, insert_erase (e i).2]
    have key (w : I → Ω.Sub Unit) (l : w i ≤ N) (p : ∀ j ≠ i, w j = c.piecewise (x.sub <| e ·) y j) :
        exc T (s.sup D ⊔ Z ⊔ N ⊓ Y) = exc T (s.sup D ⊔ Z ⊔ univ.sup (T ⊓ w ·)) + exc (X ⊓ w i) (D (e i) ⊔ (K ⊔ Y)) := by
      refine (exc_eq_exc_sup_add (inf_le_left (b := w i)) _).trans (congrArg₂ _ (congrArg _ ?_) ?_)
      · rw [← insert_erase (mem_univ i), sup_insert, sup_assoc (_ ⊔ Z), sup_comm (N ⊓ Y), isProduct_inf.flip.finsetSup fun j m => iN (oY j m)]
        congr 2; exact sup_congr rfl fun j m => by rw [p j (ne_of_mem_erase m), eT, ← inf_assoc N X]
      rw [eD, eT, inf_assoc, inf_eq_right.2 (inf_le_right.trans l), ← sup_assoc _ K]
      refine (excess_mono₃ le_rfl (sup_le_sup_left inf_le_right _)).antisymm' (quotRank_le_of_inf_le ((inf_le_inf_right _ (inf_le_right.trans l)).trans ?_))
      exact (((RelationsCompatible.of_le (Frame.D_le_right ..)).sup (iN oK)).eq (iN (Class.finsetSup _ oY))).trans_le (sup_le_sup_right inf_le_right _)
    have a := key (c.piecewise (x.sub <| e ·) y) (by simpa [n] using (h i).2.1) fun _ _ => rfl
    have b := key ((insert i c).piecewise (x.sub <| e ·) y) (by simpa using x.le (e i)) fun j n => by simp [piecewise, n]
    rw [piecewise_eq_of_notMem _ _ _ n] at a; rw [piecewise_insert_self] at b
    have lX : X ≤ E' := inf_le_left.trans lE
    have := x.best (e i) (count i) ((far i (e i)).mono_left (by grw [m])) oX (Class.sup _ oK (Class.finsetSup _ oY))
      (by have a := o' (e i); have b := off (e i); clear * - a b; sites) lX (by
        rw [sup_assoc, sup_comm]
        exact (RelationsCompatible.of_le (sup_le (lZ.trans lE) (Finset.sup_le fun _ _ => inf_le_left.trans lX))).sup (Indep.symm ((Apart _).finsetSup fun j _ =>
          On.indep (on_D Set.subset_union_left ((B.subset j).trans Set.subset_union_right)) (o' j) (by have b := off j; clear * - b; sites))))
      (h i).1 (h i).2.1 (h i).2.2
    rw [card_insert_of_notMem n]; push_cast; linarith

set_option maxHeartbeats 800000 in
theorem thin_deltas (w : ∀ j a, 2 ≤ (M j).width a) (unit : ∀ j, (B.frame j).unit = u) (u0 : 0 < u) (n : ℕ) {N} (big : Fintype.card J < N) (e0 : 0 < ε) :
    ∀ᶠ α in G.thin, ∀ (x : Sections B M α u (α.area ^ N)) (X : Tree S t) (v : J → X.V) E, Fintype.card X.V ≤ n → (∀ j, X.T.frame (v j) = M j) →
      (∀ j, Disjoint X.T.sites (B.zone j ∪ x.spare j)) → X.T.space ≤ E → (∀ j, On (X.T.sites \ (M j).sites) E) → ∀ b : Finset X.E,
        Deltas (fun s c => exc (X.T.space ⊓ s.inf (B.frame · |>.space))
          ((s.sup fun j => (M j).D (B.frame j) α) ⊔ X.T.space ⊓ b.sup X.edge ⊔ c.sup x.sub) / (u * α.area) ^ #s) (ε * (X.T.unit + rk E)) := by
  obtain ⟨δ, δ0, small⟩ := exists_pos_mul_lt e0 ((1 ⊔ G.vol (Tree.maximalWidth t B)) ^ n + 1)
  obtain ⟨η, rule, η0⟩ := ((S.scalars.regular (n + Fintype.card J) δ δ0).and self_mem_nhdsWithin).exists
  filter_upwards [Tree.thin_fits (t := t) (B := B) w η0, Cell.thin_ne_zero, eventually_all.2 fun s : Finset J => 
    ((Cell.tendsto_area_thin.pow (N - #s)).const_mul (Fintype.card J : ℝ)).eventually_le_const
    ((mul_eq_zero_of_right _ (zero_pow (by have := card_le_univ s; omega))).trans_lt (mul_pos e0 (pow_pos u0 #s)))] with α fits ne tiny x X v E card m off lE oE b s c l
  obtain rfl := funext m; clear m
  have d : Disjoint X.T.sites B.sites := Set.disjoint_iUnion_right.2 fun j => (off j).mono_right Set.subset_union_left
  have μ := mul_pos u0 (Cell.area_pos.2 ne); have pos := mul_pos X.T.unit_pos (pow_pos μ #s)
  obtain ⟨r, e, rfl⟩ : ∃ (r : ℕ) (e : Fin r ↪ s), univ.map (e.trans (.subtype _)) = c :=
    ⟨_, c.equivFin.symm.toEmbedding.trans (Subtype.impEmbedding _ _ l), Finset.ext fun j => Finset.mem_map.trans
      ⟨fun ⟨i, _, e⟩ => e ▸ (c.equivFin.symm i).2, fun m => ⟨c.equivFin ⟨j, m⟩, mem_univ _, congr($(c.equivFin.symm_apply_apply ⟨j, m⟩).1)⟩⟩⟩
  have rs : r ≤ Fintype.card J := by simpa using Fintype.card_le_of_embedding (e.trans (.subtype _))
  replace fits := fits X v (fun _ => rfl) d b s e
  obtain ⟨y, far, h⟩ := X.exists_cut v b s e unit (rule _ _ _ _ _ _ (by simpa using add_le_add card (card_le_univ s)) (by simp; omega) fits) (mul_pos δ0 pos) d
  have vol : 0 < G.vol (Tree.maximalWidth t B) := G.vol_pos fun a => add_pos_of_pos_of_nonneg (by positivity) 
    (by rw [Finset.sum_apply]; exact sum_nonneg fun j _ => (Frame.width_pos _ a).le)
  have un : (X.twigs α v b s e).unit (X.frames B s) (Tree.maximalWidth t B) ≤ (1 ⊔ G.vol (Tree.maximalWidth t B)) ^ n * (X.T.unit * (u * α.area) ^ #s) := by
    refine le_of_eq_of_le ?_ (mul_le_mul_of_nonneg_right ((pow_le_pow_left₀ vol.le le_sup_right _).trans (pow_le_pow_right₀ le_sup_left card)) pos.le)
    simp [Twigs.unit, Tree.twigs, Tree.frames, unit, prod_mul_distrib, Tuple.unit, div_pow, mul_pow]
    generalize G.vol _ = z at vol; clear * - vol; field_simp; ring
  let U := ⋃ v, (X.frames B s v).sites
  have sU (v) : (X.frames B s v).sites ⊆ U := Set.subset_iUnion (X.frames B s · |>.sites) v
  obtain ⟨g, fix, fresh⟩ := exists_perm_disjoint (S := U) (A := (⋃ j, X.T.sites ∪ B.zone j ∪ x.spare j) \ U) (Set.countable_iUnion fun _ => Frame.countable _)
    (Set.countable_iUnion y.countable) ((Set.countable_iUnion fun j => (X.T.countable.union (B.countable j)).union (x.countable j)).mono Set.sdiff_subset)
    Set.disjoint_sdiff_left
  have oZ : On X.T.sites (X.T.space ⊓ b.sup X.edge) := Class.inf _ X.T.on_space (Class.finsetSup _ fun _ _ => on_D (X.T.subset_sites _) (X.T.subset_sites _))
  have sX : X.T.sites ⊆ U := Set.iUnion_subset (sU <| .inl ·)
  have oN (j : s) := On.mono (Frame.on_space _) (sU (.inr j))
  have k := x.replace e (y := (perm g <| y.sub ·)) (Q := (g '' y.spare ·)) inf_le_left lE oE (y.countable · |>.image g) (fun i =>
    ⟨On.mono (On.copy (S := (B.frame (e i)).sites) (by simpa [Twigs.sites, Tree.twigs, Tree.frames] using y.on_sub i) fun s m => fix s (sU (.inr (e i)) m))
      (Set.union_subset_union_left _ (B.subset _)), ((perm g).mono (by simpa [Twigs.space, Tree.twigs] using! y.le i)).trans_eq (On.fixed (oN (e i)) fix),
      by simp [y.rk_sub, Twigs.jets, Tree.twigs, Tree.frames, unit]⟩) (fun i j n => (Set.disjoint_image_iff g.injective).2 (y.disjoint n))
    (fun i j => Set.disjoint_right.2 (by
      rintro _ ⟨s, a, rfl⟩ c
      exact fresh.notMem_of_mem_right ⟨s, Set.mem_iUnion_of_mem i a, rfl⟩ ⟨Set.mem_iUnion_of_mem j c, fun h =>
        (Set.disjoint_iUnion_left.2 (far · i)).notMem_of_mem_right a (g.injective (fix _ h) ▸ h)⟩)) off (fun _ => X.T.subset_sites _) X.T.on_space oZ
  have cut := X.inf_relations_of_disjoint_sites (α := α) v s d b
  set T := X.T.space ⊓ s.inf (B.frame · |>.space); set D := s.sup fun j => (X.T.frame (v j)).D (B.frame j) α
  have fT : perm g T = T := On.fixed (Class.inf _ (On.mono X.T.on_space sX) (Class.finsetInf _ fun j m => oN ⟨j, m⟩)) fix
  have fD : perm g D = D := On.fixed (Class.finsetSup _ fun j m => on_D (sU (.inl _)) (sU (.inr ⟨j, m⟩))) fix
  have back : exc T (D ⊔ X.T.space ⊓ b.sup X.edge ⊔ univ.sup fun i => T ⊓ perm g (y.sub i)) = exc T (D ⊔ b.sup X.edge ⊔ univ.sup (T ⊓ y.sub ·)) := by
    have l : univ.sup (T ⊓ y.sub ·) ≤ T := Finset.sup_le fun _ _ => inf_le_left
    rw [excess_congr₃ (b := D ⊔ b.sup X.edge ⊔ _) (c := D ⊔ X.T.space ⊓ b.sup X.edge ⊔ univ.sup (T ⊓ y.sub ·))
      (by rw [← inf_sup_assoc_of_le _ l, cut, inf_sup_assoc_of_le _ l]), eq_comm, ← (perm g).excess_hom_eq, Hom.map_sup, Hom.map_sup,
      On.fixed (On.mono oZ sX) fix]; simp only [Hom.map_finsetSup, Hom.map_inf (X := T), fT, fD]
  have sum (f : Finset J → ℝ) : ∑ c ∈ (univ.map (e.trans (.subtype _))).powerset, f c = ∑ c : Finset (Fin r), f (c.map (e.trans (.subtype _))) :=
    (sum_nbij (Finset.map (e.trans (.subtype _))) (by simp [Finset.mem_powerset])
      (Finset.map_injective _).injOn (fun c m => by simpa [eq_comm] using subset_map_iff.1 (Finset.mem_powerset.1 m)) (by simp)).symm
  dsimp only at k h ⊢
  rw [div_le_iff₀ (pow_pos μ _), add_mul, delta, sum, sum_mul]
  refine (excess_mono₃ le_rfl (sup_le_sup_left (Finset.sup_le fun i z => inf_le_right.trans (le_sup (f := x.sub) (mem_map_of_mem (e.trans (.subtype _)) z))) _)).trans (k.trans ?_)
  grw [back, h, add_assoc, un]; refine add_le_add (sum_congr rfl fun c _ => ?_).le ?_
  · rw [← card_sdiff_add_card_eq_card ((map_subset_map.2 (subset_univ c)).trans l), card_map, pow_add, sup_empty, sup_bot_eq, sup_bot_eq,
      excess_congr₃ (X.inf_relations_of_disjoint_sites v _ d b)]; field_simp
  have : Fintype.card (Fin r) * α.area ^ N ≤ ε * (u * α.area) ^ #s := by
    have := α.area_nonneg
    grw [Fintype.card_fin, rs, ← pow_sub_mul_pow _ ((card_le_univ s).trans big.le), ← mul_assoc, tiny s, mul_pow, mul_assoc]
  linarith [mul_le_mul_of_nonneg_right this (rk_nonneg E), mul_lt_mul_of_pos_right small pos]

end SteinbergForms.ModuleWords
