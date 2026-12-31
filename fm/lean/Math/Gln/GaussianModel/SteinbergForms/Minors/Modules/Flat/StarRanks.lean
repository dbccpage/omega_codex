import Gln.GaussianModel.SteinbergForms.Minors.Modules.Flat.FrameDiagonals

noncomputable section
namespace SteinbergForms.Minors.Modules
open GaussianFoundations GaussianFoundations.Galois Lin.Sub Maass Filter Topology Finset SteinbergForms.Stars

variable {Ω : Lin} [Tensor Ω] {G : DimGroup} {P ι I J E : Type} [MulAction G P] [Fintype ι] [Fintype I] [Fintype J] [Fintype E] {R : Set Site}
  {H : ι → Set Site} {t z U : ι → Ω.Sub Unit} {X Y : Ω.Sub Unit} {ε δ : ℝ}

theorem Plain.inf_sup_le {T : Factors Ω ι} {W} (p : Plain T W) (o : ∀ i, On (T.sites i) (z i)) (s : Finset ι) :
    univ.inf T.space ⊓ (W ⊔ s.sup z) ≤ W ⊔ s.sup fun i => T.space i ⊓ z i := by
  induction s using cons_induction generalizing W with
  | empty => simp
  | cons i s n h =>
    rw [sup_cons, sup_cons]
    refine ((le_inf inf_le_left ((inf_le_inf_right _ (inf_le (mem_univ i))).trans ?_)).trans (h (p.sup (.inner (o i))))).trans (sup_assoc ..).le
    obtain ⟨X, x, Y, y, rfl⟩ := p.split i
    replace y := Class.sup _ y (Class.finsetSup (s := s) _ fun j m => On.mono (o j) (T.disjoint (ne_of_mem_of_not_mem m n)).subset_compl_right)
    have k := inf_sup_pow (On.indep_compl (T.on i) y) (On.indep_compl (o i) y)
    rw [Lin.Sub.pow_unit] at k
    rw [sup_right_comm, ← inf_sup_assoc_of_le _ x, sup_left_comm]
    exact (sup_le_sup_right ((inf_le_inf_right _ le_sup_left).trans k.ge) _).trans_eq (by ac_rfl)

section
variable (d : Pairwise fun i j => Disjoint (H i) (H j)) (off : ∀ i, Disjoint R (H i))
include d off

theorem excess_one_factor [DecidableEq ι] (o : ∀ i, On (H i) (t i) ∧ On (H i) (z i)) {i} (x : On (H i ∪ R) X) (y : On (H i ∪ R) Y) :
    exc (univ.inf t ⊓ X) (Y ⊔ univ.sup z) = exc (t i ⊓ X) (Y ⊔ z i) * ∏ j ∈ univ.erase i, exc (t j) (z j) := by
  have k (j) (m : j ∈ univ.erase i) := ((d (ne_of_mem_erase m)).union_right (off j).symm).subset_compl_right
  rw [← excess_finsetInf d fun i _ => o i, ← excess_inf_sup_eq_mul₆ (Class.inf _ (On.inl (o i).1) x) (Class.sup _ y (On.inl (o i).2))
    (Class.finsetInf _ fun j m => On.mono (o j).1 (k j m)) (Class.finsetSup _ fun j m => On.mono (o j).2 (k j m)) disjoint_compl_right,
    inf_right_comm, sup_assoc, ← inf_insert, ← sup_insert, insert_erase (mem_univ i)]

theorem abs_excess_sub_le₆ (o : ∀ i, On (H i) (t i) ∧ On (H i) (z i)) (u : ∀ i, On (H i) (U i) ∧ U i ≤ t i) {A : Ω.Sub (I × Unit)}
    (a : On R A) {W W' : I → Ω.Sub Unit} (plain : ∀ a, Plain ⟨U, H, (u · |>.1), d⟩ (W' a))
    (near : ∀ a, exc (univ.inf t ⊓ (W a ⊔ univ.sup z)) (W' a ⊔ univ.sup z) ≤ δ ∧ exc (univ.inf t ⊓ (W' a ⊔ univ.sup z)) (W a ⊔ univ.sup z) ≤ δ) :
    |exc (A ⊓ (univ.inf t).pow _) (.pi (W · ⊔ univ.sup z)) - exc (A ⊓ (univ.inf U).pow _) (.pi W')| ≤
      Fintype.card I * (δ + (∏ i, rk (U i) - ∏ i, exc (U i) (z i))) + rk A * (∏ i, exc (t i) (z i) - ∏ i, exc (U i) (z i)) := by
  have step {N : Ω.Sub Unit} (V V' : I → Ω.Sub Unit) {δ} (h : ∀ a, exc (N ⊓ V a) (V' a) ≤ δ) :
      exc (A ⊓ N.pow _) (.pi V') ≤ exc (A ⊓ N.pow _) (.pi V) + Fintype.card I * δ := by
    refine (excess_le_add_inf₂ inf_le_right ..).trans (add_le_add le_rfl ?_)
    grw [show N.pow (I × Unit) = .pi fun _ => N by ext; simp only [Lin.Sub.mem_pow, Lin.Sub.mem_pi, Prod.forall, Unique.forall_iff], ← pi_inf, excess_pi₂, h]; simp
  have le : univ.inf U ≤ univ.inf t := inf_mono_fun fun i _ => (u i).2
  have cut (a) : exc (univ.inf U ⊓ (W' a ⊔ univ.sup z)) (W' a) ≤ ∏ i, rk (U i) - ∏ i, exc (U i) (z i) := by
    have c : Cuts ⟨U, H, (u · |>.1), d⟩ (univ.inf U) := .finsetInf fun i _ => .frame ⟨U, H, (u · |>.1), d⟩ i
    have x := excess_finsetInf (s := univ) d fun i _ => ⟨(u i).1, Class.inf _ (u i).1 (o i).2⟩
    have y := excess_finsetInf (s := univ) d fun i _ => ⟨(u i).1, Class.bot _⟩
    have k := (excess_mono₃ (le_inf inf_le_left ((plain a).inf_sup_le (o · |>.2) univ)) le_rfl).trans
      (c.excess_inf_sup_le (plain a) (.finsetSup fun i _ => .inner (o i).2) (W' a))
    grw [excess_eq_zero₂.2 inf_le_right, excess_le_rk₂ (_ ⊓ univ.sup _)] at k
    simp only [sup_bot, excess_bot₂] at y
    simp only [excess_eq_rank_sub_rank_inf₂, inf_left_idem] at x k ⊢; linarith
  have pos := mul_nonneg (Fintype.card I).cast_nonneg (sub_nonneg.2 (prod_le_prod₀ (s := univ) (fun i _ => exc_nonneg ..) fun i _ => excess_le_rk₂ (U i) (z i)))
  have far (i) := (off i).subset_compl_left
  have gap : exc (A ⊓ (univ.inf t).pow _) (A ⊓ (univ.inf U).pow _ ⊔ .pi (W' · ⊔ univ.sup z)) ≤ rk A * (∏ i, exc (t i) (z i) - ∏ i, exc (U i) (z i)) := by
    have p := On.indep_compl a (Class.finsetInf (s := univ) _ fun i _ => On.mono (u i).1 (far i))
    have q := On.indep_compl a (Class.finsetSup (s := univ) _ fun i _ => On.mono (o i).2 (far i))
    rw [← excess_finsetInf d fun i _ => o i,
      ← excess_finsetInf d fun i _ => ⟨(u i).1, (o i).2⟩, ← (excess_add_excess₂ _ _ _).trans (congrArg (exc · (univ.sup z)) (sup_of_le_left le)), add_sub_cancel_right,
      ← exc_inf_pow_eq_rk_mul (On.indep_compl a (Class.finsetInf _ fun i _ => On.mono (o i).1 (far i))) (p.sup_right q), inf_pow_sup p q]
    exact excess_mono₃ le_rfl (sup_le_sup_left (fun x m => Lin.Sub.mem_pi.2 fun a => (le_sup_right (a := W' a)) (mem_pow.1 m.2 (a, ()))) _)
  have := step _ _ (near · |>.1); have := step _ _ (near · |>.2)
  have := step _ _ cut
  have := excess_add_excess₂ (A ⊓ (univ.inf t).pow _) (A ⊓ (univ.inf U).pow _) (.pi (W' · ⊔ univ.sup z))
  have l : A ⊓ (univ.inf U).pow _ ≤ A ⊓ (univ.inf t).pow _ := by gcongr
  rw [sup_of_le_left l] at this
  have := excess_mono₃ l (le_refl (.pi (W' · ⊔ univ.sup z)))
  have := excess_mono₃ (le_refl (A ⊓ (univ.inf U).pow _)) (show Lin.Sub.pi W' ≤ .pi (W' · ⊔ univ.sup z) by gcongr; exact le_sup_left)
  have := (exc_nonneg ..).trans gap
  rw [abs_le]; constructor <;> linarith

end

variable [Complete Ω] {S : Variety Ω G P}

variable (S ι J) in
structure StarFamily where
  T : Option J → Tuple Ω G P ι
  mem (j i) : (T j).frame i ∈ S.frames
  disjoint : Pairwise fun j k => Disjoint (T j).sites (T k).sites

set_option linter.unusedSectionVars false

namespace StarFamily
variable (B : StarFamily ι J S) (s : Finset J) (α : J → ι → Cell G) (i : ι)

def all : Tuple Ω G P (Option J × ι) := ⟨fun p => (B.T p.1).frame p.2, fun ⟨j, a⟩ ⟨k, b⟩ n => by
  obtain rfl | e := eq_or_ne j k
  exacts [(B.T j).disjoint (by simpa using n), (B.disjoint e).mono (Tuple.subset_sites ..) (Tuple.subset_sites ..)]⟩

def top : Ω.Sub Unit := (B.T none).space ⊓ s.inf fun j => (B.T j).space
def starDiagonals : Ω.Sub Unit := s.sup fun j => hang (B.T none) (B.T j) (α j)
abbrev root : Frame Ω G P := (B.T none).frame i
abbrev leaves (j : s) : Frame Ω G P := (B.T (some j)).frame i
def topAt : Ω.Sub Unit := (B.root i).space ⊓ spaces (B.leaves s i)
def starRelationsAt : Ω.Sub Unit := Stars.starRelations (B.root i) (B.leaves s i) (α · i)
def unitAt : ℝ := (B.root i).unit * jets (B.leaves s i) (α · i)
def unit : ℝ := ∏ i, B.unitAt s α i
def width : Width := (B.root i).width + ∑ j, (B.leaves s i j).width
def sitesAt : Set Site := ⋃ j, ((B.T j).frame i).sites

theorem top_eq : B.top s = univ.inf (B.topAt s) := eq_of_forall_le_iff fun _ => by simp [top, topAt, spaces, Tuple.le_space]; grind
theorem ties_eq_sup_starRelationsAt : B.starDiagonals s α = univ.sup (B.starRelationsAt s α) := eq_of_forall_ge_iff fun _ => by simp [starDiagonals, starRelationsAt, Stars.starRelations, hang]; grind

theorem unit_eq : B.unit s α = (B.T none).unit * ∏ j ∈ s, ((B.T j).unit * ∏ i, (α j i).area) := by
  simp only [unit, unitAt, jets, Tuple.unit, ← prod_coe_sort s, prod_mul_distrib]; congr 2 <;> exact Finset.prod_comm

theorem subset_sitesAt (j) : ((B.T j).frame i).sites ⊆ B.sitesAt i := Set.subset_iUnion_of_subset j le_rfl

theorem on_at {Q} (h : B.sitesAt i ⊆ Q) : On Q (B.topAt s i) ∧ On Q (B.starRelationsAt s α i) := have k (j) := (B.subset_sitesAt i j).trans h
  ⟨Class.inf _ (On.mono (Frame.on_space _) (k _)) (Class.finsetInf _ fun _ _ => On.mono (Frame.on_space _) (k _)), Class.finsetSup _ fun _ _ => on_D (k _) (k _)⟩

theorem exists_rooms (c : R.Countable) (off : ∀ j, Disjoint R (B.T j).sites) :
    ∃ H : ι → Set Site, Pairwise (fun i j => Disjoint (H i) (H j)) ∧ ∀ i, Room R (B.sitesAt i) (H i) :=
  Modules.exists_rooms c (fun _ => Set.countable_iUnion fun _ => Frame.countable _)
    (fun a b n => Set.disjoint_iUnion_left.2 fun j => Set.disjoint_iUnion_right.2 fun k => B.all.disjoint (i := (j, a)) (j := (k, b)) (by simp [n]))
    fun _ => Set.disjoint_iUnion_right.2 fun j => (off j).mono_right (Tuple.subset_sites ..)

theorem off_all (off : ∀ j, Disjoint R (B.T j).sites) : Disjoint R B.all.sites :=
  Set.disjoint_iUnion_right.2 fun p => (off p.1).mono_right ((B.T p.1).subset_sites p.2)

theorem cuts_space (j) : Cuts (factors B.all) (B.T j).space := .finsetInf fun i _ => .frame (factors B.all) (j, i)
theorem cuts : Cuts (factors B.all) (B.top s) := (B.cuts_space _).inf (.finsetInf fun _ _ => B.cuts_space _)

theorem plain_starDiagonals : Plain (factors B.all) (B.starDiagonals s α) := .finsetSup fun j _ => .finsetSup fun i _ =>
  .D (A := B.all.frame (none, i)) (B := B.all.frame (some j, i)) (.inl ⟨_, rfl⟩) (.inl ⟨_, rfl⟩) _

theorem plain_off (off : ∀ j, Disjoint R (B.T j).sites) (o : On R X) : Plain (factors B.all) X :=
  .off o fun p => (B.off_all off).mono_right (B.all.subset_sites p)

theorem plain_D (off : ∀ j, Disjoint R (B.T j).sites) {Z : Frame Ω G P} (l : Z.sites ⊆ R) (j ψ) : Plain (factors B.all) (((B.T j).frame i).D Z ψ) :=
  .D (A := B.all.frame (j, i)) (.inl ⟨_, rfl⟩) (.inr ((B.off_all off).mono_left l)) _

theorem plain_hang (off : ∀ j, Disjoint R (B.T j).sites) {Z : Tuple Ω G P ι} (l : Z.sites ⊆ R) (j ψ) : Plain (factors B.all) (hang (B.T j) Z ψ) :=
  .finsetSup fun i _ => B.plain_D i off ((Z.subset_sites i).trans l) ..

variable {Λ : Type*} {l : Filter Λ} {α : Λ → J → ι → Cell G} (thin : ∀ j i, Tendsto (α · j i) l G.thin)
include thin

theorem tendsto_load : Tendsto (fun x => S.bound • ∑ j : s, (α x j i).peak) l (𝓝 0) := by
  simpa using (tendsto_finsetSum univ fun (j : s) _ => Cell.tendsto_peak_thin.comp (thin j i)).const_smul S.bound

theorem thin_star : ∀ᶠ x in l, 0 < B.unitAt s (α x) i ∧ S.IsStar (B.root i) (B.leaves s i) (α x · i) := by
  filter_upwards [eventually_all.2 fun j : s => (thin j i).eventually (Cell.thin_ne_zero.and (S.thin_fits (B.mem (some j) i))),
    (tendsto_load (S := S) s i thin).eventually (pi_Iic_mem_nhds (B.root i).width_pos)] with x h w
  exact ⟨mul_pos (Frame.unit_pos _) (jets_pos _ (h · |>.1)), B.mem .., w, (h · |>.2),
    fun j => B.all.disjoint (i := (none, i)) (j := (some j, i)) (by simp), fun j k n => B.all.disjoint (i := (some j, i)) (j := (some k, i)) (by simpa)⟩

theorem thin_pos : ∀ᶠ x in l, 0 < B.unit s (α x) := (eventually_all.2 (B.thin_star s · thin)).mono fun _ h => prod_pos fun i _ => (h i).1

theorem tendsto_vol (c : ℝ) : Tendsto (fun x => G.vol ((B.root i).width + ∑ j, ((B.leaves s i j).width + c • (α x j i).peak))) l (𝓝 (G.vol (B.width s i))) :=
  (G.continuous_vol.tendsto _).comp <| .const_add _ <| tendsto_finsetSum _ fun j _ => by
    simpa using ((Cell.tendsto_peak_thin.comp (thin j i)).const_smul c).const_add (B.leaves s i j).width

theorem eventually_exc_topAt_le (e : 0 < ε) : ∀ᶠ x in l, exc (B.topAt s i) (B.starRelationsAt s (α x) i) ≤ (1 + ε) * G.vol (B.width s i) * B.unitAt s (α x) i := by
  filter_upwards [B.thin_star s i thin, (B.tendsto_vol s i thin S.bound).eventually_le_const (lt_mul_left
    (G.vol_pos ((Frame.width_pos _).add (sum_nonneg fun _ _ => (Frame.width_pos _).le))) (lt_add_of_pos_right 1 e))] with x h k
  exact (S.star_le h.2).trans (le_trans (by simp only [unitAt, jets]; linarith) (mul_le_mul_of_nonneg_right k h.1.le))

variable [IsRich Ω] [S.Smooth] [Tight S]

theorem thin_frame {H} (c : R.Countable) (r : Room R (B.sitesAt i) H) {Z : E → Frame Ω G P} {ψ : E → Cell G} {v : E → Option J}
    (z : ∀ e, ((∃ g, S.Fits (Z e) ((ψ e).about g)) ∧ (Z e).sites ⊆ R) ∧ S.bound • (ψ e).peak ≤ ((B.T (v e)).frame i).width ∧
      ∀ j ∈ v e, j ∈ s) (e : 0 < ε) :
    ∀ᶠ x in l, ∃ U : Frame Ω G P, U.sites ⊆ H ∧ Merged (B.root i) (B.leaves s i) S (α x · i) Z ψ (fun e => (B.T (v e)).frame i) ε U := by
  have eq : Option.elim' (B.root i) (B.leaves s i) = fun j => B.all.frame (j.map Subtype.val, i) := by ext (_ | _) : 1 <;> rfl
  exact (tendsto_pi.2 fun j : s => thin j i).eventually (thin_merge
    (eq ▸ ⟨fun _ => B.mem .., fun _ _ n => B.all.disjoint (by simpa using (Option.map_injective Subtype.val_injective).ne n)⟩) c
    (eq ▸ fun _ => r.off.mono_right ((B.subset_sitesAt ..).trans r.subset)) (fun e => by cases h : v e; exacts [⟨none, rfl⟩, ⟨some ⟨_, (z e).2.2 _ h⟩, rfl⟩])
    (fun e => (z e).imp_right And.left) r (eq ▸ fun _ => B.subset_sitesAt ..) e)

end StarFamily

variable (S ι E R) in
structure Probe where
  Z : E → Tuple Ω G P ι
  ψ : E → ι → Cell G
  fits (e i) : ∃ g, S.Fits ((Z e).frame i) ((ψ e i).about g)
  sites (e) : (Z e).sites ⊆ R

def Probe.rel (p : Probe ι E R S) (N : Ω.Sub Unit) (V : E → Tuple Ω G P ι) : Ω.Sub Unit := N ⊔ univ.sup fun e => hang (V e) (p.Z e) (p.ψ e)

theorem Probe.rel_eq (p : Probe ι E R S) (N V) : p.rel N V = N ⊔ univ.sup fun e : E × ι => ((V e.1).frame e.2).D ((p.Z e.1).frame e.2) (p.ψ e.1 e.2) := by
  rw [← univ_product_univ, sup_product_left]; rfl

variable [IsRich Ω] [S.Smooth]

theorem areCopies {U V : Tuple Ω G P ι} (c : R.Countable) (u : Disjoint R U.sites) (v : Disjoint R V.sites)
    (h : ∀ i, U.frame i ∈ S.frames ∧ V.frame i ∈ S.full.frames ∧ (V.frame i).width = (U.frame i).width) : Frame.AreCopies U.frame V.frame R :=
  ⟨fun i => have ⟨m, ⟨_, n, c⟩, w⟩ := h i; (isCopy m n (c.width.symm.trans w)).trans c, U.disjoint, V.disjoint, c,
    fun i => ⟨u.mono_right (U.subset_sites i), v.mono_right (V.subset_sites i)⟩⟩

theorem Probe.same (p : Probe ι E R S) (o : On R X) (U V : Tuple Ω G P ι) : Frame.Same U.frame V.frame R (p.rel X fun _ => U) (p.rel X fun _ => V) :=
  .sup (.const o) (.finsetSup fun e _ => .finsetSup fun i _ => same_D ((Tuple.subset_sites ..).trans (p.sites e)) i _)

end SteinbergForms.Minors.Modules
