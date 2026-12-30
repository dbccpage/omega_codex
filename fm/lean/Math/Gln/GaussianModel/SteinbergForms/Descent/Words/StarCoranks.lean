import Gln.GaussianModel.SteinbergForms.Minors.Modules.Flat.RanksOnThinStars
import Gln.GaussianModel.SteinbergForms.Cycles.ScalarSections.UltraproductRanks

noncomputable section

namespace SteinbergForms.ModuleWords
open GaussianFoundations GaussianFoundations.Galois Lin.Sub Maass Filter Topology Finset
open Minors.Modules (Plain Factors excess_inf_sup_eq_mul₆ on_D StarFamily hang Fresh)
variable {Ω : Lin} [Tensor Ω] [Complete Ω] {G : DimGroup} {P V W Λ E ι : Type} [MulAction G P] {S : Variety Ω G P} {k : S.Ground} {R : Set Site}
  {X Y Z : Ω.Sub Unit} {m n : ℕ} {f g : Cell G → ℝ}
set_option linter.unusedSectionVars false

def Tiny (n : ℕ) (f : Cell G → ℝ) : Prop := ∀ ε > 0, ∀ᶠ α in G.thin, f α ≤ ε * α.area ^ n

namespace Tiny

theorem mono (h : Tiny n f) (l : ∀ α, g α ≤ f α) : Tiny n g := fun ε e => (h ε e).mono fun α => (l α).trans
theorem zero : Tiny n fun _ : Cell G => 0 := fun _ e => .of_forall fun α => mul_nonneg e.le (pow_nonneg α.area_nonneg _)

theorem add (h : Tiny n f) (k : Tiny n g) : Tiny n fun α => f α + g α := fun _ e => by
  filter_upwards [h _ (half_pos e), k _ (half_pos e)] with α a b; linarith

theorem sum {s : Finset E} {f : E → Cell G → ℝ} (h : ∀ e ∈ s, Tiny n (f e)) : Tiny n fun α => ∑ e ∈ s, f e α := by
  simpa [Finset.sum_fn] using sum_induction f (Tiny n) (fun _ _ => add) zero h

theorem mul (h : Tiny n f) {C} (b : ∀ᶠ α in G.thin, 0 ≤ g α ∧ g α ≤ C * α.area ^ m) : Tiny (n + m) fun α => f α * g α := fun _ e => by
  obtain ⟨δ, d, l⟩ := exists_pos_mul_lt e C
  filter_upwards [h δ d, b] with α a b
  have := α.area_nonneg
  grw [mul_le_mul a b.2 b.1 (by positivity), ← l]; apply le_of_eq; ring

theorem mul_const (h : Tiny n f) {c} (p : 0 ≤ c) : Tiny n fun α => f α * c := h.mul (m := 0) (C := c) (by simp [p])

end Tiny

variable (k V) in
structure Family where
  frame : V → Frame Ω G P
  zone : V → Set Site
  co : V → Ω.Sub Unit
  mem (v : V) : frame v ∈ k.frames
  countable (v : V) : (zone v).Countable
  subset (v : V) : (frame v).sites ⊆ zone v
  disjoint : Pairwise fun v w => Disjoint (zone v) (zone w)
  on_co (v : V) : On (zone v) (co v)
  const (v : V) : k.const (co v)
  isCompl (v : V) : IsCompl (frame v).space (co v)

namespace Family

variable (k) in
theorem exists_fresh [Countable V] (c : R.Countable) {w : V → Width} (p : ∀ v, (w v).Pos) : ∃ A : Family V k, (∀ v, Disjoint R (A.zone v)) ∧
    (∀ v, (A.frame v).width = w v) ∧ ∀ u v, w u = w v → (A.frame u).unit = (A.frame v).unit := by
  choose T m e using fun w : {w : Width // w.Pos} => k.exists_frame w.2
  choose C a i using fun w => k.rich.exists_isCompl (le_baseConstantPart (k.const_space (m w)))
  obtain ⟨U, u, o⟩ := exists_on_family fun v => C ⟨_, p v⟩
  obtain ⟨g, h, d⟩ := exists_copies V Set.countable_empty (u.union (Set.countable_iUnion fun v => (T ⟨_, p v⟩).countable)) c (by simp)
  exact ⟨⟨fun v => (T ⟨_, p v⟩).move (g v), fun v => g v '' (U ∪ ⋃ v, (T ⟨_, p v⟩).sites),
    fun v => perm (g v) (C ⟨_, p v⟩), fun v => k.move_mem (m _) _,
    fun v => (u.union (Set.countable_iUnion fun _ => Frame.countable _)).image _,
    fun v => Set.image_mono fun _ x => .inr (Set.mem_iUnion_of_mem v x), h.pairwise, fun v => On.image (On.inl (o v)) _, fun v => k.const.perm_mem _ (a _),
    fun v => isCompl_hom (i _) _⟩, d, fun v => e _, fun u v h => by simp [h]⟩

variable (A : Family V k) {s : Finset V}

def sites : Set Site := ⋃ v, A.zone v
theorem zone_subset (v) : A.zone v ⊆ A.sites := Set.subset_iUnion ..
theorem frame_subset (v) : (A.frame v).sites ⊆ A.sites := (A.subset v).trans (A.zone_subset v)
theorem countable_sites [Countable V] : A.sites.Countable := Set.countable_iUnion A.countable
theorem on_space (v) : On (A.zone v) (A.frame v).space := On.mono (Frame.on_space _) (A.subset v)
def factors : Factors Ω V := ⟨_, _, A.on_space, A.disjoint⟩
@[simps] def tuple : Tuple Ω G P V := ⟨A.frame, fun _ _ n => (A.disjoint n).mono (A.subset _) (A.subset _)⟩

@[simps] def comap (e : W → V) (i : e.Injective) : Family W k := ⟨(A.frame <| e ·), (A.zone <| e ·), (A.co <| e ·), fun _ => A.mem _, fun _ => A.countable _,
  fun _ => A.subset _, fun _ _ n => A.disjoint (i.ne n), fun _ => A.on_co _, fun _ => A.const _, fun _ => A.isCompl _⟩

@[simps] def join (A : ι → Family V k) (d : Pairwise fun i j => Disjoint (A i).sites (A j).sites) : Family (ι × V) k :=
  ⟨fun p => (A p.1).frame p.2, fun p => (A p.1).zone p.2, fun p => (A p.1).co p.2, fun _ => mem .., fun _ => countable .., fun _ => subset ..,
    fun ⟨i, a⟩ ⟨j, b⟩ n => by obtain rfl | e := eq_or_ne i j; exacts [(A i).disjoint (by simpa using n), (d e).mono (zone_subset ..) (zone_subset ..)],
    fun _ => on_co .., fun _ => const .., fun _ => isCompl ..⟩

variable [Fintype V]

variable {A} in
theorem plain_off (o : On A.sitesᶜ X) : Plain A.factors X := .off o fun v => disjoint_compl_left.mono_right (A.zone_subset v)

theorem plain_D {T U : Frame Ω G P} (t : T ∈ Set.range A.frame ∨ Disjoint T.sites A.sites) (u : U ∈ Set.range A.frame ∨ Disjoint U.sites A.sites) (ψ) :
    Plain A.factors (T.D U ψ) := .of fun v => by
  have key {T : Frame Ω G P} (t : T ∈ Set.range A.frame ∨ Disjoint T.sites A.sites) : T = A.frame v ∨ T.sites ⊆ (A.zone v)ᶜ := by
    obtain ⟨w, rfl⟩ | d := t
    exacts [(eq_or_ne w v).imp (congrArg _) fun n => (A.subset w).trans (A.disjoint n).subset_compl_right, .inr (d.mono_right (A.zone_subset v)).subset_compl_right]
  obtain rfl | a := key t; exacts [.inl (Frame.D_le_left ..), (key u).imp (fun (e : U = _) => e ▸ Frame.D_le_right ..) (on_D a)]

variable {A} (p : Plain A.factors Z) (s)
include p

theorem le_sup_co : Z ≤ s.inf (A.frame · |>.space) ⊓ Z ⊔ s.sup A.co := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert v s _ i =>
    obtain ⟨X, l, Y, o, e⟩ := ((Minors.Modules.Cuts.finsetInf (s := s) fun v _ => .frame A.factors v) p).1.split v
    have y := (On.indep_compl (A.on_space v) o).symm.inf_sup (On.indep_compl (A.on_co v) o).symm
    rw [(A.isCompl v).sup_eq_top, inf_top_eq] at y
    rw [inf_insert, sup_insert, inf_assoc, ← sup_assoc]; refine i.trans (sup_le_sup_right ?_ _)
    rw [← show _ = s.inf (A.frame · |>.space) ⊓ Z from e]
    exact sup_le (y.le.trans (sup_le_sup (le_inf inf_le_right (inf_le_left.trans le_sup_left)) inf_le_right)) (le_sup_of_le_left (le_inf l le_sup_right))

theorem inf_sup_co : s.inf (A.frame · |>.space) ⊓ (Z ⊔ s.sup A.co) ≤ Z := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert v s n i =>
    obtain ⟨X, l, Y, o, rfl⟩ := p.split v
    have c : On (A.zone v)ᶜ (Y ⊔ s.sup A.co) := Class.sup _ o (Class.finsetSup _ fun w m => On.compl (A.on_co w) (A.disjoint (ne_of_mem_of_not_mem m n).symm))
    have y := inf_sup_pow (On.indep_compl (A.on_space v) c) (On.indep_compl (A.on_co v) c)
    rw [(A.isCompl v).inf_eq_bot, bot_sup_eq, show ∀ Q : Ω.Sub Unit, Q.pow Unit = Q from fun _ => by ext; simp] at y
    rw [inf_insert, sup_insert]; refine le_trans (le_inf (inf_le_left.trans inf_le_right) ?_) i
    calc _ ≤ (X ⊔ (A.co v ⊔ (Y ⊔ s.sup A.co))) ⊓ (A.frame v).space := le_inf (inf_le_right.trans (le_of_eq (by ac_rfl))) (inf_le_left.trans inf_le_left)
      _ ≤ X ⊔ (Y ⊔ s.sup A.co) := (sup_inf_assoc_of_le _ l).trans_le (sup_le_sup_left ((le_inf (inf_le_right.trans le_sup_left) inf_le_left).trans y.ge) _)
      _ = _ := by ac_rfl

theorem quotRank_sup_complement_eq (x : Plain A.factors X) : exc X (Z ⊔ s.sup A.co) = exc (s.inf (A.frame · |>.space) ⊓ X) Z :=
  ((excess_mono₃ (le_sup_co s x) le_rfl).trans (excess_sup_right_le ..)).antisymm <| le_trans (by
    rw [excess_eq_rank_sub_rank_inf₂, excess_eq_rank_sub_rank_inf₂]; gcongr 2; exact le_inf inf_le_left ((inf_le_inf_right _ inf_le_left).trans (inf_sup_co s p))) (excess_mono₃ inf_le_right le_rfl)

end Family

variable (k Λ) in
abbrev Star := Family (Option Λ) k

namespace Family
variable [Fintype Λ] (A : Star Λ k) (α : Cell G) (s : Finset Λ)

def starRelation (j : Λ) : Ω.Sub Unit := (A.frame none).D (A.frame j) α
def rel : Ω.Sub Unit := s.sup (A.starRelation α) ⊔ s.insertNone.sup A.co
def jets (j : Λ) : ℝ := (A.frame j).unit * α.area
def unit : ℝ := (A.frame none).unit * ∏ j ∈ s, A.jets α j
def width : Width := (A.frame none).width + ∑ j ∈ s, (A.frame j).width

theorem rel_mono : Monotone (A.rel α) := fun _ _ l => sup_le_sup (sup_mono l) (sup_mono (insertNone.monotone l))

variable {s} in
theorem on_rel (r : A.zone none ⊆ R) (l : ∀ j ∈ s, A.zone j ⊆ R) : On R (A.rel α s) :=
  Class.sup _ (Class.finsetSup _ fun j m => on_D ((A.subset _).trans r) ((A.subset _).trans (l j m)))
    (Class.finsetSup _ (forall_mem_insertNone.2 ⟨On.mono (A.on_co _) r, fun j m => On.mono (A.on_co _) (l j m)⟩))

theorem on_rel' : On A.sites (A.rel α s) := A.on_rel α (A.zone_subset _) fun _ _ => A.zone_subset _
theorem plain_sup_tie : Plain A.factors (s.sup (A.starRelation α)) := .finsetSup fun _ _ => A.plain_D (.inl ⟨_, rfl⟩) (.inl ⟨_, rfl⟩) _
theorem width_pos : (A.width s).Pos := fun a => by simpa [width] using add_pos_of_pos_of_nonneg (Frame.width_pos _ a) (sum_nonneg fun _ _ => (Frame.width_pos _ a).le)

theorem exists_unit : ∃ c > 0, ∀ α, A.unit α s = c * α.area ^ #s := ⟨_, mul_pos (A.frame none).unit_pos (prod_pos (s := s) fun j _ => (A.frame j).unit_pos),
  fun α => by simp [unit, jets, prod_mul_distrib, mul_assoc]⟩

def thinStarBush : StarFamily Unit Λ S := ⟨fun j => ⟨fun _ => A.frame j, fun _ _ n => (n rfl).elim⟩, fun j _ => k.subset (A.mem j),
  fun _ _ n => by simpa [Tuple.sites] using A.tuple.disjoint n⟩

theorem starTree_space_relations_unit_width_eq : A.thinStarBush.topAt s () = s.insertNone.inf (A.frame · |>.space) ∧ A.thinStarBush.starRelationsAt s (fun _ _ => α) () = s.sup (A.starRelation α) ∧
    A.thinStarBush.unitAt s (fun _ _ => α) () = A.unit α s ∧ A.thinStarBush.width s () = A.width s :=
  ⟨eq_of_forall_le_iff fun X => by simp [StarFamily.topAt, Stars.spaces, thinStarBush, Option.forall], sup_attach s (A.starRelation α),
    congrArg _ (prod_coe_sort s (A.jets α)), congrArg _ (sum_coe_sort s (A.frame · |>.width))⟩

theorem corank_le {ε} (e : 0 < ε) : ∀ᶠ α in G.thin, exc ⊤ (A.rel α s) ≤ (1 + ε) * G.vol (A.width s) * A.unit α s :=
  (A.thinStarBush.eventually_exc_topAt_le s () (α := fun α _ _ => α) (fun _ _ => tendsto_id) e).mono fun α h => by
    rw [rel, quotRank_sup_complement_eq _ (A.plain_sup_tie α s) (plain_off (Class.top _))]; simpa only [A.starTree_space_relations_unit_width_eq α s, inf_top_eq] using h

theorem exists_corank_le : ∃ C, ∀ᶠ α in G.thin, 0 ≤ exc ⊤ (A.rel α s) ∧ exc ⊤ (A.rel α s) ≤ C * α.area ^ #s :=
  have ⟨c, _, e⟩ := A.exists_unit s
  ⟨(1 + 1) * G.vol (A.width s) * c, (A.corank_le s one_pos).mono fun α h => ⟨exc_nonneg .., by rwa [mul_assoc _ c, ← e]⟩⟩

variable [IsRich Ω] [S.Smooth] [Fintype E]

structure Bears (v : Option Λ) (Z : Frame Ω G P) (ψ : Cell G) : Prop where
  mem : v ∈ s.insertNone
  off : Disjoint Z.sites A.sites
  fits : S.Fits Z ψ
  wide : S.bound • ψ.peak ≤ (A.frame v).width

set_option maxHeartbeats 1000000 in
theorem merge {v : E → Option Λ} {Z : E → Frame Ω G P} {ψ : E → Cell G} (b : ∀ e, A.Bears s (v e) (Z e) (ψ e)) {ε} (e : 0 < ε) :
    ∀ᶠ α in G.thin, ∀ U ∈ S.frames, U.width = A.width s → (∀ e, Disjoint (Z e).sites U.sites) → ∀ X Y Y' : Ω.Sub Unit, On (A.sites ∪ U.sites)ᶜ X →
      On (A.sites ∪ U.sites)ᶜ Y → On (A.sites ∪ ⋃ e, (Z e).sites)ᶜ Y' → Y' ≤ Y →
        |exc X (Y ⊔ (univ.sup (fun e => (A.frame (v e)).D (Z e) (ψ e)) ⊔ A.rel α s)) / A.unit α s -
          exc (X ⊓ U.space) (Y ⊔ univ.sup fun e => U.D (Z e) (ψ e)) / U.unit| ≤ ε * exc ⊤ Y' := by
  set R := ⋃ e, (Z e).sites
  have c : R.Countable := Set.countable_iUnion (Z · |>.countable)
  have off : Disjoint R A.sites := Set.disjoint_iUnion_left.2 (b · |>.off)
  have sub (e) : (Z e).sites ⊆ R := Set.subset_iUnion (Z · |>.sites) e
  obtain ⟨H, -, room⟩ := A.thinStarBush.exists_rooms c fun j => by simpa [thinStarBush, Tuple.sites] using off.mono_right (A.frame_subset j)
  obtain ⟨δ, d, l⟩ := exists_pos_mul_lt e (G.vol (A.width s) + 2 + Fintype.card E)
  have thin (_ : Λ) (_ : Unit) : Tendsto (fun α : Cell G => α) G.thin G.thin := tendsto_id
  filter_upwards [A.corank_le s d, A.thinStarBush.thin_star s () thin, A.thinStarBush.thin_frame s () thin c (room ()) (Z := Z) (ψ := ψ) (v := v)
    (fun e => ⟨⟨⟨1, by simpa using (b e).fits⟩, sub e⟩, (b e).wide, mem_insertNone.1 (b e).mem⟩) d] with α size ⟨pos, _⟩ ⟨W, sW, h⟩ U mU wU dU X Y Y' oX oY oY' le
  have ⟨e₁, e₂, e₃, e₄⟩ := A.starTree_space_relations_unit_width_eq α s
  rw [e₃] at pos; set z := A.rel α s; set u := A.unit α s
  obtain ⟨Q, sQ, cQ, oQ⟩ := On.exists_countable_family (X := ![X, Y, Y']) (S := A.sitesᶜ) (by intro i; fin_cases i <;> dsimp <;> sites)
  have : On Q X ∧ On Q Y ∧ On Q Y' := ⟨oQ 0, oQ 1, oQ 2⟩
  have oz : On A.sites z := A.on_rel' α s
  set D := univ.sup fun e => (A.frame (v e)).D (Z e) (ψ e)
  have oD : On (R ∪ A.sites) D := Class.finsetSup _ fun e _ => on_D ((A.frame_subset _).trans Set.subset_union_right) ((sub e).trans Set.subset_union_left)
  obtain ⟨W, mW, wW, uW, dW, h₁, h₂, h₃⟩ : ∃ W ∈ S.full.frames, W.width = A.width s ∧ W.unit = u ∧ Disjoint (R ∪ Q) W.sites ∧ rk (W.space ⊓ z) ≤ δ * u ∧
      exc D (univ.sup (fun e => W.D (Z e) (ψ e)) ⊔ z) ≤ Fintype.card E * (δ * u) ∧
        exc (univ.sup fun e => W.D (Z e) (ψ e)) (D ⊔ z) ≤ Fintype.card E * (δ * u) := by
    obtain ⟨g, fix, far⟩ := exists_perm_disjoint (A := Q \ R) (c.union A.countable_sites) W.countable (cQ.mono Set.sdiff_subset) (by sites)
    have k : (univ.sup fun e => (W.move g).D (Z e) (ψ e)) = perm g (univ.sup fun e => W.D (Z e) (ψ e)) := by
      rw [Hom.map_finsetSup]; exact sup_congr rfl fun e _ => by rw [← Frame.D_move, (Z e).move_eq_self fun x m => fix x (.inl (sub e m))]
    refine ⟨W.move g, S.full.move_mem h.mem g, h.width.trans e₄, h.unit.trans e₃, ?_, ?_⟩
    · have := (Set.disjoint_image_iff g.injective).2 ((room ()).off.mono_right sW)
      rw [Site.image_of_fix fun x m => fix x (.inl m)] at this; exact (this.union_left far).mono_left (by simp)
    rw [k, ← On.fixed oD fix, ← On.fixed (On.inr oz) fix, Frame.move_space]; simp only [← Hom.map_sup, ← Hom.map_inf, Emb.excess_hom_eq, Emb.rk_eq]
    refine ⟨(rk_mono (le_inf inf_le_left ((inf_le_inf_right _ (h.le.trans e₁.le)).trans ((inf_sup_co _ (A.plain_sup_tie α s)).trans e₂.ge)))).trans
      (h.unit.trans e₃ ▸ h.rk_le), ?_, ?_⟩ <;> refine (Minors.Modules.excess_finsetSup_le₄ ..).trans ((sum_le_card_nsmul _ _ (δ * u) fun e m => ?_).trans (by simp))
    · refine le_trans ?_ (h.unit.trans e₃ ▸ h.into e)
      refine le_trans (excess_mono₃ ?_ (sup_le (sup_le_sup (le_sup (f := fun e => W.D (Z e) (ψ e)) m) (e₂.le.trans le_sup_left)) (le_sup_of_le_right le_sup_right)))
        (excess_sup_right_le _ _ (s.insertNone.sup A.co))
      exact (le_sup_co _ (A.plain_D (.inl ⟨_, rfl⟩) (.inr (b e).off) _)).trans (sup_le_sup_right (inf_le_inf_right _ e₁.ge) _)
    · exact (excess_mono₃ le_rfl (sup_le_sup (le_sup (f := fun e => (A.frame (v e)).D (Z e) (ψ e)) m) (e₂.le.trans le_sup_left))).trans (h.unit.trans e₃ ▸ h.onto e)
  let one (T : Frame Ω G P) : Tuple Ω G P Unit := ⟨fun _ => T, fun _ _ n => (n rfl).elim⟩
  have dR : Disjoint R U.sites := Set.disjoint_iUnion_left.2 dU
  clear oQ room h e₁ e₂ e₃ e₄
  have copy := Minors.Modules.excess_pow_div_unit_eq (U := one U) (V := one W) (R := R ∪ Q \ U.sites) (A := X) (N := Y ⊔ univ.sup fun e => U.D (Z e) (ψ e))
    (N' := Y ⊔ univ.sup fun e => W.D (Z e) (ψ e)) (Minors.Modules.areCopies (S := S) (c.union (cQ.mono Set.sdiff_subset))
    (Set.disjoint_iUnion_right.2 fun _ => dR.union_left Set.disjoint_sdiff_left)
    (Set.disjoint_iUnion_right.2 fun _ => dW.mono_left (Set.union_subset_union_right _ Set.sdiff_subset)) fun _ => ⟨mU, mW, wW.trans wU.symm⟩) (.const (by sites))
    (by simpa [Minors.Modules.Probe.rel, hang, one] using Minors.Modules.Probe.same (S := S) (R := R ∪ Q \ U.sites) (X := Y) ⟨fun e => one (Z e), fun e _ => ψ e,
      fun e _ => ⟨1, by simpa using (b e).fits⟩, fun e => Set.iUnion_subset fun _ => (sub e).trans Set.subset_union_left⟩ (by sites) (one U) (one W))
  have pu (Q : Ω.Sub Unit) : Q.pow Unit = Q := by ext; simp
  simp only [Tuple.space, Tuple.unit, univ_unique, inf_singleton, prod_singleton, one, pu] at copy
  set D' := univ.sup fun e => W.D (Z e) (ψ e)
  have oD' : On (R ∪ W.sites) D' := Class.finsetSup _ fun e _ => on_D Set.subset_union_right ((sub e).trans Set.subset_union_left)
  have lD' : D' ≤ W.space := Finset.sup_le fun _ _ => Frame.D_le_left ..
  have oW := W.on_space; have y0 := exc_nonneg ⊤ Y'
  rw [← copy, uW, ← sub_div, abs_div, abs_of_pos pos, div_le_iff₀ pos]; clear copy; clear_value D D' z R
  have change (X) {K K' : Ω.Sub Unit} {r} (a : On (R ∪ A.sites ∪ W.sites) K) (b : On (R ∪ A.sites ∪ W.sites) K') (h : exc K' K ≤ r) :
      exc X (Y ⊔ K) ≤ exc X (Y ⊔ K') + r * exc ⊤ Y' := by
    grw [excess_triangle₄ X (Y ⊔ K'), ← h, ← excess_inf_sup_eq_mul₆ (Q := (R ∪ A.sites ∪ W.sites)ᶜ) b a (Class.top _) (by sites) disjoint_compl_right, excess_sup_le₂,
      excess_eq_zero₂.2 le_sup_left, zero_add, inf_top_eq, sup_comm K, le]
  have a₁ := change (X ⊓ W.space) (K := D ⊔ z) (K' := D' ⊔ z) (r := Fintype.card E * (δ * u)) (by sites) (by sites)
    ((excess_sup_le₂ ..).trans (by rwa [excess_eq_zero₂.2 le_sup_right, add_zero]))
  have a₂ := change (X ⊓ W.space) (K := D' ⊔ z) (K' := D ⊔ z) (r := Fintype.card E * (δ * u)) (by sites) (by sites)
    ((excess_sup_le₂ ..).trans (by rwa [excess_eq_zero₂.2 le_sup_right, add_zero]))
  have a₃ := change (X ⊓ W.space) (K := D') (K' := D' ⊔ W.space ⊓ z) (r := δ * u) (by sites) (by sites) (by grw [excess_sup_le₂, excess_self₃, excess_le_rk₂, h₁, zero_add])
  have a₄ : exc (X ⊓ W.space) (Y ⊔ (D' ⊔ W.space ⊓ z)) ≤ exc (X ⊓ W.space) (Y ⊔ (D' ⊔ z)) := by
    rw [excess_eq_rank_sub_rank_inf₂, excess_eq_rank_sub_rank_inf₂]; gcongr 2; refine le_inf inf_le_left ?_
    have := inf_sup_pow (X := W.space) (X' := z) (Q := Y) (by sites) (by sites); rw [pu] at this
    grw [inf_le_right (a := X), inf_comm, sup_left_comm, sup_inf_assoc_of_le _ lD', sup_left_comm Y, sup_comm Y (_ ⊓ _), this]
    exact sup_le_sup_left (le_inf (inf_le_right.trans le_sup_left) (inf_le_left.trans (sup_comm ..).le)) _
  have a₅ : exc X (Y ⊔ (D ⊔ z)) ≤ exc X Y' * exc ⊤ (z ⊔ W.space) + exc (X ⊓ W.space) (Y ⊔ (D ⊔ z)) := by
    rw [← excess_inf_sup_eq_mul₆ (R := Q) (Q := Qᶜ) this.1 this.2.2 (Class.top _) (by sites) disjoint_compl_right, inf_top_eq]
    have i := inf_sup_pow (X := X) (X' := Y') (Q := z ⊔ W.space) (by sites) (by sites); rw [pu] at i
    have : X ⊓ (Y' ⊔ (z ⊔ W.space)) ≤ X ⊓ W.space ⊔ (Y ⊔ (D ⊔ z)) := by
      refine (le_inf ((inf_le_inf_right _ le_sup_left).trans i.ge) inf_le_left).trans ?_
      rw [sup_inf_assoc_of_le _ inf_le_left, Indep.sup_inf (by sites) (by sites)]; clear * - le; order
    grw [excess_triangle₄ X (X ⊓ (Y' ⊔ (z ⊔ W.space))) (Y ⊔ _), excess_mono₃ this le_rfl, excess_sup_le₂, excess_self₃, add_zero, excess_eq_rank_sub_rank_inf₂ X (X ⊓ _), inf_left_idem, ← excess_eq_rank_sub_rank_inf₂]
  have a₆ : exc ⊤ (z ⊔ W.space) ≤ (G.vol (A.width s) + 1) * (δ * u) := by
    have := rk_sup_add_inf W.space z; rw [W.rk_space, uW, wW] at this; rw [excess_of_ge₂ le_top] at size ⊢; rw [sup_comm]; linarith
  have a₇ := mul_le_mul (excess_mono₃ (le_top (a := X)) (le_refl Y')) a₆ (exc_nonneg ..) y0
  have a₈ : exc (X ⊓ W.space) (Y ⊔ (D ⊔ z)) ≤ exc X (Y ⊔ (D ⊔ z)) := excess_mono₃ inf_le_left le_rfl
  have a₉ : exc (X ⊓ W.space) (Y ⊔ (D' ⊔ z)) ≤ exc (X ⊓ W.space) (Y ⊔ D') := excess_mono₃ le_rfl (sup_le_sup_left le_sup_left _)
  have p := mul_nonneg (mul_nonneg d.le pos.le) y0
  have := mul_le_mul_of_nonneg_right l.le (mul_nonneg pos.le y0); have := mul_nonneg (G.vol_pos (A.width_pos s)).le p
  rw [abs_le]; constructor <;> linarith

theorem slide {v w Z ψ} (a : A.Bears s v Z ψ) (b : A.Bears s w Z ψ) : Tiny #s fun α => exc ((A.frame v).D Z ψ) ((A.frame w).D Z ψ ⊔ A.rel α s) := fun ε e => by
  obtain ⟨c, p, u⟩ := A.exists_unit s
  have thin (_ : Λ) (_ : Unit) : Tendsto (fun α : Cell G => α) G.thin G.thin := tendsto_id
  let q : Minors.Modules.Probe Unit Unit Z.sites S :=
    ⟨fun _ => ⟨fun _ => Z, fun _ _ n => (n rfl).elim⟩, fun _ _ => ψ, fun _ _ => ⟨1, by simpa using a.fits⟩, fun _ => Set.iUnion_subset fun _ => .rfl⟩
  filter_upwards [A.thinStarBush.thin_pos s thin, (A.thinStarBush.tendsto_slide s thin Z.countable (fun j => by simpa [thinStarBush, Tuple.sites] using a.off.mono_right (A.frame_subset j))
    (p := q) (v := fun _ => v) (v' := fun _ => w) (fun _ => ⟨fun _ => a.wide, mem_insertNone.1 a.mem⟩) (fun _ => ⟨fun _ => b.wide, mem_insertNone.1 b.mem⟩)
    (Class.bot _)).eventually_le_const (div_pos e p)] with α pos h
  rw [div_le_iff₀ pos] at h
  simp only [StarFamily.unit, StarFamily.top_eq, StarFamily.ties_eq_sup_starRelationsAt, univ_unique, inf_singleton, sup_singleton, prod_singleton, A.starTree_space_relations_unit_width_eq α s, u, Minors.Modules.Probe.rel, hang,
    bot_sup_eq, ← mul_assoc, div_mul_cancel₀ _ p.ne'] at h
  have d (v) := A.plain_D (.inl ⟨v, rfl⟩) (.inr a.off) ψ
  rw [rel, ← sup_assoc, quotRank_sup_complement_eq _ ((d w).sup (A.plain_sup_tie α s)) (d v)]; exact (excess_mono₃ (inf_le_inf_left _ le_sup_left) le_rfl).trans h

end Family
end SteinbergForms.ModuleWords
