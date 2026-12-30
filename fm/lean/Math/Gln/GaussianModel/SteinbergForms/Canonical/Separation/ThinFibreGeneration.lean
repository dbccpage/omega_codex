import Gln.GaussianModel.SteinbergForms.Canonical.Separation.ToricFrames
import Gln.GaussianModel.SteinbergForms.Canonical.Twins.FormsToJets

noncomputable section
namespace SteinbergForms.Canonical.Labels
open GaussianFoundations GaussianFoundations.Galois Maass RankTwoForms ValuedField Lin.Sub Filter Topology Filling PairedFactors FunctionFieldWithConstants
open SteinbergRankThree (Bop)
open Filling.Divisor (deg std)
open Cover (Framed)
open Cover.Lengths (Reads value)
open Cover.Points (toric above productValuationModule ray std_toric)
open Maass.Reduction.ValuationRanks.Valuations (diag diag_apply)

variable {K : Lin} [Tensor K] [ValuedField K] {ι κ P : Type} [Finite ι] [Finite κ] {S U : Set Site} {θ ε : ℝ} {N : K.Mod ι} {Z : K.Sub ι}

abbrev pr (b : Bool) : Mat (Bool × ι) ι := .pull (b, ·)

def along (Γ : K.Mod (Bool × ι)) (N : K.Mod ι) := (Γ ⊓ N.comap (pr false)).map (pr true)

def col (a : Bool → K.Map κ ι) : K.Map κ (Bool × ι) := (Lin.Map.pi a).comp (.ofMat (.pull Prod.snd))

theorem map_col (a : Bool → K.Map κ ι) (M b) : ((col a).act M).map (pr b) = (a b).act M := by
  rw [← act_ofMat, ← act_comp]; congr 1; ext; simp [col]

theorem right_eq (N : K.Mod ι) : N.right Bool = N.comap (pr false) ⊓ N.comap (pr true) := by ext; simp [Function.comp_def]

theorem col_le {a : Bool → K.Map κ ι} {M} (h : ∀ b, (a b).act M ≤ N) : (col a).act M ≤ N.right Bool := by
  simp only [right_eq, le_inf_iff, ← Lin.Sub.map_le_iff, map_col, h, and_self]

def ratio (a : Bool → Bop K) : K.Mod (Bool × ι) := (col fun b => diag ι (Bop.val (a b))).act (ball 0)

abbrev column (a : Bool → Bop K) := Bop.toMap (.of fun b (_ : Unit) => a b)

theorem act_pull_snd : (Lin.Map.ofMat (.pull Prod.snd)).act (ball 0) = (ball 0 : K.Mod Unit).left ι := by
  rw [act_ofMat, ball_left]; exact (map_ball_le ..).antisymm fun x m => ⟨_, map_ball_le (.pull ((), ·)) 0 ⟨x, m, rfl⟩, by ext; simp⟩

theorem ratio_eq (a : Bool → Bop K) : ratio a = ((column a).act (ball 0)).left ι := by
  rw [← act_left, ← act_pull_snd, ← act_comp, ratio]; congr 1; ext; simp [col, diag_apply, Bop.toMap]

theorem lies_column [SteinbergRankThree.Datum] {a : Bool → Bop K} (o : ∀ b, (a b).On S) : Lies S ((column a).act (ball 0)) :=
  Lies.act (by simp) (FilledFibreForms.on_toMap fun b _ => o b)

theorem lies_ratio [SteinbergRankThree.Datum] {a : Bool → Bop K} (o : ∀ b, (a b).On S) : Lies S (ratio (ι := ι) a) := by have := lies_column o; rw [ratio_eq]; exact Class.left _ this

theorem dep_left {Z : K.Sub κ} (p : 0 ≤ θ) (z : On S Z) (o : Lies Sᶜ N) : dep θ (ball 0) (N.left κ ⊔ (sub Z).right ι) = exc ⊤ Z * dep θ (ball 0) N := by
  have := len_product_left (ball 0) (ball θ ⊔ N) (ball 0 ⊔ sub Z) (torsion le_rfl le_sup_left)
  have e (N : K.Mod ι) (l : ball θ ≤ N) (o : Lies Sᶜ N) : N ⊡ (ball 0 ⊔ sub Z) = N.left κ ⊔ (sub Z).right ι := by
    rw [product_sup, product_sub, top_unique (a := ValuedField.span N) (by simpa using ValuedField.span.mono l)]; simp [tens]
  rw [e _ (ball_le_ball p) (by simp), e _ le_sup_left (by sites), len_sup_of_le le_sup_right, fibreRank_sup_sub _ _] at this
  simpa [dep, left_sup, sup_assoc, mul_comm] using this

theorem dep_left_le {Z : K.Sub κ} {A : K.Mod ι} {M} (p : 0 ≤ θ) (z : On S Z) (o : Lies Sᶜ N) (a : Lies Sᶜ A) (i : M ≤ ball 0) (j : N ≤ ball 0) :
    dep θ M (N.left κ ⊔ (sub Z).right ι) ≤ dep θ M (A.left κ ⊔ (sub Z).right ι) + exc ⊤ Z * dep θ A N := by
  have := len_le_add_lost i (J := ball θ ⊔ (N.left κ ⊔ (sub Z).right ι)) (J' := ball θ ⊔ ((A ⊔ N).left κ ⊔ (sub Z).right ι)) (by gcongr; simp) (torsion le_rfl le_sup_left)
  have s := dep_split (θ := θ) (inf_le_right (a := A)) inf_le_right N
  simp only [← dep_eq i, ← dep_eq le_rfl, dep_left p z o, dep_left p z (Class.sup _ a o), s, dep_inf_ball] at this
  have e : dep θ (ball 0) (A ⊓ ball 0 ⊔ N) = dep θ (ball 0) (A ⊔ N) := by
    simp only [dep_eq le_rfl, sup_left_comm (ball θ)]
    rw [inf_comm, inf_sup_assoc_of_le _ (sup_le (ball_le_ball p) j), len_self_inf]
  linarith [e ▸ this, dep_mono (θ := θ) (le_refl M) (show A.left κ ⊔ (sub Z).right ι ≤ (A ⊔ N).left κ ⊔ (sub Z).right ι by gcongr; simp)]

theorem dep_along [SteinbergRankThree.Datum] {a : Bool → Bop K} {M} (p : 0 ≤ θ) (i : ∀ b, (a b).lattice ≤ ball 0) (o : ∀ b, (a b).On Sᶜ) (z : On S Z) (s : Lies S N) (m : M ≤ ball 0) (l : sub Z ≤ N) :
    dep θ (along (M ⊔ ratio a) (ball θ ⊔ N)) N ≤ dep θ M (ratio a ⊔ (sub Z).right _) + exc ⊤ Z * dep θ (ball 0) (a false).lattice := by
  have keeps {N : K.Mod ι} (s : Lies S N) := col_le fun b => diag_act_le (o b) s (i b)
  have c : ratio (ι := ι) a ≤ ball 0 := by simpa using! keeps (N := ball 0) (by simp)
  have split := dep_inf (θ := θ) (M ⊔ ratio a) ((ball θ ⊔ N).comap (pr false)) ((ball θ ⊔ N).comap (pr true))
  have e (b) : ball θ ⊔ (ball θ ⊔ N).comap (pr b) = (ball θ ⊔ N).comap (pr b) := sup_eq_right.2 (Lin.Sub.map_le_iff.1 ((map_ball_le ..).trans le_sup_left))
  rw [e, e, ← right_eq, ← dep_map _ (sup_le m c), ← dep_map _ (inf_le_left.trans (sup_le m c))] at split
  have A : dep θ (M ⊔ ratio a) ((ball θ ⊔ N).right Bool) ≤ dep θ M (ratio a ⊔ (sub Z).right _) + dep θ (ball 0) N := by
    rw [dep_split le_sup_right c]; gcongr ?_ + ?_
    · exact (dep_le_of_le (sup_le_sup_left (le_sup_of_le_right le_sup_left) _) m).trans (by gcongr; exact le_sup_of_le_right l)
    exact ((dep_mono le_rfl (keeps (by sites))).trans (dep_image_le c le_rfl)).trans_eq dep_sup_ball
  have B : dep θ ((a false).lattice.pow ι) N ≤ dep θ ((M ⊔ ratio a).map (pr false)) N := by
    grw [← le_sup_right (a := M), ratio, map_col]
    refine dep_mono (fun x m => ?_) le_rfl
    choose v m e using fun i => (mem_act _).1 (mem_pow.1 m i)
    exact (mem_act _).2 ⟨(v · ()), by rw [show (ball 0 : K.Mod ι) = .pow ι (ball 0) by simp]; exact mem_pow.2 m, by ext i; simpa [Maass.Reduction.ValuationRanks.Valuations.diag_eq] using congrFun (e i) ()⟩
  have C := dep_le_sup (θ := θ) (M := ball 0) (M' := (a false).lattice.pow ι) (by grw [i]; simp) N
  grw [B, ← sup_le_sup_left l, dep_pow p (U := Sᶜ) (I := (a false).lattice) (Lies.act (by simp) (o false))] at C
  unfold along; linarith

variable [SteinbergRankThree.Datum] {n : ℕ} [n.AtLeastTwo] {Y : Fibre n K} {G : DimGroup} [MulAction G P] {V : Variety K G P} {pt : Y.Pt → P} (F : Framed Y V pt)
  {D E Ω : Filling.Divisor n} {w : Fin 2 → ℝ} {𝓐 : FunctionFieldWithConstants K Y.Pt} {g : Equiv.Perm Site}
set_option linter.unusedSectionVars false

def ν (ψ : Cell G) := F.degree * ψ.area

def kern (D) (ψ : Cell G) (y : Y.Pt) := (Y.act D D 1).preimage (F.Z D (pt y) ψ)

theorem ν_nonneg (ψ) : 0 ≤ ν F ψ := mul_nonneg F.degree_pos.le ψ.area_nonneg

theorem on_kern (D ψ y) : On Y.sites (kern F D ψ y) := Class.HasMap.preimage (on_one le_rfl) (F.on ..)

theorem eventually_excess_top_kernel_eq (h : D.Ample) : ∀ᶠ ψ in G.thin, ∀ y, exc ⊤ (kern F D ψ y) = ν F ψ := (F.thin_fits h).mono fun _ f _ => (excess_range₂ ..).symm.trans (F.excess_frame_Z_eq_degree_mul_area f _)

theorem image_kern {a} (h : Y.Acts D E a) (d : D.Ample) (e : E.Ample) (ψ y) : (Y.act D E a).image (kern F D ψ y) ≤ kern F E ψ y :=
  Lin.Map.image_le_iff.2 fun x m => by
    have := F.stable h d e (pt y) ψ (Lin.Map.mem_image.2 ⟨_, Lin.Map.mem_preimage.1 m, rfl⟩)
    simpa only [kern, Lin.Map.mem_preimage, ← Lin.Map.comp_apply, h.one_comp, h.comp_one] using this

theorem le_kern (D ψ y) : F.Z D (pt y) ψ ≤ kern F D ψ y := fun x m => by
  obtain ⟨z, -, rfl⟩ := Lin.Map.mem_image.1 (F.le _ _ _ m)
  rwa [kern, Lin.Map.mem_preimage, ← Lin.Map.comp_apply, (Frames.Acts.one le_rfl).comp_one]

theorem ball_le_kern (D ψ y) : ball 0 ≤ lat (Y.frame D) ⊔ sub (kern F D ψ y) := fun x m =>
  Lin.Sub.mem_sup.2 ⟨_, (img_self (Y := Y) (D := D)).le ((mem_act _).2 ⟨x, m, rfl⟩), _, by
    rw [kern, ← preact_sub, mem_preact, map_sub, ← Lin.Map.comp_apply, ← Hom.onMap_comp, (Frames.Acts.one le_rfl).comp_one, sub_self]; exact zero_mem _, add_sub_cancel ..⟩

theorem valued_column {a : Bool → _} (op : ∀ b, ToricFrameIntegralForm Y D E (a b)) : Valued Y (fun y => column (a · y)) (column (Y.gauss.value <| a ·)) :=
  .toMap (.of fun b _ => a b) fun b _ => ⟨_, Fibre.integral_iff.1 (op b).integral, height_toric (sub_mem (op b).target (op b).source), (op b).off⟩

theorem weighs_ratio {a : Bool → _} (op : ∀ b, ToricFrameIntegralForm Y D E (a b)) : Weighs Y (fun y => ratio (a · y)) (ratio (ι := ι) (Y.gauss.value <| a ·)) := by
  have := Fintype.ofFinite ι
  have e (M : K.Mod Bool) : M.left ι = Finset.univ.inf fun i => M.comap (.pull (·, i)) := by ext; simp [Function.comp_def]
  simp only [ratio_eq, e]
  induction (Finset.univ : Finset ι) using Finset.cons_induction with
  | empty => exact .const (M := ⊤) (by simp)
  | cons i _ _ h => simpa using (((Weighs.ball 0).act (valued_column op).graph).comap _).inf h

variable (Y 𝓐) in
def HasUnits : Prop := ∀ E ∈ toric n, deg E = 0 → ∀ θ ≥ 1, ∀ ε > 0, ∃ (A : _) (a : Bool → Y.Pt → Bop K), 𝓐.Mem A ∧
  (Y.gauss.mean fun y => gap θ (sub (A y)) ((column (a · y)).act (ball 0))) < ε ∧ ∀ b, a b ∈ Y.forms (cond b E 0 + ε • std n 1) ∧
    (∀ᶠ y in Y.gauss.mean.ae, (a b y).lattice ≤ ball 0) ∧ (Y.gauss.mean fun y => dep θ (ball 0) (a b y).lattice) ≤ ε

variable (𝓐) in
structure Untrapped : Prop where
  generates {w : Fin 2 → ℝ} : (std n w).Ample → ∀ θ ≥ 1, ∀ ε > 0, ∃ η > 0, ∀ I ≤ lat (Y.frame (std n w)), dep θ (lat (Y.frame _)) I ≤ η →
    ∀ᶠ ψ in G.thin, (Y.gauss.mean fun y => dep θ (ball 0) (I ⊔ sub (kern F _ ψ y))) ≤ ε * ν F ψ
  transfer {w : Fin 2 → ℝ} {U : Set Site} {θ ε : ℝ} {κ : Type} [Finite κ] {A H} {N : K.Mod κ} {M} : (std n w).Ample → 1 ≤ θ → 𝓐.Mem A → Weighs Y H N → Set.Countable U → Disjoint Y.sites U →
    (∀ y, On U (A y) ∧ Lies U (H y)) → Lies (Y.sites ∪ U) M → M ≤ (lat (Y.frame (std n w))).right κ → (∀ E, ((Y.gauss.jet _ E).right κ).act M ≤ N.left _) →
    (Y.gauss.mean fun y => dep θ (H y) (sub (A y))) < ε →
      ∀ᶠ ψ in G.thin, (Y.gauss.mean fun y => dep θ M ((sub (A y)).left _ ⊔ (sub (kern F _ ψ y)).right κ)) ≤ ε * ν F ψ
  units : HasUnits Y 𝓐

variable {F} (h : Untrapped F 𝓐)
include h

theorem Untrapped.exists_slide (t : E ∈ toric n) (z : deg E = 0) (amp : (std n w).Ample) (one : 1 ≤ θ) (s : S.Countable) (l : Y.sites ⊆ S) {D D' : Bool → Filling.Divisor n}
    (d : D false ∈ toric n) (d' : D' false ∈ toric n) (e : D true = D false + E) (e' : D' true = D' false + E) (le : ∀ b, D b ≤ std n w) (p : 0 < ε) :
    ∃ (C C' : _) (a : Bool → Y.Pt → Bop K), (∀ b, ToricFrameIntegralForm Y C (D b) (a b) ∧ ToricFrameIntegralForm Y C' (D' b) (a b) ∧ Off S (a b) ∧ dep θ (lat (Y.frame _)) (img Y C (D b) (a b)) ≤ ε ∧
      dep θ (lat (Y.frame _)) (img Y C' (D' b) (a b)) ≤ ε) ∧ ∀ᶠ ψ in G.thin, ∀ N, Lies Y.sites N → (Y.gauss.mean fun y => letI N := N ⊔ sub (kern F _ ψ y)
        dep θ (along ((col fun b => Y.act C (std n w) (a b)).act (ball 0) ⊔ ratio (a · y)) (ball θ ⊔ N)) N) ≤ ε * ν F ψ := by
  have θ₀ := zero_le_one.trans one
  have small (D) : ∀ᶠ η in 𝓝 (0 : ℝ), θ * rk (Y.frame D) - rk (Y.frame (D - η • std n 1)) * (θ - η) ≤ ε := by
    have := Filling.Divisor.continuous_volume (-std n 1) D
    simp only [smul_neg, neg_add_eq_sub, Y.rk_frame] at this ⊢
    exact (Continuous.tendsto (by fun_prop) 0).eventually_le_const (by simpa [mul_comm])
  obtain ⟨η, pos, near, near', half⟩ := ((small (D false)).and ((small (D' false)).and (eventually_le_nhds (show 0 < ε / 3 by positivity)))).exists_gt
  obtain ⟨A, a, U, u, off, mem, gap, k, oA, oa⟩ : ∃ (A : _) (a : Bool → Y.Pt → Bop K) (U : Set Site), U.Countable ∧ Disjoint S U ∧ 𝓐.Mem A ∧
      (Y.gauss.mean fun y => gap θ (sub (A y)) ((column (a · y)).act (ball 0))) < η ∧ (∀ b, a b ∈ Y.forms (cond b E 0 + η • std n 1) ∧
      (∀ᶠ y in Y.gauss.mean.ae, (a b y).lattice ≤ ball 0) ∧ (Y.gauss.mean fun y => dep θ (ball 0) (a b y).lattice) ≤ η) ∧ (∀ y, On U (A y)) ∧ ∀ b y, (a b y).On U := by
    obtain ⟨A, a, mem, gap, k⟩ := h.units E t z θ one η pos
    obtain ⟨U, u, oA⟩ := 𝓐.exists_on mem
    obtain ⟨W, c, oa⟩ := Y.exists_sites (a := a) fun b => ⟨_, (k b).1⟩
    obtain ⟨g, -, d⟩ := exists_perm_disjoint Set.countable_empty (u.union c) s (by simp)
    have e (y) : (column ((g • a ·) · y)).act (ball 0) = move g ((column (a · y)).act (ball 0)) := by
      rw [move_act, move_ball]; congr 1; exact (HodgeMetricFramesVote.toMap_eq ((Matrix.of fun b _ => a b).map (g • ·)) y).trans ((Cover.Lengths.ev_smul ..).trans (congrArg _ (HodgeMetricFramesVote.toMap_eq ..).symm))
    have f (x : Bop K) : (g • x).lattice = move g x.lattice := by simp
    exact ⟨_, (g • a ·), _, (u.union c).image g, d, 𝓐.perm g mem, by simpa only [e, ← move_sub, PairedFactors.gap, dep_move] using gap,
      fun b => ⟨Y.perm_mem g (k b).1, by rw [← move_ball g]; simp only [Pi.smul_apply, f, dep_move]; simpa using (k b).2⟩,
      fun y => On.image (On.inl (oA y)) g, fun b y => ((oa b y).mono Set.subset_union_right).perm g⟩
  have op {D : Bool → _} (d : D false ∈ toric n) (e : D true = D false + E) (b) : ToricFrameIntegralForm Y (D false - η • std n 1) (D b) (a b) :=
    ⟨.of_mem (k b).1 (fun y => (oa b y).mono (off.mono_left l).subset_compl_left) (by cases b <;> simp [e]), sub_mem d (Submodule.smul_mem _ _ (std_toric _)),
      b.rec d (e ▸ add_mem d t), (k b).2.1⟩
  have onto {D : Bool → Filling.Divisor n} (d : D false ∈ toric n) (e : D true = D false + E) (b) : dep θ (lat (Y.frame _)) (img Y (D false - η • std n 1) (D b) (a b)) ≤
      θ * rk (Y.frame (D false)) - rk (Y.frame (D false - η • std n 1)) * (θ - η) := by
    grw [(op d e b).dep_le θ₀, (k b).2.2, Y.rk_frame (D b), Y.rk_frame (D false), Filling.Divisor.volume_congr (E := D false) (by cases b <;> simp [e, z])]
    exact rk_nonneg _
  refine ⟨_, _, a, fun b => ⟨op d e b, op d' e' b, fun y => (oa b y).mono off.subset_compl_left, (onto d e b).trans near, (onto d' e' b).trans near'⟩, ?_⟩
  replace op (b) := (op d e b).mono (std_toric w) (le b)
  generalize D false - η • std n 1 = C at op ⊢
  have val := valued_column op
  have oH (y) := lies_column (oa · y)
  have i := col_le fun b => (op b).le_lat
  have j := i.trans (show _ ≤ ball 0 by grw [lat_le_ball]; simp)
  replace off := off.mono_left l
  filter_upwards [eventually_excess_top_kernel_eq F amp, h.transfer amp one mem ((Weighs.ball 0).act val.graph) u off (fun y => ⟨oA y, oH y⟩)
    (Lies.act (by simp) (.comp (.pi fun b => (op b).on (oa b)) (.ofMat _))) i (fun E => by
      refine le_trans ?_ ((act_mono _ ((jet_le_lat (Y := Y) (op true).source E).trans (lat_le_ball _))).trans (ratio_eq (Y.gauss.value <| a ·)).le)
      simp only [← act_comp]; refine le_of_eq ?_; congr 1; ext x ⟨b, i⟩
      simpa [col] using congr($(Y.gauss.jet_act E (op b).mem (op b).off) x i))
    ((Y.gauss.mean.mono fun _ => le_add_of_nonneg_left (dep_nonneg ..)).trans_lt gap)] with ψ r T N o
  have := ν_nonneg F ψ
  refine (Y.gauss.mean.mono_ae (g := fun y => dep θ ((col fun b => Y.act C _ (a b)).act (ball 0)) ((sub (A y)).left _ ⊔ (sub (kern F (std n w) ψ y)).right _) +
    ν F ψ * PairedFactors.gap θ (sub (A y)) ((column (a · y)).act (ball 0)) + ν F ψ * dep θ (ball 0) (a false y).lattice) ?_).trans ?_
  · filter_upwards [eventually_all.2 (op · |>.ae), val.1] with y x v
    have z := on_kern F (std n w) ψ y
    grw [dep_along θ₀ x ((op · |>.off) · y) z (by sites) j le_sup_right, ratio_eq,
      dep_left_le θ₀ z (Lies.compl (oH y) off) (Lies.compl (lies_sub.2 (oA y)) off) j v, r]
    gcongr; exact le_add_of_nonneg_right (dep_nonneg ..)
  rw [Weight.map_add, Weight.map_add, Weight.const_mul, Weight.const_mul]; unfold col; nlinarith [(k false).2.2]

theorem Untrapped.spans (t : D ∈ toric n) (amp : D.Ample) (l : D ≤ std n w) (one : 1 ≤ θ) :
    Small G.thin (ν F) fun ψ => Y.gauss.mean fun y => dep θ (ball 0) (img Y D (std n w) 1 ⊔ sub (kern F _ ψ y)) := fun ε p => by
  have θ₀ := zero_le_one.trans one
  have wide : (std n w).Ample := fun k => (amp k).trans_le (Filling.Divisor.deg_le l k)
  have key := pieces (Q := fun M => M ≤ ball 0 ∧ ∀ ε > 0, ∃ I ≤ lat (Y.frame (std n w)), dep θ M I ≤ ε ∧
    ∀ᶠ ψ in G.thin, (Y.gauss.mean fun y => dep θ I (img Y D _ 1 ⊔ sub (kern F _ ψ y))) ≤ ε * ν F ψ) Y.graded ?_ ?_ amp ?_ (std_toric w) le_rfl (Filling.Divisor.deg_le l)
  · obtain ⟨η, e, B⟩ := h.generates wide θ one _ (half_pos p)
    obtain ⟨I, i, a, b⟩ := key.2 _ (lt_min e (half_pos p))
    rw [above_gauss (std_toric w), twist_zero, Y.act_self (lat_le_sub _)] at a
    filter_upwards [b, B I i (a.trans inf_le_left)] with ψ b B
    grw [Y.gauss.mean.mono (g := fun y => dep θ (ball 0) (I ⊔ sub (kern F _ ψ y)) + dep θ I (img Y D _ 1 ⊔ sub (kern F _ ψ y))) fun y =>
      (dep_le_sup (i.trans (lat_le_ball _)) _).trans (by gcongr; simp), Weight.map_add, b, B, inf_le_right]
    exacts [by linarith, ν_nonneg ..]
  · exact ⟨bot_le, fun ε p => ⟨⊥, by simp [dep, p.le, mul_nonneg, ν_nonneg]⟩⟩
  · refine fun A ⟨a, u⟩ B ⟨b, v⟩ => ⟨sup_le a b, fun ε p => ?_⟩
    obtain ⟨I, i, x, u⟩ := u _ (half_pos p)
    obtain ⟨J, j, y, v⟩ := v _ (half_pos p)
    refine ⟨_, sup_le i j, by grw [dep_sup_le a b, ← add_halves ε]; exact add_le_add (x.trans' (by gcongr; simp)) (y.trans' (by gcongr; simp)), ?_⟩
    filter_upwards [u, v] with ψ u v
    grw [Y.gauss.mean.mono fun y => dep_sup_le (θ := θ) (i.trans (lat_le_ball _)) (j.trans (lat_le_ball _)) (img Y D _ 1 ⊔ sub (kern F _ ψ y)), Weight.map_add]; linarith
  intro E e k d
  rw [above_gauss e, twist_zero, ← img_eq (.one k)]
  refine ⟨(ToricFrameIntegralForm.one e (std_toric w) k).le_ball, fun ε p => ?_⟩
  obtain ⟨C, _, a, s, x⟩ := h.exists_slide (D := (cond · E D)) (D' := (cond · E D)) (sub_mem e t) (by simp [d]) wide one Y.countable le_rfl t t (by simp) (by simp) (by simp [l, k]) p
  refine ⟨_, ((s true).1.mono (std_toric w) k).le_lat, ((s true).1.dep_img (std_toric w) k).trans (s true).2.2.2.1,
    x.mono fun ψ x => (Y.gauss.mean.mono fun y => dep_mono ?_ le_rfl).trans (x _ (lies_img l))⟩
  refine (map_col (fun b => Y.act C _ (a b)) _ true).ge.trans (Lin.Sub.map_mono _ (le_inf le_sup_left (Lin.Sub.map_le_iff.1 ?_)))
  exact (map_col ..).trans_le (le_sup_of_le_right (le_sup_of_le_left ((s false).1.le_img l)))

end SteinbergForms.Canonical.Labels
