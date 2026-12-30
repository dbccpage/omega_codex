import Gln.GaussianModel.FormsAsCovers.MainTheorem.Products.Spans.SubspacesFromHeart

set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace FormsAsCovers.Summit.Products.Spans
open CategoryTheory Limits RamanujanBound RamanujanBound.Slicing Topology Real Products.Union FormsAsCovers.Hall.Angles FormsAsCovers.Hall.Angles.Regular HeartRankSequence.Space
open GenericFibreTheory.Rational (toQuot)
open Filter hiding principal map comap
open Sized (size)
open Order.Ideal (principal principal_le_iff)
variable {ι : Type} {T : HeartRankSequence ι} {η : ℝ}

abbrev HeartRankSequence.Row (T : HeartRankSequence ι) := Set.Iic T.u
abbrev HeartRankSequence.twist (T : HeartRankSequence ι) (t : T.Row) (n : ι) := (T.S n).s.T (T.c * t.1)
theorem HeartRankSequence.mem (t : T.Row) : (T.c * t.1 : ℚ) ∈ Set.Icc 0 (T.c * T.u : ℚ) := ⟨by positivity, by gcongr; exact t.2⟩

structure Ray (T : HeartRankSequence ι) where
  P : T.Space
  V (t : T.Row) (n : ι) : ModuleCat.{0} (T.k n)ᵐᵒᵖ
  [finite (t : T.Row) (n : ι) : Module.Finite (T.k n)ᵐᵒᵖ (V t n)]
  iso (t : T.Row) (n : ι) : (toQuot _).obj (V t n) ≅ (T.S n).H.obj ((T.twist t n).obj (P.X n))
  act (t : T.Row) (z : T.Scalar t) (n : ι) : P.V n ⟶ V t n
  natural (t : T.Row) (z : T.Scalar t) (n : ι) : ∃ x : 𝟭 _ ⟶ T.twist t n, (toQuot _).map (act t z n) ≫ (iso t n).hom = (P.iso n).hom ≫ (T.S n).H.map (x.app _)
  spans (t : T.Row) : ∀ δ > 0, ∃ (k : ℕ) (z : Fin k → T.Scalar t), ∀ n, ∃ x : Fin k → (𝟭 _ ⟶ T.twist t n),
    (∀ i, (toQuot _).map (act t (z i) n) ≫ (iso t n).hom = (P.iso n).hom ≫ (T.S n).H.map ((x i).app _)) ∧
      ∀ {Y Z} (q : _ ⟶ Z), (T.S n).τ.below (π / 2 - δ) Y → (T.S n).τ.above (-(π / 2)) Z → (∀ i, (x i).app Y ≫ q = 0) → q = 0

attribute [instance] Ray.finite

structure Fills {L : Type*} [Lattice L] [Sized L] (η : ℝ) (y x : L) : Prop where
  within : y ≲ x
  le : ex x y ≤ η

theorem Fills.ex {L : Type*} [Lattice L] [Sized L] {x y x' y' : L} (h : Fills η x' x) (k : Fills η y' y) : ex x y ≤ ex x' y' + η ∧ ex x' y' ≤ ex x y + η := by
  constructor <;> linarith [ex_near x x' y y', ex_near x' x y' y, h.1.eq, k.1.eq, h.2, k.2]

theorem le_of_small {a b : ℝ} (c : ℝ) (h : ∀ η > 0, a ≤ b + c * η) : a ≤ b :=
  le_of_forall_pos_le_add fun _ p => let ⟨η, q, l⟩ := exists_pos_mul_lt p c; (h η q).trans (by linarith)

namespace Ray
variable (R : Ray T) {R' : Ray T} {I J : R.P.Part} {A : R.P.Sub} {w : R.P.Witness} (t : T.Row)

abbrev row : T.Space := ⟨R.V t, _, R.iso t, R.P.bounded.of_le R.P.bounded 1 fun n => by push_cast; linarith [(T.drops n).mass_twist (T.mem t) (R.P.X n)]⟩
abbrev twist (w : R.P.Witness) : (R.row t).Witness :=
  ⟨fun n => (T.twist t n).map (w.y n), w.bounded.of_le w.bounded 1 fun n => by push_cast; linarith [(T.drops n).mass_twist (T.mem t) (w.Y n)]⟩

def span (I : R.P.Part) : (R.row t).Part := ⨆ z, map (Q := R.row t) (R.act t z) I

theorem span_iSup {κ : Sort*} (I : κ → R.P.Part) : R.span t (⨆ k, I k) = ⨆ k, R.span t (I k) :=
  (iSup_congr fun _ => (Union.gc (gc _)).l_iSup).trans iSup_comm
theorem span_sup (I J) : R.span t (I ⊔ J) = R.span t I ⊔ R.span t J := (iSup_congr fun _ => (Union.gc (gc _)).l_sup).trans iSup_sup_eq
theorem span_mono : Monotone (R.span t) := .of_map_sup (R.span_sup t)
theorem span_within (h : I ≲ J) : R.span t I ≲ R.span t J := .iSup_le fun z => ((shrinks_map _).within h).mono le_rfl (le_iSup_of_le z le_rfl)
theorem span_alike (h : I ≋ J) : R.span t I ≋ R.span t J := ⟨R.span_within t h.1, R.span_within t h.2⟩

theorem eventually_span (I) (p : 0 < η) : ∀ᶠ A in large I, ex (R.span t I) (R.span t (principal A)) ≤ η := by
  obtain _ | _ := isEmpty_or_nonempty (T.Scalar t); exact .of_forall fun _ => (ex_eq_zero (iSup_le isEmptyElim)).trans_le p.le
  obtain ⟨B, h, l⟩ := ((frequently_iSup (p := fun B => ∀ᶠ A in large I, B ∈ R.span t (principal A)) (fun a b => (a.and b).mono fun _ h => Order.Ideal.sup_mem h.1 h.2) fun z =>
    ((eventually_mem (map (Q := R.row t) (R.act t z) I)).mono fun B ⟨A, m, l⟩ => (eventually_ge m).mono fun A' k =>
      le_iSup (fun z => map (Q := R.row t) (R.act t z) (principal A')) z ⟨A, k, l⟩).frequently).and_eventually (eventually_ex_le (R.span t I) p)).exists
  exact h.mono fun _ m => (ex_mono le_rfl (principal_le_iff.2 m)).trans l

theorem span_eq (h : Shows A w) (low : w.Low) {B} (k : Shows B (R.twist t w)) : R.span t (principal A) ≋ principal B := by
  refine ⟨.iSup_le fun z => ?_, ?_⟩
  · choose x e using R.natural t z
    rw [HeartRankSequence.Space.map, image_principal]
    exact within_principal.2 ((h.push (Q := R.row t) e).within k fun n => ⟨_, ((x n).naturality _).symm⟩)
  obtain ⟨δ, pos, low⟩ := low.exists_gt
  obtain ⟨m, z, spans⟩ := R.spans t δ pos
  choose x e spans using spans
  have sum (s : Finset (Fin m)) : ∃ C ∈ R.span t (principal A), ∃ v, Shows C v ∧ ∀ i ∈ s, ∀ n, ∃ f, f ≫ v.y n = w.y n ≫ (x n i).app _ := by
    induction s using Finset.cons_induction with
    | empty => exact ⟨⊥, Order.Ideal.bot_mem _, Low.bot.imp fun _ h => ⟨h.1, nofun⟩⟩
    | cons i s _ ih =>
      obtain ⟨C, mem, v, c, l⟩ := ih
      exact ⟨_, Order.Ideal.sup_mem (le_iSup (fun z => map (Q := R.row t) (R.act t z) (principal A)) (z i) ⟨A, le_refl A, le_rfl⟩) mem, _, (h.push (Q := R.row t) (e · i)).sup c,
        (Finset.forall_mem_cons ..).2 ⟨fun _ => ⟨_, biprod.inl_desc ..⟩, fun j m n => let ⟨f, e⟩ := l j m n; ⟨f ≫ biprod.inr, by simpa⟩⟩⟩
  obtain ⟨C, mem, v, c, l⟩ := sum .univ
  choose Z p tri using fun n => IsTri.cone (v.y n)
  refine (within_principal.2 (le_of_tendsto' (k.ex c tri) fun n => ?_)).mono le_rfl (principal_le_iff.2 mem)
  have := spans n (((T.twist t n).map (w.y n) ≫ p n) ≫ (T.S n).τ.hiπ (-(π / 2)) _) (low n) (by simp) fun i => by
    obtain ⟨f, e⟩ := l i (by simp) n
    rw [Category.assoc, ← (x n i).naturality_assoc, Functor.id_map, ← reassoc_of% e, (tri n).zero_assoc]; simp
  rw [HeartRankSequence.rank, ← RankFn.comp_inj _ _ (RankFn.inj _ ((T.S n).τ.isCut (-(π / 2)) _).tri ((dim_rankFn ..).trans ((T.S n).τ.rk_of_below ((T.S n).τ.below_lo ..)))), this,
    RankFn.zero, zero_div]

theorem tendsto_size (h : Shows A w) (low : w.Low) : Tendsto (fun n => (rowRank (T.S n).τ (T.c * t.1)).r (w.y n) / T.unit n) T.𝒰 (𝓝 (size (R.span t (principal A)))) := by
  obtain ⟨B, k⟩ := (R.twist t w).exists
  rw [(R.span_eq t h low k).size_eq, size_principal]; exact k.size

theorem exists_low (h : Wide I) (s : Finset T.Row) (p : 0 < η) : ∃ A, Low A ∧ Fills η (principal A) I ∧ ∀ t ∈ s, Fills η (R.span t (principal A)) (R.span t I) := by
  have : Nonempty {A // Low A ∧ principal A ≲ I} := ⟨⊥, .bot, .of_le bot_le⟩
  have le : I ≲ ⨆ A : {A // Low A ∧ principal A ≲ I}, principal A.1 := h.within fun A a b => .of_le (le_iSup_of_le ⟨A, a, b⟩ le_rfl)
  obtain ⟨A, a, b, c⟩ := ((frequently_iSup (I := fun A : {A // Low A ∧ principal A ≲ I} => principal A.1) (p := fun A => Low A ∧ principal A ≲ I)
    (fun {A B} a b => ⟨a.1.sup b.1, principal_sup A B ▸ a.2.sup_le b.2⟩) fun A => by simpa [large_principal] using A.2).and_eventually
      ((eventually_ex_le _ p).and (s.eventually_all.2 fun t _ => R.eventually_span t _ p))).exists
  exact ⟨A, a.1, ⟨a.2, (le.ex_le .rfl).trans b⟩, fun t m => ⟨R.span_within t a.2, ((R.span_within t le).ex_le .rfl).trans (c t m)⟩⟩

theorem ex_first (h : Wide I) (k : Wide J) : ex (R.span ⊥ I) (R.span ⊥ J) = ex I J := by
  suffices ∀ {I}, Wide I → size (R.span ⊥ I) = size I by rw [ex, ex, ← span_sup, this k, this (h.sup k)]
  refine fun {I} h => eq_of_forall_dist_le fun η p => ?_
  obtain ⟨A, ⟨w, a, low⟩, b, c⟩ := R.exists_low h {⊥} p
  specialize c ⊥ (by simp)
  have := tendsto_nhds_unique (R.tendsto_size ⊥ a low) (a.size.congr fun n => by rw [show (T.c * (⊥ : T.Row).1 : ℚ) = 0 from mul_zero _, rowRank_zero])
  refine abs_sub_le_iff.2 ⟨?_, ?_⟩ <;> linarith [b.2, c.2, b.1.ex_eq, c.1.ex_eq, b.1.size_le, c.1.size_le, size_principal A]

def close (I : R.P.Part) : R.P.Part := I ⊔ ⨆ A : {A // Low A ∧ R.span ⊤ (principal A) ≲ R.span ⊤ I}, principal A.1

theorem le_close (I) : I ≤ R.close I := le_sup_left
theorem span_close (I) : R.span ⊤ (R.close I) ≋ R.span ⊤ I :=
  ⟨by rw [close, span_sup, span_iSup]; exact Within.rfl.sup_le (.iSup_le (·.2.2)), .of_le (R.span_mono _ le_sup_left)⟩
theorem wide_close (h : Wide I) : Wide (R.close I) :=
  have : Nonempty {A // Low A ∧ R.span ⊤ (principal A) ≲ R.span ⊤ I} := ⟨⊥, .bot, .of_le (R.span_mono _ bot_le)⟩
  h.sup (.iSup fun A => Seen.wide (A.2.1.imp fun _ => And.left))
theorem mem_close (h : Low A) (k : R.span ⊤ (principal A) ≲ R.span ⊤ I) : principal A ≤ R.close I := le_sup_of_le_right (le_iSup_of_le ⟨A, h, k⟩ le_rfl)
theorem close_mono : Monotone R.close := fun _ _ l => sup_le (l.trans le_sup_left) (iSup_le fun A => R.mem_close A.2.1 (A.2.2.mono le_rfl (R.span_mono _ l)))
theorem within_close (h : Wide J) (k : R.span ⊤ J ≲ R.span ⊤ I) : J ≲ R.close I := h.within fun _ a b => .of_le (R.mem_close a ((R.span_within _ b).trans k))

structure Closed where
  X (n : ι) : Sat (T.S n).τ (T.c * T.u) (R.P.X n)
  bounded : T.Bounded (X · |>.obj)
  A : R.P.Sub
  shows : Shows A ⟨(X · |>.ι), bounded⟩
  low : Witness.Low ⟨(X · |>.ι), bounded⟩

variable {R} in
theorem Closed.tendsto (C : R.Closed) (h : Shows A w) (low : w.Low) (t : T.Row) :
    Tendsto (fun n => (rowRank (T.S n).τ (T.c * t.1)).r (w.y n ≫ (C.X n).p) / T.unit n) T.𝒰 (𝓝 (ex (R.span t (principal A)) (R.span t (principal C.A)))) := by
  obtain ⟨⟨B, b⟩, B', b'⟩ := And.intro (R.twist t w).exists (R.twist t ⟨(C.X · |>.ι), C.bounded⟩).exists
  rw [(R.span_eq t h low b).ex_eq (R.span_eq t C.shows C.low b'), ex_principal]
  simpa using b.ex b' fun n => (C.X n).tri.map (T.twist t n)

theorem exists_closed (wide : Wide I) (h : Shows A w) (low : w.Low) (le : principal A ≲ R.close I) (s : Finset T.Row) (p : 0 < η) :
    ∃ C : R.Closed, (∀ n, w.y n ≫ (C.X n).p = 0) ∧ principal C.A ≲ R.close I ∧ ∀ t ∈ s, Fills η (R.span t (principal C.A)) (R.span t (R.close I)) := by
  obtain ⟨B, ⟨v, b, low'⟩, le', near⟩ := R.exists_low (R.wide_close wide) s p
  obtain ⟨δ, pos, top, _⟩ := (Eventually.and (low.sup low') (eventually_le_nhds pi_div_two_pos)).exists_gt
  choose X least below mass last _ using fun n => (T.drops n).exists_closure ((w.sup v).y n) (top n) ⟨by angles, by angles⟩
  have bounded := (w.sup v).bounded.of_le R.P.bounded 5 mass
  obtain ⟨C, c⟩ := Witness.exists ⟨(X · |>.ι), bounded⟩
  have low'' : Witness.Low ⟨(X · |>.ι), bounded⟩ := (eventually_le_nhds pos).mono fun _ _ n => (below n).mono
  have zero (n) := (least n _).1 (X n).tri.zero
  have big := within_principal.2 ((h.sup b).within c fun n => (X n).tri.lift _ (zero n))
  have mem : principal C ≲ R.close I := .of_le <| R.mem_close ⟨_, c, low''⟩ <| .trans ((R.span_within _ big).ex_eq.trans_le (sub_nonpos.2
    (le_of_tendsto_of_tendsto' (R.tendsto_size ⊤ c low'') (R.tendsto_size ⊤ (h.sup b) (low.sup low')) fun n => div_le_div_of_nonneg_right (last n) (T.pos n).2.le)))
      ((R.span_within _ (principal_sup A B ▸ le.sup_le le'.1)).trans (R.span_close I).1)
  exact ⟨⟨X, _, C, c, low''⟩, fun n => by simpa using biprod.inl ≫= zero n, mem, fun t m => ⟨R.span_within t mem,
    (Within.rfl.ex_le (R.span_within t (big.mono (principal_le_iff.2 (le_sup_right (a := A) (b := B))) le_rfl))).trans (near t m).2⟩⟩

theorem _root_.FormsAsCovers.Summit.Products.Spans.HeartRankSequence.sin_pos (T : HeartRankSequence ι) : 0 < sin T.β := (T.drops (T.𝒰.nonempty_of_mem univ_mem).some).sin_pos

theorem torsion (h : Wide I) (k : Wide J) (u : I ≤ J) (v : J ≤ R.close I) : sin T.β * ex (R.span t (R.close I)) (R.span t J) ≤ 8 * ex (R.close I) J := le_of_small 17 fun η p => by
  obtain ⟨A, ⟨w, a, low⟩, le, near⟩ := R.exists_low k {t, ⊥, ⊤} p
  obtain ⟨C, zero, -, near'⟩ := R.exists_closed h a low (le.1.mono le_rfl v) {t, ⊥, ⊤} p
  have lim (t) := (R.tendsto_size t C.shows C.low).sub (R.tendsto_size t a low)
  simp only [← (R.span_within _ (within_principal.2 (a.within C.shows fun n => (C.X n).tri.lift _ (zero n)))).ex_eq] at lim
  have main := le_of_tendsto_of_tendsto' ((lim t).const_mul (sin T.β)) (((lim ⊥).add (lim ⊤)).const_mul 8) fun n => by
    rw [show (T.c * (⊥ : T.Row).1 : ℚ) = 0 from mul_zero _]; simp only [← sub_div, ← add_div, ← mul_div_assoc]
    exact div_le_div_of_nonneg_right ((T.drops n).torsion _ (low.self_of_nhds n).mono (zero n) (T.mem t)) (T.pos n).2.le
  have e (t m) := (near' t m).ex (near t m)
  nlinarith [(e t (by simp)).1, (e ⊥ (by simp)).2, (e ⊤ (by simp)).2, R.ex_first (R.wide_close h) k, ((R.span_close I).1.mono le_rfl (R.span_mono _ u)).eq, T.sin_pos, sin_le_one T.β]

def err (I J : R.P.Part) : ℝ := ex (R.span t J) (R.span t I) + ex (R.span t (R.close J)) (R.span t (R.close I)) - 2 * ex (R.span t J) (R.span t (R.close I))

theorem err_nonneg (I J) : 0 ≤ R.err t I J := by
  unfold err; linarith [ex_mono (le_refl (R.span t J)) (R.span_mono t (R.le_close I)), ex_mono (R.span_mono t (R.le_close J)) (le_refl (R.span t (R.close I)))]

theorem chain_of {a b : ℝ} (u : 0 ≤ a) (v : 0 ≤ b) (torsion : ∀ {I J}, Wide I → Wide J → I ≤ J → J ≤ R.close I → a * ex (R.span t (R.close I)) (R.span t J) ≤ b * ex (R.close I) J)
    {Y : ℕ → R.P.Part} (m : Monotone Y) (h : ∀ j, Wide (Y j)) (N : ℕ) : a * ∑ j ∈ .range N, R.err t (Y j) (Y (j + 1)) ≤
    2 * b * (∑ j ∈ .range N, ex (Y (j + 1) ⊓ R.close (Y j)) (Y j) + ex (R.close (Y N)) (Y N)) := by
  suffices a * (∑ j ∈ .range N, R.err t (Y j) (Y (j + 1)) + ex (R.span t (R.close (Y N))) (R.span t (Y N))) ≤
    2 * b * (∑ j ∈ .range N, ex (Y (j + 1) ⊓ R.close (Y j)) (Y j) + ex (R.close (Y N)) (Y N)) by linarith [mul_nonneg u (ex_nonneg (R.span t (R.close (Y N))) (R.span t (Y N)))]
  induction N with
  | zero => simp; linarith [torsion (h 0) (h 0) le_rfl le_sup_left, mul_nonneg v (ex_nonneg (R.close (Y 0)) (Y 0))]
  | succ N ih =>
    have le := R.close_mono (m N.le_succ); have le' := sup_le (R.le_close _) le
    have := torsion (h (N + 1)) ((h (N + 1)).sup (R.wide_close (h N))) le_sup_left le'
    rw [ex_of_le le', ex_of_le (R.span_mono t le'), span_sup] at this
    rw [Finset.sum_range_succ, Finset.sum_range_succ, err, ex_of_le (R.span_mono t le), ex_of_le (R.span_mono t (m N.le_succ)), ex_of_le (le_inf (m N.le_succ) (R.le_close _)),
      ex.eq_1 (R.span t (Y (N + 1)))]
    rw [ex_of_le (R.le_close _), ex_of_le (R.span_mono t (R.le_close _))] at ih ⊢
    linarith [congr(b * $(Sized.mod (Y (N + 1)) (R.close (Y N))))]

variable (R') in
structure Hom where
  φ (n : ι) : R.P.V n ⟶ R'.P.V n
  isMap : IsMap φ
  row (t : T.Row) (n : ι) : (R.row t).V n ⟶ (R'.row t).V n
  comm (t : T.Row) (z : T.Scalar t) (n : ι) : φ n ≫ R'.act t z n = R.act t z n ≫ row t n

namespace Hom
variable {R} (f : R.Hom R') {I' J' : R'.P.Part}

theorem span_map (t I) : R'.span t (map f.φ I) = map (f.row t) (R.span t I) := .trans (iSup_congr fun z => by
  simp only [image_image]; congr 1
  exact funext₂ fun A n => (Submodule.map_comp ..).symm.trans (congr(Submodule.map $(f.comm t z n).hom (A n)).trans (Submodule.map_comp ..))) (Union.gc (gc _)).l_iSup.symm

theorem map_close (h : map f.φ I ≤ I') : map f.φ (R.close I) ≤ R'.close I' := (Union.gc (gc _)).l_le <| sup_le ((Union.gc (gc _)).le_u (h.trans le_sup_left)) <|
  iSup_le fun A => (Union.gc (gc _)).le_u <| (image_principal ..).trans_le <| R'.mem_close (A.2.1.push f.isMap) <| .mono (by
    rw [← image_principal (gc f.φ).monotone_l, f.span_map, f.span_map]; exact (shrinks_map _).within A.2.2) le_rfl (R'.span_mono _ h)

def defect (t : T.Row) (I J : R.P.Part) (I' J' : R'.P.Part) : ℝ :=
  ex (R.span t J) (R.span t I) + ex (R'.span t J') (R'.span t I') - 2 * ex (map (f.row t) (R.span t J)) (R'.span t I')

variable (hI : Wide I) (hJ : Wide J) (hI' : Wide I') (hJ' : Wide J') (le : I ≤ J) (le' : I' ≤ J') (u : map f.φ I ≤ I') (v : map f.φ J ≤ J')
include hI hJ hI' hJ' le le' u v

theorem closed (t) : letI d t := f.defect t (R.close I) (R.close J) (R'.close I') (R'.close J'); sin T.β * d t ≤ 8 * (d ⊥ + d ⊤) := le_of_small 68 fun η p => by
  obtain ⟨_, h, low⟩ := Low.bot (P := R.P)
  have into {A : R.P.Sub} {I I'} (h : principal A ≲ R.close I) (u : map f.φ I ≤ I') : principal (push f.φ A) ≲ R'.close I' :=
    ((shrinks_map f.φ).within h).mono (image_principal ..).ge (f.map_close u)
  obtain ⟨A, -, a, nA⟩ := R.exists_closed hI h low (.of_le bot_le) {t, ⊥, ⊤} p
  obtain ⟨B, ab, b, nB⟩ := R.exists_closed hJ A.shows A.low (a.mono le_rfl (R.close_mono le)) {t, ⊥, ⊤} p
  choose g m using f.isMap
  obtain ⟨A', aa, a', nA'⟩ := R'.exists_closed hI' (A.shows.push m) A.low (into a u) {t, ⊥, ⊤} p
  obtain ⟨B', bb, -, nB'⟩ := R'.exists_closed hJ' (A'.shows.sup (B.shows.push m)) (A'.low.sup B.low)
    ((principal_sup A'.A (push f.φ B.A)).symm ▸ (a'.mono le_rfl (R'.close_mono le')).sup_le (into b v)) {t, ⊥, ⊤} p
  have lim (t) := ((A.tendsto B.shows B.low t).add (A'.tendsto B'.shows B'.low t)).sub ((A'.tendsto (B.shows.push m) B.low t).const_mul 2)
  simp only [← image_principal (gc f.φ).monotone_l, f.span_map] at lim
  have main := le_of_tendsto_of_tendsto' ((lim t).const_mul (sin T.β)) (((lim ⊥).add (lim ⊤)).const_mul 8) fun n => by
    rw [show (T.c * (⊥ : T.Row).1 : ℚ) = 0 from mul_zero _]; simp only [← sub_div, ← add_div, ← mul_div_assoc, Category.assoc]
    exact div_le_div_of_nonneg_right ((T.drops n).compare (g n) (ab n) (by simpa using biprod.inl ≫= bb n) (by simpa using aa n) (by simpa using biprod.inr ≫= bb n)
      (T.mem t)) (T.pos n).2.le
  have e (s) (m : s ∈ ({t, ⊥, ⊤} : Finset _)) : |f.defect s (R.close I) (R.close J) (R'.close I') (R'.close J') -
      f.defect s (principal A.A) (principal B.A) (principal A'.A) (principal B'.A)| ≤ 4 * η := by
    have a := (nB s m).ex (nA s m); have b := (nB' s m).ex (nA' s m)
    have c := Fills.ex ⟨(shrinks_map (f.row s)).within (nB s m).1, (shrinks_map _ _ _).trans (nB s m).2⟩ (nA' s m)
    unfold defect; exact abs_le.2 ⟨by linarith, by linarith⟩
  change sin T.β * f.defect t _ _ _ _ ≤ 8 * (f.defect ⊥ _ _ _ _ + f.defect ⊤ _ _ _ _) at main
  nlinarith only [main, p, abs_le.1 (e t (by simp)), abs_le.1 (e ⊥ (by simp)), abs_le.1 (e ⊤ (by simp)), T.sin_pos, sin_le_one T.β]

theorem compare (t) : sin T.β * f.defect t I J I' J' ≤
    8 * (f.defect ⊥ I J I' J' + f.defect ⊤ I J I' J' + (R.err t I J + R.err ⊥ I J) + (R'.err t I' J' + R'.err ⊥ I' J')) := by
  have e (t) : |f.defect t I J I' J' - f.defect t (R.close I) (R.close J) (R'.close I') (R'.close J')| ≤ R.err t I J + R'.err t I' J' := by
    have a := R.span_mono t (R.le_close I); have b := R.span_mono t (R.le_close J); have a' := R'.span_mono t (R'.le_close I'); have b' := R'.span_mono t (R'.le_close J')
    have c := R'.span_mono t (f.map_close u); have d := R'.span_mono t v
    rw [f.span_map] at c d; unfold defect err
    generalize R.span t I = i, R.span t J = j, R.span t (R.close I) = x, R.span t (R.close J) = y, R'.span t I' = i', R'.span t J' = j', R'.span t (R'.close I') = x',
      R'.span t (R'.close J') = y' at *
    have sub {P : T.Space} {i j x y : P.Part} (a : i ≤ x) (b : j ≤ y) : ex j i + ex y x ≤ ex j x + ex y i ∧ ex j x ≤ ex j i ∧ ex j x ≤ ex y x := by
      refine ⟨?_, ex_mono le_rfl a, ex_mono b le_rfl⟩
      rw [← sup_of_le_left b, ex_sup, ex_sup]; linarith [ex_mono (le_refl y) (sup_le_sup_left a j)]
    have := sub ((Union.gc (gc _)).le_u c) b
    simp only [← ex_map] at this
    refine abs_le.2 ⟨?_, ?_⟩ <;> linarith only [this, sub a' d, sub a b, sub a' b']
  have z {R : Ray T} (I J) : R.err ⊤ I J = 0 := by rw [err, (R.span_close J).ex_eq (R.span_close I), Alike.rfl.ex_eq (R.span_close I)]; ring
  nlinarith only [f.closed hI hJ hI' hJ' le le' u v t, abs_le.1 (e t), abs_le.1 (e ⊥), abs_le.1 (e ⊤), z I J, z I' J', T.sin_pos, sin_le_one T.β]

omit hI hJ le le' in
theorem err_eq (inj : ∀ t, pull (f.row t) ⊥ ≲ ⊥) (onto : ⊤ ≲ push f.φ ⊤) (u' : I' ≲ map f.φ I) (v' : J' ≲ map f.φ J) (t) : R'.err t I' J' = R.err t I J := by
  have iso (t I J) : ex (R'.span t (map f.φ I)) (R'.span t (map f.φ J)) = ex (R.span t I) (R.span t J) := by
    rw [f.span_map, f.span_map]
    refine tendsto_nhds_unique (large_ex ((tendsto_image _ _).comp tendsto_fst) ((tendsto_image _ _).comp tendsto_snd)) ((large_ex tendsto_fst tendsto_snd).congr fun A => ?_)
    refine (Alike.rfl.ex_eq ⟨.of_le ((gc _).le_u_l _), ?_⟩).trans (ex_push ..).symm
    exact (Within.rfl.sup_le ((inj t).mono le_rfl bot_le)).mono (fun n => (Submodule.comap_map_eq ..).le) le_rfl
  have close {I I'} (h : Wide I') (u : map f.φ I ≤ I') (v : I' ≲ map f.φ I) : R'.close I' ≋ map f.φ (R.close I) := by
    have a : R'.close I' ≲ map f.φ (comap f.φ (R'.close I')) := .of_frequently <| Eventually.frequently <| (eventually_mem _).mono fun A m =>
      (within_principal.2 ((onto.mono le_top le_rfl).le_inf (.rfl (x := A)))).mono le_rfl (principal_le_iff.2 ⟨_, ⟨A, m, le_rfl⟩, fun n => (inf_le_inf_right _ LinearMap.map_le_range).trans (Submodule.map_comap_eq (f.φ n).hom (A n)).ge⟩)
    exact ⟨a.trans ((shrinks_map _).within (R.within_close (top_inf_eq (comap f.φ _) ▸ Wide.top.meet f.isMap (R'.wide_close h)) ((iso ..).ge.trans
      (((R'.span_close I').1.trans (R'.span_within _ v)).mono (R'.span_mono _ ((Union.gc (gc _)).l_u_le _)) le_rfl)))), .of_le (f.map_close u)⟩
  have e {I J I' J'} (a : I' ≋ map f.φ I) (b : J' ≋ map f.φ J) := ((R'.span_alike t a).ex_eq (R'.span_alike t b)).trans (iso ..)
  rw [err, err, e ⟨v', .of_le v⟩ ⟨u', .of_le u⟩, e (close hJ' v v') (close hI' u u'), e ⟨v', .of_le v⟩ (close hI' u u')]

end Hom
end Ray
end FormsAsCovers.Summit.Products.Spans
