import Gln.GaussianModel.Foundations.Nullstellensatz.Spectral.ChainConvergence
import Gln.GaussianModel.Foundations.Nullstellensatz.Flat.Basic

noncomputable section
namespace GaussianFoundations.Nullstellensatz.Spectrum
open Filter Topology Galois MeasureTheory Equiv Lin.Sub
variable {K L N Ω : Lin} [Tensor K] [Sited L] [Sited N] [Tensor Ω] {V : ℕ → Type} {ι κ μ : Type} [Finite ι] [Finite κ] [Finite μ]
  {i : SitedFieldEmbedding K L} {B : Family V L} {A : L.Sub ι} {σ : SitedFieldEmbedding L N} {φ : Lax L Ω}

theorem rk_reindex_tens (e : ι ≃ μ) (X : L.Sub κ) : rk ((A.reindex e).tens X) = rk (A.tens X) := by
  rw [← rk_reindex (e.prodCongr (.refl κ)) (A.tens X)]; congr 1; ext; simp [e.surjective.forall]

theorem rk_tens_reindex (e : ι ≃ μ) (X : L.Sub κ) : rk (X.tens (A.reindex e)) = rk (X.tens A) := by
  rw [← rk_reindex (.prodCongr (.refl κ) e) (X.tens A)]; congr 1; ext; simp [e.surjective.forall]

theorem indep_of_reindex {e : ι ≃ μ} {X : L.Sub κ} (h : Indep (A.reindex e) X) : Indep A X := by
  rw [show A = (A.reindex e).reindex e.symm by ext; simp]; exact (Apart X).reindex h

theorem block_good (s : Scalars i) (b : ∀ n a, Free (B n a)) {n} {e : Term V n} (h : (B.image σ).IsBlock (σ.comp i) e) (g : Good φ) :
    Free (e.eval B) ∧ e.eval (fun n a => φ (B n a)) = φ (e.eval B) := by
  induction h with
  | member a => exact ⟨b _ a, rfl⟩
  | copy k _ ih => exact ⟨ih.1.perm k, by simp [ih.2, g.map_perm]⟩
  | @sum m n _ _ _ _ x y =>
    have e {M : Lin} (X : M.Sub _) (Y) : X.comap (.pull (Fin.castAdd n)) ⊓ .comap (.pull (Fin.natAdd m)) Y = (X.prod Y).reindex finSumFinEquiv := by ext; simp
    simp only [Term.eval, e]
    exact ⟨fun _ _ X d => by rw [rk_reindex_tens, rk_reindex, free_prod x.1 y.1 (indep_of_reindex d)], by simp [x.2, y.2]⟩
  | @times n e a Q _ q d x =>
    replace q : B n a = (i Q).pow _ := (σ.eq_iff.1 q).trans (Lax.map_pow ..)
    replace d : Indep (e.eval B) (i Q) := by simpa [Indep] using d
    have f := free_inf_pow x.1 (s.free Q) d
    simp only [Term.eval, q, x.2]
    refine ⟨f, (eq_of_le_of_rk_le (φ.inf_le ..) ?_).symm⟩
    rw [g.rk_eq f, Lax.map_pow, rk_free_pow (s.free Q) d, rk_free_pow (g.free (s.free Q)) (d.imp fun _ => .imp g.on g.on), g.rk_eq x.1, g.rk_eq (s.free Q)]
  | @graph m n e a Γ p _ q inj l x =>
    replace q : B m a = i Γ := σ.eq_iff.1 q
    replace l : e.eval B ≤ (i Γ).map p := σ.le_iff.1 (by simpa using l)
    have k {M : Lin} [Sited M] (j : SitedFieldEmbedding K M) : j Γ ⊓ .ker p = ⊥ := by simpa using congrArg (j ·) inj
    have r {M : Lin} [Sited M] (j : SitedFieldEmbedding K M) (X) : rk ((j Γ).map p ⊓ X) = rk (j Γ ⊓ .comap p X) := by
      rw [← map_inf_comap]; exact rk_map_eq fun _ m z => (k j).le ⟨m.1, z⟩
    have f : Free (i Γ ⊓ (e.eval B).comap p) := free_of_indep₂ (i Γ) (e.eval B) fun _ _ X d d' => by
      rw [← rk_map_tens (s.free Γ) (by simpa using s.free (Γ.map p)) (k i) inf_le_left d, map_inf_comap, ← r, inf_eq_right.2 l, x.1 d']
    obtain ⟨j, -, t⟩ := s.good g
    simp only [Term.eval, q, x.2]
    refine ⟨f, (eq_of_le_of_rk_le (le_inf (φ.mono inf_le_left) (φ.le_comap inf_le_right)) ?_).symm⟩
    rw [g.rk_eq f, ← t, ← r, ← r, inf_eq_right.2 l, ← g.rk_eq x.1]; exact rk_mono inf_le_right

theorem good_onto (s : Scalars i) (g : Good φ) {f : Mat ι κ} (a : Free A) (b : Free (A.map f)) (c : Free (A ⊓ .ker f)) :
    (φ A).map f = φ (A.map f) ∧ φ A ⊓ .ker f = φ (A ⊓ .ker f) := by
  have sum := rk_sup_add_inf A (.ker f)
  have free : Free (A ⊔ .ker f) := free_of_indep A fun μ _ X d => by
    have d' : Indep (.ker f : L.Sub ι) X := (Apart X).comap (Class.bot _)
    have u := rk_sup_add_inf (A.tens X) (tens (.ker f) X); have v := rk_exact (f.left μ) ((A ⊔ .ker f).tens X)
    rw [tens_inf_tens, inf_idem, a d, s.ker f d', c (d.inf_left d')] at u
    rw [tens_inf_ker_left, inf_eq_right.2 le_sup_right, s.ker f d'] at v
    have l : ((A ⊔ .ker f).tens X).map (f.left μ) ≤ (A.map f).tens X := by rw [← Lin.Sub.comap_map, comap_tens]; exact map_le_iff.2 inf_le_left
    refine le_antisymm (by linear_combination rk_mono l - v + b ((Apart X).map d) + rk X * (rk_exact f A - sum)) ?_
    linear_combination rk_mono (sup_le (tens_mono (le_sup_left (a := A) (b := .ker f)) (le_refl X)) (tens_mono le_sup_right le_rfl)) - u + rk X * sum
  obtain ⟨j, -, t⟩ := s.good g
  have e := congrArg rk (g.map_sup a (s.ker f) free c); have r := g.rk_eq (s.ker f)
  have k : .ker f = φ (.ker f) := by simpa using t (.ker f)
  rw [← k] at e r
  have q := eq_of_le_of_rk_le (k ▸ φ.inf_le A (.ker f) : _ ≤ φ A ⊓ .ker f) (by linarith [rk_sup_add_inf (φ A) (.ker f), g.rk_eq a, g.rk_eq c, g.rk_eq free])
  exact ⟨eq_of_le_of_rk_le (φ.map_le ..) (by linarith [rk_exact f A, rk_exact f (φ A), g.rk_eq a, g.rk_eq b, g.rk_eq c, congrArg rk q]), q.symm⟩

theorem passes (s : Scalars i) (b : ∀ n a, Free (B n a)) (g : Good φ) : (B.image σ).Passes (σ.comp i) fun n a => φ (B n a) := by
  have k {n} {e : Term V n} h := block_good (σ := σ) (e := e) s b h g
  refine ⟨fun a => by simp [(k a).2, g.rk_eq (k a).1], fun f a b l => ?_, fun {_ _ x z y} f a b c e => ?_⟩
  · rw [(k a).2, (k b).2]; exact (φ.map_le ..).trans (φ.mono (σ.le_iff.1 (by simpa using l)))
  have p : (x.eval B).map f = y.eval B := σ.eq_iff.1 (by simpa using e.1)
  have q : x.eval B ⊓ .ker f = z.eval B := σ.eq_iff.1 (by simpa using e.2)
  rw [(k a).2, (k b).2, (k c).2, ← p, ← q]; exact good_onto s g (k a).1 (p ▸ (k b).1) (q ▸ (k c).1)

variable (σ) in
abbrev push (S : Subquot L Unit) : Subquot N Unit := ⟨σ S.bot, σ S.top, by simpa [lt_iff_le_not_ge] using S.lt⟩

theorem pieceType_push (S) : (B.image σ).pieceType (push σ S) = B.pieceType S := by
  have key {n} (e : Term V n) : ∀ (φ : Lax L S.lin) (ψ : Lax N (push σ S).lin), (∀ (ι : Type) [Finite ι] (X : L.Sub ι), (push σ S).raise (ψ (σ X)) = σ (S.raise (φ X))) →
      (push σ S).raise (e.induce (B.image σ) ψ) = σ (S.raise (e.induce B φ)) := by
    induction e with
    | copy k e ih => exact fun φ ψ h => ih _ _ fun ι _ X => by simpa using h ι (perm k X)
    | inf _ _ a b => intro φ ψ h; simp [a φ ψ h, b φ ψ h]
    | map _ _ a | comap _ _ a => intro φ ψ h; simp [a φ ψ h, Subquot.raise_map, Subquot.raise_comap]
    | _ => intro φ ψ h; simp [h]
  refine funext fun e => congrArg (limUnder _) (funext fun g => ?_)
  have := congrArg rk (key e.2 (S.lax.comp (perm g).toLax) ((push σ S).lax.comp (perm g).toLax) (by simp [Subquot.raise_lax]))
  rw [σ.rk_eq, Subquot.rk_raise, Subquot.rk_raise, show (push σ S).size = S.size by simp [Subquot.size]] at this
  simpa [S.size_pos.ne'] using this

theorem IsMeasure.unique {S} {μ ν} (h : B.IsMeasure S μ) (k : B.IsMeasure S ν) : μ = ν := by
  have := h.1; have := k.1
  refine IsProjectiveLimit.unique (P := fun s => ν.map s.restrict) (fun s => ext_of_forall_integral_eq_of_IsFiniteMeasure fun f => ?_) fun _ => rfl
  have m := s.measurable_restrict (X := fun _ => ℝ)
  rw [integral_map m.aemeasurable f.continuous.aestronglyMeasurable, integral_map m.aemeasurable f.continuous.aestronglyMeasurable]
  refine eq_of_forall_dist_le fun ε p => ?_
  obtain ⟨c, a, x⟩ := h.2 (fun τ => f (s.restrict τ)) (by fun_prop) (f.continuous.measurable.comp m) _ (half_pos p) _ .refl
  obtain ⟨d, b, y⟩ := k.2 (fun τ => f (s.restrict τ)) (by fun_prop) (f.continuous.measurable.comp m) _ (half_pos p) c a
  exact (dist_triangle_left ..).trans ((add_le_add (x d b) (y d .refl)).trans (add_halves ε).le)

theorem measurable_rename {U : ℕ → Type} (f : ∀ n, U n → V n) : Measurable (TermValueList.rename f) := .of_eval fun _ => measurable_pi_apply _

variable (B) in
def Member {ι : Type} [Finite ι] (A : L.Sub ι) : Prop := ∃ (n a g : _) (e : Fin n ≃ ι), (perm g (B n a)).reindex e = A

theorem member_self (n a) : Member B (B n a) := ⟨n, a, 1, .refl _, by ext; simp⟩

theorem tight_iff : Tight (Member B) A ↔ B.IsSubmodule A :=
  ⟨fun h n a g d => by simpa using h ⟨n, a, g, .refl _, by ext; simp⟩ d,
    by rintro h _ _ _ ⟨n, a, g, e, rfl⟩ d; simpa [rk_reindex_tens] using h n a g (indep_of_reindex d)⟩

theorem isModule (h : B.IsModule i) : IsModule i (Member B) where
  packings := h.packings
  scalar X := let ⟨a, e⟩ := h.constant _ (toFin X); ⟨_, a, 1, _, by rw [perm_one, e, map_toFin, reindex_toFin]⟩
  perm_mem := by rintro _ _ _ k ⟨n, a, g, e, rfl⟩ -; exact ⟨n, a, k * g, e, by simp [perm_mul]⟩
  sparse := by
    rintro _ _ _ ⟨n, a, g, e, rfl⟩ _ _ X S x y
    rw [Set.empty_union] at x y
    rw [rk_reindex_tens, ← (perm g⁻¹).rk_eq, perm_tens]
    simpa using h.le n a (perm g⁻¹ X) (by simpa using (indep_of_reindex ⟨S, x, y⟩).perm g⁻¹)
  rk_tens := by
    rintro _ _ _ _ _ _ S ⟨n, a, g, e, rfl⟩ ⟨m, b, k, f, rfl⟩ x y
    rw [Set.empty_union] at x y
    rw [rk_reindex_tens, rk_tens_reindex, ← (perm k⁻¹).rk_eq, perm_tens]
    simpa [perm_mul] using h.eq m b n a (k⁻¹ * g) (by simpa [perm_mul] using (indep_of_reindex (indep_of_reindex ⟨S, x, y⟩).symm).symm.perm k⁻¹)

variable [Complete L] [Complete N]

section
variable (s : Scalars i) (b : ∀ n a, Free (B n a)) (sub : ∀ X : N.Sub Unit, (B.image σ).IsSubmodule X ↔ ∃ Y, σ Y = X)
include sub
omit [Complete N]

omit [Complete L] in
theorem refines_iff {c d} : (B.image σ).Refines (.map (push σ) c) d ↔ ∃ c', Finer c c' ∧ c'.map (push σ) = d := by
  classical
  have lt {X Y : L.Sub Unit} : σ X < σ Y ↔ X < Y := by simp [lt_iff_le_not_ge]
  refine ⟨fun h => ?_, ?_⟩
  · induction h with
    | refl => exact ⟨c, .refl, rfl⟩
    | tail _ k ih =>
      obtain ⟨S, d, h, k, z⟩ := k; obtain ⟨c', f, e⟩ := ih; obtain ⟨Z, rfl⟩ := (sub _).1 z
      obtain ⟨S, m, rfl, rfl⟩ := (Multiset.map_eq_cons ..).2 e
      exact ⟨_, .tail (by rwa [Multiset.cons_erase m]) (.mk S (c'.erase S) (lt.1 h) (lt.1 k) trivial), by simp⟩
  rintro ⟨c', h, rfl⟩
  refine h.lift (Multiset.map (push σ)) ?_
  rintro _ _ ⟨S, d, h, k⟩
  simpa [Function.onFun] using OneCut.mk (push σ S) (d.map (push σ)) (lt.2 h) (lt.2 k) ((sub _).2 ⟨_, rfl⟩)

include s b

theorem isMeasure (S) : (B.image σ).IsMeasure (push σ S) ((pieceLaw S).map (typeAt B)) := by
  refine ⟨inferInstance, fun F cont m ε p c r => ?_⟩
  obtain ⟨c, f, rfl⟩ := (refines_iff sub (c := {S})).1 r
  obtain ⟨d, g, l⟩ := small_type s b cont m _ (div_pos p S.size_pos) c
  refine ⟨_, (refines_iff sub).2 ⟨d, g, rfl⟩, fun e k => ?_⟩
  obtain ⟨e, h, rfl⟩ := (refines_iff sub).1 k
  replace l : total _ e ≤ _ * total _ e := l e h
  replace f : Finer {S} e := (f.trans g).trans h
  have := continuous_typeAt s b; have t := measurable_typeAt s b
  have q := f.total_eq (e := fun S => ∫ x, F (typeAt B x) ∂pieceLaw S) fun S Z h k => by
    rw [← integral_add_measure (integrable_stone _) (integrable_stone _), pieceLaw_add]
  rw [f.total_eq (e := Subquot.size) (by simp [Subquot.size])] at l
  simp only [total, Multiset.map_singleton, Multiset.sum_singleton, div_mul_cancel₀ _ S.size_pos.ne'] at l q
  rw [integral_map t.aemeasurable m.aestronglyMeasurable, ← q, Multiset.map_map, ← Multiset.sum_map_sub]
  exact Multiset.abs_sum_le_sum_abs.trans (by simpa [pieceType_push, Subquot.size] using l)

theorem measure_eq (S : Subquot L Unit) : (B.image σ).measure (σ S.bot) (σ S.top) = (pieceLaw S).map (typeAt B) :=
  (dite_eq_left (push σ S).lt).trans (IsMeasure.unique (Classical.epsilon_spec ⟨_, isMeasure s b sub S⟩) (isMeasure s b sub S))

end

variable (h : B.IsModule i) {X Y : L.Sub Unit} {W : Set (TermValueList V)}
include h

theorem exists_model : ∃ (M : Lin) (_ : Sited M) (_ : Complete M) (σ : SitedFieldEmbedding M L) (j : SitedFieldEmbedding K M) (C : Family V M), σ.comp j = i ∧ C.image σ = B ∧
    Scalars j ∧ (∀ n a, Free (C n a)) ∧ ∀ X : L.Sub Unit, B.IsSubmodule X ↔ ∃ Y, σ Y = X :=
  let ⟨M, _, c, σ, j, r, q, s, t, e, f, _⟩ := exists_submodules (isModule h)
  ⟨M, _, c, σ, j, fun n a => r (B n a), q, funext₂ fun n a => e (tight_iff.2 (h.eq n a)), s, fun n a => f (member_self n a),
    fun _ => ⟨fun x => ⟨_, e (tight_iff.2 x)⟩, fun ⟨Y, e⟩ => e ▸ tight_iff.1 (t Y)⟩⟩

theorem measure_apply (x : B.IsSubmodule X) (y : B.IsSubmodule Y) (l : X ≤ Y) (m : MeasurableSet W) :
    B.measure X Y W = .ofReal (rk (Y ⊓ spec i B W) - rk (X ⊓ spec i B W)) := by
  obtain rfl | l := l.eq_or_lt; · simp [Family.measure]
  obtain ⟨M, _, _, σ, j, C, rfl, rfl, s, b, sub⟩ := exists_model h
  obtain ⟨X, rfl⟩ := (sub X).1 x; obtain ⟨Y, rfl⟩ := (sub Y).1 y
  have t := measurable_typeAt s b
  rw [measure_eq s b sub ⟨X, Y, by simpa [lt_iff_le_not_ge] using l⟩, Measure.map_apply t m, pieceLaw, (exists_law _).choose_spec _ (t m),
    show spec _ (C.image σ) = _ from spec_eq s b σ, label_eq s b]
  simp only [Label.image_apply, Label.map_apply _ m, ← Hom.map_inf, Emb.rk_eq]

theorem isPart_iff (m : MeasurableSet W) : B.IsPart W X ↔ X = spec i B W := by
  have bot : B.IsSubmodule (⊥ : L.Sub Unit) := tight_iff.1 (isModule h).tight.bot
  have key (x : B.IsSubmodule X) : B.measure ⊥ X = (B.measure ⊥ ⊤).restrict W ↔ ∀ U, MeasurableSet U → rk (X ⊓ spec i B U) = rk (spec i B W ⊓ spec i B U) :=
    Measure.ext_iff.trans <| forall₂_congr fun U u => by
      rw [Measure.restrict_apply u, measure_apply h bot x bot_le u, measure_apply h bot (tight_iff.1 (isModule h).tight.top) bot_le (u.inter m)]
      simp [rk_bot, Label.inter _ u m, inf_comm]
  refine ⟨fun ⟨x, e⟩ => ?_, fun e => ?_⟩
  · have a := (key x).1 e _ .univ; have b := (key x).1 e W m
    simp only [Label.univ, inf_top_eq, inf_idem] at a b
    exact (eq_of_le_of_rk_le inf_le_left (a.trans b.symm).le).symm.trans (eq_of_le_of_rk_le inf_le_right b.ge)
  have x : B.IsSubmodule X := e ▸ tight_iff.1 (spectral.tight (isModule h) member_self W)
  exact ⟨x, (key x).2 (by simp [e])⟩

theorem spec_rename {U : ℕ → Type} (f : ∀ n, U n → V n) {W} (m : MeasurableSet W) : spec i B (TermValueList.rename f ⁻¹' W) = spec i (fun n a => B n (f n a)) W :=
  have k := measurable_rename f m
  (spectral.le (isModule h) member_self (fun _ _ => member_self ..) k m (by simp)).antisymm (spectral.le (isModule h) (fun _ _ => member_self ..) member_self m k (by simp))

end Spectrum

open Spectrum Galois MeasureTheory

theorem proposition52 : ModulePointProperties := by
  intro K N _ _ _ i V B h
  obtain ⟨L, _, _, σ, j, B, rfl, rfl, s, b, sub⟩ := exists_model h
  have t := measurable_typeAt s b; have cont := continuous_typeAt s b
  have all : (B.image σ).measure ⊥ ⊤ = (pieceLaw (whole L)).map (typeAt B) := by simpa using measure_eq s b sub (whole L)
  refine ⟨fun ⟨X, Y, l⟩ x y => ?_, fun X Y Z x y z l k => Measure.ext fun W m => ?_, fun τ m => ?_, fun m n a f k => ?_⟩
  · obtain ⟨X, rfl⟩ := (sub X).1 x; obtain ⟨Y, rfl⟩ := (sub Y).1 y
    have k : X < Y := by simpa [lt_iff_le_not_ge] using l
    simp only [measure_eq s b sub ⟨X, Y, k⟩]
    exact ⟨fun μ => ⟨(IsMeasure.unique · (isMeasure s b sub ⟨X, Y, k⟩)), (· ▸ isMeasure s b sub ⟨X, Y, k⟩)⟩, by simp [map_measureReal_apply t, Subquot.size]⟩
  · rw [Measure.add_apply, measure_apply h x y l m, measure_apply h y z k m, measure_apply h x z (l.trans k) m,
      ← ENNReal.ofReal_add (sub_nonneg.2 (by gcongr)) (sub_nonneg.2 (by gcongr)), sub_add_sub_cancel']
  · obtain ⟨x, rfl⟩ : τ ∈ Set.range (typeAt B) := by_contra fun no => by
      obtain ⟨I, u, o, l⟩ := isOpen_pi_iff.1 (isCompact_range cont).isClosed.isOpen_compl τ no
      refine ((Measure.mem_support_iff_forall τ).1 m _ (set_pi_mem_nhds I.finite_toSet fun e m => (o e m).1.mem_nhds (o e m).2)).ne' ?_
      rw [all, Measure.map_apply t (.pi I.countable_toSet fun e m => (o e m).1.measurableSet)]
      exact measure_mono_null (fun x m => l m ⟨x, rfl⟩) measure_empty
    obtain ⟨Ω, _, c, φ, g⟩ := exists_at s x
    exact ⟨Ω, _, c, _, isTypeAt s b x g.toGood g.eq, passes s b g.toGood⟩
  have meas : Measurable fun τ : TermValueList V => τ ⟨n, a.map f⟩ := measurable_pi_apply _
  have int := integrable_stone (whole L) ((continuous_apply _).comp cont) (meas.comp t)
  rw [all, integrable_map_measure meas.aestronglyMeasurable t.aemeasurable, integral_map t.aemeasurable meas.aestronglyMeasurable]
  have free : Free (a.eval B) := let ⟨x⟩ := (stone L).nonempty; let ⟨_, _, _, _, g⟩ := exists_at s x; (block_good s b k g.toGood).1
  obtain ⟨u, _, r, l⟩ := nears_inf s free (s.ker f)
  refine ⟨int, (integral_mono int ((integrable_const (rk (a.eval B))).sub (integrable_stone _ r.1 r.2)) fun x => ?_).trans ?_⟩
  · obtain ⟨Ω, _, _, φ, g⟩ := exists_at s x
    simp only [Function.comp_apply, Pi.sub_apply, ← r.point g, ← isTypeAt s b x g.toGood g.eq, Family.type, Term.eval, (block_good s b k g.toGood).2]
    have : φ (.ker f) ≤ .ker f := by simpa using φ.comap_le ⊥ f
    linarith [rk_exact f (φ (a.eval B)), g.rk_eq free, rk_mono (inf_le_inf_left (φ (a.eval B)) this)]
  rw [integral_sub' (integrable_const _) (integrable_stone _ r.1 r.2), Term.eval_image, ← Hom.map_map, σ.rk_eq]
  simp [Subquot.size, rk_bot]; linarith [rk_exact f (a.eval B)]

theorem theorem53 : Theorem53 := by
  intro K N _ _ _ i V B h
  have k := isModule h
  refine ⟨spec i B, fun W m X => isPart_iff h m, spectral.on_empty k member_self, Measure.ext fun W m => ?_, fun X x W m => ?_,
    fun U f F W m a b => spec_rename h f m ▸ spectral.mem k (fun _ _ => member_self ..) a b W, fun N' _ _ σ V' B' f h' e W m => ?_⟩
  · rw [measure_apply h (tight_iff.1 k.tight.bot) (tight_iff.1 k.tight.top) bot_le m]; simp [rk_bot, Label.rk_eq _ m]
  · exact le_antisymm (by simpa using! Label.inv_iff.1 (spectral.inv k member_self (tight_iff.2 x)) W m) (by simp)
  rw [isPart_iff h' (measurable_rename f m), spec_rename h' f m]
  simp only [e]; exact congrArg (· W) (spectral.image σ k member_self (isModule h') fun n a => e n a ▸ member_self ..)

theorem imitationsAreModules : ImitationsAreModules := by
  intro K L N _ _ _ i τ p f
  have c := isCommutative_membersOf (fun _ : Unit => τ) (by simp)
  refine ⟨p, fun n X => ⟨.inl X, rfl⟩, ?_, ?_⟩
  · rintro n (A | A) ι _ X d
    exacts [(f.free A d).le, c.le ⟨(), A, rfl⟩ d]
  rintro n b m (A | A) g d
  · simpa using (f.free A).perm g d
  obtain X | X := b
  · have e {ι κ : Type} [Finite ι] [Finite κ] (X : N.Sub ι) (Y : N.Sub κ) : rk (X.tens Y) = rk (Y.tens X) := by
      rw [← rk_reindex (.prodComm ι κ)]; congr 1; ext; simp [and_comm]
    rw [e]; simpa [mul_comm] using f.free X d.symm
  · simpa using tight_of_member c ⟨(), X, rfl⟩ (c.perm_mem ⟨(), A, rfl⟩ (by simp)) d

end GaussianFoundations.Nullstellensatz
