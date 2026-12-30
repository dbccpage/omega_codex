import Gln.GaussianModel.Varieties.Descent.ToricSections
import Gln.GaussianModel.Varieties.Heart.Statement
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 2000
noncomputable section
namespace GaussianVarieties.Descent
open GaussianCohomology Formula GaussianFoundations.Laurent Filter Topology TensorProduct
open GaussianFoundations (Site)
open Heart (Bundle Probes)
variable {F R J V V' : Type} [OpField F] [Algebra Qbar F] [OpField R] {S : Blocks} {T : Set Site} {𝒰 : Ultrafilter ℕ}

namespace Unfolds
variable [AddCommGroup V] [Module R V] [AddCommGroup V'] [Module R V'] {e e' g : R} {N : ℕ} (h : Unfolds V e N) (h' : Unfolds V' e' N) {G : V →ₗ[R] V'} {X Y : Submodule R R}

structure Maps (g : R) (G : V →ₗ[R] V') : Prop where
  mem : g ∈ R ∙ e'
  eq {x : h.ν → R} : (∀ k, x k ∈ R ∙ e) → G (h.Θ x) = h'.Θ fun k => x (Fintype.equivOfCardEq (h'.card.trans h.card.symm) k) * g

variable {h h'} (m : h.Maps h' g G)
include m

theorem Maps.unit : (h.trans (LinearEquiv.funUnique Unit R V).symm).Maps (h'.trans (LinearEquiv.funUnique Unit R V').symm) g (G.compLeft Unit) :=
  ⟨m.1, fun k => funext fun _ => m.2 k⟩

theorem Maps.map (l : X ≤ R ∙ e) : (h.push X).map G = h'.push (img X g) := by
  refine le_antisymm ?_ ?_
  · rintro _ ⟨_, ⟨x, k, rfl⟩, rfl⟩; exact h'.mem_push.2 ⟨_, fun _ => mul_mem_img (k _ trivial), (m.2 fun _ => l (k _ trivial)).symm⟩
  rintro _ ⟨x, k, rfl⟩
  choose y a b using fun i => mem_img.1 (k i trivial)
  exact ⟨_, h.mem_push.2 ⟨y ∘ (Fintype.equivOfCardEq (h'.card.trans h.card.symm)).symm, fun _ => a _, rfl⟩, (m.2 fun _ => l (a _)).trans (by simp [b])⟩

theorem Maps.comap (a : X ≤ R ∙ e) (b : Y ≤ R ∙ e') : h.push X ⊓ (h'.push Y).comap G = h.push (X ⊓ pre Y g) := by
  refine le_antisymm ?_ (le_inf (h.push_mono inf_le_left) (Submodule.map_le_iff_le_comap.1 ((m.map (inf_le_left.trans a)).trans_le (h'.push_mono (img_le.2 fun _ => And.right)))))
  rintro _ ⟨⟨x, k, rfl⟩, l⟩
  rw [SetLike.mem_coe, Submodule.mem_comap, m.2 fun _ => a (k _ trivial), h'.apply_mem b fun _ => Ideal.mul_mem_left _ _ m.1] at l
  exact ⟨x, fun i _ => ⟨k i trivial, (Equiv.surjective _).forall (p := (x · * g ∈ Y)).2 l i⟩, rfl⟩
end Unfolds

variable [Algebra Qbar R]

theorem Real.exists_fold {A : Type} [AddCommGroup A] [Module Qbar A] {Γ : Submodule Qbar A} {N} (r : Real R T Γ N) :
    ∃ Ψ : R ⊗[Qbar] A →ₗ[R] r.ν → R, (∀ x, (∀ k, x k ∈ R ∙ r.top) → Ψ (r.unfolds.Θ x) = x) ∧ ∀ c t, Lies Tᶜ c → Ψ (right c t) = (Ψ t · * c) := by
  refine ⟨.pi fun k => AlgebraTensorModule.lift (.toSpanSingleton R _ (∑ p, (r.co p).smulRight (r.σ p))) ∘ₗ right (r.v k), fun x m => funext fun k => ?_, fun c t l => funext fun k => ?_⟩
  · rw [unfolds_apply, ← (projects_span r.top_idem).mul (m k)]
    simp [vector_apply, r.dual, mul_assoc, ← mul_assoc (r.u _), r.units.mul, ← mul_assoc (r.τ _) r.o, r.copies.absorb, top, Finset.mul_sum, DFunLike.ite_apply]
  induction t with
  | tmul => simp [Finset.mul_sum, Finset.sum_mul, mul_assoc, fun p => ((commute_lies l (r.units.2 k)).mul_right (commute_lies l (r.copies.1 p))).eq]
  | add _ _ a b => simp only [map_add, Pi.add_apply, a, b, add_mul]

theorem exists_lifts (c : T.Countable) {A B : Flat J (UltraPower R 𝒰)} (a : Lies Tᶜ A.coef) (b : Lies Tᶜ B.coef) : ∃ H, Adapted R T H ∧
    ∃ A' B' : Flat J (ℕ → R), (A'.map (Heart.odd (moveBy H) ∘ ·)).map (UltraPower.mk 𝒰) = A ∧ (B'.map (Heart.odd (moveBy H) ∘ ·)).map (UltraPower.mk 𝒰) = B := by
  choose x ex lx using fun k p => exists_lift c ((a.apply k).apply p)
  choose y ey ly using fun k p => exists_lift c ((b.apply k).apply p)
  obtain ⟨D, d, cD, l⟩ := Lies.exists_countable (show Lies Tᶜ (x, y) by simpa only [lies_prod, lies_pi] using ⟨lx, ly⟩)
  obtain ⟨H, h, fix⟩ := exists_adapted R c cD (Set.subset_compl_iff_disjoint_left.1 d)
  simp only [lies_prod, lies_pi] at l
  exact ⟨H, h, ⟨A.mark, x⟩, ⟨B.mark, y⟩, by simp only [Flat.map, Function.comp_def, fix _ (l.1 ..), ex], by simp only [Flat.map, Function.comp_def, fix _ (l.2 ..), ey]⟩

namespace Probe
variable {K K' : Bundle R S.width} {n : ℕ → ℕ} {L L' : ℕ} (P : Probe K n L) {H : Site ↪ Site}

variable (𝒰) in
abbrev marks (a : ℤ) (j : Option S.Spot) := lim 𝒰 (P.marksAt a j)

theorem keeps_marks {c : UltraPower R 𝒰} (l : Lies P.sitesᶜ c) (a j) : c ∈ keeping (P.marks 𝒰 a j) :=
  let ⟨_, e, l⟩ := exists_lift P.countable l; e ▸ keeps_lim fun i => (P.off_keeps (l i)).2 a j

theorem lies_marks (a) : Lies P.sites (P.marks 𝒰 a) := lies_pi.2 fun j => lies_of_keeps P.countable fun _ l => P.keeps_marks l a j

abbrev size (S : Blocks) (C n : ℕ) := C * (Fintype.card (Marked.turn S.width n).μ * S.volume n)

abbrev scaled {C} (e : P.v.C * P.C = C) (i) : Unfolds (K.cx.V 1 × (Marked.turn S.width (n i)).μ → R ⊗[Qbar] S.Ring) (P.real i).top (size S C (n i)) :=
  { P.unfolds i with card := (P.unfolds i).card.trans (by rw [size, ← e]; ring) }

theorem exists_linear (Q : Probe K' n L') {C} (e : P.v.C * P.C = C) (e' : Q.v.C * Q.C = C) (a : Adapted R P.sites H) (b : Adapted R Q.sites H) {i} {g : R}
    (m : g ∈ R ∙ (Q.real i).top) (c : ∀ x, Commute (Heart.odd (moveBy H) x) g) :
    ∃ G, (P.scaled e i).Maps (Q.scaled e' i) g G ∧ (K.on (stage S (n i) H) (n i) 0).Linear (K'.on (stage S (n i) H) (n i) 0) G := by
  obtain ⟨Ψ, inv, lin⟩ := (P.real i).exists_fold
  have sub {A B : Set Site} {x : R} (l : Lies (A ∪ B)ᶜ x) := l.mono (Set.compl_subset_compl.2 Set.subset_union_left)
  let σ := Fintype.equivOfCardEq ((Q.scaled e' i).card.trans (P.scaled e i).card.symm)
  refine ⟨(Q.unfolds i).Θ ∘ₗ (.pi fun k => .mulRight R g ∘ₗ .proj (σ k)) ∘ₗ Ψ ∘ₗ spread.symm.toLinearMap,
    ⟨m, fun {x} k => congrArg (Q.unfolds i).Θ (funext fun r => congrArg (· (σ r) * g) ((congrArg Ψ (spread.symm_apply_apply _)).trans (inv x k)))⟩, fun x t => ?_⟩
  obtain ⟨t, rfl⟩ := spread.surjective t
  rw [show (K.on (stage S (n i) H) (n i) 0).act x (spread t) = spread (Real.right (Heart.odd (moveBy H) x.unop) t) from (funext (spread_right _ _)).symm]
  refine .trans (congrArg (Q.unfolds i).Θ (funext fun k => ?_)) ((congrArg spread ((Q.real i).unfolds_off (sub (b.off x.unop)) _)).trans (funext (spread_right _ _)))
  simp [lin _ _ (sub (a.off _)), (c _).right_comm]

theorem shows' [Nonempty S.ι] {C} (e : P.v.C * P.C = C) (h : Adapted R P.sites H) (i) {a : ℕ} (l : a ≤ L) :
    Shows (Heart.odd (moveBy H)) (P.scaled e i) (K.on (stage S (n i) H) (n i) a) (P.marksAt a · i) :=
  have s := P.shows (i := i) (a := a) h (by simpa); ⟨s.1, s.2, s.3, s.4⟩
end Probe

structure Rig (K : Probes R S.width) (n : ℕ → ℕ) (L : ℕ) where
  src : Probe K.src n 0
  tgt : Probe K.tgt n 0
  mid : Probe K.mid n L
  C : ℕ
  src_eq : src.v.C * src.C = C
  tgt_eq : tgt.v.C * tgt.C = C
  mid_eq : mid.v.C * mid.C = C

namespace Rig
variable {γ : Germs F R} {K : Probes R S.width} {L : ℕ} (P : Rig K γ.n L) {C ε : ℝ} {A B : Flat S.Spot (UltraPower R γ.filter)}

def sites := P.src.sites ∪ P.tgt.sites ∪ P.mid.sites
theorem countable : P.sites.Countable := (P.src.countable.union P.tgt.countable).union P.mid.countable

theorem pos : 0 < P.C := P.mid_eq ▸ Nat.mul_pos P.mid.v.pos
  (Nat.pos_of_mul_pos_right <| (P.mid.q 0).card ▸ Fintype.card_pos_iff.2 (not_isEmpty_iff.1 fun _ => by simpa using (P.mid.q 0).sum))

theorem size_eq (i H) : (Probe.size S P.C (γ.n i) : ℝ) = P.C * (stage (R := R) S (γ.n i) H).vol (γ.n i) ∧ 0 < (stage (R := R) S (γ.n i) H).vol (γ.n i) :=
  ⟨by simp [Heart.Stage.vol, S.cast_volume], mul_pos (by rw [Marked.card_turn]; positivity) (γ.vol_pos S i)⟩

variable [Nonempty S.ι]

set_option maxHeartbeats 1000000 in
theorem regularises (D : K.Regularises S L C) (lA : Lies P.sitesᶜ A.coef) (lB : Lies P.sitesᶜ B.coef) (pos : 0 < ε) :
    ∃ s : Finset (Option S.Spot), ∃ η > 0, ∀ g : Bool → Fin 2 → UltraPower R γ.filter, g ⫫ (A.coef, B.coef) →
    letI x := P.src.marks γ.filter 0; letI y := P.tgt.marks γ.filter 0; letI M := P.mid.marks γ.filter
    (∀ b k, g b k ∈ y none ∧ ∀ j ∈ s, exc (img (x j) (g b k)) (y j) < η) → ∀ a : ℕ, 0 < a → a + S.width + 1 < L →
      homology (act <| (P.mid.v.var γ.filter).x ·) (fun k => A.eval (M (a + k))) (fun k => B.eval (M (a + k))) ≤ ε + C * (
        exc (A.eval y) (B.eval y ⊔ ⨆ k, img (A.eval x) (g true k)) + exc (A.eval x ⊓ ⨅ k, pre (B.eval y) (g false k)) (B.eval x) +
        |∑ a ∈ .range (L + 1), exc (A.eval (M a)) (B.eval (M a)) - exc (A.eval x) (B.eval x) - exc (A.eval y) (B.eval y)|) := by
  classical
  obtain ⟨sA, bA, uA⟩ := A.exists_uses
  obtain ⟨sB, bB, uB⟩ := B.exists_uses
  have := P.pos
  obtain ⟨s, η, η0, D⟩ := D (bA + bB) (sA ∪ sB) (P.C * ε) (by positivity)
  obtain ⟨θ, θ0, small⟩ := exists_pos_mul_lt η0 (s.insertNone.card * P.C)
  refine ⟨s.insertNone, θ, θ0, fun g d near a lo hi => ?_⟩
  obtain ⟨T, cT, lg, lc⟩ := d.exists_countable
  choose g₀ e₀ l₀ using fun b k => exists_lift cT ((lg.apply b).apply k)
  obtain ⟨G, sub, cG, l₀⟩ := Lies.exists_countable (show Lies Tᶜ g₀ by simpa only [lies_pi])
  replace lc := lies_prod.1 (lc.mono (Set.subset_compl_comm.1 sub))
  obtain ⟨H, h, A, B, rfl, rfl⟩ := exists_lifts (P.countable.union cG) ((lA.inter lc.1).mono (Set.compl_union ..).superset)
    ((lB.inter lc.2).mono (Set.compl_union ..).superset)
  let g₁ b k i := g₀ b k i * (P.tgt.real i).top
  have hx := h.mono (D := P.src.sites) fun _ m => .inl (.inl (.inl m))
  have hy := h.mono (D := P.tgt.sites) fun _ m => .inl (.inl (.inr m))
  have hM := h.mono (D := P.mid.sites) fun _ m => .inl (.inr m)
  have x i := P.src.shows' P.src_eq hx i le_rfl
  have y i := P.tgt.shows' P.tgt_eq hy i le_rfl
  simp only [Nat.cast_zero] at x y
  obtain rfl : (fun b k => UltraPower.mk γ.filter (g₁ b k)) = g := funext₂ fun b k => (map_mul ..).trans <| e₀ b k ▸
    (projects_lim fun i => projects_span (P.tgt.real i).top_idem).mul (lim_mono (y · |>.le none) (e₀ b k ▸ (near b k).1))
  have two {R V : Type} [Ring R] [AddCommGroup V] [Module R V] (X : Fin 2 → Submodule R V) : ⨆ k, X k = X 0 ⊔ X 1 ∧ ⨅ k, X k = X 0 ⊓ X 1 :=
    ⟨eq_of_forall_ge_iff (by simp), eq_of_forall_le_iff (by simp)⟩
  simp only [two, ← Flat.lim_eval, ← lim_img, ← lim_pre, ← lim_inf, ← lim_sup] at near ⊢
  refine le_of_tendsto_of_tendsto (tendsto_homology γ.filter (fun j i => (P.mid.v.varAt i).x j) ..) (.const_add _ (.const_mul _ (((tendsto_excess₂ ..).add (tendsto_excess₂ ..)).add
    (((tendsto_finsetSum _ fun _ _ => tendsto_excess₂ ..).sub (tendsto_excess₂ ..)).sub (tendsto_excess₂ ..)).abs))) ?_
  filter_upwards [γ.tendsto.eventually D, eventually_all.2 fun b => eventually_all.2 fun k => (Finset.eventually_all _).2 fun j m =>
    (tendsto_excess₂ ..).eventually_le_const ((near b k).2 j m)] with i D near
  choose G m lin using fun b k => P.src.exists_linear P.tgt P.src_eq P.tgt_eq hx hy (i := i) (g := g₁ b k i) (Ideal.mem_span_singleton'.2 ⟨_, rfl⟩) fun c =>
    (commute_lies (h.off c) ((((l₀.apply b).apply k).apply i).mono Set.subset_union_right) disjoint_compl_left).mul_right
      (commute_lies (hy.off c) ((Real.lies_top _).mono Set.subset_union_left) disjoint_compl_left)
  obtain ⟨size, vol⟩ := P.size_eq i H
  replace x := x i; replace y := y i
  have loc b k : Heart.Local (K.src.on (stage S (γ.n i) H) (γ.n i) 0) (K.tgt.on (stage S (γ.n i) H) (γ.n i) 0) s (η * (stage (R := R) S (γ.n i) H).vol (γ.n i)) (G b k) := by
    refine ⟨lin b k, (Finset.sum_le_card_nsmul _ _ (Probe.size S P.C (γ.n i) * θ) fun j l => ?_).trans (by rw [size, nsmul_eq_mul]; nlinarith)⟩
    rw [← x.push, ← y.push, (m b k).map (x.le j), Unfolds.excess_push₂ _ (img_le.2 fun _ _ => Ideal.mul_mem_left _ _ (m b k).1) (y.le j)]
    exact mul_le_mul_of_nonneg_left (near b k j l) (Nat.cast_nonneg _)
  replace uA := uA (A.map (· i)).coef; replace uB := uB (B.map (· i)).coef
  replace D := D (stage S (γ.n i) H) (A.map (· i)).formula (B.map (· i)).formula (G true) (G false) ⟨uA.1.mono (by simp), le_add_right uA.2.1, le_add_right uA.2.2⟩
    ⟨uB.1.mono (by simp), le_add_left uB.2.1, le_add_left uB.2.2⟩ (fun k => ⟨loc .., loc ..⟩) a lo hi
  have into X b k : img X (g₁ b k i) ≤ R ∙ (P.tgt.real i).top := img_le.2 fun _ _ => Ideal.mul_mem_left _ _ (m b k).1
  rw [P.mid.defect_eq hM (by omega) (by omega), Finset.sum_congr rfl fun a l => (P.mid.shows' P.mid_eq hM i (Finset.mem_range_succ_iff.1 l)).exc .., x.exc, y.exc, (two _).1, (two _).2,
    x.val, x.val, y.val, y.val, (m ..).unit.map (x.eval_le _), (m ..).unit.map (x.eval_le _), ← Unfolds.push_sup, ← Unfolds.push_sup, ← inf_assoc,
    (m ..).unit.comap (x.eval_le _) (y.eval_le _), (m ..).unit.comap (inf_le_left.trans (x.eval_le _)) (y.eval_le _),
    Unfolds.excess_push₂ _ (y.eval_le _) (sup_le (y.eval_le _) (sup_le (into ..) (into ..))), Unfolds.excess_push₂ _ (inf_le_left.trans (inf_le_left.trans (x.eval_le _))) (x.eval_le _),
    ← Finset.mul_sum, ← mul_sub, ← mul_sub, abs_mul, Nat.abs_cast, (P.mid.unfolds i).card.symm.trans (P.mid.scaled P.mid_eq i).card, size, inf_assoc] at D
  have cancel {c v h x y z : ℝ} (a : 0 < c * v) (l : c * v * h ≤ c * ε * v + C * (c * v * x + c * v * y + c * v * z)) : h ≤ ε + C * (x + y + z) :=
    le_of_mul_le_mul_left (l.trans_eq (by ring)) a
  exact cancel (by positivity) D
end Rig
end GaussianVarieties.Descent
