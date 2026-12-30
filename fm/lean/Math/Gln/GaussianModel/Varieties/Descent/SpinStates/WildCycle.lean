import Gln.GaussianModel.Varieties.Descent.SpinStates.Defs
import Gln.GaussianModel.Varieties.Descent.SpinStates.BalancedLimit
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 2000
noncomputable section
namespace GaussianVarieties.Descent
open GaussianCohomology Formula GaussianFoundations.Laurent Filter Topology
open GaussianFoundations (Site)

section
variable {N J ι : Type} [OpField N] {μ m : Option J → Submodule N N} {j : ι → Option J} {c : ι → N} {u v f : N} {Y : Submodule N N}

theorem img_imposed (l : ∀ j, img (μ j) f ≤ m j) (h : ∀ k, Commute (c k) f) : img (imposed μ j c) f ≤ imposed m j c := img_le.2 fun x k => (Submodule.mem_iInf _).2 fun i => by
  have := mem_pre.1 ((Submodule.mem_iInf _).1 k i)
  rw [mem_pre, ← (h i).right_comm]
  generalize j i = a at this ⊢
  cases a; exacts [mul_eq_zero_of_left this f, l _ (mul_mem_img this)]

theorem Part.imposed_eq (h : Part μ m u v) (a : ∀ k, Commute (c k) u) (b : ∀ k, Commute (c k) v) : img (imposed μ j c) v = m none ⊓ imposed m j c :=
  (le_inf h.img_le_top (img_imposed h.back b)).antisymm fun _ k => mem_img.2 ⟨_, img_imposed h.into a (mul_mem_img k.2), h.inv k.1⟩

theorem imposed_inf (h : ∀ k, c k ∈ keeping Y) : m none ⊓ Y ⊓ imposed (m · ⊓ Y) j c = m none ⊓ imposed m j c ⊓ Y := by
  rw [inf_right_comm _ _ Y]
  exact Submodule.ext fun x => and_congr_right fun l => (Submodule.mem_iInf _).trans (.trans (forall_congr' fun k => by
    cases j k; exacts [.rfl, and_iff_left (h k x l.2)]) (Submodule.mem_iInf _).symm)

theorem made_bot {Λ} {μ : J → Submodule N N} : Made μ Λ ⊥ := by simpa only [img_zero] using (Made.top (m := μ)).img Λ.zero_mem

theorem made_imposed [Fintype ι] {Λ : Subring N} {e : ℕ → Option J} (onto : e.Surjective) (j : ι → Option J) (h : ∀ k, c k ∈ Λ) : Made (μ <| e ·) Λ (imposed μ j c) := by
  rw [imposed, ← Finset.inf_univ_eq_iInf]
  refine Finset.inf_induction .top (fun _ a _ => a.inf) fun k _ => .pre ?_ (h k)
  obtain _ | p := j k; · exact made_bot
  obtain ⟨n, eq⟩ := onto p
  exact (Made.mark n).congr (by simp [eq])

theorem tendsto_close (V : ι → Submodule N N) [h : ∀ i, Module.Finite N (V i)] : Tendsto (fun s : Finset ι => exc (⨅ i : s, V i) (⨅ i, V i)) atTop (𝓝 0) :=
  (tendsto_sub_nhds_zero_iff.2 (finite_iInf h).2).congr fun s => by rw [relDim_of_ge (le_iInf_comp ..), s.inf_eq_iInf, iInf_subtype']

theorem eventually_close (m : Option J → Submodule N N) [∀ j, Module.Finite N (m j)] (j : ι → Option J) (c : ι → N) {δ} (pos : 0 < δ) :
    ∀ᶠ s : Finset ι in atTop, Close δ (imposed m (fun k : s => j k) (c ·)) (imposed m j c) :=
  ((tendsto_close fun k => pre ((j k).elim ⊥ (m <| some ·)) (c k)).eventually_le_const pos).mono fun _ l => ⟨l, (relDim_of_le (le_iInf_comp ..)).trans_le pos.le⟩

theorem tendsto_inf (V : ι → Submodule N N) [∀ i, Module.Finite N (V i)] (X Y : Submodule N N) :
    Tendsto (fun s : Finset ι => rdim N ↥(X ⊓ (⨅ i : s, V i) ⊓ Y)) atTop (𝓝 (rdim N ↥(X ⊓ (⨅ i, V i) ⊓ Y))) := by
  refine tendsto_sub_nhds_zero_iff.1 (squeeze_zero (fun s => sub_nonneg.2 (dim_mono (inf_le_inf_right _ (inf_le_inf_left _ (le_iInf_comp ..))))) (fun s => ?_) (tendsto_close V))
  refine le_trans ?_ (relDim_mono (inf_le_left.trans inf_le_right : X ⊓ (⨅ i : s, V i) ⊓ Y ≤ _) le_rfl)
  rw [relDim_eq_sub_inf]; exact sub_le_sub_left (dim_mono (by exact fun _ m => ⟨⟨m.1.1.1, m.2⟩, m.1.2⟩)) _
end

variable {F R : Type} [OpField F] [Algebra Qbar F] [OpField R] [Algebra Qbar R] {S : Blocks} {γ : Germs F R} {K : Heart.Probes R S.width} {L a₀ : ℕ} {C : ℝ} {grid : Finset ℤ}
  {l : Frame} {W : Problem S (UltraPower R γ.filter) Unit} (w : IsWild γ a₀ l W)
local notation "𝕌" => UltraPower R γ.filter

theorem Rig.window_subset (P : Rig K γ.n L) : P.mid.v.sites ⊆ P.sites := fun _ m => .inr (.inl (.inl m))

namespace IsWild
def mark (c : W) := (w.marks c c.2).choose
def coef (_ : IsWild γ a₀ l W) (c : W) := c.1.2 ()
theorem lies_coef (c) : Lies (.range l) (w.coef c) := w.lies c c.2 ()
theorem pair_eq (c) : ((w.mark c).elim .zero (·.mark), fun _ => w.coef c) = c.1 := Prod.ext (w.marks c c.2).choose_spec rfl

variable (P : Rig K γ.n L) (d : Disjoint P.sites (.range l))
include d

theorem wild_eq : P.mid.wild W = P.mid.total _ none ⊓ imposed (P.mid.total _) w.mark w.coef := by
  rw [← P.mid.sol_eq _ fun k => (w.lies_coef k).mono (d.mono_left Set.subset_union_right).subset_compl_left]; simp only [pair_eq, Subtype.range_coe]

variable [Nonempty S.ι] (good : K.Good S L C a₀ grid)
include good

private theorem exists_error : ∃ ε, Tendsto ε atTop (𝓝 0) ∧ ∀ (s : Finset W) (t : Flat S.Spot 𝕌), Lies P.sitesᶜ t.coef →
    letI X m := m none ⊓ imposed m (fun k : s => w.mark k) (w.coef ·); letI v := P.mid.v.var γ.filter
    rdim 𝕌 (t.eval (P.family 0)) ≤ 2 * rdim 𝕌 (t.eval (P.family 1)) ∧ exc (X (P.family 1)) (t.eval (P.family 1)) ≤ 2 * exc (X (P.family 0)) (t.eval (P.family 0)) + ε s ∧
      |∑ a ∈ .range (L + 1), rdim 𝕌 ↥(X (P.family 2) ⊓ v.deg a) - rdim 𝕌 (X (P.family 0)) - rdim 𝕌 (X (P.family 1))| ≤ ε s ∧
      ∀ a : ℕ, a + S.width < L → homology (act <| v.x ·) (fun k => X (P.family 2) ⊓ v.deg (a + k)) ⊥ ≤ ε s := by
  classical
  have t := (tendsto_finsetSum grid fun a m => w.defect (fun _ => a) (fun _ => mod_cast good.le_grid a m) ▸ γ.all.tendsto_defect_part W _).const_mul (C / P.C)
  rw [Finset.sum_const_zero, mul_zero] at t
  refine ⟨_, t, fun s t o => ?_⟩
  have := P.balances good.balances good.pos (fun k : s => w.mark k) (lies_pi.2 fun k => (w.lies_coef k).mono d.subset_compl_left) t o
  have e a := imposed_inf (m := P.mid.total γ.filter) (j := fun k : s => w.mark k) fun k => keeps_apart (span_apart ((P.mid.v.lies_ops _ (.inr ⟨a, rfl⟩)).apart (w.lies_coef k)
    (d.mono_left P.window_subset)))
  rw [show P.mid.marks γ.filter = _ from funext₂ P.mid.marks_eq] at this
  simp only [← relDim_bot] at this ⊢
  simp only [Flat.eval_problem, e, pair_eq] at this
  rwa [Problem.part, Set.image_eq_range]

omit good in
theorem ops_keep : (P.mid.v.var γ.filter).ops ⊆ keeping (P.mid.total _ none ⊓ imposed (P.mid.total _) w.mark w.coef) := fun o m =>
  have k j := P.mid.actions_keep (T := ∅) (by simp) j (P.mid.v.ops_subset m)
  keeping_inf (k _) (mem_keeping.2 (img_imposed (mem_keeping.1 <| k ·) fun c => commute_lies (w.lies_coef c) (P.mid.v.lies_ops o m) (d.symm.mono_right fun _ m => .inr (.inl (.inl m)))))

private abbrev nothing : Flat S.Spot 𝕌 := @Flat.mk _ _ Empty Empty _ _ Empty.elim 0

include w in
theorem exact_of_lt (a : ℕ) (hi : a + S.width < L) : (P.mid.v.var γ.filter).Exact (P.mid.wild W) a := by
  obtain ⟨ε, t, h⟩ := w.exists_error P d good
  rw [w.wild_eq P d, Var.exact_iff P.mid.v.valid fun j => w.ops_keep P d (.inl ⟨j, rfl⟩)]
  refine le_of_tendsto_of_tendsto' ?_ t fun s => (h s nothing (by simp [lies_pi])).2.2.2 a hi
  simp only [homology_bot]
  refine tendsto_iff_dist_tendsto_zero.2 (squeeze_zero (fun _ => dist_nonneg) (fun s => abs_homology_sub_le (Submodule.pi_mono fun _ _ =>
    inf_le_inf_right _ (inf_le_inf_left _ (le_iInf fun k => iInf_le _ k.1))) _) ?_)
  simp only [Marked.rdim_submodule_pi_eq_sum]
  exact tendsto_sub_nhds_zero_iff.2 (tendsto_finsetSum _ fun _ _ => tendsto_inf (fun k => pre ((w.mark k).elim ⊥ (P.mid.total _ <| some ·)) (w.coef k)) ..)

variable {T : Set Site} {μ : Option S.Spot → UltraPower R γ.filter} {u v} (h : P.Inside T μ u v) (dT : Disjoint T (.range l))
include h dT

omit d good [Nonempty S.ι] in
theorem realDim_img_imposed {m a b} (p : Part (𝕌 ∙ μ ·) m a b) (x : Lies T a) (y : Lies T b) (k) (le : m none ≤ P.family k none) :
    rdim 𝕌 (img (imposed (𝕌 ∙ μ ·) w.mark w.coef) (b * u k)) = rdim 𝕌 ↥(m none ⊓ imposed m w.mark w.coef) := by
  rw [← img_img, ← relDim_bot, (h.part k).exc (p.img_le_top.trans le) (mem_keeping.2 (by simp)), img_bot, relDim_bot,
    p.imposed_eq (fun _ => commute_lies (w.lies_coef _) x dT.symm) fun _ => commute_lies (w.lies_coef _) y dT.symm]

theorem relation : letI r k := rdim 𝕌 (img (imposed (𝕌 ∙ μ ·) w.mark w.coef) (v k * u k)); r 2 = r 0 + r 1 := by
  obtain ⟨ε, t, b⟩ := w.exists_error P d good
  have lim (m : Option S.Spot → Submodule 𝕌 𝕌) [∀ j, Module.Finite 𝕌 (m j)] Y := tendsto_inf (fun k => pre ((w.mark k).elim ⊥ (m <| some ·)) (w.coef k)) (m none) Y
  have := le_of_tendsto_of_tendsto' (((tendsto_finsetSum (.range (L + 1)) fun (a : ℕ) _ => lim (P.mid.total _) ((P.mid.v.var _).deg a)).sub (lim (P.src.marks _ 0) ⊤)).sub
    (lim (P.tgt.marks _ 0) ⊤)).abs t fun s => by rw [inf_top_eq, inf_top_eq]; exact (b s nothing (by simp [lies_pi])).2.2.1
  have k a := w.ops_keep P d (.inr ⟨a, rfl⟩)
  rw [inf_top_eq, inf_top_eq, Finset.sum_congr rfl fun a _ => by rw [← (P.mid.v.valid.projects _).img_eq (k _)],
    Var.sum_rdim_img_eq_rdim P.mid.v.valid k fun _ m => P.mid.sum_degrees m.1.1, abs_nonpos_iff, sub_sub, sub_eq_zero] at this
  simp only [fun k => w.realDim_img_imposed P h dT (h.part k) (h.lies k).1 (h.lies k).2 k le_rfl]; exact this

theorem near {δ} (pos : 0 < δ) : ∃ V, Made (fun j => 𝕌 ∙ μ (nth j)) (lying 𝕌 (.range l)) V ∧ Close δ V (imposed (𝕌 ∙ μ ·) w.mark w.coef) ∧
    Balanced (Made (fun j => 𝕌 ∙ μ (nth j)) (lying 𝕌 Tᶜ)) (v 1 * u 1) (v 0 * u 0) (1 / 3) (2 / 3) δ V ⊥ := by
  obtain ⟨ε, t, b⟩ := w.exists_error P d good
  obtain ⟨s, small, close⟩ := ((t.eventually_le_const pos).and (eventually_close (𝕌 ∙ μ ·) w.mark w.coef pos)).exists
  have made := made_imposed (μ := (𝕌 ∙ μ ·)) (Λ := lying 𝕌 (.range l)) nth_surjective (fun k : s => w.mark k) (c := fun k : s => w.coef k) (w.lies_coef ·)
  have flat {V} (m : Made (fun j => 𝕌 ∙ μ (nth j)) (lying 𝕌 Tᶜ) V) : ∃ t : Flat S.Spot 𝕌, Lies P.sitesᶜ t.coef ∧ ∀ k, t.eval (P.family k) = img V (v k) :=
    let ⟨t, a, e, _⟩ := (m.trans (m' := (𝕌 ∙ μ ·)) (fun j => .mark (nth j)) le_rfl).exists_flat
    ⟨t, a.mono (Set.compl_subset_compl.2 h.subset), fun k => e (h.part k) ((h.lies k).1.mono (by simp)) ((h.lies k).2.mono (by simp))⟩
  have rank {V} (m : Made (fun j => 𝕌 ∙ μ (nth j)) (lying 𝕌 Tᶜ) V) A k : exc (img A (v k * u k)) V = exc (img A (v k)) (img V (v k)) := by
    rw [← img_img, (h.part k).exc (h.part k).img_le_top (m.keeps (fun _ => keeps_span (h.commute ..)) fun _ l => commute_lies l (h.summand k).1 disjoint_compl_left)]
  refine ⟨_, made, close, fun V m => ⟨?_, ?_⟩⟩
  · obtain ⟨t, o, e⟩ := flat m
    have := (b s t o).2.1
    simp only [e] at this
    simp only [Slices.theta, sup_bot_eq, rank m, fun k => (h.part k).imposed_eq (j := fun k : s => w.mark k) (fun a => commute_lies (w.lies_coef a) (h.lies k).1 dT.symm)
      fun a => commute_lies (w.lies_coef a) (h.lies k).2 dT.symm]
    linarith
  obtain ⟨t, o, e⟩ := flat (m.inf (made.mono fun _ l => Lies.mono l dT.subset_compl_left))
  have := (b s t o).1
  rw [e, e] at this
  simp only [Slices.theta, rank made_bot, img_bot, relDim_bot]
  linarith
end IsWild
end GaussianVarieties.Descent
