import Gln.GaussianModel.SteinbergForms.Canonical.LimitFibre.Fibre.Frames
import Gln.GaussianModel.SteinbergForms.Canonical.LimitFibre.Fibre.Hall

noncomputable section
namespace SteinbergForms.Canonical.Sequence
open GaussianFoundations Maass RankTwoForms ValuedField Filter Topology Filling Filling.Limit Canonical.Limit
open SteinbergRankThree (Bop)
open SteinbergRankThree.Bop (Deep)
open Divisor (deg volume)
open Maass.Reduction.ValuationRanks.Valuations (diag)
variable [SteinbergRankThree.Datum] {n : ℕ} {I : Type} {𝒰 : Ultrafilter I} {K : I → Lin} [∀ i, Tensor (K i)] [∀ i, ValuedField (K i)] {M : I → ℝ}
  {V : ValuedProd 𝒰 K M} (𝒴 : Sequence n V) {D E : Divisor n} {t : ℝ} {S : Set Site}
variable {J A ι : Type} [Fintype J] [Fintype A] [Finite ι]

theorem _root_.SteinbergForms.Canonical.Limit.Plain.exists_uniform_multiplier {L : Lin} [Tensor L] [ValuedField L] {Y : Fibre n L} {d u} (P : Plain Y d u) {D : J → Divisor n}
    {F : A → Divisor n} (E G : A → Divisor n) {X : ∀ j, L.Map ι (Fin (d (D j)))} {c : A → J → Y.Pt → Bop L} {θ : A → ℝ} {δ : ℝ} (N : ∀ a, L.Mod (Fin (d (G a))))
    (p : 0 < δ) (q : ∀ a, 0 < θ a) (cS : S.Countable) (x : ∀ j, (X j).act (ball 0) ≲ ball 0) (g : ∀ a j, Good Y (F a - D j) 0 (c a j)) (w : ∀ a, N a ≲ ball 0) :
    ∃ (s : J → _) (r : A → _), (∀ j, Good Y (D j) 0 (s j)) ∧ (∀ a, Good Y (E a) 0 (r a) ∧ Off S (r a)) ∧
      ((∀ a, deg (F a) ≤ deg (G a) ∧ deg (F a + E a) ≤ deg (G a)) →
      letI B (a) := (∑ j, (val Y _ (c a j)).comp ((P.jet (D j) (G a)).comp (X j))).act (ball 0)
      letI e := ∑ j, len ((X j).act (ball 0)) (ball 0) + ∑ a, 4 * (len ((val Y _ (r a)).act (B a)) (N a ⊔ ball (θ a)) + δ) + δ
      ∀ a, len (B a) (ball (θ a)) ≤ u * volume (F a) * Y.gauss.length 0 (θ a) (∑ j, c a j * s j) + e ∧
        u * volume (E a) * Y.gauss.length 0 (θ a) (∑ j, c a j * s j) ≤ len (N a) (ball (θ a)) + e) := by
  by_cases l : ∀ a, deg (F a) ≤ deg (G a) ∧ deg (F a + E a) ≤ deg (G a); swap
  · exact ⟨0, 0, fun _ => ⟨zero_mem _, .zero, by simp⟩, fun _ => ⟨⟨zero_mem _, .zero, by simp⟩, .zero⟩, (l · |>.elim)⟩
  let Ψ (a) := ∑ j, (val Y _ (c a j)).comp ((P.jet (D j) (G a)).comp (X j))
  have int {D r} (h : Good Y D 0 r) (k) : (val Y (Fin k) r).act (ball 0) ≤ ball 0 := value_le (by simpa using h.vanishes) h.off
  obtain ⟨U, le, near, small, inside⟩ : ∃ U : L.Mod ι, U ≤ ball 0 ∧ ball 0 ≲ U ∧ len (ball 0) U ≤ ∑ j, len ((X j).act (ball 0)) (ball 0) ∧ ∀ j, (X j).act U ≤ ball 0 := by
    have k (j) : ball 0 ≲ (X j).submodulePreimage (ball 0) := (act_le_iff.1 le_rfl).trans_within ((x j).submodulePreimage_mono _)
    refine ⟨ball 0 ⊓ Finset.univ.inf fun j => (X j).submodulePreimage (ball 0), inf_le_left, by simp [k], ?_, fun j => act_le_iff.2 (inf_le_of_right_le (Finset.inf_le (Finset.mem_univ j)))⟩
    rw [len_inf]; exact (len_finsetInf_le _ _ _ fun j _ => k j).trans (by simp only [FilledFibreForms.len_act_eq _ _ _ (x _), le_rfl])
  have ΨU (a) : (Ψ a).act U ≤ ball 0 := sum_act_le fun j => by
    grw [act_comp, act_comp, inside, P.jet_le, (P.jet_self _).choose_spec, lat_le_ball, int (g a j)]
  have H (a) : ∃ r, (Good Y (E a) 0 r ∧ Off S r) ∧ Short Y.gauss (E a) (Ψ a) U (N a ⊔ ball (θ a)) (len ((val Y _ r).act ((Ψ a).act (ball 0))) (N a ⊔ ball (θ a)) + δ) := by
    let f (r : {r // Good Y (E a) 0 r ∧ Off S r}) := len ((val Y _ r.1).act ((Ψ a).act U)) (N a ⊔ ball (θ a))
    have : Nonempty {r // Good Y (E a) 0 r ∧ Off S r} := ⟨0, ⟨zero_mem _, .zero, by simp⟩, .zero⟩
    have b : BddAbove (Set.range f) := ⟨_, Set.forall_mem_range.2 fun r => len_mono_left ((act_mono _ (ΨU a)).trans (int r.2.1 _)) _⟩
    obtain ⟨r, h⟩ := exists_lt_of_lt_ciSup (sub_lt_self (iSup f) p)
    refine ⟨r, r.2, S, cS, fun s v o o' => ?_⟩
    have := len_mono_left (act_mono (val Y _ r.1) (act_mono (Ψ a) le)) (N a ⊔ ball (θ a)) (((((near.act _).trans_le (ΨU a)).act _).trans_le (int r.2.1 _)).trans (by within))
    rw [act_comp]; exact (le_ciSup b ⟨s, .of_vanishes v o', o⟩).trans (by linarith)
  choose r good short using H
  choose U' u₁ u₂ u₃ N' n₁ n₂ S' s₁ s₂ using fun a => (short a).exists_le (add_pos_of_nonneg_of_pos (len_nonneg ..) p) (ΨU a) le_sup_right (q a).le
  obtain ⟨y, e⟩ := FilledFibreForms.exists_act_ball (M := U ⊓ Finset.univ.inf U') (by within)
  obtain ⟨s, hs, H⟩ := P.sections (X := fun j => (X j).comp y) p q (Set.countable_iUnion s₁) (fun j => by grw [act_comp, e, inf_le_left, inside]) g l
  refine ⟨s, r, hs, good, fun _ a => ?_⟩
  obtain ⟨lo, hi⟩ := H a
  rw [show ∑ j, (val Y _ (c a j)).comp ((P.jet (D j) (G a)).comp ((X j).comp y)) = (Ψ a).comp y by ext1; simp [Ψ], act_comp, e] at lo hi
  have k (a) : U ≲ U' a := (within_twist ..).trans_le (u₂ a)
  have k' : U ≲ U ⊓ Finset.univ.inf U' := by simp [k]
  constructor
  · have h₁ := len_triangle _ _ (ball (θ a)) ((near.trans k').act (Ψ a)) (within_ball ((act_mono _ inf_le_left).trans (ΨU a)) _)
    have h₂ := (len_act_le (Ψ a) _ _ (near.trans k')).trans (len_triangle _ _ _ near k')
    have h₃ := (len_finsetInf_le .univ _ _ fun a _ => k a).trans (Finset.sum_le_sum fun a _ => u₃ a)
    rw [len_inf] at h₂; linarith
  · have b := w a
    have h₁ := hi (N' a) ((n₁ a).trans (by within)) fun r h o => (act_mono _ (act_mono _ (inf_le_of_right_le (Finset.inf_le (Finset.mem_univ a))))).trans
      (s₂ a r (by simpa using h.vanishes) (o.mono (Set.subset_iUnion S' a)) h.off)
    have h₂ := len_triangle _ _ (ball (θ a)) (n₁ a)
    have h₃ := Finset.single_le_sum (fun a _ => (len_nonneg ..).trans (n₂ a)) (Finset.mem_univ a)
    rw [len_sup] at h₂; linarith [n₂ a, len_nonneg (ball 0) U]

theorem exists_sections {D : J → Divisor n} {F : A → Divisor n} (E G : A → Divisor n) {X : ∀ j, V.K.Map ι (Fin (𝒴.dim (D j)))} {c : A → J → 𝒴.Fun} {f : A → J → _}
    {θ : A → ℝ} (N : ∀ a, V.K.Mod (Fin (𝒴.dim (G a)))) (q : ∀ a, 0 < θ a) (cS : S.Countable) (x : ∀ j, (X j).act (ball 0) ≤ ball 0)
    (g : ∀ a j, 𝒴.Regular (F a - D j) 0 (c a j) ∧ 𝒴.Conv (c a j) (f a j) ∧ ∀ i, Off 𝒴.sites (c a j i)) (w : ∀ a, N a ≲ ball 0)
    (l : ∀ a k, deg (F a) k < deg (G a) k ∧ deg (F a + E a) k < deg (G a) k)
    (hull : ∀ a r, (𝒴.source.list ()).Integral (E a) r → Off (𝒴.sites ∪ S) r → (diag _ (Bop.val (𝒴.value r))).act
      ((∑ j, (diag _ (Bop.val (𝒴.value (f a j)))).comp ((𝒴.jet (D j) (G a)).comp (X j))).act (ball 0)) ≤ N a) :
    ∃ s : J → _, (∀ j, (𝒴.source.list ()).Integral (D j) (s j)) ∧ ∀ a,
      len ((∑ j, (diag _ (Bop.val (𝒴.value (f a j)))).comp ((𝒴.jet (D j) (G a)).comp (X j))).act (ball 0)) (ball (θ a)) ≤
        𝒴.unit * volume (F a) * (𝒴.source.list ()).length 0 (θ a) (∑ j, f a j * s j) ∧
      𝒴.unit * volume (E a) * (𝒴.source.list ()).length 0 (θ a) (∑ j, f a j * s j) ≤ len (N a) (ball (θ a)) := by
  have := 𝒴.countable; have := 𝒴.unbounded; have v := 𝒴.scaled
  choose X' bx tx using fun j => exists_lift v (X j) (x j).within
  choose y ey using fun a => FilledFibreForms.exists_act_ball (w a)
  choose N' bn tn using fun a => exists_lift v (y a) (ey a ▸ w a)
  choose C hC tC using fun a j => (g a j).1.poles
  obtain ⟨δ, p, tδ, -⟩ := exists_slow_pos (l := (𝒰 : Filter I)) (p := fun _ _ => True) (by simp)
  let F' (i a) := F a + ∑ j, (C a j i - (F a - D j))
  have tF (a) : Tendsto (fun i => deg (F' i a)) 𝒰 (𝓝 (deg (F a))) := by
    simpa only [F', map_add, map_sum, ← map_sub, sub_self, Finset.sum_const_zero, add_zero] using
      (tendsto_finsetSum .univ fun j _ => (tC a j).sub_const (deg (F a - D j))).const_add (deg (F a))
  choose s r hs hr H using fun i => (𝒴.plain i).exists_uniform_multiplier (F := F' i) (c := (c · · i)) E G (fun a => (N' a i).act (ball 0)) (mul_pos (p i) (𝒴.pos i))
    (fun a => mul_pos (q a) (𝒴.pos i)) (𝒴.countable_sites.union cS) (bx · i) (fun a j => ⟨(𝒴.Y i).forms_mono (by
      dsimp only [F']; grw [← Finset.single_le_sum (fun j _ => sub_nonneg.2 (hC a j i).1) (Finset.mem_univ j)]; exact le_of_eq (by abel)) (hC a j i).2,
      ((g a j).2.2 i).mono (𝒴.subset_sites i), by simpa only [zero_mul] using (g a j).1.deep i⟩) (bn · i)
  have reg {D a} (h : ∀ i, Good (𝒴.Y i) D 0 ((a : 𝒴.Fun) i)) : 𝒴.Regular D 0 a := .of_mem (h · |>.1) fun i => by simpa only [zero_mul] using (h i).3
  choose σ mσ _ cσ using fun j => (reg (hs · j)).exists_form (S := ∅) fun _ _ => (Bop.exists_on _).choose_spec.2.mono (by simp)
  choose ρ mρ oρ cρ using fun a => (reg (hr · a |>.1)).exists_form (hr · a |>.2)
  have B (a) := fills (Tends.sum .univ fun j _ => (Canonical.Limit.tends_diag ((g a j).1.goes (g a j).2.1 (g a j).2.2)).comp ((𝒴.tends_jet (D j) (G a)).comp (tx j)))
  have e := ((tendsto_finsetSum .univ fun j _ => (tx j).tendsto_len v 0).add (tendsto_finsetSum .univ fun a _ =>
    ((((B a).act (Canonical.Limit.tends_diag ((reg (hr · a |>.1)).goes (cρ a) (hr · a |>.2.left)))).tendsto_sup v (θ a) (fills (tn a))).add tδ).const_mul 4)).add tδ
  simp only [len_of_le (x _), ey, len_of_le (le_sup_of_le_left (hull _ _ ((reg (hr · _ |>.1)).integral (cρ _) (mρ _)) (oρ _))), Finset.sum_const_zero, add_zero,
    mul_zero, zero_mul] at e
  have ev : ∀ᶠ i in 𝒰, ∀ a, deg (F' i a) ≤ deg (G a) ∧ deg (F' i a + E a) ≤ deg (G a) := eventually_all.2 fun a => .and
    (eventually_all.2 fun k => ((tF a).apply_nhds k).eventually_le_const (l a k).1)
    (eventually_all.2 fun k => by simpa using (((tF a).apply_nhds k).add_const (deg (E a) k)).eventually_le_const (by simpa using (l a k).2))
  refine ⟨σ, fun j => (reg (hs · j)).integral (cσ j) (mσ j), fun a => ?_⟩
  have L := tendsto_length (ae_le (Conv.sum .univ fun j => (g a j).2.1.mul (cσ j))) 0 (θ a)
  refine ⟨?_, ?_⟩ <;> refine le_trans ?_ (add_zero _).le
  on_goal 1 => refine le_of_tendsto_of_tendsto ((B a).tendsto v (θ a)) ((((tendsto_volume (tF a)).const_mul _).mul L).add e) (ev.mono fun i h => ?_); have := (H i h a).1
  on_goal 2 => refine le_of_tendsto_of_tendsto (L.const_mul _) ((ey a ▸ (tn a).tendsto_len v (θ a)).add e) (ev.mono fun i h => ?_); have := (H i h a).2
  all_goals simpa only [add_div, Finset.sum_div, mul_div_assoc, div_self (𝒴.pos i).ne', mul_one, zero_mul, Finset.sum_apply, Pi.mul_apply] using
    div_le_div_of_nonneg_right this (𝒴.pos i).le

theorem sections : (𝒴.source.list ()).Sections := by
  intro J A ι _ _ _ D F E X c θ ε S p q cS x h
  have := Fintype.ofFinite A; have := 𝒴.neZero
  let v := 𝒴.source.vertex ()
  let B (a) := (∑ j, (𝒴.source.act (D j) (F a) (c a j)).comp (X j)).act (ball 0)
  have le (a) : B a ≤ v.lattice (F a) := sum_act_le fun j => by rw [act_comp]; exact (act_mono _ (x j)).trans (v.act_le_lattice (h a j).1 (h a j).2)
  let Hull (a) := {N // N ≤ v.lattice (F a + E a) ∧ ∀ r, v.Integral (E a) r → Off (𝒴.sites ∪ S) r → (𝒴.source.act (F a) (F a + E a) r).act (B a) ≤ N}
  have ne (a) : Nonempty (Hull a) := ⟨_, le_rfl, fun r i o => (act_mono _ (le a)).trans (v.act_le_lattice (by rwa [add_sub_cancel_left]) o.left)⟩
  choose N least using fun a => exists_lt_of_ciInf_lt (lt_add_of_pos_right (⨅ N : Hull a, len N.1 (twist (θ a) (v.lattice _))) p)
  choose t b reg conv off using fun a j => exists_regular 𝒴.countable_sites (h a j).1.mem (h a j).2
  obtain ⟨C, pos, big⟩ := ((eventually_ge_atTop 0).and (eventually_all.2 fun a => eventually_all.2 fun j => eventually_ge_atTop (-t a j))).exists
  obtain ⟨G, l⟩ : ∃ G : Divisor n, ∀ a k, deg (F a) k < deg G k ∧ deg (F a + E a) k < deg G k :=
    (eventually_all.2 fun a => eventually_all.2 fun k => (eventually_gt_atTop (deg (F a) k)).and (eventually_gt_atTop (deg (F a + E a) k))).exists.elim
      fun r h => ⟨.std n fun _ => r, by simpa only [Divisor.deg_std]⟩
  have jet {F B} (l : deg F ≤ deg G) (b : B ≤ v.lattice F) : twist C ((𝒴.jet F G).act B) ≲ ball 0 ∧
      ∀ θ, len (twist C ((𝒴.jet F G).act B)) (ball (C + θ)) = len B (twist θ (v.lattice F)) := by
    have w (t) : (𝒴.jet F G).act B ≲ ball t := v.jet_within G b.within
    refine ⟨twist_within_iff.2 (w 0), fun θ => ?_⟩
    rw [← twist_ball, len_twist _ _ _ (w _), FilledFibreForms.len_act_eq _ _ _ (w _), ← v.into l, Hom.map_inf, ← preact_twist, inf_comm, len_inf_of_le (by simpa using b.trans inf_le_left)]
    simp [v]
  have cv : 𝒴.Conv (fun i => pw (C * M i)) (pw C) := .of_forall fun _ => Goes.power 𝒴.scaled C
  have e (a) : (∑ j, (diag _ (Bop.val (𝒴.value (pw C * c a j)))).comp ((𝒴.jet (D j) G).comp (X j))).act (ball 0) = twist C ((𝒴.jet (F a) G).act (B a)) := by
    rw [← act_twist, ← act_scalarMap, ← act_comp, ← act_comp]; congr 1
    have k (j) : 𝒴.source.frames.Acts (D j) (F a) (c a j) := ⟨(h a j).1.mem, (h a j).2⟩
    have this (j u) := DFunLike.congr_fun ((congrArg _ ((k j).act_power_mul C).symm).trans (v.jet_act G ((k j).acts_power_mul C).1 ((k j).acts_power_mul C).2)) u
    ext1 u; simpa using Finset.sum_congr (s₁ := .univ) rfl fun j _ => (this j (X j u)).symm
  obtain ⟨s, i, H⟩ := 𝒴.exists_sections (F := F) (X := X) (f := fun a j => pw C * c a j) E (fun _ => G) (fun a => twist C ((𝒴.jet _ G).act (N a).1))
    (fun a => add_pos_of_nonneg_of_pos pos (q a)) cS (fun j => (x j).trans (by rw [Source.lattice_eq]; exact lat_le_ball _))
    (fun a j => ⟨(((Regular.const fun _ => .power _).mul (reg a j)).mono (by linarith [big a j])).widen (zero_add _).le, cv.mul (conv a j), fun i => Off.pw.mul (off a j i)⟩)
    (fun a => (jet (l a · |>.2.le) (N a).2.1).1) l fun a r i o => by
      rw [e, act_twist]
      exact (twist C).mono ((v.act_jet (D := F a) (E := F a + E a) (.of_mem i.mem o.left) G _).ge.trans (act_mono _ ((N a).2.2 r i o)))
  obtain ⟨g, fix, o⟩ := 𝒴.forms.exists_perm_off (a := fun x : A × J => c x.1 x.2) 𝒴.countable_sites (fun _ => ⟨_, (h ..).1.mem⟩) (fun _ => (h ..).2) fun j => ⟨_, (i j).mem⟩
  refine ⟨fun j => g • s j, fun j => ⟨(i j).perm g, o j⟩, fun a => ?_⟩
  have L : v.length 0 (C + θ a) (∑ j, pw C * c a j * s j) = v.depth (F a) (θ a) (∑ j, c a j * g • s j) := by
    have := (Frames.List.Integral.sum (s := .univ) fun j _ => (h a j).1.mul (i j) (sub_add_cancel ..)).length_eq (s := 0 - C) (by simpa) (θ a)
    rw [← v.depth_perm g, Finset.smul_sum] at this
    simp only [mul_assoc, ← Finset.mul_sum, v.length_power_mul]
    simpa [fun j => fix (a, j)] using this
  obtain ⟨lo, hi⟩ := H a
  rw [e, (jet (l a · |>.1.le) (le a)).2, L] at lo; rw [(jet (l a · |>.2.le) (N a).2.1).2, L] at hi
  rw [show rk (𝒴.source.frames.frame (F a)) = _ from Frames.rk_frame .., show rk (𝒴.source.frames.frame (E a)) = _ from Frames.rk_frame ..]
  exact ⟨lo.trans (le_add_of_nonneg_right p.le), fun P u w => hi.trans ((least a).le.trans (add_le_add (ciInf_le (f := fun N : Hull a => len N.1 _)
    ⟨0, Set.forall_mem_range.2 fun _ => len_nonneg ..⟩ ⟨P, u, w⟩) le_rfl))⟩

end SteinbergForms.Canonical.Sequence
