import Gln.GaussianModel.SteinbergForms.FilledFibre.Ultralimit.AlmostIdentityOperators

noncomputable section
namespace SteinbergForms.Filling
open GaussianFoundations GaussianFoundations.Galois Maass RankTwoForms ValuedField Filter Topology Lin.Sub Limit
open SteinbergRankThree (Bop)
variable {I ι κ μ : Type} [Finite ι] [Finite κ] [Finite μ] {𝒰 : Ultrafilter I} {K : Lin} [Tensor K] [ValuedField K] {V : ValuedPow 𝒰 1 K}

variable (V) in
def Spans (M : I → K.Mod κ) (N : V.K.Mod κ) : Prop :=
  ∃ (ι : Type) (_ : Finite ι) (a : I → K.Map ι κ) (b : _), Tends V a b ∧ (∀ᶠ i in 𝒰, (a i).act (ball 0) = M i) ∧ b.act (ball 0) = N

theorem Tends.spans {a : I → K.Map ι κ} {b} (h : Tends V a b) : Spans V (fun i => (a i).act (ball 0)) (b.act (ball 0)) := ⟨_, _, a, b, h, by simp, rfl⟩

namespace Spans
variable {M M' : I → K.Mod κ} {N N' : V.K.Mod κ}

theorem congr : Spans V M N → (∀ᶠ i in 𝒰, M i = M' i) → Spans V M' N | ⟨_, _, a, b, h, x, y⟩, e => ⟨_, _, a, b, h, EventuallyEq.trans x e, y⟩

protected theorem sup : Spans V M N → Spans V M' N' → Spans V (fun i => M i ⊔ M' i) (N ⊔ N')
  | ⟨ι, _, a, b, h, x, y⟩, ⟨μ, _, a', b', h', x', y'⟩ => by
    have e {L : Lin} [Tensor L] [ValuedField L] (a : L.Map ι κ) (b : L.Map μ κ) :
        (a.comp (.ofMat .fst) + b.comp (.ofMat .snd)).act (ball 0) = a.act (ball 0) ⊔ b.act (ball 0) := by
      rw [show a.comp (.ofMat .fst) + b.comp (.ofMat .snd) = (Lin.Map.ofMat (.fst + .snd)).comp (a.prod b) by ext; simp, act_comp, ← ball_prod,
        act_prod, act_ofMat, Lin.Sub.sup_eq_map]
    exact ⟨_, _, _, _, (h.comp (.ofMat .fst)).add (h'.comp (.ofMat .snd)), by filter_upwards [x, x'] with i x x'; rw [e, x, x'], by rw [e, y, y']⟩

theorem finsetSup {α : Type*} (s : Finset α) {M : α → I → K.Mod κ} {N : α → V.K.Mod κ} (h : ∀ j, Spans V (M j) (N j)) :
    Spans V (fun i => s.sup (M · i)) (s.sup N) := by
  induction s using Finset.cons_induction with
  | empty => simpa using (Tends.zero (V := V) (ι := κ) (κ := κ)).spans
  | cons j s _ k => simpa only [Finset.sup_cons] using (h j).sup k

theorem tendsto_len [v : IsScaled V] (t : ℝ) : Spans V M N → Tendsto (fun i => len (M i) (ball t)) 𝒰 (𝓝 (len N (ball t)))
  | ⟨_, _, _, _, h, x, y⟩ => y ▸ (h.tendsto_len v.1 t).congr' (x.mono fun _ x => by simp [x])

end Spans

variable (V) [v : IsScaled V]

theorem exists_tends (b : V.K.Map ι κ) (w : b.act (ball 0) ≲ ball 0) : ∃ a : I → K.Map ι κ, Tends V a b := by
  obtain ⟨a, l, e⟩ := V.exists_lim_map b
  obtain ⟨t, w, p⟩ := (w.eventually.and (eventually_gt_atTop 0)).exists
  have D {L : Lin} [Tensor L] [ValuedField L] (a : L.Map ι κ) : (lat a.graph).map .fst = a.submodulePreimage (ball 0) ⊓ ball 0 := by
    ext; rw [mem_map_fst, lat, ← ball_prod]; simp only [rel_inf, rel_prod, mem_inf, preact_eq_relPreimage, mem_relPreimage]; tauto
  have T (s) (p : 0 < s) := V.tendsto_len (by simp) (fun i => (a i).graph) (fun _ => (⊥ : K.Sub ι)) .fst 1 p
  simp only [ValuedLimit.lim_bot, lat_bot, Lin.Sub.map_bot, bot_sup_eq, mul_one, div_one, e, D] at T
  have B : ball t ≤ b.submodulePreimage (ball 0) ⊓ ball 0 := le_inf (act_le_iff.1 (by rwa [act_ball])) (ball_le_ball p.le)
  replace T := (T (t + 1) (by positivity)).sub (T t p)
  rw [len_eq_of_le_right _ (ball_le_ball (lt_add_one t).le), inf_eq_right.2 B, len_ball_ball (lt_add_one t).le] at T
  obtain ⟨S, s, o⟩ := l.exists_on
  have H (i) : ∃ c : K.Map ι κ, c.act (ball 0) ≤ ball (-(t + 1)) ∧ rk (a i - c).range ≤ Nat.card ι - rk (lead (t + 1) ((a i).submodulePreimage (ball 0) ⊓ ball 0)) := by
    obtain ⟨X, h⟩ := exists_isStage (t + 1) ((a i).submodulePreimage (ball 0) ⊓ ball 0)
    obtain ⟨q, -, x, y⟩ := exists_proj_act (ball 0) X
    refine ⟨(a i).comp q, ?_, ?_⟩
    · simpa [y, inf_comm, lat, twist_le_iff, -Hom.map_inf] using (act_twist ..).ge.trans (act_le_iff.2 (h.low.trans inf_le_left))
    · rw [← h.red_eq, red.rk_eq]
      linarith [(a i - (a i).comp q).rk_ker_add_range, rk_mono (show X ≤ (a i - (a i).comp q).ker from fun u m => by simp [x u m])]
  obtain ⟨u, inj, new⟩ := Site.exists_new ℕ s
  replace H (i) : ∃ c : K.Map ι κ, On (S ∪ .range u) c.graph ∧ c.act (ball 0) ≤ ball (-(t + 1)) ∧
      rk (a i - c).range ≤ Nat.card ι - rk (lead (t + 1) ((a i).submodulePreimage (ball 0) ⊓ ball 0)) := by
    obtain ⟨c, x, y⟩ := H i
    obtain ⟨R, r, z⟩ := exists_on c.graph
    obtain ⟨g, f, m⟩ := exists_perm_into (T := .range u) s r (Set.infinite_of_injective_forall_mem inj fun j => ⟨by simp, new j⟩)
    refine ⟨(perm g).onMap c, by simpa using On.mono (On.image z g) (m.trans (Set.union_subset_union_left _ Set.inter_subset_right)),
      by simpa [move_act] using (move g).mono x, ?_⟩
    have := (perm g).dist_eq (a i).graph c.graph
    rw [On.fixed (o i) f, Hom.map_graph, Lin.Map.dist_graph, Lin.Map.dist_graph] at this
    linarith
  choose c x y z using H
  have k : Tame 𝒰 (fun _ => 1) c := .of_on (t := -(t + 1)) (s.union (Set.countable_range u)) x (.of_forall (by simpa only [mul_one]))
  have := k.sites
  refine ⟨c, k, e ▸ (V.lim_eq_of_tendsto (squeeze_zero (fun _ => dist_nonneg) (fun i => ?_)
    (by simpa using (T.const_sub (Nat.card ι : ℝ)).const_mul 2))).symm⟩
  have := (slope_len_ball ((a i).submodulePreimage (ball 0) ⊓ ball 0) (lt_add_one t)).2
  rw [Lin.Map.dist_graph]; rw [add_sub_cancel_left, div_one] at this
  linarith [z i]

theorem exists_limitBoundedOperator [SteinbergRankThree.Datum] (c : Bop V.K) : ∃ a, Limited 𝒰 a ∧ limitBoundedOperator V a = c := by
  classical
  obtain ⟨a, h⟩ := exists_tends V (Bop.val c) c.lattice_within
  obtain ⟨⟨S, s, o⟩, t, l⟩ := And.intro h.sites.exists_on h.le
  let b i : Bop K := if l : (a i).act (ball 0) ≤ ball (t * 1) then .mk (a i) ⟨_, l⟩ else 0
  have k : Limited 𝒰 b := ⟨⟨S, s, fun i => by unfold b; split; exacts [o i, by simp]⟩, _, l.mono fun i l => Bop.norm_le_iff (t := t * 1).2 (by
    simp only [b, dite_eq_left l]; exact l)⟩
  exact ⟨b, k, Bop.ext ((k.tends V).unique h (l.mono fun i l => by simp only [b, dite_eq_left l]; rfl))⟩

end SteinbergForms.Filling
